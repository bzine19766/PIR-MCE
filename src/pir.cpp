// PIR: pivoted iterative refinement for maximal clique enumeration.
// One kernel (local bitset subgraph, Tomita pivot, fixed tie-break), several executors:
//   ttt   recursive Tomita/Eppstein-Loffler-Strash (sequential reference)
//   pir   PIR with an explicit item stack; --threads p, on-demand division of items;
//         --leaf c  grain (default 32; 0 = divisible at every step)
//   root  PIR, root-level parallelism only (no division)                      [ablation]
//   parmce  ParMCE of Das et al. (TOPC 2020) on the same kernel: TBB parallel loop over
//         the roots and ParTTT (Alg. 3: parallel loop over ext at every call)
//   eager / bfs  all children at once, LIFO / FIFO pool                        [space]
//   sim   discrete-event simulation of p virtual workers running pir (or root)
//   dist  coordinator + p worker processes, no shared memory; --kill k, --hang k (fault injection)
//   coord / worker   the same coordinator and workers over TCP, for several machines
//         dist and coord: --state f  save the coordinator's state every --save s seconds, continue with --resume 1;
//         --timeout s  take a lease back from a worker that has not answered
//   ckpt / resume   checkpoint a pir run after --budget configurations / resume it
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <memory>
#include <mutex>
#include <condition_variable>
#include <numeric>
#include <queue>
#include <string>
#include <thread>
#include <vector>
#include <sys/resource.h>
#include <sys/wait.h>
#include <sys/prctl.h>
#include <fcntl.h>
#include <errno.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <poll.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <unistd.h>
#ifdef USE_TBB
#include <tbb/global_control.h>
#include <tbb/parallel_for.h>
#include <tbb/enumerable_thread_specific.h>
#endif
typedef uint64_t u64; typedef uint32_t u32;
using namespace std;
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
static inline u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
static void die(const string&s){fprintf(stderr,"error: %s\n",s.c_str());exit(1);}

// ---------- graph ------------------------------------------------------------------
struct Graph{ int n=0; size_t m=0; vector<size_t> off; vector<int> adj;
  vector<int> pos,ord; vector<size_t> loff; vector<int> later; vector<size_t> eoff; vector<int> earlier; int degen=0,maxLater=0,maxDeg=0; };
static Graph load(const string&f){
  FILE*fp=fopen(f.c_str(),"rb"); if(!fp) die("cannot open "+f);
  fseek(fp,0,SEEK_END); size_t sz=ftell(fp); rewind(fp); string b(sz,0); if(fread(&b[0],1,sz,fp)!=sz) die("read"); fclose(fp);
  const char*p=b.data(),*e=p+sz; auto num=[&]()->long{ while(p<e&&(*p<'0'||*p>'9'))++p; if(p>=e)return -1; long x=0; while(p<e&&*p>='0'&&*p<='9')x=x*10+(*p++-'0'); return x;};
  Graph g; g.n=num(); long m=num(); vector<pair<int,int>> ed; ed.reserve(m);
  for(;;){long u=num(); if(u<0)break; long v=num(); if(v<0)break; if(u==v)continue; if(u>=g.n||v>=g.n)die("vertex id"); ed.push_back({(int)min(u,v),(int)max(u,v)});}
  sort(ed.begin(),ed.end()); ed.erase(unique(ed.begin(),ed.end()),ed.end()); g.m=ed.size();
  g.off.assign(g.n+1,0); for(auto&x:ed){g.off[x.first+1]++;g.off[x.second+1]++;} for(int i=0;i<g.n;i++){g.maxDeg=max(g.maxDeg,(int)g.off[i+1]);g.off[i+1]+=g.off[i];}
  g.adj.resize(2*g.m); vector<size_t> c(g.off.begin(),g.off.end()-1); for(auto&x:ed){g.adj[c[x.first]++]=x.second;g.adj[c[x.second]++]=x.first;}
  return g; }
static void degeneracy(const Graph&g,vector<int>&ord,int&d){
  int n=g.n; vector<int> deg(n),bin(g.maxDeg+2,0),vert(n),pos(n); for(int v=0;v<n;v++){deg[v]=g.off[v+1]-g.off[v];bin[deg[v]]++;}
  int s=0; for(int i=0;i<=g.maxDeg;i++){int t=bin[i];bin[i]=s;s+=t;} for(int v=0;v<n;v++){pos[v]=bin[deg[v]];vert[pos[v]]=v;bin[deg[v]]++;}
  for(int i=g.maxDeg;i>0;i--)bin[i]=bin[i-1]; bin[0]=0; d=0;
  for(int i=0;i<n;i++){int v=vert[i]; d=max(d,deg[v]); for(size_t k=g.off[v];k<g.off[v+1];k++){int u=g.adj[k]; if(deg[u]>deg[v]){int du=deg[u],pu=pos[u],pw=bin[du],w=vert[pw]; if(u!=w){pos[u]=pw;vert[pu]=w;pos[w]=pu;vert[pw]=u;} bin[du]++;deg[u]--;}}}
  ord=vert; }
static void orient(Graph&g,const string&order){
  vector<int> dord; degeneracy(g,dord,g.degen); int n=g.n; g.ord.resize(n);
  if(order=="degen") g.ord=dord;
  else { iota(g.ord.begin(),g.ord.end(),0);
    if(order=="degree") stable_sort(g.ord.begin(),g.ord.end(),[&](int a,int b){return g.off[a+1]-g.off[a]<g.off[b+1]-g.off[b];});
    else if(order=="revdegree") stable_sort(g.ord.begin(),g.ord.end(),[&](int a,int b){return g.off[a+1]-g.off[a]>g.off[b+1]-g.off[b];});
    else if(order!="id") die("order"); }
  g.pos.resize(n); for(int i=0;i<n;i++)g.pos[g.ord[i]]=i;
  g.loff.assign(n+1,0); g.eoff.assign(n+1,0);
  for(int v=0;v<n;v++)for(size_t k=g.off[v];k<g.off[v+1];k++) (g.pos[g.adj[k]]>g.pos[v]?g.loff:g.eoff)[v+1]++;
  for(int i=0;i<n;i++){g.maxLater=max(g.maxLater,(int)g.loff[i+1]);g.loff[i+1]+=g.loff[i];g.eoff[i+1]+=g.eoff[i];}
  g.later.resize(g.m); g.earlier.resize(g.m); auto a=g.loff,b=g.eoff;
  for(int v=0;v<n;v++)for(size_t k=g.off[v];k<g.off[v+1];k++){int u=g.adj[k]; if(g.pos[u]>g.pos[v])g.later[a[v]++]=u; else g.earlier[b[v]++]=u;}
  for(int v=0;v<n;v++) sort(g.later.begin()+g.loff[v],g.later.begin()+g.loff[v+1],[&](int x,int y){return g.pos[x]<g.pos[y];});
}
// ---------- local subgraph of a root: rows 0..p-1 are P, rows p..p+nx-1 are X ----------
struct Local{ int v=-1,p=0,nx=0,W=0; vector<u64> row; vector<int> id; const u64* r(int i)const{return row.data()+(size_t)i*W;} };
static const int WS[]={1,2,3,4,6,8,12,16,32,64};
static int roundW(int w){for(int x:WS)if(w<=x)return x; die("subproblem too large for this build (p>4096)"); return 0;}
struct Builder{ const Graph&g; vector<int> tag; Builder(const Graph&g):g(g),tag(g.n,-1){}
  void build(int v,Local&L){ L.v=v; L.id.assign(g.later.begin()+g.loff[v],g.later.begin()+g.loff[v+1]); L.p=L.id.size(); L.nx=0; L.row.clear(); if(!L.p){L.W=1;return;}
    L.W=roundW((L.p+63)/64); for(int i=0;i<L.p;i++)tag[L.id[i]]=i;
    L.row.assign((size_t)L.p*L.W,0);
    for(int i=0;i<L.p;i++){int z=L.id[i]; for(size_t k=g.loff[z];k<g.loff[z+1];k++){int j=tag[g.later[k]]; if(j>=0){L.row[(size_t)i*L.W+(j>>6)]|=1ULL<<(j&63); L.row[(size_t)j*L.W+(i>>6)]|=1ULL<<(i&63);}}}
    for(size_t q=g.eoff[v];q<g.eoff[v+1];q++){int x=g.earlier[q]; size_t base=L.row.size(); bool any=false; 
      for(size_t k=g.loff[x];k<g.loff[x+1];k++){int j=tag[g.later[k]]; if(j>=0){ if(!any){any=true;L.row.resize(base+L.W,0);} L.row[base+(j>>6)]|=1ULL<<(j&63);}}
      if(any)L.nx++; }
    for(int i=0;i<L.p;i++)tag[L.id[i]]=-1; } };
// ---------- statistics ------------------------------------------------------------
struct Stats{ u64 cliques=0,configs=0,finger=0,sumsize=0,maxsize=0,divisions=0,maxframes=0,maxbranch=0,tasks=0; 
  void add(const Stats&o){cliques+=o.cliques;configs+=o.configs;finger+=o.finger;sumsize+=o.sumsize;maxsize=max(maxsize,o.maxsize);divisions+=o.divisions;maxframes=max(maxframes,o.maxframes);maxbranch=max(maxbranch,o.maxbranch);tasks+=o.tasks;}
  inline void report(u64 h,u64 sz){cliques++;finger+=mix(h);sumsize+=sz;if(sz>maxsize)maxsize=sz;} };
template<int W> using BS=array<u64,W>;
template<int W> static inline bool none(const BS<W>&a){u64 o=0;for(int i=0;i<W;i++)o|=a[i];return !o;}
template<int W> static inline int cnt(const BS<W>&a){int c=0;for(int i=0;i<W;i++)c+=popcount(a[i]);return c;}
template<int W> static inline int first(const BS<W>&a){for(int i=0;i<W;i++)if(a[i])return i*64+countr_zero(a[i]);return -1;}
template<int W> static inline int inter(const BS<W>&a,const u64*b){int c=0;for(int i=0;i<W;i++)c+=popcount(a[i]&b[i]);return c;}
static bool FIN=false; // --finish 1: rule FINISH (P a clique)
// pivot() returns CLIQUE if FIN, P is a clique and no exclusion is adjacent to all of P
static const int CLIQUE=-2;
// Tomita pivot: argmax |P n N(z)| over P, then X (first maximum wins; stops at a dominating vertex)
template<int W> static inline int pivot(const Local&L,const BS<W>&P,const BS<W>&XP,const u32*xe,int nxe){
  int best=-1,bs=-1,pc=cnt<W>(P); bool all=FIN;
  for(int k=0;k<nxe;k++){int s=inter<W>(P,L.r(xe[k])); if(s>bs){bs=s;best=xe[k]; if(s==pc)return best;}}
  for(int i=0;i<W;i++){u64 b=XP[i]; while(b){int z=i*64+countr_zero(b);b&=b-1;int s=inter<W>(P,L.r(z)); if(s>bs){bs=s;best=z; if(s==pc)return best;}}}
  for(int i=0;i<W;i++){u64 b=P[i]; while(b){int z=i*64+countr_zero(b);b&=b-1;int s=inter<W>(P,L.r(z)); if(s<pc-1)all=false; if(s>bs){bs=s;best=z;} if(bs==pc-1&&!all)return best;}}
  return all?CLIQUE:best; }
template<int W> static inline void finish(const Local&L,const BS<W>&P,u64 h,u32 sz,Stats&S){for(int i=0;i<W;i++){u64 b=P[i];while(b){h+=mix(L.id[i*64+countr_zero(b)]);sz++;b&=b-1;}}S.report(h,sz);}
// ---------- a work item (R,P,X,B), serialisable ------------------------------------
struct Item{ int root=-1; shared_ptr<Local> L; vector<u64> P,XP,B; vector<u32> xe; u64 h=0; u32 sz=0; u32 rem=0;
  size_t bytes()const{return 16+8*(P.size()*3)+4*xe.size();} };
// ---------- the PIR stack machine ---------------------------------------------------
// grain: a configuration with |P|<=LEAF is finished by plain recursion (same rules, no division inside)
static int LEAF=0,SIMLEAF=0;
template<int W> static void ttt(const Local&L,BS<W> P,BS<W> XP,const vector<u32>&xe,u64 h,u32 sz,Stats&S);
template<int W> struct Machine{ vector<u32> lx;
  struct Frame{BS<W> P,XP,B; u32 x0,x1; u64 h; u32 sz;};
  const Local*L=nullptr; shared_ptr<Local> own; vector<Frame> st; vector<u32> xe; Stats*S=nullptr; bool instr=false; u64 lastcost=0;
  // CLOSE or OPEN a configuration whose X-list is xe[x0..x1)
  inline void expand(const BS<W>&P,const BS<W>&XP,u32 x0,u32 x1,u64 h,u32 sz){
    if(LEAF&&cnt<W>(P)<=LEAF){ lx.assign(xe.begin()+x0,xe.begin()+x1); xe.resize(x0); ttt<W>(*L,P,XP,lx,h,sz,*S); return; }
    S->configs++; lastcost=8;
    if(none<W>(P)){ if(x0==x1&&none<W>(XP)) S->report(h,sz); xe.resize(x0); return; }
    lastcost+=(u64)W*(cnt<W>(P)+cnt<W>(XP)+(x1-x0));
    int u=pivot<W>(*L,P,XP,xe.data()+x0,x1-x0); if(u==CLIQUE){finish<W>(*L,P,h,sz,*S);xe.resize(x0);return;} const u64*a=L->r(u);
    Frame f; u64 o=0; for(int i=0;i<W;i++){f.B[i]=P[i]&~a[i];o|=f.B[i];}
    if(!o){xe.resize(x0);return;}
    f.P=P;f.XP=XP;f.x0=x0;f.x1=x1;f.h=h;f.sz=sz; st.push_back(f);
    if(instr){ if(st.size()>S->maxframes)S->maxframes=st.size(); u64 t=0; for(auto&q:st)t+=cnt<W>(q.B); if(t>S->maxbranch)S->maxbranch=t; } }
  void startRoot(const Local&l){ L=&l; st.clear(); xe.resize(l.nx); for(int i=0;i<l.nx;i++)xe[i]=l.p+i; BS<W> P{},X{}; for(int i=0;i<l.p;i++)P[i>>6]|=1ULL<<(i&63); expand(P,X,0,l.nx,mix(l.v),1); }
  void startItem(const Item&t){ own=t.L; L=own.get(); st.clear(); xe=t.xe; Frame f; for(int i=0;i<W;i++){f.P[i]=t.P[i];f.XP[i]=t.XP[i];f.B[i]=t.B[i];} f.x0=0;f.x1=xe.size();f.h=t.h;f.sz=t.sz; st.push_back(f); }
  // STEP: take the least vertex of the branch set of the top item
  inline void step(){
    Frame&f=st.back(); int v=first<W>(f.B); if(v<0){xe.resize(f.x0);st.pop_back();lastcost=1;return;}
    const u64*a=L->r(v); BS<W> cP,cX; u64 op=0; for(int i=0;i<W;i++){cP[i]=f.P[i]&a[i];cX[i]=f.XP[i]&a[i];op|=cP[i];}
    u32 x0=f.x0,x1=f.x1; u64 h=f.h+mix(L->id[v]); u32 sz=f.sz+1; int w=v>>6; u64 bit=1ULL<<(v&63);
    f.B[w]^=bit; f.P[w]^=bit; f.XP[w]|=bit;
    // the frame stays until popped lazily; its xe range must survive below the child's
    u32 c0=xe.size(); for(u32 k=x0;k<x1;k++){u32 x=xe[k]; if(L->r(x)[w]&bit){ if(op){const u64*r=L->r(x);u64 q=0;for(int i=0;i<W;i++)q|=r[i]&cP[i]; if(!q)continue;} xe.push_back(x);} }
    expand(cP,cX,c0,xe.size(),h,sz); }
  size_t pending()const{size_t t=0;for(auto&f:st)t+=cnt<W>(f.B);return t;}
  // DIVIDE: give away the upper half of the branch set of the shallowest divisible item
  bool divide(Item&t){ size_t tot=0; int d=-1; for(size_t i=0;i<st.size();i++){int c=cnt<W>(st[i].B); if(c&&d<0)d=i; tot+=c; if(tot>=2&&d>=0)break;} if(d<0||tot<2) return false;
    Frame&f=st[d]; int c=cnt<W>(f.B), keep=c/2; BS<W> B1{},B2=f.B; for(int k=0;k<keep;k++){int v=first<W>(B2);B2[v>>6]^=1ULL<<(v&63);B1[v>>6]|=1ULL<<(v&63);}
    t.root=L->v; t.P.resize(W);t.XP.resize(W);t.B.resize(W); for(int i=0;i<W;i++){t.P[i]=f.P[i]&~B1[i];t.XP[i]=f.XP[i]|B1[i];t.B[i]=B2[i];} t.xe.assign(xe.begin()+f.x0,xe.begin()+f.x1);t.h=f.h;t.sz=f.sz; f.B=B1; return true; }
  void dump(vector<Item>&out){ for(auto&f:st){ if(none<W>(f.B))continue; Item t; t.root=L->v; t.P.assign(f.P.begin(),f.P.end());t.XP.assign(f.XP.begin(),f.XP.end());t.B.assign(f.B.begin(),f.B.end());t.xe.assign(xe.begin()+f.x0,xe.begin()+f.x1);t.h=f.h;t.sz=f.sz;out.push_back(move(t)); } st.clear(); }
};
#define DISPATCH(w,F) switch(w){case 1:F(1);break;case 2:F(2);break;case 3:F(3);break;case 4:F(4);break;case 6:F(6);break;case 8:F(8);break;case 12:F(12);break;case 16:F(16);break;case 32:F(32);break;default:F(64);}
static void trivialRoot(const Graph&g,int v,Stats&S){ S.configs++; if(g.eoff[v]==g.eoff[v+1])S.report(mix(v),1); }

// ---------- recursive reference -----------------------------------------------------
template<int W> static void ttt(const Local&L,BS<W> P,BS<W> XP,const vector<u32>&xe,u64 h,u32 sz,Stats&S){
  S.configs++; if(none<W>(P)){ if(xe.empty()&&none<W>(XP))S.report(h,sz); return; }
  int u=pivot<W>(L,P,XP,xe.data(),xe.size()); if(u==CLIQUE){finish<W>(L,P,h,sz,S);return;} const u64*a=L.r(u); BS<W> B; for(int i=0;i<W;i++)B[i]=P[i]&~a[i]; vector<u32> cx;
  for(int v;(v=first<W>(B))>=0;){ int w=v>>6;u64 bit=1ULL<<(v&63); B[w]^=bit; const u64*r=L.r(v); BS<W> cP,cX;u64 op=0; for(int i=0;i<W;i++){cP[i]=P[i]&r[i];cX[i]=XP[i]&r[i];op|=cP[i];}
    cx.clear(); for(u32 x:xe) if(L.r(x)[w]&bit){ if(op){u64 q=0;for(int i=0;i<W;i++)q|=L.r(x)[i]&cP[i]; if(!q)continue;} cx.push_back(x);} 
    ttt<W>(L,cP,cX,cx,h+mix(L.id[v]),sz+1,S); P[w]^=bit; XP[w]|=bit; } }
template<int W> static void tttRoot(const Local&L,Stats&S){BS<W> P{},X{};for(int i=0;i<L.p;i++)P[i>>6]|=1ULL<<(i&63);vector<u32> xe(L.nx);iota(xe.begin(),xe.end(),L.p);ttt<W>(L,P,X,xe,mix(L.v),1,S);}
static Stats runTTT(const Graph&g){Stats S;Builder b(g);Local L;for(int v:g.ord){b.build(v,L);if(!L.p){trivialRoot(g,v,S);continue;}
#define F(w) tttRoot<w>(L,S)
  DISPATCH(L.W,F)
#undef F
 }return S;}
#ifdef USE_TBB
// ---------- ParMCE / ParTTT (Das, Sanei-Mehri, Tirthapura) on the same kernel -----------
typedef tbb::enumerable_thread_specific<Stats> TS;
static int CUT=0,CUTX=0; // --cut c: ParTTT runs sequentially once |P|<=c (0: Algorithm 3 as printed); --cutx c: once |P|+|X|<=c (the authors' program: c=100)
template<int W> static void parttt(const Local&L,const BS<W>&P,const BS<W>&XP,const vector<u32>&xe,u64 h,u32 sz,TS&ts){
  Stats&S=ts.local(); if((CUT&&cnt<W>(P)<=CUT)||(CUTX&&cnt<W>(P)+cnt<W>(XP)+(int)xe.size()<=CUTX)){ttt<W>(L,P,XP,xe,h,sz,S);return;}
  S.configs++; if(none<W>(P)){ if(xe.empty()&&none<W>(XP))S.report(h,sz); return; }
  int u=pivot<W>(L,P,XP,xe.data(),xe.size()); if(u==CLIQUE){finish<W>(L,P,h,sz,S);return;} const u64*a=L.r(u); int k=0; vector<int> ext; for(int i=0;i<W;i++){u64 b=P[i]&~a[i];while(b){ext.push_back(i*64+countr_zero(b));b&=b-1;}} k=ext.size(); if(!k)return; S.tasks+=k;
  tbb::parallel_for(0,k,[&](int i){ int v=ext[i]; BS<W> pre{}; for(int j=0;j<i;j++)pre[ext[j]>>6]|=1ULL<<(ext[j]&63);   // ext[1..i-1]
    const u64*r=L.r(v); int w=v>>6;u64 bit=1ULL<<(v&63); BS<W> cP,cX;u64 op=0; for(int q=0;q<W;q++){cP[q]=P[q]&~pre[q]&r[q];cX[q]=(XP[q]|pre[q])&r[q];op|=cP[q];}
    vector<u32> cx; for(u32 x:xe) if(L.r(x)[w]&bit){ if(op){u64 q=0;for(int t=0;t<W;t++)q|=L.r(x)[t]&cP[t]; if(!q)continue;} cx.push_back(x);} 
    parttt<W>(L,cP,cX,cx,h+mix(L.id[v]),sz+1,ts); }); }
template<int W> static void partttRoot(const Local&L,TS&ts){BS<W> P{},X{};for(int i=0;i<L.p;i++)P[i>>6]|=1ULL<<(i&63);vector<u32> xe(L.nx);iota(xe.begin(),xe.end(),L.p);parttt<W>(L,P,X,xe,mix(L.v),1,ts);}
static Stats runParMCE(const Graph&g,int p){ tbb::global_control gc(tbb::global_control::max_allowed_parallelism,p); TS ts; 
  // Builders are per thread (building spawns no task). Local subgraphs come from a per-thread free list,
  // because a thread that waits inside one root may start another.
  struct PT{unique_ptr<Builder> b; vector<unique_ptr<Local>> freeL;}; tbb::enumerable_thread_specific<PT> pts;
  tbb::parallel_for(0,g.n,[&](int i){ int v=g.ord[i]; if(g.loff[v]==g.loff[v+1]){trivialRoot(g,v,ts.local());return;}
    unique_ptr<Local> L; { PT&t=pts.local(); if(!t.b)t.b=make_unique<Builder>(g); if(!t.freeL.empty()){L=move(t.freeL.back());t.freeL.pop_back();}else L=make_unique<Local>(); t.b->build(v,*L); }
#define F(w) partttRoot<w>(*L,ts)
    DISPATCH(L->W,F)
#undef F
    pts.local().freeL.push_back(move(L));
  }); Stats S; for(auto&x:ts)S.add(x); return S; }
#endif
// ---------- multithreaded PIR ---------------------------------------------------------
struct Pool{ mutex mu; condition_variable cv; deque<Item> q; int idle=0,nw=1; bool done=false; alignas(128) atomic<int> hungry{0}; atomic<int> nq{0}; alignas(128) atomic<bool> stop{false}; };
struct RootSrc{ alignas(128) atomic<int> next{0}; char pad[124]; };
template<int W> static void drive(Machine<W>&M,Pool&P,bool divide,u64 budget,u64 base){ Stats&S=*M.S;
  while(!M.st.empty()){ M.step();
    if(divide&&P.hungry.load(memory_order_relaxed)>P.nq.load(memory_order_relaxed)){ Item t; if(M.divide(t)){ if(!M.own||M.own.get()!=M.L){ auto c=make_shared<Local>(*M.L); M.own=c; M.L=c.get(); } t.L=M.own; S.divisions++; {lock_guard<mutex> l(P.mu);P.q.push_back(move(t));P.nq.fetch_add(1);} P.cv.notify_one(); } }
    if(P.stop.load(memory_order_relaxed)) return;
    if(budget&&S.configs-base>=budget){P.stop=true;return;} } }
struct AnyMachines{ Machine<1> m1;Machine<2> m2;Machine<3> m3;Machine<4> m4;Machine<6> m6;Machine<8> m8;Machine<12> m12;Machine<16> m16;Machine<32> m32;Machine<64> m64;
  template<int W> Machine<W>&get(){ if constexpr(W==1)return m1;else if constexpr(W==2)return m2;else if constexpr(W==3)return m3;else if constexpr(W==4)return m4;else if constexpr(W==6)return m6;else if constexpr(W==8)return m8;else if constexpr(W==12)return m12;else if constexpr(W==16)return m16;else if constexpr(W==32)return m32;else return m64; } };
static Stats runPIR(const Graph&g,int p,bool divide,bool instr,vector<Item>*init=nullptr,int firstRoot=0,u64 budget=0,vector<Item>*residual=nullptr,int*rootsLeft=nullptr,double*idleT=nullptr){
  Pool P; P.nw=p; RootSrc R; R.next=firstRoot; if(init)for(auto&t:*init){P.q.push_back(t);P.nq++;} vector<Stats> SS(p); vector<vector<Item>> res(p); vector<double> idle(p,0);
  auto work=[&](int id){ Stats S; AnyMachines A; Builder b(g); Local L; int ri=0,re=0; 
    auto runItem=[&](auto&M){ M.S=&S; M.instr=instr; u64 base=S.configs; drive(M,P,divide,budget?budget/p+1:0,budget?0:base); if(P.stop&&residual)M.dump(res[id]); };
    for(;;){ if(P.stop)break;
      bool got=false; Item t; if(P.nq.load(memory_order_relaxed)>0){lock_guard<mutex> l(P.mu); if(!P.q.empty()){t=move(P.q.front());P.q.pop_front();P.nq--;got=true;}}
      if(got){
#define F(w) {auto&M=A.get<w>(); if(!t.L){t.L=make_shared<Local>();b.build(t.root,*t.L);} M.S=&S; M.startItem(t); runItem(M);}
        int w=(int)t.P.size(); DISPATCH(w,F)
#undef F
        continue; }
      // roots are claimed in blocks that shrink to 1 towards the end (always 1 when checkpointing)
      if(ri>=re){ int i=R.next.load(memory_order_relaxed); if(i<g.n){ int c=(residual||budget)?1:max(1,min(64,(g.n-i)/(64*p))); i=R.next.fetch_add(c); ri=min(i,g.n); re=min(i+c,g.n);} }
      if(ri<re){ int v=g.ord[ri++]; if(g.loff[v]==g.loff[v+1]){trivialRoot(g,v,S);continue;} b.build(v,L);
#define F(w) {auto&M=A.get<w>(); M.S=&S; M.instr=instr; M.own.reset(); M.startRoot(L); runItem(M);}
        DISPATCH(L.W,F)
#undef F
        continue; }
      double t0=now(); unique_lock<mutex> l(P.mu); if(!P.q.empty())continue; P.idle++; P.hungry++; if(P.idle==P.nw){P.done=true;P.cv.notify_all();P.hungry--;break;}
      P.cv.wait_for(l,chrono::milliseconds(50),[&]{return P.done||!P.q.empty()||P.stop;}); while(!P.done&&P.q.empty()&&!P.stop)P.cv.wait_for(l,chrono::milliseconds(50)); P.idle--; P.hungry--; idle[id]+=now()-t0; if(P.done||P.stop)break; }
    SS[id]=S; };
  vector<thread> th; for(int i=1;i<p;i++)th.emplace_back(work,i); work(0); for(auto&t:th)t.join();
  Stats S; for(auto&x:SS)S.add(x); if(residual){for(auto&x:res)for(auto&t:x)residual->push_back(t); for(auto&t:P.q)residual->push_back(t);} if(rootsLeft)*rootsLeft=min(R.next.load(),g.n); if(idleT){*idleT=0;for(double x:idle)*idleT+=x;} return S; }
// ---------- eager / breadth-first pools (space experiment) ------------------------------
struct PeakInfo{u64 peak=0; bool aborted=false;};
template<int W> static void eagerRoot(const Local&L,Stats&S,bool bfs,u64 cap,PeakInfo&pk){ struct C{BS<W> P,XP;vector<u32> xe;u64 h;u32 sz;}; deque<C> q; C r; r.P={};r.XP={};for(int i=0;i<L.p;i++)r.P[i>>6]|=1ULL<<(i&63); r.xe.resize(L.nx);iota(r.xe.begin(),r.xe.end(),L.p);r.h=mix(L.v);r.sz=1;q.push_back(r);
  while(!q.empty()){ if(q.size()>pk.peak)pk.peak=q.size(); if(q.size()>cap){pk.aborted=true;return;} C c; if(bfs){c=move(q.front());q.pop_front();}else{c=move(q.back());q.pop_back();} S.configs++;
    if(none<W>(c.P)){ if(c.xe.empty()&&none<W>(c.XP))S.report(c.h,c.sz); continue; }
    const u64*a=L.r(pivot<W>(L,c.P,c.XP,c.xe.data(),c.xe.size())); BS<W> B; for(int i=0;i<W;i++)B[i]=c.P[i]&~a[i];
    for(int v;(v=first<W>(B))>=0;){int w=v>>6;u64 bit=1ULL<<(v&63);B[w]^=bit;const u64*rr=L.r(v);C d;u64 op=0;for(int i=0;i<W;i++){d.P[i]=c.P[i]&rr[i];d.XP[i]=c.XP[i]&rr[i];op|=d.P[i];} for(u32 x:c.xe)if(L.r(x)[w]&bit){ if(op){u64 z=0;for(int i=0;i<W;i++)z|=L.r(x)[i]&d.P[i]; if(!z)continue;} d.xe.push_back(x);} d.h=c.h+mix(L.id[v]);d.sz=c.sz+1;q.push_back(move(d)); c.P[w]^=bit;c.XP[w]|=bit;} } }
static Stats runEager(const Graph&g,bool bfs,u64 cap,PeakInfo&pk){Stats S;Builder b(g);Local L;for(int v:g.ord){b.build(v,L);if(!L.p){trivialRoot(g,v,S);continue;}
#define F(w) eagerRoot<w>(L,S,bfs,cap,pk)
  DISPATCH(L.W,F)
#undef F
  if(pk.aborted)break;}return S;}
// ---------- discrete-event simulation of p virtual workers ------------------------------
// Virtual cost of a configuration: 8 + W*(|P|+|X|) (word operations of the pivot scan).
struct IMachine{virtual ~IMachine(){} virtual bool busy()=0;virtual u64 step()=0;virtual bool divide(Item&)=0;virtual shared_ptr<Local> share()=0;};
template<int W> struct SM:IMachine{Machine<W> M; bool busy()override{return !M.st.empty();} u64 step()override{size_t d=M.st.size();M.step();u64 c=M.lastcost; if(SIMLEAF&&M.st.size()>d&&cnt<W>(M.st.back().P)<=SIMLEAF){size_t e=M.st.size();while(M.st.size()>=e){M.step();c+=M.lastcost;}} return c;} bool divide(Item&t)override{return M.divide(t);} shared_ptr<Local> share()override{ if(!M.own||M.own.get()!=M.L){auto c=make_shared<Local>(*M.L);M.own=c;M.L=c.get();} return M.own;} };
static void runSim(const Graph&g,int p,bool divide,u64 lat,Stats&S,u64&total,u64&makespan,u64&maxRoot){
  Builder b(g); int next=0; total=0; makespan=0; maxRoot=0; vector<unique_ptr<IMachine>> M(p); vector<u64> clk(p,0); vector<char> wait(p,0); vector<int> waiting; 
  typedef pair<u64,int> E; priority_queue<E,vector<E>,greater<E>> pq; for(int i=0;i<p;i++)pq.push({0,i});
  while(!pq.empty()){ auto [t,i]=pq.top(); pq.pop(); 
    if(M[i]&&M[i]->busy()){ u64 c=M[i]->step(); total+=c; u64 tt=t+c; 
      if(divide&&!waiting.empty()){ Item it; if(M[i]->divide(it)){ it.L=M[i]->share(); S.divisions++; int j=waiting.back();waiting.pop_back(); 
#define F(w) {auto x=make_unique<SM<w>>();x->M.S=&S;x->M.startItem(it);M[j]=move(x);}
          int w=it.P.size(); DISPATCH(w,F)
#undef F
          tt+=lat; pq.push({tt+lat,j}); } }
      pq.push({tt,i}); makespan=max(makespan,tt); continue; }
    if(next<g.n){ int v=g.ord[next++]; auto L=make_shared<Local>(); b.build(v,*L); u64 c=8+(L->p+L->nx)*(u64)L->W; if(!L->p){trivialRoot(g,v,S);M[i].reset();c=8;}
      else{
#define F(w) {auto x=make_unique<SM<w>>();x->M.S=&S;x->M.own=L;x->M.startRoot(*L);c+=x->M.lastcost;M[i]=move(x);}
        DISPATCH(L->W,F)
#undef F
      } total+=c; pq.push({t+c,i}); makespan=max(makespan,t+c); continue; }
    M[i].reset(); waiting.push_back(i); } }
// ---------- item (de)serialisation -------------------------------------------------------
static void put(string&s,const void*p,size_t n){s.append((const char*)p,n);} 
static void enc(string&s,const Item&t){u32 hd[4]={(u32)t.root,(u32)t.P.size(),(u32)t.xe.size(),t.sz};put(s,hd,16);put(s,&t.h,8);put(s,t.P.data(),8*t.P.size());put(s,t.XP.data(),8*t.P.size());put(s,t.B.data(),8*t.P.size());put(s,t.xe.data(),4*t.xe.size());}
static void dec(const char*&p,Item&t){u32 hd[4];memcpy(hd,p,16);p+=16;memcpy(&t.h,p,8);p+=8;t.root=hd[0];t.sz=hd[3];t.P.resize(hd[1]);t.XP.resize(hd[1]);t.B.resize(hd[1]);t.xe.resize(hd[2]);memcpy(t.P.data(),p,8*hd[1]);p+=8*hd[1];memcpy(t.XP.data(),p,8*hd[1]);p+=8*hd[1];memcpy(t.B.data(),p,8*hd[1]);p+=8*hd[1];memcpy(t.xe.data(),p,4*hd[2]);p+=4*hd[2];}
// ---------- shared-nothing execution: leases ----------------------------------------------
// A lease is either a range of roots or a list of items; a worker evaluates it for at most q
// configurations and answers (statistics, residual items, first unprocessed root). The coordinator
// commits an answer in one step, in one thread: the statistics go to A and the residual work to the pool W.
//
// Coordinator failure. (W, leased items, A) is saved as one file every --save seconds, between two commits.
//   A leased item is saved as pending. What was committed after the last save is lost from A and from W
//   together, so a resumed coordinator computes it again and counts it once.
// Worker failure. A worker that disconnects, or that has not answered --timeout seconds after its lease was
//   sent, loses the lease, which is issued again. Every lease has a fresh (run, seq) number, and an answer is
//   committed only if it carries the number of the lease its sender still holds: a late, repeated or
//   previous-run answer is discarded. A lease that timed out gets twice the time at its next issue, so a
//   timeout that is too short costs work but cannot stop the run from ending.
struct Lease{ int r0=0,r1=0; vector<Item> items; int tries=0; };
struct LeaseId{ u64 run=0,seq=0; bool operator==(const LeaseId&o)const{return run==o.run&&seq==o.seq;} };
static const u64 BYE=0,REJECT=~0ULL; // seq values that are not leases
static const char WIRE[9]="PIRWIRE1",STATE[9]="PIRSTAT1";
static bool wr(int fd,const void*p,size_t n){const char*c=(const char*)p;while(n){ssize_t k=send(fd,c,n,MSG_NOSIGNAL);if(k<=0){if(k<0&&errno==EINTR)continue;return false;}c+=k;n-=k;}return true;}
static bool rd(int fd,void*p,size_t n){char*c=(char*)p;while(n){ssize_t k=read(fd,c,n);if(k<=0){if(k<0&&errno==EINTR)continue;return false;}c+=k;n-=k;}return true;}
static string frame(const string&s){string r;u64 n=s.size();put(r,&n,8);return r+=s;}
static bool sendMsg(int fd,const string&s){string f=frame(s);return wr(fd,f.data(),f.size());}
static bool recvMsg(int fd,string&s){u64 n;if(!rd(fd,&n,8))return false;s.resize(n);return rd(fd,&s[0],n);}
static void encLease(string&s,const Lease&l){u32 h[3]={(u32)l.r0,(u32)l.r1,(u32)l.items.size()};put(s,h,12);for(auto&t:l.items)enc(s,t);}
static Lease decLease(const char*&p){Lease l;u32 h[3];memcpy(h,p,12);p+=12;l.r0=h[0];l.r1=h[1];l.items.resize(h[2]);for(auto&t:l.items)dec(p,t);return l;}
// Items name vertices by position, so both sides, and both runs of a resumed computation, need the same graph and order.
static u64 graphId(const Graph&g){u64 h=mix(g.n)^mix(g.m+1);for(int v:g.ord)h=mix(h^(u64)v);for(size_t x:g.loff)h=mix(h^x);for(int v:g.later)h=mix(h^(u64)v);return h;}
static string hello(u64 gid){string s(WIRE,8);u64 z=sizeof(Stats);put(s,&gid,8);put(s,&z,8);return s;}

// ---------- worker ---------------------------------------------------------------------------
// Fault injection for the tests: dieafter/hangafter k: crash / freeze at the k-th lease; hangfor s: thaw after s
// seconds (0: never); hangpart: freeze in the middle of sending the answer; replay: send every answer twice and the
// previous connection's answer first on a new connection.
struct Inject{ int dieafter=0,hangafter=0,hangpart=0,replay=0; double hangfor=0; long got=0,served=0; string last; };
enum Served{LOST,FINISHED,REJECTED};
static Served serve(const Graph&g,int fd,u64 q,Inject&J){ Builder b(g); Local L; AnyMachines A; map<int,shared_ptr<Local>> cache; string m;
  auto hang=[&]{ if(J.hangfor>0)usleep((useconds_t)(J.hangfor*1e6)); else for(;;)pause(); };
  if(J.replay&&!J.last.empty()&&!sendMsg(fd,J.last))return LOST;
  while(recvMsg(fd,m)){ LeaseId id; memcpy(&id,m.data(),sizeof id); if(id.seq==BYE)return FINISHED; if(id.seq==REJECT)return REJECTED;
    const char*mp=m.data()+sizeof id; Lease l=decLease(mp); Stats S; Lease out; out.r0=l.r0; out.r1=l.r1;
    bool hangs=J.hangafter&&++J.got==J.hangafter; if(hangs&&!J.hangpart)hang();
    auto go=[&](auto&M){while(!M.st.empty()){M.step(); if(S.configs>=q){M.dump(out.items);return;}}};
    size_t i=0; for(;i<l.items.size()&&S.configs<q;i++){Item&t=l.items[i]; auto&c=cache[t.root]; if(!c){ if(cache.size()>64){cache.clear();} auto n=make_shared<Local>();b.build(t.root,*n);cache[t.root]=n;} t.L=cache[t.root];
#define F(w) {auto&M=A.get<w>();M.S=&S;M.startItem(t);go(M);}
      int w=t.P.size(); DISPATCH(w,F)
#undef F
    } for(;i<l.items.size();i++)out.items.push_back(l.items[i]);
    for(;out.r0<out.r1&&S.configs<q;out.r0++){int v=g.ord[out.r0];b.build(v,L);if(!L.p){trivialRoot(g,v,S);continue;}
#define F(w) {auto&M=A.get<w>();M.S=&S;M.own.reset();M.startRoot(L);go(M);}
      DISPATCH(L.W,F)
#undef F
    }
    string r; put(r,&id,sizeof id); put(r,&S,sizeof S); encLease(r,out);
    if(hangs&&J.hangpart){string f=frame(r);size_t h=f.size()/2;if(!wr(fd,f.data(),h))return LOST;hang();if(!wr(fd,f.data()+h,f.size()-h))return LOST;}
    else if(!sendMsg(fd,r))return LOST;
    if(J.replay){J.last=r;if(!sendMsg(fd,r))return LOST;}
    if(J.dieafter&&++J.served>=J.dieafter)_exit(137); }
  return LOST; }

// ---------- coordinator ------------------------------------------------------------------------
struct FT{ string state; bool resume=false; double save=10,timeout=60,wait=60,grace=60; // seconds
  long crashCommit=0,crashSave=0; int crashStage=0; };  // fault injection: SIGKILL itself after k commits / in the k-th save (1 half written, 2 before the rename, 3 after it)
struct Coord{ const Graph&g; u64 q; int p; FT ft; bool tcp; int ls=-1; int kills=0,hangs=0;
  enum St{HELLO,IDLE,BUSY,SUSPECT,GONE};
  struct Wk{int fd=-1; pid_t pid=0; St st=IDLE; Lease l; LeaseId id; double deadline=0; string in,out; size_t sent=0; u64 gen=0;}; // gen: tells a new connection from an old one with the same descriptor
 
  deque<Lease> pool; deque<Wk> w; Stats S; u64 gid=0,run=0,seq=0,done=0;
  u64 leases=0,bytes=0,reissued=0,maxpool=0,crashes=0,hung=0,late=0,stale=0,saves=0,saveErr=0,stateBytes=0,joined=0; int resumed=0; u64 resumedCommits=0,gens=0; double tSave=0,tWait=0,maxSave=0;
  Coord(const Graph&g,int p,u64 q,const FT&ft,bool tcp):g(g),q(q),p(p),ft(ft),tcp(tcp){
    if(tcp||!ft.state.empty())gid=graphId(g);
    FILE*f=fopen("/dev/urandom","rb"); if(!f||fread(&run,8,1,f)!=1)die("urandom"); fclose(f); }
  // ----- saved state: magic, length, checksum, then graph, number of commits, A, and the pool with the leased work first
  static u64 checksum(const char*p,size_t n){u64 h=n;for(size_t i=0;i<n;i+=8){u64 x=0;memcpy(&x,p+i,min<size_t>(8,n-i));h=mix(h^x);}return h;}
  string encState()const{ string b; u64 z=sizeof(Stats),k=pool.size(); for(auto&x:w)k+=x.st==BUSY; put(b,&gid,8);put(b,&z,8);put(b,&done,8);put(b,&S,sizeof S);put(b,&k,8);
    for(auto&x:w)if(x.st==BUSY)encLease(b,x.l); for(auto&l:pool)encLease(b,l);
    string s(STATE,8); u64 h[2]={b.size(),checksum(b.data(),b.size())}; put(s,h,16); return s+=b; }
  // The new state is complete on disk before it takes the name of the old one: a crash at any point leaves one of the two.
  bool save(){ double t=now(); string s=encState(); char host[128]="";gethostname(host,127); string tmp=ft.state+"."+host+"."+to_string(getpid())+".tmp"; saves++; bool inj=(long)saves==ft.crashSave;
    auto crash=[&](int stage){if(inj&&ft.crashStage==stage)kill(getpid(),SIGKILL);};
    int fd=open(tmp.c_str(),O_CREAT|O_TRUNC|O_WRONLY|O_CLOEXEC,0644); bool ok=fd>=0;
    size_t i=0; while(ok&&i<s.size()){size_t n=s.size()-i; if(inj&&ft.crashStage==1){if(i)crash(1);n=s.size()/2;} ssize_t k=write(fd,s.data()+i,n); if(k<0){if(errno==EINTR)continue;ok=false;}else i+=k;}
    if(fd>=0){ok=ok&&fsync(fd)==0; ok=close(fd)==0&&ok;} crash(2);
    ok=ok&&rename(tmp.c_str(),ft.state.c_str())==0; crash(3);
    if(ok){size_t j=ft.state.rfind('/');string d=j==string::npos?".":ft.state.substr(0,j+1);int dd=open(d.c_str(),O_RDONLY|O_DIRECTORY|O_CLOEXEC);if(dd>=0){fsync(dd);close(dd);}}
    else {saveErr++;fprintf(stderr,"warning: cannot save the state to %s: %s (the previous one is kept)\n",ft.state.c_str(),strerror(errno));unlink(tmp.c_str());}
    stateBytes=max<u64>(stateBytes,s.size()); double dt=now()-t; tSave+=dt; maxSave=max(maxSave,dt); return ok; }
  void loadState(){ FILE*f=fopen(ft.state.c_str(),"rb"); if(!f)die("cannot open "+ft.state); string s; char c[65536]; size_t k; while((k=fread(c,1,sizeof c,f))>0)s.append(c,k); fclose(f);
    u64 h[2]; if(s.size()<24||memcmp(s.data(),STATE,8))die(ft.state+" is not a saved state"); memcpy(h,s.data()+8,16);
    if(h[0]!=s.size()-24||h[1]!=checksum(s.data()+24,s.size()-24))die(ft.state+" is damaged");
    const char*p=s.data()+24; u64 a[3],n; memcpy(a,p,24);p+=24; if(a[0]!=gid)die(ft.state+" belongs to another graph or vertex order"); if(a[1]!=sizeof S)die(ft.state+" was written by another version");
    done=a[2]; memcpy(&S,p,sizeof S);p+=sizeof S; memcpy(&n,p,8);p+=8; pool.clear(); for(u64 i=0;i<n;i++)pool.push_back(decLease(p)); resumed=1; resumedCommits=done; }
  // ----- connections
  void spawn(Wk&k){ int sv[2]; if(socketpair(AF_UNIX,SOCK_STREAM,0,sv))die("socketpair"); pid_t me=getpid(),c=fork(); if(c<0)die("fork");
    if(!c){ prctl(PR_SET_PDEATHSIG,SIGKILL); if(getppid()!=me)_exit(1); close(sv[0]); for(auto&x:w)if(x.fd>=0)close(x.fd); Inject J; serve(g,sv[1],q,J); _exit(0); }
    close(sv[1]); k=Wk(); k.gen=++gens; k.fd=sv[0]; k.pid=c; fcntl(k.fd,F_SETFL,O_NONBLOCK); joined++; }
  // the worker holding this connection is lost: nothing it sent is used unless it was already committed
  void drop(Wk&k){ if(k.st==BUSY){pool.push_front(move(k.l));reissued++;} close(k.fd); k.fd=-1; k.st=GONE; if(!tcp){kill(k.pid,SIGKILL);waitpid(k.pid,0,0);spawn(k);} }
  void flush(Wk&k){ while(k.sent<k.out.size()){ssize_t n=send(k.fd,k.out.data()+k.sent,k.out.size()-k.sent,MSG_NOSIGNAL|MSG_DONTWAIT); if(n<0){if(errno==EINTR)continue; if(errno!=EAGAIN&&errno!=EWOULDBLOCK){crashes++;drop(k);} return;} k.sent+=n;} k.out.clear();k.sent=0; }
  void note(Wk&k,u64 what){string s;LeaseId i{run,what};put(s,&i,sizeof i);k.out+=frame(s);flush(k);}
  void issue(Wk&k){ k.l=move(pool.front());pool.pop_front(); k.id={run,++seq}; string m;put(m,&k.id,sizeof k.id);encLease(m,k.l); bytes+=m.size()+8; leases++; k.st=BUSY; k.deadline=ft.timeout>0?now()+ft.timeout*(double)(1ULL<<min(k.l.tries,30)):1e300; k.out+=frame(m); pid_t pid=k.pid; flush(k);
    if(!tcp&&k.st==BUSY){ if(kills>0&&leases%7==3){kill(pid,SIGKILL);kills--;} else if(hangs>0&&leases%7==5){kill(pid,SIGSTOP);hangs--;} } }
  // one complete message from k
  void message(Wk&k,const char*p,size_t n){
    if(k.st==HELLO){ string h=hello(gid); if(n==h.size()&&!memcmp(p,h.data(),n)){k.st=IDLE;joined++;} else {fprintf(stderr,"warning: refused a worker with another graph, order or version\n");note(k,REJECT);if(k.st!=GONE)drop(k);} return; }
    LeaseId id; if(n<sizeof id+sizeof(Stats)+12){crashes++;drop(k);return;} memcpy(&id,p,sizeof id); bytes+=n+8;
    if(!(id==k.id)||k.st==IDLE){stale++;return;}                 // answer to a lease this connection does not hold
    if(k.st==SUSPECT){late++;k.st=IDLE;return;}                  // its lease was given to someone else: discard, but the worker is back
    p+=sizeof id; Stats x;memcpy(&x,p,sizeof x);p+=sizeof x; Lease o=decLease(p);
    S.add(x); done++; k.st=IDLE; k.l=Lease();
    // residual roots and residual items go back as separate leases; items are spread so idle workers get them
    if(o.r0<o.r1){Lease a;a.r0=o.r0;a.r1=o.r1;pool.push_back(a);} for(auto&t:o.items){Lease a;a.items.push_back(move(t));pool.push_front(move(a));} if(pool.size()>maxpool)maxpool=pool.size();
    if((long)done==ft.crashCommit)kill(getpid(),SIGKILL); }
  void readable(Wk&k){ bool eof=false; char c[65536]; for(;;){ssize_t n=recv(k.fd,c,sizeof c,MSG_DONTWAIT); if(n>0){k.in.append(c,n);if(k.st==HELLO)break;continue;} if(n<0&&errno==EINTR)continue; eof=n==0||(errno!=EAGAIN&&errno!=EWOULDBLOCK); break;}
    u64 gen=k.gen; size_t i=0; while(k.in.size()-i>=8){u64 n;memcpy(&n,k.in.data()+i,8); if(k.st==HELLO&&n>64){drop(k);return;} if(k.in.size()-i-8<n)break; message(k,k.in.data()+i+8,n); if(k.gen!=gen||k.st==GONE)return; i+=8+n;}
    k.in.erase(0,i); if(eof){if(k.st!=HELLO)crashes++;drop(k);} }
  static void tune(int fd){ int one=1,idle=15,iv=5,ct=6; setsockopt(fd,IPPROTO_TCP,TCP_NODELAY,&one,sizeof one); setsockopt(fd,SOL_SOCKET,SO_KEEPALIVE,&one,sizeof one); setsockopt(fd,IPPROTO_TCP,TCP_KEEPIDLE,&idle,sizeof idle); setsockopt(fd,IPPROTO_TCP,TCP_KEEPINTVL,&iv,sizeof iv); setsockopt(fd,IPPROTO_TCP,TCP_KEEPCNT,&ct,sizeof ct); }
  void listenOn(int port){ ls=socket(AF_INET,SOCK_STREAM|SOCK_CLOEXEC|SOCK_NONBLOCK,0); if(ls<0)die("socket"); int one=1; setsockopt(ls,SOL_SOCKET,SO_REUSEADDR,&one,sizeof one);
    sockaddr_in a{}; a.sin_family=AF_INET; a.sin_addr.s_addr=INADDR_ANY; a.sin_port=htons(port); if(::bind(ls,(sockaddr*)&a,sizeof a))die("bind"); if(listen(ls,p+8))die("listen"); }
  int count(St s)const{int c=0;for(auto&k:w)c+=k.st==s;return c;}
  // ----- the run
  void start(int chunk){ bool have=!ft.state.empty()&&access(ft.state.c_str(),F_OK)==0;
    if(have&&!ft.resume)die(ft.state+" exists: continue it with --resume 1, or remove it");
    if(have)loadState(); else for(int i=0;i<g.n;i+=chunk){Lease l;l.r0=i;l.r1=min(g.n,i+chunk);pool.push_back(l);}
    maxpool=pool.size(); if(!ft.state.empty()&&!have&&!save())die("cannot write the state file"); }
  Stats go(){ double t0=now(),lastSave=t0,useful=t0; bool started=!tcp; u64 saved=done; const bool st=!ft.state.empty(); if(!tcp&&!pool.empty()){w.resize(p);for(auto&k:w)spawn(k);}
    for(;;){
      if(!started&&(count(IDLE)>=(resumed?1:p)||(count(IDLE)&&now()-t0>=ft.wait))){started=true;tWait=now()-t0;}
      if(started)for(auto&k:w)if(k.st==IDLE&&!pool.empty())issue(k);
      int busy=count(BUSY); if(!busy&&pool.empty())break;
      if(st&&done!=saved&&now()-lastSave>=ft.save){ if(save())saved=done; lastSave=now(); }
      double t=now(); if(busy||count(IDLE)||!started)useful=t; else if(t-useful>=ft.grace){ if(st)save(); die(st?"no worker left; the state is saved, continue with --resume 1":"all workers lost with work remaining"); }
      // sleep until a message, a deadline, the next save, or the end of a waiting period
      double next=t+3600; for(auto&k:w)if(k.st==BUSY||k.st==HELLO)next=min(next,k.deadline); if(st&&done!=saved)next=min(next,lastSave+ft.save); if(!started&&count(IDLE))next=min(next,t0+ft.wait); if(started&&!busy)next=count(IDLE)?t:min(next,useful+ft.grace);
      vector<pollfd> pf; for(auto&k:w)pf.push_back({k.fd,(short)(POLLIN|(k.out.empty()?0:POLLOUT)),0}); if(ls>=0)pf.push_back({ls,POLLIN,0});
      poll(pf.data(),pf.size(),(int)min(3.6e6,max(0.0,(next-t)*1000+1)));
      // answers that have arrived are taken before any deadline is checked, so a coordinator that was itself stopped does not suspect everyone
      size_t nw=w.size(); for(size_t j=0;j<nw;j++){Wk&k=w[j]; if(pf[j].revents&POLLOUT){u64 gen=k.gen;flush(k);if(k.gen!=gen||k.st==GONE)continue;} if(pf[j].revents&(POLLIN|POLLHUP|POLLERR|POLLNVAL))readable(k);}
      t=now(); for(auto&k:w){ if(k.st==BUSY&&t>=k.deadline){ hung++; k.l.tries++; if(!tcp)drop(k); else {pool.push_front(move(k.l));k.l=Lease();reissued++;k.st=SUSPECT;} } else if(k.st==HELLO&&t>=k.deadline)drop(k); }
      if(tcp)w.erase(remove_if(w.begin(),w.end(),[](const Wk&k){return k.st==GONE;}),w.end());
      if(ls>=0&&pf.back().revents)for(;;){int fd=accept4(ls,0,0,SOCK_CLOEXEC|SOCK_NONBLOCK);if(fd<0)break;tune(fd);Wk k;k.gen=++gens;k.fd=fd;k.st=HELLO;k.deadline=now()+30;w.push_back(move(k));}
    }
    if(st&&(done!=saved))save();                                 // the answer is on disk before it is printed
    for(auto&k:w){ if(tcp){if(k.st!=HELLO)note(k,BYE);if(k.fd>=0)close(k.fd);} else {close(k.fd);waitpid(k.pid,0,0);} } if(ls>=0)close(ls);
    S.divisions=done; return S; }
  string json()const{ char b[1024]; snprintf(b,1024,",\"leases\":%lu,\"bytes\":%lu,\"reissued\":%lu,\"maxpool\":%lu,\"crashes\":%lu,\"hung\":%lu,\"late\":%lu,\"stale\":%lu,\"joined\":%lu,\"t_wait\":%.4f,\"resumed\":%d,\"resumed_commits\":%lu,\"saves\":%lu,\"save_errors\":%lu,\"state_bytes\":%lu,\"t_save\":%.4f,\"t_save_max\":%.4f",leases,bytes,reissued,maxpool,crashes,hung,late,stale,joined,tWait,resumed,resumedCommits,saves,saveErr,stateBytes,tSave,maxSave); return b; }
};
// A TCP worker. When the connection is lost it drops the lease and connects again, for at most `again` seconds:
// the coordinator may be restarting.
static int runWorkerTCP(const Graph&g,const string&host,int port,u64 q,Inject J,double again){
  sockaddr_in a{}; a.sin_family=AF_INET; a.sin_port=htons(port); hostent* he=gethostbyname(host.c_str()); if(!he)die("gethostbyname "+host); memcpy(&a.sin_addr,he->h_addr,he->h_length);
  const string h=hello(graphId(g)); double since=now();
  for(;;){ int fd=socket(AF_INET,SOCK_STREAM,0); if(fd<0)die("socket");
    if(connect(fd,(sockaddr*)&a,sizeof a)){close(fd); if(now()-since>=again)die("no coordinator at "+host); usleep(100000); continue;}
    Coord::tune(fd); unsigned ut=60000; setsockopt(fd,IPPROTO_TCP,TCP_USER_TIMEOUT,&ut,sizeof ut);
    Served r=sendMsg(fd,h)?serve(g,fd,q,J):LOST; close(fd);
    if(r==FINISHED)return 0; if(r==REJECTED)die("the coordinator has another graph, order or version");
    since=now(); usleep(100000); } }

int main(int argc,char**argv){
  map<string,string> o; string file,algo="pir"; for(int i=1;i<argc;i++){string a=argv[i]; if(a.rfind("--",0)==0&&i+1<argc){o[a.substr(2)]=argv[++i];}else if(file.empty())file=a;else algo=a;}
  auto get=[&](const char*k,long d){return o.count(k)?atol(o[k].c_str()):d;}; string order=o.count("order")?o["order"]:"degen"; int p=get("threads",1);
  FIN=get("finish",0); LEAF=get("instr",0)?0:get("leaf",32); if(algo=="sim"){SIMLEAF=LEAF;LEAF=0;} double t0=now(); Graph g=load(file); double t1=now(); orient(g,order); double t2=now(); Stats S; string extra; char buf[512]; double idle=0;
  if(algo=="ttt")S=runTTT(g); else if(algo=="pir"||algo=="root"){S=runPIR(g,p,algo=="pir",get("instr",0),nullptr,0,0,nullptr,nullptr,&idle); snprintf(buf,512,",\"idle\":%.4f",idle);extra=buf;}
#ifdef USE_TBB
  else if(algo=="parmce"){CUT=get("cut",0);CUTX=get("cutx",0);S=runParMCE(g,p);}
#endif
  else if(algo=="eager"||algo=="bfs"){PeakInfo pk;S=runEager(g,algo=="bfs",get("cap",5000000),pk);snprintf(buf,512,",\"peak\":%lu,\"aborted\":%d",pk.peak,(int)pk.aborted);extra=buf;}
  else if(algo=="sim"){u64 tot,mk,mr;runSim(g,p,get("divide",1),get("lat",2000),S,tot,mk,mr);snprintf(buf,512,",\"total\":%lu,\"makespan\":%lu,\"eff\":%.5f",tot,mk,(double)tot/(p*(double)mk));extra=buf;}
  else if(algo=="dist"||algo=="coord"){ bool tcp=algo=="coord"; auto sec=[&](const char*k,double d){return o.count(k)?atof(o[k].c_str()):d;}; FT ft; ft.state=o.count("state")?o["state"]:""; ft.resume=get("resume",0);
    ft.save=sec("save",ft.save); ft.timeout=sec("timeout",ft.timeout); ft.wait=sec("wait",ft.wait); ft.grace=sec("grace",ft.grace); ft.crashCommit=get("crashcommit",0); ft.crashSave=get("crashsave",0); ft.crashStage=get("crashstage",2);
    Coord C(g,tcp?(int)get("workers",p):p,get("quantum",1000000),ft,tcp); C.kills=get("kill",0); C.hangs=get("hang",0); if(tcp)C.listenOn((int)get("port",9000));
    C.start((int)get("chunk",max(1L,(long)g.n/64))); S=C.go(); extra=(tcp?",\"workers\":"+to_string(C.p):string())+C.json(); }
  else if(algo=="worker"){ Inject J; J.dieafter=get("dieafter",0); J.hangafter=get("hangafter",0); J.hangpart=get("hangpart",0); J.hangfor=o.count("hangfor")?atof(o["hangfor"].c_str()):0; J.replay=get("replay",0);
    _exit(runWorkerTCP(g,o.count("host")?o["host"]:string("127.0.0.1"),(int)get("port",9000),get("quantum",1000000),J,o.count("reconnect")?atof(o["reconnect"].c_str()):60)); }
  else if(algo=="ckpt"){vector<Item> res;int left=0;S=runPIR(g,p,true,false,nullptr,0,get("budget",1000000),&res,&left);string s;put(s,&S,sizeof S);u32 h[2]={(u32)left,(u32)res.size()};put(s,h,8);for(auto&t:res)enc(s,t);FILE*f=fopen(o["file"].c_str(),"wb");fwrite(s.data(),1,s.size(),f);fclose(f);snprintf(buf,512,",\"items\":%zu,\"ckpt_bytes\":%zu,\"roots_done\":%d",res.size(),s.size(),left);extra=buf;}
  else if(algo=="resume"){FILE*f=fopen(o["file"].c_str(),"rb");fseek(f,0,SEEK_END);size_t z=ftell(f);rewind(f);string s(z,0);if(fread(&s[0],1,z,f)!=z)die("ckpt");fclose(f);Stats S0;memcpy(&S0,s.data(),sizeof S0);u32 h[2];memcpy(h,s.data()+sizeof S0,8);vector<Item> it(h[1]);const char*q=s.data()+sizeof S0+8;for(auto&t:it)dec(q,t);S=runPIR(g,p,true,false,&it,h[0]);S.add(S0);}
  else die("algo"); double t3=now(); rusage ru; getrusage(RUSAGE_SELF,&ru); if(FILE*f=fopen("/proc/self/status","r")){char l[256];long kb;while(fgets(l,256,f))if(sscanf(l,"VmHWM: %ld",&kb)==1)ru.ru_maxrss=kb;fclose(f);}
  string nm=file.substr(file.find_last_of('/')+1);
  printf("{\"graph\":\"%s\",\"algo\":\"%s\",\"order\":\"%s\",\"threads\":%d,\"n\":%d,\"m\":%zu,\"degen\":%d,\"maxlater\":%d,\"maxdeg\":%d,\"cliques\":%lu,\"finger\":\"%016lx\",\"omega\":%lu,\"avgsize\":%.3f,\"configs\":%lu,\"divisions\":%lu,\"tasks\":%lu,\"maxframes\":%lu,\"maxbranch\":%lu,\"t_load\":%.4f,\"t_order\":%.4f,\"t_enum\":%.4f,\"rss_mb\":%.1f%s}\n",nm.c_str(),algo.c_str(),order.c_str(),p,g.n,g.m,g.degen,g.maxLater,g.maxDeg,S.cliques,S.finger,S.maxsize,S.cliques?(double)S.sumsize/S.cliques:0.0,S.configs,S.divisions,S.tasks,S.maxframes,S.maxbranch,t1-t0,t2-t1,t3-t2,ru.ru_maxrss/1024.0,extra.c_str()); fflush(stdout); _exit(0); }
