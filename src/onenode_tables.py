#!/usr/bin/env python3
"""Jobs 5479, 5482, 5485, 5494, 5496 in results/cluster_constantine -> tab_dist2.tex, tab_chunk.tex, tab_fail.tex, tab_state.tex, the times of
tab_order.tex (written before by tables.py) and the numbers quoted with them. Usage: onenode_tables.py OUTPUT_FOLDER"""
import collections as c,csv,json,os,re,statistics as st,sys
O=sys.argv[1]; D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','results','cluster_constantine','')
load=lambda f:[json.loads(l) for l in open(D+f+'.jsonl')]; m=st.median; cv=lambda x:100*st.stdev(x)/st.mean(x)
sec=lambda x:f"{x:.3f}" if x<1 else f"{x:.2f}"
NM=dict(youtube='com-YouTube',egoTwitter='ego-Twitter',keller4='keller4',slashdot='soc-Slashdot',webGoogle='web-Google',DSJC500_5='DSJC500\\_5',G600_05='$G(600,0.5)$'); NM['p_hat300-2']='p\\_hat300-2'
def w(f,s): open(os.path.join(O,f),'w').write(s+'\\bottomrule\\end{tabular}')
base=lambda g:g.replace('.pir','')
# two workers (5482)
d=c.defaultdict(list); ids=c.defaultdict(set)
for r in load('job5482_two_workers'): a=r['args'].split(); x=r['r']; g=base(x['graph']); d[g,'t' if a[0]=='pir' else a[-1]].append(x); ids[g].add((x['cliques'],x['finger'],x['configs']))
assert all(len(v)==1 for v in ids.values()) and all(len(v)==10 for v in d.values())
T=lambda g,k:m(x['t_enum'] for x in d[g,k]); s='\\begin{tabular}{@{}lrrrrrr@{}}\\toprule & 2 threads & \\multicolumn{2}{c}{2 processes, killed} & processes & & kB\\\\\\cmidrule(lr){3-4} graph & & 0 & 3 & / threads & leases & sent\\\\\\midrule\n'
for g in ('youtube','egoTwitter','keller4','p_hat300-2'):
    z=d[g,'0'][0]; s+=f"{NM[g]} & {sec(T(g,'t'))} & {sec(T(g,'0'))} & {sec(T(g,'3'))} & {T(g,'0')/T(g,'t'):.2f} & {z['leases']} & {z['bytes']/1000:.0f}\\\\\n"
w('tab_dist2.tex',s)
# lease size (5485)
d=c.defaultdict(list); ids=c.defaultdict(set)
for r in load('job5485_lease_size'): x=r['r']; g=base(x['graph']); d[g,r['chunk']].append(x['t_enum']); ids[g].add((x['cliques'],x['finger'],x['configs']))
assert all(len(v)==1 for v in ids.values()); C=(1,4,16,64,256,0); print('lease size repetitions',{k:len(v) for k,v in d.items()})
s='\\begin{tabular}{@{}lrrrrrr@{}}\\toprule & \\multicolumn{6}{c}{roots per lease}\\\\\\cmidrule(l){2-7} graph & 1 & 4 & 16 & 64 & 256 & $n/64$\\\\\\midrule\n'
for g in ('slashdot','webGoogle','youtube','egoTwitter','DSJC500_5'):
    b=min(C,key=lambda k:m(d[g,k])); s+=NM[g]+''.join(' & '+('\\textbf{%s}' if k==b else '%s')%sec(m(d[g,k])) for k in C)+'\\\\\n'
w('tab_chunk.tex',s)
# spread, grain, checkpoints, failures (5479)
R=load('job5479_spread_grain_ckpt_failures'); assert all(r['exact'] for r in R); E=c.defaultdict(list)
for r in R: E[r['exp']].append(r)
G=c.defaultdict(list)
for r in E['time']: G[base(r['graph']),r['threads'],r['leaf']].append(r['t_enum'])
gs=sorted({k[0] for k in G}); L=(0,8,16,32,64,128,256); M=lambda g,l:m(G[g,16,l]); big=[g for g in gs if M(g,32)>.1]
for n,S in (('> 0.1 s',big),('all',gs)):
    print(n,len(S),'max cv % 16 threads, 1 thread',round(max(cv(G[g,16,32]) for g in S),1),round(max(cv(G[g,1,32]) for g in S),1))
    for l in L: a=max(S,key=lambda g:M(g,l)/min(M(g,k) for k in L)); print('  grain',l,'worst over best tried %.3f'%(M(a,l)/min(M(a,k) for k in L)),a)
P={r['Graph']:float(r['Time_s']) for r in csv.DictReader(open(D+'results.csv')) if (r['Algorithm'],r['Workers'])==('PIR','16')}
print('10 repetitions over earlier median of 3, > 0.1 s',sorted(round(M(g,32)/P[g],3) for g in big if g in P))
F=c.defaultdict(list); K=c.defaultdict(list)
for r in E['ckpt_full']: F[r['graph']].append(r['t_enum'])
for r in E['ckpt_resume']: K[r['graph'],r['frac']].append(r)
x={k:m(r['t_ckpt']+r['t_enum'] for r in v)-m(F[k[0]]) for k,v in K.items()}
for k in sorted(x): print('checkpoint',k,'full %.3f extra %.3f s = %.1f%%'%(m(F[k[0]]),x[k],100*x[k]/m(F[k[0]])))
print('largest file, items',max(r['bytes_saved'] for r in E['ckpt_resume']),max(r['items_saved'] for r in E['ckpt_resume']))
d=c.defaultdict(list)
for r in E['failures']: d[base(r['graph']),r['period'] or 0].append(r)
s='\\begin{tabular}{@{}lrrrr@{}}\\toprule graph & a kill every & workers killed & time (s) & slowdown\\\\\\midrule\n'
for g,Q in (('DSJC500_5',(0,.5,.25,.1)),('G600_05',(0,2,1,.5,.25,.1))):
    for i,p in enumerate(Q):
        v=d[g,p]; t=m(r['t_enum'] for r in v); t0=m(r['t_enum'] for r in d[g,0]); assert len(v)==10
        s+=f"{'' if i else NM[g]} & {f'{p:g}~s' if p else 'never'} & {m(r['kills'] for r in v):.0f} & {t:.2f} & {f'{100*(t/t0-1):.1f}'+chr(92)+'%' if p else '--'}\\\\\n"
    if g=='DSJC500_5': s+='\\midrule\n'
w('tab_fail.tex',s)
# saved coordinator state and recovery (5494, src/ft_state_sweep.py)
d=c.defaultdict(list)
for r in csv.DictReader(open(D+'job5494_coordinator_recovery.csv')): assert r['exact']=='True' and r['save_errors']=='0'; d[r['graph'],r['experiment'],r['setting']].append(r)
assert all(len(v)==5 for v in d.values()); F=lambda g,e,k,f:m(float(r[f]) for r in d[g,e,k]); big='gnp:700:0.5:1'
s='\\begin{tabular}{@{}lrrrr@{}}\\toprule state saved & saves & time per save (ms) & time (s) & slowdown\\\\\\midrule\n'
for k,l in (('off','never'),('10','every 10~s'),('1','every 1~s'),('0.1','every 0.1~s'),('0','after every round of commits')):
    n=F(big,'save',k,'saves'); t=F(big,'save',k,'t_enum')
    s+=f"{l} & {n:.0f} & {'--' if k=='off' else '%.0f'%m(1000*float(r['t_save'])/float(r['saves']) for r in d[big,'save',k])} & {t:.1f} & {'--' if k=='off' else '%.1f'%(100*(t/F(big,'save','off','t_enum')-1))+chr(92)+'%'}\\\\\n"
w('tab_state.tex',s)
for g in sorted({k[0] for k in d}):
    print('state',g,'%.3f s'%F(g,'save','off','t_enum'),'slowdown %',{k:round(100*(F(g,'save',k,'t_enum')/F(g,'save','off','t_enum')-1),1) for k in ('10','1','0.1','0')},'largest state',max(int(r['state_bytes']) for q in d if q[0]==g for r in d[q]))
    print('  undisturbed %.1f s; killed at'%F(g,'coord','none','wall'),{k:(round(F(g,'coord',k,'recovery'),2),[round(float(r['recovery']),2) for r in d[g,'coord',k]]) for k in ('0.25','0.5','0.75')},'every',round(F(g,'period','run/3','period'),1),'s:',F(g,'period','run/3','crashes'),'crashes',round(F(g,'period','run/3','recovery'),2),'s; frozen',round(F(g,'frozen','2','recovery'),2),{r['hung'] for r in d[g,'frozen','2']})
# vertex order (5496)
d=c.defaultdict(list)
for r in load('job5496_vertex_order'):
    if r['exp']=='order' and r['rc']==0: d[r['graph'],r['args'].split()[-1]].append(r['r'])
LB={'degeneracy':'degen','degree, ascending':'degree','vertex number':'id','degree, descending':'revdegree'}
INV={v:k for k,v in {**NM,'emailEnron':'email-Enron','p_hat1000-1':'p\\_hat1000-1'}.items()}; out=[]; g=None
for l in open(os.path.join(O,'tab_order.tex')):
    a=l.split(' & ')
    if len(a)==7 and a[1].strip() in LB:
        g=INV.get(a[0].strip(),g); v=d.get((g,LB[a[1].strip()]))
        if v: assert len(v)==3 and a[2]==str(v[0]['maxlater']) and re.sub(r'\\,','',a[3])==str(v[0]['configs']),l; a[4]=sec(m(r['t_enum'] for r in v))
        else: assert a[4]=='--',l
        l=' & '.join(a)
    out.append(l)
open(os.path.join(O,'tab_order.tex'),'w').write(''.join(out))
