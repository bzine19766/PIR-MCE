import gzip,os,re,sys,glob,itertools
"""Converts public graph files to the format of pir.cpp. The input and output folders E and O are set below; edit them first."""
E='/home/claude/ext/'; O='/home/claude/pir/graphs/'
def w(name,n,ed):
    s=set((min(a,b),max(a,b)) for a,b in ed if a!=b)
    ids=sorted(set(x for e in s for x in e)) if n is None else None
    if ids is not None:
        mp={x:i for i,x in enumerate(ids)}; s=set((mp[a],mp[b]) for a,b in s); n=len(ids)
    with open(O+name,'w') as f:
        f.write(f"{n} {len(s)}\n"); f.writelines(f"{a} {b}\n" for a,b in sorted(s))
    print(name,n,len(s),flush=True)
def jlg(path):
    with gzip.open(path,'rt') as f:
        f.readline()
        for l in f:
            if l.strip():
                a,b=l.split(',')[:2]; yield int(a),int(b)
def ws(path,skip=0):
    with open(path) as f:
        for i,l in enumerate(f):
            if i<skip or l[0] in '#%': continue
            t=re.split('[ ,\t]+',l.strip())
            if len(t)>=2: yield int(t[0]),int(t[1])
S=E+'SNAPDatasets.jl/data/'
for nm,p in dict(facebook='facebook-combined/facebook-combined',caCondMat='ca-condmat/ca-condmat-cc1',caAstroPh='ca-astroph/astro-ph-cc1',asCaida='as-caida/as-caida20071105',emailEnron='email-enron/email-enron',citHepTh='arxiv_cit/arxiv-cit-hep-th',citHepPh='arxiv_cit/arxiv-cit-hep-ph',slashdot='soc-slashdot0902/soc-slashdot0902-undirected',egoTwitter='ego-twitter/ego-twitter-undirected',amazon0302='amazon0302/amazon0302',webGoogle='web-google/web-google-i32').items():
    w(nm,None,jlg(S+p+'.jlg'))
w('dblp',None,ws(E+'HBBMC/dataset/dblp.clean')); w('youtube',None,ws(E+'HBBMC/dataset/youtube.clean'))
w('blogCatalog',None,ws(glob.glob(E+'OpenNE/data/blogCatalog/*adjlist*')[0])) if 0 else None
D=E+'max-weight-clique-instances/DIMACS/weighted/'
for k in 'brock200_1 brock200_2 brock200_3 brock200_4 brock400_2 c-fat500-5 hamming6-4 hamming8-4 johnson8-4-4 johnson16-2-4 keller4 MANN_a9 p_hat300-1 p_hat300-2 p_hat500-1 p_hat700-1 p_hat1000-1 p_hat1500-1 san200_0.7_1 san400_0.5_1 sanr200_0.7 sanr400_0.5 DSJC500_5 DSJC1000_5'.split():
    n=None;ed=[]
    for l in open(D+k+'.clq'):
        t=l.split()
        if l[0]=='p': n=int(t[2])
        elif l[0]=='e': ed.append((int(t[1])-1,int(t[2])-1))
    w(k,n,ed)
# Keller graph of dimension 4 (full), AND graph m=12, Moon-Moser
V=list(itertools.product(range(4),repeat=4))
w('kellerG4',256,[(i,j) for i in range(256) for j in range(i) if sum(a!=b for a,b in zip(V[i],V[j]))>=2 and any((a-b)%4==2 for a,b in zip(V[i],V[j]))])
for m in (10,12): w(f'and{m}',2**m-1,[(a-1,b-1) for a in range(1,2**m) for b in range(1,a) if a&b==0])
for k in (12,14): w(f'moonmoser{3*k}',3*k,[(a,b) for a in range(3*k) for b in range(a) if a//3!=b//3])
