import networkx as nx, random, subprocess, json, sys
# usage: test.py [FILE]   FILE: one JSON line per run
rec=open(sys.argv[1],'w') if len(sys.argv)>1 else None
def save(it,a,r,c,mx):
    if rec: rec.write(json.dumps(dict(graph=it,n=n,p=p,args=' '.join(a),cliques=r['cliques'],omega=r['omega'],configs=r['configs'],finger=r['finger'],ref_cliques=c,ref_omega=mx))+'\n')
random.seed(1); bad=0; N=0
def run(*a): return json.loads(subprocess.run(['./pir','/tmp/t.g',*a],capture_output=True,text=True).stdout)
def mixs(G): return None
for it in range(300):
    n=random.randint(2,70); p=random.choice([.1,.3,.5,.7,.9]) if n<40 else random.choice([.1,.3,.5]); G=nx.gnp_random_graph(n,p,seed=it)
    open('/tmp/t.g','w').write(f"{n} {G.number_of_edges()}\n"+''.join(f"{a} {b}\n" for a,b in G.edges()))
    ref=list(nx.find_cliques(G)); c=len(ref); mx=max(map(len,ref)); fs=set()
    for a in [('ttt',),('pir',),('pir','--threads','3'),('root','--threads','2'),('parmce','--threads','3'),('parmce','--threads','3','--cut','8'),('parmce','--threads','3','--cutx','12'),('pir','--threads','8'),('pir','--leaf','0'),('pir','--threads','4','--leaf','6'),('pir','--threads','8','--leaf','0'),('sim','--threads','5','--leaf','0'),('eager',),('bfs',),('sim','--threads','5','--lat','3'),('dist','--threads','2','--quantum','20','--chunk','5','--kill','2')]:
        for o in ('degen','degree','id') if a[0] in('ttt','pir') else ('degen',):
            r=run(*a,'--order',o); fs.add(r['finger']); N+=1; save(it,a+('--order',o),r,c,mx)
            if r['cliques']!=c or r['omega']!=mx: bad+=1; print('BAD',it,a,o,r,c)
            if o=='degen' and a[0]!='dist': fs.add(('cfg',r['configs']))
    run('ckpt','--threads','2','--budget','15','--file','/tmp/c'); r=run('resume','--threads','3','--file','/tmp/c'); fs.add(r['finger']); fs.add(('cfg',r['configs'])); save(it,('ckpt+resume',),r,c,mx)
    if len(fs)!=2: bad+=1; print('MISMATCH',it,fs)
print('runs',N,'bad',bad)
