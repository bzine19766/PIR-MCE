#!/usr/bin/env python3
"""Run the whole campaign; one JSON line per run in results/runs.jsonl.
usage: campaign.py [--threads 1,2,4,...] [--reps 3] [--part all|time|space|sim|dist]"""
import argparse,json,os,subprocess,random
A=argparse.ArgumentParser(); A.add_argument('--threads',default='1,2'); A.add_argument('--reps',type=int,default=3); A.add_argument('--part',default='all'); A.add_argument('--out',default='results/runs.jsonl'); a=A.parse_args()
T=[int(x) for x in a.threads.split(',')]; P=max(T)
SPARSE='caAstroPh emailEnron citHepTh slashdot dblp webGoogle youtube egoTwitter'.split()
DENSE='MANN_a9 brock200_4 keller4 johnson16-2-4 and12 moonmoser42 p_hat1000-1 sanr400_0.5 hamming8-4 p_hat300-2 DSJC500_5 kellerG4'.split()
out=open(a.out,'a')
def run(part,g,*args,rep=0,tmo=900):
    cmd=['./pir','graphs/'+g,*map(str,args)]
    try: r=json.loads(subprocess.run(cmd,capture_output=True,text=True,timeout=tmo).stdout)
    except subprocess.TimeoutExpired: r={'graph':g,'timeout':tmo}
    except Exception as e: r={'graph':g,'error':str(e)}
    r.update(part=part,args=' '.join(map(str,args)),rep=rep); out.write(json.dumps(r)+'\n'); out.flush()
want=lambda p:a.part in('all',p)
if want('time'):
    for g in SPARSE+DENSE:
        for rep in range(a.reps):
            js=[('ttt',)]
            for t in T: js+= [('pir','--threads',t),('parmce','--threads',t)]
            js+=[('root','--threads',P),('pir','--threads',P,'--leaf',0)]+[('parmce','--threads',P,'--cut',c) for c in (16,32,64,128)]
            random.Random(rep).shuffle(js)
            for j in js: run('time',g,*j,rep=rep)
        print('time',g,flush=True)
if want('authors'):   # the cut-off of the program released by Das et al.: tasks only while |P|+|X|>100
    for g in SPARSE+DENSE:
        for rep in range(a.reps):
            js=[('pir','--threads',P),('parmce','--threads',P,'--cutx',100)]; random.Random(rep).shuffle(js)
            for j in js: run('authors',g,*j,rep=rep)
        print('authors',g,flush=True)
if want('space'):
    for g in SPARSE+[x for x in DENSE if x not in('kellerG4','DSJC500_5')]:
        run('space',g,'pir','--instr',1); run('space',g,'eager'); run('space',g,'bfs','--cap',3000000)
        print('space',g,flush=True)
if want('order'):
    for g in 'emailEnron slashdot youtube egoTwitter p_hat1000-1 keller4'.split():
        for o in ('degen','degree','id','revdegree'):
            run('order',g,'pir','--order',o,'--threads',P,tmo=200)
            for d in (0,1): run('order',g,'sim','--threads',64,'--order',o,'--divide',d,tmo=300)
        print('order',g,flush=True)
if want('sim'):
    for g in 'slashdot youtube egoTwitter p_hat300-2 keller4 webGoogle moonmoser42'.split():
        for w in (1,2,4,8,16,32,64,128):
            for d in (0,1): run('sim',g,'sim','--threads',w,'--divide',d)
        print('sim',g,flush=True)
if want('dist'):
    for g in 'youtube egoTwitter keller4 p_hat300-2'.split():
        for t in (1,2):
            for k in (0,3): 
                for rep in range(a.reps): run('dist',g,'dist','--threads',t,'--kill',k,'--quantum',1000000,rep=rep)
        for b in (200000,2000000,10000000):
            for t,u in ((1,2),(2,1),(2,2)):
                run('ckpt',g,'ckpt','--threads',t,'--budget',b,'--file','/tmp/ck.bin'); run('ckpt',g,'resume','--threads',u,'--file','/tmp/ck.bin')
        print('dist',g,flush=True)
