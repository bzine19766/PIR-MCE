#!/usr/bin/env python3
"""Exactness of the shared-nothing mode when the coordinator or the workers fail.
Every run must give the count, the fingerprint and the number of configurations of an undisturbed
multithreaded run. Usage: test_faults.py [--pir ./pir] [--rounds 8] [--jobs 4]
"""
import argparse, json, os, random, signal, socket, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from collections import Counter

ap=argparse.ArgumentParser(); ap.add_argument("--pir",default="./pir"); ap.add_argument("--rounds",type=int,default=8); ap.add_argument("--jobs",type=int,default=4)
a=ap.parse_args(); PIR=os.path.abspath(a.pir); TMP=tempfile.mkdtemp(prefix="pirft")
KEY=("cliques","finger","configs","omega")
seen=Counter(); bad=[]

def graph(seed,n,p):
    r=random.Random(seed); f=f"{TMP}/g{seed}_{n}"
    e=[(i,j) for i in range(n) for j in range(i) if r.random()<p]
    with open(f,"w") as h: h.write(f"{n} {len(e)}\n"+"".join(f"{u} {v}\n" for u,v in e))
    return f
def popen(*x): return subprocess.Popen([PIR,*map(str,x)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
def done(p,t=60):
    try: o,e=p.communicate(timeout=t)
    except subprocess.TimeoutExpired: p.kill(); p.communicate(); raise RuntimeError("did not end: "+" ".join(p.args))
    return p.returncode,o,e
def ok(p):
    c,o,e=done(p)
    if c: raise RuntimeError(f"exit {c}: {' '.join(p.args)}: {e}")
    return json.loads(o)
def ref(g): return ok(popen(g,"pir"))
def same(r,f): 
    d=[(k,r[k],f[k]) for k in KEY if r[k]!=f[k]]
    if d: raise RuntimeError(f"WRONG {d}: {r}")
def free():
    with socket.socket() as s: s.bind(("",0)); return s.getsockname()[1]
def need(c,m):
    if not c: raise RuntimeError("scenario did not happen: "+m)

# ----- coordinator failures
def after_commits(i):                      # dies after the k-th commit, several times over
    r=random.Random(i); g=graph(i,90,.7); f=ref(g); st=f"{TMP}/c{i}"; n=0
    while True:
        p=popen(g,"dist","--threads",3,"--quantum",300,"--chunk",5,"--state",st,"--resume",1,"--save",r.choice([0,0,.002]),"--crashcommit",r.randint(1,40) if not n else 0) if n<1 else \
          popen(g,"dist","--threads",r.randint(1,4),"--quantum",r.choice([100,300]),"--state",st,"--resume",1,"--save",0,"--kill",r.randint(0,2))
        if n in (1,2): time.sleep(r.random()*.05); p.send_signal(signal.SIGKILL)
        c,o,e=done(p); n+=1
        if c==0: same(json.loads(o),f); need(n>1,"no crash"); return
        need(c==-9,f"exit {c} {e}"); seen["coordinator killed"]+=1
def in_save(i):                            # dies inside the k-th save: half written, before and after the rename
    r=random.Random(i); g=graph(100+i,90,.7); f=ref(g); st=f"{TMP}/s{i}"; stage=1+i%3; k=r.randint(2,30)
    c,_,e=done(popen(g,"dist","--threads",3,"--quantum",300,"--chunk",5,"--state",st,"--save",0,"--crashsave",k,"--crashstage",stage)); need(c==-9,f"exit {c} {e}")
    x=ok(popen(g,"dist","--threads",2,"--state",st,"--resume",1)); same(x,f); need(x["resumed"]==1,"not resumed"); seen[f"killed in save, stage {stage}"]+=1
    y=ok(popen(g,"dist","--threads",2,"--state",st,"--resume",1)); same(y,f); need(y["leases"]==0,"a finished run was repeated")
def random_kill(i):                        # SIGKILL from outside at a random moment of a run of about 1 s, repeatedly
    r=random.Random(i); g=graph(200+i%2,230,.6); f=ref(g); st=f"{TMP}/r{i}"; kills=0
    while True:
        p=popen(g,"dist","--threads",2,"--quantum",20000,"--chunk",3,"--state",st,"--resume",1,"--save",r.choice([0,.01,.1]))
        if kills<4:
            try: p.wait(r.uniform(.02,.5))
            except subprocess.TimeoutExpired: p.kill()
        c,o,e=done(p)
        if c==0: same(json.loads(o),f); need(kills,"no kill"); return
        need(c==-9,f"exit {c} {e}"); kills+=1; seen["coordinator killed at a random time"]+=1
# ----- worker failures
def frozen_local(i):                       # dist: SIGSTOP and SIGKILL
    g=graph(300+i,90,.7); f=ref(g); x=ok(popen(g,"dist","--threads",3,"--quantum",300,"--chunk",5,"--hang",3,"--kill",2,"--timeout",.3)); same(x,f)
    need(x["hung"]>=3 and x["crashes"]>=2,str(x)); seen["frozen local worker"]+=x["hung"]
def tcp(g,port,inj,coord,workers=3,env=()):
    W=[popen(g,"worker","--port",port,"--quantum",300,"--reconnect",10,*(inj if k==0 else ())) for k in range(workers)]
    return popen(g,"coord","--workers",workers,"--port",port,"--chunk",5,"--wait",5,*coord),W
def finish(W):
    for w in W: w.send_signal(signal.SIGCONT); w.kill(); w.communicate()
def late(i):                               # TCP: freezes before or in the middle of an answer, thaws, answers late
    g=graph(400+i,130,.75); f=ref(g); inj=["--hangafter",2,"--hangfor",.3,"--hangpart",i%2,"--replay",i//2%2]
    c,W=tcp(g,free(),inj,["--timeout",.15]); 
    try: x=ok(c); same(x,f); need(x["hung"]>=1 and x["late"]>=1,str(x)); seen["late answer refused"]+=x["late"]; seen["repeated answer refused"]+=x["stale"]
    finally: finish(W)
def never(i):                              # TCP: freezes for ever, in the middle of an answer or before it; another one crashes
    g=graph(500+i,90,.7); f=ref(g); port=free(); c,W=tcp(g,port,["--hangafter",2,"--hangpart",i%2],["--timeout",.3]); W.append(popen(g,"worker","--port",port,"--quantum",300,"--dieafter",2))
    try: x=ok(c); same(x,f); need(x["hung"]>=1,str(x)); seen["frozen TCP worker"]+=x["hung"]
    finally: finish(W)
def both(i):                               # TCP: the coordinator is killed and restarted, workers reconnect and replay old answers
    r=random.Random(i); g=graph(600+i,110,.75); f=ref(g); st=f"{TMP}/b{i}"; port=free(); opt=["--state",st,"--resume",1,"--save",.02,"--timeout",.3]
    c,W=tcp(g,port,["--replay",1,"--hangafter",5,"--hangfor",.5],opt)
    try:
        for _ in range(2):
            try: c.wait(r.uniform(.1,.5))
            except subprocess.TimeoutExpired: c.kill()
            k,o,e=done(c)
            if k==0: break
            need(k==-9,f"exit {k} {e}"); seen["TCP coordinator killed"]+=1; c=popen(g,"coord","--workers",3,"--port",port,"--chunk",5,"--wait",5,*opt)
        x=json.loads(o) if k==0 else ok(c); same(x,f); seen["repeated answer refused"]+=x["stale"]
    finally: finish(W)
def short_timeout(i):                      # a timeout far below the time of a lease must not stop the run
    g=graph(700+i,110,.75); f=ref(g); c,W=tcp(g,free(),[],["--timeout",.0001])
    try: x=ok(c); same(x,f); need(x["hung"]>0,str(x)); seen["needless timeout"]+=x["hung"]
    finally: finish(W)
# ----- refusals
def refusals(i):
    g=graph(800,40,.5); h=graph(801,40,.5); st=f"{TMP}/x"; f=ref(g); same(ok(popen(g,"dist","--threads",2,"--state",st)),f)
    def no(w,*x): c,o,e=done(popen(*x)); need(c==1 and w in e,f"{w}: {c} {o} {e}"); seen["refused: "+w]+=1
    no("exists",g,"dist","--state",st); no("another graph",h,"dist","--state",st,"--resume",1); no("another graph",g,"dist","--state",st,"--resume",1,"--order","degree")
    b=bytearray(open(st,"rb").read()); b[40]^=1; open(st+"d","wb").write(b); no("damaged",g,"dist","--state",st+"d","--resume",1)
    open(st+"t","wb").write(b[:len(b)//2]); no("damaged",g,"dist","--state",st+"t","--resume",1); no("cannot write",g,"dist","--state","/nonexistent/x")
    port=free(); c=popen(g,"coord","--workers",1,"--port",port); no("another graph",h,"worker","--port",port); w=popen(g,"worker","--port",port); same(ok(c),f); ok2=done(w); need(ok2[0]==0,str(ok2))
    # all workers lost: the coordinator saves, stops, and the run can be continued
    g=graph(802,110,.75); f=ref(g); st+="g"; port=free(); w=popen(g,"worker","--port",port,"--quantum",300,"--dieafter",5); no("no worker left",g,"coord","--workers",1,"--port",port,"--state",st,"--grace",.5); done(w)
    x=ok(popen(g,"dist","--threads",2,"--state",st,"--resume",1)); same(x,f); need(x["resumed"]==1,"not resumed")

T=[(refusals,0)]+[(t,i) for i in range(a.rounds) for t in (after_commits,in_save,in_save,random_kill,frozen_local,late,never,both,short_timeout)]
T=[(t,i if t is not in_save else 2*i+(n%2)) for n,(t,i) in enumerate(T)]
def one(x):
    try: x[0](x[1]); return None
    except Exception as e: return f"{x[0].__name__}({x[1]}): {e}"
t0=time.time()
with ThreadPoolExecutor(a.jobs) as ex: bad=[b for b in ex.map(one,T) if b]
for k,v in sorted(seen.items()): print(f"{v:6d}  {k}")
print("\n".join(bad)); print(f"scenarios {len(T)} bad {len(bad)} time {time.time()-t0:.0f}s"); sys.exit(bool(bad))
