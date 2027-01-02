#!/usr/bin/env python3
"""Cost of saving the coordinator's state, and of recovering from a dead coordinator or a frozen worker.
One node, `dist` mode. Per graph, `reps` rounds; each round runs every setting once, so drift of the machine
is spread over the settings. Every run is checked against a multithreaded run (count, fingerprint, configurations).
  save    : --save 10, 1, 0.1 seconds and after every round of commits (0), against no saved state (off)
  coord   : the coordinator and all workers die (SIGKILL) at a fraction of the run; it is restarted at once.
            recovery = wall time of both runs - wall time of an undisturbed run with the same --save
  period  : the coordinator dies every `period` seconds until the run ends; saved every period/5 seconds, because
            a run whose saves are further apart than its crashes never advances
  frozen  : one worker is stopped (SIGSTOP) while it holds a lease; --timeout seconds later it is replaced
Usage: ft_state_sweep.py --pir ./pir --threads 16 --reps 5 --dir $HOME/pir/state --out ft_state.csv G1 G2 gnp:700:0.5:1
--dir decides what is measured: put it where a real run would keep its state (the shared filesystem).
gnp:n:p:seed generates a random graph, for runs long enough to be interrupted.
"""
import argparse, csv, json, os, random, statistics as st, subprocess, time

ap=argparse.ArgumentParser(); ap.add_argument("--pir",default="./pir"); ap.add_argument("--threads",type=int,default=16); ap.add_argument("--reps",type=int,default=5)
ap.add_argument("--dir",default="."); ap.add_argument("--out",default="ft_state.csv"); ap.add_argument("--saves",default="10,1,0.1,0"); ap.add_argument("--fractions",default="0.25,0.5,0.75")
ap.add_argument("--crash-save",default="1",help="--save used in the crash experiments"); ap.add_argument("--period",type=float,default=0,help="seconds between crashes; 0 = a third of the run")
ap.add_argument("--timeout",default="2"); ap.add_argument("--quantum",default="1000000"); ap.add_argument("graphs",nargs="+"); a=ap.parse_args()
PIR=os.path.abspath(a.pir); os.makedirs(a.dir,exist_ok=True); STATE=os.path.join(a.dir,f"pir_state_{os.getpid()}")

def path(g):
    if not g.startswith("gnp:"): return g
    _,n,p,s=g.split(":"); n=int(n); f=os.path.join(a.dir,g.replace(":","_")); r=random.Random(int(s))
    if not os.path.exists(f):
        e=[f"{i} {j}\n" for i in range(n) for j in range(i) if r.random()<float(p)]
        with open(f,"w") as h: h.write(f"{n} {len(e)}\n"+"".join(e))
    return f
def clean():
    if os.path.exists(STATE): os.unlink(STATE)
def run(g,*x,after=None):
    """wall seconds and the result; result None if it was killed `after` seconds from its start"""
    t=time.time(); p=subprocess.Popen([PIR,g,"dist","--threads",str(a.threads),"--quantum",a.quantum,*map(str,x)],stdout=subprocess.PIPE,text=True)
    try: o,_=p.communicate(timeout=after)
    except subprocess.TimeoutExpired: p.kill(); o,_=p.communicate()
    return time.time()-t,(json.loads(o) if p.returncode==0 else None)

rows=[]
for g in a.graphs:
    name=os.path.basename(g); g=path(g); full=json.loads(subprocess.run([PIR,g,"pir","--threads",str(a.threads)],capture_output=True,text=True,check=True).stdout)
    def add(exp,setting,rep,wall,r,**kw):
        rows.append(dict(graph=name,experiment=exp,setting=setting,rep=rep,threads=a.threads,wall=round(wall,4),t_enum=r["t_enum"],
            exact=all(r[k]==full[k] for k in ("cliques","finger","configs")),leases=r["leases"],hung=r["hung"],saves=r["saves"],save_errors=r["save_errors"],t_save=r["t_save"],t_save_max=r["t_save_max"],state_bytes=r["state_bytes"],maxpool=r["maxpool"],**kw))
    for rep in range(a.reps):
        sets=["off"]+a.saves.split(","); random.shuffle(sets)
        for s in sets:
            clean(); w,r=run(g,*([] if s=="off" else ["--state",STATE,"--save",s])); add("save",s,rep,w,r)
        clean(); S=["--state",STATE,"--resume",1,"--save",a.crash_save]; base,r=run(g,*S); add("coord","none",rep,base,r,crashes=0)
        lead=base-r["t_enum"]                                      # starting the program and reading the graph
        for f in a.fractions.split(","):
            clean(); w1,r=run(g,*S,after=lead+float(f)*(base-lead)); w2,c=0,0
            if r is None: w2,r=run(g,*S); c=1
            add("coord",f,rep,w1+w2,r,crashes=c,recovery=round(w1+w2-base,4),resumed=r["resumed"])
        clean(); T=a.period or lead+(base-lead)/3; w=0; c=0; P=S[:-1]+[round(T/5,3)]
        while True:
            x,r=run(g,*P,after=T if c<50 else None); w+=x
            if r: break
            c+=1
        add("period",a.period or "run/3",rep,w,r,crashes=c,period=round(T,3),recovery=round(w-base,4))
        w0,r=run(g,"--timeout",a.timeout); add("frozen","none",rep,w0,r); w,r=run(g,"--timeout",a.timeout,"--hang",1); add("frozen",a.timeout,rep,w,r,recovery=round(w-w0,4))
    clean()
    def med(e,s,k): v=[r[k] for r in rows if (r["graph"],r["experiment"],r["setting"])==(name,e,s) and r.get(k) is not None]; return st.median(v) if v else float("nan")
    off=med("save","off","t_enum"); print(f"{name}: {off:.3f}s without a saved state, all exact: {all(r['exact'] for r in rows if r['graph']==name)}")
    for s in a.saves.split(","): print(f"  save {s:>4}: {100*(med('save',s,'t_enum')/off-1):+6.2f}%  {med('save',s,'saves'):.0f} saves, {1000*med('save',s,'t_save'):.1f} ms in all, largest state {med('save',s,'state_bytes'):.0f} B")
    for f in a.fractions.split(","): print(f"  coordinator killed at {f}: +{med('coord',f,'recovery'):.3f}s on {med('coord','none','wall'):.3f}s")
    for s in {r['setting'] for r in rows if r['graph']==name and r['experiment']=='period'}: print(f"  coordinator killed every {s} ({med('period',s,'period'):.2f}s): {med('period',s,'crashes'):.0f} crashes, +{med('period',s,'recovery'):.3f}s")
    print(f"  one frozen worker, timeout {a.timeout}s: +{med('frozen',a.timeout,'recovery'):.3f}s, {med('frozen',a.timeout,'hung'):.0f} detected",flush=True)
    cols=list(dict.fromkeys(k for r in rows for k in r))
    with open(a.out,"w",newline="") as h: w=csv.DictWriter(h,fieldnames=cols); w.writeheader(); w.writerows(rows)
