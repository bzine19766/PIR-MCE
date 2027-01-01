#!/usr/bin/env python3
"""Fault-tolerance + absolute-baseline (ELS) sweep for the PIR JPDC revision.
Runs, per graph, on one node:
  - crash recovery (dist mode): --kill 0..K, checking exact count+fingerprint and overhead;
  - checkpoint/resume: exact count+fingerprint after a stop;
  - absolute baseline: ELS degeneracy (quick-cliques) time and count vs PIR.
Writes ft_els_results.csv.  Graphs are given in PIR format (first line "n m", then "u v" edges).
Usage: ft_els_sweep.py --pir ./pir --qc ./qc --threads 16 --reps 3 --out ft_els_results.csv G1.pir G2.pir ...
"""
import argparse, subprocess, json, re, csv, statistics as st, os, tempfile

def run_json(cmd):
    o=subprocess.run(cmd,capture_output=True,text=True)
    try: return json.loads(o.stdout)
    except Exception: raise RuntimeError("no JSON from: "+" ".join(cmd)+"\n"+o.stdout[-500:]+o.stderr[-500:])

def pir_to_edges(pirpath):
    """Convert PIR format -> quick-cliques .edges (n / 2m / 'u,v' both directions)."""
    fd,ep=tempfile.mkstemp(suffix=".edges"); os.close(fd)
    with open(pirpath) as f, open(ep,"w") as g:
        n,m=map(int,f.readline().split()); edges=[]
        for line in f:
            p=line.split()
            if len(p)>=2: edges.append((int(p[0]),int(p[1])))
        g.write(f"{n}\n{2*len(edges)}\n")
        for u,v in edges: g.write(f"{u},{v}\n{v},{u}\n")
    return ep

def els_run(qc,ep):
    o=subprocess.run([qc,f"--input-file={ep}","--algorithm=degeneracy"],capture_output=True,text=True)
    s=o.stdout+o.stderr; m=re.search(r':\s*(\d+) maximal cliques, in ([0-9.]+) seconds',s)
    return (int(m.group(1)),float(m.group(2))) if m else (None,None)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--pir",required=True); ap.add_argument("--qc",default="")
    ap.add_argument("--threads",type=int,default=16); ap.add_argument("--reps",type=int,default=3)
    ap.add_argument("--kills",default="0,1,2,3"); ap.add_argument("--quantum",type=int,default=1000000)
    ap.add_argument("--budget",type=int,default=0,help="checkpoint budget in configs; 0 = half the full run")
    ap.add_argument("--out",default="ft_els_results.csv"); ap.add_argument("graphs",nargs="+")
    a=ap.parse_args(); P=a.pir; T=a.threads
    kills=[int(x) for x in a.kills.split(",")]
    rows=[]
    for gp in a.graphs:
        name=os.path.basename(gp).replace(".pir","")
        full=run_json([P,gp,"pir","--threads","1"]); fc,ff=full["cliques"],full["finger"]
        # --- crash recovery (dist) ---
        base_t=None
        for k in kills:
            ts=[]; ok=True; reissued=0
            for _ in range(a.reps):
                d=run_json([P,gp,"dist","--threads",str(T),"--quantum",str(a.quantum),"--kill",str(k)])
                ts.append(d["t_enum"]); reissued=d.get("reissued",0)
                ok = ok and d["cliques"]==fc and d["finger"]==ff
            tmed=st.median(ts)
            if k==0: base_t=tmed
            rows.append(dict(graph=name,experiment="dist",kills=k,threads=T,reps=a.reps,
                             t_enum=round(tmed,4),overhead_pct=round((tmed-base_t)/base_t*100,2) if base_t else 0,
                             reissued=reissued,exact=ok,cliques=fc))
        # --- checkpoint / resume ---
        budget=a.budget or max(1,full["configs"]//2)
        ck=run_json([P,gp,"ckpt","--threads",str(T),"--budget",str(budget),"--file","/tmp/pir_ck.bin"])
        rs=run_json([P,gp,"resume","--threads",str(T),"--file","/tmp/pir_ck.bin"])
        new_work=rs["configs"]-ck["configs"]
        rows.append(dict(graph=name,experiment="ckpt_resume",kills=0,threads=T,reps=1,
                         t_enum=round(ck["t_enum"]+rs["t_enum"],4),overhead_pct="",
                         reissued="",exact=(rs["cliques"]==fc and rs["finger"]==ff),cliques=rs["cliques"],
                         ckpt_bytes=ck.get("ckpt_bytes",""),ckpt_items=ck.get("items",""),
                         ckpt_configs=ck["configs"],resume_new_configs=new_work,full_configs=full["configs"]))
        # --- absolute baseline: ELS degeneracy ---
        if a.qc:
            ep=pir_to_edges(gp); ets=[]
            for _ in range(a.reps):
                ec,et=els_run(a.qc,ep); ets.append(et)
            os.unlink(ep)
            pir_t=st.median([run_json([P,gp,"pir","--threads","1"])["t_enum"] for _ in range(a.reps)])
            emed=st.median(ets)
            rows.append(dict(graph=name,experiment="els_vs_pir",kills=0,threads=1,reps=a.reps,
                             t_enum=round(emed,4),overhead_pct="",reissued="",
                             exact=(ec==fc),cliques=fc,els_time=round(emed,4),pir1_time=round(pir_t,4),
                             els_over_pir=round(emed/pir_t,2) if pir_t else ""))
        print(f"[done] {name}")
    cols=sorted({k for r in rows for k in r})
    with open(a.out,"w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=cols); w.writeheader(); w.writerows(rows)
    print("wrote",a.out,f"({len(rows)} rows)")

if __name__=="__main__": main()
