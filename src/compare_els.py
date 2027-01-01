#!/usr/bin/env python3
"""Absolute-speed baseline: PIR vs Eppstein-Loffler-Strash degeneracy (quick-cliques).
Runs both on the same graphs/machine and checks the maximal-clique counts agree.
Usage: compare_els.py PIR_BIN QC_BIN graph1.pir[:graph1.edges] ...  (both formats per graph)"""
import sys, subprocess, re, json, statistics as st
pir, qc = sys.argv[1], sys.argv[2]
def run_pir(path, thr):
    o=subprocess.run([pir,path,"pir","--threads",str(thr)],capture_output=True,text=True).stdout
    d=json.loads(o); return d["cliques"], d["t_enum"]
def run_els(path):
    r=subprocess.run([qc,f"--input-file={path}","--algorithm=degeneracy"],capture_output=True,text=True); o=r.stdout+r.stderr
    m=re.search(r':\s*(\d+) maximal cliques, in ([0-9.]+) seconds', o); return int(m.group(1)), float(m.group(2))
print(f"{'graph':14s} {'cliques':>12s}  {'PIR t1':>8s} {'ELS t':>8s}  {'ELS/PIR':>8s}  match")
for spec in sys.argv[3:]:
    pirf, elsf = spec.split(":")
    name=pirf.split("/")[-1].replace(".pir","")
    pc,pt=run_pir(pirf,1); ec,et=run_els(elsf)
    print(f"{name:14s} {pc:12d}  {pt:8.3f} {et:8.3f}  {et/pt:7.1f}x  {'OK' if pc==ec else 'MISMATCH'}")
