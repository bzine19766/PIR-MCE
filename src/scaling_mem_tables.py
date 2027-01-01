#!/usr/bin/env python3
"""Generate tab_scaling.tex and tab_mem.tex (and scale_mem_numbers.tex) from the
cluster results.csv. Reproducible part of the build: regenerates the two
evaluation tables added for the JPDC revision."""
import csv, statistics as st, sys
from collections import defaultdict
CL = sys.argv[1] if len(sys.argv)>1 else "results/cluster_constantine/results.csv"
OUT = sys.argv[2] if len(sys.argv)>2 else "."
rows=list(csv.DictReader(open(CL)))
def f(x):
    try: return float(x)
    except: return None
T=defaultdict(list); M=defaultdict(list)
for r in rows:
    k=(r['Graph'],r['Algorithm'],r['Workers'])
    if f(r['Time_s']) is not None: T[k].append(f(r['Time_s']))
    if f(r['PeakMem_MB']) is not None: M[k].append(f(r['PeakMem_MB']))
med=lambda xs: st.median(xs) if xs else None

# pretty labels
LAB={'G(200,0.7)':r'$G(200,0.7)$','G(600,0.5)':r'$G(600,0.5)$',
     'brock200_4':'brock200-4','p_hat1000-1':'p\\_hat1000-1','sanr400_0.5':'sanr400-0.5',
     'hamming8-4':'hamming8-4','DSJC500_5':'DSJC500.5','as-skitter':'as-skitter',
     'wiki-Talk':'wiki-Talk','soc-Pokec':'soc-Pokec','webGoogle':'web-Google'}

SCALE=['G(600,0.5)','DSJC500_5','brock200_4','p_hat1000-1','sanr400_0.5','hamming8-4',
       'as-skitter','wiki-Talk','soc-Pokec']
MEM=['as-skitter','wiki-Talk','soc-Pokec','webGoogle','G(600,0.5)','DSJC500_5','p_hat1000-1']

# ---- scaling table ----
eff16=[]
lines=[r'\begin{tabular}{lrrrrrr}',r'\toprule',
 r'Graph & $T_1$ (s) & $S_2$ & $S_4$ & $S_8$ & $S_{16}$ & $E_{16}$ \\',r'\midrule']
for g in SCALE:
    t1=med(T.get((g,'PIR','1'),[]))
    s={w:(t1/med(T[(g,'PIR',w)]) if (g,'PIR',w) in T and med(T[(g,'PIR',w)]) else None) for w in ['2','4','8','16']}
    e16=s['16']/16*100 if s['16'] else None
    if s['16']: eff16.append(e16)
    lines.append(f"{LAB.get(g,g)} & {t1:.1f} & {s['2']:.1f} & {s['4']:.1f} & {s['8']:.1f} & {s['16']:.1f} & {e16:.0f}\\% \\\\")
lines+=[r'\bottomrule',r'\end{tabular}']
open(f"{OUT}/tab_scaling.tex","w").write("\n".join(lines)+"\n")

# ---- memory table ----
ml=[r'\begin{tabular}{lrrr}',r'\toprule',
 r'Graph & PIR (MB) & ParMCE (MB) & PIR/ParMCE \\',r'\midrule']
ratios=[]
for g in MEM:
    pm=med(M.get((g,'PIR','16'),[])); qm=med(M.get((g,'ParMCE','16'),[]))
    if pm and qm:
        ratios.append(pm/qm)
        ml.append(f"{LAB.get(g,g)} & {pm:.0f} & {qm:.0f} & {pm/qm:.2f} \\\\")
ml+=[r'\bottomrule',r'\end{tabular}']
open(f"{OUT}/tab_mem.tex","w").write("\n".join(ml)+"\n")

# ---- numbers for prose ----
dense_eff=[e for g,e in zip(SCALE,eff16)]
nums=[]
nums.append(r'\newcommand{\EFFSIXTEENMIN}{%d}' % round(min(eff16)))
nums.append(r'\newcommand{\EFFSIXTEENMAX}{%d}' % round(max(eff16)))
nums.append(r'\newcommand{\EFFSIXTEENMED}{%d}' % round(st.median(eff16)))
nums.append(r'\newcommand{\MEMRATIOMIN}{%.2f}' % min(ratios))
nums.append(r'\newcommand{\MEMRATIOMAX}{%.2f}' % max(ratios))
open(f"{OUT}/scale_mem_numbers.tex","w").write("\n".join(nums)+"\n")
print("eff16 min/med/max:",round(min(eff16)),round(st.median(eff16)),round(max(eff16)))
print("mem ratio min/max:",round(min(ratios),2),round(max(ratios),2))
print("wrote tab_scaling.tex, tab_mem.tex, scale_mem_numbers.tex")
