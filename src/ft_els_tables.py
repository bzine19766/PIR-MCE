#!/usr/bin/env python3
"""results/cluster_constantine/ft_els_results.csv (job 5476) + results.csv -> tab_els.tex, tab_dist.tex and
the numbers quoted with them. Usage: ft_els_tables.py OUTPUT_FOLDER"""
import csv,os,statistics as st,sys
O=sys.argv[1]; D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','results','cluster_constantine','')
NAME=dict(caAstroPh='ca-AstroPh',emailEnron='email-Enron',citHepTh='cit-HepTh',slashdot='soc-Slashdot',dblp='com-DBLP',webGoogle='web-Google',youtube='com-YouTube',egoTwitter='ego-Twitter',and12='AND graph, 12 bits',moonmoser42='Moon--Moser 42',kellerG4='Keller, dim.\\ 4')
SP='caAstroPh emailEnron citHepTh slashdot dblp webGoogle youtube egoTwitter'.split()
DE='MANN_a9 brock200_4 keller4 johnson16-2-4 and12 moonmoser42 p_hat1000-1 sanr400_0.5 hamming8-4 p_hat300-2 DSJC500_5 kellerG4'.split()
nm=lambda g:NAME.get(g,g.replace('_','\\_')); sec=lambda x:f"{x:.3f}" if x<1 else f"{x:.2f}" if x<10 else f"{x:.1f}"
E,K,C={},{},{}
for r in csv.DictReader(open(D+'ft_els_results.csv')):
    assert r['exact']=='True',r
    g=r['graph']
    if r['experiment']=='dist': K[g,int(r['kills'])]=r; assert r['reissued']==r['kills']
    elif r['experiment']=='els_vs_pir': E[g]=r
    else: C[g]=r
T={r['Graph']:float(r['Time_s']) for r in csv.DictReader(open(D+'results.csv')) if (r['Algorithm'],r['Workers'])==('PIR','16')}
f=lambda g,k:float(K[g,k]['t_enum']); GS=SP+DE; assert set(GS)==set(E)==set(C)
def table(name,head,row):
    with open(os.path.join(O,name),'w') as h:
        h.write(head); [h.write(row(g)+'\\\\'+('\\midrule' if g==SP[-1] else '')+'\n') for g in GS]; h.write('\\bottomrule\\end{tabular}')
table('tab_els.tex','\\begin{tabular}{@{}lrrr@{}}\\toprule graph & ELS (s) & PIR (s) & ratio\\\\\\midrule\n',
      lambda g:f"{nm(g)} & {sec(float(E[g]['els_time']))} & {sec(float(E[g]['pir1_time']))} & {float(E[g]['els_time'])/float(E[g]['pir1_time']):.1f}")
table('tab_dist.tex','\\begin{tabular}{@{}lrrrrrr@{}}\\toprule & 16 threads & \\multicolumn{4}{c}{16 processes, workers killed} & processes\\\\\\cmidrule(lr){3-6} graph & & 0 & 1 & 2 & 3 & / threads\\\\\\midrule\n',
      lambda g:f"{nm(g)} & {sec(T[g])} & "+' & '.join(sec(f(g,k)) for k in range(4))+f" & {f(g,0)/T[g]:.2f}")
q=lambda L:(round(min(L),2),round(st.median(L),2),round(max(L),2))
e={g:float(E[g]['els_time'])/float(E[g]['pir1_time']) for g in GS}; d={g:f(g,0)/T[g] for g in GS}
print('ELS/PIR all,sparse,dense',q(e.values()),q([e[g] for g in SP]),q([e[g] for g in DE]))
print('dist/threads sparse,dense',q([d[g] for g in SP]),q([d[g] for g in DE]),' dense >0.1 s',q([d[g] for g in DE if T[g]>.1]),[g for g in DE if T[g]>.1])
L=[g for g in GS if f(g,0)>.25]; o=[100*(f(g,k)/f(g,0)-1) for g in L for k in(1,2,3)]; print('kill overhead % where undisturbed >0.25 s',len(L),q(o)); o=[100*(f(g,k)/f(g,0)-1) for g in GS for k in(1,2,3)]; print('all',q(o))
for g in GS: assert int(C[g]['ckpt_configs'])+int(C[g]['resume_new_configs'])==int(C[g]['full_configs'])
print('ckpt max bytes,items',max(int(c['ckpt_bytes']) for c in C.values()),max(int(c['ckpt_items']) for c in C.values()))
