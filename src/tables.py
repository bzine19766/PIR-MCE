#!/usr/bin/env python3
"""results/runs.jsonl -> paper/*.tex (every table, plot and number of the evaluation)."""
import json,statistics as st,collections,os
os.chdir(os.path.dirname(os.path.abspath(__file__))+'/..'); O='paper/'; os.makedirs(O,exist_ok=True)
R=[json.loads(l) for l in open('results/runs.jsonl')]
NAME=dict(caAstroPh='ca-AstroPh',emailEnron='email-Enron',citHepTh='cit-HepTh',slashdot='soc-Slashdot',dblp='com-DBLP',webGoogle='web-Google',youtube='com-YouTube',egoTwitter='ego-Twitter',and12='AND graph, 12 bits',moonmoser42='Moon--Moser 42',kellerG4='Keller, dim.\\ 4')
nm=lambda g:NAME.get(g,g.replace('_','\\_'))
SP='caAstroPh emailEnron citHepTh slashdot dblp webGoogle youtube egoTwitter'.split()
DE='MANN_a9 brock200_4 keller4 johnson16-2-4 and12 moonmoser42 p_hat1000-1 sanr400_0.5 hamming8-4 p_hat300-2 DSJC500_5 kellerG4'.split()
T=collections.defaultdict(list); info={}; inv=collections.defaultdict(set)
for r in R:
    if r['part']=='time' and 't_enum' in r: T[r['graph'],r['args']].append(r['t_enum']); info[r['graph']]=r; inv[r['graph']].add((r['cliques'],r['finger'],r['configs']))
bad=[g for g in inv if len(inv[g])>1]; assert not bad,bad
GS=[g for g in SP+DE if g in info]; spn=[g for g in SP if g in info]
PMAX=max(int(a.split()[2]) for _,a in T if a.startswith('pir'))
med=lambda g,a: st.median(T[g,a])
num=lambda x:f"{x:,}".replace(',','\\,')
def sec(x): return f"{x:.3f}" if x<1 else f"{x:.2f}" if x<10 else f"{x:.1f}"
def w(f,s): open(O+f,'w').write(s)
Q=collections.defaultdict(list)
for r in R:
    if r['part']=='authors' and 't_enum' in r: Q[r['graph'],r['args']].append(r['t_enum']); assert (r['cliques'],r['finger'],r['configs']) in inv[r['graph']]
E=[st.median(Q[g,f'parmce --threads {PMAX} --cutx 100'])/st.median(Q[g,f'pir --threads {PMAX}']) for g in GS]
# graphs
s="\\begin{tabular}{@{}lrrrrrr@{}}\\toprule graph & $n$ & $m$ & $\\delta$ & $\\omega$ & maximal cliques & configurations\\\\\\midrule\n"
for g in GS:
    r=info[g]; s+=f"{nm(g)} & {num(r['n'])} & {num(r['m'])} & {r['degen']} & {r['omega']} & {num(r['cliques'])} & {num(r['configs'])}\\\\"+("\\midrule" if g==spn[-1] else "")+"\n"
w('tab_graphs.tex',s+"\\bottomrule\\end{tabular}")
# time
A,B,C,Z=[],[],[],[]; s=f"\\begin{{tabular}}{{@{{}}lrrrrrr@{{\\hspace{{1.5em}}}}rrrr@{{}}}}\\toprule & TTT & \\multicolumn{{2}}{{c}}{{PIR}} & \\multicolumn{{3}}{{c}}{{ParMCE}} & \\multicolumn{{4}}{{c}}{{ratios}}\\\\\\cmidrule(lr){{3-4}}\\cmidrule(lr){{5-7}}\\cmidrule(l){{8-11}} graph & 1 & 1 & {PMAX} & 1 & {PMAX} & {PMAX}, best $c$ & no cut-off & 100 & best $c$ & speed-up\\\\\\midrule\n"
for g in GS:
    p1,p2,m1,m2=med(g,'pir --threads 1'),med(g,f'pir --threads {PMAX}'),med(g,'parmce --threads 1'),med(g,f'parmce --threads {PMAX}')
    c,cb=min((med(g,f'parmce --threads {PMAX} --cut {c}'),c) for c in(16,32,64,128)); A.append(m2/p2);B.append(c/p2);C.append(p1/p2); Z.append(med(g,f'pir --threads {PMAX} --leaf 0')/p2)
    s+=f"{nm(g)} & {sec(med(g,'ttt'))} & {sec(p1)} & \\textbf{{{sec(p2)}}} & {sec(m1)} & {sec(m2)} & {sec(c)} ({cb}) & {m2/p2:.2f} & {E[GS.index(g)]:.2f} & {c/p2:.2f} & {p1/p2:.2f}\\\\"+("\\midrule" if g==spn[-1] else "")+"\n"
w('tab_time.tex',s+f"\\midrule median & & & & & & & {st.median(A):.2f} & {st.median(E):.2f} & {st.median(B):.2f} & {st.median(C):.2f}\\\\\\bottomrule\\end{{tabular}}")
# real speed-up / efficiency of PIR on the cluster, and the authors' released program
SPU={g:{t:med(g,f'pir --threads {t}') for t in (1,2,4,8,PMAX) if (g,f'pir --threads {t}') in T} for g in GS}
spd=lambda g,t: SPU[g][1]/SPU[g][t]
su=[spd(g,PMAX) for g in GS]; eff=[spd(g,PMAX)/PMAX for g in GS]
suD=[spd(g,PMAX) for g in GS if g in DE]  # dense graphs: the ones that take real time
AP=[st.median(Q[g,f'authorsprog --threads {PMAX}'])/med(g,f'pir --threads {PMAX}') for g in GS if (g,f'authorsprog --threads {PMAX}') in Q]
# real speed-up figure: one curve per representative graph + ideal line
rep_g=['kellerG4','DSJC500_5','p_hat300-2','hamming8-4','egoTwitter','youtube']; rep_g=[g for g in rep_g if g in SPU]
cols=['cR','cB','cP','cX','violet','teal']; mk=['*','square*','triangle*','diamond*','pentagon*','o']
fs="\\begin{tikzpicture}\\begin{axis}[width=.8\\textwidth,height=6cm,xmode=log,log basis x=2,xmin=1,xmax="+str(PMAX)+",ymin=0,ymax="+str(PMAX+1)+",xtick={1,2,4,8,16},xticklabels={1,2,4,8,16},ytick={0,4,8,12,16},xlabel={threads},ylabel={speed-up over one thread},grid=both,grid style={gray!20},tick label style={font=\\scriptsize},label style={font=\\small},legend style={font=\\scriptsize,at={(.02,.98)},anchor=north west,draw=none},legend cell align=left]"
fs+="\\addplot[gray,dashed,thick,forget plot] coordinates{(1,1)("+str(PMAX)+","+str(PMAX)+")};"
for i,g in enumerate(rep_g):
    fs+=f"\\addplot[{cols[i]},thick,mark={mk[i]},mark size=1.6pt] coordinates{{"+' '.join(f"({t},{spd(g,t):.3f})" for t in sorted(SPU[g]))+"};\\addlegendentry{"+nm(g)+"}"
w('fig_scale.tex',fs+"\\end{axis}\\end{tikzpicture}")
co=lambda v:' '.join(f"({i},{x:.3f})" for i,x in enumerate(v))
w('fig_ratio.tex',"\\begin{tikzpicture}\\begin{axis}[width=\\textwidth,height=5.2cm,ybar,bar width=3.4pt,ymin=0,enlarge x limits=.03,ylabel={time ratio},ylabel style={font=\\small},xtick={"+','.join(map(str,range(len(GS))))+"},xticklabels={"+','.join('{'+nm(g)+'}' for g in GS)+"},x tick label style={rotate=45,anchor=east,font=\\scriptsize},y tick label style={font=\\scriptsize},ymajorgrids,grid style={gray!25},legend style={font=\\scriptsize,at={(.02,.96)},anchor=north west,draw=none},legend cell align=left]\\addplot[fill=cR,draw=cR!70!black] coordinates{"+co(A)+"};\\addplot[fill=cP!60,draw=cP!80!black] coordinates{"+co(E)+"};\\addplot[fill=cB!45,draw=cB!80!black] coordinates{"+co(B)+"};\\draw[cX,thick,dashed] ({rel axis cs:0,0}|-{axis cs:0,1})--({rel axis cs:1,0}|-{axis cs:0,1});\\legend{ParMCE without cut-off / PIR,ParMCE with the cut-off of its authors / PIR,ParMCE with best cut-off / PIR}\\end{axis}\\end{tikzpicture}")
nrep=max(len(v) for v in T.values()); W={1:'one',2:'two',3:'three',4:'four',5:'five',20:'twenty'}
w('numbers.tex',''.join(f"\\newcommand{{\\{k}}}{{{v}}}\n" for k,v in dict(NGRAPHS=W.get(len(GS),len(GS)),NREPS=W.get(nrep,nrep),PMIN=f"{min(A):.1f}",PMAX=f"{max(A):.1f}",PMED=f"{st.median(A):.1f}",CMIN=f"{min(B):.2f}",CMAX=f"{max(B):.2f}",CMED=f"{st.median(B):.2f}",EMIN=f"{min(E):.2f}",EMAX=f"{max(E):.2f}",EMED=f"{st.median(E):.2f}",ZMIN=f"{min(Z):.2f}",ZMAX=f"{max(Z):.2f}",ZMED=f"{st.median(Z):.2f}",
SUMED=f"{st.median(su):.1f}",SUMAX=f"{max(su):.1f}",SUDMED=f"{st.median(suD):.1f}",EFFMED=f"{st.median(eff):.2f}",EFFDMED=f"{st.median([spd(g,PMAX)/PMAX for g in GS if g in DE]):.2f}",
APMIN=f"{min(AP):.0f}",APMAX=f"{max(AP):.0f}",APMED=f"{st.median(AP):.0f}",NCORES=str(PMAX)).items()))
# space
X=collections.defaultdict(dict)
for r in R:
    if r['part']=='space' and 'configs' in r: X[r['graph']][r['algo']]=r
s="\\begin{tabular}{@{}lrrrrrr@{}}\\toprule & & \\multicolumn{2}{c}{PIR} & \\multicolumn{2}{c}{peak pool} & \\\\\\cmidrule(lr){3-4}\\cmidrule(lr){5-6} graph & $p_{\\max}$ & items & untried & LIFO & FIFO & configurations\\\\\\midrule\n"
for g in GS:
    if g not in X: continue
    x=X[g]; p=x['pir']; assert p['maxbranch']<=p['maxlater'] and x['eager']['peak']<=p['maxlater'] and p['maxframes']<=p['omega']
    s+=f"{nm(g)} & {p['maxlater']} & {p['maxframes']} & {p['maxbranch']} & {x['eager']['peak']} & {('$>$' if x['bfs']['aborted'] else '')+num(3000000 if x['bfs']['aborted'] else x['bfs']['peak'])} & {num(p['configs'])}\\\\"+("\\midrule" if g==spn[-1] else "")+"\n"
w('tab_space.tex',s+"\\bottomrule\\end{tabular}")
# sim
sim=collections.defaultdict(dict)
for r in R:
    if r['part']=='sim' and 'eff' in r: sim[r['graph'],int(r['args'].split()[-1])][r['threads']]=r
gg=list(dict.fromkeys(g for g,_ in sim)); cols=['cR','cB','cP','cX','violet','inkc','teal']; mk=['*','square*','triangle*','diamond*','pentagon*','o','x']
s="\\begin{tikzpicture}\\begin{axis}[width=.8\\textwidth,height=6cm,xmode=log,log basis x=2,xmin=1,xmax=128,ymin=0,ymax=1.05,xtick={1,2,4,8,16,32,64,128},xticklabels={1,2,4,8,16,32,64,128},xlabel={virtual workers $q$},ylabel={efficiency},grid=both,grid style={gray!20},tick label style={font=\\scriptsize},label style={font=\\small},legend style={font=\\scriptsize,at={(1.02,.5)},anchor=west,draw=none}]"
for i,g in enumerate(gg):
    for d,sty in((1,'solid'),(0,'dashed')):
        s+=f"\\addplot[{cols[i]},thick,{sty},mark={mk[i]},mark options=solid,mark size=1.5pt{',forget plot' if d==0 else ''}] coordinates{{"+' '.join(f"({k},{v['eff']:.4f})" for k,v in sorted(sim[g,d].items()))+"};"+(f"\\addlegendentry{{{nm(g)}}}" if d else '')
w('fig_sim.tex',s+"\\end{axis}\\end{tikzpicture}")
# order
od=collections.defaultdict(dict)
for r in R:
    if r['part']=='order':
        a=r['args'].split(); o=a[a.index('--order')+1]; k=a[0]+(a[a.index('--divide')+1] if '--divide' in a else ''); od[r['graph'],o][k]=r
s="\\begin{tabular}{@{}llrrrrr@{}}\\toprule graph & order & $p_{\\max}$ & configurations & time (s) & roots only & PIR\\\\\\midrule\n"; LB=dict(degen='degeneracy',degree='degree, ascending',id='vertex number',revdegree='degree, descending'); last=None
for (g,o),x in od.items():
    p=x.get('pir',{}); f=lambda k:f"{x[k]['eff']:.2f}" if 'eff' in x.get(k,{}) else '--'
    if last and g!=last: s+="\\midrule\n"
    s+=f"{nm(g) if g!=last else ''} & {LB[o]} & {p.get('maxlater','--')} & {num(p['configs']) if 'configs' in p else '--'} & {sec(p['t_enum']) if 't_enum' in p else '--'} & {f('sim0')} & {f('sim1')}\\\\\n"; last=g
# times: two threads on an old two-core machine; onenode_tables.py replaces them by the cluster's (job 5496)
w('tab_order.tex',s+"\\bottomrule\\end{tabular}")
# dist
D=collections.defaultdict(list)
for r in R:
    if r['part']=='dist': D[r['graph'],r['args']].append(r)
s="\\begin{tabular}{@{}lrrrrrrrc@{}}\\toprule & threads & \\multicolumn{3}{c}{two processes} & \\multicolumn{3}{c}{two processes, three killed} & \\\\\\cmidrule(lr){3-5}\\cmidrule(lr){6-8} graph & time (s) & time (s) & leases & MB & time (s) & leases & re-issued & identical\\\\\\midrule\n"
for g in dict.fromkeys(g for g,_ in D):
    a=D[g,'dist --threads 2 --kill 0 --quantum 1000000']; b=D[g,'dist --threads 2 --kill 3 --quantum 1000000']; m=lambda L,k:st.median(x[k] for x in L)
    ref=info[g]; ok=all((x['cliques'],x['finger'],x['configs'])==(ref['cliques'],ref['finger'],ref['configs']) for x in a+b)
    s+=f"{nm(g)} & {sec(med(g,'pir --threads 2'))} & {sec(m(a,'t_enum'))} & {m(a,'leases'):.0f} & {m(a,'bytes')/1e6:.2f} & {sec(m(b,'t_enum'))} & {m(b,'leases'):.0f} & {m(b,'reissued'):.0f} & {'yes' if ok else 'NO'}\\\\\n"
w('tab_dist_2proc.tex',s+"\\bottomrule\\end{tabular}")
ck=[r for r in R if r['part']=='ckpt']; c=[r for r in ck if r['algo']=='ckpt']; rs=[r for r in ck if r['algo']=='resume']
okc=all((r['cliques'],r['finger'],r['configs'])==(info[r['graph']]['cliques'],info[r['graph']]['finger'],info[r['graph']]['configs']) for r in rs)
print('ratio pub',min(A),st.median(A),max(A),'cut',min(B),st.median(B),max(B),'speedup',min(C),st.median(C),max(C))
print('sparse pub',[f"{x:.2f}" for x in A[:len(spn)]],'cut',[f"{x:.2f}" for x in B])
print('ttt/pir1',sorted(round(med(g,'pir --threads 1')/med(g,'ttt'),2) for g in GS))
print('ckpt runs',len(c),'resumes',len(rs),'all identical',okc,'items',max(r['items'] for r in c),'bytes',max(r['ckpt_bytes'] for r in c))
for g in gg: print(g,{q:(round(sim[g,0][q]['eff'],3),round(sim[g,1][q]['eff'],3),sim[g,1][q]['divisions']) for q in sorted(sim[g,1])})
print(open(O+'tab_space.tex').read()); print(open(O+'tab_order.tex').read()); print(open(O+'tab_dist_2proc.tex').read()); print(open(O+'tab_time.tex').read())
print('rss', {g:[round(r['rss_mb'],1) for r in R if r['part']=='time' and r['graph']==g and r['rep']==0 and r['args'] in('pir --threads 2','parmce --threads 2')] for g in GS})

import collections as _c
for c in (16,32,64,128): 
    v=[med(g,f'parmce --threads {PMAX} --cut {c}')/med(g,f'pir --threads {PMAX}') for g in GS]; print('cut',c,'min/med/max',round(min(v),3),round(st.median(v),3),round(max(v),3))
    v=[med(g,f'parmce --threads {PMAX} --cut {c}')/med(g,f'pir --threads {PMAX} --leaf 0') for g in GS]; print('  vs PIR grain 0',round(st.median(v),3))
print('best c',_c.Counter(min((med(g,f'parmce --threads {PMAX} --cut {c}'),c) for c in(16,32,64,128))[1] for g in GS))
print('grain',list(zip(GS,[f"{z:.2f}" for z in Z])),'med',st.median(Z))
print('pub>2',sum(a>2 for a in A),'root/pir',sorted(round(med(g,f'root --threads {PMAX}')/med(g,f'pir --threads {PMAX}'),2) for g in GS))
print('best/PIR',[(g,f"{b:.2f}",round(med(g,f'pir --threads {PMAX}'),3)) for g,b in zip(GS,B)])
