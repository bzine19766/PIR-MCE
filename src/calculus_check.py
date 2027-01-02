#!/usr/bin/env python3
"""Checks Theorem 14(a) of the paper on the abstract rules, not on the C++ program (standard library only).
A depth-first worker starts from every root of a random graph in degeneracy order, uses Tomita's pivot and divides items at
random moments. 'donate': Divide keeps one fragment, picked at random, and gives the other to a shared queue, from which it is
evaluated later in the same way. 'keep': both fragments stay with the worker. Checked after every rule: untried branches <= p0
in both cases, and items with untried branches <= omega with 'donate'. With 'keep' the second bound fails: see k33()."""
import random
from itertools import combinations

def order(N):
    left=set(range(len(N))); o=[]
    while left: v=min(left,key=lambda v:(len(N[v]&left),v)); o.append(v); left.remove(v)
    return o
def run(N,rng,keep,out):
    pos={v:i for i,v in enumerate(order(N))}; worst=0
    queue=[('c',frozenset({v}),frozenset(u for u in N[v] if pos[u]>pos[v]),frozenset(u for u in N[v] if pos[u]<pos[v]),None) for v in pos]
    while queue:
        S=[queue.pop(rng.randrange(len(queue)))]; p0=len(S[0][2])
        while S:
            I=[i for i,z in enumerate(S) if z[0]=='i' and len(z[4])>1]
            if I and rng.random()<.5:
                i=rng.choice(I); _,R,P,X,B=S[i]; L=sorted(B); rng.shuffle(L); k=rng.randrange(1,len(L)); B1=frozenset(L[:k])
                a,b=('i',R,P,X,B1),('i',R,P-B1,X|B1,B-B1)
                if keep: S[i:i+1]=[a,b]
                elif rng.random()<.5: S[i]=a; queue.append(b)
                else: S[i]=b; queue.append(a)
            else:
                k,R,P,X,B=S.pop()
                if k=='c':
                    if P: u=max(sorted(P|X),key=lambda u:len(P&N[u])); S.append(('i',R,P,X,P-N[u]))
                    elif not X: out.append(R)
                elif B: v=rng.choice(sorted(B)); S+=[('i',R,P-{v},X|{v},B-{v}),('c',R|{v},P&N[v],X&N[v],None)]
            J=[len(z[4]) for z in S if z[0]=='i' and z[4]]; assert sum(J)<=p0; worst=max(worst,len(J))
    return worst
def k33():
    """K_{3,3}, omega = 2: the first root has three independent candidates; two divisions that keep both fragments leave three items"""
    N=[frozenset(range(3,6))]*3+[frozenset(range(3))]*3; return max(run(N,random.Random(s),True,[]) for s in range(200))
def main():
    rng=random.Random(1); runs=above=0
    for it in range(4000):
        n=rng.randint(1,11); p=rng.choice([.2,.4,.6,.8]); N=[set() for _ in range(n)]
        part=[rng.randrange(rng.choice((2,3))) if it%2 else v for v in range(n)]  # every second graph is close to complete multipartite
        for a,b in combinations(range(n),2):
            if rng.random()<(p if it%2==0 else .95*(part[a]!=part[b])): N[a].add(b); N[b].add(a)
        N=[frozenset(x) for x in N]; sets=[]
        for keep in (False,True):
            out=[]; w=run(N,rng,keep,out); omega=max(map(len,out)); assert len(out)==len(set(out)); sets.append(set(out)); runs+=1
            if keep: above+=w>omega
            else: assert w<=omega
        assert sets[0]==sets[1]
        if n<=9: assert sets[0]=={frozenset(K) for s in range(1,n+1) for K in combinations(range(n),s) if all(b in N[a] for a,b in combinations(K,2)) and not any(set(K)<=N[w] for w in range(n))}
    print(f'{runs} runs, all exact; untried branches <= p0 always; donated fragments: items <= omega always; both kept: above omega in {above} of {runs//2} runs')
    w=k33(); assert w==3; print('K_{3,3}, omega = 2, both fragments kept:',w,'items')
if __name__=='__main__': main()
