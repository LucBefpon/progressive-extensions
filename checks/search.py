"""Reimplement section 9 including single completions and all residual components.
Reference optima through six labels come from the basis systems and path tests.
Use an exact mask-valued rank only for cross-checks of the small instances."""
from base import *
from itertools import product
from collections import Counter
cnt=Counter()

def components(r,X):
    return tuple(b for b in blocks(r) if b&X)

def labelled_search(r,heights,budgets,reverse):
    E=len(r)-1;N=len(r)
    D=next(s for s in subs(E) if s.bit_count()==r[-1]==r[s])
    if reverse:D=next(s for s in reversed(list(subs(E))) if s.bit_count()==r[-1]==r[s])
    zeros=bytes(N)
    def subbasis(P,X):
        Y=D&X
        basis=next(s for s in subs(Y) if P[s]==P[X]==s.bit_count())
        return basis
    @lru_cache(None)
    def residual(X,seed,P,Q):
        U=private(r,X);outside=X^seed
        # Components and assignment by rank equality.
        after=private(r,outside)
        flex=[];A=P;B=Q
        for b in components(after,outside):
            i=U[b|P]-U[P]==after[b]
            j=U[b|Q]-U[Q]==after[b]
            if not i and not j:return None
            if i and j:flex.append(b)
            elif i:A|=b
            else:B|=b
        # Verify the formula for every completion, use only one.
        cost=U[P]+U[Q]-U[seed]
        expected=bytes(U[P|y]+U[Q|y]-U[seed|y]-cost for y in range(N))
        for mask in range(1<<len(flex)):
            S=A|union(z for i,z in enumerate(flex) if (mask>>i)&1)
            T=X^S
            assert U[S]+U[T]-U[X]==cost
            assert bytes(a+b for a,b in zip(private(r,S),private(r,T)))==expected
            cnt['completions']+=1
        if flex:cnt['flexible_seeds']+=1
        if reverse:A|=union(flex)
        else:B|=union(flex)
        return components(expected,X),A,B
    def assemble(P,vals,c):
        return bytes(min(P[x],c+sum(q[x] for q in vals)) for x in range(N))
    @lru_cache(None)
    def solve(X,h,k):
        P=private(r,X)
        if not h:return (P[X],frozenset([zeros])) if P[X]<=k else None
        if P[X]<=h:return (0,frozenset([P]))
        comp=components(P,X)
        if len(comp)>1:
            pieces=[solve(s,h,k) for s in comp]
            if not all(pieces) or sum(t[0] for t in pieces)>k:return None
            return sum(t[0] for t in pieces),frozenset(assemble(P,v,0) for v in product(*(t[1] for t in pieces)))
        cand=set()
        H=h+k
        if P[X]<=H:cand.add(bytes(min(h,y) for y in P))
        D0=subbasis(P,X)
        def fund(e):
            return e|sum(y for y in bits(D0) if P[(D0^y)|e]==P[X])
        for b in range(1,min((X^D0).bit_count()+1,H)):
            for new in subsets(X^D0,b):
                S=union(fund(e) for e in bits(new))
                assert P[S]==(S&D0).bit_count()==S.bit_count()-b
                for c in range(min(h,b)+1):
                    if k-b+c<0:continue
                    for j in range((k-b+c)//2+1):
                        i=k-b+c-j
                        if S.bit_count()>(2*b+i+j)*2**(h-c):continue
                        for Q in subs(S):
                            A=S^Q
                            if not Q or not A:continue
                            if not (P[Q]==Q.bit_count()<=(b+j)*2**(h-c) and P[A]==A.bit_count()<=(b+i)*2**(h-c)):continue
                            ans=residual(X,S,A,Q)
                            if ans is None: continue
                            parts,U,V=ans
                            pieces=[solve(s,h-c,i) for s in parts]
                            if not all(pieces) or sum(t[0] for t in pieces)>i+j:continue
                            if sum(t[0] for s,t in zip(parts,pieces) if s&V)>j or sum(t[0] for s,t in zip(parts,pieces) if s&U)>i:
                                cnt['accepted_over_side']+=1
                            cnt['accepted_guesses']+=1
                            for v in product(*(t[1] for t in pieces)):
                                p=assemble(P,v,c)
                                assert P[X]-p[X]==b-c+sum(t[0] for t in pieces)<=k
                                cand.add(p)
        if not cand:return None
        z=max(p[X] for p in cand)
        return P[X]-z,maximal(p for p in cand if p[X]==z)
    result={(h,k):solve(E,h,k) for h in heights for k in budgets}
    solve.cache_clear();residual.cache_clear()
    return result

def audit(n):
    rs=allranks(n);E=(1<<n)-1
    d=depths(n) if n<6 else depth6()
    qs=quotients(n);hi=max(d.values())
    for r in (rs if n<=5 else (rep for rep,orb in orbits(n))):
        cnt['inputs']+=1
        for reverse in (False,True):
            for (h,k),result in labelled_search(r,range(hi+1),range(r[-1]+1),reverse).items():
                a,w,tops=optset(r,d,qs[r],h)
                assert result==((a,tops) if k>=a else None),(n,h,k,a,r,result,tops)
                cnt['solves']+=1
                cnt['failures']+=k<a
    print('through n',n,dict(cnt))

for n in range(7):audit(n)
# Stress the fallback on a nonrepresentable example and on several free placements.
vamos=bytes(3 if x in (15,51,195,60,204) else min(4,x.bit_count()) for x in range(256))
# Compare to direct flat-exterior star enumeration, independent of the packing algorithm.
def canonical(P):
    E=len(P)-1
    L=[x for x in range(1,E+1) if flat(P,E^x)]
    def walk(L,cs):
        yield cs
        for i,x in enumerate(L):
            yield from walk([y for y in L[i+1:] if not x&y],cs+(x,))
    fam=list(walk(L,()))
    pi=max(map(len,fam))
    tops=maximal(bytes(sum(bool(x&y) for x in cs) for y in range(E+1)) for cs in fam if len(cs)==pi)
    return P[-1]-pi,tops
for label,r in [('Vamos',vamos),('C8',uniform(8,7)),('theta4',lin([tuple(int(i==j or (j==4 and x)) for j in range(5)) for i in range(4) for x in range(2)]))]:
    a,tops=canonical(r)
    for reverse in (False,True):
        out=labelled_search(r,[1],[max(0,a-1),a],reverse)
        assert out[1,a]==(a,tops)
        if a:assert out[1,a-1] is None
    print(label,'height-one loss',a,'maxima',len(tops))
print('PASS',dict(cnt))
