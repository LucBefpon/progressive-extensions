"""Check antichain accounting and the truncated exchange oracle. No input data."""
from base import *
from restore import Tree
from collections import Counter
from itertools import product
cnt=Counter()

# Exhaust over all increasing-parent trees through five edges (all shapes, with repeats).
for n in range(6):
    for code in product(*(range(i) for i in range(1,n+1))):
        T=Tree()
        for par in code:T.add(par)
        T.build()
        cnt['trees']+=1
        subsets0=[tuple(j for j in T.E if (x>>(j-1))&1) for x in range(1<<n)]
        ants=[w for w in subsets0 if all(a not in T.path[b] and b not in T.path[a] for a,b in combinations(w,2))]
        # Every forced set is a suffix. Include empty paths and the empty antichain.
        for u in range(n+1):
            for d0 in range(T.d[u]+1):
                path=T.path[u]; forced=set(path[d0:])
                outside={}
                for W in ants:
                    missed=forced.difference(*(T.B[v] for v in W))
                    hit=next((v for v in W if v in path),None)
                    outside[W]=max(0,(T.d[hit]-1 if hit else T.d[u])-d0)
                    assert len(missed)==outside[W]
                allowed=[(len(S),[len(set(S)&T.B[j]) for j in T.E]) for S in subsets0 if forced.issubset(S)]
                for demand in product(*(range(T.m[j]+1) for j in T.E)):
                    D=dict(zip(T.E,demand))
                    cost=max(outside[w]+sum(D[i] for i in w) for w in ants)
                    assert cost==len(T.pad(D,forced))
                    brute={size for size,vec in allowed if all(x>=y for x,y in zip(vec,demand))}
                    assert brute==set(range(cost,n+1))
                    cnt['demand_vectors_with_paths']+=1
                    cnt['exact_budgets']+=n+1
print('antichain PASS',dict(cnt))

# For each matroid and basis, every Y and every radius, compute via exchanges.
cnt=Counter()
for n in range(7):
    E=(1<<n)-1
    for r in (allranks(n) if n<6 else [rep for rep,orbit in orbits(n)]):
        bases=[s for s in subs(E) if s.bit_count()==r[s]==r[-1]]
        for D in bases:
            cnt['bases']+=1
            ex=[(B&~D,D&~B) for B in bases]
            for Y in subs(E):
                good={add.bit_count() for add,drop in ex if add&~Y==0 and not drop&Y}
                gap=r[Y]-(D&Y).bit_count()
                assert good==set(range(gap+1))
                assert 0<=gap<=r[Y]+r[E^Y]-r[E]
                cnt['table_sets']+=1
                for t in range(n+1):
                    trunc=max(j for j in good if j<=t)
                    assert trunc==min(t,gap)
                    cnt['lookups']+=1
                    cnt['strict_saturations']+=trunc<gap and t>0
                # The excess equation including recursive private components.
                for S in subs(E^Y):
                    assert r[Y|S]-(D&(Y|S)).bit_count()<=gap+(S&~D).bit_count()
                x=E^Y; eta=(D&x).bit_count()-(r[E]-r[Y]); assert gap==eta
                for A in subs(x):
                    B=x^A
                    b=r[Y|A]+r[Y|B]-r[E]-r[Y]
                    assert (D&A).bit_count()-r[E]+r[E^A]+(D&B).bit_count()-r[E]+r[E^B]==eta+b
                    cnt['private_excess_sums']+=1
print('table PASS',dict(cnt))

# Rank lookup stress on a feasible height-one direct sum with pairs. The gap
# can be large even if all optimal branch cuts have connectivity zero.
m=30;K=24
D=(1<<m)-1; Y=D<<m; x=1<<(2*m); E=D|Y|x
rank=lambda s:((s|(s>>m))&D).bit_count()
amb=lambda s:int(bool(s&(1|(1<<m))))
gap=rank(Y)-(D&Y).bit_count()
drop=(1<<K)-1
assert gap==m>K and rank((D^drop)|(drop<<m))==m
assert rank(E)-rank(D)==amb(E)-amb(D)==0
X=D|(1<<m)
assert amb(X)+amb(E^X)-amb(E)==0 and rank(X)+rank(E^X)-rank(E)==m-1
print('30 disjoint parallel pairs, basis of first copies, Y all second copies: true excess',gap,'radius answer',K)
print('Compatibility alone control case with x an extra loop: keep both labels of the first pair nonloops, kill the others, protect a basis')
print('Cut with first pair and one copy of each other pair has ambient connectivity 0 and local connectivity',m-1)
print('PASS')
