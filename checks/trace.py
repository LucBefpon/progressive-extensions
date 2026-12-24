"""One-deletion implication (27), failure of weaker readings, exact example."""
from base import *
from collections import Counter
C=Counter()
bad={}
for n in range(1,6):
    E=(1<<n)-1; d=depths(n); F=optima(n); vis=optima(n-1)
    Q=quotients(n)
    # All possible optimal-rank trees at the needed heights.
    trees={(r,h):[] for r in allranks(n) for h in range(n+1)}
    for tr,roots,height in all_trees(n):
        for r in allranks(n):
            if len(tr)>r[-1] or not partial(r,tr):continue
            hs=[h for h in range(height,n+1) if len(tr)==r[-1]-F[r,h][0]]
            if not hs:continue
            g=greatest(r,tr,roots)
            for h in hs:trees[r,h].append((tr,g))
    for r in allranks(n):
        for x in bits(E):
            V=E^x
            projected={z:minors(z,V) for z in Q[r]}
            s=projected[r];delta=r[E]-r[V]
            ren={y:i for i,y in enumerate(reversed(list(subs(V))))}
            for h in range(n+1):
                a,good,high=F[r,h]
                b,wins,tops=vis[s,min(h,n-1)]
                assert a>=b
                if a!=b:continue
                C['equal_value']+=1
                rel={p:[q for q in high if projected[q]==p] for p in tops}
                allq=[q for q in Q[r] if q[-1]==r[-1]-a]
                bij=all(len(z)==1 for z in rel.values()) and len(high)==len(tops)
                if not bij:
                    C['value_without_bijection']+=1
                else:
                    C['bijections']+=1
                    test=all(below(q,z[0])==below(projected[q],p) for p,z in rel.items() for q in allq)
                    if not test:C['bijection_no_transfer']+=1
                certified=set()
                for p in tops:
                    lifts=rel[p]
                    bound=[p[-1]+delta-p[ren[y&V]] for y in range(E+1)]
                    strict=[v-r[y]+r[y&V] for y,v in enumerate(bound)]
                    for tr,g in trees[r,h]:
                        if not all(m<=bound[E^u] for u,m,c in tr):continue
                        valid=all(m<=strict[E^u] for u,m,c in tr)
                        trace=projected[g]==p
                        if not valid:
                            C['dropped_charge_changed_test']+=1
                            if not trace or any(below(projected[q],p) and not below(q,g) for q in allq):
                                C['weaker_test_false_positive']+=1
                                bad.setdefault('weaker',(n,list(r),x,h,list(p),tr,list(g)))
                            continue
                        assert trace and g in high and lifts==[g]
                        certified.add(p)
                        C['full_certificates']+=1
                        if not delta and any(r[E^u]>r[V&~u] for u,m,c in tr):
                            C['nonzero_local_charge_without_global_gain']+=1
                        for q in allq:
                            assert below(q,g)==below(projected[q],p)
                            C['equivalence_comparisons']+=1
                            if d[q]>h:C['infeasible_comparisons']+=1
                            if r[V]-projected[q][-1]<a:C['insufficient_trace_loss']+=1
                if certified==tops:
                    assert bij and test
                    C['simultaneous_certificates']+=1
                    for z in wins-tops:
                        num=sum(projected[q]==z for q in good)
                        C['lower_lifts_'+('zero' if not num else 'one' if num==1 else 'many')]+=1
    print('through',n,dict(C))
print('first charge counterexample',bad)

# Page 17. Over prime 101 the stated triple pattern agrees with the exact
# determinant pattern over Q. Also test the integer determinants directly.
ts=[1,-1,2,-2,3,-3,4]; vs=[(1,t,t*t) for t in ts]+[(0,1,0)]
r=lin(vs,101); V=127; x=128; E=255
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))
dep={sum(1<<i for i in t) for t in combinations(range(8),3) if det3(*(vs[i] for i in t))==0}
assert dep=={x|3,x|12,x|48}=={y for y in subsets(E,3) if r[y]<3}
assert minors(r,V)==uniform(7,3)
for z in [r,minors(r,V)]:
    assert all(z[y]==3 or z[-1-y]==3 for y in range(len(z)))
    p=bytes(min(2,w) for w in z)
    assert strong(z,p)
def rank2(pairs,loop=0):
    used=union(pairs)|loop
    groups=list(pairs)+list(bits(E^used))
    return bytes(min(2,sum(bool(y&g) for g in groups)) for y in range(E+1))
for pairs in [[5],[3,12]]:
    Vq=rank2(pairs)[:128]
    assert strong(minors(r,V),Vq)
    possible=[('loop',rank2(pairs,x)),('singleton',rank2(pairs))]
    for a in list(pairs)+list(bits(V^union(pairs))):
        possible.append((a,rank2([b for b in pairs if b!=a]+[a|x])))
    for _,z in possible:check_ranks(z);assert z[:128]==Vq
    lifts=[name for name,q in possible if strong(r,q)]
    assert lifts==(['singleton',64] if pairs==[5] else [])
    print('p.17 pair masks',pairs,'all rank-two lifts',lifts)
print('PASS')
