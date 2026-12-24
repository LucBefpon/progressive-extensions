"""Compare exhaustive ranks against all full/partial trees up to n=5.
Then check splits and weak comparisons through n=6 (all labelled ranks)."""
from base import *
from collections import Counter,defaultdict
C=Counter()

def treechecks(n):
    E=(1<<n)-1; rs=allranks(n); qs=quotients(n); d=depths(n); O=optima(n)
    for r in rs:
        for h in range(n+1):
            a,good,top=O[r,h]
            assert all((p in good)==any(below(p,q) for q in top) for p in qs[r] if p[-1]==r[-1]-a)
    reached=defaultdict(set)
    profiles={};dims={}
    for tree,roots,h in all_trees(n):
        C['trees']+=1
        cov=bytes(sum(bool(x&y) for x,m,c in tree) for y in range(E+1))
        full={r for r in rs if len(tree)==r[-1] and below(r,cov)}
        for r in rs:
            test=partial(r,tree)
            if r[-1]==len(tree): assert test==(r in full)
            if not test: continue
            C['partial']+=1
            g=greatest(r,tree,roots)
            assert g in full and g in qs[r]
            assert all((p in full)==below(p,g) for p in qs[r] if p[-1]==len(tree))
            reached[r,g].add(h)
            if r[-1]-len(tree)==1:
                C['short']+=1
                tight={x for x,m,c in tree if r[-1]-r[-1-x]==m}
                tight={x for x in tight if not any(x!=y and x&~y==0 for y in tight)}
                q=bytes(sum(r[(E^x)|y]-r[E^x] for x in tight) for y in range(E+1))
                gap=r[E]-q[E]
                assert gap>=1 and q in qs[r] and profiles.setdefault((r,g),q)==q
                assert g==bytes(min(i,j+gap-1) for i,j in zip(r,q))
                bs=set(x for x in blocks(q) if q[x])
                for W in subs(E):
                    priv=private(r,W)
                    test=all(any(c&~b==0 for b in bs) for c in blocks(priv) if priv[c])
                    assert test==(g[E^W]<r[E^W])==(r[E^W]-q[E^W]==gap)
                    C['block_tests']+=1
            xsum=sum(r[-1]-r[-1-x]-g[-1]+g[-1-x] for x,m,c in tree)
            hsum=sum(min(r[-1]-r[-1-w]-size for w,size,_ in tree if not x&~w) for x,m,c in tree)
            assert xsum==hsum
            for t in range(h,n+1):
                if g in O[r,t][2]:
                    C['max_trees_at_h']+=1
                    assert dims.setdefault((r,g),xsum)==xsum<=t*(r[-1]-g[-1])
    for r in rs:
        for t in range(n+1):
            a,good,tops=O[r,t]
            assert all(min(reached[r,p])<=t for p in tops)
        short=[p for p in qs[r] if (r,p) in profiles]
        for p in short:
            for z in short:
                u=profiles[r,p];v=profiles[r,z]
                assert below(p,z)==strong(u,v)
                if p!=z and below(p,z): assert u[-1]>v[-1]
        # Full explicit test of the one-element extension submodularity and
        # choice of a small defining conjunction, including exclusion of the coloop.
        one=[p for p in qs[r] if p[-1]==r[-1]-1]
        for p in one:
            check_ranks(r+bytes(1+i for i in p))
            for z in one:
                assert bytes(map(max,p,z)) in qs[r]
        if d[r]==0: continue
        h=d[r]-1; a,good,tops=O[r,h]
        assert (a==1)==(sum(d[private(r,b)]==d[r] for b in blocks(r))==1)
        if a!=1: continue
        for p in tops:
            g=r[-1]-profiles[r,p][-1]
            assert 1<=g<=d[r]
            tau=g+1 if g<d[r] else max(1,d[r]-2)
            tests=[x for x in subs(E) if r[x]==x.bit_count()<=2**h and p[x]<r[x]]
            def works(tup):
                return union(tup).bit_count()<=2**(h+1) and all(
                  (all(z[x]<r[x] for x in tup))==below(z,p) for z in one+[r])
            assert any(works(T) for j in range(1,tau+1) for T in combinations(tests,j))
            C['defining_conjunctions']+=1

def splitchecks(n):
    E=(1<<n)-1; rs=allranks(n); qs=quotients(n); d=depths(n) if n<=5 else depth6()
    assert set(d)==set(rs)
    print('n',n,'matroids',len(rs),'depth histogram',dict(Counter(d.values())),'quotients',sum(map(len,qs.values())))
    for r in rs:
        check_ranks(r)
        for x in subs(E):
            if cyclic(r,x):assert x.bit_count()<=(x.bit_count()-r[x])*2**d[r]
    if n<2:return
    O={(r,h):optset(r,d,qs[r],h) for r in rs for h in range(max(d.values())+1)}
    def val(r,h):return O[r,min(h,maxh)]
    maxh=max(d.values())
    for A in range(1,(E+1)//2):
        B=E^A
        cut={r:(private(r,A),private(r,B),r[A]+r[B]-r[-1]) for r in rs}
        for r in rs:
            U,V,b=cut[r]
            for h in range(maxh+1):
                a,good,tops=val(r,h)
                # Independent direct optimum bounds for each choice.
                for c in range(min(b,h)+1):
                    i=val(U,h-c)[0];j=val(V,h-c)[0]
                    assert b-c+i+j>=a
                for p in good:
                    u,v,c=cut[p]
                    if c+max(d[u],d[v])>h:
                        if c>b:C['incompatible_c_gt_b']+=1
                        continue
                    C['compatible_splits']+=1
                    assert c<=b
                    i,gu,tu=val(U,h-c);j,gv,tv=val(V,h-c)
                    assert u in gu and v in gv and b-c+i+j==a
                    if p in tops:
                        assert u in tu and v in tv
                        assert p==bytes(min(rx,c+ux+vx) for rx,ux,vx in zip(r,u,v))
                        C['compatible_max_splits']+=1
                    if 0<c<b:C['intermediate_c']+=1
        if A==1:seen=defaultdict(set)
        for r in rs:
            U,V,b=cut[r]
            for h in range(maxh+1):
                for p in val(r,h)[1]:
                    u,v,c=cut[p]
                    if c+max(d[u],d[v])<=h:seen[r,h].add(p)
    for key,z in O.items():assert seen[key]==z[1]

for n in range(6):
    treechecks(n);splitchecks(n)
    print('through',n,dict(C))
splitchecks(6)
print('PASS',dict(C))
