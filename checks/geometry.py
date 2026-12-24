"""Exhaustive small field checks, using kernels as subspaces of the column span.
Also enumerate the two 11-element-field union counts in different coordinates."""
from base import *
from itertools import product
from collections import Counter
from math import prod,comb

def rref_spaces(n,a,q):
    # Pivots, then free entries after each pivot outside pivot columns.
    for ps in combinations(range(n),a):
        idx=[(i,j) for i,p in enumerate(ps) for j in range(p+1,n) if j not in ps]
        for values in product(range(q),repeat=len(idx)):
            mat=[[int(j==p) for j in range(n)] for p in ps]
            for (i,j),v in zip(idx,values):mat[i][j]=v
            yield ps,mat

def eliminate(columns,pivots,rows,q):
    return [tuple((c[j]-sum(c[p]*v[j] for p,v in zip(pivots,rows)))%q for j in range(len(c))) for c in columns]

@lru_cache(None)
def gaussian(n,k,q):
    if k<0 or k>n:return 0
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))

def spaces(r,tr,roots,q):
    def pair(u,A,v,B):
        counts=Counter()
        for s,t in product(A,B):
            for z in range(min(u-s,v-t)+1):
                counts[s+t+z]+=A[s]*B[t]*gaussian(u-s,z,q)*gaussian(v-t,z,q)*prod(q**z-q**i for i in range(z))
        return counts
    dp=[]
    for x,m,ch in list(tr)+[(len(r)-1,0,roots)]:
        u=r[-1]-r[-1-x]
        w=u-sum(dp[i][0] for i in ch)
        a={j:gaussian(w,j,q) for j in range(w+1)}
        for i in ch:
            v,b=dp[i]
            a=pair(w,a,v,b);w+=v
        assert w==u
        dp.append((u,{j:v for j,v in a.items() if j>=m}))
    return dp[-1][1][len(tr)]

def test(columns,q):
    n=len(columns);r=lin(columns,q); R=r[-1];D=depths(n);O=optima(n)
    check_ranks(r)
    assert R==len(columns[0])
    trees={}
    for tr,roots,t in all_trees(n):
        if not partial(r,tr):continue
        if len(tr)!=R-O[r,t][0]:continue
        g=greatest(r,tr,roots)
        if g in O[r,t][2]:trees.setdefault(g,(tr,roots))
    for h in range(D[r]+1):
        a,good,tops=O[r,h]
        kernels=Counter()
        for ps,rows in rref_spaces(R,a,q):
            p=lin(eliminate(columns,ps,rows,q),q)
            assert p[-1]==R-a and strong(r,p)
            kernels[p]+=1
            assert (p in good)==any(below(p,t) for t in tops)
        assert sum(kernels.values())==gaussian(R,a,q)
        missing=0
        for p in tops:
            tr,roots=trees[p]
            count=sum(v for z,v in kernels.items() if below(z,p))
            assert count==spaces(r,tr,roots,q)
            dim=sum(r[-1]-r[-1-x]-p[-1]+p[-1-x] for x,m,c in tr)
            assert dim<=a*h and q**dim<=count and count*(q-1)**dim<=q**(2*dim)
            if q>=comb(n,min(R-a,2**h)):assert kernels[p]>0
            if not kernels[p]:missing+=1
        print('field',q,'n/R/h/a',n,R,h,a,'spaces',sum(kernels.values()),'maxima',len(tops),'unattained',missing)

def section65(u):
    P=11;tt=list(range(7))+[u]
    cols=[tuple(pow(t,i,P) for i in range(5)) for t in tt]
    assert lin(cols,P)==uniform(8,5)
    # In this unscaled representation, the annihilator of span(A) has
    # coefficient vector of prod(T-t) for the four points of A.
    def ann(A):
        v=[1]
        for e in bits(A):
            t=tt[e.bit_length()-1]
            v=[(x-t*y)%P for x,y in zip([0]+v,v+[0])]
        assert all((sum(a*b for a,b in zip(v,c))%P==0)==bool(A&(1<<i)) for i,c in enumerate(cols))
        return v
    pairs=[(ann(A),ann(A^255)) for A in subsets(255,4) if A&1]
    assert len(pairs)==35
    # Count normalized projective points only.
    hist=Counter()
    for _,(y,) in rref_spaces(5,1,P):
        def dot(v):return sum(i*j for i,j in zip(v,y))%P
        mult=sum(dot(a)==0 and dot(b)==0 for a,b in pairs)
        hist[mult]+=1
    assert sum(hist.values())==16105 and sum(i*n for i,n in hist.items())==35*133
    print('u',u,'projective multiplicities',sorted(hist.items()),'nonzero union',10*(16105-hist[0]))
    return 10*(16105-hist[0])

for q in (2,3,5):
    test([(1,0),(0,1),(1,1)],q)
    test([(1,0,0),(0,1,0),(1,1,0),(0,0,1),(1,0,1)],q)
    test([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)],q)
    test([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,0)],q)
assert (section65(7),section65(8))==(40510,41010)
print('PASS')
