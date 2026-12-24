"""Finite checks of the basis guide, the rank cut test and the decoding/scale steps.
These are separate checks of identities, not a timing benchmark."""
from base import *
from itertools import product
from collections import Counter
from fractions import Fraction
import random
random.seed(23611)
C=Counter()

def audit(r,D):
    E=len(r)-1;Y=E^D
    def support(B,y):
        return sum(b for b in bits(B) if r[(B^b)|y]==r[-1])
    S={y:support(D,y) for y in bits(Y)}
    for y,s in S.items():
        for A in subs(D):
            assert bool(s&A)==(r[(D^A)|y]==(D^A).bit_count()+1)
            C['bisection']+=1
    # Branch over all allowed supports in a descending guide chain. A
    # support seen later cannot contain an element of an unrelated component.
    def explore(remaining,prev,seq):
        for y,s in S.items():
            v=s&remaining
            if not v or (seq and not s&prev):continue
            new=seq+[(y,v)]
            B=D;old=y|s;held=y|v
            for j in range(len(new)-2,0,-1):
                z,w=new[j];b=min(bits(w&S[new[j+1][0]]))
                a=min(bits(new[j-1][1]&S[z]))
                assert b&old and S[z]==support(B,z)
                if old&a:
                    held|=b
                else:
                    B=(B^b)|z
                    assert r[B]==r[-1]
                    fresh=support(B,y)|y
                    assert (old^(z|S[z]))&~fresh==0
                    C['pivot_exchanges']+=1
                    C['strict_symmetric_inclusions']+=fresh!=(old^(z|S[z]))
                    held|=z;old=fresh
                assert a&old and held&~old==0
            assert old.bit_count()>=v.bit_count()+len(new)
            C['guide_prefixes']+=1
            explore(remaining^v,v,new)
    explore(D,0,[])
    for B in subs(Y):
        f={x:r[(D^x)|B]-(D^x).bit_count() for x in subs(D)}
        for e in bits(D):
            assert f[e]==int(any(S[y]&e for y in bits(B)))
        for U in subs(D):
            for V in subs(D^U):
                cross=any((s&U) and (s&V) for s in S.values())
                if f[U]+f[V]!=f[U|V]:
                    assert cross
                    C['failed_cut']+=1
                else:
                    C['success_with_crossing']+=cross
                    assert all(f[i]+f[j]==f[i|j] for i in subs(U) for j in subs(V))
                C['rank_cuts']+=1
    # Any A for which supports don't join the remaining parts gives the
    # separation used by the guide. Check all such partitions, then arbitrary
    # restrictions in the merge argument follow by diminishing returns.
    for A in subs(D):
        for P in subs(D^A):
            Q=D^(P|A)
            if any(s&P and s&Q for s in S.values()):continue
            flexible=union(y for y,s in S.items() if not s&~A)
            fixed=union(y for y,s in S.items() if s&P)
            for opt in subs(flexible):
                U=P|fixed|opt;V=E^(A|U)
                assert r[A|U]+r[A|V]==r[E]+r[A]
                C['guide_partitions']+=1

for n in range(7):
    for r in (allranks(n) if n<6 else (rep for rep,o in orbits(n))):
        for D in subs(len(r)-1):
            if D.bit_count()==r[-1]==r[D]:
                C['bases']+=1
                audit(r,D)
print('support/guide PASS',dict(C))

# A dense independent-basis example over F_3 where one exchange gives strict
# containment of the symmetric difference, followed by a sparse long chain.
basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
R=lin(basis+[(1,0,0,0),(1,1,1,0),(0,1,-1,1)],3)
B=15^2^32
fresh=64|sum(b for b in bits(B) if R[(B^b)|64]==4)
assert fresh==1|4|8|32|64 and (64|2|4|8)^(32|1|2|4)==fresh^4
print('ternary exchange: strict inclusion, mask',fresh)
for n in [4,6,8]:
    basis=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    cols=basis+[tuple(int(j==i or j==i+1) for j in range(n)) for i in range(n-1)]
    # Full rank table is small. Verify the certificate on the chain directly.
    R=lin(cols,3);D=(1<<n)-1
    cn=1<<(2*n-2); B=D
    for j in range(n-3,0,-1):
        b=1<<(j+1);e=1<<(n+j)
        B=(B^b)|e; assert R[B]==n
    C0=cn|sum(b for b in bits(B) if R[(B^b)|cn]==n)
    assert C0.bit_count()>=n and cyclic(R,C0) and R[C0]==C0.bit_count()-1
    print('chain basis',n,'circuit',C0.bit_count())

def coins(p):
    j=1
    while j*2**(j-1)<p:j+=1
    idx=sorted([(s,i) for s in range(1,1<<j) for i in range(s.bit_count())],key=lambda z:-z[0].bit_count())[:p]
    accepts={z:set([t for t in subs(z[0]) if t.bit_count()%2==0][:1<<z[1]]) for z in idx}
    matrix=[[int((t&s) in accepts[s,i]) for s,i in idx] for t in range(1<<j)]
    variants=range(1<<p) if p<=10 else [0,(1<<p)-1]+[random.getrandbits(p) for i in range(20)]
    for x in variants:
        a=[sum(row[i] for i in range(p) if x>>i&1) for row in matrix]
        out=0
        for s in sorted(set(z[0] for z in idx),key=int.bit_count,reverse=True):
            total=sum((-1)**((s&t).bit_count())*b for t,b in enumerate(a))
            assert total%(1<<(j-s.bit_count()))==0
            val=total>>(j-s.bit_count())
            for i,(ss,k) in enumerate(idx):
                if s==ss and val>>k&1:
                    out|=1<<i
                    a=[b-row[i] for b,row in zip(a,matrix)]
        assert out==x and not any(a)
        C['decodes']+=1
for p in [1,2,3,4,5,6,7,8,9,10,13,32,64,129]:coins(p)

def scales(N,m):
    # An incidence matrix of a binary representation with an identity basis.
    degree=[min(N,(0,1,2,3,4,6,10,16,32,64,128,N)[i%12]) for i in range(m)]
    truth=[set(random.sample(range(N),d)) for d in degree]
    rows=set(range(m));a=1;account=0
    while rows:
        ma=len(rows);account+=a*ma
        cand={x:set(range(N)) for x in rows}
        rounds=2*((2*N-1)//a).bit_length()
        for rnd in range(rounds):
            live=[x for x in rows if len(cand[x])>64*a]
            if not live:break
            num=8*a;counts={x:[0]*num for x in live};bins=[set() for i in range(num)]
            # Minimize the weighted number of new same-bin pairs.
            from math import lcm
            scale=lcm(*(len(cand[x]) for x in live))
            costs={x:scale//len(cand[x]) for x in live}
            for e in range(N):
                involved=[x for x in live if e in cand[x]]
                v=min(range(num),key=lambda i:sum(counts[x][i]*costs[x] for x in involved))
                bins[v].add(e)
                for x in involved:counts[x][v]+=1
            total=0
            for x in live:
                s=len(cand[x]);var=Fraction(sum((num*i-s)**2 for i in counts[x]),s*num*num)
                total+=var
                for block in bins:
                    if not truth[x]&block:cand[x]-=block
                assert truth[x]<=cand[x]
                if var<=8 and degree[x]<=a:assert len(cand[x])*2<s
            assert total<=ma
            C['conditional_rounds']+=1
        rows={x for x in rows if len(cand[x])>64*a}
        assert 4*len(rows)<=ma+4*sum(d>a for d in degree)
        a*=2
        assert a<=max(2,2*N)
    assert account<=2*m+8*sum(degree)
    print('scales N,m,weighted sum,bound',N,m,account,2*m+8*sum(degree))
for N,m in [(65,10),(151,31),(345,40),(513,60)]:scales(N,m)
print('PASS decodes',C['decodes'],'conditional rounds',C['conditional_rounds'])
