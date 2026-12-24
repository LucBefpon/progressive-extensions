"""Dual height-one comparison, explicitly testing labelled order and joint shifts."""
from base import *
from collections import Counter
tot=Counter()

def classes(p):
    E=len(p)-1
    R=E; cs=[]
    for e in bits(E):
        if R&e and p[e]:
            c=sum(f for f in bits(R) if p[f] and p[e|f]==1)
            cs.append(c)
            R-=c
    assert all(p[y]==sum(bool(y&c) for c in cs) for y in subs(E))
    return tuple(sorted(cs))

def cyclic_families(n):
    E=len(n)-1
    cyclics=[x for x in range(1,E+1) if cyclic(n,x)]
    def rec(tail,cs):
        yield cs
        for i,c in enumerate(tail):
            yield from rec([x for x in tail[i+1:] if not x&c],cs+(c,))
    fs=list(rec(cyclics,()))
    pi=max(map(len,fs)); winners={cs for cs in fs if len(cs)==pi}
    tops={cs for cs in winners if not any(cs!=ds and all(any(c&~d==0 for d in ds) for c in cs) for ds in winners)}
    pack={cs for cs in winners if all(c.bit_count()-n[c]==1 for c in cs)}
    assert pack and tops
    return pi,winners,tops,pack

def list_residual(P,k):
    # Labels may have been contracted. Keep them as loops throughout.
    E=len(P)-1
    D=next(x for x in subs(E) if x.bit_count()==P[-1]==P[x])
    leaves=set()
    def visit(cs,pat,depth):
        tot['search_nodes']+=1
        assert depth<=k and all(p&~c==0 for p,c in zip(pat,cs))
        seen=0
        for j,c in enumerate(cs):
            if c&seen:
                if sum(P[-1]-P[-1-d] for d in cs)==len(cs): return
                x=(c&seen)&-(c&seen)
                i=next(i for i,b in enumerate(cs[:j]) if b&x)
                for u in (i,j):
                    b=E^cl(P,(E^cs[u])|x)
                    if not pat[u]&~b:
                        assert P[-1-b]==P[-1-cs[u]]+1
                        visit(cs[:u]+(b,)+cs[u+1:],pat,depth+1)
                return
            seen|=c
        leaves.add(tuple(sorted(cs)))
    def generate(wait,pat):
        if not wait:
            if len(pat)>=P[-1]-k:
                visit(tuple(E^cl(P,D^b) for b in pat),pat,0)
            return
        e=wait&-wait; tail=wait-e
        generate(tail,pat) # unused
        for s in subs(tail): generate(tail^s,pat+(e|s,))
    generate(D,())
    if not leaves: return None
    t=max(map(len,leaves)); leaves={cs for cs in leaves if len(cs)==t}
    return t,{cs for cs in leaves if not any(cs!=ds and all(any(c&~d==0 for d in ds) for c in cs) for ds in leaves)}

def onecopy(r,I,G):
    # Reachable owners, augment shortest path in the contraction by I.
    owners={}
    def ind(S): return r[S|I]==I.bit_count()+S.bit_count()
    while True:
        S=sum(owners.values())
        assert ind(S) and S.bit_count()==len(owners)
        reached=[i for i in bits(I) if i not in owners]
        prev={i:None for i in reached}
        def aug():
            for i in reached:
                for y in bits(G[i]&~(S|I)):
                    if ind(S|y): return i,y
                    for j,z in owners.items():
                        if j not in prev and ind((S^z)|y):
                            reached.append(j);prev[j]=(i,y)
        hit=aug()
        if hit is None: break
        while hit is not None:
            i,y=hit;owners[i]=y;hit=prev[i]
    T=sum(i for i in reached if i in owners)
    O=I-sum(owners)
    return sum(owners),T,O

def audit(P,brute,allcovers):
    E=len(P)-1; R=P[-1]; N=dual(P)
    pi,winners,tops,pack=cyclic_families(N); d=R-pi
    if brute is not None:
        a,good,high=brute
        assert a==d and {classes(p) for p in good}==winners and {classes(p) for p in high}==tops
    assert len(tops)<=(3*d+1)**(3*d)*2**d
    tot['P']+=1;tot['all_winners']+=len(winners);tot['maxima']+=len(tops)
    tot['max_packings']+=len(pack)
    if len(pack)!=len(tops): tot['different_counts']+=1
    for D in (x for x in subs(E) if x.bit_count()==P[x]==R):
        G={i:E^cl(P,D^i) for i in bits(D)}
        possible=[]
        for B in subs(D):
            I=D^B
            if sum(G[i].bit_count() for i in bits(I))==union(G[i] for i in bits(I)).bit_count():
                possible.append(B)
        # Always choose a valid cover at the supplied budget where possible.
        assert min(map(int.bit_count,possible))<=2*d
        if not allcovers:
            possible=sorted(possible,key=int.bit_count)[:1]
        for B in possible:
            tot['covers']+=1
            I=D^B
            L,T,O=onecopy(P,I,G)
            def rho(X): return P[union(G[i] for i in bits(X))]-X.bit_count()
            assert all(s.bit_count()<=rho(s) for s in subs(L))
            assert T.bit_count()==rho(T)==rho(T|O)
            assert all(not(X.bit_count()==rho(X)==rho(X|O)) or T&~X==0 for X in subs(L))
            assert L.bit_count()<=d
            W=union(G[i] for i in bits(O)); s=P[W]-O.bit_count()
            assert 0<=s<=T.bit_count()
            if s:tot['positive_shifts']+=1
            if sum(P[G[i]]-1 for i in bits(O))>s:tot['strict_joint_savings']+=1
            assert all(all(G[i] in cs for i in bits(O)) for cs in winners)
            Q=private(P,E^W)
            assert Q[-1]==B.bit_count()+L.bit_count()-s and dual(Q)==bytes(N[x&~W]+(x&W).bit_count() for x in range(E+1))
            def append(fams):
                return {tuple(sorted(cs+tuple(G[i] for i in bits(O)))) for cs in fams}
            t,all0,top0,packs0=cyclic_families(dual(Q))
            assert s+Q[-1]-t==d and append(all0)==winners and append(top0)==tops and append(packs0)==pack
            for k in range((B.bit_count()+1)//2,R+1):
                if L.bit_count()>k:
                    assert d>k
                    continue
                tot['thresholds']+=1
                ans=list_residual(Q,k-s)
                assert (d<=k)==(ans is not None)
                if ans is not None:
                    tt,z=ans
                    assert tt==t and append(z)==tops and len(z)<=(3*k+1)**(3*k)*2**k
                    if k==0 and O:tot['zero_budget_restorations']+=1
        if not allcovers: break
    return d,len(tops),len(pack)

for n in range(6):
    o=optima(n)
    for P in allranks(n): audit(P,o[P,min(n,1)],True)
    print('through',n,dict(tot))
print('U(1,5) dual',audit(dual(uniform(5,1)),None,True))
def theta(m):
    return lin([tuple(int(j==i or (j==m and a)) for j in range(m+1)) for i in range(m) for a in (0,1)])
# Additional arbitrary-field and nonrepresentable inputs. P is the star side.
v=bytes(3 if x in (15,51,195,60,204) else min(4,x.bit_count()) for x in range(256))
for label,P,ac in [('theta3',theta(3),True),('theta4',theta(4),True),
                    ('theta3+U(1,5) dual',direct(theta(3),dual(uniform(5,1))),False),
                    ('Vamos',v,True),('Fano',lin([tuple((i>>j)&1 for j in range(3)) for i in range(1,8)]),True)]:
    check_ranks(P)
    print(label,'(deficit,maxima,packings)',audit(P,None,ac))
print('PASS',dict(tot))
