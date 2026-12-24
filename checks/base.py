"""Small exact matroid model. No input files. All ranks indexed by label masks."""
from itertools import combinations
from functools import lru_cache

def bits(s):
    while s:
        e=s&-s
        yield e
        s-=e

def subs(s):
    y=s
    while True:
        yield y
        if not y: return
        y=(y-1)&s

def subsets(s,k):
    return (sum(v) for v in combinations(bits(s),k))

def union(xs):
    r=0
    for x in xs: r|=x
    return r

def flat(r,X):
    return all(r[X|e]>r[X] for e in bits((len(r)-1)^X))

def cl(r,X):
    return X | sum(e for e in bits((len(r)-1)^X) if r[X|e]==r[X])

def allflats(r):
    return sum(1<<x for x in range(len(r)) if flat(r,x))

def strong(r,p):
    return all(r[x|e]-r[x]>=p[x|e]-p[x] for x in range(len(r)) for e in bits((len(r)-1)^x))

def below(p,q):
    return p[-1]<=q[-1] and all(x<=y for x,y in zip(p,q))

def maximal(ps):
    ps=set(ps)
    return frozenset(p for p in ps if not any(p!=q and below(p,q) for q in ps))

def dual(r):
    E=len(r)-1
    return bytes(x.bit_count()-r[E]+r[E^x] for x in range(E+1))

def uniform(n,k):
    return bytes(min(k,x.bit_count()) for x in range(1<<n))

def direct(r,p):
    return bytes(i+j for j in p for i in r)

def minors(r,visible,contract=0):
    return bytes(r[contract|x]-r[contract] for x in reversed(list(subs(visible))))

def lin(cols,q=2):
    # Prime fields, elimination on columns.
    def rk(mask):
        piv={}
        for e in bits(mask):
            x=list(cols[e.bit_length()-1])
            for i in range(len(x)):
                c=x[i]%q
                if not c: continue
                if i not in piv:
                    piv[i]=[v*pow(c,-1,q)%q for v in x]
                    break
                x=[(v-c*w)%q for v,w in zip(x,piv[i])]
        return len(piv)
    return bytes(rk(x) for x in range(1<<len(cols)))

def base_ranks(n):
    """Enumerate all nonempty equal-size basis systems satisfying exchange."""
    assert 0<=n<=6
    E=(1<<n)-1
    for k in range(n+1):
        sets=list(subsets(E,k))
        # For each pair encode the possible replacement bases for each loss.
        ids={x:1<<i for i,x in enumerate(sets)}
        rules=[]
        for x in sets:
            for y in sets:
                if (x&~y).bit_count()<2: continue
                for e in bits(x&~y):
                    rules.append((ids[x]|ids[y],sum(ids[(x^e)|z] for z in bits(y&~x))))
        def enum(yes,no,unknown):
            # Branch and propagate the exchange implications, pruning only contradictions.
            while True:
                changed=False
                for req,opt in rules:
                    if req&yes==req and not (yes&opt):
                        avail=opt&unknown
                        if not avail: return
                        if not (avail&(avail-1)):
                            yes|=avail
                            unknown^=avail
                            changed=True
                if not changed: break
            if not unknown:
                if yes:
                    Bs=[sets[b.bit_length()-1] for b in bits(yes)]
                    yield bytes(max((b&x).bit_count() for b in Bs) for x in range(E+1))
                return
            e=unknown&-unknown
            yield from enum(yes|e,no,unknown^e)
            yield from enum(yes,no|e,unknown^e)
        yield from enum(0,0,(1<<len(sets))-1)

@lru_cache(None)
def allranks(n):
    ans=tuple(base_ranks(n))
    assert len(set(ans))==len(ans)==(1,2,5,16,68,406,3807)[n]
    return ans

@lru_cache(None)
def quotients(n):
    rs=allranks(n)
    flats={r:allflats(r) for r in rs}
    ans={r:tuple(p for p in rs if not flats[p]&~flats[r]) for r in rs}
    if n<=4:
        assert all((p in ans[r])==strong(r,p) for r in rs for p in rs)
    return ans

def private(r,A):
    # Extended by loops off A.
    B=len(r)-1-A
    return bytes(r[B|x]-r[B] for x in range(len(r)))

def blocks(r):
    # Components by minimal nonempty rank-additive splits.
    E=len(r)-1
    while E:
        y=E
        for x in subs(E):
            if x and r[x]+r[E^x]==r[E]:
                y=x
        yield y
        E^=y

def cyclic(r,C):
    return all(r[C^e]==r[C] for e in bits(C))

def all_trees(n):
    """All laminar multisets of nonempty branch supports with free-matroid capacity.
    A tree is (mask, branch size, child indices) tuples by increasing mask.
    Equal copies form one chain, immediate attachment of labels is implicit."""
    assert 0<=n<=6
    E=(1<<n)-1
    def grow(tree,roots,height):
        yield tuple(tree),tuple(roots),max((height[i] for i in roots),default=0)
        if len(tree)==n: return
        for x in range(tree[-1][0] if tree else 1,E+1):
            if any((tree[i][0]&x) and (tree[i][0]&~x) for i in roots): continue
            child=tuple(i for i in roots if tree[i][0]&x)
            m=1+sum(tree[i][1] for i in child)
            if m>x.bit_count(): continue
            t=1+max((height[i] for i in child),default=0)
            rs=[i for i in roots if i not in child]+[len(tree)]
            yield from grow(tree+[(x,m,child)],rs,height+[t])
    yield from grow([],[],[])

def full_path(r,tree):
    return len(tree)==r[-1] and all(r[y]<=sum(bool(y&x) for x,m,c in tree) for y in range(len(r)))

def partial(r,tree):
    return all(m<=r[-1]-r[-1-x] for x,m,c in tree)

def greatest(r,tree,roots):
    def rank(y):
        vals=[]
        for x,m,children in tree:
            vals.append(min(r[(len(r)-1-x)|y]-r[-1-x],1+sum(vals[i] for i in children)))
        return sum(vals[i] for i in roots)
    return bytes(rank(y) for y in range(len(r)))

@lru_cache(None)
def depths(n):
    # Compute ordinary depth directly from path-union inequalities, without splits.
    rs=allranks(n)
    ans={r:n+1 for r in rs}
    for tree,roots,h in all_trees(n):
        for r in rs:
            if r[-1]==len(tree) and ans[r]>h and full_path(r,tree):
                ans[r]=h
    assert max(ans.values())<=n
    return ans

@lru_cache(None)
def optima(n):
    d=depths(n)
    out={}
    for r,qs in quotients(n).items():
        for h in range(n+1):
            top=max(p[-1] for p in qs if d[p]<=h)
            good=frozenset(p for p in qs if p[-1]==top and d[p]<=h)
            out[r,h]=(r[-1]-top,good,maximal(good))
    return out

@lru_cache(None)
def permutations_of_labels(n):
    from itertools import permutations
    E=(1<<n)-1
    return tuple(tuple(sum(v[e.bit_length()-1] for e in bits(x)) for x in range(E+1)) for v in permutations(bits(E)))

@lru_cache(None)
def orbits(n):
    rem=set(allranks(n)); families=[]
    while rem:
        r=min(rem)
        orbit={bytes(map(r.__getitem__,p)) for p in permutations_of_labels(n)}
        assert orbit<=rem
        rem-=orbit
        families.append((r,frozenset(orbit)))
    assert len(families)==(1,2,4,8,17,38,98)[n]
    return families

def check_ranks(r):
    E=len(r)-1
    assert r[0]==0
    for x in range(E+1):
        for e in bits(E^x):
            assert 0<=r[x|e]-r[x]<=1
            for f in bits((E^x)&(e-1)):
                assert r[x|e]+r[x|f]>=r[x]+r[x|e|f], (r,x,e,f)

@lru_cache(None)
def depth6():
    # No reliance on a split recurrence. Test one representative per orbit.
    reps=orbits(6)
    byrank=[[r for r,o in reps if r[-1]==t] for t in range(7)]
    opt={r:7 for r,o in reps}
    for tree,roots,h in all_trees(6):
        for r in byrank[len(tree)]:
            if opt[r]>h and full_path(r,tree): opt[r]=h
    assert max(opt.values())<=6
    return {x:opt[r] for r,o in reps for x in o}

def optset(r,d,qs,h):
    top=max(p[-1] for p in qs if d[p]<=h)
    good=frozenset(p for p in qs if p[-1]==top and d[p]<=h)
    return r[-1]-top,good,maximal(good)
