"""Finite regression examples only. These do not certify the general arguments."""
from functools import cache
from itertools import combinations, product

assert __debug__

def bits(mask):
    while mask:
        v = mask & -mask
        yield v
        mask ^= v

def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask
    yield 0

def demands(n, parent):
    # Vertices 1..n identify entering edges. Root 0 has no entering edge.
    verts = range(1, n+1)
    path = [0]
    for v in verts:
        path.append(path[parent[v]] | 1 << (v-1))
    branch = [0] + [sum(1 << (w-1) for w in verts if path[w] & (1 << (v-1))) for v in verts]
    children = [[v for v in verts if parent[v] == u] for u in range(n+1)]
    antichains = []
    for mask in range(1 << n):
        members = [b.bit_length() for b in bits(mask)]
        if all((path[v] & mask).bit_count() == 1 for v in members):
            antichains.append(members)
    depth = [p.bit_count() for p in path]
    count = 0
    for u in range(n+1):
        for t0 in range(depth[u]+1):
            force = sum(b for b in bits(path[u]) if depth[b.bit_length()] > t0)
            forced = [(force & b).bit_count() for b in branch]
            cuts = []
            for members in antichains:
                hit = [v for v in members if path[u] & (1 << (v-1))]
                outside = max(0, depth[hit[0]]-1-t0) if hit else max(0, depth[u]-t0)
                assert outside == (force & ~sum(branch[v] for v in members)).bit_count()
                cuts.append((members, outside))
            masks = [(r.bit_count(),[(r & b).bit_count() for b in branch])
                     for r in range(1 << n) if r & force == force]
            for d in product(*(range(b.bit_count()+1) for b in branch)):
                brute = {k for k,got in masks if all(got[v] >= d[v] for v in verts)}
                e = [0]*(n+1)
                for v in reversed(verts):
                    e[v] = max(0, d[v]-forced[v], sum(e[w] for w in children[v]))
                best = force.bit_count() + sum(e[v] for v in children[0])
                lhs = max(outside+sum(d[v] for v in members) for members,outside in cuts)
                assert lhs == best and brute == set(range(lhs,n+1))
                count += 1
    return count

def erasures():
    trees = checks = 0
    for n in range(6):
        for parents in product(*(range(v) for v in range(1,n+1))):
            trees += 1
            checks += demands(n,(0,)+parents)
    halves = (0.5,0.5)
    assert sum(halves) <= 1 and not any(all((r & b).bit_count() >= d for b,d in zip((1,2),halves))
                                        for r in (1,2))
    print('(43) verified by erasure subsets, recursion and antichains on',trees,'trees,',
          checks,'integer cases. Fractional sibling counterexample confirmed')

def conic():
    # Three-by-three determinants over the integers, then every one-element gain.
    def det(a,b,c):
        return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    pts = [(1,t,t*t) for t in (1,-1,2,-2,3,-3,4)] + [(0,1,0)]
    x = 1 << 7
    assert all(any(a[i]*b[j]!=a[j]*b[i] for i,j in combinations(range(3),2))
               for a,b in combinations(pts,2))
    tris = {sum(1<<i for i in s):det(*(pts[i] for i in s)) for s in combinations(range(8),3)}
    assert {t for t,r in tris.items() if r == 0} == {3|x,12|x,48|x}
    rank = [3 if any(r and t & s == t for t,r in tris.items()) else min(2,s.bit_count())
            for s in range(256)]
    def quotient(E, classes):
        q = [min(2,sum(bool(s & c) for c in classes)) for s in range(E+1)]
        return all(q[s|e]-q[s] <= rank[s|e]-rank[s] for s in range(E+1) for e in bits(E^s))
    lifts = []
    for classes in [list(bits(127)), [5]+list(bits(127^5)), [3,12]+list(bits(112))]:
        assert quotient(127,classes)
        options = {'loop':classes, 'singleton':classes+[x]}
        for c in classes:
            options[c] = [v if v!=c else v|x for v in classes]
        lifts.append({key for key,v in options.items() if quotient(255,v)})
    assert lifts == [{'singleton',64},{'singleton',64},set()]
    print('Conic after Theorem 8.3, three dependent triples and 2, 2, 0 rank-two lifts')

def theta_rank(m):
    # Graphic rank in K_{2,m}. Consecutive bits form a path.
    edges = [(i,j) for j in range(2,m+2) for i in range(2)]
    ranks = []
    for mask in range(1 << len(edges)):
        comp = list(range(m+2))
        for e in bits(mask):
            i,j = edges[e.bit_length()-1]
            comp = [comp[i] if c == comp[j] else c for c in comp]
        ranks.append(m+2-len(set(comp)))
    return ranks

def families(E, rank, optimal=True):
    # All nonempty cyclic sets of N, computed from P=N*. No reduction.
    cyclic = set()
    for c in subsets(E):
        if c and all(rank[(E^c)|e] > rank[E^c] for e in bits(c)):
            cyclic.add(c)
    @cache
    def solve(mask):
        if not mask:
            return {frozenset()}
        first = mask & -mask
        choices = set(solve(mask^first))  # unused
        for rem in subsets(mask^first):
            c = rem | first
            if c in cyclic:
                choices.update(f | {c} for f in solve(mask^c))
        if optimal:
            best = max(map(len,choices))
            choices = {f for f in choices if len(f)==best}
        return choices
    return solve(E)

def below(a,b):
    return sum(a) & ~sum(b) == 0 and all(sum(bool(c & d) for c in a) <= 1 for d in b)

def maxima(opts):
    return {a for a in opts if not any(a != b and below(a,b) for b in opts)}

def restore(rank, omit, k, total, top):
    E = len(rank)-1
    W, o = sum(omit), len(omit)
    r0, s = rank[E]-rank[W], rank[W]-o
    assert s >= 0 and s <= k
    full = families(E,rank)
    assert all(omit <= a for a in full)
    residual = families(E^W, {y:rank[y|W]-rank[W] for y in subsets(E^W)})
    t = len(next(iter(residual)))
    assert k-s == r0-t and rank[E]-(t+o) == s+r0-t == k
    assert {f | omit for f in residual} == full and len(full) == total
    assert all(below(a,b)==below(a|omit,b|omit) for a in residual for b in residual)
    assert {f | omit for f in maxima(residual)} == maxima(full) and len(maxima(full)) == top
    return full

def height_one():
    uniform = [min(4,x.bit_count()) for x in range(32)]   # P = U_{4,5}
    opts = families(31,uniform)
    sizes = lambda f: sorted(c.bit_count() for c in f)
    assert len(opts) == 25 and sum(sizes(f)==[2,2] for f in opts)==15
    assert len(maxima(opts)) == 10 and all(sizes(f)==[2,3] for f in maxima(opts))
    g = theta_rank(4)
    omit = frozenset((48,192))
    assert sum(g[v]-1 for v in omit)==2 and g[sum(omit)]-2==1
    assert restore(g,omit,1,1,1) == {frozenset((3,12,48,192))}
    budget = {f for f in families(255,g,False) if g[255]-len(f) <= 3}
    assert {frozenset((a,255^a)) for a in range(256)
            if all((a & c).bit_count()==1 for c in (3,12,48,192))} <= maxima(budget)
    # In K_{2,3}, restriction on the dual side admits two spurious pairings.
    g3 = theta_rank(3)
    assert len(families(15,g3)) == 3
    restore(g3,frozenset((48,)),1,1,1)
    # Direct sum with U_{4,5} and a loop in P. The unused label belongs at the root.
    combined = [g[s & 255]+uniform[(s >> 8) & 31] for s in range(1<<14)]
    full = restore(combined,omit,3,25,10)
    assert all(sum(f)==8191 for f in maxima(full))
    # Zero budget, dual rank zero, and a nonempty restored list at residual rank zero.
    assert restore([0]*8, frozenset(),0,1,1) == {frozenset()}
    fixed = frozenset(bits(63))
    assert restore([(s & 63).bit_count() for s in range(128)],fixed,0,1,1) == {fixed}
    print('Height one, 15 pair packings, 25 optima, 10 maximal. Joint shift, 625 order pairs,')
    print('budget maxima, wrong-minor control, root-only and six restored classes at zero checked')

def point_counts():
    # Illustration after Proposition 6.5. Signed Vandermonde minors give
    # the two relations. Test one representative per projective point.
    q = 11
    def count(last):
        t = [*range(7),last]
        def row(indices):
            v = [0]*8
            for j,i in enumerate(sorted(indices)):
                a,b,c = [t[k] for k in sorted(indices) if k != i]
                v[i] = (-1)**j * (b-a)*(c-a)*(c-b) % q
            assert all(sum(x * y**e for x,y in zip(v,t)) % q == 0 for e in range(3))
            return v[:5]
        pairs = [(row(A), row(set(range(8))-set(A))) for A in combinations(range(8),4) if 0 in A]
        assert len(pairs) == 35
        hits = 0
        for i in range(5):
            for suffix in product(range(q),repeat=4-i):
                y = (0,)*i + (1,) + suffix
                if any(all(sum(a*b for a,b in zip(v,y)) % q == 0 for v in pair) for pair in pairs):
                    hits += 1
        return hits * (q-1)
    assert [count(7),count(8)] == [40510,41010]
    print('Illustration after Proposition 6.5 over F_11, 40510 and 41010 nonzero vectors')

if __name__ == '__main__':
    conic()
    height_one()
    erasures()
    point_counts()
