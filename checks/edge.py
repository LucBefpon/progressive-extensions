"""Equation (4) as a full rank table, independently compared to a token queue."""
from base import *
from collections import Counter
C=Counter()
for n in range(5):
    E=(1<<n)-1
    for tree,roots,h in all_trees(n):
        m=len(tree)
        desc=[]
        for i,(X,k,ch) in enumerate(tree):
            desc.append((1<<i)|union(desc[j] for j in ch))
        leafonly=not m or union(X for X,k,ch in tree if not ch)==E
        for r in allranks(n):
            if not full_path(r,tree):continue
            C['full_trees']+=1;C['leaf_trees']+=leafonly
            rank=[]
            for F in range(1<<m):
                # Contract exactly F. Each surviving branch keeps its support.
                contracted=[];top=[]
                for i,(X,k,ch) in enumerate(tree):
                    if (1<<i)&F:continue
                    kids=tuple(j for j in top if contracted[j][0]&X)
                    contracted.append((X,k-(F&desc[i]).bit_count(),kids))
                    top=[j for j in top if j not in kids]+[len(contracted)-1]
                p=greatest(r,contracted,top)
                rank.extend(F.bit_count()+a for a in p)
                if not F:assert p==r
                if not leafonly:continue
                for Y in subs(E):
                    # Tokens assigned at bottom endpoints of each entire unary segment.
                    def send(i):
                        X,k,ch=tree[i]
                        tokens=(F>>i)&1
                        while len(ch)==1:
                            i=ch[0];tokens+=(F>>i)&1
                            assert X==tree[i][0]
                            ch=tree[i][2]
                        q=r[(E^X)|Y]-r[E^X]
                        tokens+=q-sum(r[(E^tree[j][0])|Y]-r[E^tree[j][0]] for j in ch)
                        assert tokens>=0
                        length=k-sum(tree[j][1] for j in ch)
                        return max(0,tokens+sum(send(j) for j in ch)-length)
                    tameness=(r[Y]==Y.bit_count() and not sum(send(i) for i in roots))
                    assert tameness==(p[Y]==Y.bit_count())
                    C['token_tests']+=1
            check_ranks(rank)
            assert rank[-1]==rank[len(rank)-len(r)]==m
            for e in bits(E):
                path=sum(1<<i for i,(X,k,ch) in enumerate(tree) if X&e)
                assert rank[(path<<n)|e]==path.bit_count()
            C['all_mixed_sets']+=len(rank)
print('PASS',dict(C))
