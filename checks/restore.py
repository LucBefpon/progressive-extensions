"""Targeted, exact movement cases. The side decompositions are specified by hand.
Run the movement after the choice of active levels, including one common marking.
No files or external packages. Binary or ternary column supports are sparse."""
from base import bits,union
from functools import lru_cache
from itertools import combinations

class Tree:
    def __init__(self):
        self.par=[0]; self.at=[0]; self.path=[()]; self.E=[]
    def add(self,p,lab=0):
        i=len(self.par);self.par.append(p);self.at.append(lab)
        self.path.append(self.path[p]+(i,));self.E.append(i)
        return i
    def build(self):
        self.X=self.at[:]; self.B=[set([i]) for i in range(len(self.par))]
        self.ch=[[] for x in self.par]
        assert sum(x.bit_count() for x in self.at)==union(self.at).bit_count()
        for i in reversed(self.E):
            p=self.par[i]; self.B[p]|=self.B[i];self.X[p]|=self.X[i];self.ch[p].append(i)
        self.m=[len(b) for b in self.B];self.m[0]-=1
        self.d=list(map(len,self.path));self.t=max(self.d)
        return self
    def pad(self,D,F):
        need={};chosen=set(F)
        for i in reversed(self.E):
            C=self.B[i]
            extra=max(0,D[i]-len(C&chosen))
            slack=sorted(C-chosen,reverse=True)
            assert extra<=len(slack)
            chosen.update(slack[:extra])
            # Independent max-plus form of the antichain price.
            need[i]=max(D[i],int(i in F)+sum(need[j] for j in self.ch[i]))
        assert len(chosen)==sum(need[j] for j in self.ch[0])
        return chosen
    def merged(self,del_edges,u,G,new):
        R=Tree(); proj={0:0};R.at[0]=self.at[0]&~G
        for i in self.E:
            p=proj[self.par[i]]
            proj[i]=p if i in del_edges else R.add(p)
            R.at[proj[i]]|=self.at[i]&~G
        into={0:proj[u]};R.at[into[0]]|=new.at[0]
        for i in new.E:into[i]=R.add(into[new.par[i]],new.at[i])
        return R.build()

class Model:
    def __init__(self,q):
        self.prime=q;self.vec=[];self.dim=0
    def axis(self):
        a=self.dim;self.dim+=1;return a
    def col(self,*supp):
        v={i:1 for i in supp}
        self.vec.append(v)
        return 1<<(len(self.vec)-1)
    def pair(self,*coeff):
        a=self.axis(); l=self.col(a);h=self.col(a)
        self.vec[-1].update(coeff)
        return l|h
    @lru_cache(20000)
    def r(self,mask):
        piv={};q=self.prime
        for e in bits(mask):
            v=self.vec[e.bit_length()-1].copy()
            while v:
                i=max(v); c=v[i]
                if i not in piv:
                    piv[i]={j:k*pow(c,-1,q)%q for j,k in v.items()}
                    break
                for j,k in piv[i].items():
                    w=(v.get(j,0)-c*k)%q
                    if w:v[j]=w
                    else:v.pop(j,None)
        return len(piv)
    def labels(self):return (1<<len(self.vec))-1

def case(kind):
    M=Model(3 if kind=='first-bad' else 2);r=M.r
    t=Tree();h=2;data=[];A=0
    # Data is a list of (budget, component depth, unmarked side, D_i, earlier layers, gamma).
    # Each positive rank private component here is a parallel pair, or contains a
    # triangle and has the displayed two-level tree, proving the chosen depth.
    if kind=='fork':
        h=1
        u=M.axis()
        A=M.pair((u,1))
        layers=[[M.pair((u,1))] for _ in range(18)]
        D=M.pair((u,1));x=max(bits(D));side=M.labels()^A
        data=[(1,1,side,D,layers,16)]
        left=t.add(0,sum(min(bits(l[0])) for l in layers+[ [A],[D] ]))
        t.add(0,sum(max(bits(l[0])) for l in layers+[ [A] ]))
        Qn=20
    elif kind=='first-bad':
        h=1
        u,v=M.axis(),M.axis()
        U,V=M.col(u),M.col(v);A=U|V
        layers=[[M.pair((v,1)),M.pair((u,1),(v,1)),M.pair((u,1),(v,2))] for _ in range(37)]
        D=M.pair((u,1));x=max(bits(D));side=M.labels()^A
        data=[(1,1,side,D,layers,16)]
        a=t.add(0)
        t.add(a,U|(D^x)|sum(max(bits(c)) for l in layers for c in l))
        t.add(0,V|sum(min(bits(c)) for l in layers for c in l))
        Qn=45
    elif kind in ('nested','incomparable','single-price','few-edges'):
        u=M.axis();U=M.col(u);A=U
        siblings=[]; component=[]
        for _ in range(18 if kind in ('single-price','few-edges') else 8):
            v=M.axis(); b=M.col(v)|M.col(v,u);pair=M.pair((v,1))
            siblings.append([b|pair]);component.append((b,[pair]))
        if kind in ('single-price','few-edges'):
            v=M.axis();b=M.col(v)|M.col(v,u);pair=M.pair((v,1))
            D=b|pair;x=max(bits(b));component.append((b,[pair]))
            data=[(2,2,M.labels()^A,D,siblings,16)]
            y=t.add(t.add(0),M.labels()^x)
            Qn=38 if kind=='single-price' else 0
        else:
            v,y=M.axis(),M.axis()
            V=M.col(v);Y=M.col(y)|M.col(y,u);link=M.col(y,v)
            inner=[M.pair((v,1)) for _ in range(14)]
            D=V|Y|link|union(inner);x=max(bits(inner[-1]))
            component.append((V,[Y|link]+inner))
            # The split at cost 1 is (V,Y,link) versus all inner pairs.
            data=[(2,2,M.labels()^A,D,siblings,6),(1,1,union(inner),inner[-1],[[b] for b in inner[:-1]],11)]
            if kind=='nested':
                t.add(t.add(t.add(0)),M.labels()^x)
            else:
                t.add(t.add(0),U|Y|union(l[0] for l in siblings))
                t.add(t.add(t.add(0)),(V|link|union(inner))^x)
            Qn=34
    else:raise AssertionError
    E=M.labels();H=h+(1 if kind=='fork' else A.bit_count())
    # Introduce an outside direct summand. Lose one rank on the outside.
    z=M.col(M.axis());t.at[0]|=z
    for num in range(Qn):
        parent=y if kind=='single-price' else left if kind=='fork' and num==0 else 0
        t.add(parent,M.col(M.axis()))
    Q=M.labels()^E;U=Q|E;V=U^x
    p=lambda S:r(S&~z)
    delta=r(U)-r(V);t.build()
    assert t.X[0]==V and p(V)==r(V)-1 and p(A|Q)==r(A|Q)-1
    assert r(U)-r(A|Q)==r(E)-r(A)
    assert t.t>=h and len(t.E)<=p(V)
    assert all(t.m[i]<=p(V)-p(V^t.X[i]) for i in t.E)
    assert delta==0 and sum(a[-1] for a in data)>5*H
    private=lambda b:r(E)-r(E^b)
    beta=lambda b:r(b)-private(b)
    def kap(i,C):
        Y=(V^t.X[i])&E
        return r(Y|C)+r(Y|(E^C))-r(Y)-r(E)
    infos=[]
    def visit(level):
        hi,di,side,D,layers,gamma=level
        L=[c for layer in layers for c in layer];al=L+[D]
        assert sum(al)==union(al)==side
        assert sum(private(c) for c in al)==private(side)
        a=beta(D);b=beta(side);c=b-a
        assert a==1 and b<=H-hi and all(beta(j)==a for j in L)
        assert (len(layers)+c)//(c+1)-c-(hi-di)-2==gamma
        def excess(js):return r(union(js))-sum(private(k) for k in js)
        def spans(js,d):return excess(set(js)|{d})==excess(js)
        # For b=1 all boundary lines coincide. For b=2 every layer has
        # three distinct lines. Any later line is covered or forces an earlier miss.
        for layer in layers:
            if b==1:assert len(layer)==1 and spans(layer,D)
            else:
                assert b==2 and len(layer)==3 and all(excess(s)==2 for s in combinations(layer+[D],2))
        zero={i:{k for k in al if kap(i,k)==0} for i in t.E}
        for i in t.E:
            assert all((j in zero[i])==spans(zero[i],j) for j in al)
        req={i for i in t.E if D not in zero[i]};assert req
        v=0;limit=t.t-di
        while t.d[v]<limit:
            ws=sorted(req.intersection(t.ch[v]));assert ws
            if len(ws)>1:break
            v=ws[0]
        ws=sorted(req.intersection(t.ch[v]));assert ws
        w=ws[0];w2=ws[1] if t.d[v]<limit else w
        assert (w!=w2)==(kind=='fork')
        path=(0,)+t.path[v][:max(0,t.t-hi)]
        safe={}
        for pos in path:
            safe[pos]=set(al)
            for i in t.E:
                if i not in t.path[pos] and i not in t.B[pos]:safe[pos]&=zero[i]
            assert D in safe[pos]
        assert len({frozenset(s) for s in safe.values()})<=c+1
        bad=next((pos for pos in path if not spans(set(L)&safe[pos],D)),None)
        S=zero[w2] if bad is None else {j for j in al if spans(set(L)&safe[bad],j)}
        choices=[next(j for j in layer if j not in S|zero[w]) for layer in layers]
        pos={j:max((v for v in path if not j&~t.X[v]),key=t.d.__getitem__) for j in choices}
        for j in choices:
            assert t.X[w]&j and j in safe[pos[j]] and spans(set(L)&safe[pos[j]],D)
            if bad is not None:assert t.d[pos[j]]<t.d[bad]
        group=max(([j for j in choices if safe[pos[j]]==safe[v]] for v in path),key=len)
        leader=max(group,key=lambda j:t.d[pos[j]]);vi=pos[leader]
        res={leader}
        for j in L:
            if j in safe[vi] and not spans(res,j):res.add(j)
        assert spans(res,D) and all(spans(res,j) for j in group)
        counted=set(group)-res
        assert len(res)<=c+1 and len(counted)-(hi-di+1)>=gamma
        marks=t.path[w][:t.d[vi]+hi-di+1]
        infos.append((vi,leader,res,counted,marks,gamma))
        return bad
    bads=[visit(row) for row in data]
    assert (bads[0] is not None)==(kind=='first-bad')
    G=data[0][3]|union(infos[0][2]|infos[0][3])
    assert all(not kap(j,G) for j in t.E if j not in t.path[infos[0][0]] and j not in t.B[infos[0][0]])
    I=[c for info in infos for c in info[3]]
    assert sum(c.bit_count() for c in I)==union(I).bit_count()
    K=G^union(I);Km=K^x;F=E^G
    assert all(not union(info[2])&~Km for info in infos)
    P=lambda s:r(F|s)-r(F)
    a=P(G);ap=P(G^x);ast=sum(private(c) for c in I)
    b=beta(G);g=lambda s:r(s)-P(s)
    assert r(G)==r(K)+ast and a==P(K)+ast and ap==P(Km)+ast
    assert g(Km)==g(K)==b and r(K)-r(Km)==delta==a-ap
    for c in I:
        assert r(Km|c)-r(Km)==private(c)==P(Km|c)-P(Km)
    for j,(v,lead,*_) in enumerate(infos):
        sigma=beta(data[0][2])+h-beta(data[j][3])-data[j][0]
        assert g(lead)>=b-sigma and lead&~t.X[v]==0
    # Fresh tree of the moved group.
    fresh=Tree()
    if kind in ('first-bad','fork'):
        for c in [data[0][3]]+list(infos[0][2]|infos[0][3]):fresh.add(0,c)
    else:
        for root,ps in component:
            i=fresh.add(0,root)
            for j in ps:fresh.add(i,j)
    fresh.build()
    assert fresh.X[0]==G and a==len(fresh.E) and fresh.t==h
    assert all(fresh.m[i]<=a-P(G^fresh.X[i]) for i in fresh.E)
    # Check all new exterior inequalities in the ambient and visible ranks.
    def follows(new):
        assert new.t<=t.t and len(new.E)==len(t.E)+delta and new.X[0]==U
        for i in new.E:
            D=U^new.X[i]
            assert new.m[i]<=p(V)+delta-p(D&V)-(r(D)-r(D&V))
    if len(t.E)<ap:
        # Contract the unchosen private edges. All other labels go to the root.
        small=fresh.merged(set(fresh.E[len(t.E)+delta:]),0,0,Tree().build())
        small.at[0]|=U^G
        follows(small.build())
        print(kind,'PASS partial fallback',len(t.E),'<',ap)
        return
    # Mark once in the indicated direct sum (decisions below do not use these pivots).
    L=V^union(I)
    def splitrank(s):return p(s&L)+p(L|s)-p(L)
    piv={};chosen=0
    for i in reversed(t.E):
        block=(V^t.X[i])|chosen
        trial=list(bits(t.X[i]&union(I)))+list(bits(t.X[i]&~union(I)))
        e=next(e for e in trial if splitrank(block|e)>splitrank(block))
        chosen|=e;piv[i]=e
    actual={i:sum(bool(piv[j]&union(I)) for j in t.B[i]) for i in t.E}
    def nu(C,xs):
        return r(E)-r(E^(xs&C))
    pi={i:0 for i in t.E}
    for v,lead,res,cs,marks,score in infos:
        for C in cs:
            edges=[i for i in t.E if piv[i]&C]
            assert len(edges)<=private(C)
            if len(edges)==private(C):
                first=min(edges,key=t.d.__getitem__)
                assert first in marks and C&~t.X[first]==0
        for i in t.E:
            q=min(sum(nu(C,t.X[i]) for C in cs),len(t.B[i].intersection(marks))+sum(min(nu(C,t.X[i]),private(C)-1) for C in cs))
            assert sum(bool(piv[j]&union(cs)) for j in t.B[i])<=q
            pi[i]+=q
    last=infos[0][0];stopped=False
    for v,*_ in infos[1:]:
        if v==0 or v in t.path[last]:continue
        if v in t.B[last]:last=v
        else:stopped=True;break
    assert stopped==(kind=='incomparable')
    force=set(t.path[last][t.t-fresh.t:])
    assert bool(force)==(kind=='nested')
    d0={};d1={};d={}
    for i in t.E:
        on=i in t.path[last];S=t.X[i]
        d0[i]=ap-P((G^x)&~S)+(0 if on else kap(i,G))
        r1=P if on else r
        d1[i]=pi[i]+r1(Km)-r1(Km&~S)
        D=(V^S)&~G if on else (V^S)|G
        eta=t.m[i]+a*on-(p(V)+delta-p(D&V)-r(D)+r(D&V))
        assert actual[i]<=pi[i] and eta<=min(d0[i],d1[i])
        d[i]=min(t.m[i],d0[i],d1[i])
    oldprice=len(t.pad({i:min(t.m[i],d0[i]) for i in t.E},force))
    erase=t.pad(d,force);price=len(erase)
    assert price<=ap
    if kind=='single-price':assert oldprice>ap
    erase.update(sorted(set(t.E)-erase)[:ap-price])
    follows(t.merged(erase,last,G,fresh))
    print(kind,'PASS local labels',E.bit_count(),'outside',Q.bit_count(),'scores',[a[-1] for a in data],
          'positions',[q[0] for q in infos],'first bad',bads,'counted',len(I),'marked',sum(bool(e&union(I)) for e in piv.values()),
          'forced',sorted(force),'d0/joint/budget',oldprice,price,ap)

def short_visible(mode):
    M=Model(2);r=M.r;t=Tree();fresh=Tree()
    if mode in ('full-below-h','strict-ambient'):
        h=2;k=1
        u=M.axis();A=M.col(u);t.at[0]=A
        ps=[M.pair((u,1)) for _ in range(20)]
        G=ps[-1];x=max(bits(G))
        for pair in ps:t.add(0,pair&~x)
        fresh.add(0,G)
        hat=(lambda s:r(s|A)-1) if mode=='strict-ambient' else r
        p=lambda s:r(s|A)-1
        assert 19-(h-1)-2>5*(h+k)
    else:
        h=int(mode=='coloop');k=A=0
        for _ in range(10):
            if h:t.add(0,M.col(M.axis()))
            else:t.at[0]|=M.col()
        G=x=M.col(M.axis()) if h else M.col()
        if h:fresh.add(0,G)
        else:fresh.at[0]=G
        p=hat=r
        assert 10-2>5*(h+k)
    t.build();fresh.build()
    E=M.labels();V=E^x;F=E^G;delta=hat(E)-hat(V)
    assert hat(E)-hat(A)==r(E)-r(A) and hat(V)-p(V)==hat(A)-p(A)
    assert p(V)==len(t.E) and t.X[0]==V
    assert all(t.m[i]<=p(V)-p(V^t.X[i]) for i in t.E)
    assert all(r((V^t.X[i])|G)+r((V^t.X[i])|F)==r(V^t.X[i])+r(E) for i in t.E)
    ap=r(V)-r(F)
    demands={i:r(V)-r(F|(V^t.X[i])) for i in t.E}
    erased=t.pad(demands,set())
    assert len(erased)==ap
    new=t.merged(erased,0,G,fresh)
    assert new.X[0]==E and len(new.E)==len(t.E)+delta and new.t<=t.t
    for i in new.E:
        D=E^new.X[i]
        assert new.m[i]<=p(V)+delta-p(D&V)-hat(D)+hat(D&V)
    print(mode,'PASS t/h/delta/erasures',t.t,h,delta,ap)

if __name__=='__main__':
    for mode in ('incomparable','nested','single-price','first-bad','fork','few-edges'):
        case(mode)
    for mode in ('full-below-h','strict-ambient','coloop','loop'):
        short_visible(mode)
