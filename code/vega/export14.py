"""Certificates (logs of run14) -> trees for the Lean checker Erdos128/Vega/Check.lean, with an independent exact check in Python integers."""
import sys,math
from collections import defaultdict
from cx13 import *
from stat14 import load
sys.set_int_max_str_digits(0);sys.setrecursionlimit(100000)
OFF=2048;X=96
def fcode(f):
    c=0
    for i,a in enumerate(f): x=OFF-int(a);assert 0<x<4096,(f,);c|=x<<(12*i)
    return c
def items(l,w):
    c=0
    for k,(j,y) in enumerate(l): assert 0<=j<256 and 0<=y<1<<w,(j,y,w);c|=(j|y<<8)<<((8+w)*k)
    return c
def gecode(D,nu):
    """D:24, width:6, count:5, items"""
    w=max([y.bit_length() for _,y in nu],default=0);assert 1<=D<1<<24 and w<64 and len(nu)<32
    return D|w<<24|len(nu)<<30|items(nu,w)<<35
WL=36                                                              # width of the multipliers of the masses
def rulecodes(ex,mode):
    S,cl,lo,tau=ex;out=[];assert S<1<<33
    for ph,l,D,nu in cl:
        assert 0<=ph<=S
        out.append(ph if not l else ph|len(l)<<33|items(l,WL)<<38|gecode(D,nu)<<(38+(8+WL)*len(l)))
    return S|sum(m<<t for t,m in enumerate(mode))<<33,out+[a|gecode(D,nu)<<33 if a else 0 for a,D,nu in lo],gecode(*tau)
def wid(ys):
    w=max([y.bit_length() for y in ys],default=0);assert w<=43;return w
def grpcode(P):
    g=defaultdict(list);w=wid(y for _,_,y in P)
    for i,j,y in P: g[i].append((j,y))
    c=0
    for i in sorted(g,reverse=True): assert len(g[i])<64;c=(c<<(14+(8+w)*len(g[i])))|i|len(g[i])<<8|items(sorted(g[i]),w)<<14
    assert len(g)<64;return len(g)|w<<6|c<<12
def regroup(P,un=()):
    """orient the pairs so that few groups are needed (greedy)"""
    P=[(min(i,j),max(i,j),y) for i,j,y in P];rest=list(range(len(P)));out=[]
    while rest:
        cnt=defaultdict(int)
        for k in rest:
            i,j,_=P[k];cnt[i]+=1
            if i!=j: cnt[j]+=1
        h=max(cnt,key=lambda a:(cnt[a],-a));nr=[]
        for k in rest:
            i,j,y=P[k]
            if h in (i,j): out.append((h,j if i==h else i,y))
            else: nr.append(k)
        rest=nr
    return out
def leafcode(P,Rw,Q):
    q=0;w=wid(y for y,_ in Q);u=wid(y for _,y in Rw)
    for y,f in reversed(Q):
        a=0
        for i,z in enumerate(f): assert 0<=z+1024<2048;a|=(int(z)+1024)<<(11*i)
        q=(q<<(143+w))|y|a<<w
    assert len(Rw)<64 and len(Q)<64;return grpcode(regroup(P)),len(Rw)|u<<6|items(Rw,u)<<12,len(Q)|w<<6|q<<12
class T_:  # binary tree node
    __slots__=('kind','c','kids','leaf','rules','F','par','side','id','rc','lc')
    def __init__(o): o.kind=None;o.c=None;o.kids=[];o.leaf=None;o.rules=[];o.par=None;o.side=None;o.F=None;o.id=None
def build(S,L,rootF):
    """binary tree of splits; returns root and map id -> node"""
    mp={}
    def rec(id,F,par,side):
        t=T_();t.F=F;t.par=par;t.side=side;t.id=id;mp[id]=t
        if id in S:
            ch=[[np.array(f,np.int64) for f in c] for c in S[id]]
            if len(ch)==2:
                assert len(ch[0])==1 and len(ch[1])==1 and (ch[0][0]==-ch[1][0]).all();t.c=ch[0][0];t.kids=[rec(id+(k,),F+[ch[k][0]],t,k) for k in (0,1)]
            else:                                                  # [a,b],[-a],[a,-b]
                a,b=ch[0];assert (ch[1][0]==-a).all() and (ch[2][0]==a).all() and (ch[2][1]==-b).all();t.c=a;m=T_();m.F=F+[a];m.par=t;m.side=0;m.c=b;m.kids=[rec(id+(0,),F+[a,b],m,0),rec(id+(2,),F+[a,-b],m,1)];t.kids=[m,rec(id+(1,),F+[-a],t,1)]
        elif id in L: t.leaf=L[id][0]
        else: raise ValueError('open node %s'%(id,))
        return t
    return rec((),rootF,None,None),mp
def path(t):
    p=[]
    while t is not None: p.append(t);t=t.par
    return p[::-1]
def place(root,mp,L,R,nb):
    """puts every rule at the lowest common ancestor of the leaves which use it"""
    use=defaultdict(list)
    for nid in L:
        for tg,y in L[nid][0]:
            if tg[0]=='A': use[tg[1]].append(nid)
    for r,us in use.items():
        ps=[path(mp[u]) for u in us];k=0
        while all(len(p)>k for p in ps) and len({id(p[k]) for p in ps})==1: k+=1
        n0=ps[0][k-1];assert nb+len(n0.F)>=R[r][1],'rule placed above its node';n0.rules.append(r)
    return use
# ---------------------------------------------------------------- exact check, same arithmetic as the Lean checker (on coefficient vectors)
O=object
def P2v(f,g): return np.where(I==J,f[I]*g[J],f[I]*g[J]+f[J]*g[I])
def ok_ge0(T,N,D,nu):
    r=D*N
    for j,y in nu: r=r-y*T[j]
    return D>=1 and min(r)>=0
def check_rule(T,ex,mode):
    S,cl,lo,tau=ex;M=[];Ph=[]
    for i,(ph,l,D,nu) in enumerate(cl):
        if not (0<=ph<=S): return None
        W=U[i].astype(O)
        if not l: m=ph*W
        else:
            m=sum((y*T[j] for j,y in l),np.zeros(n,O))
            if max(abs(a) for a in m)>1<<40 or not ok_ge0(T,ph*W-m,D,nu): return None
        M.append(m);Ph.append(ph)
    t=sum(M)
    if not ok_ge0(T,2*t-S*ONE.astype(O),*tau): return None
    for i,(a,D,nu) in enumerate(lo):
        if not 0<=a<1<<33 or a and not ok_ge0(T,M[i]-a*U[i].astype(O),D,nu): return None
    q=np.zeros(NQ,O);e=np.zeros(6,O)
    for i,j in KN: q=q+25*P2v(M[i],M[j])
    for k,(u,v) in enumerate(UN):
        if mode[k]: a=lo[u][0]*lo[v][0];q=q+25*(P2v(M[u],M[v])-a*P2v(U[u].astype(O),U[v].astype(O)));e[k]=25*a
        else: e[k]=25*Ph[u]*Ph[v]
    q=q-2*P2v(t,t);r=np.concatenate([q,e]);assert max(abs(a) for a in r)<1<<92
    return np.array([(1<<42)-(((1<<92)-a)>>50) for a in r],O)
def check_rot(T,l,ex):
    K,tm=ex;r=K*condR(l).astype(O)
    for i,j,y in tm: r[:NQ]-=y*P2v(T[i],T[j])
    return rowR(l).astype(O)*16 if 100<=l<=199 and K>=1 and min(r)>=0 else None
def check_leaf(T,Rt,P,Rw,Q):
    t=S2.astype(O)
    for i,j,y in P: t[:NQ]+=y*P2v(T[i],T[j])
    for k,y in Rw: t=t+y*Rt[k]
    for y,f in Q: f=np.array([int(a) for a in f],O);t[:NQ]+=y*P2v(f,f)
    return max(t)<=0
def export(d,rootF,verbose=True):
    """returns the root (with codes) after checking everything exactly"""
    S,R,L,F=load(d);assert not F,'failed nodes';root,mp=build(S,L,[]);use=place(root,mp,L,R,NFIX+len(rootF));cnt=[0,0]
    BASEF=[f.astype(O) for f in FIX]+[np.array(f,O) for f in rootF]
    def rec(t,Rt,ix):
        T=BASEF+[f.astype(O) for f in t.F];Rt=list(Rt);ix=dict(ix);t.rc=[]
        for r in t.rules:
            nid,m,ty,sm,md,ex=R[r]
            if ty=='A': q=check_rule(T,ex,md);t.rc.append(('rule',)+rulecodes(ex,md))
            else: q=check_rot(T,md,ex);t.rc.append(('rot',md,ex[0],grpcode(regroup(list(ex[1])))))
            assert q is not None,('rule fails',r);ix[r]=len(Rt);Rt.append(q);cnt[0]+=1
        if t.kids:
            for k in t.kids: rec(k,Rt,ix)
        else:
            P=[tg[1:]+(y,) for tg,y in t.leaf if tg[0]=='P'];Rw=sorted([(tg[1] if tg[0]=='B' else ix[tg[1]],y) for tg,y in t.leaf if tg[0] in 'AB']);Q=[(y,tg[1]) for tg,y in t.leaf if tg[0]=='Q']
            assert check_leaf(T,Rt,P,Rw,Q),('leaf fails',t.id);t.lc=leafcode(P,Rw,Q);cnt[1]+=1
    rec(root,[r.astype(O) for r in BR],{});
    if verbose: print(d,'checked exactly: rules',cnt[0],'leaves',cnt[1])
    return root
def lean(t,h=hex):
    if t.kids: s='(.split %s\n%s\n%s)'%(h(fcode(t.c)),lean(t.kids[0],h),lean(t.kids[1],h))
    else: s='(.leaf %s %s %s)'%tuple(h(a) for a in t.lc)
    for r in reversed(t.rc):
        if r[0]=='rule': s='(.rule %s %s %s\n%s)'%(h(r[1]),' '.join(h(a) for a in r[2]),h(r[3]),s)
        else: s='(.rot %d %s %s\n%s)'%(r[1],h(r[2]),h(r[3]),s)
    return s
