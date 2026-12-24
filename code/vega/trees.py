"""The certificates written by run.py: loading, binary tree of the splits, exact arithmetic with coefficient vectors."""
import pickle,glob
from model import *
OFF=2048
def load(d):
    S={};R={};L={};F=[]
    for f in glob.glob(d+'/w*.pkl'):
        with open(f,'rb') as h:
            while True:
                try: r=pickle.load(h)
                except EOFError: break
                except Exception as ex: break
                if r[0]=='S': S[r[1]]=r[2]
                elif r[0]=='R': R[r[1]]=r[2:]
                elif r[0]=='L': L[r[1]]=r[2:]
                else: F.append(r)
    for k,r in R.items():                                          # factors phi which are negative by rounding (about -1e-9) become 0
        if r[2]=='A' and any(c[0]<0 for c in r[5][1]):
            S_,cl,lo,tau=r[5];assert all(c[0]>-4096 and c[1] is None for c in cl if c[0]<0);R[k]=r[:5]+((S_,tuple((0,None,1,()) if c[0]<0 else c for c in cl),tuple((0,1,()) if i<6 and cl[i][0]<0 else q for i,q in enumerate(lo)),tau),)
    return S,R,L,F
def fcode(f):
    """code of a linear form: thirteen fields of 12 bits, offset 2048, sign changed"""
    c=0
    for i,a in enumerate(f): x=OFF-int(a);assert 0<x<4096,(f,);c|=x<<(12*i)
    return c
class T_:  # binary tree node
    __slots__=('kind','c','kids','leaf','F','par','side','id')
    def __init__(o): o.kind=None;o.c=None;o.kids=[];o.leaf=None;o.par=None;o.side=None;o.F=None;o.id=None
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
O=object
def P2v(f,g): return np.where(I==J,f[I]*g[J],f[I]*g[J]+f[J]*g[I])
def check_rot(T,l,ex):
    K,tm=ex;r=K*condR(l).astype(O)
    for i,j,y in tm: r[:NQ]-=y*P2v(T[i],T[j])
    return rowR(l).astype(O)*16 if 100<=l<=199 and K>=1 and min(r)>=0 else None
