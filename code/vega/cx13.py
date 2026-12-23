"""Exact integer model of the system P2 (lean/Erdos128/Vega/Defs.lean) in 13 variables.
Variables v0..v12 = masses of the classes CL = 0,1,2,3,4,6,...,13;  class 5 has mass v0+v1+v2-v3-v4.
Linear forms: integer vectors of length 13.  Quadratic rows: integer vectors of length 97 = 91 monomials v_i v_j (i<=j) + 6 masses e_t."""
import numpy as np
n=13;NC=14
CL=[0,1,2,3,4,6,7,8,9,10,11,12,13];VI={c:j for j,c in enumerate(CL)}
U=np.zeros((NC,n),np.int64)
for j,c in enumerate(CL): U[c,j]=1
U[5]=[1,1,1,-1,-1]+[0]*8
ONE=U.sum(0)                                   # total mass s
KN=[(0,4),(1,5),(2,3),(0,6),(1,7),(2,8),(3,6),(4,7),(5,8),(0,9),(1,10),(2,11),(3,9),(4,10),(5,11),(6,10),(6,11),(7,9),(7,11),(8,9),(8,10),(6,12),(7,12),(8,12),(9,13),(10,13),(11,13),(12,13)]
UN=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]
A=np.zeros((NC,NC),np.int64)
for i,j in KN: A[i,j]=A[j,i]=1
AM=A.copy()
for i,j in UN: AM[i,j]=AM[j,i]=1
I=np.array([i for i in range(n) for j in range(i,n)]);J=np.array([j for i in range(n) for j in range(i,n)]);NQ=len(I);NV=NQ+6
RUL=[0,2,5,25,37,43,59,70,85,89,98,99,106];EPOS=[1,3,6,8,9,11];NP=213
POSN=np.array([RUL[i]+RUL[j] for i,j in zip(I,J)]+EPOS)       # position of every coordinate in the packed number
def prod(f,g):
    f=np.asarray(f);g=np.asarray(g);v=f[...,I]*g[...,J]+f[...,J]*g[...,I];return np.where(I==J,f[...,I]*g[...,J],v)
def row(q,e=None): v=np.zeros(NV,np.asarray(q).dtype);v[:NQ]=q;v[NQ:]=0 if e is None else e;return v
def et(*ts): v=np.zeros(6,np.int64);v[list(ts)]=1;return v
S2=row(prod(ONE,ONE));K0=row(sum(prod(U[i],U[j]) for i,j in KN),np.ones(6,np.int64))
def rowU(t): return row(prod(U[UN[t][0]],U[UN[t][1]]),-et(t))
def rowT(a): p=U[0]+U[1]+U[2] if a==0 else U[3]+U[4]+U[5];return row(prod(p,p),-4*et(3*a,3*a+1,3*a+2))
def rowD(k): return row(prod(U[k],2*ONE-5*(A[k]@U)),-5*et(*[t for t in range(6) if k in UN[t]]))
ROWX=99*S2-500*K0
cc=U[12]+U[13];XX=U[6]+U[7]+U[8];YY=U[9]+U[10]+U[11];GG=prod(U[12],XX)+prod(U[13],YY);PQ=prod(U[12],U[13]);DD=sum(prod(U[b+c],U[b+(c+1)%3]) for b in (6,9) for c in range(3))
ROWF=-4*S2+20*K0+row(-6*prod(cc,ONE)+10*prod(cc,cc)+10*DD+165*GG+180*PQ)
def rowR(l): return -2*l*S2+10*l*K0+row(-3*l*prod(cc,ONE)+5*l*prod(cc,cc)+5*l*DD+5000*GG+(10000-10*l)*PQ)
def condR(l): return row(2*l*(200-l)*prod(ONE,ONE)-1000000*(GG+PQ))
def maxindep():
    out=[]
    for m in range(1<<NC):
        S=[i for i in range(NC) if m>>i&1]
        if not AM[np.ix_(S,S)].any() and all(AM[k,S].any() for k in range(NC) if not m>>k&1): out.append(m)
    return out
MI=maxindep()
def ind(m): return np.array([m>>i&1 for i in range(NC)],np.int64)
# table of nonnegative linear forms (scaled so that all entries have similar size): 0..13 classes, 14 total mass, 15..37 independent sets, 38..40 order
BASE=[256*u for u in U]+[256*ONE]+[64*(2*ONE-5*(ind(m)@U)) for m in MI]+[256*(U[6]+U[9]-U[7]-U[10]),256*(U[7]+U[10]-U[8]-U[11]),256*(U[12]-U[13])]
FIX=np.array(BASE,np.int64);NFIX=len(FIX)
# base quadratic rows with scale factors:  0..5 U, 6,7 T, 8..13 D, 14 X, 15 F
BROW=[(65536,rowU(t)) for t in range(6)]+[(16384,rowT(a)) for a in range(2)]+[(16384,rowD(k)) for k in range(6)]+[(256,ROWX),(512,ROWF)]
BR=np.array([k*r for k,r in BROW],np.int64);NBR=len(BR)
def norm(f,m=1024):
    """primitive integer multiple of f, scaled up by a power of two to entries of size about 256..512"""
    f=np.asarray(f,np.int64);g=np.gcd.reduce(f);f=f//g if g>1 else f;a=np.abs(f).max()
    while 2*a<=512: f=2*f;a*=2
    return f
