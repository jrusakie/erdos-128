"""Class graph with 14 classes, and the near-optimal halves (full classes and a part of one class) at given masses; calls halves.cpp.
Classes: J[a][c] (parts a=0,1 of the border, colours c=0..2), x0..x2, y0..y2, x, y; the edge masses between J[a][c] and J[a][c+1] are undecided."""
import ctypes,os,numpy as np
from ctypes import c_double,c_int,c_void_p
L=ctypes.CDLL(os.path.dirname(os.path.abspath(__file__))+'/libhalves.dylib');L.halves.restype=c_double
P_=lambda a:a.ctypes.data_as(c_void_p)
class PM:
    def __init__(s,m,cent=True):
        s.m=m;s.cent=cent;s.N=['J%d%s'%(c,'abcdef'[a] if m>1 else '') for a in range(m) for c in range(3)]+['x0','x1','x2','y0','y1','y2']+(['x','y'] if cent else []);n=s.n=len(s.N);ix=s.ix={v:k for k,v in enumerate(s.N)};A=np.zeros((n,n));J=lambda a,c:3*a+c%3;X=lambda c:3*m+c;Y=lambda c:3*m+3+c
        def add(u,v): A[u,v]=A[v,u]=1
        for a in range(m):
            for b in range(a+1,m):
                for c in range(3): add(J(a,c),J(b,c+1))
            for c in range(3): add(J(a,c),X(c));add(J(a,c),Y(c))
        for c in range(3):
            for d in range(3):
                if c!=d: add(X(c),Y(d))
        if cent:
            for c in range(3): add(X(c),3*m+6);add(Y(c),3*m+7)
            add(3*m+6,3*m+7)
        s.A=A;s.U=[(J(a,c),J(a,c+1)) for a in range(m) for c in range(3)];s.nu=len(s.U);s.nz=n+s.nu
    def Wm(s,z):
        w=z[:s.n];W=s.A*np.outer(w,w)
        for (u,v),q in zip(s.U,z[s.n:]): W[u,v]=W[v,u]=q
        return W
    def full(s,z,tol=2e-3,pool=700):
        n=s.n;w=z[:n];W=s.Wm(z);cap=20000;S=np.zeros(cap,np.int32);j=S.copy();th=np.zeros(cap);c=np.zeros(cap);k=c_int(0);w_=np.ascontiguousarray(w)
        b=L.halves(n,P_(w_),P_(np.ascontiguousarray(W)),c_double(tol),pool,P_(S),P_(j),P_(th),P_(c),ctypes.byref(k));k=k.value;S,j,th,c=S[:k],j[:k],th[:k],c[:k]
        f=((S[:,None]>>np.arange(n))&1).astype(float);Sm=f.copy();ar=np.arange(k);f[ar,j]=th;dfj=(f@W)[ar,j];g=np.zeros((k,s.nz));g[:,:n]=f*((f*w)@s.A);g[:,:n]+=dfj[:,None]*(-Sm/w[j][:,None]);g[ar,j]+=dfj*(-th/w[j])
        for t,(u,v) in enumerate(s.U): g[:,n+t]=f[:,u]*f[:,v]
        return b,c,g,(S,j,th)
