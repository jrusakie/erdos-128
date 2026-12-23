"""local maximum of  min_{simple halves} cost(w,e) - 1/50  over the system P2 (sequential LP from given points)"""
import re,sys,numpy as np
from bb14 import *
from scipy.optimize import linprog
pm=PM(2,True)
def cost(f,l,w,e):
    m=f*w;m[l]=.5-m.sum();q=.5*m@A@m;g=np.zeros(NC);ge=np.zeros(6);th=f.astype(float);th[l]=m[l]/w[l] if w[l]>1e-12 else 0
    for t,(a,b) in enumerate(UN): q+=th[a]*th[b]*e[t]
    return q
def val(z): return z
def quad(R,v,e):  # value and gradient of row R in (v,e)
    Q=np.zeros((n,n));Q[I,J]+=R[:NQ]/2;Q[J,I]+=R[:NQ]/2
    return v@Q@v+R[NQ:]@e,np.r_[2*Q@v,R[NQ:]]
def run(w,rad=.01,it=80):
    v=w[CL].copy();v/=ONE@v;w=U@v;e=np.array([.9*w[a]*w[b] for a,b in UN]);best=-1;x=np.r_[v,e]
    # initial e: maximise by LP inside loop
    for k in range(it):
        v,e=x[:n],x[n:];w=np.clip(U@v,0,None);z=np.concatenate([w,e]);b_,c,g_,(S,j,th_)=pm.full(z,tol=8e-3,pool=400);A_=[];b=[];cur=9
        for q in range(len(c)):
            f=((int(S[q])>>np.arange(NC))&1).astype(float);l=int(j[q])
            # cost as function of (v,e): numeric gradient via exact formula
            m=f*w;r=.5-m.sum();wl=max(w[l],1e-9);th=r/wl;nb=A@m;q0=.5*m@A@m+r*nb[l];ge=np.zeros(6);gw=np.zeros(NC)
            gw+=f*(A@m)+r*A[l]*f;gw+=-f*nb[l]
            for t,(a,b2) in enumerate(UN):
                fa=f[a] if a!=l else th;fb=f[b2] if b2!=l else th;q0+=fa*fb*e[t];ge[t]=fa*fb
                if a==l and fb: gw+=fb*e[t]*(-f)/wl;gw[l]+=-fb*e[t]*th/wl
                if b2==l and fa: gw+=fa*e[t]*(-f)/wl;gw[l]+=-fa*e[t]*th/wl
            cur=min(cur,q0-.02);G=np.r_[U.T@gw,ge];A_.append(np.r_[-G,1]);b.append(q0-.02-G@x)
        rows=[r/65536. for r in BR]
        for r in rows: q0,G=quad(r,v,e);A_.append(np.r_[-G,0]);b.append(q0-G@x)
        for r in FIX/256.: A_.append(np.r_[-r,np.zeros(6),0]);b.append(0)
        bd=[(max(0,a-rad),a+rad) for a in x]+[(-1,1)]
        s=linprog(np.r_[np.zeros(n+6),-1],A_ub=np.array(A_),b_ub=np.array(b),A_eq=[np.r_[ONE,np.zeros(7)]],b_eq=[1],bounds=bd,method='highs')
        if s.status!=0: rad/=2;continue
        y=s.x[:-1]
        if np.abs(y-x).max()<1e-9: break
        x=y;rad*=.9
    return cur,x,s.x[-1]
