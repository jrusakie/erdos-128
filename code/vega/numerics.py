"""The numerical observations at the end of Section 5 of the paper: local maxima of
   min { E(theta) : theta a half which consists of full classes and a part of one class } - 1/50
over the system with (rot=1) or without (rot=0) the rotation inequality (index 15 of BR), by sequential linear programming.
   numerics.py rot seed [seconds]"""
import sys,time
from search import *
from scipy.optimize import linprog
pm=PM(2,True)
def quad(R,v,e):
    """value and gradient in (v,e) of the row R"""
    Q=np.zeros((n,n));Q[I,J]+=R[:NQ]/2;Q[J,I]+=R[:NQ]/2;return v@Q@v+R[NQ:]@e,np.r_[2*Q@v,R[NQ:]]
def run(w,rows,rad=.03,it=60):
    """improves the masses w; edge masses start at 0.9 of their upper bounds"""
    v=w[CL].copy();v/=ONE@v;w=U@v;e=np.array([.9*w[a]*w[b] for a,b in UN]);x=np.r_[v,e];cur=t=-1
    for k in range(it):
        v,e=x[:n],x[n:];w=np.clip(U@v,0,None);b_,c,g_,(S,j,th_)=pm.full(np.concatenate([w,e]),tol=8e-3,pool=400);A_=[];b=[];cur=9
        for q in range(len(c)):                                     # value of a half and its gradient
            f=((int(S[q])>>np.arange(NC))&1).astype(float);l=int(j[q]);m=f*w;r=.5-m.sum();wl=max(w[l],1e-9);th=r/wl;nb=A@m;q0=.5*m@A@m+r*nb[l];ge=np.zeros(6);gw=f*(A@m)+r*A[l]*f-f*nb[l]
            for t,(a,b2) in enumerate(UN):
                fa=f[a] if a!=l else th;fb=f[b2] if b2!=l else th;q0+=fa*fb*e[t];ge[t]=fa*fb
                if a==l and fb: gw+=fb*e[t]*(-f)/wl;gw[l]-=fb*e[t]*th/wl
                if b2==l and fa: gw+=fa*e[t]*(-f)/wl;gw[l]-=fa*e[t]*th/wl
            cur=min(cur,q0-.02);G=np.r_[U.T@gw,ge];A_.append(np.r_[-G,1]);b.append(q0-.02-G@x)
        for r in rows: q0,G=quad(r/65536.,v,e);A_.append(np.r_[-G,0]);b.append(q0-G@x)
        for r in FIX/256.: A_.append(np.r_[-r,np.zeros(6),0]);b.append(0)
        s=linprog(np.r_[np.zeros(n+6),-1],A_ub=np.array(A_),b_ub=np.array(b),A_eq=[np.r_[ONE,np.zeros(7)]],b_eq=[1],bounds=[(max(0,a-rad),a+rad) for a in x]+[(-1,1)],method='highs')
        if s.status!=0: rad/=2;continue
        y=s.x[:-1]
        if np.abs(y-x).max()<1e-9: break
        x=y;rad*=.9
    return cur,x
if __name__=='__main__':
    rot,seed=int(sys.argv[1]),int(sys.argv[2]);tm=float(sys.argv[3]) if len(sys.argv)>3 else 45;t0=time.time();rng=np.random.default_rng(seed);res=[]
    P=[np.array([.1335,.1693,.0498,.1335,.0498,.1693,.1683,0,0,0,.0632,.0632,0,0])]
    if not rot: P+=[np.array([1/6]*6+[0]*8),np.array([.2,.2,.1,.2,.1,.2]+[0]*8)]
    while time.time()-t0<tm:
        if P: w=P.pop(0)
        else:
            a=rng.dirichlet(np.ones(3)*2);b=rng.dirichlet(np.ones(3)*2);h=rng.uniform(.4,1);r=rng.dirichlet(np.ones(8)*.5)*(1-h);w=np.r_[a*h/2,b*h/2,r]
            if w[6]+w[9]<w[7]+w[10]: continue
        try: c,x=run(w,BR if rot else BR[:15])
        except Exception: continue
        res.append((c,U@x[:n],x[n:],quad(K0/1.,x[:n],x[n:])[0]))
    print('rotation',rot,'runs',len(res))
    for c,w,e,dn in sorted(res,key=lambda r:-r[0])[:4]: print('min E - 1/50 = %.3e'%c,'E(1) %.5f'%dn,'h %.4f'%(2*(w[0]+w[1]+w[2])),' '.join('%.4f'%a for a in w),'| e/ww',' '.join('%.2f'%(e[t]/max(1e-9,w[a]*w[b])) for t,(a,b) in enumerate(UN)))
