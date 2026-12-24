"""Compression of the certificates found by run.py.
Rules are rewritten with few bits; the leaf certificates are recomputed as  -(sum y R) = positive semidefinite, the squares being left to the checker."""
import sys,time,math,pickle,os
from collections import defaultdict,Counter
import numpy as np,clarabel,scipy.sparse as sp
from model import *
from trees import load,build,path,P2v,check_rot,O
from search import lpmin,lin,reduce,rootforms,UNITS,INF,sf
SH=34;SHP=22;SHB=24                                              # common scale: rule rows 2^34, products 2^22, base rows 2^24
SY=1e4;WI=7                                                             # bits of an index
# ------------------------------------------------------------- quantised rules
class QR: __slots__=('l','full','fr','b','phi','alp','mode','lo','up','row','bits','m','nid','rid','ex')
SB=17;S0=1<<SB                                                   # all fractions are multiples of 2^-17
DS=np.arange(1,2049)
def cert(X,T,act):
    """(D,w,[(j,nu)]): D X - 256 sum nu T_j >= 0 coefficientwise, D and nu of w bits (D-1 is stored); None if not found"""
    X=np.asarray(X,np.int64);XF=X/256.
    if X.min()>=0: return (1,1,[])
    best=None;neg=X<0;cb=lambda c: cbits(c) if c is not None else 1<<30
    def wd(D,nu): return max(int(max(nu)).bit_length(),int(D-1).bit_length(),1)
    for j in act:                                                   # one form
        F=T[j]
        if not (F[neg]<0).all(): continue
        lo=max(Fraction_(int(X[k]),256*int(F[k])) for k in np.nonzero(neg)[0]);hi=min([Fraction_(int(X[k]),256*int(F[k])) for k in range(n) if F[k]>0],default=Fraction_(1<<20))
        if lo>hi: continue
        for D in range(1,1<<16):
            nu=-((-lo.numerator*D)//lo.denominator)
            if nu<=hi*D:
                c=(D,wd(D,[nu]),[(j,int(nu))])
                if cb(c)<cb(best): best=c
                break
    if best is not None and best[1]<=8: return best
    Ta=T[act].astype(float);m=lin(Ta,XF)
    if m is None: return best
    x=lpmin(np.abs(Ta).max(1)/400,Ta,-INF,XF)                       # multipliers with a small common denominator
    if x is not None:
        z=np.nonzero(x>1e-8)[0]
        if 0<len(z)<=15:
            Tz=T[act][z].astype(np.int64)
            for f in (np.rint,np.floor,np.ceil):
                NU=f(x[z][None,:]*DS[:,None]).astype(np.int64);ok=np.nonzero((DS[:,None]*X[None,:]-256*(NU@Tz)).min(1)>=0)[0]
                if len(ok):
                    D=int(DS[ok[0]]);nu=NU[ok[0]];c=(D,wd(D,nu),[(act[z[k]],int(nu[k])) for k in np.nonzero(nu)[0]])
                    if cb(c)<cb(best): best=c
    if m<=1e-6: return best
    mxF=np.abs(Ta).max(1);d0=max(0,int(math.floor(math.log2(256*.6/m)))-2)
    for d in range(d0,d0+12):
        for fc in (.75,2.,5.):
            mu=512*fc*2.**-d
            if mu>m: continue
            x=lpmin(mxF/400,Ta,-INF,XF-mu)
            if x is None: continue
            for f in (np.rint,np.floor,np.ceil):
                nu=f(x*2.**d).astype(np.int64)
                if (X*(1<<d)-256*(nu@T[act])).min()>=0:
                    it=[(act[k],int(nu[k])) for k in np.nonzero(nu)[0]];w=wd(1<<d,nu)
                    if w>31 or len(it)>15: continue
                    c=(1<<d,w,it);return c if cb(c)<cb(best) else best
    return best
from fractions import Fraction as Fraction_
def cbits(c): return 9+c[1]+len(c[2])*(WI+c[1])
def mpairs(l): return [t for t in range(6) if l in UN[t]]
XW=10                                                            # width of the multipliers of the excess
def quant(r,T,act,b):
    for sig in (.03,0.):
        q=quant_(r,T,act,b,sig)
        if q is not None: return q
    for rad in (2,6,9):
        q=quant_(r,T,act,b,.03,rad)
        if q is not None: return q
def lattice(rl,wt_,no,ej,T,act,l,b,rad,fixed):
    """integers near rl with 0<=M<=phi U_l on the node, by integer programming"""
    from scipy.optimize import milp,LinearConstraint,Bounds
    S=1<<b;un=float(1<<(SB-b));oth=[k for k in range(NC) if k!=l];Ta=T[act].astype(float);nv=len(rl);na=len(act);nn=nv+2*na+2+nv   # a, lam, mu, phi, t, dev
    G=np.vstack([-U[oth].astype(float)]+([T[ej]/un] if ej else []));c0=S/2.*ONE;A=np.zeros((2*n+2*nv,nn));lo=np.zeros(2*n+2*nv)
    A[:n,:nv]=G.T;A[:n,nv:nv+na]=-Ta.T;A[:n,nv+2*na+1]=-1;lo[:n]=-c0
    A[n:2*n,:nv]=-G.T;A[n:2*n,nv+na:nv+2*na]=-Ta.T;A[n:2*n,nv+2*na]=U[l] if l<14 else 0;A[n:2*n,nv+2*na+1]=-1;lo[n:2*n]=c0
    I_=np.eye(nv);A[2*n:2*n+nv,:nv]=I_;A[2*n:2*n+nv,-nv:]=I_;lo[2*n:2*n+nv]=rl;A[2*n+nv:,:nv]=-I_;A[2*n+nv:,-nv:]=I_;lo[2*n+nv:]=-rl
    r0=np.rint(rl);lb=np.zeros(nn);ub=np.full(nn,INF);lb[:nv]=np.maximum(0,r0-rad);ub[:nv]=np.minimum(np.r_[np.full(no,S),np.full(nv-no,(1<<XW)-1)],r0+(np.r_[np.full(no,6.),np.full(nv-no,2000.)] if rad==9 else rad));lb[no:nv]=0 if rad==9 else lb[no:nv];lb[:nv]=np.minimum(lb[:nv],ub[:nv]);lb[fixed]=ub[fixed]=r0[fixed]
    ub[nv+2*na]=S;ub[nv+2*na+1]=.03;c=np.r_[np.zeros(nv),np.full(2*na,1e-6),0.,-20.,wt_];ig=np.r_[np.ones(nv),np.zeros(nn-nv)]
    z=milp(c,integrality=ig,bounds=Bounds(lb,ub),constraints=LinearConstraint(sp.csc_matrix(A),lo,np.full(len(lo),INF)),options=dict(time_limit=5.,mip_rel_gap=.05));return None if z.x is None else np.rint(z.x[:nv]).astype(np.int64)
def quant_(r,T,act,b,sig,rad=0):
    """r=(l,theta,mode,kappa); T,act at the node of creation.  Rounds the fractions to b bits so that 0<=M<=phi U_l on the node, M=(1/2-sum theta_k U_k)+sum kappa_j T_j"""
    S=1<<b;sh=SB-b;l,ph,mode,kap=r;Ta=T[act].astype(float);oth=[k for k in range(NC) if k!=l];rl=np.array([ph[k]*S for k in oth]);UO=U[oth]
    ej=sorted(set(act)|set(UNITS)) if rad==9 else sorted(sorted((j for j,v in kap.items() if v*S0>=.5),key=lambda j:-kap[j])[:15]);ke=np.array([kap.get(j,0.)*S0 for j in ej]);TE=T[ej] if ej else np.zeros((0,n),np.int64);un=float(1<<sh)
    if len(ej) and ke.max()>(1<<XW)-3: return None
    no=len(oth);rl=np.r_[rl,ke];wt_=np.r_[np.ones(no),np.full(len(ej),.25)]
    def ev(a):
        """margins (in units 2^-b) of the two conditions"""
        N=(S0//2)*ONE+a[no:]@TE-(a[:no]<<sh)@UO;sg=0. if not a[no:].any() and not any(0<x<S for x in a[:no]) else sig
        return N,sg,lin(Ta,N/un)-sg,lin(Ta,S*U[l]-N/un)-sg
    a=np.rint(rl).astype(np.int64);a[:no]=np.clip(a[:no],0,S);seen=set();TOL=-2e-7*S;ok=None
    if rad:
        fx=np.nonzero(np.r_[(rl[:no]<1e-3*S)|(rl[:no]>(1-1e-3)*S),np.zeros(len(ej),bool)])[0];ok=lattice(rl,wt_,no,ej,T,act,l,b,rad,fx)
        if ok is None and rad>2: ok=lattice(rl,wt_,no,ej,T,act,l,b,rad,np.zeros(0,int))
        if ok is None: return None
        a=ok
    for st in range(8 if not rad else 0):
        N,sg,m1,m2=ev(a)
        if min(m1,m2)>=TOL: ok=a;break
        seen.add(tuple(a));best=None
        for k in range(len(a)):
            for s_ in (-1,1) if k<no else (-2,-1,1,2):
                c=a.copy();c[k]+=s_
                if not 0<=c[k]<=(S if k<no else (1<<XW)-1) or tuple(c) in seen: continue
                N,sg,m1,m2=ev(c);v=max(0.,-m1)+max(0.,-m2);v=0. if min(m1,m2)>=TOL else v;key=(v>0,(5. if v>0 else 0)*v+(wt_*(c-rl)**2).sum()+.5*sum(0<x<S for x in c[:no]))
                if best is None or key<best[0]: best=(key,c)
        if best is None: return None
        a=best[1]
        if not best[0][0]: ok=a;break
    if ok is None: return None
    ex=[(jj,int(v)) for jj,v in zip(ej,a[no:]) if v]
    if len(ex)>15: return None
    N,sg,m1,m2=ev(a);q=QR();q.l,q.b,q.ex=l,b,ex;q.full=[k for k,x in zip(oth,a[:no]) if x==S];q.fr={k:int(x) for k,x in zip(oth,a[:no]) if 0<x<S};phi=S;Nf=N/un
    if l<6:
        x=lpmin(np.r_[np.full(len(act)+n,1e-9),1.],np.vstack([-np.eye(n),-Ta,U[l][None]]),Nf,np.full(n,INF),np.r_[np.full(len(act)+n,INF),float(S)*1.001])
        if x is not None: phi=max(1,min(S,int(math.ceil(x[-1]-1e-5))))
    q.alp=0;q.mode=tuple(int(mode[t]) for t in mpairs(l)) if l<6 else ()
    if any(q.mode):
        x=lpmin(np.r_[np.full(len(act)+n,1e-9),-1.],np.vstack([np.eye(n),Ta,U[l][None]]),Nf,Nf,np.r_[np.full(len(act)+n,INF),float(S-1)]);q.alp=0 if x is None else max(0,int(math.floor(x[-1]+1e-5)))
    q.lo=q.up=None
    for d in range(3):                                              # the simplest certificates of neighbouring values
        if q.alp-d<0: break
        c=cert(N-((q.alp-d)<<sh)*U[l],T,act)
        if c is not None and (q.lo is None or cbits(c)<cbits(q.lo)-8): q.lo=c;al=q.alp-d
    for d in range(3):
        if phi+d>S: break
        c=cert(((phi+d)<<sh)*U[l]-N,T,act)
        if c is not None and (q.up is None or cbits(c)<cbits(q.up)-8): q.up=c;ph_=phi+d
    if q.lo is None or q.up is None: return None
    q.alp=al;q.phi=ph_;q.bits=32+len(q.fr)*(4+b)+2*b+len(ex)*(WI+XW)+cbits(q.lo)+cbits(q.up);q.row=qrow(q,T);return q if q.row is not None else None
def qrow(q,T):
    sh=SB-q.b;l=q.l;M=[];P=[]
    for k in range(NC): a=S0 if k in q.full else q.fr.get(k,0)<<sh;M.append((a*U[k]).astype(O));P.append(a)
    al=list(P)
    if l<14: M[l]=(S0//2)*ONE.astype(O)-sum(M[k] for k in range(NC) if k!=l)+sum((v*T[j].astype(O) for j,v in q.ex),np.zeros(n,O));P[l]=q.phi<<sh;al[l]=q.alp<<sh
    md=[0]*6
    if l<6:
        for t,v in zip(mpairs(l),q.mode): md[t]=v
    r=np.zeros(NQ,O);e=np.zeros(6,O);t_=sum(M)
    for i,j in KN: r=r+25*P2v(M[i],M[j])
    for t,(u,v) in enumerate(UN):
        if md[t]: a=al[u]*al[v];r=r+25*(P2v(M[u],M[v])-a*P2v(U[u].astype(O),U[v].astype(O)));e[t]=25*a
        else: e[t]=25*P[u]*P[v]
    r=r-2*P2v(t_,t_);z=np.concatenate([r,e])*(1<<(SH-2*SB));return z if max(abs(a) for a in z)<1<<42 else None
# ------------------------------------------------------------- semidefinite programs
iu=[(i,j) for j in range(n) for i in range(j+1)];pos={(min(i,j),max(i,j)):k for k,(i,j) in enumerate(iu)};q_=len(iu)
PM_=np.array([pos[(int(i),int(j))] for i,j in zip(I,J)]);SC=np.where(I==J,1.,1/np.sqrt(2.));PP=sp.csc_matrix((np.ones(NQ),(PM_,np.arange(NQ))),shape=(q_,NQ));IDV=PP@((I==J)*1.)
def solve(P,c,A_,b,cones):
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1
    s=clarabel.DefaultSolver(P,c,sp.csc_matrix(A_),b,cones,st).solve();return np.array(s.x) if 'Solved' in str(s.status) else None
def sdp(R,c):
    """min c.y : y>=0,  -(sum y R)-Id PSD,  e part <= -1/8"""
    N=len(R);return solve(sp.csc_matrix((N,N)),c,sp.vstack([-sp.eye(N),sp.csc_matrix(R[:,NQ:].T),PP@sp.csc_matrix((R[:,:NQ]*SC).T)]),np.r_[np.zeros(N),np.full(6,-1/8),-IDV],[clarabel.NonnegativeConeT(N+6),clarabel.PSDTriangleConeT(n)])
def sdpm(R):
    """max eps : y>=0, sum y=1, -(sum y R)-eps*Id PSD, e part<=-eps/8"""
    N=len(R);x=solve(sp.csc_matrix((N+1,N+1)),np.r_[np.zeros(N),-1.],sp.vstack([sp.csc_matrix(np.r_[np.ones(N),0.][None]),sp.hstack([-sp.eye(N),sp.csc_matrix((N,1))]),sp.hstack([sp.csc_matrix(R[:,NQ:].T),sp.csc_matrix(np.full((6,1),.125))]),sp.hstack([PP@sp.csc_matrix((R[:,:NQ]*SC).T),sp.csc_matrix(IDV[:,None])])]),np.r_[1.,np.zeros(N+6+q_)],[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(N+6),clarabel.PSDTriangleConeT(n)]);return (None,-1) if x is None else (x[:-1],x[-1])
# ------------------------------------------------------------- the elimination of the checker, on integers
IX=np.zeros((n,n),int)
for a_,(i_,j_) in enumerate(zip(I,J)): IX[i_,j_]=IX[j_,i_]=a_
FK=20;FB=26
def ldl(q):
    """q: 91 python integers; True if q = sum u f^2 + nonnegative"""
    q=[int(a) for a in q];mx=0
    for k in range(n):
        p=q[IX[k,k]]
        if p<0: return False,mx
        u=p>>(2*FK)
        if u>>38: return False,mx
        rec=(1<<58)//u if u else 0;f=[0]*n;f[k]=1<<FK if u else 0
        for j in range(k+1,n):
            f[j]=((((q[IX[k,j]]+(1<<78))>>40)*rec)>>39)-((rec+1)>>1)-1 if u else 0
            mx=max(mx,abs(f[j]))
            if not -(1<<FB)<=f[j]<1<<FB: return False,mx
        for i in range(k,n):
            for j in range(i,n): q[IX[i,j]]-=(1 if i==j else 2)*u*f[i]*f[j]
        if min(q[IX[k,j]] for j in range(n))<0: return False,mx
    return min(q)>=0,mx
def leafok(Rn,Y,w):
    """Rn: integer rows (scaled), Y: integers of w bits"""
    t=S2.astype(O)
    for y,r in zip(Y,Rn): t=t+int(y)*r
    if max(t[NQ:])>0: return False
    return ldl([-int(a)<<(30-w) for a in t[:NQ]])[0]
def quant0(l,ph,T,act):
    """half without remainder class: classes `full` with mass >= 1/2 (l=14)"""
    full=[k for k in range(NC) if ph[k]>=1-1e-3]
    if any(1e-3<p<1-1e-3 for p in ph): return None
    X=S0*sum(U[k] for k in full)-(S0//2)*ONE;q=QR();q.l,q.full,q.fr,q.b,q.phi,q.alp,q.mode,q.ex=14,full,{},8,0,0,(),[];q.up=None;q.lo=cert(X,T,act)
    if q.lo is None: return None
    q.bits=48+cbits(q.lo);q.row=qrow(q,T);assert q.row is not None;return q
def ruledata(ex,md,T):
    """fractions and excess: total mass = 1/2 + sum kappa_j T_j, the masses themselves (coefficientwise slack) included"""
    S,cl,lo,tau=ex;ph=[c[0]/S for c in cl];ad=[i for i,c in enumerate(cl) if c[1]];D,nu=tau;kap={j:v/(2.*D*S) for j,v in nu}
    tot=np.zeros(n)
    for k,c in enumerate(cl): tot+=(sum(v*T[j].astype(O) for j,v in c[1])/S if c[1] else ph[k]*U[k]).astype(float)
    x=tot-.5*ONE-sum((v*T[j].astype(float) for j,v in kap.items()),np.zeros(n));assert x.min()>-1e-6
    for i,j in enumerate(UNITS):
        if x[i]>1e-6: kap[j]=float(kap.get(j,0.)+x[i]/T[j][i])
    return (ad[0] if ad else 14),ph,md,len(ad),kap
class Chunk:
    def __init__(o,BASEF,R,t,log=False):
        o.B=BASEF;o.R=R;o.t=t;o.q={};o.T={};o.log=log
        o.lv=[];st=[t]
        while st:
            u=st.pop()
            if u.kids: st+=u.kids[::-1]
            else: o.lv.append(u)
        use=defaultdict(int)
        for u in o.lv:
            for tg,y in u.leaf:
                if tg[0]=='A': use[tg[1]]+=1
        o.use=use;o.sel={};o.used=set()
    def table(o,u):
        T=np.array(o.B+[np.array(f,np.int64) for f in u.F]);act=[5]+list(range(15,41))
        for i in range(41,len(T)): act=reduce(T,act,T[i]);act.append(i)
        return T,act
    def rule(o,r,b,T):
        if (r,b) not in o.q:
            nid,m,ty,sm,md,ex=o.R[r];Tm=T[:m]
            if ty=='R':
                q=QR();q.l=15;q.ex=[];q.fr={};q.full=[];q.mode=();q.phi=q.alp=0;q.row=check_rot([a.astype(O) for a in Tm],md,ex);q.b=0;q.lo=ex;q.up=md
                q.row=q.row*(1<<23);q.bits=30+sum(14+y.bit_length() for _,_,y in ex[1])
            else:
                act=[5]+list(range(15,41))
                for i in range(41,m): act=reduce(Tm,act,Tm[i]);act.append(i)
                l,ph,mode,na,kap=ruledata(ex,md,Tm);q=None
                if na<=1: q=quant0(l,ph,Tm,act) if l==14 else quant((l,ph,mode,kap),Tm,act,b)
            if q is not None: q.nid=nid;q.m=m;q.rid=r
            if q is not None and q.b!=b: o.q[r,q.b]=q
            o.q[r,b]=q
        return o.q[r,b]
    def leaf(o,u,verbose=False):
        T,act=o.table(u);idx=np.array(sorted(set(act)|set(UNITS)|{5,14}));iu_=np.triu_indices(len(idx));pi,pj=idx[iu_[0]],idx[iu_[1]];P=np.hstack([prod(T[pi],T[pj]),np.zeros((len(pi),6),np.int64)])
        own=[tg[1] for tg,y in u.leaf if tg[0]=='A'];oth=[r for r in o.use if r not in own and u.id[:len(o.R[r][0])]==o.R[r][0]]
        for lev,bo in enumerate((8,11,14,17)):
            rl=[]
            for r in own+oth:
                have=[k for k in o.used if k[0]==r]
                q=o.rule(r,bo if r in own else 8,T)
                if q is not None and (r,q.b) not in have: rl.append(((r,q.b),q))
                rl+=[(k,o.q[k]) for k in have]
            Rf=np.vstack([P*2.**(SHP-41),BR*2.**(SHB-41)]+([np.array([q.row for k,q in rl]).astype(float)*2.**-41] if rl else []));kd=np.array(['P']*len(P)+['B']*NBR+['A']*len(rl));w0=np.array([20.]*len(P)+[17.]*NBR+[17.+(0 if k in o.used else q.bits) for k,q in rl])
            keep=np.arange(len(Rf));c=w0/60;x=None
            for it in range(7):
                x=sdp(Rf[keep]*SY,c[keep])
                if x is None: break
                z=x>1e-6*x.max();y=np.zeros(len(Rf));y[keep]=x;keep=keep[z];med=np.median(x[z]);c=w0/60*med/(y+.02*med)
            if x is None and it==0:
                continue
            res=o.finish(T,pi,pj,rl,Rf,keep,kd)
            if res is None:                                          # more freedom: unit products
                un=[i for i in range(len(P)) if pi[i] in UNITS and pj[i] in UNITS];res=o.finish(T,pi,pj,rl,Rf,np.array(sorted(set(keep)|set(un))),kd)
            if res is None: continue
            items,w,eps=res;o.sel[u.id]=(items,w)
            for tg,y in items:
                if tg[0]=='A': o.used.add(tg[1])
            if verbose or o.log:
                nr=[o.q[tg[1]].bits for tg,y in items if tg[0]=='A'];c_=Counter(tg[0] for tg,y in items);un=sum(1 for tg,y in items if tg[0]=='P' and tg[1] in UNITS and tg[2] in UNITS);print(len(u.id),'lev',lev,'P %d (unit %d) A %d B %d'%(c_['P'],un,c_['A'],c_['B']),'w',w,'eps %.1e'%eps,'cand',len(rl),flush=True)
            return True
        print('LEAF FAILS',u.id,len(own),flush=True);return False
    def finish(o,T,pi,pj,rl,Rf,keep,kd):
        y,eps=sdpm(Rf[keep])
        if y is None or eps<1e-9:
            return None
        y=np.maximum(y,0);Rn=[]
        for k in keep:
            if kd[k]=='P': Rn.append(np.concatenate([P2v(T[pi[k]].astype(O),T[pj[k]].astype(O)),np.zeros(6,O)])*(1<<SHP))
            elif kd[k]=='B': Rn.append(BR[k-len(pi)].astype(O)*(1<<SHB))
            else: Rn.append(rl[k-len(pi)-NBR][1].row)
        for w in range(4,31):
            Y=np.rint(y/y.max()*((1<<w)-1)).astype(np.int64);nz=np.nonzero(Y)[0]
            if leafok([Rn[i] for i in nz],Y[nz],w):
                out=[]
                for i in nz:
                    k=keep[i];tg=('P',int(pi[k]),int(pj[k])) if kd[k]=='P' else ('B',int(k-len(pi))) if kd[k]=='B' else ('A',rl[k-len(pi)-NBR][0]);out.append((tg,int(Y[i])))
                return out,w,eps
        return None
    def run(o):
        ok=True
        for u in o.lv: ok=o.leaf(u) and ok
        return ok
def nl(t): return 1 if not t.kids else sum(nl(k) for k in t.kids)
def cuts(t,mx):
    if nl(t)<=mx: return [t]
    return cuts(t.kids[0],mx)+cuts(t.kids[1],mx)
def prep(d,c0,c1,fix=True):
    """tree of a range; the leaves listed in <d>_fix/ids.pkl are replaced by the trees in <d>_fix (see repair.py)"""
    S,R,L,F=load(d);assert not F;fd=d+'_fix'
    if fix and os.path.exists(fd+'/ids.pkl'):
        for k,uid in pickle.load(open(fd+'/ids.pkl','rb')).items():
            del L[uid]
            with open('%s/w%d.pkl'%(fd,k),'rb') as h:
                while True:
                    try: r=pickle.load(h)
                    except EOFError: break
                    assert r[0] in 'SRL';(S if r[0]=='S' else R if r[0]=='R' else L)[r[1]]=r[2] if r[0]=='S' else r[2:]
    root,mp=build(S,L,[]);return [np.array(f,np.int64) for f in FIX]+[np.array(f,np.int64) for f in rootforms(c0,c1)],R,root
