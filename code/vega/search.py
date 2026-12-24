"""Branch and bound for the system P2 in 13 variables (model.py).  Bounding in floating point; rules and leaf certificates are made exact (integers) at the leaves.
Table of a node: rows of nd.F (integers): 0..40 fixed forms, 41.. path forms; all are >=0 on the node.
Environment: MUB (slack 2^-MUB of the halves on a node, default 17) and MARG (margin of the bound at a leaf, default 1.2e-5); repair.py changes both.
LP relaxation in W=v v^T, e, t:  max t,  soft rows >= t: half rules A, ROWF, ROWX (and rotation rows);  hard rows >=0: products P, squares Q, U, T, D."""
import sys,time,os,queue,pickle,math,numpy as np,highspy
from fractions import Fraction
from model import *
from halves import PM
INF=highspy.kHighsInf;MS=highspy.HighsModelStatus
E_=lambda k,d:type(d)(os.environ.get(k,d))
MU=2.**-E_('MUB',17);MU2=MU/4;VG=256;G2=1<<32;QS=50;DB=24;NB=62;YB=36;MB=40;CNT=31;MV=np.maximum(ONE,1).astype(float);UNITS=[c for c in range(NC) if c!=5]
def newh():
    h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);return h
def csr(R):
    nz=R!=0;cnt=nz.sum(1);return int(cnt.sum()),np.concatenate([[0],np.cumsum(cnt)[:-1]]).astype(np.int32),np.nonzero(nz)[1].astype(np.int32),R[nz]
NOI=np.zeros(0,np.int32);NOF=np.zeros(0)
def lpmin(c,Ac,lo,up,ub=None):
    """min c.x, lo<=sum x_k Ac[k]<=up, 0<=x<=ub"""
    k,m=Ac.shape;h=newh();h.setOptionValue('primal_feasibility_tolerance',1e-9);h.setOptionValue('dual_feasibility_tolerance',1e-9);h.addRows(m,np.broadcast_to(np.asarray(lo,float),m).copy(),np.broadcast_to(np.asarray(up,float),m).copy(),0,np.zeros(m+1,np.int32),NOI,NOF);a,b,d,e=csr(Ac.astype(float));h.addCols(k,np.asarray(c,float),np.zeros(k),np.full(k,INF) if ub is None else np.asarray(ub,float),a,b,d,e);h.run()
    return np.maximum(np.array(h.getSolution().col_value),0) if h.getModelStatus()==MS.kOptimal else None
class LP:
    """max t, incremental rows"""
    def __init__(o,N):
        o.N=N;o.h=h=newh();h.setOptionValue('simplex_strategy',1);c=np.zeros(N);c[-1]=-1;lo=np.zeros(N);lo[-1]=-1;h.addCols(N,c,lo,np.ones(N),0,np.zeros(N+1,np.int32),NOI,NOF);o.tags=[]
    def add(o,R,lo,up,tags):
        R=np.asarray(R,float)
        if len(R): a,b,d,e=csr(R);o.h.addRows(len(R),np.asarray(lo,float),np.asarray(up,float),a,b,d,e);o.tags+=tags
    def pos(o,R,tags): o.add(R,np.zeros(len(R)),np.full(len(R),INF),tags)
    def solve(o):
        h=o.h;h.setOptionValue('simplex_iteration_limit',1500);h.run();st=h.getModelStatus()
        if st not in (MS.kOptimal,MS.kInfeasible):
            h.clearSolver();h.setOptionValue('solver','ipm');h.setOptionValue('simplex_iteration_limit',100000);h.setOptionValue('run_crossover','on');h.setOptionValue('ipm_iteration_limit',200);h.run();st=h.getModelStatus();h.setOptionValue('solver','choose')
            if st not in (MS.kOptimal,MS.kInfeasible): h.clearSolver();h.setOptionValue('simplex_strategy',4);h.setOptionValue('simplex_iteration_limit',20000);h.run();st=h.getModelStatus();h.setOptionValue('simplex_strategy',1)
        if st==MS.kInfeasible: return None
        if st!=MS.kOptimal: return 'bad'
        s=h.getSolution();o.x=np.array(s.col_value);o.y=np.array(s.row_dual);return o.x
def sf(f): f=np.asarray(f,float);return f/np.abs(f).max(-1,keepdims=True)
def lin(F,a,nm=ONE):
    """min a.v over {v>=0, F v>=0, nm.v=1}; None if empty"""
    h=newh();h.addCols(n,np.asarray(a,float),np.zeros(n),np.full(n,INF),0,np.zeros(n+1,np.int32),NOI,NOF);R=np.vstack([nm[None],F]).astype(float);a_,b,d,e=csr(R);k=len(F);h.addRows(k+1,np.r_[1.,np.zeros(k)],np.r_[1.,np.full(k,INF)],a_,b,d,e);h.run();st=h.getModelStatus()
    if st==MS.kInfeasible: return None
    return h.getInfo().objective_function_value if st==MS.kOptimal else -9.
def reduce(F,act,a):
    pa=a>0;na=a<0;zz=a==0;keep=[]
    for i in act:
        f=F[i];lam=(f[pa]/a[pa]).min() if pa.any() else 1e18;lo=max(0,(f[na]/a[na]).max()) if na.any() else 0.
        if not ((f[zz]>=0).all() and lo<=lam+1e-12 and lam>=0): keep.append(i)
    return keep
# ---------------------------------------------------------------- rules (halves with masses m_i = L_i.v)
class ER:
    """ty 'A': L float 14x13, mode[t] (0: Phi_u Phi_v e_t, 1: m_u m_v + a_u a_v (e_t - w_u w_v), a_u w_u <= m_u), pl: the a_u, sm=(f,l) for the simple halves; ty 'R': rotation row with l/1000.
    fl: float row (length NV, then -1 for t); ex: exact data (or False if this failed); nid,m: node of creation and its table length"""
    __slots__=('ty','L','ph','pl','mode','sm','fl','ex','nid','m','rid','l','act','lc')
UUp=[prod(U[u],U[v]) for u,v in UN]
def frow(L,ph,mode,pl):
    q=np.zeros(NQ);e=np.zeros(6);T=L.sum(0)
    for i,j in KN: q+=prod(L[i],L[j])
    for t,(u,v) in enumerate(UN):
        if mode[t]: a=pl[u]*pl[v];q+=prod(L[u],L[v])-a*UUp[t];e[t]=a
        else: e[t]=ph[u]*ph[v]
    return np.r_[q-.08*prod(T,T),e,-1.]
def terms(l): return tuple((int(a),int(l[a])) for a in np.nonzero(l)[0])
def ibareiss(M):
    """exact solution of the square integer system M=[A|b] (list of lists); None if singular"""
    k=len(M);M=[[Fraction(int(x)) for x in r] for r in M]
    for c in range(k):
        p=next((r for r in range(c,k) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c];q=M[c][c];M[c]=[x/q for x in M[c]]
        for r in range(k):
            if r!=c and M[r][c]!=0: f=M[r][c];M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[r][k] for r in range(k)]
mx0=lambda T:1/256.
def nice(p,S):
    """values p' of S*p which are multiples of S/4096 and within 1e-6 of it"""
    k=round(p*4096);return [S*k//4096] if S%4096==0 and abs(k/4096.-p)<1e-6 and 0<k<=4096 else []
def exactcomb(T,X,cs):
    """integers D>0, lam>=0 with D X - sum lam_k T_k >= 0 coefficientwise (X integer vector >=0 on the node); None if not found"""
    X=[int(a) for a in X];g=0
    for a in X: g=math.gcd(g,a)
    if min(X)>=0 or g==0: return 1,{}
    X0=np.array([a//g for a in X],float);mx=np.abs(X0).max()
    x=lpmin(cs,-T*mx0(T),-X0/mx,np.full(n,INF))                       # both sides scaled to size 1
    if x is None: return None
    K=[k for k in range(len(T)) if x[k]>1e-9];r=X0/mx-x@T*mx0(T);Jt=[j for j in range(n) if r[j]<1e-7]
    B=T[K][:,Jt].T.astype(float);sel=[];Q=np.zeros((0,len(K)))
    for a in np.argsort(-np.abs(B).max(1)) if len(B) and len(K) else []:
        v=B[a]-Q.T@(Q@B[a]);v=v-Q.T@(Q@v)
        if np.linalg.norm(v)>1e-7*np.linalg.norm(B[a])+1e-12: sel.append(Jt[a]);Q=np.vstack([Q,v/np.linalg.norm(v)])
        if len(sel)==len(K): break
    if len(sel)<len(K): return None
    s=ibareiss([[T[k][j] for k in K]+[X[j]//g] for j in sel])
    if s is None or min(s,default=0)<0: return None
    D=1
    for q in s: D=D*q.denominator//math.gcd(D,q.denominator)
    lam={k:int(q*D) for k,q in zip(K,s) if q}
    if min(D*(X[j]//g)-sum(l*int(T[k][j]) for k,l in lam.items()) for j in range(n))<0: return None
    h=math.gcd(D,g);return D//h,{k:l*(g//h) for k,l in lam.items()}
def farkas(T,X,S,cs):
    """D, nu with D X - sum nu_k T_k >= 0 coefficientwise (X integer vector in units 1/S)"""
    X=[int(a) for a in X]
    if min(X)>=0: return 1,()
    Xf=np.array([a/S for a in X])
    for D,e in ((1,MU/4),(16,MU/16),(256,MU/128)):
        x=lpmin(cs,-T,-(Xf-e*MV),np.full(n,INF))
        if x is None: continue
        l=np.rint(x*S*D).astype(np.int64);r=[D*a-int(b) for a,b in zip(X,l@T)]
        if min(r)>=0: return D,terms(l)
    z=exactcomb(T,X,cs)
    return None if z is None or z[0]>=1<<DB else (z[0],tuple(sorted(z[1].items())))
def erow(M,Phi,mode,lo):
    M=[np.array([int(a) for a in m],object) for m in M];nz=[bool((m!=0).any()) for m in M];q=np.zeros(NQ,object);e=np.zeros(6,object)
    pr=lambda f,g:np.where(I==J,f[I]*g[J],f[I]*g[J]+f[J]*g[I])
    for i,j in KN:
        if nz[i] and nz[j]: q=q+25*pr(M[i],M[j])
    for t,(u,v) in enumerate(UN):
        if mode[t]:
            if nz[u] and nz[v]: a=lo[u][0]*lo[v][0];q=q+25*(pr(M[u],M[v])-a*UUp[t].astype(object));e[t]=25*a
        else: e[t]=25*Phi[u]*Phi[v]
    T=sum(M);q=q-2*pr(T,T);return np.array([-((-int(a))>>QS) for a in np.concatenate([q,e])],np.int64)
def exactify(r,T):
    """exact data (S,classes,tau,row): classes[i]=(Phi,lam terms or None,D,nu terms); M_i=Phi U_i if lam is None"""
    T=T[:r.m];cs=1+.02*np.log2(1+np.abs(T).max(1));cl=[];M=[];Ph=[];S=G2;To=T.astype(object)
    if r.sm is not None:
        f,l=r.sm;X=ONE-2*(f@U);lam=None
        if l is not None:
            z=exactcomb(T,X,cs)
            if z is None: return 'simple: X'
            D,lm=z;lam=np.zeros(len(T),object)
            for k,a in lm.items(): lam[k]=a
            res=[D*int(X[j])-sum(a*int(T[k][j]) for k,a in lm.items()) for j in range(n)];lam=lam*256
            for j in range(n): lam[CL[j]]+=res[j]                  # 256 D X = sum lam T
            g=256*D
            for a_ in lam: g=math.gcd(g,int(a_))
            D0=256*D//g;q=G2//(2*D0)
            if q<1: return 'simple: D %d'%D0
            S=2*D0*q;lam=np.array([int(a_)//g*q for a_ in lam],object)   # sum lam T = S/2 X
        for i in range(NC):
            if i==l:
                m=lam@To;assert all(2*int(a_)==S*int(b_) for a_,b_ in zip(m,X))
                for ph in (nice(r.ph[i],S)+[min(S,int(math.ceil(r.ph[i]*S))+1+d) for d in (0,S>>21,S>>17,S>>13)] if i<6 else [])+[S]:
                    c=farkas(T,[ph*int(U[i][j])-int(m[j]) for j in range(n)],S,cs)
                    if c is not None: break
                if c is None: return 'simple: upper'
                cl.append((ph,terms(lam),c[0],c[1]));M.append(m);Ph.append(ph)
            else: ph=S if f[i] else 0;cl.append((ph,None,1,()));M.append(ph*U[i]);Ph.append(ph)
    else:
        tol=MU*.5;e1=tol/8
        for i in range(NC):
            z=r.L[i]
            if np.abs(z).max()<1e-9: cl.append((0,None,1,()));M.append(0*U[i]);Ph.append(0);continue
            if np.abs(z-r.ph[i]*U[i]).max()<1e-9: ph=min(S,int(math.ceil(r.ph[i]*S-1e-2)));cl.append((ph,None,1,()));M.append(ph*U[i]);Ph.append(ph);continue
            for b in (0,3):                                         # finer common multipliers are not needed: S is large
                x=lpmin(cs,T,z+e1*MV,z+(tol-e1)*MV)
                if x is not None: break
            if x is None: return 'general: lam'
            l=np.rint(x*S).astype(np.int64);m=l@T;ph=S
            if (m/S<z-1e-12).any(): return 'general: round'
            if i<6:
                x=lpmin(np.r_[cs*1e-5,1.],np.vstack([-T,U[i][None]]),m/S+MU/4*MV,np.full(n,INF),np.r_[np.full(len(T),INF),1.])
                if x is None: return 'general: phi'
                ph=min(S,int(math.ceil(x[-1]*S))+1)
            c=farkas(T,[int(a_) for a_ in ph*U[i]-m],S,cs)
            for d in (S>>21,S>>17,S>>13,S):
                if c is None and ph<S: ph=min(S,ph+d);c=farkas(T,[int(a_) for a_ in ph*U[i]-m],S,cs)
            if c is None: return 'general: upper'
            cl.append((ph,terms(l),c[0],c[1]));M.append(m);Ph.append(ph)
    tau=farkas(T,[2*int(a)-S*int(b) for a,b in zip(sum(np.array([int(a) for a in m],object) for m in M),ONE)],2*S,cs)
    if tau is None: return 'tau'
    if any(v>=1<<YB for c in cl for k,v in c[1] or ()) or max(abs(int(a)) for m in M for a in m)>1<<MB: return 'lam size'
    if any(v>=1<<NB for c in cl+[(0,0)+tau] for k,v in c[3]) or max(len(c[1] or ()) for c in cl)>CNT: return "nu size"
    lo=[]
    for i in range(6):
        a=0;c=(1,())
        if any(r.mode[t] and i in UN[t] for t in range(6)) and Ph[i]>0:
            if cl[i][1] is None: a=Ph[i]
            elif r.pl[i]>1e-6:
                for a in nice(r.pl[i],S)+[int(math.floor(r.pl[i]*S))-1-d for d in (0,S>>21,S>>17,S>>13,S>>10)]:
                    if a<=0: a=0;break
                    c=farkas(T,[int(x)-a*int(y) for x,y in zip(M[i],U[i])],S,cs)
                    if c is not None and not any(v>=1<<NB for k,v in c[1]): break
                    a=0;c=(1,())
        lo.append((a,)+tuple(c))
    return S,tuple(cl),tuple(lo),tau,erow(M,Ph,r.mode,lo)
class Rule:
    """robust affine rules by Frank-Wolfe on  min cost(L)  s.t.  0 <= L_i <= ph_i U_i on the node (margin MU), sum L_i >= 1/2"""
    def __init__(o,F,wmin,only=None):
        G=np.vstack([U.astype(float),F]);k=o.k=len(G);o.G=G;o.ad=ad=[i for i in range(NC) if wmin[i]>8*MU and (only is None or i in only)];o.co=co=[i for i in range(NC) if i not in ad];na=o.na=len(ad);m=o.m=2*k;ld=o.ld=[(a,i) for a,i in enumerate(ad) if i<6];nl=len(ld);b0=o.b0=na*m+NC+k
        nv=o.nv=b0+nl*(1+k);A_=np.zeros((n*na+n+n*nl,nv));rhs=np.zeros(n*na+n+n*nl);lo=np.zeros(nv);up=np.full(nv,INF);up[na*m:na*m+NC]=1;A_[na*n:na*n+n,na*m+NC:b0]=-G.T;up[b0:b0+nl]=1
        for j,(a,i) in enumerate(ld): r=slice(na*n+n+j*n,na*n+2*n+j*n);A_[r,a*m:a*m+k]=G.T;A_[r,b0+j]=-U[i];A_[r,b0+nl+j*k:b0+nl+j*k+k]=-G.T
        for a,i in enumerate(ad):
            r=slice(a*n,a*n+n);A_[r,a*m:a*m+k]=G.T;A_[r,a*m+k:a*m+m]=G.T;A_[r,na*m+i]=-U[i];rhs[r]=-MU*MV;A_[na*n:na*n+n,a*m:a*m+k]=G.T
            if i>=6: lo[na*m+i]=1
        for i in co: A_[na*n:na*n+n,na*m+i]=U[i]
        rhs[na*n:na*n+n]=.5*ONE+MU2*MV
        h=o.h=newh();h.addCols(nv,np.zeros(nv),lo,up,0,np.zeros(nv+1,np.int32),NOI,NOF);a,b,d,e=csr(A_);h.addRows(len(A_),rhs,rhs,a,b,d,e);o.ix=np.arange(nv,dtype=np.int32)
    def lp(o,g,gp,gl):
        c=np.zeros(o.nv);k,m,na=o.k,o.m,o.na
        for a,i in enumerate(o.ad): c[a*m:a*m+k]=o.G@g[i];c[na*m+i]=gp[i]
        for i in o.co: c[na*m+i]=g[i]@U[i]+gp[i]+gl[i]
        for j,(a,i) in enumerate(o.ld): c[o.b0+j]=gl[i]
        h=o.h;h.changeColsCost(o.nv,o.ix,c);h.setOptionValue('simplex_iteration_limit',4000);h.run()
        if h.getModelStatus()!=MS.kOptimal: h.clearSolver();h.run()
        if h.getModelStatus()!=MS.kOptimal: return None
        x=np.array(h.getSolution().col_value);L=np.zeros((NC,n));ph=np.clip(x[na*m:na*m+NC],0,1)
        for a,i in enumerate(o.ad): y=x[a*m:a*m+k];y[y<1e-10]=0;L[i]=o.G.T@y
        pl=np.zeros(NC)
        for i in o.co: L[i]=ph[i]*U[i];pl[i]=ph[i]
        for j,(a,i) in enumerate(o.ld): pl[i]=min(max(x[o.b0+j],0),ph[i])
        return L,ph,pl
    def cost(o,L,ph,pl,W,e,md):
        v=.5*np.sum((L.T@A@L)*W)
        for t,(u,w) in enumerate(UN): v+=ph[u]*ph[w]*e[t] if md[t]==0 else L[u]@W@L[w]+pl[u]*pl[w]*o.df[t]
        T=L.sum(0);return v-.08*(T@W@T)+.02
    def mode(o,L,ph,pl,W,e): return [0 if ph[u]*ph[v]*e[t]<=L[u]@W@L[v]+pl[u]*pl[v]*o.df[t] else 1 for t,(u,v) in enumerate(UN)]
    def fw(o,W,e,w,x,m0,maxit=20,tol=2e-7):
        o.df=[min(0.,e[t]-U[a]@W@U[b]) for t,(a,b) in enumerate(UN)];r=o.lp(-np.outer(2*m0/np.maximum(w,1e-9)-1,x),np.zeros(NC),np.full(NC,-1e-4))
        if r is None: return None
        L,ph,pl=r;md=o.mode(L,ph,pl,W,e);v=o.cost(L,ph,pl,W,e,md)
        for it in range(maxit):
            T=L.sum(0);g=A@L@W-.16*(W@T)[None,:];gp=np.zeros(NC);gl=np.zeros(NC)
            for t,(a,b) in enumerate(UN):
                if md[t]==0: gp[a]+=ph[b]*e[t];gp[b]+=ph[a]*e[t]
                else: g[a]+=W@L[b];g[b]+=W@L[a];gl[a]+=pl[b]*o.df[t];gl[b]+=pl[a]*o.df[t]
            r=o.lp(g,gp,gl)
            if r is None: break
            M,pn,ln=r;q1=o.cost(M,pn,ln,W,e,md);qh=o.cost((L+M)/2,(ph+pn)/2,(pl+ln)/2,W,e,md);aa=2*(v+q1-2*qh);bb=q1-v-aa;tt=1. if aa<=1e-15 else min(1.,max(0.,-bb/(2*aa)));L2=L+tt*(M-L);p2=ph+tt*(pn-ph);l2=pl+tt*(ln-pl);md2=o.mode(L2,p2,l2,W,e);v2=o.cost(L2,p2,l2,W,e,md2)
            if v2>v-tol: break
            L,ph,pl,v,md=L2,p2,l2,v2,md2
        return v,L,ph,md,pl
# ---------------------------------------------------------------- leaves
LRHS=-S2.astype(float)-.1*(S2==0)
SQ=2.**-16
class LeafLP:
    """min c.y, y>=0, sum y_j R_j <= LRHS.  rows: products of table forms (idx), base rows, rule rows, squares"""
    def __init__(o,T,idx,rules,cA,squares,cQ=5.):
        idx=np.array(sorted(idx));m=len(idx);iu=np.triu_indices(m);pi,pj=idx[iu[0]],idx[iu[1]];un=np.isin(np.arange(len(T)),UNITS);kp=~(un[pi]&un[pj]);pi,pj=pi[kp],pj[kp];P=prod(T[pi],T[pj])
        R=[np.hstack([P,np.zeros((len(P),6),np.int64)]),BR];o.tags=[('P',int(i),int(j)) for i,j in zip(pi,pj)]+[('B',k) for k in range(NBR)];c=[np.ones(len(P)),np.ones(NBR)]
        if rules: R.append(np.array([r for r in rules]));o.tags+=[('A',k) for k in range(len(rules))];c.append(np.asarray(cA,float))
        if len(squares): Q=np.array(squares,np.int64);R.append(np.hstack([prod(Q,Q),np.zeros((len(Q),6),np.int64)]));o.tags+=[('Q',tuple(map(int,q))) for q in squares];c.append(np.full(len(Q),cQ))
        o.Ri=np.vstack(R);o.R=o.Ri*SQ;o.c=np.concatenate(c)
    def solve(o):
        x=lpmin(o.c,o.R,-INF,LRHS)
        if x is None: return None
        k=np.nonzero(x>0)[0];R=o.Ri[k].astype(object)
        for b in range(2,44,2):
            Y=[int(v) for v in np.rint(x[k]*2.**(b-16))]
            if max(Y,default=0)>=1<<43: return None
            t=sum((a*r for a,r in zip(Y,R)),np.zeros(NV,object))+S2
            if max(t)<=0: return [(o.tags[i],a) for i,a in zip(k,Y) if a]
        return None
class Node:
    __slots__=('id','F','act','A','P','Q','d','t','w','lead','wt','use')
    def __init__(o,id,F,act,A,P,Q,d,wt=1.): o.id,o.F,o.act,o.A,o.P,o.Q,o.d,o.t,o.w,o.lead,o.wt,o.use=id,F,act,A,P,Q,d,1.,None,None,wt,None
def pcoef(E):
    if E>=.0199: return None
    l=int(np.floor((.1+np.sqrt(max(0.,.01-E/2)))*1000))
    while E>2*l*(200-l)/1e6+1e-15 and l>100: l-=1
    return l if l>100 else None
class Solver:
    def __init__(o,log=None,procid=0):
        o.nv=4;o.nh=8;o.nst=3;o.nth=5;o.pool=60;o.marg=E_('MARG',1.2e-5);o.log=log;o.pm=PM(2,True);o.cnt=dict(lps=0,noopt=0,bad=0,rf=0,rk=0,lf=0,lk=0);o.nr=0;o.pid=procid;o.prof={};o.why={}
        R=[np.r_[S2,0]]+[np.r_[r/65536.,-(k>=14)] for k,r in enumerate(BR)];o.base=(np.array(R,float),[1.]+[0.]*NBR,[1.]+[INF]*NBR,[('N',)]+[('B',k) for k in range(NBR)])
        for k,s in ((14,256*500.),(15,512*20.)): o.base[0][k+1][:-1]=BR[k]/s
    def new(o,r,nd): r.nid=nd.id;r.m=len(nd.F);r.ex=None;r.rid=(o.pid,o.nr);o.nr+=1;return r
    def simple(o,nd,Fa,f,l=None):
        """rules for the half 'classes f full, l filler' (l None: f alone, mass>=1/2)"""
        L=f[:,None]*U.astype(float);ph=f.astype(float);pl=f.astype(float);md=[(0,)*6]
        if l is not None:
            L[l]=.5*ONE-f@U;ph[l]=1.
            if l<6:
                x=lpmin(np.r_[np.full(len(Fa)+n,1e-9),1.],np.vstack([-np.eye(n),-Fa,U[l][None]]),L[l],np.full(n,INF),np.r_[np.full(len(Fa)+n,INF),1.])
                if x is not None: ph[l]=min(1.,x[-1]+1e-7)
                x=lpmin(np.r_[np.full(len(Fa)+n,1e-9),-1.],np.vstack([np.eye(n),Fa,U[l][None]]),L[l],L[l],np.r_[np.full(len(Fa)+n,INF),1.])
                if x is not None: pl[l]=max(0.,x[-1]-1e-7)
                if any(l in p and f[p[0] if p[1]==l else p[1]] for p in UN): md.append(tuple(1 if l in p and f[p[0] if p[1]==l else p[1]] else 0 for p in UN))
        out=[]
        for m in md: r=ER();r.ty='A';r.L=L;r.ph=ph;r.pl=pl;r.mode=m;r.sm=(f,l);r.l=None;r.lc=l;r.fl=frow(L,ph,m,pl);out.append(o.new(r,nd))
        return out
    def rot(o,nd,Fa):
        b=[-(lin(Fa,-q) or 0) for q in (U[12],U[13],XX,YY)];l=pcoef(max(0,b[0]*b[2]+b[1]*b[3]+b[0]*b[1])+4e-6)
        if l is None: return None
        cur=[r for r in nd.A if r.ty=='R']
        if cur and max(r.l for r in cur)>=l-1: return None
        r=ER();r.ty='R';r.l=l;r.sm=None;r.act=tuple(nd.act);r.fl=np.r_[rowR(l)/(10.*l),-1.];return o.new(r,nd)
    def exrow(o,nd,r):
        if r.ex is None:
            t0=time.time()
            if r.ty=='A': r.ex=exactify(r,nd.F)
            else:
                idx=set(r.act)|set(range(15));T=nd.F[:r.m];r.ex=exrot(r.l,T,idx)
            if r.ex is False: o.why['rot']=o.why.get('rot',0)+1;print('ROT',r.l,nd.id,flush=True)
            if isinstance(r.ex,str):
                o.why[r.ex]=o.why.get(r.ex,0)+1;r.ex=False
            o.cnt['rf' if r.ex is False else 'rk']+=1;o.prof['ex']=o.prof.get('ex',0)+time.time()-t0
        return r.ex
    def leaf(o,nd):
        """exact certificate; nd.use=(rules with positive dual, squares)"""
        t0=time.time();A_,QQ=nd.use;ok=[]
        for r in A_:
            if o.exrow(nd,r) is not False: ok.append(r)
        idx=set(nd.act)|set(UNITS)|{5,14};L=LeafLP(nd.F,idx,[r.ex[-1] for r in ok],[3. if r.nid!=nd.id else 6. for r in ok],QQ);z=L.solve();o.prof['leaf']=o.prof.get('leaf',0)+time.time()-t0
        if z is None:
            o.cnt['lf']+=1
            return None
        o.cnt['lk']+=1;return [((t[0],ok[t[1]].rid) if t[0]=='A' else t,a) for t,a in z],[ok[t[1]] for t,a in z if t[0]=='A']
    def bound(o,nd,rounds=24,find=True):
        """returns ('ok',t,None) closed (nd.use set) | ('br',t,info) | ('bad',t,None)"""
        NN=NV+1;lp=LP(NN);lp.add(*o.base[:3],list(o.base[3]));Fa=sf(nd.F[nd.act]);UF=sf(nd.F);A_=np.array(nd.act);AR=nd.A=list(nd.A);inA=set();QQ=[np.asarray(q) for q in nd.Q];rl=None
        if find:
            r=o.rot(nd,Fa)
            if r is not None: AR=nd.A=[q for q in AR if q.ty!='R']+[r]
        def addA(ks):
            if ks: lp.pos(np.array([AR[k].fl for k in ks]),[('A',k) for k in ks]);inA.update(ks)
        def addP(ps):
            if len(ps): ps=np.array(ps);v=np.zeros((len(ps),NN));v[:,:NQ]=prod(UF[ps[:,0]],UF[ps[:,1]]);lp.pos(v,[('P',)]*len(ps))
        def addQ(C,k0):
            if len(C): C=np.array(C)/1000.;v=np.zeros((len(C),NN));v[:,:NQ]=prod(C,C);lp.pos(v,[('Q',k0+i) for i in range(len(C))])
        def close(x):
            if x is None: nd.use=([],QQ)
            else: y=lp.y;nd.use=([AR[lp.tags[i][1]] for i in range(len(y)) if lp.tags[i][0]=='A' and abs(y[i])>1e-9],[QQ[lp.tags[i][1]] for i in range(len(y)) if lp.tags[i][0]=='Q' and abs(y[i])>1e-12])
            nd.t=-1. if x is None else float(x[-1]);return 'ok',nd.t,None
        addA([k for k,r in enumerate(AR) if r.ty=='R' or k>=len(AR)-20]);addP(nd.P);addQ(QQ,0);last=9;stall=0;cand=[];afr=0;x=None;w=None
        for r in range(rounds):
            t0=time.time();x=lp.solve();o.cnt['lps']+=1;o.prof['lp']=o.prof.get('lp',0)+time.time()-t0
            if x is None or not isinstance(x,str) and x[-1]<-o.marg: return close(x)
            if isinstance(x,str): o.cnt['bad']+=1;nd.t=last if last<9 else 5e-3;return 'bad',nd.t,None
            t=x[-1];W=np.zeros((n,n));W[I,J]=x[:NQ];W[J,I]=x[:NQ];v=np.clip(W@ONE,0,None);v/=ONE@v;w=np.clip(U@v,1e-12,None);e=np.clip(x[NQ:NQ+6],0,None);new=0
            if len(AR)>len(inA): a=np.array([a.fl[:-1]@x[:-1] for a in AR]);ks=[int(k) for k in np.argsort(a) if a[k]<t-1e-9 and int(k) not in inA][:12];addA(ks);new+=len(ks)
            FW=Fa@W;V2=FW@Fa.T;q=np.argwhere(FW<-1e-8);ps=[]
            if len(q): vals=FW[FW<-1e-8];o1=np.argsort(vals)[:25];ps+=[(CL[int(j)],int(A_[i])) for i,j in q[o1]]
            iu=np.triu_indices(len(Fa));v2=V2[iu];bad=np.where(v2<-1e-8)[0];o2=bad[np.argsort(v2[bad])[:40]];ps+=[(int(A_[iu[0][b]]),int(A_[iu[1][b]])) for b in o2];addP(ps);nd.P=nd.P+ps;new+=len(ps)
            ev,Ue=np.linalg.eigh(W);C=[np.rint(Ue[:,i]*1000).astype(np.int64) for i in range(4) if ev[i]<-1e-6];C=[u for u in C if (u/1000.)@W@(u/1000.)<-5e-7]
            if C: addQ(C,len(QQ));QQ+=C;new+=len(C)
            if find and (r%2==0 or new==0):
                t0=time.time()
                if rl is None: rl={};wmn=[max(0.,lin(Fa,U[i]) or 0.) for i in range(NC)]
                wmin_ok=lambda l:wmn[l]>8*MU
                z=np.concatenate([w,np.minimum(e,[w[a]*w[b] for a,b in UN])]);b_,c,g_,(S,j,th_)=o.pm.full(z,tol=6e-3,pool=o.pool);cand=[];ad=0;sd=[]
                for q in range(len(c)):
                    if c[q]>.02+t+2e-3 or len(cand)>=max(5,o.nh): break
                    f=(int(S[q])>>np.arange(NC))&1;l=int(j[q]);rr=ONE-2*(f@U);q2=2*U[l]-rr;m1=lin(Fa,rr);m2=lin(Fa,q2)
                    if m1 is None or m2 is None: return close(None)
                    if len(sd)<o.nst and wmin_ok(l): m0=f*w;m0[l]=th_[q]*w[l];sd.append((m0,l))
                    if m1>=-1e-10 and m2>=-1e-10:
                        if c[q]<.02+.8*t and ad<8:
                            for a in o.simple(nd,Fa,f,l):
                                if a.fl[:-1]@x[:-1]<t-1e-8: AR.append(a);addA([len(AR)-1]);ad+=1;new+=1
                    else:
                        if (m1<-1e-10 and -(lin(Fa,-rr) or 0)<2e-6) or (m2<-1e-10 and -(lin(Fa,-q2) or 0)<2e-6) or m1>-2e-6 and m2>-2e-6: continue
                        cand.append((c[q],f,l,m1,m2))
                o.prof['half']=o.prof.get('half',0)+time.time()-t0
                if new==0 or afr<3 or r%3==0:
                    t0=time.time();afr+=1
                    if rl is None: rl={};wmn=[max(0.,lin(Fa,U[i]) or 0.) for i in range(NC)]
                    y={lp.tags[i][1]:lp.y[i] for i in range(len(lp.y)) if lp.tags[i][0]=='A'};ac=sorted([k for k in inA if y.get(k,0)>1e-6 and AR[k].ty=='A'],key=lambda k:-y.get(k,0));sd+=[(AR[k].L@v,AR[k].lc) for k in ac[:3]];ks=[]
                    for m0,lc in sd:
                        if lc is None or wmn[lc]<=8*MU: continue
                        if lc not in rl: rl[lc]=Rule(Fa,wmn,(lc,))
                        res=rl[lc].fw(W,e,w,v,m0)
                        if res is None: continue
                        q,L,ph,md,pl=res
                        if q-.02<t-1e-6:
                            a=ER();a.ty='A';a.L=L;a.ph=ph;a.pl=pl;a.mode=tuple(md);a.sm=None;a.l=None;a.lc=lc;a.fl=frow(L,ph,md,pl);AR.append(o.new(a,nd));ks.append(len(AR)-1)
                    addA(ks);new+=len(ks);o.prof['fw']=o.prof.get('fw',0)+time.time()-t0
            if new==0: break
            stall=stall+1 if last-t<max(1e-6,.004*t) else 0;last=t
            if stall>=(5 if find else 3): break
            if not find and r>=4: break
        nd.t=t;nd.w=w
        if len(lp.y)<len(lp.tags):
            x2=lp.solve();o.cnt['lps']+=1
            if x2 is None or not isinstance(x2,str) and x2[-1]<-o.marg: return close(x2)
        yy=lp.y;CC=np.zeros(NQ)
        if find:
            for i in np.nonzero(yy>1e-9)[0]:
                if i<len(lp.tags) and lp.tags[i][0]=='A': CC+=yy[i]*AR[lp.tags[i][1]].fl[:NQ]
                elif i<len(lp.tags) and lp.tags[i]==('B',15): CC+=yy[i]*ROWF[:NQ]/20.
            sl=np.array([a.fl[:-1]@x[:-1]-t if a.ty=='A' else -9 for a in AR]) if AR else np.zeros(0);keep=sorted(np.argsort(sl)[:40].tolist());nd.A=[AR[k] for k in keep if sl[k]<.01]
        if len(nd.P): ps=np.array(nd.P);a=prod(UF[ps[:,0]],UF[ps[:,1]])@x[:NQ];nd.P=[tuple(p) for p in ps[a<1e-6][:220].tolist()]
        nd.Q=[u for u in QQ if (u/1000.)@W@(u/1000.)<1e-6][:40];return 'br',t,(W,w,v,e,CC,cand)
    def child(o,nd,k,forms,mk=(),mt=()):
        F=nd.F;act=list(nd.act)
        for a in forms: a=norm(a);act=reduce(F,act,a);F=np.vstack([F,a[None]]);act.append(len(F)-1)
        c=Node(nd.id+(k,),F,act,list(nd.A),nd.P,nd.Q,nd.d+1);Fa=sf(F[act])
        for f,l in mk: c.A+=o.simple(c,Fa,f,l)
        for f,l in mt:                                                # only if the half is valid on the child
            rr=ONE-2*(f@U);a,b=lin(Fa,rr),lin(Fa,2*U[l]-rr)
            if a is not None and b is not None and a>=-1e-10 and b>=-1e-10: c.A+=o.simple(c,Fa,f,l)
        return c
    def process(o,nd):
        for k in range(4):                                            # drop the rules which have no exact version
            st,t,I_=o.bound(nd)
            if st!='ok': break
            nd.lead=o.leaf(nd)
            if nd.lead is not None: o.wleaf(nd);return []
            nd.t=0.;m=len(nd.A);nd.A=[r for r in nd.A if r.ex is not False]
            if len(nd.A)==m: break
        opts=[];Fa=sf(nd.F[nd.act]);w=None
        if I_ is not None:
            W,w,v,e,CC,cand=I_
            for (cq,f,l,m1,m2) in cand[:o.nh]:
                rr=ONE-2*(f@U);q2=2*U[l]-rr;b1,b2=m1<-1e-10,m2<-1e-10
                if b1 and b2: ch=[([rr,q2],[(f,l)]),([-rr],[(f,None)]),([rr,-q2],[])]
                elif b1: ch=[([rr],[(f,l)]),([-rr],[(f,None)])]
                else: ch=[([q2],[(f,l)]),([-q2],[])]
                opts.append([o.child(nd,i,g,H) for i,(g,H) in enumerate(ch)])
            z=np.concatenate([w,np.minimum(e,[w[a]*w[b] for a,b in UN])]);b_,c,g_,(S_,j_,th_)=o.pm.full(z,tol=6e-3,pool=o.pool);seen=set()
            for q in range(len(c)):                                   # split where the fraction of the partial border class equals its value at the current point
                l=int(j_[q]);p=int(round(128*th_[q]))
                if len(seen)>=o.nth or c[q]>.02+t: break
                if l>=6 or not 2<=p<=126 or (l,round(c[q],6)) in seen: continue
                f=(int(S_[q])>>np.arange(NC))&1;a=128*(ONE-2*(f@U))-2*p*U[l]
                if min(-(lin(Fa,a) or 0),-(lin(Fa,-a) or 0))<.4: continue
                seen.add((l,round(c[q],6)));opts.append([o.child(nd,0,[a],(),[(f,l)]),o.child(nd,1,[-a],(),[(f,l)])])
            gm=np.zeros((n,n));gm[I,J]=CC;gm=(gm+gm.T)/2;Cv=W-np.outer(v,v);sc=np.zeros(NC)
            for i in range(NC):                                       # drop of the gap <gm,Cov> when the class mass i is fixed
                ca=Cv@U[i];va=U[i]@ca
                if va>1e-9: sc[i]=ca@gm@ca/va
            od=[int(i) for i in np.argsort(-sc)[:o.nv] if sc[i]>0]
            if not od: od=[int(np.argmax([U[i]@Cv@U[i] for i in range(NC)]))]
            for i in od:
                lo=lin(Fa,U[i]);hi=lin(Fa,-U[i])
                if lo is None or hi is None: continue
                hi=-hi;vg=VG if (hi-lo)*VG>=6 else 4*VG;c=int(round(vg*min(max(w[i],lo+.25*(hi-lo)),hi-.25*(hi-lo))))
                if lo*vg+.2<c<hi*vg-.2: a=vg*U[i]-c*ONE;opts.append([o.child(nd,0,[a]),o.child(nd,1,[-a])])
        if not opts:
            rg=[(-(lin(Fa,-U[i]) or 0)-(lin(Fa,U[i]) or 0),i) for i in range(NC)];mr,i=max(rg)
            if mr<2.5/(4*VG): print('POINT',nd.id,'t %.3e'%t,None if w is None else ' '.join('%.4f'%a for a in w),o.why,flush=True);o.cnt['noopt']+=1;o.wr(('F',nd.id,t));return []
            lo=lin(Fa,U[i]);vg=VG if mr*VG>=6 else 4*VG;a=vg*U[i]-int(round((lo+mr/2)*vg))*ONE;opts.append([o.child(nd,0,[a]),o.child(nd,1,[-a])])
        best=None
        for ch in opts:
            ts=[o.bound(q,rounds=5,find=False)[1] for q in ch];sc=sum(max(0,v)+(2e-4 if q.use is None else 0) for v,q in zip(ts,ch))
            if best is None or sc<best[0]: best=(sc,ch,ts)
        o.wr(('S',nd.id,[q.F[len(nd.F):].tolist() for q in best[1]]));out=[]
        for q in best[1]:
            q.wt=nd.wt/len(best[1])
            if q.use is not None:
                q.lead=o.leaf(q)
                if q.lead is None: q.t=1e-6;q.use=None
                else: o.wleaf(q);continue
            out.append(q)
        return out
    def wleaf(o,nd):
        c,rs=nd.lead
        for r in rs: o.wr(('R',r.rid,r.nid,r.m,r.ty,r.sm is not None,r.mode if r.ty=='A' else r.l,r.ex[:-1]))
        o.wr(('L',nd.id,c,float(nd.t)))
    def wr(o,rec):
        if o.log is not None: pickle.dump(rec,o.log)
def exrot(l,T,idx):
    """(K, terms, row): sum y T_i T_j <= K condR(l) coefficientwise"""
    c=condR(l);idx=np.array(sorted(idx));iu=np.triu_indices(len(idx));pi,pj=idx[iu[0]],idx[iu[1]];P=np.hstack([prod(T[pi],T[pj]),np.zeros((len(pi),6),np.int64)]);mg=np.r_[np.where(S2[:NQ]>0,S2[:NQ],1)*1.,np.zeros(6)]
    y=lpmin(np.ones(len(P)),P*SQ,-INF,c/1e6-1e-6*mg)
    if y is None: return False
    k=np.nonzero(y>0)[0];R=P[k].astype(object)
    for b in range(0,31,3):
        K=1<<b;Y=[int(v) for v in np.rint(y[k]*SQ*1e6*K)];t=sum((a*q for a,q in zip(Y,R)),np.zeros(NV,object))-K*c.astype(object)
        if max(t)<=0: return K,tuple((int(pi[i]),int(pj[i]),a) for i,a in zip(k,Y) if a),rowR(l)*16
    return False
def rootforms(c0,c1):
    """h in [c0/256,c1/256]"""
    jm=2*(U[0]+U[1]+U[2]);F=[]
    if c0>0: F.append(norm(256*jm-c0*ONE))
    if c1<256: F.append(norm(c1*ONE-256*jm))
    return F
def root(c0,c1): F=np.vstack([FIX]+[f[None] for f in rootforms(c0,c1)]).astype(np.int64);return Node((),F,[5]+list(range(15,len(F))),[],[],[],0)
