"""Cut model P_m: border cut into m aligned pieces. Classes: J[a][c] (a=0..m-1,c=0..2), x0..x2,y0..y2,x,y ; unknown diagonal edge masses e[a][c] between J[a][c],J[a][c+1]."""
import sys,time,itertools,ctypes,numpy as np,os
from ctypes import c_double,c_int,c_void_p
from scipy.optimize import linprog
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
        AF=A.copy()
        for u,v in s.U: AF[u,v]=AF[v,u]=1
        nb=[sum(1<<v for v in range(n) if AF[u,v]) for u in range(n)];out=[]
        def rec(R,P,X_):
            if not P and not X_: out.append(R);return
            # Bron-Kerbosch on complement
            piv=max((k for k in range(n) if (P|X_)>>k&1),key=lambda k:bin(P&~nb[k]&~(1<<k)).count('1'))
            for v in [k for k in range(n) if P>>k&1 and (nb[piv]>>k&1 or k==piv)]:
                rec(R|1<<v,P&~nb[v]&~(1<<v),X_&~nb[v]&~(1<<v));P&=~(1<<v);X_|=1<<v
        rec(0,(1<<n)-1,0);s.MI=np.array([[R>>k&1 for k in range(n)] for R in out],float)
        s.jm=np.zeros(n);s.jm[:3*m]=1
    def Wm(s,z):
        w=z[:s.n];W=s.A*np.outer(w,w)
        for (u,v),q in zip(s.U,z[s.n:]): W[u,v]=W[v,u]=q
        return W
    def full(s,z,tol=2e-3,pool=700,allow=None):
        n=s.n;w=z[:n];W=s.Wm(z);cap=20000;S=np.zeros(cap,np.int32);j=S.copy();th=np.zeros(cap);c=np.zeros(cap);k=c_int(0);w_=np.ascontiguousarray(w)
        b=L.halves(n,P_(w_),P_(np.ascontiguousarray(W)),c_double(tol),pool,P_(S),P_(j),P_(th),P_(c),ctypes.byref(k),P_(allow) if allow is not None else None);k=k.value;S,j,th,c=S[:k],j[:k],th[:k],c[:k]
        f=((S[:,None]>>np.arange(n))&1).astype(float);Sm=f.copy();ar=np.arange(k);f[ar,j]=th;dfj=(f@W)[ar,j];g=np.zeros((k,s.nz));g[:,:n]=f*((f*w)@s.A);g[:,:n]+=dfj[:,None]*(-Sm/w[j][:,None]);g[ar,j]+=dfj*(-th/w[j])
        for t,(u,v) in enumerate(s.U): g[:,n+t]=f[:,u]*f[:,v]
        return b,c,g,(S,j,th)
    def con(s,z,amax,emax,h0,h1,bal):
        n=s.n;w=z[:n];e=z[n:];V=[];G=[]
        V+=list(s.MI@w-amax);G+=list(np.hstack([s.MI,np.zeros((len(s.MI),s.nu))]))
        # total edges
        tot=.5*w@s.A@w+e.sum();g=np.concatenate([s.A@w,np.ones(s.nu)]);V.append(tot-emax);G.append(g)
        h=s.jm@w;g=np.concatenate([s.jm,np.zeros(s.nu)]);V.append(h-h1);G.append(g);V.append(h0-h);G.append(-g)
        for t,(u,v) in enumerate(s.U): g=np.zeros(s.nz);g[n+t]=1;g[u]=-w[v];g[v]=-w[u];V.append(e[t]-w[u]*w[v]);G.append(g)
        for a in range(s.m):
            i=3*a;r0,r1,r2=w[i:i+3];e01,e12,e20=e[i:i+3];val=e01*r2+e12*r0+e20*r1-2*r0*r1*r2;g=np.zeros(s.nz);g[i]=e12-2*r1*r2;g[i+1]=e20-2*r0*r2;g[i+2]=e01-2*r0*r1;g[n+i]=r2;g[n+i+1]=r0;g[n+i+2]=r1;q=20.*s.m;V.append(q*val);G.append(q*g)
        Eq=[];eq=[]
        if bal:
            for a in range(1,s.m): g=np.zeros(s.nz);g[:3]=1;g[3*a:3*a+3]=-1;Eq.append(g);eq.append(-(g@z))
        return np.array(V),np.array(G),Eq,eq
    def ascend(s,z,cfg,iters=150,tr=.03,allow=None):
        n=s.n;z=z.copy();b,c,g,_=s.full(z,allow=allow);v,G,Eq,eq=s.con(z,*cfg);ex=max(0,v.max(),max((abs(q) for q in eq),default=0));nz=s.nz
        for it in range(iters):
            k=len(c);act=v>-4*tr;Ga=G[act];va=v[act];Au=np.vstack([np.hstack([-g,np.ones((k,1)),np.zeros((k,1))]),np.hstack([Ga,np.zeros((len(Ga),1)),-np.ones((len(Ga),1))])]);bu=np.concatenate([c,-va]);cc=np.zeros(nz+2);cc[nz]=-1;cc[nz+1]=5;E=[np.concatenate([np.ones(n),np.zeros(s.nu+2)])]+[np.concatenate([q,[0,0]]) for q in Eq];bd=[(max(-tr,-z[t]),tr) for t in range(n)]+[(max(-tr*.3,-z[t]),tr*.3) for t in range(n,nz)]+[(None,None),(0,None)]
            q=linprog(cc,A_ub=Au,b_ub=bu,A_eq=np.array(E),b_eq=np.array([0.]+list(eq)),bounds=bd,method='highs')
            if q.status!=0:
                tr/=3
                if tr<1e-7: break
                continue
            y=np.clip(z+q.x[:nz],0,None);y[:n]/=y[:n].sum();nb,nc,ng,_=s.full(y,allow=allow);nv,nG,Eq2,eq2=s.con(y,*cfg);nx=max(0,nv.max(),max((abs(t) for t in eq2),default=0))
            if nb-5*nx>b-5*ex+1e-12:
                gain=nb-5*nx-b+5*ex;z,b,c,g,v,G,ex,Eq,eq=y,nb,nc,ng,nv,nG,nx,Eq2,eq2
                if gain<1e-9 and tr<1e-3: break
            else:
                tr/=3
                if tr<1e-7: break
        return b,z,ex
    def show(s,z): return ' '.join('%s=%.4f'%(s.N[t],z[t]) for t in range(s.n) if z[t]>5e-5)+' |e '+' '.join('%.4f'%q for q in z[s.n:])+' h=%.3f etot=%.4f'%(s.jm@z[:s.n],.5*z[:s.n]@s.A@z[:s.n]+z[s.n:].sum())
def job(q):
    m,cent,cfg,seed,T=q;M=PM(m,cent);nr=np.random.default_rng(seed);t0=time.time();R=[];k=0;n=M.n
    while time.time()-t0<T:
        w=nr.dirichlet(np.ones(n)*nr.choice([.3,1.,3.]));h=nr.uniform(max(.02,cfg[2]),min(cfg[3],.98));nj=3*m;w[:nj]*=h/w[:nj].sum();w[nj:]*=(1-h)/w[nj:].sum();e=np.array([w[u]*w[v] for u,v in M.U])*nr.uniform(0,.7,M.nu)
        try: b,z,ex=M.ascend(np.concatenate([w,e]),cfg)
        except Exception as err: continue
        k+=1
        if ex<1e-6: R.append((b,z))
    R.sort(key=lambda t:-t[0]);return k,R[:4]
if __name__=='__main__':
    from multiprocessing import Pool
    m=int(sys.argv[1]);cent=int(sys.argv[2])>0;T=float(sys.argv[3]);P=int(sys.argv[4]);amax=float(sys.argv[5]);emax=float(sys.argv[6]);bal=int(sys.argv[7]);cf=[tuple(map(float,q.split(':'))) for q in sys.argv[8:]]
    J=[(m,cent,(amax,emax,a,b,bal),19*k+3,T) for a,b in cf for k in range(P)];M=PM(m,cent)
    with Pool(min(10,len(J))) as p: O=p.map(job,J,chunksize=1)
    for i,(a,b) in enumerate(cf):
        o=O[i*P:(i+1)*P];R=sorted([r for q in o for r in q[1]],key=lambda t:-t[0]);print('m=%d cent=%d alpha<=%.3f e<=%.4f bal=%d h in [%.2f,%.2f] runs %d'%(m,cent,amax,emax,bal,a,b,sum(q[0] for q in o)))
        for v,z in R[:2]: print('   %.6f '%v+M.show(z),flush=True)
