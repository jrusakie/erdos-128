"""Codes for the checker Erdos128/Vega/Check.lean.   encode.py certdir c0-c1 maxleaves outdir procs [subtree,subtree,...]"""
from compress import *
from trees import fcode
class W:                                                            # bit writer, lowest bits first
    def __init__(o): o.v=0;o.n=0
    def put(o,x,w): x=int(x);assert 0<=x<1<<w,(x,w);o.v|=x<<o.n;o.n+=w
def splitdesc(F):
    """F = x*ONE + y*(sum of classes in f) + z*U_l"""
    F=np.asarray(F,np.int64);s=np.arange(-2047,2048);g=np.empty((len(s),NC),np.int64)
    g[:,5]=s;g[:,6:]=F[5:];g[:,:3]=F[:3]-s[:,None];g[:,3:5]=F[3:5]+s[:,None]
    srt=np.sort(g,1);nd=(np.diff(srt,axis=1)!=0).sum(1)+1
    for i in np.nonzero(nd<=3)[0]:
        c=Counter(g[i].tolist());v=sorted(c,key=lambda a:-c[a])
        if len(v)==3 and c[v[2]]!=1: continue
        x=v[0];y=v[1]-x if len(v)>1 and (len(v)==3 or c[v[1]]>1) else 0;l=0;z=0;f=0
        if y: f=sum(1<<k for k in range(NC) if g[i][k]==v[1])
        odd=v[2] if len(v)==3 else (v[1] if len(v)==2 and not y else None)
        if odd is not None: l=int(np.nonzero(g[i]==odd)[0][0]);z=odd-x
        if max(abs(x),abs(y),abs(z))>=2048: continue
        t=x*ONE+y*sum((U[k] for k in range(NC) if f>>k&1),np.zeros(n,np.int64))+z*U[l];assert (t==F).all();return f,l,int(x),int(y),int(z)
    raise ValueError(F)
def splitcode(F):
    f,l,x,y,z=splitdesc(F);w=W();w.put(0,2);w.put(f,14);w.put(l,4)
    for a in (x,y,z): w.put(a+2048,12)
    return w.v
def putcert(w,c):
    D,wd,it=c;w.put(len(it),4);w.put(wd,5);w.put(D-1,wd)
    for j,nu in it: w.put(j,WI);w.put(nu,wd)
def rulecode(q):
    w=W()
    if q.l==15:
        K,tm=q.lo;g=[(i,j,y) for i,j,y in tm];wd=max(y.bit_length() for _,_,y in g);w.put(2,2);w.put(q.up,8);w.put(K,33);gr=grouping(g);w.put(len(gr),6);w.put(wd,6);putgroups(w,gr,wd);return w.v
    b=q.b;w.put(1,2);w.put(q.l,4);w.put((b-8)//3,2);w.put(sum(1<<k for k in q.full),14);w.put(len(q.fr),4)
    w.put(len(q.ex),4);w.put((1<<b)-q.phi if q.l<14 else 0,b);w.put(q.alp,b);w.put(sum(v<<i for i,v in enumerate(q.mode)),2)
    for k,v in sorted(q.fr.items()): w.put(k,4);w.put(v,b)
    for j,v in q.ex: w.put(j,WI);w.put(v,XW)
    putcert(w,q.lo)
    if q.l<14: putcert(w,q.up)
    return w.v
def grouping(P):
    """[(i,[(j,y)])] with few groups"""
    P=[(min(i,j),max(i,j),y) for i,j,y in P];out=[]
    while P:
        cnt=Counter(a for i,j,_ in P for a in {i,j});h=max(cnt,key=lambda a:(cnt[a],-a));g=[];nr=[]
        for i,j,y in P:
            if h in (i,j): g.append((j if i==h else i,y))
            else: nr.append((i,j,y))
        out.append((h,sorted(g)));P=nr
    return out
def putgroups(w,gr,wd):
    for h,g in gr:
        assert len(g)<32;w.put(h,WI);w.put(len(g),5)
        for j,y in g: w.put(j,WI);w.put(y,wd)
def leafcode(items,wd,ix):
    w=W();rw=sorted([(tg[1] if tg[0]=='B' else ix[tg[1]],y) for tg,y in items if tg[0]!='P']);gr=grouping([tg[1:]+(y,) for tg,y in items if tg[0]=='P']);wd=max(y for _,y in items).bit_length()
    w.put(3,2);w.put(wd,5);w.put(len(rw),5);w.put(len(gr),5)
    for k,y in rw: w.put(k,WI);w.put(y,wd)
    putgroups(w,gr,wd);return w.v
def emit(C):
    """list of codes of the chunk, rules at the lowest common ancestor of the leaves which use them"""
    use=defaultdict(list)
    for u in C.lv:
        for tg,y in C.sel[u.id][0]:
            if tg[0]=='A': use[tg[1]].append(u)
    base=len(path(C.t))-1;pl=defaultdict(list);out=[]
    for r,us in use.items():
        ps=[path(u)[base:] for u in us];k=0
        while all(len(p)>k for p in ps) and len({id(p[k]) for p in ps})==1: k+=1
        n0=ps[0][k-1];assert len(C.B)+len(n0.F)>=C.q[r].m;pl[id(n0)].append(r)
    def rec(u,ix,m):
        for r in sorted(pl[id(u)]): out.append(rulecode(C.q[r]));ix=dict(ix);ix[r]=m;m+=1
        assert m<=128 and len(C.B)+len(u.F)<=128
        if u.kids: out.append(splitcode(u.c));rec(u.kids[0],ix,m);rec(u.kids[1],ix,m)
        else: out.append(leafcode(*C.sel[u.id],ix))
    rec(C.t,{},16);return out
def codes_(t): return [fcode(f) for f in BB[NFIX:]]+[fcode(f) for f in t.F]
def job(a):
    k,=a;C=Chunk(BB,RR,CS[k]);t0=time.time();ok=C.run()
    if not ok: return k,None,None,len(C.lv),0,time.time()-t0
    c=emit(C);return k,codes_(C.t),c,len(C.lv),len(C.used),time.time()-t0
if __name__=='__main__':
    import multiprocessing as mp
    d,rg,mx,out,pr=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4],int(sys.argv[5]);c0,c1=map(int,rg.split('-'));BB,RR,root=prep(d,c0,c1);CS=cuts(root,mx);t0=time.time();res={};sys.setrecursionlimit(10000)
    ks=sorted(range(len(CS)),key=lambda k:-nl(CS[k]))
    if len(sys.argv)>6: ks=[int(a) for a in sys.argv[6].split(',')]
    fn=out+'/c%03d.pkl'%c0
    if os.path.exists(fn):                                          # chunks which are already done
        done={tuple(r[1]):r for r in pickle.load(open(fn,'rb')).values() if r[1] is not None}
        for k in range(len(CS)):
            r=done.get(tuple(codes_(CS[k])))
            if r is not None and r[3]==nl(CS[k]): res[k]=(k,)+tuple(r[1:])
        ks=[k for k in ks if k not in res];print('to do',len(ks))
    with mp.get_context('fork').Pool(pr) as p:
        for r in p.imap_unordered(job,[(k,) for k in ks],chunksize=1):
            res[r[0]]=r
            if len(res)%8==0: os.makedirs(out,exist_ok=True);pickle.dump(res,open(fn,'wb'))
            if r[1] is None: print('CHUNK FAILS',r[0],flush=True)
    os.makedirs(out,exist_ok=True);pickle.dump(res,open(fn,'wb'));g=[r for r in res.values() if r[1] is not None];hx=sum(len(hex(c))+1 for r in g for c in r[2]);lv=sum(r[3] for r in g)
    print(d,'chunks',len(CS),'ok',len(g),'leaves',lv,'rules',sum(r[4] for r in g),'hex chars',hx,'per leaf %.0f'%(hx/lv),'path chars',sum(len(hex(c))+2 for r in g for c in r[1]),'%.0f s'%(time.time()-t0),'cpu %.0f'%sum(r[5] for r in g))
