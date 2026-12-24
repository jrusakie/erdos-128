"""solves again the regions of leaves whose certificate cannot be rounded, with more slack in the rules.   repair.py certdir c0-c1 fixdir procs id [id ...]   (id: comma separated)
The trees found are written to fixdir and replace the leaves (see prep in compress.py)."""
import sys,os,pickle,time
os.environ.setdefault('MUB','12');os.environ.setdefault('MARG','2e-5')
from compress import *
import search,multiprocessing as mp
def solve_(a):
    k,uid,F,d=a;log=open('%s/w%d.pkl'%(d,k),'wb');o=search.Solver(log=log,procid=1000+k);act=[5]+list(range(15,41))
    for i in range(41,len(F)): act=reduce(F,act,F[i]);act.append(i)
    st=[search.Node(uid,F,act,[],[],[],0)];nn=0;t0=time.time()
    while st and nn<400 and time.time()-t0<900:
        nd=st.pop();st+=o.process(nd);nn+=1
    log.close();return k,uid,not st and not o.cnt['noopt'],nn,o.cnt['lk'],time.time()-t0
if __name__=='__main__':
    d,rg,out,pr=sys.argv[1:5];c0,c1=map(int,rg.split('-'));os.makedirs(out,exist_ok=True);B,R,root=prep(d,c0,c1);old=pickle.load(open(out+'/ids.pkl','rb')) if os.path.exists(out+'/ids.pkl') else {};nd={}
    def walk(t):
        nd[t.id]=t
        for c in t.kids: walk(c)
    walk(root);k0=max([k for k in old],default=-1)+1;job=[]
    for i,s in enumerate(sys.argv[5:]):
        uid=tuple(int(x) for x in s.replace('(','').replace(')','').split(',') if x.strip());u=nd[uid];assert not u.kids;job.append((k0+i,uid,np.array(B+[np.array(f,np.int64) for f in u.F]),out))
    with mp.get_context('fork').Pool(int(pr)) as p:
        for k,uid,ok,nn,nl_,t in p.imap_unordered(solve_,job):
            print(uid,'solved' if ok else 'FAILED','nodes',nn,'leaves',nl_,'%.0f s'%t,flush=True)
            if ok: old[k]=uid;pickle.dump(old,open(out+'/ids.pkl','wb'))
