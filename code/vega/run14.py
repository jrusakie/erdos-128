"""parallel driver: run14.py c0 c1 tmax procs [logdir|-]    range of h in units 1/256;  env NH,NV,NST,POOL,MARG"""
import bb14,multiprocessing as mp
from bb14 import *
def worker(args,q,stat,prog,stop,logf,pid):
    log=open(logf,'wb') if logf else None;o=Solver(log=log,procid=pid);loc=[]
    while not stop.value:
        if not loc:
            try:
                loc.append(q.get(timeout=.3))
                with stat.get_lock(): stat[3]-=1
            except queue.Empty: continue
        nd=loc.pop();ch=o.process(nd);cw=nd.wt-sum(c.wt for c in ch)
        with prog.get_lock(): prog.value+=cw
        with stat.get_lock():
            stat[0]+=1;stat[1]+=len(ch)-1;stat[2]=max(stat[2],nd.d)
            for i,k in enumerate(('lps','noopt','bad','rf','rk','lf','lk')): stat[4+i]+=o.cnt[k];o.cnt[k]=0
            if stat[1]==0: stop.value=1
        ch.sort(key=lambda c:-c.t)
        for c in ch:
            if stat[3]<14:
                with stat.get_lock(): stat[3]+=1
                q.put(c)
            else: loc.append(c)
    if log: log.close()
    for nd in loc[:2]: print('open: d',nd.d,'t %.2e'%nd.t,'F',len(nd.act),'A',len(nd.A),' '.join('%d=%.3f'%(i,nd.w[i]) for i in range(NC) if nd.w is not None and nd.w[i]>1e-3),flush=True)
def main():
    c0,c1=int(sys.argv[1]),int(sys.argv[2]);tmax=float(sys.argv[3]);np_=int(sys.argv[4]);logdir=sys.argv[5] if len(sys.argv)>5 and sys.argv[5]!='-' else None
    q=mp.Queue();stat=mp.Array('l',[0,1,0,1]+[0]*7);prog=mp.Value('d',0.);stop=mp.Value('i',0);q.put(root(c0,c1));t0=time.time()
    if logdir: os.makedirs(logdir,exist_ok=True);pickle.dump((c0,c1),open(logdir+'/range.pkl','wb'))
    P=[mp.Process(target=worker,args=((c0,c1),q,stat,prog,stop,f'{logdir}/w{i}.pkl' if logdir else None,i)) for i in range(np_)];[p.start() for p in P];last=0;st=lambda:f'{time.time()-t0:.0f}s closed {prog.value:.4f} nodes {stat[0]} open {stat[1]} depth {stat[2]} lps {stat[4]} pts {stat[5]} bad {stat[6]} rulefail {stat[7]} ruleok {stat[8]} leaffail {stat[9]} leafok {stat[10]}'
    while not stop.value and time.time()-t0<tmax:
        time.sleep(.5)
        if time.time()-last>30: last=time.time();print(st(),flush=True)
        if not any(p.is_alive() for p in P): print('all workers dead');break
    done=stat[1]==0;stop.value=1;print('DONE' if done else 'STOP',(c0,c1),{k:os.environ.get(k) for k in ('NH','NV','NST','POOL','MARG','MUB','ROT')},st(),flush=True);[p.join(2) for p in P];[p.terminate() for p in P]
if __name__=='__main__': main()
