"""max over the system of  min_{simple halves} cost - 1/50, with and without the rotation row (index 15 of BR)"""
import sys,time,numpy as np,slp14
from slp14 import *
rot=int(sys.argv[1]);seed=int(sys.argv[2]);t0=time.time()
slp14.BR=BR if rot else BR[:15]
rng=np.random.default_rng(seed);P=[]
if rot: P.append(np.array([.1335,.1693,.0498,.1335,.0498,.1693,.1683,0,0,0,.0632,.0632,0,0]))
else:
    P.append(np.array([1/6]*6+[0]*8));P.append(np.array([.1335,.1693,.0498,.1335,.0498,.1693,.1683,0,0,0,.0632,.0632,0,0]))
    P.append(np.array([.2,.2,.1,.2,.1,.2]+[0]*8))
res=[]
while time.time()-t0<45:
    if P: w=P.pop(0)
    else:
        a=rng.dirichlet(np.ones(3)*2);b=rng.dirichlet(np.ones(3)*2);h=rng.uniform(.4,1);r=rng.dirichlet(np.ones(8)*.5)*(1-h);w=np.r_[a*h/2,b*h/2,r]
        if w[6]+w[9]<w[7]+w[10]: continue
    try: c,x,t_=run(w,rad=.03,it=60)
    except Exception as ex: continue
    v=x[:n];w=U@v;e=x[n:];res.append((c,w,e,quad(K0/1.,v,e)[0]))
print('rotation',rot,'runs',len(res))
for c,w,e,dn in sorted(res,key=lambda r:-r[0])[:4]: print('t %.3e'%c,'e(G) %.5f'%dn,'h %.4f'%(2*(w[0]+w[1]+w[2])),' '.join('%.4f'%a for a in w),'| e/ww',' '.join('%.2f'%(e[t]/max(1e-9,w[a]*w[b])) for t,(a,b) in enumerate(UN)))
