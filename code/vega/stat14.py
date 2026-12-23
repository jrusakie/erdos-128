import sys,pickle,glob,math
from collections import Counter,defaultdict
import numpy as np
def load(d):
    S={};R={};L={};F=[]
    for f in glob.glob(d+'/w*.pkl'):
        with open(f,'rb') as h:
            while True:
                try: r=pickle.load(h)
                except EOFError: break
                except Exception as ex: break
                if r[0]=='S': S[r[1]]=r[2]
                elif r[0]=='R': R[r[1]]=r[2:]
                elif r[0]=='L': L[r[1]]=r[2:]
                else: F.append(r)
    for k,r in R.items():                                          # factors phi which are negative by rounding (about -1e-9) become 0
        if r[2]=='A' and any(c[0]<0 for c in r[5][1]):
            S_,cl,lo,tau=r[5];assert all(c[0]>-4096 and c[1] is None for c in cl if c[0]<0);R[k]=r[:5]+((S_,tuple((0,None,1,()) if c[0]<0 else c for c in cl),tuple((0,1,()) if i<6 and cl[i][0]<0 else q for i,q in enumerate(lo)),tau),)
    return S,R,L,F
if __name__=='__main__':
    for d in sys.argv[1:]:
        S,R,L,F=load(d);use=defaultdict(list);np_=[];nq=[];nb=[];na=[];yb=[]
        for i,(c,t) in L.items():
            k=Counter(x[0][0] for x in c);np_.append(k['P']);nq.append(k['Q']);nb.append(k['B']);na.append(sum(1 for x in c if x[0][0]=='A'));yb.append(max(a for _,a in c).bit_length())
            for tg,a in c:
                if tg[0]=='A': use[tg[1]].append(i)
        print(d,'splits',len(S),'leaves',len(L),'fails',len(F),'rules logged',len(R),'used',len(use))
        q=lambda v:'mean %.1f max %d'%(np.mean(v),max(v)) if v else '-'
        print('  P',q(np_),'| Q',q(nq),'| B',q(nb),'| A',q(na),'| ybits',q(yb),'| uses per rule',q([len(v) for v in use.values()]))
        lam=[];nu=[];D=[];cnl=[];cnn=[];sl=[];bits=[];nact=[];ph=[]
        for r in use:
            nid,m,ty,sm,md,ex=R[r]
            if ty!='A': continue
            Sc,cl,tau=ex;b=0;k=0
            for phi,l,dd,nn in list(cl)+[(0,())+tau]:
                b+=31+5+5+6+24+(0 if not l else sum(35 for _ in l))+len(nn)*(7+max([v.bit_length() for _,v in nn],default=0))
                if l: k+=1;lam.append(max(v for _,v in l).bit_length());sl.append(sum(v for _,v in l).bit_length());cnl.append(len(l))
                if nn: nu.append(max(v for _,v in nn).bit_length());cnn.append(len(nn))
                D.append(dd.bit_length())
            bits.append(b);nact.append(k)
        print('  A rules: lam bits',q(lam),'| sum lam bits',q(sl),'| cnt lam',q(cnl),'| nu bits',q(nu),'| cnt nu',q(cnn),'| D bits',q(D),'| rule bits',q(bits),'| classes with lam',q(nact),'| simple',sum(1 for r in use if R[r][3]),'rot',sum(1 for r in use if R[r][2]=='R'))
        lb=[sum(38 if x[0][0]=='P' else 39 if x[0][0] in 'AB' else 31+143 for x in c) for c,t in L.values()]
        print('  leaf bits',q(lb),'| total MB (binary)',(sum(lb)+sum(bits))/8e6)
