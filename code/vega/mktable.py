"""LaTeX table of the sizes of the certificates, read from the Lean files.   mktable.py leandir buildlog > table.tex"""
import sys,re,glob,os
d,log=sys.argv[1:];T={m[1]:float(m[2])*(1 if m[3]=='s' else 1e-3) for m in re.finditer(r'Data\.(R\w+) \(([\d.]+)(s|ms)\)',open(log).read())}
C=[0,64,102,128,154,179,192,205,218,256];tot=[0]*6;out=[]
for a,b in zip(C,C[1:]):
    fs=sorted(glob.glob(f'{d}/R{a:03d}*.lean'));s=''.join(open(f).read() for f in fs)
    r=[s.count('.leaf '),s.count('.rule ')+s.count('.rot '),len(re.findall(r'^theorem r\d+_',s,re.M)),len(fs)-1,sum(map(os.path.getsize,fs))/1e6,sum(T.get(os.path.basename(f)[:-5],0) for f in fs)]
    assert s.count('(.split ')==r[0]-1
    tot=[x+y for x,y in zip(tot,r)];out.append((f'${a}$--${b}$',r))
fm=lambda x:f'{x:,}'.replace(',','\\,')
print(r'''\begin{table}[ht]
\centering\small
\begin{tabular}{@{}rrrrrrr@{}}
\hline
$256\,h$ & leaves & halves and rotations & theorems & files & size (MB) & time (s)\\ \hline''')
for n,r in out+[('all',tot)]: print(('\\hline\n' if n=='all' else '')+' & '.join([n]+[fm(x) for x in r[:4]]+[f'{r[4]:.1f}',f'{r[5]:.0f}'])+r'\\')
print(r'''\hline
\end{tabular}
\par\medskip\caption{The certificates. A rule that is used in several subtrees is counted for each of them. The time is the time for the verification by Lean
on one laptop, summed over the files. The size and the time include the nine
short files that join the subtrees, which are not counted in the column ``files''.}\label{tab:data}
\end{table}''')
