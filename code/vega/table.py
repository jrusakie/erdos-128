"""LaTeX table of the sizes of the certificates, read from the Lean files.   table.py leandir buildlog > table.tex
leandir: the directory Vega/Data; buildlog: output of `lake build` for these modules."""
import sys,re,glob,os
d,log=sys.argv[1:];TM={m[1]:float(m[2])*(1 if m[3]=='s' else 1e-3) for m in re.finditer(r'Data\.(R\w+) \(([\d.]+)(s|ms)\)',open(log).read())}
C=[0,64,102,128,154,179,192,205,218,256];tot=[0]*7;out=[]
for a,b in zip(C,C[1:]):
    fs=sorted(glob.glob(f'{d}/R{a:03d}_*.lean'));top=f'{d}/R{a:03d}.lean';k=[0]*4;th=0                     # kinds of nodes: split, half, rotation, leaf
    for f in fs:
        for c in re.findall(r'run_sound \(cs := \[(.*?)\]\)',open(f).read(),re.S):
            th+=1;q=[0]*4
            for x in c.split(','): q[int(x,16)%4]+=1
            assert q[3]==q[0]+1;k=[x+y for x,y in zip(k,q)]
    assert open(top).read().count('(.split ')==th-1
    al=fs+[top];r=[k[3],k[1],k[2],th,len(fs),sum(map(os.path.getsize,al))/1e6,sum(TM[os.path.basename(f)[:-5]] for f in al)];tot=[x+y for x,y in zip(tot,r)];out.append((f'${a}$--${b}$',r))
fm=lambda x:f'{x:,}'.replace(',','\\,')
print(r'''\begin{table}[ht]
\centering\small
\begin{tabular}{@{}rrrrrrrr@{}}
\hline
$256\,h$ & leaves & halves & rotations & theorems & files & size (MB) & time (s)\\ \hline''')
for n,r in out+[('all',tot)]: print(('\\hline\n' if n=='all' else '')+' & '.join([n]+[fm(x) for x in r[:5]]+[f'{r[5]:.2f}',f'{r[6]:.0f}'])+r'\\')
print(r'''\hline
\end{tabular}
\par\medskip\caption{The certificates. A half or a rotation that is used in several subtrees is counted for each of them. The time is the time for the verification by Lean
on one laptop, summed over the files. The size and the time include the nine
short files that join the subtrees, which are not counted in the column ``files''.}\label{tab:data}
\end{table}''')
