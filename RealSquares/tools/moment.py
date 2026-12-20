"""Untrusted integer coefficient generator. The proof consumes only the
table, rechecking the scaled polynomial differential equation on all rows."""
from pathlib import Path
from dickman import N, P, rows as jrows
if N!=512: raise ValueError(N)
B=2**60
rows=[[0]*6 for i in range(N//16)]
for i in range(N//16,8*N):
    row=[sum(rows[-1])]
    for k in range(5):
        c=jrows[i-N//16][k]
        lag=(rows[i-N][k]+jrows[i-N][k]) if i>=N else 0
        z=(6-4*k)*row[k]+c-4*lag
        q=4*i*(k+1)
        row.append((z+q//2)//q)
    rows.append(row)
words=[]
for row in rows:
    if min(row)<-B or max(row)>=B:raise ValueError('overflow')
    words.append(sum((B+x)<<(61*k) for k,x in enumerate(row)))
def tree(i,n,level):
    if n==1:
        return '0x'+format(sum(w<<(366*k) for k,w in enumerate(words[16*i:16*i+16])),'x')
    sp='  '*(1+level)
    a=tree(i,n//2,level+1)
    b=tree(i+n//2,n//2,level+1)
    return f'if i < {i+n//2} then\n{sp}  {a}\n{sp}else\n{sp}  {b}'
s='''import Ptwo.DickTable
/-! Proposed coefficients of the moment, each in a biased 61-bit slot. -/
namespace Ptwo.MTable
def page (i : Nat) : Nat :=
  '''+tree(0,256,0)+'''

def bias : Nat := 2^60
def raw (i : Nat) := (page (i/16) >>> (366*(i%16))) % (2^366)
def val (r k : Nat) := (r >>> (61*k)) % 2^61
end Ptwo.MTable
'''
if __name__=='__main__': (Path(__file__).resolve().parents[1]/'Ptwo/MTable.lean').write_text(s)
