"""Generate an untrusted approximant. Its residual and joints are proved in Lean."""
from pathlib import Path
N=512
M=5
P=2**58
rows=[[i*P//N,P//N]+[0]*(M-1) for i in range(N)]
for i in range(N,8192):
    row=[sum(rows[-1])]
    for k in range(M):
        n=(1-k)*row[k]-rows[i-N][k]
        row.append((n+i*(k+1)//2)//(i*(k+1)))
    rows.append(row)
words=[]
for row in rows:
    ds=[c*(-1)**max(0,k-1) for k,c in enumerate(row)]
    if min(ds)<0 or max(ds)>=2**60: raise ArithmeticError('coefficient encoding')
    words.append(sum(a<<(60*j) for j,a in enumerate(ds)))
def tree(i,n,level):
    if n==1:
        return '0x'+format(sum(w<<(360*k) for k,w in enumerate(words[16*i:16*i+16])),'x')
    sp='  '*(1+level)
    a=tree(i,n//2,level+1)
    b=tree(i+n//2,n//2,level+1)
    return f'if i < {i+n//2} then\n{sp}  {a}\n{sp}else\n{sp}  {b}'
s='''import Ptwo.Tree
/-! Integers proposed by tools/dickman.py. Each polynomial has coefficients
of signs +,+,−,+,−,+ in six little-endian 60-bit fields. -/
namespace Ptwo.DickTable
def page (i : Nat) : Nat :=
  '''+tree(0,512,0)+'''

def raw (i : Nat) := (page (i/16) >>> (360*(i%16))) % (2^360)
def val (r k : Nat) := (r >>> (60*k)) % 2^60
end Ptwo.DickTable
'''
if __name__=='__main__': (Path(__file__).resolve().parents[1]/'Ptwo/DickTable.lean').write_text(s)
