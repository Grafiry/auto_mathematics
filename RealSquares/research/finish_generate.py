"""Serialize the 19 intervals from the source tables. All checks are repeated in Lean."""
import re, csv
from pathlib import Path
root=Path(__file__).resolve().parents[1]
p=root/'Ptwo'
U=10**10
def ml(x,y):return x*y//U
def mu(x,y):return (x*y+U-1)//U
def divup(n,d):return (n+d-1)//d
def sqr(a,k):
 for _ in range(k):a=ml(a,a)
 return a
def neglow(t):return sqr(U-divup(t,65536),16)
def negup(t):return divup(U*U,sqr(U+min(t,30*U)//262144,18))
def max_log(v):
 lo,hi=0,4*U
 while hi-lo>1:
  t=(lo+hi)//2
  if v<=ml(3499900000,neglow(t)):lo=t
  else:hi=t
 return lo
def record(x):return '⟨'+','.join(map(str,x))+'⟩'
def main():
 ss=list(csv.reader(open(root/'research'/'high-scenes.csv')))[1:]
 sw=(p/'SmallWideVerified.lean').read_text()
 data='''import Ptwo.FinishDefs
import Ptwo.SmallWideVerified

/-! Integer rows transcribed from the charge and slot tables. -/
namespace Ptwo.Finish

'''
 nums=[]
 for i in range(19):
  name=f'{i:02}'
  text=(p/f'EarlyBatch{name}.lean').read_text()
  run=tuple(map(int,re.search(r' : Run := ⟨([0-9,]+)⟩',text)[1].split(',')))
  low,scale,amin,amax,pmin,n,m=run
  paid=int(re.search(r'_exact : .*? = (\d+) :=',text)[1])
  upper,A,extra=map(int,re.search(r'group'+name+r' : check (\d+) (\d+) (\d+)',sw).groups())
  high=max(int(r[-1]) for r in ss if int(r[0])==i)
  witness=max_log(amax)
  ep=3500000000+divup((2000000+2*negup(ml(3500000000,low)//2))*U,low)
  income=ml(5614594700,U*U//ep+witness-divup(U,2*(pmin-1)))
  repeat=divup(3720000000 if low>=40*U else 4830000000,pmin-1)
  tail=mu(mu(34100000000,low),negup(low//3))
  debit=50000000+10000*(extra+high)+repeat+tail+paid
  print(name, 'income',income, 'debit',debit, 'slack',income-debit)
  assert income>debit
  data+=f'def row{name} : Row :=\n  ⟨{record(run)}, {upper}, {A}, {extra}, {high}, {paid}, {witness}⟩\n'
  nums.append(name)
 data+='\ndef rows : List Row := ['+','.join('row'+i for i in nums)+']\n\n'
 data+='def ExactRows : Prop :=\n  '+' ∧\n  '.join('Exact row'+i for i in nums)+'\n'
 data+='''
theorem exactByRow (h : ExactRows) : ∀ r ∈ rows, Exact r := by
  simpa only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,show (∀ _ : Row, True) ↔ True by simp,and_true,
    ExactRows] using h

theorem smallChecks : ∀ r ∈ rows, SmallWide.check r.upper r.massUpper r.extra = true := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,show (∀ _ : Row, True) ↔ True by simp,and_true]
'''
 for i in nums[:-1]:data+='  refine ⟨SmallWide.group'+i+',?_⟩\n'
 data+='  exact SmallWide.group18\n'
 data+='''
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allReady : rows.all ready = true := by decide +kernel

theorem covers : chain rows 217500000000 = true := by decide +kernel

end Ptwo.Finish
'''
 (p/'FinishData.lean').write_text(data)
 exact='import Ptwo.FinishData\n'+''.join('import Ptwo.EarlyBatch'+i+'\n' for i in nums)
 exact+='''
/-! The nineteen independently proved exact earlier-prime bills. -/
namespace Ptwo.Finish
open Early.Checked

theorem exactRows : ExactRows := by
  unfold ExactRows
'''
 for i in nums:
  term='⟨?_,?_⟩' if i!=nums[-1] else None
  if term:
   exact+='  refine ⟨?_,?_⟩\n  · '
  else:exact+='  '
  exact+=f'''rw [Exact,show row{i}.run = run{i} from rfl,show row{i}.paid = _ from rfl]
'''
  exact=exact.replace(f',show row{i}.paid = _ from rfl]',']')
  exact+=('    ' if term else '  ')+f'exact run{i}_exact\n'
 exact+='\nend Ptwo.Finish\n'
 (p/'FinishExact.lean').write_text(exact)
if __name__=='__main__': main()
