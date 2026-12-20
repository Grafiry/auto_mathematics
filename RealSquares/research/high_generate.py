"""Serialize the scenario table and independently checked candidate meshes."""
from pathlib import Path
import csv
from high_checker import rows
root=Path(__file__).resolve().parents[1]
def rec(v):return '⟨'+','.join(map(str,v))+'⟩'
def write(name,body): (root/'Ptwo'/f'{name}.lean').write_text(body)
def main():
 rs=rows()
 with open(root/'research'/'high-witness.csv') as f:
  rd=csv.reader(f);next(rd);ws=[tuple(map(int,r)) for r in rd]
 assert len(ws)==len(rs) and all(w[0]==i and w[1]==r[0] for i,(r,w) in enumerate(zip(rs,ws)))
 data='''import Ptwo.HighCalc

/-! Original scene labels and the unrounded integer data for the high-mark bounds. -/
namespace Ptwo.High

def Accepted (s : Scene) : Prop := ∃ m : Mesh, check s m = true

def table : List (ℕ × Scene) := [
'''
 data+=',\n'.join('  ('+str(g)+','+rec(r)+')' for g,*r in rs)
 data+=''']

def scenes : List Scene := table.map Prod.snd

end Ptwo.High
'''
 write('HighData',data)
 groups=sorted(set(r[0] for r in rs))
 allrows=[]
 for g in groups:
  body='''import Ptwo.HighData

/-! Each candidate is reduced via the kernel including the full inner sum. -/
namespace Ptwo.High

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

'''
  for i,(r,w) in enumerate(zip(rs,ws)):
   if r[0]!=g:continue
   name=f'accepted{i:03}'
   body+=f'''theorem {name} : Accepted {rec(r[1:])} :=
  ⟨{rec(w[2:7])}, by decide +kernel⟩

'''
   allrows.append(name)
  body+='end Ptwo.High\n'
  write(f'HighBatch{g:02}',body)
 cert=''.join(f'import Ptwo.HighBatch{g:02}\n' for g in groups)
 cert+='''
namespace Ptwo.High

set_option maxHeartbeats 1000000 in
theorem checked : ∀ s ∈ scenes, Accepted s := by
  simp only [scenes,table,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil,false_implies,show (∀ _ : Scene, True) ↔ True by simp, and_true]
'''
 for i,n in enumerate(allrows):
  cert+=('  refine ⟨'+n+', ?_⟩\n' if i<len(allrows)-1 else '  exact '+n+'\n')
 cert+='\nend Ptwo.High\n'
 write('HighCert',cert)
if __name__=='__main__':main()
