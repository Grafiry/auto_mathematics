"""Audit interval coverage and exact arithmetic on all recorded slab summaries.

The C++ implementation generates the analytic bounds. This independent parser
accepts hexadecimal binary64 output as an exact rational number and does not use
decimal approximations in any decision.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import math
root = Path(__file__).resolve().parent / 'logs'
schedule = [
 ('local-035-180',128,35,180,32,0,48),
 ('local-180-200',128,180,200,16,0,48),
 ('bulk-200-300',64,200,300,16,1,48),
 ('bulk-300-450',64,300,450,24,1,96),
 ('bulk-450-600',64,450,600,24,1,160),
]
# Bounds used on the final page of the manuscript. The exact endpoints of
# the least favorable panel are a reproducibility check for the recorded run.
published = {
 'local-035-180':('179.75','180','0.01038636'),
 'local-180-200':('199.875','200','0.00525102'),
 'bulk-200-300':('200.25','200.5','0.00903359'),
 'bulk-300-450':('300','300.375','0.00841959'),
 'bulk-450-600':('450','450.375','0.02333475'),
}
def require(ok, message):
 if not ok:
  raise ValueError(message)
def exact(hexadecimal):
 x = float.fromhex(hexadecimal)
 require(math.isfinite(x), 'nonfinite result')
 return Fraction(x)
def verify(schedule, start, stop):
 next_left = Fraction(start)
 global_minimum = None
 total=0
 for name,scale,left,right,step,bulk,coarse in schedule:
  file = root/(name+'.log')
  payload=file.read_bytes()
  lines=payload.decode('ascii').splitlines()
  require(lines[0].startswith(f'# scale {scale},'),name+' scale')
  require(lines[-1].endswith(', PASS'),name+' unfinished')
  require(next_left==left,name+' initial endpoint')
  minimum=None
  count=0
  eta_max=Fraction(0)
  for line in lines[1:-1]:
   cells=line.split('#')[0].strip().split()
   require(len(cells)==14,name+' fields')
   low,high,z,fine,c,pstep,used_bulk,used=map(int,cells[:8])
   require(low==next_left*scale and low<high and high==min(low+step,right*scale),name+' gap')
   require(used_bulk==bulk and 0<=used and (bulk or not used),name+' mode')
   require((z,fine,c,pstep)==(max(15*scale//4,3*high//100),2,coarse,2*scale//3),name+' parameters')
   basic,extra,sq,revised,eta,gain=map(exact,cells[8:])
   require(min(basic,extra,sq,revised,eta)>=0 and eta<1,name+' bounds')
   require(Fraction(1,200)<gain<=Fraction(high,scale)-revised-sq,name+' quantitative margin or rounding')
   if minimum is None or gain<minimum:
    minimum=gain
    where=Fraction(low,scale),Fraction(high,scale)
   eta_max=max(eta,eta_max)
   next_left=Fraction(high,scale)
   count+=1
  require(next_left==right,name+' final endpoint')
  require(count*step==(right-left)*scale and count>0 and
          exact(lines[-1].split()[3].strip(','))==minimum,name+' count or minimum')
  x,y,c=map(Fraction,published[name])
  require(where==(x,y) and minimum>c,name+' published panel or threshold')
  total+=count
  global_minimum=minimum if global_minimum is None else min(global_minimum,minimum)
  print(f'{name}  slabs {count}  min > {(minimum*10**8).__floor__()-1}/10^8  eta <= {(eta_max*10000).__ceil__()}/10000  sha256 {hashlib.sha256(payload).hexdigest()}')
 require(next_left==stop,'final endpoint')
 require(total==1940,'total rows')
 require(global_minimum==Fraction(184753971525,35184372088832),'recorded exact minimum')
 print(f'PASS for {total} contiguous slabs covering [{start}, {stop}], minimum recorded margin {global_minimum}')
if __name__=='__main__':
 require((root/'rows.log').read_text().endswith('PASS\n'), 'row check')
 require((root/'exact-rows.log').read_text().endswith('PASS\n'),'integer row check')
 verify(schedule,35,600)
