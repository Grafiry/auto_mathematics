"""Search deterministic candidate meshes. Exact arithmetic mirrors HighCalc.lean.
Successful witnesses are independently reduced in the Lean kernel."""
from high_checker import *
GRIDS=[(6,10,16),(9,14,20),(12,20,24),(15,26,28),(19,32,32),(22,42,36),
 (26,54,40),(32,68,42),(38,84,44),(44,102,48),(52,116,50),(64,142,50),(74,174,56),
 (88,210,58),(108,240,64),(125,290,68),(150,330,72),(175,410,80),(215,480,90),(260,570,96)]
def find(row):
 best=None
 for n,m,q in GRIDS:
  try:
   val,gap,w,c=evaluate(row,n,m,q)
  except ValueError:continue
  if gap>=0:
   best=(val,gap,w,c);break
 return best
def run():
 path=pathlib.Path(__file__).with_name('high-witness.csv')
 with path.open('w') as fp:
  out=csv.writer(fp,lineterminator='\n')
  out.writerow('row group first last rows cuts inner total margin active'.split())
  for i,r in enumerate(rows()):
   res=find(r)
   if res is None:print('failed',i,r,flush=True);continue
   v,d,w,c=res
   out.writerow([i,r[0],*w,v,d,c])
   print(i,r[0],w[2:],round(v/S,7),round(d/S,7),c,flush=True)
   fp.flush()
if __name__=='__main__':run()
