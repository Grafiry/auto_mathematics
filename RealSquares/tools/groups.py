from math import ceil
# l,h, maximum width of a high subpanel, 1000 times lower cutoff, lower prime, provisional high bound
groups=[
(21.75,22.5,.25,183,37,1510000),(22.5,24,.5,183,43,1530000),(24,26,1,170,42,1560000),(26,32,2,165,53,1615000),
(32,40,4,140,67,1690000),(40,56,4,115,78,1769000),(56,75,6,89,119,1838000),(75,96,6,71,173,1885000),
(96,112,5,59,250,1917000),(112,124,4,55,424,1931500),
(124,136,3,52,570,1943000),(136,148,3,49,720,1950500),(148,160,3,48,1100,1953500),
(160,180,4,46,1450,1958300),(180,210,5,44,2500,1962000),(210,260,10,41,4900,1966000),
(260,350,15,40,30000,1962000),(350,600,60,40,1000000,1957000),(600,0,0,40,1000000,1958000)]
def segments(l,h,step):
 if not step:return [(l,h)]
 out=[]
 while l<h:
  r=min(h,l+step)
  out.append((l,r))
  l=r
 return out
if __name__=='__main__':
 import csv
 with open('high-scenes.csv','w') as f:
  p=csv.writer(f,lineterminator='\n')
  p.writerow(['group','lo','hi','amin','amax','pmin','ceiling'])
  for i,(l,h,step,a,z,b) in enumerate(groups):
   for x,y in segments(l,h,step):
    p.writerow([i,0 if not y else int(1e6/y),ceil(1e6/x),1000*a,ceil(1000*a*z/(z-1)),z,b])
