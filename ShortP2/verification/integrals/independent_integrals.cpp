// Independent fixed-point integer upper sums. No floating point needed.
// All divisions use nonnegative arguments with explicit ceilings/floors.
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <vector>
using I=uint64_t;
using W=__uint128_t;
constexpr I S=I(1)<<30;
I ceilr(I a,I b){assert(b); return (a+b-1)/b;}
I down(I a,I b){return a*b/S;}
I up(I a,I b){return ceilr(a*b,S);}
I wideup(W a,W b){assert(b); W x=(a+b-1)/b; assert(x<=UINT64_MAX);return (I)x;}
struct Cell{ I lo,hi;};
Cell node(I i,I n){
  // sqrt(3) between 1732050807/10^9 and 1732050808/10^9
  constexpr I f=1000000000,r=1732050807;
  static_assert(r*r<3*f*f&&(r+1)*(r+1)>3*f*f);
  I a=(6*(i/2)+3)*f, b=6*n*f;
  I l=i%2?a+r:a-r-1;
  return {(I)(W(l)*S/b),wideup(W(l+1)*S,b)};
}
I gauss(I n){
  std::vector<Cell> pts;for(I i=0;i<2*n;i++)pts.push_back(node(i,n));
  I sum=0,q=ceilr(17563*S,100000);
  for(auto P:pts){
    I thi=ceilr(7437*S+17563*P.hi,100000);
    I U=ceilr(17563*(S-P.lo),100000),u=17563*(S-P.hi)/100000;
    I common=up(up(q,up(U,U)),S-I(W(19)*S*S/(1000*thi)));
    for(auto Q:pts) for(int region=0;region<=1;region++){
      I b=region? S/4+down(u,Q.lo)/3 : S/4-up(U,S-Q.lo);
      I l=region? b : S/4+3*down(u,S-Q.hi);
      I del=down(u,region? S-Q.hi:Q.lo);
      I top=up(common,region?ceilr(S-Q.lo,3):Q.hi);
      for(auto R:pts){
         I a=l+down(del,R.lo),D=b+down(del,S-R.hi);
         assert(a>=S/4&&a<=S&&b>S/16&&D>S/16&&D<S&&top<S/100);
         I bottom=down(down(a,D),b);
         I term=ceilr(top*S,bottom);
         assert(term<10*S);
         sum+=term;
      }
    }
  }
  I mean=ceilr(sum,8*n*n*n);
  I err=wideup(W(3)*6*24*70*625*S,4320*n*n*n*n);
  std::printf("L2 scale %llu mean %llu error %llu total %llu\n",S,mean,err,mean+err);
  return mean+err;
}
// 0 <= y <= 3/5. Approximate 2*atanh y with coefficients through 1/7.
// Upper tail uses 1/(9*(1-y^2)) <= 25/144. Scaled multiply down/up.
I lng(I a,I b,bool hi){
  assert(5*a<=3*b);
  I y=hi?ceilr(a*S,b):a*S/b;
  I r=hi?up(y,y):down(y,y);
  I v=hi?ceilr(25*S,144):0;
  for(I j=7;j>0;j-=2) {
    v=hi?ceilr(S,j)+up(v,r):S/j+down(v,r);
    if(j==1)break;
  }
  return 2*(hi?up(v,y):down(v,y));
}
I loss4(I n){
  // Grid a=i/n, s=j/n, b=k/(3n), next b=(k+3)/(3n), all exact.
  W sum=0;I count=0;
  for(I i=n/4;i<n/2;++i) for(I j=2*i;4*7437*(n+j)<100000*n;++j){
    I l=std::min(n,j+1);
    I KN=l*(j+1-i), KD=(2*j-l)*i;
    assert(KN>=KD);
    I K=ceilr(n*lng(KN-KD,KN+KD,true),j);
    assert(K<=4*S);
    I inv=ceilr(n*S,n+j);
    const I x=3*7437*(n+j);
    for(I k=n-i-1;k<=3*(i+1);k+=3){
      if(3*i+2*k>=3*n) break;
      I L=(3*n-3*i-2*k)*100000;
      if(L<=x) break;
      I d=3*n-3*i-6-k;
      I A=d*100000;
      assert(A>L);
      I rate=(19*3*n*S)/(1000*d);
      assert(rate<inv);
      I first=up(inv-rate,lng(L-x,2*A-L-x,true));
      I sub=down(rate,lng(L-x,L+x,false));
      assert(first>=sub&&first<2*S);
      sum+=ceilr(K*(first-sub),i*k);
      ++count;
    }
  }
  I bound=wideup(sum*3,n*S);
  std::printf("L4 scale %llu exact-origin cubes %llu total %llu\n",S,count,bound);
  return bound;
}
I tail(){
  constexpr I R=I(1)<<44, n=1024, m=5*n/2;
  std::vector<I> f(m),g(m);f[0]=R;
  I fact=1;W all=0;
  for(I k=1;k<=8;k++){
    std::fill(g.begin(),g.end(),I(0));
    for(I j=0;j<m;j++) if(f[j])
      for(I i=n/4;i+j<m;i++) {
        I add=ceilr(f[j],i);
        assert(g[i+j]<UINT64_MAX-add);
        g[i+j]+=add;
      }
    f.swap(g);fact*=k;
    if(k%2||k<4)continue;
    W t=0;
    for(I j=0;j<m;j++) {
      if(22311*(n+j)>=75000*n)break;
      I p=wideup(W(75000*n-22311*(n+j))*R,n*100000);
      assert(p<=R);
      I a=f[j];
      for(I r=0;r<3;r++) a=wideup(W(a)*p,R);
      t+=wideup(W(a)*10*n,12*(n+j)*fact);
    }
    all+=t;
    assert(t<R);
    std::printf("L%llu scale %llu total %llu\n",k+2,R,(I)t);
  }
  return wideup(all*S,R);
}
int main(){
 I a=gauss(128),b=loss4(2048),d=tail();
 std::printf("tail scale %llu total %llu\n",S,d);
 std::printf("total loss %llu / %llu\n",a+b+d,S);
}
