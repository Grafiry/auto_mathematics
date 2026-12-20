// A separate witness-and-cover test for the real-base theorem.
// All successful witnesses certify an overlapping chain of open x-intervals.
// Uses an Euler least-prime-factor sieve and product offsets from k^2.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using i64 = std::int64_t;
constexpr int B = 1300000, limit = 2*B+5;
static void require(bool valid) { if (!valid) std::abort(); }
int main(){
 std::vector<int> lp(limit+1), primes;
 for(int n=2; n<=limit; ++n){
    if(!lp[n]){lp[n]=n;primes.push_back(n);}
    for(int p:primes){
       if(p>lp[n] || p>limit/n) break;
       lp[p*n]=p;
    }
 }
 auto prime=[&](i64 n){require(n>=2&&n<=limit);return lp[n]==n;};
 i64 prev=0, smallest=INT64_MAX, place=0;
 int single=0, pair=0, count=0;
 for(i64 k=1;k<=B;++k)for(int h=0;h<2;++h){
    if(k==1 && h==0)continue;
    const i64 a=k*k+k*h,b=a+k+h;
    i64 m=0;
    for(i64 j=a+1;j<b&&j<=limit;++j)if(prime(j)){m=j;break;}
    if(m)++single;
    // p=k-d, q=k+d+s. Then pq=k^2-d^2+ps.
    else for(i64 d=0;2*d<=k&&!m;++d){
       const i64 p=k-d;
       if(p<2 || !prime(p))continue;
       const i64 low=d*d+h*k, high=low+k+h;
       for(i64 s=low/p+1;p*s<high;++s){
          const i64 q=k+d+s;
          if(!prime(q))continue;
          require(p*q==k*k-d*d+p*s && q<=2*k+4);
          m=p*q; ++pair; break;
       }
    }
    require(m>a && m<b && m>prev);
    // x lies in (sqrt(m)-1, sqrt(m)) exactly when m is strictly interior.
    // Adjacent intervals overlap iff m-prev-1 < 2 sqrt(prev).
    if(!prev)require(1<m&&m<4);
    else {
       const i64 t=m-prev-1;
       require(0<=t&&t<=4*B+4);
       const i64 slack=4*prev-t*t;
       require(slack>0);
       if(slack<smallest)smallest=slack,place=k;
    }
    prev=m; ++count;
 }
 require(prev>i64(B)*B && count==2*B-1 && single+pair==count);
 std::printf("Euler sieve primes %zu, witnesses %d, prime %d, product %d\n",
    primes.size(),count,single,pair);
 std::printf("Adjacent strict overlaps %d, minimum positive integer slack %lld at k %lld\n",
    count-1,(long long)smallest,(long long)place);
 std::printf("Final m %lld. The open x-intervals cover [1,%d]. PASS\n",
    (long long)prev,B);
}
