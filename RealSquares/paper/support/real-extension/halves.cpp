// Second deterministic verifier of the two *strict* half intervals.
// The primality table stores the largest prime <= x. A failed search exits nonzero.
#include <cstdio>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <cstdlib>
int main() {
    constexpr int B=1300000, limit=2*B+5;
    using I=std::uint64_t;
    std::vector<unsigned char> prime(limit+1,1);
    prime[0]=prime[1]=0;
    std::vector<int> last(limit+1);
    for(int i=2;i<=limit;i++){
        if(prime[i]&&i<=limit/i)for(int j=i*i;j<=limit;j+=i)prime[j]=0;
        last[i]=prime[i]?i:last[i-1];
    }
    int self=0,prod=0,worst=0;
    for(int n=1;n<=B;n++){
        I a=I(n)*n;
        for(int h=0;h<2;h++){
            if(n==1&&!h)continue;
            I low=a+n*h,hi=low+n+h;
            if(low<limit && I(last[std::min(I(limit),hi-1)])>low){self++;continue;}
            bool ok=false;
            int scan=0;
            for(int p=last[n];p>=2&&2*p>=n;p=last[p-1]){
                scan++;
                I r=(hi-1)/p;
                if(r>limit)return 2;
                auto q=last[r];
                if(prime[p]&&prime[q]&&low<I(p)*q&&I(p)*q<hi){
                    ok=true;prod++;worst=std::max(worst,scan);break;
                }
            }
            if(!ok){std::printf("missing n=%d half=%d\n",n,h);return 1;}
        }
    }
    if(self+prod!=2*B-1)return 3;
    std::printf("prime=%d product=%d max_scan=%d\nPASS\n",self,prod,worst);
}
