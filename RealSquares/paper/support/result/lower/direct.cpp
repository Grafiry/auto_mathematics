#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdlib>
// A direct witness search. The arrays need only cover the two prime factors.
int main(){
    using std::uint64_t;
    constexpr int M=1300000, limit=2*M+5;
    std::vector<bool> prime(limit+1,true);
    prime[0]=prime[1]=false;
    for(int i=2;i*i<=limit;i++)if(prime[i])
        for(int j=i*i;j<=limit;j+=i)prime[j]=false;
    std::vector<int> after(limit+2,0),before(limit+1,0);
    for(int i=limit;i>=0;i--)after[i]=prime[i]?i:after[i+1];
    for(int i=1;i<=limit;i++)before[i]=prime[i]?i:before[i-1];
    int one=0,two=0,worst=0,arg=0;
    for(int n=1;n<=M;n++){
        uint64_t a=uint64_t(n)*n,b=a+2*n;
        if(a+1<=limit){
            int q=after[a+1];
            if(q && prime[q] && a<uint64_t(q) && uint64_t(q)<=b){
                one++;
                continue;
            }
        }
        bool ok=false;
        int tries=0;
        for(int p=before[n];p>=2 && 2*p>=n;p=before[p-1]){
            ++tries;
            uint64_t qmin=a/p+1;
            if(qmin>limit)std::abort();
            int q=after[qmin];
            uint64_t product=uint64_t(p)*q;
            if(prime[p] && prime[q] && a<product && product<=b){
                ok=true;
                ++two;
                if(tries>worst)worst=tries,arg=n;
                break;
            }
        }
        if(!ok){std::fprintf(stderr,"unsolved n=%d\n",n);return 1;}
    }
    std::printf("Verified 1 <= n <= %d, prime %d, prime product %d, maximum tested p count %d at n=%d\n",M,one,two,worst,arg);
    if(one+two!=M)return 1;
    std::puts("PASS");
}
