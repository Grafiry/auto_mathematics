// Linear least-prime-factor sieve, no predecessor or successor table.
// Check every half interval via plain enumeration and endpoint inequalities.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
static void require(bool ok) { if (!ok) std::abort(); }
using I = std::int64_t;
int main() {
    constexpr I M = 1300000, limit = 2*M + 5;
    std::vector<int> lp(limit + 1), primes;
    for (I t=2;t<=limit;++t) {
        if (!lp[t]) { lp[t]=t; primes.push_back(t); }
        for (int p: primes) {
            if (p>lp[t] || p*t>limit) break;
            lp[p*t]=p;
        }
    }
    auto prime = [&](I x) { return x>=2 && x<=limit && lp[x]==x; };
    I singles=0, doubles=0, worst=0, worstn=0, which=0, completed=0;
    for (I n=1;n<=M;++n) {
        for (int upper: {0,1}) {
            if (n==1 && !upper) continue;
            const I a = n*(n+upper), b = (n+1)*(n+upper);
            I found=0, count=0;
            for (I m=a+1;m<b && m<=limit;++m) {
                if (prime(m)) { ++singles; found=m; break; }
            }
            if (!found) for (I p=n;2*p>=n && !found;--p) if (prime(p)) {
                ++count;
                require((b-1)/p<=limit);
                for (I q=a/p+1;p*q<b;++q) if (prime(q)) {
                    found=p*q; ++doubles;
                    break;
                }
            }
            require(a<found && found<b);
            if (count>worst) { worst=count; worstn=n; which=upper; }
            ++completed;
        }
    }
    require(completed==2*M-1 && singles+doubles==completed);
    std::printf("Linear sieve primes %zu. Strict intervals %lld, prime %lld, product %lld.\n",primes.size(),(long long)completed,(long long)singles,(long long)doubles);
    std::printf("Worst prime scan %lld, first at k=%lld, upper=%lld. PASS\n",(long long)worst,(long long)worstn,(long long)which);
}
