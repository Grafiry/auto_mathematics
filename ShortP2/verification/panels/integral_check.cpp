// Integer-only cross-check of the common Greaves integral. All nonnegative
// fixed-point operations round outward. Coordinates in the L4 loop are exact.
// Compile with assertions enabled and -fsanitize=undefined,integer.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <vector>
#ifdef NDEBUG
#error "Compile this certificate with assertions enabled"
#endif
using u = uint64_t;
using z = __uint128_t;
constexpr u F = 1ULL<<34;
u down(z a, u b) { assert(b); z q=a/b; assert(q<=UINT64_MAX); return (u)q; }
u up(z a, u b) { return down(a+b-1,b); }
u lo(u a,u b) {return down(z(F)*a,b);}
u hi(u a,u b) {return up(z(F)*a,b);}
u mulL(u x,u y) {return down(z(x)*y,F);}
u mulU(u x,u y) {return up(z(x)*y,F);}
// -log(1-a/b), represented by the ordinary positive Taylor series.
// Tail factor <=4 on the entire interval. This routine uses no FP logarithms.
template<int N> u neglogL(u a,u b) {
    const u t=lo(a,b); assert(4*t<=3*F);
    u v=0;
    for (int j=N;j>0;--j) v=mulL(t,v+F/u(j));
    return v;
}
template<int N> u neglogU(u a,u b) {
    const u t=hi(a,b); assert(4*t<=3*F);
    u v=up(4*F,N+1);
    for (int j=N;j>0;--j) v=mulU(t,v+up(F,u(j)));
    return v;
}
u baseL() {
    // log((1-V)/(.75)), log(.25/V)
    return mulL(lo(981,1000),neglogL<96>(17563,92563))
         - mulU(hi(19,1000),neglogU<96>(17563,25000));
}
struct node { u l,h,w; };
std::vector<node> gauss3(u n) {
    std::vector<node> nodes;
    // +-sqrt(3/5) in units of 1e-9, weights 5,8,5 in units of 1/(18n).
    const u m=1000000000, p=774596669;
    assert(5*p*p<3*m*m && 5*(p+1)*(p+1)>3*m*m);
    for(u i=0;i<n;++i) {
        u x=(2*i+1)*m;
        nodes.push_back({lo(x-p-1,2*m*n),hi(x-p,2*m*n),5});
        nodes.push_back({lo(x,2*m*n),hi(x,2*m*n),8});
        nodes.push_back({lo(x+p,2*m*n),hi(x+p+1,2*m*n),5});
    }
    return nodes;
}
u twoU() {
    // Three-point quadrature. Error per axis D6/(7*20^2*6!*n^6).
    const u n=64, w=18*n, P=F/4;
    const u ql=lo(17563,100000),qh=hi(17563,100000);
    const auto nodes=gauss3(n);
    z S=0;
    for(auto p:nodes) {
        const u ul=mulL(ql,F-p.h), uh=mulU(qh,F-p.l);
        const u th=P-ul;
        const u base=mulU(mulU(qh,mulU(uh,uh)), F-lo(lo(19,1000),th));
        for(auto q:nodes) {
            const u m=mulL(ul,q.l);
            const u c=mulL(ul,F-q.h), C=mulU(uh,F-q.l);
            for(int j=0;j<2;++j) {
                u bl=j? P+m/3 : P-C;
                u al=j? bl : P+3*c;
                u dl=j? c : m;
                u num=j? up(mulU(base,F-q.l),3) : mulU(base,q.h);
                for(auto r:nodes) {
                    const u d=mulL(bl,mulL(al+mulL(dl,r.l),bl+mulL(dl,F-r.h)));
                    S+=z(p.w*q.w*r.w)*hi(num,d);
                }
            }
        }
    }
    // Sum_i |D^6 f_i| <= 6*6!*C(10,4)*5^6 by the product rule.
    return up(S,w*w*w)+up(z(F)*3*6*210*15625,7*400*n*n*n*n*n*n);
}
u fourU() {
    // a,s,b run on a rational mesh of width 1/n. Units 1/(3n).
    // For K, integrate 1/(v*(s0-v)) on [a0, min(1/2,(s0+h)/2)].
    // For J, use the worst endpoints of A,L,S and two Taylor evaluations.
    const u n=2048, m=3*n;
    z sum=0;
    for (u a=m/4; a<m/2; a+=3)
    for (u s=2*a; 4*7437*(m+s)<100000*m; s+=3) {
        const u S=m+s;
        // l2=2*l in mesh units
        const u l2=std::min(m,s+3);
        const u c=l2-2*a;
        const u k=up(z(m)*(neglogU<16>(c,l2)+neglogU<16>(c,2*(s-a))),s);
        z partial=0;
        for(u b=(m-a-3)/3;b<=a+3 && (m-a>2*b);b+=3) {
            const u L=m-a-2*b, A=m-(a+3)-(b+3);
            const u y0=7437*S;
            if(100000*L<=y0) break;
            assert(A>L);
            const u delta=100000*L-y0;
            const u first=neglogU<12>(delta,100000*A-y0);
            const u second=neglogL<12>(delta,100000*L);
            const u e=lo(19*m,1000*A);
            const u pos=mulU(hi(m,S)-e,first);
            const u neg=mulL(e,second);
            assert(pos>=neg);
            partial+=up(z(m)*(pos-neg),b);
        }
        sum+=up(partial*k*m,a*F);
    }
    return up(sum,n*n*n);
}
u tailU() {
    // x<=1/4 and S>=2 imply 1/S-E/x<=.848/S.
    // max 9/[a(1-a)^2] <82 on [1/4,.554].
    const u n=512;
    const u len=5*n/2;
    std::vector<u> v(len);
    v[0]=F;
    z total=0;
    u factorial=1;
    for(u k=1;k<=8;++k) {
        std::vector<u> w(len,0);
        for(u l=0;l<len;++l) if(v[l])
            for(u i=n/4;l+i<len;++i) w[l+i]+=up(v[l],i);
        v.swap(w);
        factorial*=k;
        if(k>=4&&k%2==0) {
            z cur=0;
            for(u l=0;l<len;++l) {
                const u S=n+l;
                if(4*7437*S>=100000*n) break;
                const u b=hi(75000*n-3*7437*S,100000*n);
                cur+=up(z(mulU(v[l],mulU(b,mulU(b,b))))*82*848*n,108000*S);
            }
            total+=up(cur,factorial);
        }
    }
    return u(total);
}
int main() {
    const u a=baseL(), b=twoU(), c=fourU(), d=tailU();
    // Output integer lower or upper numerators in units of 1/2^34.
    std::printf("scale %llu\nlower L0 %llu\nupper L2 %llu\nupper L4 %llu\nupper L6+ %llu\nlower net %llu\n",
        (unsigned long long)F,(unsigned long long)a,(unsigned long long)b,
        (unsigned long long)c,(unsigned long long)d,(unsigned long long)(a-b-c-d));
    assert((a-b-c-d)*100000>13373*F);
}
