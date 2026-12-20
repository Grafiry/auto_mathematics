#include "p2_numeric.hpp"
#include <numeric>
using namespace p2;
// Rational bound for y^3 |W-hat(y)| on 1/2 <= y <= 1.
// The numerator z is 2y-1, in [a/1000,(a+1)/1000].
void fourier_envelope(){
    using I=__int128_t;
    constexpr I s=1000,z=12000*s*s*s*s;
    for(I a=0;a<s;a++){
        I b=a+1;
        I val=z-19720*a*a*s*s+9750*b*b*b*b;
        // (1+b/s)^2/(8*(2+a/s)) * (1-9.86*(a/s)^2/6+97.5*(b/s)^4/120) < 2/25.
        need(25*(s+b)*(s+b)*val < 16*s*(2*s+a)*z,"Fourier envelope");
    }
    std::puts("Fourier envelope < 2/25 in the middle range");
}
int main(){
    start_upward();
    fourier_envelope();
    constexpr int M=3000;
    vector<int> phi(M+1);std::iota(phi.begin(),phi.end(),0);
    vector<bool> sf(M+1,true);
    vector<double> product(M+1,1.);
    for(int p=2;p<=M;p++)if(phi[p]==p){
        double t=1.-divlo(1.,double(p)*p*p);
        for(int d=p;d<=M;d+=p){
            phi[d]-=phi[d]/p;
            product[d]*=t;
        }
        for(int d=p*p;d<=M;d+=p*p)sf[d]=false;
    }
    double zeta=0.;
    for(int j=1;j<=100;j++)zeta+=1./(j*j*j);
    zeta+=1./20000;
    need(zeta<divlo(1203.,1000.),"zeta(3)");
    double small=0.,medium=0.;
    for(int e=1;e<=M;e++)if(sf[e]){
        double sum=0.;
        for(int f=1;f<=M;f++){
            if(sf[f]){
                int g=std::gcd(e,f);
                sum+=double(f)*f*phi[g]*product[e/g]/(double(g)*g*g);
            }
            if(e<=f){
                double c=(128./100.)*(1203./1000.)*e*sum/phi[e]/(double(f)*f*f);
                if(f<20)small=max(small,c);else medium=max(medium,c);
            }
        }
    }
    need(small<divlo(155.,100.) && medium<divlo(64.,100.),"finite Ramanujan row bounds");
    need(explo(3.)>20. && exphi(8.)<3000.,"row transitions");
    double cf=128./100.,a=1203./3000.,b=12.*(1646./1000.);
    need(cf*(a+b*exphi(-divlo(16.,3.)))<divlo(64.,100.),"R >= exp(8)");
    need(cf*(a+b*exphi(-divlo(20.,3.)))<divlo(546.,1000.),"R >= exp(10)");
    need(exphi(divlo(693.,1000.)+0x1p-44)<2.,"radius factor");
    check_upward();
    std::printf("row constants upper bounds, m=1..19 %a, m=20..3000 %a\n",small,medium);
    std::puts("PASS");
}
