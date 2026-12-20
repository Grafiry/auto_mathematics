#include "common.hpp"
inline double expup(double v) {
 mpfr_t a;mpfr_init2(a,96);mpfr_set_d(a,v,MPFR_RNDU);mpfr_exp(a,a,MPFR_RNDU);
 double x=mpfr_get_d(a,MPFR_RNDU);mpfr_clear(a);return x;
}
int main(){
 start();
 constexpr int M=65659970;
 vector<bool> prime(M+1,true);
 for(int i=2;i*i<=M;i++)if(prime[i])
  for(int k=i*i;k<=M;k+=i)prime[k]=false;
 double t=lowdiv(1,eulerexp(true)),lm=1;
 int n=0;
 for(int p=2;p<=M;p++)if(prime[p]){
   // Multiplication rounded down. A separate upper bound for log p.
   if(p>=3){
    double lp=loghi(p);
    lm=min(lm,lowdiv(t,lp));
    check(lowmul(t,lowdiv(1000012,1000000))>=lp,"Mertens cells");
   }
   t=lowdiv(lowmul(t,p),p-1);n++;
 }
 printf("checked %d primes; min T(p)/log p >= %.12f\n",n,lm);
 double cap=1;
 for(int p=2;p<=200;p++)if(prime[p]){
    double ratio=(3.*p/(p-1))/lowsqrt(lowsqrt(p));
    cap*=max(1.,ratio);
 }
 check(3.*200/199 < lowsqrt(lowsqrt(200)),"monotone tail");
 check(cap<lowdiv(1.,expup(-9.)),"primorial majorant");
 printf("K(D) <= %.7f exp(D/4) < exp(9+D/4)\n",cap);
 Dickman g;
 // Leave .34 reserve for the radius in the local bound.
 double t3=2./eulerexp(false), worst=1.;
 for(int i=0;i<5*1024;i++){
  double v=i/1024.;
  double x=lowadd(v,lowdiv(34.,100.));
  auto rho=[](double y) {return lowdiv(1,1+(546./1000.)*expup((-3.)*y));};
  double w=rho(x);
  if(x>=loghi(2.))w=lowadd(w,rho(lowsub(x,loghi(2.))));
  double F=g.F(t3,v+1./1024,true);
  worst=min(worst,lowdiv(w,F));
 }
 check(worst>999999./1000000.,"two choices at 2");
 check(9*546./1000.*expup(-15)<lowdiv(2.,1000000.),"two choices tail");
 printf("minimum ratio, clipped at one = %.12f\n",worst);
 const double ev=expup(-18),a=18;
 double m=1./(20*a*a*a)+3./(16*a*a*a*a)+ev/lowsub(2.,4*ev);
 check(a*m/lowsub(1.,m)<lowdiv(2.,10000.),"Mertens cell size");
 check(18./lowsub(18.,.000201)<lowdiv(100001204,100000000),"log shift");
 check(600.*(2.*ev/lowsub(1.,ev)+2.01*expup(-200))<lowdiv(2.,100000.),"repetitions");
 check(2.1*expup(-25.)+expup(-100.)<lowdiv(1.,100000000.),"local small-prime loss");
 check((12.*600.*100/58)*(8*expup(-28.19)+200000*expup(-38.39))<
       lowdiv(16.,100000000.),"bilinear multiplier");
 puts("PASS");
 finish();
}
