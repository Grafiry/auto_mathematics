#pragma once
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <limits>
#include <mpfr.h>
#pragma STDC FENV_ACCESS ON
#ifdef __FAST_MATH__
#error "Fast math invalidates the interval calculation."
#endif
using std::max;
using std::min;
using std::vector;
inline void check(bool pass,const char*msg){
 if(!pass){fprintf(stderr,"verification failed: %s\n",msg);std::abort();}
}
inline void start(){
 static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
 check(std::fesetround(FE_UPWARD)==0,"FE_UPWARD");
 volatile double x=1,y=3;
 volatile double tiny=std::numeric_limits<double>::denorm_min(),half=.5;
 check(tiny>0 && tiny*half==tiny && x+tiny>x,"IEEE gradual underflow");
 check(x/y==0x1.5555555555556p-2 && -((-x)/y)==0x1.5555555555555p-2,"division");
 check(std::sqrt(y)==0x1.bb67ae8584cabp0,"square root");
 check(x+0x1p-54>1 && -((-x)-0x1p-54)==1.,"addition");
}
inline void finish(){check(std::fegetround()==FE_UPWARD,"upward mode");}
inline double lowadd(double a,double b){return -((-a)-b);}
inline double lowsub(double a,double b){return -((-a)+b);}
inline double lowmul(double a,double b){return -((-a)*b);}
inline double lowdiv(double a,double b){return -((-a)/b);}
inline double lowsqrt(double a){return max(0.,std::nextafter(std::sqrt(a),0.));}
inline double loghi(double x){
 mpfr_t y;mpfr_init2(y,96);mpfr_set_d(y,x,MPFR_RNDU);
 mpfr_log(y,y,MPFR_RNDU);double r=mpfr_get_d(y,MPFR_RNDU);mpfr_clear(y);return r;
}
inline double eulerexp(bool upper){
 mpfr_t y;mpfr_init2(y,128);auto dir=upper?MPFR_RNDU:MPFR_RNDD;
 mpfr_const_euler(y,dir);mpfr_exp(y,y,dir);double r=mpfr_get_d(y,dir);mpfr_clear(y);return r;
}
struct Dickman {
 static constexpr int B=1<<15, M=18*B;
 vector<double> rlo,rhi,jlo,jhi;
 Dickman():rlo(M+1,1.),rhi(M+1,1.),jlo(M+1),jhi(M+1){
  constexpr double h=1./B;
  const double upper=eulerexp(true);
  for(int i=1;i<=M;i++){
   // rho'(x) = -rho(x-1)/x for x>1. The second derivatives of both
   // rho(x-1)/x and rho(x) have magnitude <=6 off mesh boundaries.
   // Trapezoid error <= 6 h^3/12 = h^3/2.
   constexpr double e=.5*h*h*h;
   if(i>B){
    double a=lowdiv(rlo[i-1-B],i-1),b=lowdiv(rlo[i-B],i);
    double c=rhi[i-1-B]/(i-1),d=rhi[i-B]/i;
    rhi[i]=min(rhi[i-1],rhi[i-1]-.5*lowadd(a,b)+e);
    rlo[i]=max(0.,lowsub(lowsub(rlo[i-1],.5*(c+d)),e));
    check(rlo[i]<=rhi[i],"rho positive interval");
   }
   jlo[i]=max(jlo[i-1],lowsub(lowadd(jlo[i-1],.5*h*lowadd(rlo[i-1],rlo[i])),e));
   jhi[i]=min(upper,jhi[i-1]+.5*h*(rhi[i-1]+rhi[i])+e);
   check(jlo[i]<=jhi[i],"j positive interval");
  }
  printf("Dickman j(18) in [%.12f,%.12f]\n",jlo[M],jhi[M]);
 }
 double J(double x, bool up) const{
   if(x<=0)return 0.;
   if(x<=1)return x;
   if(x>=18)return up?jhi[M]:jlo[M]; // jhi[M] set to exp(gamma) on saturation
   int i=int(B*x);double t=B*x-i;
   // j'' in [-1,0]. Concavity gives the chord as lower bound.
   return up ? (1-t)*jhi[i]+t*jhi[i+1]+.125/B/B :
       lowadd(lowmul(1-t,jlo[i]),lowmul(t,jlo[i+1]));
 }
 double F(double t,double r,bool up) const{
   if(r<=0.)return 0.;
   if(r<=t)return r;
   check(r<=18*t,"Dickman lookup");
   return up?t*J(r/t,true):lowmul(t,J(lowdiv(r,t),false));
 }
};
