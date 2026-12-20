// Standalone upper bounds on integral losses in Halberstam--Richert II (6.12)-(6.18).
// Compile with strict IEEE-754 arithmetic. Subscripts l and h denote lower and upper bounds.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>

#pragma STDC FENV_ACCESS ON
#ifdef __FAST_MATH__
#error Fast math invalidates the proof
#endif
using std::max; using std::min; using std::vector;
void require(bool b){ if(!b) std::abort(); }
double addlo(double a,double b){return -((-a)-b);}
double sublo(double a,double b){return -((-a)+b);}
double mullo(double a,double b){return -((-a)*b);}
double divlo(double a,double b){return -((-a)/b);}
// For 1 <= z <= 4, y=(z-1)/(z+1)<=3/5.
// The omitted tail in log(z)/2 after n terms is <= 2*y^(2n+1)/(2n+1).
template<int n> struct LogBounds {
  double l[n+1],h[n+1];
  LogBounds(){
    for(int i=0;i<=n;i++){
      l[i]=divlo(1,2*i+1); h[i]=1./(2*i+1);
      require(l[i]*(2*i+1)<=1. && mullo(h[i],2*i+1)>=1.);
    }
  }
  double upper(double z)const{
    require(1<=z && z<=4);
    double y=(z-1)/addlo(z,1), q=y*y, v=2*h[n];
    for(int i=n-1;i>=0;i--) v=h[i]+q*v;
    return 2*y*v;
  }
  double lower(double z)const{
    require(1<=z && z<=4);
    double y=divlo(sublo(z,1),z+1), q=mullo(y,y), v=0;
    for(int i=n-1;i>=0;i--) v=addlo(l[i],mullo(q,v));
    return mullo(2*y,v);
  }
};
// (1-E/t) nonnegative on [V,1/4], V=0.07437, E=0.019
double VL,VH,EL,EH;
struct Gauss{double l,h;};
vector<Gauss> nodes(int n){
  double y=std::sqrt(3.),rmin=std::nextafter(y,0.);
  require(mullo(y,y)>=3. && rmin*rmin<=3.);
  vector<Gauss> v;
  for(int i=0;i<n;i++){
    v.push_back({divlo(sublo(6*i+3,y),6*n),(6*i+3-rmin)/(6*n)});
    v.push_back({divlo(addlo(6*i+3,rmin),6*n),(6*i+3+y)/(6*n)});
  }
  return v;
}
double h2(int n){
  auto g=nodes(n);double sum=0.;
  double Q=.25-VL, q=sublo(.25,VH);
  for(auto p:g){
    double t=VH+Q*p.h, u=Q*(1-p.l), v=mullo(q,sublo(1,p.h));
    for(auto b:g)for(int j=0;j<2;j++){
      double f=j ? addlo(.25,divlo(mullo(v,b.l),3)) : sublo(.25,u*(1-b.l));
      double l=j ? f : addlo(.25,mullo(3,mullo(v,sublo(1,b.h))));
      double delta=j ? mullo(v,sublo(1,b.h)) : mullo(v,b.l);
      double cn=Q*u*u*(j?(1-b.l)/3:b.h)*(1-divlo(EL,t))/f;
      for(auto x:g){
        double a=addlo(l,mullo(delta,x.l));
        double den=addlo(f,mullo(delta,sublo(1,x.h)));
        sum+=cn/mullo(a,den);
      }
    }
  }
  // Sup fourth derivatives <= 6 * 4! * binomial(8,4) * 5^4 per coordinate, both pieces combined.
  return sum/(8.*n*n*n)+(3.*6*24*70*625)/(4320.*n*n*n*n);
}
// Integral in x, bounds A low, L high, S low.
double J(double A,double L,double S,const LogBounds<12>& log){
   if(L<=mullo(VL,S))return 0.;
   require(A>L);
   double x1=divlo(EL,A);
   double first=(1/S-x1)*log.upper(max(1.,(A-mullo(VL,S))/sublo(A,L)));
   double last=mullo(x1,log.lower(max(1.,divlo(L,VH*S))));
   return max(0.,first-last);
}
double h4(int n){
  // Fixed dyadic mesh. Each rectangle floored independently.
  const double h=.25/n;double total=0.;
  const LogBounds<12> log;
  for(int i=0;i<n;i++){
    const double a=.25+i*h;
    for(int k=0;;k++){
      const double s=2*a+k*h, S=1+s;
      if(mullo(S,VL)>=.25)break;
      const double l=min(.5,(s+h)/2);
      const double K=log.upper(l*(s+h-a)/mullo(sublo(s,l),a))/s;
      if(K<=0)continue;
      // b >= (1-a)/3; for nonempty rectangles, b may start at (1-a-h)/3.
      const double b0=divlo(sublo(1,a+h),3);
      double inner=0.;
      for(int j=0;;j++){
        double b=addlo(b0,j*h);
        const double L=1-a-2*b;
        if(L<=mullo(VL,S) || b>a+h)break;
        const double bhi=b0+(j+1)*h;
        const double A=sublo(sublo(1,a+h),bhi);
        inner+=J(A,L,S,log)/b;
      }
      total+=inner*K/a;
    }
  }
  return total*h*h*h;
}
double tails(int n){
  // v_i >= 1/4, s=sum v_i <= 1/(4V)-1 < 2.37; convolution of positive masses.
  const int m=10*n;double h=.25/n;
  vector<double> v(m),w(m);v[0]=1;
  int fact=1;double total=0;
  for(int k=1;k<=8;k++){
    std::fill(w.begin(),w.end(),0.);
    for(int j=0;j<m;j++) if(v[j]>0)
      for(int i=n;i+j<m;i++)w[j+i]+=v[j]/i;
    v.swap(w);fact*=k;
    if(k>=4 && k%2==0){
      double t=0;
      for(int j=0;j<m;j++){
        double S=1+j*h,Q=max(0.,.75-mullo(3,mullo(VL,S)));
        t+=v[j]*Q*Q*Q*10/(12*S);
      }
      printf("h%d diagnostic %.12g\n",k+2,t/fact);
      total+=t/fact;
    }
  }
  return total;
}
int main(){
  static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
  require(std::fesetround(FE_UPWARD)==0);
  volatile double x=1,y=3,z=std::numeric_limits<double>::denorm_min();
  require(x/y==0x1.5555555555556p-2 && divlo(x,y)==0x1.5555555555555p-2);
  require(z*.5==z && x+z>x && addlo(x,z)==x);
  VL=divlo(7437,100000); VH=7437./100000;
  EL=divlo(19,1000); EH=19./1000;
  require(mullo(VH,100000)>=7437 && VL*100000<=7437 && mullo(EH,1000)>=19 && EL*1000<=19);
  const LogBounds<32> log;
  // Exact integral of (1-E/t)/(1-t) on V..1/4.
  double mainterm=sublo(mullo(sublo(1,EH),log.lower(divlo(sublo(1,VH),.75))),
                      EH*log.upper(.25/VL));
  double H2=h2(128), H4=h4(512), H6=tails(256);
  double answer=sublo(mainterm,H2+H4+H6);
  printf("diagnostic values (rounded): base %.12g, h2 %.12g, h4 %.12g, h6+ %.12g\n",mainterm,H2,H4,H6);
  require(mainterm>1833679966./10000000000.);
  require(H2<divlo(476213849.,10000000000.));
  require(H4<divlo(19447114.,10000000000.));
  require(H6<divlo(717570.,10000000000.));
  require(answer>13373./100000.);
  puts("PASS: alpha(0.07437) - 0.019 beta(0.07437) > 0.13373");
  require(std::fegetround()==FE_UPWARD);
}
