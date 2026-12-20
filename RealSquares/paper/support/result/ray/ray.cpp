#include "common.hpp"
#include <array>
#include <cstdlib>
#include <ctime>
struct Grid {
 vector<double> u,mass;
 Grid(double l,double h, int k) {
   for(double v=l; v<h;){
     u.push_back(v);
     double nv=(v+v/k);
     // We can overshoot the high endpoint; cut back to h.
     nv=min(h,nv);
     check(nv>v,"progress");
     // The alternating series bounds log(nv/v).
     double t=(nv-v)/v, b=lowdiv(lowsub(nv,v),v);
     mass.push_back(t-lowmul(b,b)*.5+t*t*t/3.);
     v=nv;
   }
   u.push_back(h);
 }
};
struct Run {
 const double EPS=4.01e-7,alpha=0.03;
 const double kappa=1.0000121,loss=0.9999989;
 Dickman g;
 Grid q;
 int cluster;
 struct Cell{double T,D,J,u;};
 vector<Cell> c;
 vector<double> C,x,y;
 double maxeta=0.,maxq=0.;
 Run(int qk,int grp):q(.03-EPS,.52,qk),cluster(grp) {
    int m=int(q.mass.size())/grp+2;
    c.resize(m);C.resize(size_t(m)*m);x.resize(m);y.resize(m);
 }
 double d(double t)const{
    return min(lowsub(lowdiv(718.,1000.),.5*t),
              lowsub(lowdiv(15504.,10000.),(16./10.)*t));
 }
 double cost(double l,double h, bool bulk){
    // Each v in [l,h] is a continuous Mertens quantile, scaled by L.
    double t0=lowsub(l,EPS),t1=h+EPS;
    double Alo2=lowsub(1,t1),Ahi2=1-t0;
    double rlo=0,rhi=0,tu=lowsub(l,EPS),tv=h;
    if(!bulk){
      rlo=lowdiv(Alo2,2*kappa);
      rhi=Ahi2/(2*1.000012);
    }else{
      // The shared starting exponent t0 is within .68/L of log p/L.
      t0=lowsub(t0,.68/600.);
      Ahi2=1-t0;
      // Construct the common vector using the smallest available radius
      // for the whole panel, since the bilinear bound uses only an upper cap.
      rlo=lowdiv(d(t1),2*kappa);
      rhi=rlo;
      tu=.55;tv=.56;
    }
    check(rlo>0&&rhi>=rlo&&tu>0&&tv>=tu,"input ranges");
    double G=g.F(tu,rlo,false);
    const double Ahi=std::sqrt(Ahi2),Alo=lowsqrt(Alo2);
    double base=Ahi2/G, inv=1./G;
    double single=0.;
    int m=0;
    double end=min(tv,rhi+EPS);
    for(size_t k=0;k<q.mass.size()&&q.u[k]<end;++k){
       if(k%cluster==0)c[m++]={0,0,0,0};
       auto& a=c[m-1];
       double u=q.u[k],v=min(end,q.u[k+1]);
       double J=(1.+2.e-8)*g.F(tv,rhi-u+EPS,true);
       check(J>0. && std::isfinite(J),"positive J");
       double M=min(q.mass[k],(v-u)/u);
       check(M>0. && std::isfinite(M),"positive log mass");
       double t=M*J*1.00000004;
       double delta=max(0.,Ahi*inv-lowdiv(max(0.,lowsub(Alo,std::sqrt(v+EPS))),J));
       single+=t*delta*delta;
       a.T+=t; a.D+=t*delta; a.u=v+EPS; a.J=max(a.J,J);
    }
    if(!m||!single)return base/loss;
    for(int i=0;i<m;i++){
       auto a=c[i];check(a.T>0 && a.u>0 && a.J>0,"positive cluster");
       for(int j=0;j<=i;j++){
          auto b=c[j];
          double H=lowmul(.99999996,g.F(tu,lowsub(lowsub(rlo,a.u),b.u),false));
          C[i*m+j]=C[j*m+i]=max(0.,inv-lowdiv(H,a.J*b.J));
       }
    }
    double eta=0.;
    for(int i=0;i<m;i++){
       double sum=0.;
       for(int j=0;j<m;j++)sum+=C[i*m+j]*c[j].T*c[j].u;
       eta=max(eta,sum/c[i].u);x[i]=c[i].D;
    }
    maxeta=max(eta,maxeta);
    if(eta>=1.)fprintf(stderr,"eta=%.9g panel %.12f..%.12f\n",eta,l,h);
    check(eta<1.,"matrix norm");
    double extra=single,last=0.;
    for(int k=0;k<3;k++){
       last=0.;
       for(int i=0;i<m;i++){
          double z=0.;
          for(int j=0;j<m;j++)z+=C[i*m+j]*x[j];
          y[i]=c[i].T*z;
          extra+=z*x[i];last+=z*y[i];
       }
       extra+=last;x.swap(y);
    }
    extra+=last*eta/lowsub(1.,eta);
    return (base+extra)/loss;
 }
 double run(double lo,double hi, bool bulk,int n){
    Grid t(lowsub(lo,EPS),hi+EPS,n);
    double v=0.;
    for(size_t k=0;k<t.mass.size();k++){
      double q=cost(t.u[k],t.u[k+1],bulk);
      v+=t.mass[k]*q;
      maxq=max(maxq,q);
    }
    if(bulk)v*=1.000701;
    // Integer nominal labels avoid %.2f changing 0.90 to 0.91 under FE_UPWARD.
    printf("range 0.%02d .. 0.%02d: %zu cells, cap %a (%.12f), maxeta %a (%.8f)\n",
           int(100*lo+.5),int(100*hi+.5),t.mass.size(),v,v,maxeta,maxeta);
    fflush(stdout);
    return v;
 }
};
int main(int argc,char**argv){
 start();
 int n=argc>1?atoi(argv[1]):8192;
 int k=argc>2?atoi(argv[2]):4096;
 int m=argc>3?atoi(argv[3]):32;
 check(n>=8192 && k>=4096 && m>=1,"certificate grid");
 Run r(k,m);
 double total=0.;
 double cost0=r.run(.03,.12,false,n);
 double cost1=r.run(.12,.58,false,n);
 double cost2=r.run(.58,.90,true,n);
 double cost3=r.run(.90,.94,false,n);
 check(cost0<lowdiv(13617417,1000000) && cost1<lowdiv(4127022,1000000) &&
       cost2<lowdiv(753184,1000000) && cost3<lowdiv(87099,1000000),
       "individual marked contributions");
 total=cost0+cost1+cost2+cost3;
 total+=2*loghi((1+r.EPS)/lowsub(.94,r.EPS));
 double base=lowdiv(1.,eulerexp(true)*(.03+r.EPS));
 printf("mass=%a cost=%a diff=%a peak=%a\n",base,total,lowsub(base,total),r.maxq);
 check(base>1871506./100000 && total<lowdiv(1870848,100000) &&
       r.maxeta<lowdiv(535.,1000.) && lowsub(base,total)>6521./1000000.,
       "final difference before repeated primes and small-prime error");
 if (n==16384 && k==8192 && m==32)
   check(lowsub(base,total)>9./1000.,"refined grid difference");
 puts("PASS");
 finish();
}

