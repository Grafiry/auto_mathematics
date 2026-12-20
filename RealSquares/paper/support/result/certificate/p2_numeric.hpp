#pragma once
#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string>
#include <vector>
#include <mpfr.h>

#pragma STDC FENV_ACCESS ON
#if defined(__FAST_MATH__)
#error This certificate does not permit fast-math.
#endif
namespace p2 {
using std::min;
using std::max;
using std::vector;
#ifndef P2_SCALE
#define P2_SCALE 128
#endif
// Logarithms in prime bins are integer multiples of 1/B.
constexpr int B=P2_SCALE;
static_assert(B>=32 && B<=1024 && (B&(B-1))==0);
static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
inline void need(bool ok,const char* what) {
    if(!ok) {std::fprintf(stderr,"verification failure: %s\n",what); std::abort();}
}
inline double addlo(double a,double b){return -((-a)-b);}
inline double sublo(double a,double b){return -(b-a);}
inline double mullo(double a,double b){return -((-a)*b);}
inline double divlo(double a,double b){return -((-a)/b);}
inline void start_upward(){
    need(std::fesetround(FE_UPWARD)==0,"FE_UPWARD");
    volatile double a=1,b=3;
    volatile double tiny=std::numeric_limits<double>::denorm_min(),half=.5;
    need(tiny>0 && tiny*half==tiny && a+tiny>a,"IEEE gradual underflow");
    need(a/b==0x1.5555555555556p-2 && divlo(a,b)==0x1.5555555555555p-2,
         "the build must honor dynamic upward rounding");
    need(addlo(1.,0x1p-54)==1. && 1.+0x1p-54>1.,"addition rounding");
    need(std::sqrt(b)==0x1.bb67ae8584cabp+0,"directed square root");
}
inline void check_upward(){need(std::fegetround()==FE_UPWARD,"rounding mode changed");}
// MPFR is used only for setup and a few scalar exponential boundaries.
inline double mp_exp(double x,mpfr_rnd_t rnd){
    mpfr_t a;mpfr_init2(a,128);
    mpfr_set_d(a,x,rnd);mpfr_exp(a,a,rnd);
    double z=mpfr_get_d(a,rnd);mpfr_clear(a);return z;
}
inline double exphi(double x){return mp_exp(x,MPFR_RNDU);}
inline double explo(double x){return mp_exp(x,MPFR_RNDD);}
inline double Y(int index){return double(index)/B;}
inline double nonneg(double x){return max(0.,x);}

struct Block {
    int lo=0,hi=0;  // inclusive lower and upper bounds on B log p
    double mass=0;  // upper bound on sum 1/p
    double mlo=0,mhi=0; // lower and upper on sum 1/(p-1)
    double gmax=0; // upper on max 1/(p-1)
    int count=0; // 0 means unknown, for the harmonic bins
    void add_prime(int p){
        mass+=1./p;
        mlo=addlo(mlo,divlo(1.,p-1));
        mhi+=1./(p-1);
        gmax=max(gmax,1./(p-1));
        ++count;
    }
};
struct PrimeGrid {
    vector<Block> blocks;
    int top;
    explicit PrimeGrid(int top_index):top(top_index) {
        check_upward();
        constexpr int cut=18*B;
        vector<int> end(cut+1);
        for(int j=1;j<=cut;j++){
            int l=int(explo(Y(j))),h=int(exphi(Y(j)));
            need(l==h,"ambiguous floor of exp");
            end[j]=h;
        }
        int P=end[cut];
        need(P==65659969,"exp(18) integer cutoff");
        vector<bool> prime(P+1,true);
        for(int i=2;i*i<=P;i++)if(prime[i])for(int j=i*i;j<=P;j+=i)prime[j]=false;
        int k=1;
        for(int i=2;i<=P;i++)if(prime[i]){
            while(i>end[k])++k;
            if(i<2000 || blocks.empty() || blocks.back().hi!=k)blocks.push_back({k-1,k});
            blocks.back().add_prime(i);
        }
        // Later groups use s(p)=exp(sum_{q<p}1/q-M). By Axler, Prop. 7,
        // |s(p)-log p| < .00021. This also holds for the inclusive sum.
        // Thus each endpoint overshoots its target by at most exp(-Y(i-1)).
        // The first left endpoint has error <= .000012 on the harmonic scale.
        for(int i=cut;i<=top+1;i++){
            Block b;
            b.lo=i-1; b.hi=i+2;
            double g=exphi(-Y(b.lo)),bound=g+(i==cut?12./1000000.:0.);
            double v=1./i,w=divlo(1.,i);
            // Alternating Taylor terms bracket log(1+1/i).
            double mlo=sublo(w,v*v*.5);
            double mhi=v-mullo(w,w)*.5+v*v*v/3.;
            b.mass=mhi+bound;
            b.mlo=sublo(mlo,bound);
            b.mhi=b.mass/sublo(1.,g);
            b.gmax=g/sublo(1.,g);
            need(b.mlo>0. && b.mhi<.01,"synthetic bin bounds");
            blocks.push_back(b);
        }
        for(size_t i=1;i<blocks.size();i++){
            need(blocks[i-1].lo<=blocks[i].lo && blocks[i-1].hi<=blocks[i].hi,
                 "ordered prime block endpoints");
        }
        check_upward();
    }
};

// F_p(u) for the primes in all bins processed to date, evaluated at u=j/B.
// The lower (upper) recurrence uses ceiling (floor) bounds on log p.
struct Table {
    int K;
    vector<double> a,b;
    explicit Table(int size,int c_milli):K(size),a(size+1),b(size+1){
        need(K>0 && c_milli>=0,"Table inputs");
        double c_hi=c_milli/1000.,c_lo=divlo(c_milli,1000.);
        for(int i=0;i<=K;i++){
            if(!c_milli){a[i]=b[i]=1.;continue;}
            a[i]=divlo(1.,1.+c_hi*exphi(-3.*Y(i)));
            b[i]=1./addlo(1.,mullo(c_lo,explo(-3.*Y(i))));
        }
        audit_monotonicity();
    }
    double lo(int j)const{return j<0?0.:a[j];}
    double hi(int j)const{return j<0?0.:b[j];}
    void audit_monotonicity()const{
        need(std::is_sorted(a.begin(),a.begin()+K+1),"nondecreasing lower table");
        need(std::is_sorted(b.begin(),b.begin()+K+1),"nondecreasing upper table");
    }
    void add(const Block &t){
        if(t.lo>K)return;
        if(t.count==1){
            for(int j=K;j>=t.lo;j--){
                a[j]=addlo(a[j],mullo(t.mlo,lo(j-t.hi)));
                b[j]+=t.mhi*b[j-t.lo];
            }
            audit_monotonicity();
            return;
        }
        need(t.mhi<.5,"elementary-symmetric tail");
        // Symmetric sum of degree l is bounded above by mhi^l/l!
        // and below by the product of (mlo-j*gmax)_+, 0<=j<l, over l!.
        double left=t.mlo,right=t.mhi;
        double u[16],v[16];
        int l=1;
        for(;;){
            need(l<16,"elementary-symmetric truncation");
            u[l]=left;v[l]=right;
            if(l==t.count || (l+1)*t.lo>K)break;
            if(right<0x1p-43){v[l]*=2.;break;}
            left=divlo(mullo(left,nonneg(sublo(t.mlo,l*t.gmax))),l+1);
            right=right*t.mhi/(l+1);l++;
        }
        for(int j=K;j>=t.lo;j--){
            double x=a[j],y=b[j];
            for(int h=1;h<=l && h*t.lo<=j;h++){
                x=addlo(x,mullo(u[h],lo(j-h*t.hi)));
                y+=v[h]*b[j-h*t.lo];
            }
            a[j]=x;b[j]=y;
        }
        audit_monotonicity();
    }
    void fill(const PrimeGrid& primes){
        need(K<=primes.top,"too few primes for full table");
        for(const auto&t:primes.blocks){if(t.lo>K)break;add(t);}
    }
};

struct Qgroup {
    int lo=0,hi=0;
    double mass=0,inv=0;
    void add(const Block &t){
        if(mass==0)lo=t.lo;
        hi=max(hi,t.hi);
        mass+=t.mass;inv=max(inv,t.gmax);
    }
};
struct Qgrid {
    int start,fine,coarse;
    vector<Qgroup> groups;
    Qgrid(int z_index,int fine_step,int coarse_step):start(z_index),fine(fine_step),coarse(coarse_step){
        need(start>0 && fine>0 && coarse>=fine && coarse%fine==0,"q grid");
    }
    void add(const Block& t){
        if(t.lo<start)return;
        if(groups.empty()||groups.back().lo/fine!=t.lo/fine)groups.push_back({});
        groups.back().add(t);
    }
    void fill(const PrimeGrid& primes,int max_index){
        for(const auto&t:primes.blocks){if(t.lo>max_index)break;add(t);}
    }
};
} // p2
