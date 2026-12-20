#pragma once
#include "p2_gram.hpp"
namespace p2 {
// The error estimate used here is a separate analytic lemma.
// Every logarithm except the primorial cutoffs is on the integer grid 1/(2B).
struct Bulk {
    vector<double> expminus,K;
    Table bare;
    explicit Bulk(int k):bare(k,0){
        int limit=4*k+4*B;
        expminus.resize(limit+1);
        expminus[0]=1.;
        double step=exphi(-.5/B);
        for(int i=1;i<=limit;i++) expminus[i]=expminus[i-1]*step;
        K.resize(k+1);
        vector<double> primorial,prod;
        double a=0.,f=1.;
        for(int p=2;p<5000;p++){
            bool prime=true;
            for(int j=2;j*j<=p;j++)if(p%j==0){prime=false;break;}
            if(!prime)continue;
            mpfr_t x;mpfr_init2(x,128);
            mpfr_set_ui(x,p,MPFR_RNDD);mpfr_log(x,x,MPFR_RNDD);
            a=addlo(a,mpfr_get_d(x,MPFR_RNDD));mpfr_clear(x);
            primorial.push_back(a);
            f=f*3.*p/(p-1);prod.push_back(f);
            if(a>2*Y(k))break;
        }
        need(primorial.back()>2.*Y(k),"primorial range");
        size_t i=0;
        for(int r=0;r<=k;r++){
            while(primorial[i]<=2.*Y(r))++i;
            K[r]=i?prod[i-1]:1.;
        }
        check_upward();
    }
    // Arguments are log p and log H endpoints, all indexed by 1/B.
    // Entries with plainly excessive errors are not considered.
    double error(int u,int Lhmin,int Lhmax,int r)const{
        const int a=Lhmin-u,D=2*r;
        int i=2*D-4*a,j=4*(D-a)+Lhmax-2*u,k=4*(D-a)+2*D+u-2*Lhmin;
        if(i>0 || j>0 || k>0)return std::numeric_limits<double>::infinity();
        need(-min({i,j,k})<int(expminus.size()),"bulk exp range");
        double z=8.*expminus[-i]*K[r]+100000.*(expminus[-j]+expminus[-k]);
        return 2.*std::sqrt(3./Y(u))*std::sqrt(z);
    }
    double best(int u,int umax,int Lhmin,int Lhmax,double mass,
                const Qgrid& q,Gram& gram,double old,int *chosen=nullptr)const{
        if(u<100*B || umax-u>int(.69*B) || 5*u<3*Lhmax || 100*umax>96*Lhmax)return old;
        need(umax-u<=B*69/100 && Lhmin>u,"bulk bin endpoints");
        int a=Lhmin-u;
        int selected=0;
        double best=std::numeric_limits<double>::infinity();
        // A heuristic search only selects the candidate. The selected bound is
        // always recomputed by the validated Gram inequality.
        int stop=min({u-1,bare.K,(a+Lhmax/5)/2});
        for(int r=(a+B/2)/2;r<=stop;r+=max(1,B/8)){
            double e=error(u,Lhmin,Lhmax,r);
            if(e>1.)break;
            double score=(mass+e)/(2.*Y(r)+2.6);
            if(score<best){best=score;selected=r;}
        }
        if(!selected)return old;
        int from=max(1,selected-B/8),to=min(stop,selected+B/8);
        for(int r=from;r<=to;r++){
            double e=error(u,Lhmin,Lhmax,r);
            double score=(mass+e)/(2.*Y(r)+2.6);
            if(score<best){best=score;selected=r;}
        }
        double err=error(u,Lhmin,Lhmax,selected);
        if(err+mass>old)return old; // optional candidate filtering
        need(selected<u && 2*selected<Lhmin && selected<=bare.K,"p > R for the unweighted sieve");
        auto fit=gram.compute(bare,selected,Y(Lhmax-u),q);
        double candidate=fit.total()*(mass+err);
        if(chosen)*chosen=selected;
        return min(old,candidate);
    }
};
} // p2
