#pragma once
#include "p2_numeric.hpp"

namespace p2 {
struct Projection {
    double basic=0,extra=0;
    double total()const{return basic+extra;}
};
// Work arrays persist between calls. All matrix entries, the spectral bound,
// and the Neumann series are computed by positive upper-bound expressions.
struct Gram {
    vector<double> T,d,J,H,C,v;
    double largest_eta=0.;
    void ensure(int m){
        if(int(T.size())>=m)return;
        T.resize(m);d.resize(m);J.resize(m);H.resize(m);v.resize(m);
        C.resize(size_t(m)*m);
    }
    Projection compute(const Table& f,int r,double A2,const Qgrid& grid){
        need(r>=0 && r<=f.K && A2>=0.,"projection input");
        double G=f.lo(r),Ghi=f.hi(r),g=1./G;
        need(G>0 && G<=Ghi,"positive G enclosure");
        Projection result{A2*g,0.};
        if(grid.groups.empty()||grid.groups.front().lo>r||!A2)return result;
        double A=std::sqrt(A2);
        double Alo=std::nextafter(A,0.);
        double base=0.;
        int m=0,previous=-1;
        ensure(2+r/grid.coarse);
        for(const Qgroup& q:grid.groups){
            if(q.lo>r)break;
            int i=q.lo/grid.coarse;
            if(i!=previous){
                previous=i;
                T[m]=d[m]=J[m]=H[m]=0.;
                ++m;
            }
            const double F=f.hi(r-q.lo),h=f.lo(r-2*q.hi);
            const double j=min(Ghi,F+(F-h)*q.inv);
            const double delta=nonneg(A*g-divlo(nonneg(sublo(Alo,std::sqrt(Y(q.hi)))),j));
            const double t=q.mass*j/sublo(1.,q.inv*h/j);
            need(j>0. && h<=j && t>0.,"Gram diagonal");
            H[m-1]=max(H[m-1],double(q.hi));
            J[m-1]=max(J[m-1],j);
            T[m-1]+=t;
            d[m-1]+=t*delta;
            base+=t*delta*delta;
        }
        if(base==0.)return result; // all constraints hold for the unconstrained vector
        for(int i=0;i<m;i++){
            for(int j=0;j<=i;j++){
                double k=nonneg(g-divlo(f.lo(r-int(H[i]+H[j])),J[i]*J[j]));
                C[i*m+j]=C[j*m+i]=k;
            }
        }
        double eta=0.;
        for(int i=0;i<m;i++){
            double w=0.;
            for(int j=0;j<m;j++)w+=C[i*m+j]*T[j]*H[j];
            eta=max(eta,w/H[i]);
        }
        need(eta<1.,"Schur test for Gram correction");
        largest_eta=max(largest_eta,eta);
        double total=base,last=0.;
        for(int k=0;k<3;k++){
            last=0.;
            for(int i=0;i<m;i++){
                double z=0.;
                for(int j=0;j<m;j++)z+=C[i*m+j]*d[j];
                v[i]=T[i]*z;
                total+=z*d[i];
                last+=z*v[i];
            }
            total+=last;
            std::swap(v,d);
        }
        result.extra=total+last*eta/sublo(1.,eta);
        need(std::isfinite(result.extra),"finite projection bound");
        return result;
    }
};

// Unweighted Selberg norm for a common family of coefficients in an entire
// log-p interval. For the intended use, every p in the interval exceeds R.
// A2 is a single upper bound on ell-log p, e.g. ell-y_min. Marked smaller
// primes start at the same bin as in the finite calculation.
struct Unweighted {
    Table F;
    Qgrid q;
    Gram gram;
    Unweighted(const PrimeGrid& primes,int max_log_R_index,int first,int fine,int coarse)
       : F(max_log_R_index,0),q(first,fine,coarse) {
        F.fill(primes);
        q.fill(primes,max_log_R_index);
    }
    Projection bound(int log_R_index,double A2){return gram.compute(F,log_R_index,A2,q);}
};
} // p2
