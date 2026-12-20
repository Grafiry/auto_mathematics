#include "../certificate/p2_gram.hpp"

using namespace p2;
double check(const PrimeGrid& grid,int l,int ell,int z,bool show){
    int K=ell/2+B;
    Table hi(K,546),mid(10*B,640),sm(3*B,1550);
    Gram gram;
    Qgrid q(z,2,24);
    double cost=0,extra=0,squares=0;
    int log2grid=693*B/1000;
    for(const auto&t:grid.blocks){
        if(t.lo>=ell)break;
        int r=(l+log2grid-t.hi)/2;
        need(r>=0 && 2*r<ell,"small range radius");
        const Table& f=r<3*B?sm:(r<10*B?mid:hi);
        bool marked=t.lo>=z;
        double A2=Y(ell-(marked?t.lo:0));
        Projection x=marked?gram.compute(f,r,A2,q):Projection{A2/f.lo(r),0.};
        cost+=t.mass*x.basic;
        extra+=t.mass*x.extra;
        if(marked && 100*t.lo<45*ell){
            int r2=(l+log2grid-2*t.hi)/2;
            need(r2>=0,"square radius");
            const Table& fs=r2<3*B?sm:(r2<10*B?mid:hi);
            squares+=t.mass*Y(t.hi)*t.gmax/fs.lo(r2);
        }
        q.add(t);hi.add(t);mid.add(t);sm.add(t);
    }
    const double L=Y(ell);
    need(z>=2*B,"2,3,5 are small");
    double tail=L*(2./sublo(explo(divlo(45.*L,100.)),1.)+
        2.*exphi(2.*L/3.-Y(l-1)));
    double gain=sublo(L,cost+extra+squares+tail);
    if(show)std::printf("%d %d %d %a %a %a %a %a %a   # [%.4f,%.4f] logz %.3f direct %.5f corr %.5f sq %.5f tail %.5f margin %.6f\n",l,ell,z,cost,extra,squares,tail,gram.largest_eta,gain,
        Y(l),L,Y(z),L-cost,extra,squares,tail,gain);
    return gain;
}
int main(){
    start_upward();
    static_assert(B==128);
    PrimeGrid grid(36*B);
    constexpr int step=B/8;
    double best=1e10;
    for(int l=14*B;l<35*B;l+=step){
        double x=check(grid,l,l+step,2*B,true);
        need(std::isfinite(x) && x>0,"positive lower-range margin");
        best=min(best,x);
    }
    check_upward();
    std::printf("# Minimum lower bound %a, PASS\n",best);
}
