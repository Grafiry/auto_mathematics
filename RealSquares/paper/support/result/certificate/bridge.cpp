#include "p2_bulk.hpp"
namespace p2 {
struct Request {
    int low,high; // endpoints for log N, scaled by B
    int z,fine,coarse,pstep;
    bool use_bulk;
};
struct SieveSlab {
    Request in;
    Qgrid q;
    Gram gram;
    double baseline=0.,extra=0.,squares=0.,revised=0.;
    double pmass=0.,pold=0.;
    int plo=0,phi=0,gid=-1,used=0;
    explicit SieveSlab(Request req):in(req),q(req.z,req.fine,req.coarse) {
        need(in.low>=35*B && in.high>in.low && in.high<=700*B,"slab range");
        need(in.high-in.low<=B/2,"slab width");
    }
    void flush(const Bulk& bulk) {
        if(gid<0)return;
        double x=pold;
        if(in.use_bulk)x=bulk.best(plo,phi,in.low-1,in.high,pmass,q,gram,pold);
        if(x<pold)++used;
        revised+=x;
        pmass=0.;pold=0.;gid=-1;
    }
    void process(const Block& t,const Table& f,const Table& medium,const Table& small,const Bulk& bulk) {
        if(t.lo>=in.high)return;
        // 2 log R <= low + .693 - log p, so R² <= 2H/p for N>=exp(35).
        const int r=(in.low+(693*B)/1000-t.hi)/2;
        need(in.low+(693*B)/1000>=t.hi && r>=0 && r<=f.K,"positive radius");
        const bool marked=t.lo>=in.z;
        const double A2=marked?Y(in.high-t.lo):Y(in.high);
        if(r<10*B)need(t.lo>10*B,"full G in the small radius range");
        const Table &actual=(r<3*B?small:(r<10*B?medium:f));
        Projection x=marked?gram.compute(actual,r,A2,q):Projection{A2/actual.lo(r),0.};
        baseline+=t.mass*x.basic;
        extra+=t.mass*x.extra;
        if(marked && 100*t.lo<22*in.high){
            int w=(in.low+(693*B)/1000-2*t.hi)/2;
            need(w>=10*B,"square sieve radius >= exp(10)");
            squares+=t.mass*t.gmax*Y(t.hi)/f.lo(w);
        }
        int new_id=t.lo/in.pstep;
        if(gid!=new_id){flush(bulk);gid=new_id;plo=t.lo;phi=t.hi;}
        pmass+=t.mass;
        phi=max(phi,t.hi);
        pold+=t.mass*x.total();
        q.add(t);
    }
    double report(const Bulk& bulk){
        flush(bulk);
        double L=Y(in.high),l=Y(in.low);
        // Large repeated primes. Sum of reciprocal squares beyond exp(.22L),
        // plus two copies of exp(2L/3) possible endpoints divided by H.
        double Ymin=explo(divlo(22.*L,100.));
        double sqtail=2./sublo(Ymin,1.)+2.*exphi(2.*L/3.-Y(in.low-1));
        squares+=L*sqtail;
        double gain=sublo(L,revised+squares);
        need(std::isfinite(gain),"finite slab bound");
        std::printf("%d %d %d %d %d %d %d %d %a %a %a %a %a %a   # [%.6f,%.6f] raw %.8f verified_lower %.8f\n",
            in.low,in.high,in.z,in.fine,in.coarse,in.pstep,int(in.use_bulk),used,
            baseline,extra,squares,revised,gram.largest_eta,gain,l,L,
            sublo(L,baseline+extra+squares),std::nextafter(gain,-INFINITY));
        std::fflush(stdout);
        return gain;
    }
};
struct Certificate {
    PrimeGrid grid;
    Bulk bulk;
    Table medium,small;
    Table seed;
    explicit Certificate(int high):grid(high+8),bulk(high/2+B),medium(10*B,640),small(3*B,1550),seed(high/2+B,546) {
        medium.fill(grid);small.fill(grid);bulk.bare.fill(grid);
    }
    double run(const vector<Request>& requests) {
        check_upward();
        vector<SieveSlab> v;
        int high=0;
        for(auto r:requests){v.emplace_back(r);high=max(high,r.high);}
        need(high<=grid.top && high/2+B<=seed.K,"precomputed range");
        int cap=high/2+B;
        Table f=seed;f.K=cap;
        for(const Block& t:grid.blocks){
            if(t.lo>=high)break;
            for(auto& slab:v)slab.process(t,f,medium,small,bulk);
            f.add(t);
        }
        double m=1e20;
        for(auto& slab:v)m=min(m,slab.report(bulk));
        check_upward();
        return m;
    }
};
Request make_request(int low,int high,bool enhanced,int scale=0){
    int z=max(15*B/4,high*3/100);
    int fine=2,coarse=48;
    if(scale>0)coarse=scale;
    int pstep=2*B/3;
    return {low,high,z,fine,coarse,pstep,enhanced};
}
}
int main(int argc,char **argv){
    using namespace p2;
    start_upward();
    int a=argc>1?std::atoi(argv[1]):200;
    int b=argc>2?std::atoi(argv[2]):a;
    int step=argc>3?std::atoi(argv[3]):B/8;
    int mode=argc>4?std::atoi(argv[4]):0;
    int coarse=argc>5?std::atoi(argv[5]):0;
    need(a>=35 && b>=a && b<=700 && step>0 && step<=B/2,"usage: bridge lower upper step_index mode coarse_index");
    std::printf("# scale %d, lower upper z fine coarse pstep bulk used basic correction squares revised eta lower_margin\n",B);
    Certificate cert(b*B);
    if(mode==2){
        for(int L:{200,225,250,275,300,350,400,450,500,550,600}){
            if(L<a || L>b)continue;
            auto req=make_request(L*B-step,L*B,true,coarse);
            cert.run({req});
        }
        return 0;
    }
    double result=1e10;
    vector<Request> pack;
    int start=(a==b?a*B-step:a*B);
    for(int l=start;l<b*B;l+=step){
        int h=min(l+step,b*B);
        pack.push_back(make_request(l,h,mode!=0,coarse));
        if(pack.size()>=8 || h==b*B){
            result=min(result,cert.run(pack));
            pack.clear();
        }
    }
    std::printf("# minimum gap %a, %s\n",result,result>0?"PASS":"FAILED");
    return result>0?0:1;
}
