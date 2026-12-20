#include "fixed.hpp"
void celltest(){
  constexpr U M=65659970;
  vector<bool> b(M+1,true);
  U t=divl(56145948356ULL,100000000000ULL);
  U n=0,k=0;
  U log2=DIV(69314718056ULL,100000000000ULL);
  for(U q=2;q<=M;q++)if(b[q]){
    if(q*q<=M)for(U a=q*q;a<=M;a+=q)b[a]=false;
    if(q>=3){
      while((U(2)<<k)<=q)k++;
      U logq=k*log2+logstep(U(1)<<k,q);
      check(mul(t,divl(1000012,1000000))>=logq,"Mertens lower endpoint");
    }
    t+=t/(q-1);
    check(t<=20*one,"product range");
    n++;
  }
  std::cout<<"Mertens pass through "<<n<<" primes\n";
}
struct Dickman{
 static constexpr U b=U(1)<<14, h=one/b, e=one/(2*b*b*b), n=18*b;
 vector<U> lo,hi;
 Dickman():lo(n+1),hi(n+1) {
   vector<U> v(n+1,one),w(n+1,one);
   for(U i=1;i<=n;i++){
     if(i>b){
       U loss=(plus((w[i-1-b]+i-2)/(i-1),(w[i-b]+i-1)/i)+1)/2;
       U saving=(v[i-1-b]/(i-1)+v[i-b]/i)/2;
       v[i]=minus0(v[i-1],loss+e);
       w[i]=min(w[i-1],minus0(w[i-1]+e,saving));
       check(v[i]<=w[i],"rho brackets");
     }
     lo[i]=lo[i-1]+minus0((v[i-1]+v[i])/(2*b),e);
     hi[i]=hi[i-1]+(w[i-1]+w[i]+2*b-1)/(2*b)+e;
     check(lo[i]<=hi[i] && hi[i]<=2*one,"j brackets");
   }
   std::cout<<"j(18) integer units in ["<<lo[n]<<","<<hi[n]<<"]\n";
 }
 U jl(U t,U r)const {
   if(r<=t)return r;
   U z=divl(r,t),i=z/h,a=z%h;
   check(i<n,"jlo support"); 
   return mul(t,lo[i]+U(W(lo[i+1]-lo[i])*a/h));
 }
 U jh(U t,U r)const {
   if(r<=t)return r;
   U z=DIV(r,t),i=z/h,a=z%h;
   check(i<n,"jhi support");
   return MUL(t,hi[i]+U((W(hi[i+1]-hi[i])*a+h-1)/h)+one/(8*b*b));
 }
};
struct Bin{U t,d,j,h;};
struct Panel{
 const Dickman& rho;
 static constexpr int qres=3584, merge=32;
 U E=DIV(401,1000000000);
 U pen=divl(9999989,10000000);
 U A=divl(3,100);
 vector<U> qs,roots;
 vector<U> mat,z,y,tmp;
 vector<Bin> b;
 U max_eta=0;
 Panel(const Dickman& r):rho(r){
  U w=A-E;
  while(w<=DIV(54,100)){
    qs.push_back(w);roots.push_back(ROOT(w+E));
    w+=w/qres;
  }
  qs.push_back(w);roots.push_back(ROOT(w+E));
  U count=2+qs.size()/merge;
  mat.resize(count*count);
  z.resize(count); y.resize(count); tmp.resize(count); b.resize(count);
 }
 U cap(U l,U h,bool bulk){
   U u=l-E,v=h+E;
   U rlo=divl(one-v,2*DIV(10000121,10000000));
   U rhi=DIV(one-u,2*divl(1000012,1000000));
   U tlo=u,thi=h;
   if(bulk){
     u=at(u,DIV(68,60000));
     U d=min(at(divl(718,1000),MUL(v,one/2)),at(divl(15504,10000),MUL(v,DIV(16,10))));
     rlo=rhi=divl(d,2*DIV(10000121,10000000));
     tlo=divl(55,100);thi=DIV(56,100);
   }
   U f=rho.jl(tlo,rlo);
   U inv=DIV(one,f),main=DIV(one-u,f),e0=DIV(ROOT(one-u),f),small=root(one-v);
   U val=0,m=0,end=min(thi,rhi+E);
   for(U i=0;qs[i]<end;i++){
     U w=qs[i],t=min(qs[i+1],end);
     if(!(i%merge))b[m++]={0,0,0,0};
     auto& a=b[m-1];
     U j=MUL(rho.jh(thi,at(rhi+E,w)),DIV(100000002,100000000));
     U d=minus0(e0,negativeRatio(minus0(small,roots[i+1]),j));
     U price=MUL(DIV(t-w,w),MUL(j,DIV(100000004,100000000)));
     a.t=plus(a.t,price);
     a.d=plus(a.d,MUL(price,d));a.j=max(a.j,j);a.h=t+E;
     val=plus(val,MUL(price,MUL(d,d)));
   }
   if(!val)return DIV(main,pen);
   for(U i=0;i<m;i++)for(U k=0;k<=i;k++){
     const auto&e=b[i];const auto&j=b[k];
     U num=mul(rho.jl(tlo,minus0(rlo,e.h+j.h)),divl(99999996,100000000));
     U c=minus0(inv,divl(num,MUL(e.j,j.j)));
     mat[i*m+k]=mat[k*m+i]=c;
   }
   U eta=0;
   for(U i=0;i<m;i++){
     z[i]=0; U r=0;
     for(U k=0;k<m;k++)r=plus(r,MUL(mat[i*m+k],MUL(b[k].t,b[k].h)));
     eta=max(eta,DIV(r,b[i].h));
   }
   check(eta<one,"no contraction");max_eta=max(max_eta,eta);
   U largest=0;
   for(int step=0;step<=6;step++){
     for(U k=0;k<m;k++)tmp[k]=plus(b[k].d,MUL(b[k].t,z[k]));
     for(U i=0;i<m;i++){
       U sum=0;for(U k=0;k<m;k++)sum=plus(sum,MUL(mat[i*m+k],tmp[k]));
       y[i]=sum;
       if(step==6)largest=max(largest,DIV(minus0(y[i],z[i]),b[i].h));
     }
     if(step<6)z.swap(y);
   }
   U err=DIV(largest,one-eta);
   for(U i=0;i<m;i++)val=plus(val,MUL(b[i].d,plus(z[i],MUL(err,b[i].h))));
   return DIV(plus(main,val),pen);
 }
 U segment(U from,U to,bool bulk){
   U start=divl(from,100)-E,end=DIV(to,100)+E;
   U total=0,cells=0;
   for(U l=start;l<end;){
     U r=min(end,l+l/9000);
     U a=cap(l,r,bulk);
     U v=logstep(l,r);
     total=plus(total,MUL(a,v));
     cells++;l=r;
   }
   if(bulk)total=MUL(total,DIV(1000701,1000000));
   std::cout<<"panel "<<from<<" to "<<to<<" percent, "<<cells<<" cells, total "<<total<<", eta at most "<<max_eta<<std::endl;
   return total;
 }
};
int main(){
 celltest();
 Dickman g;Panel p(g);
 U cost=0;
 for(auto r:std::array<std::array<U,2>,4>{{{3,12},{12,58},{58,90},{90,94}}}){
   cost=plus(cost,p.segment(r[0],r[1],r[0]==58));
 }
 cost=plus(cost,2*logstep(divl(94,100)-p.E,one+p.E));
 U base=divl(divl(56145948356ULL,100000000000ULL),DIV(3,100)+p.E);
 U gain=at(base,cost);
 std::cout<<"scale "<<one<<", base "<<base<<", total "<<cost<<", difference "<<gain<<std::endl;
 check(gain>DIV(6,1000),"target margin");
 std::cout<<"PASS\n";
}

