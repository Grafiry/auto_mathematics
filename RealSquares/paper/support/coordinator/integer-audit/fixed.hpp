#pragma once
// Independent recheck using nonnegative integers with 48 fractional bits.
// No floating-point operations. 64-bit additions and 128-bit products.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>

using U=uint64_t;
using W=unsigned __int128;
using std::min;
using std::max;
using std::vector;
constexpr int F=48;
constexpr U one=U(1)<<F, mask=one-1;
void check(bool ok,const char*msg){if(!ok){std::cerr<<msg<<"\n";std::abort();}}
U narrow(W x){check(x<=UINT64_MAX,"word overflow");return U(x);}
inline U plus(U a,U b){check(a<=UINT64_MAX-b,"addition overflow");return a+b;}
inline U minus0(U a,U b){return a<b?0:a-b;}
inline U mul(U a,U b){return narrow(W(a)*b>>F);}
inline U MUL(U a,U b){W v=W(a)*b;return narrow((v>>F)+bool(v&mask));}
inline U divl(U a,U b){check(b,"zero divisor");return narrow((W(a)<<F)/b);}
inline U DIV(U a,U b){check(b,"zero divisor");return narrow(((W(a)<<F)+b-1)/b);}
inline U at(U a,U b){check(a>=b,"difference underflow");return a-b;}
inline U root(U a){
   W v=W(a)<<F;
   if(!a)return 0;
   U t=U(1)<<((64-__builtin_clzll(a)+F+1)/2);
   while(true){U b=(t+v/t)/2;if(b>=t)return t;t=b;}
}
inline U ROOT(U a){return root(a)+1;}
inline U logstep(U a,U b){  // Upper bound for log(b/a), with a<=b<=2a
 check(a>0&&a<=b&&b<=2*a,"logstep");
 U t=DIV(b-a,plus(b,a)),p=MUL(t,t),v=t,s=0;
 for(int i=1;i<34;i+=2){s=plus(s,(v+i-1)/i);v=MUL(v,p);}
 return 2*plus(s,v);
}
inline U negativeRatio(U a,U b){check(b,"zero denominator");return U(min(W(UINT64_MAX),(W(a)<<F)/b));}
