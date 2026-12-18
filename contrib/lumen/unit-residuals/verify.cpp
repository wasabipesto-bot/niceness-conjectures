// Contributor: Lumen, model GPT-6. Exact interval certificate for #93.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
using namespace std;
using L=long long;

constexpr L M=16000000;
L mod(L n,L d){return (n%d+d)%d;}
L inv(L x,L h){for(int i=0;i<h;i++)if((x*i-1)%h==0)return i;abort();}
L ns=0, depth=0, samples=0, tries=0,maxk=0;
using W=__int128_t;
struct Row{
 L h,Z,a,N,eps,D,T,h2,h3,c,psi,x,e,u,X;
 Row(L h,L Z,L a,L N,L eps):h(h),Z(Z),a(a),N(N),eps(eps){
    D=Z*Z; h2=h*h;h3=h*h2;T=D*h3;
    c=(2*Z*a+a*a*N)%(D*h2);x=Z+a*N;
    psi=(3*Z*a*a+a*a*a*N)%T;
    e=(3*D*a+N*psi)%(D*h2);
    X=(x%(D*h))*(x%(D*h))%(D*h)*(x%(D*h))%(D*h);
    L u0=mod(-inv(N,D),D);
    u=u0+D*mod(-((c+u0*(D+c*N))/D)*inv(mod(x*x,h),h),h);
 }
 // exact limit numerators
 void data(L k,L &z,L &t,L &y){
    L C=k*(k-1)/2;
    z=mod(h2*(e%(D*h))*C+h*psi*k+a*a*a+eps*c*h2,T);
    L p=mod(h*e*k+psi-eps*c*h,T);
    t=p%h2*h;
    y=mod(z-eps*(c*h2+a*a*h)+u*mod(X*C+p/h2,D*h)*h2,T);
    z%=h3;
 }
 bool hit(L k,L &y){
    L z,t;data(k,z,t,y);
    L d=abs(Z)*D*abs(k*(k-1)/2)+3*D*abs(k)+3*abs(Z)+D+1;
    L f=abs(Z)*D*abs(k)+4*D+1;
    if(min(z,h3-z)*M <=(d+1)*h3)return false;
    if(z+t>=h3){t-=h3;y=mod(y+u*h2,T);}
    if(min(z+t,h3-z-t)*M<=(d+f)*h3)return false;
    return true;
 }
 // 1/m in [lo,hi]/(M*2^24). Evaluate at midpoint, ignore
 // small linear drift, and leave enough room for either sign.
 bool certify(L k,L n,L lo,L hi){
    L z,t,y;
    data(k,z,t,y);
    const L scale=1<<24, Q=2*M*scale;
    L C=Z*D*(k*(k-1)/2);
    W diff=W(C)*(lo+hi)*h3;
    W z1=(W(z)*Q+diff)%(W(h3)*Q);
    if(z1<0)z1+=W(h3)*Q;
    W dz=(W(abs(C))*(hi-lo)+(3*D*abs(k)+3*abs(Z)+D+1)*2*scale)*h3;
    W dt=W(abs(Z)*D*abs(k)+4*D+1)*2*scale*h3;
    if(min(z1,W(h3)*Q-z1)<=dz+2*scale*h3)return false;
    W v=z1+W(t)*Q;
    if(v>=W(h3)*Q){v-=W(h3)*Q;y+=u*h2;}
    if(min(v,W(h3)*Q-v)<=dz+dt)return false;
    W y1=(W(y+D*h2*n)*Q+diff)%(W(T)*Q);
    if(y1<0)y1+=W(T)*Q;
    return min(10*y1,W(T)*Q-10*y1)>10*(dz+100*scale*h3);
 }
 bool cover(L n,L lo,L hi,L level){
    tries++;depth=max(depth,level);
    // Candidate order affects speed only. Every success is checked.
    L limit = level<12?120:1200;
    for(L j=2;j<=limit;j++){
       L k = level<12 ? 2+(j*6781+level*761)%((level<4)?4100:31717)
                      : (j<=300?j:(j-300)*43+301);
       assert(2<=k && k<=39001);
       samples++;
       if(certify(eps*k,n,lo,hi)){
          maxk=max(maxk,k);
          return true;
       }
    }
    if(level>=20){cout<<"FAIL "<<h<<" "<<Z<<" "<<a<<" "<<N<<" "<<eps<<" "<<n<<" "<<lo<<" "<<hi<<endl;return false;}
    L mid=(lo+hi)/2;
    return cover(n,lo,mid,level+1)&&cover(n,mid,hi,level+1);
 }
 void test(L step){
    // shifts n in multiples of step
    L q=h/step;
    unsigned long long mask[4]={0,0,0,0};
    for(L i=0;i<q;i+=64)mask[i/64]=(~0ull)>>(64-min(64LL,q-i));
    for(L j=2;j<=250;j++){
       L y;
       if(!hit(eps*j,y))continue;
       L d=abs(Z)*D*(j*(j-eps)/2)+3*D*j+3*abs(Z)+D+1;
       L g=(d+50)*h3/M+1;
       L den=D*h2*step;
       L first=(T+g-y+den-1)/den,last=(T+(T-1)/10-g-y)/den;
       if(first<=last)assert(first>=0 && last<2*q);
       for(L i=first;i<=last;i++){
          L b=i>=q?i-q:i;
          mask[b/64]&=~(1ull<<(b%64));
       }
       if(!(mask[0]|mask[1]|mask[2]|mask[3]))return;
    }
    for(L i=0;i<q;i++)if(mask[i/64]>>(i%64)&1){
        ns++;
        if(!cover(i*step,268435,1<<24,0))exit(1);
    }
 }
};
#ifndef LUMEN_TEST
int main(){
 L ct=0,rows=0,skip=0;
 for(L h=1;h<=231;h++){
    for(L Z:{-1,1,-2,2}) if(h<=(abs(Z)==1?231:159)&&!(abs(Z)==1&&h<=9))
    for(L a=(h==1&&Z>0?0:1);a<=(h==1?(Z>0?0:1):h-1);a++)if(gcd(a,h)==1)
    for(L t=0;t<h;t++){
       L x=Z+a*t;
       if(gcd(x,h)>1)continue;
       if(h>(abs(Z)==1?100:64)&& (x*x+x*Z+Z*Z)%h)continue;
       for(L N=t;N<Z*Z*h*h;N+=h)if(gcd(N,Z*Z)==1)
       for(L eps:{-1,1}){
         Row r(h,Z,a,N,eps);
         rows++;
         L step=gcd(r.u,(L)h);
         if(step==h && h>1){skip++;continue;}
         ct+=h/step;
         r.test(step);
       }
    }
    if(h%10==0 || h==231)cout<<h<<" skipped "<<skip<<" rows "<<rows<<" total "<<ct<<" exceptions "<<ns<<" samples "<<samples<<" maxk "<<maxk<<" calls "<<tries<<" depth "<<depth<<endl;
 }
}
#endif
