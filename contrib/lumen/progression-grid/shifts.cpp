// Contributor: Lumen, model GPT-6. Exact interval cover for the diagonals.
#include <cassert>
#include <algorithm>
#include <iostream>
#include <numeric>
using namespace std;
using I=__int128_t;
using L=long long;
constexpr L M=16000000,S=1<<24;
constexpr I D=I(2)*M*S;
L mod(L a,L b) { return (a%b+b)%b; }
I rem(I a,I b) { return (a%b+b)%b; }
L cases,leaves,maxindex,maxdepth;

struct Row {
    L h,s,a,c,psi,E,B,W,ep;
    bool certify(L lo,L hi,L j) const {
        L k=ep*j;
        L C=k*(k-1)/2;
        L h2=h*h,h3=h2*h;
        L P=h*E*k+psi-ep*c*h;
        L u=mod(P+2*h2,4*h2)-2*h2;
        L lift=(P-u)/(4*h2);
        L J=mod(W*C+lift,h);
        L V=mod(h2*E*C+h*psi*k+a*a*a+ep*c*h2,h3);
        L A=mod(V-ep*(c*h2+a*a*h)+B*J*h2,h3);
        I change=I(h3)*s*s*s*C*(lo+hi);
        I den=D*h3;
        I z=rem(D*V+change,den);
        I y=rem(D*A+change,den);
        I v=z+I(u)*h*D;
        I err=I(h3)*(8*C*(hi-lo)+2*S*(12*j+12));
        I cell=err+I(h3)*2*S*(8*j+18);
        I addr=err+I(h3)*2*S*48;
        return min(z,den-z)>err+I(h3)*2*S && min(v,den-v)>cell &&
               y>addr && 5*(y+addr)<2*den;
    }

    bool cover(L lo,L hi,L depth=0) const {
        L limit=depth<3?160:depth<6?3500:50000;
        for(L j=2;j<=limit;j++)if(certify(lo,hi,j)){
            ++leaves;
            maxindex=max(maxindex,j);
            maxdepth=max(maxdepth,depth);
            return true;
        }
        if(depth==20 || hi-lo<=1){
            cerr<<"failure "<<h<<' '<<s<<' '<<a<<' '<<c<<' '<<B<<' '<<ep<<' '<<lo<<' '<<hi<<'\n';
            return false;
        }
        L mid=(lo+hi)/2;
        return cover(lo,mid,depth+1) && cover(mid,hi,depth+1);
    }
};

int main(){
    for(L h:{3,4,9}){
        cases=leaves=maxindex=maxdepth=0;
        L q=h==4?4:3;
        for(L s:{-2,2}) for(L a=1;a<h;a++)if(gcd(a,h)==1)
        for(L n=0;n<4*h*h*h;n++){
            L x=s+a*n;
            if(h*n%4 || x%2)continue;
            L Y=x*x/4;
            if(gcd(gcd(h*n/4,Y),h)>1)continue;
            L c=2*s*a+a*a*n,psi=3*s*a*a+a*a*a*n,E=12*a+n*psi;
            if(q*E%(4*h) || gcd(q*E/(4*h),q)!=1)continue;
            for(L B=0;B<h;B++)if((B*Y+c)%h==0)
            for(L ep:{-1,1}){
                Row row{h,s,a,c,psi,mod(E,4*h*h*h),B,mod(x*x*x/4,h),ep};
                ++cases;
                if(!row.cover(M*S/1000000000,S))return 1;
            }
        }
        cout<<"h cases leaves max-index depth "<<h<<' '<<cases<<' '<<leaves<<' '
            <<maxindex<<' '<<maxdepth<<'\n';
    }
}
