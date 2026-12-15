// Contributor: Lumen, model GPT-6
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <utility>
#include <iostream>
#include <vector>
#include <numeric>

using U = std::uint64_t;
using S = std::int64_t;
using W = unsigned __int128;
using std::vector;

// These two functions intentionally use arithmetic modulo 2^64.
U inv(U v) {
    assert(v&1);
    U z=v;
    for(int j=0;j<5;++j) z*=2-v*z;
    assert(v*z==1);
    return z;
}
U root(U v) {
    assert(v&1);
    U u=1;
    for(int j=0;j<5;++j) u+=u*(1-v*v*u*u*u)*inv(3);
    U y=u*v;
    assert(y*y*y==v);
    return y;
}
U residue(U y,U m) {
    return W(y)*y%m*y%m;
}
U periodInverse(U v,U n) {
    U power=n&-n;
    U a=inv(v)%power;
    while (W(v)*a%n!=1) {
        a+=power;
        assert(a<n);
    }
    return a;
}

struct Row {
    U m,E;
    vector<U> xs;
    explicit Row(int i):m(9ull<<i),E((W(888)*m+9999)/10000){}
    // x = h*y, Z = rho*y^3. Add exactly the odd y with N*Z = t mod m.
    void add(int h,int N,int limit) {
        int c=N*(h==3 ? 3 : 1);
        int f=c&-c;
        U P=(m&-m)/f, z=inv(c/f);
        for (int t=-limit;t<=limit;++t) {
            if (t%f || (t/f)%2==0) continue;
            U first=root(U(t/f)*z)%P;
            for (U y=first;y<m/h;y+=P) {
                if(h!=3 && y%3==0) continue;
                if ((c*int(y%9)*int(y%9)*int(y%9)-t)%9) continue;
                xs.push_back(h*y);
            }
        }
    }
    void generate(int i) {
        xs.clear();
        for(int h : {1,2,3}) {
            int K=h==2 ? 72 : 9;
            for(int j=1;j<2*K;++j)
                add(h,j/std::gcd(j,h==3?1:9),h==3?49:178);
        }
        if(i<=26) add(3,2,1261000);
        std::sort(xs.begin(),xs.end());
        xs.erase(std::unique(xs.begin(),xs.end()),xs.end());
    }
    void direct() const {
        vector<U> all;
        for(U x=1;x<m;++x){
            if(x%4==0 || x%6==0) continue;
            U d=x%3==0 ? 9 : x%2==0 ? 8 : 1;
            U Z=residue(x/(d==9?3:d==8?2:1),m)*(d==9?3:1)%m;
            int K=d==8 ? 72 : 9;
            auto small=[&](U q,U bound){
                U t=U(W(q)*Z%m);
                return std::min(t,m-t)<=bound;
            };
            bool yes=d==9 && small(2,1261000);
            for(int j=1;j<2*K && !yes;++j)
                yes=small(j/std::gcd(j,d==9?1:9),d==9?49:178);
            if(yes)all.push_back(x);
        }
        assert(all==xs);
    }

    struct End {
        U m,E,x,g,n,s,B,iv,a,b,c;
        End(U M,U e,U digit):m(M),E(e),x(digit){
            W sq=W(x)*x;
            B=sq/m;
            s=sq%m;
            g=std::gcd(s,m);
            n=m/g;
            iv=periodInverse(s/g,n);
            W p=W(s)*x;
            c=p%m;
            p=p/m+W(B)*x;
            b=p%m;
            a=p/m;
        }
        U cube(U k,bool low) const {
            U C=(W(k)*(low?k+1:k-1)/2)%m;
            U K=low ? m-k : k;
            W t=W(c)*K+b;
            U z=t%m;
            W top=a+W(b)*K+W(c)*C+t/m;
            // K=m-k for low contributes an extra c to the top limb.
            if(low)top+=m-c;
            U y=top%m;
            return y+(y+z+(z+c>=m)>=m);
        }
        U square(U digit,bool low) const {
            U cut=low ? s : m-s;
            if(digit==cut)return 0;
            U base=low ? (m+s-B-1)%m : (m+B-s)%m;
            U w=digit-(digit>cut)+m-base;
            if(w%g)return 0;
            U p=W(w/g)*iv%n;
            return 2<=p && p<=E-3 ? p : 0;
        }
        // A positive second index denotes a square. A negative one denotes a cube.
        std::pair<U,S> hit(bool low) const {
            U start=low?1:2, span=low?E:E-6;
            std::array<std::pair<U,U>,96> initial;
            for(U j=0;j<initial.size();++j) {
                U z=cube(start+j,low);
                if(U p=square(z,low))return {start+j,S(p)};
                initial[j]={z,start+j};
            }
            std::sort(initial.begin(),initial.end());
            for(U j=1;j<initial.size();++j)
                if(initial[j-1].first==initial[j].first)
                    return {initial[j-1].second,-S(initial[j].second)};
            U seed=x+low;
            for(int j=0;j<2048;++j) {
                seed=seed*6364136223846793005ull+1442695040888963407ull;
                U k=start+seed%span;
                if(U p=square(cube(k,low),low))return {k,S(p)};
            }
            // The verifier must construct and check another witness here.
            return {0,0};
        }
    };
    void run(int i) {
        generate(i);
        if(i<21){direct();return;}
        assert(std::binary_search(xs.begin(),xs.end(),m-3));
        std::cout<<i<<" "<<xs.size()-1<<'\n';
        for(U x:xs) {
            if(x==m-3)continue;
            End end(m,E,x);
            auto [k,p]=end.hit(false);
            auto [j,v]=end.hit(true);
            std::cout<<x<<" "<<k<<" "<<p<<" "<<j<<" "<<v<<'\n';
        }
    }
};
int main() {
    std::ios::sync_with_stdio(false);
    for(int i=10;i<=57;++i)Row(i).run(i);
}
