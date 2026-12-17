// Contributor: Lumen, model GPT-6
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <utility>
using U=std::uint64_t;
using W=unsigned __int128;
using I=__int128;
using std::vector;
using std::pair;

U inverse(U x,U m) {
    I a=1,b=0;
    U n=m;
    while(n) {
        U q=x/n;
        x-=q*n;
        std::swap(x,n);
        a-=q*b;
        std::swap(a,b);
    }
    assert(x==1);
    return (a%m+m)%m;
}

U cube(U y,U m) {return W(y)*y%m*y%m;}

// Word arithmetic modulo 2^64. If a z^3 = 1 + h, replace
// z by z(1-h/3). Each iteration doubles the precision.
U cubeRoot2(U v) {
    assert(v%2==1);
    U z=1;
    for(int i=0;i<6;++i)
        z+=z*(1-v*v*z*z*z)*0xaaaaaaaaaaaaaaabULL;
    U a=z*v;
    assert(a*a*a==v);
    return a;
}

struct Lifts {
    U m,p2,p3,inv;
    Lifts(U m):m(m),p2(m&-m),p3(m/p2),inv(inverse(p3,p2)) {}

    // x=e*y < m. y is a unit except possibly even for e=2, p2=8.
    void add(U z,U e,vector<U>& xs) const {
        if(z%9!=1 && z%9!=8)return;
        bool even=z%2==0;
        if(even && (e!=2 || p2!=8 || z%8))return;
        U b=even?0:cubeRoot2(z)%p2;
        U a=z%9==1?1:2;
        for(U p=9;p<p3;p*=3) {
            U step=p/3;
            U diff=(z%(3*p)+3*p-cube(a,3*p))%(3*p);
            assert(diff%p==0);
            a+=(diff/p)*step;
        }
        // The third-order stationary classes differ by p3/3.
        for(U w=a;w<p3;w+=p3/3) {
            for(U r=b;r<p2;r+=(even?2:p2)) {
                U y=w+p3*(((r-w)*inv)%p2); // reduction mod 2^64 before mod p2
                assert(cube(y,m)==z);
                if(y*e<m)xs.push_back(y*e);
            }
        }
    }
};

// Replay, independently of square inversion and the cube search.
// Base-m arithmetic in Z/(m^3); low limb first.
struct Replay {
    using R=std::array<U,3>;
    U m,E;
    R mul(R a,R b) const {
        W s=W(a[0])*b[0];
        W t=s/m+W(a[1])*b[0]+W(a[0])*b[1];
        W v=t/m+W(a[2])*b[0]+W(a[1])*b[1]+W(a[0])*b[2];
        return {U(s%m),U(t%m),U(v%m)};
    }
    R power(I k) const {
        I r=(k+m)%m;
        I h=(k*(k-1)/2+(k-r)/m)%m;
        return {1,U(r),U((h+m)%m)};
    }
    U label(R x,int n) const {
        U c=0;
        for(int i=1;i<n;++i)c=(x[i]+x[i-1]+c)/m;
        return x[n-1]+c;
    }
    U cubeDigit(R x3,I k) const {
        return label(mul(x3,power(k)),3);
    }
    void verify(U x,bool low,U k,U p,bool two) const {
        I side=low?-1:1;
        R digit={x,0,0};
        R x2=mul(digit,digit),x3=mul(x2,digit);
        auto inside=[&](U j){return low?1<=j&&j<=E:2<=j&&j<=E-5;};
        assert(inside(k));
        U z=cubeDigit(x3,side*k);
        if(two) {
            assert(k!=p && inside(p));
            assert(cubeDigit(x3,side*p)==z);
        } else {
            assert(2<=p && p<=E-3);
            R sq=mul(x2,power(side*p-1));
            if(low) {
                bool borrow=sq[0]!=0;
                sq[0]=(m-sq[0])%m;
                sq[1]=(m-sq[1]-borrow)%m;
            }
            assert(label(sq,2)==z);
        }
    }
};

struct Stats { U count=0,two=0,miss=0; };

struct End {
    U m,E,x,g,n,s,B,iv,a,b,c;
    // Cubic limbs are a,b,c in descending order.
    End(U M,U e,U digit,U G,U supplied=0):m(M),E(e),x(digit),g(G) {
        W sq=W(x)*x;
        B=sq/m;
        s=sq%m;
        n=m/g;
        iv=supplied?supplied:inverse(s/g,n);
        assert(W(s)*iv%m==g);
        W p=W(s)*x;
        c=p%m;
        p=p/m+W(B)*x;
        b=p%m;
        a=p/m;
    }
    U value(U k,bool low) const {
        U C=(W(k)*(low?k+1:k-1)/2)%m;
        U K=low ? m-k : k;
        W t=W(c)*K+b;
        U z=t%m;
        W top=a+W(b)*K+W(c)*C+t/m;
        if(low)top+=m-c;
        U y=top%m;
        return y+(y+z+(z+c>=m)>=m);
    }
    U square(U digit,bool low) const {
        U cut=low?s:m-s;
        if(digit==cut)return 0;
        U base=low?(m+s-B-1)%m:(m+B-s)%m;
        U w=digit-(digit>cut)+m-base;
        if(w%g)return 0;
        U p=W(w/g)*iv%n;
        return 2<=p && p<=E-3?p:0;
    }

    void hit(bool low,Stats& stats) const {
        Replay check{m,E};
        U start=low?1:2, span=low?E:E-6;
        U seed=x+low;
        std::array<pair<U,U>,128> initial;
        for(U j=0;j<initial.size()+2048;++j) {
            U k;
            if(j<initial.size())k=start+j;
            else {
                seed=seed*6364136223846793005ULL+1442695040888963407ULL;
                k=start+seed%span;
            }
            U z=value(k,low),p=square(z,low);
            if(p) {
                check.verify(x,low,k,p,false);
                return;
            }
            if(j<initial.size())initial[j]={z,k};
            if(j+1==initial.size()) {
                std::sort(initial.begin(),initial.end());
                for(U i=1;i<initial.size();++i) {
                    if(initial[i-1].first==initial[i].first) {
                        check.verify(x,low,initial[i-1].second,initial[i].second,true);
                        ++stats.two;
                        return;
                    }
                }
            }
        }
        ++stats.miss;
        std::cerr<<"MISS "<<m<<" "<<x<<" "<<low<<"\n";
    }
    void test(Stats& stats) const {
        ++stats.count;
        hit(false,stats);
        hit(true,stats);
    }
};


struct Row {
    U m,E;
    Lifts lifts;
    explicit Row(U M):m(M),E((888*m+9999)/10000),lifts(m) {}
    vector<U> xs;
    // All z in [0,m) with |kz-Am| <= t.
    void block(U e,U k,U A,U t) {
        W H=W(A)*m;
        U l=H>t?(H-t+k-1)/k:0;
        U r=std::min(m-1,U((H+t)/k));
        for(U z=l;z<=r;++z)lifts.add(z,e,xs);
    }
    void nonunits(U e) {
        U D=e==2?3:1, d=e*e*e, P=m/(D*d);
        U K=e==2?14500:18000, Wmax=e==2?148:57;
        U Q=(E-6-2*P)/D;
        assert(Q>K && K<P);
        U t=m/(Q-K);
        for(U k=2;k<=K;++k) {
            if(k%2 && k%3)continue;
            U l=k>Wmax?(k-Wmax+1)/2:0;
            U h=std::min(k,(k+Wmax)/2);
            auto check=[&](U A) {
                if(std::gcd(A,k)==1)block(e,k,A,t);
            };
            if(P%2==0) {
                for(U A=l;A<=h;++A)check(A);
            } else {
                for(U A=0;2*A<=Wmax && A<=k;++A) {
                    check(A);
                    check(k-A);
                }
            }
        }
    }
    void run(U e,Stats& stats) {
        std::sort(xs.begin(),xs.end());
        xs.erase(std::unique(xs.begin(),xs.end()),xs.end());
        for(U x:xs) {
            U g=e*e;
            if(e==2 && x%4==0)g=8;
            End(m,E,x,g).test(stats);
        }
        xs.clear();
    }
};

void liftCheck() {
    for(U a=8;a<=256;a*=2)for(U b=27;b<=2187;b*=3) {
        U m=a*b;
        Lifts l(m);
        for(U e:{1,2,3}) {
            vector<U> xs;
            for(U z=0;z<m;++z)l.add(z,e,xs);
            std::sort(xs.begin(),xs.end());
            U i=0;
            for(U y=1;y*e<m;++y) {
                if(y%3==0 || (y%2==0 && !(e==2 && a==8)))continue;
                assert(i<xs.size() && xs[i++]==y*e);
            }
            assert(i==xs.size());
        }
    }
}

int main() {
    liftCheck();
    int i,j,n,rows=0;
    while(std::cin>>i>>j>>n) {
        U m=1ULL<<i;
        for(int k=0;k<j;++k)m*=3;
        assert(m>16000000 && m<10000000000000000ULL);
        Row row(m);
        Stats s[3];
        if(n==-1) {
            for(U x=1;x<m;x+=2)if(x%3)End(m,row.E,x,1).test(s[0]);
        } else {
            for(int k=0;k<n;++k) {
                U q,odd,t;
                std::cin>>q>>odd>>t;
                assert(std::cin && q>0 && q<m && t<m && odd<=1);
                for(U h=odd;h<=q;h+=1+odd)
                    row.block(1,q,h,t);
            }
            row.run(1,s[0]);
        }
        for(U e:{2,3}) {
            row.nonunits(e);
            row.run(e,s[e-1]);
        }
        std::cout<<i<<" "<<j<<" "<<m;
        for(auto r:s)std::cout<<" "<<r.count<<" "<<r.two<<" "<<r.miss;
        std::cout<<std::endl;
        ++rows;
    }
    assert(rows==591);
}
