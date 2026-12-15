// Contributor: Lumen, model GPT-6
// Certificates for the mixed row, exponents 14..18. Requires unsigned __int128.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
using U = std::uint64_t;
using W = unsigned __int128;

struct Stats {
    U ends=0, probes=0, maxProbes=0, byCube=0;
};

template<U m, U g, bool low>
bool hit(U x, U inv, Stats& out) {
    constexpr U E=(888*m+9999)/10000;
    U s=x*x%m, B=x*x/m, cut=low ? s : m-s;
    U base=low ? (m+s-B-1)%m : (m+B-s)%m;
    // Compute X b^k in radix m. k starts at -1 or 2.
    W X=W(x)*x*x;
    U c=X%m, b=X/m%m, a=X/(m*m);
    U t=(low ? b+m-c : b+2*c);
    a=(low ? a+c+m-b-(b<c) : a+2*b+c+t/m)%m;
    b=t%m;
    // First difference X b^k (b_base^(+/-1) - 1) has low limb zero.
    U f=low ? (2*m+c-b-(c!=0))%m : b;
    U l=low ? (m-c)%m : c;
    std::unordered_set<U> seen;
    for (U i=0;i<(low ? E : E-6);++i) {
        U digit=a+(a+b+(b+c>=m)>=m);
        U v=digit-(digit>cut)+m-base;
        U p=((v/g)*inv)%(m/g);
        bool square=digit!=cut && v%g==0 && 2<=p && p<=E-3;
        if (square || (i>=512 && !seen.insert(digit).second)) {
            ++out.ends;
            out.probes+=i+1;
            out.maxProbes=std::max(out.maxProbes,i+1);
            out.byCube+=!square;
            return true;
        }
        b+=l;
        a+=f+(b>=m);
        if (b>=m) b-=m;
        if (a>=m) a-=m;
        f+=c;
        if (f>=m) f-=m;
    }
    return false;
}

template<U m, U g>
bool check(U x, Stats& st) {
    constexpr U n=m/g;
    U u=x*x/g%n, inv=1;
    // u is an unit square, hence 1 modulo 3 and, when needed, 4.
    for (int j=0;j<5;++j) inv=(inv*(n+2-u*inv%n))%n;
    assert(inv*u%n==1);
    return hit<m,g,false>(x,inv,st) && (g==9 || hit<m,g,true>(x,inv,st));
}

template<U m>
bool run() {
    Stats st;
    for (U x=1;x<m;++x) {
        if (x%9==0 || x%6==0) continue;
        if (!(x%3==0 ? check<m,9>(x,st) : (x%2 ? check<m,1>(x,st) : check<m,4>(x,st)))) {
            std::cerr<<"unresolved "<<m<<" "<<x<<std::endl;
            return false;
        }
    }
    std::cout<<m<<" "<<st.ends<<" "<<st.probes<<" "<<st.maxProbes
             <<" "<<st.byCube<<std::endl;
    return st.ends==13*m/9;
}

int main(int argc, char** argv) {
    if (argc>2) return 2;
    int e = argc==2 ? std::atoi(argv[1]) : 0;
    if (argc==2 && (e<14 || e>18)) return 2;
    return ((e && e!=14) || run<19131876>()) &&
        ((e && e!=15) || run<57395628>()) &&
        ((e && e!=16) || run<172186884>()) &&
        ((e && e!=17) || run<516560652>()) &&
        ((e && e!=18) || run<1549681956>()) ? 0 : 1;
}
