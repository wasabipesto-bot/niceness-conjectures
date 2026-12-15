// Contributor: Lumen, model GPT-6
// Forced-window certificates for 24 <= e <= 29. C++17, unsigned __int128.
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

// Square positions 2..E-3, cube indices -1..-E or 2..E-5.
bool certified(unsigned e, U x, bool low, Stats& st) {
    const U m = U(1)<<e, E = (m+9)/10;
    const U g = x%2 ? 1 : 4;
    const U s = x*x & (m-1), B = (x*x)>>e;
    const U threshold = low ? s : m-s;
    const U offset = low ? s-B-1 : B-s;
    U inv = 1;
    for (int j=0; j<5; j++) inv *= 2-(s/g)*inv;
    assert((inv*(s/g) & (m/g-1))==1);
    const W X = W(x)*x*x, mask = (W(1)<<(3*e))-1;
    const W factor = low ? 1-m+m*m : (m+1)*(m+1);
    W r = (X*factor)&mask;
    W step = r*(low ? m*m-m : m)&mask;
    W dd = (X<<(2*e))&mask;
    std::unordered_set<U> seen;
    for (U n=0; n<(low ? E : E-6); ++n) {
        U y = U(((r<<e)+r)>>(3*e));
        U diff = (y-(y>threshold)-offset)&(m-1);
        U p = ((diff/g)*inv)&(m/g-1);
        if (y!=threshold && diff%g==0 && 2<=p && p<=E-3) {
            ++st.ends;
            st.probes += n+1;
            st.maxProbes = std::max(st.maxProbes,n+1);
            return true;
        }
        if (n>=512 && !seen.insert(y).second) {
            ++st.byCube;
            ++st.ends;
            st.probes += n+1;
            st.maxProbes = std::max(st.maxProbes,n+1);
            return true;
        }
        r = (r+step)&mask;
        step = (step+dd)&mask;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc>2) return 2;
    const int only = argc==2 ? std::atoi(argv[1]) : 0;
    if (argc==2 && (only<24 || only>29)) return 2;
    for (int e=24; e<=29; ++e) {
        if (only && e!=only) continue;
        U m = U(1)<<e;
        Stats st;
        for (U x=1; x<m; ++x) {
            if (x%4==0) continue; // square period <= m/16
            for (bool low : {false,true}) {
                if (!certified(e,x,low,st)) {
                    std::cerr<<"unresolved "<<e<<" "<<x<<" "<<low<<std::endl;
                    return 1;
                }
            }
        }
        if (st.ends!=3*m/2) return 1;
        std::cout<<e<<" "<<st.ends<<" "<<st.probes<<" "<<st.maxProbes
                 <<" "<<st.byCube<<std::endl;
    }
}
