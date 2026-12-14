// Reproduce the finite beam searches in NOTES.md. Run with a row index.
// Requires 64-bit GMP limbs and 64-bit long.
#include <algorithm>
#include <cstdlib>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <set>
#include <vector>
#include <gmpxx.h>
using namespace std;
static_assert(GMP_NUMB_BITS == 64 && sizeof(long) == 8);
int k,b,L;

int evaluate(const mpz_class &n) {
    if (n <= 0 || mpz_sizeinbase(n.get_mpz_t(),2) > size_t(k*L)) return 0;
    static mpz_class a,c;
    a=n*n;
    c=a*n;
    int width=(mpz_sizeinbase(a.get_mpz_t(),2)+k-1)/k;
    if(int((mpz_sizeinbase(c.get_mpz_t(),2)+k-1)/k)+width!=b) return 0;
    static uint64_t marks[512];
    memset(marks,0,b/8);
    for(auto x:{a.get_mpz_t(),c.get_mpz_t()}) {
        // Use the bit-width of the actual top digit. The possible extra
        // limb in the straddling case is read with zero extension.
        auto r=mpz_limbs_read(x);
        for(int i=0;i<width;i++) {
            int pos=i*k;
            unsigned val=r[pos/64]>>(pos%64);
            if(pos%64+k>64) val|=mpz_getlimbn(x,pos/64+1)<<(64-pos%64);
            val&=b-1;
            marks[val/64]|=1UL<<(val%64);
        }
        width=b-width;
    }
    int d=0;
    for(int i=0;i<b/64;i++)d+=__builtin_popcountll(marks[i]);
    return d;
}

struct State {
    mpz_class n;
    int score;
    vector<pair<int,int>> path;
    bool operator<(const State &y)const {
        return score!=y.score ? score>y.score : n<y.n;
    }
    void show()const{
        cout<<k<<" "<<score;
        for(auto [i,t]:path) cout<<" "<<i<<":"<<t;
        cout<<endl;
    }
};
struct Run {
    int exponent, width, rad, steps;
    long d,A,R,first;
};

constexpr Run runs[] = {
    { 9,160,15, 4,  511,    3072,   -93008, 512},
    {10,300, 5,26,   23,    1236,   -13378,2048},
    {11,240, 8,40,   37,    1364,    26476,2048},
    {14,  3, 1, 9,16383, 7061504,-96234173,   2},
    {15,  3, 1, 9,  167,    9988,  -364404,   1},
    {14,  6, 1, 1,   83,   42268,  -102931,   2},
    {11, 48, 3,10,   37,    1364,    26476, 300}
};

int main(int argc,char**argv) {
    if(argc!=2 || string(argv[1]).size()!=1 || *argv[1]<'0' || *argv[1]>'6') return 1;
    auto [exponent,width,rad,steps,d,A,R,first]=runs[*argv[1]-'0'];
    k=exponent; b=1<<k; L=(b+3)/5;
    mpz_class root=((mpz_class(A)<<(k*(L-1)))+R)/d;
    assert(root*d==((mpz_class(A)<<(k*(L-1)))+R));
    vector<State> seeds{{root,evaluate(root),{}}};
    int best=seeds[0].score;
    seeds[0].show();
    set<mpz_class> visited;
    vector<mpz_class> delta(L-2);
    for(int i=0;i<L-2;i++) delta[i]=mpz_class(d*d)<<(k*i);
    for(int j=0;j<steps;j++) {
        set<State> next;
        for(const State &s:seeds)visited.insert(s.n);
        for(const State &s:seeds) {
            for(int i=0;i<L-2;i++) {
                // Full range on rounds 0, 1, 9, 17, ... . Otherwise
                // concentrate changes near earlier ones or the ends.
                if(j>=2 && j%8!=1 && i>3 && i<L-6 &&
                  none_of(s.path.begin(),s.path.end(),[&](auto x){return abs(x.first-i)<=5;}))continue;
                int lim=j==0?first:rad;
                mpz_class n=s.n-delta[i]*lim;
                for(int t=-lim;t<=lim;t++,n+=delta[i]) {
                    if(!t)continue;
                    int v=evaluate(n);
                    // First seen wins at a tie with the current cutoff.
                    if(!v || (int(next.size())>=width && v<=next.rbegin()->score))continue;
                    if(visited.count(n))continue;
                    auto path=s.path;
                    path.emplace_back(i,t);
                    next.insert({n,v,path});
                    if(int(next.size())>width)next.erase(prev(next.end()));
                }
            }
        }
        if(next.empty())break;
        seeds.assign(next.begin(),next.end());
        if(seeds.front().score>best) {
            best=seeds.front().score;
            seeds.front().show();
            if(best*4>=3*b)break;
        }
    }
}
