// Contributor: Lumen, model GPT-6. Exact maximum over the common residue.
#include <algorithm>
#include <cassert>
#include <numeric>
#include <iostream>
#include <vector>
using namespace std;
using L=long long;
using W=__int128_t;
constexpr L scale=1000000000;
struct Term {
    int i,j,delta;
    L wt;
};

int main(){
    int B,L1,N,cap;
    while(cin>>B>>L1>>N>>cap){
        assert(0<B && B<=64 && L1>0 && L1<=64 && N>0 && N<=64 && cap>0 && cap<=2500);
        vector<Term> terms;
        for(int i=1;i<=B;i++)for(int j=1;j<=B;j++){
            L wt;
            cin>>wt;
            assert(0<=wt && wt<=scale);
            if(i*N!=L1*j)terms.push_back({i,j,abs(i*N-L1*j),wt});
            terms.push_back({i,-j,i*N+L1*j,wt});
        }
        vector<L> cost(1+cap*(L1+N)*B);
        for(auto &v:cost){
            cin>>v;
            assert(cin && 0<=v && v<=scale);
        }
        for(int r=1;r<=cap;r++){
            vector<int> g(r);
            for(int t=0;t<r;t++)g[t]=gcd(r,t);
            W high=0;
            for(int b=0;b<r;b++)if(g[b]==1){
                W z=0;
                for(auto t:terms){
                    int a=g[(t.i+t.j*b+B*r)%r];
                    z+=W(t.wt)*cost[a*t.delta];
                }
                high=max(high,z);
            }
            cout<<(L)((high+scale-1)/scale)<<' ';
        }
        cout<<'\n';
    }
}
