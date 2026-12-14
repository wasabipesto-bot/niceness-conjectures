// Heuristic screen only. No claim about actual digits relies on these scores.
// ./scan           replays just the lines used in the table
// ./scan all       sweeps the original m range, grid sizes 5 (8 for k=25)
// ./scan both      sweeps both grid sizes
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using ll = long long;
int p, b, k, L;
int md(ll x) { return ((x % p) + p) % p; }
int th(ll x) { return k%2 ? md(x*((2LL*p+1)/3)) : x/3; }

struct Event { int pos, even, odd; };
struct Config {
    int m,g,u,s,V,q,v=0,a=0,c=0;
    int adj(int x) const { return k%2 ? x : (x+1)/3*3; }
    int rem3(int x) const { return (x%3+3)%3; }
    void show(double score) const {
        std::cout << std::fixed << std::setprecision(8) << score << " " << k << " "
                  << m << " " << g << " " << u << " " << s << " " << V << " "
                  << v << " " << a << " " << c << " " << q << "\n";
    }

    // Snap (a,c) to admissible classes. Approximate the union by intervals
    // in the two parity classes, before carries and square window deletions.
    double score() {
        int v2 = v-V;
        int h = th(v), z = k%2 ? th(-v2-m) : (p-v2-m)/3;
        int J = k%2 ? m%3 : rem3(u);
        int st = (m+2*J*p)/3;
        if (k%2 == 0) {
            a += rem3((3*h-v)/p-a);
            c += rem3(-(s-1)*(u-g)-(v2+m+3*z)/p-c);
        }
        int d = md(th(md(ll(V)*V))+s*g-1-a-c);
        static std::vector<Event> es;
        es.clear();
        auto add = [&](ll x, int n, int step) {
            if (step < 0) {
                x += (n-1)*step;
                step = -step;
            }
            int y = md(x), end = y+step*(n-1);
            auto part = [&](int lo, int hi) {
                int even = step == 1 || lo%2 == 0;
                int odd = step == 1 || lo%2 == 1;
                es.push_back({lo,even,odd});
                es.push_back({hi+1,-even,-odd});
            };
            if (end >= p) {
                part(y,p-1);
                part(step == 1 ? 0 : ((y^p)&1),end-p);
            } else part(y,end);
        };
        int total = 0, o = (L-3)%m;
        for (int t=0; t<3; t++) {
            int w = t==0 ? a : t==1 ? d : c;
            int slope = t==0 ? v : t==1 ? -2*v+V : v-V;
            int j = t==1 ? -2 : 1;
            for (int r=0; r<m; r++) {
                if (r>=m-7 || (t<2 && (r+o)%m>=m-6) || (t==0 && (r+2*o)%m>=m-6))
                    continue;
                add(w+ll(r)*slope+ll(j)*r*(r-1)/2,s,t==0 ? u : t==1 ? g-2*u : u-g);
                total += s;
            }
        }
        for (int i=0; i<3; i++) {
            int n = (s+2-i)/3*m;
            add(2*h+ll(i)*st,n,1);
            add(2*z+m+ll(s-1-i)*st,n,-1);
        }
        std::sort(es.begin(),es.end(),[](Event x, Event y){return x.pos < y.pos;});
        int D = 0, prev = 0, even = 0, odd = 0;
        for (auto [x,e,o2] : es) {
            if (even) D += (x+1)/2-(prev+1)/2;
            if (odd) D += x/2-prev/2;
            even += e;
            odd += o2;
            prev = x;
        }
        double holes = (8+std::min({4,m-o,o}))*s;
        return (D-(1.-double(D-2*m*s)/(p-2*m*s))*holes
                 +(1.-double(D)/p)*(3*m*s-total+holes))/b;
    }
};

void optimize(int m, int g, int u, int s, int V, int q, int grid) {
    Config win{};
    double hi = 0;
    auto consider = [&](Config z) {
        double sc = z.score();
        if (sc>hi) { hi=sc; win=z; }
    };
    for (int x : {-3,-2,-1,0,1}) {
        Config z{m,g,u,s,V,q};
        z.v = z.adj(std::round(double(p+s)/q+0.5*V+0.25*x*m));
        for (int i=0; i<grid; i++) for (int j=0; j<grid; j++) {
            z.a = ll(i)*p/(grid*q);
            z.c = ll(j)*p/(grid*q);
            consider(z);
        }
    }
    for (int r=0; r<8; r++) {
        auto center = win;
        for (int i=-1; i<=1; i++) for (int j=-1; j<=1; j++) for (int f=-1; f<=1; f++) {
            auto z = center;
            z.a = md(z.a+i*(p/(q*grid*(2<<r))));
            z.c = md(z.c+j*(p/(q*grid*(2<<r))));
            z.v = z.adj(z.v+f*std::max(k%2?1:3,m/(8<<r)));
            consider(z);
        }
    }
    win.show(hi);
}

int main(int argc, char **argv) {
    struct Seed { int exponent, block, baseGrid; };
    for (Seed seed : {Seed{18,126,5}, {21,86,5}, {22,168,5}, {23,235,5}, {25,310,8}, {26,138,5}}) {
        k = seed.exponent;
        b = 1<<k;
        p = b-1;
        L = (b+3)/5;
        for (int m=40; m<=1400; m++) {
            if (argc==1 && m!=seed.block) continue;
            if (k%2 ? (m%3==0) : (m%3!=0)) continue;
            for (int t=m%5; t*12<m; t+=5) for (int g : {-3,0,3}) {
                ll num = ll(m-t)/5*p+3*g;
                if (num%m || (k%2==0 && (num%(3*m) || (m-t)%15))) continue;
                int F = num/m, s = std::min((L-3)/m,(F+m/2)/m), V = F-s*m;
                if (s<3*m) continue;
                for (int q : {6,12}) for (int u : {-2,-1,1,2}) {
                    if (!(u-g) || !(g-2*u) || std::abs(g-2*u)>2 || std::abs(u-g)>2) continue;
                    if (g==0 && (q/2*V)%2!=0) continue;
                    optimize(m,g,u,s,V,q,seed.baseGrid);
                    if (argc>1 && std::string(argv[1])=="both")
                        optimize(m,g,u,s,V,q,13-seed.baseGrid);
                }
            }
        }
    }
}
