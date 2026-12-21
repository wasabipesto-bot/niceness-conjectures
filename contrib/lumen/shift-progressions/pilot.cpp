// Contributor: Lumen, model GPT-6. Progressions with arbitrary initial phases.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <fstream>
#include <numeric>
#include <tuple>
using namespace std;
using I = long long;

constexpr I M = 16000000;
I mod(I a, I m) { return (a%m+m)%m; }

struct Row {
    I h, z, A, B, g;
    bool operator<(const Row &r) const {
        return tie(h,z,A,B,g) < tie(r.h,r.z,r.A,r.B,r.g);
    }
};

struct Arc { I y, len, bad, width; };

bool band(const Row &r, int sign, I lo, I bands, int nterms, I start, I stop) {
    auto [h,z,A,B,g] = r;
    I D = z*z;
    I scale = 2*h*D*M*bands;
    array<Arc,160> v{};
    int size = 0;
    for (I n=0; n<nterms; n++) {
        I a=n*h+start, b=n*h+stop;
        I lower = D*z*a*(a-1)*lo, upper = D*z*b*(b+1)*(lo+1);
        I err = (3*D*b+3*z+D+1), other = (D*z*b+4*D+1);
        I y = -sign*n*B*(scale/h) - h*lower + (err+50)*2*h*bands;
        I len = scale/10 - h*(upper-lower) - (err+50)*4*h*bands;
        I bad = -sign*n*A*(scale/h) - D*h*upper - (err+other+2)*2*h*D*bands;
        I width = g*(scale/(2*h)) + D*h*(upper-lower) + (err+other+2)*4*h*D*bands;
        if (width<scale && len>0)
            v[size++]={mod(y,scale),len,mod(bad,scale),width};
    }

    if(size<2) return false;
    // Jump across the common good-y interval of a pair with disjoint bad-z arcs.
    // Greedy choice is sufficient only. Any failure passes to subdivision.
    I pos=0;
    while (pos<scale) {
        I reach=0;
        int best=-1;
        for(int j=0;j<size;j++) {
            I dist=pos-v[j].y;
            if (dist<0) dist+=scale;
            I span=v[j].len-dist;
            if (span<=reach) continue;
            best=j;reach=span;
        }
        if (best==-1) return false;
        I snd=0;
        for(int j=0;j<size;j++) {
            I dist=pos-v[j].y;
            if (dist<0) dist+=scale;
            I span=v[j].len-dist;
            if (span<=snd) continue;
            I d=v[j].bad-v[best].bad;
            if(d<0)d+=scale;
            if (d>v[best].width && scale-d>v[j].width) snd=span;
        }
        if(!snd) return false;
        pos+=snd;
    }
    return true;
}

I tries=0, leaves=0;
// Test a covering recursively, allowing the sign to choose its own partition.
bool cover(Row r, int sign, int lo, int bands, int maxbands, int terms, I a, I b, int dep) {
    // M/m is strictly greater than 2/125.
    if((lo+1)*125<=2*bands) return true;
    ++tries;
    if(band(r,sign,lo,bands,terms,a,b)){ ++leaves; return true; }
    if(bands<maxbands)
        return cover(r,sign,2*lo,bands*2,maxbands,terms,a,b,dep)
            && cover(r,sign,2*lo+1,bands*2,maxbands,terms,a,b,dep);
    if(dep && a<b) {
        I c=(a+b)/2;
        return cover(r,sign,lo,bands,maxbands,terms,a,c,dep-1)
            && cover(r,sign,lo,bands,maxbands,terms,c+1,b,dep-1);
    }
    return false;
}
int main(int argc, char** argv) {
    assert(argc==2);
    ofstream keys(argv[1]);
    assert(keys);
    constexpr int nterms=160, maxbands=128;
    map<Row, pair<I,I>> rows;
    I all=0, skip=0;
    for(I z:{1,2}) for(I h=z==1?10:1;h<=(z==1?100:64);h++) {
        if(h==1) { all+=8; continue; }
        for(I a=1;a<h;a++) if(gcd(a,h)==1) for(I t=0;t<h;t++) {
            I x=z+a*t;
            if(gcd(x,h)>1 || (z==2 && h%2==0 && t%2==0)) continue;
            I lifts=(z==1?1:h%2?2:4)*h;
            I mult=4*lifts;
            all+=mult;
            I step=gcd(x+z,h);
            if(step==h) { skip+=mult; continue; }
            I inv=1;
            while(mod(inv*x*x,h)!=1) inv++;
            I C=h*(h-1)/2, e=mod(a*(x*x+x*z+z*z),h);
            I A=mod(a*a*(x+2*z)+C*e,h);
            I B=mod(-a*a*(2*x+z)*inv+C*a,h);
            auto &rec=rows[{h,z,A,B,gcd(e,h)}];
            rec.first+=mult; rec.second+=mult*(h/step);
        }
    }
    cout<<"rows "<<all<<" skip "<<skip<<" classes "<<rows.size()<<endl;
    map<I, array<I,3>> totals;
    for(auto [r,weight]:rows) {

        I old=leaves;
        bool hit=cover(r,1,0,1,maxbands,nterms,2,r.h/r.g+1,3) &&
                 cover(r,-1,0,1,maxbands,nterms,2,r.h/r.g+1,3);
        if(!hit) leaves=old;
        else keys<<r.h<<" "<<r.z<<" "<<r.A<<" "<<r.B<<" "<<r.g<<"\n";
        auto &rec=totals[hit];
        rec[0]++; rec[1]+=weight.first; rec[2]+=weight.second;
    }
    keys.close();
    assert(keys);
    assert(all==59650440 && skip==1092528 && totals[1][2]+totals[0][2]+8==3301034936LL);
    cout<<"tries "<<tries<<" leaves "<<leaves<<endl;
    for(auto [i,a]:totals) cout<<i<<" "<<a[0]<<" "<<a[1]<<" "<<a[2]<<endl;
}
