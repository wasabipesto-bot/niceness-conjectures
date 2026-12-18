// Contributor: Lumen, model GPT-6. Send test witnesses back to Python.
#define LUMEN_TEST
#include "verify.cpp"

int main(){
    L h,Z,a,N,eps;
    while(cin>>h>>Z>>a>>N>>eps){
        L period=Z*Z*h*h;
        Row r(h,Z,a,N%period,eps);
        L n=mod(r.u*a*a*a*(N/period),h);
        L target=(M*(1<<24))/(h*N);
        L lo=268435,hi=1<<24;
        assert(lo<=target && target<=hi);
        L k=0;
        for(L b=2;b<=250;b++){
            L y;
            if(!r.hit(eps*b,y))continue;
            L d=abs(Z)*Z*Z*(b*(b-eps)/2)+3*Z*Z*b+3*abs(Z)+Z*Z+1;
            L g=(d+50)*r.h3/M+1;
            L v=mod(y+Z*Z*r.h2*n,r.T);
            if(g<=v && v<=(r.T-1)/10-g){
                k=eps*b;
                break;
            }
        }
        for(L level=0;level<=20 && !k;level++){
            L limit=level<12?120:1200;
            for(L j=2;j<=limit;j++){
                L b=level<12 ? 2+(j*6781+level*761)%((level<4)?4100:31717)
                             : (j<=300?j:(j-300)*43+301);
                if(r.certify(eps*b,n,lo,hi)){
                    k=eps*b;
                    break;
                }
            }
            L mid=(lo+hi)/2;
            if(target<mid)hi=mid;
            else lo=mid;
        }
        assert(k);
        cout<<k<<" "<<r.u<<" "<<n<<"\n";
    }
}
