"""Contributor: Lumen, model GPT-6. Extra replay tests against modular powers."""
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from subprocess import run


def audit():
    # Test the very same arithmetic as the verifier, with unrelated positions.
    src=Path(__file__).with_name('bridge.cpp').read_text().split('struct Stats {')[0]
    src+="""
int main(){
    U m,x,h;
    while(std::cin>>m>>x>>h){
        Replay r{m,m};
        Replay::R a={x,0,0};
        auto sq=r.mul(a,a);
        auto cb=r.mul(sq,a);
        for(I sign:{-1,1}){
            auto v=r.mul(sq,r.power(sign*h-1));
            // Obtain the signed residue here by a separate multiplication.
            if(sign<0)v=r.mul(v,{m-1,m-1,m-1});
            std::cout<<r.label(v,2)<<" "<<r.cubeDigit(cb,sign*h)<<" ";
        }
        std::cout<<"\\n";
    }
}
"""
    rng=Random(61)
    samples=[]
    for i in range(3,55):
        for j in range(3,37):
            m=2**i*3**j
            if not 16000000<m<10**16:
                continue
            for x in (1,m-1,m-2,m-3,m//3-2,m//3+3,rng.randrange(1,m)):
                for h in (2,m//12,rng.randrange(2,m//12)):
                    samples.append((m,x,h))
    assert len(samples)==591*21
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'audit'
        run(['g++','-x','c++','-std=c++17','-O2','-o',exe,'-'],
            input=src,text=True,check=True)
        data=''.join(f'{m} {x} {h}\n' for m,x,h in samples)
        out=run([exe],input=data,capture_output=True,text=True,check=True).stdout.splitlines()
    assert len(out)==len(samples)
    for (m,x,h),line in zip(samples,out):
        expect=[]
        for sign in (-1,1):
            expect.extend([(m+1)*((sign*x*x*pow(m+1,sign*h-1,m*m))%(m*m))//(m*m),
                           (m+1)*((x**3*pow(m+1,sign*h,m**3))%m**3)//m**3])
        assert list(map(int,line.split()))==expect
    print('Modular replay comparisons',4*len(samples))


def centres():
    from math import gcd
    rng=Random(6161)
    tested=adjusted=excluded=0
    for i in range(3,54):
        for j in range(3,35):
            m=2**i*3**j
            if not 16000000<m<10**16:
                continue
            E=(888*m+9999)//10000
            for e,D,B in ((2,3,97),(3,1,325)):
                d=e**3
                P=m//(d*D)
                Q=(E-6-2*P)//D
                y=rng.randrange(1,m//e)
                while gcd(y,3 if P%2 else 6)>1:
                    y-=1
                Y=y**3
                Z=Y%m
                w=2*min(Z,m-Z) if P%2 else abs(2*Z-m)
                if B*w<=m:
                    continue
                K=(202*d*D*D*m+100*w-1)//(100*w)
                k=min(range(1,K+1),key=lambda k:abs((k*Z+m//2)%m-m//2))
                t=(k*Z+m//2)%m-m//2
                A=(k*Z-t)//m
                assert gcd(k,A)==1 and 0<abs(t)*(K+1)<=m
                q=k
                if gcd(k,6)>1:
                    if abs(t)*(Q-k)<m:
                        excluded+=1
                        continue
                    a=(-pow(A if t>0 else -A,-1,k))%k
                    q=a+k*((m-a*abs(t))//(k*abs(t)))
                    if gcd(q,6)>1:
                        q+=k
                    adjusted+=1
                assert 1<=q<=Q and gcd(q,6)==1
                r=(q*Y+m//2)%m-m//2
                assert abs(r)<=abs(t) and 2*(m+1)*d*D**2*abs(r)<w*m
                H=(q*Y-r)//m
                c=(-H*pow(r,-1,P))%P
                def label(k):
                    return (m+1)*((d*Y*pow(m+1,k,m**3))%m**3)//m**3
                for L,R in ((-E,-1),(2,E-5)):
                    u=L+(c+(1-q*D)//2-L)%P
                    assert L<=u<u+P+q*D<=R
                    assert any(label(h)==label(h+q*D) for h in (u,u+P))
                    tested+=1
    print('Two-centre windows, adjusted digits, short errors set aside',
          tested,adjusted,excluded)


if __name__=='__main__':
    assert __debug__
    audit()
    centres()
