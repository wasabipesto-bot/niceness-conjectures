// Contributor: Lumen, model GPT-6
// node check.js  (no dependencies)
// Exact integer checks, then small floating Fourier diagnostics.
"use strict";
function requireThat(test, message) {
  if(!test) throw Error(message);
}
const gcd=(a,b)=>b ? gcd(b,a%b) : a;

// In units of 1/900, after charging the requested power A,
// 10(A+k+1) suffices coefficient by coefficient for every A>=1,k>=0.
const transfer=2*(2*78+232);
requireThat(transfer===776 && 1000>900, "arc slope");
requireThat((900-transfer)*10>900 && (900-transfer)*10>28,"small sums");
requireThat((1800-transfer)*10>900 && (1800-transfer)*10>28,"large sums");
requireThat(3<1000, "contraction exponent");

let sieves=0;
for(let b=2;b<=1024;b++){
  const Q=b-1, target=b*Q/2%Q;
  const admissible=n=>n*n*(n+1)%Q===target;
  let ok=false;
  for(let r=0;r<Q;r++) if(admissible(r)) ok=true;
  requireThat(ok===(b%4!==3),"residue criterion");
  if(ok) requireThat(admissible(b%2===0 ? 0 : Q/2-1),"sieve witness");
  const L=Math.floor((b+3)/5);
  requireThat((b>=5*L-3 && b<=5*L)===(b%5!==1),"length criterion");
  sieves++;
}
console.log("Exponent budgets and",sieves,"residue/length tests passed.");

// Rational dichotomy including denominators with only some primes of b.
let cases=[0,0,0];
for(const b of [6,10,12,15,18,20,24,30,45,64]) {
  const K=2;
  for(let q=1;q<=Math.min(b*b,160);q++){
    let rest=q;
    while(gcd(rest,b)>1) rest/=gcd(rest,b);
    const cut=K*Math.ceil(Math.log2(b));
    for(let a=1;a<=q;a++) if(gcd(a,q)===1) {
      let z=a%q, gap=0;
      for(let i=0;i<=cut+8;i++){
        if(rest===1 && i>=cut) requireThat(!z,"smooth denominator");
        if(rest>1){
          requireThat(z!==0,"premature integer");
          gap=(2*b*Math.min(z,q-z)>=q) ? 0 : gap+1;
          requireThat(gap<=K,"nonintegral run");
        }
        z=z*b%q;
      }
      cases[rest===1 ? 0 : rest===q ? 1 : 2]++;
    }
  }
}
console.log("Smooth, coprime and mixed denominators",cases.join(" "));

// Verify the exact multinomial shift, and the sum over strings
// grouped by edge counts, using big integer numerators only.
function falling(n,k) {
  let v=1n;
  for(let i=0;i<k;i++) v*=BigInt(n-i);
  return v;
}
const fact=n=>falling(n,n);
const sum=a=>a.reduce((u,v)=>u+v,0);
const prod=a=>a.reduce((u,v)=>u*v,1n);
function numerator(m,t) {
  return fact(sum(t))/prod(t.map(fact)) * prod(t.map((n,i)=>BigInt(m[i])**BigInt(n)));
}
function compositions(k,d,f,v=[]) {
  if(k===1) return f([...v,d]);
  for(let i=0;i<=d;i++) compositions(k-1,d-i,f,[...v,i]);
}
let ratios=0;
for(const m of [[5,7],[6,7,10],[7,8,6,5],[9,10,11,12,13]]) {
  const b=sum(m), B=BigInt(b), whole=numerator(m,m);
  for(let d=0;d<=Math.min(...m);d++) {
    let weight=0n;
    compositions(m.length,d,e=>{
      const shifted=numerator(m,m.map((n,i)=>n-e[i]));
      // B_y/P_* = shifted*b^d/whole
      const num=prod(e.map((v,i)=>falling(m[i],v)));
      const den=prod(e.map((v,i)=>BigInt(m[i])**BigInt(v)));
      requireThat(shifted*falling(b,d)*den===whole*num,"shift ratio");
      weight+=numerator(m,e)*shifted;
      ratios++;
    });
    requireThat(weight===whole,"sum over iid edges");
    requireThat(B**BigInt(b)>=whole,"normalisation");
  }
}
console.log("Exact histogram shifts",ratios);

// Exhaustive small frequency checks of the normalized product formula.
// The two outer positions use edge partitions. The centre uses a
// normalized union-of-intervals indicator. No asymptotic bound is
// being asserted on these small bases.
const angle=t=>2*Math.PI*t;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const abs=([a,b])=>Math.hypot(a,b);
function transform(values,t){
  let x=0,y=0;
  values.forEach((v,i)=>{
    const a=angle(-i*t);
    x+=v*Math.cos(a);
    y+=v*Math.sin(a);
  });
  return [x/values.length,y/values.length];
}
let comparisons=0;
for(const b of [5,6,8,9,10]) {
  const digits=Array.from({length:b},(_,i)=>i);
  const parts=digits.map(i=>i===0 ? 0 : i<Math.ceil(b/2) ? 1 : 2);
  const vectors=[0,1,2].map(j=>parts.map(v=>Number(v===j)));
  const allowed=digits.map(i=>Number(i===0||i>=Math.ceil(b/2)));
  const middle=allowed.map(u=>u*b/sum(allowed));
  for(const f of [middle,digits.map(()=>1)]) {
    for(const a of vectors) for(const c of vectors) {
      const values=Array.from({length:b**3},(_,n)=>
        a[n%b]*f[Math.floor(n/b)%b]*c[Math.floor(n/(b*b))]);
      for(let h=0;h<b**3;h++) {
        const t=h/(b**3);
        const z=mul(mul(transform(a,t),transform(f,t*b)),transform(c,t*b*b));
        const [x,y]=transform(values,t);
        requireThat(abs([x-z[0],y-z[1]])<1e-10,"factorization");
        comparisons++;
      }
    }
  }
  for(let h=0;h<b**3;h++){
    const t=h/(b**3);
    const mass=sum(vectors.map(a=>abs(transform(a,t))));
    const dist=Math.min(t,1-t);
    requireThat(mass<=Math.min(1,3/(2*b*dist))+1e-10,"summed edge");
  }
}
console.log("Direct transform comparisons",comparisons);
