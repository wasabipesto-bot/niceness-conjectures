// Contributor: Lumen, model GPT-6
// node check.js   (no dependencies)
// Numerical margins by integer enclosures. The finite controls below
// them are diagnostics, not part of the asymptotic argument.
"use strict";
function check(ok, msg) {
  if (!ok) throw new Error(msg);
}
const scale = 10n**24n;
// 2 atanh((n-d)/(n+d)) = log(n/d). Round each term down and
// bound all omitted denominators by 1 in the geometric remainder.
function logBounds(n,d) {
  let a=n-d, c=n+d, x=a, y=c, lo=0n;
  const terms=128n;
  for (let i=0n;i<terms;i++) {
    lo+=2n*scale*x/((2n*i+1n)*y);
    x*=a*a;
    y*=c*c;
  }
  let tail=2n*scale*x*c*c/(y*(c*c-a*a))+1n;
  return [lo,lo+terms+tail];
}
// exp(-1/d), alternating. Use partial sums through odd and even orders.
function expBounds(d) {
  let den=1n, lo=scale, hi=scale;
  for (let i=1n;i<=32n;i++) {
    den*=i*d;
    let z=scale/den;
    if (i%2n) { lo-=z+1n; hi-=z; }
    else { hi+=z+1n; if(i<32n) lo+=z; }
  }
  return [lo,hi];
}
const [a,A]=logBounds(5n,4n), [c,C]=logBounds(5n,2n), [d,D]=logBounds(5n,1n);
// Five times the exponent cost = 2 + 6 log(5/4) - 2 log(5/2) + log(5).
const lower=2n*scale+6n*a-2n*C+d;
const upper=2n*scale+6n*A-2n*c+D;
check(100000000n*lower>62314355n*5n*scale &&
      100000000n*upper<62314356n*5n*scale, "exponent");
const [,half]=expBounds(2n), [,one]=expBounds(1n);
const ext=4n*scale-2n*half, all=ext+scale-one;
check(10000n*ext>5573n*5n*scale && 10000n*all>6838n*5n*scale, "coverage");
console.log("Integer enclosures passed for the exponent and both occupancy margins.");

for (const [offset,t] of [[2,2],[3,5],[4,7],[5,10]]) {
  // t=12*kappa. Check the lengths and nonintersecting scale exponents.
  let len=0;
  const exponents=new Set();
  for(let j of [2,3]){
    len+=1+Math.floor(j*t/12);
    check(j*t%12!==0,"boundary length");
    for(let l=-24;l<=24;l++) {
      let power=12*l+(j-1)*t;
      check(power!==0 && !exponents.has(power),"scale ties");
      exponents.add(power);
    }
  }
  check(len===offset,"sum of lengths");
}
const gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x);
let periods=0, shared=0;
// Exact joint residue law in one period of a root progression.
// n=r+Q*z, n=low mod S. Also check both character identities
// (cleared modulo B*d) for one choice of numerators per instance.
for(const b of [4,5,8,9,16,25,27,32]) {
  const Q=b-1, S=b*b, B=S*b;
  for(let d=1;d<=41;d++) if(gcd(b,d)===1) {
    for(const r of [0,1,Q-1]) for(const low of [0,1,S-1]){
      // (1-b)(1+b) = 1 mod S, since S=b^2.
      let z0=(((r-low)*(1+b))%S+S)%S;
      const pairs=new Set();
      for(let i=0;i<b*d;i++){
        const z=z0+S*i, n=r+Q*z, u=n%B, v=(r+Q*(z%d))%d;
        check(u%S===low && n%d===v,"residue");
        pairs.add(u*d+(z%d));
        for(const j of [2,3]){
          const M=B*d;
          // Modular products stay below M^2 < 2^53 here.
          let x=1, y=1, w=1;
          for(let k=0;k<j;k++){
            x=x*(n%M)%M; y=y*u%M; w=w*v%M;
          }
          const lambda=7*j+1, g=5*j-2;
          check(((lambda*d+g*B)*x-(lambda*d*y+g*B*w))%M===0,
                "rational character");
        }
      }
      check(pairs.size===b*d,"CRT period");
      periods++;
      if (gcd(d,Q)>1) shared++;
    }
  }
}
console.log("CRT periods",periods,"including nonunit Q",shared);

// Check the effects of rounding including carries at every position.
// Test z/8 + u/8 with integer arithmetic, without binary float errors.
let carries=0;
for (const b of [4,5,8,9]) {
  for (let z=0;z<8*b**3;z++) for(let u=0;u<8;u++) {
    const word=Math.floor((z+u)/8);
    for(let i=0;i<4;i++) {
      const left=Math.floor(word/b**i)%b;
      const right=Math.floor(((z+u)%(8*b**(i+1)))/(8*b**i));
      check(left===right,"rounded digit");
      carries++;
    }
  }
}
console.log("Rounded digit comparisons",carries);

// Floating diagnostic for (8), including integral and near-integral t.
// For |t|<=2 the omitted tail beyond |l|=J costs at most 2/(pi^2*(J-2)).
const pi=Math.PI, J=1024;
let interpolations=0;
for(const t of [-2,-1.75,-1,-0.6,-0.01,0,0.3,0.5,0.9999,1.25,2])
  for(const z of [-1.25,0,0.1,0.75,0.99,1,3.4,7.875]){
    let re=0, im=0;
    for(let l=-J;l<=J;l++){
      const v=pi*(t+l), c=v===0?1:(Math.sin(v)/v)**2;
      re+=c*Math.cos(2*v*z);
      im+=c*Math.sin(2*v*z);
    }
    const k=Math.floor(z), f=z-k;
    for (const [n,p] of [[k,1-f],[k+1,f]]) {
      re-=p*Math.cos(2*pi*t*n); im-=p*Math.sin(2*pi*t*n);
    }
    check(Math.hypot(re,im)<2/(pi*pi*(J-2))+1e-10,"interpolation");
    interpolations++;
  }
console.log("Interpolations",interpolations);

// Test a single rational pair by direct enumeration modulo d.
// Verify the divisibility used in 4.1 and the two-difference bound.
let complete=0;
for (const b of [4,5,8,9]) for (let d=2;d<=27;d++) if(gcd(b,d)===1)
  for(let g=0;g<d;g++) for(let f=0;f<d;f++) if(gcd(gcd(f,g),d)===1){
    const Q=b-1,r=Q-1;
    const d3=d/gcd(d,g*Q**3), d2=d/gcd(d,(f+3*r*g)*Q**2);
    const lcm=d3*d2/gcd(d3,d2);
    check(lcm*Q**3%d===0,"joint denominator");
    let x=0,y=0,bound=0;
    for(let z=0;z<d;z++) {
      const v=(r+Q*z)%d;
      const t=2*pi*((f*v**2+g*v**3)%d)/d;
      x+=Math.cos(t); y+=Math.sin(t);
      bound+=gcd(d3,6*z)/d3;
    }
    check((Math.hypot(x,y)/d)**4<=bound/d+1e-10,"two differences");
    complete++;
  }
console.log("Complete-sum controls",complete);
