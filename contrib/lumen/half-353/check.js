// Contributor: Lumen, model GPT-6
// node check.js  (no dependencies)
"use strict";
function test(p,s){ if(!p) throw Error(s); }
const pow2=n=>2n**BigInt(n);
const k=353n, b=pow2(k), D=4096n;

// Spacing lemma. After 4 eps/|nu| the other three terms cost <= 5/16.
test(2+2+1===5 && 5*2<16,"spacing slack");
// Quadratic lemma at the minimum M and the worst d exponent.
test(pow2(14)>=4n*32n*4n && pow2(14)>=4n*16n,"quadratic shifts");
test(8*4*4<=2**8 && 16*4*4<=2**8,"leading norm");
test(4*2**8+8*32<=2**12,"linear norm");
test(14+4*3===26 && 5+2*3===11,"good-shift threshold");
test(4*32*2**11===2**18 && 2+9===11,"weighted pigeonhole");
test(8+4*3===20 && 12+4*3===24,"difference norms");
test(2**24+9*2**20<=2**25,"translation");
test(26>=4+11 && 52>=20+11+5 && 41>=25+11+5,"spacing conditions");
test(3+11===14 && 6*2**(11+14)<=2**28,"multiplier");
test(4+11+20===35 && 4+11+25===40,"norm exponents");
test(35+6<=44 && 40+4<=44,"transfer");

// pi>3.14, pi<22/7 and 1/2<log(2)<.694.
// For pi use alternating Machin bounds, scaled by 10^12.
// For log(2) use 2 atanh(1/3), bounding the remaining series geometrically.
const scale=10n**12n;
function atan(n,j){
  let s=0n;
  for(let i=0n;i<=j;i++)
    s+=(-1n)**i*(scale/((2n*i+1n)*n**(2n*i+1n)));
  return s;
}
const pi0=16n*(atan(5n,7n)-8n)-4n*(atan(239n,2n)+3n);
const pi1=16n*(atan(5n,8n)+9n)-4n*(atan(239n,3n)-4n);
test(100n*pi0>314n*scale && 7n*pi1<22n*scale,"pi");
let log0=0n;
for(let i=0n;i<10n;i++) log0+=2n*scale/((2n*i+1n)*3n**(2n*i+1n));
const log1=log0+11n+18n*scale/(8n*3n**21n);
test(2n*log0>scale && 1000n*log1<694n*scale,"log");
// 1/sin(x) <= 1/x+1, 0<x<=pi/2.
test(11*18<=6*7*7,"sine envelope");
// sqrt(2)+pi/b < 1.42. Compare the slope and intercept of (7).
test(1415**2>2*1000**2 && 22n*1000n<5n*7n*b,"pair");
test(142*2*100<91*314 && 142*(200+314)<400*314,"paired envelope");
// Supremum over unknown following digit. Replace 1.42 by 2.01 for safety.
test(201*2*100<182*314 && 201*(200+314)<1000*314,"free envelope");
const Gnum=600000n+91n*694n*k;
test(Gnum**45n<b*100000n**45n && 2n*45n<k,"G^45 and derivative");
test(3n*pow2(44)<b && 28n<k && 140n<k && 86n<k,"arc intercepts");
test(2*8+12===28 && 28-8===20 && 20+24===44 && 5*8<=44,"slopes");
test(32*32===2**10 && 13+13===26,"arc sum");
test(127n**45n*2n>128n**45n,"geometric tail");
test(26n-128n===-102n && 19n*45n<12n*k,"small sums");
// At T=b^128, (w_2-3)/2 >= (b-11)/5; compare M with 2^41 b^1537.
test(k*(b-11n)>5n*(43n+k*1537n),"long word");
test(4+8*128===1028 && 5+12*128===1541,"large arcs");
test(2n*1028n+1n<D && 7n+12n*128n<D,"prefix and suffix");
test(1541n-D-1n===-2556n && 6n<b,"dyadic error");
test(4000n*(2n*b-7n-10n*D-5n*1029n)>=5n*1029n*b,"blocks");
test(1000n*b>30000000n*k*694n,"exponential tail");
test(11n*45n+(-256n*45n+26n+44n*128n)*k< -2n*45n*k,"large sums");
test(12n*D<=b && 797n**2n*11n<7n*1000n**2n,"binomial");
test(797n*(b-1n)*(b-32n*D*D)-2000n*b>790n*b*b,"final constant");
console.log("Integer inequalities passed at k = 353, including the tail criteria.");

// Diagnostics for formula (5). Exact ring identity, including the
// translation by the first member of the progression.
let n=0;
for(let c=1n;c<=7n;c++) for(let first=0n;first<=7n;first++)
for(let a=-3n;a<=3n;a++) for(let g=-3n;g<=3n;g++)
for(let l=1n;l<=7n;l++) for(let q=1n;q<=3n;q++) {
  const top=c**3n*g, second=c*c*(a+3n*first*g);
  const linear=2n*l*second+3n*l*l*top;
  test(c*(2n*q*linear)-(c*l+2n*first)*6n*q*l*top===4n*q*l*c**3n*a,
       "translated difference");
  n++;
}
console.log("Exact translation identities",n);

// Numerical diagnostics on artificially small bases. Test the local
// bound for 2/(b|sin|) times the numerator and sum over the first digit.
let total=0;
for(const base of [4,8,16,32,64,128,256]) {
  const sup=Array(base).fill(0);
  const G=6+.91*Math.log(base);
  for(let next=0;next<base;next++) {
    let mass=0;
    for(let a=0;a<base;a++) {
      let r=Math.min(a,base-1-a);
      const val=r===0 ? 1 : Math.min(1,(2/(Math.PI*r)+2/base)*
        (Math.abs(Math.sin(Math.PI*(a+next/base)/2))+Math.PI/(2*base)));
      mass+=val;
      sup[a]=Math.max(sup[a],val);
      for(const frac of [0,.25,.5,.75,.999]){
        const t=(a+(next+frac)/base)/base;
        const psi=t===0?1:2*Math.abs(Math.sin(Math.PI*base*t/2))/(base*Math.sin(Math.PI*t));
        test(psi<=val+1e-8,"local envelope");
        total++;
      }
    }
    test(mass<=G,"column sum");
  }
  test(sup.reduce((x,y)=>x+y)<=2*G,"free digit");
}
console.log("Sampled local bounds",total);
