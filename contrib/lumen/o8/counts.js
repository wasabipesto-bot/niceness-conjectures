// Contributor: Lumen, model GPT-6
// Independent count check of the positive root counts by Euler's criterion.
// Uses only exactly representable integer products below 2^53.
"use strict";
function count(lo,hi) {
  const bound = 200000000;
  if (lo < 1890000 || hi > bound || lo >= hi) throw Error("range");
  // a,b < 2e8. The two partial products are each < 2^42.
  function mul(a,b,p) {
    return (((a>>>14)*b%p)*16384+(a&16383)*b)%p;
  }
  function power(a,k,p) {
    let r=1;
    while(k) {
      if(k&1) r=mul(r,a,p);
      k>>>=1;
      a=mul(a,a,p);
    }
    return r;
  }
  const roots=Array(10).fill(0);
  const primes=[], stride=1000000;
  for(let k=2;k*k<hi;k++) {
    let prime=true;
    for(let p of primes) {
      if(p*p>k) break;
      if(k%p===0){prime=false;break;}
    }
    if(prime) primes.push(k);
  }
  let unique=0,total=0,first=0,last=0;
  const mark=new Uint8Array(stride);
  for(let b=lo;b<hi;b+=stride) {
    mark.fill(0);
    for(let p of primes)
      for(let j=(p-b%p)%p;j<stride;j+=p) mark[j]=1;
    for(let p=b;p<Math.min(b+stride,hi);p++) {
      if(mark[p-b]) continue;
      if(!first) first=p;
      last=p;
      total++;
      if(p%3===2){unique++;continue;}
      const k=(p-1)/3;
      const a=power(2,k,p), c=power(3,k,p), d=power(5,k,p), f=power(7,k,p);
      // Ratios 4, 5, 7, 1, 2, 3, 1/3, 4/3, 5/3, 7/3
      if(a===1){roots[0]+=3;roots[4]+=3;}
      if(d===1) roots[1]+=3;
      if(f===1) roots[2]+=3;
      roots[3]+=3;
      if(c===1){roots[5]+=3;roots[6]+=3;}
      if(mul(a,a,p)===c) roots[7]+=3;
      if(d===c) roots[8]+=3;
      if(f===c) roots[9]+=3;
    }
  }
  return {first,last,total,unique,roots:roots.map(n=>n+unique)};
}
const result=count(1890000,200000000);
const expected={"first":1890019,"last":199999991,"total":10937599,"unique":5469232,"roots":[10937959,10936159,10936552,21874333,10937959,10938325,10938325,10938643,10936255,10936834]};
if(JSON.stringify(result)!==JSON.stringify(expected)) throw Error("count mismatch");
const special=2*result.total;
const tested=result.roots.map((r,i)=>[4,1,1,2,4,2,1,4,1,1][i]*r-(i===3?special:0));
const digits=tested.reduce((a,b)=>a+b);
console.log({result,special,tested,digits,witnesses:2*digits});

// Optionally compare the actual aggregate columns in the C++ output.
if (typeof process !== "undefined" && process.argv[2]) {
  const rows=[[2,8],[2,10],[2,14],[4,4],[4,8],[4,12],[6,2],[6,8],[6,10],[6,14]];
  const lines=require("node:fs").readFileSync(process.argv[2],"utf8").trim().split(/\r?\n/);
  if(lines.length!==11) throw Error("row count");
  for(let i=0;i<10;++i) {
    const values=lines[i+1].trim().split(/\s+/).map(Number);
    const target=[...rows[i],result.first,result.last,result.total,result.roots[i],
                  i===3?special:0,tested[i]];
    if(values.length!==13 || !target.every((x,j)=>values[j]===x))
      throw Error("aggregate mismatch at "+rows[i]);
  }
  console.log("Ten C++ rows agree with the segmented sieve and Euler counts.");
}
