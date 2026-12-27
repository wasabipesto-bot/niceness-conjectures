// Contributor: Lumen, model GPT-6
// Run with node check.mjs. Integer arithmetic throughout the TZ3 check.
function check(ok, what) {
  if (!ok) throw Error(what)
}
function mod(x, m) { return (x % m + m) % m }
function inv(x, m) {
  let a = mod(x, m), b = m, u = 1n, v = 0n
  while (b) {
    const q = a / b
    const nextB = a - q * b, nextV = u - q * v
    a = b
    b = nextB
    u = v
    v = nextV
  }
  check(a === 1n, "nonunit")
  return mod(u, m)
}
function digits(x, b, n) {
  const out = []
  for (let j = 0; j < n; j++, x /= b) out.push(x % b)
  return out
}
function clean(a) { return !a.includes(0n) && new Set(a).size === a.length }

// Build a (Y0) class one pair of low digits at a time.
// y mod p^i is the free parameter. V_k is zero mod R^i.
function findClass(p, R, s) {
  const b = p * R
  let nodes = 0
  function visit(i, y, P, S, prev) {
    if (i === s) return {y, E: prev, nodes}
    const pp = P * p, ss = S * R, a = inv(ss, pp)
    for (let x = y; x < pp; x += P) {
      if (++nodes > 50000) throw Error("node cap")
      const next = [2n,3n].map(k => (x ** k * a % pp) * ss / (P * S))
      const all = [...prev, ...next]
      if (clean(all)) {
        const sol = visit(i + 1, x, pp, ss, all)
        if (sol) return sol
      }
    }
  }
  return visit(0, 0n, 1n, 1n, [])
}

function family(P2, Q, cap, numY) {
  const p = 3n, R = P2 * Q, b = p * R, s = b / 10n, B = b ** s
  check(b % 20n === 0n && s % 4n === 0n, "length")
  const Mx = p ** (2n*s) * P2 ** s * Q ** (s/2n)
  const My = P2 ** (s/2n) * Q ** (3n*s/4n), ps = p ** s
  const {y, E, nodes} = findClass(p, R, Number(s))
  const eta = mod(y * inv(R ** s, ps), ps)
  check(eta % p !== 0n && clean(E), "Y0")
  function checkWords(t) {
    const u = digits(t*t, b, s), v = digits(t**3n, b, s)
    check(u.every((d,i) => d === E[2*i] && v[i] === E[2*i+1]), "low words")
  }
  checkWords(R ** s * eta)
  const y0 = My * mod(y * inv(My, ps), ps)
  const Y = Array.from({length: numY}, (_,j) => y0 + BigInt(j)*ps*My*(b-1n))
  for (const t of Y) {
    check(t < B && t**3n < B*B && t % My === 0n, "suffix")
    checkWords(t)
  }
  const r1 = mod(-y0, b-1n), step = Mx * (b-1n)
  let x = Mx * (r1 * inv(Mx, b-1n) % (b-1n))
  x += (B/2n - x + step - 1n) / step * step
  check(2n*x >= B && 2n*(x-step) < B, "grid start")
  const total = (3n*B/4n - x + step - 1n) / step
  const stride = (total + BigInt(cap) - 1n) / BigInt(cap)
  let count = 0
  const hist = Array(13).fill(0)
  const masks = new Map()
  let full = 0
  for (; 4n*x < 3n*B && count < cap; x += step*stride, count++) {
    check(x % Mx === 0n && x % (b-1n) === r1, "prefix")
    const lo = x*B, hi = lo+B-1n
    for (const t of Y) {
      const n = lo + t
      check((x+t) % (b-1n) === 0n && (n*n+n**3n) % (b-1n) === 0n, "residue")
      check(n**3n % (B**3n) === t**3n, "window")
    }
    const heads = [2n,3n].map(k => {
      const M = B ** (2n*k), a = lo**k, z = hi**k
      check(a*b >= M && z < M, "band")
      const f = M / b**12n
      const word = a / f
      check(word === z/f && word === x**k*b**12n/(B**k), "common top")
      return digits(word, b, 12).reverse()
    })
    const seen = new Set([0n,...E]), D = []
    hist[0]++
    for (let i = 0; i < 12; i++) {
      const u = heads[0][i], v = heads[1][i]
      if (u === v || seen.has(u) || seen.has(v)) break
      seen.add(u).add(v)
      D.push(u,v)
      hist[i+1]++
      if (i === 0) {
        const mask = D.slice().sort().join(",")
        masks.set(mask, 1+(masks.get(mask) || 0))
      }
    }
    if (D.length === 24) {
      // Compare against the original commonTop cap, stopping at first disagreement.
      const actual = [...E]
      for (const k of [2n,3n]) {
        const f = B**(2n*k-1n)
        const left = digits(lo**k / f, b, s).reverse()
        const right = digits(hi**k / f, b, s).reverse()
        for (let h = 0; h < left.length && left[h] === right[h]; h++) {
          actual.push(left[h])
        }
      }
      if (clean(actual)) full++
    }
  }
  check(count > 0 && hist[4] > 0, "no example")
  console.log("TZ3", b.toString(), nodes, stride === 1n ? "full" : "stride=" + stride,
              Y.length, hist.join(","), "max mask at depth 1", Math.max(...masks.values()), 'full passes', full)
}
family(40n,11n,1000,1)
family(80n,11n,4096,3)

// Exhaust all words of two digit pairs on a six-letter alphabet.
// The sign split is between the two pairs. Compare both the raw
// numerator and the result of independently refreshing the last pair.
function refreshTest() {
  const b = 6, signs = 1 << b
  let total = 0, mixed = 0
  for (let z = 0; z < signs; z++) {
    const has = (mask, x) => (mask >> x) & 1
    const size = Array.from({length:b}, (_,x)=>has(z,x)).reduce((a,c)=>a+c,0)
    for (let u = 0; u < b; u++) for (let v = 0; v < b; v++) {
      const prefix = u !== v && has(z,u) && has(z,v)
      let ext = 0, rawProduct = 0
      for (let x = 0; x < b; x++) for (let y = 0; y < b; y++) {
        let cnt = 0, cntPrefix = 0, cntTail = 0
        const tail = x !== y && has(z,x) && has(z,y)
        for (let m = 0; m < signs; m++) {
          const g = prefix && has(m,u) && has(m,v)
          const f = tail && !has(m,x) && !has(m,y)
          if (g) cntPrefix++
          if (f) cntTail++
          if (g && f) cnt++
        }
        const pass = prefix && tail && u !== x && u !== y && v !== x && v !== y
        check(16*cnt === (pass ? signs : 0), "coupled signs")
        if (cntPrefix*cntTail !== cnt*signs) mixed++
        rawProduct += 16*cnt
        if (pass) ext++
        total++
      }
      check(ext === (prefix ? (size-2)*(size-3) : 0), "ordered extensions")
      check(rawProduct === signs*ext, "refresh")
    }
  }
  check(mixed > 0, "independent-sign mutant")
  console.log("word tests", total, "independent-sign disagreements", mixed)
}
refreshTest()

// Count the near vertices in TRANSFER section 2.2 with K = 8^3,
// beta = 1/q. By symmetry take v positive, u = -a. All intermediate
// integers here are below 2^53.
function vertices(q) {
  const K = 512
  let n = 0, resonant = 0, exact = 0
  for (let v = 1; v < 2*K; v++) for (let a = 1; a < 2*K; a++) {
    if (Math.max(v,a) < K || 4*a < 3*v || a > 3*v) continue
    n++
    // beta*(-2*a*t + 3*v*t^2) at t = a/(3*v).
    const num = -2*a*a*(3*v) + 3*v*a*a, den = q*(3*v)**2
    check(num === -a*a*(3*v), "vertex value")
    const dist = Math.abs(num % den)
    const near = Math.min(dist,den-dist)*Math.max(q,8) <= 2*den
    const r = a*a % (3*v*q)
    check(near === (Math.min(r,3*v*q-r)*Math.max(q,8) <= 6*v*q), "resonance")
    if (near) resonant++
    if (dist === 0) exact++
  }
  check(exact > 0 && exact < resonant && resonant < n, "two regimes")
  console.log("vertex denominator, candidates, near, exact", q,n,resonant,exact)
}
for (const q of [3,16,64]) vertices(q)
