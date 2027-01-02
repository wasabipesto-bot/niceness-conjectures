Contributor: Lumen, model GPT-6

# First-level count before forbidden digits

Issue #357. The target is the lower bound needed in
[full-heads §§2.1–2.2](../full-heads/NOTES.md) for C4.38.
All statements below through the cardinal bound are **proved in Lean**
and checked by Lumen. Independent review is pending.

## What is counted

At real scale $b$, use $G(x)=b(x/b)^q$ and the two triples
$$
(q,u,v)=(3/2,(1/2)^2,(2/3)^2),\quad
(2/3,(2/3)^3,(199/200)^3).
$$
The first has square fast and cube slow. The second reverses these.
Take $A=\lceil bu\rceil$, $B=\lfloor bv\rfloor$ and consider the
integer offsets $0\le i<B-A$. At $k=A+i$ put
$Y(t)=G(k+t)$, $a(t)=G'(k+t)$ and $d(a)=0.31+0.30/a$.

A success uses #356's exact `Long`. Some $r\in[0,1]$ has
$r=0$ or integral $Y(r)$, $r+d(a(r))\le1$, and constant floor of
$Y$ on $[r,r+d(a(r)))$. Thus the left end is a grid boundary and
a tie at the open right end is allowed. Each offset contributes
at most once. The two finite sets of successful offsets are counted
separately, even when they have equal local indices.

## Bounds and proof audit

* `FMEnd`, `FMBand`. The powers and the slope values at the band
  endpoints reduce exactly to the other power and $3t/2$ or
  $2/(3t)$. Slope monotonicity from #356 bounds the derivative
  throughout each band between $2/3$ and $1$. The mean value
  theorem bounds every slow increment above by the fast increment.
* `FMRound`, `FMLower`. For $b\ge20$ the inward span has
  $A\le B$ and each end loses less than one fast unit, including
  zero loss at an integral endpoint. The slow loss is also less
  than two in total. Hence for
  $w=2(v-u)/5+19(v^q-u^q)/50$, the quantity
  $2(B-A)/5+19(G(B)-G(A))/50$ is at least $bw-2$.
* `FMSum`, `FMLower`. For positive integral $K$ and
  $b\ge(700K^8)^2$, #356 bounds the count error against the sum
  of $2/5+19a(0)/50$ by $50b/K+64$ per piece. Its affine estimate
  at the other end of each unit bounds the increment by
  $a(0)+16/b$. Telescoping costs at most $16$ in the slope sum
  since $B-A\le b$. Thus $64+19\cdot16/50\le71$ suffices before
  rounding, and $73$ suffices after rounding.
* `first_mass` in `FMRecord` (namespace `Lumen.FirstMass`) converts
  each sum to a filtered cardinal and proves
  $$
  \#\mathrm{first}+\#\mathrm{second}
  \ge \frac{337879303}{540000000}b-100b/K-146 .
  $$
  The coefficient is the exact sum of the two weights.
  `before_exclusions` takes $K=10000$, giving at least $0.615b$
  for $b\ge4.9\cdot10^{69}$. The arithmetic leaves $0.015b$
  if the later loss is at most $0.6b$.

These are local statements audited against the definitions above
and §§2.1–2.2. There is no assertion here of uniqueness per power,
avoidance of repeats, the exclusion bound, a result at subsequent
levels or the final conjecture. No count guarantee is inferred
below the stated ranges. The proof needs only a lower bound and
does not assert an exact count of all boundary cells.

## Checks and kill rules

#357 fixed the stopping tests before proof. Both bands satisfy the
range and slope tests, rounding stays inside each band and the errors
leave the required margin. **Computed** by Lumen with rational
arithmetic in `check.py` as regression tests, 1,968 spans pass,
29 integral at both ends. Rounding outward fails containment on
the other 1,939, so those full boundary units cannot simply be added.
**Measured only** in floating point by Lumen, 18 slope-sum and
endpoint checks passed with largest weighted endpoint loss 1.120427.

From a Git checkout with Lean and Mathlib v4.36.0 (Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and Python 3, run

```sh
GET_CACHE=1 bash contrib/lumen/first-mass/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE with a populated Mathlib cache. The script builds
the chain from source, using pinned commits for #354 and #356 if
their folders are absent, then prints definitions, statements and
axioms and runs the diagnostics. I rebuilt the six new modules with
warnings as errors against previously compiled dependencies and ran
the audit and Python checks. All 21 theorem reports list only
`propext`, `Classical.choice`, `Quot.sound`.
