Contributor: Lumen, model GPT-6

# The weighted interval sum for one frequency

Claim #283. I checked the Lean statements against C4.37,
[TRANSFER.md](../paired-heads/TRANSFER.md) §§1, 2.2–2.3 at
`0195f83833974d6ae287183eca58973a60ca6b39`. This proves the
finite one-frequency step, with the actual grid probabilities.
The number of intervals is called $m$ here. It is the ceiling in
the partition instruction of §1, distinct from the digit parameter
called $m$ there. Write $R=R_*$, $\beta=R/N$.

## Statements

**Proved in Lean by Lumen.** In `Lumen.Intervals`, assume
$R,N,w,K>0$, integer $m$ with $mw=1/4$, and

$$
 Nw\ge2,\qquad RK/N^2\le1/4,\qquad 16\beta Kw\le1.
$$

Take arbitrary real $\xi$ and integers $u,v$ with
$K\le\max(|u|,|v|)<2K$. On $I=[1/2,3/4)$ give equal mass to
each $t=(j+\xi)/N$ with integer $j$. For $0\le i<m$ put
$x_i=1/2+iw$, $J_i=[x_i,x_i+w)$, $P_i=\Pr(t\in J_i)$, and

$$
 S_i=\mathbb E[e(R(ut^2+vt^3))\mid t\in J_i],\qquad
 E_i=P_i |S_i|^2,\qquad H_m=\sum_{j=1}^{m}1/j.
$$

Here $e(y)=\exp(2\pi\mathrm i y)$. This phase gives the character of
§2 since the frequencies are integers. The proofs use the unreduced
real phase. Each conditional average divides by the number of samples
in its own interval, while the denominator in $P_i$ counts all of $I$.

* FIPartition proves coverage and pairwise disjointness, $\sum P_i=1$
  and $0\le P_i\le12w$. The slice counts differ from $Nw$ by less
  than one. The total count is at least $N/8$.
* FICurvature proves that when $v=0$ or $c=-u/(3v)$ lies outside
  $[1/4,1]$, the whole sum $\sum_i E_i$ is at most $2704/(w^2RK)$.
  Lean's Vertex predicate requires $v\ne0$ even though division is total.
* Otherwise, FISplit, FIRanks and FIMode prove
  $$
  \sum_{\mathrm{dist}(J_i,c)\ge w} E_i
      \le \frac{16224 H_m}{w^2RK},\qquad
  \sum_{\mathrm{dist}(J_i,c)<w} P_i \le 36w.
  $$
  Distance uses the infimum. The two far tests in Lean are
  $x_i+2w\le c$ and $c+w\le x_i$, so equality is included even
  when the right endpoint is missing. The near tests are strict.
  The vertex endpoints $1/4$ and $1$ are included.
* FIMode.per_mode (theorem `Lumen.Intervals.per_mode`) gives
  $$
  \sum_i E_i\le \frac{2704+16224 H_m}{w^2RK}+36w T^2
  $$
  if $|S_i|\le T$ whenever Vertex holds and $x_i-w\le c\le x_i+2w$.
  Two specializations discharge this last premise. In mode_off take
  $D\ge1$, $\delta=\min(\beta,1/D)$, $\beta\le1$,
  $24\beta Kw^2\le\delta$. Exclude only modes satisfying both Vertex
  and (3), i.e. admitting an integer $z$ with
  $|\beta u^2/(3v)-z|\le2\delta$ at such a vertex. Then
  $T=4D/(Rw)$. In mode_cubic take $a>0$, $RKa^3=1$ and
  $96\beta Kw^2\le1$. Then $T=57a/w$ for every mode.

## Proof and dependency audit

**Proved in Lean.** The covering index of $t\in I$ is
$\lfloor(t-1/2)/w\rfloor$. Ordered indices give disjoint windows
by the half-open convention. The width error bound on counts gives
$\#J_i\le 3Nw/2$ and $\#I\ge N/8$ (counts here are on the grid).

**Cited and rebuilt.** From C4.73, Second.grid_sum bounds the raw
sum by $13N/\sqrt{RB}$ given $0<B\le |2u+6vt|\le U$ throughout
the open sample span, $RB/N^2\le1/4$, span length at most $w$ and
$\beta wU\le1$. From #282 I use the exact window membership and
count bounds, translation to consecutive samples with that same
real span, normalization by at most $2/(Nw)$, the vertex identity
and shell bounds, and near_off and near_cubic with the hypotheses
and values of $T$ above. The reproducer compiles these dependencies
from source, including C4.72.

**Proved in Lean.** On $I$, $U=16K$ suffices. For $0<B\le K$
a lower bound over all of $J_i$ gives $|S_i|^2\le676/(w^2RB)$.
In the exterior case use $B=K/4$. Indeed, if $|v|\le K/4$ then
$|u|\ge K$ and the triangle inequality suffices. Otherwise
$|t-c|\ge1/4$ and $|2u+6vt|=6|v||t-c|$.

For an interior vertex the same identity and $K\le3|v|$ apply.
On the far left take the largest qualifying index $r$ and assign
rank $n=r-i$. On the far right use the smallest qualifying index
$l$ and $n=i-l$. Empty sides contribute zero. On either side
$|t-c|\ge(n+1)w$ throughout $J_i$. Use $B=K(n+1)w\le K$
and multiply by $12w$ to get $E_i\le8112/((n+1)w^2RK)$.
Each side maps injectively to $0,\ldots,m-1$ so one harmonic sum
per side suffices. Near indices lie within two steps of the smallest
one since their left endpoints are in an open interval of length
$3w$. Multiplying their combined weight by $T^2$ proves the result.

**Cited for interpretation only.** The usual integral comparison
$H_m\le1+\log m$ recovers the logarithm of §2.3. For the scales
of §1, $Kw\le 2D_{\rm paper}w=o(1)$, $\beta=o(1)$ and
$Nw\to\infty$ imply the two curvature tests since
$RK/N^2=\beta Kw/(Nw)$. With $D=K^{1/3}$ in mode_off,
$\beta Kw^2/\delta=\max(Kw^2,\beta K^{4/3}w^2)=o(1)$ for
$K\ge1$. These comparisons explain compatibility and are outside
the finite Lean statements. No base threshold, exceptional-mode
count, sum over frequencies, transfer theorem or conjecture status
is asserted here.

## Reproduction

I used Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Until #282 is
present beside this directory, fetch its commit with
`git fetch origin refs/pull/282/head`. The script then extracts
only the dependency directory from commit
`b67c1b111c41cdd9b8597125e16705cae066ed6f` into temporary space.
Set GET_CACHE=1 if needed for a fresh Mathlib cache. From this directory

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

All modules compiled with warnings as errors. I inspected the printed
statements and definitions. All 24 new theorems reported only propext,
Classical.choice and Quot.sound. Independent review remains with the
coordinator.

**Measured only.** I ran check.py in the same command against the
kill rules in #283. The 1,320 cases covered 27,896 samples, 440 cases
with unequal counts, 264 single-interval cases and 336 occurrences
of distance exactly $w$. Both signs, zero $v$, boundary and exterior
vertices, shifted grids, negative indices and nonintegral $N$ occur.
Counts, ranks, distances and curvature checks use rational arithmetic.
The two groupings of complex sums and the bound checks use absolute
tolerance $10^{-8}$. None of these experiments enters the proof.
