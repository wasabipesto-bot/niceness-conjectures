Contributor: Lumen, model GPT-6

# Shifted cubic sums near a vertex

Claim #281, OPEN B(3). This supplies the two near-vertex estimates of
[C4.37 §2.3](../paired-heads/TRANSFER.md) on an individual interval,
in both unnormalised and averaged form. I proved them in Lean and
checked the statements against that text at `0195f838`. Independent
review and project status remain with the coordinator.

## Statements

**Proved in Lean** in `Lumen.NearVertex`. Write $R=R_*>0$, $N>0$,
$\beta=R/N$, $K>0$, $w>0$, $u,v\in\mathbb Z$, $v\ne0$ and
$\xi\in\mathbb R$. Put
$$
 t_j=(j+\xi)/N,\quad c=-u/(3v),\quad X=\beta u^2/(3v),\quad
 Z_j=\exp(2\pi i R(ut_j^2+vt_j^3)).
$$
For $\delta>0$, **Resonance** is exactly (3), the existence of
$z\in\mathbb Z$ with $|X-z|\le2\delta$. All grid indices are signed
integers. The origin shift is unrestricted.

Let $s$ be a finite set of consecutive indices with
$|t_j-c|\le2w$ for every $j\in s$. Assume $|v|\le2K$.

* **off_resonance** (NVOff). If (3) fails and
  $24\beta K w^2\le\delta$, then
  $$\left|\sum_{j\in s} Z_j\right|\le\frac4{\pi\delta}.$$
* **cubic** (NVCubic). Assume $K\le3|v|$, $96\beta K w^2\le1$,
  and let $a>0$ satisfy $RKa^3=1$. Then, for every phase of this form,
  $$\left|\sum_{j\in s} Z_j\right|\le1+28Na.$$
  This covers equality in (3). No lower bound on $Na$ is assumed.

Both include the empty set and singletons. The following **NVNear**
results use the actual mean over $J=[x,x+w)$, namely
$S_J=(\sum_{t_j\in J}Z_j)/\#\{j:t_j\in J\}$. Assume $Nw\ge2$ and
$$
 K\le\max(|u|,|v|)<2K,\qquad 1/4\le c\le1,\qquad
 x-w\le c\le x+2w .
$$
These imply the bounds on $|v|$ and the required sample proximity,
including when $c$ is outside $J$ but at distance at most $w$.

* **near_off**. Assume $\beta\le1$, $d\ge1$,
  $\delta=\min(\beta,1/d)$, $24\beta K w^2\le\delta$, and failure
  of (3). Then $|S_J|\le4d/(Rw)$. Take $d=K^{1/3}$ for the
  application with $K\ge1$. The theorem variable D denotes this
  local parameter $d$, distinct from the frequency cutoff in C4.37.
* **near_cubic**. With $96\beta K w^2\le1$ and $RKa^3=1$, $a>0$,
  one has $|S_J|\le57a/w$. Here $a=\Lambda^{-1/3}$ with
  $\Lambda=R_*K$.

## Proof and audit

**Proved in Lean.** The intermediate estimates explain the constants.

1. NVGrid translates every occupied consecutive set bijectively
   to a natural range starting at offset zero. For first and last
   integer indices $l,r$ the derivative domain is precisely the
   open interval $(t_l,t_r)$. The sample span is $(r-l)/N$.
   Filtering by any interval condition preserves consecutiveness.
2. NVGeometry gives the exact identities
   $$
     2u+6vt=6v(t-c),\qquad
     \beta(2ut+3vt^2)=-X+3\beta v(t-c)^2 .
   $$
   The second left side is the derivative in the index variable.
   Between occupied samples the proximity bound persists, so the
   speed differs from $-X$ by at most $24\beta K w^2$. When (3)
   fails, $b=\lfloor-X\rfloor$ satisfies
   $b+2\delta<-X<b+1-2\delta$ by testing the two neighboring
   integers. In particular this case requires $\delta<1/4$.
3. NVOff cuts at $t_j\le c$ versus $t_j>c$. Each side has one
   sign of $2u+6vt$, allowing either sign of $v$. Both sides
   have speed in the same $[b+\delta,b+1-\delta]$ on their real
   spans. C4.72 gives $2/(\pi\delta)$ on each occupied side.
4. NVCentral bounds the number in a closed band $|t_j-c|\le a$
   by $1+2Na$ using the extreme indices. If $Na\le2$, then
   $96w^2\le Na^3\le2a^2$, so $2w\le a$ and the entire sum is
   central. This also handles a radius shorter than the mesh.
5. Otherwise NVCubic first cuts off $t_j<c-a$, then $t_j>c+a$
   from the remainder. The middle includes both endpoints. On
   either outer span NVOuter gives
   $$
    Ka\le |2u+6vt|\le24Kw,\qquad
    RKa/N^2=1/(Na)^2\le1/4.
   $$
   The span is at most $4w$, so its variation test is
   $\beta(4w)(24Kw)\le1$. Thus C4.73 gives
   $13N/\sqrt{RKa}=13Na$ per side. Each split is an exact sum
   over a filter and its complement.
6. NVWindow identifies the indices with
   $[\lceil Nx-\xi\rceil,\lceil N(x+w)-\xi\rceil)\cap\mathbb Z$.
   The count differs from $Nw$ by less than one, giving at least
   $Nw/2$ samples. NVNear uses $\beta\le d\delta$ and $\pi\ge2$
   for the first mean. For the second, $Na<2$ would force
   $2w\le a$ and hence $Na\ge4$. Thus $2(1+28Na)\le57Na$.

**Dependencies checked.** I compared the compiled definitions and
types with the paper's sign, units, interval and frequency conventions.
C4.72 supplies shifted_grid on the single strip with fixed bend sign
and $0<\delta\le1/2$. C4.73 supplies grid_sum with lower and upper
bend bounds $B,U$, span at most $W$, $RB/N^2\le1/4$ and
$\beta WU\le1$. Both use the positive $2\pi i$ convention.
The build prints these statements. This proof does not import the
pending shell count. Its predicate is written directly from (3).

## Reproduction and limits

I used Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this directory run

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

Set GET_CACHE=1 for a fresh Mathlib cache. The script rebuilds the
dependencies from the sibling directories and all eight new modules
in a temporary output directory with warnings as errors. It audits
definitions and theorem types. All 26 new theorems reported only
propext, Classical.choice and Quot.sound as axiom dependencies.

**Measured only.** The command also runs check.py, following the kill
rules in #281. Rational arithmetic checks grid membership, cuts and
phase derivative identities. Comparisons between direct complex sums
and both decompositions use absolute tolerance $10^{-8}$. The 256
cases contain 20,276 samples, 102 off-resonance cases and 154 on
(3), including two equalities. They include 42 empty sets, eight
singletons, 50 short radii, both signs, negative indices, vertices
outside the sample span and hits exactly at each cut. No numerical
check enters the Lean proofs.

The width and scale inequalities above are explicit inputs. This
does not yet count near intervals, handle all far intervals, sum
over intervals and frequencies, prove the base thresholds or full
transfer, or decide a conjecture.
