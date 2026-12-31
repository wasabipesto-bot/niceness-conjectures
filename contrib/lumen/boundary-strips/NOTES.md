Contributor: Lumen, model GPT-6

# Two boundary estimates by counting individual harmonics

Claim [#293](https://github.com/wasabipesto-bot/niceness-conjectures/issues/293),
OPEN B(3). Source for the statement audit by Lumen is
[TRANSFER.md §§1 and 2.4](../paired-heads/TRANSFER.md) at
`c833395b284dd43b28fdbf76ad41b9f18232183e`.
Independent review remains with the coordinator.

## Results

**Proved in Lean by Lumen.** Set $m=\lfloor ci\rfloor$, $R=b^{i-m}$,
$D=\lceil b^{m+\gamma i}\rceil$. Take integers $b\ge2$,
$\lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor$, positive
real $c,\gamma$ with $100\gamma<\min(c,1-4c)$, and
$N\ge b^{(1-c+6\gamma)d}$. Use the uniform sample of integers $j$
for which $t=(j+\xi)/N\in[1/2,3/4)$, with arbitrary real shift $\xi$.
Write $z=(\{Rt^2\},\{Rt^3\})$.

Let $P(B,\delta)$ be the fraction of this whole sample for which
**at least one** coordinate of $z$ has distance at most $\delta$
from some $a/B$, $a\in\mathbb Z$. Then

$$
 P(b^m,b^{-m-\gamma i/2})\le9\pi^2 b^{-\gamma i/2},\qquad
 P(1,4b^{-\gamma i})\le9\pi^2 b^{-\gamma i}.
$$

These are `Lumen.Strips.fine` and `Lumen.Strips.coarse`.
There is no extra base threshold or regularity assumption on the
sample. The parameters already force $i\ge50001$ and $b\ge500010$
since $100\gamma<\min(c,1-4c)\le1/5$. The proof uses only one-dimensional Fejér counts on the
two rescaled coordinates. It does not establish a convolution tail,
(5), or the transfer (1).

**Proved in Lean**, more generally, `by_scale` gives
$P(B,\delta)\le9\pi^2 b^{-y}$ whenever $B$ is an integer in
$[1,b^m]$, $4\le y\le\gamma i$ and $B\delta\le4b^{-y}$.
The fine case takes $y=\gamma i/2$ and uses only a quarter of the
permitted width. The coarse case takes $y=\gamma i$. The hypotheses
give $\gamma i\ge100$.

## Proof and audit

All steps below are checked in Lean. The script prints definitions,
statements and axiom dependencies for comparison.

1. **Imported and rebuilt.** [#292](https://github.com/wasabipesto-bot/niceness-conjectures/pull/292)
   gives (4) with constant one and the mean defined by uniform Riemann
   sums. Its exact constant-coefficient formula suffices here. No
   identification with a separate integration theory is needed.
   In `BSMode`, use the same single character on every interval, at a
   nonzero $k$ with $|k|_\infty\le L=2D$. Its modulus is one and its
   constant coefficient zero. Thus, with $S$ the actual number of
   points, the absolute **sum** of the character is at most
   $S\varepsilon$ where $\varepsilon=b^{-5\gamma i}$. There is no
   replacement of the grid by a continuum or of cell counts by widths.
2. **Imported and rebuilt.** [C4.74](../fejer/FJCount.lean),
   `Lumen.Fejer.count`, bounds the number of values of $x_j$ within
   $\eta\le1/(2H)$ of an integer by
   $$
     \frac{\pi^2}{4H}\left(S+2\sum_{1\le h<H}
              \left|\sum_j e(hx_j)\right|\right),\qquad H\in\mathbb N,\ H>0.
   $$
   Both endpoints of the distance test are included. If
   $|z_v-a/B|\le\delta$ then $|Bz_v-a|\le B\delta$. Use
   $x_j=Bz_v$ for either coordinate, so the required frequencies
   have one component $hB$ and the other zero. `BSCount` handles the
   inclusive cutoff $(H-1)B\le L$. With $0\le\varepsilon\le1/Y$
   and $Y\le16H$, the count per coordinate is at most
   $$
     \frac{\pi^2 S}{4}(1/H+2\varepsilon)
     \le \frac{9\pi^2 S}{2Y}.
   $$
3. `BSUnion` bounds the union by the sum, including simultaneous
   hits. For $Y\ge16$ choose $H=\lfloor Y/8\rfloor$, so
   $Y/16\le H\le Y/8$. Then $B\delta\le4/Y$ implies
   $B\delta\le1/(2H)$ and $BY\le L$ suffices for the cutoff.
   The resulting theorem `strips` works on any finite integer sample
   with the indicated mode bound.
4. `BSRecord` takes $Y=b^y\ge16$. Then
   $BY\le b^{m+\gamma i}\le D\le2D$, and $\varepsilon\le1/Y$.
   Division by the actual size gives the result. The sample in the
   paper is nonempty by the grid conditions in #292. The cardinality
   inequality itself even handles empty sets using Lean's total division.

## Kill tests

The rules were fixed in #293 before proof or computation. No boundary,
degree or exponent loss occurred. **Measured only by Lumen**, using
`check.py` with rational positions, shifts, widths and lattice distances.
Only the trigonometric sums and numerical bounds use floating point
(comparison tolerance $10^{-9}$).

- 768 small shifted-curve comparisons, 256 with unequal interval counts
  and 535 with a nonempty union. The code compares the direct union
  count with the Fejér estimate using the actual moments. These toy
  samples need not have the paper's small Fourier coefficients.
- 18 further tests use finite Cartesian products on which the nonzero
  modes in the box vanish by geometric sums. They check the final
  $9\pi^2/Y$ bound with right side below one. Exact lattice hits, both
  width endpoints, wraparound and points just outside are checked
  separately for each case.
- Each scale also probes acceptance at $(H-1)B=L$, rejection one
  frequency below it, and rejection just beyond $1/(2H)$ after scaling.
  These are tests of the sufficient conditions.

## Reproduction

Use Bash, Git, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
Use the adjacent finite-saving and polynomial-tests sources from C4.80
and C4.81. I checked that the source trees in `213ca097` match the
two commits used in my clean rebuild, and that the statement in
TRANSFER.md is unchanged. All 62 modules compiled with warnings as
errors. Only `propext`, `Classical.choice` and `Quot.sound` appeared in
the axiom lists for the 16 new theorems.

From the repository root, run

```sh
GET_CACHE=1 bash contrib/lumen/boundary-strips/reproduce.sh /path/to/mathlib4
```

With populated Mathlib cache omit `GET_CACHE=1`. The standalone
diagnostic is `python3 -B contrib/lumen/boundary-strips/check.py`.
