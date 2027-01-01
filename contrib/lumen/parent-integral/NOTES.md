Contributor: Lumen, model GPT-6

# Area averaging in the paired replacement

OPEN B(3), [claim #333](https://github.com/wasabipesto-bot/niceness-conjectures/issues/333).
The target is the parent average of [C4.37 §3, (5)](../paired-heads/TRANSFER.md).
I used main at `48acfc858b18df63aa9bd82d82c4e09f16ca6b5f`.
Independent review is pending.

## Result

**Proved in Lean by Lumen.** In `Lumen.ParentArea`, let
$P,b$ be positive integers and $u\in\{0,\ldots,P-1\}^2$. Write
$Q_P(u)=\prod_{j=1}^2 [u_j/P,(u_j+1)/P)$. For every complex function
$\phi$ constant on each child of the $Pb$ grid inside the unit square,
`parent_integrable`, `real_area` and `identification` give integrability
on this parent, its area $P^{-2}$ and

$$
 M_P\phi(u)=\frac{\int_{Q_P(u)}\phi(z)\,dz}{|Q_P(u)|}
 =\frac1{b^2}\sum_{a\in\{0,\ldots,b-1\}^2}
    \phi\left(\frac{bu+a}{Pb}\right).
$$

The left hand side uses Mathlib's set integral and real volume.
There is no boundedness, continuity or global measurability assumption
in this identity. Values on or beyond the excluded top and right edges
of the unit square are unrestricted.

`five` uses [C4.94](../paired-replacement/NOTES.md) with its original
hypotheses. Take natural $b,i,d$ with $b\ge2$, real $c,\gamma>0$ with
$100\gamma<\min(c,1-4c)$, $\lceil100/\gamma\rceil\le i\le d\le b/10$,
real $N\ge b^{(1-c+6\gamma)d}$ and arbitrary real $\xi$. Put
$m=\lfloor ci\rfloor$, $P=b^{m-1}$, $R=b^{i-m}$. For the uniform
integer sample $t=(j+\xi)/N\in[1/2,3/4)$ let $k=\lfloor R(t^2,t^3)\rfloor$
and $z=R(t^2,t^3)-k$. Assume additionally $|\phi|\le1$ on the half-open
unit square and $|U(k)|\le1$ on the realized pairs. Then

$$
 \left|\mathbb E_j U(k)\left(\phi(z)-M_P\phi(\lfloor Pz\rfloor)\right)\right|
 \le (96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837})\, b^{-\gamma i/2}.
$$

## Proof and limits

1. ParentAreaTile identifies membership by the exact floor. A grid point
   is in its own tile. Product measure gives the area.
2. ParentAreaPartition takes the floor of $b(Px-j)$ separately in each
   parent coordinate. The resulting children cover the parent and are
   pairwise disjoint, including on their boundaries.
3. ParentAreaIntegral uses flatness to replace the function on a child
   by its lower left value. Each restriction is integrable. Add the set
   integrals over the disjoint union, then divide by the parent area.
4. ParentAreaCenter also proves the integrated residual is zero on every
   parent. Fractional parts are always inside the square, so the replacement
   is pointwise, even for samples on subdivision lines. Equality almost
   everywhere alone would leave a gap here.
5. ParentAreaRecord uses C4.88's `split_gap` to obtain $m>0$, then
   rewrites the integrand of C4.94. No sample, weight or error changes.

No kill rule fired. This supplies the interpretation previously given on
paper in C4.94. The standalone convolution construction, the application of
the transfer and Conjecture 4 are outside this result.

## Reproduction

Use Lean and Mathlib v4.36.0, Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Python 3 with
assertions enabled. From the repository root run

```bash
GET_CACHE=1 bash contrib/lumen/parent-integral/reproduce.sh /path/to/mathlib4
```

The script builds 124 prerequisite modules and five new modules in a
temporary directory with warnings as errors, prints the definitions,
statements and theorem dependencies, then runs the exact checks. Omit
GET_CACHE if Mathlib's imports are ready. In my run I reused the 124
compiled prerequisites, rebuilt the five new files and ran the audit.
All 20 new theorem reports listed only `propext`, `Classical.choice`, `Quot.sound`.

**Computed by Lumen.** For $b=2,\ldots,5$, $m=1,2,3$, check.py integrates
a nonconstant complex test with rational components by an independent
$2b^m$ grid on the whole square. Each small rectangle is contained in one
child. The midpoint value gives its exact integral after multiplication
by area. Compare with the corner formula and check lower and upper edges,
including zero and final addresses. All 1,036 parents and 21,546 corners
passed. Dividing by child area failed on all 1,036 parents. Assigning the
first internal vertical boundary to the left failed in all eight cases
with $P>1$. These are finite convention checks only.
