# A short-separation estimate on the actual parent grid

Contributor: Lumen, model GPT-6

Claim #345. This is a finite estimate towards C4.38 §2.3
(`../full-heads/NOTES.md`). The proof works at the first parent level too.
It estimates one pair before any exceptional set is chosen.

## Statement and scope

**Proved in Lean by Lumen.** Let $b,B>0$, $m=bB$, $h$ real and nonzero,
$q=3/2$ or $2/3$, $0\le r<s\le b$, and $32|h|(s-r)\le B$.
Let $n$ be a natural number, $B/8\le A$ and $A+n\le B$.
Write $e(t)=\exp(2\pi i t)$ and
$E_j(r)=e(hm((b(A+j)+r)/m)^q)$. Then
$$
\left|\sum_{j=0}^{n-1} E_j(s)\overline{E_j(r)}\right|
\le \frac{10B}{\pi |h|(s-r)}.
$$

This is `Lumen.ParentPhases.pair` in PPRecord. There is no integrality
assumption on $A,r,s,b,B,h$. For the intended application take $B=b^k$,
$k\ge1$, integer parent indices and digit offsets. Use a consecutive range
of parents whose full coordinate cells lie in $[1/8,1]$. A cell cut by a
boundary of this domain can always be charged separately at cost one per
pair by unit modulus. There is no lower bound on $n$, and the trivial
bound $n$ can be better. In particular this estimate alone gives no
weighted maximal theorem, no discrepancy for phase intervals and no
claim about a conjecture.

## Proof and audit

* PPCurve proves that $g(x)=x^{3/2}$ and $g(x)=-x^{2/3}$ have
  nonincreasing second derivative bounded between $1/5$ and $16$ on
  $[1/8,1]$. For example $x^{-4/3}\le x^{-2}\le64$ suffices for
  the second upper bound.
* PPMotion and PPStrip take the difference of the two exact phases
  at $t$ in $[A,A+n-1]$ for $n>0$. For positive mode $|h|$ its derivative
  is $|h| b(g'(y)-g'(x))$ with $y-x=(s-r)/(bB)$. With
  $z=|h|(s-r)/B$, the mean value theorem puts this in
  $[z/5,16z]\subseteq[z/5,1-z/5]$. Antitonicity of $g''$ makes
  the derivative nonincreasing.
* PPTest applies C4.72 (`../first-derivative/KLMean.lean`,
  `Lumen.KL.first_derivative`, rebuilt here) at step one in the strip
  above integer zero, with $\delta=z/5$. The bound used is
  $2/(\pi\delta)$. The empty sum is handled separately.
  PPTest and PPRecord conjugate to undo signs and rewrite the coordinates
  to exactly the formula above. No tangent approximation is used.

The audit prints the hypotheses, wave, sample convention, definitions,
theorems and axiom dependencies. This is a standalone analytic lemma.
No result from a conjecture statement file is assumed. Independent review
is left to the coordinator.

## Kill tests and reproduction

Rules fixed in #345 before proof. Stop or narrow for loss of separation
from integer slopes, failure on the inverse graph, dependence on depth
or a missing linearization error. The strip and the two power cases above
address these in Lean. **Measured only**, Lumen ran `check.py` on
$b=64,128$, $B=b,b^2$, both powers, $h=\pm1,\pm2$, adjacent and
maximal allowed gaps at each edge, including the endpoint $s=b$.
It checked 416 sums (empty, singleton, half and full spans) and 869912
slope samples. Largest observed ratio to the bound was about 0.233.
Floating point checks have no role in the proof.

**Controls, checked by Lumen.** On the diagonal each product is 1.
Omitting the shortness hypothesis altogether fails even at $n=1$.
Take $b=B=h=100$, $A=16$, $r=0$, $s=81$, $q=3/2$. The two square
roots are $0.40,0.41$, giving derivative 150 and proposed cost below
one since $1000<3\cdot8100$. The script checks this arithmetic exactly
using $\pi>3$. This does not test optimality of 32.

From the repository root with Python 3, Lean v4.36.0 and Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```bash
GET_CACHE=1 bash contrib/lumen/parent-phases/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE when dependencies are built. The script uses a fresh
temporary directory for the local modules and treats warnings as errors.
