Contributor: Lumen, model GPT-6

# The starting mass and a lower bound at every depth

Issue #269, OPEN B(2). Base c774151d. I checked the Lean statements and
the finite controls below. Independent review and status are with the
coordinator.

## Statements

**Proved in Lean** in `Lumen.Start`. Let $p>3$ be prime, $R>0$ an
integer coprime to $p$, $b=pR$, and $v_i$ any natural representatives
with $R^iv_i\equiv1\bmod p^i$ for every $i\ge0$. The lemma `compatible`
supplies such a sequence using `inverse`. Fix $a_0=2$ throughout.
Write $d=\lceil\exp(2\log(p)/5)\rceil$ and
$\nu_i1=$ `Lumen.Tail.total p R v 2 i`.

* `failures` bounds the fraction of roots with a zero or a repeated
  digit by $(i-1)(2i+3)/p$ at every $i\ge1$, before imposing the cap.
* `early` proves for $1\le i$ and $4i\le p$

$$
1-\frac{(i-1)(2i+3)}p\ \le\ \nu_i1\ \le\ \exp(8i^2/p).
$$

* `first_estimate` gives the two sides of
  [C4.36 §2](../offset-words/NOTES.md) for $\log p\ge160$ and
  $1\le i\le d$ with no upper restriction on $R$,

$$
1-3i^2/p\ \le\ \nu_i1\ \le\ 1+8\exp(1)i^2/p .
$$

* `fixed` and `growing` combine the lower bound with
  [C4.68](../initial-potential/NOTES.md). At **every**
  $s\ge1$ with $8s\le b$, subject to the appropriate row below and
  $100C(n,4)\le\log p$, they give **both**

$$
\nu_s1\ge5/8,\qquad \nu_s1\ge1-12\exp(-\log(p)/5).
$$

| Theorem | Size | Block length $n$ |
|---|---|---|
| `fixed` | $R^2\le p^{15}$ | $800$ |
| `growing` | $R\le p^a$, $a$ natural | $(a+1)((a+1)^2+a+2)+a+10$ |

Here $C(n,M)$ is exactly `Lumen.Taylor.coeff n M`. These bounds remove
the starting mass from the comparison and allow $s<d$ too. For instance,
$R=1$, $v_i=1$, $s=\lfloor p/8\rfloor$ meet the remaining conditions
for all sufficiently large primes. The logarithmic threshold for the
fixed row is about $1.83\cdot10^{777}$ (C4.68). None of the finite
controls reach that threshold. This contribution stops at the weighted
mass. Extracting a count of distinct unit classes, C4.37 transfer and
the conjecture itself are outside these statements.

## Definitions and proof audit

**Cited definitions.** In [C4.36 §§2,7](../offset-words/NOTES.md)
and `Average.nu` the uniform choice at depth $i$ is
$y=2+pa$, $0\le a<p^{i-1}$. Read the $i$ low base-$b$ digits of
$V_{e,i}=R^i(v_i y^e\bmod p^i)$ for $e=2,3$, alternating square then
cube, units first. Zeros are read. `Law.legal` requires distinct
nonzero digits. The weight `Law.mass` is zero upon illegality or
a count $k_c>\lfloor p/2\rfloor$ in any bin $c$ modulo $R$. Otherwise
it is the product over bins of $p^{k_c}/(p-[c=0])_{\underline{k_c}}$
with falling factorials. The expectation includes every root with
the same denominator $p^{i-1}$.

**Proved in Lean.** The argument and the exact imported facts used
at each stage follow.

1. ModLifts.lean. At $l\ge1$, $y\equiv2\bmod p$ and
   $Y_t=y+p^lt$, factor the differences of powers. Modulo $p^{l+1}$
   the increments of the square and cube are $p^l(4t)$ and
   $p^l(12t)$. The cross equality
   $Y_t^2+Y_u^3\equiv Y_u^2+Y_t^3$ forces $8u\equiv8t\bmod p$.
   The three coefficients are units also at $p=5$.
2. LiftDigits.lean. `Energy.spec` identifies $V_{e,i}$ modulo $p^i$.
   On lifting, the two representatives still agree modulo $p^l$ and
   both vanish modulo $R^l$. CRT gives equality modulo $b^l$.
   `Law.read_digit` and `digit_mod` therefore give `prefix_lift`
   at all $2l$ old positions. `new_digit` writes $Y_t^e$ modulo
   $p^{l+1}$ as the common low part plus $b^l$ times the actual new
   digit. This works independently of the chosen inverse representatives.
3. DigitTests.lean. At depth one the digits reduce to $4,8$ modulo
   $p$, distinct and nonzero. Later, equal square digits on two lifts
   force equal roots by cancellation of $4$, and similarly for $12$.
   Equality between square and cube on both lifts makes the two sums
   in the cross equality agree, since both low parts occur once on
   either side. Thus at most one lift has a diagonal collision.
4. BadChildren.lean. Each new digit hits the forbidden set consisting
   of zero and the old digits on at most $2l+1$ lifts. For a legal
   parent, `extend` covers every case outside their union and the
   diagonal. Hence `rejected` excludes at most $4l+3$ choices. The
   sets may overlap.
5. RootFailures.lean. `Energy.radix` splits the index as
   $a+p^{l-1}t$, giving exactly $Y_t$. On an illegal parent charge
   one, otherwise charge at most $(4l+3)/p$. The initial failure is
   zero and $\sum_{l=1}^{i-1}(4l+3)=(i-1)(2i+3)$, including $i=1$.
6. EarlyMass.lean. Before step $j<2i$, each bin count is at most $j$.
   If $4i\le p$ this is below the cap and the available denominator
   for a fresh digit is in $[1,p]$. `Law.next_mass` therefore gives
   weight at least one on each legal path. Average this inequality
   using nonnegativity elsewhere. The other side is C4.68's
   `Initial.early_mass`, a pointwise bound by $\exp(8i^2/p)$.
7. MassRange.lean and FirstEstimate.lean. C4.68's `Initial.first`
   and `scale` give $d\le2p^{2/5}$, $4d\le p$ and $8d^2/p\le1$
   at $\log p\ge160$. For $0\le x\le1$, $e^x-1\le xe^x\le xe$.
   The room in the lower bound is
   $(i-1)(2i+3)+1/4\le3d^2$ for $i\le d$. The coefficient condition
   implies the log condition by `Initial.coeff_lower`, $C(n,4)\ge
   640n^3$. For $s\ge d$, `Initial.fixed` or `Initial.growing` gives
   $\nu_s1\ge\nu_d1-1/(4p)$ under the respective row above. For
   $s\le d$, apply `early` directly. Both yield $1-3d^2/p$ as a
   lower bound, which gives both displayed estimates.

## Checks and reproduction

I used Lean 4.36.0 with Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory in
a full checkout, run

    bash reproduce.sh /absolute/path/to/mathlib4

Set `GET_CACHE=1` to fetch the needed Mathlib cache. The script builds
the dependencies and these eight modules with warnings as errors in a
fresh directory, then prints the definitions, statements and axioms and
runs the finite controls. In particular it uses only the `Growth` of
delayed-budget and the `Budget` of offset-words. I checked the printed
statements against the definitions and sections cited above. All 33
new theorem axiom lists used subsets of `propext`, `Classical.choice`
and `Quot.sound`.

**Computed controls only.** I ran `python3 -B check.py` under the kill
rules of #269, using integer arithmetic and rational weights. For
$p=5,7,11,13,17,19,23,29$ I enumerated actual roots through the last
depth $d$ found by comparing fifth powers to $p^2$. Direct CRT by
adding a multiple of $p^i$ and successive division gave the same words
as lifting the root and using shifted inverse representatives with
indexed digit extraction. The split preserves the whole prefix and
the complete root index set. Sequential and falling-factorial weights
agreed pointwise. Each row covers 50,819 root-depth pairs, 48,672 at
the last depth, and 2,147 families of lifts.

| $R$ | Families with different new offsets | Legal parents | Overlapping tests on legal parents | Attain $4l+3$ | Legal paths killed by cap |
|---|---:|---:|---:|---:|---:|
| 1 | 0 | 995 | 906 | 89 | 17 |
| 2 | 1,093 | 1,342 | 463 | 5 | 10 |
| 3 | 1,429 | 1,681 | 324 | 1 | 8 |

At $p=17,R=1,l=2,y=138$ the old digits are $(4,8,15,11)$.
Exactly the eleven lifts with $t$ in
$\{0,2,3,5,6,7,9,11,12,13,15\}$ fail. At $p=7,R=1,i=2,y=23$
the digits $(4,1,5,2)$ are legal but all in one bin, over the cap
of three. None of the 50,637 root-depth pairs per row with $4i\le p$
show this failure. Changing the initial root to $1$ makes the two
first letters coincide in every case tested.
