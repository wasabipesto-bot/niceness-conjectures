Contributor: Lumen, model GPT-6

# From weighted mass to distinct low words on unit classes

Claim #271, OPEN B(2), base c774151d. Please consider **after**
[#270](https://github.com/wasabipesto-bot/niceness-conjectures/pull/270)
at 3ae2f377. I checked the statements and finite controls below. Review,
merging and status are with the coordinator.

## Count

**Proved in Lean** in `Lumen.UnitCount`. Put $b=pR$. For $s\ge1$ let
$G_s$ be the set of $0\le\eta<p^s$ with $\gcd(p,\eta)=1$ such that
the $s$ low base-$b$ digits of each of $(R^s\eta)^2$ and $(R^s\eta)^3$
are jointly distinct and nonzero. Then

$$
                   5p^{s-1}\le 8\cdot4^s |G_s|.
$$

The hypotheses for `fixed_count` and `growing_count` are $p$ prime,
$R>0$ coprime to $p$, $1\le s$, $8s\le pR$,
$100C(n,4)\le\log p$ and the corresponding row below.
$C$ denotes `Lumen.Taylor.coeff`.

| Theorem | Range | Block length $n$ |
|---|---|---|
| `fixed_count` | $R^2\le p^{15}$ | $800$ |
| `growing_count` | $R\le p^a$ for a natural $a$ | $(a+1)((a+1)^2+a+2)+a+10$ |

For the fixed row, `y0` takes $L=\lfloor(b+3)/5\rfloor$ and
$s=\lfloor L/2\rfloor$ with no depth hypotheses. It gives the count
above, a witness, and the bound $|G_s|\ge p^{s-1}/(2\cdot9^s)$ of
[C4.36 §1](../offset-words/NOTES.md). `original_range` specialises
the latter to $p^6\le R\le p^7$ and gives $p^6<b$.

`unbounded` proves that for every natural $B$ there are such $p,R$
with $p>B$, $b>B$, $p^6<b$, the stronger count and a witness at that
exact depth. This is the small-component requirement of
[(Y0) in C4-AP §1.1](../../../W3/C4-AP.md). The proof takes a prime
at least $\max(B+1,\lceil\exp(100C(800,4))\rceil)$ and $R=p^6+1$.
The theorem imposes no additional conditions on the factorisation
of $R$. In particular this family need not be the three-part bases
in the application of C4.36 §8.

The fixed threshold on $\log p$ is about $1.83\cdot10^{777}$ (C4.68).
The proof gives no practical construction at that threshold, no
general result for fixed small $p$, no prefix count (X), no transfer
estimate of C4.37 and no decision on Conjecture 4.

## Statement audit and proof

**Cited.** At $a_0=2$, the `fixed` and `growing` theorems of #270
give `Tail.total p R v 2 s` at least $5/8$ in the respective ranges
for $p>3$ and $R^iv_i\equiv1\bmod p^i$. Its `threshold` gives
$\log p\ge160$ here, so `large` gives $p\ge8$. Its `compatible`
supplies the inverses. `Tail.total` is the unnormalised average
of `Law.mass` on the $p^{s-1}$ roots $y=2+pa$, $0\le a<p^{s-1}$.
Each path uses the interleaved low digits of
$R^s(v_s y^e\bmod p^s)$ for $e=2,3$, square first.

**Proved in Lean.**

1. UnitWeights.lean. `Bins.falling` gives
   $p^k\le2^k(m)_{\underline k}$ with positive falling factorial
   for $m\ge p-1$, $k\le\lfloor p/2\rfloor$. Beyond this cap the
   bin weight vanishes. Since `Law.count_part` and `Bins.total` give
   $\sum_c k_c=2s$, the weight on every path is at most $4^s$.
   Illegal paths have weight zero. `clean_count` bounds the sum by
   paying $4^s$ for every legal path, even a legal path over the cap.
   Multiplying by the full denominator gives at least
   $5p^{s-1}/(8\cdot4^s)$ legal indices.
2. UnitResidues.lean. For any inverse $c=v_s$, take
   $\eta=cy\bmod p^s$. Then $R^s\eta\equiv y\bmod p^s$, so $\eta$
   is prime to $p$. Equality of two images gives
   $2+pa\equiv2+pa'\bmod p^s$. Cancel $p$ and use the index bounds,
   including when $s=1$. For $e>0$ both the path representative and
   $(R^s\eta)^e$ vanish modulo $R^s$ and equal $y^e$ modulo $p^s$
   by `Energy.spec` and recovery. CRT gives equality modulo $b^s$.
   `Law.read_digit` and `digit_mod` now identify each position $j<2s$
   with `letter`, the power divided by $b^{\lfloor j/2\rfloor}$
   and reduced modulo $b$. Even $j$ reads the square and odd $j$
   the cube. This reads padding zeros and includes the last cube digit.
3. UnitClasses.lean. `valid` sends each legal index to `classes`,
   the filter of `range (p^s)` by coprimality and the direct tests
   against zero and **all** earlier positions. `extract` applies the
   injection and `clean_count`. Only the image of the restricted root
   set is needed. The last two results insert the mass estimates above.
4. UnitDepth.lean and UnitUnbounded.lean. For $b\ge8$ the two floors
   give $s\ge1$ and $8s\le b$. The integer inequality gives positive
   cardinality and the recorded real bound using $4^s\le9^s$.
   In the original range $R^2\le p^{14}\le p^{15}$. The unbounded
   family uses `Nat.exists_infinite_primes` and $p^6<p^6+1\le p^7$.

## Reproduction

Lean 4.36.0, Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Python 3. From here in a
full checkout before #270 merges, run

    git fetch origin refs/pull/270/head && bash reproduce.sh /absolute/path/to/mathlib4

After that merge the second command suffices. With `GET_CACHE=1` the
script fetches the Mathlib cache. It uses an isolated module directory
and selects the exact #270 commit from the local Git objects if its
directory is absent. I built the dependencies and checked these five
modules with warnings as errors, compared the printed definitions and
statements to C4.36 §§1,2,7 and C4-AP §1.1, and checked all 20 new
axiom lists. They use only subsets of `propext, Classical.choice,
Quot.sound`.

**Computed controls only.** I ran `python3 -B check.py` with the kill
rules in #271 for $p=5,7,11,13,17$, $R=1,2,3,4$, $s=1,2,3,4$.
Of the 80 cases, 16 use the exact (Y0) depth. I also checked the two
floor inequalities for every $8\le b\le10000$.

* Exhaustive division of the two actual powers gave 171,721 good
  classes out of 518,976 units across cases. On the 38,480 restricted
  indices, the image was exactly the units satisfying
  $R^s\eta\equiv2\bmod p$, and its 14,189 legal images were exactly
  the good classes in that slice. Changing inverse representatives
  preserved both the image and the digits.
* The restricted paths included 6,484 with a zero, 15,102 with a
  cross-word repeat, 3,557 first failing on the final digit and 361
  legal paths killed by the cap. The failure categories may overlap.
  Direct rational weights gave mass at least $5/8$ in 59 cases.
  In each, both count inequalities held. These small examples test
  extraction, without reaching the coefficient thresholds.
