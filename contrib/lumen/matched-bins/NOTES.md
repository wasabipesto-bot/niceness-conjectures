Contributor: Lumen, model GPT-6

# All bins after a match, and the joint probability in D6

Issue #253, OPEN A2, based on 15f43b7c. I wrote the proof and checks
and audited the Lean statements against the sources below. Independent
review is pending. Write S for [C4.44](../low-sampler/NOTES.md), P for
[C4.43](../prefix-sampler/NOTES.md), and D for [C4.55 §3](../../../W3/C4-FW.md)
with its corrections ([A](../../../W3/C4-FW-REFEREE-A.md),
[B](../../../W3/C4-FW-REFEREE-B.md)).

## 1. Joint statement

**Written deduction conditional on the inputs in §§3–5.** Use S(1).
Here $p>5$ is prime, $p\nmid Q$, $b=pQ=10s$, $B=b^s$,
$p^6\le Q\le p^A$, $7\le A=O((\log\log p)^{1/10})$ integral,
and $t=\log_p Q\to\infty$. Take $d\le\lfloor b/100\rfloor$
markers. Let $\delta$ be the least nonnegative integer satisfying
$Q^\delta p^{3\delta}\ge bp^{2s}$ and let $M=p^{2s}Q^{2\delta}$.
Take the actual D trials, retaining even the initial random-residue
check of S. For any fixed pair of support labels $U,V$, for all
sufficiently large parameters, my lower bound over public and private
draws together is

$$
 \Pr[\mathrm{PRE}(U),\mathrm{SUF}^+(V)\text{ both succeed}]
 \ \ge\
 \frac{(3/100)^{3\delta}}{4(b-1)}
 \exp[-C_1 F-C_2 G],
 \tag{1}
$$

where $C_1,C_2$ are uniform constants from the cited estimates,
logs without a base are natural, and

$$
\begin{aligned}
 F&=b p^{-1/10}+Q+b p^{-1/20}+(b p^{-1/40}+1)\log b,\\
 G&=b^{3/4}+1+2s\log_b p+2\delta\log_b Q
        +b p^{-1/40}+b p^{-1/80}\log b .
\end{aligned}
$$

Thus a single upper bound on the negative log of the guaranteed
probability is $C_1F+C_2G+3\delta\log(100/3)+\log(4(b-1))=o(b)$.
Indeed $\delta\le 2s/(t+3)+2$, $Q/b=1/p$, $\log_b p=1/(1+t)$
and $\log b\le (A+1)\log p=o(p^{1/80})$. The factor 4 pays for
the intersection of good seed events and the bounded-rank implementation.
The constants and the starting point of the cited estimates are
ineffective here. The output equivalence is in §5. This gives no
guarantee for fixed public data and no unconditional decision of C4.

## 2. Exact conditioning and simultaneous bin concentration

Fix one good completed root of S §4. Its ordered list $E$ consists
of $m=2s=b/5$ distinct nonzero letters. Also use $E$ for its set,
$C=([0,b)\cap\mathbb Z)\setminus E$ for the exterior (including zero),
$z=\lfloor 3b/4\rfloor$, $l=b-z-d$ and $a=|V|$. The random
permutation assigns ordered markers, $Z$ of size $z$ and $T$ of size
$l$. The independent schedule marks $a$ of the $m$ slots uniformly.

**Written counting proof of the sample hypotheses.** For any schedule
the images of the ordered letters under the inverse permutation are
a uniform injection into the $b$ positions. There are $a!$ ways to
fill the requested marker positions, then $(l)_{m-a}$ ways to place
the others in the $T$ positions, using falling factorials. Thus

$$
 \pi=\Pr[\text{match}]=a!(l)_{m-a}/(b)_m .
$$

Condition on this event. The schedule remains uniform. For each
compatible injection there is a uniform bijection of $C$ to the
remaining positions. The $k=l-m+a$ remaining $T$ positions give a
uniform $k$-subset $W=T\setminus E$ of $C$, even conditional on
the schedule and injection. Each subset has exactly $k!(|C|-k)!$
bijections. The other $|C|-k$ positions give its complement.
For either sample, after requiring any set $D_0$ of letters to be
included, swapping two exterior letters outside $D_0$ interchanges
the two counts for adjoining them to $D_0$. This proves the precise
`Sample.exchange` used below, including zero counts and $a=0$.
The sample space can keep all the permutation multiplicities.

**Proved in Lean under the displayed finite hypotheses.** All names
below are in `Lumen.Matched`. For $b\ge1000$, `density_bounds` gives
$50|C|\le1000k\le64|C|$ including the rounding of $z$ and all
$0\le a\le d$. In fact $.04b\le k\le .05b+1$.
For each residue class $J$ modulo $Q$ in the alphabet, let $D_J=J\cap C$.
The S(3) single-bin test at $s$ has weight one, center $.8$ and
observed fraction $|J\cap S_s|/p$, with $S_s=C\setminus\{0\}$.
For $p\ge1000$ and $\epsilon=p^{-1/10}\le.001$,
`typical_of_test` gives
$798p\le1000|D_J|\le802p$. The condition $\epsilon\le.001$
alone is ensured by $p\ge10^{30}$. It suffices to have the stated
single-bin accuracy, regardless of how obtained.

Here is the counting argument behind `Exposure.lean` and `Counting.lean`.
Write $N(D_0)$ for the number of outcomes containing $D_0$ in a
sample of size $k'$ from $C$. For $x\in C\setminus D_0$ one has

$$
 (|C|-|D_0|)\,N(D_0\cup\{x\})
       = N(D_0)\max(0,k'-|D_0|).
$$

Sum over the new letters and count instead by outcomes (`incidences`,
`next_letter`). Thus if $1000k'\le r|C|$, $r\le1000$, the count on
extension is at most $rN(D_0)/1000$ (`extension`).

Let $D_J$ have size $n$, and consider an event where the sample has
at least $(c+1000j)/1000$ hits in $D_J$, with $c>0$ integral.
For $j$ successive exposures within $D_J$, after fewer than $j$
letters, each such outcome still offers at least $c/1000$ choices.
Summing the extension bound over the at most $n$ choices gives
a factor at most $rn/1000$ for all outcomes. Hence when
$200rn\le199c$, the event has fraction at most $(199/200)^j$.
Formally `expose` proves this by induction on remaining exposures
starting at any $D_0\subseteq D_J$, with the hit threshold increased
by $|D_0|$. `tail` starts at the empty set. All inequalities are
cross-multiplied, so empty branches need no conditioning.

Take $j=\lfloor p/1000\rfloor$ and $X=|D_J\cap W|$.

* If $1000X>56p$, use the sample $W$, $r=64$, $c=55p$.
* If $1000X<30p$, the complement has more than $.768p$ hits.
  Use $r=950$, $c=767p$.

In both cases $n\le.802p$ gives the required gap. Union over the
two tails and all $Q$ bins (`one_bin` and `all_bins`) gives

$$
 \Pr[\exists J:\ X\notin[.03p,.056p]\mid\text{match, fixed good root}]
 \le 2Q(199/200)^{\lfloor p/1000\rfloor}=o(1).
 \tag{2}
$$

This uses $\log Q=o(p)$ and is uniform in the root and labels.
Outside the exceptional event, every bin contains at least
$\lceil .03p\rceil$ letters of $T\setminus E$ and at most $.26p$
letters of $T$, since $|J\setminus C|\le.202p$ (`margins`).
In particular the public $.4p$ check passes. No further union over
positions, branches or roots is required. The alphabet in each
successive bin is covered even when the bin depends on prior choices.

## 3. What remains of the low-word cost

**Cited from S §§3–6, written use here.** Let $N_0=p^{s-1}$,
$D_m=(b)_m/b^m$. Use the good-root lower bound S(6),
$N_0D_m\exp[-O(b\epsilon+Q)]$. For each such root, conditional
on a match, use the other three simultaneous estimates of S §5.
These are the line upper bounds for all four choices of slot types,
the remaining-type counts at all depths, and the upper bounds
$L(Z)\le(z/b)^3w+O(\epsilon)$ for all the prefix triple tests
of mass $w$. They hold with conditional probability $1-o(1)$
uniformly. Only the last of these is needed for suitability of $Z$.

Intersect those events with (2)'s good event **under this same
conditioning**. By a union bound, for each good root at least
$\pi/2$ of the original permutation/schedule seeds meet them and
match, eventually. No uniformity over all roots of a single
permutation is being assumed. On each counted seed use S(9) with
$\xi=\epsilon^{1/4}$ to bound the product $q$ of actual proposal
fractions from above by

$$
 \pi D_m\exp[O(b\epsilon^{1/2}+(b\xi+1)\log b)].
$$

The probability of that root for this seed is $1/(N_0q)$ before
the residue check. Distinct terminal roots give disjoint paths at
a fixed seed. Summing the lower bounds over roots and averaging
over seeds gives at least $\exp(-C_1F)/2$, with the factors
$\pi,D_m,N_0$ cancelling. The trial actually checks the old residue
against an independent uniform $r\bmod(b-1)$. Restrict to agreement
at additional cost $1/(b-1)$. The later correction preserves the
target residue, so there is only one such cost. This proves a lower
bound for the mass of the specific counted outcomes. It would be
incorrect to use the probability of a bare match in its place.

## 4. Grid size and the uniform prefix input

**Finite threshold, inequality proved in Lean.** For public shift $H\bmod M$,
the two constraints $x\equiv H\bmod M$ and $x\equiv-r\bmod(b-1)$
give a grid $x/B=(j+\alpha)/N$ with $0\le\alpha<1$ and
$N=B/((b-1)M)$ by CRT. Both $p$ and $Q$ are units modulo $b-1$.
The projection in P §3 needs $N\ge b^{.7606s}$.
For $s\ge700$ and $Q\ge p^{23}$ this follows already from the
least split with $0<\delta$, $3\delta\le s$. The latter conditions
follow here from $bp^{2s}>1$ and the bound in §1.

* `saving` uses $p^{24}\le b$ and
  $p^{2(s-\delta)}\le b^\delta$ by the fit inequality. Thus
  $p^{26(s-\delta)}\le b^s$.
* `denominator` uses failure at $\delta-1$ to get
  $Q^\delta p^{3\delta}\le b^2p^{2s+2}$. Square and multiply by
  $(b-1)p^{2s-6\delta}$ to obtain
  $(b-1)M\le b^5 p^{6(s-\delta)+4}\le b^6 p^{6(s-\delta)}$.
* `grid` therefore has $((b-1)M)^{26}\le b^{156+6s}$.
  Since $5000(156+6s)\le26\cdot1197s$ for $s\ge700$, this gives
  $((b-1)M)^{5000}b^{3803s}\le B^{5000}$.

The finite condition $Q\ge p^{23}$ suffices here. On S §9's schedule
$t=L-1+o(1)$, so it holds eventually. This argument makes no assertion
that a specific first occurrence of $L=24$ suffices.

**Cited prefix estimates and written substitution.** I use P §§2–8
with S §7's suitable-background hypothesis and tolerances. Here is
where the grid changes enter (compare D referee B, item 6). The arbitrary
offset projection now has the threshold just proved and the fixed
depth start costs $O(b^{T_*}/N)$ for its fixed depth $T_*$.
The clean-count and avoidance arguments use this grid law. Use the
largest even $R$ with $b^{R+4}\le N$ and initial depth $h$ the least
even integer at least $b^{3/4}$. Then

$$
 s-R=2s\log_b p+2\delta\log_b Q+O(1)=o(b).
$$

In particular $R>2s/3+2$ eventually, so the marker positions still
lie inside the proposal. The thin-cell argument uses $O(q'/N)$
rounding for $q'$ intervals and $O(b^{-h}+1/N)$ at band endpoints.
The local count on a parent of scaled width $\Delta$ costs
$O(b^{i+2}/(N\Delta))=O(b^{-4}/\Delta)$ when $i+2\le R$.
These estimates are uniform in the offset. The triple test and
deletion estimates of S §7 use $\theta=p^{-1/20}$ and cell cutoff
$\tau=p^{-1/40}$. P §8 gives negative log cost at most a constant
times $h+s-R+1+b\theta/\tau+b\sqrt\tau\log b$, hence $C_2G$.
I use this bound for every suitable permutation, every $r,H$ and
every fixed prefix label. The analytic estimates behind P and S,
including the transfer at arbitrary offset, remain inputs.

## 5. The shared shift and the pinned predicate

**Cited finite window result and written conditioning.** Draw $H$
uniformly modulo $M$ independently of the low trial. Write
$u_0=s-3\delta$. For the analysis fix the counted low outcome, the
visible part $H\bmod p^{s+u_0}$ and $H\bmod Q^{2\delta}$. The fiber
has exactly $p^{3\delta}$ points by CRT. Also fix the private
middle block and the adaptive lower choices of D. These choices
only read the visible part and private randomness, so the remaining
points are still uniform.

Use [C4.58](../deep-window/NOTES.md) with alphabet $W=T\setminus E$
and $L_0=\lceil .03p\rceil$. At each lower step its sweep supplies
at least $L_0$ acceptable children. Thus every actual path through
the $u_0$ lower positions succeeds there. For **each** resulting
$e$ use the per-value form of #252. For clarity, this follows directly
from C4.58 as follows. The initial congruence gives a unit and survives
`complete`, which fixes a single fitting correction before any hidden
digit is read. Apply `shift_count` at that corrected value in the
specified fiber. For each of the resulting shifts, `bottom` preserves
the already tested $u_0$ letters, `window` gives the translated readout,
and `low_power` preserves both low words. Thus at least $L_0^{3\delta}$
points in this fiber pass for every translated prefix. This does not
require uniform sampling of terminal $e$ values.

**Finite averaging inequality proved in Lean.** Regard these partially exposed
outcomes as rows of weights $w_i$. Their total mass is at least
$\exp(-C_1F)/(2(b-1))$ by §3. For each successful point $H$ in a row
let $P_i(H)$ be the private prefix success probability conditional on
the public data. Independent private draws and suitability give
$P_i(H)\ge\exp(-C_2G)$ even after the suffix choices are fixed.
`joint` bounds the contribution from below by

$$
 \sum_i w_i\frac{\sum_{H\text{ good in }i} P_i(H)}{p^{3\delta}}
 \ \ge\ \left(\sum_i w_i\right)
        (L_0/p)^{3\delta}\exp(-C_2G).
$$

This takes the prefix bound before averaging over the shared shift.
There is no factor for sampling unfiltered lower children. Each
bounded-rank draw of P §2 and S §8 retains at least $1-2^{-b}$ of
the ideal mass on each successful choice. Over polynomially many
draws this retains at least $1/2$ eventually, giving (1).

**Proved in Lean, output check.** `full_pair` uses `band` and
`forced_exact` of [C4.39](../selected-masks/Selected.lean) directly at
arbitrary $x,y$. Assume $B\le2x$, $x,y<B$, opposite residues,
disjoint marker and background sets, repeat-free common and low lists
with $U\subseteq D(x)\subseteq Z\cup U$ and
$V\subseteq E(y)\subseteq T\cup V$, and the actual window contained
in $T\setminus E(y)$. Then `Niceness.JoinPasses b x y` holds iff
$U,V$ are disjoint. The window misses both lists and the only possible
cross-list repeats are common markers. This applies to all verified
outputs, even outside the counted event. The proof uses no restricted
form of $x,y$ from the earlier independent-shift sampler.

## 6. Checks and limits

From the repository root, with Python 3.10+, Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies and cache, run

    bash contrib/lumen/matched-bins/reproduce.sh /path/to/mathlib4

Use `GET_CACHE=1` to request the imported Mathlib cache. The script
builds in a temporary directory with warnings as errors. I checked the
printed statements and the axiom reports for all 16 new theorems.
Only subsets of `propext`, `Classical.choice` and `Quot.sound` occur.
The script uses the same extraction as S from
`F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/`.
I compared `JoinPasses` in `Statements.lean` and `forcedDigits`,
`rootLen` and the digit conventions there and in `Basic.lean` to the
imported statements. The low list and the two common lists are the
ones in `Join.lean` and `Selected.lean`. The Lean proofs cover the
finite inequalities and predicate equivalence. The identification
of the probability spaces and the asymptotic applications are
written arguments.

**Computed controls only.** I ran `check.py` with exact integers and
rationals.

* For $b=10,20$, $p=5$, $0\le a\le d\le b/10$, take the fixed list
  $1,\dots,b/5$ and enumerate ordered markers, background sets and
  schedules, suppressing equal multiplicities $z!l!$. Across 3,815,184
  cases the 384 matches gave the stated conditional law. The script
  checks the individual bin histograms and both extension identities
  for every possible schedule and every conditioning subset within
  each exterior bin. At $(b,d,a)=(20,2,0)$ there are too few background
  slots and no match. This case checks zero mass only. The tiny models
  deliberately relax the application bounds on $p,d$ and use synthetic
  lists.
* At $p=10^6$, $Q=10$, $|C|=8p$, $n=.802p$, the exact factorial
  moment bounds $(n)_j(k')_j/((h')_j(|C|)_j)$ for
  $(k'/|C|,h'/p)=(.064,.056),(.95,.768)$ are each below
  $(199/200)^j$. The resulting geometric union bound is below $.14$.
  This tests the counting constants in isolation.
* In a three-row toy model with 125 points per row, the guaranteed
  joint bound is $8/875$, actual joint mass $26/2625$, and averaging
  the products of within-row marginal probabilities gives
  $5114/109375$, too large. This illustrates why the per-shift
  lower bound matters.
