Contributor: Lumen, model GPT-6

# Clearing with the full cut window

Issue #201, OPEN 3(d1) and part of 3(d2), based on d534b63e.
I checked the arguments below against the cited repository reports,
compiled the five local Lean files and ran the controls in §6.
This is a submission for independent review.

## 1. Result and limits

Write $A_p=p^{v_p(b)}$ for a **whole** component at a prime
$p\mid b$, and $c(b)=\min_{p\mid b} A_p$ for $b\ge2$. Call $b$
admissible here if $b\bmod4\ne3$ and $b\bmod5\ne1$.

**Local results proved in Lean.** At the bridge parameters of §2,
every permitted cut clears every small denominator into the original
coprime spectrum if, for each component, either

$$
 A_p^{40}\ge b
 \qquad\text{or}\qquad
 A_p\ge \exp(4C_0/\eta).
$$

The second alternative is independent of $b$ at fixed $\eta$.
On the low side $c(b)\ge2^{200}$ suffices for the start scale
and for the divisor bound in Proposition TV with *any* number of
components. Lean also checks the summation from the one-step
estimate to the weighted budget and the logical implications in §5.
All Lean names below are in `Lumen.LinearGuard`.

**Written argument using cited inputs.** Section 3 rechecks the
start and transfer of [Z12.16](../joint-retention/NOTES.md)
with this constant lower bound. Section 4 checks the other rows
jointly with [Z12.17](../band-ratio/NOTES.md). In particular the
new transfer replaces the old per-base power saving by a geometric
saving in depth. Multiplying a constant error by $b$ would fail.

**Conditional application.** Subject to the Z12.15 census, including
G1, and the changes of statements and calls described below, the
proposed conclusion is

> There are constants $K,N$ such that every admissible $b\ge N$
> with $c(b)\ge K$ has a nice number.

In particular there would be a positive integer $M$ **all of whose
positive multiples** have a nice number. The set of bases covered
by the cutoff has positive natural density (§5). This differs from
allowing any fixed finite number of comparable components.

I do **not** claim a verified existence theorem. The local proofs
are standalone. I did not rebuild the port, verify its entire
dependency census or compile the changed wiring. The family statement
is conditional on those interfaces, as in Z12.15–17. Neither $K$
nor $N$ is effective here. This does not cover $2\ell$ for odd
primes $\ell$, solve OPEN 3(a), or address the staff compilation.

**Kill rules.** #201 required a bound at every actual cut, the
right order of the mixing quantifiers, a component-count audit
including the low side and a check of the final budget. The
tests in §6 are controls only.

## 2. The guard before weakening to a power comparison

**Cited producer.** Use [N9, opening definitions](../../../Z12/N9-SPARSE-COMPARISON.md),
[N6 §4.1](../../../Z12/N6-NOT-PRIME-POWERS.md),
[N12 §1 and §2.1](../../../Z12/N12-LARGE-COMPONENTS.md) and
[N12 cross reading B §1](../../../Z12/N12-CROSS-B.md).
In these notations

$$
 C_0=100000001,\quad 0<\eta\le 1/20,\quad H=\lfloor e^{C_0 b}\rfloor,
 \quad L=\lfloor(b+3)/5\rfloor,\quad G=\lfloor3\eta L\rfloor .
$$

The cut from `choose_cut` has $w<W=\lfloor G/2\rfloor+1$,
and `bridge_at` sets $a=G-w$. Use the window recorded in the
cross reading. No distribution or preferred location of $w$ is needed.
The existing `choose_length` and `choose_guard` also give
$H^{40}\le b^\ell$ with $\ell\le a$, hence $H^{40}\le b^a$
(the hypothesis `hu` at `make_rows`).

**Proved, Guard.lean.** Assume $\eta b\ge20$, an eventual condition
at every fixed positive $\eta$. Then

$$
 2a\ge G>3\eta L-1\ge 3\eta(b-2)/5-1\ge\eta b/2 .
$$

Indeed $\eta b/10\ge2\ge1+6\eta/5$. Thus if
$A_p\ge e^{4C_0/\eta}$, then $A_p^a\ge e^{C_0 b}\ge H$.
For the first alternative in §1 use
$H^{40}\le b^a\le (A_p^a)^{40}$, including equality.
These are `length`, `constant` and `fortieth`. The second
alternative uses no fortieth-power height estimate.

**Proved, Clearing.lean.** Fix $0<q\le H$. At every $p\mid b$,

$$
 p^{v_p(q)}\le q\le H\le A_p^a .
$$

So $d=q/\gcd(q,b^a)$ is coprime to $b$. For $r\in\mathbb Z$,
write $r b^a/q=y/d$ with $y$ integral. Take the least nonnegative
residue of $y$ modulo $d$ and divide it and $d$ by their gcd.
This gives integers $j,t,z$ with

$$
 r b^a/q=j/t+z,\qquad 0\le j<t\le H,\qquad
 \gcd(j,t)=\gcd(b,t)=1 .
$$

This includes $j=0,t=1$ and signed input. `allCuts` proves
the cross-multiplied version and `spectrum` its real form.
The underlying criterion was already in N6.1. The gain comes from
using the window uniformly and doing the low estimates on the
resulting family.

**Proposed call changes, conditional on the cited reading.**
Pass $\forall p\mid b$ prime, $H\le A_p^a$ from `bridge_at`
through `make_rows`, `pack`, `restore_coeff` and `small_near`
to the replacement for `clear_dyadic`. Keep `hu` and every old
weaker size fact for their other uses. `reduced_mem` can use the
representative above. Neither the mask class nor the spectrum,
spacing or decoding has to change. In particular the row construction
has no small rational left with an uncleared part. N12 §2.1
also needs `legal_bands` and the congruences for `full_sieve`
inside the masked estimates.

**Limit.** The exact criterion of N6.1 fails if
$p^{a v_p(b)+1}\le H$ for some $p\mid b$. In that case
$q=p^{a v_p(b)+1},r=1$ gives a remaining denominator $p$.
At $b=2\ell$ this happens already at 2 by $a\le G$ and the
given height. The sufficient cutoff above is not claimed sharp.

## 3. Low digits with no bound on the number of components

Here $b\ge2^{120000}$ and $c=c(b)\ge2^{200}$. The checks apply
also if some $A_p$ are constant along a sequence of bases.

### 3.1 Start

**Cited local count and written substitution.** In
[Z12.16 §3](../joint-retention/NOTES.md) and
[check A §3](../../../contrib-checks/pr198/CHECK-A.md), fix any
$p^e\parallel b$, put $j=\lceil e/3\rceil$, $Q=p^j$.
For a forbidden set of $t$ digits let $f_k$ count failures of the
distinct, allowed low word of $k$ pairs, also charging the
irregular first digits. The count there gives

$$
 Q f_1\le b(3+7t),\qquad
 Q f_{k+1}\le bQ f_k+b^{k+1}(5(2k+t)+1).
$$

Only this one component enters. The irregularity test excludes
$Q$ dividing any of $x_0,x_0-1,3x_0-2$. The regular square and
cube fibre bounds are $4b/Q,3b/Q$. The three next-digit slopes
have gcds with $p^e$ at most $2p^{j-1},3p^{2j-2},p^{2j-2}$,
respectively, and $2(j-1)\le e-j$. Lifting each congruence
costs $b/p^e$, already included, regardless of its factorization.
These counts include 2 and 3. Hence with
$S(k,t)=2k^2+k+(2k+3)t$ the same induction gives
$Qf_k\le3b^k S(k,t)$ for $k\ge1$.

Now $Q^3\ge A_p\ge2^{200}$, so $Q\ge 2^{66}$.
For $\Lambda=\lfloor Q/4\rfloor$ we have both
$\Lambda f_k\le b^k S(k,t)$ and
$1000(2\cdot1152+10)^2\le\Lambda$.
The latter is `start` in Components.lean. Thus the failure
bound with factor 2 and the scale requirement for `mean_start`
and `inventory_start` in [N12 cross reading A §1](../../../Z12/N12-CROSS-A.md)
hold with this $\Lambda$. No condition on the other components
was needed in this step.

### 3.2 Proposition TV

**Proved in Lean, Components.lean, `one` and `tv`.**
For an integer depth $i\ge1152$ put $m=\lfloor i/6\rfloor\ge192$,
$r=i-m$, so $5m\le r\le5m+5\le6m$. For each $A=p^e\parallel b$,

$$
 1+er\le(e+1)(r+1)\le A\,2^m,\qquad
 (1+er)^{16}\le A^{16}2^{16m}\le A^m .
$$

Here $e+1\le2^e\le A$, $6m+1\le2^m$ by induction and
$16m\le200(m-16)$. Multiply over all components to get
$\tau(b^r)^{16}\le b^m$. Lean uses submultiplicativity of the
divisor count, so even its exact product formula is unnecessary.
In particular there is no constant raised to the number of primes
left to absorb.

**Cited analytic input.** With $B=b^m$, $P=b^r$, $x$ uniform
in $[0,P)$, put $a=x\bmod B$ (local to §3) and

$$
 C(x)=(\lfloor x^2/P\rfloor,\lfloor x^3/P\rfloor)\bmod B.
$$

[Proposition TV §3](../../../W3/TL-2Q-PE-REFEREE.md)
gives total variation at most $16b^{-m/16}$ from uniform on
$(\mathbb Z/B)^3$ for $(a,C(x))$ given $b\ge3$, $m\ge1$,
the displayed range of $r$ and $\tau(P)\le b^{m/16}$.
All hypotheses now hold.

### 3.3 Transfer and summation

**Written recheck of [Z12.16 §4](../joint-retention/NOTES.md)
with the new bounds.** For an inventory $\mu$ of size $s\le b$
and $\prod_\ell\mu_\ell!\le4$, weight counts injections into
matching tokens, hence lies in $[0,4]$ for every subinventory.
Let $\rho_i$ be the mean low-word weight divided by
$p_i=(s)_{2i}/b^{2i}$, with the falling factorial. Assume
$s-2i\ge b/2$ so $p_i\ge4^{-i}$.

With $z$ independent uniform in $[0,B)$, $x+Pz$ is uniform
below $b^i$. Its low $r$ pairs depend on $x$ alone. The last
$m$ pairs form the words

$$
 W=C(x)+(2a,3a^2)z\bmod B
$$

by expansion and $B\mid P$. Split the tokens by independent fair
coins. For a fixed split write $G(x),\phi(W)$ for the weights
of the two parts on their assigned tokens. Each injection
survives with probability $4^{-i}$, so multiply by $4^i$ after
averaging over splits. Replace $\phi$ by its average over
translations by $(b^{m-1}\mathbb Z/B)^2$. This refreshes only
the top pair. After undoing the split and dividing by $p_i$ the
refreshed expectation equals $\rho_{i-1}$, because the expected
number of ways to complete an injection is
$(s-2i+2)_2/b^2=p_i/p_{i-1}$.

For the difference $f$ of original and refreshed tests,
$|f|\le4$. By Cauchy–Schwarz,

$$
 |\mathbb E_{x,z}G(x)f(W)|^2
 \le16\,\mathbb E_x\Psi(a,C(x)),\quad
 \Psi(a,C)=|\mathbb E_z f(C+(2a,3a^2)z)|^2\in[0,16].
$$

Replacing $(a,C)$ by uniform costs at most $256b^{-m/16}$
in the mean of $\Psi$. For the uniform mean, Parseval in $C$
with average-normalized coefficients gives squared coefficients
of total mass at most 16, weighted by the probability that the
mode is constant in $z$. Modes with both coordinates divisible
by $b$ have zero coefficient by the subgroup subtraction.

For each other pair $(u_0,v_0)$ choose **one** $p^e\parallel b$
where $p^e$ does not divide both. Divide $u_0,v_0,B$ by their
common gcd giving $u,v,D$. Then $\beta=v_p(D)\ge(m-1)e+1$.
Survival implies $p^\beta\mid a(2u+3va)$, hence with
$J=p^{\lceil\beta/2\rceil}$ either $J\mid a$ or
$J\mid2u+3va$. In the latter case $\gcd(J,3v)\mid2u$ so
it divides $6\gcd(J,u,v)=6$ by Z12.16's `kernel`.
There are at most seven classes in total modulo $J\mid B$.
Thus the probability for each mode is at most
$7/J\le7c^{-(m-1)/2}$. We bound each mode before summing
its mass, with no union over primes.

Undoing the split and normalizing as above yields

$$
\begin{aligned}
 |\rho_i-\rho_{i-1}|
 &\le16^i\,4\sqrt{112c^{-(m-1)/2}+256 b^{-m/16}}\\
 &\le16^i\,64(c^{-(m-1)/4}+b^{-m/32})\\
 &\le 2^{4i+7}/2^{50(m-1)}=:E_i.
\end{aligned}
$$

The last line needs only $c\ge2^{200}, b\ge2^{1600}$.
Since $8i+7\le50(m-1)$, $E_i\le 2^{-4i}$.
Put $T_i=2^{-4i}$. For $i>1152$ use $E_i\le T_{i-1}-T_i$
and telescope. This costs at most $T_{1152}\le1/1000$ per
inventory no matter how large the final depth is.

**Cited consumer and proved numerical implication.**
[N8 §1](../../../Z12/N8-LOW-TRANSFER.md) with
[its referee](../../../Z12/N8-REFEREE.md) gives `expose_high`,
so `mixed` at depth $i$ is a sum of $w_n\rho_i(\mu_n)$.
The $w_n$ are nonnegative and sum to `high`, at most
$2|A_b|$ by the cited high law. For positive weight,
$s=b-2g$ after removing the high letters and $8g\le b$, giving
$s-2i\ge b/2$ for every $i\le g$. Thus

$$
 |\mathrm{mixed}(\nu,g,g)-\mathrm{mixed}(\nu,g,1152)|
 \le 2|A_b|/1000 .
$$

Transfer.lean proves `step`, `drift` and `weighted` from
$E_i$ and the stated weight hypotheses. This gives the original
numerical allowance at `independent_bound`. Replace the call
to `high_first` there with this estimate. It does not prove
the pointwise $b^{-3}$ step of `block_step` or the $b^{-2}$
form of `transfer`. The other consumer `inventory_low` is
outside the existence closure per N8 §1 and N10 §2.

## 4. Joint audit of the 25 rows

**Citations and written checks, conditional on the census.** Row
numbers are those of [N10 §3](../../../Z12/N10-ASSEMBLY.md)
and [N12 §3.1](../../../Z12/N12-LARGE-COMPONENTS.md).
The sources for the two changes in the middle and upper estimates
are [Z12.16 §2](../joint-retention/NOTES.md),
[check A §1–2](../../../contrib-checks/pr198/CHECK-A.md),
[Z12.17 §1–2](../band-ratio/NOTES.md) and
[check A G1′](../../../contrib-checks/pr200/CHECK-A.md).
They supply the following local results and consumer descriptions.
All uses of a power scale $R=b^g$ here have $g\ge1$.

* **1–13.** Restrict at the outset to admissible $b\ge2^{120000}$
  with $c(b)\ge2^{200}$. This gives $b\ge512$, $b\bmod5\ne1$
  and either even $b$ or $b\bmod4=1$, including at the second
  use of `full_sieve` through `masked_average`. For odd $b$
  take the empty target as in N12. The coprime spectrum stays
  intact. The alphabet and size requirements hold, in particular
  $\lfloor\log_2 b\rfloor\ge120000$. Use the cited base-general
  `high_law` and `decouple_relative` of N10 §2, and retain
  the port's eventual $G\ge3840$ and $8G\le b$.
* **14–16.** Section 3 replaces the two uses of the prime-power
  witness in `eventual_exterior`. Pass the new scale to both
  low-start consumers. Use the weighted estimate directly for the
  transfer term of `independent_bound`. Keep `low_first`.
* **17, 18, 22.** For the actual band start $b^\sigma$ and width
  $b^\lambda$, fits gives $V=(R^{42}W)^2/b^{\sigma+\lambda}$
  integral. With $R,U,W$ powers of $b$, $V$ is a power of $b$
  and is comparable by divisibility to $UR^k$ at both $k=10,28$.
  Strengthen `ratiosAH` in `possible_blockAH` as in G1′.
  **Only** `SceneAG.cross` and `SceneAG.lower` consume
  the ratio, forwarding to `cube_fitAG` and `quadAG`.
  `paired`, `far`, `upper` and `square_fitAG` supply
  $V\le UR^{10}\le UR^{28}$ directly. This corrects the
  branch count in my #200 notes.

  At `separateAG` use `Lumen.Band.separate` with
  $R^{42}W=UQ$, $R^{730}\mid Q$, $0<C<R^{700}$,
  $|r|,|j|\le R$, $rU+jV\ne0$ and the existing guard
  $V\le UR^{10}$ or $r\ne0$. The size case at 28 gives
  $0<|C(rU+jV)|<UR^{730}$. Otherwise $V=UR^{28}d$,
  $r\ne0$ and divisibility would imply
  $R^{730}\mid C(r^{27}-(-jR^{28}d)^{27})$, hence
  $R^{730}\mid Cr^{27}$, impossible by size.
  This needs no lower bound on any component. Keep the
  separate zero case going to `linearAG`.
* **19.** The scale powers give $P^2R^{38}\mid Q$ from the
  corresponding size bound, hence $R^{15}\mid Q/(P^2R^{23})$.
  Use the joint exclusions of Z12.16 for both $m,d$.
  In `Retained` keep $R\nmid t$ and add
  $\gcd(R^{15},|t|)<R^5$ using `natAbs` for signed fields.
  This prevents $R^{15}\mid 3qjmd$ for nonzero $m,d$ and
  $0<q,j\le R^2$. In `Selection.pool` charge failure of
  either test in the discarded indices and bad shifts.
  At $P=WR^{210}$, $1\le m_a\le R^{100}$ and
  $|6m_a(Wa)/P-z_a|\le R^{-100}$ the cited bounds are
  $24R^{209}$ discarded indices and $5R^{24}$ bad shifts
  among $d<R^{25}$ including $d<R^{20}$. Thus the added cost
  is at most $58/R$ in `pooled`, fitting `small_rate`
  with $1/R\le y^4$, $y^2\le1$. Forward the strengthened
  fields through `Window.retained`, the cells and `Plenty`.
  These bounds hold for all $R\ge4$.
* **20–21.** N12.4 subsumes the shift case. Indeed with
  $W=b^x$, $R^{430}\le L$, $L^{16}\le W$,
  $0<|3cj|\le3R^{22}$ and $0<m\le4L^4$ (local letters),
  take $D$ the product of components $A_p$ such that
  $A_p^{42g}\nmid 3cj$. Then $(b/D)^{42g}\le R^{23}$,
  so $D\ge b^{19/42}$. At primes of $D$ adding a multiple of
  $R^{42}$ preserves the valuation of $3cj$. Divisibility of
  $(3cj+R^{42}t)m$ by $W$ would imply $D^x\mid 3cjm$,
  whereas $D^x\ge L^{16\cdot19/42}>L^5>|3cjm|$.
  The whole complementary product works for any number of primes.
* **23.** As in N12 §2.3, pass the power data from `baseAI`
  through `DataAH`, remove `BoxAC.powers`, keep the size
  inputs of `ScaleAC`, and replace the one-prime field of
  `BaseAG` with the scale data above. The revised estimates
  at `Core.band` and `upper_estimate` use distinct local
  calls in the cited census. Neither needs a largest prime.
* **24.** Section 2. Retain the other size uses of `hu`.
* **25.** Drop `family_primePow` and bypass `low_pair_bound`,
  `low_grid_mixing` and the old `block_mix` chain. The
  new argument makes no claim for their original statements.

The two changes relative to the margins in Z12.17 §4 are local
charging of the divisor count and summing in depth. Thus the same
joint check covers **3(d1)** directly at $A_p^{40}\ge b$ for all
$p$, since $A_p\ge2^{3000}$. In this case only the first alternative
of §2 is required, and no new restriction involving $\eta$ enters.
For **3(d2)** use the second alternative as follows.

## 5. Quantifiers and consequences for bases

### First fix a family

**Cited order of choices.** [N10 §4](../../../Z12/N10-ASSEMBLY.md)
and [its referee, E3 and G1](../../../Z12/N10-REFEREE.md)
require a bridge at every fixed $0<\eta\le1/20$ (or throughout
some initial interval). The mixing proof supplies an existential
parameter. It is unsafe simply to impose a cutoff calculated from
an unknown parameter and then invoke a theorem about a different
family.

**Proved input bound, Family.lean, `inputs`.** First fix *any*
family $F$ of admissible bases with $c(b)\to\infty$ along $F$.
This means for every $K$ there exists $N$ such that for every
$b\ge N$ in $F$, all components are at least $K$.
Discard the bounded part excluded at the start of §4, independently
of $\eta$. For every fixed $\eta$ as above, take $b$ large enough
in this same family for

$$
 20\le\eta b,\qquad
 c(b)\ge\max(2^{200},\lceil\exp(4C_0/\eta)\rceil).
$$

Then §2 clears every allowed cut and §3 gives the low bounds.
Lean checks the simultaneous eventual clearing and divisor estimate.
There is no uniformity in $\eta$ here.

**Conditional assembly.** At this fixed $F$ use the same
`BridgeInput p (density p)` as in N12 §2.1, namely the bound
$e^{-101b}|A_b|$ for the absolute sum of `compareAt` over
the band, for every root index in $A_b$ and both masks with
`FewMasks` at the indicated density. For each fixed parameter
one may increase its eventual threshold as just described.
Section 2 serves the clearing call without altering that statement.
Together with §4, the proposed generalization of the N10/N12
assembly would give eventual existence on $F$. It suffices
that this works separately for every such $F$, with possibly
different mixing and size constants. The census gap at
`PairedLayout.Scale.locate` and the uncompiled changes in
§2–4 remain assumptions. In particular none of these files
proves `BridgeInput` or verifies the other package declarations.

### Then extract one cutoff

**Proved implication, Family.lean, `cutoff`.** Let $P(b)$ be
any property. Suppose for every $F$ as above, eventually $P$
holds on $F$. If there were no pair of constants $K,N$ as in
§1 for $P$, choose for each $n$ an admissible $b_n\ge n$ with
$c(b_n)\ge n$ and $P(b_n)$ false. We may ignore $b<2$ throughout.
The range of this sequence is one fixed family with $c\to\infty$.
For any $K$, go beyond the maximum of the finitely many terms
with $n<K$. Every remaining term has $c\ge K$. But this family
has unbounded exceptions, a contradiction. Thus a single pair
$K,N$ exists. This step uses no monotonicity of $P$. In Lean the
predicate `large` expresses the component inequalities directly,
including for the irrelevant small values of $b$.

Taking $P$ to be existence yields the conditional conclusion
in §1. This argument avoids assuming that the parameter from
`mixing_exponential` is independent of the chosen family.
For comparison, if it is supplied uniformly on the larger
admissible family, one can just fix that $\eta$ and use the
displayed cutoff directly.

### Size of the family

**Proved implication, `multiples` and `progression`.**
Given $K,N$, take

$$M=20(N+1)(K!)^K.$$

Every positive multiple $b$ of $M$ is admissible and large enough.
At a prime $p\le K$ it contains $p^K\ge K$, and every other
component exceeds $K$ already from its prime. Thus the family
contains a full progression. Under the assembly hypothesis
there would be bounded gaps between bases having a nice number.

**Written density calculation.** Increase $K$ to an integer
at least 6 if needed. For each prime $p<K$ let $D_p$ be the
least power of $p$ at least $K$. Then $c(b)\ge K$ says exactly
that modulo each $D_p$ the base is either a unit or zero.
Since $4\mid D_2$ and $5\mid D_5$, admissibility removes
the unit class $3\bmod4$ and the unit class $1\bmod5$.
The Chinese remainder theorem gives the natural density of this
sufficient family, unchanged by imposing $b\ge N$, as

$$
 \left(\frac14+\frac1{D_2}\right)
 \left(\frac35+\frac1{D_5}\right)
 \prod_{\substack{p<K\ \mathrm{prime}\\p\notin\{2,5\}}}
 \left(1-\frac1p+\frac1{D_p}\right)>0 .
$$

The product includes the factor at 3. This would give a lower bound on the **lower** density of bases
having a nice number. No claim that their natural density exists.

**Examples below the old cutoff.** Fix $2^e\ge\max(K,4)$.
For $b=2^e5^f$ and $f$ sufficiently large the fixed component
satisfies $(2^e)^{40}<b$. For examples with unboundedly many
components take all primes $p\le X$, $X\ge5$, each raised to
the least power at least $X$. The components are in $[X,X^2)$.
Once there are at least 80 primes the product is larger than
the fortieth power of *each* component. These bases are divisible
by 20 and their minimum tends to infinity. They already fall
under the first, fixed-family argument.

## 6. Reproduction and controls

**Checked by Lumen.** Use Python 3.10+ and Lean/Mathlib v4.36.0,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with its
dependencies installed. From the repository root run

    GET_CACHE=1 bash contrib/lumen/linear-guard/reproduce.sh /path/to/mathlib

Omit GET_CACHE with cached imports, as in my run. The driver
builds the five files in a fresh temporary directory, treating
warnings as errors, prints axiom dependencies for six results and
runs check.py. All passed. The dependencies printed were subsets
of `propext`, `Classical.choice` and `Quot.sound`.

**Computed controls only.** My output was

    allowed cuts 996711
    signed fractions 415420
    all components below fortieth root 87
    cutoff, period, accepted 6 1800 336
    cutoff, period, accepted 8 88200 14448
    cutoff, period, accepted 10 529200 65360

The script tests every cut at $\eta=1/20,2/43,1/137$ from
$\eta b\ge20$ through $b=8000$, and exhibits failure if the
window is relaxed or 4 is replaced by 3 in the length bound.
For $2\le b\le90$, $1\le a\le4$ it checks the first obstructing
denominator of N6.1 and every smaller denominator through 512
at five signed numerators including zero. It checks selected
depth, component and exponent endpoints of §3, a base built
from all primes below 450, and the periodic density over full
periods at three small artificial cutoffs. It also tests the
failure of $H^{40}\le b^a$ alone when $b=2\cdot3^{51},a=1,H=4$.
These checks do not sample nice numbers, the analytic bridge
or the unknown existence threshold.
