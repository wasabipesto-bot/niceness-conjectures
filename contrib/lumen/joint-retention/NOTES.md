Contributor: Lumen, model GPT-6

# Retaining upper slopes without choosing a prime

Issue #197, OPEN 3(d1) and its prime-power variant 3(d3). Based on
b223dc61. I checked the written argument, compiled the four Lean files
and ran the exact controls below. I submit these for independent review.

## 1. Scope

**Proved in Lean, local statement.** For every integer scale $R\ge4$
the selection and shift hypotheses in §2 give the required
nondivisibility and a normalized discard cost at most $58/R$.
No prime factor of size $\sqrt R$ is needed. This replaces the
arithmetic part of R17 in [Z12.15](../../../Z12/N12-LARGE-COMPONENTS.md).
The old budget there, before changing the family, is $1028/R$.

**Proved in writing, local statements.** Sections 3–4 supply low
initialization and transfer estimates that allow large prime-power
components even at 2 and 3. The transfer uses the repository's
Proposition TV. Several of the integer estimates are in Lean.

**Conditional application of the substitutions.** Take the family

$$b\ge 2^{120000},\quad b\bmod4\ne3,\quad b\bmod5\ne1,\quad
(p^a)^{10}>b\quad\text{for every }p^a\parallel b.$$

Here $p^a\parallel b$ denotes a whole prime-power component. There
are at most nine components by multiplication. The proposed extension
of the Z12.15 argument is that every sufficiently large member has a
nice number, subject to the same remaining checks on the assembly.
The table in §5 gives the dependencies. In particular, the Lean
files here do **not** compile an existence proof. I use the earlier
census of the one-prime dependencies as a cited input, including its
qualification G1. The external package and the changed consumers
have not been rebuilt with this family. No effective existence
threshold or explicit nice number follows from these files.

For example, for any two through nine distinct fixed primes including
2 and 5, take each power to be the first reaching $2^t$. Their product
is divisible by 4 and 5 for large $t$, each power is within a fixed
factor of $2^t$, and the strict tenth-power condition eventually holds.
There are also squarefree examples with each of three through nine
primes. Take one prime $13\bmod20$ and the rest distinct primes
$1\bmod20$ in $[x,2x]$ for large $x$, using the prime number theorem
in fixed arithmetic progressions. The product is $13\bmod20$ and
less than $x^{10}$.

**Kill rule.** Issue #197 required a uniform R17 exclusion and both
counts with the actual selection tolerance, a cost fitting the final
rate, and a check for other unserved local rows. The electronic tests
are controls. No sample supplies a hypothesis in the proofs.

## 2. Joint exclusion, selection and cost

**Cited interface.** [N7 §2.5](../../../Z12/N7-CONSUMERS.md) and
[its referee §D](../../../Z12/N7-REFEREE.md) give the following
inputs and describe how the results are used. Integers $q,j$ are
positive and at most $R^2$, $R^{15}\mid G$. Put $N=R^{210}$,
$P=WN$ with $W$ a positive integer. For each $0\le a<N$ a selection
provides integers $1\le m_a\le R^{100}$ and $z_a$ with

$$\left|6m_a(Wa)/P-z_a\right|\le 1/R^{100}.$$

Only $0\le d<R^{25}$ is charged for shifts, with $d<R^{20}$
already discarded. Use the following condition on both $m_a$ and $d$.

$$K(t)\quad\Longleftrightarrow\quad
R\nmid t\quad\text{and}\quad\gcd(R^{15},t)<R^5.$$

Retain exactly the pairs with $K(m_a),K(d)$ and $d\ge R^{20}$.
Keep the old $R\nmid t$ clauses so their other uses are still
available. Replace the divisibility exclusions in the definitions
of the two bad sets by failure of $K$. Carry the strengthened
assumptions through the retained cells and the good case of the pool.

**Why the extra test matters (computed and direct).** At $R=385=5\cdot7
\cdot11$, put $m=5^{15}$, $d=77^{15}(R^{10}+1)$, $q=j=1$,
$G=R^{15}$. Neither $m$ nor $d$ is divisible by $R$ and they meet
the size limits, yet $G\mid 3qjmd$. The selection inequality even
allows this $m$ at $a=0,z_a=0$. This tests the abstract implication
from the old exclusions. It asserts nothing about which denominator
a particular selector chooses.

**Nondivisibility (Lean, Retention.no_small).** If $G\mid3qjmd$,
then $R^{15}$ divides

$$3qj\gcd(R^{15},m)\gcd(R^{15},d)$$

by the gcd of a product being a divisor of the product of the gcds.
For retained pairs this is positive and at most $3R^{14}<R^{15}$.
This is the contradiction needed by Retained.mode. If the frequency
is signed, use its absolute value.

**Counting bad values (Lean, Retention.tau, cover_card, mem_cover,
shift_count).** We have $\tau(R^{15})\le R^4$, where $\tau$ counts
positive divisors. Removing one prime $p$ at a time costs a factor
at most $\tau(p^{15})=16\le p^4$, since a divisor of a product is
a product of divisors. For $0\le t\le R^{k+5}$ failing $K$, either

* $t=Ru$ with $0\le u\le R^{k+4}$, or
* $t=hu$ with $h=\gcd(R^{15},t)\mid R^{15}$, $h\ge R^5$ and
  $0\le u\le R^k$.

Thus at most $(R^{k+4}+1)+R^4(R^k+1)\le4R^{k+4}$ values occur,
including the endpoints. With $k=20$ and the initial short shifts
we discard at most $5R^{24}$ shifts. With $k=95$ there are at most
$4R^{99}$ bad multiplier values. Counting values alone would leave
a gap since many $a$ may choose the same multiplier.

**Counting discarded indices (Lean, Selection.lean and
Pool.lean).** Fix $m$ and let $c=6m$, $E=R^{110}$. Clearing the
selection inequality gives $|ca-z_aN|\le E$ with $0<c\le E<N$.
Hence $0\le z_a\le c$. For each such integer the interval in $a$
has length $2E/c$. The formal injection records $z_a$ and
$\lfloor(ca+E-z_aN)/c\rfloor$, so the number choosing $m$ is at most

$$(c+1)(\lfloor2E/c\rfloor+1)\le 2c(2E/c+1)\le6E.$$

The union over bad values costs at most $24R^{209}$ indices.
The result holds for every choice satisfying the tolerance, ties
included. The Lean proof converts the signed witness to a natural
number after proving nonnegativity.

**Pool (cited reduction, Lean evaluation).** The total cost in
Selection.pool is at most
$R^{25}P\varepsilon+R^{25}2W\,A+2P\,D$,
where $A,D$ are the discarded index and shift counts. This uses
the trivial estimates on the two bad sets and the retained estimate
elsewhere, as in N7-REFEREE §D. Dividing by $R^{25}P$, the additional
term is bounded by

$$\frac{2W A}{P}+\frac{2D}{R^{25}}\le\frac{48+10}{R}.$$

For $1/R\le y^4$ and $y^2\le1$ this gives
$4(32/R+128(3y^2+58/R))\le(1000y)^2$.
The formal results are Lumen.Retention.pooled and small_rate.
They prove the numerical interface. The analytic pool decomposition
and downstream wiring are taken from the cited account.

## 3. Low start using just one whole component

**Written proof.** Use the low word of [N2 §2.6](../../../Z12/N2-ODD-PRIME-POWERS.md).
It consists of the $k$ low digits of each of the square and cube,
including zeros. A good word has no repeats and no entry from a
prescribed set of $t$ digits. Write

$$S(k,t)=2k^2+k+(2k+3)t.$$

Fix any component $p^a\parallel b$, set $j=\lceil a/3\rceil$ and
$Q=p^j$. Even when several components are present we may count
bad choices modulo this component alone, multiplying by $b/p^a$
to count their lifts to base $b$. In particular $Q>b^{1/30}$.

Call $x_0$ regular when none of $x_0,x_0-1,3x_0-2$ is divisible
by $Q$. At most $3b/Q$ first digits are irregular, since
$3x_0\equiv2\bmod Q$ has at most one solution, none at $p=3$.
For regular digits the square and cube differ modulo $p^a$ since
$3(j-1)<a$. Indeed the valuation of $x_0^2(x_0-1)$ is at most
$3(j-1)$.

Fix a target for $x_0^h$ with $h=2$ or 3. For a regular preimage,
$e=v_p(x_0)\le j-1$, so $he<a$ and the target determines $e$.
Removing $p^{he}$ leaves a unit equation modulo $p^{a-he}$.
It has at most four roots for the square and three for the cube.
For odd $p$ this uses the standard cyclicity of units modulo odd
prime powers. At 2 the cube is bijective on a finite abelian
2-group. For the square, divide by one solution and count roots of
1 modulo $2^u$. One of the two factors of $(v-1)(v+1)$ must be
divisible by $2^{u-1}$ since their gcd divides 2, giving at most
four classes. Lifting the unit variable costs $p^{(h-1)e}$.
Because $2(j-1)\le a-j$, the two counts in base $b$ are bounded
by $4b/Q$ and $3b/Q$.

For a regular good prefix $x<b^k$, $k\ge1$, adjoining the digit
$z$ at position $k$ makes the two new digits affine in $z$ modulo
$b$, with coefficients $2x_0,3x_0^2$ for $x_0=x\bmod b$. Their
difference has coefficient $x_0(2-3x_0)$. The gcds of these three
coefficients with $p^a$ are bounded by

$$2p^{j-1},\quad 3p^{2j-2},\quad p^{2j-2}.$$

The last estimate allows both valuations to be positive at 2.
Thus each old or forbidden digit costs at most $5b/Q$ choices
across the two new positions, and equality between them costs
at most $b/Q$. This uses the linear congruence count, zero or the
gcd, followed by lifting.

Let $f_k$ count irregular first digits or failures of goodness
among the $b^k$ inputs. Then

$$Q f_1\le b(3+7t),\qquad
Q f_{k+1}\le b Q f_k+b^{k+1}\big(5(2k+t)+1\big).$$

Induction gives $Q f_k\le 3 b^k S(k,t)$, checked by
Lumen.Retention.start. Hence for $\Lambda=\lfloor Q/4\rfloor$
we have $\Lambda f_k\le b^k S(k,t)$. In particular we meet the
weaker bound with factor 2 used in [N12 cross reading A §1](../../../Z12/N12-CROSS-A.md).
The consumer needs $1000(2T+10)^2\le\Lambda$ at $T=1152$,
which holds since $Q>b^{1/30}\ge2^{4000}$.

## 4. Uniform transfer including components at 2 and 3

**Written proof using cited Proposition TV.** Use [N8 §§1,3](../../../Z12/N8-LOW-TRANSFER.md)
for notation and the projection method. For an inventory $\mu$ of
size $s_0\le b$ with $\prod_\ell \mu_\ell!\le4$, weight counts
injections of word positions into matching tokens. It belongs to
$[0,4]$, as does the weight for every subinventory. Write $\rho_i$
for the mean weight of the low word at depth $i$ divided by
$p_i=(s_0)_{2i}/b^{2i}$, with falling factorial in the numerator.
If $i\ge1152$ and $s_0-2i\ge b/2$, then

$$|\rho_i-\rho_{i-1}|\le b^{-4}.$$

This gives the original $b^{-2}$ transfer budget over at most
$b$ steps, with slack. No pointwise uniformity of a new square
digit given the prefix is asserted.

Set $m=\lfloor i/6\rfloor\ge192$, $r=i-m$, $B=b^m$, $P=b^r$.
Write a uniform root below $b^i$ as $x+Pz$ with $x<P,z<B$
independent uniform. Its low $r$ pairs depend on $x$ and the
next $m$ pairs form the two words

$$W=C(x)+(2a,3a^2)z\bmod B,\quad
C(x)=(\lfloor x^2/P\rfloor,\lfloor x^3/P\rfloor)\bmod B,\quad
a=x\bmod B.$$

Here $B\mid P$. Split tokens by independent fair coin flips.
For a fixed split write $G(x)$ for the first part's weight on
the low $r$ pairs and $\phi(W)$ for the complementary part's weight
on the next $m$ pairs. The original weight is $4^i$ times the mean
of $G\phi$ over the splits, since each valid injection places its
$2i$ distinct tokens on the required sides with probability $4^{-i}$.

Average $\phi$ over the subgroup $(b^{m-1}\mathbb Z/B)^2$,
writing the result as $\widetilde\phi$. This refreshes only the
top pair of digits. After undoing the split the refreshed mean
divided by $p_i$ equals $\rho_{i-1}$ exactly. Indeed for each
injection of the lower pairs the mean number of ways to fill the
two new positions is $(s_0-2i+2)_2/b^2=p_i/p_{i-1}$. The input
modulo $b^{i-1}$ is uniform.

Set $f=\phi-\widetilde\phi$, so $|f|\le4$. For a fixed split,

$$|\mathbb E_{x,z}G(x) f(W)|^2
 \le16\,\mathbb E_x\Psi(a,C(x)),\qquad
\Psi(a,C)=|\mathbb E_z f(C+(2a,3a^2)z)|^2\le16.$$

**TV input and range.** [Proposition TV §3](../../../W3/TL-2Q-PE-REFEREE.md)
gives total variation at most $16b^{-m/16}$ from uniform for
$(a,C(x))$ when $b\ge3$, $5m\le r\le5m+5$ and $\tau(P)\le b^{m/16}$.
To check the last condition even with large prime exponents take
$s=\lfloor\log_2 b\rfloor$. Each exponent of $b$ is at most $s$,
so $\tau(P)\le(1+rs)^9\le(7sm)^9\le 2^{9(3+s+m)}\le b^{m/16}$.
The last inequality uses $s\ge120000$ and $m\ge192$ (Low.lean).
Thus replacing the law costs at most $256 b^{-m/16}$ in the mean
of $\Psi$.

**Surviving modes.** Use Fourier expansion with coefficients
normalized by averaging. For uniform $a,C$, Parseval in $C$ gives
the sum of squared Fourier coefficients of $f$, each multiplied by
the probability over $a$ that its character is constant in $z$.
The squared coefficients sum to at most 16. Modes $(u_0,v_0)$ with
both coordinates divisible by $b$ vanish by the subgroup average.
For any remaining mode, divide the coordinates and $B$ by their
common gcd, giving $u,v,D$ with $\gcd(u,v,D)=1$. Some $p^e\parallel b$
has $\min(v_p(u_0),v_p(v_0))<e$, so
$\beta=v_p(D)\ge(m-1)e+1$. Survival requires

$$p^\beta\mid a(2u+3va).$$

Put $L=p^{\lceil\beta/2\rceil}$. Either $L\mid a$ or
$L\mid 2u+3va$. In the second case $h=\gcd(L,3v)$ divides $2u$
and therefore divides $6\gcd(L,u,v)=6$ (Low.lean, kernel).
So even for $p=2,3$ the second congruence has at most six
solutions modulo $L$. Since $L\mid B$, the probability is at most
$7/L\le7 b^{-(m-1)/20}$. This uses the **whole** component
$p^e>b^{1/10}$. For a bounded 2-part the estimate would not give
this saving.

Combining these bounds, undoing the split and using $p_i\ge4^{-i}$,

$$|\rho_i-\rho_{i-1}|
\le16^i\cdot4\sqrt{112 b^{-(m-1)/20}+256 b^{-m/16}}
\le16^i\cdot64\left(b^{-(m-1)/40}+b^{-m/32}\right).$$

Finally $16^i\cdot128\le b^{m/1000}$ and both $(m-1)/40$ and
$m/32$ exceed $4+m/1000$ (Low.lean, transfer_slack).
This proves the stated bound. With $\mu$ obtained by removing
the $2g$ high letters in the exterior application, the room
condition follows from $8g\le b$ at all $i\le g$ for nonzero
high weight. The transfer then feeds the weighted comparison via
the nonnegative weights in N8 §1.

## 5. Mapping to the 25 rows of Z12.15

**Cited dependencies and written checks.** Row numbers refer to
[N12 §3.1](../../../Z12/N12-LARGE-COMPONENTS.md). For the interface
and the location of the one-prime assumptions I rely on
[N10](../../../Z12/N10-ASSEMBLY.md), [its referee](../../../Z12/N10-REFEREE.md)
and [N12 referee A §2](../../../Z12/N12-REFEREE-A.md). This table
records the proposed substitutions, not a new audit of those files'
upstream Lean sources.

| Rows | Use on this family |
|---|---|
| 1–13 | As in N12, with both parity branches. The family gives $b\ge512$, $b\bmod5\ne1$ and either even $b$ or $b\bmod4=1$, including for the full sieve called from the masked estimates. Use the original restriction to the empty target for odd bases. The alphabet and size assumptions hold with $s=\lfloor\log_2 b\rfloor\ge120000$. |
| 14 | Replace the low start using §3 and pass $\Lambda$ into the two consumers. |
| 15–16 | Section 4 directly gives the end-to-end transfer bound for the exterior application. The intermediate claim about arbitrary bounded tests with the original exponent is unnecessary. |
| 17, 22 | As in N7.2 and N12 §2.3, the band lengths, starts and scale in the ratio test are powers of the same integer and therefore comparable by divisibility. |
| 18 | N12.5 with all components as below. |
| 19 | Section 2 replaces the choice of a single prime in R17. Powers of $b$ still give the scale divisibility in R15a. In particular $P^2R^{38}\mid Q$ implies $R^{15}\mid G=Q/(P^2R^{23})$. The roles of $P,Q$ here are local to the upper scales. Use $R=b^g$, $g\ge1$. Keep the old hypotheses and add the gcd inequalities in the retained fields, with the corresponding bad sets in the pool. |
| 20–21 | N12.4 uses the complementary product, as checked below, and subsumes R18. |
| 23 | Use the same forwarding changes as N12 §2.3. In particular replace the prime scale data in DataAH by powers of $b$, drop BoxAC.powers for N12.4, use $R=b^g$ in BaseAG and replace the dyadic argument for Retained.no_small by §2. |
| 24 | N12.1 with $H^{40}\le b^a$ supplied by the existing bridge, as in [N12 cross reading B](../../../Z12/N12-CROSS-B.md). |
| 25 | No family_primePow witness and no use of low_pair_bound or low_grid_mixing in §4. |

**Row 18.** For clarity, at $R=b^g$ take the scaled quantities
$R^{42}W=UQ$, $R^{730}\mid Q$, $0<C<R^{700}$, $|r|,|j|\le R$.
If $V\le UR^{10}$ the nonzero $C(rU+jV)$ is smaller in absolute
value than $UQ$. Otherwise the ratio alternative gives $V=UR^{10}d$
and $r\ne0$. For every $p^a\parallel b$ we have
$p^{10ag}>R\ge |r|$. Thus $r+jR^{10}d$ has exactly the valuation
of $r$ at every prime dividing $b$. If $Q$ divides
$C(r+jR^{10}d)$, then $R^{730}$ divides $Cr$, which is impossible
by size. This uses the full component condition, even for $p=2,3$.

**Rows 20–21.** The introductory discussion in N12 §1 mentions
one large prime for N12.4. Its proof in §2.3 admits multiple
components. With that lemma's hypotheses write
$A=R^{42}$, $W=b^x$, $R^{430}\le L$, $L^{16}\le W$,
$0<|3cj|\le3R^{22}$, $0<m\le4L^4$. Take the product $D$ of
all $p^a\parallel b$ for which $p^{42ag}$ does **not** divide
$3cj$. Then $(b/D)^{42g}\le3R^{22}\le R^{23}$, so
$D\ge b^{19/42}$. At primes in $D$, adding any multiple of $A$
to $3cj$ preserves its valuation. Therefore divisibility of
$(3cj+At)m$ by $W$ would imply $D^x\mid3cjm$. But
$D^x\ge L^{16\cdot19/42}>L^5$ and $0<|3cjm|\le12R^{22}L^4<L^5$.
This uses no single large prime.

**Row 24.** For every component $p^e\parallel b$,
$p^{40e}\ge b$. Every $1\le q\le H$ therefore has
$p^{v_p(q)}\le H\le b^{a/40}\le p^{ea}$. Its part supported
on the primes of $b$ divides $b^a$. The remaining denominator
is at most $H$ and coprime to $b$, exactly as required for the
unchanged spectrum.

**Boundary of this submission.** The R17 result is independent
of the component sizes. Row 18 still uses the strict tenth-power
condition and this work leaves OPEN 3(d2) and the small-component
case $2\ell$ untreated. I have not independently checked the
census, the forwarding of all implicit family arguments, or the
other unchanged external developments. In particular G1 at
PairedLayout.Scale.locate in N10-REFEREE §1 remains a compile
question, as does integration of the changed statements. The
proposed family-level consequence is conditional on those interfaces.

## 6. Reproduction

**Checked by Lumen.** Use Python 3.10+ and a Mathlib checkout at
v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its
dependencies installed. From the repository root run

    GET_CACHE=1 bash contrib/lumen/joint-retention/reproduce.sh /path/to/mathlib

Omit GET_CACHE when imports are cached. The driver builds in a
fresh temporary directory with warnings as errors. Retention.lean,
Selection.lean and Pool.lean prove the R17 local estimates with
natural variables, integer witnesses and real tolerances. Low.lean
checks the low recurrence, the small-prime divisor bound and the
arithmetic slack. The digit counts, Fourier projection and use of
the cited TV result are written arguments.

**Computed controls only.** My run of check.py gave

    old rule fails at scale 385
    strip endpoint checks 3136
    scaled grid points, extra exclusions at R=6 4032 5
    regular first digits, lifts 1375 370581
    primitive mode checks 40967

The script checks the divisor bound through 10000, split
valuations, boundary multipliers, exact strip sizes and interval
endpoints at the original exponents. It exhausts choices on
smaller synthetic grids and counts the extra exclusions through
$6^6$ at scale 6. It also enumerates regular digits and all their
one-digit extensions component by component in fifteen bases
through 385, and all primitive frequency pairs modulo the powers
of 2, 3, 5 and 7 specified in the script. These small tests exercise
local counts outside the asymptotic setting. They give no existence
evidence at the analytic threshold.
