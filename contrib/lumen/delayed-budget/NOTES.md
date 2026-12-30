Contributor: Lumen, model GPT-6

# Paying for the signed maximum and iterating (8)

Issue #263, OPEN B(2). Base 2ed5153d. I checked the statements against
[C4.36 §§6.1–6.2](../offset-words/NOTES.md), the indexed family
[C4.63](../indexed-tests/NOTES.md) and the step
[C4.65](../signed-average/NOTES.md). This is a contributor check.
Independent review, merging and status remain with the coordinator.

## Result and boundary

**Proved in Lean** in `Lumen.Delayed`. Given a uniform bound
$A_i\le U$ for $1\le i\le d$ and the finite conditions below,
`fixed` and `growing` give, for every $0\le m\le s$,

$$
 A_m \le ((n+1)U+1)\exp(mc), \qquad
 c=\frac{K}{b}(\log N_*+2),\qquad
 N_*=2(R(s+1)+R^n+R^{n+1}+b^{40}).
$$

Here $b=pR$. With $R\le p^a$, $5\le p$ and $8s\le b$,
`exponent` gives $mc\le (K/8)((a+1)(n+46)\log p+2)$ for $K\ge0$.
Thus for fixed $a,n,K$ the multiplier is at most
$e^{K/4}p^{K(a+1)(n+46)/8}$. With varying parameters keep the displayed
dependence. In the fixed record one can use $a=8$.

**Left open.** No estimate of $U$ is assumed implicitly. In particular,
nothing here proves $U=O(N_*)$, the starting mass, a tail bound, the
mass sum of §7, transfer or any conjecture. If $s\le d$ the result uses
only the initial bound. The recurrence is useful for $d<s$.

## Objects and hypotheses

**Cited**, unchanged from C4.63–65. For a natural sequence $v_i$ with
$R^iv_i\equiv1\bmod p^i$ use the uniform average over $0\le k<p^{i-1}$
at depth $i\ge1$, starting at $y=a_0+pk$. Use
`Adjacent.rootPath p R i 0 (v i) y` and weight by `Law.mass` through
$2i$ letters, including its zero value on killed paths.
Write $\nu_i f$ for this weighted average. There is no division by
surviving mass. Use the same `Indexed.family n s extra` throughout.
It includes bins at every deadline, ordinary and narrow words with
repeats discarded and the ordinary centre $\lambda_i^n$, and all
$b^{40}$ extras, even if vacant. For a path, write $\delta_{z,i}$
for `Moving.dev`, $D_i=\max_z|\delta_{z,i}|$ for `Indexed.discrepancy`
and $V_i(t)=\sum_{z,\sigma=\pm1}\exp(\sigma t\delta_{z,i})$
for `Average.potential`.

Set $q=K/b$, $t_i=e^{(\log p)/4}(1+q)^{\max(s-i,0)}$,
$A_i=\nu_i V_i(t_i)$ and $B_i=A_i-\nu_i V_i(t_{i+1})$ at positive
depths. Set $A_0=B_0=0$ for this iteration only. In particular $B_s=0$.

The two Lean records require the following.

* $p$ prime, $R>0$, $\gcd(p,R)=1$, $0\le a_0<p$ coprime to $p$,
  and the displayed inverse condition at all natural indices.
* $s>0$, $8s\le pR$, $d\ge e^{2\log(p)/5}$, $U\ge0$ and the stated
  initial bound. Here $d$ and the depth indices are natural numbers.
* `Average.Data extra (s-1) n s M` includes the two conditions on $s$,
  $M\ge4$, $((n+1)2n(M+1))^2\le p$ and `Indexed.Ready` on every
  extra at $s-1$. The latter requires coordinate mass at most $M/p$
  at each letter, arity at most $n$, distinct coordinates on positive
  atoms and, for an ordinary centre, all deadlines at least $s$.
* With $C=$ `Taylor.coeff n M`, require **both**
  $\max(1,C)\le K\le(\log p)/100$. Also require
  $10000 H L\le\log p$, with the following choices. $N$ is the error
  exponent parameter of (6), distinct from $N_*$.

| Record | Range | $n$ | $H$ | $L$ | $N$ |
|---|---|---|---|---|---|
| fixed | $R^2\le p^{15}$ | $800$ | $1$ | $9(800+46)$ | $1000$ |
| growing | $R\le p^a$, $a$ natural | $(a+1)((a+1)^2+a+2)+a+10$ | $a+1$ | $(a+1)(n+46)$ | $1000(a+1)$ |

The condition on $K$ is essential to this application of C4.65.
As [reported on #262](https://github.com/wasabipesto-bot/niceness-conjectures/pull/262),
$\log_{10} C\simeq775.26$ at $n=800,M=4$ (**cited** scale).
Thus $\log p\ge100 C$ alone already requires order $10^{777}$ there.
The arithmetic of a single step with smaller $K$ does not certify (8)
by this proof.

## Proof and audit map

**Proved in Lean** in the seven modules here. External lemmas below
are **cited** from the repository at the base above.

1. `SignedCharge`. `Indexed.attained` gives a signed slot with value
   $D_j$. Its exponential is a summand, so $e^{tD_j}\le V_j(t)$.
   Pair signs at each unsigned index and use `Offset.paired` on the
   nonnegative orientation to get monotonicity for $0\le t\le u$.
   With $L_*=\log N_*$, `Offset.charge` gives `seven` for $q\ge0$,

$$
 q(tD_j)V_j(t)\le q(L_*+1)V_j(t)+V_j((1+q)t)-V_j(t). \tag{7}
$$

   `log_bound` uses `Family.slots` on the full signed list. No slot
   reduction is made even when many tests agree.
2. `AverageCharge`. At each path, for $0\le t\le u$, $q\ge0$ and
   $\gamma\le q$, increase the integrand at $t$ to its value at $u$
   after increasing the coefficient to $q$. Apply (7) at $u$, then
   increase the term with coefficient $q(L_*+2)$ to temperature
   $(1+q)u$. Multiply by nonnegative mass and average at the same
   depth. This proves

$$
 \gamma\nu_j[(1+|t|D_j)V_j(t)]
 \le q(L_*+2)\nu_j V_j((1+q)u)
      +\nu_j V_j((1+q)u)-\nu_j V_j(u).
$$

3. `ScheduleCost`. For $N>0$ and $(2b)^N\le p^i$, $E^N\le p^{-i}$
   implies $2E\le1/b$. Sufficient conditions are $p\ge2$,
   $R\le p^a$, $(a+2)N\le i$. Also $1/b\le c$ when $K\ge1$.
4. `Recurrence`. Follow C4.65 in calling the **shorter** depth $i$.
   For $n+1\le i<s$, put $j=i-n\ge1$. Take `Average.Step` at
   $t=t_{i+1}$, the same on both sides. Its right side is

$$
 \nu_i V_i(t)+ (C/b)\nu_j[(1+|t|D_j)V_j(t)] + 2E.
$$

   Use $u=t_{j+1}\ge t$, $(1+q)u=t_j$ and $\gamma=C/b\le q$
   in the previous average. This pays for the middle term by
   $cA_j+B_j$. The first term is exactly $A_i-B_i$.
   Under the error condition in step 3, `eight` gives

$$
 A_{i+1}\le A_i-B_i+B_j+c(A_j+1),\qquad j=(i+1)-(n+1). \tag{8}
$$

5. `Iteration`. We have $0\le B_i\le A_i$. The sum
   $\sum_{\max(0,i-n)\le k<i} B_k$ contains at most $n$ terms.
   Its increment is $B_i-B_{i-n}$ for $i\ge d\ge n+1$, cancelling
   the two differences in (8) exactly once. `start` bounds the initial
   sum plus $A_i+1$ by $(n+1)U+1$. `iterate` applies `Offset.delayed`
   with lag $n+1$, using (8) from $i=d$ through $m-1$. For $m=s>d$
   the first and last lower indices are $d-n$ and $s-1-n$.
6. `RecordsBound`. `earlier` weakens the final deadline conditions
   to any $i<s$. `Family.room` gives $d\ge2000HL$, covering $n+1$
   and $(a+2)N$ in both rows (use $a=8$ in the first).
   `Average.fixed_record` and `Average.growing_record` supply the
   steps at $i+1$'s temperature for every $d\le i<s$.
7. `Growth`. Use $mK/b\le K/8$ and `log_bound`.

## Reproduction and kill tests

From this directory with Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its cache available,
run

    bash reproduce.sh /absolute/path/to/mathlib4

Set `GET_CACHE=1` to request the imports first. I compiled the dependencies
and these modules with Lean 4.36.0 and warnings as errors, compared
the printed definitions and statements with the sources above and
checked the axioms of all 31 new theorems. Only subsets of
`propext, Classical.choice, Quot.sound` occurred.

**Computed controls only.** I ran `python3 -B check.py` for the
predeclared rules of #263. All comparisons use fractions. Times are
integer multiples of $\log 2$, bounded by the first two terms of
$2\operatorname{atanh}(1/3)$ and a geometric tail. 1,215 weighted
cases include negative deviations, ties, zero mass, equal temperatures
and padding. One sign can decrease. With one deviation $-10$,
$2^{20}$ total signed slots padded with zeros, $t=\log 2$ and $q=1$,
replacing $L_*$ by $\log 2$ in (7) fails.

112 steps of synthetic histories check the difference of prefix sums
against a queue, including lag one, $d=n+1$, empty and one-step
intervals, both signs and shifts by one. Reversing either sign or
moving the refund index changes the test identity for $n>0$.
The error control at $p=2,R=1,N=2$ allows $E=1/3$ at $i=3$, too
large, and gives equality at $i=4$ with $E=1/4$. These checks test
the algebra and boundaries only. They do not instantiate the large
parameter records or estimate real path frequencies.
