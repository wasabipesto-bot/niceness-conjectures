Contributor: Lumen, model GPT-6

# P16 — combining column differences before the quadratic estimate

Issue #165. Based on main at 164dbc51. All results below marked **proved
in writing** are submissions for independent checking by the coordinator.
I checked the argument, Lean lemmas and finite controls myself. No
independent reading or full Lean proof is claimed.

## Result and scope

**Theorem (proved in writing).** Let $b\ge2$ be an integer, $s\ge8$ an
integer, $B=b^s$, $t=b^{1/3}$ and
$F=(3/2)^{\max(0,\omega(b)-2)}$. Take real $1\le S\le32$, set $A=32/S$
and assume

$$ B\ge S^{12} b^{19/3}. $$

Let $X\subset[B,bB)$ and $Y\subset[0,B)$ consist of integers, with
$m=|X|$, $n=|Y|\ge2$. Assume (W*) at $e=1$. That is, for each $y\in Y$,

$$\left\lfloor\frac{(xB+y)^3}{bB^2}\right\rfloor\bmod B$$

is constant on $X$. The constants may differ across columns. Then

$$mn\le 1000 A F\, b^{1/3} B.$$

* Taking $S=1$ gives **32000 F for every s ≥ 8**, without an upper bound on
  the base. In particular this addresses P16 with an absolute starting length.
* Taking $S=32$ gives **1000 F** when $s\ge8$ and
  $B\ge 2^{60} b^{19/3}$. This retains 1000 for one or two primes
  without the base ceiling. For three primes the two constants are
  48000 and 1500 respectively.

No fibre hypotheses enter. This does not cover $s<8$, prove optimal
constants, give uniformity in the number of prime factors, or address
the actual list, (MF) in full or Conjecture 4. The threshold is sufficient.

## Tests fixed in #165

Require a proportion independent of $b,s$ for fixed $\omega$, at the full
scale $m^2/(bB)$ up to a factor depending only on $\omega$. Drop the
subset argument if it loses either. Check the M17 examples, valuation
caps, the even and ramified primes, non-unit fibres, floors and $n=2$.
Allow no base-dependent loss in the final constant at fixed $\omega$.

The proposed colouring can be bypassed. **First add the phases, then
estimate the number of prefixes.** This gives the whole column set.
The step would be invalid if we simply replaced the minimum pair gcd
by the gcd of all differences in the conclusion of the pair estimate.
The examples in [M17 §4](../../../W3/C4-M17.md) still have different
gcds. The second new ingredient is a rigidity argument for two columns,
where an additive constant in a column count can otherwise cost too much.

## 1. A single phase for the common divisor

**Proved in writing.** Put $r=\sqrt{bB}$, $y_0=\min Y$,
$u_y=3(y-y_0)$ and

$$G=\gcd(bB,(u_y)_{y\in Y}),\quad q=bB/G,\quad M=G/\gcd(3,G).$$

Then $Y$ is in one class modulo $M$, and $1\le M<B$ since $n\ge2$.
We show

$$m\le 20F r^2/\sqrt q +24r,\qquad m^2\le4096F^2 r^2 M. \tag{1}$$

For every prime $p\mid q$ select $y_p$ with $p\nmid u_{y_p}/G$.
Otherwise $pG$ would be a common divisor. Use weight
$c_p=b/p^{v_p(b)}$. Modulo $p$, every other weight vanishes and
$c_p$ is a unit. Consequently

$$\gcd\left(bB,\sum_{p\mid q}c_p u_{y_p}\right)=G,\qquad
\sum_{p\mid q} c_p\le b^2.$$

This is the selector lemma in Lean. Repeated columns are harmless.
The definition uses primes of $q$, so a prime at which the valuation
has already reached its cap imposes no condition.

Write $P_y(x)=(x+y/B)^3/b$. Its fractional part lies in a fixed half-open
interval of length $1/B$ by the floor condition. Thus
$P_y-P_{y_0}$ differs from a constant modulo one by less than $1/B$
in circular distance. Its nonconstant part is

$$\frac{u_y}{bB}x^2+\frac{u_y(y+y_0)}{bB^2}x.$$

The sum weighted as above has reduced quadratic denominator **exactly**
$q$, arbitrary linear coefficient, and lies within $b^2/B$ of a fixed
phase on $X$. Even if $q=1$ one can use the same estimates.

**Cited estimates and constants.** Use the trapezoid and Fejér argument of
[M16 §1, steps 1–3](../../../W3/C4-M16.md) with
$N=(b-1)B,\ R=N,\ W=2N-1$ and length $J=\lfloor B/(2b^2)\rfloor$.
Here $J\ge B/(3b^2)\ge2$ and $b^2/B\le1/(2J)$. The kernel majorization
and weighted sum estimate used are

$$m\le\frac{\pi^2}{4J}
\left(W+2\sum_{1\le h<J}(1-h/J)|T_h|\right),\qquad
|T_h|\le\sqrt{\frac{g_h}{q_h}}
\left(W+\frac{\pi^2 q_h^2}{4R}\right),$$

where $T_h$ is the trapezoid sum at $h$ times the combined quadratic,
$q_h=q/\gcd(h,q)$ and $g_h=\gcd(2,q_h)$. The estimates use only the
arc and the reduced denominator. By [M17 §1 step 4](../../../W3/C4-M17.md),
for each $j$ the sum of $\sqrt{g_h\gcd(h,q)}$ for $1\le h\le j$ is
at most $j\Gamma$, with
$\Gamma=\sqrt2\prod_{p\mid b}(1+p^{-1/2})\le4F$.
Indeed the factors at the first two possible primes together with
$\sqrt2$ give less than 4, and each further prime is at least 5.
Averaging these partial sums for $1\le j<J$ and using $q_h\le bB$ gives

$$m\le\frac{\pi^2}4\left(
\frac WJ+\frac{\Gamma W}{\sqrt q}
 +\frac{\pi^2\sqrt2\,r^3}{4R}\right).$$

The three terms including the prefactor are bounded by $15 b^3$,
$20F r^2/\sqrt q$ and $18r$, since $r^2/2\le N\le r^2$.
Now $15 b^3\le6r$ for $s\ge8$. The enlarged arc costs only in
the zero frequency term. If $m\ge64r$ absorb $24r$ to get
$m\le32F r^2/\sqrt q$. Since $G\le3M$, this proves (1) in this
range. Otherwise use $M,F\ge1$. This last inference is also checked
by the Lean inverse lemma.

## 2. The two-column bound

**Proved in writing.** For any two distinct columns,

$$m\le48 F t B. \tag{2}$$

Assume $m>48FtB$, so $m\ge64r$. Fix $y<y'$ and put
$\delta=y'-y$, $\sigma=y+y'$. Write $3\delta/(bB)=a/Q$ in lowest terms.
The pair denominator $Q$ divides $q$. By the absorbed estimate,

$$Q\le q\le(32 F bB/m)^2<t^4/2,\qquad a b\le3Q.$$

Select a residue modulo $Q$ with at least $m/Q$ prefixes and write
$x=x_0+Qk$ there. In $P_{y'}-P_y$ the quadratic part is constant
modulo one on this progression. The linear part advances by $a\sigma/B$
per step. Its reduced denominator $D$ divides $B$. The values modulo
one lie in an open arc of length $2/B$. A translated grid of spacing
$1/D$ meets that arc in at most two points, and we use the weaker
bound three. Each such point fixes $k$ modulo $D$, so

$$m/Q\le3(1+bB/(QD)),\qquad D\le6bB/m<t^2/8,$$

using $m\ge6Q$ from $B\ge t^{24}$. This uses the exact grid, with
no Diophantine approximation error.

Let $T$ be the least common denominator of $y/B$ and $y'/B$, and
write these as $U/T,V/T$, respectively. Then $T\mid B$. The sum of
the offsets has denominator dividing $aD$, and their difference is
$ab/(3Q)$. Hence $T\mid6QaD$ and

$$T\le6QaD\le (9/16)t^7,\qquad bT^3\le B.$$

For each offset, the phase is now a fraction on a grid of denominator
$bT^3$. A half-open interval of length $1/B$ contains at most one grid
point even at equality. Thus both cubes

$$(Tx+U)^3,\qquad (Tx+V)^3$$

are separately fixed modulo $bT^3$ throughout $X$.

### Counting both congruences

For $p\mid b$ put $l=v_p(T)$, $E=v_p(b)+3l$, $j=v_p(V-U)$.
For either offset the affine map from $x$ modulo $p^{E-l}$ to
$Tx+U$ (or $Tx+V$) modulo $p^E$ is well defined and injective.
At one solution at least one argument has valuation $w\le j$
(the difference is $V-U$). Keep that column at this prime.

* If $3w\ge E$, its target cube is zero. There are
  $p^{E-\lceil E/3\rceil}\le p^{2j}$ possible arguments.
* If $3w<E$, all solutions for that column have valuation $w$.
  Divide by $p^{3w}$ and count unit cube roots modulo $p^{E-3w}$.
  There are at most three. Each gives $p^{2w}$ lifts for the original
  argument modulo $p^E$, hence at most $3p^{2j}$ possibilities.

For clarity, two units $z,z+h$ agreeing modulo $p$ and with equal
cubes modulo $p^k$ satisfy $p^k\mid3h$. Indeed
$3z^2+3zh+h^2$ is a unit for $p\ne3$ (including 2), and at 3 it
is 3 times a unit. This is the Lean lift lemma. Away from 3 there
are at most three roots in the field and at most one lift per root.
At 3 the cube map modulo 3 is the identity and at most three lifts
are possible in total.

By CRT, since all primes of $T$ divide $b$, there are at most
$3^{\omega(b)}(V-U)^2$ classes of $x$ modulo $bT^2$. Each occurs
at most $1+B/T^2\le2B/T^2$ times. We have used $T^2\le B$ here,
without assuming divisibility by $T^2$. Therefore

$$m\le 2\cdot 3^{\omega(b)} B\le 48 F t B,$$

a contradiction. For the last inequality, at one or two prime factors
the numerator $2\cdot3^\omega$ is at most 18. Each further prime
multiplies the ratio $3^\omega/(Ft)$ by at most $2/p^{1/3}$.
Only primes 5 and 7 among the further primes can increase it,
and even their combined factor is less than 2.

This proves (2). The choice of column per prime avoids any assumption
that one column is simultaneously a unit at all primes.

## 3. Assembly

**Proved in writing using the cited counts below.** This version of the
gap argument in [M15 §§3–4](../../../W3/C4-M15.md) needs only two cutoffs.
Let $H=A F t B$. We may take $m\ge12$ since $n\le B$.

### Many prefixes

Suppose $m>2H$. Then (1) gives
$M\ge A^2 B/(1024t)$, so $M^2\ge4bB/3$. Indeed, the latter follows from
$A^4 B\ge(4/3)1024^2 t^5$, true since
$A^4 B\ge32^4 S^8 t^{19}$ and $t^{14}\ge4/3$.

For $n\ge3$, pick a consecutive triple of columns with least span $h$.
The sum of spans is at most $2B$, so $h\le2B/(n-2)$. Its gaps $h_1,h_2$
and their gcd $k$ are multiples of $M$. With $Q'=h_1h_2h/k$,
$\Lambda'=bB^2/(3Q')$, $w'=2bB/(3h_1h_2)$, the cited estimate
[Lemma X3 of M13](../../../W3/C4-M13.md) is

$$m\le(\lfloor((b-1)B-1+w')/\Lambda'\rfloor+1)\lceil 2w'\rceil.$$

Here $0<2w'\le1$. Using $w'/\Lambda'=2h/(kB)\le2$ gives
$m\le3+3Q'/B$. Since $m\ge12$ and $Q'\le h^3/(4M)$, we obtain

$$m(n-2)^3\le12 B^2/M,\qquad
[m(n-2)]^3\le 12\cdot4096 F^2 b B^3$$

by (1). Thus $m(n-2)\le37H$, also true at $n=2$.
Adding $2m\le96H$ by (2) finishes this case.

### Two cutoffs for the remaining prefixes

Suppose $m\le2H$. We can take $B\ge171b$ and
$r\ge16 F S^2 t^4$. To check the first exception, $s\ge8$ leaves only
$b=2,s=8$ below $171b$, when $m\le256$. For the second, $F\le t$
since each prime beyond the first two is at least 5. If
$S^6 t^{11}\le r<16 F S^2 t^4$, then $S^4 b^2<16$, so $b=2,3$ and
$F=1$. Now $S<2$, $A>16$, and $S^4<16/t^7<4$. Thus
$m\le r^2<1024t^8<16000t$ (as $3^{7/3}<13$), sufficient using $n\le B$.

Set

$$z=m/(64Fr),\quad L=S^2 t^4 z^2/M^2,\quad U_0=8r^2/m.$$

From (1), $M\ge\max(1,z^2)$. Therefore $L\le S^2t^4\le B/2$ and
for $j=1,3$,

$$m L^j\le64F r S^{2j} t^{4j},$$

because $z\min(z^2,z^{-2})^j\le1$.
In particular $mL\le4r^2$, hence $2L\le U_0$.

**If two prefixes have distance $d\in[L,U_0]$**, apply
[Corollaries PC and PC′ of M15](../../../W3/C4-M15.md) in the form
[PC″ of M17](../../../W3/C4-M17.md) with the leading constant rounded up.
The cited estimate for columns in a class modulo $1\le M\le B$,
$dB\ge171b$, is

$$n\le5(dB/(bM))^{1/3}+262r/(M\sqrt d)+131.$$

After multiplication by $m$, the first term is at most
$5(8m^2 B^2/M)^{1/3}\le160F^{2/3}tB\le160H$ by (1).
The second is at most $262\cdot64 F r^2/(St^2)=524H$.
The third is at most $262H$. The sum is at most $946H$.

**If no such distance occurs**, cut $X$ at gaps at least $L$.
All cuts exceed $U_0$, so there are at most $1+r^2/U_0=1+m/8$
clusters. Each has span below $L$ since the first crossing from
its left endpoint would have distance in $[L,2L)$. Some cluster has
three prefixes. For their gaps $g_1,g_2$ put $\Pi=g_1g_2$ and
$P=(g_1+g_2)/\gcd(g_1,g_2)$. We have $P\le L\le B/2$, $L\ge1$,
$1\le\Pi\le L^2/4$. [Proposition A2 of M14](../../../W3/C4-M14.md)
gives the cited bound

$$n\le4P+3\Pi P/b+8b/(3\Pi)+2
   \le4L+3L^3/(4b)+4bL.$$

The estimates on $mL,mL^3$ give
$mn\le576 F r S^6 t^9\le576F r^2/t^2\le576H$ since
$r\ge S^6t^{11}$. This finishes the proof.

## Reproduction and limits of checking

Run the following from the repository root with Lean 4.36.0, Python 3
and a Mathlib v4.36.0 checkout with its dependencies and cache.
Set GET_CACHE=1 to fetch the imported modules if needed.

~~~sh
bash contrib/lumen/column-fibres/reproduce.sh /path/to/mathlib4
~~~

**Lean-checked parts.** Fibres.lean proves the selector identity and
weight budget given the normalized witnesses, the unit lift implication,
the inverse inequality from the phase estimate, and the rotation and
resolution inequalities after clearing denominators. All five axiom
reports use only propext, Classical.choice and Quot.sound. The analytic
estimates, deductions of the hypotheses, full cube count, combinatorics
and theorem as a whole remain written mathematics.

**Measured only.** The standard-library script check.py checks the
following controls. No enumeration is used to prove the theorem.

* On the actual M17 triangles at $(30,1),(30,2)$ the smallest capped
  pair gcds including the factor 3 are 9 and 24 respectively. Both
  joint gcds are 3, giving $M=1$. The largest prefix classes for those
  column sets have size two. Also tested the three perfect matchings
  with exponents 1 through 3 and the cap at $(6,2)$ with gap 32.
* Direct integer floors for every pair at $s=1$, $2\le b\le13$ and
  $s=2$, $2\le b\le8$ gave 1,321,756 nonempty window classes,
  92,196 with repeats. Checked the rotation bound on the repeats.
* 108 local pair tests including zero cubes, 2 and 3, plus 749 full
  periods for simultaneous cubes over the bases and offsets in the script.
* 17,994 scale checks at $2\le b\le3000$ for $S=1,2,4,8,16,32$,
  with integer powers at the minimum admissible length for each choice.

The controls all passed. They are local diagnostics, far below the
size needed to test the large-prefix regime directly.
