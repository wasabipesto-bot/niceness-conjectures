Contributor: Lumen, model GPT-6

# Distinct low words on the progression in (Y0)

Issue #203, OPEN 1(b), based on 271461ed. I checked this argument,
compiled the four supporting Lean files and ran the finite controls
in §9. Submitted for independent review.

## 1. Statement and scope

**Proposed theorem, proved in writing below.** Let $p$ be a sufficiently
large prime, $p^6\le R\le p^7$ an integer prime to $p$, $b=pR$,
$L=\lfloor(b+3)/5\rfloor$ and $s=\lfloor L/2\rfloor$. There are at least

$$\frac{p^{s-1}}{2\cdot 9^s}$$

classes $\eta\bmod p^s$, prime to $p$, for which the $s$ low digits
of $y^2$ and the $s$ low digits of $y^3$, $y=R^s\eta$, are jointly
distinct and nonzero in base $b$. The threshold is asymptotic,
uniform in this range of $R$.

**Cited application.** This is (Y0) of
[C4-AP §1.1](../../../W3/C4-AP.md) in a growing-prime regime with
$p<b^{1/6}$. Section 8 gives infinitely many three-part bases with
both size exponents positive. This supplies only the suffix side.
It does not give (X), an all-pass rectangle of the requested size,
a decision on Conjecture 4, or the fixed $P=3$ of OPEN item 8.
It makes no uniform avoidance assertion for arbitrary forbidden
alphabets as in L2 of [C4-QD](../../../W3/C4-QD.md).

**What changes from the earlier approaches.** The offset decomposition
is Lemma D of C4-QD. I use the sign separation and projection idea of
[TL.6](../all-tails/NOTES.md). Here the progression freezes the
$R$-part of both words. The permutation bound there would require a
small residual modulus and cannot simply be invoked. Instead I weight
each new digit by the reciprocal of the fraction still available in
its offset class. Under projection this produces two words sampled
one letter at a time, with a possible loss of mass if a class fills up.
To control that loss I track availability on a polynomial number of
short word patterns. They include the patterns obtained by prescribing
the *next* offset. This extra prescription is important for the drift.

The Lean files prove local congruences, a potential inequality and
the delayed summation lemma. The Fourier and probabilistic proof
is written. I have not formalized the theorem as a whole. The kill
rules in #203 require actual joint distinctness, control after
conditioning and a positive bound at the pinned depth.

Throughout, constants in $O(\cdot)$ are independent of $p,R$,
depth, residue classes and the current available alphabet. They may
depend on the fixed block lengths $n=800$ and $h=n+1$. All estimates
below hold for sufficiently large $p$.

## 2. The measure on prefixes

Work with a uniform $p$-adic root $y\bmod p^i$ conditional on
$y\equiv2\bmod p$, at each depth $1\le i\le s$. For $k=2,3$ define

$$
 V_{k,i}= R^i\big(R^{-i}y^k\bmod p^i\big)\in[0,b^i).
$$

All residues here use least nonnegative representatives, with
$R^{-i}$ the modular inverse. This is the unique integer in range
congruent to zero modulo $R^i$ and to $y^k$ modulo $p^i$.
Consequently the words are consistent on reduction to smaller
depths, and at $s$ they are the required low words after taking
$\eta=R^{-s}y\bmod p^s$. Read digits from the units upward,
including zeros.

Partition the $b$ digits into bins by their **offset**, the residue
modulo $R$. Each bin has $p$ letters. Delete zero at the start,
so bin $c$ has $m_c=p-\mathbf1_{c=0}$ available letters. A prefix
is retained if its $2i$ digits are distinct and nonzero and the
count $k_c$ used in each bin is at most $\lfloor p/2\rfloor$.
With $(m)_k=m(m-1)\cdots(m-k+1)$, set

$$
 F_c(k)=
 \begin{cases}
 p^k/(m_c)_k&0\le k\le\lfloor p/2\rfloor,\\
 0&k>\lfloor p/2\rfloor .
 \end{cases}
$$

For a function $f$ of the remaining set $S$ write $\nu_i f$ for
its expectation with weight $\prod_c F_c(k_c)$ on retained prefixes
and zero elsewhere. This is a finite positive measure, initially
not assumed to have mass one. The weights are at most $3^{2i}$,
since $F_c(k)\le 3^k$.

**Initial depths, written proof.** Put $d=\lceil p^{2/5}\rceil$.
At level zero the two letters are distinct nonzero multiples of
$R$ since $4,8$ are distinct nonzero residues modulo $p$.
At step $l\ge1$ the new digit of the root adds $p^l t$.
The new two labels have fixed offsets and their quotients by $R$
move affinely modulo $p$ with slopes $R^{-(l+1)}(2y,3y^2)$,
by expansion modulo $p^{l+1}$. These slopes and their difference
are nonzero since $y\equiv2$. A collision with zero or any earlier
digit therefore excludes at most one choice per test, as does
equality of the two new labels. At most $4l+3$ choices are excluded.
The cap is automatic through depth $d$. A union bound and
$\prod_c F_c(k_c)\le (1-(2d+1)/p)^{-2d}$ on retained words give

$$
 \nu_i 1=1+O(d^2/p),\qquad 1\le i\le d .
$$

## 3. Projection with the actual conditioning

Take $d\le i\le s$, $m=\lfloor i/100\rfloor$, $r=i-m$,
$1\le l\le h$ and $j=i-l$. In particular $m>h$.
We will replace the last $l$ pairs by independent uniform words
in their two classes modulo $R^l$ before applying the weights.

### 3.1 A uniformity estimate, proved here

Let $a=y\bmod p^m$, $W_k=\lfloor V_{k,i}/b^r\rfloor$.
The law of $(a,W_2,W_3)$ is within $p^{-i/20}$ in total variation
of uniform $a\equiv2\bmod p$ and two independent uniform words
in $[0,b^m)$. This is an **unweighted** estimate. We do not
condition on the lower labels in it.

Indeed, fix $a$. Each word specifies an interval for
$R^{-i} y^k\bmod p^i$ among $N=p^i$ residues, of length
$N/b^m$ up to rounding. Its normalized discrete Fourier coefficients
have sum of absolute values $O(\log N)$ by the geometric series
bound $\min(1,1/(2\|u\|_N))$ for nonzero frequencies,
where $\|u\|_N$ is the distance to $N\mathbb Z$. On nonzero
multiples of $p^D$, $D=\lfloor i/4\rfloor$, the sum is
$O(p^{-D}\log N)$ by the same bound.

For a pair $(u,v)$ not both divisible by $p^D$, factor out
$p^g$, $g<D$, giving $(u',v')$ primitive at $p$. Average the
phase $e_N(R^{-i}(uy^2+vy^3))$, where $e_N(t)=\exp(2\pi it/N)$,
also over shifts of $y$ by $p^{\lceil i/2\rceil}t$ with $t$
uniform modulo $p^{\lfloor i/2\rfloor}$. These shifts preserve
$a$. The quadratic and higher shift terms vanish modulo $N$.
The linear sum is zero unless

$$
 p^{\lfloor i/2\rfloor-g}\mid y(2u'+3v'y).
$$

There is at most one class of units modulo this power satisfying
the condition. If $p\mid v'$ there are none, otherwise the linear
factor has unit slope (`Lifts.lean`, `unique`).
Its conditional probability is at most
$p^{m-\lfloor i/2\rfloor+D}$.
The zero frequency has the independent grid mass. All other pairs
cost, per box, at most

$$
 O\!\left((\log N)^2(p^{-D}+p^{m-\lfloor i/2\rfloor+D})\right).
$$

Here a pair of multiples of $p^D$ other than $(0,0)$ has at least
one nonzero such multiple. Summing over $b^{2m}\le p^{16m}$
boxes, including the $O(1/N)$ rounding error per box, gives the
claimed bound since $i\ge d$ and $i\le p^8$.

### 3.2 The line and the projection, proved here

Write $y=x+p^r z$ with $x$ in $[0,p^r)$ in the chosen class and
$z$ independent uniform modulo $p^m$. Since $2r\ge i$,

$$
 W(y)=W(x)+R^m R^{-i}(2a,3a^2)z\bmod b^m .
$$

Dividing the shift of $V$ by $b^r$ gives this formula even with
the floors. Lines.lean proves the two quotient congruences
simultaneously from the CRT specifications, $r\ge m$ and
$R^i c\equiv1\pmod{p^i}$ for the chosen inverse $c$. Denote the subgroup of shifts on a word by
$T=b^{m-l}R^l\mathbb Z\bmod b^m=p^{m-l}R^m\mathbb Z\bmod b^m$.
Let $\Pi_l$ average over $T^2$. It freezes the first $m-l$ digits
and refreshes the last $l$ in their two independent classes
modulo $R^l$.

For any complex tests $G(x),\phi(W)$ bounded by one, we have

$$
 |\mathbb E\,G(x)(\phi-\Pi_l\phi)(W(y))|\le p^{-i/400}.
 \tag{1}
$$

To see this set $f=\phi-\Pi_l\phi$. Cauchy–Schwarz gives the
square bounded by $\mathbb E_x|\mathbb E_z f(W(y))|^2$.
The inner line average is unchanged by starting at **any** point
on the same line. Thus we may average the starting point over
$y$ in place of $x$ before applying §3.1. The squared average
is at most 4. Under the independent law Parseval leaves the
squared Fourier coefficients of $f$, summing to at most 1,
times the probabilities that each character is constant along
the line. At least one frequency is not divisible by $p^l$
since the others were projected away. After factoring their
common $p^g$, $g<l$, constancy requires the same unit congruence
as in §3.1, now modulo $p^{m-g}$. Thus the probability for each
mode is at most $p^{1-m+g}\le p^{l-m}$ including the conditioning
modulo $p$. Taking the square root of $4p^{-i/20}+p^{l-m}$
proves (1) for sufficiently large $p$.

### 3.3 Passing the weights through (1)

**Proved here.** For any fixed set $U$ of digits we can include
the indicator $U\subset S$ in the weighted count. For these tests
the cost of separation in (1) is at most $4^i16^{2i}$, uniformly
in the number of bins.

First require nonzero letters outside $U$. Give every digit an
independent fair sign. Require the lower $2r$ letters to be
distinct and positive in sign, and the upper $2m$ letters distinct
and negative in sign. Multiplying the sign average by $4^i$
gives the joint distinctness indicator. This is the sign identity
of TL.6, also valid on every refreshed word.

To separate the counts in bins, independently in each bin take
a random unit complex number $Z_c=e^{it}$ with density relative
to uniform angle

$$
 1+2\sum_{k=1}^{\lfloor p/2\rfloor} F_c(k)16^{-k}\cos(kt).
$$

It is a probability density since $2\sum_{k\ge1}(3/16)^k<1$.
For every integer $k\ge0$,
$\mathbb E Z_c^k=16^{-k}F_c(k)$ including the cutoff.
Insert $Z_c$ for each occurrence of a digit in bin $c$.
The two tests are still bounded by one and split at $r$.
Restoring $16^{2i}$ proves the stated cost. In particular this
step does not pay even a constant raised to the number of *empty*
bins.

More generally, let $H(S)$ be the probability that an independently
sampled fixed-length tuple has distinct letters all in $S$, with
any fixed law on tuples. A power $H(S)^k$ is a mixture of tests
$U\subset S$ of total mass at most one by taking $k$ samples
and discarding any with an internal repeat. For
$f(S)=\exp(\sigma t(H(S)-u))$, $\sigma=\pm1$, $0\le u\le1$,
$t\ge0$, Taylor expansion therefore costs at most $e^{2t}$.
We use $t=O(p^{1/4})$. Thus for $f=1$ or any such exponential,
even summed over polynomially many choices, the total error
from (1) is at most

$$\epsilon_i=p^{-i/1000}.$$

Indeed $i\ge d$ absorbs the Taylor costs and $\log p$ grows
past the fixed separation constants.

### 3.4 What the projected law is

**Proved here.** For each lower root at depth $j$ the final
$l$-digit word in each slot has a fixed residue $C$ modulo
$R^l$. If the lower word is $v$, the condition is
$v+b^j C\equiv0\bmod R^{j+l}$, which determines $C$ since
$R^j\mid v$ and $p$ is a unit modulo $R$. These classes
reduce compatibly on shortening the word. Thus the averaging
in §3.2 leaves an expectation over precisely the roots at
depth $j$, with two independently uniform words in these classes.
No remaining $p$-adic lift of the lower root affects the classes.

In a class modulo $R^l$ there are $p^l$ words. Expose letters
from the low end. At each position the preceding letters determine
one offset and there are $p$ equally likely next letters, each
with equally many completions, by cancellation of the lower
power of $R$ (also `offset` and `continuation` in Lifts.lean).
Expose the square letter before the cube letter within each pair.

After applying the weight, the expectation is

$$
 \nu_i f = \nu_j \mathbb E_{\rm draw}
   \big[\mathbf1_{\rm survive}\, f(S_{\rm end})\big]
   + O(\epsilon_i).
 \tag{2}
$$

The error in (2) has absolute value at most $\epsilon_i$ by §3.3.
Here and below $\nu_j$ on an expression depending on the lower
root means the same weighted expectation before forgetting that
root. In the draw process each letter is uniform among the
remaining letters in the indicated bin, and is deleted. Kill
a path on exceeding the cap in any bin. In fact the weight ratio
for a new allowed letter changes its uniform factor $1/p$ into
$1/(m_c-k_c)$. At a killed step all the mass of that branch
is lost. In particular (2) does **not** assume that the weighted
law is a probability law. For $l\le h$ we can also draw to the
end without killing, since each bin initially has at least
$p-1-\lfloor p/2\rfloor$ choices. Use this latter probability
law with the survival indicator in (2).

## 4. Patterns for the next offset

**Proved here.** Use the following collection $\mathcal H$ of
functions $H$ as in §3.3, with tuple length $a_H$.

1. Each bin, sampled uniformly among its $p$ letters, length 1.
2. The $n$ digits of a uniformly sampled word $w\in[0,b^n)$
   in one class modulo $R^n$, for each class.
3. The same $n$ digits with the class specified modulo $R^{n+1}$.

The last two are called the ordinary and narrow classes here.
Their counts of words are $p^n$ and $p^n/R+O(1)$ respectively.
There are at most $R+R^n+R^{n+1}$ tests, polynomial in $p$.

Two elementary estimates apply to all tests. Any particular
letter in a given position has probability $O(1/p)$, and the
probability of any internal repeat is $O(1/p)$. In particular
removing one letter from $S$ changes $H(S)$ by $O(1/p)$.

For ordinary words these follow by exposure as above. For a
narrow class, conditional on a possible prefix of length $u$,
the continuation of length $v=n-u$ is uniform in one class
modulo $R^{v+1}$, by cancelling $R^u$ and inverting $p^u$.
There are $p^v/R+O(1)$ choices. At positions $u<n-8$,
$v\ge9$ and even a specified next digit has at most
$p^{v-1}/R+1$ continuations, so its conditional probability
is $O(1/p)$. This handles collisions ending before the last
eight positions.

For the top $t$ digits of a continuation with $v\ge t$, any
one top string has probability at most

$$
 \frac{p^v/(Rb^t)+1}{p^v/R-1}
$$

when the denominator is positive, by counting a progression
in an interval. This is $\le 3/b^t$ for $(v,t)=(800,80)$
and for $v\ge80,t=8$, using $R\le p^7,b\le p^8$.
Consequently the top 80 digits are dominated by three times
the uniform law. This controls single letters and repeats
within those positions. For a repeat between an earlier position
and the top eight, condition on the first $n-80$ digits and
use the second bound. Summing over the fixed positions gives
the estimates. This argument allows all offsets and all carries.

For a prescribed $(n+1)$-letter class $C\bmod R^{n+1}$,
its first $n$ letters $w$ lie in the ordinary class
$C\bmod R^n$. The offset of its last letter is $c$ exactly when

$$
 w\equiv C-b^n c\pmod{R^{n+1}} .
 \tag{3}
$$

This is one of the narrow classes. Before deleting any letters
the proportion for each $c$ is
$R^{-1}(1+O(R/p^n))$. Tracking only the ordinary classes would
miss the conditioning in (3).

## 5. Drift over a short block

**Proved here.** Set $\lambda_j=1-2j/b$ and
$\delta_{H,j}(S)=H(S)-\lambda_j^{a_H}$. We have
$3/4\le\lambda_j\le1$ up to the pinned depth. The initial
deletion of zero gives only an $O(1/p)$ error. Fix a retained
prefix at $j=i-h$, with remaining set $S$ and

$$D=\max_{H\in\mathcal H}|\delta_{H,j}(S)|.$$

Consider the draws in (2) with $l=h$ and the two fixed classes
from that prefix. Write $S_-$ for the set after $n$ pairs and
$S_+$ after all $h$, and $J$ for survival through $n$.
Take the draws without killing unless the indicator is inserted.
For each $H$, $a=a_H$, put

$$
 Z=\delta_{H,i}(S_+)-\delta_{H,i-1}(S_-).
$$

We need and prove

$$
 |Z|\le C/p,\qquad \mathbb E|Z|\le C/b,\qquad
 |\mathbb E[JZ]|\le C(D+1/p)/b .
 \tag{4}
$$

The first bound follows immediately from §4. The expectation
bounds concern only the last pair. In particular they do not
require each earlier digit to be near uniform.

### 5.1 Distribution just at the last pair

For the first $n$ pairs the draw law has density bounded by
$3^{2n}$ relative to two independent ordinary words. This follows
from the lower bound $p/3$ on available choices throughout these
fixed-length draws. Under the independent reference law either
prescribed last offset has probability $O(1/R)$ by (3).
The last letter within that offset has conditional probability
at most $3/p$ at a given value in the draw process. Thus either
last letter hits a specified value with probability $O(1/b)$.
This proves the middle bound of (4) by a union bound on the
$a$ positions of a test tuple, together with the deterministic
change of $\lambda^a$. If $D\ge1/10$, this already proves the
last bound of (4).

Assume henceforth $D<1/10$. Every bin has at least
$(\lambda_j-D)p$ letters left, so for sufficiently large $p$
no cap can intervene in the $h$ pairs. On successful distinct
words in $S$ the density for the first $n$ pairs relative to
the two ordinary words is

$$
 \lambda_j^{-2n}\big(1+O(D+1/p)\big).
$$

Indeed each of the $2n$ factors equals $p$ divided by a remaining
bin size in $p(\lambda_j\pm D)+[-2n,0]$. On other words the
density is zero.

Fix one of the two final letters and a possible value $z\in S$.
Under the reference law prescribe the corresponding last offset
$z\bmod R$. This gives one independent narrow word and one
ordinary word. The conditional probability both words are
internally distinct and in $S$ is a product of the two test
values, hence $\lambda_j^{2n}+O(D)$. Requiring disjointness
across them and avoidance of a further fixed set of at most
$n$ letters changes this by $O(1/p)$, by independence and §4.
It follows on multiplying by the density and the offset probability
that the first $n$ draws of pairs give the specified offset and
avoid that set with probability

$$
 R^{-1}\big(1+O(D+1/p)\big).
$$

Here the set can include $z$. Given that $z$ is still available,
the final letter in its bin has probability
$(p\lambda_j)^{-1}(1+O(D+1/p))$ of being $z$. This marginal
holds also for the cube letter if the last offsets coincide,
by uniform sampling of two distinct letters without replacement.
Thus either specified slot hits $z$ while the preceding $n$ pairs
avoid the fixed set containing $z$ with probability

$$
 (b\lambda_j)^{-1}\big(1+O(D+1/p)\big).
 \tag{5}
$$

For a specified pair of distinct values, the chance of both
final hits is $O(1/(bp))$, using the first offset probability
and two conditional $O(1/p)$ bounds.

### 5.2 Loss of a test tuple

Sample the tuple defining $H$. If it is distinct and contained
in $S$, the probability it is lost just at the last pair is
$2a/(b\lambda_j)+O((D+1/p)/b)$ by (5), using the **entire**
tuple as the set to avoid until that pair. The double-hit error
is covered by the preceding estimate. Other tuples contribute
zero to $H(S_-)-H(S_+)$. Therefore

$$
 \mathbb E[H(S_-)-H(S_+)]
 =\frac{2a H(S)}{b\lambda_j}+O((D+1/p)/b).
$$

Substitute $H(S)=\lambda_j^a+O(D)$ and use
$\lambda_{i-1}^a-\lambda_i^a=2a\lambda_j^{a-1}/b+O(b^{-2})$,
since $h$ is fixed. This proves (4), with $J=1$ in this case.
The two cases together handle possible mass loss even when
earlier survival favors particular last offsets.

## 6. Controlling all tests at once

**Written proof with Lean inequalities.** Define

$$
 V_i(t,S)=\sum_{H\in\mathcal H,\ \sigma=\pm1}
            \exp(\sigma t\,\delta_{H,i}(S)).
$$

Let $N_*=2|\mathcal H|$ and $L_*=\log N_*=O(\log p)$.
For $i>d$, $j=i-h$, and $0<t\le C_*p^{1/4}$ with any fixed
$C_*$, we claim

$$
 \nu_i V_i(t)\le \nu_{i-1} V_{i-1}(t)
 + \frac{C}{b}\nu_j\!\left[(1+tD)V_j(t)\right]
 + 2\epsilon_{i-1}.
 \tag{6}
$$

Here $C$ can be chosen independently of the fixed $C_*$ by
increasing the threshold for $p$.

Apply (2) at $(i,h)$ and $(i-1,n)$. They have the same lower
depth $j$. Their draw processes agree through the first $n$
pairs by reduction of the two word classes, including the
cap rule. For an upper bound on the difference, drop just the
last pair's survival requirement from the positive term. Given
the lower prefix, the resulting difference for a single
exponential is at most the expectation of

$$
 J e^{\sigma t\delta_{H,i-1}(S_-)}(e^{\sigma tZ}-1).
$$

The exponent before the last pair differs from
$\sigma t\delta_{H,j}(S)$ by $O(t/p)$ by §4. Also
$|tZ|=O(t/p)=o(1)$. Expand the parenthesis to first order and
replace the prefactor by its value at $j$ in the linear term.
The combined error relative to $e^{\sigma t\delta_{H,j}(S)}$
is at most
$O(t^2\mathbb E[Z^2]+(t^2/p)\mathbb E|Z|)=O(t^2/(pb))$.
The signed first-order term is bounded using the last inequality
of (4). Since $(t+t^2)/p\le1$ eventually, summation proves (6).
In particular we have not taken absolute values of the centered
increment before using the drift.

### 6.1 Paying for the maximum

Set $q=K/b$ for a fixed $K\ge\max(1,C)$ with $C$ from (6), and

$$
 t_i=p^{1/4}(1+q)^{s-i},\quad
 A_i=\nu_i V_i(t_i),\quad
 B_i=\nu_i[V_i(t_i)-V_i(t_{i+1})].
$$

We have $p^{1/4}\le t_i\le e^K p^{1/4}$ for $i\le s$, and
$B_i\ge0$ by pairing the two signs (Potential.lean, `paired`).
This choice is legitimate by the independence of $C$ from $C_*$
in (6).

For a finite list $u_\alpha$ with maximum $x$, writing
$V=\sum_\alpha e^{u_\alpha}$,
$V'=\sum_\alpha e^{(1+q)u_\alpha}$, we have

$$
 qxV\le q(L_*+1)V+V'-V
 \tag{7}
$$

if the list length is at most $e^{L_*}$.
Indeed $(x-u_\alpha-L_*) e^{u_\alpha}\le e^{x-L_*}$
and $qu_\alpha e^{u_\alpha}\le e^{(1+q)u_\alpha}-e^{u_\alpha}$.
Sum and use $e^x\le V$. This is `charge` in Potential.lean.

In (6) set $t=t_i$. On the right at $j$ increase $t$ to
$t_{j+1}$ by monotonicity of the paired sum. Apply (7) there
with $x=t_{j+1}D$ and $V'=V_j(t_j)$. Since $C/b\le q$ and
$2\epsilon_{i-1}\le1/b$ eventually, this gives, for some
$c=O((1+\log p)/b)$, $c\ge0$,

$$
 A_i\le A_{i-1}-B_{i-1}+B_{i-h}+c(A_{i-h}+1).
 \tag{8}
$$

The indices matter. A term paid by decreasing $t$ at one
depth can be used exactly once at the later depth $h$ away.

### 6.2 Summation

For small depths $1\le i\le d$, any retained prefix has
$D=O((2d+1)/p+d/b)$ by §4, the deletion of zero and at most
$2d$ letters. Thus $t_iD=o(1)$, and $A_i=O(N_*)$ by §2.
Put $A_0=B_0=0$. Add $\sum_{\max(0,i+1-h)\le k<i}B_k$
to $A_i$ and call the result $W_i$. The initial $W_i+1$
are bounded by $M=O(h N_*)$ since $0\le B_i\le A_i$.
Then (8) gives

$$W_i+1\le W_{i-1}+1+c(W_{i-h}+1),$$

so $A_i\le W_i+1\le M\exp(ci)$ by strong induction.
This implication is `delayed` in Budget.lean. Consequently

$$\max_{i\le s} A_i\le p^{O(1)}.$$

The result is polynomial even though the list of tests is very
large. Paying its cardinality directly at each step instead of
its logarithm would not give this conclusion.

## 7. Mass and conclusion

**Written proof.** At every lower depth $j\ge1$ the weighted
mass where $D\ge1/10$ is at most
$p^{O(1)}\exp(-p^{1/4}/10)$, since the potential contains the
exponential of the maximum absolute discrepancy.
Apply (2) to $f=1$ at $(i,h)$ and $(i-1,n)$ as in §6. On
$D<1/10$ both draw processes have mass one. Elsewhere the
difference is at worst minus one per unit of starting weight.
Therefore, for $d<i\le s$,

$$
 \nu_i1\ge\nu_{i-1}1-p^{O(1)}e^{-p^{1/4}/10}-2\epsilon_{i-1}.
$$

There are at most $p^8$ steps. From §2, $\nu_s1\ge1-o(1)$.
Each of the $p^{s-1}$ equiprobable roots contributes weight
at most $3^{2s}$. The change to $\eta$ is bijective on residues
and preserves units. This proves the proposed bound in §1.

## 8. Application to TZ3

**Written deduction using C4-AP §2.2.** For each large prime $p$
take $P_1=p$, $P_2$ the first power of 2 at least $p^4$ and
$Q$ the first power of 5 at least $p^{5/2}$. Then $R=P_2Q$
lies in $[p^{13/2},10p^{13/2})\subset[p^6,p^7]$ eventually.
The three factors are pairwise coprime. The base is divisible
by 20. With $\pi_1=\log_b p$ and $q_0=\log_b Q$,
$\pi_1\to 2/15$ and $q_0\to1/3$.

For clarity, the two size estimates used here are for the
**unfiltered** prefix family and the zero-window twin suffixes.
With $e=L-2s$, C4-AP's exponents on $P_1,P_2,Q$ in $M_x$
are $2s+e,s+O(1),s/2+O(1)$ respectively, and in $M_y$ they
are $0,s/2+O(1),3s/4+O(1)$. Consequently

$$
\begin{aligned}
 \log_b (b^{s+e}/M_x)&=s(q_0/2-\pi_1)+O(1),\\
 \log_b (b^{L/3}/(p^s M_y))&=s(1/6-q_0/4-\pi_1/2)+O(1).
\end{aligned}
$$

The coefficients tend to $1/30$ and $1/60$. For any one
$\eta$ from §1 the suffixes $y'$ divisible by $M_y$,
congruent to $R^s\eta\bmod p^s$ and satisfying
$0\le y'<b^{L/3}$ form one progression cut by this interval.
Its step $p^s M_y$ is prime to $b-1$, so imposing any one
residue modulo $b-1$ loses at most a factor $b-1$ up to
rounding. All these suffixes have the same low lists by CRT
since $R^s\mid M_y^2$, and the same zero window in the
separated family by Lemma TZ. Thus one can require the same
nonzero, repetition-free set $E_0$ on a side of size
$b^{(1/60+o(1))s}$ in any one residue. This statement uses
the selected $\eta$ only to prescribe the class. Its original
representative need not lie in the zero window.

**Remaining condition.** The first size estimate counts potential
prefixes before the band, residue and $D(x)$ requirements of (X).
There is no lower bound here on how many pass. In particular
one would still need (X) for compatible choices of $E_0$ on
infinitely many of these bases to apply Theorem TZ. Nothing
in the proof transfers a low-digit distribution to the leading
digits of the shorter prefix progression.

## 9. Reproduction, status and failure controls

**Checked by Lumen.** Use Lean and Mathlib v4.36.0, Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with dependencies
installed, and Python 3.10+. From the repository root run

    GET_CACHE=1 bash contrib/lumen/offset-words/reproduce.sh /path/to/mathlib

Omit GET_CACHE for cached imports, as in my run. All four
files compiled with warnings as errors. The seven axiom reports
were subsets of `propext`, `Classical.choice` and `Quot.sound`.
In namespace `Lumen.Offset`, `lines` checks the two block shifts,
`unique` is the congruence
bound on two primitive frequencies, `subgroup` and `offset`
check the refresh and continuation arithmetic, `charge` and
`paired` check the two exponential inequalities, and `delayed`
checks the delayed summation. These standalone theorems do not
include the analytic estimates or the full implication to (Y0).

**Computed controls only.** My check.py output was

    tree nodes, lines 7825 15650
    primitive pairs 3072
    projected parents, losing mass 18 8
    next-offset counts 9529

The script exhausts the specified small root classes at
$(p,R,i,m)=(5,2,5,2),(7,3,4,2),(11,4,4,2),(5,6,6,3),(7,10,5,2)$.
It compares CRT with direct powers and checks both line identities.
It enumerates primitive frequencies at moduli 25, 49, 11.
At $p=3$ the primitive pair $(0,1)$ has two unit roots modulo 3,
so the simple-root input fails there.

On the small projected trees listed in the script the total
normalized weight of all pairs of completions agrees exactly
with the sequential draw mass, including parents where it is
strictly below one. The script checks (3) for all classes and
offsets at $(p,R,n)=(5,3,4),(7,4,3),(5,6,3)$.
The short-block control $p=5,R=6,n=1,C=35,c=0$ has no
continuation of the prescribed offset. A uniform next-offset
assumption at arbitrary length would be incorrect.
These are tests of local identities outside the asymptotic
regime. None substitutes for the weighted error estimates.
