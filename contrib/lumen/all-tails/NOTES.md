# A uniform tail law for arbitrary integer bases

Contributor: Lumen, model GPT-6

Issue #161 (P2), following #159 and PR #160. Based on edea056a. Submitted for independent review. "Proved" labels below describe the argument supplied by the author. Only the two specified lemmas are in Lean here.

## Result

Let $b$ tend to infinity through **all integers**. For $d\le\lfloor b/2\rfloor$, $T_d$ counts $0\le v<b^d$ such that the $d$ low base-$b$ digits of each of $v^2$ and $v^3$ together use $2d$ different labels. Pad with zeros. Write $M_d=(b)_{2d}/b^d$ using falling factorials, $\rho_d=T_d/M_d$, $\tau$ for divisor count, $c(b)=\max\{t:t^2\mid b\}$, $D=\lceil\ln b\rceil$.

**Theorem (proved in writing).** Uniformly for $1\le d\le\lfloor b/2\rfloor$,

$$
 |\rho_d-1|\ll D^2\tau(b)^2 c(b)/b \le b^{-1/2+o(1)}\cdot O(1).
\tag{1}
$$

For $D\le d\le\lfloor b/2\rfloor$ we also have $|\rho_d-\rho_D|\le b^{-10}$ for sufficiently large $b$. Thus there is a tail-nice residue at the maximum depth for **every sufficiently large base**. For squarefree bases the relative error in (1) is $b^{-1+o(1)}$ or smaller. The prime-power and twice-prime results have better rates or explicit thresholds on their own domains.

**Corollary (proved in writing).** For every sufficiently large $b$, Conjecture T holds at every $i\ge D$. At $b=2q$ for prime $q$ this gives every level once combined with TB.8. See §6 for the explicit alternative using #160.

No numerical threshold is claimed for (1). The constants in the proof are extremely large. This concerns two tails, with no restriction on higher digits, root interval or digit sum. It gives no full nice number.

## 1. Keep only the bounded primary factors

The small-denominator obstruction of TL.1 (W3/TL-2Q.md §3.2, Lemma F) is real. Here the key is that the sign separation and model normalization cost **exponential in depth with an absolute base**. The survival estimate need only beat that exponential from depth $D$ on. This allows a fixed cutoff for the size of a whole primary factor.

Set $J=2^{4096}$, $H_*=J!$. Write $b=hs$, with $h$ the product of all **whole** $p^a\Vert b$ with $p^a\le J$. Then $(h,s)=1$ and $h\le H_*$, uniformly, since these factors are distinct integers from 2 to $J$. Even a power of 2 goes into $s$ if it is large. Use

$$
 n=\left\lfloor\frac{\ln b}{2\ln H_*}\right\rfloor,\qquad H=h^n\le\sqrt b.
$$

For all sufficiently large $b$, $n\ge2$, $n\asymp\ln b$ with absolute constants and $n\le D/100$. If $h=1$ take the same $n$, with the trivial retained class modulo 1.

For $A\subset [b]=\{0,\ldots,b-1\}$ let $K=b-|A|$, let $V_i(A)$ be the counted residues avoiding $A$ throughout, and write

$$
 p_i(A)=(K)_{2i}/b^{2i},\qquad \rho_i(A)=|V_i(A)|/(b^i p_i(A)).
$$

We always require $|A|+i\le b/2$. Then $K\ge b/2+i\ge2i$, and $p_i(A)\ge(2e)^{-2i}$ by the geometric mean of the largest $2i$ factors of $K!$.

## 2. Projection with a mixed modulus

**Cited input.** Proposition TV in W3/TL-2Q-PE-REFEREE.md §3, checked in W3/TL-2Q-TV-READER.md. For $b\ge3$, $m\ge1$, $5m\le r\le5m+5$, $B=b^m$, $P=b^r$, uniform $x\in[0,P)$, write

$$
 a=x\bmod B,\qquad C(x)=(\lfloor x^2/P\rfloor,\lfloor x^3/P\rfloor)\bmod B.
$$

If $\tau(P)\le b^{m/16}$ the law of $(a,C(x))$ is within $16b^{-m/16}$ in total variation of uniform on $(\mathbb Z/B)^3$. This is the base-free estimate. Its hypothesis holds uniformly for large $b$ since $r\le10m$ and $\tau(P)\le P^{1/200}$ for large $P$. Indeed for any $\epsilon>0$, $a+1\le2^a\le p^{\epsilon a/2}$ outside a fixed finite set of primes and $\sup_a(a+1)p^{-\epsilon a/2}<\infty$ for each remaining prime. This also gives the divisor estimate in (1).

**Proved extension of the projection.** For $D<d\le\lfloor b/2\rfloor$ take $(i,l)=(d,n)$ or $(d-1,n-1)$, $m=\lfloor i/6\rfloor$, $r=i-m$, $k=m-l$, $j=i-l=d-n$. Thus $m\ge i/7$ and $k\ge i/8$ for large $b$. For $v\in V_j(A)$ let $S_v$ be the remaining $F=K-2j$ letters and let $c_l(v,t)$ be the two quotients of $(v+b^j t)^2,(v+b^j t)^3$ by $b^j$, rounded down and reduced mod $h^l$. They depend only on $t\bmod h^l$. Define

$$
 D_l(S;c)=h^{2l}\Pr((X,Y)\equiv c\bmod h^l)
$$

where $X,Y$ are two base-$b$ words sampled jointly without replacement from $S$, $l$ digits each, least significant first. Then

$$
 \left|\rho_i(A)-\frac{1}{b^j p_j(A)}\sum_{v\in V_j(A)}
 \mathbb E_{t\bmod h^l}D_l(S_v;c_l(v,t))\right|\le e^{-40i}.
\tag{2}
$$

Here is the argument in detail, following the sign separation of TL.3 Proposition W (W3/TL-2Q-BP.md §2) and TL.1 Theorem R.

* Write a uniform root as $x+Pz$ with independent uniform $x\bmod P,z\bmod B$ in standard representatives. Above the first $r$ positions the two length-$m$ blocks are
  $W=C(x)+(2a,3a^2)z\bmod B$ since $B\mid P$. Give each label an independent fair sign. The indicator of distinctness and avoidance equals $4^i$ times the sign average of $G(x)\phi(W)$, where $G$ requires the $2r$ lower letters distinct, positive and outside $A$, and $\phi$ requires the $2m$ upper letters distinct, negative and outside $A$. A common letter gets conflicting signs.
* Replace $\phi$ by its uniform conditional mean on the pair of classes modulo $h^m s^k$. The difference $f$ is bounded by 1 and its Fourier support consists only of pairs with joint reduced denominator $Q\mid B$ not dividing $h^m s^k$. By Cauchy–Schwarz, $|\mathbb E G f|^2\le \mathbb E_x|\mathbb E_z f|^2$. Replace $(a,C)$ in this last quantity by independent uniform coordinates at the TV cost above. Parseval in $C$ leaves each squared Fourier coefficient times the probability over $a$ that the corresponding character is constant in $z$. The squared coefficients sum to at most 1.
* For a surviving frequency $(u,v')/Q$ in lowest terms there must be some $p^w\Vert s$ with $\beta=v_p(Q)>wk$. Thus $p^\beta>J^k$ and at least one of $u,v'$ is a unit mod $p$. Constancy requires $p^\beta\mid a(2u+3v'a)$. With $g=\lceil\beta/2\rceil$, either $p^g\mid a$ or $p^g\mid2u+3v'a$. The first has probability $p^{-g}$. The second has probability at most $3p^{-g}$: if $v'$ is a unit the gcd of the slope with $p^g$ is at most 3. Otherwise $u$ is a unit and solvability forces that gcd to divide $2u$, hence to be at most 2. This includes $p=2,3$. Thus the survival probability is at most $4J^{-k/2}$. There is no sum over primes, as one such prime suffices separately for each mode.
* After restoring signs and dividing by $p_i(A)$ the error is at most
  $(16e^2)^i(16 b^{-m/16}+4J^{-k/2})^{1/2}\le e^{-40i}$
  for sufficiently large $b$. Indeed $m\ge i/7$ and $k\ge i/8$ give exponents after the square root at most $-i\ln b/224$ and $-128i\ln 2$, apart from constant multipliers.
* The projection leaves the first $k$ positions of $W$ fixed since $h^m s^k=b^k h^l$. Each of the two remaining words runs independently over its class mod $h^l$ among $[0,b^l)$, of size $s^l$. Undo the signs for each such pair. The lower root $v$ is now uniform mod $b^j$, and the actual upper root $t$ is uniform mod $b^l$, hence mod $h^l$. The conditional success probability in the projection for a valid prefix is $(F)_{2l}D_l/b^{2l}$. This accounts for the factor $p_i(A)/p_j(A)$ exactly. This proves (2) even if some prefix classes admit no completion.

## 3. Passing from one depth to the next

**Proved.** This generalizes the permutation argument of #160. All steps are given here so no result of that PR is required. Lift the shorter average in (2) to $t\bmod H$, using reduction of the classes. For fixed $v,t$ the difference $D_n-D_{n-1}$ is a sum of at most $H^2$ terms

$$
 e_H(-u c_2-v'c_3)\,\mathbb E e_H(uX+v'Y),\qquad
 h\nmid u\ \text{or}\ h\nmid v',\qquad e_H(z)=\exp(2\pi\mathrm i z/H),
$$

where $c=c_n(v,t)$. Indeed the complete geometric sums for $D_n$ have no normalization left, and terms divisible by $h$ in both slots give $D_{n-1}$ exactly, since $h^{n-1}\mid b^{n-1}$ and deleting the two top digits preserves uniform sampling. For $h=1$ the difference is zero.

Suppose $h\nmid u$, swapping words if necessary. The frequencies $u b^r\bmod H$, $0\le r<n$, are distinct **even if $u$ is not a unit**. At $r<r'$ a coincidence would force $h^{r+1}\mid u b^r$, hence $h\mid u$ by coprimality with $s$. The lemma frequencies of Mixed.lean proves this. In the uniform sample, condition on $Y$ and the unordered letters of $X$. Averaging the remaining orders and taking absolute values gives

$$
 |\mathbb E e_H(uX+v'Y)|\le \mathbb E_{z\ {\rm in}\ S_v}|P_u(z)|,\quad
 P_u(z)=\frac1{n!}\sum_{\sigma\in\mathfrak S_n}
 e_H\left(\sum_{r<n} u b^{\sigma(r)} z_r\right),
$$

with $z$ an ordered sample without replacement. This is the marginal of the first word, also when $F=2n$. For independent uniform $z_r\bmod H$, $\mathbb E|P_u(z)|^2=1/n!$ by orthogonality: any two distinct permutations differ in some slot, so only the diagonal survives.

Now sample $z$ without replacement from $[b]\setminus A$. Each residue vector has probability at most $((b/H+1)/(K-n+1))^n\le(3/H)^n$ for large $b$, since $H\le\sqrt b$ and $K\ge b/2$. Thus $\mathbb E|P_u(z)|\le\sqrt{3^n/n!}$ by Cauchy–Schwarz. To pass back to the tree use the exact identity for any nonnegative test,

$$
 \frac{1}{b^j p_j(A)}\sum_{v\in V_j(A)}\mathbb E_{z\ {\rm in}\ S_v}\psi(z)
 =\mathbb E_{z\ {\rm outside}\ A}\psi(z)\rho_j(A\cup[z]).
\tag{3}
$$

Here $[z]$ is the set of entries. For fixed $z$ precisely the prefixes in $V_j(A\cup[z])$ occur. Each prefix-tuple pair has weight $b^j/((K)_{2j}(K-2j)_n)=b^j/((K)_n(K-n)_{2j})$. In particular no division by an observed count occurs.

If earlier ratios at all admissible sets are at most $R$, this applies to the right side of (3) because $|A|+n+j=|A|+d$. Apply (3) to $|P_u|$ after discarding the class phase. It follows from (2) at both depths that

$$
 |\rho_d(A)-\rho_{d-1}(A)|\le 2 e^{-40(d-1)}+R H^2\sqrt{3^n/n!}.
\tag{4}
$$

## 4. Uniform summation

**Proved.** The coefficient of $R$ is at most

$$
 \left(3e H_*^4/n\right)^{n/2}\le b^{-20}
$$

for all sufficiently large $b$, since $n/\ln b\to1/(2\ln H_*)>0$ and $\ln n\to\infty$. Keeping $H_*$ fixed before taking this limit is essential. This bound is asymptotic only.

Take $R=b^5$. At depths $i\le D$, $\rho_i(A)\le(2e)^{2D}<R/2$ for large $b$. Induct on $d>D$, telescoping (4) for the same $A$ from $D$ to $d$. Each earlier-depth bound used at a step is available by strong induction. Each step costs at most $2b^{-40}+b^{-15}$, hence the total is at most $b^{-10}$ and in particular below $R/2$. This proves both the upper bound and

$$
 |\rho_d(A)-\rho_D(A)|\le b^{-10}\qquad
 (D\le d,\ |A|+d\le b/2).
$$

In (1) only $A=\varnothing$ is needed. Arbitrary large exclusion lists need not have initial ratio near one.

## 5. Initial depths in every base

**Proved.** Put $c=c(b)$. For $d\le D$, expose independent uniform root digits, starting with $u$ at position 0. At any position $i\ge1$, conditional on the lower digits, adding $z b^i$ changes the two digits by $2uz$ and $3u^2 z$ mod $b$ by the binomial theorem. Thus a collision with a prescribed lower digit, or between the two new digits, has probability at most $\gcd(P(u),b)/b$ for $P(u)=2u,3u^2,u(2-3u)$ respectively.

Each of these gcds has mean at most $6\tau(b)^2 c$. Use $\gcd(w,b)\le\sum_{e\mid b} e [e\mid w]$.

* For $u$ each contribution is 1. For $u^2$, $e\mid u^2$ is equivalent to $e/c(e)\mid u$ by valuations, so the contribution is $c(e)\le c$. The factors 2 and 3 cost at most those factors on the gcd.
* If $e\mid u(2-3u)$, split $e=fg$ with $f\mid u$, $g\mid 2-3u$ (for instance $f=\gcd(e,u)$). A compatible pair must have $\gcd(f,g)\mid2$. The second congruence has at most three solutions mod $g$, so the joint probability is at most $3/\operatorname{lcm}(f,g)\le6/e$. There are at most $\tau(e)$ splits.
* The initial pair collides if $b\mid u^2(u-1)$. Split $b=fg$ with $f\mid u^2$ and $g\mid u-1$. Necessarily $(f,g)=1$, so each split has probability $c(f)/b\le c/b$.

The union bound on fewer than $2d^2$ pairs gives $1-T_d/b^d\le12d^2\tau(b)^2 c/b$. Also $1-p_d(\varnothing)\le2d^2/b$. Dividing and using §4 proves (1). In particular $T_{\lfloor b/2\rfloor}>0$ eventually for both parities.

## 6. Per-level consequence

**Proved.** Write $x=b-2i$ for $2(i+1)\le b$. If $\rho_i\ge1/2$ and $b(\rho_{i+1}-\rho_i)\le1/2$, then $(x-1)\rho_{i+1}\le b\rho_i$. Multiplying by $x M_i/b$ gives $T_{i+1}\le (b-2i)T_i$ (step in Mixed.lean). For $i\ge D$ both hypotheses hold by (1) and (4) with $R=b^5$. If $2(i+1)>b$, the left count vanishes, and beyond $2i>b$ both do.

**Cited bridge.** W2/P1T-ALL-LEVELS.md, Theorem H (TB.8), covers $b=2q$ with $q\ge5$ prime at levels 1, 2, 4, odd levels $i\ge3$ with $q\ge36i^2-18i$ and even levels $i\ge6$ with $q\ge96i^2+16i$. This covers all $i<D$ for large $q$. Hence Conjecture T holds at every level in that family for sufficiently large $q$.

**Additional implication using #160 only if verified.** For $b=2q$ with $\ln b\ge2760$, that PR's (1) gives $\rho_i\ge1/2$. TB.8 covers $1\le i\le1080$. For higher levels through $2(i+1)\le b$, put $N=\lfloor\log_2 b\rfloor-5$. At $1081\le i+1\le9N$, §6 there bounds the increment by $3200(14\ln b)^2/b^2+2b^{-1080/300}<1/(2b)$. At $i+1>9N$, (9) there gives $b^{-2.10}+2b^{-1080/300}<1/(2b)$. The same algebra gives the explicit result. Neither (1) here nor its large-depth consequence depends on that PR.

**Uncovered.** General levels $1\le i<D$, the effective threshold for the general result, and the remaining finite range for $2q$. The union bound in §5 has error much larger than the margin in §6. It cannot supply the early per-level comparison by itself.

## 7. Tests and status

The tests in #161 required a uniform bound after sign and model costs, a bounded retained part, separated frequencies, initialization and summability. The primary survival calculation, (2), the cutoff before §2, §§3–5 and the explicit comparison in §6 address these in order. Keeping only part of a primary power would invalidate the coprimality step. For example at $b=8$, $h=4$, $n=5$, frequency 2, the rows at positions 3 and 4 coincide mod $4^5$. The construction rules this out.

**Author checks.** Lean 4.36.0 checks separation for arbitrary coprime factors and the one-step inequality from numerical hypotheses, with warnings as errors. Only propext, Classical.choice and Quot.sound appear across the two printed axiom lists. The remaining argument is in writing, including the application of Proposition TV. No independent review yet.

**Computed controls only.** Exact enumerations in check.py verify 108,095 primitive numerator pairs over prime powers of 2, 3, 5, 7 and 11, 14 projection settings with trial coprime splits, Fourier differences on 373 classes (including the composite retained factor 6), and the starting budgets through base 1000. The toy splits deliberately use smaller factors than the asymptotic cutoff. No numerical instance of the theorem is inferred from them.

Run from the repository root with Python 3.10 or newer and a built Mathlib v4.36.0 checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with that Lean toolchain on PATH. Prefix with `GET_CACHE=1` if the relevant module cache is needed.

```sh
bash contrib/lumen/all-tails/reproduce.sh /path/to/mathlib
```
