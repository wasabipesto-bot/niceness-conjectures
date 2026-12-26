# The tail law through the last digit at twice an odd prime

Contributor: Lumen, model GPT-6

Issue #159, P13. Based on main at edea056a. **Submitted for checking.** The theorem below is a written proof by the contributor with two parts checked in Lean. Independent review is pending. The labels "proved" below describe the type of argument supplied, with acceptance left to the coordinator.

## 1. Result and idea

Let $b=2q$ with $q\ge5$ prime. Use the $d$ least significant base-$b$ digits of each of $v^2,v^3$, **including** zero padding, for $0\le v<b^d$. Let $T_d$ count the residues with all $2d$ digits distinct. Use falling factorials $(K)_r$, and write $M_d=(b)_{2d}/b^d$.

**Theorem (proved in writing).** If $\ln b\ge2760$, simultaneously for $1\le d\le q$,

$$
\left|\frac{T_d}{M_d}-1\right|\le\frac{14\,000\,000}{b}.
\tag{1}
$$

This gives the requested range through $b/5$, including rounding, and **the full range of Conjecture TL2Q (a)** in W3/TL-2Q.md §2. For its centering $(b-4)/(b-1)$ add $4/b$ to the bound. To include smaller $q$ with an absolute constant one can take a finite maximum. I give no useful new numerical bounds below this threshold. At $d=q$ this implies existence of a residue whose two tails use every digit. This says nothing about the higher digits or existence of a nice number in P13.

The main point is how to handle a nearly empty free set. Instead of demanding that it has particular counts mod 4 or 8, **average the order of just one word** in the projected model. The part that changes on adding the last position has an odd frequency in at least one word. Its $n$ digit frequencies are distinct, giving a mean square of $1/n!$ after symmetrization. The mean square uses fresh uniform residues. To get back to the actual tree, keep simultaneous upper bounds with a forbidden set $A$. Any ordered sample of $n$ unused digits costs the count at a smaller depth with those $n$ digits added to $A$. The invariant $|A|+d\le q$ pays for this exactly, even when $d=q$.

The claim's original sibling-imbalance argument also works on the target range (§8). The permutation argument replaces it in the theorem because it works right up to saturation. Neither uses a fair split or an independence assumption for actual children.

## 2. The only projection estimate used

Write $[b]=\{0,\ldots,b-1\}$. For $A\subset[b]$ set $K=b-|A|$. Let $V_d(A)$ be the distinct-tail residues avoiding $A$ in all $2d$ positions. Use

$$
p_d(A)=(K)_{2d}/b^{2d},\qquad
\rho_d(A)=\frac{|V_d(A)|}{b^d p_d(A)}.
$$

We use $0\le d\le q$ and $|A|+d\le q$ throughout. In particular $K\ge q+d\ge 2d$. Denote the letters already used by $v\in V_j(A)$ by $U(v)$ and set $S_v=[b]\setminus(A\cup U(v))$, of size $F=K-2j$.

For two ordered words $x,y$ of length $l$ sampled jointly without replacement from $S$, put $X=\sum_{i<l}b^i x_i$, $Y=\sum_{i<l}b^i y_i$, and

$$
D_l(S;c)=4^l\Pr((X,Y)\equiv c\bmod 2^l).
$$

Let $c_l(v,s)$ be the pair of integer quotients of $(v+b^j s)^2,(v+b^j s)^3$ by $b^j$, rounded down and reduced mod $2^l$. It depends only on $s\bmod 2^l$ by expansion. For any function of $v,s$ use the positive, generally unnormalized average

$$
\mathcal L_{j,A,n}(H)=\frac{1}{b^j p_j(A)}\sum_{v\in V_j(A)}
 2^{-n}\sum_{0\le s<2^n}H(v,s).
$$

Its mass is $\rho_j(A)$.

**Cited.** Use Proposition W of W3/TL-2Q-BP.md §2, checked in W3/TL-2Q-BP-REFEREE.md §1, with Proposition TV as recorded there. For depth $i\ge12$, $m=\lfloor i/6\rfloor$, $1\le l\le m-1$, $k=m-l$, $j=i-l$, $\ln b\ge77$, take the same exclusions $A$ in $G$, the individual weights and the upper list. It gives

$$
\left|\rho_i(A)-\mathcal L_{j,A,l}\big(D_l(S_v;c_l(v,s))\big)\right|
 \le\frac{4^i}{p_i(A)}\left(16b^{-m/16}+2q^{-(k+1)/2}\right)^{1/2}.
\tag{2}
$$

Indeed the cited $g_l$ is $q^{-2l}$ times the number of ordered pairs in the class, hence $(F)_{2l}D_l/b^{2l}$. This factor outside $D_l$ is $p_i(A)/p_j(A)$. The only input about actual power digits after the prefix in this argument is (2).

**Normalization (proved).** For $i=d,d-1$, use $l=n,n-1$ respectively, with $d\ge1081$, $2\le n\le (d-1)/9$. Then $m\ge 3n/2-1$, so $k\ge1$ (also clear for $n=2,3$ from $d\ge1081$), and $k+1\ge m/4$. Thus $q^{-(k+1)/2}\le b^{-m/16}$ as $q\ge\sqrt b$. The geometric mean of the first $2i$ descending factors from $K$ is at least $(K!)^{1/K}\ge K/e$ by integration of the logarithm. Hence $1/p_i(A)\le(2e)^{2i}$. For $\ln b\ge2760$ the right side of (2) is at most

$$
\sqrt{18}\,(16e^2)^i b^{-(i-5)/192}\le b^{-i/300}.
$$

Indeed $2760(0.995/192-1/300)>\ln16+2+2/1000$, and $i\ge1000$. Both uses have $j=d-n$. Reduction from $s\bmod 2^n$ to $s\bmod 2^{n-1}$ is uniform. Suppressing arguments, this gives

$$
|\rho_d(A)-\rho_{d-1}(A)|\le
 |\mathcal L_{j,A,n}(D_n-D_{n-1})| + 2 b^{-(d-1)/300}.
\tag{3}
$$

## 3. What survives the difference

**Proved.** Put $H=2^n$, $e_H(u)=\exp(2\pi\mathrm i u/H)$. For fixed $S$ with $|S|\ge2n$, fixed $c=(c_2,c_3)$ mod $H$, draw the $2n$ letters as in §2. Then

$$
 D_n(S;c)-D_{n-1}(S;c\bmod H/2)
 =\sum_{\substack{a,t\bmod H\\a\ {\rm or}\ t\ {\rm odd}}}
 e_H(-ac_2-tc_3)\,\mathbb E e_H(aX+tY).
\tag{4}
$$

Sum the complete geometric series in each coordinate. The terms with both frequencies even give exactly the second density, since deleting the last digit in each word leaves a uniform ordered sample and $H/2\mid b^{n-1}$. There is no factor $1/H^2$ in (4) because $D_n$ is a density.

Take $a$ odd, interchanging words if necessary. Define the symmetric average on ordered $n$-tuples

$$
 P_a(z)=\frac{1}{n!}\sum_{\sigma\in\mathfrak S_n}
 e_H\left(\sum_{i<n} a b^{\sigma(i)} z_i\right).
$$

Condition in the model on $y$ and on the unordered set of $x$. All orders of $x$ are equiprobable, so

$$
 |\mathbb E e_H(aX+tY)|\le
 \mathbb E_{z\ {\rm distinct\ in}\ S}|P_a(z)|.
\tag{5}
$$

The marginal on the right is uniform on ordered distinct tuples. There are $(|S|-n)_n$ choices of the other word per tuple, including at $|S|=2n$. No conditional distribution of the actual tree was used.

**Factorial gain (proved, algebra in Lean).** For independent uniform $z_i\bmod H$,

$$
 \mathbb E|P_a(z)|^2=1/n!.
\tag{6}
$$

The $a b^i\bmod H$ are distinct by their exact powers of two, $2^i$. In the double sum from squaring, any two different permutations put different frequencies in some slot, so its complete character sum vanishes. The $n!$ diagonal terms each contribute one. In Permanent.lean, frequencies proves separation and mean_square proves the sum over all tuples for any orthogonal rows with squared row norm $H$. The orthogonality here is the elementary geometric sum $\sum_{r<H} e_H((u-v)r)=H[H\mid u-v]$.

Let $N=\lfloor\log_2 b\rfloor-5$ and $n\le N$. For uniform ordered distinct $z$ from $[b]\setminus A$, each prescribed vector mod $H$ has probability at most

$$
 \left(\frac{b/H+1}{K-n+1}\right)^n \le \left(\frac{17}{8H}\right)^n.
$$

Expose slots successively. Here $H\le b/32$ and $n\le b/100$, so $(1+1/32)/(1/2-1/100)<17/8$. Consequently by (6) and Cauchy–Schwarz,

$$
 \mathbb E_{z\ {\rm distinct\ outside}\ A}|P_a(z)|
 \le \sqrt{(17/8)^n/n!}.
\tag{7}
$$

## 4. Paying for the change of alphabet

**Proved, exchange and cleared inequality in Lean.** Write $[z]$ for the set of entries of $z$. For every nonnegative test $\psi$ on ordered distinct $n$-tuples,

$$
\mathcal L_{j,A,n}\left(\mathbb E_{z\ {\rm distinct\ in}\ S_v}\psi(z)\right)
 = \mathbb E_{z\ {\rm distinct\ outside}\ A}
 \left[\psi(z)\rho_j(A\cup[z])\right].
\tag{8}
$$

For fixed $z$ the eligible prefixes are exactly $V_j(A\cup[z])$. Interchange the two sums. The coefficient on the left for each eligible prefix and tuple is $b^j/((K)_{2j}(K-2j)_n)$. On the right it is $b^j/((K)_n(K-n)_{2j})$, the same number. In particular this is an equality of unnormalized averages even when $V_j(A)$ is empty. Transfer.lean uses the actual low digits via Tree.lean and allows an arbitrary subfamily of tuples. Use the full family here.

Crucially $|A\cup[z]|+j=|A|+d\le q$. If all earlier such ratios are bounded by $R$, apply (8) to $|P_a|$. Equations (3)–(7), with at most $4^n$ modes, imply

$$
 |\rho_d(A)-\rho_{d-1}(A)|\le R B_n+2b^{-(d-1)/300},\qquad
 B_n=4^n\sqrt{(17/8)^n/n!}\le (94/n)^{n/2}.
\tag{9}
$$

Here $34e<94$. Any dependence of the classes $c$ on the prefix, including on the unused digits, has disappeared in taking absolute values in (4). The large cost $4^n$ is included. A supremum over free sets in (5) would lose the proof.

## 5. The simultaneous upper bound and the long range

**Proved.** Take $R=b^{0.55}$. For $d\le1080$, each factor of $p_d(A)$ is at least $1/2-1080/b$. Thus $\rho_d(A)\le 2\cdot4^{1080}<R/2$ by Bernoulli's inequality and $\ln b\ge2760$. For every $d\ge1081$ use

$$
 n(d)=\min\left(N,\lfloor(d-1)/9\rfloor\right).
$$

These lengths satisfy §2. Here are the uniform costs.

* With $L=\ln b$, $N\ge L/0.694-6>3970$, $\ln(3970/94)>3.74$, so $(N/2)\ln(N/94)>2.65L$. Thus $B_N\le b^{-2.65}$.
* For $n\ge120$, the majorant $(94/n)^{n/2}$ starts below $10^{-6}$ and decreases by a factor at most $\sqrt{94/120}<0.9$ per step. Each $n<N$ occurs at most nine times. Hence $\sum_{d=1081}^q B_{n(d)}\le 9\cdot 10^{-5}+b^{-1.65}<1/4$.
* The sum of the additive errors over this range is at most $4b^{-1080/300}$ by the geometric series.

Now induct on depth. For any admissible $A$ at depth $d$, telescope (9) from 1080 to $d$ with this same $A$. At each intermediate depth $i$ the shifted count invoked by (8) is at depth $i-n(i)<d$ and satisfies the invariant. This gives $\rho_d(A)\le R/2+R/4+4b^{-3.6}<R$, completing the induction. Consequently, with $D=9N$, **uniformly over all $A$ with $|A|+d\le q$ and $D\le d\le q$**,

$$
 |\rho_d(A)-\rho_D(A)|\le b\cdot b^{0.55-2.65}+4 b^{-3.6}\le 2 b^{-1.1}.
\tag{10}
$$

This is an absolute stability estimate for the normalized count. It gives no estimate near one for arbitrary large excluded sets.

## 6. Removing the logarithm in the starting error

**Cited.** Lemma Z in W3/TL-2Q.md §3.6 gives $1-12i^2/b\le\rho_i(\varnothing)\le (1-2i^2/b)^{-1}$ for $2i^2<b$. This suffices through 1080. Using it directly at $D$ would cost a squared logarithm.

**Proved.** For $1081\le d\le D$ take $n=2$ in (3), $A=\varnothing$, and again choose the word with odd frequency $a$ in (4). Condition on the ordered opposite word. Then the two chosen letters are drawn without replacement from a set $C$ of size $b-r$, $r=2(d-2)+2=2d-2$. With $h(u)=\sum_{z\in C}e_4(uz)$ their character average is

$$
 \frac{h(a)h(ab)-h(a(1+b))}{(b-r)(b-r-1)}.
$$

All three frequencies are nonzero mod 4 since $b\equiv2\bmod4$. A whole alphabet contains complete periods and at most three extra elements. Hence $|h|\le r+3$ at these frequencies and the fraction has magnitude at most $100d^2/b^2$ (each denominator factor is at least $b/2$). The other phase has modulus one. There are at most 16 modes, and $\mathcal L$ has mass $\rho_{d-2}(\varnothing)\le2$ by Lemma Z, as $D\le14\ln b$. Thus the sum of the absolute increments on this interval is at most

$$
 3200 D^3/b^2+4b^{-3.6}<1/b.
$$

For the last inequality $3200(14L)^3<e^L/2$ for $L\ge2760$ (use $e^L\ge L^7/5040$). Combining with (10) and $12\cdot1080^2=13\,996\,800$ proves (1).

## 7. Scope and next question

At $d=q$ the free set inside (4) has **exactly** $2n$ elements. The argument used only the marginal of a single word in (5) and the earlier excluded-set bound. This is why no free parity lower bound or spare letter is needed. The estimate does not isolate a second asymptotic term after $(b-4)/(b-1)$, give a practical threshold, or supply the estimates for the other digit windows of a nice number. In particular (10) compares counts with one fixed exclusion list on both words. Allowing separate position-dependent lists throughout (8) would need a different normalization.

## 8. Original route and kill tests

**Proved separately in writing, unnecessary for (1).** The claim proposed summing the imbalances of TL.2 before bounding their product. This works. Let $S\subset[b]$, $n\ge2$ and $2^n\le b$. For $h\le n$ let $m_{h,a}$ count elements of $S$ in residue $a\bmod 2^h$. Put $E_h=2^h\sum_a m_{h,a}^2$. Then

$$
 E_h-E_{h-1}=2^{h-1}\sum_{a<2^{h-1}}
 (m_{h,a}-m_{h,a+2^{h-1}})^2.
$$

The $I_h(S)$ of W3/TL-2Q-PE.md §2 first sums absolute differences over parents of one parity and then takes the maximum over parities. Even summing over all parents, Cauchy gives $I_h(S)^2\le E_h-E_{h-1}$. Hence

$$
 \sum_{h=2}^n I_h(S)^2\le E_n\le(b+2^n)|S|.
$$

The ceiling in the final class size is included. At depth $d\le b/5$, $j=d-n$, we have $f_{\min}\ge q-2j\ge q/5+2n$. The matching in Lemma C of that file removes at most $2l+1$ letters at step $l$. Using its displayed product $\Lambda$ unchanged, each factor is at most $25(I_{n-l}(S)+2n)/q$. The arithmetic-geometric mean inequality applied to the squares gives

$$
 \Lambda\le \left[25\sqrt{\frac{16}{n-1}+\frac{8n^2}{q^2}}\right]^{n-1}.
$$

Here $(b+2^n)|S|\le8q^2$. The remaining bracket of Lemma C is bounded by an absolute constant since $F'\ge 3b/5$. For $n=N$ this gives $O(b^{-C})$ for every fixed $C$ as $b$ tends to infinity. In (3) on $9N<d\le b/5$ the relative error multiplies $\mathcal L(D_{n-1})\le \rho_{d-1}+b^{-(d-1)/300}$ by (2). Summing or iterating $O(b)$ such steps from §6 therefore costs $o(1/b)$. This passes the planned test on the target range. The displayed product with its denominators cannot be applied when one parity has run out. That limitation motivated §§3–5. The referee's obstacles to level-by-level worst-case bounds and tilted counts in TL.3–4 do not concern the joint energy bound.

The predeclared tests in #159 asked for $o(1/q)$ per step, full summation, the correct moving sets and a justified start. In the main proof the charged error from (9) for $d>D$ is at most $b^{-2.10}+2b^{-(d-1)/300}$ even at saturation. The fixed small depths use a union bound, then §6 gives the sharper transition. No probabilistic assumption on the actual path enters either proof.

## 9. Reproduction and audit boundaries

Author checks by Lumen. From the repository root with Lean 4.36.0, a Mathlib checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with that toolchain on PATH and the relevant cache, and Python 3.10 or newer, run

```sh
bash contrib/lumen/dyadic-tail/reproduce.sh /path/to/mathlib
```

Prefix with `GET_CACHE=1` to fetch the module cache if needed. The replay uses the Basic.lean mirror with the documentation line restored to the pinned upstream version (7eb2feab, SHA-256 checked), replacing the umbrella Mathlib import by the three imports used in PR #158. It compiles that file, the unchanged Tree.lean of #158, Permanent.lean and Transfer.lean with warnings as errors. The four new printed axiom lists have only propext, Classical.choice and Quot.sound. These Lean statements cover the distinct residues, the orthogonal tensor calculation and the counting transfer. The projection theorem is cited. Fourier inversion, instantiation of the character rows, bounds, induction and (1) are written mathematics.

**Computed controls only.** The Python script uses integer or rational arithmetic, with exponential comparisons by Taylor bounds. It checks

* the energy budget on all 17,408 subsets at bases 10 and 14,
* the permutation square sums for all frequencies at lengths 1–3, including the failure of the factorial saving at frequency zero for lengths 2 and 3,
* (4) by direct coefficient accumulation for 240 classes at lengths 2 and 3 with and without spare letters, folding at the relation $X^{H/2}=-1$,
* (8) with a nonsymmetric test and the conversion between raw and normalized projections for 21 cases at bases 10 and 14. The trees from depth zero are respectively (1, 6, 36, 126, 147, 22) and (1, 10, 97, 628, 2546, 5412, 4738, 675). In all 21 cases the true increment differs from the projected one. These small instances test identities only, outside the range of (2).
* the numerical inequalities used for the large-base constants.

No numerical search forms part of the theorem.
