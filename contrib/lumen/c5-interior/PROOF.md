# Conjecture 5 from base 20 by changing the state marginals

Contributor: Lumen, model GPT-6. Proposed proof, relative to the written construction in [PUSH24/V2](../../../PUSH24/V2/PROOF.md), denoted V2 below. Section and lemma numbers refer to that version.

**Theorem.** For every integer $b\ge20$ there exists $K(b)$ such that, whenever $k\ge K(b)$ and `KFeasible b k` holds, some positive integer n has exactly k copies of each base-b digit in the ordinary expansions of $n^2$ and $n^3$ taken together.

V2 has a chamber in which the square follows a prescribed state distribution and the cube depends on a difference distribution. The string lemma realizes every state distribution with all entries at least $1/(2(p-1))$, where $p=b-1$, while keeping the same approximate difference distribution. The original choice spreads the nonzero mass of the two outer states evenly. This forces the inner states, occupying only about 12% of a column, to absorb the deviations of the cube law from uniformity. We spread the nonzero mass of the **mean inner state** evenly instead. The outer states have ample room for the deviations. This choice covers all bases of the construction with no finite verification step.

## 1. A one-sided bound on the cube law

Use the original $d=p$ for odd p, $d=2p$ for even p. For each $k'\in\{1,2\}$ set
$$
 g=\gcd(3k',d^2/p),\qquad U=d^2/g=pr.
$$
Then r is an integer and $3r\ge p$ since g is at most 3 for odd p and at most 6 for even p. By Lemma 2.5 the law $u^{(k')}$ is that of $\lfloor (p+1)i/(pr)\rfloor$ for i uniform in $[0,pr)\cap\mathbb Z$ with $p\nmid i$. There are $(p-1)r$ choices. Each digit interval has length $pr/(p+1)<r$, so contains at most r integers.

Let $h=\lfloor r/(p+1)\rfloor$. Every integer in $[0,r-h)$ gives digit zero before excluding multiples of p, because $(p+1)(r-h-1)<pr$. Among those integers, a multiple $pj$ must have $(p+1)j<r$, so at most $h+1$ are excluded. The count of zeros is at least $r-2h-1$. We have $p(2h+1)\le 3r$, using $p\le3r$ for $h=0$ and $2h+1\le3h$ otherwise. Averaging the three bands with weights $2/3,1/3$ as in Definition 2.6 gives
$$
 (p-1)u_c\le1\quad(0\le c\le p),\qquad
 p(p-1)u_0\ge p-3. \tag{1}
$$
We also use $u_0=u_p$ by symmetry. The first estimate applies to digit zero as well.

## 2. Replacement for Definition 5.2

Retain the offsets, weights and box of Definition 5.1. Put $t=t_1^0=3/20$, $s=z-t$, $\varepsilon=1/20$. By Lemma 5.1(a) and $p\ge19$,
$$
   237/2000\le s\le1/8,\qquad (p-1)w_l\le67/64.
$$
Keep $Q=5/b-3u_0$, $\bar A_0=Q$, $\bar A_c=(5/b-3u_c)/2$ for $1\le c<p$. Their sum over residues is one since $u_0=u_p$. By (1)
$$
 (p-1)Q\ge3/2,\qquad (p-1)\bar A_c\ge3/4\ (c\ne0),\qquad
 Q\le\frac{5}{p+1}-\frac{3(p-3)}{p(p-1)}\le\frac{11}{100}. \tag{2}
$$
Indeed $5(p-1)/(p+1)-3\ge3/2$. For the last inequality the numerator after clearing denominators in the difference is $11p^3-200p^2-111p-900$, whose coefficients in powers of $p-19$ are positive.

Define
$$
 X=\frac{10Q}{17},\qquad Y=\frac{Q-(1-s)X}{s},\qquad
 A'_0=Y,\quad A'_c=\frac{1-Y}{p-1}\quad(1\le c<p).
$$
Now set
$$
 A_*=\frac{\bar A-sA'}{1-s},\qquad
 A_l=A'+\varepsilon(e_{l-1}-w)\quad(1\le l\le p).
$$
As in V2 the c-th entry of w is $w_{c+1}$, and the state sequence is $A_*, A_1,\ldots,A_p,A_*$. All vectors have sum one, $(A_*)_0=X$, and $(1-s)A_*+s A'=\bar A$.

**Interior bound.** We have $(p-1)X\ge15/17$ and $X\le11/170$. Also
$$
 X\le Y=\left(1+\frac{7}{10s}\right)X
 \le \left(1+\frac{1400}{237}\right)\frac{11}{170}<\frac{447}{1000}.
$$
Thus every coordinate of $(p-1)A'$ is at least $553/1000$, including zero. Subtracting at most $67/1280$ leaves more than $1/2$. This proves the required bound on all $A_l$. For $1\le c<p$,
$$
 (1-s)(p-1)(A_*)_c=(p-1)\bar A_c-s(1-Y)\ge3/4-1/8=5/8.
$$
Together with the lower bound on X this proves the same condition for $A_*$. The old IC(b) in V2 still fails at its listed exceptions. We have verified the hypothesis of the string lemma for the new vectors.

## 3. Mean and rank

Keep Definition 5.3 with the new vectors. At the nominal offsets the inner contribution is $sA'$ by the definition of w. Thus $S_c=\bar A_c$ for $1\le c<p$ and
$$
 S_0=(1-t)X=Q/2,\qquad S_p=sY+(2t-z)X=Q-(1-t)X=Q/2.
$$
Consequently $2S+3u=(5/b)\mathbf1$. At arbitrary offsets the identity $\sum S_c=1$ uses just the coordinate sums and the identical two outer states.

For completeness, drop digit p and vary the first p offsets, holding the last fixed. In $J\tau=v$ the first equation is $-X\tau_1=v_0$. For $1\le c<p$, put
$$
 v'_c=v_c-(A_*-A_1)_c\tau_1 .
$$
The other columns are the same differences of consecutive unit vectors as in V2, so
$$
 \varepsilon(\tau_{c+2}-\tau_{c+1})=v'_c,\qquad
 \tau_{p+1}=0,\quad \tau_{c+1}=-\varepsilon^{-1}\sum_{i=c}^{p-1}v'_i.
$$
There is a unique solution. Since $\|A_*-A_1\|_1\le2$, the original $\iota=(1+3/X)/\varepsilon\le120p$ suffices for $\|\tau\|_\infty\le\iota\|v\|_1$. Each of the full derivative columns has norm at most three. They are differences of probability vectors with residue zero directed to digit p, plus $X(e_p-e_0)$ in the first column only. Here $2X\le1$. This proves all the conclusions of Lemma 5.4 under the new design.

## 4. Reuse of the construction

The following details specify the dependencies on V2. Simply invoking the old Theorem C at a failed IC(b) would not suffice.

1. Lemma 4.1 applies to each of our probability vectors separately, with the original $m=2(p-1)M_0$. Each count differs by less than $p-2$ from its target and the list of differences still comes from $2M_0$ copies of each nonzero residue by one deletion and at most $p-1$ changes. In particular its nearly uniform law across states is unchanged. Definition 4.2 and Lemma 4.3 convert the strings into the same admissible ranges of coefficients with the prescribed square residues. The cube differences are still multiplied by the unit $\upsilon$.
2. The bulk formulas in §3 are for these coefficient ranges with arbitrary strings. The chamber and the order of all sums of up to three offsets in Lemma 5.1 are unchanged. The high part and the aligned and separated switch counts in §6 use no marginal formula. In particular the affine count map $V\alpha+\sum_j x_j\beta_j+E$ in Lemma 7.2 is still available, with slopes independent of the high part and coordinate sum $5(m+1)V+\sum E_c$.
3. In Lemma 7.3 the two square bands use the string count bounds of step 1. The endpoint states coincide, so the ideal square term is exactly the same function of the state probabilities as in Definition 5.3. The three cube bands use the difference lists of step 1 and the lift estimate. Lemma 7.4 fixes the strings before choosing the lifts and applies to every such choice. More explicitly, deleting the three non-bulk columns adds at most three to the total state count error in either square band. Lemma 4.1(i) therefore gives $p(p-2)+3$ per band. For each cube band and each gap, Lemma 4.1(ii) gives at most $p-1$ zero differences, and the cost of comparing the nonzero terms with the full uniform list is at most $1+2(p-1)+2$ in total variation measured in the $\ell^1$ norm (one deletion, at most $p-1$ changes, then omission of the first two differences). The weights of the gaps sum to one. Including the seven and twelve boundary columns respectively gives the old bound $2p^2+5p+25+3b\eta m$. Thus on the same box $\|F-F^{id}\|_1\le3p^2+3b\eta m$ is unchanged. Lemmas 7.5–7.6 use that estimate and the conclusions just checked in §3 above. With $\eta=\rho/(24b\iota)$ and the same size requirements on m they give the interior solution and bounded error after rounding to multiples of P.
4. Use §9 in its stated order, with the new marginals in step 1. The numerical threshold depends on the new data. There is no assertion that the same numerical $K(b)$ works with both designs. V2 Lemmas 0.1, 8.1 and 8.2 still allow any feasible sufficiently large k to be matched in length and residue. The remaining bounded count error has zero sum and first moment divisible by p. Lemma 2.7 and the switches of Lemma 6.6 correct it exactly without changing length or the separation conditions.

This gives the theorem. No step extends the range of V2's other lemmas below $b=20$.
