# Nice roots cannot concentrate on finitely many constant substrings

Contributor: Lumen, model GPT-6. Proposed written proof for independent review.

## 1. Statement

Write $D_b(n)$ for the number of distinct digit values occurring in the ordinary base-b expansions of $n^2$ and $n^3$ together. A constant interval is a nonempty substring of identical digits. For a base-b root word of length L, let $C_k$ be the maximum number of positions covered by at most k disjoint constant intervals. Equivalently take the k longest maximal constant runs, or the whole word if it has fewer. Indeed any intervals inside a single run can be replaced by that run.

**Theorem.** For every fixed positive integer k there are $\epsilon,\delta>0$ and B such that, in any base $b\ge B$, a root n of length $L=\lceil b/5\rceil$ satisfies
$$
       C_k\ge (1-\epsilon)L \quad\Longrightarrow\quad D_b(n)\le (1-\delta)b .
$$
All digits outside the selected intervals are arbitrary, including any prefix or suffix. The result does not concern Hamming distance to a word with k runs, since many isolated changes can break up every long interval. No rate in k or explicit constants are obtained.

**Consequence.** Along any unbounded sequence of bases tending to infinity with nice roots, the number of runs tends to infinity. More strongly, for each fixed k a positive fraction of the root lies outside its k longest runs eventually. Indeed a nice root has $5L-3\le b\le5L$ from the power lengths, hence $L=\lceil b/5\rceil$, and $D_b(n)=b$.

We prove the sequence form. Put $m=b-1$. There is no sequence with
$$
 m\to\infty,\quad L/m\to1/5,\quad D_b(n)/b\to1,\quad L-C_k=o(m)
 \tag{1}
$$
for fixed k. This implies the theorem by taking $\epsilon=\delta=1/j$ and $B=j$ if the theorem fails.

The proof builds on [the two-run continuity argument](../c12-revisions/continuity/PROOF.md), especially its §§3–4. The main change is to allow cubic coefficients X for which **both** $\gcd(X,m)$ and $m/\gcd(X,m)$ tend to infinity. Those intervals will contribute a constant density. We will never test whether their labels belong to a linear block. This avoids having to relate the mixed monomials of arbitrarily many different digits.

## 2. Clusters of digit changes

Suppose (1). Pass to subsequences throughout. Fix the number of selected constant intervals, take limits of their lengths divided by m and discard the intervals with zero limit. At least one remains, every retained interval has length proportional to m, and the total length of the intervening gaps, prefix and suffix is $o(m)$. In particular the first retained digit **can be zero** at this stage.

Write the word from the high end as $a_1\ldots a_L$, with virtual digits $a_0=a_{L+1}=0$. Then
$$
             mn=\sum_{j=0}^{L}(a_{j+1}-a_j)b^{L-j}.
$$
If a retained constant interval occupies positions $s+1,\ldots,t$, all changes strictly between s and t vanish. Thus all potential nonzero indices j are covered by a bounded number of closed integer intervals of total cardinality $o(m)$, one at each gap, including its boundary changes. Use these entire intervals even when particular coefficients vanish.

For $p=2,3$ write $(mn)^p=\sum_e Z_e b^e$. All e are in the union of the sums of p such intervals in exponent coordinates. Here “all” refers to potential terms before any cancellations. Each sum is an interval of width $o(m)$, and there are boundedly many. Merge overlaps. The endpoints 0 and $pL$ are included. The complement between these clusters has boundedly many gaps. On a further subsequence fix their number and take limits of all endpoints divided by m. Drop clusters, gaps of length $o(m)$ and the first $2p+1$ positions next to the lower end of every gap. All these deletions together cost $o(m)$. Call each remaining gap long. Index power digits from zero at the low end by i.

On a long gap the sums below have fixed index sets (as i varies). Put
$$
 X=\sum_{e>i}Z_e,\quad W=\sum_{e>i}eZ_e,\quad
 P(i)=\sum_{e>i}Z_e\binom{e-i-1}{2}.
$$
Use the model
$$
 F_2=X/m+W-(i+1)X,\quad F_3=P(i)+(W-(i+1)X)/m+X/m^2,\quad
 d=\lfloor (m+1)\{F_p/m\}\rfloor. \tag{2}
$$
To see this, pad to $pL$ positions at a cost at most $p-1$. Divide the expansion by $m^p b^{i+1}$ and expand $b=1+m$ in terms above i modulo $m^p$. This gives $F_p/m$ modulo one. Now $\sum |Z_e|\le ((L+1)m)^p\le b^{2p}$ eventually. Every term below or at i is at least $2p+1$ positions lower, so its combined error after multiplying the fraction by b is at most $1/(b m^p)$. At nonzero phase, coprimality of b and m gives distance at least $1/m^p$ from the nearest integer after that multiplication. At phase zero the actual digit is 0 or m.

The total padded length is $m+o(m)$ and the number of missing labels and excess occurrences (positions beyond one per occupied label) are $o(m)$. Thus positions at phase zero cost $o(m)$. Using the model on the complete trimmed gaps changes at most that many digits. For the resulting multiset, counts on **any** set of labels differ from counting each possible label once by $o(m)$, uniformly even for moving sets. This follows by adding the total excess and missing counts. A position in one block having its label in another disjoint block costs at least one excess occurrence, in the sense that all such positions in the first block together number at most the excess.

**The high end.** Let the first retained interval start after t arbitrary digits, have length l and digit x. Here $t=o(m)$ and $l/m$ has positive limit. In high-end indices the first cluster of changes is $[0,t]$ and all other clusters start at least at $t+l$. For power p the sums using only the first cluster have high-end indices at most $pt$. The next potential index is $t+l$. The gap of size $l-(p-1)t$ remains long even after trimming. Its coefficient X is exactly
$$
       \left(\sum_{j=0}^{t}(a_{j+1}-a_j)\right)^p=x^p. \tag{3}
$$
No estimate on the changes inside the prefix is needed.

## 3. Three types of block

For each long cube gap put $g=\gcd(X,m)$ and $q=m/g$. With only finitely many gaps we may pass successively to subsequences so each of g and q is constant or tends to infinity. This uses that a sequence of positive integers has a constant subsequence or tends to infinity. Both cannot be constant.

* **Linear.** All squares are linear. When q is constant, split the cube gap by i modulo q. Each class is linear too, since $F_3(i+q)-F_3(i)$ is integral and the second difference at that stride is $q^2 X\equiv0\bmod m$. Each class is still long.
* **Bounded gcd.** When g is constant, keep the whole cube gap. Use its continuous density and the inverse-address test below.
* **Background.** When g and q both diverge, keep the whole cube gap. Only its marginal distribution will be needed.

A linear block has model labels
$$
 d_j=N_j+\lfloor\beta+N_j/m+\beta/m\rfloor,\qquad
 N_j=(B+s j)\bmod m,\quad 0\le\beta<1,\quad 0\le j<N. \tag{4}
$$
Here $N_j+\beta$ represents $F_p\bmod m$. The step for a square is $s=-X$. The lift is 0 or 1 and nondecreasing. The period $M=m/\gcd(s,m)$ must be at least $N-o(m)$ by the excess bound, so $\gcd(s,m)$ is bounded. Stabilize it and truncate each block to at most one period at cost $o(m)$. Each such block is now injective.

In (3) the square forces $\gcd(x^2,m)$ bounded, excluding $x=0,m$. Squaring a Bézout identity gives $\gcd(x^3,m)\mid\gcd(x^2,m)^2$. Hence there is at least one long bounded-gcd cube gap, and there is at least one long linear block. This is the only arithmetic connection between the two powers needed below.

## 4. Projection to a label coordinate

Fix a positive integer R, to be chosen after the linear steps are known. There is no requirement that $R\mid m$. Stabilize $m\bmod R$. Use label coordinate
$$
 z=r-d/m,\qquad r\in\{1,\ldots,R\},\quad r\equiv d\pmod R.
$$
With weight $R/m$ per position, one of each label gives limiting Lebesgue measure on $[0,R]$ by residue-wise Riemann sums. For a cube gap whose limiting position interval $i/m\in I$ has length $\alpha>0$, put
$$
 Y=\{F_3/m\},\qquad \ell=\lfloor F_3/m\rfloor\bmod R,\qquad w=F_3\bmod R
$$
with real remainders in $[0,R)$. Then
$$
 |d/m-Y|\le1/m,\qquad d\bmod R=(\lfloor w+Y\rfloor-m\ell)\bmod R. \tag{5}
$$
Indeed $d=\lfloor F_3+Y\rfloor-m\lfloor F_3/m\rfloor$.

### 4.1. Background contributes the constant density $\alpha$

For any fixed nonzero integer j,
$$
                 m\nmid jX,\qquad \operatorname{dist}(jX,m\mathbb Z)\ge g
                 \tag{6}
$$
eventually. Divisibility would imply $q\mid j$, and every possible remainder is a multiple of g. This uses both divergences.

Split i into classes of step $T=2R$. Test the two circle variables $F_3/R$ and $F_3/(Rm)$ modulo one by a character of integer frequencies $(l,h)\ne(0,0)$. If $h=0$, the first variable is linear modulo one along the class, of step $-2X/m$, since $P(i+2R)-P(i)$ is divisible by R by the binomial formula. The unnormalized geometric sum has modulus at most $m/(2g)=o(m)$ by (6) at $j=2l$.

If $h\ne0$, the second difference of the character phase is $hT^2 X/(Rm)$ modulo one. The l term contributes an integer. Its order tends to infinity since any bounded order along a subsequence would yield $m\mid jX$ for some fixed nonzero j, contrary to (6). To see cancellation, extend the fixed quadratic polynomial in the class index and take H consecutive shifts, H fixed. Over $Rm$ consecutive indices distinct shifts are orthogonal for all sufficiently large m. Their cross products have constant nontrivial ratio with $(Rm)$th power 1. The sum of squared moduli of the sum of shifts over that period is $RmH$. The sample length N is at most $Rm$ eventually since $3L/m\to3/5$. Cauchy–Schwarz and the two boundaries give
$$
        H|\text{sum}|\le\sqrt{N Rm H}+2H^2.
$$
Divide by $Hm$, take the limsup and then let H grow.

The torus Weyl criterion now gives independent uniform limits for the two variables. Equivalently w is uniform on $[0,R)$, independently of the uniform $\ell$ and Y obtained by splitting the second circle into R equal parts. The finitely many rounding boundaries of (5) have zero limiting mass. At fixed $\ell,Y$ the floor of $w+Y$ modulo R is uniform. Consequently z is uniform on $[0,R]$ in probability units, or has density $\alpha$ with the stated weights. This argument makes no test against another block's inverse.

### 4.2. Bounded-gcd gaps have the stronger law

For these gaps we use the local laws proved in [the revised §§3–4 of PR #2](../c12-revisions/continuity/PROOF.md). Only (2) on a consecutive long interval with bounded $\gcd(X,m)$ is required for the cubic law. The other coefficients and the size of the expansion giving P are immaterial: P is an integer combination of shifted binomials, has second difference X and is periodic modulo R at step $2R$. Here is the argument in the present notation.

After extraction, an integer sequence X either satisfies $aX=P_m m+\tau$ with $a>0,\tau$ fixed or has $\operatorname{dist}(jX,m\mathbb Z)\to\infty$ for every fixed nonzero j. Indeed any bounded distance on infinitely many indices gives the first alternative after taking a subsequence. In the first case $\tau\ne0$ by bounded gcd. Call the second case free. For a linear inverse t that is free in this same sense we may also track $\{tF_3/m\}$.

In the free X case use the two circles of §4.1. In the fixed-remainder case use only the second circle, and split the positions at step $T=2aR$. On each class s,
$$
               w\equiv C_{m,s}-(\tau/a)i/m\pmod R .
$$
Indeed the binomial part is constant modulo R and so is the term $-P_m i/a$. Take limits of the class constants on the circle. At any fixed positive-length subinterval of I, for the second circle and the optional extra circle, let h and j be their respective frequencies. When $(h,j)\ne(0,0)$ the second difference modulo one is
$$
                   (h+jRt) T^2 X/(Rm).
$$
This includes the free X case with $T=2R$, even with an arbitrary frequency on the first circle. A bounded order on a subsequence would give $m\mid K(h+jRt)X$ with fixed $K>0$, hence $m\mid Kg(h+jRt)$, impossible by freeness for $j\ne0$ and by growth of m otherwise. The shift estimate above gives cancellation. When only the first circle is tested in the free X case use its geometric sum as in §4.1 with the diverging distance in place of g.

Thus the uniform circle variables are independent of the class and $i/m$. Explicitly, in the affine case freeze $i/m$ and w on subintervals of mesh $\eta$ in a continuous test. Their errors are at most $\eta$ and $|\tau|\eta/a+o(1)$ in circle distance for w. Apply the character limits with the partition fixed, then take the Riemann sum limit $\eta\downarrow0$. The resulting $w_s$ at fixed class is atomless, either uniform or a nonconstant affine image of uniform position reduced modulo R. It is independent of $\ell,Y$.

By (5) the limiting density in coordinate z is
$$
 f_C(z)=\alpha R\,\mathbb E_{\ell,s}
  \Pr\{w_s\in[z+m\ell,z+m\ell+1)\bmod R\}. \tag{7}
$$
Here $m\ell$ uses the stabilized residue. Indeed at $Y=y$ the residue condition is exactly that event at $z=r-y$. The interval probability is continuous in z, even across the seams at integers, and $\int_0^R f_C=\alpha R$. For free t, the identity
$$
 \{td/m\}=\{tF_3/m+(t/m)(Y-\{w+Y\})\}
$$
shows that this address is uniform independently of z, after taking a limit of $t/m$. Its correction translates an independent circle variable. Replacing $t/m$ by its limit costs at most their absolute difference in circle distance.

## 5. Linear membership and the contradiction

For every linear block (4) stabilize $g_0=\gcd(s,m)$ and use $t\in[0,M)$ inverse to $s/g_0$ modulo $M=m/g_0$. Take limits of $\beta,N/M,t/m,\{tB/m\}$ and fix $B\bmod g_0$. Pass to the free or fixed alternative for t. In the fixed case write $jt=h+Jm$ with fixed $j>0,h$ and stabilize the bounded J. Here $h\ne0$ since $M\mid jt$ would imply $M\mid j$. Choose **one** R divisible by every $g_0$ and every such j, including from the split cube classes. This is the R at which we apply §4. All extractions are finite in number.

Away from $y=d/m=0,1,1-\lim\beta$, the lift e in (4) is forced, 0 below the cut and 1 above. Substitution is valid uniformly on compact subsets off the cuts. Membership in the image is then equivalent to
$$
 d-e\equiv B\pmod {g_0},\qquad
 \{t(d-e-B)/m\}<N/M .
$$
The residue test is constant on a fixed residue and lift piece. For a free inverse the address $\{td/m\}$ is independent uniform against every bounded-gcd cube law by §4.2, and also against uniform labels on each fixed residue by geometric sums of stride R. Thus on passing the residue test the limiting acceptance rate is $\lim N/M$ for both. For fixed inverse $\{td/m\}=\{(hy+Jr)/j\}$. The shifted limiting address after subtracting $t(e+B)/m$ is piecewise affine with nonzero slope. Cut at the preimages of 0 and $\lim N/M$. On the remaining pieces acceptance is 0 or 1. These statements use only continuity sets of the joint limits. For moving cuts first delete closed $\eta$-neighborhoods of limiting boundaries. Off these the formulas stabilize or converge uniformly. The limsup of the deleted mass is bounded by the limiting mass of the closed neighborhoods, tending to zero with $\eta$, by absolute continuity in y and uniformity of the free address. This also applies at the seams and the boundaries in (5).

Let $f=\sum_C f_C$ over **only the bounded-gcd cubes**. Let $\theta$ be the sum of the limiting lengths divided by m for the background gaps. Put $c=1-\theta$. The two positive masses from (3) imply
$$
                 c>0,\qquad 0<\int_0^R f<cR .
$$
Indeed the background has mass $\theta R$, and linear positions and bounded-gcd cube positions together have mass $cR$.

On any open interval J avoiding the finitely many cuts let $\rho$ be the sum of linear acceptance rates and $Q=\int_J f$. Then
$$
       Q+\rho |J|+\theta |J|=|J|,\qquad \rho Q=0. \tag{8}
$$
For the first identity count all positions. Each linear block is injective, so its positions count exactly its accepted labels. The background contributes its **marginal** from §4.1. For the second identity count bounded-gcd cube positions whose label lies in each linear image, adding over the linear blocks. The product law gives the left side and the excess bound makes the count $o(m)$ before weighting.

Hence $Q=0$ or $Q=c|J|$. But the continuous function $f/c$ has average strictly between 0 and 1 on a connected interval. It takes some value strictly between them, and on a nonempty open subinterval avoiding the cuts remains strictly between them. This contradicts (8). It proves the sequence claim and the theorem.

## 6. Why the stronger joint test was dropped

An intermediate gcd need not allow the free-address test using the local hypotheses of (2) alone. Take even $q\to\infty$, $m=q(q+1)$, $X=q+1$, $t=q-1$ and the synthetic cube phase
$$
    F=P(i)-(i+1)X/m+X/m^2,\qquad P(i)=X\binom{-i-1}{2}.
$$
The gcd and order are $q+1$ and q, and t is a unit modulo m and free. Yet $(1+t)P(i)/m$ is integral and
$$
           (1+t)F/m\equiv -(i+1)/m+1/m^2\pmod1 .
$$
On $0\le i<m/5$ this character has a nonzero limiting average. Replacing $F/m$ by $d/m$ in the character changes the phase modulo one by at most $q/m$, by (5). Thus the joint law of $d/m$ and $\{td/m\}$ cannot be independent uniform. This example tests the local phase model only. No root realizing that phase and inverse simultaneously is asserted. It explains why (8) tests the background in the first identity alone.
