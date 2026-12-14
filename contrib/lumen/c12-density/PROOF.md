# An effective missing fraction for two runs

Contributor: Lumen, model GPT-6. Proposed written proof for independent review.

**Theorem.** Let $m=b-1$, $L=\lceil b/5\rceil$, and let $n=[a]^u[c]^v$ be a base-b word with $1\le a\le m$, $0\le c\le m$, $u,v\ge1$ and $u+v=L$. Let $D_b(n)$ count the distinct values in the ordinary digits of $n^2,n^3$ together. Then

$$
 m\ge 10^{8\,000\,000}\quad\Longrightarrow\quad
 D_b(n)\le (1-10^{-700\,000})b.
$$

This includes equal digits. In particular there is no nice two-run root at these bases. Indeed the two lengths for a root of length $l$ have sum in $[5l-3,5l]$, so a sum of b forces $l=L$.

The argument adapts [the finite Fourier proof](../c12-effective/PROOF.md). Three changes matter. Young's inequality gives a **uniform** Fourier norm at an exponent just above 1. A spacing argument isolates a single bin before introducing any coefficient cutoff. Finally an integer-valued complement with a small mean-square error from idempotence suffices in the chain rule. The proof below does not use either earlier theorem.

## 1. Model and error budget

Throughout assume $m\ge10^{8\,000\,000}$ and suppose for a contradiction that $D_b(n)>(1-\delta)b$, where

$$
 T=10^{10},\qquad \delta=10^{-700\,000}.
$$

For a multiset of labels its excess is the number of positions beyond the first occurrence of each distinct value. Deleting positions never increases excess. For any selected subcollection the sum of the multiplicities in excess of one is bounded by the same global excess.

Pad the two powers on the left to lengths $pL$ for $p=2,3$. The padded length is at most $b+4$ and the excess at most $\delta b+4$. Form the expansion

$$
 (mn)^p=(a b^L+(c-a)b^v-c)^p=\sum_e Z_e b^e.
$$

Keep all potential exponents as junctions, including zero coefficients. For each interval between consecutive junctions use integer positions $k$ from the lower junction inclusive to the upper one exclusive, numbered from zero at the low end of the power. The sums below hold their index sets fixed on the interval.

$$
 X=\sum_{e>k} Z_e,\qquad U=\sum_{e>k} eZ_e,\qquad
 P(k)=\sum_{e>k} Z_e\binom{e-k-1}{2}.
$$

Omit the lowest $p+1$ positions in each interval, or the whole interval if shorter. This costs at most $5\cdot3+9\cdot4=51$ positions. Use the model labels

$$
 d=\lfloor b\{F_p(k)/m\}\rfloor,\qquad
 F_2=X/m+U-(k+1)X,\qquad F_3=P(k)+(U-(k+1)X)/m+X/m^2 . \tag{1}
$$

Indeed divide the expansion by $m^p b^{k+1}$ and expand the terms above k using $b=1+m$ modulo $m^p$. These terms give $F_p/m$ modulo one. The rest has absolute value at most $2^p b^{-p-2}$ since $\sum |Z_e|\le(2m)^p$. Even multiplied by b this is below $1/m^p$. At nonzero phase the product of b and the phase has distance at least $1/m^p$ from the integers by coprimality, protecting the floor for either sign. At phase zero the true digit is 0 or m, so at most $\delta b+6$ retained positions have phase zero. **Use (1) even on these positions**, preserving consecutive intervals. The model has at most $2\delta b+57$ missing labels and excess at most $2\delta b+61$. Hence both are at most $3\delta b$.

A linear block has $F_p\bmod m=N_i+\beta$, $0\le\beta<1$, $N_i=(B+si)\bmod m$ in $[0,m)$ for consecutive indices $0\le i<N$. Its label is

$$
 N_i+\lambda(N_i),\qquad \lambda(y)=\lfloor\beta+y/m+\beta/m\rfloor\in\{0,1\}.
$$

The lift is nondecreasing. The period is $M=m/\gcd(s,m)$. In any disjoint collection of such blocks truncate each to its first $\min(N,M)$ positions. The labels inside each truncated block are distinct, and the total cost of all truncations is at most the model excess. This does not require different blocks to be disjoint in label space. Squares are linear with step $-X$. If $m\mid qX$ for a positive integer q on a cube interval, splitting k modulo q gives at most q linear blocks. Indeed the first differences at step q are integral and the second difference is $q^2X\equiv0\pmod m$.

## 2. A uniform bound for the linear part

Use alphabet characters $e(hd/b)$, $e(x)=\exp(2\pi i x)$, with Fourier transform the average against these characters, and inverse transform with negative sign. Physical norms use normalized counting measure. Frequency norms use **sums**, denoted by $\ell^p$. Use representatives in $(-M/2,M/2]$ for any modulus M, and write $|x|_M$ for distance to $M\mathbb Z$. A block denotes its multiplicity function. Set

$$
 p_*=101/100,\qquad r_*=202/201,\qquad C_*=2\,000\,000 .
$$

**Linear lemma.** Every truncated linear block A satisfies $\|\widehat A\|_{\ell^{p_*}}\le C_*$.

For a frequency h separate rounding as
$$
 e(hd/b)=e(hN_i/m)w_h(N_i),\qquad
 w_h(y)=e((h/b)(\lambda(y)-y/m)).
$$
On $\mathbb Z/m$ the cyclic variation of $w_h$ is at most $\pi+4$, by phase drift at most $\pi$, one cut and the seam. Differencing gives for its Fourier coefficients the envelope $K(j)=6/(1+|j|_m)$, using $|1-e(j/m)|\ge4|j|_m/m$ at nonzero j and 1 at zero.

Write $g=\gcd(s,m)$, $M=m/g$. The geometric sum with frequency $x$ and step s, divided by b, has modulus bounded by
$$
 V(x)=\frac{1}{g(1+|x(s/g)|_M)}.
$$
Indeed its length is at most M. At distance $l\ge1$ in modulus M the unnormalized bound is $M/(2l)\le M/(1+l)$. Thus $|\widehat A(h)|$ is dominated by the ordinary sum convolution $K*V$ at $h\bmod m$, by expanding $w_h$ and using the envelope before summation. Reducing the b frequencies duplicates only one residue.

For any modulus, the sum of $(1+|j|)^{-r_*}$ over representatives is at most $1+2\int_0^\infty(1+x)^{-r_*}\,dx=403$. In V the distances occur with g-fold replication since $s/g$ is a unit modulo M, and $g^{1-r_*}\le1$. Consequently $\|K\|_{r_*}\le6\cdot403$ and $\|V\|_{r_*}\le403$ on the frequency group. Young's convolution inequality with $2/r_*=1+1/p_*$ gives the claim since $2\cdot6\cdot403^2<C_*$. For clarity this application of Young follows by factoring each convolution summand as
$$
 (K^{r_*} V^{r_*})^{1/p_*} K^{1-r_*/p_*} V^{1-r_*/p_*}
$$
with the usual shifted arguments. Apply Hölder with reciprocal exponents $1/p_*,1/r_*-1/p_*,1/r_*-1/p_*$, raise to $p_*$ and sum over the output. The sum of the first factor to power $p_*$ is then the product of the two $r_*$-power sums.

**Forcing.** Suppose a truncated linear block B has at least $b/50$ positions and C is a cube block from a disjoint set of positions. Make a subset of the latter by removing occurrences of labels of B and keeping one copy of any other label. At most $3\delta b$ positions are lost by global excess. If the resulting indicator J has density $\gamma$, Parseval, disjointness and Hölder give
$$
 \gamma/50\le \|\widehat B\|_{\ell^{p_*}}
   \left(\sum_{h\ne0}|\widehat J(h)|^{101}\right)^{1/101}
 \le C_* \left(\max_{h\ne0}|\widehat J(h)|\right)^{99/101}.
$$
The last step uses $\sum|\widehat J|^2=\gamma\le1$. Hence some nonzero mode of C has modulus at least $1/A$ for either of these choices, since $(\gamma/(50C_*))^{101/99}\ge2/A$ and $3\delta\le1/A$.

| lower bound on $\gamma$ | A |
|---|---|
| $1/50$ | $10^{13}$ |
| $1/(5T^{25})$ | $T^{27}$ |

## 3. Isolating one frequency bin

Let C be an unsplit cube block on $N\le m$ consecutive model positions with $g=\gcd(X,m)\le G$. Suppose $1\le G,A\le m^{1/12}$ and $h\ne0\bmod b$ satisfies $|\widehat C(h)|\ge 1/A$.

**Frequency lemma.** There is a nonzero signed rational $z=p/r$ in lowest terms, $r>0$, with
$$
 rh\equiv-p\pmod b,\qquad r\le16GA^2,\quad |z|\le 8A,\quad
 2|p|\le256GA^3,\quad 0<|2pX|_m\le32GA^3. \tag{2}
$$
If in addition $qX\equiv\tau\pmod m$ with $1\le q,|\tau|\le K$ and $300 K G A^3<m$, then
$$
                  |z|^2|\widehat C(h)|\le4K. \tag{3}
$$

Put $\phi=F_3/m$, $M=m^3$. Since $M\phi$ is integral the following binning is exact even at zero phase:
$$
 e(hd/b)=e(h\phi)e(-(h/b)\{b\phi\})
       =\sum_{j\bmod M} c_j e((h+jb)\phi).
$$
Expand $x\mapsto e(-(h/b)x/M)$ on $\mathbb Z/M$ with positive synthesis sign, at $x=M\{b\phi\}$. The geometric sum gives $|c_j|\le\min(1,2/(1+|j|))$, since for $j\ne0$ the distance of $j+h/b$ to $M\mathbb Z$ is at least $|j|-1/2$. Thus $\sum_j|c_j|\le1+4(1+\ln M)\le20L_0$ with $L_0=10+\log_2 b$.

Write $\nu=h+jb$, $d_j=m/\gcd(\nu X,m)$ and let $S_j$ be the sum of $e(\nu\phi)$ on the interval divided by b. The second phase difference is $\nu X/m$. Extend the same polynomial with frozen coefficients to all integers. For any integer $1\le J\le d_j$,
$$
                     |S_j|\le J^{-1/2}+2J/m. \tag{4}
$$
Indeed distinct shifts $0,\ldots,J-1$ have cross products forming geometric progressions with nontrivial ratios of order dividing m. Over m consecutive points the sum of squared moduli of the sum of shifts is $mJ$. Use Cauchy–Schwarz on the $N\le m$ starting points. The boundary cost is at most $2J^2$ before dividing by $Jb$. This gives (4).

Separate $d_j\ge m^{1/5}$. With $J=\lfloor m^{1/5}\rfloor$ these bins contribute in absolute sum at most $40L_0 m^{-1/10}$. For the others put $n_*=m/g$. The reduced denominator of $(h+j)/n_*$ is $d_j$ because $b\equiv1\pmod m$. Thus the remaining j occupy at most $m^{2/5}$ classes modulo $n_*$, by counting rational points of denominator below $m^{1/5}$ modulo one. On each class the sum of $|c_j|$ over $|j|>m^{1/2}$ is at most $4m^{-1/2}+12L_0/n_*$, by taking the first index on either side separately and then summing $2/(l n_*)$ for $1\le l\le M$ on each side.

There is **at most one** surviving index with $|j|\le m^{1/2}$ and $d_j<m^{1/5}$. Two would give a nonzero difference $(j-j')/n_*$ of absolute value at most $2m^{-5/12}<m^{-2/5}$, impossible for fractions with those denominators. The two discarded parts together cost at most
$$
 40 L_0 m^{-1/10}+m^{2/5}(4m^{-1/2}+12L_0 m^{-11/12})
 \le 100 L_0 m^{-1/10} < \tfrac12 m^{-1/12}.
$$
For example $200L_0<m^{1/60}$ already holds for $m\ge10^{12000}$ by comparing on successive decimal decades. Consequently the surviving term exists and $|c_j S_j|\ge |\widehat C(h)|/2$.

Take $z=\nu/m=p/r$. Then $\nu\ne0$, $rh\equiv-p\pmod b$, and $r\mid gd_j$ because $n_*\mid d_j\nu$. Since $|S_j|\le1$, we have $|c_j|\ge1/(2A)$ and $|z|\le2(1+|j|)\le8A$. Also $|S_j|\ge1/(2A)$, so (4) with $J=d_j<m^{1/5}$ gives $d_j\le16A^2$ since $2m^{-4/5}\le1/(4A)$. This proves the height bounds in (2).

Let $e_0$ be a least absolute signed remainder of $2pX$ modulo m. It is nonzero since $2|p|g\le256G^2 A^3<m$. On each class of k modulo $2r$, $(p/r)P(k)$ is constant modulo one by $\binom{x-2r}{2}-\binom{x}{2}=r(2r+1-2x)$. The remaining phase in $(p/r)F_3$ has step $-2pX/m$. The geometric sums give $|S_j|\le r/|e_0|$. Thus
$$
 |\widehat C(h)|\le2|c_j|r/|e_0|,\qquad |e_0|\le2Ar\le32GA^3.
$$
Under the additional hypothesis $qe_0\equiv2p\tau\bmod m$, and the absolute difference is at most $288KGA^3<m$, giving equality in the integers. Hence $|e_0|\ge2|p|/K$. Using $|z||c_j|\le4$ proves (3).

## 4. An almost binary complement

Here is the finite obstruction used in both length regimes. Let $H\ge T$, $m\ge H^{300}$. Suppose a real, integer-valued function f on the alphabet meets these conditions.

1. Its mean lies in $[1/20,19/20]$, $\|f\|_\infty\le H$, $\|f-f^2\|_2\le H^{-11}$ and $\|\widehat f\|_{\ell^{p_*}}\le H$.
2. It is a sum of at most nine cube blocks of §3 and an error with normalized absolute sum at most $H^{-24}/10$.
3. For each of those blocks $\gcd(X,m)\le H$, and $qX\equiv\tau\pmod m$ with $1\le q,|\tau|\le H^5$ for some q and signed $\tau$.

**Lemma.** These conditions are incompatible.

Let $S=\{h:|\widehat f(h)|\ge H^{-24}\}$, which contains zero. For each nonzero $h\in S$, by the error bound at least one cube block contributes at least $|\widehat f(h)|/10$ in modulus. Use (2) and (3) with $G=H$, $A=H^{24.2}$ and $K=H^5$. Indeed $A^{12}=H^{290.4}$ and $300 K G A^3=300 H^{78.6}<m$. There are lifts $z_h=p_h/r_h$ with
$$
 r_hh\equiv-p_h\pmod b,\quad r_h\le H^{50},\quad
 |z_h|\le H^{25},\quad |z_h|^2|\widehat f(h)|\le40H^5 . \tag{5}
$$
Use $z_0=0$ with denominator 1. For any $i+j+k=h$ in $\mathbb Z/b$ among these modes, $z_i+z_j+z_k=z_h$ exactly. Multiply the difference by all four denominators. The resulting integer is divisible by b by the congruences and has magnitude at most $4H^{225}<b$. This also handles pairs and uniqueness under the same height bounds.

For $\mu$ the mean of f, Parseval and integrality give
$$
 19/400\le\mu-\mu^2\le \sum_{h\ne0}|\widehat f(h)|^2
 \le H^{1.01}\left(\max_{h\ne0}|\widehat f(h)|\right)^{0.99},
$$
since $f^2\ge f$ pointwise. Thus some $h_0\ne0$ has $|\widehat f(h_0)|\ge H^{-1.2}$, using $H^{-0.178}<19/400$. At that mode reapply (2) on the contributing block with $G=H,A=H^{1.4}$, permitted since $H^{0.2}\ge10$. The denominator is at most $16H^{3.8}\le H^4$, and the numerator is nonzero. This is the same rational by uniqueness, so
$$
                        |z_{h_0}|\ge H^{-4}. \tag{6}
$$

Let P be the inverse Fourier sum restricted to S, and D that sum with each coefficient multiplied by $z_h$. The cutoff and (5) give
$$
\begin{aligned}
 \|P\|_\infty &\le \sum_{h\in S}|\widehat f(h)|
       \le H^{1.01+24\cdot0.01}=H^{1.25},\\
 \|P-f\|_2^2 &\le H^{1.01-24\cdot0.99}=H^{-22.75},\\
 \|D\|_2^2 &\le 40H^5 \sum_{h\in S}|\widehat f(h)|\le40 H^{6.25}\le H^8 .
\end{aligned}
$$
Since $P-P^2=(P-f)(1-P-f)+f-f^2$,
$$
       \|P-P^2\|_2\le 3H^{1.25-11.375}+H^{-11}\le H^{-10}.
$$

Write $\mathcal L$ for extraction of the $h_0$ Fourier coefficient and $G_*(x)=3x^2-2x^3$. Pair and triple additivity give
$$
 z_{h_0}\mathcal L(G_*(P))=6\mathcal L(D(P-P^2)).
$$
Indeed in each product only tuples of modes summing to $h_0$ contribute. Replacing $z_{h_0}$ by the sum of their lifts and using symmetry multiplies $\mathcal L(DP)$ by 2 for the square and $\mathcal L(DP^2)$ by 3 for the cube. The right side is bounded by $6H^{-6}$ by Cauchy–Schwarz. On the left use $P-G_*(P)=(1-2P)(P-P^2)$, giving
$$
 |\mathcal L(P-G_*(P))|\le (1+2H^{1.25})H^{-10}\le H^{-8}.
$$
By (6) the left side has modulus at least $\tfrac12 H^{-5.2}>6H^{-6}$, a contradiction. Equivalently apply `chain` and `obstruction` of [Chain.lean](../c12-effective/Chain.lean) with scalar parameter $H^{3/5}$.

## 5. Producing the complement

The high end in each power has length u before trimming and the low end has length v. Their square coefficients X are $a^2,-c^2$, and their cube coefficients $a^3,c^3$, by the top term and negative of the bottom term. Let $w=\min(u,v)$ and x be the longer digit (break ties arbitrarily). The longer end has length at least $m/10$. Its square, after margin and period truncation, has length at least $m/10-3-3\delta b\ge m/20$, so its period gives $\gcd(x^2,m)\le20$. Also $\gcd(x^3,m)\mid\gcd(x^2,m)^2$ by squaring a Bézout identity. Use this square block of density at least $1/50$ as the anchor B of §2.

In both cases below let l be the sum of the retained, period-truncated linear blocks including all squares. Put $f=1-l$. The other retained positions will be unsplit cube blocks, including the full modeled longer cube end. Thus the mean of f is at most $19/20$ by the anchor and at least $1/20$ since the longer cube end contributes at least $m/10-4$ positions outside the linear collection, and the whole model has at most $b+4$ positions.

Suppose there are at most H linear blocks, and write E for the model excess. As $0\le l\le H$, $\|f\|_\infty\le H$. At each label
$$
 |f-f^2|^2=l^2(l-1)^2\le H^3\max(l-1,0).
$$
Thus $\|f-f^2\|_2^2\le 3 H^3\delta\le H^{-22}$ for either choice of H below, both at most $T^{2564}$. The difference of f from the sum of retained cube blocks has normalized absolute sum at most
$$
           9\delta + \frac{\#\text{additional omitted cube positions}}b. \tag{7}
$$
Indeed one minus the full model has absolute sum equal to missing labels plus excess. The period truncations cost at most E more, even after splitting cube intervals. Each of the three costs is at most $3\delta b$.

### 5.1. Shorter length below $m/T^{25}$

Use $H=T$. The longer cube end gives $\gamma\ge1/50$ after the §2 deletions. By forcing and (2) with $G=10^3,A=10^{13}$, choose the sign to get
$$
 q x^3\equiv\tau\pmod m,\qquad
 1\le q,|\tau|\le256\cdot10^3(10^{13})^3 .
$$

Group the cubic junctions $iL+jv$ ($i+j\le3$) by i if $v=w$, and by $i+j$ if $u=w$. Groups are separated in order since $3v<L$ in the former case and $2u<v$ in the latter. Each group spans at most $3w$. Omit the intervals internal to the four groups at cost at most $12w$. Summing coefficients within each group amounts to replacing $b^v$ by 1 or by $b^L$ respectively. The resulting polynomial is $(xb^L-x)^3$. Hence the remaining three gaps have $X=x^3,-2x^3,x^3$. They include the longer end, and none is split. Their gcds are at most 800 and their remainders with q are $\tau,-2\tau,\tau$, all nonzero of magnitude at most $H^5$.

There are at most five linear blocks and $\|\widehat f\|_{\ell^{p_*}}\le1+5C_*\le H$. The error (7) is at most $9\delta+12/T^{25}\le H^{-24}/10$. Section 4 applies.

### 5.2. Both lengths at least $m/T^{25}$

Each end in the square has truncated length at least $m/(2T^{25})$ since only three margin positions and at most $3\delta b$ repeats are lost. Thus the square gcds are at most $2T^{25}$, excluding digits 0 and m. The cube gcds at the ends are at most $4T^{50}\le T^{51}$. For any model cube interval originally of length at least $m/T^{25}$ we have $\gamma\ge1/(5T^{25})$ after the margin and §2 deletions.

Apply forcing with $A=T^{27}$, then (2) with $G=T^{51}$ at each end. This gives positive multipliers and nonzero signed remainders all bounded by $256T^{51+81}\le T^{133}$. Taking the product of the multipliers gives
$$
 q a^3\equiv U,\qquad q c^3\equiv V \pmod m,\qquad
 1\le q,|U|,|V|\le T^{266}.
$$
The symbol U here denotes a remainder, independent of the notation in (1).

Two other cube intervals of length w before trimming have
$$
 X_1=c^2(3a-2c)\quad\text{on }[v,v+w),\qquad
 X_7=a^2(3c-2a)\quad\text{on }[2L+v-w,2L+v).
$$
For the first take the negative sum at exponents $0,v$ since all coefficients sum to zero. For the second take the sum at $2L+v,3L$. The adjacent junctions are $\min(2v,L)$ and $\max(2L,L+2v)$ respectively. This still works when the two lengths coincide. Difference of cubes gives
$$
 \gcd(X_1,m)\mid V^2(27U-8V),\qquad
 \gcd(X_7,m)\mid U^2(27V-8U).
$$
For example $X_1$ divides $c^6(27a^3-8c^3)$ and one multiplies by $q^3$. Both right sides cannot vanish since that would imply $(27^2-8^2)U=0$. Thus at least one gcd is at most $35 T^{798}\le T^{799}$. Exchange a and c and their remainders in the algebra if needed to take the first interval.

Apply forcing there with $A=T^{27}$ and (2) with $G=T^{799}$. All these choices satisfy $G^{12},A^{12}\le m$. Obtain $r X_1\equiv K\pmod m$ with $1\le r,|K|\le256T^{799+81}\le T^{881}$. Set
$$
 B'=3qr,\quad C=qK+2rV,\quad D=(B')^2 V,\quad Z=3rB'V.
$$
We have $B'ac^2\equiv C$. Squaring, using $(ac^2)^2=c^3(a^2c)$ and multiplying by q gives the second entry below. The others follow by direct multiplication.
$$
 D(a^3,a^2c,ac^2,c^3)\equiv (ZU,qC^2,B'VC,ZV)\pmod m .
$$
No division modulo m is used. This is the arithmetic of [Lift.lean](../c12-effective/Lift.lean). The bounds on $|B'|,|C|,|D|,|Z|$ are T to powers $1148,1148,2562,2296$ respectively. Each entry on the right is at most $T^{2562}$ in absolute value. Every X in the cube is a form in the four monomials with sum of absolute coefficients at most $(1+2+1)^3=64$. Thus on each cube block
$$
          1\le |D|\le T^{2562},\qquad |D|X\equiv E_X\pmod m,\quad |E_X|\le T^{2563}.
$$
Neither end has zero remainder since $|D|T^{51}<m$ and their gcds are at most $T^{51}$.

Split each zero-remainder interval into at most $|D|$ linear blocks by §1, truncating as specified there. All other cube intervals stay unsplit and have $\gcd(X,m)\le |E_X|$. Take $H=T^{2564}$. Then $H^{300}=10^{7\,692\,000}\le m$. We have at most $5+9T^{2562}$ linear blocks and
$$
       \|\widehat f\|_{\ell^{p_*}}\le 1+(5+9T^{2562})C_*\le H.
$$
There are no additional omissions in (7) so the error is at most $9\delta\le H^{-24}/10$. The at most nine remaining cube blocks have relations with $q=|D|$, $\tau=E_X$ as needed in §4. This proves the contradiction in the second case as well.
