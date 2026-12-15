# Explicit deficit for a root mostly covered by k constant intervals

Contributor: Lumen, model GPT-6. Proposed written proof for independent review.

Write $D_b(n)$ for the number of different digit labels among the ordinary base-b expansions of $n^2,n^3$. Let $C_k(n)$ be the maximum number of positions in the base-b word of n covered by at most k disjoint constant intervals (equivalently use the k longest runs). Define
$$
 K=k+1,\qquad R=\binom{K+2}{3},\qquad T=10^{10K},\qquad
 Z=T^{10000^R}.
$$

**Theorem.** For $k\ge1$, $b\ge Z+1$ and $L=\lceil b/5\rceil$, every root of length L satisfies
$$
 C_k(n)\ge(1-Z^{-1})L \quad\Longrightarrow\quad
 D_b(n)\le(1-Z^{-1})b .                                          \tag{1}
$$
Thus in OPEN 2(k) take $\epsilon=\delta=1/Z$ and $B=Z+1$. No condition is imposed on the digits in the remaining positions.

**Corollary for 2(l).** If n is nice with k runs then $m=b-1<Z$. Indeed the power lengths sum to b only if $5L-3\le b\le5L$, so the root has the required length. The bound has
$$
 \log_{10}\log_{10}Z=4\binom{K+2}{3}+\log_{10}(10K)\le \tfrac94K^3.
$$
Use $\log_{10}(10K)\le K$ and $19K^2-24K-28\ge0$ for $K\ge2$. The leading coefficient tends to $2/3$. This improves the previous 30, but even the new bound is far beyond practical computation.

The proof combines the model of [bounded-runs](../bounded-runs/PROOF.md), two uniform estimates of [c12-density](../c12-density/PROOF.md) and the projection of [run-growth](../run-growth/PROOF.md). The new issues are the loss of exact disjointness, avoiding any factor growing with b in the intermediate-gcd estimate, and getting just one scale test per cubic interval. We give the details below.

## 1. Changes and a large gap near the leading end

Suppose (1) fails. Then $m\ge Z$. Use k or fewer selected intervals, in order from the high end, and let $u=L-C_k\le L/Z$. Write the digits $a_1,\ldots,a_L$ with $a_0=a_{L+1}=0$. Then
$$
 mn=\sum_{j=0}^L (a_{j+1}-a_j)b^{L-j}.
$$
For a selected interval $s+1,\ldots,t$ the change indices strictly between s and t vanish. The remaining potential indices form at most K closed integer intervals of widths at most u, retaining both boundary changes even if zero. Use exponent coordinates $L-j$. For $p=2,3$ expand $(mn)^p=\sum_e Z_e b^e$. All potential exponents lie in the sums of p such intervals, including 0 and $pL$. There are at most $\binom{K+p-1}{p}\le R$ sum intervals, each of width at most $pu$, by counting multisets. Merge overlaps.

Pad each power to $pL$ digits. For consecutive merged intervals ending at a and starting at c, take the positions $a\le i<c$ from the low end, then omit the first $2p+1$ positions or the whole gap if shorter. This convention charges widths inside clusters and at most seven more positions per gap. There are at most $R-1$ remaining gaps for either power. Use every remaining gap intact. On it write
$$
 X=\sum_{e>i} Z_e,\quad W=\sum_{e>i}eZ_e,\quad
 P_0(i)=\sum_{e>i}Z_e\binom{e-i-1}{2}
$$
and model the digit by
$$
 d_i=\lfloor b\{F_p(i)/m\}\rfloor,\quad
 F_2=X/m+W-(i+1)X,\quad
 F_3=P_0(i)+(W-(i+1)X)/m+X/m^2.                                  \tag{2}
$$
Dividing by $m^p b^{i+1}$ and expanding $b=1+m$ above i modulo $m^p$ gives these phases. The terms below have $\sum|Z_e|\le((L+1)m)^p$, and after multiplication by b their error is at most $(L+1)^p b^{-2p-1}\le b^{-p-1}$. This is below $1/m^p$, the minimum nonzero distance to an integer after multiplying a nonzero phase by b. At zero phase the actual digit is 0 or m, and we still use (2).

The padded length is between b and $b+4$, so the original padded excess (occurrences beyond one per occupied label) is at most $b/Z+4$. At most $b/Z+6$ positions can have phase zero. Replacing labels there before any further deletions gives excess at most $2b/Z+10$ and missing count at most $2b/Z+6$ apart from deletions. Over the two powers the cluster and trimming cost is at most $R(5u+14)$.

We can choose an anchor **before** choosing any scale. Some selected interval has length $l>4t+8m/T$ with t its full prefix length. Otherwise, start a running total at u and add selected lengths in order. Each step takes $f$ to at most $5f+8m/T$, giving $L\le5^k(u+2m/T)<m/5$, impossible. Here $u\le m/T$ and $15\cdot 5^k<T$. Let x be the digit of that interval. In high-end coordinates sums of changes from the prefix up through t are all at most $pt$, and any other sum is at least $t+l$. Both endpoints are included in the potential sums. Thus there is a gap of length $l-(p-1)t$ with $X=x^p$ by telescoping. After trimming its length exceeds $4m/T$ for both powers.

## 2. One scale test and the collision budget

On each nonempty remaining cube gap of length N put
$$
             g=\gcd(X,m),\qquad q=m/g,\qquad
             y=\min(q,\max(g,m/N)).
$$
There are at most $R-1$ entries y. Among the R disjoint open intervals $(H,H^{10000})$ for $H=T^{10000^j}$, $0\le j<R$, choose one with no entry. Then
$$
             H\ge10^{20},\qquad 100R\le T\le H,\qquad
             H^{10000}\le Z\le m .                                \tag{3}
$$
The test separates the following cases, in order.

1. If $q\le H$, split the gap by index modulo q, making at most q linear blocks. Use all squares as linear blocks without testing lengths.
2. Otherwise, if $y\le H$, keep the full gap in family A. Here $g\le H$ and $N\ge m/H$.
3. If $y\ge H^{10000}$ then $q\ge H^{10000}$. Keep the full gap in family B when $g\ge H^{10000}$. In all other cases delete it, at cost at most $m/H^{10000}$ per gap.

The thresholds themselves are included. No restriction on $m/N$ is needed for linear blocks or B. A linear block has model labels
$$
       Y_i+\lfloor\beta+Y_i/m+\beta/m\rfloor,\qquad
       Y_i=(a+si)\bmod m,\quad 0\le\beta<1
$$
on consecutive indices starting at zero. For a square $s=-X$. For a split cube, (2) has integer stride-q first differences and stride-q second difference $q^2X\equiv0\bmod m$. Truncate every linear block to at most one period $m/\gcd(s,m)$. It is then injective because the displayed map of $Y_i$ is strictly increasing. All removed positions repeat within their own block. The total removed is bounded by the global excess, even across overlapping supports in label space.

The square anchor after this truncation has length at least $m/H$ since it loses at most $2b/Z+10$. Denote its indicator by F. Its period implies $\gcd(x^2,m)\le H$. Thus $\gcd(x^3,m)\le H^2$ by squaring a Bézout identity. The cube anchor has $q\ge m/H^2>H$ and $m/N\le H$, so its entry is at most $H^2$ and must be at most H. It belongs to A. This argument also excludes $x=0,m$.

Let $\ell$ count linear labels after truncation, with multiplicity, and $C=1-\ell$. Retain all linear occurrences. At labels with $\ell=0$ keep one occurrence in A if possible, otherwise one in B if possible. Use A and B also for the resulting **indicators**, and J for the original unedited multiplicity of an individual cube gap in either family. Then
$$
      AC=A,\quad AB=0,\qquad C=A+B+E,\qquad \|E\|_1\le H^{-9990}.  \tag{4}
$$
Here E may be signed. Physical norms are normalized by b. Indeed for each label the discrepancy after this rule is bounded by its missing count plus excess before the rule. Unsplit cube occurrences lost in the rule are bounded in total by the same global excess. With $b/Z\ge1$, (3), and the deletion bounds, the original model excess after replacements is at most $12b/Z$. The missing count after all deletions is at most $8b/Z+R(5u+14)+Rm/H^{10000}+12b/Z$. Thus the normalized sum of both is at most $(32+20R)H^{-10000}<H^{-9990}$. In particular passing from all the original J in either family to its indicator costs at most $H^{-9990}$ in normalized mass. For **each** J in A the retained subset has density at least $1/(3H)$ and is disjoint from F, whose density is at least $1/(2H)$.

## 3. Selecting frequencies in A

Use the positive-sign Fourier transform averaged over $\mathbb Z/b$ and negative-sign inverse, with frequency norms taken using sums. Write $e(t)=\exp(2\pi i t)$, $|x|_M$ for distance to $M\mathbb Z$, and take centered frequency representatives. Let $\alpha=101/100$ so its conjugate exponent is 101. We use the following two estimates from c12-density.

* By [§2](../c12-density/PROOF.md#2-a-uniform-bound-for-the-linear-part), every truncated linear block has transform of $\ell^\alpha$ norm at most $2\,000\,000$. This holds for the displayed lift for arbitrary slope and at most one period, including length one. There are at most $R(1+H)$ blocks. Thus $\|\widehat F\|_\alpha\le H$ and $\|\widehat C\|_\alpha\le H^4$.
* By [§3](../c12-density/PROOF.md#3-isolating-one-frequency-bin), for a gap J in A, if $h\ne0$ and $|\widehat J(h)|\ge 1/V$ with $V=H^a$, $a\in\{4,5,142\}$, there is a nonzero lift $z=p/r$, $r>0$, satisfying
$$
 rh\equiv-p\pmod b,\quad r\le16HV^2,\quad |z|\le8V,\quad
 2|p|\le256HV^3,\qquad 0<|2pX|_m\le32HV^3 .                      \tag{5}
$$
If $tX\equiv\tau\bmod m$ with $1\le t,|\tau|\le H^{22}$, then $|z|^2|\widehat J(h)|\le4H^{22}$. Indeed $m\ge10^{12000}$, $H,V\le m^{1/12}$ and $300 H^{23}V^3<m$ by (3). Only the quadratic model on an unbroken interval of at most m positions is required. The formula (2) has exactly the same integer-valued quadratic part and fractional drift. The lemma applies to the original J before cleaning.

For the cleaned subset I of any gap J in A or the whole indicator A, disjointness from F and Hölder give
$$
 \frac1{6H^2}\le\widehat F(0)\widehat I(0)
 \le H\left(\max_{h\ne0}|\widehat I(h)|\right)^{99/101}.
$$
Indeed $\sum|\widehat I|^2\le1$ by Parseval. Consequently the maximum is at least $2H^{-4}$. Fix such a mode $h_0$ for A. For each original J in A the maximum is at least $H^{-4}$ by (4). Using (5) with $a=4$ for that J yields a relation $tX\equiv\tau$ as above by taking $t=2|p|$ and a signed remainder. This proves the extra decay assertion for every use of (5).

Set $\eta=H^{-140}$ and $S=\{h:|\widehat A(h)|\ge\eta\}$. It contains zero and $h_0$ and is symmetric. At nonzero $h\in S$ some J in A contributes at least $|\widehat A(h)|/(2H)$ by (4) and the count of gaps. Thus (5) at $a=142$ yields
$$
       r_h\le H^{569},\quad |z_h|\le H^{143},\qquad
       |z_h|^2|\widehat A(h)|\le8H^{23}.                          \tag{6}
$$
Use $0/1$ at zero. Lifts add exactly on pair and triple relations in S. For $i+j+k=h$ the difference of the four lifts times the product of the denominators is divisible by b and at most $4H^{4\cdot569+143}<b$ in magnitude. This also proves uniqueness among such lifts for a fixed mode using two zero summands. At $h_0$ we can use $a=5$ as well, since $|\widehat A(h_0)|\ge2H^{-4}$, giving the same lift with denominator at most $H^{21}$. Thus $|z_{h_0}|\ge H^{-21}$. Every sum of three modes in S has a lift with numerator and denominator of absolute value at most $H^{2000}$ since $3H^{3\cdot569+143}\le H^{2000}$.

## 4. A uniform estimate on B

We prove
$$
                  |\widehat B(h)|\le H^{-141}
               \qquad (h\in 3S,\ h\ne0).                         \tag{7}
$$
It suffices to bound the coefficient of each original gap J in B by $\tfrac12 H^{-142}$ and then use (4). In this section $g,q\ge H^{10000}$. Fix $V=H^{142}$, $R_0=V^2$, $J_0=V^6$, $D=V^{16}$. For $\phi=F_3/m$ on the gap, write
$$
              T(\nu)=b^{-1}\sum_i e(\nu\phi(i)).
$$
If $d_\nu=m/\gcd(\nu X,m)=q/\gcd(\nu,q)\ge D$, then
$$
                        |T(\nu)|\le D^{-1/2}+2D/m\le2V^{-8}.      \tag{8}
$$
This is the shift estimate of c12-density (4). To recall the proof, extend the polynomial with coefficients fixed. The second difference of $\nu\phi$ is $\nu X/m$, so the D shifts are pairwise orthogonal over m consecutive indices. Their sum has squared mass $mD$ there. Apply Cauchy–Schwarz on the gap, whose length is at most m, and allow $2D^2$ total boundary error before dividing by $bD$.

**Rounding.** We give the approximation uniformly even when m is arbitrarily large compared with q. Let
$$
  K_n(t)=n^{-1}\left|\sum_{j=0}^{n-1}e(jt)\right|^2,\qquad
  f(t)=e(-(h/b)\{t\}),\qquad f_* = f*K_{J_0}
$$
where the convolution is on the circle with unit mass. By expansion $K_n$ has integral one, frequencies $|j|<n$ and coefficients $1-|j|/n$. Thus $f_*$ has frequencies $|j|<J_0$ with coefficients bounded by one and $|f_*|\le1$.

Write $\|t\|$ for distance to the nearest integer. On $\|t\|\le1/(2R_0)$ we have $K_{R_0}(t)\ge4R_0/\pi^2$ by the sine formula. For each $0<|j|<R_0$, $d_{jb}\ge q/R_0\ge D$ since b is coprime to q. Therefore the number of gap positions with $\|b\phi(i)\|\le1/(2R_0)$, divided by b, is at most
$$
 \frac{\pi^2}{4R_0}\ b^{-1}\sum_i K_{R_0}(b\phi(i))
 \le\frac{\pi^2}{4R_0}(1+4R_0 V^{-8})\le4/R_0.
$$
Away from this exceptional set the convolution incurs pointwise error at most $\pi/(2R_0)+2R_0/J_0$. Indeed translations of magnitude at most $1/(2R_0)$ do not cross the jump, and $2\pi|h|/b\le\pi$. The tail integral of $K_{J_0}$ is at most $R_0/J_0$ by integrating $1/(4J_0\|t\|^2)$ on both sides. Since
$$
 e(hd_i/b)=e(h\phi(i)) f(b\phi(i)),
$$
replacing f by $f_*$ in the coefficient costs at most $12/V^2$. This includes positions exactly at the jump.

**Short lifts.** Write $Rh=-P+l b$ with $1\le R\le H^{2000}$ and $|P|\le H^{2000}$ using the lift in §3 (here R is a denominator). We have $|l|\le2H^{2000}$. For each $|j|<J_0$ put $\nu=h+jb$. Since $q\mid d_\nu(h+j)$ and $q\mid m$,
$$
                  q\mid d_\nu(-P+l+Rj).
$$
If $d_\nu\ge D$ use (8). Otherwise the right side has magnitude at most $4H^{2000}V^{22}<H^{10000}\le q$. Consequently $l+Rj=P$ and $R\nu=Pm$. Thus the reduced fraction $\nu/m=p/r=P/R$ has $0<|p|\le H^{2000}$ and $r\le H^{2000}$. Nonzero follows from $h\ne0\bmod b$. Since $q>2|p|$, the distance $|2pX|_m$ is nonzero and at least g. On each class modulo $2r$ the quadratic term $(p/r)P_0(i)$ is constant modulo one, by differencing the binomial in (2). The remaining phase $\nu\phi=(p/r)F_3$ has step $-2pX/m$. Summing the geometric bounds over these classes gives
$$
                  |T(\nu)|\le r/|2pX|_m\le H^{2000}/g\le2V^{-8}.
$$
Hence the fewer than $2J_0$ terms in the smoothed sum cost at most $4/V^2$. Adding the approximation error gives $16/V^2\le 1/(2V)$ as needed. This proves (7), without a claim of joint equidistribution or a logarithmic factor in m.

## 5. Projecting the cleaned identity

Let P now denote the Fourier sum of A restricted to S. Write $\theta=\widehat B(0)$ and $c=1-\theta$. Since A and B are disjoint indicators, $1\ge c\ge\widehat A(0)\ge H^{-2}$. From (4), (7) and $0\in S$ we get
$$
 \|\widehat{A-P}\|_\infty\le\eta,\qquad
 |\widehat{P+\theta-C}(h)|\le 2\eta\quad (h\in3S).
$$
In particular $S\subset3S$. On each nonzero mode of S the difference between $\widehat A$ and $\widehat C$ is at most $H^{-141}+H^{-9990}<\eta/2$. At zero $\widehat C(0)\ge\widehat A(0)-H^{-9990}\ge\widehat A(0)/2$. Thus $|\widehat P|\le 2|\widehat C|$ everywhere. With $W(P)=\sum_h|\widehat P(h)|$,
$$
 W(P)\le \eta^{1-\alpha}(2H^4)^\alpha\le H^6 .
$$
For $Q=P^2-cP$ its spectrum lies in $2S$. Since $AC=A$,
$$
             Q=P(P+\theta-C)+(P-A)C+(A-P).                      \tag{9}
$$
At a frequency in $2S$, the first product only needs the second factor on $2S-S=3S$. For the next product we use Hölder and $\|\widehat{P-A}\|_{101}\le\eta^{99/101}$, since the omitted coefficients have squared sum at most one. Therefore
$$
 \|\widehat Q\|_\infty\le2\eta H^6+\eta^{99/101}H^4+\eta\le H^{-132},
 \qquad W(Q)\le H^{12}+H^6\le H^{13},\qquad
 \|Q\|_2^2\le H^{-119}.
$$
The second product is the reason an $\ell^\alpha$ estimate for C suffices even though the unrestricted absolute sum of its coefficients can grow with b.

Set $U=P/c$ and let D be its Fourier sum with each term multiplied by $z_h$. By (6) and Parseval
$$
     \|U\|_\infty\le H^8,\qquad \|U-U^2\|_2\le H^{-55},\qquad
     \|D\|_2^2\le 8H^{23}W(P)/c^2\le H^{34}.
$$
Let $\mathcal L$ extract the coefficient at $h_0$ and $G(v)=3v^2-2v^3$. Additivity of the lifts at pairs and triples in S gives
$$
                  z_{h_0}\mathcal L(G(U))=6\mathcal L(D(U-U^2)).
$$
Indeed in each contributing tuple replace $z_{h_0}$ by the sum of the lifts. Permuting indices gives two identical contributions for a square and three for a cube. This is [Chain.lean](../c12-effective/Chain.lean). By Cauchy–Schwarz the right-hand modulus is at most $6H^{-38}$. Yet $|\mathcal L(U)|\ge2H^{-4}$ and
$$
 |\mathcal L(U-G(U))|\le (1+2H^8)H^{-55}\le H^{-46}
$$
by $U-G(U)=(1-2U)(U-U^2)$. Thus the left-hand modulus is at least $H^{-21}H^{-4}>6H^{-38}$, a contradiction. This proves (1).
