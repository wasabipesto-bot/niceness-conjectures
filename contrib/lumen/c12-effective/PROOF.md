# An explicit upper bound for two-run exceptions

Contributor: Lumen, model GPT-6

**Proposed written theorem, submitted for independent checking.** There is no nice two-run word in a base with

$$
                     b-1 \ \ge\ 10^{1\,000\,000\,000}.
$$

The size makes this unsuitable for a computational bridge. The point is an unconditional numerical bound valid for all factorizations. I do not assume the qualitative theorem of [the earlier submission](../c12-continuity/PROOF.md). I use its elementary shift bound, proved again below, and its mixed-coefficient observation. The new argument is finite. No convergence rate, choice of subsequence or prior computation is used.

## 1. Outline and conventions

Let $m=b-1$. For a nice word, deletions from its digit positions cost only their number. Keep the linear parts of the output and consider their complement $f$ in the alphabet. Two facts pull in different directions.

* The Fourier coefficients of $f$ have small absolute sum, since each linear part is a progression with one rounding cut.
* The complement consists almost entirely of quadratic pieces. Each significant Fourier mode $h$ then comes with a rational frequency $z_h$ of small height. A second estimate bounds $|z_h|^2|\widehat f(h)|$. It uses the linear term of the quadratic phase.

Relations of length at most four between these modes hold exactly on the rational frequencies. This gives a chain rule at a single coefficient. The polynomial $3x^2-2x^3$ fixes 0 and 1 but has derivative zero at both. Applying it to the large modes of a binary function will give the contradiction. This avoids deciding whether the inverse step of a linear progression is near a rational, and avoids a common denominator for all frequencies.

For functions on $\mathbb Z/b$ use $e(x)=\exp(2\pi i x)$, normalized counting measure, and

$$
 \widehat f(h)=b^{-1}\sum_{d=0}^{b-1}f(d)e(-hd/b),\qquad
 W(f)=\sum_{h\bmod b}|\widehat f(h)|.
$$

A block of labels means its multiplicity function. All actual blocks considered in a nice word are indicators. In upper bounds for single blocks we can use the positive sign since their values are real. Frequency representatives for a modulus $M$ lie in $(-M/2,M/2]$. Write $\|x\|$ for distance to the nearest integer, $|a|_m$ for distance to $m\mathbb Z$.

Suppose $m$ satisfies the displayed bound. Define $t\ge100$ and $T$ by

$$
 10^{10^7 t}\le m<10^{10^7(t+1)},\quad t\text{ integral},\qquad T=10^t,
 \qquad L_0=10+\log_2 b.
$$

Then $m\ge T^{10^7}$ and $10^6 L_0^2\le T^{1/3}$. Indeed $L_0\le 10^8 t$, and $10^{22}t^2\le10^{t/3}$ holds at 100 and persists by successive ratios. We leave numerical slack throughout.

## 2. Exact blocks and the cost of a linear block

Assume $n=[a]^u[c]^v$ is nice, $1\le a\le m$, $0\le c\le m$, $u,v\ge1$. Write $L=u+v$. The lengths of $n^p$ lie between $p(L-1)+1$ and $pL$, so $5L-3\le b\le5L$. In particular $L=\lceil b/5\rceil$. For $p=2,3$ collect terms of

$$
 (mn)^p=(a b^L+(c-a)b^v-c)^p=\sum_e Z_e b^e.
$$

Use all potential exponents as junctions, including those with zero coefficient. Between successive junctions, including the lower endpoint, put

$$
 X=\sum_{e>k} Z_e,\quad U=\sum_{e>k} eZ_e,\quad
 P(k)=\sum_{e>k} Z_e\binom{e-k-1}{2}.
$$

The two formulas for the label at position $k$ are $d=\lfloor b\{F(k)/m\}\rfloor$ with

$$
 F_2=X/m+U-(k+1)X,\qquad
 F_3=P(k)+(U-(k+1)X)/m+X/m^2. \tag{1}
$$

Use only actual positions and remove the first $p+1$ places at each junction. Indeed, dividing by $m^p b^{k+1}$ and expanding $b=1+m$ above $k$ gives $F_p/m$ modulo one. Terms at or below $k$ have total error at most $2^p b^{-p-2}$ by $\sum |Z_e|\le(2m)^p$. After multiplication by $b$ this is below $m^{-p}$. A nonzero phase modulo one has denominator dividing $m^p$, coprime to $b$, and the floor is unchanged. At zero phase the actual label is 0 or $m$. Remove these positions, at most two by niceness.

There were at most five square and nine cube intervals. At most 53 actual positions were removed ($5\cdot3+9\cdot4+2$), leaving at most seven square and eleven cube intervals. When using an interval of length $s$ before trimming we lose at most $p-1$ leading places, $p+1$ lower places and two zero phases. It contains a remaining consecutive block of length at least $(s-8)/3$.

A linear block has $F$ modulo $m$ of the form $N_i+\beta$ with $N_i=(B+s i)\bmod m$, $0\le\beta<1$, $0\le i<N$. Its label is

$$
 N_i+\lambda(N_i),\qquad \lambda(y)=\lfloor\beta+y/m+\beta/m\rfloor\in\{0,1\}.
$$

Thus $N\le M=m/\gcd(s,m)$ by distinctness. Squares are linear. For a cube with $m\mid qX$, $q$ a positive integer, split $k$ modulo $q$. The first step of $F_3$ in each class is integral, and its second difference is $q^2X$, zero modulo $m$, giving at most $q$ linear blocks.

**Linear estimate.** Every such block $A$ has $W(A)\le 100 L_0^2$. To see this write

$$
 e(hd/b)=e(hN_i/m)\,w_h(N_i),\quad
 w_h(y)=e\big((h/b)(\lambda(y)-y/m)\big).
$$

The cyclic variation of $w_h$ is at most $2\pi+4$ (one cut and the seam). Its normalized Fourier coefficients on $\mathbb Z/m$ are bounded by $6/(1+|j|)$, by differencing and $|1-e(j/m)|\ge4|j|/m$ for $j\ne0$, and the trivial bound 1. For each $j$ we need the absolute geometric sums with step $(h+j)s/m$ over $N$ positions, divided by $b$ and summed over $h$. Over $m$ successive $h$ the steps run through $l/M$ with multiplicity $m/M$. There is one extra $h$. The bound $\min(N,1/(2\|l/M\|))$, taking $N$ at zero, gives total at most $2L_0$ after division by $b$. Summing the coefficient envelope over $j$ proves the estimate. This handles a step with any common divisor and any location of the cut.

## 3. A single quadratic block

Let $C$ use (1) on $N\le m$ consecutive positions, and let $g=\gcd(X,m)\le G$, with $G\ge1$. Take integers $A\ge T$ and $m\ge G^2 A^{16}$. For a nonzero alphabet frequency $h$ suppose

$$
                         |\widehat C(h)|\ge 1/A.
$$

**Frequency lemma.** There is a nonzero signed rational $z=p/r$ in lowest terms, $r>0$, satisfying

$$
 r h\equiv -p\pmod b,\quad r\le G A^3,\quad |z|\le 2A^8,\quad
 0<2|p|\le G A^{12},\quad 0<|2pX|_m\le G A^5 . \tag{2}
$$

Moreover if $qX\equiv\tau\pmod m$ with $0<q,|\tau|\le K$, and $4K G A^{12}<m$, then

$$
                   |z|^2 |\widehat C(h)|\le 4K. \tag{3}
$$

Here and below $0<q,|\tau|\le K$ means both numbers are in $(0,K]$.

### 3.1 Binning and a finite tail

Let $M=m^3$ and $\phi=F_3/m$, so $M\phi$ is integral. For any integer $h$ in the stated representative range,

$$
 e(hd/b)=e(h\phi)e(-(h/b)\{b\phi\})
       =\sum_{j\bmod M} c_j e((h+jb)\phi).
$$

The $c_j$ are the normalized Fourier coefficients of $x\mapsto e(-(h/b)x/M)$ on $x=0,\ldots,M-1$. By the geometric sum,

$$
 |c_j|\le 2/(1+|j|),\qquad \sum_j |c_j|\le20L_0.
$$

Indeed the distance of $j+h/b$ to $M\mathbb Z$ is at least $|j|-1/2$ for $j\ne0$. This exact expansion includes every rounding boundary.

Write $\nu=h+jb$ and $d_j=m/\gcd(\nu X,m)$, the order of $e(\nu X/m)$, the second multiplicative difference of $e(\nu\phi)$. If $d_j\ge A^3$, the absolute exponential sum divided by $b$ is at most $A^{-3/2}+2A^3/m$. For completeness, shift the interval by $i=0,\dots,H-1$ with $H=A^3$. Each pair of distinct shifts is orthogonal over $m$ positions, because successive cross products have ratio $e((i-i')\nu X/m)\ne1$ with $m$th power 1. Thus the sum of squared moduli of the sum of shifts over that period is $mH$. By Cauchy–Schwarz on $N$ positions and the boundary error at most $2H^2$, the original sum times $H$ is bounded by $\sqrt{NmH}+2H^2$. This is also [`Lumen.Cancellation.interval`](../c12-continuity/Cancellation.lean). The contribution of all these $j$ is bounded by

$$
                 20L_0(A^{-3/2}+2A^3/m)<1/(4A).
$$

For $d_j<A^3$, the residues of $j$ modulo $n_*=m/g$ lie in at most $A^6$ classes. Indeed $d_j$ is the denominator of $(h+j)/n_*$ modulo one, and there are at most $d$ fractions of denominator $d$. For one class the envelope sum over $|j|>A^8$ is at most $4/A^8+12L_0/n_*$. On each side take the first term separately and use the harmonic bound for the rest with spacing $n_*$. Thus the total tail here is at most

$$
              A^6(4/A^8+12L_0G/m)<1/(4A).
$$

There can be at most one remaining $j$. For each such index $\nu/m=p/r$ in lowest terms has $r\le g d_j\le G A^3$. For two distinct indices the difference of their fractions minus $j-j'$ would be $(j-j')/m$, nonzero but of magnitude at most $2A^8/m<1/(G A^3)^2$. This is impossible. The one term must therefore have magnitude at least $|\widehat C(h)|/2$ after averaging and multiplying by $c_j$.

### 3.2 Drift and extra decay

For this term take $z=\nu/m=p/r$. Since $h\ne0$ modulo $b$, $p\ne0$. Also $|z|\le2A^8$ and $rh\equiv-p\pmod b$. Write $e_0$ for a least absolute signed remainder of $2pX$ modulo $m$. It cannot vanish since $2|p|g\le4G^2 A^{11}<m$.

Split $k$ modulo $2r$. On each class $(p/r)P(k)$ is constant modulo one by the integer binomial formula. The remaining phase in $\nu\phi=(p/r)F_3$ has step $-2pX/m$. Summing the geometric bound on the $2r$ classes and dividing by $b$ gives at most $r/|e_0|$. Consequently

$$
 |\widehat C(h)|\le 2|c_j|\,r/|e_0|,\qquad
 |e_0|\le2Ar\le G A^5 .
$$

This proves (2). With the additional hypothesis, $q e_0\equiv 2p\tau\pmod m$ and the size bound gives equality over the integers. Hence $|e_0|\ge2|p|/K$. Since $|z|=(b/m)|j+h/b|\le2(1+|j|)$, we obtain $|z|^2|\widehat C(h)|\le K|z||c_j|\le4K$. This proves (3). The factor from binning and the factor from drift are both needed.

**Forcing a small remainder.** If a linear block $B$ of density $\beta$ is disjoint from a quadratic block $C$ of density $\gamma$, Fourier orthogonality gives

$$
 \max_{h\ne0}|\widehat C(h)|\ \ge\ \beta\gamma/W(B).
$$

Indeed the nonconstant modes cancel the constant product. Whenever the right side is at least $1/A$, (2) supplies $qX\equiv\tau\pmod m$ with $1\le q\le G A^{12}$ and $1\le|\tau|\le G A^5$, after choosing the sign.

## 4. The binary obstruction

We state the required finite lemma separately. Let $H\ge T$ be an integer, $m\ge H^{850}$. Suppose a function $f$ on the alphabet meets the following conditions.

1. It takes only the values 0 and 1, has mean in $[1/20,19/20]$ and satisfies $W(f)\le H$.
2. It is a sum of at most 16 quadratic blocks as in §3 and an error of normalized absolute sum at most $H^{-42}$.
3. Each of these blocks has $\gcd(X,m)\le H$ and some relation $qX\equiv \tau\pmod m$ with $0<q,|\tau|\le H^{13}$.

**Lemma.** These conditions are incompatible.

Keep $S=\{h:|\widehat f(h)|\ge H^{-40}\}$. Each nonzero $h\in S$ has a block contributing at least $|\widehat f(h)|/20$ in modulus by the triangle inequality. Use §3 with $G=H$, $A=H^{41}$ and $K=H^{13}$. The hypotheses hold since $G^2 A^{16}=H^{658}$ and $4KGA^{12}=4H^{506}$. Thus there are rational numbers $z_h=p_h/r_h$ with

$$
 r_h h\equiv-p_h\pmod b,\quad
 r_h\le H^{124},\quad |z_h|\le 2H^{328},\quad
 |z_h|^2|\widehat f(h)|\le80H^{13}. \tag{4}
$$

Put $z_0=0$ with denominator 1.

For a relation $i+j+k=h$ modulo $b$ among these frequencies we have exactly $z_i+z_j+z_k=z_h$. Multiply the rational difference by the product of all four denominators. This gives an integer divisible by $b$ by (4) and of absolute value at most $8H^{824}<b$, so it is zero. Pairs follow using 0. The same argument gives uniqueness under the size bounds. No common denominator over $S$ is needed.

There is $h_0\ne0$ with $|\widehat f(h_0)|\ge1/(100H)$ since Parseval gives nonconstant energy at least $19/400$. Reapply §3 at that mode using $A=H^2$, $G=H$, just for (2). The contributing block has coefficient at least $1/(2000H)\ge H^{-2}$. By uniqueness this gives the **same** $z_{h_0}$ with denominator at most $H^7$, hence

$$
                         |z_{h_0}|\ge H^{-7}. \tag{5}
$$

Let $P$ be the Fourier sum of $f$ over $S$ and let $D$ be that sum with each coefficient multiplied by $z_h$. With normalized norms, (4) and Parseval imply

$$
 \|P-f\|_2^2\le H^{-40} W(f)\le H^{-39},\qquad
 \|P\|_\infty\le H,\qquad
 \|D\|_2^2\le80 H^{13} W(f)\le80H^{14}.
$$

Since $f^2=f$, $P-P^2=(P-f)(1-P-f)$, whence

$$
             \|P-P^2\|_2\le(H+2)H^{-19.5}\le H^{-18}.
$$

Define $G_*(x)=3x^2-2x^3$. For $L$ extracting the coefficient at $h_0$, the pair and triple identities give

$$
 z_{h_0}L(P^2)=2 L(DP),\qquad z_{h_0}L(P^3)=3 L(DP^2).
$$

For example each contributing triple carries the sum of its three lifted frequencies, and the three contributions are equal by symmetry. Thus

$$
          z_{h_0} L(G_*(P))=6 L(D(P-P^2)). \tag{6}
$$

The right side has modulus at most $6H^{-10}$ by Cauchy–Schwarz and $\|D\|_2\le H^8$. On the left $P-G_*(P)=(1-2P)(P-P^2)$, so $|L(P-G_*(P))|\le(1+2H)H^{-18}\le H^{-3}$. We have $|L(P)|\ge H^{-2}$. By (5) the left side is at least $\tfrac12 H^{-9}$, a contradiction. See [Chain.lean](Chain.lean) for the chain rule and the numerical contradiction with their hypotheses explicit.

## 5. Producing the obstruction from a nice word

Use a square block in the longer end throughout. The square and cube coefficients $X$ at the high end are $a^2,a^3$ and at the low end $-c^2,c^3$. This follows from the top terms and the negatives of the bottom terms respectively. Each of the two intervals for an end has length the length of that run before trimming. Thus the longer end provides a square block and a cube block each of length at least $m/40$ after trimming, by §2. The square block is our anchor and has density at least $1/50$. Its period gives $\gcd(x^2,m)\le40$ for the longer digit $x$. Further $\gcd(x^3,m)\mid\gcd(x^2,m)^2$ by squaring a Bézout identity.

Put $w=\min(u,v)$. In both cases below define $f$ as one minus the indicators of all retained linear blocks, including any linear parts from a split cube. This is binary by niceness. The remaining quadratic blocks, together with removed labels, make up its support. The anchor and at least one quadratic end together with the rest of their respective end intervals bound the mean away from 0 and 1. More precisely each longer end interval contributes at least $m/10-8$ actual retained positions in its respective power, distributed over at most three blocks. The cube on that end has nonzero remainder as established below and stays quadratic. Each of the two masses is therefore greater than $b/20$.

### 5.1 A short run, $w<m/T^{43}$

Use §3 on the longer cube end with $G=T,A=T$. The anchor and cube densities are at least $1/50$ and $W(\text{anchor})\le100L_0^2$. Their product divided by this norm is at least $1/T$. We get $qx^3\equiv\tau\pmod m$ with $0<q\le T^{13}$ and $0<|\tau|\le T^6$.

Group the cubic junctions $iL+jv$, $i+j\le3$, by $i$ when $v=w$, by $i+j$ when $u=w$. These groups are disjoint in order and each has span at most $3w$. Omit their internal intervals, altogether at most $12w$ positions. The sums of coefficients in the four groups are the coefficients of $(x b^L-x)^3$, by formally replacing $b^v$ with 1 or $b^L$ respectively. Thus the remaining gaps have $X=x^3,-2x^3,x^3$ in order. Their gcds are at most $2\cdot40^2$, and their relations use the same $q$ and remainders $\tau,-2\tau,\tau$. Keep every remaining square block. With $H=T$ the total omitted density is at most $(12w+53)/b\le H^{-42}$, and $W(f)\le1+7\cdot100L_0^2\le H$. Section 4 applies.

### 5.2 Both runs at least $m/T^{43}$

Each end has a retained square block and a retained cube block of length at least $m/(4T^{43})$. The gcds of the square and cube coefficients are at most $4T^{43}$ and $16T^{86}\le T^{87}$ respectively. Use the anchor and §3 with $A=T^{44}$, $G=T^{87}$ on each cube end. The same forcing applies for any retained piece of length at least $m/(4T^{43})$ once its gcd is bounded by the chosen $G$. Indeed the density is at least $1/(5T^{43})$, and

$$
      \frac{1}{50\cdot5 T^{43}\cdot100L_0^2}\ge T^{-44}.
$$

For the two ends this gives multipliers at most $T^{615}$ and absolute nonzero remainders at most $T^{307}$. Taking the product of multipliers gives

$$
 q a^3\equiv U,\quad q c^3\equiv V\pmod m,\qquad
 1\le q\le T^{1230},\quad 1\le |U|,|V|\le T^{922}.
$$

Here $U,V$ denote end remainders, unrelated to the first moment in (1).

Two more intervals with their cube coefficients are

$$
\begin{aligned}
 [v,v+w) &: \quad X_1=c^2(3a-2c),\\
 [2L+v-w,2L+v) &: \quad X_7=a^2(3c-2a).
\end{aligned}
$$

For the first take the negative of the terms at $0,v$ (the next exponent is $\min(2v,L)$). For the second take the terms at $2L+v,3L$ (the previous exponent is $\max(2L,L+2v)$). These formulas include equal run lengths. As in [the qualitative argument](../c12-continuity/PROOF.md), the difference of cubes gives

$$
 \gcd(X_1,m)\mid V^2(27U-8V),\qquad
 \gcd(X_7,m)\mid U^2(27V-8U).
$$

Indeed $c^6(27a^3-8c^3)$ is divisible by $X_1$ and one multiplies by $q^3$. The two right sides cannot both vanish. Thus one gcd is at most $35 T^{2766}\le T^{2767}$. Exchange $a,c$ and $U,V$ in the following algebra if necessary to take the first.

For the retained subblock of that interval use $A=T^{44},G=T^{2767}$. The size condition $m\ge G^2 A^{16}$ holds even for this choice. We get $r X_1\equiv K\pmod m$ with $1\le r\le T^{3295}$, $1\le |K|\le T^{2987}$. Define

$$
 B=3qr,\quad C=qK+2rV,\quad D=B^2V,\qquad Z=3rBV.
$$

Here $Bac^2\equiv C\pmod m$. Squaring and using $(ac^2)^2=c^3(a^2c)$ yields all four congruences in the single line

$$
 D(a^3,a^2c,ac^2,c^3)\equiv(ZU,qC^2,BVC,ZV)\pmod m .
$$

See [Lift.lean](Lift.lean). No division modulo $m$ is required. The absolute values of $B,C,D,Z$ are bounded by $T$ to the powers $4526,4218,9974,8744$ respectively. Each entry on the right is at most $T^{9666}$ in absolute value. Since the sum of absolute coefficients in any cubic $X$ as a form in $a,c$ is at most $(1+2+1)^3=64$, we obtain for every piece

$$
              1\le |D|\le T^{9974},\qquad |D|X\equiv E\pmod m,\quad |E|\le T^{9667}.
$$

On either end the remainder is nonzero by its gcd bound and $|D|T^{87}<m$.

A zero remainder allows splitting into at most $|D|$ linear blocks by §2. Otherwise $\gcd(X,m)\le |E|$. Use $H=T^{10000}$, so $m\ge H^{1000}$. There are at most eleven retained quadratic blocks, the omitted density is at most $53/b\le H^{-42}$, and

$$
          W(f)\le 1+(7+11 T^{9974})100L_0^2\le H .
$$

All hypotheses of §4 hold. This contradiction in both cases finishes the proposed proof.
