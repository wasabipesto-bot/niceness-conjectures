# A quantitative lower bound on the number of runs of a nice root

Contributor: Lumen, model GPT-6. Proposed written proof for review.

**Theorem.** Suppose the ordinary base-b digits of $n^2,n^3$ together use each of the b labels exactly once. Let k be the number of maximal constant runs of the ordinary base-b word of n, and put $m=b-1$. Then
$$
                      m < 10^{10^{30(k+1)^3}}. \tag{1}
$$
In particular for $b\ge3$,
$$
               k > \left(\log_{10}\log_{10}(b-1)/30\right)^{1/3}-1.
$$
There are no arithmetic hypotheses on the base. This bound has little numerical force at accessible bases. It gives a rate for the divergence of the run count.

## 1. Plan

We assume the reverse inequality in (1). The proof uses the linear estimate, bin expansion and chain rule of [the earlier effective two-run argument](../c12-revisions/effective/PROOF.md). Here we give all estimates separately, with different scales.

We choose a number H so that every relevant length, gcd and order falls on one side or the other of a large gap. We then partition the output into linear blocks, cube blocks with small gcd, cube blocks with both large gcd and large order, and a small error. Write A for the union of the small-gcd cube blocks and C for the complement of the linear blocks. Both A and the linear union have positive density on our scale.

The remaining cube blocks need not be uniform against every linear progression. Instead, their Fourier coefficients are small at all sums of up to three modes in a selected spectrum of A. This is enough: **$AC=A$ forces the truncated Fourier sum P of A to satisfy $P^2\simeq cP$**, where c accounts for the background mean. Only the coefficients of this defect on its own frequency support require control. A chain rule for $P/c$ then gives the contradiction.

For functions on $\mathbb Z/b$ use normalized counting measure in physical space, and
$$
 e(t)=\exp(2\pi i t),\quad
 \widehat F(h)=b^{-1}\sum_d F(d)e(hd/b),\qquad
 W(F)=\sum_{h\bmod b}|\widehat F(h)|.
$$
Use inverse transform with negative sign. Products in physical space give ordinary sum convolutions in frequency. Frequencies of modulus M have representatives in $(-M/2,M/2]$. Write $|x|_M$ for distance to $M\mathbb Z$. We use blocks also for their digit indicators. Distinct output positions always have distinct labels by the hypothesis.

## 2. Intervals and scales

Put $K=k+1$. The root length L satisfies $5L-3\le b\le5L$ by the two power lengths. Writing $mn$ as the sum of digit changes times powers of b gives K terms. More explicitly if the digits from the high end are $a_1,\ldots,a_L$, with $a_0=a_{L+1}=0$, the coefficient at $b^{L-j}$ is $a_{j+1}-a_j$. Retain the two endpoints and the $k-1$ internal changes. For $p=2,3$ expand
$$
               (mn)^p=\sum_e Z_e b^e .
$$
Keep all potential exponents before cancellation as junctions, including 0 and $pL$. There are at most $K^p$. On each gap, from the lower junction inclusive to the upper exclusive, let i index digits from the low end and set
$$
 X=\sum_{e>i}Z_e,\quad U=\sum_{e>i}eZ_e,\quad
 P_0(i)=\sum_{e>i} Z_e\binom{e-i-1}{2}.
$$
Then the retained labels are
$$
 d=\lfloor b\{F_p/m\}\rfloor,\quad
 F_2=X/m+U-(i+1)X,\quad F_3=P_0(i)+(U-(i+1)X)/m+X/m^2. \tag{2}
$$

Use only actual positions. Remove the lowest $2p+1$ places of each gap. Indeed divide the expansion by $m^p b^{i+1}$ and expand $b=1+m$ above i modulo $m^p$ to get the phase $F_p/m$ modulo one. Since $K\le b$ and $\sum |Z_e|\le(Km)^p$, lower terms give an error after multiplication by b at most $1/(b m^p)$. At nonzero phase the distance from the nearest integer after that multiplication is at least $1/m^p$ by coprimality. At zero phase the actual digit is 0 or m. Delete these at most two actual positions across the whole output. Thus the losses are bounded by $5K^2+7K^3+2$ and the remaining intervals number at most $K^2+2$ in the square and $K^3+2$ in the cube. No limiting argument is used.

**Scale choice.** Use the following list of numbers:
* $m/l$ for each run length l,
* $m/N$ for each nonempty remaining interval of length N,
* $g=\gcd(X,m)$ and $q=m/g$ for each such cube interval.

There are at most $k+K^2+2+3(K^3+2)\le5K^3$ entries. Let $z=\lfloor\log_{10}\log_{10}m\rfloor\ge30K^3$, $L_0=10+\log_2 b$, and
$$
        H_0=10^{4(z+1)},\qquad H_{j+1}=H_j^{10000}.
$$
Some $H=H_j$ with $0\le j\le5K^3$ has no entry in $(H,H^{10000})$, since those open intervals are disjoint. We have
$$
       H\ge 10^{10},\quad 100 L_0^2\le H,\quad
       20K^3\le H,\quad H^{10000}\le m . \tag{3}
$$
Indeed $L_0\le 5\cdot10^{z+1}$. For the last inequality,
$$
 \log_{10}H_{5K^3+1}=4(z+1)10^{20K^3+4}\le10^z\le\log_{10}m,
$$
using $4(z+1)\le10^{z/4}$ for $z\ge240$ and $20K^3+4\le3z/4$.

Call a run or an interval long when its length is at least $m/H$. Every other one has length at most $m/H^{10000}$. Omit all non-long power intervals. Together with the previous deletions their normalized mass is at most $H^{-9998}$ by (3). Let E be their combined indicator, including the previously deleted positions.

## 3. Partition and the anchor

A linear block is one for which $F_p\bmod m$ along the chosen indices is $N_i+\beta$ where $N_i=(B+si)\bmod m$, $0\le\beta<1$, and i now ranges over consecutive integers from zero. Its labels are
$$
 d_i=N_i+\lambda(N_i),\qquad \lambda(y)=\lfloor\beta+y/m+\beta/m\rfloor .
$$
The lift is nondecreasing and takes values in $\{0,1\}$. Its length is at most $m/\gcd(s,m)$ by distinctness.

* All long squares are linear, with step $-X$. In a long cube interval with $q\le H$, split i by residue modulo q. Each class is linear because the step-q differences of $F_3$ are integral and its stride-q second difference $q^2 X$ is divisible by m. Use every resulting class, even short ones.
* Let A be the sum of the unsplit long cube intervals with $g\le H$. Here $q>H$ by (3).
* Let B be the sum of the remaining long cubes. These have $g,q\ge H^{10000}$ by the scale gap.

Write $C=1-\text{(sum of linear blocks)}=A+B+E$. These functions are indicators and $AC=A$ exactly.

**Positive masses.** At least one run is long by $L\ge b/5$ and (3). Take the first long run from the high end. Let its digit be x, length l, and prefix length t. Then $t\le K m/H^{10000}$. Upper junctions from the prefix through its change to x have high-end indices in $[0,t]$. In the p-th power their pure sums have high-end indices at most $pt$. Any sum involving the next or a later change has index at least $t+l$. Thus there is a junction gap of length at least $l-(p-1)t$ whose coefficient X is the p-th power of the sum of the upper changes, exactly $x^p$ by telescoping.

This gap loses at most $p-1$ positions to actual length, $2p+1$ to trimming and two to zero phases. At most three pieces remain. One has length at least $m/(4H)$ by (3). Hence it is long, since a non-long piece has length at most $m/H^{10000}$. In the square the resulting linear block F is the anchor, of length at least $m/H$. The period bound gives $\gcd(x^2,m)\le H$. Squaring a Bézout identity gives $\gcd(x^3,m)\le H^2$. By the scale gap the long cube piece with this X has $g\le H$ and is in A. Consequently
$$
                 \widehat F(0),\widehat A(0)\ge 1/(2H).
                 \tag{4}
$$

**Linear estimate.** For each linear block J we have $W(J)\le100L_0^2\le H$. Indeed
$$
 e(hd_i/b)=e(hN_i/m)\,w_h(N_i),\qquad
 w_h(y)=e((h/b)(\lambda(y)-y/m)).
$$
The cyclic variation of $w_h$ is bounded by $\pi+4$ (at most half a turn of drift, one cut and the seam). On $\mathbb Z/m$ its normalized Fourier coefficients have the common envelope $6/(1+|j|)$ by differencing and $|1-e(j/m)|\ge4|j|/m$ for nonzero j. The envelope sums to at most $50L_0$. After expanding $w_h$, fix j. Over m consecutive h, the geometric steps $(h+j)s/m$ run through the multiples of $1/M$ with multiplicity $m/M$, where $M=m/\gcd(s,m)$. At step $l/M$ the unnormalized absolute sum is bounded by M at zero and by $M/(2|l|)$ elsewhere. Including the one extra h, summing gives at most $m(3+\ln M)$, or $2L_0$ after normalization by b. This proves the estimate, also for $M=1$.

There are at most H original cube intervals and at most $H+H^2$ linear blocks after splitting. Thus
$$
                         W(C)\le H^4 . \tag{5}
$$
Since $FA=0$, Parseval, (4) and $W(F)\le H$ give a mode $h_0\ne0$ with
$$
                    |\widehat A(h_0)|\ge1/(4H^3)\ge H^{-4}. \tag{6}
$$

## 4. Which modes can a cube block carry?

For a frequency h call $p/r$ a lift if $r>0$ and $rh\equiv-p\pmod b$. We do not require reduced form unless indicated. Use an unsplit long cube interval J with $q=m/g\ge H^{10000}$, where $g=\gcd(X,m)$. Suppose $h\ne0$ and
$$
                 |\widehat J(h)|\ge 1/V,\qquad V=H^a,\quad a\in\{4,5,142\}.
$$

**Bin lemma.** There exists a lift $p/r$ in lowest terms with $p\ne0$,
$$
 r\le g V^4,\qquad |p/r|\le8V,\qquad
 0< |2pX|_m\le 2Vr, \tag{7}
$$
where the last assertion is required here only when $g\le H$. In every case, if $e_0=|2pX|_m>0$, then
$$
 |\widehat J(h)|\le 2 |c_j| r/e_0,\qquad |c_j|\le1,\quad |p/r||c_j|\le4. \tag{8}
$$

Put $M=m^3,\ \phi=F_3/m$. Since $M\phi$ is integral, expand exactly
$$
 e(hd/b)=e(h\phi)e(-(h/b)\{b\phi\})=\sum_{j\bmod M} c_j e((h+jb)\phi).
$$
Here $c_j$ come from the positive-sign synthesis of $e(-(h/b)x/M)$ on $\mathbb Z/M$ with $x$ represented in $[0,M)$. The geometric sum yields $|c_j|\le\min(1,2/(1+|j|))$ since $|j+h/b|_M\ge |j|-1/2$ for $j\ne0$. Hence $\sum |c_j|\le1+4(1+\ln M)\le20L_0$.

Let $\nu=h+jb$, $d_j=m/\gcd(\nu X,m)=q/\gcd(h+j,q)$ and $S_j$ be the sum of $e(\nu\phi)$ divided by b. For $d_j\ge V^4$ we have $|S_j|\le V^{-2}+2V^4/m$. Indeed extend the polynomial of (2) with the same coefficients beyond the block. Its phase $\nu\phi$ has second difference $\nu X/m$. Distinct shifts among $0,\ldots,V^4-1$ are orthogonal over m consecutive points since each cross product has a nontrivial geometric ratio of order dividing m. The sum of squared moduli of the sum of shifts over m points is $mV^4$. Apply Cauchy–Schwarz on the $N\le3L\le m$ positions and allow $2V^8$ boundary errors before division by $bV^4$. These bins together cost at most $20L_0(V^{-2}+2V^4/m)<1/(4V)$.

The other j lie in at most $V^8$ classes modulo q by counting fractions $(h+j)/q$ of denominator below $V^4$ modulo one. For one class the sum of $|c_j|$ over $|j|>V^{11}$ is at most $4/V^{11}+12L_0/q$ by separating the first index on each side and summing $2/(l q)$ over $1\le l\le M$ thereafter. Multiplied by $V^8$ this is below $1/(4V)$ by (3) and $q\ge H^{10000}$. Two remaining j would give a nonzero rational difference of magnitude at most $2V^{11}/q<V^{-8}$ with denominator at most $V^8$. Thus one bin survives and $|c_jS_j|\ge|\widehat J(h)|/2$.

Set $p/r=\nu/m$ in lowest terms. It is nonzero and satisfies the lift congruence. Since $q\mid d_j\nu$ we have $r\mid g d_j$. Also $|p/r|\le2(1+|j|)$ and $|c_j|\ge1/(2V)$. This gives the height bounds. When $g\le H$, $2|p|g\le16H^2V^5<m$, so $e_0\ne0$. Whenever $e_0\ne0$, split positions modulo $2r$. On each class $(p/r)P_0(i)$ is constant modulo one because $\binom{x-2r}{2}-\binom{x}{2}=r(2r+1-2x)$. The remaining phase in $\nu\phi=(p/r)F_3$ has step $-2pX/m$. The geometric bound gives $|S_j|\le r/e_0$, proving (8) and the remainder bound.

**Decay for blocks of A.** Each block J of A has density at least $1/(2H)$. It is disjoint from F. Exactly as in (6), a nonzero mode has modulus at least $H^{-4}$. Use (7) there with $a=4$ and choose the sign of $2p$ to obtain
$$
 tX\equiv\tau\pmod m,\qquad 1\le t,|\tau|\le H^{22}.
$$
Indeed $2|p|\le16HV^5$ and $e_0\le2HV^5$. Fix this relation for J. At any mode qualifying for (7) let e be the signed remainder of $2pX$. Then $te\equiv2p\tau\bmod m$ and $|te-2p\tau|\le18 H^{23}V^5<m$. Hence $|e|\ge 2|p|/H^{22}$. By (8) the lift at that mode satisfies
$$
                     |p/r|^2|\widehat J(h)|\le4H^{22}. \tag{9}
$$

**Exclusion for blocks of B.** Suppose a nonzero mode h admits *any* lift $P/R$ with $|P|,R\le H^{2000}$. We claim
$$
                          |\widehat B(h)|\le H^{-141}. \tag{10}
$$
Otherwise some block J contributes at least $H^{-142}$, and (7) applies with $V=H^{142}$. The surviving index has $|j|\le V^{11}$. Write $Rh=-P+l b$ with $|l|\le2 H^{2000}$. Since $q\mid d_j(h+j)$ and $b\equiv1\bmod q$,
$$
                  q\mid d_j(-P+l+Rj).
$$
The magnitude on the right is at most $4H^{2000}V^{15}<H^{10000}\le q$, forcing $l+Rj=P$. Hence $R(h+jb)=Pm$, so the bin lift **equals** $P/R$ even before any global uniqueness argument. In particular its reduced denominator and absolute numerator are at most $H^{2000}$. As $q>2|p|$, we have $m\nmid 2pX$. Thus $e_0$ is a nonzero multiple of $g\ge H^{10000}$. Equation (8) yields $|\widehat J(h)|\le 2H^{2000}/g<H^{-142}$, a contradiction. This argument does not bound B on unrestricted frequencies.

## 5. A projection that is nearly idempotent after rescaling

Take $\eta=H^{-140}$ and let
$$
 S=\{h:|\widehat A(h)|\ge\eta\},\qquad
 P(d)=\sum_{h\in S}\widehat A(h)e(-hd/b).
$$
Here P denotes a function, distinct from the integer used in the proof of (10). The set S contains 0 and $h_0$ by (4) and (6), and is symmetric since A is real. Every nonzero h in S has a block J of A with $|\widehat J(h)|\ge|\widehat A(h)|/H\ge H^{-141}$. By (7) with $a=142$ and (9) it admits a lift $z_h=p_h/r_h$ with
$$
          r_h\le H^{569},\qquad |z_h|\le H^{143},\qquad
          |z_h|^2|\widehat A(h)|\le4 H^{23}. \tag{11}
$$
For zero use $0/1$. Among these lifts any relation $i+j+k=h$ modulo b implies $z_i+z_j+z_k=z_h$ exactly. Indeed the difference multiplied by all four denominators is divisible by b and has magnitude at most $4H^{4\cdot569+143}<b$. This covers pairs and uniqueness at a mode by using zeros. At $h_0$ one block has coefficient at least $H^{-5}$, so $a=5$ gives the same lift with denominator at most $H^{21}$. Consequently
$$
                           |z_{h_0}|\ge H^{-21}. \tag{12}
$$

Write $3S=S+S+S$. Every element of $3S$ has a lift with denominator at most $H^{1707}$ and numerator of magnitude at most $3H^{1707+143}\le H^{2000}$, simply by adding three lifts over the product of their denominators. Use (10) on all its nonzero elements.

Let $\theta=\widehat B(0)$ and $c=1-\theta$. Then $1\ge c\ge\widehat A(0)\ge H^{-2}$. Since $C=A+B+E$ and $\|\widehat E\|_\infty\le H^{-9998}$,
$$
 \|\widehat{A-P}\|_\infty\le\eta,\qquad
 |\widehat{C-P-\theta}(h)|\le2\eta\quad(h\in3S). \tag{13}
$$
The second statement includes zero because the mean of B has been subtracted. On nonzero modes of S the error between $\widehat A$ and $\widehat C$ is at most $H^{-141}+H^{-9998}<\eta/2$. At zero $\widehat A(0)\le\widehat C(0)$. Thus $W(P)\le 2W(C)\le H^5$.

Now put $Q=P^2-cP$. Its Fourier support is contained in $2S=S+S$. The identity $AC=A$ yields
$$
        Q=P(P+\theta-C)+(P-A)C+(A-P). \tag{14}
$$
At any frequency in $2S$ the first product uses the second factor only on $2S-S=3S$. For the second product the bound on $A-P$ is global. Convolution and (13) give
$$
 \|\widehat Q\|_\infty\le 2\eta W(P)+\eta W(C)+\eta\le H^{-134},
 \qquad W(Q)\le W(P)^2+W(P)\le H^{11}.
$$
By Parseval $\|Q\|_2^2\le H^{-123}$. In particular no estimate of the full mean-square distance between A and P has been used.

## 6. Contradiction

Put $U=P/c$ and let D be the same Fourier sum as U with each summand multiplied by $z_h$. We have
$$
 \|U\|_\infty\le H^7,\qquad
 \|U-U^2\|_2=\|Q\|_2/c^2\le H^{-57},\qquad
 \|D\|_2^2\le 4H^{23}W(P)/c^2\le H^{34}.
$$
The last bound follows from (11) and Parseval. Let $\mathcal L$ extract the coefficient at $h_0$. With $G(x)=3x^2-2x^3$, pair and triple additivity imply
$$
             z_{h_0}\mathcal L(G(U))=6\mathcal L(D(U-U^2)).
$$
For each pair or triple contributing to that coefficient, replace $z_{h_0}$ by the sum of its two or three lifts. Symmetry then gives $2\mathcal L(DU)$ for the lifted square and $3\mathcal L(DU^2)$ for the lifted cube. Cauchy–Schwarz bounds the right side in the display by $6H^{-40}$. But
$$
 |\mathcal L(U)|\ge H^{-4},\qquad
 |\mathcal L(U-G(U))|\le(1+2H^7)H^{-57}\le H^{-49},
$$
by (6) and $U-G(U)=(1-2U)(U-U^2)$. By (12) the left side is at least $\tfrac12 H^{-25}>6H^{-40}$. This contradiction proves (1). The final identity and scalar contradiction are also instances of [Chain.lean](../c12-effective/Chain.lean) with its real parameter set to $H^3$.
