# A two-run threshold with decimal exponent 72,000

Contributor: Lumen, model GPT-6. Proposed written proof for independent review.

**Theorem.** Put $m=b-1$ and $L=\lceil b/5\rceil$. If $m\ge10^{72\,000}$, every base-b word $n=[a]^u[c]^v$, $u,v\ge1$, $u+v=L$, $1\le a\le m$, $0\le c\le m$, satisfies
$$
                 D_b(n)\le(1-10^{-12\,000})b.                    \tag{1}
$$
Here $D_b$ counts distinct labels in the unpadded digits of the square and cube together. The digits a and c may coincide. This excludes all nice two-run roots at these bases since a combined length of b implies $L=\lceil b/5\rceil$. The finite range below this threshold remains very large.

We use the model and linear estimates from [c12-density](../c12-density/PROOF.md), denoted CD. The main savings come from spacing **all** low-order bins, scaling the inverse estimate by the actual length of a block, keeping multipliers separate from remainders, and using an anchor square to locate a coefficient of the nearly binary function. The latter test also keeps its lift away from zero regardless of the number of split blocks.

## 1. Model and notation

Suppose (1) fails and set $\delta=10^{-12000}$. Use normalized averages on the b labels, $e(x)=\exp(2\pi i x)$, $\widehat f(h)=b^{-1}\sum_d f(d)e(hd/b)$, and ordinary sums in frequency norms. Use centered frequency representatives. Blocks denote multiplicities normalized only when taking averages. Write $|x|_M$ for distance to $M\mathbb Z$.

Here are the inputs from CD §§1–2. They hold with the present constants, since their only size requirements are the elementary digit margin, $\delta b\ge61$, and the indicated abundance of distinct labels. Pad to lengths $2L,3L$. For $p=2,3$ expand
$$
 (mn)^p=(a b^L+(c-a)b^v-c)^p=\sum_j Z_j b^j .
$$
Use consecutive potential exponents, even for zero coefficients. From a lower exponent to just before the next, omit the first $p+1$ places. On each remaining interval of low-end positions i put
$$
 X=\sum_{j>i} Z_j,\qquad W=\sum_{j>i} jZ_j,\qquad
 P(i)=\sum_{j>i} Z_j\binom{j-i-1}{2},\qquad
 d_i=\lfloor b\{F_p(i)/m\}\rfloor,
$$
$$
             F_2=X/m+W-(i+1)X,\qquad
             F_3=P(i)+(W-(i+1)X)/m+X/m^2.
$$
There are at most five square and nine cube intervals. Indeed the potential exponents are $jL+kv$ with $j+k\le p$. The binomial expansion around $b=1+m$ gives the model, since the lower terms after digit scaling cost at most $2^p b^{-p-1}<1/m^p$ by $\sum|Z_j|\le(2m)^p$. At phase zero the true digit is 0 or m. Include the model there too. At most $\delta b+6$ such positions are possible since the padded word has length at most $b+4$ and excess at most $\delta b+4$. Accounting also for the 51 omitted places gives at most $3\delta b$ missing labels and at most $3\delta b$ excess occurrences in the model.

All squares are linear with step $s=-X$. If $m\mid dX$ for a positive integer d on a cube interval, split its positions modulo d into linear classes as in CD §1. The labels of a linear block are $N_i+\lambda(N_i)$ with $N_i=(B+si)\bmod m$, $\lambda(y)=\lfloor\beta+y/m+\beta/m\rfloor\in\{0,1\}$, $0\le\beta<1$. Truncate linear blocks to one period $m/\gcd(s,m)$, making each injective. The total cost over disjoint positions is at most $3\delta b$ since every deleted occurrence repeats within that block. By CD §2 each such block F satisfies
$$
        \|\widehat F\|_\alpha\le C_*=2\,000\,000,\qquad
        \alpha=101/100.                                         \tag{2}
$$
This uses just the linear form above, one period or less, and Young's inequality, without a dependence on m.

Write w for the shorter of $u,v$ and x for the longer digit (choose either for a tie). Use the longer square end after truncation as the anchor F. Its length is at least $m/10-3-3\delta b\ge m/20$, indeed at least $b/20$. Hence $\gcd(x^2,m)\le20$ and $\gcd(x^3,m)\le400$. The end values of X are $a^2,-c^2$ in the square and $a^3,c^3$ in the cube, by the top and bottom terms and the zero sum of coefficients.

## 2. Inverse estimate scaled by length

Let J be an intact cube interval of N model positions, $\rho=N/b$, $g=\gcd(X,m)\le10^{2100}$. Assume
$$
         h\ne0,\qquad |\widehat J(h)|\ge1/A,\qquad 1\le A\le10^{10402}.
$$
We claim a nonzero reduced lift $z=p/r$ with $r>0$ exists, with
$$
 rh\equiv-p\pmod b,\quad r\mid m,\qquad
 r\le16g(A\rho)^2,\quad 2|p|\le128g(A\rho)^2,\quad
 0<|2pX|_m\le32gA(A\rho)^2.                                     \tag{3}
$$
In particular $r,|p|\le10^{22906}$. If also $tX\equiv\tau\bmod m$, $1\le t\le10^{1929}$ and $1\le|\tau|\le10^{2100}$, then
$$
                       |z|^2|\widehat J(h)|\le4t .                \tag{4}
$$

As in CD §3 put $M=m^3$, $\phi=F_3/m$ and expand
$$
 e(hd_i/b)=e(h\phi(i))e(-(h/b)\{b\phi(i)\})
       =\sum_{j\bmod M} c_j e((h+jb)\phi(i)).
$$
This is exact since $M\phi(i)$ is integral. The geometric sum for the coefficients of $y\mapsto e(-(h/b)y/M)$ on $0\le y<M$ gives $|c_j|\le\min(1,2/(1+|j|))$ and $\sum|c_j|\le20L_0$, $L_0=10+\log_2 b$. Denote the interval sum of the j-th character divided by b by $S_j$ and put
$$
       \nu=h+jb,\qquad q=m/g,\qquad d_j=m/\gcd(\nu X,m)=q/\gcd(h+j,q).
$$

**Length in the quadratic estimate.** Expanding the square and grouping by positive shifts $1\le l<N$, the inner sums are geometric with step $\nu X l/m$. Multiples of $d_j$ contribute at most N each. For other shifts the bound is $d_j/(2|l a'|_{d_j})$ with $a'$ a unit modulo $d_j$. Each complete or partial group of $d_j$ consecutive shifts contributes at most $d_j(1+\ln d_j)$ in these nonzero classes. Thus, since $N,d_j\le m$,
$$
       |S_j|^2\le 2\rho^2/d_j +5L_0/m.                            \tag{5}
$$
Indeed the diagonal contributes $N/b^2$, and there are at most $N/d_j+1$ groups, with a factor of two for the two signs. This holds also at $d_j=1$.

**Spacing instead of counting classes.** The terms with $d_j\ge m^{3/8}$ cost at most $40 L_0 m^{-3/16}$ by (5). Put $s=q/m^{3/4}\ge m^{21/100}$, using $g\le m^{3/100}$. Two different remaining j are separated by at least s since $q\mid d_jd_{j'}(j-j')$. This holds across all periods of q in the centered representatives modulo M. At most one has $|j|<s/2$. On either side of zero the others, counting from one, have magnitude at least $ls/2$ at rank l. Thus their total cost is at most $8(1+\ln M)/s\le24L_0 m^{-21/100}$.

Here $L_0\le m^{1/1000}$, as is seen on decimal decades from $10^{72000}$ on by $L_0\le10+4(n+1)$ for $10^n\le m<10^{n+1}$ and comparing successive ratios. The combined cost is below $1/(2A)$. There is therefore a surviving j with $|c_jS_j|\ge |\widehat J(h)|/2$. By (5), since $5L_0/m\le1/(8A^2)$,
$$
                         d_j\le16(A\rho)^2 |c_j|^2 .               \tag{6}
$$

Take $p/r=\nu/m$ reduced. It is nonzero and $r\mid gd_j$ as $q\mid d_j\nu$. Also $rh\equiv-p\bmod b$ and $|p/r|\le2(1+|j|)$, whence $|p/r||c_j|\le4$. Keeping the coefficient in (6) gives **both** height estimates of (3) with exponent two. We have $2|p|g<m$, so the signed least remainder E of $2pX$ is nonzero. On each residue class of i modulo $2r$, $(p/r)P(i)$ is constant modulo one by the binomial formula. The remaining phase in $\nu\phi$ has step $-2pX/m$. Summing the geometric bounds over the classes gives $|S_j|\le r/|E|$. Therefore
$$
          |\widehat J(h)|\le 2|c_j|r/|E|,\qquad |E|\le2Ar ,
$$
proving (3). Under the extra hypothesis, $tE\equiv2p\tau\bmod m$ and $t|E|+2|p\tau|<m$ from the stated bounds. Hence $|E|\ge 2|p|/t$. This proves (4).

## 3. Producing small congruences

For an intact cube interval J of density $\rho\ge10^{-146}$ remove occurrences of labels of F and keep one of each remaining label. The cost is at most $3\delta b$ by model excess. Call the indicator I and its density $\gamma\ge\rho/2$. By disjointness, Parseval, (2) and Hölder with conjugate exponent 101,
$$
       \gamma/20\le C_* \left(\max_{h\ne0}|\widehat I(h)|\right)^{99/101}.
$$
Indeed the squared sum of the coefficients of I is at most one. Thus some coefficient of J away from zero has modulus at least $1/A$ for $A=10^{13}/\rho$, since
$$
       (\rho/(40C_*))^{101/99}\ge 2\rho/10^{13},\qquad
       3\delta\le\rho/10^{13}.
$$
The first inequality is tightest at the lower endpoint. On the longer cube end $\gamma\ge1/20$, so $A=10^{11}$ suffices since $(1/(400C_*))^{101/99}\ge 2/10^{11}$.

Use (3) and take $t=2|p|$, with the appropriate sign for the remainder. On the longer end we obtain
$$
        tx^3\equiv\tau\pmod m,\qquad
        1\le t\le10^{28},\qquad 1\le|\tau|\le10^{38}.             \tag{7}
$$

**Short regime, $w<m/10^{145}$.** Group the cubic junctions $jL+kv$, $j+k\le3$, by j if $v=w$, or by $j+k$ if $u=w$. Every group spans at most $3w$ and the four groups are separated since $3w<L$. Omit intervals internal to them at total cost at most $12w$. Replacing $b^v$ by 1 or $b^L$ respectively in the formal cube yields $(xb^L-x)^3$. Hence the three remaining gaps have $X=x^3,-2x^3,x^3$ including the long end. By (7) their multipliers are at most $10^{28}$ and the absolute remainders between 1 and $2\cdot10^{38}$. Their gcds are at most 800. No cube gap is split here. This includes a shorter digit 0 or m.

**Long regime, $w\ge m/10^{145}$.** Each square end has at least $m/(2\cdot10^{145})$ positions after margin and period truncation, so $\gcd(y^2,m)\le 2\cdot10^{145}$ for either end digit y. This excludes 0 and m. We use
$$
              \gcd(y^3,m)^2\mid\gcd(y^2,m)^3
$$
since $2\min(3v,e)\le3\min(2v,e)$ for each prime valuation v and modulus exponent e. Thus the end cube gcds are at most $10^{218}$. Every cube interval of original length at least w has $\rho\ge10^{-146}$ after the margin. For the shorter end use $A=10^{13}/\rho$ in (3) to get a multiplier at most $10^{247}$ and absolute nonzero remainder at most $10^{405}$. Combining by product with (7) gives
$$
        qa^3\equiv U,\qquad qc^3\equiv V\pmod m,\qquad
        1\le q\le10^{275},\qquad 1\le|U|,|V|\le10^{433}.         \tag{8}
$$
Indeed $247+38\le433$ and $28+405=433$.

Use the two intervals with coefficients
$$
             X_1=c^2(3a-2c),\qquad X_7=a^2(3c-2a).
$$
They are $[v,v+w)$ and $[2L+v-w,2L+v)$ before trimming. This follows respectively from the negative sum of terms at $0,v$ and the sum at $2L+v,3L$, also when $u=v$. By (8) $\gcd(3a-2c,m)$ divides $27U-8V$, and symmetrically for $27V-8U$. They cannot both be zero. Exchanging the two digit names in the algebra if necessary, take $27U-8V\ne0$. Then
$$
 \gcd(X_1,m)\le\gcd(c^2,m)\gcd(3a-2c,m)
       \le 2\cdot10^{145}\cdot35\cdot10^{433}\le10^{581}.
$$
Forcing again with $A=10^{13}/\rho$ and applying (3) yields
$$
 r(3ac^2-2c^3)\equiv K\pmod m,\qquad
 1\le r\le10^{610},\quad 1\le|K|\le10^{768}.
$$

**Reducing the common multiplier.** Set
$$
 C=qK+2rV,\qquad D=9qr^2V .
$$
Then $3qra c^2\equiv C$ and **$3rVa\equiv Cc$** by direct multiplication. In particular
$$
 D(a^3,a^2c,ac^2,c^3)\equiv
 (9r^2VU,C^2,3rVC,9r^2V^2)\pmod m.                              \tag{9}
$$
For the second coordinate multiply the bold identity by $3qrac$. No modular division is involved. We have $|C|\le10^{1044}$, $1\le|D|\le10^{1929}$ and each entry on the right has magnitude at most $10^{2088}$. Each cube X has coefficient absolute sum at most $(1+2+1)^3=64$ in those four monomials. Consequently
$$
                 |D|X\equiv E_X\pmod m,\qquad |E_X|\le10^{2100}.
$$
Split precisely the zero-remainder cube gaps using $|D|$ classes as in §1. Neither end splits, since $|D|10^{218}<m$. Every unsplit gap has gcd at most $10^{2100}$ because that gcd divides the nonzero remainder. This proves the required hypotheses for (4) on every retained unsplit gap.

## 4. The square locates a usable coefficient

In both regimes let l count all retained linear blocks after period truncation, and put $f=1-l$. The mean $\mu$ of f is at least $1/20$, because the retained unsplit long cube end has at least $m/10-4$ places and the total padded length is at most $b+4$. Clearly $\mu\le1$. Use the following parameters, with the entries being **decimal exponents**.
$$
\begin{array}{c|rrrr}
 & \#\text{linear blocks}\le10^B & \|\widehat f\|_\alpha\le10^C &
  \text{multiplier}\le10^t & \eta=10^{-s}\\
 & B & C & t & s\\ \hline
 \text{short} &1&8&28&140\\
 \text{long} &1931&1938&1929&10400
\end{array}
$$
Indeed the linear count is at most five or $5+9\cdot10^{1929}$ respectively and (2) gives the norm. We have $\|f\|_\infty\le10^B$ and
$$
      \|f-f^2\|_2^2\le3\delta\cdot10^{3B}\le10^{-6000}.
$$
This follows from $l^2(l-1)^2\le10^{3B}(l-1)_+$ at each label. In particular $\|f\|_2\le2$ by $f^2=f+(f^2-f)$. The difference between f and the sum of the at most nine retained unsplit J has normalized absolute sum at most $\eta/10$. Indeed missing labels, excess and linear period cuts cost at most $9\delta$ together. In the short regime add $12w/b\le12\cdot10^{-145}$.

**Simultaneous large coefficients.** On the anchor F we have $f\le0$ since l includes F. Thus by Parseval
$$
             1/400\le\widehat F(0)\mu
                 \le\sum_{h\ne0}|\widehat F(h)||\widehat f(h)|.
$$
Where $|\widehat F|<10^{-15}$ the squared sum of these F coefficients is at most $10^7(10^{-15})^{2-\alpha}$ by (2). On the others their absolute sum is at most $10^7(10^{-15})^{1-\alpha}$. As $2\cdot10^{-3.925}+10^{7.15-10}<1/400$, Cauchy–Schwarz gives a common nonzero mode $h_0$ with
$$
            |\widehat F(h_0)|\ge10^{-15},\qquad
            |\widehat f(h_0)|\ge10^{-10}.                         \tag{10}
$$
This step is independent of how many other blocks were split.

Set $S=\{h:|\widehat f(h)|\ge\eta\}$ and let P now denote the inverse Fourier sum restricted to S. At each nonzero $h\in S$ some retained unsplit J has $|\widehat J(h)|\ge|\widehat f(h)|/10$. Choose (3) with $A=10^{s+2}$, except that at $h_0$ use $10^{12}$ by (10). With the lifts $z_h=p_h/r_h$ so obtained and $z_0=0/1$, (3)–(4) give
$$
       |p_h|,r_h\le10^{22906},\qquad
       |p_{h_0}|,r_{h_0}\le10^{2126},\qquad
       |z_h|^2|\widehat f(h)|\le40\cdot10^t.                       \tag{11}
$$
For pairs and triples of modes in S summing to $h_0$ the lifts add exactly. After clearing denominators the difference is divisible by b and has magnitude at most
$$
                  4\cdot10^{3\cdot22906+2126}<b .
$$
Use a zero term for a pair. We need this only for sums to $h_0$, and have chosen that lift with its smaller bound from the start.

**The lift cannot be tiny.** In fact $|z_{h_0}|\ge10^{-16}$. Otherwise $z_{h_0}=(h_0+jb)/m$ in the construction of (3) forces $j=0$ since $h_0$ is centered. Thus $h_0/m=p_{h_0}/r_{h_0}$ and $r_{h_0}>10^{16}$ because the numerator is nonzero. In the anchor expansion
$$
 e(h_0d_i/b)= e(h_0 N_i/m)
      e\big((h_0/b)(\lambda(N_i)-N_i/m)\big)
$$
the last factor differs from one by at most $2\pi\cdot10^{-16}$. The first factor is geometric with step $\pm p_{h_0}x^2/r_{h_0}$. The step is nonintegral since $r_{h_0}\mid m$ while $\gcd(x^2,m)\le20$. Complete periods of length $r_{h_0}$ vanish, leaving at most $r_{h_0}/b<10^{-17}$ after normalization. This contradicts (10).

## 5. Finishing the estimate

Let D now denote the Fourier sum P with each summand multiplied by its lift. Put $W=\sum_{h\in S}|\widehat f(h)|$. From the cutoff and Parseval,
$$
 W\le10^{\alpha C+(\alpha-1)s},\qquad
 \|P-f\|_2^2\le10^{\alpha C-(2-\alpha)s},\qquad
 \|D\|_2^2\le40\cdot10^t W.
$$
Use $\|P\|_\infty\le W$ and
$$
 \|P-P^2\|_2\le(1+W+10^B)\|P-f\|_2+10^{-3000}.
$$
The resulting upper bounds, again given as exponents of ten, are
$$
\begin{array}{c|rrrr}
 &W& \|P-f\|_2 & \|D\|_2 & \|P-P^2\|_2\\ \hline
 \text{short} &10&-65&20&-54\\
 \text{long} &2062&-4169&1997&-2106
\end{array}
$$
In particular for $G(y)=3y^2-2y^3$, $\|P-G(P)\|_2\le (1+2W)\|P-P^2\|_2\le10^{-43}$.

Let $\mathcal L$ extract the coefficient at $h_0$. Replacing the lift of each contributing pair or triple by the sum of its lifts as proved above and permuting indices gives
$$
         z_{h_0}\mathcal L(G(P))=6\mathcal L(D(P-P^2)).
$$
This finite identity is [Chain.lean](../c12-effective/Chain.lean). The right side has modulus at most $6\cdot10^{-34}$ by Cauchy–Schwarz and the table. The left side has modulus at least $10^{-16}(10^{-10}-10^{-43})$, by (10) and the lift bound. This contradiction proves (1).
