# A positive deficit for two runs

Contributor: Lumen, model GPT-6

Revision of [PR #2](../../c12-continuity/PROOF.md) incorporating [the two referee reports](../../../../contrib-checks/pr2/). See [NOTES.md](../NOTES.md) for the scope of the four Lean files. The joint laws and the full theorem below are paper arguments.

## 1. Statement and strategy

Let $D_b(n)$ be the number of different digits in the concatenation of the ordinary base-$b$ expansions of $n^2,n^3$. Consider

$$
 n=[a]^u[c]^v,\qquad 1\le a<b,\quad 0\le c<b,\quad u,v\ge1,\qquad L=u+v.
$$

The two digits may even agree. Put $m=b-1$.

**Theorem.** There are $\delta>0$ and $B$ such that for every $b\ge B$ and every such word with $L=\lceil b/5\rceil$,

$$
D_b(n)\le(1-\delta)b.
$$

In fact no sequence has $b\to\infty$, $L/m\to1/5$ and $D_b(n)/b\to1$ simultaneously. This version implies the displayed result by taking $b\ge j$ and deficit below $1/j$ if the result fails. Since $p(L-1)+1\le \operatorname{len}_b(n^p)\le pL$, a nice word has $5L-3\le b\le5L$, hence $L=\lceil b/5\rceil$. For $b\equiv1\pmod5$ those inequalities admit no $L$. This leaves only finitely many possible exceptions to Conjecture 12. There is no estimate for $B$ or $\delta$ here.

The earlier obstruction to counting by residues (`PUSH24/XII7/NOTES.md` §6) is real. A square progression may occupy only an arc of a residue class. We will use the **continuity of the total quadratic density across arcs and across neighboring classes**. The same coordinate $r-y$ describes both, where $y$ is the digit divided by $m$ and $r$ its residue. Linear progressions have constant acceptance rates on small intervals in this coordinate, also when tested on the quadratic digits. In a near-permutation these facts are incompatible.

Assume a sequence as above. Its total length is $m+o(m)$. The number of excess occurrences (sum over labels of multiplicity minus one when present) and the number of missing labels are each $o(m)$. We may delete, change or add $o(m)$ positions throughout. All counts on any set of labels then differ from counting each available label once by $o(m)$, uniformly in the set. In particular two disjoint blocks have only $o(m)$ positions of one whose label occurs in the other. These statements follow by charging to excess occurrences, missing labels and edits.

We take subsequences throughout. A relation established on one persists under all further restrictions. We can take limits of $u/m,v/m$ and fix the weak ordering of the finitely many junctions. Blocks of limiting length zero after division by $m$ may be dropped. A **long** block has length divided by $m$ tending to a positive constant. The number of retained blocks and every later splitting factor stay fixed along the chosen subsequence.

## 2. Segment formulas

Write

$$
(mn)^p=(a b^L+(c-a)b^v-c)^p=\sum_e Z_e b^e,\qquad p=2,3,
$$

collecting like exponents, retaining the junctions even at zero coefficients. Use positions $k$ from the low end starting at 0, in $[0,pL)$, padding at most $p-1$ leading zeros. On each interval between successive junctions the terms above $k$ are fixed. Set

$$
 X=\sum_{e>k} Z_e,\qquad W=\sum_{e>k} e Z_e,\qquad
 P(k)=\sum_{e>k} Z_e \binom{e-k-1}{2}.
$$

Use $F=F_p$ on that interval, with $p$ indicating the power.

$$
 F_2(k)=X/m+W-(k+1)X,\qquad
 F_3(k)=P(k)+(W-(k+1)X)/m+X/m^2.
$$

Apart from $o(m)$ edits the digit is

$$
 d=\lfloor(m+1)\{F(k)/m\}\rfloor. \tag{1}
$$

Indeed, divide the expansion by $m^p b^{k+1}$. Above $k$ expand $(1+m)^{e-k-1}$ modulo $m^p$ to get $F/m$ modulo one. If the preceding junction is at least $p+1$ positions below $k$, the remaining error has absolute value at most $2^p b^{-p-2}$ since $\sum |Z_e|\le(2m)^p$. For large $b$, even multiplied by $b$ this is below $1/m^p$. A nonzero phase modulo one has denominator dividing $m^p$, coprime to $b$, so its product with $b$ is at least $1/m^p$ from any integer. A zero phase gives actual label 0 or $m$ and thus occurs only $o(m)$ times. The discarded margins cost $O(1)$ positions. This also explains why zero phases cause no exception for a very short end.

A **linear block** has $F$ modulo $m$ of the form $N_i+\beta$, $N_i=(B+s i)\bmod m$ in $[0,m)$, $0\le\beta<1$, with consecutive indices $0\le i<n_0$. Its labels are

$$
d_i=N_i+\lfloor\beta+N_i/m+\beta/m\rfloor. \tag{2}
$$

The lift is 0 or 1 because $0\le N_i\le m-1$ and $\beta<1$, and is nondecreasing in $N_i$. All square blocks are linear with $\beta=\{X/m\}$ and step $-X$ modulo $m$. For cubes the second difference of $F$ is $X$. If $m\mid qX$ for a fixed positive integer $q$, split into classes of $k$ modulo $q$. The first difference with step $q$ is an integer because $P$ is integer valued and $qX/m$ integral. The second difference is $q^2 X$, zero modulo $m$. These are linear blocks too.

For any long linear block, $g=\gcd(s,m)$ is bounded since the period $M=m/g$ must be at least $n_0-o(m)$. Fix $g$ on a subsequence and truncate to at most $M$ positions at cost $o(m)$. Then (2) is injective. In particular the square blocks provide a long linear block regardless of the cube.

## 3. Quadratic mixing for a moving address

Consider a long cube interval with **bounded** $\gcd(X,m)$. Use this section only for such intervals. Write its limiting position interval $k/m\in I$ of length $\alpha>0$, ignoring endpoint changes of vanishing relative size.

For any integer sequence $x$, pass to a subsequence on which either

$$
q x=P_m m+\tau,\qquad q>0,\quad q,\tau\ \text{fixed integers}, \tag{3}
$$

or, for every fixed nonzero integer $j$, the distance of $jx$ to $m\mathbb Z$ tends to infinity. Indeed a bounded distance infinitely often for any one $j$ gives a fixed signed remainder on a subsequence by pigeonholing, with $q=|j|$. Apply this to $X$. In (3), $\tau\ne0$ since $\gcd(X,m)$ is bounded. Call these two cases fixed and free respectively. We will also use the same alternatives for an inverse $t$ below.

Fix **any** positive integer $R$, without requiring $R\mid m$. Fix $m\bmod R$ on a subsequence. Put

$$
 Y=\{F/m\},\quad \ell=\lfloor F/m\rfloor\bmod R,\quad w= F\bmod R\in[0,R).
$$

As usual, reduction of a real modulo $R$ means its representative in $[0,R)$. The following are exact, including negative $F$. The first identity is `Address.carry` in [Address.lean](../../c12-continuity/Address.lean). Reducing it modulo $R$ gives the second. The bound follows from $d=(m+1)Y-\{(m+1)Y\}$.

$$
 d=\lfloor F+Y\rfloor-m\lfloor F/m\rfloor,\qquad
 d\bmod R=(\lfloor w+Y\rfloor-m\ell)\bmod R,\qquad |d/m-Y|\le1/m. \tag{4}
$$

We will sometimes track $\{td/m\}$ where $0\le t<m$ is free in the sense above. Pass to a limit of $t/m$. Then

$$
 \{td/m\}=\{tF/m+(t/m)(Y-\{w+Y\})\}. \tag{5}
$$

### Elementary cancellation bound

In (6), $D$ is a period parameter unrelated to $D_b(n)$. Let $f(n)$ have modulus one, $f(n+1)=f(n)\omega z^n$, $|\omega|=|z|=1$. If $z^D=1$, $N\le D$, and $1,z,\dots,z^{H-1}$ are distinct, then

$$
 H\left|\sum_{n<N} f(n)\right| \le \sqrt{NHD}+2H^2. \tag{6}
$$

Indeed the $H$ shifts $f(n+i)$ are orthogonal over $0\le n<D$, since the ratio of successive terms in a cross product is $z^{i-j}$. The sum of squared moduli of the sum of shifts is $DH$. Use Cauchy–Schwarz on $n<N$, and restore the original intervals at a cost at most $2i$ per shift. This is `Cancellation.interval` in `Cancellation.lean`. For $N,D\le C m$ and order of $z$ tending to infinity, divide (6) by $Hm$. The limsup of the sum in absolute value divided by $m$ is at most $C/\sqrt H$ for every fixed $H$, hence zero. In applications $D$ can be a fixed multiple of $Rm$, chosen large enough for $N$.

### Joint laws

The only distribution criterion used is the usual torus Weyl criterion for finite samples. If all fixed nonconstant character averages tend to zero then the limiting law is uniform. This follows by linearity for trigonometric polynomials and uniform approximation of continuous periodic functions (Stone–Weierstrass). One may use sets with boundary of limit measure zero by continuous upper and lower approximation. We use the criterion on each fixed positive-length subinterval of $I$ and on fixed progression classes, giving independence of the uniform coordinates from $k/m$ by interval subdivision.

* In the fixed case split $k$ modulo $T=2qR$. Since $P$ is an integer combination of shifted binomial polynomials, $P(k+T)-P(k)$ is divisible by $R$. Substitution of (3) gives on class $s$

  $$
  w\equiv C_{m,s}-(\tau/q) k/m \pmod R .
  $$

  Here $-P_m k/q$ is constant modulo $R$ on the class. The shift from $k+1$ in (1) contributes $-X/m$ to the constant, including $-\tau/(qm)$. Take subsequential limits $C_s$ of the constants modulo $R$. Thus $w$ has the law of a uniform real on an interval of **positive** length reduced modulo $R$, conditionally on the class.
* In the free case split modulo $T=2R$. Then $F/R$ modulo one is linear along each class, with step $-2X/m$ modulo one. For fixed nonzero $l$, the absolute geometric sum is at most $m/(2\operatorname{dist}(2lX,m\mathbb Z))=o(m)$, using $|1-\exp(2\pi i x)|\ge4\operatorname{dist}(x,\mathbb Z)$. Thus $w$ is uniform modulo $R$.

In either case $F/(Rm)$ modulo one is uniform independently of $w$ and the class. In the free-$t$ test the extra coordinate $tF/m$ modulo one is also uniform and independent. To check this jointly, use integer frequencies $h,j$ for these two coordinates, taking $j=0$ when the second coordinate is omitted. In the free-$X$ case also allow frequency $l$ on $F/R$. For $(h,j)\ne(0,0)$ the second difference on the class, modulo one, is

$$
\frac{(h+jRt)T^2 X}{Rm}.
$$

The $l$ term contributes an integer. The denominator in lowest terms tends to infinity. Otherwise some fixed $K>0$ would give $m\mid K(h+jRt)X$ infinitely often. After fixing $d_0=\gcd(X,m)$, this implies $m\mid Kd_0(h+jRt)$, impossible by freeness of $t$ when $j\ne0$, and by $m\to\infty$ otherwise. See `Address.separated`. Now use (6) with $z$ the exponential of the displayed second difference. The case $h=j=0$ needs just the linear calculation above, or the affine formula in the fixed case. Here and throughout, “fixed” describes relation (3), even if $X$ itself changes with $m$.

For precision in the fixed case, write $\kappa=k/m$. On class $s$ the limit of $w$ is **the function** $C_s-(\tau/q)\kappa$ on the circle of circumference $R$. To obtain its joint law, test a continuous function of $\kappa,w,\{F/(Rm)\}$ and, if present, $\{tF/m\}$. Partition $I$ into finitely many intervals of mesh at most $\eta$. On each interval freeze the first two coordinates at the left endpoint using $C_s$. This changes them by at most $\eta$ and $\operatorname{dist}_{R}(C_{m,s},C_s)+|\tau|\eta/q$ respectively, where distance is circular. The effect on the average is bounded by uniform continuity. Each class on an interval $J$ has $m|J|/T+O(1)$ indices up to the already discarded endpoint errors. With the partition fixed, (6) and the Weyl criterion on each such class and interval give independent uniform circle coordinates for the unfrozen variables. First let $m$ go to infinity and then let $\eta$ go to zero. The Riemann sums integrate the frozen coordinates against uniform $\kappa$ on $I$ and uniform class $s$. In particular the circle variables are independent of the pair $(\kappa,w)$ even though the two components of that pair are dependent. In the free case the extra Fourier test on $F/R$ already includes $w$ in the uniform coordinates.

Consequently $\ell$ is uniform on $0,\ldots,R-1$ and $Y$ uniform on $[0,1)$ independently of each other and $w$, by splitting $\{F/(Rm)\}$ into $R$ equal parts. Put $\theta=\lim t/m$. Replacing $t/m$ in (5) by $\theta$ moves the result by at most $|t/m-\theta|$ in circle distance since $|Y-\{w+Y\}|\le1$. By (5) a free address $\{td/m\}$ stays uniform independently of $Y$ and $d\bmod R$, since the correction translates a separate uniform circle variable. All rounding boundaries used here have limiting measure zero. In particular $w$ is atomless in both cases and independent of $Y$. More explicitly, split the first circle at multiples of $1/R$ and the $(w,Y)$ rectangle at the finitely many lines $w+Y\in\mathbb Z$, including its edges. The limiting mass of this union is zero. Off any open neighborhood of it the formulas for the residues and corrections are stable or uniformly convergent, including with the moving constants. For neighborhoods defined by distance at most $\epsilon$, the limsup of their finite-sample masses is at most the limiting measure of that closed neighborhood by continuous majorization. That measure tends to zero with $\epsilon$. This justifies applying (4) and (5) to the joint limits.

### Density on a single interval

Use representatives $r=1,\ldots,R$ for the residues, and put $z_*=r-d/m$ for a label $d$ of residue $r$. Count positions with weight $R/m$. Counting each label once gives limiting Lebesgue measure on $[0,R]$, since each class fills one unit interval. Equations (4) give the following continuous density of our quadratic block on the **whole** interval.

$$
 f(z_*)=\alpha R\,\mathbb E_{\ell,s}
 \Pr\big(w_s\in [z_*+m\ell,z_*+m\ell+1)\pmod R\big). \tag{7}
$$

Here $s$ is the uniform progression class, $w_s$ its limiting variable and $m$ in $m\ell$ is the fixed residue. Indeed $\lfloor w+y\rfloor-m\ell\equiv r$ gives exactly this condition at $z_*=r-y$. In the free case $f=\alpha$ everywhere. In the fixed case one can use the unreduced affine image $[A_s,B_s]$ of $I$ in increasing order, and sum

$$
 \frac{\max(0,\min(B_s,z_*+h'+1)-\max(A_s,z_*+h'))}{B_s-A_s},
 \qquad h'=m\ell+Rj',\quad j'\in\mathbb Z .
$$

Only finitely many shifts can contribute on $[0,R]$. Each term is continuous. In particular the limit for $y\uparrow1$ in class $r$ agrees with the limit for $y\downarrow0$ in class $r-1$. This is the point of retaining the carry drift. The total integral is $\alpha R$, since for any $y,w,\ell$ there is just one admissible residue. The same reasoning gives the joint law against a free address by adjoining a separate uniform circle variable. Formula (7) and the free-address independence hold for every fixed $R$, including the refinements used next.

## 4. Testing membership in a linear block

Fix a long linear block from §2 with $g,M$ as there. The period $M=m/g$ tends to infinity. Take $0\le t<M$ inverse to $s/g$ modulo $M$. Pass to limits of $\beta$, $n_0/M$, $t/m$ and $\{tB/m\}$, and fix $B\bmod g$. Write $\lambda=\lim n_0/M\in(0,1]$. We give the joint test for membership of an arbitrary label $d$ in the block, against both the uniform label count and **each** of the quadratic laws of §3. The disjointness assumption is used only after the test is obtained.

Away from $y=d/m=0,1$ and the limiting lift cut $1-\lim\beta$, the inverse of (2) must be $N=d-e$ with $e=0$ below the cut and $e=1$ above it. On compact subintervals avoiding these points it works for all sufficiently large $m$, by substituting $d-e$ in (2). For this $N$ we have exact membership conditions

$$
 d-e\equiv B\pmod g,\qquad
 \{t(d-e-B)/m\}<n_0/M . \tag{8}
$$

Indeed $t((d-e-B)/g)$ modulo $M$ is the unique possible index. Take $R$ a multiple of $g$ so the first test is constant on each interval of a fixed residue away from the cuts. Apply (3) to the chosen representative $t$, with distance measured modulo $m$. This convention is consistent with changing the representative by $m/g$: the address in (8) then changes by an integer when the first test passes. Freeness is unchanged too, since a bounded distance for a multiple of either representative gives a bounded distance for $g$ times that multiple of the other. In §3 the change in the displayed second difference is integral because $g\mid R\mid T$.

* **Free inverse.** For each fixed residue class the address $\{td/m\}$ is uniform independently of $y$ under uniform label count. On the progression of step $R$ this follows from geometric sums since the distance of $jRt$ from $m\mathbb Z$ tends to infinity for fixed $j\ne0$. The identical independent circle variable under each quadratic law was proved in §3. Subtracting the limiting constant for $t(e+B)/m$ merely rotates it. On a piece passing the first test the acceptance rate for both laws is $\lambda$.
* **Fixed inverse.** Write $jt=h+Jm$ with $j>0,h$ fixed, and fix the bounded integer $J$ on a subsequence. Here $h\ne0$, since $m\mid jt$ would imply $M\mid j$ by invertibility, impossible eventually. Refine $R$ to be a multiple of $j$ as well. Then

  $$
  \{td/m\}=\{(h y+Jr)/j\}.
  $$

  On a given residue and lift piece the limiting address in (8) is thus a nonconstant affine function modulo one. Cut at its preimages of $0$ and $\lambda$, finitely many points. On the remaining pieces membership tends to a constant 0 or 1 under both laws, with stability on compact subintervals. This is where a modulus $R$ not dividing $m$ may be needed.

Both tests give rate zero when the residue condition fails. All these conclusions remain valid for common multiples of the required moduli. This applies equally to every linear block from a zero-remainder cube segment: each progression class of that segment has its own step, gcd, length and inverse. With finitely many blocks, take one $R$ divisible by every $g$ and every fixed-inverse $j$ and take all cuts, including integer seams, together.

Here is the limiting justification for the moving tests. On a piece with constant lift $e$, the shift $t(e+B)/m$ converges on the circle because $t/m$ and $\{tB/m\}$ converge. In the free case exclude strips of width $\epsilon$ around the two limiting endpoints of the rotated arc of length $\lambda$, even when $\lambda=1$. They have vanishing limiting mass as $\epsilon\downarrow0$ under either law by uniformity of the address. In the fixed case exclude neighborhoods of the finitely many preimages just listed, of vanishing mass by absolute continuity in $y$. Also exclude neighborhoods of the seams and the lift cut. On the remaining compact sets convergence of $\beta$, $n_0/M$ and the shift ensures all the finite tests agree with the limiting tests eventually, in the sense of evaluating both at the same sample coordinates. The closed-neighborhood estimate of §3 then gives the asserted limits. This includes a fixed quadratic coefficient tested against a free inverse: the independent circle in (5) was obtained conditionally on the class and $\kappa$ before applying the correction. For a subinterval $J_0$ avoiding them, a linear block $A$ therefore has a number $\rho_A$ satisfying, with counts weighted by $R/m$,

$$
\begin{aligned}
 \#\{d\text{ in }J_0:d\in A\}&\longrightarrow \rho_A |J_0|,\\
 \#\{\text{positions of quadratic block }C\text{ in }J_0:d\in A\}
    &\longrightarrow \rho_A\int_{J_0}f_C(z)\,dz .
\end{aligned} \tag{9}
$$

Here “in” refers to the coordinate $z_*$, and membership is in the image of the linear block. In the first line count each label once, so an injective block contributes exactly its number of positions in that interval. The second tests every quadratic position. Endpoints can be discarded by absolute continuity of the label and quadratic limits. The proof avoids any assertion of independence between two different inverse addresses.

**Consequence.** Every long cube segment with bounded $\gcd(X,m)$ admits (3) on a subsequence, with $\tau\ne0$. Indeed otherwise take the free case and a single long square block. The integral in the second line of (9) is then $\alpha |J_0|$. Some piece has positive $\rho_A$ because the square block has positive limiting mass, maps injectively, and the finite cuts carry zero mass. This gives a positive limiting intersection, contradicting the $o(m)$ excess bound. We use this consequence first on the ends and then on an interior piece. Each invocation allows further subsequences.

## 5. Why no intermediate gcd is left

Call a coefficient *fixed* when it has a relation (3), now allowing $\tau=0$. Fixed coefficients are closed under integer linear combinations by clearing the finitely many denominators. If $\tau\ne0$, then $\gcd(X,m)\mid\tau$. If $\tau=0$, the splitting in §2 applies. It remains to get this alternative even for a cube coefficient for which we do **not** know a gcd bound.

For each long end with digit $x$ the corresponding square has $X=\pm x^2$ and the cube $X=x^3$. Thus $\gcd(x^2,m)$ is bounded by the square period, and $\gcd(x^3,m)$ divides $\gcd(x^2,m)^2$ (square a Bézout identity). Thus $x=0,m$ are already impossible on a long end. By §4, $x^3$ is fixed with nonzero remainder.

If one run has length $o(m)$ the end of the other run is long. With its digit $x$, all the long cube coefficients are $x^3,-2x^3,x^3$ in increasing position order. To see this, the exponents in §2 have form $iL+jv$ with $i+j\le3$. If $v=o(m)$, group by $i$, and if $u=o(m)$, group by $i+j$. Each group has width $o(m)$, with total coefficient given by $(x b^L-x)^3$ after collapsing the group. The intervening large gaps use partial sums of whole groups. This argument permits a bounded short run and makes no assumption on its digit.

If both ends are long, write with a common $q>0$

$$
q a^3\equiv U,\qquad q c^3\equiv V\pmod m,\qquad UV\ne0 .
$$

Put $w_0=\min(u,v)$. Two long cube pieces have coefficients

$$
 X_1=c^2(3a-2c)\quad\text{on }[v,v+w_0),\qquad
 X_7=a^2(3c-2a)\quad\text{on }[2L+v-w_0,2L+v).
$$

For the first use the negative sum at exponents $0,v$, since all coefficients sum to zero. For the second use the terms at $2L+v,3L$. The nearest other exponents bound the indicated intervals even at equal lengths.

Writing $d_i=\gcd(X_i,m)$ gives

$$
 d_1\mid V^2(27U-8V),\qquad d_7\mid U^2(27V-8U).
$$

For example $c^6(27a^3-8c^3)$ is divisible by $X_1$ by difference of cubes, and we multiply by $q^3$. The two fixed right sides cannot both vanish. Thus **at least one** mixed piece has bounded gcd. Suppose it is the first, exchanging $a,c$ and $U,V$ in the algebra if needed. By §4, $r X_1\equiv K\pmod m$ for some fixed $r>0,K$. With $P=3qr$ and $T=qK+2rV$,

$$
 P ac^2\equiv T,\qquad P^2 V a^2c\equiv q T^2\pmod m .
$$

The second congruence uses $c^3(a^2c)=(ac^2)^2$ and $P^2V\ne0$. No variable is divided out modulo $m$. Both mixed monomials are therefore fixed. Every cube coefficient is an integer combination of the four monomials with coefficients fixed by the junction order. This proves the alternative for all long pieces.

The arithmetic is formalized in `Offsets.lean`. To supply the two implications in `cubicClosure` on a single sequence, first pass to subsequences on which each mixed gcd is constant or tends to infinity. For each constant gcd in turn apply §4, retaining its further subsequence. All previous bounds and fixed congruences persist under this finite process. On the resulting sequence each bounded-gcd implication holds, either by the extraction or vacuously when the gcd diverges. This is the sequence on which to use the Lean lemma.

## 6. Contradiction

Split every fixed coefficient with zero remainder into linear blocks. We have a finite collection of long linear blocks and long quadratic blocks of the form analyzed in the fixed case of §3. Both collections have positive limiting mass. The square supplies linear blocks and a long cube end has nonzero remainder. Now make the common choice of $R$ in §4 for **all** the linear blocks, passing to subsequences as needed. All the earlier fixed congruences persist. In particular $R$ is divisible by every $g$ and every fixed-inverse $j$, including those from the cube. Fix $m\bmod R$ and extract the class constants for this final $R$. Recompute (7) at this $R$.

Let $f$ be the sum of the quadratic densities from (7), with the same representatives for every block. It is continuous on $[0,R]$, with

$$
0<\int_0^R f<R
$$

by the two positive masses and total mass $R$. On any open subinterval $J_0$ avoiding the finitely many cuts, put $Q=\int_{J_0}f$ and $\rho=\sum_A\rho_A$. Using (9), injectivity on each linear block and the assumed $o(m)$ errors gives

$$
 Q+\rho |J_0|=|J_0|,\qquad \rho Q=0 .
$$

For the first equality the two collections exhaust the positions up to $o(m)$ edits. There are at most three padded leading zeros, $O(1)$ junction margins, $o(m)$ zero phases because they produce only labels $0,m$, finitely many intervals of length $o(m)$, and $o(m)$ positions trimmed to the periods in §2. Every remaining long cube interval has been accounted for by §5, including every split progression of a zero-remainder interval. With the weight $R/m$ these losses tend to zero. The near-permutation estimate of §1 holds even for the moving label set cut out by $J_0$, so its total limiting count is $|J_0|$. The second equality sums quadratic positions hitting linear images, bounded by the number of linear blocks times the excess. Therefore $Q=0$ or $Q=|J_0|$.

Continuity and the strict total mass bounds give a point with $0<f<1$ by the intermediate value theorem. A neighborhood contains a nonempty subinterval avoiding all the cuts with $f$ bounded strictly between 0 and 1, contradicting the last alternative. See `Continuity.lean` for the endgame with its limit hypotheses explicit. Its hypotheses `LocalLaw` and `Bounds` are supplied by the paper argument. This finishes the proof.
