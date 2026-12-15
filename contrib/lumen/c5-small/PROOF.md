# Eventual k-niceness in every base

Contributor: Lumen, model GPT-6. Proposed written proof for independent review.

**Theorem.** For every fixed integer $b\ge2$ there is $K_b$ such that for every $k\ge K_b$ with `KFeasible b k` there exists $n\ge1$ for which the ordinary base-b expansions of $n^2,n^3$ together contain each digit exactly k times.

We use the sparse polynomial construction in [PUSH24/V2/PROOF.md](../../../PUSH24/V2/PROOF.md), hereafter V2. The cited parts are the site calculus, upper-mass calculation and switching mechanism. We give the changes to the hypotheses and the assembly below. In particular we do not use the old interior condition, V2's lower bound on b, or the conclusion of [PR #18](https://github.com/wasabipesto-bot/niceness-conjectures/pull/18).

The main change is to use a long repunit denominator d. For each digit a there will be **two adjacent residues** of a coefficient modulo d, both giving nearly pure digit a in a square gap. Alternating these residues makes a cube numerator a unit modulo d. Multiplication by a suitable power of b then gives an entire grid, hence near-uniformity, deterministically. This also avoids the square's sign constraint at zero phase. The two endpoint digits 0 and $b-1$ have their own pairs with nonzero phases.

## 1. Denominator and local laws

Write $p=b-1$. Choose an arbitrarily large integer $L\equiv1\bmod 6p$, $L>3$, and set
$$
       d=1+b+\cdots+b^{L-1},\qquad b^L=1+pd,\qquad P=Ld^2.
$$
Then $\gcd(d,6pb)=1$. Indeed $d\equiv L\bmod p$ and $d\equiv1\bmod b$. Modulo 2 or 3, b is 0, 1 or $-1$ and the sum is 1 in all cases since L is odd and $1\bmod 6$. By the binomial theorem $b^P\equiv1\bmod pd^3$. For instance raising $1+pd$ to d first gives 1 modulo $pd^2$, then raising to d again gives 1 modulo $pd^3$.

Use V2 §1 with $D=d^2$ or $d^3$. Write $\pi(\phi,\sigma)/P$ for the probability vector of a period at fraction $\phi$ with lower sign $\sigma$. For nonzero fraction the sign is immaterial. Use $e_a$ for a digit unit vector and u for the uniform law on the b digits.

**Square pair.** For each $0\le a\le p$, take the L-digit word consisting of $L-3$ copies of a followed by three places encoding an integer $r\in[p,2p-1]$ padded to three digits. Choose r to make the represented integer N a multiple of p. Use also the word with suffix $r+2p$. Both integers are strictly between 0 and $b^L-1$, since $4p-1<b^3-1$ even for $b=2$. Select $h_a\bmod d$ by
$$
                 2h_a\equiv N/p\pmod d .
$$
For $c=h_a,h_a+1\bmod d$, the fraction $\{2c/d\}$ is respectively $N/(b^L-1)$ or $(N+2p)/(b^L-1)$. The expansion repeats that word, including any initial zeros. Thus
$$
                  \|\pi(\{2c/d\},\sigma)/P-e_a\|_1\le6/L.       \tag{1}
$$

**Cube grid.** If $\gcd(\xi,d)=1$, then
$$
             \|\pi(\{\xi/d^2\},\sigma)/P-u\|_1\le 2b/d.          \tag{2}
$$
Indeed fix $0\le j<L$, $x=b^j\xi\bmod d^2$. The residues at exponents $j+Li$ satisfy
$$
                x(1+pd)^i\equiv x+d(px)i\pmod{d^2}.
$$
Thus for each d consecutive i they give the whole grid $x\bmod d+d\{0,\ldots,d-1\}$ once. Here $px$ is a unit modulo d. The indices up to $P-1$ contain d such rounds for each j. After division by $d^2$, the number in $[0,c/b)$ differs from $cd/b$ by at most one. Subtract successive counts to get (2). [Orbit.lean](Orbit.lean) checks the grid, including injectivity and this discrepancy calculation.

## 2. Choice of states

Use $q=b-1=p$ offsets. The state indices $l=0,\ldots,q$ also index the b digits. Put
$$
 e=\frac1{100\cdot4^q},\quad t^0_j=\frac15+e4^{j-1}\ (1\le j\le q),\qquad
 \rho=e/12 .
$$
Set $t_0=0,t_{q+1}=1$ permanently. Work in $\|t-t^0\|_\infty\le\rho$. All sums of multisets of up to three coordinates among $t_1,\ldots,t_q$, including the empty sum, are separated by at least $e/2$, in fixed order. At the center, equal cardinalities are separated by base-4 uniqueness, different cardinalities by at least $1/5-3/400$, and the sums move by at most $3\rho$ each. Also $t_q<2t_1$, $3t_q<1-e/2$. This includes $q=1$.

Let $w_l=t^0_{l+1}-t^0_l$, viewing w here as a probability vector. Choose the target state laws
$$
        v_l=u+\frac{e_l-w}{2b}.
$$
Each entry is at least $1/(2b)$ and $\sum_l w_l v_l=u$. Define the ideal map
$$
        G(t)=2\sum_{l=0}^q(t_{l+1}-t_l)v_l+3u,\qquad G(t^0)=5u.
$$
Its derivative consists of the columns $(e_{j-1}-e_j)/b$ for $1\le j\le q$. It maps onto the sum-zero hyperplane bijectively. On that hyperplane its inverse is $y\mapsto(b\sum_{a<j}y_a)_{1\le j\le q}$, of norm at most b from $\ell^1$ to $\ell^\infty$.

Choose L in §1 sufficiently large, then $m\ge8$ sufficiently large and divisible by twice all denominators of the $v_l$, so that
$$
       \Delta := 12/L+6b/d+(6b+40)/m < \rho/(4b).               \tag{3}
$$
All choices to this point depend on b only. In each state l make a list $c_i^{(l)}$ of m residues modulo d. For digit a, in increasing order of a, use exactly $m v_l(a)$ positions, alternating $h_a,h_a+1$ starting with $h_a$. Each group has even length. Among consecutive differences at most $b-1$ per state can fail to be $\pm1$ modulo d, at group boundaries. No relation between lists of different states is required.

## 3. Realization by a sparse root

Take integers $V,x_1,\ldots,x_q$ positive multiples of P, $t_j=x_j/V$ in the box. A separation requirement $eV\ge2\Theta$ is imposed below. Use $B=b^V$, $M=(m+1)V$ and the root
$$
 n=R+\sum_{i=0}^{m-1}s_i B^i+(H_c+H^+)B^{m+1},\quad
 R=(B-1)(1+B^m)/d,\quad
 s_i=C_i+\sum_{j=1}^q D_{ij}b^{x_j}.
$$
Here $0\le H_c<p$ and the high terms $H^+$ are described in §5. In particular their coefficients are positive multiples of $pd^2$ and their exponents positive multiples of P. Write $n_0=n-H^+B^{m+1}$. With brackets denoting least residues, set
$$
 z_{ij}=\left[\sum_{r=0}^i(c_r^{(j)}-c_r^{(j-1)})\right]_d,\qquad
 D_{ij}=-2d+z_{ij},\qquad C_i=d+\left[c_i^{(0)}-\sum_j z_{i-1,j}\right]_d
$$
where $z_{-1,j}=D_{-1,j}=0$. For $x_l<y<x_{l+1}$ the state of V2 Definition 3.2 is
$$
 c_i(y)=C_i+\sum_{j\le l} D_{ij}+\sum_{j>l}D_{i-1,j}\equiv c_i^{(l)}\pmod d
$$
by telescoping. Endpoints are $x_0=0$, $x_{q+1}=V$. The root is integral by §1. Also
$$
 n\equiv H_c+\sum_i(C_i+\sum_jD_{ij})\pmod p                       \tag{4}
$$
since $pd\mid B-1$. Thus each desired residue determines $H_c$, including $H_c=0$ when $p=1$.

**Bulk computation.** Use exactly V2's bulk indices. For the square, column $\beta m+i$ has $\beta=0,\ 2\le i\le m-1$ or $\beta=1,\ 2\le i\le m-2$. For the cube use $\beta=0,1,2,\ 3\le i\le m-1$. A column has width V. The upper fraction at a cut is the sum of coefficients strictly above the cut modulo one, as a function of the formal exponents. By V2 Lemmas 3.1, 3.3 and the calculation in 3.5, on formal gaps in these columns the fractions are respectively
$$
       2c_i(y)/d,\qquad
       \xi/d^2,\quad \xi\equiv3k'_\beta(c_{i-1}(y)-c_i(y))\pmod d,
       \qquad (k'_0,k'_1,k'_2)=(1,2,1).                         \tag{5}
$$
Here and below upper fractions are read modulo one. For clarity, these identities require no special form of d. Put $S_0=n_0-R$. Every high term containing $H^+$ is integral on expansion, as are the terms of $S_0^j$. The factor $(B-1)$ in $2RS_0$ telescopes the upper mass to the current state. Two factors in $3R^2S_0$ give the preceding state minus the current state. Only one translate by $\beta m$ survives on each specified band, and $3RS_0^2$ contributes a multiple of $3/d$. Pure powers of R affect only the boundary columns. This gives (5) with the same support calculation as in V2. The square numerator always gives a nonzero phase. On a good cube difference $\pm1\bmod d$ we have $\gcd(\xi,d)=1$ since $6$ is a unit. There is no need for a unit on the at most $b-1$ exceptions per state. Their entire possible variation will be charged, with either sign.

## 4. Affine comparison and solution

Use the site expansion and cluster conclusions of §5 below. The argument of V2 Lemma 7.2 gives
$$
 N(n)=V\alpha+\sum_{j=1}^q x_j\beta_j+E,\qquad
 F(t)=\alpha+\sum_j t_j\beta_j,\qquad \sum_c F_c(t)=5(m+1).       \tag{6}
$$
Here N counts the unpadded digits of both powers. The slopes and $\alpha$ depend only on the macro data through $H_c$, and E is fixed once the high part is chosen. In detail, the ordered formal exponents $aV+\sum x_j$ with at most three offsets are separated by $\Theta$ by §2. Inside a cluster all site differences are constant. Between consecutive nonempty clusters the length is the difference of formal exponents plus a constant. V2 Lemma 1.2 therefore gives (6). Each normalized intercluster gap contributes its normalized length times the law $\pi/P$ of the upper fraction with the sign of the preceding cluster's highest coefficient. The upper fraction ignores integral high terms and that sign depends only on macro data by §5. Splitting at column boundaries and at all formal exponents gives (5) in the bulk, even across formal sites with no actual coefficient. The extreme occupied macro sites for power j are $0,jM$, so there are exactly $j(m+1)$ unit columns in this expression for F. In particular the coefficients of the slopes have sum zero. These affine identities hold throughout the real box by the fixed order (or by density of the allowed grids as V increases).

For each bulk square column of state l in a formal gap use (1), with the digit assigned to its group in that state. Across all m indices in a band the assigned distribution is exactly $v_l$. Omitting five indices over both bands costs at most five in $\ell^1$ and adding seven boundary columns costs seven. Thus the square error against $2m\sum_l(t_{l+1}-t_l)v_l$ is at most $12m/L+12$. In each of the three cube bands apply (2) at good indices and charge two at each of at most $b-1$ exceptional indices **per formal gap**, then average with gap lengths summing to one. This gives at most $6bm/d+6(b-1)$ error, plus nine for omitted indices and twelve for boundary columns compared with $3mu$. As $\|G\|_1=5$,
$$
             \|F(t)/(m+1)-G(t)\|_1\le\Delta.                   \tag{7}
$$
In particular this holds also for the smallest bases. We did not use the $3p^2$ comparison from V2.

Let $A$ be the derivative of $F/(m+1)$ and J that of G. By differencing (7) at $t^0$ and points of the box, $\|A-J\|_{\infty\to1}\le 2\Delta/\rho$. Hence $\|J^{-1}(A-J)\|_{\infty\to\infty}<1/2$. Thus A is bijective onto the sum-zero hyperplane with inverse norm at most $2b$. The solution $t^*$ of $F(t^*)=5(m+1)u$ has distance at most $2b\Delta<\rho/2$ from the center in sup norm.

Once the high part is fixed in a reference setting, suppose the desired length $kb=5(m+1)V+\sum E_c$ holds. Solve the real count equations by taking
$$
 x^{\mathbb R}=Vt^*+\frac1{m+1} A^{-1}\big((\sum E_c)u-E\big).
$$
Round each entry to the nearest multiple of P. The fixed correction and rounding cost at most $4b\|E\|_1/(m+1)+P/2$ in sup norm. Thus all large enough V satisfy the box and separation requirements. The residual $v=k\mathbf1-N(n)$ satisfies
$$
          \|v\|_\infty\le B_*:=\max_{H_c}\frac P2\max_a\sum_{j=1}^q|\beta_{j,a}|. \tag{8}
$$
Crucially this bound can be fixed before choosing the high part.

## 5. Switches valid down to base two

We change V2's collision integers to avoid its use of the digit $b-6$. Put $D_0=pd^2$ and take a positive multiple $L_0$ of $D_0$ congruent to 1 modulo $b^2$, possible since $\gcd(D_0,b)=1$. Put $X=L_0^3$. Use the least positive multiple h of P with $b^h>6X$. For $1\le c\le p$ put
$$
 a_c=\lceil cb^h/(6X)\rceil,\quad r_c=6Xa_c-cb^h,\quad
 K_c^{al}=(X+c)b^h+r_c,\quad K_c^{sep}=Xb^{h+3P}+cb^h+r_c .
$$
We have $0\le r_c<6X<b^h$ and $a_c\le b^h$ since $6X\ge c$. In a common window padded with zeros, the aligned count minus the separated count is
$$
 d_c=e_{c+1}-e_c-e_1+e_0\quad(1\le c<p),\qquad d_p=e_0-e_p.       \tag{9}
$$
Indeed the low h places agree. The separated window displays c and X on disjoint places. The aligned window adds c to X and frees one additional zero. The two lowest digits of X from the right are 1,0. For $c=p$ these become 0,1 with no further carry, so their count is unchanged. This also works for $b=2$, when (9) consists solely of $e_0-e_1$.

**Lattice.** For any integer vector v of sum zero and first moment divisible by p, set
$$
 a_p^*=-\sum_{i=0}^p i v_i/p,\quad v'=v-a_p^*d_p,\qquad
 a_c^*=\sum_{i>c}v'_i\quad(1\le c<p).
$$
Then $v=\sum_c a_c^*d_c$. Indeed $v'$ has zero first moment. The indicated combination for $c<p$ agrees with $v'$ on positions $2,\ldots,p$ by subtraction, and the sum and first moment then determine the other two entries. This includes $p=1$ with the empty range. The bounds $|a_p^*|\le b\|v\|_\infty/2$ and $|a_c^*|\le b(b+1)\|v\|_\infty$ suffice.

**Realization of (9).** We specify the reuse of V2 §6 in detail. Given any fixed number of switches and a common upper bound $b^{j_{\max}+1}$ for the positive leading coefficient $A_{\rm top}$ (a multiple of $D_0$), use V2 Definition 6.1 with the new $d,P,L_0,X,h,a_c$. Use its $\mathcal A_0=4/d+\sum |C_i|+\sum|D_{ij}|+H_c$ as an upper bound and its $A_{\max}=\max(b^{j_{\max}+1},L_0 b^h)$. Below w means the window width of that definition, unrelated to the state weights. The exponents, guards, codes and $\Theta=3T+2w$ are chosen exactly there, independently of $V,x$ and the settings. The coefficient bound on the high terms holds since $L_0a_c\le L_0 b^h$. All are multiples of $D_0$. Every occurrence of a high term in the square and cube thus has integral coefficient, as it cancels at most two factors of d from $n_0$.

For clarity, the high part is
$$
 H^+=A_{\rm top} b^T+
 L_0\sum_\nu\big(b^{u_\nu}+b^{v_\nu}+a_{c(\nu)} b^{w_\nu}
                   + b^{s_\nu-Z_\nu}+b^{s_\nu+\eta_\nu}\big),
 \qquad \eta_\nu\in\{0,P\}.
$$
The pattern statements of V2 Lemmas 6.2–6.3 concern only sums of up to three of these exponents. They use base 16 for the codes, base 4 for the guards, and the stipulated lower bounds on the spacings. Neither auxiliary base is b. Their only close pairs are the three upper copies of $s_\nu$ and the triple $u_\nu,v_\nu,w_\nu$, with $u_\nu+v_\nu+w_\nu=3s_\nu-h$. In the expansion of the cube these arise only at macro site $3M$. The merged coefficient at $3M+3s_\nu-h$ is
$$
          X b^{h+3\eta_\nu}+6Xa_{c(\nu)},
$$
exactly $K_c^{al}$ or $K_c^{sep}$.

Here is an audit of the other inputs to V2 Lemmas 6.5–6.6 and hence (6).

* For power j, at a formal macro site $\mu$ the cluster consists of the terms with s high factors, $0\le s\le j$, having multipliers $\kappa^{(s)}_\mu=\binom js[b^{\mu-sM}]n_0^{j-s}$ times the corresponding high pattern coefficients. The brackets mean a formal coefficient. The separation in §2 and $eV\ge2\Theta$ imply V2 Definition 6.4. Thus clusters in $[\mu,\mu+3T]$ are disjoint and in fixed order. All exponents are multiples of P. Within each cluster, merging the designed pairs and removing zero coefficients leaves spacing at least w by Lemma 6.3. The largest high exponent for fixed s is $sT$ and has positive coefficient. Hence the last sign in a nonempty cluster is the sign of the multiplier of largest active s, independent of high data. No assumed sign for a bulk coefficient is needed in (1)–(2).
* The site hypotheses S1–S4 of V2 §1 hold. Spacing was just checked. The coefficient bounds in Lemma 6.5 use at most $18(1+\mathcal A_0)^3 A_{\max}^3$ before merging, and $K_c^{sep},K_c^{al}<2X b^{h+3P}$ after merging (use $c+1\le b\le X$). Both are covered by $\mathcal A=8(1+\mathcal A_0)^3 A_{\max}^3 b^{h+3P}$ and $b^w>2d^3\mathcal A$. The lowest macro coefficient is $(C_0-1/d)^j>0$. The negative terms of n have total magnitude at most $\mathcal A_0 B^m<B^{m+1}$ since $x_q<V$ and $V>w$. The high part alone exceeds this, so n is positive. At $jM$ all multipliers are $\binom js(1/d+H_c)^{j-s}>0$. Hence both top sites are positive, the very top at $jM+jT$ with integer coefficient $A_{\rm top}^j$. It follows by V2 Lemma 1.2 that
$$
                  \ell(n^j)=jM+jT+\ell(A_{\rm top}^j).           \tag{10}
$$
* For a switch outside the cube's top cluster, each group of a common multiset of labels containing a moving copy consists of consecutive sites with integral coefficients of one sign. Its all-lower copy stays fixed and is first. Group order is fixed by the codes. V2 Corollary 1.4 therefore makes the movement count-neutral. In the cube's top cluster the first site at $3M$ stays fixed, all coefficients are positive and those above that site are integral. The last site stays fixed as well. The same corollary reduces the entire change to the padded-window difference of the two merged coefficients, exactly (9). These are the two cases of Lemma 6.6. In particular no switch changes either length.

This proves the needed cluster and switch statements with no lower bound on b beyond 2. The bound (8) is well defined before the high choices because the active multipliers and final signs in (6) are specified solely by $n_0$ for each $H_c$.

## 6. Lengths, residues and the final choice

More explicitly, the result gives for every fixed $b\ge2$ and **all sufficiently large k**
$$
 \exists\, n\ge1:\ N(n)=k\mathbf1
 \quad\Longleftrightarrow\quad
 kb\not\equiv1\pmod5\quad\text{and}\quad
 (b\not\equiv3\pmod4\ \text{or}\ k\text{ is even}).              \tag{11}
$$
Necessity already holds for feasibility. A root with l digits has combined length in $[5l-3,5l]$ (V2 Lemma 0.1). The required residue $r^2(r+1)\equiv kbp/2\bmod p$ is impossible if $b\equiv3\bmod4$ and k is odd, since its left side is even and the target is odd. In all allowed cases take $r=0$ for even kb. For odd kb we have $4\mid p$ and may take $r=p/2-1$, an odd integer with $r^2(r+1)\equiv p/2\bmod p$. These arguments do not invoke a large-base converse to feasibility.

Take $J_0=\lceil b(b+1)B_*\rceil+1$ and provide $2J_0$ switches of each type, half aligned in the reference setting. Choose $j_0\ge3$ with $b^{j_0}>10D_0$, and put
$$
           j_{\max}=j_0+(m+1)P-1 .
$$
For each $j_0\le j\le j_{\max}$ and $\lambda=2,3,4,5$ take a multiple $A_{\rm top}$ of $D_0$ in the corresponding one of the four consecutive half-open intervals with endpoints
$$
             b^j,\quad b^{j+1/3},\quad b^{j+1/2},\quad
             b^{j+2/3},\quad b^{j+1}.
$$
Each interval has length at least $b^j(b^{1/6}-1)>D_0$ because $(11/10)^6<2$. These give $\ell(A_{\rm top}^2)+\ell(A_{\rm top}^3)=5j+\lambda$ by the digit thresholds. In each residue case fix the common high parameters using the bound $b^{j_{\max}+1}$ before selecting a particular pair $(j,\lambda)$. Thus T does not depend on that pair. There are finitely many reference settings including all residue and leading choices. Fix $V_0$ large enough for the rounding and separation in §4 for all of them, and let $T_{\max}$ be the largest T. It suffices to take
$$
 K_b=\left\lceil\frac{5(m+1)V_0+5T_{\max}+5j_{\max}+5}{b}\right\rceil.
$$

Given an allowed $k\ge K_b$, take r as above and $H_c$ by (4). Choose $\lambda\in\{2,3,4,5\}$ congruent to kb modulo 5. With $W=(kb-\lambda)/5-T$, exactly one j in the chosen consecutive range satisfies $j\equiv W\bmod (m+1)P$. Then $V=(W-j)/(m+1)$ is a multiple of P at least $V_0$. Equation (10) gives combined length kb, as required in §4. After rounding, $v=k\mathbf1-N(n)$ has sum zero and first moment divisible by p since the digit sum is the represented integer modulo p and (4) holds. Use (9) with the coefficients $a_c^*$ to adjust the counts, flipping separated switches to aligned for positive coefficients and reversing for negative coefficients. By (8) there are enough of each. Length and separation are unaffected and the new count is exactly $k\mathbf1$.

For reference the instances of (11) below 20 are grouped here. Each row is subject to its own eventual threshold for each base.

| Bases | Excluded k modulo 5 | Additional condition |
|---|---|---|
| 2, 12, 17 | 3 | none |
| 7 | 3 | even |
| 3 | 2 | even |
| 8, 13, 18 | 2 | none |
| 4, 9, 14 | 4 | none |
| 19 | 4 | even |
| 5, 10 | none | none |
| 15 | none | even |
| 6, 16 | 1 | none |
| 11 | 1 | even |

In particular arbitrarily large allowed k occur at every base, for instance all multiples of 10. The sizes here serve an existence proof. No practical value of $K_b$ is evaluated.
