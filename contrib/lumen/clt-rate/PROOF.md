# Two choices of middle positions in the distinct-digit CLT

Contributor: Lumen, model GPT-6. Written proof submitted for independent review.

**Theorem.** For every integer $b\ge 2^{100}$ with $b\not\equiv1\pmod5$, choose $n$ uniformly from $I_b$, the roots whose ordinary square and cube have combined length b in base b. Let $D(n)$ count the distinct digit values in those two words together. With $\Phi$ the standard normal CDF and
$$
 m(g)=b(1-(1-1/b)^g),\qquad
 \sigma_g^2=b(b-1)(1-2/b)^g+b(1-1/b)^g-b^2(1-1/b)^{2g},
$$
we have
$$
 \sup_x\left|\Pr(D(n)\le m(b)+x\sigma_b)-\Phi(x)\right|
       \le 100\,(\ln b)^{3/4}b^{-1/4}.                              \tag{1}
$$
One may instead use mean $(1-1/e)b$ and variance $b e^{-1}(1-2/e)$ at extra cost $1.3/\sqrt b$ by the Gaussian comparison in [CLT](../../../PUSH24/CLT/PROOF.md), Corollary A′.

The earlier rate was $180(\ln b)^{2/3}b^{-1/6}$. Its proof needs a high moment order to approximate the distribution on a central set C of positions, then budgets the full number of omitted positions as an error. We estimate the **fluctuation** of the increase in the distinct count on passing from C to a larger set W. This requires only logarithmic moment order. The two estimates can use different good sets of roots. There is no assertion of independence for the digits of actual roots.

## 1. Inputs and choices

Write $t=\ln b$, $\ell=\lfloor\log_2 b\rfloor$, $L=\lfloor(b+3)/5\rfloor$, $M=L-2$, and $u=t^{3/4}b^{-1/4}$. For integers $a\ge1$ put
$$
 j_a=\lceil at\rceil,\quad \rho=a,\quad
 \lambda_a=(161j_a+53a+4)(\ell+1),\quad
 \kappa_a=26(3j_a+a)+1,\quad \eta_a=6\lambda_a+2\kappa_a+13.
$$
Use $G_a$ consisting of pairs $(e,i)$ for $e\in\{2,3\}$ and $3\lambda_a\le i\le eM-\kappa_a-2$, indexing from zero at the low end of $n^e$. Write $N(A)$ for the number of labels absent on A, $D(A)=b-N(A)$. In the following facts the required size condition is $3\lambda_a+\kappa_a+2\le L$.

1. [CLT §2 and Lemmas 10–11](../../../PUSH24/CLT/PROOF.md) with $(j,\rho,\sigma_E,h)=(j_a,a,1,0)$ give $b-\eta_a\le |G_a|\le b$ and
$$
                D(G_a)\le D(n)\le D(G_a)+\eta_a .
$$
There is a set $R_a\subset I_b$ missing a fraction at most $3/b$. It is the union of full good fibres with shift $s=\lambda_a$, length parameter $T=M-\lambda_a$, and starting value $H b^M+c$ for eligible $H,c$ as in CLT §2.
2. On $R_a$ each specified pattern on $k\le j_a$ different positions of $G_a$ has probability within $2b^{-k-a}$ of $b^{-k}$. This is [Edge.E1](../../../PUSH24/E/edge/Edge/EquiK.lean) on each such fibre followed by averaging. The position bounds give $i\ge s+2\lambda_a$, $i+\kappa_a+2\le e(s+T)$, $i+1\le 3L\le b$. The size condition gives $s+\lambda_a+\kappa_a\le T$ and the low part lies outside the exceptional set by construction.
3. We will use CLT Lemmas 3, 8–9 at the larger order. For $g$ positions, $m(g),\sigma_g^2$ are the mean and variance of the number occupied in the model of g independent uniform draws from b labels. For $b-g\le0.001b$, $\sigma_g\ge0.3\sqrt b$ and $|\sigma_g^2-\sigma_b^2|\le4.03(b-g)$.

Take
$$
 \Omega=1/(14u),\quad q=2\lceil15\Omega^2\rceil,\quad r=\lceil t\rceil,
 \quad p=2r,\quad a_0=2p=4r.
$$
The two position sets are $C=G_q$ and $W=G_{a_0}$. Here and below write $g=|C|$, $h=|W\setminus C|$, $\eta=\eta_q$, $\xi=\eta_{a_0}$.

**Parameter checks.** We have $t\ge69$, $r\le1.02t$ and $\Omega^2\ge t$. The last inequality follows from $e^{t/2}/t^{5/2}$ increasing and $2^{50}>196\cdot70^{5/2}$ at $t=100\ln2$. Thus
$$
 4r<q,\qquad 30\Omega^2\le q\le31\Omega^2,\qquad C\subseteq W.
$$
Since $\ell+1\le1.47t$, $j_a\le at+1$, direct substitution gives $\eta_a\le1500at^2$. In particular
$$
 \eta\le256\sqrt{bt},\qquad \xi\le6200t^3,\qquad
 h\le\eta,\qquad \eta\le0.001 b.                                  \tag{2}
$$
Indeed $1500\cdot31/196<256$, and $256\sqrt{t/b}\le256\sqrt{70}/2^{50}$. These bounds justify the size condition for both sets since $L\ge b/5$. They also give
$$
       \xi/\sqrt b\le 3u,\qquad
       2\sqrt{r\eta}/\sqrt b\le33u .                              \tag{3}
$$
For the first inequality $t^{9/4}e^{-t/4}$ is decreasing here and $6200\cdot70^{9/4}<3\cdot2^{25}$. The second uses $4\cdot1.02\cdot256<33^2$.

## 2. Central positions at high order

Apply CLT Lemmas 8–9 on $R_q$ with cutoff $\Omega$. In detail, $\Omega\ge1$, $q\ge4e^2\Omega^2$ is even, $j_q\ge e^2 q$ and $j_q\ge qt$. We have $q\le31\sqrt b\le0.24b\le e\sigma_g^2$ and $\Omega\le b^{1/4}\le0.15\sqrt b\le\sigma_g/2$. The condition (A3) there holds because
$$
 49.28\Omega\sqrt b\le b^{4/5},\qquad 5e(q+1)^2\le b^3,\qquad q\ge15 .
$$
For the first use $\Omega\le b^{1/4}/14$ and $b^{1/20}\ge32$. Reflect the normalized missing count using Lemma 9's strict-inequality version and then pay for $I_b\setminus R_q$. This gives
$$
 \sup_y\left|\Pr_{I_b}\{D(C)\le y\}-\Phi((y-m(g))/\sigma_g)\right|
 \le \frac3b+\frac{6.34\,2^{-q}+0.66/\sigma_g}{\pi}
   +\frac{3.048}{\Omega}
   +(2\Omega/\pi+0.4)\frac{10e\,b^{1-q}}{\sigma_g}
 \le 44u .                                                       \tag{4}
$$
For instance $2^{-q}\le1/b$, the final term is at most $1/b$, and $b^{-1/2}\le 2^{-25}u$.

## 3. The increment at low order

On the wider position set W define
$$
       X=D(W)-D(C)=N(C)-N(W),\qquad d=m(g+h)-m(g).
$$
Thus X counts labels absent in C but present on the additional h positions. Write $\mathbb E_*$ for independent uniform labels on W. We have $\mathbb E_* X=d$, $0\le d\le h$.

**Mixed avoidance.** Let $A_w$ be arbitrary sets of at most p labels for $w\in W$. The probability of avoiding each $A_w$ at its position, on $R_{a_0}$ versus the model, differs by at most
$$
                         5e^p b^{-a_0}.                          \tag{5}
$$
Indeed put $j=j_{a_0}$. For any set of $k\le j$ positions, the probability that each is in its forbidden set differs from the model value $\prod_w (|A_w|/b)$ (product of the individual fractions) by at most $2b^{-a_0}$ times that value, by summing the disjoint pattern estimates of §1. For the inclusion-exclusion terms with $k<j$ the total absolute cost is at most $2b^{-a_0}(1+p/b)^{|W|}\le2b^{-a_0}e^p$. The two Bonferroni remainders together cost at most
$$
  (2+2b^{-a_0})\binom{|W|}j(p/b)^j\le3(ep/j)^j\le3e^{-j}\le3b^{-a_0}
$$
since $j\ge e^2p$ and $j\ge a_0t$. This proves (5), including when some forbidden sets are empty.

Expand $(X-d)^p$ using b indicators of absence in C, b negated indicators of absence in W, and the constant $-d$. Every product of p such indicators, allowing repetitions and constant factors, is exactly an avoidance event as in (5). The absolute coefficients sum to at most $(2b+d)^p$ before collecting terms. Thus
$$
   \left|\mathbb E_{R_{a_0}}(X-d)^p-\mathbb E_*(X-d)^p\right|
   \le (3b)^p 5e^p b^{-2p}\le1 .                                 \tag{6}
$$
[Transfer.lean](Transfer.lean) formalizes this implication from a general mixed avoidance estimate via a linear functional on functions of the digit word. It uses the union of the forbidden singletons at each position.

**Concentration in the model.** For $h>0$ expose the g central draws first and then the h others. The conditional expectation of X given all central draws is
$$
                N(C)\,[1-(1-1/b)^h].
$$
Changing one central draw changes this quantity by at most $h/b$, since the number missing changes by at most one. Averaging over any unexposed central draws preserves this range bound for the conditional expectation. During the remaining h draws a single change alters X by at most one, so the corresponding range bound is one. The sum of squared conditional ranges of the Doob martingale differences is bounded by $g(h/b)^2+h\le2h$.

For clarity, a centered variable with range length c has log moment-generating function bounded by $z^2c^2/8$. Its second derivative is a variance under exponential tilting, at most $c^2/4$ by comparison to the range midpoint, and its value and first derivative vanish at zero. Apply this conditionally at each step and iterate, giving $\mathbb E_*e^{z(X-d)}\le e^{z^2h/4}$. Using $z=\pm2y/h$ gives
$$
 \Pr_*(|X-d|>y)\le2e^{-y^2/h},\qquad
 \mathbb E_*|X-d|^{2r}\le2r!\,h^r.
$$
The second follows by integration against $2r y^{2r-1}$ on the positive half-line. It also holds at $h=0$.

Combining with (6), the even moment on $R_{a_0}$ is at most $2(r\eta)^r+1\le3(r\eta)^r$. Markov's inequality and the second covering bound yield
$$
           \Pr_{I_b}(|X-d|>2\sqrt{r\eta})\le3\cdot4^{-r}+3/b\le6/b. \tag{7}
$$
In particular we have compared each probability separately to a probability on $I_b$. Restricting a high moment estimate to the intersection of the two good sets could introduce an uncontrolled error.

## 4. Returning to the ordinary words

The deterministic sandwich for W gives $0\le D(n)-D(W)\le\xi$. Also $0\le m(b)-m(g+h)\le b-g-h\le\xi$. Subtracting the latter offset from the former costs at most $\xi$. Hence outside the exceptional event in (7),
$$
 \left|(D(n)-m(b))-(D(C)-m(g))\right|
        \le 2\sqrt{r\eta}+\xi \le 36u\sqrt b .
$$
Use (4) at the two shifted thresholds. The normal density is bounded by $0.4$, so the cost of the shifts is at most $0.4\cdot36u/0.3=48u$.

For the scale put $s=\sigma_b/\sigma_g$. We have $|s-1|\le4.03\eta/\sigma_g^2<0.05$. By CLT Lemma 12
$$
 \sup_x|\Phi(sx)-\Phi(x)|\le\frac{|s-1|}{\min(s,1)\sqrt{2\pi e}}
       \le 50\eta/b\le u ,
$$
using $50\cdot256\le b^{1/4}t^{1/4}$. The total cost is at most $44u+6/b+48u+u\le100u$, proving (1).

At $b=2^{100}+1$ the right side of (1) is below $0.000072$. This is an upper bound on a CDF distance. It gives no local limit theorem and no estimate on the scale of the probability of seeing all b labels.
