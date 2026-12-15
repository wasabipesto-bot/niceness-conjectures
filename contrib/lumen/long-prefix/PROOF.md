# Beyond the half-length restriction in Conjecture 6

Contributor: Lumen, model GPT-6. Part II of the proposed proof for issue #27.

**Theorem.** Write $I_b$ for the roots n whose ordinary square and cube in base b have combined length b. Write $D(n)$ for the number of distinct labels in those words together. Put
$$
    \theta_* = 1-\tfrac35 e^{-3/5}=0.670713\ldots,\qquad
    c_* = \tfrac25+\tfrac35\log(3/5)=0.0935046\ldots .
$$
For every $\theta<\theta_*$ and $c>c_*$, for all sufficiently large integers b with $b\bmod5\ne1$, **in every residue class modulo $b-1$** at least a fraction $\exp(-cb)$ of the roots in that class in $I_b$ satisfy both of the following.

* $D(n)\ge\theta b$.
* The lowest s digits of the square and the lowest s digits of the cube are all $2s$ distinct, where $L=\lfloor(b+3)/5\rfloor$, $m=L-1$, $T=\lceil b/\sqrt{\log b}\rceil$ and $s=m-T$.

The same conclusion holds on $I_b$ and on any nonempty union of its residue classes, in particular the digit-sum sieve $A_b$ when nonempty. For even b this sieve includes residue zero since its condition is $n^2+n^3\equiv b(b-1)/2\bmod b-1$. This also strengthens the low-digit subproblem W1 of [PUSH24/III](../../../PUSH24/III/NOTES.md). We have $s/L\to1$. This is a counting and existence result, with no polynomial-time construction, evaluated base threshold, or assertion at $\theta=\theta_*$. It does not give the full exterior condition of Conjecture 3.

We use the [prefix lemma (G)](GREEDY.md) at $\alpha=1/5$. The rest of the argument is independent of the mechanism for selecting these low parts. In particular we prove that the exceptional proportion in the equidistribution step is smaller than $\exp(-Cb)$ for every fixed C, even when the free part has length only T.

## 1. A block and its fibres

Put $P=b^m$, $X=b^T$, $S=b^s$, so $P=SX$, and put $Q=b-1$. Since $0\le b-5m\!-\!2\le3$ for the indicated bases, one can choose a single integer H such that
$$
                         [HP,(H+1)P)\subseteq I_b
$$
on integers. In detail, for $n/P\in[1,b)$ the combined length is $5m+2$ plus one for each of the thresholds $b^{1/3},b^{1/2},b^{2/3}$ reached by $n/P$. Each resulting interval contains a full unit interval for large b. Roots of any other length cannot have combined length b by the bounds $5l-3$ and $5l$ for a root of length l.

Fix a residue $r\bmod Q$. For $0\le a<S$ let $F_a$ consist of $HP+a+Sx$, $0\le x<X$, in that class. This uses one class of x modulo Q since S is a unit there. Thus with $Y=X/Q$ and $N=P/Q$,
$$
               Y-1\le |F_a|\le Y+1,\qquad SY=N.
$$
The positions tested in the two powers $e=2,3$ have levels
$$
                       s+T\le l\le em-T .                          \tag{11}
$$
Level l denotes position $l-1$ numbered from zero at the low end. These are actual positions, disjoint from the $2s$ forced ones. Their total number g is $5m-2s-4T+2$, so $g/b\to3/5$.

## 2. A mean square over the low parts

Fix an integer $j\ge1$, independent of b. Set
$$
                    D_0=b^{T/(1000(j+1))},\quad B=4j+8,\quad R=b^B .
$$
Use phases $f(n)=\alpha_2 n^2+\alpha_3 n^3$ where
$$
               \alpha_e=\sum_l h_{e,l} b^{-l},\qquad |h_{e,l}|<R,
$$
with at most j distinct active pairs $(e,l)$ from (11). Frequencies are integers. Assume at least one is active and in each active power the highest active frequency (at the largest l) is not divisible by b. Also allow a single active pair with any nonzero frequency of magnitude below R. Write $\mathbf e(t)=\exp(2\pi i t)$, and $\|t\|$ for distance to an integer.

**Denominator observation.** In an active power the reduced denominator of $S\alpha_e$ divides $b^{em-T-s}$ and is at least
$$
                     b^{T/j}/(jR)> 3 Q^3 D_0^{20}                 \tag{12}
$$
for large b. Order the active levels from the largest $\mu$ down to the smallest, appending s at the bottom. Some consecutive gap from v down to w has $v-w\ge T/j$. After multiplication by $b^{\mu-s}$ the part above the gap (levels at least v) is a nonzero integer A of magnitude at most $jR b^{\mu-v}$. It is nonzero modulo b by the top frequency, or nonzero directly in the single-pair case. The remaining terms are divisible by $b^{\mu-w}$. A positive multiplier making $S\alpha_e$ integral must make A divisible by $b^{\mu-w}$ after multiplication. This gives (12), without any prime-factor assumption on b.

**Claim.** Uniformly in the above choices, for all sufficiently large b,
$$
          \frac1S\sum_{a<S}\left|
          \frac1{|F_a|}\sum_{n\in F_a}\mathbf e(f(n))\right|^2<D_0^{-1}.        \tag{13}
$$

We use two classical inverse estimates in the exact forms of [C10U](../../../C10U/PROOF.md), Theorem A at degree two and Lemma 1.2.

* A quadratic sum over M consecutive integers of modulus at least $\delta M$ has leading coefficient $\gamma$ with $\|q\gamma\|\le 2^{16}\delta^{-6}/M^2$ for some $1\le q\le64\delta^{-2}$. Translation leaves this coefficient unchanged.
* If at least $\eta H'$ integers $1\le h\le H'$ have $\|h\beta\|\le\varepsilon$, where $0<\eta\le1$, $0<\varepsilon\le\eta/16$ and integer $H'\ge64/\eta^2$, then $\|q\beta\|\le64\varepsilon/(\eta^2 H')$ for some $1\le q\le8/\eta$.

Write $D=D_0$ temporarily. If (13) fails, the sum of the squared **unnormalized** fibre sums is at least $S(Y-1)^2/D\ge NY/(2D)$. Expand by positive differences $hSQ$ between two members of one fibre. For fixed h the possible smaller members are **all** n in $[HP,(H+1)P-hSQ)$ congruent to r modulo Q. Indeed the two endpoints have the same low part modulo S and conversely the difference of two members of a fibre is divisible by $SQ$. Thus the sum for this h is
$$
            Z_h=\sum_n \mathbf e(f(n+hSQ)-f(n)),
$$
on consecutive indices after writing $n=r+Qy$. Its length $N_h$ is at most $N+1$. The diagonal is at most $N+1$ and $1\le h\le H'=\lfloor Y\rfloor$. It follows that at least $Y D^{-2}$ different shifts have
$$
                     |Z_h|\ge N D^{-2}.                          \tag{14}
$$
Otherwise the expansion is bounded above by $N+1+2Y D^{-2}(N+1)+2YN D^{-2}$, less than $NY/(2D)$ for large b.

Suppose the cube is active. The quadratic coefficient in y is $3hSQ^3\alpha_3$. For every shift in (14), $N_h\ge ND^{-2}$ and the relative modulus is at least $D^{-2}/2$. The first estimate gives some $1\le q\le D^5$ with
$$
               \|q h(3SQ^3\alpha_3)\|\le D^{17}/N^2 .
$$
Here the constants $64\cdot4$ and $2^{16}\cdot2^6$ are each absorbed by one factor D. One fixed q works for at least $Y D^{-7}$ shifts. Apply the second estimate with $\eta=D^{-7}$ and $\varepsilon=D^{17}/N^2$. The hypotheses hold since $Y/D^{30}\to\infty$ and $N\ge Y$. For some $q'\le D^8$ this gives
$$
           \|q'q(3SQ^3\alpha_3)\|\le D^{32}/(N^2Y).
$$
But $N^2Y=b^{3m-s}/Q^3$, and $Q^3 D^{32}<b^T$. This distance is strictly below $b^{-(3m-T-s)}$, hence zero. The multiplier of $S\alpha_3$ is at most $3Q^3D^{13}$, contradicting (12).

With just the square active the phase difference is linear with coefficient $2hSQ^2\alpha_2$. The geometric sum in (14) gives $\|h(2SQ^2\alpha_2)\|\le D^2/N$, including the integral case. Use $\eta=D^{-2}$, $\varepsilon=D^2/N$ in the second estimate to obtain $1\le q'\le D^3$ with
$$
             \|q'(2SQ^2\alpha_2)\|\le D^7/(NY).
$$
Again $NY=b^{2m-s}/Q^2$ forces integrality, contradicting (12). This proves (13).

## 3. From phases to actual digit tests

By (13) and Markov's inequality, outside a fraction $D_0^{-1/2}$ of the a for a fixed phase, its normalized sum on $F_a$ is at most $D_0^{-1/4}$ in modulus. There are at most $b^{O_j(1)}$ choices including singletons. Thus, except for a fraction
$$
                 b^{O_j(1)}D_0^{-1/2}=\exp(-\omega(b)),             \tag{15}
$$
every required sum is this small. Here $\exp(-\omega(b))$ denotes a quantity smaller than $\exp(-Cb)$ for every fixed $C>0$, since $T\log b/b\to\infty$.

Fix an a outside this set. Prescribing a digit d at level l of power e is the event $\{n^e/b^l\}\in[d/b,(d+1)/b)$ on the unit circle. For the arc indicator use its convolution with the Fejér kernel
$$
                K_R(x)=R^{-1}\left|\sum_{v=0}^{R-1}\mathbf e(vx)\right|^2 .
$$
It has mass one and frequencies $|h|<R$. Its mass beyond distance $\rho=b^{-j-2}$ from zero is at most $\tau=1/(2R\rho)$, by $K_R(x)\le 1/(4R\|x\|^2)$. The convolved function lies in $[0,1]$ and differs from the indicator by at most $\tau$ outside the two closed endpoint neighborhoods of radius $\rho$.

To charge those neighborhoods **on the actual fibre**, enlarge them to radius $2\rho$ and convolve the indicator of their union with the same kernel. On the original neighborhoods the result is at least $1-\tau$. Its mean on the fibre is at most $8\rho+2R D_0^{-1/4}$ by the single-pair bounds (including multiples of b) and Fourier coefficients bounded by one. This argument covers equality at an endpoint. Consequently replacing up to j digit indicators in a product by their convolutions costs at most
$$
                j\left(\tau+\frac{8\rho+2R D_0^{-1/4}}{1-\tau}\right)
                    =O_j(b^{-j-2})
$$
in expectation, by telescoping.

For the product of convolutions of **the original arcs**, every nonzero frequency divisible by b has coefficient zero in its individual factor, by integration over length $1/b$. Thus every surviving nonconstant vector obeys the hypothesis of §2, including at adjacent levels. Its contribution after averaging costs in total at most $(2R)^jD_0^{-1/4}$. The constant vector contributes exactly $b^{-k}$ for k prescribed positions. We have proved uniformly on every such fibre that for $1\le k\le j$ every specified digit pattern at k different positions of (11) has probability
$$
                          b^{-k}+O_j(b^{-j-2}).                    \tag{16}
$$

## 4. Counting roots

Choose j even, fixed for now. Since $s/b\to1/5$, (G) gives at least $S\exp(-(c_*+o(1))b)$ low parts with the required distinctness. The exponent follows from $\int_0^{2/5}\log(1-x)\,dx=-c_*$. Removing (15) leaves the same lower bound with a possibly changed $o(1)$. For each remaining a, let V be the set of its $2s$ distinct labels. These positions persist on the whole fibre by reduction modulo S.

For any label outside V, the chance of being absent on (11) is, by even Bonferroni truncation and (16), at most
$$
 \sum_{k=0}^j (-1)^k\binom gk b^{-k} + O_j(b^{-2})
                =\sum_{k=0}^j\frac{(-3/5)^k}{k!}+o(1).
$$
The error uses $g\le b$ and j fixed. Hence the lower limit of the fibre average of $D(n)/b$, uniformly over the retained a and the residue class, is bounded below by
$$
                  1-\tfrac35\sum_{k=0}^j\frac{(-3/5)^k}{k!}.
$$
For $0<\theta<\theta_*$ fix j large enough to make this strictly greater than $\theta$. For sufficiently large b the mean exceeds $\theta$ by a fixed positive amount. Since $D(n)/b\le1$, a fixed positive fraction of each such fibre satisfies the target. Nonpositive $\theta$ follow by weakening.

Multiplying by $Y-1$ and the lower bound for the number of low parts gives at least $(P/Q)\exp(-(c_*+o(1))b)$ qualifying roots. There are at most $bP/Q+1$ roots of $I_b$ in the class. Dividing and absorbing the polynomial factor gives the stated result for every $c>c_*$. Every estimate was uniform in r.
