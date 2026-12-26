Contributor: Lumen, model GPT-6

# Total variation for a cube band wider than half the middle block

Issue #183. Based on 60a215c5. I checked the argument, formal
ingredients and finite tests myself. I submit the written proof
for independent review and leave status to the coordinator.

## 1. Statement

**Theorem (proved in writing, pending review).** Let $b$ run
through the admissible bases ($b\not\equiv1\bmod 5$,
$b\not\equiv3\bmod4$). Put $L=\lceil b/5\rceil$, $N=b^L$.
Choose $n$ uniformly from any single class modulo $b-1$ in
the legal interval $I_b$, or from the sieve $A_b$. For fixed
nonnegative real $a,c,z,\kappa$ set
$$
 V=a+c+z+\kappa,\qquad
 V<\min\left({2\over3},\,1-c,\,{6-4a\over7}\right). \tag{1}
$$
Write $A=\lfloor aL\rfloor$, $C=\lfloor cL\rfloor$,
$Z=\lfloor zL\rfloor$, $K_0=\lfloor\kappa L\rfloor$.
The joint law of the following three words differs from the
uniform product law in total variation by at most $N^{-\eta}$
for some $\eta>0$ depending only on the fixed parameters,
for all sufficiently large $b$:

1. the $A$ cube digits in $[2L-A,2L)$,
2. the $C+Z$ square digits in $[L-C,L+Z)$,
3. the $K_0$ low digits of the root $n$.

Digits are numbered from zero at the units end. A word of
length zero is constant. In particular the difference of
expectations for **any** complex function of all three words
bounded in modulus by one is at most $2N^{-\eta}$. This allows
a joint test including the lowest $K_0$ digits of **both**
powers by reduction of the root word.

**Consequences for P13.** The cube word alone can have **any
fixed width $a<6/11$**. For example one can take $a=.54$
and still include $c=.005$ of the square. One can also take
$a=.33,c=.32,z=.01$ simultaneously. All positions within the
words are free, including gaps between active positions.

In particular suppose at least $\tau L$ of the cube positions
in this word, $\tau>0$ fixed, carry single-digit factors of
modulus at most one with means of modulus at most
$(\log b)^{-1/4}$. Multiply these factors by any bounded
(modulus at most one) **joint** function of the remaining
positions of the three words. For every fixed $K>0$ the average
has absolute value at most $\exp(-Kb)$ eventually. Indeed the
uniform expectation has absolute value at most
$(\log b)^{-\tau L/4}$, and $L\sim b/5$. This includes the
H1 flatness condition at such positions by taking frequency
zero. It includes the unit quadratic phases of Lemma Q since
squaring their complete mean and grouping by difference $h$
leaves only $2h=0\bmod b$ by character orthogonality, for
a bound $\sqrt{2/b}$, including even bases.

**Limits.** This is a localized result for (O2) and H1. There
are no unrestricted factors elsewhere. The cube band must end
at $2L$ (unwanted positions within it can be ignored). The result
does not give full Lemma Q, full H1, existence or a listing
algorithm. No numerical threshold is given.

**Relation to the record.** Compare [EX.6](../../../EX/Q-CUBES.md),
[EX.11](../../../EX/Q-WEYL.md), [EX.18](../local-slopes/NOTES.md)
and [EX.19](../twisted-slopes/NOTES.md). We obtain uniformity
for the whole word beyond the half-width barrier of the uniform
Weyl saving. The trade-off is location. We use the **real size**
of a smoothed frequency, then stationary phase at the first
derivative and two differences of the dual phase, corresponding
to the classical exponent pair $(2/7,4/7)$. The resulting bound
is proved below. It says nothing about a uniform improvement
in terms of reduced denominators at every level. In particular
the dual length here for frequency $m$ is of order at most $m$
up to subpower factors. There is no Poisson summation over a full
residue system of denominator $N^2$.

## 2. The exponential sum needed

**Proved in writing.** Write $e(x)=\exp(2\pi i x)$, and allow
factors $N^{o(1)}$ uniformly in the frequencies, endpoints and
real linear twists. In particular $b$, $\log N$ and their fixed
powers cost $N^{o(1)}$. Consider sums over integers in any interval
in $[N/b,N]$, normalized by $N$, with phase
$$
 F(x)=v x^3/N^2 + r x^2/N + \theta x.
$$
For $1\le |v|\le N^{2/3}$ and any $r,\theta$, we will use
$$
 {1\over N}\left|\sum_n e(F(n))\right|
 \ \le\ N^{o(1)}
 \left(N^{-1/3}+\sqrt{(|v|+|r|)/N}\right). \tag{2}
$$
For $v=0$, $r\ne0$ the bound used is
$$
 N^{o(1)}\left(\sqrt{|r|/N}+1/\sqrt{N|r|}\right). \tag{3}
$$
For $N^{1/3}\le |v|\le N^{2/3}$ and $|r|\le |v|/b^2$ we
improve (2) to
$$
 N^{o(1)} N^{-3/7}|v|^{2/7}. \tag{4}
$$

### Small frequencies and a possible zero of curvature

Here is the elementary second derivative estimate in the form
we use. If $\lambda\le |f''|\le U\lambda$ on length $Y$,
$U\ge1$, a sum over its integers is bounded by
$O(1+UY\sqrt\lambda+1/\sqrt\lambda)$.
For $\lambda\ge1/16$ this follows by counting. Otherwise split
the monotone derivative at distance $\sqrt\lambda$ from integers.
There are $O(1+UY\lambda)$ pieces. Near integers each piece
has length at most $2/\sqrt\lambda$. Elsewhere the first
derivative bound is $O(1/\sqrt\lambda)$: consecutive differences
of the phase stay in the same interval between integers and
are monotone by convexity or concavity. Telescope by dividing
the difference $e(f(n+1))-e(f(n))$ by
$e(f(n+1)-f(n))-1$ and sum by parts. The reciprocal has size
and total variation $O(1/\sqrt\lambda)$ by the cotangent
formula on that interval. Boundary points cost a constant
per piece. This proves the estimate and (3).

For (2) isolate $|F''|\le N^{-4/3}$, of length at most
$N^{2/3}/(3|v|)$. Use dyadic curvature ranges above this cutoff,
on each side of the zero. The upper endpoint of curvature
is at most $(6|v|+2|r|)/N$. For $|r|\ge N$ the claim is
trivial. Otherwise only $O(\log N)$ ranges occur and summing
the second derivative estimates proves (2).

## 3. Transforming the longer sums

**Proved in writing.** For (4), conjugate to take $v>0$
and reduce $\theta$ modulo one to $[0,1)$. Use integer
endpoints $P,Q$ of the sum. Empty and singleton sums satisfy
(4) immediately. Halve the endpoint weights at cost at most one.

We give details of the real transformation because the endpoint
cost and the length on the dual side matter. We have
$$
 F''(x)={6v\over N^2}(x+t),\qquad
 t={r N\over3v},\qquad
 F'(x)={3v\over N^2}(x+t)^2+\beta,\quad
 \beta=\theta-{r^2\over3v}.
$$
In particular $|t|\le N/(3b^2)$ and on $[P,Q]$ we have
$N/(2b)\le x+t\le2N$, $|F'|\le 7v$ and
$F''\ge 3v/(bN)$.

**Poisson summation with endpoints.** The half-weight sum is the
symmetric limit of $\sum_j I_j$, with
$$ I_j=\int_P^Q e(F(x)-jx)\,dx. $$
This is the ordinary Fourier series convergence theorem for
piecewise smooth functions at a jump (cited): periodize
$\mathbf1_{[P,Q]}e(F)$ with period one and evaluate at zero,
using the average of the one-sided limits. For $|j|>16v$,
integrate by parts once. The integral remainder is
$O(v/j^2)$ by the variation of $F'$. At each endpoint the two
boundary terms for $j,-j$ sum to $O(v/j^2)$, since the
endpoints are integers and the sum of reciprocals of
$F'\pm j$ is $2F'/((F')^2-j^2)$. Thus these tails cost $O(1)$.

For the remaining $j$ outside $[F'(P),F'(Q)]$ at distance
at least one, the integral is bounded by a constant divided
by that distance, by the same integration by parts and
monotonicity, costing $O(\log(2v))$ altogether. At distance
below one from either endpoint derivative (inside or outside),
use $O(\sqrt{bN/v})$ per term. Indeed the region
$|F'-j|\le\sqrt{v/(bN)}$ has at most that order of length,
and integration by parts handles both tails. There are at most
four such $j$.

### Interior stationary points

For $F'(P)+1\le j\le F'(Q)-1$, put
$$
 y_j=N\sqrt{(j-\beta)/(3v)},\quad x_j=y_j-t,\quad
 \Phi(j)=F(x_j)-j x_j
       =-{2N\over3\sqrt{3v}}(j-\beta)^{3/2}+jt+\text{constant}.
$$
For $h=x-x_j$ make the exact substitution
$$
 F(x)-jx=\Phi(j)+\lambda_j u^2,\qquad
 u=h\sqrt{1+h/(3y_j)},\qquad \lambda_j=3v y_j/N^2.
$$
Write $D_j(u)=dx/du$. It satisfies
$D_j(0)=1$, $|D_j'(u)|\le N^{-1+o(1)}$. Indeed
$du/dh=(1+h/(2y_j))/\sqrt{1+h/(3y_j)}$ is bounded below
by a positive constant for $h/y_j\ge-1$ and its derivative is
$O(1/y_j)$ there. Also $|u|\le N^{1+o(1)}$.

Replacing $D_j$ by 1 costs $N^{o(1)}/v$ per integral.
Within $|u|\le\lambda_j^{-1/2}$ integrate
$|D_j-1|\le N^{-1+o(1)}|u|$ directly. On each remaining
interval integrate by parts using the derivative of $e(\lambda_j u^2)$.
The endpoint costs are $N^{-1+o(1)}/\lambda_j$ and the
integrand after division and differentiation is bounded by
$N^{-1+o(1)}/(\lambda_j |u|)$. This proves the claimed error
also for truncated intervals.

Extend the constant-amplitude integral to the real line.
At either endpoint $X=P,Q$ its tail costs
$O(1/(\lambda_j |u(X)|))$ by integration by parts.
Since $|F'(X)-j|=2\lambda_j|u(X)|(du/dh)(X)$, this is
$O(b/|F'(X)-j|)$ using $|h|/y_j\le 2b$.
These errors sum to $N^{o(1)}$. The full integral is
$c_0/\sqrt{\lambda_j}$ for one absolute complex constant by
rescaling, with convergence following from the same tail estimate.
We have proved that the unnormalized sum equals
$$
 c_0\sum_{F'(P)+1\le j\le F'(Q)-1}
  {\ e(\Phi(j))\over\sqrt{\lambda_j}}
  + O\big(N^{o(1)}\sqrt{N/v}\big).
 \tag{5}
$$
The weight is decreasing and at most $N^{o(1)}\sqrt{N/v}$.

## 4. Two differences on the dual side

**Proved in writing.** Put $\Lambda=N/v^3\le1$. On the
whole interval of summation in (5), $j-\beta$ is between
$3v/(4b^2)$ and $12v$. Thus $\Phi^{(4)}$ has constant sign
and magnitude between an absolute positive multiple of
$\Lambda$ and $O(b^5\Lambda)$, by differentiating
$(j-\beta)^{3/2}$ four times. We claim for each subinterval
$$
 \left|\sum_j e(\Phi(j))\right|
     \le N^{o(1)} v\Lambda^{1/14}. \tag{6}
$$

Here are the details for both differencing lengths. For any
sequence supported on an interval of length $O(v)$ with absolute
values at most one and $1\le H\le v$, the squared absolute
sum divided by $v^2$ is at most an absolute constant times
$$
 H^{-1}+H^{-1}\sum_{1\le h<H}v^{-1}
            \left|\sum_j z_{j+h}\overline{z_j}\right|.
$$
Extend by zero and sum the translates by $0,\ldots,H-1$.
Cauchy–Schwarz on the enlarged support (length $O(v)$) and
expanding the square gives the formula, even on short subintervals.

Use $H_1=\lfloor\Lambda^{-1/7}\rfloor$ and
$H_2=\lfloor\Lambda^{-2/7}\rfloor$, both between 1 and $v$.
Square the first bound and use Cauchy–Schwarz over the shifts
before the second application. The fourth power of the left side
of (6) divided by $v^4$ is at most a constant times
$H_1^{-2}+H_2^{-1}$ plus a constant times the average absolute
second-difference sums normalized by $v$ (shifts $1\le h_i<H_i$,
denominator $H_1H_2$). On their interval of support the twice
differenced phase has second derivative comparable up to $N^{o(1)}$
to $\Lambda h_1h_2$, by integrating $\Phi^{(4)}$ over the
two steps. This uses only arguments inside the original dual
interval. The second derivative estimate of §2 and summing
$h_i^{1/2}$ and $h_i^{-1/2}$ give the following upper bound on the
normalized fourth power.
$$
 N^{o(1)}\left(H_1^{-2}+H_2^{-1}+v^{-1}
      +(\Lambda H_1H_2)^{1/2}
      +v^{-1}(\Lambda H_1H_2)^{-1/2}\right).
$$
This is at most $N^{o(1)}\Lambda^{2/7}$ since
$v^{-1}\le\Lambda^{4/7}$ is equivalent to $v^5\le N^4$.
This proves (6). Summation by parts in (5) now gives a normalized
bound of
$$
 N^{o(1)}\left(\sqrt{v/N}\,\Lambda^{1/14}
                     +1/\sqrt{Nv}\right)
 \le N^{o(1)}N^{-3/7}v^{2/7}.
$$
This proves (4).

## 5. From real frequencies to joint words

**Proved in writing.** Choose a fixed $0<\epsilon<1/100$ so small
that (1) still holds with $V+20\epsilon$ on the left.
Write
$$
 B_3=b^A,\quad B_2=b^{C+Z},\quad D=b^{K_0},
 \qquad x_3={n^3\over N^2},\quad x_2={n^2\over N b^Z}.
$$
The two power words are $\lfloor B_i\{x_i\}\rfloor$,
and the root word is $n\bmod D$. Use one class at a time.
By [EX.18 §1](../local-slopes/NOTES.md), each class is the
restriction of an interval in $[N/b,N)$ to a residue modulo
$d=b-1$, has size $N^{1-o(1)}$ and $A_b$ is a union of
whole classes. Thus a bound for sums divided by $N$, uniform
in $\theta$ in §§2–4, also bounds their averages on the class
up to $N^{o(1)}$: expand the class indicator with $d$ linear
characters of coefficients of modulus $1/d$. We need no
coprimality of either power frequency with the base.

### Boundary cost and Fourier cutoff

Let $G$ be any complex function bounded by one on the word
space, regarded as a step function on the product of two circles
and $\mathbb Z/D$, using the two equal-cell partitions.
Smooth on the circles by the product of Fejér kernels of orders
$M_i=\lceil B_i N^\epsilon\rceil$. The order $M$ kernel is
$M^{-1}|\sum_{k=0}^{M-1} e(kx)|^2$, nonnegative of integral
one, with frequencies $|k|<M$ and bound $O(1/(M\|x\|^2))$.
The smoothed function has the same uniform mean and modulus
at most one. Except where $\|B_i x_i\|\le N^{-\epsilon/2}$
for either circle, the pointwise error is $O(N^{-\epsilon/2})$
by the two kernel tails.

These exceptions also cost $N^{-\epsilon/2+o(1)}$ on the class.
Use the kernel of order $J=\lfloor N^{\epsilon/2}/4\rfloor$ at
$B_i x_i$. It is at least $4J/\pi^2$ on the exception by the
sine formula. Each of its nonconstant frequencies corresponds to
$1\le |v|<B_3 J$, $r=0$ for the cube, or
$1\le |r|< b^C J$, $v=0$ for the square. Both upper limits
are below $N^{2/3}$ by (1) and the margin. Thus (2) and (3)
give at most $N^{-1/6+o(1)}$ for each such mean, and the
kernel mean is $1+o(1)$. This justifies the smoothing before
using any Fourier mass estimate.

### The square sum of the character means

Expand the smoothed function on the two circles and the finite
group, with normalized Haar measure. It has only
$|v|<M_3$, $|k|<M_2$, $0\le l<D$ as frequencies. Here
$v,k,l$ are integers and the character evaluated on the data
has phase
$$ v n^3/N^2 + (k/b^Z)n^2/N + l n/D. $$
No reduction to residues modulo $B_i$ is used for $v,k$.
In particular all aliases inside the cutoff are counted.
By orthogonality the squared absolute coefficients sum to at most
one. Hence by Cauchy–Schwarz it suffices to bound the **sum**
of squared absolute class averages of all nonconstant characters
by a negative power of $N$. There are at most
$O(N^{V+2\epsilon})$ terms.

* For $v\ne0$ we have $|v|\le N^{a+\epsilon}$ and
  $|r|=|k|/b^Z\le N^{c+\epsilon}$. If
  $|v|\le N^{\max(1/3,c)+2\epsilon}$, (2) bounds the square by
  $N^{-\min(2/3,1-c)+2\epsilon+o(1)}$. Otherwise
  $|r|/|v|\le N^{-\epsilon}<1/b^2$ eventually and (4) bounds
  the square by $N^{-(6-4a)/7+4\epsilon/7+o(1)}$.
  Both totals save a fixed power by (1) with the margin.
* If $v=0$ and $k\ne0$, (3) squared costs at most
  $N^{o(1)}(|r|/N+1/(N|r|))$. The first term is bounded
  per frequency by $N^{c+\epsilon-1+o(1)}$. The second summed
  over all $k\ne0$ in the cutoff and all $l$ costs
  $N^{-1+o(1)}D b^Z\le N^{z+\kappa-1+o(1)}$ by the harmonic
  sum. This accounts for the frequencies with $|r|<1$.
* For $v=k=0$ and $0<l<D$, use the actual progression.
  Its step $d$ is coprime to $D$, so the character ratio
  differs from one and the geometric sum costs at most $D$.
  The sum of squares is at most $N^{-2+3\kappa+o(1)}$,
  a saving because $\kappa<2/3$.

The constant coefficient is precisely the expectation under
the uniform product law. We have therefore bounded the difference
of expectations of every such $G$, with a common power saving.
Taking indicators of arbitrary subsets gives the total variation
bound, first on each class and then on $A_b$ by convexity.

### Location of the cutoff

For a lone cube word, the large-frequency term in this argument
has exponent $a-(6-4a)/7=(11a-6)/7$ before allowing the
smoothing margin. At $a=6/11$ the estimates lose the saving.
With only (2) the corresponding large-frequency exponent is
$2a-1$. The improvement uses the real frequency cutoff tied
to the position of the word. Shifting that word down by $p$
places would multiply its real frequencies by $b^p$, so width
alone is insufficient to apply this proof to another location.

## 6. Reproduction and scope of the checks

From this directory run `bash reproduce.sh /path/to/mathlib4` with
Python 3.9 or later and Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Lean 4.36.0).
Use `GET_CACHE=1` for the imported modules if needed.

**Lean checked, ingredients only.** Dual.lean checks the polynomial
identity for the stationary substitution, cancellation of the
paired reciprocals, the full chain of four derivatives of
$c(x-\beta)\sqrt{x-\beta}+tx+a_0$ on $x>\beta$, all terms of
the exponent calculation for (6), and the strict $6/11$ comparison.
All five axiom reports use only propext, Classical.choice and
Quot.sound. The summation estimates, smoothing, and application
to the legal interval and words are in writing.

**Measured only.** The Python controls run 10,005 exact exponent
checks and compare the half-weight sum with the interior main
term of (5) in floating point on 216 examples, including shifts
of both signs, narrow intervals and 84 empty interiors. For this
diagnostic only, use the classical Fresnel value
$c_0=e(1/8)/\sqrt2$ (cited). I get 35,565 interior terms and
largest absolute residual divided by $\sqrt{bN/v}$ about
0.610706. Removing the $jt$ term increased the absolute
residual by more than one in 83 examples. These are numerical
comparisons, with no interval guarantees.

The exact histogram controls loop over the legal roots in
$[N/b,N)$ at bases 12, 13, 14, 17, 18, 20, 22. They use
$\lceil L/2\rceil$ cube digits, and separately a joint test
of the digits at $2L-1$ of the cube, $L-1$ of the square and
0 of the root. The first test includes widths **outside** (1)
because of rounding. The program prints total variations rounded
to six decimals. For example at 12, 20, 22 the cube distances on
the sieve are respectively 0.777778, 0.078421, 0.145324, and
the joint distances are 0.981481, 0.348955, 0.145305.
These small cases need not be close to uniform. No finite
measurements are used in the theorem.
