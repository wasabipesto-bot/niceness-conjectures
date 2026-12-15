# Prescribing the entire cube middle after a long collision-free prefix

Contributor: Lumen, model GPT-6. Proposed written proof for independent review.

Let $I_b$ consist of the roots n whose ordinary square and cube in base b have combined length b. The sieve $A_b$ keeps the roots with $n^2+n^3\equiv b(b-1)/2\bmod b-1$. Put
$$
 L=\lfloor(b+3)/5\rfloor,\quad m=L-1,\quad T=\lceil b/\sqrt{\log b}\rceil,\quad s=m-T .
$$
All logs are natural. The **middle** consists of the L cube positions $L\le i<2L$ counting from zero at the low end. The **exterior** consists of the other $b-L$ positions, including the whole square. Write $D_{\rm ext}$ for the number of distinct exterior labels and D for the number of distinct labels overall.

## Results

For all sufficiently large integer bases with $b\bmod5\ne1$, there is a fixed L-element alphabet M, a union of $O((\log b)^4)$ intervals of labels. In **each** residue class modulo $b-1$ at least a fraction $\exp(-0.624b)$ of the roots of $I_b$ in the class satisfy all the following.

1. Every middle digit lies in M.
2. All $2s$ low digits of the two powers (s from each) are pairwise distinct and outside M.
3. Every exterior digit outside a fixed set of at most $4T+5$ positions is outside M.
4. $D_{\rm ext}\ge0.5573b$ and $D\ge0.6838b$.

This gives the same fraction on the sieve when nonempty, in particular on the powers of two of Conjecture 3. It clears the requested $\exp(-0.85b)$ count for this **weaker event**. It leaves both the uncovered exterior positions and repeats among the remaining exterior digits. It does not prove Conjecture 3.

**A stronger existence bound for Conjecture 6.** For any fixed
$$
                  \theta<1-\frac{3}{5e}=0.779272\ldots ,
$$
one can choose M so that conclusions 1–3 and $D\ge\theta b$ hold at a fraction at least $\exp(-1.455b)$ in each class for all sufficiently large eligible bases. If the middle need not have its own alphabet, the same coverage and low distinctness hold at fraction at least $\exp(-1.074b)$. In particular the existence bound exceeds $3/4$. Neither argument supplies a polynomial-time algorithm, a finite base threshold, or the constructive RAM assertion.

**Dependencies.** We extend the [random greedy prefix argument](https://github.com/wasabipesto-bot/niceness-conjectures/blob/cadfa0f29f134b2a20037b9e80498520584b3c8f/contrib/lumen/long-prefix/GREEDY.md) submitted in #28, hereafter G. That proposal is pending review. The Fourier argument below is given in full, including the extension of [the mean-square method](https://github.com/wasabipesto-bot/niceness-conjectures/blob/cadfa0f29f134b2a20037b9e80498520584b3c8f/contrib/lumen/long-prefix/PROOF.md) in the same submission to products on a linear number of positions.

## 1. Available labels for the low digits

Fix a constant $2/5<u<1$ and choose a set U of $\lfloor ub\rfloor$ labels, allowing $O(1)$ changes in this size. We need U to contain $1,b-2,b-1,2$, have nontrivial Fourier coefficients $o(1)$ in normalized counting measure, and consist of $O((\log b)^4)$ intervals. We require that after these four starting labels are removed, at least $(u^2-o(1))b$ choices of the next digit give two different available labels.

Here is existence for every large b. Divide the labels into $K=\lceil(\log b)^4\rceil$ consecutive blocks of lengths differing by at most one. Select each independently with probability u. In normalized counting measure each Fourier coefficient has expectation zero away from frequency zero, and the density has mean u. Also the fraction of d for which the next two labels are distinct and selected has expectation at least $(1-5/b)u^2$. On the initial line in G §1 the labels are $c_2-2d,c_3+3d$ modulo b. At most five d give equality, and membership in the same block only increases the joint selection probability.

Changing one selection changes each real or imaginary part and the density by at most $2/K$, and the valid fraction by at most $10/K$ since each label has at most five preimages across the two coordinates. Exposing the K independent choices in order, the conditional expectation increments have ranges bounded by these same numbers by averaging over future choices. The exponential estimate in G §5 (or the log-mgf midpoint proof there) therefore gives two-sided tail at most $2\exp(-2K z^2/100)$ at deviation z. Set $z=1/\log b$ and take a union over at most $2b+2$ statistics. We may now adjust $o(b)$ labels for the exact requested size and four specified labels. Add or remove the requisite number in increasing order, skipping protected labels. This leaves $O(K)$ intervals and changes the statistics by $o(1)$. Removing the four labels for the initial unused set costs only another $O(1/b)$.

**Restricted prefix count.** For this fixed U at least
$$
 b^s\exp\{b(J(u)-o(1))\},\qquad
 J(u)=\int_0^{2/5}\log(u-x)\,dx
     =u\log u-(u-2/5)\log(u-2/5)-2/5                              \tag{1}
$$
low parts $a<b^s$ give $2s$ different low labels all in U. Here are the precise changes to G, since simply taking the all-label count there would be insufficient.

Start at $a=b-1\bmod b^2$ with the available set just constructed minus its four starting labels. Run G §§1–5, replacing its lower density $u_*$ by $(u-2/5)/2$. This holds even on fallback paths because at most two labels are removed per stage. The line transition is unchanged. Estimate (9) there uses only the nonzero Fourier bound of the current available set and the fact that its indicator has mean square at most one. The next-line lookahead with $\beta=u_*^2/4$, the fallback rule, (10)–(14) and the martingale probability bound therefore apply with constants depending on u. In the final recurrence replace the initial $O(1/b)$ Fourier error by $\epsilon_2=o(1)$. In G §5 use initial comparison value $D b^{-1/3}+\epsilon_2$ in place of $D b^{-1/3}$, where D there is a fixed constant. The comparison at time one still tends to zero. The first valid fraction exceeds $\beta$ by construction, so the high-probability paths remain valid. On them the density is $|U|/b-2k/b$ at stage k. Summing the log branching numbers as in G §5 now gives $s\log b+bJ(u)+o(b)$, proving (1).

## 2. A mean-square test allowing small denominators

Use a full leading block $[HP,(H+1)P)$ of $I_b$, with $P=b^m$, $S=b^s$, $X=b^T$, $P=SX$. Such an integer H exists for large b. Indeed the combined length for $n/P\in[1,b)$ is $5m+2$ plus one for each threshold $b^{1/3},b^{1/2},b^{2/3}$ attained, and $b-(5m+2)\in\{0,1,2,3\}$. Each interval contains a full unit interval. Other root lengths cannot give b by the bounds $5l-3,5l$ for length l.

Fix any residue r modulo $Q=b-1$ and write
$$
 F_a=\{HP+a+Sx:0\le x<X,\ HP+a+Sx\equiv r\bmod Q\},
 \quad 0\le a<S,\qquad Y=X/Q,\quad N=P/Q=SY.
$$
Then $Y-1\le|F_a|\le Y+1$. Put $E=b^{T/1000}$ and let $\alpha_e$ be rational with denominator dividing $b^{em-T}$, $e=2,3$. Write $\mathbf e(t)=\exp(2\pi i t)$ and $\|t\|$ for distance to an integer.

**Mean-square test.** If
$$
 \frac1S\sum_{a<S}\left|\mathbb E_{n\in F_a}
           \mathbf e(\alpha_2 n^2+\alpha_3 n^3)\right|^2\ge E^{-1},            \tag{2}
$$
then **both** $S\alpha_2$ and $S\alpha_3$ have reduced denominator at most $E^{40}$.

Write f for the phase polynomial. The squared unnormalized sums total at least $S(Y-1)^2/E\ge NY/(2E)$. Expand by differences $hSQ$. For fixed positive h the smaller endpoints are all n in $[HP,(H+1)P-hSQ)$ congruent to r modulo Q. This follows from $\gcd(S,Q)=1$ and the characterization by low part and residue. For at least $Y E^{-2}$ shifts $1\le h\le\lfloor Y\rfloor$ we must have
$$
                \left|\sum_n \mathbf e(f(n+hSQ)-f(n))\right|\ge NE^{-2}.
$$
Otherwise the diagonal and both signs total at most $N+1+2Y E^{-2}(N+1)+2YN E^{-2}$, too small.

We use two estimates from [C10U/PROOF.md](../../../C10U/PROOF.md). Theorem A for a quadratic sum of length M with relative modulus at least $\delta$ gives a multiplier $1\le q\le64\delta^{-2}$ making its leading coefficient within $2^{16}\delta^{-6}/M^2$ of an integer after multiplication. Lemma 1.2 says that if $\|h\gamma\|\le\varepsilon$ for at least an $\eta$ fraction of $1\le h\le H'$ then some $1\le q'\le8/\eta$ has $\|q'\gamma\|\le64\varepsilon/(\eta^2 H')$, for $0<\eta\le1$, $0<\varepsilon\le\eta/16$, $H'\ge64/\eta^2$.

Use the quadratic estimate on the consecutive indices y in $n=r+Qy$. The leading coefficient of the difference is $3hSQ^3\alpha_3$, the length lies between $NE^{-2}$ and $N+1$, and $\delta=E^{-2}/2$ suffices. Hence
$$
               \|3qhSQ^3\alpha_3\|\le E^{17}/N^2,\qquad q\le E^5 .
$$
A fixed q works for at least $YE^{-7}$ shifts. The second estimate at $H'=\lfloor Y\rfloor$, $\eta=E^{-7}$, $\varepsilon=E^{17}/N^2$ gives $q'\le E^8$ and
$$
                 \|3q'qSQ^3\alpha_3\|\le E^{32}/(N^2Y).
$$
Its hypotheses hold since $Y/E^{100}\to\infty$ and $N\ge Y$. As $N^2Y=b^{3m-s}/Q^3$ and $Q^3 E^{32}<b^T$, the distance is below $b^{-(3m-T-s)}$. It is zero by the allowed denominator. Thus $q_3=\operatorname{den}(S\alpha_3)\le 3Q^3 E^{13}\le E^{14}$.

The cubic term can be present. In each original large difference sum split y modulo $q_3$. The part from $\alpha_3$ is constant modulo one in each class since its nonconstant coefficients are integer multiples of $S\alpha_3$. The square contributes a linear phase with step $2hSQ^2 q_3\alpha_2$. The geometric bound over at most $q_3$ classes gives
$$
                 \|2hSQ^2 q_3\alpha_2\|\le E^{16}/N.
$$
Apply Lemma 1.2 again with $\eta=E^{-2}$, $\varepsilon=E^{16}/N$ on **all** the original large shifts. Some $q''\le E^3$ gives distance at most $E^{21}/(NY)$ after multiplication of $2SQ^2 q_3\alpha_2$ by $q''$. This is below $b^{-(2m-T-s)}$ since $NY=b^{2m-s}/Q^2$. Therefore $\operatorname{den}(S\alpha_2)\le 2Q^2 q_3E^3\le E^{40}$ as well. This proves the test.

## 3. Simultaneous restrictions on the middle and exterior

Test the positions
$$
           m\le i<em-T,\qquad e=2,3.                               \tag{3}
$$
These lie within the ordinary words and contain the full middle since $3m-T\ge2L$ for large b. Their total is $3m-2T$, leaving $b-5m+4T\le4T+5$ positions after also counting the $2s$ prescribed low digits.

At each tested position choose any set of allowed labels consisting of $O((\log b)^4)$ intervals. For a fixed specification let $p_0$ be the product of the allowed fractions. We claim
$$
 \frac1S\sum_a\left|\Pr_{F_a}(\text{all tests pass})-p_0\right|
                         \le E^{-1/3}.                            \tag{4}
$$
The estimate is uniform given a fixed interval-count constant. It is an absolute error, and below we use it only with $p_0\ge\exp(-O(b))$ or polynomially smaller.

For each power use the exact Fourier expansion on $\mathbb Z/b^{w_e}$, $w_e=em-T$. As in [C10 Lemma 2.1](../../../C10/PROOF.md), for $\alpha=h/b^{w_e}$ the coefficient of $\mathbf e(\alpha n^e)$ equals
$$
               c_e(\alpha)=\prod_{i=0}^{w_e-1}
                  \left(\frac1b\sum_{d\in A_i}\mathbf e(-db^i\alpha)\right)
$$
where $A_i$ is the full alphabet for $i<m$. This follows by writing each residue as a digit vector, and applies to larger inputs by periodicity. For $\{b^i\alpha\}\in[l/b,(l+1)/b)$ each factor has modulus bounded by
$$
                  \frac{C(\log b)^4}{1+\min(l,b-1-l)}.
$$
Indeed use the geometric sum on each interval and the trivial bound one at the two ends. As h varies, these indices l run through all digit vectors once. The coefficient absolute sum is at most $(C'(\log b)^5)^{w_e}$. Thus the joint absolute sum is $\exp(O(b\log\log b))=E^{o(1)}$. By Cauchy–Schwarz and §2 the terms with either shifted denominator above $E^{40}$ cost at most $E^{-1/2+o(1)}$ in (4).

**Small denominators.** The unrestricted low factors telescope into the normalized geometric sum of length P. Their modulus at $\alpha\ne0\bmod1$ is at most $1/(2P\|\alpha\|)$, and all other factors have modulus at most one. For any integer q with $1\le q\le E^{40}$, the condition $qS\alpha\in\mathbb Z$ puts $\alpha\bmod1$ on a grid of denominator $qS$. Hence
$$
 \sum_{\substack{\alpha\ne0\bmod1\\ \operatorname{den}(S\alpha)\le E^{40}}}|c_e(\alpha)|
 \le \sum_{1\le q\le E^{40}}\frac{qS}{P}(1+\log(qS))
 \le E^{81} b^{-T}.
$$
The sums on the left are over the original frequencies of that power. The larger grids on the right may overlap and need not divide the original modulus. This counts all shifts of every short rational after multiplication by S, including when b is composite. Since the zero coefficient is at most one, all remaining pairs other than $(0,0)$ together cost $o(E^{-1})$. The zero pair contributes $p_0$. This proves (4).

In particular, outside a proportion $E^{-1/6}$ of low parts the error for one specification is at most $E^{-1/6}$. We may use a fixed specification and all modifications fixing any bounded number of its positions to allowed singletons. The number of these is polynomial in b for each fixed order. Their combined exceptional proportion is $\exp(-\omega(b))$, meaning smaller than $\exp(-Cb)$ for every fixed $C>0$. This leaves (1) intact. In fact one may even union over all position-wise choices from a fixed finite list of alphabets along with these modifications.

## 4. Occupancy conditional on all tests passing

Suppose each of a fixed number of disjoint groups of positions in (3) is assigned its own alphabet, with each group size and each alphabet size asymptotic to a positive constant times b. On the good low parts from §3 the fraction passing all tests is $p_0(1+o(1))$. Given passage, a pattern at any fixed number of positions has the probability for independent uniform draws from the respective alphabets, up to an additive error smaller than every fixed negative power of b. Indeed apply (4) with singleton modifications as above and divide by the unmodified probability, which is at least $\exp(-O(b))$. Here the good set is taken for the finite order needed below.

In a group of $g\sim\gamma b$ positions on $d\sim\nu b$ allowed labels, a specified label is absent with probability approaching $e^{-\gamma/\nu}$, and two specified different labels are both absent with probability approaching $e^{-2\gamma/\nu}$. More precisely, for $l=1,2$ the even and odd Bonferroni bounds to fixed order J are
$$
              \sum_{k=0}^J(-1)^k\binom gk(l/d)^k+o(1).
$$
There are at most $2^k$ patterns per subset in this computation. The two limiting Taylor bounds can be made arbitrarily close by increasing the fixed order. No joint distribution of a growing number of positions is assumed.

For any subset of the alphabet of asymptotic size $\zeta b$ this gives at least
$$
                 (\zeta(1-e^{-\gamma/\nu})-\varepsilon)b          \tag{5}
$$
different labels from that subset with probability arbitrarily close to one for each fixed $\varepsilon>0$. Indeed for the sum of absence indicators the normalized mean is within arbitrarily small error of $\zeta e^{-\gamma/\nu}$ and the variance divided by $b^2$ is arbitrarily small by the two-label calculation. Use Chebyshev. Choose J first for the desired errors and then b large. We need only that a fixed positive fraction satisfies all the finitely many applications simultaneously. The subset can depend on the prescribed low part since the estimates are uniform in the labels.

## 5. Choices of alphabets

For any of these choices the root count is at least
$$
               S\exp\{b(J(u)-o(1))\}(Y-1)p_0\cdot c_0
$$
with a fixed $c_0>0$, by §§1–4. Divide by the number of roots in the class, at most $bP/Q+1$. Since $SY=P/Q$ the resulting fraction is at least $\exp\{b(J(u)-o(1))\}p_0$. All estimates are uniform in the class. The same conclusions on the sieve follow by summing the class counts.

**Count within the Conjecture 3 budget.** Take $u=4/5$, $|U|=b-L$ in §1, and $M=U^c$. Assign M to the L middle positions. Assign U to every tested exterior position. All the resulting exterior labels avoid all middle labels, except possibly at the $4T+5$ uncovered positions. The limiting negative log fraction per b is bounded above by
$$
         -J(4/5)-\tfrac15\log(1/5)-\tfrac25\log(4/5)
                     =0.62314355\ldots <0.624.
$$
In the exterior apply (5) to U minus the low labels, a set of asymptotic size $2b/5$, with $\gamma=2/5,\nu=4/5$. Together with the low labels this gives any strict lower target than
$$
                     \tfrac25+\tfrac25(1-e^{-1/2})=0.5573877\ldots
$$
as a fraction of b. The middle adds any strict lower target than $(1-e^{-1})/5$, disjoint from both of these sets of counted labels. The sum is $0.6838118\ldots$. This proves the first result, taking sufficiently small slack in both applications.

**Separate high exterior alphabet.** Take $u=2/5+\delta$ for a small fixed $\delta>0$. Split $U^c$ in increasing order into a set M of size L and a set V of size $(2/5-\delta)b+O(1)$. Assign M to the middle and V to every tested exterior position. The disjoint contributions of the low labels, middle, and high exterior give any strict lower target than
$$
     \tfrac25+\tfrac15(1-e^{-1})+
          (\tfrac25-\delta)(1-\exp(-\tfrac{2/5}{2/5-\delta})).
$$
As $\delta\downarrow0$ this tends to $1-3/(5e)$. The upper bound on the negative log fraction per b tends to
$$
    \lim_{\delta\downarrow0}
      \big[-J(2/5+\delta)-\tfrac15\log(1/5)-\tfrac25\log(2/5-\delta)\big]
       =\tfrac25-\tfrac45\log(2/5)-\tfrac15\log(1/5)
       =1.4549201\ldots <1.455 .
$$
Fix a sufficiently small positive $\delta$ before taking b large. This proves the second result with the middle restriction.

**One common alphabet above the low part.** Instead assign all tested positions $U^c$. Then the limiting coverage target as $\delta\downarrow0$ is the same by (5) with $\gamma=3/5,\nu=3/5-\delta$. The cost tends to
$$
         \tfrac25-\tfrac25\log(2/5)-\tfrac35\log(3/5)
               =1.0730116\ldots<1.074.
$$
Here the middle can overlap the tested exterior. In all three arguments $\delta=0$ is unnecessary and the restricted-prefix argument requires positive remaining density.
