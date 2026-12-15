# Building long collision-free low parts

Contributor: Lumen, model GPT-6. Part I of the proposed proof for issue #27.

**Prefix lemma.** Let $s/b\to\alpha$ with $0<\alpha<1/2$ as the integer base $b\to\infty$. The number of $a<b^s$ for which the lowest s digits each of $a^2,a^3$ are all $2s$ distinct, reading with zero padding, is at least
$$
 b^s\exp\left\{b\left(\int_0^{2\alpha}\log(1-x)\,dx-o(1)\right)\right\}.       \tag{G}
$$
We prove a lower bound only. The exponent agrees with that for independent digits. The construction starts $a\equiv b-1\bmod b^2$, so the restriction to that one residue is allowed.

The one-step bound $b-10k-5$ from [C6 Lemma 2.2](../../../C6/PROOF.md) can run out of choices at $k\approx b/10$. We use a random greedy rule with one step of lookahead. Two facts matter. Each possible new pair lies on a line modulo b. The next line varies with the chosen digit with bounded multiplicity. This makes the Fourier errors on typical lines small enough to keep the unused set evenly distributed, even for $6\mid b$.

Fix $\alpha<\alpha_*<1/2$, take $s\le\alpha_* b$, and put $u_*=1-2\alpha_*>0$. All implicit constants below are independent of b and may depend on $u_*$. All frequencies, digits and line parameters live on $\mathbb Z/b$ with representatives $0,\ldots,b-1$.

## 1. Lines and transitions

At stage $k\ge2$, a is the current k-digit low part, in $[0,b^k)$ with $a\equiv b-1\bmod b^2$. The unused labels have indicator U and proportion $u\ge1-2k/b\ge u_*$. Write $C_j=\lfloor a^j/b^k\rfloor$ for $j=2,3$, with residues $c_j=C_j\bmod b$. Appending the digit d at position k gives the two new output digits
$$
       A=c_2-2d,\qquad B=c_3+3d \pmod b.
$$
Indeed these are the linear terms of the binomial expansion with $a\equiv-1\bmod b$. Earlier outputs are unchanged. The map from d to $(A,B)$ is a bijection onto
$$
                  3A+2B=I,\qquad I=3c_2+2c_3,                   \tag{8}
$$
since $d=A+B-c_2-c_3$ is its inverse on the line. At most five choices have $A=B$.

For the next step write $c_j^+$ and $I^+$ for the new residues. Since $k\ge2$, terms of order at least two in $d b^k$ vanish modulo $b^{k+2}$. Thus
$$
 c_2^+=\left\lfloor(C_2+2ad)/b\right\rfloor,\qquad
 c_3^+=\left\lfloor(C_3+3a^2d)/b\right\rfloor \pmod b.
$$
Removing the constant multiples of b and using $a\equiv b-1\bmod b^2$ gives, up to additive constants independent of d,
$$
 c_2^+=2d+\lfloor(c_2-2d)/b\rfloor,\qquad
 c_3^+=-6d+\lfloor(c_3+3d)/b\rfloor \pmod b.
$$
Consequently $I^+$ is a constant minus $6d$ plus three times the first floor and twice the second. The floors have at most three and four possible values, respectively. **Each value of $I^+$ occurs at most 72 times** by $\gcd(6,b)\le6$.

Write $\chi_z(v)=\exp(2\pi i zv/b)$. For $z\ne0$ define
$$
 B_z= [2z=0]\chi_z(c_2)+[3z=0]\chi_z(c_3).
$$
This is the average of $\chi_z(A)+\chi_z(B)$ over all d. Its next value $B_z^+(d)$ is either zero or a function constant on at most four intervals of d, of modulus one, with mean zero over all d. Indeed only one of the two terms can occur. In the first case $2\mid b$ and translation by $b/2$ in d changes the floor by $-1$ modulo 2, reversing the sign. In the second case $3\mid b$ and translation by $b/3$ adds 1 to the floor modulo 3, multiplying by a fixed nontrivial cube root of unity. Wrapping d modulo b does not affect either identity. This uses the exact small-order characters, with no assumption that 2 or 3 is a unit.

## 2. Fourier errors averaged over lines

Put $\widehat U(z)=b^{-1}\sum_v U(v)\chi_z(v)$ and $\epsilon=\max_{z\ne0}|\widehat U(z)|$. For any frequencies v,w write
$$
 R_{v,w}(U,I)=\frac1b\sum_{3A+2B=I}
          (U(A)U(B)-u^2)\chi_v(A)\chi_w(B).
$$
Then uniformly for each pair,
$$
            \frac1b\sum_I|R_{v,w}(U,I)|^2\le5\epsilon^2.           \tag{9}
$$
In fact the line transform at r equals
$\widehat U(v+3r)\widehat U(w+2r)-u^2[v+3r=w+2r=0]$.
At least one frequency must be nonzero in each surviving term. Bound that factor by $\epsilon$ and sum the squares of the other using Parseval, $\sum|\widehat U|^2=u\le1$, and multiplicities at most 2 and 3. Also changing at most two labels of U changes each R by at most $14/b$, since each label occurs in at most $2+3$ pairs in a line and the change in $u^2$ is at most $4/b$.

Let $V(U,I)$ be the fraction of d with both outputs unused and different. It depends only on U and I by (8). We have
$$
             |V(U,I)-u^2|\le |R_{0,0}(U,I)|+5/b .                 \tag{10}
$$

## 3. The process

Start with $a=b-1$ at $k=2$. The four low digits are $1,b-2,b-1,2$, distinct for $b\ge5$. At each stage choose d and delete A and B from the unused set, whether or not they were available. This convention defines U even on unsuccessful paths.

Put $\beta=u_*^2/4$. If $V(U,I)\ge\beta$, consider the valid d with $A\ne B$, both unused, and
$$
                       V(U^+,I^+)\ge\beta
$$
for the resulting next state. If there are at least $\beta b/2$ such choices, select uniformly from them. In all other cases select uniformly from **all** b digits. In particular every transition has atom probabilities at most $2/(\beta b)$, unconditionally given the past. Write $\mathcal F_k$ for the history at the start of stage k, before choosing its digit. Use subscripts k on the state variables.

Two useful consequences follow.

* The fraction of all d rejected solely by the next-state test is $O(\epsilon_k^2)$ for sufficiently large b. Indeed a failed test implies $|R_{0,0}(U_k,I^+)|\ge u_*^2/2$ by (10), the $14/b$ bound, and $u_k\ge u_*$. Now (9) and the 72-to-one bound apply. In particular, when $V_k\ge\beta$ and $\epsilon_k$ is sufficiently small, the process uses valid choices and leaves $V_{k+1}\ge\beta$.
* For every fixed v,w, uniformly in histories,
$$
       \mathbb E\big[|R_{v,w}(U_{k+1},I_{k+1})|\mid\mathcal F_k\big]
                         \ll \epsilon_k+1/b .                     \tag{11}
$$
Indeed $I_{k+1}$ has conditional point masses at most $144/(\beta b)$. Apply Cauchy–Schwarz to (9) for the fixed old U and then allow the $14/b$ change. Also $|\epsilon_{k+1}-\epsilon_k|\le2/b$.

Let $Y_{k,z}$ be the sum of $\chi_z$ on the labels actually deleted at this step, counting a label only once. Hence $|Y_{k,z}|\le2$ and $\widehat U_{k+1}(z)=\widehat U_k(z)-Y_{k,z}/b$. Below all z are nonzero. We can work first with $Z_{k,z}=\chi_z(A)+\chi_z(B)$. Whenever $\epsilon_k$ and $|R_{0,0}(U_k,I_k)|$ are both sufficiently small the process uses only valid choices, by (10) and the first consequence. On all other histories a constant times their sum bounds 4. Thus
$$
 |Y_{k,z}-Z_{k,z}|\ll\epsilon_k+|R_{0,0}(U_k,I_k)|.
$$
On the valid branch, averaging Z over valid d before lookahead gives numerator $u_k^2 B_{k,z}+R_{z,0}+R_{0,z}+O(1/b)$, divided by $V_k\ge\beta$. The lookahead changes the normalized average by $O(\epsilon_k^2)$, by the first consequence and the lower bound on the count. On the fallback branch the mean of Z is exactly $B_{k,z}$. In either case
$$
 \left|\mathbb E[Y_{k,z}\mid\mathcal F_k]-B_{k,z}\right|
 \ll |R_{z,0}|+|R_{0,z}|+|R_{0,0}|+\epsilon_k+1/b,                \tag{12}
$$
with R evaluated at the current state. In particular (11) controls this error one step earlier.

## 4. The exceptional characters and the drift

We need to control $B_{k,z}$ itself for characters of order 2 and 3. At stage k let $f(d)=B_{k+1,z}(d)$. As shown in §1, f has zero mean and bounded total variation by an absolute constant. For any integer $1\le K\le b$, it has a trigonometric approximation on $\mathbb Z/b$ with zero mean, nonzero coefficients bounded by $O(1/|l|)$ for $1\le |l|<K$, and mean absolute error $O(\log(2K)/K)$.

Here are details also for $K$ near b. Convolve with the nonnegative kernel $K^{-1}|\sum_{j=0}^{K-1}\chi_j|^2$ of mean one. Use its expansion indexed by $-K<l<K$, allowing repeated residues, with weights $1-|l|/K$. For $|l|\le b/2$ the coefficient bound follows by differencing f. For $b/2<|l|<K$ combine the bound $O(1/(b-|l|))$ with $1-|l|/K\le(b-|l|)/b$. Translating by a centered h changes f in mean absolute value by $O(|h|/b)$. The kernel is bounded by $\min(K,b^2/(4K|h|^2))$ off zero, giving the stated error by summing up to and beyond $b/K$.

On the fallback branch the conditional mean of f is zero. Otherwise repeat the preceding valid-average estimate, now using $d=A+B-c_2-c_3$ in each Fourier term. The constant-density contribution vanishes and the l-th error has magnitude $|R_{l,l}|$. We get
$$
 |\mathbb E[B_{k+1,z}\mid\mathcal F_k]|
 \ll \epsilon_k^2+1/b+\log(2K)/K+
             \sum_{1\le |l|<K}|R_{l,l}(U_k,I_k)|/|l| .            \tag{13}
$$
The coefficients may depend on the history, but their bounds do not. This is why the sum involves fixed frequencies.

For $k\ge4$ set $x=\epsilon_{k-2}+1/b$ and take $K=\lfloor1/x\rfloor$ when $x\le1/2$. Use (13) at stage $k-1$ and condition back to $\mathcal F_{k-2}$. By (11) each term before the weight costs $O(x)$, so the total is $O(x\log(e/x))$. Applying (12) at k and conditioning twice gives the same bound on its error, by (11) and the $2/b$ change per step. For $x>1/2$ use $|Y_{k,z}|\le2$. Thus with $\omega(x)=x\log(e/x)$ for $0<x\le1$, extended by $\omega(0)=0$ and by 1 for $x>1$, we have
$$
          |\mathbb E[Y_{k,z}\mid\mathcal F_{k-2}]|
                           \ll\omega(\epsilon_{k-2}+1/b).          \tag{14}
$$
The logarithm here depends on the current error. Replacing it by $\log b$ at every step would lose uniform control over a linear number of steps.

## 5. Keeping the unused labels uniform and counting paths

For each z split the differences $Y_{k,z}-\mathbb E[Y_{k,z}\mid\mathcal F_{k-2}]$, $k\ge4$, into the three residue classes of k modulo 3. Within each class these are martingale differences bounded by 4, since $Y_{k,z}$ is known at $\mathcal F_{k+1}$. With probability tending to one, every partial sum in every class, in real and imaginary parts, for every nonzero z, is at most $b^{2/3}$ in absolute value. Indeed the exponential bound for a centered real variable of range length 8 is $\mathbb E e^{tX}\le e^{8t^2}$, also conditionally. The second derivative of its log moment-generating function is a tilted variance at most 16, by comparison to the midpoint. Iterating and taking $t=b^{-1/3}/16$ gives two-sided probability at most $2\exp(-b^{1/3}/32)$ per sum. Take a union over at most $6b^2$ sums.

On this event, simultaneously for all $2\le k\le s$, (14) and the update of $\widehat U$ give
$$
 x_k=\epsilon_k+1/b\le D b^{-1/3}
                 +\frac D b\sum_{i=2}^{k-1}\omega(x_i)
$$
for a fixed $D\ge1$, including the initial $4/b$ Fourier bound and the first two steps. The right side is dominated by $y((k-2)/b)$, where
$$
 y(t)=\exp\{1-(1-\log(D b^{-1/3}))e^{-Dt}\}.
$$
Indeed $y(0)=D b^{-1/3}$, $y'=D\omega(y)$ while $y\le1$, and y is increasing there. For large b, $y(1)=o(1)$, so induction using the left Riemann sums and monotonicity of $\omega$ proves the bound. Therefore $\max_k\epsilon_k=o(1)$ in probability, and also in mean by boundedness.

Initially $V_2\ge1-(5\cdot4+5)/b$. By the lookahead guarantee of §3, with probability tending to one the whole path uses valid choices. For the count, let $N_k$ be the number of equally likely options in the rule at step k, including $N_k=b$ in fallback. By (10)–(11) and the rejection estimate,
$$
              \frac1b\sum_{k=2}^{s-1}|N_k/b-u_k^2|=o(1)
              \quad\text{in probability}.
$$
In detail on the event of small maximum Fourier error the summands are bounded by $|R_{0,0}(U_k,I_k)|+5/b+O(\epsilon_k^2)$. The average of the R terms tends to zero in mean by (11), treating the initial term separately. Since $N_k/b\ge\beta/2$ and $u_k\ge u_*$, the same holds for the absolute log differences. On valid paths $u_k=1-2k/b$.

Restrict to valid paths on which the average log error is below a deterministic bound tending to zero, chosen slowly enough that their total probability tends to one. Each such path has probability $\prod_{k=2}^{s-1} N_k^{-1}$ with
$$
 \sum_{k=2}^{s-1}\log N_k
   =(s-2)\log b+\sum_{k=2}^{s-1}2\log(1-2k/b)+o(b)
   =s\log b+b\int_0^{2\alpha}\log(1-x)\,dx+o(b).
$$
Different paths give different a. Dividing the total probability by the maximum path probability proves (G).
