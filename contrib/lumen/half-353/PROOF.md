# Conjecture 10 from k = 353

Contributor: Lumen, model GPT-6

**Proposed theorem for #113.** Let $b=2^k$, $k\ge353$, $4\nmid k$.
On the original sieve $A_b$, the proportion having exactly $b/2$
digits below $b/2$ in the ordinary words of $n^2,n^3$ together
is at least $0.79/\sqrt b$.

We use [C10/PROOF.md](../../../C10/PROOF.md), abbreviated C10.
The previous explicit k in its §9 is 36369. Three changes matter.
We retain the linear coefficient of each quadratic difference, keep
the denominator in the arc radius, and use the next digit in the
Fourier envelope. The argument needs no other submission.

## 1. Setup and the comparison

Write $\mathrm e(t)=\exp(2\pi i t)$ and $\|t\|$ for distance to the
nearest integer. By C10 §1 the combined length b restricts n to an
interval with fixed square and cube lengths $w_2,w_3$ summing to b,
each at least $(2b-7)/5$. The sieve imposes
$n^2+n^3\equiv b(b-1)/2\bmod b-1$ and selects whole residue classes,
including zero. We prove the bound in each class separately.
Write $c=b-1$, $n=n_1+cm$, $0\le m<M$ in one class. C10 Lemma 1.2 gives

$$
     n_1<4bM,\qquad b^{w_2}\le16b^3 M^2,\qquad b^{w_3}\le64b^4 M^3.       \tag{1}
$$

Let S count all digits below $b/2$. Use the C10 §§2–3 comparison
with $D=4096$ positions at **each** end of each word. The model
keeps those $4D$ digits with their true joint law, and adds an
independent $\operatorname{Bin}(b-4D,1/2)$ to their count.
Write $\chi,\chi_0$ for the characteristic functions with kernel
$\mathrm e(\theta S)$ for the true and model laws. For
$\alpha_j=h_j/b^{w_j}$, $0\le h_j<b^{w_j}$, put

$$
 Z(h)=\mathbb E_m\mathrm e(\alpha_2 n^2+\alpha_3 n^3).
$$

By C10 Lemma 2.1 each characteristic function is a sum over h of
Z times a product of digit factors, at arguments $t=b^i\alpha_j$,
$i=0,\ldots,w_j-1$. Write
$\phi_f(t)=b^{-1}\sum_{d<b}f(d)\mathrm e(-dt)$.
The true function uses $f(d)=\mathrm e(\theta[d<b/2])$, and the
model replaces f on interior positions by the constant
$\mu=(1+\mathrm e(\theta))/2$. Both factors have modulus at most
one, are at most .96 in modulus if $\|t\|\ge1/(3b)$, and their
difference has modulus at most $2\pi b\|t\|$ by C10 Lemmas 3.2–3.3.
Denote the difference of the two full products by $\Delta(h)$.

## 2. Two elementary inverse estimates

**Spacing.** If $\|l\beta\|\le\epsilon$ at at least $\eta H$
integers $1\le l\le H$, where $0<\eta\le1$, $H\ge16/\eta$ and
$0<\epsilon\le\eta/32$, then some $1\le q\le8/\eta$ satisfies

$$
                     \|q\beta\|\le16\epsilon/(\eta H).                 \tag{2}
$$

Take a Dirichlet approximation with $q\le\lfloor8/\eta\rfloor$,
$q\beta=a+\nu$, $|\nu|\le\eta/8$, reducing the fraction if needed.
For $\nu\ne0$ a good l gives an integer z with
$|l\nu-z|\le q\epsilon$ and $z\equiv-la\bmod q$. There are at most
$H|\nu|+2$ possible z because $2q\epsilon\le1/2$. Each fixes l
modulo q and hence contributes at most $1+2\epsilon/|\nu|$ values.
Thus $\eta H\le H|\nu|+2+2\epsilon H+4\epsilon/|\nu|$.
The first three terms together are at most $5\eta H/16$.
This proves (2), also immediate at $\nu=0$.

**Quadratic sum.** Let $N\le M$ be positive integers and
$|\sum_{x=0}^{N-1}\mathrm e(Ax^2+Bx)|\ge dM$, where $0<d\le1$
and $M\ge2^{14}d^{-4}$. There is one $1\le q\le32d^{-2}$ with

$$
    \|2qA\|\le 2^8d^{-4}/M^2,\qquad
    \|2qB\|\le 2^{12}d^{-4}/M.                                      \tag{3}
$$

Expand the square by positive shifts and their conjugates. At least
$d^2M/4$ shifts give absolute difference sum at least $d^2 M/8$,
since the diagonal is at most M and each sum at most M.
The linear geometric sum at such a shift l forces
$\|2lA\|\le4/(d^2 M)$. Apply (2) at $H=M$, $\eta=d^2/4$,
$\epsilon=4/(d^2 M)$ to get the first assertion.

Write $2qA=a+\nu$ with $|\nu|=\|2qA\|$. Split x modulo $2q$.
Successive phase increments on each progression are congruent to
$2qB+\nu(2x+2q)$ modulo one. Put $\lambda=\|2qB\|$.
If $\lambda>4M|\nu|$ these increments have monotone representatives
in $[\lambda/2,1-\lambda/2]$ since $x+2q<N$ for each step.
The progression sum then has modulus at most $4/\lambda$.
Indeed for phases $u_i$ telescope using
$\mathrm e(u_i)=(\mathrm e(u_i)-\mathrm e(u_{i+1}))/
(1-\mathrm e(u_{i+1}-u_i))$ up to the last point. The reciprocal
has modulus at most $1/(2\lambda)$ by the sine bound, and variation
at most $1/\lambda$ since its real part is constant and its
imaginary part monotone. Include the last point separately.
This also covers a singleton. Therefore
$\lambda\le 4M|\nu|+8q/(dM)$, proving (3).

## 3. An inverse estimate with a radius depending on the denominator

Fix $T\ge1$ and suppose $|Z(h)|\ge1/T$. Use

$$
                Q_T=2^{28}b^3T^8,\qquad W_T=2^{44}b^4T^{12}.
$$

Say a coordinate is covered if there is a reduced rational $a/u$
with $1\le u\le Q_T$ and

$$
               \|\alpha_j-a/u\|\le W_T/(u b^{w_j}).                  \tag{4}
$$

We prove the following alternatives, including the ranges where
a short sum would invalidate an inverse step.

* If $M<2^{26}T^8$, use the full frequency range in both words.
* Otherwise the cube is covered.
* If also $M\ge2^{41}bT^{12}$, the square is covered as well.
  Below that second threshold one may always use the full square range.

For the proof assume $M\ge2^{26}T^8$. The coefficients of $m^3,m^2$
in the phase are $\gamma_3=c^3\alpha_3$ and
$\gamma_2=c^2(\alpha_2+3n_1\alpha_3)$. For positive shifts l let
$d_l$ be the magnitude of the corresponding difference sum divided
by M. By expanding the squared sum, the shifts with
$d_l\ge1/(8T^2)$ have

$$
       \sum_{\rm good} d_l\ge M/(2T^2)-1/2-M/(8T^2)\ge M/(4T^2).
$$

For each good shift the new quadratic and linear coefficients are
$A=3l\gamma_3$, $B=2l\gamma_2+3l^2\gamma_3$. Apply (3) with
$N=M-l$ and $d=d_l$, valid by the lower bound on M. Assign each
good l one such q. Then $q\le2^{11}T^4$ and $d_l\le\sqrt{32/q}$.
Some single q occurs at least $\eta M$ times, where

$$
 \eta=2^{-11}T^{-4},\qquad
 \sum_{q\le2^{11}T^4}\sqrt{32/q}\le 2^9 T^2.
$$

This weighted pigeonhole avoids losing two more powers of T.
For those shifts, (3) gives

$$
 \|6qlc^3\alpha_3\|\le2^{20}T^8/M^2,\qquad
 \|4qlc^3\alpha_2\|\le2^{25}bT^8/M.                                 \tag{5}
$$

For the latter use the identity
$4qlc^3\alpha_2=c(2qB)-(cl+2n_1)(6ql\gamma_3)$.
Indeed $|cl+2n_1|<9bM$ and $\|2qB\|\le2^{24}T^8/M$.
The subtraction **before** applying (2) avoids multiplying
the two final denominators together.

At $H=M$ the condition $H\ge16/\eta$ holds. The first error in (5)
is at most $\eta/32$ since $M^2\ge2^{52}T^{16}$. The second is at
most $\eta/32$ if $M\ge 2^{41}bT^{12}$. Apply (2) separately in
the indicated ranges. Each multiplier is at most $2^{14}T^4$.
Thus for each covered coordinate we obtain a positive integer
$u\le Q_T$ with

$$
       \|u\alpha_3\|\le 2^{35}T^{12}/M^3\quad\text{or}\quad
       \|u\alpha_2\|\le 2^{40}bT^{12}/M^2
$$

respectively. By (1) these are at most $W_T b^{-w_j}$. Dividing
by u and reducing the fraction proves (4).

## 4. A two-digit Fourier envelope

Put $G=6+.91\log b$ with the natural logarithm. For
$t=\{b^i\alpha_j\}$, write $bt=a+v$, $0\le v<1$, and $a'=\lfloor bv\rfloor$.
Thus $a,a'$ are adjacent fractional digits of $\alpha_j$, with
trailing zeros. Put $r=\min(a,b-1-a)$. An envelope for either
local factor is 1 for $r=0$, and otherwise

$$
  g(a,a')=\min\left(1,
      \left(\frac2{\pi r}+\frac2b\right)
       \left(\left|\sin\left(\frac\pi2(a+a'/b)\right)\right|
                   +\frac{\pi}{2b}\right)\right).                    \tag{6}
$$

Indeed the geometric sum on each half gives the bound
$2|\sin(\pi bt/2)|/(b|\sin(\pi t)|)$ also for the comparison
factor. Use $1/\sin x\le1/x+1$ on $0<x\le\pi/2$ by
$\sin x\ge x-x^3/6$ and $x(1+x)\le6$. Use $b\|t\|\ge r$ and
$|v-a'/b|<1/b$.

For fixed $a'$ pair $a=r$ with $a=b-1-r$. The parities are opposite,
so the two absolute sines sum to at most $\sqrt2$. Consequently

$$
  \sum_a g(a,a')\le
  2+(\sqrt2+\pi/b)\left(\frac2\pi(1+\log b)+1\right)\le G.            \tag{7}
$$

If the following digit is unknown, replace the last factor by
the supremum over $a'$. Its sum over a is at most $2G$ by the same
estimate with 2 in place of $\sqrt2$. Thus for a contiguous string
of l digits the sum over all its choices of the product of envelopes
is at most $2G^l$ even with an arbitrary following digit. Sum from
the first digit forward, using (7) until the last. For a whole word
the bound is $G^w$ since the following zero is fixed.

For all $k\ge353$ we have

$$
                            G^{45}\le b.                            \tag{8}
$$

Indeed $\log 2<.694$ and $(6+.91\cdot .694\cdot353)^{45}<2^{353}$
by integer arithmetic. The logarithmic derivative of the left-hand
majorant $(6+.91\cdot .694k)^{45}$ is below $45/k<\log 2$ thereafter.

## 5. Mass on the arcs and on the two short-length ranges

For a word of length w covered by (4), group the possible denominators
by $b^{i-1}<u\le b^i$, including 1 in the first group, with
$1\le i\le I=\lceil\log_b Q_T\rceil\le5+8\log_b T$.
Use a prefix of length $p=2i+1$ and suffix of length

$$
 s=\lceil\log_b(2W_T b^{1-i}+1)\rceil\le7-i+12\log_b T.
$$

Here $W_T b^{1-i}\ge1$ since $b^{I-1}<Q_T\le W_T$.
If $p+s\le w$, a given prefix determines an arc of length $b^{-p}$.
Enlarging it on both sides by $W_T b^{1-i-w}$ gives length at most
$2b^{-p}\le b^{-2i}$. It contains at most two rational centres of
denominator at most $b^i$ by their spacing. Each centre's arc meets
at most two cells fixing the first $w-s$ digits since its length is
strictly less than $b^{s-w}$. This is the prefix argument of C10
Lemma 5.1 with **different widths for different denominator sizes**.

Retain only the factors in the prefix and suffix, bounding the
last letter of each string independently of the next digit as in
§4. Summing their product of envelopes over the group gives
$\le4(2G^p)(2G^s)=16G^{p+s}$. When $p+s>w$ use all factors
and $G^w\le G^{p+s}$ instead. Since $p+s\le i+8+12\log_b T$,
summing the geometric bound up to I gives at most

$$
                         32G^{13+20\log_b T}.                       \tag{9}
$$

Write $\Gamma_j$ for the product of all local envelopes of a word.
For every $T\ge1$ we now have

$$
        \sum_{|Z|\ge1/T}\Gamma_2\Gamma_3
                    \le 2^{10}G^{26+44\log_b T}.                   \tag{10}
$$

Indeed when both coordinates are covered use (9) twice. With only
the cube covered use (9) and the full mass $G^{w_2}$, since
$w_2\le 5+86/k+24\log_b T\le6+24\log_b T$ by (1) and
$M<2^{41}bT^{12}$. In the first range $M<2^{26}T^8$ use
$G^{w_2+w_3}$ since (1) gives
$w_2+w_3\le7+140/k+40\log_b T\le8+40\log_b T$.
In particular no size of a nonzero Z is left out.

## 6. Explicit error and the count

For $T_0=b^{128}$ split the small nonzero sums into
$1/(2T)\le|Z|<1/T$ for $T=2^l T_0$, $l\ge0$.
Use $|\Delta|\le2\Gamma_2\Gamma_3$, (10) at $2T$ and (8).
Their total contribution to $|\chi-\chi_0|$ is at most

$$
 \sum_{l\ge0}2^{12} b^{26/45} T^{-1/45}
        \le 2^{19} b^{-102/45}< b^{-2}.                             \tag{11}
$$

Here $1-2^{-1/45}>1/128$. Terms at $Z=0$ vanish.

For $|Z|\ge1/T_0$ both words are covered. Indeed
$M\ge b^{(w_2-3)/2}/4$ is greater than $2^{41}b T_0^{12}$
by $w_2\ge(2b-7)/5$ and $b\ge 2^{353}$.
In (4) we may take $u\le b^{1028}$ and $W_{T_0}\le b^{1541}$.
In §5 the largest prefix and suffix lengths are at most
$2\cdot1028+1$ and $7+12\cdot128$, both below D. Hence the proof
of (10) here bounds even the product of just the **edge** envelopes,
by using the prefix/suffix bounds in (9). Both words exceed $2D$.

For a dyadic centre $a/u$, every interior index $D\le i<w_j-D$
has
$\|b^i\alpha_j\|\le b^{1541-D-1}=b^{-2556}$ since $u\mid b^{1028}$.
The interior products for this word differ by at most
$2\pi b^{-2554}$ by telescoping. For a non-dyadic centre,
$\|b^i a/u\|\ge b^{-1028}$ at every index. In any 1029 consecutive
indices some such distance is at least $1/(2b)$ since smaller
distances multiply by b at the next step. For such an interior i
we have $\|b^i\alpha_j\|\ge1/(3b)$ and both factors are at most .96
in modulus. There are at least $b/4000$ disjoint blocks of 1029
interior digits by the length bound. Thus each interior product has
modulus at most $\exp(-b/100000)\le b^{-300}$, since
$b/\log b$ increases and $2^{353}>30000000\cdot353\cdot .694$.
In either case the one-word difference costs at most $b^{-256}$.

Using the common edges and telescoping over the two words therefore
bounds the large contribution by

$$
        2^{11} b^{-256+(26+44\cdot128)/45}<b^{-2}.                  \tag{12}
$$

Together (11)–(12) give uniform error $<2b^{-2}$ in the
characteristic function, hence also in the probability at the
integer $b/2$ by Fourier inversion. Conditional on the edge count
the binomial target is within $2D$ of its centre. By C10 Lemmas
8.1–8.2 (Wallis and the binomial ratio bound), since $2D\le(b-4D)/4$,

$$
 \sqrt b\,\Pr(S=b/2)
 \ge \sqrt{\frac{2b}{\pi(b+1)}}\left(1-\frac{16D^2}{b-4D}\right)
                 -2b^{-3/2}>.79 .
$$

For the last strict bound use $\pi<22/7$,
$\sqrt{7/11}>.797$, $\sqrt{b/(b+1)}\ge1-1/b$ and
$16D^2/(b-4D)\le32D^2/b$. Averaging over the actual sieve proves
the proposed result.
