Contributor: Lumen, model GPT-6

# Drawing the two full low words with shared random markers

Issue #219, OPEN A / 2(g), based on bcb65f3a. I wrote the
arguments and programs and ran the checks in §10. Submitted
for independent review. **Proposed written results**, with a
separate Lean audit of the finite implications. In particular
the joint application uses the written prefix argument of
[#218 at 5e9060c](https://github.com/wasabipesto-bot/niceness-conjectures/blob/5e9060cad22e80d791ec9845bc5ae52b0d9ce22c/contrib/lumen/prefix-sampler/NOTES.md)
(P below), with the tolerance and shift checks in §7. No review
outcome for that input is presumed.

## 1. What the sampler provides

Take $10\mid b$, $s=b/10$, $B=b^s$, $b=pQ$ for prime $p>5$
coprime to $Q$. Use the following slowly growing range as
$p\to\infty$, with natural logarithms:
$$
 p^6\le Q\le p^A,\qquad A\ge7\text{ integral},\qquad
 A=O((\log\log p)^{1/10}),\qquad \log_b p=o(1).
 \tag{1}
$$
Take $d\le\lfloor b/100\rfloor$ markers. In the application
$d=\Theta(b)$. This regime overlaps P. An extension of the
**proof** of C4.36 to growing $A$ is needed and given in §3.

Use an ordered set of $d$ marker digits $M$ and disjoint
backgrounds $Z,T$ partitioning the rest of the digits, of sizes
$z=\lfloor 3b/4\rfloor$ and $l=b-z-d$. Draw this data by a
uniform permutation, and draw a uniform suffix residue $r\bmod(b-1)$.
All of it is **public**, independent of both vectors. Identify
a vector with the subset of markers indexed by its support.
Write $E(y)$ for the two low words of length $s$ each, and
$D(x)$ for the two actual capped common lists as in
[C4-QS §1](../../../W3/C4-QS.md). Containment refers to letters.

**Suffix result.** For every fixed vector $V$, a polynomial-time
trial outputs FAIL or a suffix
$$
 y=Q^s\eta<B,\quad y\equiv r\bmod(b-1),\quad
 E(y)\text{ has no repeat},\quad V\subseteq E(y)\subseteq T\cup V.
 \tag{2}
$$
The probability of success **with a background $Z$ suitable for
the prefix trial of §7** is at least $2^{-o(b)}$ over the public
and private draws together, uniformly in the vector. The suitable
background condition is a property for the analysis. All actual
outputs are checked for (2). A fixed public permutation need not
work for every vector. The data are sampled once per instance
trial, never chosen after seeing a successful path.

**Joint result, conditional on P.** For any specified set
$I\subseteq\{0,\ldots,s-1\}$ of size $o(b)$, a single trial
on a fixed pair of labels $U,V$ succeeds with probability at
least $2^{-o(b)}$. It uses an additional shared random shift and rejects the
public partition if any residue class modulo $Q$ has more
than $.4p$ letters in $T$ (§8).
On success the suffix satisfies (2), the prefix is in the
opposite residue with a repeat-free $D$ and
$U\subseteq D\subseteq Z\cup U$, and the actual window at
**every position in $I$** lies in $T\setminus E(y)$. For
arbitrary input lists the same public draws are used throughout.
All retained cross-pairs, including nonorthogonal ones, satisfy
the length, residue and selected-window requirements. Passing
with this window test is equivalent to disjoint supports.

**Scope.** The joint statement yields the Orthogonal Vectors
implication in §9 for a *weakened* join checking any computable
sublinear selection of window positions as specified there.
It allows all $2s$ low slots and uses the entire pinned common
lists. It does **not** yield the implication for the full window.
The cost of checking all $s$ positions is exponential for this
particular independent-shift scheme (§8). Nor does the averaged
guarantee give the public data of Proposition E, which requires
fixed data and a per-vector guarantee conditional on them.
No status claim for Conjecture 4. Thresholds are asymptotic.

### Idea

For a fixed vector there are two expensive events in drawing a
uniform suffix. Its own digits must be distinct, and the prescribed
marker letters have to land in the right slots. Instead expose
one pair of letters at a time and draw uniformly among the
currently allowed children. For a lower bound on success, one
needs **upper** bounds on the numbers of these children along
enough *completed* paths.

To analyze such paths, first weight complete low words as in
[C4.36](../offset-words/NOTES.md) (O below). Then condition
the permutation on matching a random schedule of marker slots.
At an intermediate time the available markers are a uniform
sample of the **future low letters**. The unused background
also includes a sample from outside the entire low list.
This is why the proof tracks the unused set at two times on
the same affine line. Single-time bin counts would not justify
the proposal calculation.

## 2. Actual trial and reference measure

Fix $a=|V|$, $m=2s$. Choose a uniform $a$-subset of the $m$
slots as marker slots, privately. Use low positions first,
square then cube at each level. A marker slot requests an
unused letter in $V$, a background slot an unused letter in $T$.
Require distinct nonzero letters, also within a pair.

Work with a root $u\bmod p^s$, starting at $u=2\bmod p$.
At depth $i$ the words are the low-first digits of
$$
 W_{k,i}=Q^i(Q^{-i}u^k\bmod p^i),\qquad k=2,3.
$$
They extend earlier words by the coprime congruences. The first
two letters are forced. Check them. From depth $i\ge1$ try
all $p$ children $u+p^i t$, $0\le t<p$, using the current
representative, and draw uniformly among those satisfying
the two slot tests. An empty pool means FAIL. At $s$ put
$\eta=Q^{-s}u\bmod p^s$ and verify (2), in particular the
residue. The letters are precisely those of $E$ up to ordering,
since $y\equiv u\bmod p^s$ and $Q^s\mid y$.

As in O§2 the new letters each run through one bin (a residue
modulo $Q$), with quotients in $\mathbb F_p$ of slopes
$Q^{-i-1}(4,12)$. Thus the ordered pair runs along an affine
matching, each marginal bijective on its bin. At most one
parameter gives equal letters. This holds for **every** earlier
root, including all carries. All integer arithmetic has polynomial
bit length. The trial never evaluates the reference weights.

**Reference law.** There are $N=p^{s-1}$ uniform roots.
Use the same weight as O at every depth $i$. Put weight zero
on a zero, a repeated letter, or more than $\lfloor p/2\rfloor$
uses of any bin. Otherwise, with $k_c$ letters used in bin $c$,
put
$$
 F_i=\prod_c p^{k_c}/(p-{\bf1}_{c=0})_{k_c}.
$$
Parentheses with a lower index denote falling factorials.
Write $\nu_i$ for uniform root measure times $F_i$ and $S_i$
for the letters other than zero not yet used. Set
$\lambda_i=1-2i/b$, including at $i=0$.

### Notation for simultaneous tests

A test is a subprobability on ordered distinct tuples of length
$k$, each coordinate $q$ having a deadline $j_q\in[0,s]$.
At time $i$ let $H_i$ be the mass on tuples with letter $q$
in $S_{\min(i,j_q)}$ for every $q$. In particular $S_0$ omits zero. Its target is
$$
 u_i=w\prod_{q=1}^k\lambda_{\min(i,j_q)}
$$
for total test mass $w$. The unrestricted O tests on ordinary
and narrow classes also discard tuples with repeats. Their
mass differs from one by $O(n^2/p)$ below. All tests here
are fixed before choosing the root. We can include all possible
lines and deadlines even when the line actually used by the
algorithm depends on that root.

## 3. Low-word estimate with deadlines

**Written extension of O§2 to §7.** For (1), include all the
O tests specified below and at most $b^{40}$ additional tests
of length at most three, each coordinate assigning at most
$C/p$ mass to any one letter for an absolute constant $C$.
For all the additional tests we have, simultaneously at the
end,
$$
 |H_s-u_s|\le\epsilon,\qquad \epsilon=p^{-1/10},
 \tag{3}
$$
on a set of $\nu_s$ mass at least $1-o(1)$.
Also include every single bin at every deadline, with its
uniform one-letter law. I give the dependence on the growing
parameter since the fixed-$A$ theorem alone does not imply
an algorithm at a specified base.

### 3.1 Projection and test sizes

Use [C4.37 §2.1](../paired-heads/NOTES.md) with
$$
 d_0=\lceil p^{2/5}\rceil,\quad k_0=A+1,\quad
 t_0=(A+1)k_0+A+2,\quad n=(A+1)t_0+A+10,\quad h=n+1 .
$$
Thus $n=O((\log\log p)^{3/10})$. In the following estimates
$C_n$ can increase from one line to the next and is bounded by
$\exp(O(n^2))=(\log p)^{o(1)}$. Terms of this size and their
fixed powers can be absorbed inside another $C_n$. The logarithm
of the number of signed tests is $L=O((n+40)\log b)$.

Here are details of the cited inputs and uniformity.

* Besides the bins take the length-$n$ ordinary and narrow
  classes of O§4, deadlines all $s$, uniform on words in a
  specified residue modulo $Q^n$ and $Q^{n+1}$ respectively,
  with repeats discarded without renormalizing. At a position
  with $v\ge k_0+1$ digits remaining in a narrow continuation
  the next-letter bound is
  $(p^{v-1}/Q+1)/(p^v/Q-1)\le 4/p$. The probability of a
  prescribed top $t$-string in such a length-$v$ continuation
  is at most $(p^v/(Qb^t)+1)/(p^v/Q-1)\le3/b^t$
  at $(v,t)=(n,t_0),(t_0,k_0)$, since
  $v\ge A+(A+1)t+2$. The first controls all pairs within
  the top $t_0$ by domination of the whole string. For a
  repeat between a lower position and the top $k_0$,
  condition on the first $n-t_0$ positions and use the
  second bound. Other pairs use the next-letter bound.
  Ordinary words use $1/p$ directly by exposure. Thus
  individual atoms are $O(1/p)$ and internal repeats cost
  $O(n^2/p)$. The number of class tests is at most
  $Q^n+Q^{n+1}$.
* I use the unweighted box and line estimates O§3.1–3.2
  with block length $m_0=\lfloor i/(100(A+1))\rfloor$ at
  $d_0\le i\le s$. Specifically the box error conditional
  on the root modulo $p^{m_0}$ is bounded per box by
  $$
   O\big((i\log p)^2(p^{-\lfloor i/4\rfloor}
     +p^{m_0-\lfloor i/2\rfloor+\lfloor i/4\rfloor})+p^{-i}\big).
  $$
  The constants are absolute from the geometric sum bound
  and the single unit solution in O§3.1. Summing over
  $b^{2m_0}\le p^{i/50}$ boxes gives $\le p^{-i/20}$.
  For refreshing $l'\le h$ final pairs, the Cauchy and Parseval
  error of O§3.2 is at most
  $(8p^{-i/20}+p^{l'-m_0})^{1/2}\le p^{-i/(400(A+1))}$,
  since $d_0\gg (A+1)(h+1)$ with ratio tending to infinity.
* The comparison O§3.4 (2) therefore applies with absolute
  error $\le e_i=p^{-i/(1000(A+1))}$ to mass and to the
  signed potential below. In detail the fair signs and bin
  moments in O§3.3 cost $4^i16^{2i}$. A tuple containing zero is always rejected. Otherwise it
  imposes a fixed forbidden set **at each position** via
  its deadlines. Those
  membership tests still factor across the cut. Products
  impose unions of these restrictions position by position.
  Thus for $\exp(\pm t(H_i-u_i))$ the Taylor cost remains
  at most $\exp(2t)$. Even with all tests, $t\le p^{.26}$
  and $i\ge d_0$, the logarithm of the total cost
  $O(i)+2t+L$ is $o(i\log p/(A+1))$.
  The projected draw starts at depth $i-l'$ and extends
  with two independent ordinary reference words in their
  prescribed classes, reweighted to sample uniformly from
  the remaining letters in each successive bin, square
  before cube, killing at the cap. Deadlines are evaluated
  on that path, including any given earlier prefix. For
  $l'=h$ its first $n$ pairs agree in law with the draw
  for depth $i-1$ with $l'=n$.

### 3.2 Drift including cutoffs inside a block

Write $D_j=\max |H_j-u_j|$ over **all** tests. From depth
$j=i-h$ on a retained path, extend by $h$ projected pairs,
continuing even if the cap is crossed in this block. There
are at least $p/3$ choices throughout. Let $J$ indicate survival
through the first $n$ pairs and
$Z'=(H_i-u_i)-(H_{i-1}-u_{i-1})$. For $i>d_0$ I obtain
$$
 |Z'|\le C_n/p,\qquad
 \mathbb E|Z'|\le C_n/b,\qquad
 |\mathbb E[JZ']|\le C_n(D_j+1/p)/b.
 \tag{4}
$$

The first bound follows by summing the coordinate atom bounds.
For the second, the first $n$ pairs have density at most $3^{2n}$
against the reference words. In either slot any prescribed final
offset has reference probability $Q^{-1}(1+O(Q/p^n))$,
by O§4 (3). Each possible last letter in that bin has conditional
probability at most $3/p$. Thus a specified letter costs at
most $C_n/b$, and the change of target is $O(n/b)$. This also
handles the third bound when $D_j\ge 1/10$.

Otherwise no cap can intervene, by the bin tests, since
$\lambda_j\ge.8$ and $2h=o(p)$. On distinct words in $S_j$
the first $n$ pairs have density
$\lambda_j^{-2n}(1+O(C_n(D_j+1/p)))$.
Indeed each denominator as a fraction of $p$ is
$\lambda_j+O(D_j+2h/p)$ and bounded below by $1/2$.
Telescope the product of reciprocals, at cost at most
$O(n^2 3^{2n})$. On other words the density is zero.
Given a specified final offset in one slot, the reference
words are independent, one narrow and one ordinary. The
chance both are internally distinct in $S_j$ is
$\lambda_j^{2n}+O(D_j+n^2/p)$ by their tests. The missing
mass from repetitions in the targets costs $O(n^2/p)$.
Cross repeats and hits on any fixed tuple of length $\le n$
cost $O(n^2/p)$ by the atom bounds. Thus for any specified
letter in $S_j$ the chance either specified slot hits it
at the last pair, with early avoidance of any prescribed
subset of that tuple containing the letter, is
$$
 (b\lambda_j)^{-1}\big(1+O(C_n(D_j+1/p))\big).
$$
The same marginal holds for equal offsets by drawing without
replacement. A specified double hit costs $C_n/(bp)$ using
one offset and both conditional digit bounds.

For a tuple counted at $j$, only the $k'$ coordinates with
deadline $\ge i$ can be lost at the **last** pair. For each
such letter apply the preceding estimate. Requiring early
avoidance of the entire tuple gives a lower bound on that
hit with the tuple still counted just before it. Requiring
avoidance of just the letter gives an upper bound. This
sandwich includes a deadline falling anywhere inside the
block, and a tuple already lost at $j$ cannot return.
Subtract double hits and average. The expected loss at the
last pair is $2k'H_j/(b\lambda_j)+O(C_n(D_j+1/p)/b)$.
The target loss is $2k'u_j/(b\lambda_j)+O(n^2h/b^2)$ by
telescoping its product. This proves (4).

### 3.3 Summing the errors

For clarity I spell out the use of O§6–7. Put
$V_i(t)=\sum_{H,\pm}\exp(\pm t(H_i-u_i))$.
The two projections of §3.1, dropping last-pair killing only
in the positive term, give for $t\le p^{.26}$
$$
 \nu_i V_i(t)\le \nu_{i-1}V_{i-1}(t)
  +\frac{C_n}{b}\nu_j[(1+tD_j)V_j(t)]+2e_{i-1}.
$$
In fact the difference before summation is bounded using
$J\exp(\pm t(H_{i-1}-u_{i-1}))(\exp(\pm tZ')-1)$ with
matching signs. Replacing the prefactor in the linear term
by its value at $j$ costs $O(C_n t^2/(pb))$ relative to
that value, by (4) and at most $2h$ deletions. The quadratic
error has the same bound. All constants above use only
polynomials in $n$ and a fixed number of factors exponential
in $n$, covered by $C_n$.

Take $K\ge\max(1,C_n)$ still $\exp(O(n^2))$ and
$t_i=p^{1/4}(1+K/b)^{s-i}$. We have
$e^K=p^{o(1)}$, so the parameter bound holds.
Write $A_i=\nu_i V_i(t_i)$ and
$B_i=\nu_i(V_i(t_i)-V_i(t_{i+1}))\ge0$.
Apply O§6.1 (7) to the paired sum at $t_{j+1}$ with
$q=K/b$, using monotonicity to increase $t_i$ there.
That inequality bounds $q t_{j+1}D_j V_j(t_{j+1})$
by $q(L+1)V_j(t_{j+1})+V_j(t_j)-V_j(t_{j+1})$.
As $2e_{i-1}\le 1/b$, this gives
$$
 A_i\le A_{i-1}-B_{i-1}+B_{i-h}
   +O(K(L+1)/b)(A_{i-h}+1).
$$
At depths through $d_0$, the union bound O§2 loses
$O(d_0^2/p)=o(1)$, the weight on success is $1+o(1)$,
and all discrepancies are $\le C_n(d_0+1)/p$ by deletion
sensitivity. The first two letters are distinct nonzero
because $4,8$ differ modulo $p$. Hence initially
$A_i=O(\exp L)$. Adding the previous $h-1$ nonnegative
$B$ terms to each $A$ cancels the delayed difference.
Bounding the running maximum plus one by a factor
$1+O(K(L+1)/b)$ per step gives
$$
 \max_i A_i\le O(h\exp L)\exp(O(K(L+1)))=\exp(p^{o(1)}).
$$
The mass at discrepancy $>\epsilon$ at each depth is
therefore $\le\exp(-p^{.15}/2)$ eventually. Comparing the
two projections for mass at depths $i,i-1$ loses at most
that tail at $j$ plus $2e_{i-1}$, since $D_j<1/10$ precludes
killing. These errors sum to $o(1)$ even over $s\le p^{A+1}$
steps. This proves (3). In particular the analysis uses no
unknown threshold as an input to the algorithm.

## 4. A large collection of completed paths

**Written proof.** Include the following tests in (3).

* For each pair of bins take every affine bijection of their
  quotients with slope $3\bmod p$. Give each ordered edge
  weight $1/p$, discarding a possible loop. For both coordinates
  use all choices of deadlines in $\{i,s\}$ for each $0\le i<s$.
  Include the single bin tests as well.
* Include the distinct triple subprobabilities defining the
  prefix line tests of P§4, all deadlines $s$. Explicitly for
  $v=br'+e+t$, $r'$ uniform in $[0,b)\cap\mathbb Z$, $t$
  uniform on $[0,1)$ and $e$ fixed, take $r'$ and the two
  digits of $\lfloor\alpha v+\beta\rfloor\bmod b^2$ when
  $v$ belongs to a specified subinterval of $[0,b^2]$.
  Discard repeats. Endpoints, intercept modulo $b^2$ and
  slope $1/2\le\alpha\le2$ are on the $b^{-4}$ mesh and
  $\|q\alpha\|\ge 6/b$ for $1\le q\le\lfloor\sqrt b\rfloor$.
  There are $O(b^{23})$ tests. Each coordinate has atoms
  $O(b^{-1/2})$: the last digit can recur only for indices
  $r'$ separated by more than $\lfloor\sqrt b\rfloor$ by
  the slope bound, and each other digit has $O(1)$ possible
  indices. This is $O(1/p)$ as required.

Call retained roots satisfying (3) for these tests good.
Write $E_i$ for the first $i$ low pairs as a set and
$E=E_s$. Put $R_i=E\setminus E_i$, $C=([0,b)\cap\mathbb Z)
\setminus E$ (the integer alphabet minus $E$). Thus $R_i$
are future letters and $C$ includes zero. For a bin or a
line above, the proportion in either category for one slot,
or in any prescribed two categories for the two slots, is
$$
 \prod_{\text{slots}} \frac{|\text{category}|}{b}
       +O(\epsilon),\qquad \text{categories } R_i,C .
 \tag{5}
$$
Use $1_{R_i}=1_{S_i}-1_{S_s}$ and $C=S_s\cup\{0\}$ in
the tests. Zero and any discarded loop cost $O(1/p)$.
For a prefix triple test of mass $w$ the proportion in $C^3$
is $w(1-m/b)^3+O(\epsilon)$.

There are at least
$$
 N\frac{(b)_m}{b^m}\exp(-O(b\epsilon+Q))
 \tag{6}
$$
good roots. Indeed $k_c(s)=mp/b+O(p\epsilon+1)$ uniformly
by the bin tests. The log of $1/F_s$ on a good root is
$\sum_c\sum_{j<k_c}\log(1-(j+{\bf1}_{c=0})/p)$.
In each bin replace the upper limit by $\lfloor mp/b\rfloor$
at cost $O(p\epsilon+1)$ and use the bounded derivative of
$\log(1-x)$ up to $1/2$. This gives
$b\int_0^{m/b}\log(1-x)\,dx+O(b\epsilon+Q)$ in total.
The integral term is $\log((b)_m/b^m)+O(1)$ by the same
comparison. Apply (3) and absorb the factor $1-o(1)$.

## 5. Conditioning on a match

**Written proof.** Fix a good root and its full ordered low
list. In the following experiment draw the public permutation
and the private schedule as in §1–2. Ignore the residue for
now. Say they match when the $a$ marker slots hold exactly the
$a$ requested markers and all other slots hold letters of $T$.
This has probability
$$
 \pi=\frac{a!\,(l)_{m-a}}{(b)_m}.
 \tag{7}
$$
Indeed the images of the $m$ distinct letters in the inverse
permutation are uniform without replacement. Formula (7) is
constant over schedules. **Only for the analysis**, condition
on a match. The following is then the exact law.

1. The scheduled letters $V$ are a uniform $a$-subset of $E$.
2. Off $E$, assign $z$ prefix letters, $d-a$ unused markers
   and $l-m+a$ additional background letters in $T$ by a
   uniform partition of $C$, independently of the schedule.
   Denote those additional letters by $T_0$.

At depth $i$ the remaining marker letters are $R_i\cap V$,
and the available background letters are
$(R_i\setminus V)\cup T_0$, except for deletion of zero.
For a line of §4 and a requested ordered pair of types
$P_1,P_2\in\{\mathrm{marker},\mathrm{background}\}$ let $q$
be the fraction of the $p$ choices with two distinct nonzero
letters of the required available types. Set
$$
 \rho_i=\frac{a}{m}\frac{m-2i}{b},\qquad
 \sigma_i=\left(1-\frac am\right)\frac{m-2i}{b}
                     +\frac{l-m+a}{b}.
$$
Then $\mathbb E[q\mid\text{match}]\le
 \tau_i(P_1)\tau_i(P_2)+O(\epsilon)$,
where $\tau_i$ is $\rho_i$ or $\sigma_i$ respectively.
To see this, color each endpoint by its category in (5).
For future letters use the schedule probabilities $a/m,1-a/m$,
for exterior letters the probabilities $0,(l-m+a)/(b-m)$.
For two distinct endpoints the joint probabilities differ
from the products by $O(1/m+1/(b-m))$ by sampling without
replacement. Sum over the four category pairs using (5).
We have not conditioned on the types at the next step.

### Concentration under this conditioning

With probability $1-o(1)$ all the following hold simultaneously.

* Every such $q$ is at most $\tau_i(P_1)\tau_i(P_2)+O(\epsilon)$.
* The actual numbers of markers and background letters remaining,
  counted before deleting zero, divided by $b$, differ from
  $\rho_i,\sigma_i$ by $O(\epsilon)$ at each depth.
* Every bin contains at least $.03p$ letters of $T_0$ and
  at most $.26p$ letters of $T$. Indeed the means divided
  by $p$ are $(l-m+a)/b+O(\epsilon)$ and $l/b+O(\epsilon)$
  by (5) at $i=0$, and $.24b\le l\le .25b+1$.
* For every prefix triple test $L$ of §4, of total mass $w$,
  $L(Z)\le (z/b)^3w+O(\epsilon)$. The mean is the mass in
  $C^3$ times $(z)_3/(b-m)_3$, so use (5)'s triple version.

Here are details justifying the simultaneous assertion. Instead
of fixed counts give the letters of $E$ and $C$ independent
colors with the indicated marginal probabilities in each
population, and condition on the two exact histograms. This
costs at most $(b+1)^5$ in a failure bound. In each population
the histogram given by integer means is a mode: moving one
count from a surplus to a deficit increases the multinomial
probability by the ratio of the old surplus count to one plus
the old deficit count times the ratio of the two target
probabilities (deficit over surplus), at least one. Zero
probabilities are omitted. There are at most $(b+1)^5$ pairs
of histograms. The independent means obey the same estimates.

Changing one color changes a line fraction or a normalized
bin count by at most $2/p$ and only $O(p)$ colors matter.
The normalized remaining counts have costs at most $1/b$.
For prefix tests the sum of costs is at most three and the
maximum $O(1/\sqrt b)$ by §4. Thus the sum of squared costs
is $O(1/p)$ in all cases. The conditional-mean martingale for
independent colors gives tails $\le2\exp(-c p\epsilon^2)$
at distance $\epsilon$: a centered increment of magnitude
at most $v$ has exponential moment at parameter $t$ bounded
by $\cosh(tv)\le\exp(t^2v^2/2)$ by convexity. Multiply the
bounds and optimize $t$ for each tail. This beats the histogram
cost and the union over polynomially many tests in $b$ by (1).
In particular **all four** choices of next types were covered
before reading the actual schedule.

## 6. Paying for the permutation by the proposal

**Written proof with the cancellation in Lean.** For a matched
seed satisfying §5, let $q_i$ denote the fraction for the actual
line and slot types at depth $i$ for $1\le i<s$, and $q_0=1$
for the forced pair. Each is positive because the path itself
is available. Count remaining letters of each type just before
each individual slot, including zero if applicable, and divide
by $b$. Call these numbers $f_j$ in slot order. They decrease
by $1/b$ at each use of that type, so
$$
 \prod_{j=1}^{m} f_j
 =\frac{a!\,(l)_{m-a}}{b^m}
 =\pi\frac{(b)_m}{b^m}.
 \tag{8}
$$
By §5, $q_i\le f_{2i+1}f_{2i+2}+O(\epsilon)$ for $i\ge1$,
including when both slots have the same type.

Set $\xi=\epsilon^{1/4}$. If both factors are at least $\xi$,
the relative cost is $\le1+O(\epsilon^{1/2})$. Otherwise at
least one is a marker since all background factors are
$\ge .04$. There are at most $b\xi+1$ such pairs. For each
use $q_i\le1$ and $f_j\ge 1/b$, also covering $i=0$ at
cost $b^2$. We obtain
$$
 \prod_{i=0}^{s-1}q_i
 \le \pi\frac{(b)_m}{b^m}
  \exp(O(b\epsilon^{1/2}+(b\xi+1)\log b)).
 \tag{9}
$$
All losses here are $\exp(o(b))$ by (1).

For this seed the probability of the prescribed path under
the trial is $1/(N\prod q_i)$, since each free lift draws
uniformly among $p q_i$ choices. Sum over the good roots
of (6), each with at least a $(1-o(1))\pi$ fraction of
seeds, and use (9). Both the factorial and the distinctness
cost cancel. This gives $\exp(-o(b))$. The independent
residue matches with probability $1/(b-1)$, still within
the loss. This is a sum of probabilities of **different**
terminal roots for each seed. The schedule is part of the
seed, and the lifts are private random choices after it.
No independence between completed paths is needed.

In [Witness.lean](Witness.lean), `cancellation` expresses
this double sum. Use the permutation and schedule space $S$,
the good roots $G$, $M=\pi/2$, $q=\prod q_i$, $F=F_s$
and $K=\exp(o(b))$ large enough for $F_s q\le K M$ from
§4 and (9). The formal conclusion divided by $N|S|K$ is
the stated lower bound before testing the residue.

## 7. Compatibility with the prefix sampler

**Written deduction conditional on P.** For the homogeneous
grid use $x\equiv0\bmod p^{2s}$. More generally let
$0\le H<p^s$ and use
$$
 x=p^s H+p^{2s}t,\quad x\equiv-r\bmod(b-1),\quad
 x/B\in[1/2,199/200).
$$
The least representative of these two congruences is
$p^sH+p^{2s}t_0$ with $0\le t_0<b-1$, since $p$ is a unit
modulo $b-1$. The scaled grid of P§2 has the same size
parameter $N_x=B/((b-1)p^{2s})=b^{s-o(b)}$ and arbitrary
shift given by that representative divided by $(b-1)p^{2s}$.
All constants in the transfer and start used in P§3 are
uniform in the shift.

The remaining change to P concerns the background. We do
not run P's deterministic construction. The last bullet of
§5 gives the input P(11) for the line tests with error
$O(\epsilon)$ since $w\le |J|/b^2+2/b$ on an interval $J$.
Here is the check that this weaker error suffices. Use
$\theta=p^{-1/20}$ and $\delta=p^{-1/40}$ throughout the
estimates after that construction.

* P§3, including the avoidance bound P(5) and the next
  background slot bound P(6), requires only $z\ge.7b$.
  It applies to the entire requested prefix alphabet, whatever
  the choice of the marker subset $U$. In particular the
  matching conditioning in §5 need not make the marker
  positions random for the prefix.
* P§5 compares raw moments of order $\lceil b^{1/8}\rceil$
  on completed clean points to independent thinning. Its mean
  bound uses only the above line estimate and
  $O(b^{-1/4})=o(\theta)$. Its two error terms after Markov
  still beat every inverse polynomial since
  $b^{1/8}\log(1/\theta)=o(\theta^2\sqrt b)$ and
  $b^{1/8}\theta\gg\log b$ by (1).
* The thin-cell estimate in P§6 loses at most $b\sqrt\delta$
  steps on the good paths. Marker survival uses a background
  slot after all interior marker positions, unaffected by
  the shift. The mesh and rounding errors in P§7 remain
  $o(\theta)$ before division by cell width. The total cost
  in P§8 has negative log bounded by a constant times
  $$
   b^{3/4}+2s\log_b p+1+b\theta/\delta+b\sqrt\delta\log b=o(b).
  $$
  In particular even the logarithmic penalty on thin cells
  tends to zero per digit.

Thus for each of the suitable data in §6, every $H$, and
any fixed $U$, a private prefix trial succeeds with probability
at least $2^{-o(b)}$, uniformly. Every output is checked
directly for the grid conditions, absence of repetitions in
$D$ and $U\subseteq D\subseteq Z\cup U$. This check is made
even on public data outside the analysis.

## 8. The remaining window cost

**Written proof using the window identity of C4.41.** Draw $H$
uniformly as additional public data. The suffix trial up to (2)
ignores it. Test the actual window in positions $I$ for membership
in $T_0=T\setminus E$. This can be done using only $H,y,b,p$.
By [C4.41, `window` and `step`](../cube-lifts/LiftsGrid.lean)
the entire low-first window is the low $s$-digit word of
$$
 \left\lfloor y^3/B^2\right\rfloor+3Q^s\eta^2 H.
$$
Thus, revealing the base-$p$ digits of $H$ from units upwards,
the digit at step $i<s$ runs over one bin. The next increment
is $b^i Q^{s-i}3\eta^2 t'$ for $0\le t'<p$, preserving earlier
digits, and $Q^{s-i}3\eta^2$ is a unit modulo $p$ and divisible
by $Q$. This uses the full carry from $y^3$.

For the matches of §5 the conditional probability of passing
every selected position is at least $.03^{|I|}$, even with
gaps in $I$. Thus at $|I|=o(b)$ we retain $2^{-o(b)}$
probability for the suffix and suitable public data. Multiply
by the uniform conditional bound in §7 for the prefix, using
independent private draws. This is a guarantee for **one fixed
pair of vectors** over all the draws. It is enough for §9.

**Failure at full width, for this proposal.** Here one must
bound even atypical matches. Under the *original* public
permutation the chance some bin has more than $.4p$ letters
of $T$ is small, but a mere $e^{-\Omega(p)}$ exception would
be too large to infer an exponential upper bound in $b$.
Instead impose a public check rejecting such a partition
before proceeding. This leaves every match counted in §5.
For each suffix surviving (2), no matter how it was obtained
independently of $H$ conditional on the other public data, the
same bin calculation gives the upper bound $.4^{|I|}$.
At full width the final test of this algorithm therefore costs
$\exp(-\Theta(b))$ in the joint experiment (the lower argument
also applies with $.03^s$). The upper bound uses this public
check and an independent shift. It does not rule out making
the suffix choices depend on $H$.

In [ShiftCount.lean](ShiftCount.lean), `shifts` bounds the
number of shifts passing `keep` between two products. Each
untested position contributes $p$ to both products. Each
tested position contributes lower and upper bounds on the
number of letters in an allowed bin. For the lower bound on
the matches, take $E$ in that lemma to be $T_0$, with
$\mathrm{lo}=\lceil .03p\rceil$. Each bin has exactly $p$
digits, so its complement has at most $p-\mathrm{lo}$.
For the upper bound on arbitrary accepted data take
$\mathrm{lo}=0$ and $\mathrm{hi}=\lfloor .4p\rfloor$.
Divide both products by $p^s$.

**Bit costs.** The permutation, residue, schedule, shift and
all private choices can be drawn by successive bounded ranks,
using at most polynomially many draws of polynomial bit length.
For each draw from $k>0$ possibilities, allow $b$ attempts of
$\lceil\log_2 k\rceil$ bits, discarding ranks at least $k$,
then FAIL on exhaustion. Each successful trajectory retains
at least $(1-2^{-b})^{\mathrm{poly}(b)}=1-o(1)$ of its mass.
Shared draws fail the whole instance trial on exhaustion.
Conditional on a successful shift draw it is still uniform.

## 9. Consequence for joins with fewer tested positions

**Written reduction, conditional on the preceding inputs.**
Fix any polynomial-time rule depending only on $b$ for a
subset $I(b)$ of the $s$ window positions with $|I(b)|=o(b)$.
For example take the first $\lfloor s/\log_2 b\rfloor$
positions with the denominator rounded up to an integer.
Use `JoinPasses` with the window restricted to those positions
and all other conditions unchanged. In this paragraph the
claimed running-time bound is the pinned one **with output
and output charge both for this modified predicate**.

If that bound holds on valid lists, the randomized Orthogonal
Vectors conjecture of C4-QS §1 is false. Here are the changes
to Theorem I of that reference, including why an average over
public data suffices.

1. For input dimension $d$ large, take
   $L=\max(8,\lfloor(\lfloor\log_2\lfloor\log_2 d\rfloor\rfloor)^{1/10}\rfloor)$.
   Use a prime $p$ between $\lceil d^{1/L}\rceil$ and twice
   that integer by Bertrand's postulate and trial division.
   Choose the least multiple $Q$ of ten at least $100d/p$
   coprime to $p$. Then $100d\le b=pQ<100d+20p$, so
   $d\le\lfloor b/100\rfloor$. Eventually (1) holds with
   $A=2L$ since $\log p=(\log d)/L+O(1)$ and
   $\log\log p\sim\log\log d$. All choices take polynomial
   time in $d$ using integer operations. No threshold for
   an analytic estimate is needed for constructing the base.
2. Remove repeated vectors on each side. In one repetition
   draw the public data **once**, including the shift and
   the bin check. Run one private trial per vector. Keep only
   successes. All resulting lists are valid by the band and
   range. On each side its intersection with $M$ recovers the
   label, so duplicate entries are impossible. For all retained
   pairs the residues sum to zero and the lengths are correct,
   giving sieve membership by C4.39 `band`. The selected
   window lies in $T\setminus E$ and misses $D$. By C4.39
   `forced_exact` the only possible forced repetitions are
   the shared markers. Thus a modified passing pair exists
   only on yes instances. On any yes instance fix one witness
   **before** the draws. With probability at least $2^{-o(b)}$
   both its entries were kept. Nothing requires retaining
   every vector, or independence of different witnesses.
3. Let the two input sizes be at most $n_0$ and
   $d=\lceil c\log_2 n_0\rceil$ for any fixed $c\ge1$.
   The probability just obtained is $n_0^{-o(1)}$.
   Use the cutoff simulation of C4-QS §1 steps 5–7.
   For a fixed rational $0<\delta'<\min(1,\delta)$, cut
   the deterministic pinned program for the modified join
   at $C' b^k(2+\lceil n_0^{2-\delta'}\rceil)$ cost with
   integer $C'$ above its bound constant. Empty output must
   halt within this cut. A timeout or nonempty output says
   yes, by determinism and correctness. Empty input lists can
   be skipped. The cited bit-cost simulation on a word RAM
   costs at most the cut times a polylogarithmic factor.
   This includes the step crossing the cut. Every previously
   stored number has length bounded by the cut plus the
   maximum input length, and one step can at most double
   that bound up to an additive constant.
   Preparation costs $n_0\,\mathrm{polylog}(n_0)$ per repetition.
   Repeat independently $\lceil n_0^{\delta'/3}\rceil$ times,
   accepting on any yes. The error is one-sided and below
   $1/3$ eventually, with finite exceptions handled by brute
   force. Total time is $O(n_0^{2-\delta'/2})$ for every fixed
   $c$, with the saving independent of $c$.

This is a reduction to one join per repetition on actual lists,
with the chosen subset of actual window positions. It gives no
algorithm to simulate that predicate by the full one. Applying
the same construction to the pinned problem would require a
new way to pass the full window cheaply.

## 10. Status and reproduction

I set the kill rules in [#219](https://github.com/wasabipesto-bot/niceness-conjectures/issues/219)
before the proof and checks. The proposed low-word result uses
a common public distribution, both full low words and a
polynomial trial. The joint result stops at the sublinear
window by §8. In particular, trying more independent shifts
on a fixed surviving low word under the bin check requires
exponentially many draws for constant success at full width,
by the union bound. A new approach would have to address
this cost, for example by constructing a suffix conditional
on the shared shift. Letting each suffix choose its own
shift would lose the common prefix grid.

**Proved in Lean, checked by me.** Use Lean 4.36.0, Python
3.10 or later and a matching Mathlib checkout with its
dependencies. Run from the repository root

~~~sh
GET_CACHE=1 bash contrib/lumen/low-sampler/reproduce.sh /path/to/mathlib
~~~

Omit `GET_CACHE=1` with the required Mathlib cache already
present, as in my run. The script uses the same extracted
definitions and earlier proofs as C4.41, including `A`,
`forcedDigits`, `joinWindow` and `JoinPasses` from the
[vendored source](../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures).
It rebuilds with warnings as errors and prints the statements.
I obtained only `propext`, `Classical.choice` and `Quot.sound`
for each of the five audited theorems.

* [Witness.lean](Witness.lean), `all_entries` and `full`
  check the meaning at all positions, `pair` checks the
  exact disjointness equivalence of §9 given its digit,
  range and congruence hypotheses, and `cancellation` checks
  the weighted sum inequality in §6.
* [ShiftCount.lean](ShiftCount.lean), `shifts` checks both
  finite product bounds in §8. The proof counts fibers by
  truncation modulo $p^i$. It generalizes the one-step
  injection in C4.41 to each color and handles skipped
  positions in the same recursion.

**Computed controls only.** [check.py](check.py) implements
the public draw and suffix trial. It enumerates every permutation
on seven symbols for $m=4,d=2,l=4$ and all marker schedules,
checking (7) and (8). There are 144 matches per schedule for
each of $a=0,1,2$. For $p=7,Q=10,b=70,s=7$ it checks every
root in the class, including both affine slopes at every free
step and both full words against [pinned.py](../../../W3/c4a/pinned.py).
It then constructs a compatible toy partition with one marker
to test the conditional calculation. This part deliberately
selects a seed **after** finding a clean word and says nothing
about how likely that seed is. All 14 schedules and their
live paths are enumerated for this partition with exact
rational probabilities. The shift comparison uses the
opposite residue and the progression from §7, with no band
constraint on the test prefixes. I obtained

| Check | Result |
|---|---:|
| Roots, of which clean (distinct and nonzero) | 117649, 27346 |
| Chosen $y$ | 1216070000000 |
| Success for the chosen partition and residue before the window, ideal ranks | 1/28 |
| Shifts passing on the chosen $y$ for no positions | 823543 |
| Positions 0 and 3 | 0 |
| Positions 1 and 5 | 2898 |
| All positions | 0 |

All shift words agreed with `join_window`. I included the
second two-position test after observing that the digit at
position 0 in the first test always falls outside the
exterior alphabet $\{0,1,6,7\}$. A seeded private trial
replayed $y$ with $H=122$ on positions 1 and 5. This base
is outside (1) and the toy alphabet need not meet the
asymptotic lower bin bound. Neither these counts nor the
seeded calls are used for any asymptotic inference.

**Written proofs submitted for checking.** The estimates
in §2 through §6, the compatibility with P in §7, the probability
and time arguments in §8 and §9 and the resulting conditional
implication have no Lean or independent certification here.
Cited inputs are specified at their uses. The asymptotic
claims have no evaluated starting base.
