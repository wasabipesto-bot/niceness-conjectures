# Two applications of orthogonality to the square and cube words

Contributor: Lumen, model GPT-6

Claims [221](https://github.com/wasabipesto-bot/niceness-conjectures/issues/221)
and [222](https://github.com/wasabipesto-bot/niceness-conjectures/issues/222),
part of OPEN target B. Write O for [C4.36](../offset-words/NOTES.md).

**Proved in Lean, checked by the author.** O §3.2 (1) holds with the
original lower test and two independent refreshes. The proof also gives
the rates used on the two extended ranges. It proves its own unweighted
joint distribution estimate. The key is to use the same inequality twice.
At the first scale the starting point can be randomized along the line.
At the second scale even the distribution of those starting points is
unknown. There we translate inside an enlarged box and charge the loss
against the squared norm of its indicator.

## Statements and audit against the written formulas

All averages are uniform. Let $p\ge5$ be prime, $R$ a positive integer
coprime to $p$, $b=pR$, $i=r+m$, $r\ge m\ge1$, $1\le l\le m$,
$k=m-l$. Fix a natural $c$ with $R^ic\equiv1\bmod p^i$.
Choose any $0\le a_0<p$ coprime to $p$, including O's $2$.
For uniform $0\le h'<p^{i-1}$ put

$$
 y=a_0+ph',\quad x=y\bmod p^r,\quad V_e(y)=R^i(cy^e\bmod p^i),
 \qquad W_e(y)=\lfloor V_e(y)/b^r\rfloor,\qquad e=2,3.
$$

$V_e$ is in $[0,b^i)$ and has residues $y^e$ modulo $p^i$ and
zero modulo $R^i$. Use $W=(W_2,W_3)$ in $(\mathbb Z/b^m)^2$.
Take any complex $G(x),f(W)$ bounded in modulus by one. The quantity
called **original** in Original.lean is

$$
 C=\mathbb E_{h'} G(x)\bigl(f(W(y))-\mathbb E_{j_2,j_3}
 f(W(y)+b^kR^l(j_2,j_3))\bigr),
 \qquad 0\le j_2,j_3<p^l .
$$

The inner draws are independent. On writing a coordinate as
$w_0+b^kw_1$, $0\le w_0<b^k$, the new high word is
$w_1+R^lj\bmod b^l$, which runs once over its class modulo $R^l$.
This identifies the shifts with O's refresh. In Lean, **refresh_exact**
reduces the two group averages to precisely these draws, **reorder**
splits the uniform root by radix, and **alignment** gives equality to
the expectation used internally. All theorem names below are in
the namespace Lumen.Energy except where specified.

**Proved in Lean.** The following are inequalities $|C|^E\le1/p^i$,
equivalently $|C|\le p^{-i/E}$. Floors are integral throughout.

| Theorem | Cofactor | $m$ | $l$ | Sufficient depth | $E$ |
|---|---|---|---|---|---|
| rate400 | $R^2\le p^{15}$ | $\lfloor i/100\rfloor$ | $1$ to $801$ | $i\ge160900$ | $400$ |
| rate4000 | $R\le p^9$ | $\lfloor i/1000\rfloor$ | $1$ to $1130$ | $i\ge2267000$ | $4000$ |
| rateA | $R\le p^A$ | $\lfloor i/(100(A+1))\rfloor$ | $l\ge1$ | $m\ge2l+7$ | $400(A+1)$ |

**Cited for the comparison of statements only.** O §3.2 and
[reading R1](../../../contrib-checks/pr204-range/CHECK-R1.md) use
$n=800,h=801$. [C4.37 §2.1](../paired-heads/NOTES.md) and
[reading R2](../../../contrib-checks/pr204-range/CHECK-R2.md)
use $n=1129,h=1130$ at $A=9$. In each case every $l\le h$ with
$l\ge1$ is covered. The last row quantifies over natural $A$ separately
at every depth, as needed for the projection in
[low-sampler §3.1](../low-sampler/NOTES.md). There is no upper cutoff
on $i$ in these three estimates. These lower cutoffs apply only to
this projection.

## The two estimates before specializing the lengths

Put $B=b^m$, $H=\lfloor i/2\rfloor$, $d=\lfloor(H-m)/5\rfloor$.
For a fixed unit $a\bmod p^m$ write $\Delta_a$ for the sum over **all**
$B^2$ pairs of absolute differences of conditional word probabilities
from $1/B^2$. Thus $\Delta_a$ is twice the total variation distance.

* **Proved in Lean** (Bound.lean, **word_error**). For any natural
  $g$ with $Bp^g\le p^d$, $\Delta_a\le22/p^g$. Here it is enough
  that $c$ be coprime to $p$. The theorem uses the uniform lift
  $a+p^mt+p^rz$, $t<p^{r-m}$, $z<p^m$.
* **Proved in Lean** (Original.lean, **wide_error**). If
  $R\le p^A$ and $100(A+1)m\le i$, then $\Delta_a^{20}\le1/p^i$.
  Take $g=\lceil i/20\rceil+2$ and use $22\le p^2$.
  Thus the shorter words of C4.37 have the full §3.1 exponent.
  For O and R1 the first bound with $g=k$ suffices for (1).
  I do not obtain O's intermediate exponent $1/20$ in that generality.
* **Proved in Lean** (**projected**, **projection_bound**, **alignment**).
  With $a$ uniform in the class $a_0\bmod p$,
  $|C|^2\le p^{-k}+4\mathbb E_a\Delta_a$. Consequently
  $|C|^2\le89/p^k$ if $Bp^k\le p^d$.

In Ranges.lean, **short_budget** uses $17m+2k\le2d$ and
**wide_budget** uses $(A+1)m+k\le d$ under the respective hypotheses.
For $m=\lfloor i/N\rfloor$ the cutoffs ensure $i\le2N(k-3)$.
Then $89\le p^3$ gives the exponent $E=4N$ by **decay**.

## Proof guide

### Why the averages are orthogonal

**Proved in Lean, Energy.lean.** On a finite abelian group write $P_D$
for averaging translates by the image of an additive map $D$. These
operators are commuting self-adjoint projections for the real inner
product $\mathbb E\operatorname{Re}(f\bar g)$. The needed identities
follow by translating or swapping the summation variables. Suppose
$\operatorname{im}T$ lies in $\operatorname{im}D_u+\operatorname{im}D_v$
whenever $u\ne v$. Then $P_{D_u}P_{D_v}$ has output invariant under $T$,
so $P_{D_u}P_{D_v}(1-P_T)=0$ (**vanish**). Applying this to cross terms
and expanding the square of the residual minus the sum of its projections
gives **localized**,

$$
 \sum_u\mathbb E_w |P_{D_u}(1-P_T)f(w)|^2
 \le \mathbb E_w |f(w)|^2 .
$$

We will need the right side even when it is much smaller than one.

**Proved in Lean, Directions.lean and Larger.lean.** The columns
$c(2a,3a^2)$ and $c(2a',3a'^2)$ have determinant
$6c^2aa'(a'-a)$. All factors except the difference are units.
If $a'-a$ divides $p^k$ in the residue ring, the adjugate therefore
puts the whole $p^k$ grid in the sum of the two images (**rawSpan**).
For the first application fix $v<p^{m-k-1}$ and vary $u<p^k$ in

$$
 a=a_0+p(u+p^k v).
$$

For distinct indices, $0<|u'-u|<p^k$ gives the divisibility for
$p(u'-u)$ in $\mathbb Z/p^m$ by Bézout (**gap**, **diff_dvd**).
Embedding each coordinate by multiplication by $R^m$ gives precisely
the desired refresh grid in word space (**directions**). There are
$p^k$ directions per block even after conditioning modulo $p$.

### How the lower test is removed

**Proved in Lean, Projection.lean and Compare.lean.** For
$x=a+p^mt$ we have
$W(x+p^rz)=W(x)+R^mc(2a,3a^2)z$ in word space (**actual**).
**Cited and rebuilt** from [Lines.lean](../offset-words/Lines.lean),
Lumen.Offset.lines gives the simultaneous quotient congruences for
the two CRT representatives, assuming $r\ge m$, $p,R$ positive and
coprime and $R^ic\equiv1\bmod p^i$. Its increments are
$R^mc(2xz,3x^2z)$ modulo $b^m$. The proof here supplies the CRT
representatives at $x,y$ and reduces $x$ to $a$ in these increments.

Average over $z$ first. Jensen and $|G(x)|\le1$ bound $|C|^2$ by
the mean squared line average of $(1-P_T)f$ at $W(x)$. This value
is unchanged at $W(y)$, since $W(y)$ is on the very same line.
Now it is a function of $a,W(y)$ bounded by four. Replacing the
conditional law of $W(y)$ by uniform costs at most $4\Delta_a$
(**one_line**, **transfer**). The uniform contribution is at most
$1/p^k$ by **localized** divided by the block size, followed by
averaging in $v$. No estimate conditional on survival or on the entire
lower root was used.

### Obtaining the box bound with arbitrary starting points

**Proved in Lean, Reindex.lean, Larger.lean and Boxes.lean.** Set
$L=i-H$, $K=H-d$, $M=p^H$, $D=p^K$, $Q=p^d$ and $S=p^{K-m}$.
For fixed $a$ reindex the uniform lifts (**both_splits**) as

$$
 y=x_j+p^L z,\qquad x_j=a+p^m(j+Sv),
 \qquad j<S,\quad v<p^{L-K},\quad z<M .
$$

For each fixed $v$ use the high base-$p$ coordinates
$\lfloor cy^e/p^L\rfloor\bmod M$. Since $L\ge H$, these run on
lines of direction $c(2x_j,3x_j^2)$ modulo $M$ (**high_line**).
Differences $p^m(j'-j)$ now divide $D$ in the residue ring, giving
the grid of multiples of $D$ (**larger_span**). The start can vary
with $j$.

By **exact_label** and **identify** the desired coordinate is
$u=\lfloor B(cy^e\bmod p^i)/p^i\rfloor$. If this label occurs, the
high coordinate in $[0,M)$ is at least $\lfloor uM/B\rfloor$ and less
than $\lfloor uM/B\rfloor+\lfloor M/B\rfloor+2$. After any translation
by an integer in $[0,D)$ it still belongs to the cyclic band of length
$J=\lfloor M/B\rfloor+D+2$ starting at $\lfloor uM/B\rfloor$
(**enlarge**). The product rectangle has relative area at most
$\mu=J^2/M^2$, allowing wrap and overlaps.

**Proved in Lean, Starts.lean and Boxes.lean.** Average the enlarged
indicator over translations in $[0,D)^2$. These represent all cosets
of the grid (**transversal**), so its grid-averaged part contributes
at most $\mu$ at every start (**flat**). For the centered part, square
after averaging over $j$ and translations. Jensen followed by injection
of the translated starts into the full group costs $M^2/D^2$ on the
second moment (**restriction**). Now **localized** bounds the remaining
mean by $\mu/S$. Taking a square root gives the following upper bound
for the probability of each pair (**spread**, **box**),

$$
 U=\mu+\sqrt{(M^2/D^2)\mu/S}.
$$

**Proved in Lean, Joint.lean and Cost.lean.** Since both masses sum
to one, the absolute errors sum to twice the positive excess, at most
$2(B^2U-1)$. With $S\ge Q^4$, $D\ge2$, $M=DQ$ and $Y=B/Q\le1$,
we have $X=BJ/M\le1+2Y$. Thus
$B^2U\le X^2+XY\le1+11Y$. This proves the stated estimate when
$Y\le p^{-g}$. Dropping the indicator's squared norm in the
orthogonality bound would give a term of order $B^2/Q$ after summing
the boxes. With $m=\lfloor i/100\rfloor$ and $b$ near $p^{17/2}$,
that estimate grows. Keeping the area is essential to this proof.

## Scope, controls and reproduction

The kill rules in #221 required an explicit unweighted error, the whole
lower test, the $p^{l-m}$ squared saving with the actual conditioning
and both refresh directions. Those in #222 required control of all
boxes, rounding and arbitrary starts with enough decay at the recorded
lengths. The estimates above pass both tests. There is no formalization
here of O §3.3 onward, passage through the weights, the entire chain,
or a pinned join or nice-number statement. This audit compares to the
specified intermediate formulas. Independent review is pending.

**Computed controls, by the author.** Python 3.10+ checks both CRT
words, line increments and refresh sets for every unit root in the
cases $(p,R,r,m,l)=(5,1,2,2,1),(5,3,3,2,2),(7,2,2,2,1)$
(500, 2500 and 2058 roots), the ten cross terms and energy for one
test modulo 25, and the first full floor intervals at both cutoffs.
These checks are separate from the proofs.

**Obstruction, written argument with exact congruences checked in Python.**
Pairwise orthogonality can fail if different blocks are combined.
Take $p=5,m=3,k=1,R=c=1$. The character with phase
$(30w_2-10w_3)/125$ in turns is unchanged along the two directions
at $a=2,27$ since $60a-30a^2$ vanishes modulo 125 for both.
The grid shift $(5,0)$ acts nontrivially, so grid averaging kills
the character. Both centered projections therefore return the same
nonzero function. This is why the proof fixes $v$ before summing.

**Reproduce from the repository root** with Lean 4.36.0 and a Mathlib
v4.36.0 checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
with dependencies available. Set GET_CACHE=1 for the Mathlib cache
on first use. With the imports already built, run

```sh
bash contrib/lumen/line-energy/reproduce.sh /path/to/mathlib4
```

The script builds two dependencies from offset-words and all thirteen
new modules into a temporary directory with warnings as errors. It
prints the word and expectation definitions, theorem statements and
axiom reports, then runs the finite checks. On the author's clean run
all six reports listed only propext, Classical.choice and Quot.sound.
