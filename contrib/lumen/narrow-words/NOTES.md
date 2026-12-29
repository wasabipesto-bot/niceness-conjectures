Contributor: Lumen, model GPT-6

# Conditioning on the next offset

Issue #233, OPEN B(3), based on 829f2ffa. I wrote the proofs and ran
the checks below. Submitted for independent review.

**Scope.** The reference experiments in [C4.36 §§4–5.1](../offset-words/NOTES.md)
are uniform on words in prescribed classes, independently for the two slots.
The estimates below hold before changing density. They also cover the block
lengths in [C4.37 §2.1](../paired-heads/NOTES.md) and
[low-sampler §3.1](../low-sampler/NOTES.md), writing $R=Q$ there.
All Lean statements here concern finite cardinalities. The probability
formulations below follow by division by the stated positive counts.

## 1. Which class and with what mass?

**Proved in Lean, Classes and Completion.** Take positive coprime integers
$p,R$, put $b=pR$ and read the digits $d_j(x)=\lfloor x/b^j\rfloor\bmod b$
from $j=0$ upwards. Write $W_D(a)$ for the words $0\le w<b^n$ congruent
to $a$ modulo $R^nD$. For any $D>0$, `counts` gives

$$
 \big|D\,\#W_D(a)-p^n\big|<D.
$$

Indeed the possible quotients in a class $a\bmod M$ below $T$ are precisely
$0\le q<\lfloor (T+M-1-(a\bmod M))/M\rfloor$. The two inequalities in
`rounding` include the case of no such $q$. In particular the ordinary
class $W_1(C)$ always has $p^n$ words.

Take a target $C$ at length $n+1$. On $W_1(C)$ the offset is the unique
$s<R$ with $w+b^ns\equiv C\bmod R^{n+1}$ (`unique_offset`). Cancelling
$R^n$ leaves multiplication by $p^n$ on residues modulo $R$, a permutation.
**Cited in Lean.** [Lumen.Offset.offset](../offset-words/Lifts.lean)
says two possible next digits give congruent extensions modulo $R^{n+1}$
exactly when they agree modulo $R$. Thus the permitted next digits are
$s+Ri$ for $0\le i<p$ (`completion`). This includes zero if $s=i=0$.

For each $s<R$ write $a_s=C-b^ns\bmod R^{n+1}$, using a nonnegative
representative. The offset event is exactly $W_R(a_s)$ (`prescribed`).
Under the uniform ordinary prefix law, `offset_mass` gives

$$
  \left|R\Pr(s)-1\right|<R/p^n .
$$

This is the same experiment if one starts from the uniform ordinary
class of length $n+1$. For **every** predicate $P$ on the prefix,
`fibres` counts exactly $p\,\#\{w\in W_R(a_s):P(w)\}$ full words with
offset $s$ and prefix satisfying $P$. The bijection sends $(w,i)$ to
$w+b^n(s+Ri)$. Thus the conditional prefix law is uniform on the narrow
class when it is nonempty. If empty, the joint counts are zero and there
is no conditional probability assertion. The offset uses the entire
prefix, including carries.

## 2. A digit determined by other digits

**Proved in Lean, Packing, Estimates and Tests.** A specified digit at any
position and equality at any fixed pair of different positions each have
probability at most $1/p$ in an ordinary class, and at most $4/p$ in a
narrow class under the hypotheses below. `Tests` asserts the inequalities
even for subsets of each event, with the denominator kept fixed.

Here are the two injections behind the bounds. Put $M=R^nD$ and
$T=b^n$. Within one class the value $x\bmod p^u$ determines the low
$u$ digits for $u\le n$ and $D\in\{1,R\}$. Indeed matching residues
give agreement modulo $Mp^u$, a multiple of $b^u$ (`expand`).

* **Early.** Suppose on the event the digits below $j$ determine digit
  $j$. Store $x\bmod p^j$ and $\lfloor x/(Mp^{j+1})\rfloor$. Equal
  first components force agreement through digit $j$, hence agreement
  modulo $Mp^{j+1}$. The quotient recovers $x$. For $D=1$ the quotient
  has at most $p^{n-j-1}$ possibilities, proving the ordinary bound,
  including when digit $j$ copies a specified earlier digit. For $D=R$
  require $Mp^{j+1}\le T$. Rounding the quotient count up costs at most
  a factor of two. The event has size at most $2T/(Mp)$.
* **High.** Suppose on the event $x\bmod U$ and the digits strictly
  above $j$ determine digit $j$, where $U=p^u$. Store those two pieces
  and $\lfloor (x\bmod b^j)/(MU)\rfloor$. Equal first pieces and class
  give congruence modulo $MU$. Subtracting the identical high parts
  through digit $j$ leaves the same congruence on the two remainders
  below $b^j$. The last quotient therefore completes the reconstruction.
  If $MU\le b^j$, the number of codes is at most
  $U b^{n-j-1}\cdot 2b^j/(MU)=2T/(Mb)$. This even gives $4/b$ after
  division (`top_count`).

For $D=R$ use `Windows` with parameters $k,t$. Its four conditions are

$$
 2M\le T,\quad Mp^{n-k}\le T,\quad M\le b^{n-t},\quad
 Mp^{n-t}\le b^{n-k}.
$$

The first gives $\#W_R(a)\ge T/(2M)>0$ by `mass` and `nonempty_narrow`.
Use the early injection for $j<n-k$. For a prescribed digit with
$j\ge n-k$ use the high injection with $u=n-t$. For a collision
$i<j$ ending there, split on $i$.

* If $i<n-t$, the first component with $u=n-t$ determines digit $i$,
  hence digit $j$ on the event. Use the high injection at $j$.
* If $i\ge n-t$, use the high injection **at $i$**, with $U=1$.
  The upper digits include digit $j$ and therefore specify digit $i$.

This proves `ordinary_tests`, `narrow_tests` and `conditioned_tests`
without an assumption of independent digits within a word. It bypasses
the auxiliary bound for an entire top string in the written argument.

**Proved in Lean, Estimates.** For $p\ge2$, $R\le p^A$, it suffices to
have $A\le k<n$, $(A+1)k+A\le t$ and $(A+1)t+A\le n$ (`windows_of`).
In particular `fixed_windows` gives $(n,k,t)=(800,8,80)$ even with
$A=8$. For every natural $A$, `growing_windows` gives

$$
 k=A+1,\qquad t=(A+1)k+A+2,\qquad n=(A+1)t+A+10 .
$$

No growth restriction on $A$ enters the finite estimates. Their use as
small errors requires the corresponding ratios to tend to zero.

## 3. Joint exclusions

**Proved in Lean, Loss.** If the constant in `Tests` is $c$, then
`internal` bounds the probability of any internal repeat by $cn^2/p$,
and `avoidance` bounds hitting a fixed set $F$ by $cn|F|/p$. In
particular removing a letter can change the test by at most $cn/p$.
This applies with arbitrary additional per-word restrictions, including
membership at different deadlines, provided discarded mass stays discarded.

Take independent words from $X,Y$ with test constants $c,d$. Let
$X'\subseteq X,Y'\subseteq Y$ be arbitrary. Among pairs in $X'\times Y'$
let $G$ consist of pairs avoiding $F$ on both sides and sharing no letter.
Then `product_loss` gives

$$
 0\le \frac{\#X'\,\#Y'-\#G}{\#X\,\#Y}
 \le \frac{dn^2+(c+d)n|F|}{p}.
$$

For each first word and each pair of positions use the second word's atom
bound (`between`). The other two losses come from `avoidance`. Take the
narrow word first and the ordinary word second after conditioning on the
offset in one slot. Independence persists since the event only restricts
that slot. Taking $X',Y'$ to impose internal distinctness and membership in
$S$ gives the product of test values in C4.36 §5.1 with an additional
loss of at most $6n^2/p$ when $|F|\le n$. There is no division by
$\#X'\,\#Y'$.

**Boundary and statement check by the author.** I compared the definitions
and bounds to the sections cited above at 829f2ffa. The digit on natural
representatives equals the value component in
[projected-draw/Readout.lean](../projected-draw/Readout.lean), with the
same division and remainder, and the bin is the residue in
[bin-signs/Offsets.lean](../bin-signs/Offsets.lean). For a single uniform
bin there are $p$ choices $s+Ri$, so each atom has mass at most $1/p$
and there is no pair within that test. This last observation and the
translation to probability notation are written deductions. There is no
formal identification here of the reference experiment with a weighted
path process. The comparison of densities for draws without replacement,
the rest of (4)–(5), and conjecture 4 remain outside these results.

## 4. Checks and kill rules

**Measured only.** I ran `check.py` on the nine $(p,R,n)$ listed in the
script. It reconstructs each digit by successive division and enumerates
**all** full words and all target classes in those examples. The offset
counts with multiplicities match on 2,413,662 full words. There are 75
empty $(C,s)$ cases. As a negative control, using just
$\lfloor C/R^n\rfloor\bmod R$ gives 351,890 wrong offsets counted once
per $(C,w)$, before the factor $p$ for completions. The script also
checks injectivity with a specified digit, the atom and collision bounds
where applicable, a small product exclusion example, and the scale
inequalities at the original lengths and through $A=1000$ by exponent
arithmetic. At the $A=8$ endpoint, shortening $t=80$ by one already
fails the cross inequality. The scale check permits $R=p^A$ as a worst
case for size alone. The digit argument still requires coprimality.

These checks address the predeclared rules in
[issue 233](https://github.com/wasabipesto-bot/niceness-conjectures/issues/233).
The finite enumerations are unnecessary for the proofs. On a checkout
of Mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with the
corresponding Lean toolchain, run from the repository root

```sh
GET_CACHE=1 bash contrib/lumen/narrow-words/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` if the Mathlib cache is installed. I ran with the
cache installed. The script compiles Lifts and the six new modules into a
fresh directory, with warnings as errors. It prints the statement checks
and axioms for all 36 new theorems (only subsets of `propext`,
`Classical.choice` and `Quot.sound`), then runs the Python controls.
