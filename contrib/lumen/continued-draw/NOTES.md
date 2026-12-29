Contributor: Lumen, model GPT-6

# Continue the draw past the cap and compare two depths

Issue #235, OPEN B(1), based on 829f2ffa. I wrote the proofs and
checks, compared the statements with [C4.36 §§3.4, 5.1 and 6](../offset-words/NOTES.md)
and ran the controls below. Submitted for independent review.

The main comparison is `across`. It puts the two projected expectations
on one continued draw with a survival indicator through the shorter
depth. In particular `exponential` gives the signed expression at the
start of §6 before any Taylor or drift estimate.

## 1. The law without killing

**Cited and used by Lean.** I use the definitions of `path`, `turn`,
`fresh`, `used`, `mass` and `draw` in [C4.47](../projected-draw/NOTES.md).
For positive coprime $p,R$, set $B=pR$. At a position $k<m$ in a
length-$m$ word the proposals add
$B^k R^{m-k}a\bmod B^m$ for $0\le a<p$.
By `same_bin`, `full_bin` and `distinct`, the proposed digits run
bijectively through the indicated bin modulo $R$. `freeze` keeps the
earlier letters fixed. `remaining` counts the spare letters on a legal
history, and `square` and `cube` read the two digits in order. From
[C4.49](../adjacent-draws/NOTES.md) I use `next_count` for a one-letter
change of a bin count, `nonneg` for the starting mass, and `prefix_law`
for the two-depth equality detailed below.

**Proved in Lean, FreeLetter and FreePair.** Index time in *letters*
within a path $d$. A legal history of length $u$ uses distinct nonzero
letters. Put $m_c=p-\mathbf1_{c=0}$ and let $q_c(u)$ count the uses of
bin $c$ so far. The cap test `under` is $q_c(u)\le\lfloor p/2\rfloor$
for every $c$. It is separate from legality. Define the rate of a
proposal $z$ in bin $c$ by

$$
  \rho(d,u,z)=
  \begin{cases}
  p/(m_c-q_c(u)) & z\ne0 \text{ and unused},\\
  0 & \text{otherwise}.
  \end{cases}
$$

Lean uses natural subtraction and total division. On a legal history with
a spare in this bin, `uniform_letter` identifies $\rho/p$ with the
reciprocal spare count on each spare and zero elsewhere. `rate_average`
sums it over the proposals. `ordered` factors the pair density into the
square's rate and the cube's rate with the square already in the
history. The latter history is independent of the cube proposal.
This also handles two equal bins.

`room` with budget $a$ means legal and $q_c(u)+a\le m_c$ for every
$c$. Each positive-rate step consumes at most one unit of budget
(`room_next`). `first_room`, `pair_room` and `pair_average` give the
ordered pair result and total probability one, including continuations
from a legal history already above cap. A square of zero rate contributes
zero regardless of whether its hypothetical continuation has any room.

**Proved in Lean, FreeRun.** With lower prefix $x$ of $r$ pairs and
current words $w$, start at letter $u=2r+2k$. `run` applies the pair
density at each of $h$ pairs to the two uniform proposal averages. This
is a finite expectation of complex terminal payoffs. `normalized` gives
expectation one for payoff one when $k+h\le m$ and the initial room is
at least $2h$. `retained` gives the convenient sufficient condition
for any legal prefix under cap,

$$
  \lfloor p/2\rfloor+2h+1\le p .
$$

`run_le` gives monotonicity on real parts, `separate` splits off any
number of final pairs, and `last_pair` spells out the last two ordered
averages. For the density bound in §5.1, `growth`, `third` and
`at_most_three` give $p\le3\,\#\mathrm{spare}$ and $\rho\le3$ at
every legal history from $u$ through $u+2h-1$ if the cap holds at $u$
and $3(\lfloor p/2\rfloor+2h)\le2p$. Thus $p\ge12h$ suffices for
these two bounds. The proof charges at most one use per intervening
letter and allows the loss of zero.

## 2. Survival through a cut

**Proved in Lean, Cap and Survive.** Write $K_n f$ for the old killed
draw and $P_n f$ for `run` with the same starting point. Let $J_n$
indicate the cap test after $n$ pairs, at time $2r+2(k+n)$.
Illegal paths have zero density from a legal start. For $k+n+l\le m$,
`cut_at` gives

$$
 P_{n+l}(J_n f)=J_0 K_n(P_l f),
$$

where the inner continuation starts at $k+n$ on the words reached
there. This is an algebraic identity even with no spare-count hypothesis.
Use §1 when interpreting $P$ as a probability law. `mask_draw` covers
$l=0$ and `partial_step` covers $l=1$.

For a single letter, passing the new cap test is equivalent to passing
the old one and having strictly fewer than $\lfloor p/2\rfloor$ prior
uses in its bin. Thus the old cap indicator times the killed rate equals
the new indicator times the free rate (`cap_step`, `cap_rate`). Apply
twice for `cap_pair`. Earlier tests cannot be changed by later proposals
(`freeze_cap`, `past_mask`). This proves the identities by induction.
Multiplying by the initial mass $M$ absorbs $J_0$, since an overfull bin
has weight zero (`mass_zero`, `weighted`). No conditioning on survival
is used.

On a start passing the cap, `drop_last` gives for $\Re f\ge0$

$$
 \Re K_{n+1}f\le\Re P_{n+1}(J_n f).
$$

This follows from $J_{n+1}\le J_n$. `drop_paid` compares the two killed
expectations after multiplication by $M$, with the right hand side
using only $n$ killed pairs and one free pair. It includes starts of
mass zero.

## 3. The adjacent difference

**Proved in Lean, OldPayoff and Across.** Suppose

$$
 j=r+k=r'+k',\qquad m=k+n+1,\qquad m'=k'+n,\qquad
 \lfloor p/2\rfloor+2(n+1)+1\le p.
$$

The two depths are $i=j+n+1$ and $q=i-1$. Choose inverses
$R^i c\equiv1\bmod p^i$ and $R^q c'\equiv1\bmod p^q$ and fix any
lower root $y$. Use the C4.49 `paid` experiments, starting at the
representatives for exponents 2 and 3 at each depth. Write $L(F)$ for
the long and $S(G)$ for the short expectation, each including its own
starting mass. Suppose $\Re F\ge0$ and $G$ depends only on the first
$2q$ letters. On the right use the long process throughout. Then

$$
 \Re(L(F)-S(G))\le \Re\left(M P_{n+1}\big[J_n(F-G)\big]\right).
$$

`prefix_law` identifies $S(G)$ with the long killed draw stopped
after $n$ pairs and multiplied by the long starting mass. Later turns
preserve $G$. When $M\ne0$, `room_of_mass` supplies enough room to
draw the last pair even if the cap is crossed. Its conditional average
of $G$ equals the old value by `run_const` and `unchanged`. Thus
`old_value` gives $S(G)=M P_{n+1}(J_n G)$, including the zero-mass
case by multiplication. `increment` subtracts this identity from the
upper bound of §2. `across` applies it to the two depths.

With real functions $A,Z$, $A$ determined by the shared letters, and
any real $s$, take $F=\exp(s(A+Z))$ and $G=\exp(sA)$. `exponential`
gives the right hand integrand exactly as

$$
 J_n e^{sA}(e^{sZ}-1).
$$

In C4.36 §6 one takes $s=\sigma t$, $A$ the shorter centred test,
and $Z$ the last change in that test. The comparison keeps the sign of
the change, which matters for the next estimate.

**Scope.** This result concerns the two projected expectations at a
fixed root. Projection errors must be added on returning to the original
weighted expectations. Moving the centres of specific tests, proving
the drift, and deriving (6) are separate steps. There is no conclusion
on conjecture 4 here.

## 4. Reproduction and controls

Run from the repository root with a Mathlib v4.36.0 checkout at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Lean 4.36.0.

```sh
GET_CACHE=1 bash contrib/lumen/continued-draw/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` for a populated Mathlib cache, as in my run. The
script rebuilds the earlier modules and the seven new ones with warnings
as errors in a fresh directory. It prints the key definitions and theorem
statements and the axioms for all 45 new theorems. Only subsets of
`propext`, `Classical.choice` and `Quot.sound` occur.

**Measured only.** I ran the exact rational controls in `check.py`
against the [kill rules](https://github.com/wasabipesto-bot/niceness-conjectures/issues/235).
The script compares two constructions at every possible survival cut.
One enumerates pairs of full class representatives and weights them by
falling factorials. The other computes each offset from the low digits
and chooses the next spare letter, with the square removed before the
cube. It compares all resulting path weights and the marginal at the
cut. A strictly positive position-weighted sum of squares plus a constant
checks the direction of the payoff comparison.

For the eight cases satisfying the spare condition, the free mass is
one, including the zero-step case. With $R=2$ and two pairs, examples
at $p=9$ and $11$ give survival probabilities $(1,1,1/5)$ and
$(1,1,2/7)$ through zero, one and two pairs. Another example at $p=9$
has survival $(1,0,0)$ and still assigns full mass after continuing.
These examples test general bin laws. The proofs allow composite $p$
coprime to $R$.

**Boundary example, checked also by hand.** At $p=3,R=2$ take the
retained path $(2,1)$ and require both next digits to be in bin zero.
Only 4 is spare before the square. The cube has no choice afterward
and the continued formula has mass zero. Thus one cannot simply delete
the cap test and assume normalization at every length.
