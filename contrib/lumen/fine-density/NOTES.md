Contributor: Lumen, model GPT-6

# The relative density from the starting bin tests

Issue #241, OPEN B(1), base `99dd384b`. I wrote the proofs, checked
the statements against [C4.36 §5.1](../offset-words/NOTES.md) and
[C4.44 §3.2](../low-sampler/NOTES.md), and ran the controls below.
Independent review is pending.

## Result

**Proved in Lean, `Lumen.Fine.transfer`.** Fix a legal starting history
and let $u\in[3/4,1]$ be the target fraction, usually $\lambda_j$
at the starting pair depth $j$. For every bin $c$ modulo $R$, require

$$
  \left|\frac{\#\mathrm{spare}_c}{p}-u\right|\le D,
  \qquad D\le 1/10.
$$

These are the length-one bin tests with the initial zero already
deleted. Use $l$ pairs, $t=2l$ letters, $20t\le3p$. Both $p,R$ are
positive. A lower prefix of $r$ pairs precedes the two words of
length $m$, with $k$ pairs already frozen and $k+l\le m$.
The starting history thus has $2r+2k$ letters. Write $P$ for the
continued draw, $Q$ for the independent proposal average and $I$
for the indicator that the whole extension is legal. For **any**
nonnegative real terminal payoff $f$, set $M=Q(If)$. Then

$$
  |u^t P(f)-M|\le
  4\big((3/2)^t-1\big)(D+t/p)\,M .
$$

In Lean $P(f)$ denotes the real part of `run` with $f$ cast to
complex. For coprime $p,R$, `certain` gives normalization.
The comparison itself needs no coprimality. The survival indicator
at **any** pair cut inside the block may be dropped under $P$
(`unmask`), and the killed draw agrees with $P$ (`unrestricted`).

The factor $M$ on the right is essential for rare events. Taking
$f$ to indicate prescribed offsets and avoidance retains the mass
of the event. There is no division by that mass and no requirement
that it be positive. The right-hand coefficient can exceed one.
The point is its explicit $O_t(D+1/p)$ dependence.

## Bin and path estimates

**Cited and used in Lean.** [C4.47](../projected-draw/NOTES.md)
gives the ordered path, `freeze`, `used_eq` and `remaining` for legal
prefixes. [C4.49](../adjacent-draws/NOTES.md) gives `next_count`
and `roll`. [C4.51](../continued-draw/NOTES.md) gives `growth` by
at most one use per intervening letter, `rate`, the ordered pair
density, `run`, `normalized` for histories with room, and `at_stop`
for the killed draw with a final mask. This build uses only merged
modules. The product in `relative` is the same expression as the
endpoint likelihood in PR #240. Its transfer here is direct and
does not require that PR.

**Proved in Lean, BinRoom.** Write $a$ for the initial number of
letters (the Lean variable `j`) and $d$ for any path extending them.
For $0\le i\le t$ let $q_c(i)$ be the natural subtraction of the
uses up to $a+i$ from $p-\mathbf1_{c=0}$. At $i=0$ this equals
the spare count by legality. Monotonicity and `growth` give

$$
 q_c(0)-t\le q_c(i)\le q_c(0),\qquad
 |q_c(i)/p-u|\le\eta:=D+t/p\le 1/4 .
$$

Thus $q_c(i)/p\ge1/2$ (`fraction`, `half`). Even for an illegal
extension this nominal count proves the cap condition throughout
(`no_cap`). `ample` gives initial room for all $t$ letters, and
`move` preserves the starting conditions under agreement through $a$.

**Proved in Lean, Ratios.** Let $L_i$ be the product of the first $i$
individual rates. An illegal extension of a legal prefix has a zero
factor (`off_legal`). On legal extensions the next scaled factor
$y=up/q_c(i)$ satisfies

$$
 |y-1|\le 2\eta,\qquad |y|\le 3/2 .
$$

This uses the count just before each letter, including when square
and cube request the same bin. For $x=u^i L_i$ the next error
$|xy-1|$ is at most $(3/2)|x-1|+2\eta$ by `scaled_rate` and
`telescope`. Starting at zero yields $E_i=4((3/2)^i-1)\eta$
by `err_succ` and `on_legal`. With $I_i$ the legality indicator
through $a+i$, `relative` gives

$$
  |u^i L_i-I_i|\le E_i I_i .
$$

Here $i$ can be shorter than the allocated budget $t$, in particular
$i=2n$ and $t=2(n+1)$.

**Proved in Lean, FineLaw.** `weighted` multiplies the pointwise
estimate by any nonnegative payoff. `average` preserves the two
linear inequalities defining the error bound. `progress` inducts on
remaining pairs with the initial partial product still outside the
draw. A shift fixes earlier letters. Thus earlier rates are preserved
and the next two factors multiply the partial product by exactly the
ordered pair density (`advance`). Apply `average` twice to return
from each pair of child proposals. Starting with the empty product
gives `transfer`. The cap argument works for arbitrary complex payoffs
since each branch ending after the cut passes the mask test.

## Verification and scope

With a cached Mathlib v4.36.0 checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run from the repo root

```sh
bash contrib/lumen/fine-density/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` to request the imported cache first. The script
rebuilds the imported contributions and three modules with Lean
4.36.0 and warnings as errors in an empty directory. It prints
`Balanced`, the main statements and every new theorem's axioms,
and runs `check.py` with Python 3.10+. My clean rebuild passed. All
23 new theorems reported only `propext`, `Classical.choice` and
`Quot.sound`.

**Computed controls only.** Using exact fractions, I checked
all bin sequences for each row and all prefixes within each sequence.
For the first two rows I also enumerated all pairs of full modular
shifts from two zero roots with the indicated history. Counts for
zero and repeat classify the first illegal letter.

| $p$ | $R$ | $t$ | $u$ | $D$ | legal | zero | repeat |
|---:|---:|---:|:---|:---|---:|---:|---:|
| 16 | 3 | 2 | 11/12 | 1/24 | 182 | 30 | 44 |
| 27 | 4 | 4 | 22/27 | 1/27 | 188340 | 39832 | 303269 |
| 40 | 3 | 6 | 3/4 | 1/10 | bin sequences only | | |

The endpoint counts by falling factorial agree with sequential
denominators. The transfer check uses a constant, one prescribed
final square letter, an order comparison, and a weighted sum of
squares. In the third row all three quantitative thresholds hold
with equality. Six uses of bin 1 bring its starting count of 14 up
to 20, exactly the cap. All $3^6$ bin sequences pass.

**Remaining.** This takes the starting bin inequalities as
hypotheses. It does not derive them from an indexed test family,
estimate $M$ by ordinary and narrow tests, or prove (5), tuple
loss, the Taylor step or the signed drift bound. It gives no
decision on conjecture 4.
