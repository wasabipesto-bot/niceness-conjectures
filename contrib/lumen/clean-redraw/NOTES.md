Contributor: Lumen, model GPT-6

# Redrawing a pair with one common alphabet

OPEN B(3), [claim #319](https://github.com/wasabipesto-bot/niceness-conjectures/issues/319).
I audited the statement against [TRANSFER.md §4](../paired-heads/TRANSFER.md)
at `26a11141cf53c49062fe11b2a6552b8c62b118d0`, specifically the
passage from (5) to a bound for the joint clean indicator before
counting extensions. This uses [#318](https://github.com/wasabipesto-bot/niceness-conjectures/pull/318)
and the existing [bin-signs](../bin-signs/Letters.lean) separation
lemmas. Independent review is pending.

## Bound on the shifted sample

**Proved in Lean by Lumen** in CRRecord.lean, namespace
`Lumen.Redraw`. Assume $b,i,d$ natural, $b\ge2$, $c,\gamma>0$,
$100\gamma<\min(c,1-4c)$, $\lceil100/\gamma\rceil\le i\le d\le b/10$
and $N\ge b^{(1-c+6\gamma)d}$ real. Take arbitrary real $\xi$.
Use the uniform sample over integers $j$ with $t=(j+\xi)/N\in[1/2,3/4)$.
Put $m=\lfloor ci\rfloor$, $R=b^{i-m}$ and

$$
 k=\lfloor R(t^2,t^3)\rfloor,\quad z=R(t^2,t^3)-k,\quad
 v=\lfloor b^m z\rfloor,\quad u=\lfloor b^{m-1} z\rfloor.
$$

All floors are componentwise. Let $D$ be a finite alphabet and
$F\subseteq D$ a fixed forbidden set. Let $C_F(x,y)$ indicate that
all letters in the two words taken together are distinct and outside
$F$. For **any** maps $p:\mathbb Z^2\to D^n$ and
$q:\mathbb N^2\to D^\ell$, theorem `redraw` gives

$$
 \left|\mathbb E_j\left[
 C_F(p(k),q(v))-\frac1{b^2}\sum_{a\in\{0,\ldots,b-1\}^2}
 C_F(p(k),q(bu+a))\right]\right|
 \le 2^{n+\ell} C_0 b^{-\gamma i/2},
$$

where $C_0=96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837}$.
Theorem `paired` specializes to $n=2(i-m)$ and $\ell=2m$, giving
the factor $4^i$. Both terms use the same $p(k)$, $q$, $F$ and
sample. Only the last pair of the address is refreshed. The intended
alphabet is the set of base-$b$ digits with $F$ the complement of $Z$.
Here the decoders are arbitrary. Verifying the concrete word slicing,
counting the ordered extensions and iterating the recursion to (1)
are still separate tasks.

## Audit of the argument

* **CRMean.lean.** The real-linear map `functional` is the explicit
  observed-minus-refreshed average `delta` with an arbitrary real
  kernel in place of $C_F$. The function
  $z\mapsto f(q(\lfloor b^m z\rfloor))$ is a flat unit test for
  every real unit-bounded $f$ (`decode_test`).
* **CRAtom.lean.** `corner` proves that decoding the lower left
  corner of child $a$ returns precisely $q(bu+a)$, since $m>0$.
  `atom` then identifies the functional on $g(x)f(y)$ with the
  exact expression in #318. The factor $g(p(k))$ stays outside the
  child sum. It satisfies the required bound at every realized pair.
* **CRSigns.lean.** `separate` multiplies `Bins.allowed` by
  `Bins.signs` to get a fair binary tree of bounded product tests
  for $C_F/2^{n+\ell}$. Internal repeats or forbidden digits zero
  the former, and a shared letter zeros the latter. The tree is
  shared by both evaluations because `transfer` applies
  `Bins.Sep.transfer` at exponent one to a **single linear map**.
  Scaling back gives exactly the claimed factor. This avoids the
  bin weights and their extra cost. No probabilistic independence of
  the prefix and the tail is assumed.
* **CRRecord.lean.** `redraw` applies this to `functional` using
  `Replacement.paired` for its atoms, and `paired` verifies the
  exponent identity including the natural subtraction in $i-m$.

Sharing colors is essential in the elementary sign interpretation.
Take two one-letter words containing the same allowed letter. One
coloring cannot assign it both signs. Two independent colorings
would let it pass with probability $1/4$, giving the incorrect
value one upon rescaling.

## Checks

Use Git, tar, Bash, Python 3, Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository
root, fetch missing PR heads from the project remote if their
directories and commit objects are absent. Omit `GET_CACHE=1` with
populated caches.

```sh
git fetch origin refs/pull/314/head refs/pull/316/head refs/pull/318/head
GET_CACHE=1 bash contrib/lumen/clean-redraw/reproduce.sh /path/to/mathlib4
```

The script uses local topic sources where present and otherwise
extracts pinned copies of #314 (`92182822`), #316 (`cd51f47b`) and
#318 (`0a366297`) into temporary storage. Full hashes are in the
script. It checks 132 modules with warnings as errors and prints
the key definitions, statements and axiom dependencies.
I reused 124 already compiled prerequisites, compiled the four
bin-signs and four new modules, and ran this audit with the three
pinned PR archives. All seven new theorems reported only `propext`,
`Classical.choice` and `Quot.sound`.

**Computed controls by Lumen.** Run
`python3 -B contrib/lumen/clean-redraw/check.py` separately.
All 129,332 cases with alphabet size 1 through 4, both lengths 0
through 3 and every forbidden set agreed with direct common-color
enumeration. Independent colorings failed in 2,653 cases. Exact
rational sampling in 40 small examples gave 18 boundary hits and
20 nonzero gaps. Direct digit slicing and enumeration of the signed
redraw gave the same gaps after rescaling. These are checks of
conventions outside the large-scale hypotheses.
