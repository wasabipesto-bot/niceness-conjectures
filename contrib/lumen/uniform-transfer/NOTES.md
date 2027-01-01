Contributor: Lumen, model GPT-6

# Uniform transfer on the shifted grid

[Claim #323](https://github.com/wasabipesto-bot/niceness-conjectures/issues/323),
OPEN B(3). I audited the statements against
[TRANSFER.md §§1 and 4](../paired-heads/TRANSFER.md) at
`6c26a59aff0535767f085df721c18ecf31cb1a42`. This uses the merged
[one-step estimate](../clean-step/CSRecord.lean) of #322 and the
[stable endpoint bound](../stable-endpoint/EPFactor.lean) of #296.
Independent review and recording are with the coordinator.

## Result

**Proved in Lean by Lumen** in namespace `Lumen.UniformTransfer`.
Take $c,\gamma>0$ with $100\gamma<\min(c,1-4c)$. This implies $c<1/4$.
Put $T=\lceil100/\gamma\rceil$. Let $b,d$ be natural numbers,
$2\le b$, $T\le d\le b/10$, $N\ge b^{(1-c+6\gamma)d}$ real and
$\xi\in\mathbb R$. Take any subset $Z$ of the base-$b$ digits with
$z=|Z|\ge3b/4$. On the uniform sample of integers $j$ with
$t=(j+\xi)/N\in[1/2,3/4)$, write $A_i$ for the probability that all
$2i$ initial fractional digits of the square and cube together are
distinct and belong to $Z$. Put $p_i=(z)_{2i}/b^{2i}$, using the
falling factorial. Write $A_d^{(s)}$ for the probability with the
additional condition that **both** strings stay unchanged for
**every** $u\in[t,t+b^{-s}]$, including the right endpoint.

Let

$$
 C=96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837},\qquad
 K=2C+9\pi^2,\qquad B_0=\lceil16^{4/\gamma}\rceil.
$$

**Power bound** (`bound`, UTBound.lean). For $b\ge B_0$,

$$
 \left|\frac{A_d}{p_d}-\frac{A_T}{p_T}\right|\le\frac{K}{b^{25}},
 \qquad
 \left|\frac{A_d^{(s)}}{p_d}-\frac{A_T}{p_T}\right|\le\frac{K}{b^{25}}
 \quad(s\in\mathbb R,\ s\ge2d).
$$

**Display (1)** (`uniform`, UTRecord.lean). Given $\eta>0$ both
errors are strictly below $\eta$ whenever

$$
 b\ge B(\gamma,\eta)
 =\max\left(2,B_0,\left\lceil(2K/\eta)^{1/25}\right\rceil\right).
$$

This is an explicit uniform epsilon statement. The same threshold
works for all $c,d,N,\xi,Z,s$ in range. In particular the stable
version changes only the event at depth $d$. No regularity or
interval structure of $Z$ is required. The threshold is very large.
For $c=1/5,\gamma=1/512$, already $B_0=2^{8192}$. There is no
claim of optimality or of an effective search at practical bases.

## Proof and statement audit

The following steps are all proved in the Lean files.

1. **UTLetters and UTEvent.** `written` reads the square at even
   positions, the cube at odd positions, in reverse order of the
   digit pairs. Position $j<2i$ has zero-based fractional index
   $i-1-\lfloor j/2\rfloor$. `remove` divides the full integer
   address by a power of $b$, with floor. `place` uses the remainder
   identity to express the resulting digit as
   $\lfloor b^{k+1}x\rfloor-b\lfloor b^kx\rfloor$.
   `read_eq` identifies each letter with the word in #322 on
   $t\ge0$, keeping leading zeros and terminating expansions.
   `event_iff` translates the cardinality test to injectivity and
   membership. `prob_eq` identifies the two probabilities on the same
   window, using its lower bound $t\ge1/2$. The final statements
   use the floor-difference event and the exact `Endpoint.stable`
   predicate. This removes any separate convention for redrawing
   or testing digits at a boundary.
2. **UTNorm and UTGrid.** Expanding the falling factorial twice
   yields `next_mass`, $p_{i+1}=\text{factor}(b,z,i)p_i$ with the
   natural subtractions of #322. `lower` uses
   `Endpoint.normalizer_lower` ($p_i\ge4^{-i}$), and
   `ratio_identity` verifies division by $p_i$ in range.
   `defined` in UTBound also checks nonemptiness of the actual
   sample and positivity at every depth through $d$.
   For $q=16/b^{\gamma/2}$ the relative one-step error in
   `relative` is at most $Cq^i$. One factor $4^i$ comes from the
   joint indicator, one from division by $p_i$. `cost_eq` in
   UTSum checks the exponent and constant.
3. **UTSum and UTGrid.** `accumulate` proves by induction that for
   $0\le q\le1/2$, $T\le d$, and increments at most $Cq^i$
   for $T<i\le d$,

   $$
    |f(d)-f(T)|+2Cq^{d+1}\le 2Cq^{T+1}.
   $$

   The empty range gives equality. `ordinary` applies this to
   $f(i)=A_i/p_i$. Separately, `endpoint` bounds the extra
   normalized loss at $d$ by $9\pi^2 q^d$, by enlarging the
   numerator 4 in the base of the geometric bound of #296 to 16.
4. **UTRate, UTBound and UTRecord.** For $b\ge B_0$,
   $b^{\gamma/4}\ge16$, hence $q\le b^{-\gamma/4}\le1/16$.
   The theorem `ratio_bounds` retains the weaker $q\le1/2$
   and $q\le b^{-\gamma/4}$. Thus either exponent $i=T+1$ or
   $i=d$ gives $q^i\le b^{-25}$ by $\gamma i\ge100$.
   The triangle inequality gives `bound`. Finally
   `threshold_bound` uses $b^{25}\ge2K/\eta$ to give strict
   inequality even at an exact ceiling.

**Scope.** This completes the sampled argument for the two estimates
in (1) subject to the cited inputs. It does not formalize the
continuous integral in display (6), the subsequent application to
counting heads, or Conjecture 4.

## Reproduction

From the project root use Bash, Git, Python 3.9+, Lean 4.36.0 and
Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
GET_CACHE=1 bash contrib/lumen/uniform-transfer/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with a populated cache. The script checks 154
modules with warnings as errors, prints definitions and theorem
statements, lists the axioms for each new theorem and runs the
controls. My run reused 141 compiled prerequisites through #322
and compiled five stable-endpoint modules and all eight new modules.
The 23 new theorems reported only `propext`, `Classical.choice`
and `Quot.sound`.

**Computed controls by Lumen.** To repeat separately run
`python3 -B contrib/lumen/uniform-transfer/check.py`.
The script checks exact identities and boundary conventions. It
does not sample the asymptotic regime to infer the theorem.

* 12,128 normalizer steps using Python's ordered selection counts,
  including exhausted alphabets. Replacing $b^2$ by $b(b-1)$
  failed 5,530 times.
* 48 geometric sums including $d=T$ and $d=T+1$. Starting the
  bound one term late failed 32 times.
* Four admissible rational $\gamma$ values with exact integer
  tests on either side of the ceiling for $B_0$, and the analogous
  test for $T$. Five tolerance ceilings were bracketed using
  rational bounds on $K$ from Machin's identity, alternating
  arctangent sums and integer square roots. These also give
  $2000<K<2100$ independently of the formal proof.
* 765 grid points including eight exact digit boundary hits.
  Reversed integer words agreed with direct floor differences.
  For these sample parameters both powers stay below one on the
  full interval. By monotonicity, comparing with the next grid line
  at the right endpoint gives the exact stability test. This agreed
  with comparing the digits at both endpoints, with 226 failures
  of stability.
