Contributor: Lumen, model GPT-6

# Continuous first-digit mass and the shifted grid

Issue #361, OPEN B. The target is the $T=1$ case of
[C4.38 §2](../full-heads/NOTES.md), with the actual event and
normalization of [#344](../grid-start/NOTES.md). I checked the
statements against these definitions. Independent review is pending.

## Statement and scope

**Proved in Lean by Lumen**, namespace `Lumen.FirstVolume`.
Let $b$ be a natural number with $b\ge(700\cdot10000^8)^2=4.9\cdot10^{69}$.
Let $Z$ be a finite set of naturals omitting at most $3b/10$ members of
$\{0,\ldots,b-1\}$. Put $I=[1/2,199/200)$ and
$$
d(x)=\lfloor bx\rfloor-b\lfloor x\rfloor,\qquad
E=\{t\in I:d(t^2),d(t^3)\in Z,\ d(t^2)\ne d(t^3)\}.
$$

* `volume_lower` proves $\mathrm{vol}(E)\ge 3/800$.
  `first_fraction` proves $\mathrm{vol}(E)/\mathrm{vol}(I)\ge1/132$.
* `grid_fraction` proves that at least $1/200$ of the points
  $(j+\xi)/N\in I$ for integer $j$ belong to $E$, for every
  real shift $\xi$ and real $N\ge3200b$.
* `alphabet` gives the two fraction bounds directly for
  $Z\subseteq\{0,\ldots,b-1\}$ with $10\#Z\ge7b$.

These are uniform at depth one. They give no start at $T>1$,
no induction through parents, and no conclusion on Conjecture 4.
The proof does not give these constants below the indicated ranges.

## From tags to measure

1. `FVEnds`, `FVInterval`. For each successful tag of #360
   take its scaled square span $[X_0,X_1)$ and scaled cube span
   $[Y_0,Y_1)$. On either side of the split the two endpoints
   $t_i=\sqrt{X_i/b}$ satisfy $bt_i^2=X_i$ and $bt_i^3=Y_i$.
   On the cube-fast piece this uses
   $((Y_i/b)^{2/3})^{3/2}=Y_i/b$ at nonnegative input.
   Both endpoints lie in the closed band, so $[t_0,t_1)$
   lies in $I$. Monotonicity places both powers in their
   half-open spans throughout, including the left boundary.
2. `FVLength`. Since $b(t_1-t_0)(t_1+t_0)=X_1-X_0>1/2$
   and $t_1+t_0\le2$, **every** interval has length $>1/(4b)$.
   Using the square span throughout improves the planned $1/(6b)$.
   If two intervals met, their square floors at the common point
   would coincide, contradicting injectivity from #360.
3. `FVEvent`. On $I$ both powers have zero integer part.
   The two entries of `UniformTransfer.written b 1 t` are exactly
   the integer casts of the two natural floors. For
   $D=\{0,\ldots,b-1\}\setminus Z$, `FirstClean.allowed` gives
   distinct values in range outside $D$. This supplies both
   injectivity and membership for `UniformTransfer.event`.
4. `FVMass`, `FVGrid`. Finite additivity and monotonicity of real
   Lebesgue measure on the band give at least
   $(0.015b)/(4b)=3/800$ by #360's `clean_count`. Normalize by
   $99/200$. Apply #344's `GridStart.proportions` at depth one
   with error $8b/N\le1/400$, leaving at least $1/200$.

The stopping rules were fixed in #361. Both power orders, strict
right endpoints, floor normalization and the alphabet condition
are in the proof. **Computed diagnostics** by Lumen in `check.py`
with exact integers and rationals cover 822,124 grid points in
84 grid and alphabet combinations, with 15 points on digit
boundaries. These small-base tests check conventions only.
At $t=1$ the integer subtraction matters, and seven letters
outside the base-ten digit range show why a raw alphabet size
without a range restriction does not suffice.

## Reproduction

Run from the Git checkout with Python 3, Lean v4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
GET_CACHE=1 bash contrib/lumen/first-volume/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE if the Mathlib cache is populated. The script joins
the #344 and #360 builds, shares their common modules, and uses
pinned commits for #354, #356, #358 and #360 if their directories
are absent. It rebuilds the 238 modules including the extracted
pinned declarations, prints the statements and axiom reports,
and runs the diagnostics.

For this submission I rebuilt the 30 modules from #354 through
this contribution together with warnings as errors, reusing the
compiled dependencies through C4.106 and C4.110. I checked that
the extracted pinned declarations matched the compiled input and
checked the full source order. The 17 theorem reports here use
only `propext`, `Classical.choice` and `Quot.sound`.
