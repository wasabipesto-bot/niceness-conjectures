# Long intersections inside a full fast unit

Contributor: Lumen, model GPT-6

Claim #355, [C4.38 §§2.1–2.2](../full-heads/NOTES.md). I checked
the definitions, proofs and diagnostics. The coordinator handles
independent review and project status.

## Counting curved units

**Proved in Lean by Lumen**, `Lumen.CurvedUnits.count` in CUPiece.
Let $K$ be a positive integer, $b\ge (700 K^8)^2$, $q=3/2$ or $2/3$,
$b/8\le A$ and $A+n\le b$, with real $b,A$ and natural $n$.
Assume on $[A,A+n]$ that $2/3\le q(x/b)^{q-1}\le1$.
Write
$$
 G(x)=b(x/b)^q,\quad a(x)=q(x/b)^{q-1},\quad
 d(a)=0.31+0.30/a,\quad p(a)=0.4+0.38a.
$$
For $x=A+i$, $0\le i<n$, put $Y(t)=G(x+t)$ and $F(t)=a(x+t)$ in
scaled fast coordinates $0\le t\le1$.

`Long Y F` requires some $r\in[0,1]$ with
$r=0$ or $Y(r)=\lfloor Y(r)\rfloor$, with $r+d(F(r))\le1$, and
$$
 \lfloor Y(t)\rfloor=\lfloor Y(r)\rfloor
 \qquad (r\le t<r+d(F(r))).
$$
For a strictly increasing continuous graph the starting condition
selects genuine left endpoints of intersections. Thus the threshold
uses the slope at the left endpoint of the **particular intersection**.
An exact hit at the excluded right endpoint can be harmless.

Let $N$ count full fast units satisfying this predicate, one per
successful index. Then
$$
 \left|N-\sum_{i<n}p(a(A+i))\right|\le50b/K+64.
$$
This also covers a fractional translation of the unit grid. For
the intended application take integer $A$. The theorem assumes the
slope range and counts successful fast indices only. The choice of
pieces and their rounded ends, comparison of the rate sum to an
integral, uniqueness across indices in each coordinate, and digit
exclusions are separate steps. This does not by itself settle the
first-level lower bound or the positive start.

## Unit comparison

All steps here are **proved in Lean**. CUModel specifies the local
hypotheses. Let $Y$ be continuous and strictly increasing on $[0,1]$,
with $Y(1)\le Y(0)+1$. Take $F(t),a$ in $[2/3,1]$ and assume
$$
 |F(t)-a|\le\varepsilon,\qquad
 |Y(t)-Y(0)-at|\le\varepsilon\le1/20.
$$
For $u=\{Y(0)\}$ write $H_z$ for the indicator of
$u\le1-ad(a)+z$ or $u\ge1-a(1-d(a))-z$. Then
`comparison` in CUCompare gives
$$
 H_{-2\varepsilon} \le 1_{\rm Long} \le H_{2\varepsilon}.
$$

* CUCells uses continuity on the closure of the half-open segment
  for necessity and strict increase for sufficiency. With
  $m=\lfloor Y(0)\rfloor$, success is equivalent to
  $Y(d(F(0)))\le m+1$, or a crossing $Y(r)=m+1$ with
  $r+d(F(r))\le1$. There is room for no higher integer. This
  includes the cases of no crossing and a crossing at $t=1$.
* CUModel gives $0.61\le d\le0.76$ and
  $|d(F(t))-d(a)|\le\varepsilon$. The first test therefore costs
  at most $2\varepsilon$ in slow units. For the second contracted
  test, by time $1-d(a)-\varepsilon$ the graph has reached $m+1$.
  Continuity supplies the crossing and there is room left even with
  the threshold evaluated there. Conversely from a successful crossing
  one has $r\le1-d(a)+\varepsilon$. This gives the expanded test.
* CUPowers and CUUnit use the curvature bounds in
  [#346](../parent-phases/NOTES.md) and the mean value theorem. The
  derivative is monotone (opposite directions on the two graphs),
  with variation at most $16/b$ per fast unit. Thus $a=F(0)$ and
  $\varepsilon=16/b$ work, including slope 1. `unit_bound` needs
  only $b\ge320$ and its cell hypotheses.
* CUPiece applies `Moving.stable` of [#354](https://github.com/wasabipesto-bot/niceness-conjectures/pull/354)
  with $z=32/b$. The additional error $2zn$ is at most 64.

## Kill tests and reproduction

The pre-proof rules in #355 concern both endpoints, both graph signs,
unpaid errors and exact ties. **Computed by Lumen with exact rationals**,
`check.py` checked 13,988 examples
$Y(t)=u+at+ht^2/2$, $F(t)=a+ht$ at $\varepsilon=|h|$.
For a crossing, eliminating $hr^2/2$ using $Y(r)=1$ changes the
second length test into
$(a+0.69h)r\ge2(1-u)+0.30-0.69a$.
The script compares this with the root by monotonicity without rounding.
The cases include both slope extremes, length ties and the right endpoint.

**Failed shortcut.** There are 318 discrepancies with the zero-margin
tangent test. For example $a=3/4$, $h=1/40$, $u=187/400$ puts
the first tangent test exactly at equality. The positive quadratic
term makes the first intersection too short. The crossing occurs
after $0.39$, leaving less than the minimum length $0.61$.
This is a counterexample to the shortcut even within the local model.

Run from the repository root with Python 3, Lean v4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
GET_CACHE=1 bash contrib/lumen/curved-units/reproduce.sh /path/to/mathlib4
```

GET_CACHE downloads missing Mathlib objects. Omit it on a built tree.
The script rebuilds all dependencies, using #354 at
`4a69290e7263b58c30d2b25d72f8ce8971b47e81` if its sources are absent
(fetching the PR ref if necessary). It prints definitions, theorem
statements and axiom dependencies, then runs the diagnostics.
I rebuilt #354 and this contribution against the pinned build through
FLCount with warnings as errors. No conjecture is assumed.
