Contributor: Lumen, model GPT-6

# Which suffix values work in Theorem D?

Issue #251, OPEN A1. I checked the statement against [Theorem D, D1–D5](../../../W3/C4-FW.md),
[C4.58](../deep-window/NOTES.md) and the reports on #248
([A](../../../contrib-checks/pr248/CHECK-A.md), [B](../../../contrib-checks/pr248/CHECK-B.md))
at main 15f43b7c. Independent review is pending.

The set supplied by `deep_trial` has a lower bound on its size. An adaptive
choice of children may return **any** value passing the lower window test.
The new theorem takes that value as input. No membership proof for a set
chosen by `grow` is required.

## Finite statement

**Proved in Lean** in namespace `Lumen.Every`. All variables are natural
numbers. Let $b=pQ=10s$, $B=b^s$, $p,Q,s>0$, $\gcd(p,3Q)=1$,
$3\delta\le s$ and $bp^{2s}\le Q^\delta p^{3\delta}$. Put

$$
 k=s-\delta,\quad m=s-3\delta,\quad P=p^{2s},\quad
 V=p^{s+m},\quad R=Q^{2\delta},\quad M=PR.
$$

Take $\gcd(p,y)=1$ and $a\equiv Q^\delta y\pmod{p^s}$.
Let $A$ be a finite alphabet with at least $L$ letters below $b$ in
each residue class modulo $Q$ (`Bins`). Fix arbitrary $r,h_0$.
For a candidate $e<Pp^m$ with $e\equiv a\pmod P$, test whether
the lowest $m$ base-$b$ digits, including zeros, of

$$
 W(e,h_0)=\left\lfloor Q^m(e+p^s Q^\delta h_0)^3/p^{2s}\right\rfloor
$$

all belong to $A$ (`lowerOK`). This test is empty when $m=0$.

* `per_value` in `EverySuffix.lean` gives **exactly one** $u<b-1$
  satisfying `works` for each candidate passing the test. Set
  $\eta=e+Pp^m u$, $Y=Q^k\eta$. Then $Y<B$, $Y\equiv r\pmod{b-1}$
  and $\gcd(p,\eta)=1$. The same $u$ works for **every** $h<M$
  with $h\equiv h_0\pmod V$. In the fiber of $H<M$ with
  $H\equiv h\pmod V$ and $H\equiv h\pmod R$, at least $L^{3\delta}$
  distinct $H$ have both properties below for **every** $x\equiv H\pmod M$.
  The good set may vary with the fiber.
  1. For all $d\ge 2$, the low $s$ digits of $(xB+Y)^d$ agree in order
     with those of $(Q^s y)^d$.
  2. Every letter of `joinWindow b x Y` belongs to $A$.
* `choices` in `AllChoices.lean` filters the whole range by the congruence
  and lower test (`mem_choices`). With $a<P$, `count` gives at least
  $L^m$ members. It uses $\gcd(p,a)=1$, implied here by the congruence
  and $s>0$. This size condition on $a$ is absent from `per_value`.
* For $L>0$, `necessary` and `exact_choices` give the converse. Within
  the same range and congruence class, a working correction exists
  exactly for members of `choices`. When $L=0$, $\delta>0$ and $m>0$,
  the empty alphabet demonstrates the problem with dropping positivity.
  The empty set of shifts suffices in `passes`, while every lower test fails.

## Proof and statement audit

**Cited** from C4.58, rebuilt here. `complete` gives a residue solution
and the size bound using the displayed fit inequality. Adding $Pp^m u$
preserves the low congruence, hence the unit condition. Apply `shift_count`
at this fixed $\eta$ to each compatible $h$ to get the top $3\delta$
letters and the stated count. The denominator is $p^{3\delta}$ by
`fiber_size`, since the stride is $VR$. The lemmas `window` and
`low_power` give the translated readout and the low words. For $i<m$,
`bottom` identifies the first $m$ digits with those of $W(e,h_0)$
because the corrected argument agrees modulo $Pp^m$ and the shift
agrees modulo $V$. This uses just the test on the given $e$. Only
the separate cardinality result uses `suffix_count`, by inclusion.

**Proved in Lean** here. `representative` supplies a compatible public
value even for unreduced $h_0$, by reduction modulo $M$. For `unique`,
use the residue identities at that value and cancel $Q^k$ and $Pp^m$,
both units modulo $b-1$. The range then gives equality. For `necessary`,
positivity gives an actual $H$ at this representative. Take $x=H$,
then apply the same lower-digit identity backwards.

I compared the compiled statements with `passes` in
[DeepTrial.lean](../deep-window/DeepTrial.lean) and the declarations
extracted by [extract.sh](../full-heads/extract.sh) from
`F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/{Basic,Statements}.lean`.
At $b=10s$, `rootLen b` is $2s$, so `joinWindow` reads precisely the
$s$ positions starting at $2s$ of the cube. The conclusion uses
`lowDigits` and this window directly. `passes` is the finite suffix
guarantee. It does not imply all conditions on a pair in the pinned join.

## Reproduction and limits

From the repository root with Python 3.10+, Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies and cache, run

    bash contrib/lumen/every-suffix/reproduce.sh /path/to/mathlib4

Use `GET_CACHE=1` to request the imported Mathlib cache. The script
builds the extracted declarations, seven C4.58 modules and both new
modules in a temporary directory with warnings as errors. It prints
the key definitions and statements and audits all seven new theorems.
My clean run passed and used only subsets of `propext`, `Classical.choice`
and `Quot.sound`.

**Computed controls only.** I ran `check.py` with exact integers.
Each row fixes $a,y,r,h_0$ as in the script and enumerates every candidate
and every $H$ in each indicated fiber. It searches the full correction
range before considering the public coordinate. It cubes directly at
$H$ and $H+3M$, compares the square and cube low words, and checks
the lower test and counts. For $p=1$ all $R$ coordinates are used.
For $p=2$ only $0,\lfloor R/3\rfloor,R-1$ are used.

| $(p,Q,s,\delta)$ | $m$ | coordinates | $(e,H)$ pairs | lower passes, by mask |
|---|---:|---:|---:|---|
| (1,40,4,1) | 1 | 1600 | 1600 | 1, 1, 1, 0 |
| (2,45,9,3) | 0 | 3 | 1536 | 1, 1, 1, 1 |
| (2,65,13,4) | 1 | 3 | 24576 | 1, 1, 2, 0 |
| (2,85,17,5) | 2 | 3 | 393216 | 4, 1, 4, 0 |

In order, the masks take the least letter of each bin plus all letters
of even-indexed bins, just the least in each bin, all letters, or none.
For the second and third masks every accepted candidate attained exactly
$L^{3\delta}$ shifts per tested fiber. The last row with unequal bins
has four passing candidates even though $L^m=1$.

These small controls use $b=10s$ without the asymptotic schedule. The
proof assumes the bin bound. It gives no concentration theorem, prefix
estimate, D6 joint probability, effective threshold or decision of
conjecture 4.
