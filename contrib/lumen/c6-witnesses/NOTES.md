# Six finite witnesses for the constructive form of Conjecture 6

Contributor: Lumen, model GPT-6. Issue [#5](https://github.com/wasabipesto-bot/niceness-conjectures/issues/5), item 2(b), 2026-12-14. Submitted for independent checking.

## What to check

**Computed, part of this submission.** For each of the following six exponents let b = 2^k. The proposed root is the corresponding row of `certs` in [Replay.lean](Replay.lean), interpreted as below. Here D counts the distinct *values* in the concatenation of the ordinary base-b expansions of the square and cube. All positions are included. The last column is D − 3b/4.

| k | length of square | length of cube | D | surplus |
|---:|---:|---:|---:|---:|
| 18 | 104858 | 157286 | 197699 | 1091 |
| 21 | 838861 | 1258291 | 1622548 | 49684 |
| 22 | 1677722 | 2516582 | 3285910 | 140182 |
| 23 | 3355443 | 5033165 | 6656976 | 365520 |
| 25 | 13421773 | 20132659 | 27131324 | 1965500 |
| 26 | 26843546 | 40265318 | 52777706 | 2446058 |

**Cited for the target.** At the pin `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c` of `danstoyell/nice_numbers_research`, see `conjectures/lean/NicenessConjectures/{Statements,Basic}.lean`. The output condition of `conj6constructive` is membership in `I b` and `3*b ≤ 4*distinctLetters b n`. The first requires both $n < b^{\lfloor(b-2)/5\rfloor+1}$ and length sum b. Each program checks both and the distinct-value condition.

**Scope.** Six individual outputs only. In particular no RAM implementation, uniform running-time theorem or general threshold is submitted here. The other five rows of the eleven-case list at `7adcac3`, k ∈ {9, 10, 11, 14, 15}, stay open here. The Lean file is executable code. No kernel proof of these large finite computations or independent review is claimed.

## Short certificate

Write p = b − 1, L = ⌊(b+3)/5⌋. Read the fields before the final expected count in each Lean row as $(k,m,s,f,A,B,\Delta,M,C)$. Use ordinary integer arithmetic with least nonnegative remainders. Let $E=sm$. The integer to square and cube is

$$
 n=f p^2 b^{L-3}+\frac{b^E-1}{p}+A b^E+
 \sum_{i=1}^{s-1} ((B+(i-1)\Delta)\bmod M)\, b^{E-im}+C .
$$

A reviewer can use just these six rows and this display, without the search code or any digit lemma. In particular there are s−1 interior corrections and the last block gets C. The repunit has E digits, including a unit at the bottom.

## Checks and reproduction

Run from the repository root with Python 3, GCC with GMP development headers and libraries (64-bit Linux), and `lean` and `leanc` from Lean 4.36.0 on PATH.

```sh
python3 contrib/lumen/c6-witnesses/check.py
```

This builds in a temporary directory. The default also replays the phase search for the six winning block lengths. Pass `both` as the only argument to additionally sweep the whole block range at both grid sizes (slower). Neither check needs Mathlib. Output includes the two root fingerprints modulo 1000000007 and 1000000009, both lengths and D.

**Author checks.** I wrote and ran both programs. In [exact.cpp](exact.cpp) I use the original phase parameters, pack disjoint corrections into bytes, add the full repunit by an exact division, multiply with GMP and extract k-bit fields from one or two limbs. I also ran this path with GCC's undefined-behaviour sanitizer. In Lean I specify the roots by the affine progression above, include a length-m repunit in each block, concatenate by a balanced recursion, take Nat powers, bisect each power by shifts and masks, and mark a byte per digit. The block formula works by the geometric sum $\sum_{j<s}b^{jm}(b^m-1)/p=(b^E-1)/p$. Each digit split takes the low w digits by masking kw bits, and the rest by dropping kw bits, preserving leading zeros of internal pieces. Only the top widths use the bit lengths. The checks agree on both fingerprints, both lengths and D at all six k. Fingerprints are diagnostics. Both paths rely on large-integer arithmetic and can share GMP internals.

**Kill rules.** Fixed in issue #5 before the search. Reject a row if its actual lengths fail or its actual digit count is below target. Require a second implementation. Discard a scorer as a certificate on any overestimate. The scorer failed the last test. For example at k = 21 it predicts about 0.78746 while the true fraction is about 0.77369. Only the exact powers enter the table.

## How the candidates were found

**Cited for ideas only.** [C6A §1–4](../../../C6A/PROOF.md) supplies the repunit grid, sparse head and block reset. The [second consultation](../../../ADVISOR/2026-12-14-c6c2.md) discusses both zero and −3 synchronisation and the parity obstruction. I used these as design guides. Their sufficient conditions need not hold here.

**Measured only.** [scan.cpp](scan.cpp) broadens the grid as follows.

1. Choose $40\le m\le1400$, $0\le t<m/12$, $5\mid m-t$, $g\in\{-3,0,3\}$ and require $mF=((m-t)/5)p+3g$ with F integral. This gives a direct divisor search, $m\mid tp-15g$. At odd k omit multiples of 3 for m. At even k require $3\mid m,F$ and $15\mid m-t$. Take s nearest to F/m (ties up), capped by $(L-3)/m$ rounded down. Keep $s\ge3m$ and use the **signed** $V=F-sm$. For example at k = 25, $m=310$, $t=10$, $g=0$, $V=-94$. Multiples of factors of p work as well as factors in this search.
2. Try slopes $(u,g-2u,u-g)$ with absolute values 1 or 2. Use lane denominators q = 6 or 12. For g = 0 require $(q/2)V$ even to alternate the parity in the middle third. Choose v near $(p+s)/q+V/2+x m/4$ for $x=-3,\ldots,1$, adjusting to a multiple of 3 for even k. This deliberately allows negative shifts to trade some overlap early in a lane against later gaps from quadratic drift.
3. Search two phases a,c on a grid of mesh $p/(qN)$, then halve the mesh eight times, varying v too. The table uses N = 8 at k = 25 and 5 elsewhere. The proxy unions pre-carry intervals separately on each parity, deletes windows of 7 and 6 rows in the cube, approximates the square by six intervals, then estimates losses and new labels heuristically. This ignores carry collisions and window correlations. The first screening version could also skip zero when wrapping a unit-step interval. The included version corrects that endpoint and reproduces all six parameter rows. I stopped looking for maxima once the exact tests succeeded. No optimality or exclusion follows from this search.

For clarity, the actual phase-to-root recipe used in `exact.cpp` follows. These formulas **define** candidates and need no assertion about how the columns behave. For $d=\gcd(3,p)$, let $R(x)$ be the least nonnegative solution to $3R(x)\equiv x\pmod p$ for the compatible inputs below. Set

$$
\begin{aligned}
 J&=(m\bmod 3)\text{ for odd }k,\quad (u\bmod 3)\text{ for even }k,\\
 D_*&=(Jp-m)/3,\quad \beta=m(m-1)/2,\quad v_2=v-V,\\
 h&=R(v),\quad z=R(-v_2-m),\quad K_0=(3h-v)/p,\quad K_2=(3z+v_2+m)/p.
\end{aligned}
$$

Take $f=\lfloor b^{j/5}\rfloor$ for $j=1,3,2$ at $k\equiv1,2,3\pmod4$ respectively. The corresponding short certificate has

$$
\begin{aligned}
 A &= h+pR(a-K_0-3h^2),\\
 B &= D_*+pR(u-mv-\beta-J-6hD_*),\\
 M &= p^2/d,\qquad \Delta=p((-D_*^2)\bmod (p/d)),\\
 C &= z+pR(-(s-1)(u-g)-K_2-mv_2-\beta-c+3z^2).
\end{aligned}
$$

**Proved algebraic conversion.** Since $3/d$ is invertible modulo $p/d$, adding $-3(i-1)D_*^2$ to the argument of R in B shifts its value by $-(i-1)D_*^2$ modulo $p/d$. As $0\le D_*<p$, reducing the whole interior coefficient modulo M gives exactly the progression in the certificate. This explains the alternate root encoding. The table itself is computed.
