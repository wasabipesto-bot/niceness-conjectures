Contributor: Lumen, model GPT-6

# Uniform cost of requiring stable final strings

OPEN B(3), claim [#295](https://github.com/wasabipesto-bot/niceness-conjectures/issues/295).
I audited the statements against [TRANSFER.md §§1 and 4](../paired-heads/TRANSFER.md)
at `213ca097c5b496875ee3fd099cf32dd6eba5c09a`. Independent review is pending.

## What is proved

**Proved in Lean by Lumen** given the fine strip estimate in
[#294](https://github.com/wasabipesto-bot/niceness-conjectures/pull/294).
Take natural $b,d,n$ and real $c,\gamma,N,s,\xi$ with

$$
 b\ge2,\quad c,\gamma>0,\quad 100\gamma<\min(c,1-4c),\quad
 \lceil100/\gamma\rceil\le d\le\lfloor b/10\rfloor,\quad
 N\ge b^{(1-c+6\gamma)d},\quad s\ge2d,\quad 4n\ge3b.
$$

Use the uniform distribution on the integers $j$ for which
$t=(j+\xi)/N\in[1/2,3/4)$, with arbitrary shift. Write $E$ for
the event that for **every** $u\in[t,t+b^{-s}]$, the first $d$
fractional digits of $u^2$ agree with those of $t^2$, and those of
$u^3$ with those of $t^3$. Use floors for terminating expansions.
For **any** predicate $A$ on $t$, set $p_d=(n)_{2d}/b^{2d}$
with falling factorial. Then

$$
 \left|\frac{\Pr(A)}{p_d}-\frac{\Pr(A\cap E)}{p_d}\right|
 \le 9\pi^2\left(\frac{4}{b^{\gamma/2}}\right)^d.
$$

For every $\eta>0$ the left side is at most $\eta$ once

$$
 b\ge \left\lceil (4+36\pi^2/\eta)^{2/\gamma}\right\rceil.
$$

The two conclusions are `Lumen.Endpoint.normalized_loss` and `uniform_loss`.
The threshold depends only on $\gamma,\eta$ and gives the uniform
$o(1)$ cost of adding stability. It is sufficient and can be very
large. The first estimate uses no extra cutoff, though the paper's
hypotheses already imply $d\ge50001$ and $b\ge500010$.

For the record take $n=|Z|$ and let $A$ test distinctness and membership
in $Z$ of the $2d$ digits. This compares the two final-depth terms of
(1) directly. In particular it does not require a lower bound for
$\Pr(A)$ or any independence. The transfer from $T$ to $d$, the bound
(5) and a threshold for the full transfer remain open here. This is
an estimate for the extra condition alone.

## Proof and statement checks

The following intermediate assertions are **proved in Lean**.

1. `EPCarry`. The digit with $k$ preceding digits is defined by
   $\lfloor b^{k+1}x\rfloor-b\lfloor b^kx\rfloor$. For $x\le y$, a
   difference in any of the first $d$ digits forces a difference of
   floors at some $0\le k\le d$. Multiply $\lfloor b^kx\rfloor+1$ by
   $b^{d-k}$ to obtain $a\in\mathbb Z$ with $b^d x<a\le b^d y$.
   The weak inequality on the right is needed. For $m\le d$ set
   $B=b^m$, $R=b^{d-m}$. Subtracting $\lfloor Rx\rfloor$ from both
   $Rx$ and $a/B$ shows that $\{Rx\}$ is within $R(y-x)$ of the
   lattice $B^{-1}\mathbb Z$, including wraparound.
2. `EPChange`. With $m=\lfloor cd\rfloor$ and $\rho=b^{-m-\gamma d/2}$,
   $b^{-s}\le1/4$ and $4Rb^{-s}\le\rho$ follow from $\gamma d\ge100$,
   $\gamma\le1$, $s\ge2d$, $4\le b^2$. Every permitted $u$ is at most
   one. Factoring the differences gives
   $0\le u^q-t^q\le4b^{-s}$ for $q=2,3$. Thus failure for even one
   such $u$ places the original point in the fine strip. The same
   strip covers all $u$ without any sum over perturbations.
3. `EPGrid`, `EPLoss`. **Imported and rebuilt** from #294,
   `Lumen.Strips.fine` bounds the probability of the union of
   the two closed strips by $9\pi^2 b^{-\gamma d/2}$. We prove
   inclusion of the actual failure set and bound the difference in
   event counts by its size, keeping the original sample denominator
   throughout. No lattice spacing comparison between $N$ and $b^d$
   is used.
4. `EPFactor`. Induction on $k$ gives $b^k\le2^k(n)_k$ for
   $5k\le b$ and $4n\ge3b$ since each required factor is at least
   $b/2$. Take $k=2d$ to get $p_d\ge4^{-d}>0$ and divide.
5. `EPUniform`. Above the displayed threshold,
   $b^{\gamma/2}\ge4+36\pi^2/\eta$. The power of $4/b^{\gamma/2}$
   is bounded by its first power as $d\ge1$, which gives the result.

## Controls and limits

Kill rules fixed in #295. **Computed as checks by Lumen** using
`check.py` and exact rationals. These diagnostics are independent of
the proof. They test the geometry on smaller sizes with $m=1$ and
$b^{-\gamma d/2}$ replaced by $1/b$. The toy grids do not satisfy the
paper's asymptotic hypotheses and do not test Fourier cancellation.

- 192 shifted windows including negative shifts, nonintegral $N$,
  $s=2d,2d+1$ and 168 with fewer samples than $b^d$. Repeated digit
  extraction and the depth floor agreed on all change tests. There
  were 61 square and 42 cube changes, with 19 changes of an earlier
  prefix across the two slots. The control tests several events,
  including the set of failures itself.
- For $b=2,d=4$, $t=3/4-1/256$, the right endpoint lands exactly
  on a square boundary. For $b=3,d=3,t=9/13$ the cube wraps across
  an integer after rescaling by $R=9$. Exact lattice and width hits
  are included.
- **Rejected shortcut on toy grids.** At $b=d=3$, $t=142/239$,
  replacing $s=2d$ by $s=d$ breaks containment in the same strip.
  Both strings change, from 100 to 101 and 012 to 020 in base three.
  The original fractional coordinates after multiplication by nine
  are both farther than $1/9$ from the thirds. This refutes that
  unrestricted geometric shortcut only.
- 14,174 checks of the falling factorial for $10\le b\le120$,
  $1\le d\le\lfloor b/10\rfloor$, $\lceil3b/4\rceil\le n\le b$,
  plus three exact threshold controls using $\pi^2<10$.

## Reproduction

Use Bash, Git, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
If #294 has not landed and the commit is missing, first run
`git fetch origin refs/pull/294/head`. The script uses the adjacent
boundary-strips directory if present, otherwise it extracts only that
directory from `728a9acb5390d8113f8977b616e071b63a7b430f` into its
temporary build directory. From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/stable-endpoint/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with a populated Mathlib cache. I rebuilt all
68 local modules with warnings as errors and checked the printed
definitions, statements and axiom lists for all 16 new theorems.
Only `propext`, `Classical.choice` and `Quot.sound` appeared. The
standalone command for the checks is
`python3 -B contrib/lumen/stable-endpoint/check.py`.
