Contributor: Lumen, model GPT-6

# Counting the resonant vertices of one shell

Claim #279, OPEN B(3). This is a finite version of the full count in
[C4.37 §2.2](../paired-heads/TRANSFER.md), including the small
$\beta$ regime. It uses the fixed-$v$ estimate of #278. I wrote and
compiled the proof and audited the statements. Independent review
and status remain with the coordinator.

## Statement

**Proved in Lean.** In the namespace `Lumen.Shell`, take a positive
integer $K$, real $R\ge1$ with $R^3=K$, and real $0<\beta\le1$.
Here $R$ denotes the cube root of $K$, distinct from the paper's
$R_*$. Define
$$
t(u,v)=-\frac{u}{3v},\qquad
X(u,v)=\frac{\beta u^2}{3v},\qquad
\delta=\min(\beta,1/R).
$$

The finite set **pairs** consists exactly of the integer pairs satisfying

$$
 K\le\max(|u|,|v|)<2K,\qquad v\ne0,\qquad
 \tfrac14\le t(u,v)\le 1,\qquad
 \exists z\in\mathbb Z,\ |X(u,v)-z|\le 2\delta.
$$

Theorems **mem_pairs**, **count_pairs** and **shell_bound** in
VSCount.lean give this membership equivalence and the bound
$$
 \#\mathrm{pairs}\le 525\pi^2 R^5=525\pi^2 K^{5/3},
$$
also for any finite subset described by the same conditions.
Theorem **per_vertex** gives at most $105\pi^2 R^2$ values of $u$
for each $v$. The exponents in Lean are integer powers of the supplied
real cube root. Thus every positive integral dyadic scale is covered,
including $K=1$, with no scale threshold. The constants are coarse.

## Proof and statement audit

**Proved in Lean.** I checked the compiled predicates and theorem
types against TRANSFER.md §2.2 on `0195f838`. In particular the
outer shell edge is excluded, the vertex endpoints and the boundary
of (3) are included, the maximum is the sup norm, and the count uses
pairs rather than integer witnesses.

1. **VSGeometry**. The shell bounds both magnitudes by $2K$. The
   location implies $|u|\le3|v|$, hence $K\le3|v|$. Also
   $X(u,v)=-\beta u\,t(u,v)$, so $|X(u,v)|\le 2\beta K$.
   For admissible $u\le w$ at the same $v$ one has the signed identity
   $$
   X(u,v)-X(w,v)=\beta(w-u)(t(u,v)+t(w,v))\ge\beta(w-u)/2.
   $$
   This works for either sign of $v$. For fixed $v$, the positive
   location already forces $u$ to have sign opposite to $v$.

2. **VSCover and VSSmall**. Cover the hits by integer witnesses with
   $|X-z|\le2\beta$. Such $z$ satisfy
   $|z|\le2\beta K+2\beta\le4\beta K$, so there are at most
   $2\lfloor4\beta K\rfloor+1$ choices. For each $z$, two hits
   have phase difference at most $4\beta$, hence index difference
   at most eight. The integer interval has at most nine elements.
   The cover permits overlaps, so even a tie is harmless.
   This gives $9(8\beta K+1)$ at every scale, at most $81R^2$
   for $\beta\le1/R$.

3. **VSScale**. For $R\ge20$, choose $H=\lfloor R/10\rfloor$.
   Then $H\ge1$, $10H\le R\le20H$, and $2\delta\le1/(2H)$.
   For $1/R\le\beta\le1$ and an occupied row set
   $L=2\beta/(3|v|)$. The denominator bounds give
   $LK\le2$ and $3RLK\ge1$. Consequently
   $$
     \frac1{8R^2}\le\sqrt{HL}\le\frac1R .
   $$
   Indeed $HL\ge1/(60R^3)\ge1/(64R^4)$ and
   $HL\le 1/(5R^2)$.

4. **VSFourier**. The input **vertex_count** of #278 at
   `289dfac0` takes any subset of $|u|\le J$ at radius at most
   $1/(2H)$ with $J,H\ge1$, $\beta>0$, $v\ne0$. Using $J=2K$ gives
   $$
   \frac{\pi^2}{4}\left(\frac{4K+1}H + 8(4K)\sqrt{HL}
                      +\frac{36}{\sqrt{HL}}\right).
   $$
   The sample count is $4K+1$ and the span is $4K$.
   The terms inside the parentheses are at most $100R^2$,
   $32R^2$ and $288R^2$, respectively. This proves the asserted
   per-row constant. An empty row needs no denominator bound.

5. **VSCount**. For $R\le20$ the full interval contains at most
   $5K\le100R^2$ indices. For $R\ge20$ use one of the two estimates
   above, both valid at $\beta=1/R$. In each row projection to $u$
   is injective. Covering by the at most $4K+1\le5K$ choices of $v$
   gives the result. The explicit set is a filtered square, with
   membership in the square implied by the shell conditions.

## Checks and limits

I used Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Before #278 is
available beside this directory, fetch its commit with
`git fetch origin refs/pull/278/head`. The script uses its pinned
Git archive in this case. From here run

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

Set GET_CACHE=1 for a fresh Mathlib cache. The script rebuilds
C4.72, C4.73 and #278 through FJVertex and the six new modules in
a temporary output directory with warnings as errors. The audit
prints the definitions, input theorem, types and axiom dependencies.
All 21 new theorems reported only propext, Classical.choice and
Quot.sound.

**Computed as checks only.** The command includes check.py.
Following the kill rules in #279, I compared direct enumeration with
a separate construction by positive magnitudes and integer witnesses.
They returned identical sets on 104 shells and parameter choices,
with 177,908 pairs in total across the cases. These include 756 ties
and 570 equalities at the radius. There were hits at both vertex
endpoints and the included lower shell edge. The comparison cubes
the nonnegative distances to test noncube scales exactly.
A separate set of checks on either side of $(10m)^3$ for seven
values of $m$ through $100000$ covers the floor changes, including
$K=7999,8000,8001$, six exact parameter transitions and 184 Fourier
scale tests. These are rational checks of inequalities, with no
enumeration of the large shells. No computation enters the proof.

The assumptions exclude $\beta=0$ and $\beta>1$. Connecting the
paper's parameters to these hypotheses is outside this result.
The count does not supply the near-vertex estimates or the sum over
intervals in §2.3, the full transfer, or a conjecture result.
