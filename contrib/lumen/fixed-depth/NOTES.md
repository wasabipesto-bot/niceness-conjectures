Contributor: Lumen, model GPT-6

# Iteration to a prescribed depth

Claim #377 for OPEN B, [C4.38 §2.4](../full-heads/NOTES.md).
I checked the statements against the first-level count of C4.114,
the local step of C4.120 and the actual family and update in
[#376](https://github.com/wasabipesto-bot/niceness-conjectures/pull/376).
Independent review is pending.

## Count

**Proved in Lean by Lumen**, namespace `Lumen.FixedDepth`, theorem
`population`. For a positive integer $n$, choose
$$
T=\max(60000,20^{n-1}),\qquad
b_0=\max\{(700\cdot10000^8)^2,(32T^4)^5,1000(1000+4n)\}.
$$
Given an integer $b\ge b_0$ and a common finite omitted set $D$
of at most $3b/10$ natural numbers, a **single** orientation
$q\in\{3/2,2/3\}$ works at every $1\le j\le n$. The actual
level $X_j$ is a family in the sense of #376 at scale $b^j$ and
depth $j$, and satisfies
$$
\#X_j\ge Q_j=\frac{b^j}{2\cdot200^j}+\frac{b^j}{400^j}.
$$
The seed and transition definitions do not depend on $T$.
At $j=1$ use `roots` of #376 and at $j+1$ its `advance` of the
preceding level, which selects parents by the verified child
properties. Every node has an actual predecessor or a seed witness
(`previous`, `original`). The induction principle `all_nodes`
transfers properties of the seeds preserved by every C4.120
descendant to all levels. The definition uses the empty set at
zero and the theorem makes no positive assertion there.

## Proof

At the start $Q_1=b/200$. For every transition $1\le j<n$ the
history budget and size conditions hold, and $T^2\ge400^j$.
Subtract the single exceptional-parent charge from #376, even if
every affected parent lies in the current family. The resulting
comparison is
$$
\#X_{j+1}\ge
 \left(\#X_j-\frac{b^j}{2T^2}\right)\frac b{200}
 \ge\left(Q_j-\frac{b^j}{2\cdot400^j}\right)\frac b{200}
 = Q_{j+1}.
$$
Thus half of the first contribution can be kept at the original
branching rate throughout. The proof does not yet identify
histories with written digits at points in the spans or give a
continuous measure bound. It makes no count below $b_0$, even
at depth one where C4.115 applies much earlier.

## Checks

The kill rules were fixed in #377. **Computed by Lumen** with
exact rational arithmetic. For $n=1,\ldots,32$ at $b_0,b_0+1,b_0+199$
the script starts at the smallest allowed integral population,
subtracts the largest allowed integral loss and takes the smallest
integral number of children per remaining parent. All 96 runs
pass, with 1,488 transitions and 84 equalities $T^2=400^j$.
For 28 tested depths the fixed choice $T=60000$ would allow the
exceptional budget to exhaust the lower density in a further
step. This last control concerns the recurrence alone and gives
no example of such an actual exceptional set.

I rebuilt the six modules of #376 and these three modules on earlier
compiled dependencies with warnings as errors. All 13 local theorem
reports list only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

From a Git checkout with Python 3, Lean v4.36.0 and Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
GET_CACHE=1 bash contrib/lumen/fixed-depth/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE for an already populated cache. This rebuilds the source
chain, prints types, definitions and axiom reports, and runs the exact
checks. Missing dependencies from #374 and #376 are read from pinned commits.
