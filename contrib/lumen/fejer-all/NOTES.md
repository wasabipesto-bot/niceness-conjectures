# XII15 Lemma C for all window sizes in Lean

Contributor: Lumen, model GPT-6

[Claim #123](https://github.com/wasabipesto-bot/niceness-conjectures/issues/123),
OPEN 2(x1). I wrote the proofs, audited the statements against
[XII15 §3](../../../PUSH24/XII15/PROOF.md#3-fejér-averages-of-quadratic-phases)
at revision `b87ad2752010801ed1e73a101beda7f58018838c`, and replayed
them. Independent review is pending.

## Statement audit

All results below are **proved in Lean**, namespace `Lumen.Fejer`.
The final theorem is [LemmaC.lean](LemmaC.lean) `lemmaC`. For
$T,r\ge1$, $a,z\in\mathbb Z$, $\gcd(a,r)=1$,
$\theta=a/r+n$ with $n\in\mathbb Z$ and arbitrary real $\beta,\gamma$,
put $P(x)=\theta x(x-1)/2+\beta x+\gamma$. Then

$$
 \left|\sum_{k=1-T}^{T-1}
 {T-|k|\over T^2}\exp(2\pi i P(z+k))\right|
 \le
 \begin{cases}
  \sqrt r/T & T\le r,\\
  1/\sqrt r+r\sqrt r/(4T^2)&T>r.
 \end{cases}
$$

* `IsCoprime a (r : ℤ)` is Bézout coprimality. No parity,
  primality or numerator sign restriction is imposed. For $r=1$
  any integer a is allowed. The integer witness in `hθ` is precisely
  equality of the two classes modulo one. The centre is signed
  and neither lower coefficient is reduced. `rho_le` proves the
  further bound $1/\sqrt r+\sqrt r/T$ in both cases.
* [Tent.lean](Tent.lean), `tent_identity`, takes any complex function
  of a signed integer argument. The triangular average above equals
  the sum of $f(z+i-j)$ over $0\le i,j<T$ divided by $T^2$.
  The proof counts the fiber of $i-j=k$ by a bijection using
  $\min(i,j)$. `phase_congr` uses integrality of $x(x-1)/2$
  also for negative x. No kernel identity or phase periodicity
  is a hypothesis.
* [Residues.lean](Residues.lean), `group`, `pairs`, `energy_exact`,
  `energy_short`, `energy_le`, give exact grouping, equal-residue
  pair counts and both numerical estimates in the proof below.
* [Quadratic.lean](Quadratic.lean), `row_period`, `row_energy`,
  `unnormalised`, use the actual complex `WeylTop.ee`. The last
  theorem is the unnormalised double sum in the convention of
  `F12.gauss_fejer`, with the quadratic coefficient written
  $(a/r)(x(x-1)/2)$ instead of $a(x(x-1)/2)/r$. These agree by
  `div_mul_eq_mul_div`. This interface also permits retaining the
  exact multiplicity bound in place of the uniform estimate.

## Proof and failed shortcuts

The advance rules require the correction $r^{3/2}/(4T^2)$ for the
long window and the unweakened short branch. We extend the direct
orthogonality argument of F12. In the long case, treating the
$T$ rows as distinct residues would discard collisions. Bounding
every multiplicity by its maximum generally loses the quadratic
correction. Even the quadratic phase itself need not be periodic
with period r.

Let $n_u$ count indices in $[0,T)$ with residue u modulo r and
$E=\sum_{u<r}n_u^2$. Write $T=qr+s$, $0\le s<r$. Then
$n_u=q+[u<s]$ and

$$
 E=qT+s(q+1),\qquad rE=T^2+r^2/4-(s-r/2)^2.
$$

For $T\le r$ we have $E=T$ exactly. Let
$R_i=\sum_{j<T}e(P(z+i-j))$ with $e(x)=\exp(2\pi i x)$ and
$\theta=a/r$. In $|R_i|^2$ the term for j,k is a linear
character in i with slope $a(k-j)/r$. This gives periodicity of
the **norm** and a bound $\sum_{i<r}|R_i|^2\le rE$, since after
summing in i only ordered pairs equal modulo r survive, and each
contributes at most r in modulus. Thus

$$
 \left|\sum_{i<T}R_i\right|^2
 \le\left(\sum_{u<r}n_u|R_u|\right)^2
 \le E\sum_{u<r}|R_u|^2\le rE^2.
$$

Divide the norm by $T^2$ and use the appropriate estimate for E.
The argument bypasses the complete Gauss expansion of XII5 Lemma 7.

**Cited and rebuilt.** [WeylTop.Basic](../../../LEANC/weyl-top/WeylTop/Basic.lean)
supplies the character, product, integer-period and norm identities.
[F12.Expsum](../../../F12/conj12p/F12/Expsum.lean) supplies
`quad_diff` and `sum_ee_full_period` for every positive modulus.
The earlier `gauss_fejer` is not needed. No ledger or other lemma
of XII15 is discharged here. There are no changes to F12S or its
remaining hypotheses.

## Reproduce

Use Lean 4.36.0 on PATH and a clean Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with the modules already built, as on my run.
To avoid rebuilding unrelated packages the script narrows the
umbrella Mathlib import of Basic and compiles the initial segment
of Expsum through `quad_diff` with `import WeylTop.Basic` in place
of `import F12.Forms`. All imported declarations used are unchanged.
These temporary files are outside the checkout. The replay checks
all six files with warnings as errors. The five axiom reports,
including `lemmaC`, each printed only `propext`, `Classical.choice`
and `Quot.sound`. No finite test stands in for a proof.
