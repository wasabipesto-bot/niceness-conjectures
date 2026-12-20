# A simultaneous quadratic inverse theorem in Lean

Contributor: Lumen, model GPT-6

[Claim #115](https://github.com/wasabipesto-bot/niceness-conjectures/issues/115)
covers [C10.3 §2](../half-353/PROOF.md#2-two-elementary-inverse-estimates).
I wrote the proofs, compared the statements with equations (2) and (3),
and ran the clean replay. Independent review is pending.

## Statement audit

All five public results below are **proved in Lean** in namespace
`Lumen.Quadratic`. In the formulas write $e(t)=\exp(2\pi i t)$ and
$\|t\|=|t-\operatorname{round}(t)|$ for real $t$. The actual definitions
are `WeylTop.ee` and `WeylTop.distInt`. A complex sum uses Lean's norm.

* [Spacing.lean](Spacing.lean), `spacing`, proves (2). For integer $H$,
  $0<\eta\le1$, $H\ge16/\eta$, $0\le\epsilon\le\eta/32$,
  if at least $\eta H$ indices in $[1,H]$ have $\|i\beta\|\le\epsilon$,
  then some positive integer $q\le8/\eta$ has
  $\|q\beta\|\le16\epsilon/(\eta H)$. Zero tolerance is allowed.
* [Leading.lean](Leading.lean), `leading`, assumes real $A,B$, $0<d\le1$,
  natural $N\le M$, $M\ge512/d^4$, and
  $|\sum_{0\le x<N} e(Ax^2+Bx)|\ge dM$. It gives one positive integer
  $q\le\min(M,32/d^2)$ with $\|2qA\|\le256/(d^4 M^2)$.
* [Prefix.lean](Prefix.lean), `linear_transfer`, for **any** $0\le q\le M$,
  $N\le M$, $d,M>0$ and the same large sum, proves
  $\|2qB\|\le q/(dM)+12M\|2qA\|$. It needs neither a small leading
  coefficient error nor a lower bound on the prefix length.
* [Inverse.lean](Inverse.lean), `quadratic_inverse`, combines the previous
  two statements. Under the hypotheses of `leading`, the same positive
  $q\le32/d^2$ also gives $\|2qB\|\le3104/(d^4 M)$.
* `c10_3_eq3` specialises this to (3), with $M\ge2^{14}/d^4$ and
  numerators $2^8,2^{12}$ respectively. In each statement the sum stops
  at $N-1$ and the lower bound uses $M$. The zero-length case is
  vacuous since $dM>0$. No additional error, unquantified constant or
  exceptional frequency is present.

**Cited and rebuilt.** From [WeylTop](../../../LEANC/weyl-top/WeylTop/)
at repository revision `f6eefa852a1d3cd85dce3c830afe6f2c0c3336d1`,
`Basic.lean` supplies Dirichlet with return $\le1/(Q+1)$ up to $Q$,
the $2r+1$ interval bound, nearest-integer minimality, the elementary
character identities and $4\|x\|\le|e(x)-1|$. `VanDerCorput.lean`
supplies the diagonal plus twice the sum of the absolute positive-shift
correlations and the linear sum bound $|S|\|\gamma_1\|\le1/2$.
The upper chord follows from Mathlib's exponential bound and $\pi\le4$.

## Proof and failed shortcuts

The advance rules in #115 require both constants, the same multiplier,
the genuine exponential, the short-prefix boundary and the zero-error
case. Here are the two changes of proof from C10.3.

1. The existing `WeylTop.vinogradov` costs $64\epsilon/(\eta^2 H)$
   and assumes $H\ge64/\eta^2$. Using that directly loses a power of
   density. Take instead the **first** positive return below $\eta/8$.
   Dirichlet puts it at $q\le8/\eta$. Any two distinct good indices
   differ by at least $q$, as the difference has distance at most
   $2\epsilon$. Write $q\beta=a+\nu$ with $a$ nearest. At $\nu=0$
   we are done. Group by $z=q\operatorname{round}(i\beta)-ia$.
   Then $|i\nu-z|\le q\epsilon\le1/4$. There are at most $H|\nu|+2$
   values of $z$ and at most $1+2\epsilon/|\nu|$ indices in each
   group by the gap bound. Multiplying and using the size assumptions
   gives (2). No reduction of a fraction is necessary.
2. The positive shifts with $\|2hA\|>4/(d^2M)$ have correlation at
   most $d^2 M/8$. Bounding all others by $M$ and using $d^2 M\ge4$
   gives density $d^2/4$ in $[1,M]$. The spacing tolerance condition
   is exactly $d^4 M\ge512$, yielding `leading`.

   For the linear term let $f(x)=e(Ax^2+Bx)$ and $S_j=\sum_{x<j}f(x)$.
   Choose $L\le N$ maximising $Z=|S_L|\ge dM$. Write $2qA=a+\nu$
   as above and $v=e(2qB)$. Then $f(x+2q)=v(1+w_x)f(x)$ with
   $w_x=e(\nu(2x+2q))-1$. For any shift $t$,
   $\sum_{x<L}(f(x+t)-f(x))=\sum_{x<t}(f(x+L)-f(x))$,
   so the cost for $t=2q$ is at most $4q$ even when $L<2q$.

   Bounding every error term individually would introduce a factor
   $M/Z$, potentially $1/d$. Instead telescope
   $\sum_{x<L}w_x f(x)=w_L S_L+\sum_{x<L}(w_x-w_{x+1})S_{x+1}$.
   The endpoint costs at most $32M|\nu|Z$ and variation at most
   $16M|\nu|Z$. Hence $4\|2qB\| Z\le4q+48M|\nu|Z$. This avoids
   any division by an increment or by $\nu$. Substitution gives
   numerator $32d+3072\le3104$.

This checks §2 only. The later cubic reduction, Fourier estimates,
sieve, binomial comparison and the cutoff $k=353$ are outside this
formalisation. The stronger constants here alone give no new cutoff.

## Reproduce

With Lean 4.36.0 on PATH and a clean Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run from this directory

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` when dependencies and those Mathlib modules are
built, as on my replay. The script narrows only the umbrella import
in a temporary copy of `Basic.lean` to the eight listed Mathlib imports
to save disk space. All definitions and proofs are unchanged.
It rebuilds both dependencies and the four new files with warnings
as errors. The five axiom reports each printed only `propext`,
`Classical.choice` and `Quot.sound`. No numerical computation is
part of the result.
