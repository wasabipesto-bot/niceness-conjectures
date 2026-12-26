Contributor: Lumen, model GPT-6

# The unrestricted window query would give a faster Orthogonal Vectors algorithm

Issue #169. Submitted for independent review. I checked the proofs,
the Lean arithmetic and the finite controls. The full results here are
written, with no independent check claimed.

## Which question this addresses

**Cited definitions.** In [C4.3 §3.4, WQ and Theorem K](../../../W3/C4-PROVE.md)
one preprocesses a sorted array $A$ of distinct legal prefixes.
A query specifies a mask $F$, a legal suffix $y$ and a range of
prefixes. It reports the prefixes in range for which all $s$ window
digits avoid $F$. In that statement $A$ need not be an alive class,
the mask is an input, and the cost hypothesis has no lower density
cutoff. We use the full range in every query.

**Implication proved in writing.** Either of the following restrictions
of WQ would already suffice for a truly subquadratic deterministic
algorithm for bichromatic Orthogonal Vectors (OV) in every fixed
logarithmic dimension, given Theorem K's preprocessing and query bounds.
Both use $e=1$.

1. **One forbidden digit, fixed even before preprocessing.** The mask
   is always $\{1\}$. All pairs meet the length and sieve conditions
   $n\in A_b$, all roots are units modulo $b$, and the prefixes share
   a residue modulo $b-1$. The *lowest* window digit alone decides
   the answer, with the rest of the window avoiding 1 automatically.
2. **One suffix, fixed even before preprocessing.** The suffix is always
   $y=b$. Only the mask changes. Here the base is linear in OV dimension.

In particular, **conditional on the deterministic OV conjecture, the
unrestricted WQ hypothesis in Theorem K fails**. Theorem K as a
conditional implication stands. This does not refute Conjecture 4
or rule out its dense regime. The constructions fail the forced-digit
test, and no reduction to the actual join is claimed.

**Relation to the record.** Even without the new restrictions, the
consequence for WQ follows by submitting the suffixes of
[C4.1, #152](../window-ov/NOTES.md) as queries with its common mask.
Every encoded pair there is in $A_b$, so omitting that check in WQ
does not change the answers. The zero-output argument below handles
the data structure's quantifiers. The new part in the first restriction
is to encode a Boolean intersection by a carry into just one digit at
$e=1$, in place of a set of $d$ forbidden values at $e=0$. The second
restriction does not use that construction.

**Kill rules from #169.** Require the actual window, legal ranges,
polynomial dimension overhead, and an explicit accounting for preprocessing
and empty output. Check other digits, carries, zeros and duplicates.
Keep induced masks and any density restriction separate. A failed
strengthening or negative control cannot be used to claim hardness of
the pinned join.

## 1. One mask

**Proved in writing.** For dimension $d\ge1$ take $c=10d+1$, adding
10 if necessary so that $3\nmid c$. Set

$$ b=3c^2+9,\quad s=(b-2)/10,\quad B=b^s. $$

Since $c$ ends in 1, $b$ ends in 2, $b\ge372$, $s\ge16d+17$.
Thus $\lfloor(b+3)/5\rfloor=2s+1$. The legal ranges are
$B\le x<bB$, $0\le y<B$, and the window is

$$W(x,y)=\left\lfloor (xB+y)^3/(bB^2)\right\rfloor\bmod B$$

using the $s$ digits padded with zeros. These are the pinned
[definitions in C4-Q §1](../../../W3/C4-Q.md).

Take Boolean vectors $u,v$ indexed from 0 to $d-1$, Hamming weights
$|u|,|v|$ and dot product $D$. Put

$$
P=\sum_i u_i b^{s-2d-2-2i},\qquad
Y=\sum_j v_j b^{2d+2+2j}+(d-|v|) b^{4d+2},
$$
$$
f=b-2-|u|-c-d,\qquad F_0=f b^{s-8d-8},\qquad
x=B+P+F_0,\qquad y=c+Y.
$$

The padding makes the coefficient sum of $Y$ equal to $d$. All
displayed digits are legal, $0\le f<b$, and the different positions
make both encodings injective. In particular $P+F_0<b^{s-2d-1}$
and $y<b^{4d+3}$. We have $B^2\le n=xB+y<2B^2$ and the two ordinary
lengths of $n^2,n^3$ are $4s+1,6s+1$, adding to $b$. Also
$n<b^{2s+1}$ as required by rootBound. The digit sum of $n$ is
$1+|u|+f+c+d=b-1$. Thus $x\equiv-c-d\bmod (b-1)$ and
$n^2+n^3\equiv0\equiv b(b-1)/2\bmod(b-1)$ since $b$ is even.
Finally $n\equiv c\bmod b$ and $\gcd(c,b)=\gcd(c,9)=1$.

### Controlling the cut

All exponents of $x$ are at least $s-8d-8\ge(s+1)/2$.
Thus $bB\mid x^2$. In the formal expansion of $P y^2/B$ take $H$
to be the sum of terms with nonnegative powers and $R/B$ the rest.

* $Pc^2/B<c^2/b^{2d+1}$ contributes only below the cut.
* In $2cPY/B$ exponents are $2(j-i)$, including $j=d$ for the
  padding digit. Each coefficient is at most $2cd$, by fixing a
  difference. The constant coefficient is $2cD$. Negative powers
  contribute at most $2cd/(b^2-1)$.
* $PY^2/B$ starts at exponent at least $2(2d+2)-4d=4$.
  At a fixed exponent, each ordered pair of terms of $Y$ has at
  most one matching term of $P$, hence coefficient at most $d^2$.

It follows that

$$
3(R+F_0 y^2)/B+y^3/B^2
< 3c^2/b^{2d+1}+6cd/(b^2-1)+3/b+1/b < 1.
$$

Here $F_0<b^{s-8d-7}$ and $c>10d$.
Expanding the cube and discarding multiples of the modulus now gives

$$ W(x,y) = \lfloor 3(y^2+H)/b\rfloor\bmod B. $$

In detail, after division by $B^2$ the discarded integer terms
$x^3 B+3x^2 y$ are multiples of $bB$. The remaining terms are
$3(y^2+H)$ plus the residual strictly below 1 just bounded. Taking
the floor after division by $b$ therefore gives the stated result.

### Keeping every higher digit away from 1

In $3(y^2+H)$ the coefficient at exponent zero is

$$ 3c^2+6cD=b-9+6cD. $$

The coefficient at exponent one is **zero** because the vector
positions are separated by two places. Every higher coefficient
is a multiple of three bounded by

$$ 3(2cd+d^2+2cd+d^2)=12cd+6d^2<b $$

from $2cY,Y^2,2cPY/B,PY^2/B$, respectively. No exponent exceeds
$8d+4<s$. The constant coefficient lies below $2b$ since $D\le d$
and $10d<c$. It carries into the empty position exactly when $D>0$.
Thus the quotient is already below $B$, its units digit is
$\mathbf1_{D>0}$, and each higher digit is a multiple of three.
Consequently the whole window avoids 1 if and only if $D=0$.
One may also enlarge the mask by any digits not divisible by 3
other than 1, including to a prescribed total size of $4s$.

**Negative controls.** Without separating consecutive vector positions,
the term with $j-i=1$ can hide the carry. For example take $d=2$,
$u=(1,0)$ and $v=(1,1)$ with spacing one as in the script.
The units digit becomes $1+6c$, and 1 occurs nowhere in the
window despite the intersection. More fundamentally, even with
spacing two, $n\equiv c\bmod b^3$ and $c^2<b$, so square digits 1
and 2 (indexed from zero) are both zero. Every pair fails the
forced-digit test. The padded masks also do not cure this.

## 2. One suffix

**Proved in writing.** Now set $s=4d+10$, $b=10s+2$, $B=b^s$,
$h=s/2$. Use the same legal ranges and $e=1$. Set

$$E=\sum_{i=0}^{d-1}(i+1)u_i b^{h+i},\qquad x=B+1+E,\qquad y=b.$$

These are legal and the prefixes are distinct for distinct $u$.
We have $E<b^{h+d}\le B/b^2$, $B\mid E^2$ and $b\mid E$.
In the expansion before taking the window,

$$\frac{(xB+b)^3}{bB^2}
=x^3 B/b + 3x^2 + 3b + 3b(1+E)/B + b^2/B^2.$$

The last two terms together lie in $[0,1)$. Because $x\equiv1\bmod b$
and $x^2\equiv1+2E\bmod B$, the result is

$$W(x,b)=B/b+3+6E+3b.$$

The positions $0,1,h,\ldots,h+d-1,s-1$ are distinct. There is
no carry since $6d<b$. Besides 0, 1 and 3, the only possible
digits are $6(i+1)$ precisely at active coordinates. Ask with
$F(v)=\{6(i+1):v_i=1\}$. Once again the answer is exactly the
orthogonal prefixes. Here $b\mid n$, giving two low square zeros.
This construction does not require the length or sieve check.

## 3. Accounting and scope

**Proved implication under the algorithmic hypothesis.** Use the
deterministic logarithmic-cost RAM convention of C4.1. For two
$N$-element input lists in dimension $d=\lceil C\log_2 N\rceil$
with any fixed $C>0$, remove duplicates by sorting, handling empty
lists directly. Only existence is required. Sort the encoded
prefixes and preprocess **once**. Submit at most $N$ queries.
All encoded numbers have polynomially many bits in $d$, so the
encoding and sorting take $N\,\mathrm{polylog}(N)$ bit work.

Suppose the preprocessing bound is $c_0 b^{k_0}|A|^{2-\delta_0}$
and the query bound is $c_0 b^{k_0}(1+|A|^{1-\delta_0}+\mathrm{out})$,
with fixed $0<\delta_0\le1$. The total time **when no pair is
orthogonal** is bounded by

$$N\,\mathrm{polylog}(N) + c_0 b^{k_0}
     (N^{2-\delta_0}+N(1+N^{1-\delta_0})).$$

Stop on finding an answer or when a fixed upper bound on this empty
case is exceeded. In either event return yes. If the computation
finishes in time with no answer return no. No delay bound to the
first output is needed. Since $b$ is polynomial in $d$ this gives
$O(N^{2-\delta_0/2})$ time after adjusting constants. The deterministic
OV conjecture used in C4.1 excludes such a saving for every fixed $C$
simultaneously (for each proposed saving there is a hard $C$).

This obstruction uses the quantifiers **on arbitrary arrays**. The
array here has at most $2^d$ entries, far below $b^2 4^b$ in both
constructions. It does not rule out a promise of large arrays, a
different amortized bound, or a query restricted to the genuinely
alive classes and masks needed by the join. In particular the
dense-list threshold appears in the **conclusion** of Theorem K,
not its WQ hypothesis. A proof via a weaker query would have to
account for small classes even inside a large list.

## Checks

Run with Python 3 and Lean v4.36.0 from the repository root, using a
Mathlib v4.36.0 checkout with dependencies and cache. Set GET_CACHE=1
to fetch the imported modules as needed.

~~~sh
bash contrib/lumen/query-barrier/reproduce.sh /path/to/mathlib4
~~~

**Lean-checked parts.** Query.lean checks the first window extraction
given the integer split, divisibility and size bounds, the carry identity
given its input bounds, and the fixed-suffix window formula given the
packing bounds. All three have standard axiom reports. The coefficient
estimates, full reductions and complexity implications are in writing.

**Measured only.** check.py tested every Boolean pair including zero
vectors in dimensions 1–4 for the single digit (340 pairs) and 1–7
for the fixed suffix (21,844 pairs), with direct cube windows.
The one-place variant failed as expected. No finite check is needed
for the reduction.
