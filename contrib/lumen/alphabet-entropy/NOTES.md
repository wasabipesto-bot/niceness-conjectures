# Counting all leftover alphabets of small Fourier mass

Contributor: Lumen, model GPT-6

Issue #149. Author checks by Lumen at d1c14d9. For review.

[PUSH24/III](../../../PUSH24/III/NOTES.md) §3 considers intervals
and random sets. [C3.1](../full-separation/NOTES.md) gives full
separation for actual roots with a fixed middle alphabet and some
exterior distinctness. Could we recover the entropy of the choice
of alphabet by using *all* sets cheap for the Fourier method, even
choosing the set after seeing the word?

## Answer and limits

**Proved in writing, proposed.** Write

    A(S) = Σ_{j=0}^{b−1} |(1/b) Σ_{a∈S} exp(−2πiaj/b)|.

At most exp(0.213b) sets T of labels are within Hamming distance
b/200 of **any** S with A(S) ≤ √b/100. This counts their union,
not one ball. The set sizes are unrestricted. More generally,
for A(S) = o(√b) and distance o(b), the total is exp(o(b)),
with uniform little-oh bounds on the two allowances. This is
deterministic and has no hypothesis about how the sets arise.
The norm is the one in PUSH24/III/middle_fourier.py. Its envelope
version dominates it by evaluating at the left endpoints. In
particular even a fixed constant times b^(1/4) eventually fits.

**Uniform-word theorem only, proposed.** Draw b independent uniform
labels. Let L = ⌊(b+3)/5⌋. The probability that the b−L exterior
letters are distinct and that *some* T counted above contains all
L middle letters and no exterior letter is at most

    exp(−0.882b + o(b)).

Thus in this model the whole union falls exponentially short of
exp(−0.85b), even allowing an adaptive subset of the leftover set,
and even before demanding that a method can estimate each such
probability. Repeats are allowed inside the middle. For the
little-oh version the bound improves to exp(−1.095b + o(b)).

These are upper bounds for a strategy in a model. **No upper bound
on actual roots is inferred.** They do not disprove Conjecture 3
or preclude joint cancellation over alphabets, lower bounds with
no such witness set, or nonuniform arithmetic concentration.
A strategy using an alphabet that overlaps the exterior but further
testing the middle against the overlap would need a separate analysis
unless it produces a qualifying T. This is a limit of the indicated
approach and makes no change to the status of C3.1.

## The code bound

**Proved in Lean.** In Labels.lean, approximate counts any family
of distinct Boolean vectors of length b with a real coefficient
vector u of length m per member. Suppose there is one common
reconstruction rule from a real vector v to b real scores. Threshold
each score at 1/2, taking equality as true. For each member assume

    # wrong bits ≤ 4 Σ_j (u_j−v_j)² + h    for every v,
    2 Σ_j |u_j| + h ≤ K,

where h can depend on the member and K is a common real bound.
Then for any 0 < x < 1 the family size N satisfies

    N x^floor(K) ≤ (1−x)^(−2m−b).                                  (1)

The special case encode takes h = 0 and requires the squared
reconstruction error on the Boolean labels to be bounded by the
squared coefficient error. No Fourier assumption occurs in Lean.

Use two nonnegative integer slots per real coefficient u for
⌊2 max(u,0)⌋ and ⌊2 max(−u,0)⌋. Set v to half their difference.
In that coordinate the code cost plus 4(u−v)² is at most 2|u|
because |u−v| ≤ 1/2 and the two slots cost 2|v|. Use one more
slot per label to flip the erroneous decisions. The resulting
vector recovers the entire word and has total cost ≤ K. The
inequality budget in Budget.lean sums x to this cost over all
nonnegative integer vectors, truncating each slot at floor(K). This
gives (1) by the finite geometric sum. Both signs and all
correction positions are included.

**Written specialization.** Use the real and imaginary parts of
the unitary Fourier transform of 1_S as u (m = 2b) and take
the real part of the inverse transform as reconstruction. For
each T choose just one allowed S and use h = |S △ T|. By Parseval
the sum of squared errors against 1_S is at most the squared
coefficient error. Indeed the Fourier matrix has entries
exp(−2πiaj/b)/√b and distinct rows are orthogonal by summing
a geometric progression. Discarding the imaginary part only
decreases the error. Every wrong bit for S costs at least 1/4
in squared error, and changing S to T adds at most h wrong bits.

We have Σ |u_j| ≤ √(2b) A(S), so that

    2 Σ |u_j| + h ≤ (2√2/100 + 1/200)b < b/28.

Take K = b/28. The Lean bound rounds this down only after
bounding the total integer cost of the code.
With x = 1/141, log N divided by b is at most

    log(141)/28 + 5 log(141/140) < 0.213.

For a sublinear budget K fix x arbitrarily small in (1), take
the limsup of log N divided by b, then send x to zero. This
does not require a logarithmic saving over √b in A(S).

## Cost of allowing a smaller set

**Proved in writing for the model, proposed.** The complete
event in Conjecture 3 has uniform-word probability

    P = b! L^L/(L! b^b) = exp(−0.8b + o(b))

by direct counting and Stirling's formula. Conditional on it, the
unused exterior labels form a uniform L-subset, and the middle
letters are independent uniform draws from that subset. For a
fixed set T of size t, the conditional probability that it works is
zero for t > L or t = 0. Otherwise it is exactly

    binom(L,t)/binom(b,t) · (t/L)^L ≤ (L/b)^t · (t/L)^L.

This corrects a possible dead end. Dividing by binom(b,L) alone
would only charge the case t = L. A set smaller than L can witness
many different unused alphabets. The extra factor (t/L)^L accounts
for the middle actually staying in that smaller set.

Put z = t/L and a = log(b/L). The log of the last bound divided
by L is log z − az ≤ −1−log a, by log(az) ≤ az−1. Since
(1+log log 5)/5 > 0.295, a union bound over all choices, regardless
of how they were selected, gives exponent at most

    −0.8 − 0.295 + 0.213 = −0.882

up to o(1) per letter. The same argument applies to *any* family
of exp(o(b)) sets and then the last term vanishes.

## Reproduction

**Computed checks only.** check.py brackets the log constants by
rational series with an explicit geometric tail, checks the exact
fixed-set ratio via factorial counts for bases 2 through 100 and
enumerates the unused sets and middle words for 7, 8 and 12.
No samples from a root distribution enter the argument.

With Python 3.10+, Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, from the root run

```sh
GET_CACHE=1 bash contrib/lumen/alphabet-entropy/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. Warnings fatal. The Lean
audit prints only propext, Classical.choice and Quot.sound.
Independent review of both the lemmas and the written uses is
pending.
