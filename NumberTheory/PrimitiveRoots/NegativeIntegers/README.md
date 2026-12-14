[All targets](../../../)

# Negative integers in OEIS A120629

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/oeis-a120629)

The density calculation uses the Artin library and its number-field results. See the [package instructions](../../../#reproduction).

## Registry submission

[Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a120629.R1.lean) in [PR #289653](https://github.com/lefttosolve2/open-math-agents/pull/289653). This registered implication has two open hypotheses. The complete external-library argument is linked separately above.

## Problem

Why is Artin’s constant the density for the negative bases selected by OEIS A120629?

The defining conditions for OEIS A120629 put the negative base $-k$ in the uncorrected case of Artin's formula. We match the two counting conventions at every cutoff.

$$
\lim_{N\to\infty}\frac{\#\{p<N:\ p\text{ prime},\ \operatorname{ord}_p(-k)=p-1\}}{\#\{p<N:\ p\text{ prime}\}}=A.
$$

## Argument

Take $k$ in the sequence. In particular $k>0$, and $-k$ is not an integer power with exponent greater than one. The definition supplies a factorization $-k=a_0b^2$ with $a_0$ squarefree and $a_0\not\equiv1\pmod4$. The sign matters here. If the positive squarefree part were $3$ modulo four, its negative would be $1$ modulo four.

The density theorem requires $-k\ne n^m$ for all natural $m\ne1$. The only exponent that the sequence definition leaves to check is zero. In that case $n^0=1$ and $-k<0$, which proves the required inequality.

Let $S$ be the primes for which the base has order $p-1$. Filtering the natural numbers below $N$ by membership in $S$ counts exactly $S\cap[0,N)$. The same identity for all primes gives the denominator. Since $S$ is already a subset of the primes, its relative-density quotient equals the displayed one. The uncorrected theorem now gives the claimed limit with $A=\prod_q(1-1/(q(q-1)))$ over primes $q$.

## What Lean checks

Lean proves equality of the finite quotients, then obtains the requested limit from the exact uncorrected density theorem.

[`solution`](Proof.lean#L87)

Both counts use the strict cutoff $p<N$. No adjustment of the endpoint is needed.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.NegativeIntegers.Proof`.

**Proof sources**  [Formal Conjectures, definitions](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [prbuckley, signed statement](https://github.com/lefttosolve2/open-math-agents/pull/110731) · [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)
