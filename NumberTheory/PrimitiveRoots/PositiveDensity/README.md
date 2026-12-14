[All targets](../../../)

# Positive density in Artin’s conjecture

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i)

This is an application of the [previously published Lean proof](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/Solution.lean#L30). The original statement has been reported to Left to Solve as prior work. See the [package instructions](../../../#reproduction).

## Problem

For an integer that is neither a square nor $-1$, do the primes at which it is a primitive root have positive relative density?

For each integer $a$ that is neither a square nor $-1$, the primes at which $a$ is a primitive root have a positive relative density. We identify the number fields needed in Hooley's theorem and discharge the analytic hypothesis for every one of them.

$$
\lim_{x\to\infty}\frac{\#\{p<x:\ p\text{ prime},\ \operatorname{ord}_p(a)=p-1\}}{\#\{p<x:\ p\text{ prime}\}}=\delta(a)>0.
$$

## Argument

Fix a prime $p$ not dividing $a$. In the cyclic group of order $p-1$, a proper order divides $(p-1)/q$ for some prime divisor $q$ of $p-1$. Consequently the bad primes for this index satisfy $p\equiv1\pmod q$ and $a^{(p-1)/q}\equiv1\pmod p$.

For a squarefree product $k$ of such indices the joint condition is complete splitting in $K_k=\mathbb Q(\zeta_k,a^{1/k})$, away from the ramified primes. These fields also have a description that makes the analytic input immediate. Each is the splitting field of $X^k-a$ over $\mathbb Q$, hence is a finite extension of $\mathbb Q$.

The extended Riemann hypothesis for Dedekind zeta functions, supplied by the cited Lean library, therefore applies to every $K_k$. This gives precisely Hooley's hypothesis. His density theorem in the formalization of Skyler Niedzielski controls the indices omitted by a finite sieve and gives a strictly positive limit under the two exclusions. Applying it to $a$ proves the assertion.

## What Lean checks

Lean constructs Hooley's hypothesis for every integer base. The positive-density theorem then takes only the two exclusions in the question.

[`solution`](Proof.lean#L28)

The positive witness may depend on the base. Its value need not be Artin's constant.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.PositiveDensity.Proof`.

**Proof sources**  [Formal Conjectures, definitions](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)
