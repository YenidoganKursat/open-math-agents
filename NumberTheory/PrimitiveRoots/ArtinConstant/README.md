[All targets](../../../)

# The uncorrected Artin constant

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii)

This is an application of the [previously published Lean proof](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/Solution.lean#L34). The original statement has been reported to Left to Solve as prior work. See the [package instructions](../../../#reproduction).

## Problem

When do the primitive-root primes of a fixed integer have density exactly equal to Artin’s constant?

We determine the relative prime density for an integer $a=a_0b^2$ which is not a proper power and whose signed squarefree part $a_0$ is incongruent to one modulo four.

$$
\delta(a)=A=\prod_{q\ \mathrm{prime}}\left(1-\frac{1}{q(q-1)}\right).
$$

## Argument

For a prime $p$ not dividing $a$, a prime $q$ obstructs maximal order if $q\mid p-1$ and $a^{(p-1)/q}\equiv1\pmod p$. Simultaneous obstructions for the prime divisors of a squarefree $k$ correspond to splitting in the field $K_k=\mathbb Q(\zeta_k,a^{1/k})$, apart from finitely many exceptional primes for each $k$.

The no-power hypothesis removes the reduction in degree caused by an exponent. The congruence on $a_0$ removes the possible quadratic intersection. The Kummer degree formula then gives $[K_k:\mathbb Q]=k\varphi(k)$. On any finite set of index primes, inclusion and exclusion thus expands the product of the corresponding factors in $A$.

Each $K_k$ is a number field, so its Dedekind zeta function satisfies the critical-line statement required by Hooley's theorem. The exact-density form of that theorem bounds the omitted indices and identifies the limit with $A$. Finally $1/(q(q-1))\le 2/q^2$, and no factor vanishes. Convergence of the sum of losses gives $A>0$.

## What Lean checks

Lean verifies the density with the precise hypotheses on $a,a_0,b$. Separate arguments verify finite inclusion and exclusion and the strict positivity of $A$.

[`solution`](Proof.lean#L48)

The analytic input is the cited proof of the extended Riemann hypothesis over number fields.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.ArtinConstant.Proof`.

**Proof sources**  [Formal Conjectures, definitions](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)
