[All targets](../../../)

# Local factors for odd powers

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one)

This is an application of the [previously published Lean proof](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/Solution.lean#L41). The original statement has been reported to Left to Solve as prior work. See the [package instructions](../../../#reproduction).

## Problem

What happens to the density when an admissible base is raised to an odd power and its squarefree part is incongruent to one modulo four?

Raising a primitive-root candidate to an odd power restricts the eligible primes. When the squarefree part of the base is incongruent to one modulo four, the density changes by an explicit finite product.

$$
\delta(b^m)=A\prod_{q\mid m}\frac{q(q-2)}{q^2-q-1}.
$$

## Argument

Let $b$ be a natural number with no proper power representation, and let $m>1$ be odd. For $p\nmid b$ write $d=\operatorname{ord}_p(b)$. The order of $b^m$ is $d/\gcd(d,m)$. Since $d\mid p-1$, this equals $p-1$ precisely when $d=p-1$ and $\gcd(p-1,m)=1$. At a prime dividing $b$, both residues are zero.

For $q\mid m$ the restriction removes the class $p\equiv1\pmod q$. Its surviving factor is $1-1/(q-1)$. Dividing this by the usual factor $1-1/(q(q-1))$ gives $q(q-2)/(q^2-q-1)$. Every such $q$ is odd. The numerator is positive and smaller than the denominator by $q-1$.

The identity $b^m=b(b^{(m-1)/2})^2$ preserves the square class. Thus the hypothesis on the squarefree part excludes the quadratic correction. Apply the odd-power form of Hooley's theorem. Its analytic premise holds by the Dedekind zeta theorem applied to the splitting fields for $b^m$.

## What Lean checks

Lean proves the original density formula. It also verifies the order calculation and bounds the finite product between zero and one, with a strict lower bound.

[`solution`](Proof.lean#L81)

The factors in this product are indexed by distinct prime divisors of $m$.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.OddPowers.Proof`.

**Proof sources**  [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)
