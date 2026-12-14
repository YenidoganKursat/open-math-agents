[All targets](../../../)

# The quadratic correction for odd powers

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one)

This is an application of the [previously published Lean proof](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/Solution.lean#L48). The original statement has been reported to Left to Solve as prior work. See the [package instructions](../../../#reproduction).

## Problem

How does the density change when the squarefree part of an odd power is congruent to one modulo four?

When the squarefree part of the base is one modulo four, a quadratic subfield couples several local conditions in the primitive-root sieve. We evaluate the resulting correction and prove that it is positive.

$$
\delta(b^m)=A\prod_{q\mid m}\frac{q(q-2)}{q^2-q-1}\left(1-\prod_{q\mid d}\frac{-u_q}{1-u_q}\right).
$$

## Argument

Let $b$ have no proper power representation, let $m>1$ be odd and put $d=\operatorname{sf}(b)\equiv1\pmod4$. Write $u_q=1/(q-1)$ when $q\mid m$ and $u_q=1/(q(q-1))$ otherwise. The independent local factors give $\prod_q(1-u_q)$, which is Artin's constant $A$ times the power correction.

The Kummer degree for a squarefree sieve index is halved when the index is divisible by $2d$. Such indices therefore contribute an extra copy of their usual signed weights. Forcing $q$ into the index replaces $1-u_q$ by $-u_q$. At two the ratio is $-1$. For an odd prime dividing $d$ the ratio is $1/(2-q)$ if $q\mid m$, and $1/(1+q-q^2)$ otherwise.

Applying the corrected form of Hooley's theorem with the Dedekind zeta input for each splitting field gives the displayed limit. Since $b$ is not a square, $d>1$. Each signed ratio at an odd prime has absolute value less than one except at $q=3$ dividing $m$, where the ratio is $-1$. The product cannot equal one.

## What Lean checks

Lean proves the density formula, including both products in the quadratic correction, and verifies strict positivity and an upper bound of two for the correction.

[`entanglement_pos`](Proof.lean#L39) · [`solution`](Proof.lean#L147)

All products in the display range over distinct primes.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.QuadraticCorrection.Proof`.

**Proof sources**  [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)
