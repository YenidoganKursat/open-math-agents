[All targets](../../../)

# Primitive roots at 9/2

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/oeis-a377178)

The density calculation uses the Artin library and its number-field results. See the [package instructions](../../../#reproduction).

## Registry submission

[Reduction for the remaining step](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a377178.R1.H2.R1.lean) in [PR #289653](https://github.com/lefttosolve2/open-math-agents/pull/289653). This registered implication has two open hypotheses. The complete external-library argument is linked separately above.

## Problem

What fraction of primes admit $9/2$ as a primitive root, as in OEIS A377178?

The numerator of $9/2$ is a square. The exponent of two in the denominator still forces the full radical degree. We prove the relative density of the primes in A377178.

$$
\frac92=2\left(\frac32\right)^2,\qquad \lim_{N\to\infty}\frac{\#\{p\le N:\ p\text{ prime},\ p\ne2,\ \operatorname{ord}_p(9/2)=p-1\}}{\pi(N)}=A.
$$

## Argument

For $p\nmid18$ the orders of $9/2$ and $2/9$ agree. A proper order divides $(p-1)/q$ for some prime $q\mid p-1$. For a squarefree product $k$ of such indices the simultaneous obstruction is $k\mid p-1$ and $9^{(p-1)/k}=2^{(p-1)/k}$ modulo $p$.

Put $a_k=2\cdot9^{2k-1}$. It differs from $2/9$ by a $k$th power. Its square class is $2$, since $18=2\cdot3^2$. Its valuation at two is one. Thus the splitting field of $X^k-a_k$ has degree $D=k\varphi(k)$, and a prime in the count of simultaneous obstructions splits completely there.

If $\alpha^k=a_k$, then $\beta=162/\alpha$ satisfies $\beta^k=9\cdot2^{k-1}$. Either generator, together with the roots of unity, gives the same field. Taking the common divisor of the two discriminant bounds gives $(18k^2)^D$ as a multiple of the absolute discriminant.

For a fixed prime index $q$ the splitting proportion is $1/(q(q-1))$. The uniform Dedekind zeta estimate allows inclusion and exclusion up to the product of the small index primes. Two intermediate ranges contribute a vanishing relative error. For the largest indices, count prime divisors of $9^{2j}-2^{2j}$ with $j=(p-1)/q$. These bounds give $A=\prod_q(1-1/(q(q-1)))$. Replacing a strict cutoff by $N+1$ gives the requested quotient.

## What Lean checks

Lean verifies the counting equivalence for each cutoff and the convergence of the quotient to the product defining Artin's constant.

[`solution`](Proof.lean#L47)

The modular equation in the question has no solution at two. At three the unique solution has order zero in Lean.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.NineHalves.Proof`.

**Proof sources**  [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)

[Two radical generators](../Radicals.lean) · [Splitting bound](../RationalSplitting.lean) · [Sieve and limit](../RationalDensity.lean) · [Counting identity](../HalfCount.lean)
