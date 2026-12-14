[All targets](../../../)

# Primitive roots at −9/2

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/oeis-a377179)

The density calculation uses the Artin library and its number-field results. See the [package instructions](../../../#reproduction).

## Registry submission

[Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a377179.R1.lean) in [PR #289653](https://github.com/lefttosolve2/open-math-agents/pull/289653). This registered implication has two open hypotheses. The complete external-library argument is linked separately above.

## Problem

Does changing the sign of $9/2$ change the limiting proportion of primitive-root primes in OEIS A377179?

A change of sign can change the order of a residue. Nevertheless the primes for which $-9/2$ is a primitive root have the same relative density as those for $9/2$.

$$
-\frac92=-2\left(\frac32\right)^2,\qquad \lim_{N\to\infty}\frac{\#\{p\le N:\ p\text{ prime},\ p\ne2,\ \operatorname{ord}_p(-9/2)=p-1\}}{\pi(N)}=A.
$$

## Argument

Suppose $p=4j+3$ and $x$ generates the multiplicative group. Then $x^{2j+1}=-1$, so $(-x)^{2j+1}=1$. This explains why equality of the two prime sets would be too strong.

Take $v=-9$. At $p\nmid18$ a prime index $q\mid p-1$ obstructs generation exactly when $v^{(p-1)/q}=2^{(p-1)/q}$ modulo $p$. At squarefree level $k$ we can use the integer $a_k=2v^{2k-1}$ in place of $2/v$ because their quotient is a $k$th power. This substitution respects all divisors of $k$.

The squarefree part is $-2$ since $2v=-2\cdot3^2$. The valuation at two is one, and $-2$ is two modulo four. Thus the radical extension $K_k$ with the $k$th roots of unity has degree $D=k\varphi(k)$. For $\alpha^k=a_k$, the second generator $162/\alpha$ has $k$th power $-9\cdot2^{k-1}$. Combining the two discriminant bounds gives $|\operatorname{disc}K_k|\mid(18k^2)^D$.

The uniform splitting estimate and inclusion and exclusion give local factors $1-1/(q(q-1))$. For the large indices, squaring the congruence shows that $p$ divides $9^{2m}-2^{2m}$ with $m=(p-1)/q$. Hooley's four ranges give a total relative error tending to zero. The product tends to Artin's constant $A$. Neither two nor three satisfies the original order condition.

## What Lean checks

Lean proves the full limit for A377179. It separately verifies that at a prime congruent to three modulo four a primitive root and its negative cannot both generate.

[`solution`](Proof.lean#L63)

The comparison with the positive numerator concerns densities. The proof treats the negative numerator directly.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.NegativeNineHalves.Proof`.

**Proof sources**  [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)

[Two radical generators](../Radicals.lean) · [Splitting bound](../RationalSplitting.lean) · [Sieve and limit](../RationalDensity.lean) · [Counting identity](../HalfCount.lean)
