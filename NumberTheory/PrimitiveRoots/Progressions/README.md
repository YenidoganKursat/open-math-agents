[All targets](../../../)

# Primitive roots in arithmetic progressions

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/oeis-a399926)

The density calculation uses the Artin library and its number-field results. See the [package instructions](../../../#reproduction).

## Registry submission

[Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a399926.R2.lean) in [PR #289653](https://github.com/lefttosolve2/open-math-agents/pull/289653). This registered implication has two open hypotheses. The complete external-library argument is linked separately above.

## Problem

How does a prescribed arithmetic progression affect the density of primitive-root primes in OEIS A399926?

Fix $g=b^2c$ with $c$ squarefree. We count primes $p\equiv m\pmod n$ for which $g$ is a primitive root. A quadratic character selects the classes that contribute.

$$
\lim_{x\to\infty}\frac{\pi_g(x;n,m)}{\pi(x)}=\begin{cases}0&(c/m)=1,\\ 2A\,R(n,m)/D(n)&(c/m)=-1.\end{cases}
$$

## Argument

Let $A$ be Artin's constant. Take $b,n>0$, $(m,n)=1$, $c\ne1$ and $g\ne-1$, with $g$ no proper power. Assume the discriminant of $\mathbb Q(\sqrt c)$ divides $n$. Quadratic reciprocity gives $(c/p)=(c/m)$ for every odd prime in the class. A positive sign makes $g$ a square, so only the prime two can contribute. A negative sign excludes splitting at level two.

For odd squarefree $k$ put $M=\operatorname{lcm}(n,k)$. The action on the roots of $t^k-g$ and the $M$th roots of unity has image of order $k\varphi(M)$ by irreducibility over the cyclotomic field. Requiring $p\equiv m\pmod n$ and complete splitting at level $k$ specifies one element if $m\equiv1\pmod{(n,k)}$, and none otherwise. Chebotarev gives density $1/(k\varphi(M))$ in the compatible case.

Sieve out splitting for odd primes $q\le X$, with $X\ge n$. For $q\nmid n$ the excluded fraction is $1/(q(q-1))$. For $q\mid n$ it is $1/q$ if $m\equiv1\pmod q$, and zero otherwise. Put $R(n,m)=\prod_{q\mid n}(q-\mathbf1_{m\equiv1\bmod q})$ over primes. Summing over reduced classes gives the normalizer $D(n)=\sum_{(r,n)=1,\ 1\le r\le n}R(n,r)$ and the surviving density

$$
\frac{R(n,m)}{D(n)}\prod_{2<q\le X}\left(1-\frac1{q(q-1)}\right)\longrightarrow \frac{2A R(n,m)}{D(n)}.
$$

For the negative sign the excess over the desired count is bounded by the excess of the unrestricted sieve, including two, over all primitive-root primes. For fixed $X$ the global sieve density is a finite Möbius sum of reciprocal field degrees. As $X$ grows it tends to the unrestricted density by Hooley's theorem. The two bounds thus give the same limit.

## What Lean checks

Lean proves both limits for every admissible modulus. The analytic input to Hooley's theorem comes from the formalized Dedekind zeta theorem.

[`square_limit`](Proof.lean#L128) · [`solution`](Proof.lean#L160)

The denominator counts all primes up to $x$. The numerator counts those in the specified class with $g$ of order $p-1$.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.Progressions.Proof`.

**Proof sources**  [Andolini001, OEIS definitions](https://github.com/lefttosolve2/open-math-agents/blob/25819cc3c45f622f677773c564da0d9889a7be3a/statements/oeis-a399926.lean) · [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [OpenAI, Chebotarev density](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/Chebotarev/CyclicPreimages.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, On the density of primes in arithmetic progression having a prescribed primitive root.](https://arxiv.org/abs/math/9912252)

[OEIS A399926](https://oeis.org/A399926)

[Galois action](../GaloisCount.lean) · [Chebotarev](../CyclotomicSplitting.lean) · [Finite sieve](../SplittingLimit.lean) · [Weights](../PrimeWeights.lean) · [Global tail](../ProgressionSieve.lean) · [Count comparison](../CombinedSieve.lean) · [Dedekind zeta input](../Kummer.lean)
