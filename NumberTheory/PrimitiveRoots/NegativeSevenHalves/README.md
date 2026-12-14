[All targets](../../../)

# Primitive roots at −7/2

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/oeis-a377177)

The density calculation uses the Artin library and its number-field results. See the [package instructions](../../../#reproduction).

## Registry submission

[Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a377177.R1.lean) in [PR #289653](https://github.com/lefttosolve2/open-math-agents/pull/289653). This registered implication has two open hypotheses. The complete external-library argument is linked separately above.

## Problem

What fraction of primes admit $-7/2$ as a primitive root, as in OEIS A377177?

For every prime except two the equation $2u=-7$ has a unique solution modulo $p$. We show that the primes for which this solution has order $p-1$ have density equal to Artin's constant.

$$
\lim_{N\to\infty}\frac{\#\{p\le N:\ p\text{ prime},\ \exists u\colon 2u=-7,\ \operatorname{ord}_p(u)=p-1\}}{\pi(N)}=\prod_{q\text{ prime}}\left(1-\frac1{q(q-1)}\right).
$$

## Argument

At two the equation is impossible. At seven the only solution is zero. At every other prime the order of $v/2$, with $v=-7$, equals that of its inverse $2/v$. For a squarefree index $k$ dividing $p-1$, the obstruction is $v^{(p-1)/k}=2^{(p-1)/k}$ modulo $p$.

Replace $2/v$ by the integer $a_k=2v^{2k-1}$. Their quotient is $(v^2)^k$, so the obstruction is unchanged. The replacement also works for every divisor of $k$. The integer has exactly one factor of two, and its signed squarefree part is $-14\equiv2\pmod4$. The Kummer field $K_k=\mathbb Q(\zeta_k,\alpha)$ with $\alpha^k=a_k$ therefore has degree $D=k\varphi(k)$.

The second generator $\beta=2v^2/\alpha$ satisfies $\beta^k=v2^{k-1}$. The two discriminant bounds have coprime excess factors, powers of seven and of two. Their common part gives $|\operatorname{disc}K_k|\mid(14k^2)^D$.

The Dedekind zeta estimate now counts complete splitting uniformly in $k$. Inclusion and exclusion on primes up to $(\log x)/6$ gives the finite product of $1-1/(q(q-1))$. Hooley's estimates control the two middle ranges. In the last range an obstruction forces $p\mid 7^{2j}-2^{2j}$ for a small positive $j=(p-1)/q$. Counting the prime factors gives a negligible fraction. The finite products tend to the stated limit.

## What Lean checks

Lean checks the radical degree and discriminant, the uniform splitting estimate, the sieve limit and the original counting statement for A377177.

[`solution`](Proof.lean#L47)

The last step counts primes below $N+1$, exactly the primes at most $N$.

From the repository root, run `cd NumberTheory/PrimitiveRoots && lake build NumberTheory.PrimitiveRoots.NegativeSevenHalves.Proof`.

**Proof sources**  [OpenAI, Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) · [S. Niedzielski, Hooley’s theorem](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/ArtinPrimitiveRootsERHFC.lean) · [Lean port by markprizmic1-source](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda)

[P. Moree, Artin’s primitive root conjecture, a survey (2012).](https://arxiv.org/abs/math/0412262)

[Definitions and modular reduction](../Density.lean) · [Dedekind zeta input](../Kummer.lean)

[Two radical generators](../Radicals.lean) · [Splitting bound](../RationalSplitting.lean) · [Sieve and limit](../RationalDensity.lean) · [Counting identity](../HalfCount.lean)
