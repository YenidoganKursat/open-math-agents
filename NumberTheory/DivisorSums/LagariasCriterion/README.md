[All targets](../../../)

# Lagarias’ criterion and the equality case

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion)

The equivalence is imported from the Robin and Lagarias development. See the [package instructions](../../../#reproduction).

## Problem

How does the strict harmonic-number inequality for $n>1$ express the Riemann hypothesis?

Lagarias’ published criterion uses a weak inequality at every positive integer and singles out equality at one. The strict comparison starts at two.

$$
\mathrm{RH}\quad\Longleftrightarrow\quad \forall n>1,\quad\sigma(n)<H_n+e^{H_n}\log H_n.
$$

## Argument

Let $a(n)=\sigma(n)$ and $b(n)=H_n+e^{H_n}\log H_n$. At the endpoint $a(1)=1$, while $H_1=1$ and $\log 1=0$ give $b(1)=1$.

Suppose $a(n)\le b(n)$ for every $n\ge1$ with equality precisely when $n=1$. For $n>1$ equality would force a contradiction, so the comparison is strict. Conversely, assume $a(n)<b(n)$ on the strict tail. The endpoint calculation supplies the remaining case, and strictness prevents equality at any larger integer.

## What Lean checks

Lean proves both directions of the Lagarias equivalence with the strict inequality at every integer greater than one.

[`solution`](Proof.lean#L17)

The auxiliary endpoint lemma converts between strict and weak conventions when equality occurs precisely at one.

From the repository root, run `cd NumberTheory/DivisorSums && lake build NumberTheory.DivisorSums.LagariasCriterion.Proof`.

**Proof sources**  [Robin1984 and Sky’s strict criterion](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias/tree/1881f459eb0c113a45835a34c837b74361fd0b35)

[J. C. Lagarias, An elementary problem equivalent to the Riemann hypothesis (2002).](https://arxiv.org/abs/math/0008177)
