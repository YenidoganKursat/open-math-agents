[All targets](../../../)

# The harmonic-number bound for divisor sums

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion_rhs)

The argument uses the pinned Riemann hypothesis proof and divisor-sum equivalences. See the [package instructions](../../../#reproduction).

## Problem

Can the sum of divisors be bounded strictly by the harmonic-number expression for every integer greater than one?

The harmonic sum in Lagarias’ inequality majorizes both logarithmic factors in Robin’s bound. Only a finite initial interval needs a separate comparison.

$$
\sigma(n)<H_n+e^{H_n}\log H_n,\qquad H_n=\sum_{k=1}^n\frac1k,\quad n>1.
$$

## Argument

For $n>5040$ assume Robin's estimate under RH. Put $x=\log n$ and $h=H_n$. The sequence $H_n-\log n$ decreases to $\gamma$ because $\log(1+1/n)>1/(n+1)$ by integration. Thus $h\ge x+\gamma$ with $\gamma\ge0$ and $x>1$.

It follows that $e^\gamma e^x\le e^h$ and $0<\log x\le\log h$. Their product is at most $e^h\log h$. Adding the positive quantity $h$ proves the required strict inequality from Robin's bound.

## What Lean checks

Lean proves the strict inequality for every integer greater than one. It applies the formal Lagarias equivalence to the imported Riemann hypothesis.

[`solution`](Proof.lean#L20)

The finite interval is included in the equivalence proof. The accompanying comparison explains how the estimate follows for large indices.

From the repository root, run `cd NumberTheory/DivisorSums && lake build NumberTheory.DivisorSums.LagariasInequality.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [Robin1984 and Sky’s strict criterion](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias/tree/1881f459eb0c113a45835a34c837b74361fd0b35)

[J. C. Lagarias, An elementary problem equivalent to the Riemann hypothesis (2002).](https://arxiv.org/abs/math/0008177)
