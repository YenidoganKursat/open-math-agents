[All targets](../../../)

# Robin’s strict divisor-sum inequality

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion_rhs)

The argument uses the pinned Riemann hypothesis proof and divisor-sum equivalences. See the [package instructions](../../../#reproduction).

## Problem

Does the divisor sum stay strictly below Robin’s bound for every integer greater than 5040?

Robin’s inequality compares the divisor sum with a logarithmic envelope. The normalization requires care because dividing by a logarithm can reverse an inequality.

$$
\frac{\sigma(n)}{n\log\log n}<e^{\gamma}\quad\Longleftrightarrow\quad\sigma(n)<e^\gamma n\log\log n.
$$

## Argument

Write $\sigma(n)=\sum_{d\mid n}d$ and let $\gamma$ be Euler's constant. For $n>5040$, the strict inequalities $n>3>e$ imply $\log n>1$ and $\log\log n>0$. In particular $D(n)=n\log\log n$ is strictly positive.

Multiplication by $D(n)$ preserves strict order. For arbitrary $s,g\in\mathbb R$ this gives $s/D(n)<e^g$ exactly when $s<e^gD(n)$. Associating the two factors in $D(n)$ yields the displayed form. This argument would fail at a zero of the denominator and would reverse order on its negative range.

## What Lean checks

Lean proves the strict bound for every integer above 5040 by applying the forward direction of the formal Robin criterion to the imported Riemann hypothesis.

[`solution`](Proof.lean#L20)

The file also proves that normalization preserves strict order throughout this range.

From the repository root, run `cd NumberTheory/DivisorSums && lake build NumberTheory.DivisorSums.RobinInequality.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [Robin1984 and Sky’s strict criterion](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias/tree/1881f459eb0c113a45835a34c837b74361fd0b35)

[G. Robin, J. Math. Pures Appl. 63 (1984), 187–213. See also J. C. Lagarias (2002).](https://arxiv.org/abs/math/0008177)
