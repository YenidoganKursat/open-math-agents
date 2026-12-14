[All targets](../../../)

# Li coefficients on the critical line

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.li_criterion_rhs)

The argument uses the pinned Riemann hypothesis proof and analytic criteria. See the [package instructions](../../../#reproduction).

## Problem

Can one show that every Li coefficient of positive index is strictly positive?

Pairing conjugate zeros turns each contribution to a Li coefficient into a squared distance on the unit circle. This explains both the sign and the one extra step needed for strict positivity.

$$
2\Re(1-w_\rho^m)=|1-w_\rho^m|^2,\qquad w_\rho=(\rho-1)/\rho.
$$

## Argument

Fix $m\ge1$. Use the sum over distinct nontrivial zeros with positive imaginary part, assigning $2\Re(1-w_\rho^m)$ to each. This is the convention of the stated problem. The imported Riemann hypothesis places each such zero at $\rho=1/2+i\gamma$. Then $\rho$ and $\rho-1$ have the same modulus, so $|w_\rho|=1$.

For $|z|=1$ one has $|1-z|^2=1-z-\bar z+|z|^2=2\Re(1-z)$. Take $z=w_\rho^m$. The geometric sum bounds $|1-w_\rho^m|$ by $m/|\rho|$. The standard zero count $N(T)=O(T\log T)$ makes the sum of these squares finite by dyadic decomposition.

The map $\rho\mapsto 1-1/\rho$ is injective. Only finitely many values can be $m$th roots of unity, whereas the critical strip contains infinitely many distinct zeros. At least one conjugate pair therefore contributes strictly positively. All other pairs contribute nonnegative amounts, giving $\lambda_m>0$.

## What Lean checks

For every positive index Lean proves strict positivity of the coefficient defined by the sum over distinct zeros of positive imaginary part.

[`solution`](Proof.lean#L21)

The proof applies the Li criterion to the imported theorem for the Riemann hypothesis. The local lemmas explain the unit-circle calculation.

From the repository root, run `cd NumberTheory/RiemannCriteria && lake build NumberTheory.RiemannCriteria.LiPositivity.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [Sky, RH criteria](https://github.com/ChironTheCentaur/rh-lab-rh-criteria/tree/37fb82b9d0efddf855fe444f36efd77cfca9e76f)

[X.-J. Li, The positivity of a sequence of numbers and the Riemann hypothesis (1997).](https://doi.org/10.1006/jnth.1997.2137)
