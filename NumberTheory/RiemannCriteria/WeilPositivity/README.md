[All targets](../../../)

# The sign of Weil’s quadratic form

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.weil_positivity_criterion_rhs)

The argument uses the pinned Riemann hypothesis proof and analytic criteria. See the [package instructions](../../../#reproduction).

## Problem

Why does the local side of Weil’s formula have a nonpositive sign for the reflected convolution of an admissible real test function?

For a real test function, reflection becomes conjugation on the critical line. The sign of the local terms depends on which side of the explicit formula contains the zero sum.

$$
W_\infty(g*\widetilde g)+\sum_p W_p(g*\widetilde g)=-\sum_\rho |F_g(\rho)|^2\le0.
$$

## Argument

Take a real smooth compactly supported test function satisfying the vanishing conditions of the problem. Put $\widetilde g(x)=g(-x)$ and $F_g(s)=\int_{\mathbb R}g(x)e^{(s-1/2)x}\,dx$. Compact support permits Fubini's theorem. It yields $F_{g*\widetilde g}(s)=F_g(s)F_g(1-s)$.

Under RH, $1-\rho=\bar\rho$. Reality of $g$ gives $F_g(\bar\rho)=\overline{F_g(\rho)}$. Thus each zero contributes a squared modulus. The imposed test conditions remove the pole terms in the convention of the stated explicit formula.

## What Lean checks

Lean proves the sign of the sum of the archimedean and nonarchimedean terms for every admissible test function.

[`solution`](Proof.lean#L21)

The test-function conditions are explicit arguments. The proof uses the forward direction of the formal Weil criterion and the imported Riemann hypothesis.

From the repository root, run `cd NumberTheory/RiemannCriteria && lake build NumberTheory.RiemannCriteria.WeilPositivity.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [Sky, RH criteria](https://github.com/ChironTheCentaur/rh-lab-rh-criteria/tree/37fb82b9d0efddf855fe444f36efd77cfca9e76f)

[E. Bombieri and J. C. Lagarias, Complements to Li’s criterion for the Riemann hypothesis (1999).](https://websites.umich.edu/~lagarias/doc/bombieri.pdf)
