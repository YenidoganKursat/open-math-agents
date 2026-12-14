[All targets](../../../)

# The Mellin obstruction to Beurling–Nyman density

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.beurling_nyman_criterion_rhs)

The argument uses the pinned Riemann hypothesis proof and analytic criteria. See the [package instructions](../../../#reproduction).

## Problem

Are balanced sums of dilated fractional-part functions dense in $L^2(0,1)$?

A zero to the right of the critical line would produce a continuous functional that kills every balanced fractional-part sum and detects the constant function.

$$
\int_0^1\{\theta/x\}x^{s-1}\,dx=\frac{\theta}{s-1}-\frac{\theta^s\zeta(s)}s.
$$

## Argument

For $0<\theta\le1$ and $\Re s>1$, subtract the integral of $\lfloor\theta/x\rfloor$ from that of $\theta/x$. Writing the floor as a sum of indicators gives $\sum_{k\ge1}(\theta/k)^s/s$ for the subtracted term. Analytic continuation then gives the identity for $\Re s>0$ with a removable singularity at one.

If $\zeta(\rho)=0$ and $\Re\rho>1/2$, the functional $L(f)=\int_0^1 f(x)x^{\rho-1}\,dx$ is bounded on $L^2(0,1)$ by Cauchy–Schwarz, with norm at most $(2\Re\rho-1)^{-1/2}$. Every sum $\sum c_j\{\theta_j/x\}$ with $\sum c_j\theta_j=0$ lies in its kernel. Yet $L(1)=1/\rho\ne0$.

## What Lean checks

Lean proves density of the stated family of balanced fractional-part sums in the specified space. It applies the formal Beurling–Nyman criterion to the imported Riemann hypothesis.

[`solution`](Proof.lean#L21)

The separating functional in the reverse direction explains why the condition on zeros arises.

From the repository root, run `cd NumberTheory/RiemannCriteria && lake build NumberTheory.RiemannCriteria.BeurlingNyman.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [Sky, RH criteria](https://github.com/ChironTheCentaur/rh-lab-rh-criteria/tree/37fb82b9d0efddf855fe444f36efd77cfca9e76f)

[A. Beurling, A closure problem related to the Riemann zeta-function (1955).](https://pubmed.ncbi.nlm.nih.gov/16589670/)
