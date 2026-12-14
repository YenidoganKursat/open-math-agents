[All targets](../../../)

# From Littlewood’s bound to the Lindelöf limit

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/wp-lindelof-hypothesis-that-for-all-varepsilon-0-zeta-1-2-it-o-t-varepsilon)

The critical-line estimate uses the pinned Riemann hypothesis proof. See the [package instructions](../../../#reproduction).

## Problem

Does the zeta function on the critical line grow more slowly than every positive power of height?

A moving exponent in Littlewood’s bound gives a limit for every fixed positive exponent. Keeping half of the requested exponent in reserve makes the convergence explicit.

$$
\lim_{t\to\infty}\frac{|\zeta(1/2+it)|}{t^\varepsilon}=0\qquad(\varepsilon>0).
$$

## Argument

Fix $\varepsilon>0$. The Littlewood bound under RH gives a constant $C>0$ for which $|\zeta(1/2+it)|\le\exp(C\log t/\log\log t)$ for all sufficiently large $t$. A fixed multiplicative constant can be absorbed by enlarging $C$, since $\log t/\log\log t$ tends to infinity.

Increase the lower threshold on $t$ until $t>1$ and $\log\log t\ge 2C/\varepsilon$. Then $C/\log\log t\le\varepsilon/2$. The exponential bound becomes $t^{\varepsilon/2}$ by the monotonicity of $u\mapsto t^u$.

For any eventually nonnegative $f$ below this new bound, division by $t^\varepsilon>0$ gives $0\le f(t)/t^\varepsilon\le t^{-\varepsilon/2}$. The last term tends to zero. This proves the limit with an arbitrary fixed $\varepsilon$ and allows the threshold to depend on that choice.

## What Lean checks

Lean proves the stated limit for the zeta function at every positive exponent. The proof uses the imported Riemann hypothesis and a formal growth estimate on the critical line.

[`solution`](Proof.lean#L19)

The written proof uses Littlewood’s bound. The Lean proof estimates both sides of a narrow strip, applies exponential damping on its horizontal edges and passes to the limit.

From the repository root, run `cd NumberTheory/RiemannCriteria && lake build NumberTheory.RiemannCriteria.Lindelof.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [artnoage, reduction](https://github.com/lefttosolve2/open-math-agents/pull/169987) · [PhantasticUniverse, estimates](https://github.com/lefttosolve2/open-math-agents/pull/221712)

E. C. Titchmarsh, The Theory of the Riemann Zeta-Function, 2nd ed., Chapter XIV.

[Analytic estimates](Littlewood.lean)
