[All targets](../../../)

# Simple zeta zeros in a dyadic interval

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/riemannZeta.simple_prop_lt)

The argument uses the Zeta23 dyadic window and a finite ten-point certificate. See the [package instructions](../../../#reproduction).

## Problem

Can the proportion of simple zeros between heights $T$ and $2T$ exceed the stated trigonometric threshold for all sufficiently large $T$?

A strict numerical margin turns a dyadic lower bound with an arbitrary loss into the requested constant and a single error function.

$$
2-c_{\rm MT}^{-1}\le\frac{3559}{5292}<\frac{673}{1000}.
$$

## Argument

Let $N(T,2T)$ count nontrivial zeta zeros in the strip with $T<\Im\rho\le 2T$, with multiplicity. Let $N_s(T,2T)$ count distinct simple zeros on the critical line in the same window. Both endpoints matter. The analytic order is one exactly at a simple zero.

Write $c_{\rm MT}^{-1}=1/2+z\cot z$ with $z=1/\sqrt2$. The trigonometric estimate in the accompanying proof gives the displayed rational upper bound. Set $c=673/1000$, strictly above the required threshold.

The ten-point certificate of Khan and DeWeese bounds the defect in the rank and trace argument. In the dyadic estimate one reaches a coefficient $K=0.6736387063\ldots$ for simple zeros. The accompanying proof uses the exact rational value. Apply the estimate with the positive loss $\varepsilon=K-c$. There is a height $A$ such that $cN(T,2T)\le N_s(T,2T)$ whenever $T\ge A$.

Set $e(T)=c$ for $T<A$ and zero otherwise. Then $e=o(1)$ because it is eventually zero. For smaller heights the left side of $(c-e(T))N(T,2T)\le N_s(T,2T)$ vanishes. Thus the inequality holds for every $T>0$, including windows with no zeros.

## What Lean checks

Lean transfers the ten-point bound to the exact counts in the problem. It proves the strict threshold inequality and supplies an error function for every positive height.

[`solution`](Proof.lean#L35)

The threshold comparison uses rational bounds. The proof retains the simple-zero estimate in the ten-point argument before one passes to a count of all distinct zeros on the line.

From the repository root, run `lake build NumberTheory.ZetaAndLFunctions.SimpleZeros.Proof`.

**Proof sources**  [Khan and DeWeese, ten-point certificate](https://doi.org/10.5281/zenodo.24166562) · [Zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) · [Left to Solve, threshold estimate](https://github.com/lefttosolve2/open-math-agents/blob/25819cc3c45f622f677773c564da0d9889a7be3a/proofs/riemannZeta.simple_prop_lt.R2.H2.R1.H1.lean)

[R. Khan and A. DeWeese, A formally verified lower bound for the proportion of simple critical-line zeros of the Riemann zeta function.](https://github.com/rishikhan/riemannzeta/tree/6fbf39f692950977f8439670ca9ac1648eebfb6b)

[Threshold and counts](Threshold.lean) · [Window estimates](Window.lean) · [Finite certificate](Certificate.lean) · [Dyadic inequality](Transfer.lean)
