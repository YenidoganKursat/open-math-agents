[All targets](../../../)

# Wilson convergence with constant insertions

[Left to Solve](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H1) · [Lean proof](../../../proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H1.lean#L814)

Constant insertions reduce the Wilson averages to grid sums. The grid limit and then the volume limit give the smeared scalar correlations.

This is one hypothesis in the Yang–Mills reduction tree. The full mass-gap problem remains outside its scope.

## Verification

The checker compares `OMA.solution` against the exact statement in the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/6659525bd59a76bdad3a13ed8425a3efb0f96cba/reductions/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.lean). The proof uses Lean 4.33.1.

Prior submission [#228616](https://github.com/lefttosolve2/open-math-agents/pull/228616), [#282120](https://github.com/lefttosolve2/open-math-agents/pull/282120).

## Sources

The scalar model is adapted from [the construction by yizhizhangxiu](https://github.com/lefttosolve2/open-math-agents/pull/248512). The compactness argument builds on [the unitary norm bound](https://github.com/lefttosolve2/open-math-agents/pull/208619).
