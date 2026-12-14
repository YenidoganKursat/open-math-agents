[All targets](../../../)

# The spectator remainder at every truncation order

[Left to Solve](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.H2) · [Lean proof](../../../proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.H2.lean#L826)

Distribute the degree-zero coefficient across finitely many complex weights with sum one. Distributivity recovers the spectator product at every truncation order. The higher coefficients vanish. The final witness has two equal weights.

This is one hypothesis in the Yang–Mills reduction tree. The full mass-gap problem remains outside its scope.

## Verification

The checker compares `OMA.solution` against the exact statement in the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/6659525bd59a76bdad3a13ed8425a3efb0f96cba/reductions/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.lean). The proof uses Lean 4.33.1.

[New construction, #289577](https://github.com/lefttosolve2/open-math-agents/pull/289577) · [Earlier scalar proof](https://github.com/yizhizhangxiu/open-math-agents/blob/32d951f3d8dfd2d41b88b09d39bcdc6a3acc9f60/review-evidence/YangMillsScalarLeaves/CommonModel.lean#L39).

## Sources

The scalar model is adapted from [the construction by yizhizhangxiu](https://github.com/lefttosolve2/open-math-agents/pull/248512). The compactness argument builds on [the unitary norm bound](https://github.com/lefttosolve2/open-math-agents/pull/208619).
