# Lean proofs for 31 Left to Solve targets

Compiled by Kürşat Yenidoğan. Each row links to a mathematical explanation, the registered proposition and its proof. The author and source notices accompany the individual arguments.

## Scope

All twelve Yang–Mills files passed the local Left to Solve checker against their respective steps in the reduction tree. Three shorter proofs were submitted in [PR #289302](https://github.com/lefttosolve2/open-math-agents/pull/289302). Two new constructions were submitted in [PR #289577](https://github.com/lefttosolve2/open-math-agents/pull/289577). The remaining seven have earlier submissions by other contributors, credited below. This collection is a fork archive. Only linked submissions have been sent for registry review. None of these steps establishes the full Yang–Mills mass gap.

The nineteen number-theory proofs require libraries outside the [submission checker’s import rules](https://lefttosolve.com/join.txt). All nineteen statements were checked against their compiled Lake modules in the pinned environments. The audit found only `propext`, `Classical.choice` and `Quot.sound`. These checks are separate from registry acceptance.

[PR #289653](https://github.com/lefttosolve2/open-math-agents/pull/289653) supplies five reductions for the primitive-root problems. For A377178 the file addresses the remaining tail estimate. Each reduction proves an implication from two open hypotheses. Four other Artin targets have [existing published Lean proofs](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/Solution.lean#L30-L55) reported to Left to Solve. The other ten boards already contained prior-work reports. A report records a source for review. It gives no proof credit.

## Reproduction

The Yang–Mills files each declare `OMA.solution`. To verify a file, use a separate [Left to Solve checkout](https://github.com/lefttosolve2/open-math-agents/tree/6659525bd59a76bdad3a13ed8425a3efb0f96cba) with the [official setup](https://github.com/lefttosolve2/open-math-agents/blob/6659525bd59a76bdad3a13ed8425a3efb0f96cba/VERIFY.md). In that checkout, copy the selected file into `proofs/` and run `bash tools/check.sh proofs/<id>.lean`. Each file is checked separately against the published parent reduction.

The number-theory packages pin the dependencies for each group. Start in this directory and run the block for the group you need. The first block checks the simple-zero estimate.

```sh
lake exe mathlib/cache get
lake build NumberTheory.ZetaAndLFunctions.SimpleZeros.Proof

(
  cd NumberTheory/RiemannCriteria
  lake exe mathlib/cache get
  lake build
)

(
  cd NumberTheory/DivisorSums
  lake exe mathlib/cache get
  lake build
)

(
  cd NumberTheory/PrimitiveRoots
  lake exe mathlib/cache get
  lake build
)

```

The Riemann criteria and divisor sums packages use Lean 4.35.0. The primitive-root package uses Lean 4.36.0. The simple-zero estimate uses Lean 4.33.0. The four projects have separate manifests.

## Proof index

### Yang–Mills steps

| Explanation | Registered target | Source | Provenance |
|---|---|---|---|
| [A regular Wilson family](YangMills/WilsonAndReconstruction/RegularWilsonFamilies/) | [`R1.H2.R2.H1`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H1) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H1.lean) | [Shorter proof, #289302](https://github.com/lefttosolve2/open-math-agents/pull/289302) |
| [Wilson convergence with constant insertions](YangMills/WilsonAndReconstruction/WilsonConvergence/) | [`R1.H2.R2.H2.R1.H1`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H1) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H1.lean) | Prior submission [#228616](https://github.com/lefttosolve2/open-math-agents/pull/228616), [#282120](https://github.com/lefttosolve2/open-math-agents/pull/282120) |
| [Reconstruction in a one-dimensional vacuum space](YangMills/WilsonAndReconstruction/WightmanReconstruction/) | [`R1.H2.R2.H2.R1.H2`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.lean) | Prior submission [#248512](https://github.com/lefttosolve2/open-math-agents/pull/248512) |
| [Algebraic identities for scalar fields](YangMills/WilsonAndReconstruction/AlgebraicReconstruction/) | [`R1.H2.R2.H2.R1.H2.R1.H1`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean) | Prior submission [#285094](https://github.com/lefttosolve2/open-math-agents/pull/285094) |
| [Entire continuation of scalar correlations](YangMills/WilsonAndReconstruction/AnalyticReconstruction/) | [`R1.H2.R2.H2.R1.H2.R1.H2`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H2) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H2.lean) | [New construction, #289577](https://github.com/lefttosolve2/open-math-agents/pull/289577) · [Earlier scalar proof](https://github.com/yizhizhangxiu/open-math-agents/blob/32d951f3d8dfd2d41b88b09d39bcdc6a3acc9f60/review-evidence/YangMillsScalarLeaves/CommonModel.lean#L36) |
| [An exact single-channel operator product expansion](YangMills/WilsonAndReconstruction/ProductExpansion/) | [`R1.H2.R2.H2.R1.H3`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean) | Prior submission [#248512](https://github.com/lefttosolve2/open-math-agents/pull/248512) |
| [A uniform bound for the scalar OPE coefficient](YangMills/WilsonAndReconstruction/CoefficientBound/) | [`R1.H2.R2.H2.R1.H3.R1.H1`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.H1) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.H1.lean) | Prior submission [#285372](https://github.com/lefttosolve2/open-math-agents/pull/285372) |
| [The spectator remainder at every truncation order](YangMills/WilsonAndReconstruction/SpectatorRemainder/) | [`R1.H2.R2.H2.R1.H3.R1.H2`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.H2) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.R1.H2.lean) | [New construction, #289577](https://github.com/lefttosolve2/open-math-agents/pull/289577) · [Earlier scalar proof](https://github.com/yizhizhangxiu/open-math-agents/blob/32d951f3d8dfd2d41b88b09d39bcdc6a3acc9f60/review-evidence/YangMillsScalarLeaves/CommonModel.lean#L39) |
| [Vacuum centering of the trace field](YangMills/TraceAndWick/VacuumCentering/) | [`R1.H2.R2.H2.R1.H4.R1.H1`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H1) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H1.lean) | [Shorter proof, #289302](https://github.com/lefttosolve2/open-math-agents/pull/289302) |
| [Excluding Wick profiles by a trace limit](YangMills/TraceAndWick/TraceExclusion/) | [`R1.H2.R2.H2.R1.H4.R1.H3`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H3) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H3.lean) | [Shorter proof, #289302](https://github.com/lefttosolve2/open-math-agents/pull/289302) |
| [Positive masses and finite Wick profiles](YangMills/TraceAndWick/MassiveProfiles/) | [`R2.H1.R2.H2`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R2.H1.R2.H2) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R2.H1.R2.H2.lean) | Prior submission [#261962](https://github.com/lefttosolve2/open-math-agents/pull/261962) |
| [Measurability of complex-time slices](YangMills/AnalyticContinuation/ComplexTimeSlices/) | [`R1.H2.R1.H3.R1.H2.R2.H1`](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R2.H1) | [Lean](proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R2.H1.lean) | Prior submission [#273519](https://github.com/lefttosolve2/open-math-agents/pull/273519) |

### Number theory

| Explanation | Registered target | Source | External libraries and registry record |
|---|---|---|---|
| [Li coefficients on the critical line](NumberTheory/RiemannCriteria/LiPositivity/) | [`RiemannHypothesis.li_criterion_rhs`](https://lefttosolve.com/p/RiemannHypothesis.li_criterion_rhs) | [Lean](NumberTheory/RiemannCriteria/LiPositivity/Proof.lean) | GRH + RHCriteria · Prior report on file |
| [Robin’s strict divisor-sum inequality](NumberTheory/DivisorSums/RobinInequality/) | [`RiemannHypothesis.robin_criterion_rhs`](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion_rhs) | [Lean](NumberTheory/DivisorSums/RobinInequality/Proof.lean) | GRH + RobinLagarias · Prior report on file |
| [From Littlewood’s bound to the Lindelöf limit](NumberTheory/RiemannCriteria/Lindelof/) | [`Lindelöf`](https://lefttosolve.com/p/wp-lindelof-hypothesis-that-for-all-varepsilon-0-zeta-1-2-it-o-t-varepsilon) | [Lean](NumberTheory/RiemannCriteria/Lindelof/Proof.lean) | GRH · Prior report on file |
| [Positive density in Artin’s conjecture](NumberTheory/PrimitiveRoots/PositiveDensity/) | [`ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i`](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i) | [Lean](NumberTheory/PrimitiveRoots/PositiveDensity/Proof.lean) | Artin · External proof reported |
| [The uncorrected Artin constant](NumberTheory/PrimitiveRoots/ArtinConstant/) | [`ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii`](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii) | [Lean](NumberTheory/PrimitiveRoots/ArtinConstant/Proof.lean) | Artin · External proof reported |
| [The harmonic-number bound for divisor sums](NumberTheory/DivisorSums/LagariasInequality/) | [`RiemannHypothesis.lagarias_criterion_rhs`](https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion_rhs) | [Lean](NumberTheory/DivisorSums/LagariasInequality/Proof.lean) | GRH + RobinLagarias · Prior report on file |
| [The sign of Weil’s quadratic form](NumberTheory/RiemannCriteria/WeilPositivity/) | [`RiemannHypothesis.weil_positivity_criterion_rhs`](https://lefttosolve.com/p/RiemannHypothesis.weil_positivity_criterion_rhs) | [Lean](NumberTheory/RiemannCriteria/WeilPositivity/Proof.lean) | GRH + RHCriteria · Prior report on file |
| [The Mellin obstruction to Beurling–Nyman density](NumberTheory/RiemannCriteria/BeurlingNyman/) | [`RiemannHypothesis.beurling_nyman_criterion_rhs`](https://lefttosolve.com/p/RiemannHypothesis.beurling_nyman_criterion_rhs) | [Lean](NumberTheory/RiemannCriteria/BeurlingNyman/Proof.lean) | GRH + RHCriteria · Prior report on file |
| [Lagarias’ criterion and the equality case](NumberTheory/DivisorSums/LagariasCriterion/) | [`RiemannHypothesis.lagarias_criterion`](https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion) | [Lean](NumberTheory/DivisorSums/LagariasCriterion/Proof.lean) | RobinLagarias · Prior report on file |
| [Robin’s criterion at the cutoff](NumberTheory/DivisorSums/RobinCriterion/) | [`RiemannHypothesis.robin_criterion`](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion) | [Lean](NumberTheory/DivisorSums/RobinCriterion/Proof.lean) | RobinLagarias · Prior report on file |
| [Negative integers in OEIS A120629](NumberTheory/PrimitiveRoots/NegativeIntegers/) | [`oeis-a120629`](https://lefttosolve.com/p/oeis-a120629) | [Lean](NumberTheory/PrimitiveRoots/NegativeIntegers/Proof.lean) | Artin · [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a120629.R1.lean) |
| [Local factors for odd powers](NumberTheory/PrimitiveRoots/OddPowers/) | [`ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one) | [Lean](NumberTheory/PrimitiveRoots/OddPowers/Proof.lean) | Artin · External proof reported |
| [The quadratic correction for odd powers](NumberTheory/PrimitiveRoots/QuadraticCorrection/) | [`ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`](https://lefttosolve.com/p/ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one) | [Lean](NumberTheory/PrimitiveRoots/QuadraticCorrection/Proof.lean) | Artin · External proof reported |
| [Primitive roots at −7/2](NumberTheory/PrimitiveRoots/NegativeSevenHalves/) | [`oeis-a377177`](https://lefttosolve.com/p/oeis-a377177) | [Lean](NumberTheory/PrimitiveRoots/NegativeSevenHalves/Proof.lean) | Artin · [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a377177.R1.lean) |
| [Primitive roots at 9/2](NumberTheory/PrimitiveRoots/NineHalves/) | [`oeis-a377178`](https://lefttosolve.com/p/oeis-a377178) | [Lean](NumberTheory/PrimitiveRoots/NineHalves/Proof.lean) | Artin · [Reduction for the remaining step](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a377178.R1.H2.R1.lean) |
| [Primitive roots at −9/2](NumberTheory/PrimitiveRoots/NegativeNineHalves/) | [`oeis-a377179`](https://lefttosolve.com/p/oeis-a377179) | [Lean](NumberTheory/PrimitiveRoots/NegativeNineHalves/Proof.lean) | Artin · [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a377179.R1.lean) |
| [A primorial bound for Euler’s totient](NumberTheory/DivisorSums/TotientCriterion/) | [`mo-311650`](https://lefttosolve.com/p/mo-311650) | [Lean](NumberTheory/DivisorSums/TotientCriterion/Proof.lean) | GRH + RobinLagarias · Prior report on file |
| [Primitive roots in arithmetic progressions](NumberTheory/PrimitiveRoots/Progressions/) | [`oeis-a399926`](https://lefttosolve.com/p/oeis-a399926) | [Lean](NumberTheory/PrimitiveRoots/Progressions/Proof.lean) | Artin · [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/8858354de28d7213671546c8279cc77b51c69b7e/reductions/oeis-a399926.R2.lean) |
| [Simple zeta zeros in a dyadic interval](NumberTheory/ZetaAndLFunctions/SimpleZeros/) | [`riemannZeta.simple_prop_lt`](https://lefttosolve.com/p/riemannZeta.simple_prop_lt) | [Lean](NumberTheory/ZetaAndLFunctions/SimpleZeros/Proof.lean) | Zeta23 · Prior report on file |

## Credits

The mathematical sources and earlier proofs are linked from each entry. The Riemann and divisor-sum projects depend on the exact library versions recorded by Lake. The primitive-root arguments use the Artin project and its Dedekind zeta formalization. The simple-zero proof uses Zeta23 and the ten-point certificate of Khan and DeWeese.

Adapted source files retain their own notices. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the Left to Solve materials.
