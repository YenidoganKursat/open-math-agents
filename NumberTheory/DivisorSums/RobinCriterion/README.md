[All targets](../../../)

# Robin’s criterion at the cutoff

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion)

The equivalence is imported from the Robin and Lagarias development. See the [package instructions](../../../#reproduction).

## Problem

Why is the strict cutoff at 5040 relevant to Robin’s equivalence with the Riemann hypothesis?

A failure of Robin’s strict inequality has a least index. Describing that index specifies exactly what an initial verification can exclude.

$$
\mathrm{RH}\quad\Longleftrightarrow\quad \forall n>5040,\quad \sigma(n)<e^\gamma n\log\log n.
$$

## Argument

Put $s(n)=\sigma(n)$ and $b(n)=e^\gamma n\log\log n$. Robin's criterion applies to the full set of integers strictly larger than $5040$. Its negation is the existence of an integer $n\ge5041$ with $b(n)\le s(n)$. Equality is included in the failure set because the proposed inequality is strict.

If this set is nonempty, well-ordering gives its least element $N$. Every $m$ with $5040<m<N$ satisfies $s(m)<b(m)$, since otherwise $m$ would be a smaller member. Conversely any such $N$ witnesses failure of the universal bound.

## What Lean checks

Lean proves the equivalence between RH and the strict inequality on the entire interval above 5040.

[`solution`](Proof.lean#L17)

The separate least-failure lemma uses only well-ordering. It applies to arbitrary real sequences.

From the repository root, run `cd NumberTheory/DivisorSums && lake build NumberTheory.DivisorSums.RobinCriterion.Proof`.

**Proof sources**  [Robin1984 and Sky’s strict criterion](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias/tree/1881f459eb0c113a45835a34c837b74361fd0b35)

[G. Robin, J. Math. Pures Appl. 63 (1984), 187–213. See also J. C. Lagarias (2002).](https://arxiv.org/abs/math/0008177)
