[All targets](../../../)

# A primorial bound for Euler’s totient

**Lean proof with external libraries**

[Lean 4 proof](Proof.lean) · [Left to Solve](https://lefttosolve.com/p/mo-311650)

The proof uses Robin1984 and the pinned Riemann hypothesis proof. A separate finite check verifies the primorial bound only up to 10000. See the [package instructions](../../../#reproduction).

## Problem

Can the primorial criterion for the Riemann hypothesis be extended to all integers greater than two with a correction for missing prime factors?

A factor $1+1/p_k$ covers the loss in replacing missing primes below the next primorial. Even powers of primes supply this margin in the tail integral. An integer calculation handles the smaller cutoffs.

$$
\varphi(n)<\frac{n\,2^{s(n)-\omega(n)}}{e^\gamma\log\log n},\qquad n>2.
$$

## Argument

Write $P_k=\prod_{i=1}^k p_i$ for the product of the first $k$ primes. Choose $k=s(n)$ minimal with $n\le P_k$, put $p=p_k$ and let $\omega(n)$ count the distinct primes dividing $n$. Here $n>2$, so $p\ge3$. The aim is to prove the displayed inequality under the Riemann hypothesis (RH) and to establish the equivalence in the problem.

The factor $2^{k-\omega(n)}$ alone need not compare the two normalized totients. At $n=165$ the two sides are $16/33$ and $16/35$. We prove instead

$$
\frac{\varphi(n)}n\le 2^{k-\omega(n)}\frac{\varphi(P_k)}{P_k}\left(1+\frac1p\right).
$$

Set $w(r)=2(1-1/r)$. Euler's product formula reduces the comparison to products of $w$. Cancel common primes. Let $A$ be the missing odd primes at most $p$, and $E$ the new prime factors above $p$. Since $w(2)=1$ and the radical of $n$ is at most $P_k$, the only cost of ignoring two is

$$
\sum_{e\in E}\log e\le\log 2+\sum_{a\in A}\log a.
$$

For $p\ge17$ set $B=\log(p+2)$, $d=\log2$, $Q=B-d$ and $F(v)=\log w(e^v)$. Take $u=F(Q)/Q$ and $t=(F(B)-F(Q))/d$. Concavity and the two inequalities $w(3)^{50}\ge3^{13}$ and $w(19/2)^{50}\le(19/2)^{13}$ give $0\le t\le u\le13/50$. The chord from $Q$ to $B$ and its extension yield

$$
F(v)\ge tv+(u-t)\min(v,Q)\quad(\log3\le v\le B),
$$

with the reversed inequality for $v\ge B$. Put $m=|E|$. Each $\log e\ge B$, so $\sum_{a\in A}\log a\ge mB-d$. Capping the terms at $Q$ leaves at least $mQ$. Indeed, either $m$ terms reach $Q$ or the total lost is at most $(m-1)d$. Thus the logarithmic excess of the new weights is at most $td=F(B)-F(Q)=\log(1+1/p)$.

For $3\le p\le13$ a finite recursion compares products directly. With a remaining budget $N$ and least permitted factor $m$, split off a factor $r\ge m$, then recurse with budget $\lfloor N/r\rfloor$ and least factor $r+1$. At most one factor can exceed $\sqrt N$. The largest starting budget is $30030$.

Let $\theta(x)=\sum_{q\le x}\log q$ over primes and $\psi(x)=\sum_{q^a\le x}\log q$ over their positive powers. Define

$$
f(x)=e^\gamma\log\theta(x)\prod_{q\le x}(1-1/q),\qquad W(t)=\frac{1/\log t+1/\log^2t}{t^2}.
$$

For $x\ge10000$, the finite Mertens remainder and Robin's weighted estimate under RH give, with $J(x)=\int_x^\infty(\psi(t)-t)W(t)\,dt$,

$$
\log f(x)\le J(x)-\int_x^\infty(\psi(t)-\theta(t))W(t)\,dt+\frac4x,\qquad J(x)\le\frac{1}{10\sqrt x\log x}.
$$

The first bound follows by expanding the logarithm of the prime product and using the tangent bound for $\log\log x$. In the second bound the coefficient is at most $(1+1/\log x+4/\log^2x)/20$, since $\gamma+2-\log(4\pi)\le1/20$.

Every prime power up to $\sqrt t$ contributes its square to $\psi(t)-\theta(t)$. Hence this difference is at least $\psi(\sqrt x)\ge3\sqrt x/5$ for $t\ge x$. The last estimate follows from $\psi(s)\ge(s-1)\log2-\log(s+2)$ and $\log u<u/100+4$. As $W(t)$ is the negative derivative of $1/(t\log t)$, this proves

$$
\log(f(x)(1+1/x))\le \frac5x-\frac{1}{2\sqrt x\log x}<0,
$$

where $\log x<\sqrt x/10$ follows by applying the same logarithm bound to $\sqrt x$.

For smaller primes the recursion keeps $D=\prod_{q\le p}q$ and $H=\prod_{q\le p}(q-1)$. The harmonic sum through 256 gives $e^\gamma<1.785$. Put $y=Dp/(1.785H(p+1))$. Starting at $1+y/2^{19}$, round down to multiples of $10^{-12}$ at the start and after each of nineteen squarings. The result $a$ is at most $e^y$. Lean checks $D<2^{\lfloor a/0.69315\rfloor}$ at each prime from 3 through 10000. Thus $\log\log D<y$.

Both ranges give $f(p)(1+1/p)<1$. Use $\theta(p)=\log P_k$ and $\log\log n\le\log\log P_k$ in the arithmetic comparison to conclude.

## What Lean checks

Lean proves the primorial margin assuming RH, then establishes the bound at every integer greater than two. The finite certificate is checked by kernel reduction.

[`quantitative_margin`](Proof.lean#L1072) · [`solution`](Proof.lean#L1082)

For the converse the proof uses the imported theorem of Alpöge and Claude directly. It does not require a separate derivation of RH from the totient inequality.

From the repository root, run `cd NumberTheory/DivisorSums && lake build NumberTheory.DivisorSums.TotientCriterion.Proof`.

**Proof sources**  [Alpöge and Claude, RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh) · [Robin1984 and Sky’s strict criterion](https://github.com/ChironTheCentaur/rh-lab-robin-lagarias/tree/1881f459eb0c113a45835a34c837b74361fd0b35) · [Left to Solve, arithmetic comparison](https://github.com/lefttosolve2/open-math-agents/blob/25819cc3c45f622f677773c564da0d9889a7be3a/proofs/mo-311650.R1.H2.lean) · [Reduction to primorials](https://github.com/lefttosolve2/open-math-agents/blob/25819cc3c45f622f677773c564da0d9889a7be3a/reductions/mo-311650.R1.lean)

[J.-L. Nicolas, Small values of the Euler function and the Riemann hypothesis (2012).](https://arxiv.org/abs/1202.0729)
