# Rounding fractional covers at the original prices

[Theorems](README.md) · [Paper](../manuscripts/containers/rounding.pdf) · [TeX](../manuscripts/containers/rounding/main.tex) · [Proofs](lean/rounding) · [Rational checks](finite/rounding.py)

A test is a nonempty set of vertices. A target is covered when it contains a purchased test. If the target sizes are at most $r$ and a fractional cover uses tests of size at most $k$, there is an integral cover at the **same prices** costing at most $O(r\ln(2k))$ times as much. The total budget is unrestricted. Even at an arbitrarily small fixed positive probability, the worst ratio is at least $r$ as a supremum.

## Two bounds

Let $\mathcal H$ be a finite family of nonempty targets. Give the vertices arbitrary prices $q_v\ge0$ and write $w(S)=\prod_{v\in S}q_v$. The integral optimum $\tau_q$ is the minimum total price of tests meeting the covering requirement. Let $b_S\ge0$ be fractional weights on nonempty tests of size at most $k$, with $k\ge1$. Write

$$
b[E]=\sum_{S\subseteq E}b_S,\qquad
\varphi_q(b)=\sum_S b_S w(S),\qquad
L_k=5+6\ln(288k^6).
$$

- [Proportional demand](lean/rounding/RoundDense.lean) gives $\tau_q\le L_k\varphi_q(b)$ when $b[E]\ge |E|-1/2$ on every target. This bound has no target rank parameter.
- [Unit demand](lean/rounding/RoundUnit.lean) gives $\tau_q\le(r-1/2)L_k\varphi_q(b)$ when $b[E]\ge1$ and $1\le|E|\le r$. Multiply each weight by $r-1/2$ and apply the first bound. One may take $k=r$ after discarding unused tests.

Integral tests may lie outside the support of $b$. An empty test would cover everything for one unit and is excluded in both problems.

## Counting the remaining purchases

Sample each vertex independently with probability $p_v=q_v/(k+q_v)$. The paper buys a singleton at a sampled vertex if tests contained in the sample give it weight at least $1/4$. Project each test by deleting the sample. Any target still uncovered contains an inclusion-minimal nonempty $T$ with at least $|T|-1/2$ weight on nonempty projections inside $T$.

Select tests independently at probabilities $1-\exp(-a b_S)$ with $a=2\ln(288k^6)$, buy their nonempty projections and pay for every such $T$ still missed. The [sample change](lean/rounding/RoundRecover.lean) adds $T$ to the sample, at a cost of $k^{|T|}$ in the probability calculation.

The [counting lemma](lean/rounding/RoundCount.lean) bounds the number of possible $n$-sets $T$ at a completed sample $Y$ by $(144k^5)^n b[Y]$. To see why the dependence on $b[Y]$ is linear, give a score to every candidate that is a union of whole color classes. At a maximizing coloring, merging two classes has nonpositive total gain. The [gain estimate](lean/rounding/RoundClass.lean) pays for each candidate with several classes. Candidates equal to one class are disjoint, so each test is charged at most $k$ times. The [probability of missing all projections](lean/rounding/RoundRoll.lean) then leaves a summable factor $2^{-n}$.

## What the lower bound proves

Take all $r$-subsets of $N$ vertices at a common price $0\lt t\le1$. Weight $1/r$ on each singleton gives fractional cost $Nt/r$. From an independent $t$-sample delete one vertex per purchased test contained in the sample. At most $r-1$ vertices remain, so the [integral cost](lean/rounding/RoundComplete.lean) is at least $Nt-r+1$. The [ratio](lean/rounding/RoundGap.lean) can approach $r$ as $N$ grows. For singleton solutions one can always round by buying every point of weight at least $1/r$. For general tests these bounds leave a logarithmic gap.

[Pham, Theorem 1.7](https://arxiv.org/pdf/2412.03540v2#page=5) and [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Integral-and-fractional-expectation-thresholds-are-equivalent-September-23-2026/paper.pdf) compare the price parameters at a fixed budget of $1/2$. Changing a vertex price by a factor $C$ changes the price of a $j$-set by $C^j$. The two comparisons answer different questions. The [logarithmic avoidance bound](erasure.md) uses an integral cover throughout. Applying the rounding theorem here would introduce a rank factor.

## Fractional comparisons for log avoidance

Write $D(H)=-\ln\Pr(X\text{ contains no edge of }H)$ for independent vertex sampling at fixed probabilities $0\le p_v\lt1$. Suppose subfamilies $H_i$ of a hypergraph $H$ of rank at most $r$ have weights $a_i\ge0$ with $\sum_{i:E\in H_i}a_i\ge1$ on every edge. Then

$$
D(H)\le r\sum_i a_i D(H_i).
$$

The [factor is sharp](lean/rounding/MixSharp.lean) for every fixed positive common sampling rate below one. The [stronger comparison](lean/rounding/MixGlobal.lean) permits a family to contribute whenever one of its edges is contained in the target. With demand $|E|$ on each target, the factor drops to one. The proof [exposes one coordinate](lean/rounding/MixWitness.lean) at a time. In the branch where that coordinate is present, [less than one unit of exceptional weight](lean/rounding/MixThreshold.lean) may keep the weaker constraint.

**What almost complete retention guarantees.** Suppose a random subfamily keeps each edge with probability at least $\alpha\gt0$. Then $\mathbb E D(H_i)\ge(\alpha/r)D(H)$. As $\alpha$ approaches one from below, the worst ratio can still approach $1/r$. On $r$-letter words of length $n^3$, take edges of one to $r$ words showing a zero in all but at most $n^2$ positions. Keep edges showing a zero at a random position. Each part has a vertex cover of density $1/r$, yet the original [independent sets](lean/rounding/MixSmall.lean) have density at most $r^2/n$.

The [same construction](lean/rounding/MixExamples.lean) also gives a factor approaching $r$ for integral test prices at every fixed common price in $(0,1]$. For those prices the upper bound for general fractional covers still contains the logarithmic factor. See [Theorems 5 and 6](../manuscripts/containers/rounding.pdf#page=9) and the [rational checks](finite/rounding.py).
