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

[Pham, Theorem 1.7](https://arxiv.org/pdf/2412.03540v2#page=5) and [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Integral-and-fractional-expectation-thresholds-are-equivalent-September-23-2026/paper.pdf) compare the price parameters at a fixed budget of $1/2$. Changing a vertex price by a factor $C$ changes the price of a $j$-set by $C^j$. The two comparisons answer different questions. The rank factor here also limits a direct application to [exponential avoidance](avoidance.md#open-range).
