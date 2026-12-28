# Theorems by topic

[Overview](../README.md) · [中文](STATUS.zh-CN.md) · [Papers and TeX](../manuscripts/README.md) · [Lean index](index.md) · [Verification](verification.md)

## CNF representations

Three choices determine the problem. Which assignments must be preserved? Can a piece use extra variables? Is the resource the total number of pieces or the number that can contain one solution?

| Model | Result and formal statements |
| --- | --- |
| [Exact union on the input variables](cnf.md) | The optimal worst-case clause density has order $\Theta_k((\log(1/\varepsilon)/\varepsilon)^{k-1})$ for each fixed width. At width two, the same partition attains the sharp density and occurrence bounds. [Fixed width](../explicit/ExplicitRelease.lean) · [Width two](lean/binary/PrintedLimits.lean) |
| [Exact projection at width two](cnf.md#how-much-can-auxiliary-variables-save-at-width-two) | The four leading constants persist with $\varepsilon n\ln^c(1/\varepsilon)$ auxiliary bits per piece for every fixed $c\ge0$. [Limits](lean/binary/LiftLimits.lean) · [Explicit weighted bound](lean/binary/LiftExplicit.lean) |
| [Width-dependent rates](cnf.md#growing-width) | A budget $(C/\varepsilon)^k$ forces $C=\Omega(\ln k)$ at $\varepsilon=k^{-k}$. [Necessary rates](lean/width/TunedBarrier.lean) · [Sufficient rates](lean/width/TunedCutoffs.lean) |
| [Prime implicants](implicants.md) | The sharp exponential weight is $(1-2^{-k})/k$ per literal against the satisfying fraction. Clause pairs force a multiplicative loss depending on the signs of shared variables. [Equality](lean/implicants/BlockEquality.lean) · [Stability](lean/implicants/BlockClauses.lean) · [Sharp order for pairs](lean/implicants/BlockPairSharp.lean) |
| [Multiplicity](multiplicity.md) | With no limit on the number of pieces, saving clauses can force exponentially many pieces to accept the same assignment. [Load exponent](lean/multiplicity/OverlapLimit.lean) |
| [Partitions](partition.md) | A structural theorem for signed binary formulas yields a necessary and sufficient test for a one-clause saving at a given load. [Refinement](lean/multiplicity/BistarRefine.lean) · [Criterion](lean/multiplicity/BistarCriterion.lean) |
| [Existential projection](representations.md#worst-case-projection) | Worst-case clause and dictionary bounds allow auxiliary variables and relative error in symmetric difference. [Uniform bounds](lean/projection/LinkedSharp.lean) |
| [Typical positive inputs](representations.md#typical-inputs) | The optimal dictionary cost depends on whether error is permitted. For one exact projected piece, witness uniqueness matters at width two. [Dictionary profile](lean/typical/ProfileLaw.lean) · [Unique witnesses](lean/typical/ExactBinary.lean) |

For the exact-union question, disjoint pieces give the upper bounds and arbitrary overlapping pieces are allowed in the lower bounds. The [multiplicity problem](multiplicity.md#problem) instead fixes a product of positive cliques and varies the clause budget.

## Random graphs

[Bounded-degree universality](universality.md) asks when one random graph contains every target of the specified order and degree bound. Fix $\Delta\ge2$ and $h\ge0$. Write $d=\Delta+1$ and let $Z_i$ count vertices outside all copies of $K_d$ after $i$ edges of a uniform random ordering. Let $U_a$ mean that the current graph contains every graph on $n-a$ vertices of maximum degree at most $\Delta$. With high probability the following equivalence holds at **every** step $i$ and for **every** $0\le a\le h$.

$$
U_a(G_i)
\quad\Longleftrightarrow\quad
Z_i\le a+\mathbf 1_{d\nmid(n-a)}.
$$

For example, at the centre of the critical window for $\Delta=2$ and $a=0$, the limiting probability is $1/e$ if $3\mid n$ and $2/e$ otherwise. The [process and window](lean/universality/OrdersGraph.lean) take the [clique-factor theorem](lean/universality/OrdersFactor.lean) as an explicit hypothesis. The [one-density lemma](lean/universality/AnchorTheorem.lean) is independent of that hypothesis. For the threshold order and a stronger one-density estimate, see [Han and Zhan, Corollaries 1.3 and 6.2](https://arxiv.org/pdf/2612.26620v1#page=30).

A separate [adaptive deletion problem](representations.md#typical-inputs) estimates how many cliques survive when an adversary sees the random graph before choosing which edges to remove. It is used for typical CNFs.

## Hypergraph containment

A test is a nonempty set of vertices. A cover supplies a test inside every edge. Write $\tau_q$ for its least possible total cost when a test of size $j$ costs $q^j$. How does this cost control the probability that a sample contains no complete edge?

[Logarithmic sampling and simultaneous containers](erasure.md) answer the two questions of Campos and Cheng. For $r\ge2$ the least time loss $d$ giving avoidance probability at most $\exp(-(t-d)\tau_q)$ has order $\min(t,\ln r)$ at every $t=p/q\gt0$. Along $t\to\infty$ the sharp uniform exponent is $(1+o(1))tT$ at every price threshold $T\gt0$ exactly when $\ln r=o(t)$. [Lean bound](lean/delay/DelayGraph.lean) · [Criterion](lean/erasure/LogRankCriterion.lean) · [One fingerprint for many weighted systems](lean/weightedcells/FlexSimultaneous.lean)

The following results give smaller multipliers under structural assumptions, exact rates in special cases, and comparisons with other ways of measuring cover cost.

- [Local traces](avoidance.md#local-traces) control both conclusions without a bound on the total cost. If the intersections on each minimal edge are nested or disjoint, the multipliers are $4$ for avoidance and $16$ for fingerprints.
- [Pair codegrees](avoidance.md#pair-codegrees) can be bounded even when all pairs on one edge occur as traces. At codegree two the multipliers are $512$ and $2048$. For fixed $0\lt q\le1/96$ the [worst cost of combining pointwise tests](avoidance.md#cost-of-the-pointwise-trace-method) is $h(r)-h(h(r))+O_q(1)$, with $h$ the iterated binary logarithm.
- [Degree and edge counts](avoidance.md#degree-and-total-number-of-edges) give multipliers $O(\ln r/\ln\ln r)$ for avoidance and fingerprints when the maximum degree or the number of minimal edges per vertex on average is polynomial in the rank $r$. No component bound is required. [The density requirement](avoidance.md#why-a-density-condition-matters) matters even for connected uniform hypergraphs.
- [Two sampling intensities](avoidance.md#general-estimates) give direct estimates in terms of the desired exponent. A separate [selection lemma](regular.md) controls all the insertion probabilities on one downset.
- [One fingerprint for many constraints](avoidance.md#one-fingerprint-for-many-constraints) gives local covers on every subset of a decoded container. The [conditional implication](avoidance.md#from-probabilities-to-local-covers) takes a multiplier $B\ln r$ for avoidance to $4B\ln r$ for fingerprints.
- [Rounding at the original prices](rounding.md) converts fractional covers into integral covers at cost $O(r\ln(2k))$ times the fractional cost. Here $k$ bounds the size of a fractional test. The result permits unequal vertex prices and unbounded total cost. The [lower example](rounding.md#what-the-lower-bound-proves) requires a factor approaching $r$. For [log avoidance](rounding.md#fractional-comparisons-for-log-avoidance) the exact factor is $r$.
- [Persistence under thinning](persistence.md) compares minimal remainders at two observations of the same independent set. The loss is zero precisely for matroids with positive parameters. For at least four points, its [largest ratio](lean/persistence/KeepProfile.lean) to the cubic prediction occurs exactly on spanning stars centred at a point of minimum odds times deletion probability, up to redundant edges.
- [Random restrictions](restriction.md) allow the cheapest cover to change after sampling. With $m$ clones per point, independent half sampling and $r=2^m/m^{\gamma+o(1)}$, the uniform reciprocal price tends to $\gamma$ for $\gamma\ge0$. For a single edge and noninteger $\gamma\gt0$ the limit is $\lceil\gamma\rceil$.
- [The high-confidence spectrum](confidence.md) identifies the integer leading coefficient at every fixed price. For graphs the [first four ninths after each integer](lean/confidence/SplitFour.lean) have a constant coefficient. For every $T\ge137$ the [coefficient](lean/confidence/SplitCapDouble.lean) at $T+1$ is exactly twice the coefficient at $T$. At an integer, [equality for a single graph](lean/confidence/SplitEquality.lean) holds precisely for the finite-time extremizers. The [number of optimal vertex covers](lean/confidence/CountLaw.lean) bounds the edit cost uniformly in the price. A single finite optimization approximates all moving prices on any bounded interval. The first two terms through price one and the transition at $r/(r-1)$ for every $r\ge3$ have exponentially small errors. At thresholds up to one, a [bound on light vertices per edge](confidence.md#critical-sampling-with-few-light-vertices-per-edge) gives an exact reduction to lower rank.
- [Mixed tests on graphs](confidence.md#mixed-tests-and-optimal-vertex-covers) bound the number of optimal vertex covers by $2^{\lfloor T\rfloor}$ at every price $T$ for bipartite graphs, 2-degenerate graphs, graphs with no induced five-vertex path, [claw-free graphs](lean/confidence/TraceClaw.lean) and graphs with a [vertex cover on at most seven vertices](lean/confidence/TraceVolume.lean). [Summing trace capacities](confidence.md#summing-the-trace-classes) gives the bound even when all paths with a light middle vertex and a light endpoint share one edge. For residual price below six, [any two classes with spare capacity](confidence.md#purchase-overlap-and-spare-capacity) at a fixed reference must share purchase weight at least one. The unrestricted graph spectrum remains open.
- [Independent sets with a domination threshold](domination.md) are independent sets that give each omitted vertex at least $k$ neighbors in the set. There are at most $1.79^{N/k}$ on $N$ vertices. With at most $d$ omitted vertices the maximum over all graphs is exactly $2^{\lfloor d/k\rfloor}$ for $1\le k\le5$. For each $k$ the proposed general bound [reduces to a finite test](lean/confidence/SplitFiniteEquivalence.lean). A [cutoff](domination.md#one-cutoff-for-real-weights) independent of $k$ restricts the real-weight problem to levels at most $137$.
- [Rank two](rank-two.md) gives a sharp bound in terms of the minimum integral price for all weighted graphs. At any fixed $t=p/q\gt0$ the exact supremum for ordinary sampling at integer threshold $m$ is $(2e^{-t}-e^{-2t})^m$. For real $T\ge0$ the [logarithmic deficit](rank-two.md#between-integers) is comparable to the distance of $T$ from an integer, uniformly in $T$. For each individual weighted graph the [stability theorem](rank-two.md#near-equality) estimates the cost of vertex and edge changes from the probability deficit. The [best lower coefficient](lean/ranktwo/RateOrder.lean) has order $t^6$ as $t$ tends to zero.

The [two-logarithm bound](lean/avoidance/RatioScale.lean) suffices for the universality proof. [Proof dependencies](verification.md) explain where it enters and how to check the formal hypotheses.
