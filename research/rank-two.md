# Sharp avoidance bounds for graphs at a given cover price

[Paper](../manuscripts/probability/rank-two.pdf) · [TeX](../manuscripts/probability/rank-two/main.tex) · [Proof index](index.md) · [Finite checks](finite/ranktwo.py) · [Higher ranks](erasure.md) · [Structural cases](avoidance.md)

What is the largest probability that a random set contains no edge, given a lower bound on the cost of covering the edges? In rank two, the answer at each integer threshold is the probability for independent unit pairs. There is a uniform deficit between consecutive integers.

## Weighted graphs

Let $H$ consist of singletons and pairs on a finite vertex set. Give each vertex $i$ weight $w_i\gt0$. Buy vertices at cost $w_i$ and then each uncovered pair $ij$ at cost $w_iw_j$. The minimum total cost $\tau_w(H)$ is the [integral price](lean/confidence/ConfidenceBudget.lean). Buying a vertex forbidden by a singleton is mandatory. The price has no upper cap.

Include $i$ independently with probability $1-e^{-tw_i}$. For every $t\ge0$, the probability $Z_H(t)$ of containing no edge satisfies

$$
Z_H(t)\le(2e^{-t}-e^{-2t})^{\tau_w(H)}.
$$

**Equality at any positive time** holds exactly for disjoint unions of complete bipartite components with total weight one on each side, allowing isolated vertices. Each such component costs one. These are [Theorem A](../manuscripts/probability/rank-two.pdf#page=1), the [inequality](lean/ranktwo/EdgeWeighted.lean), the [component definition](lean/ranktwo/EdgeBlocks.lean) and [both directions of equality](lean/ranktwo/EdgeEquality.lean).

On a triangle with unit weights, packing edge masses under the vertex and pair capacities gives at most $3/2$, whereas the integral price is $2$. The latter gives the correct exponential rate for the probability $3e^{-2t}-2e^{-3t}$. The [degree bound of Sah, Sawhney, Stoner and Zhao](https://arxiv.org/pdf/1805.04021#page=3) has rate $3/2$ on this graph. On the four-cycle with unit weights their bound is exact and the price bound is strict.

## Near equality

How far is an individual graph from the equality cases? First erase any vertices, paying their total weight. Every forbidden singleton must be erased. On the remaining sites choose disjoint complete bipartite blocks and isolated vertices. For each pair whose adjacency changes pay twice the product of the endpoint weights. A block of side weights $a,b$ also costs $a\lvert1-b\rvert+b\lvert1-a\rvert$. Write $\rho$ for the [minimum total cost](lean/ranktwo/RepairNormal.lean).

For $g(t)=-\ln(2e^{-t}-e^{-2t})$ and all $t\gt0$, [Theorem C](../manuscripts/probability/rank-two.pdf#page=24) gives

$$
c(t)\rho\le -\ln Z_H(t)-g(t)\tau_w(H)\le(t^2+4t)\rho.
$$

One can also start from the number $n$ of vertex covers of weight $T$ when every test cover costs at least $T$. By [Theorem I of the spectrum paper](../manuscripts/probability/confidence.pdf#page=75),

$$
n\ge 2^{T-\delta}\quad\Longrightarrow\quad
\rho\le 72\delta,\qquad -\ln Z_H(t)-g(t)T\le 72(t^2+4t)\delta.
$$

The [edit bound](lean/confidence/CountLaw.lean) does not depend on $T$ or graph size. For instance, at price $m+s$, at least $2^m$ such covers imply $\rho\le72s$ even when $m$ is large. The [probability estimate](lean/confidence/CountTransfer.lean) holds simultaneously for all positive times.

Let $L(t)$ be the largest lower coefficient valid for every weighted graph. Equivalently, take the infimum of the deficit divided by $\rho$ over graphs with $\rho\gt0$. [Theorem D](../manuscripts/probability/rank-two.pdf#page=35) determines its order for $0\lt t\le1$.

$$
\frac{e^{-8}}{3072000000000}t^6\le L(t)\le\frac{t^6}{18}.
$$

The [lower estimate](lean/ranktwo/RateSixth.lean) uses the descent on the interval from $t/2$ to $t$, where the relevant weighted degrees are bounded by two. To see why a lower power cannot work uniformly, [construct graphs from words](lean/ranktwo/RateDesignGraph.lean). A [rectangle estimate](lean/ranktwo/RateDesignRectangle.lean) forces large edit cost, while [counting legal extensions](lean/ranktwo/RateSum.lean) keeps the probability large. Optimizing the total weight [cancels the fourth-order loss](lean/ranktwo/RateCancel.lean). The [two bounds](lean/ranktwo/RateOrder.lean) leave the leading constant open.

The [best upper coefficient](lean/ranktwo/RateUpperOrder.lean) lies between $(t+t^2)/45$ and $t^2+4t$. A single compulsory vertex forces the linear term at small time. One pair with both weights $1/t$ forces the quadratic term at large time.

The [lower coefficient](lean/ranktwo/RepairInterval.lean) is bounded away from zero on compact subintervals of positive time. At a threshold $T\le\tau_w(H)$, add $g(t)(\tau_w(H)-T)$ to each term of the [comparison](lean/ranktwo/RepairStability.lean). Small logarithmic deficit at a single positive time implies [small deficit at every bounded positive time](lean/ranktwo/RepairTransfer.lean), with a factor depending on the original time and the chosen upper endpoint.

For [ordinary sampling](lean/ranktwo/RepairOrdinary.lean) at $0\lt p=tq\le 1/2$, compare the probability of missing every edge to the same curve at $\tau_q(H)$. Its logarithmic deficit is comparable to $\rho+q\tau_q(H)$ at fixed $t$. This separates the cost of changing the graph from the extra loss caused by sampling with a positive common price.

## Ordinary sampling

Take a common price $q\gt0$ and include each vertex with probability $p=tq\le1$. For fixed $t\gt0$, let $A_2(T,t)$ be the [supremum](lean/confidence/PeakSupremum.lean) over all finite rank-at-most-two systems and all such $q$ with $\tau_q(H)\ge T$. Both the integer and noninteger results also hold for the strict requirement $\tau_q(H)\gt T$.

For every nonnegative integer $m$, [Theorem B](../manuscripts/probability/rank-two.pdf#page=2) gives

$$
A_2(m,t)=(2e^{-t}-e^{-2t})^m.
$$

The [upper bound](lean/ranktwo/EdgeExact.lean) uses $1-e^{-p}\le p$. For the [lower bound](lean/ranktwo/PairLimit.lean) take $m$ disjoint copies of $K_{n,n}$ at $q=1/n$ and $p=t/n$. Add $K_{1,n}$ on new vertices to exceed the threshold. The price is $m+1/n$. Let $n$ grow. This explains why the extremum is a supremum in the ordinary model.

## Between integers

Put $g(t)=t-\ln(2-e^{-t})$, $h=1-e^{-t}$, $T=m+x$ and $0\le x\lt1$. At fixed $t\gt0$ there is an explicit $\gamma(t)\gt0$ such that for all $m,x$,

$$
\gamma(t)\operatorname{dist}(T,\mathbb Z)
\le -\ln A_2(T,t)-g(t)T
\le \frac{th^2}{1+h}x(1-x).
$$

The [lower estimate on the deficit](lean/ranktwo/BendUniform.lean) holds already for every weighted instance of price at least $T$. Its uniformity rules out even approaching the integer formula at a fixed noninteger threshold. The [upper estimate](lean/ranktwo/BendWorst.lean) uses a final rectangle with side weights $x,1$ in the limit and [two tangent bounds](lean/ranktwo/BendTangent.lean).

**Why the rectangular example is insufficient.** At $T=3/2$ a six-cycle of weights $1/2$ has the same price. Its probability exceeds that of the two rectangles by $u^4(1-u)^3$ with $u=e^{-t/2}$. [Cloning](lean/ranktwo/PairUniform.lean) transfers this [strict improvement](lean/ranktwo/PairSixLaw.lean) to ordinary sampling for every $t\gt0$.

The exact value at noninteger thresholds remains undetermined here. The constants in the deficit estimate depend on $t$. For real $T,t\to\infty$, the [logarithmic correction per unit price](lean/ranktwo/DyadLimits.lean) tends to $\ln 2$.

**Large time at a fixed price.** For every nonnegative integer $m$ and $0\le s\le4/9$, the limit of $e^{t(m+s)}A_2(m+s,t)$ is $2^m$ by the [uniform interval theorem](lean/confidence/SplitFour.lean). For $0\le T\le20/3$ the leading coefficient is $2^{\lfloor T\rfloor}$ by [Theorem T](../manuscripts/probability/confidence.pdf#page=143) and [Theorem U](../manuscripts/probability/confidence.pdf#page=172). The [Lean proof](lean/confidence/SixtyFiveSpectrum.lean) uses the [sharp lower bound of six](lean/confidence/SixSharp.lean) on the residual weight of thirty-three optima and a strict lower bound of $20/3$ for sixty-five. Thus $e^{tT}A_2(T,t)$ tends to two at $T=3/2$. At integer price $m$, attaining the full count of $2^m$ in one weighted graph is [equivalent to equality at any fixed positive time](lean/confidence/SplitEquality.lean). For every $T\ge137$ the [leading coefficient doubles](lean/confidence/SplitCapDouble.lean) on increasing $T$ by one. The [finite table formula](confidence.md) applies at every real threshold. These asymptotics leave the finite-time value between integers open.

**Counting optimal covers at noninteger prices.** At every real minimum test price $T$, [Theorem J](../manuscripts/probability/confidence.pdf#page=80) bounds the number of vertex covers attaining $T$ by $2^{\lfloor T\rfloor}$ on bipartite graphs, 2-degenerate graphs and graphs satisfying a [local degree condition](lean/confidence/OmitSpectrum.lean). This includes graphs of maximum weighted degree two. [Theorem L](../manuscripts/probability/confidence.pdf#page=91) covers graphs with no induced five-vertex path and gives a [joint counting argument](confidence.md#summing-the-trace-classes) for optimal covers. [Theorem M](../manuscripts/probability/confidence.pdf#page=106) covers claw-free graphs and graphs admitting a vertex cover of size at most seven. [Theorem N](../manuscripts/probability/confidence.pdf#page=109) gives the bound if each varying vertex is omitted by at most five optimal covers. The [general counting question](confidence.md#mixed-tests-and-optimal-vertex-covers) remains open.

## Sharp avoidance multiplier

In the [fixed-rank formulation](avoidance.md#from-probabilities-to-local-covers) of [Campos and Cheng, Conjecture 1.3](https://arxiv.org/pdf/2612.07914v1#page=3), let $\kappa$ be the entire multiplier in $p\ge\kappa q$. For rank at most two the estimate holds **if and only if** $\kappa\ge\kappa_2$, where

$$
0.33105960\lt\kappa_2\lt0.33105961,\qquad 4g(\kappa_2)=\kappa_2.
$$

The [criterion](lean/ranktwo/EdgeWindow.lean) follows from Theorem A and one unit edge by [equivalence with the unrestricted price inequality](lean/intervals/WindowEquivalent.lean). Even restricting to the boundary and arbitrarily small prices gives the same threshold. The [unique positive root](lean/ranktwo/EdgeCutoff.lean) and [numeric enclosure](lean/ranktwo/EdgeCritical.lean) are checked in Lean. This corollary concerns the avoidance multiplier. The best fingerprint constant and the dependence on unbounded rank are separate questions.

## How the proof works

1. Condition on a legal sample $X$. A site is blocked if adding it would create an edge. The [derivative](lean/ranktwo/DyadExpect.lean) of $-\ln Z_H$ is the expected blocked weight. At a hypothetical failure of the bound, induction on the ground set controls the [probability of missing any set](lean/ranktwo/DyadExpose.lean).
2. For any downset of legal samples, let $u$ count the weight of available sites inside a fixed set $S$, including those already present. [Varying the odds](lean/ranktwo/EdgeOccupied.lean) on $S$ bounds the expected $u$ on samples missing $S$ by the expected $u/(e^{tu}-1)$ on samples meeting $S$. Both expectations include the indicators. Use this on each neighbourhood.
3. Buy the blocked sites and all remaining pairs. [Release some purchases independently](lean/ranktwo/EdgeRemove.lean) with probabilities depending on the sample. A [single mixing coefficient](lean/ranktwo/EdgeScalar.lean) combines the two estimates, retaining a positive surplus for blocked sites of nonunit degree and adjacent blocked pairs.
4. For the noninteger deficit, [local events](lean/ranktwo/BendAverage.lean) convert that surplus into bounds on the weighted degree deviations, triangles and three-step walks with nonadjacent endpoints. [Spectral rounding](lean/ranktwo/BendInteger.lean) controls the distance of the price to an integer. This pays for a [periodic correction](lean/ranktwo/BendExposure.lean) in the induction.

## A refinement for bipartite graphs

On parts of weights $a_i,b_j$ take a flow with row capacities $a_i$, column capacities $b_j$ and edge capacities $a_i b_j$. Its maximum total mass is the [integral price](lean/ranktwo/PairPacking.lean). For column loads $s_j$ and $F(u,v)=-\ln(1-(1-e^{-u})(1-e^{-v}))$ the [product estimate](lean/ranktwo/PairProduct.lean) gives

$$
-\ln Z_H(t)\ge\sum_j b_j F(ts_j/b_j,t)\ge g(t)\sum_j s_j.
$$

The proof uses a [row inequality](lean/ranktwo/PairRow.lean) and [induction over the rows](lean/ranktwo/PairAverage.lean). [Zhao's swapping argument](https://arxiv.org/abs/0909.3354) yields a [packing bound](lean/ranktwo/PairFractional.lean) for simple graphs. The [independent checks](finite/README.md) include flow comparisons, graph equality cases and arbitrary four-site downsets.
