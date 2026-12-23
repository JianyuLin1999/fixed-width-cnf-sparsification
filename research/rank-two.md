# The price correction in rank two

[Extremal problem](confidence.md) · [Proof index](index.md) · [Independent calculations](finite/dyad.py) · [PDF](../manuscripts/probability/rank-two.pdf) · [TeX](../manuscripts/probability/rank-two/main.tex)

For general graphs the correction in the exponent tends to a sharp constant at large times. For bipartite graphs the [exact finite-time bound](#the-exact-bipartite-coefficient) holds for all positive vertex weights. The choice of sampling law matters for the matching examples.

## An upper bound for all prices

A vertex $v$ has weight $w_v\gt 0$. Edges have one or two vertices. The [cost of a test](lean/confidence/ConfidenceBudget.lean) is the product of its vertex weights. Thus one can buy vertices and then pay individually for uncovered pairs. Write $\tau_w$ for the least total cost, with no cap. For a finite system $H$, let $Z_H(t)$ be the probability of avoiding all edges at independent inclusion probabilities $1-e^{-t w_v}$.

For $0\lt z\le 1/16$, $t\ge (10^4/z^2)^4$ and $0\le T\le\tau_w$,

$$
Z_H(t)\le\exp\left(-(t-\ln 2-4z)T\right).
$$

The theorem is [`large_time`](lean/ranktwo/DyadSampling.lean). The error beyond $\ln 2$ in the exponent per unit price is $O(t^{-1/8})$, with no dependence on the number of vertices, the weights or the price. The numerical threshold in the estimate is very large.

For a single edge with both weights equal to one, the price is one and the probability is $e^{-t}(2-e^{-t})$. Disjoint copies give the same correction per unit at every positive integer price.

## The ordinary sampling problem

Use weight $q$ on all sites, include each site with probability $p$ and write $t=p/q$. Since $1-e^{-p}\le p$, the upper bound [transfers to this model](lean/ranktwo/DyadSampling.lean). Let $A_2(T,t)$ be the [supremum](lean/confidence/PeakSupremum.lean) over all finite rank-at-most-two instances at that ratio with $\tau_q\ge T$. The conclusions also hold if one requires $\tau_q\gt T$.

For $T=m+x$, where $m$ is a nonnegative integer and $0\le x\lt 1$, at the parameters above,

$$
(2-e^{-t})^m\le e^{tT}A_2(T,t)\le e^{(\ln 2+4z)T}.
$$

Take $q=1/n$, $p=t/n$, $m$ disjoint copies of the complete bipartite graph with $n$ points on each side, and $\lfloor nx\rfloor+1$ singleton edges on new points. Their combined price is strictly above $T$. On a uniformly random edge of a bipartite component the probability of containing a given test is at most the price of the test. This gives the lower bound of one on its price, attained by a whole side. Letting $n$ grow gives the [lower construction](lean/ranktwo/DyadBoxes.lean) and [the two bounds](lean/ranktwo/DyadBracket.lean).

| Threshold as $t\to\infty$ | Limit and Lean statement |
| --- | --- |
| Fixed positive integer $m$ | $e^{tm}A_2(m,t)\to 2^m$ · [`fixed_integer`](lean/ranktwo/DyadLimits.lean) |
| Positive integer $m=m(t)$ | $t+\ln A_2(m,t)/m\to\ln 2$ · [`integer_law`](lean/ranktwo/DyadLimits.lean) |
| Real $T=T(t)\to\infty$ | $t+\ln A_2(T,t)/T\to\ln 2$ · [`growing_law`](lean/ranktwo/DyadLimits.lean) |

The second row controls a logarithm. It does not give a uniform multiplicative error tending to one in the first row for unrestricted $m$. For fixed noninteger $T\gt 1$ the gap between $2^{\lfloor T\rfloor}$ and $2^T$ remains.

## The exact bipartite coefficient

Suppose the pairs remaining after removing all vertices forbidden by singleton edges form a bipartite graph. Put $g(t)=-\ln(2e^{-t}-e^{-2t})$. For all weights and all $t\ge0$,

$$
Z_H(t)\le e^{-g(t)\tau_w}.
$$

This is [Theorem C](../manuscripts/probability/rank-two.pdf#page=8), formalized as [`Pair.weighted`](lean/ranktwo/PairWeighted.lean). Disjoint pairs of unit weights give equality at every nonnegative integer price.

**Ordinary sampling.** Write $A_{\rm bip}(T,t)$ for the supremum over finite bipartite graphs with pair edges only, allowing $q$ to vary with $p=tq\le1$. Use either price condition $\tau_q\ge T$ or $\tau_q\gt T$. For every nonnegative integer $m$ and every $t\gt0$,

$$
A_{\rm bip}(m,t)=(2e^{-t}-e^{-2t})^m.
$$

The lower examples for the [exact value](lean/ranktwo/PairExact.lean) are complete bipartite components on $n+n$ vertices with $q=1/n$ and $p=t/n$. One can add a star on fresh vertices to exceed the threshold strictly. The displayed value is a supremum over graphs and prices. It need not be attained with fixed $q$.

**A noninteger test.** For $T=m+x$ with $0\le x\lt1$, define $F(a,b)=-\ln(1-(1-e^{-a})(1-e^{-b}))$. The [rectangular examples](lean/ranktwo/PairBoxes.lean) give

$$
e^{-mg(t)-F(tx,t)}\le A_{\rm bip}(m+x,t)\le e^{-(m+x)g(t)}.
$$

At $T=3/2$ a six-cycle with all weights $1/2$ has price $3/2$. Its avoidance probability exceeds the left side by exactly $u^4(1-u)^3$, with $u=e^{-t/2}$. [Cloning](lean/ranktwo/PairUniform.lean) transfers this example to ordinary sampling even for the strict price condition. The [strict improvement](lean/ranktwo/PairSixLaw.lean) holds for every $t\gt0$. The optimum at this threshold remains undetermined here.

## Flow and product estimate

Let the two parts have weights $a_i$ and $b_j$. Assign nonnegative flow $f_{ij}$ along the edges, with row capacities $a_i$, column capacities $b_j$ and edge capacities $a_i b_j$. A [minimum cut](lean/ranktwo/CapacityCut.lean) pays for selected vertices and all remaining edges. This identifies the maximum flow with the [integral price](lean/ranktwo/PairPacking.lean). For column sums $s_j=\sum_i f_{ij}$ the product estimate gives

$$
-\ln Z_H(t)\ge\sum_j b_j F(ts_j/b_j,t)\ge g(t)\sum_j s_j .
$$

The proof integrates one row at a time. The [one-row inequality](lean/ranktwo/PairRow.lean) allows unequal column costs. The [induction](lean/ranktwo/PairAverage.lean) and [flow substitution](lean/ranktwo/PairProduct.lean) give the first bound, then concavity gives the second. A second argument on [page 13](../manuscripts/probability/rank-two.pdf#page=13) uses [Finner's inequality](https://doi.org/10.1214/aop/1176989534). The direct argument is the one verified in Lean.

For any simple graph, give edges nonnegative weights $f_e\le w_iw_j$ with $\sum_{e\ni i}f_e\le w_i$. [Zhao's swapping argument](https://arxiv.org/abs/0909.3354) transfers the product estimate to a [bound in terms of the packing](lean/ranktwo/PairFractional.lean). The exponent is $g(t)\sum_e f_e$. When each weighted degree is at most one, taking the product price on every edge [saturates the integral price](lean/ranktwo/PairSaturation.lean) and gives the [same bound](lean/ranktwo/PairSparse.lean) as for bipartite graphs.

## Proof of the large-time upper estimate

1. Let $D(u)=-\ln Z_H(u)$. For a legal sample $X$ at time $u$ let $C$ consist of vertices whose insertion creates an edge. Buy $C$ and all remaining pairs. Write $W$ for the conditional mean weight of $C$ and $A$ for the conditional mean price of this cover. By [switching](lean/ranktwo/DyadExpect.lean), $D'(u)=W\ge(1-1/u)A$ and $A\ge T$.
2. Set $t=M^4$ and compare $D(u)$ on $[t/2,t]$ with $(u-b(u))T$, where $b(u)=\ln 2+4z+(t-u)/M^2$. The [initial bound](lean/ranktwo/DyadFee.lean) holds by integration. A failure gives a [point below the line with smaller derivative](lean/ranktwo/DyadLast.lean). At that point $G=A-T\le4W/M^2$. By [induction on the ground set](lean/ranktwo/DyadExpose.lean), the conditional probability of missing any $S$ is at most $e^{-b(u)w(S)}$, where $w(S)$ is the sum of its weights.
3. Write $a_v$ for the conditional probability of being outside $C$. Applying this comparison first at a point and then to its neighbourhood gives $b(u)/u\le a_v\le e^{-b(u)d_v}$, where $d_v$ is the sum of the neighbour weights. In particular there are [no singleton edges](lean/ranktwo/DyadFloor.lean) at this step and $d_v\le10M$. For $d_v\ge1-z$ the [exponential secant bound](lean/ranktwo/DyadSecant.lean) gives $(1+z)d_va_v\le1-a_v$.
4. Replace some of the singleton tests in the sample cover by all newly uncovered pairs. [Remove all selected points](lean/ranktwo/DyadSwap.lean) whose weighted degree is below $1-z$. Their expected total weight is at most $G/z$. Hence $P=\sum_v w_vd_va_v\le(1-z/2)W+2G/z$. [Removing each selected point independently](lean/ranktwo/DyadExpect.lean) with probability $\lambda=z/(100M)$ gives $\lambda W\le G+\lambda P+10M\lambda^2 W$. Pairs with both endpoints removed are charged with probability $\lambda^2$.
5. Together these imply $Mz^2\le2000$, [contradicting](lean/ranktwo/DyadObstruction.lean) the choice $Mz^2\ge10^4$. The [induction](lean/ranktwo/DyadUniform.lean) gives the claimed bound at the right endpoint.

## Context and open questions

The independent-set polynomial bounds of [Sah, Sawhney, Stoner and Zhao](https://arxiv.org/pdf/1805.04021) involve the degrees at the ends of each edge. On a triangle of unit weights the regular-graph bound has exponential rate $3/2$, while the integral cover price is $2$. This comparison explains why the price requires further work.

The [small calculations](finite/expected/dyad.txt) also test $Z_H(t)\le(2e^{-t}-e^{-2t})^{\tau_w}$ at specific times. The [flow calculation](finite/transport_pairs.py) checks the two bounds on 51,200 systems and the exact six-cycle polynomial. The finite-time inequality with integral price on arbitrary graphs remains open here. Neither the rank-two result nor those calculations settle [the logarithmic multipliers in general rank](avoidance.md#open-range).
