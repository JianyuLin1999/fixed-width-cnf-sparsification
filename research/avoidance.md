# Integral covers, avoidance and containers

[Research guide](README.md) · [Application to universality](universality.md) · [High-confidence spectrum](confidence.md) · [Bounds](../manuscripts/containers/bounds.pdf) · [Supplements](../manuscripts/README.md#integral-covers-and-containers)

Let $H$ be a hypergraph on $W$, with $N=|W|$, no empty edge, and edges of size at most $r$. A test is a nonempty set of vertices. A cover is a family of tests such that every edge contains at least one test. For $q\gt 0$ let

$$
\tau_q(H)=\min_{G\text{ covers }H}\ \sum_{F\in G} q^{|F|}.
$$

This is an integral cost, with no truncation at one. Tests contained in no edge can be discarded. [`Covers`](lean/containers/FragmentCover.lean) makes that convention explicit. Write $W_p$ for independent sampling at probability $p$, and $Z_H(p)$ for the probability that $W_p$ contains no edge.

## Local traces

Keep only the inclusion-minimal edges $H_0$. The traces on $C$ are the distinct sets $C\cap F$ for $F\in H_0$. For every $C$ contained in one edge, count how many **different pairs** occur as traces of size exactly two. Call this number $m_2(C)$. For instance, in the complete graph the global count is quadratic, but on an edge there is only one pair.

[Theorem 1](../manuscripts/containers/crossings.pdf) gives two choices of a multiplier $B$.

| Hypothesis on $H_0$ | $B$ | Lean |
| --- | ---: | --- |
| $m_2(C)\le d\lvert C\rvert$ whenever $C$ is contained in an edge, for an integer $d\ge1$ | $288d$ | [Two-point traces](lean/structure/ShallowBounds.lean) |
| On each edge the traces are laminar, meaning any two are nested or disjoint | $4$ | [Laminar traces](lean/structure/ShallowLaminarPrice.lean) |

For $Bq\le p\le1$ and any total cost,

$$
Z_H(p)\le\exp\left(-\frac{p}{4q}\tau_q(H)\right).
$$

For $0\lt\delta\lt4$ a single pair of maps takes every independent input $I$ to a fingerprint $S\subseteq I$ and decodes a container $C\supseteq I$ from $S$. They satisfy

$$
|S|\le4BqN/\delta,\qquad \tau_q(H[C])\le\delta q |C|.
$$

When $Bq\le1$ the [local form](../manuscripts/containers/crossings.pdf#page=10) gives exact cells and covers on every subset of the container. The hypotheses allow unbounded degrees and edge sizes. They give the conjectured order when $d=O(\ln r)$.

**How the cost enters.** Given an independent set $X$, consider a minimal difference $F$ among the sets $E\setminus X$. For each such $F$, buy an optimal cover of **all** edges containing $F$. In the [weighted counting identity](lean/structure/ShallowLocal.lean) this cost can be bounded using only traces on one edge. The [count of larger traces](lean/structure/ShallowExpansion.lean) uses the argument of [Ackerman, Keszegh and Pálvölgyi](https://doi.org/10.1016/j.ejc.2023.103837), Lemmas 22–23. In particular the [coefficient](lean/structure/ShallowExplicit.lean) can approach one as $dq/p$ tends to zero. The logarithmic correction in that estimate is [necessary for the pointwise test](lean/structure/ShallowObstruction.lean). Its necessity for the probability itself is open.

**What laminarity adds.** There are [uniform examples](lean/structure/ShallowGap.lean) with laminar traces and $\tau_q(H)\ge qN/(2s)$, for any fixed even $s\ge2$. At rank $sk$, keeping just a subfamily whose crossing graphs are $(s-2)$-degenerate retains at most $2b^s/k$ of this cost, even if the price parameter is increased from $q$ to $bq$ for any fixed $b\ge1$. See [Theorem 2 and its proof](../manuscripts/containers/crossings.pdf#page=3).

## Pair codegrees

A bound on the number of edges through **each fixed pair** allows many distinct pairs as traces. For example, start with one edge on $u\ge9$ points. For every pair in it add an edge consisting of that pair and seven private points. Every pair lies in at most two edges, yet all $\binom u2$ pairs occur as traces on the first edge.

Choose an integer $m\ge1$. Suppose each pair lies in at most $m^{2m}$ minimal edges of size greater than $4m$. [Theorem 11](../manuscripts/containers/bounds.pdf#page=36) gives both estimates without any bound on the rank or on the number of edges through a single point.

$$
256m q\le p\le1\quad\Longrightarrow\quad
Z_H(p)\le\exp\left(-\frac{p}{4q}\tau_q(H)\right),
\qquad |S|\le\frac{1024m qN}{\delta}.
$$

The [fingerprint bound](lean/degree/SoftResults.lean) holds for all $q\gt0$ and $0\lt\delta\lt4$ with covers on every restriction. Polynomial pair codegree in rank $r$ allows $m=O(\ln r/\ln\ln r)$. For [avoidance alone](lean/degree/SoftWeighted.lean), it suffices that for each pair $P$,

$$
\sum_{E\in H_0,\ P\subseteq E,\ |E|\gt 4m}m^{-(|E|-1)/2}\le1.
$$

**How the estimate works.** Give a sample a positive weight that decreases with every completed long edge. Buy vertices where one insertion raises the penalty by at least $\ln 3$. For remaining edges missing at least two points, [select a shortest edge](lean/degree/SoftServe.lean) whose missing part has size at least two and lies in the target edge. Pair incidence limits the total price [assigned to each witness](lean/degree/SoftGroup.lean). The [change of measure](lean/degree/SoftQuoteMean.lean) pays this price by completing the witness.

## Cost of the pointwise trace method

With pair codegree at most two, the multipliers above are $512$ and $2048$. How far can one get by splitting into parts and applying the trace test to each?

Allow arbitrary overlapping subfamilies $A_i$, each passing the [pointwise inequality (52)](../manuscripts/containers/bounds.pdf#page=41) at its own price $x_i\in[q,1]$, intensity $a_i\in(0,1]$ and rate $c_i\gt0$. A weight $\alpha_i\ge0$ costs $\alpha_i/c_i$ and counts toward each edge of $A_i$. Require total weight at least one on every edge. Let $\mathsf C_q(r)$ be the [infimum of universal budgets](lean/degree/SoftBudget.lean) for rank at most $r$ and pair codegree at most two.

Set $T(0)=1$, $T(j+1)=2^{T(j)}$ and $h(v)=\min\lbrace j:T(j)\ge v\rbrace$. Write $k=h(r)$ and $d=h(\lceil 1/q\rceil)$. For $0\lt q\le1/96$, [Theorem 12](../manuscripts/containers/bounds.pdf#page=42) gives the [two-sided bound](lean/degree/SoftOrder.lean)

$$
k-h(k)-d-12\le\mathsf C_q(r)\le k-h(k)+39.
$$

The upper bound uses a single [partition](lean/degree/SoftColors.lean) at price $q$ throughout $96q\le a\le1$. In the [lower construction](lean/degree/SoftSeparation.lean) of rank at most $T(n+h(n)+d+9)$, total cost below $n-2$ leaves edges of integral price at least $qN/2$ with insufficient weight. The divergence for fixed $q$ is extremely slow. It applies only to this method of combining pointwise tests. The same examples satisfy the constant bounds on avoidance and fingerprints. See the [finite checks](finite/codegrees.py).

## Degree and total number of edges

Keep only the inclusion-minimal edges $H_0$. Choose any integer $m\ge1$, let $\Delta$ be their maximum vertex degree, and let $L$ consist of the edges of $H_0$ larger than $m$. Write $M=|L|$. [Theorems 7–9](../manuscripts/containers/bounds.pdf#page=26) give two criteria with no bound on component sizes. The probability estimates use $4m q\le p\le1$.

**Maximum degree.** If $\Delta\le m^m$, the [untruncated bound](lean/degree/DegreeTail.lean) is

$$
Z_H(p)\le\exp\left(-\frac{p}{4q}\tau_q(H)\right).
$$

The factor $1/4$ can be [replaced](lean/degree/DegreeAccuracy.lean) by $1/(1+2x+2x^2)$ when $0\lt x\le1$ and $4m q\le p x^2$. The proof combines a [switching estimate](lean/degree/DegreeJoin.lean) on short edges with a [fractional matching estimate](lean/degree/DegreePacking.lean) on long ones. The latter is a consequence of [Finner's inequality](https://doi.org/10.1214/aop/1176989534).

**Total number of long edges.** If $M\le (4m)^{m-1}N$, the [density conclusion](lean/degree/DegreeDensity.lean) holds under

$$
q\le\delta,\qquad \tau_q(H)\ge4\delta qN
\quad\Longrightarrow\quad
Z_H(p)\le e^{-\delta pN}.
$$

One cannot simply drop $q\le\delta$. In the [transversal example](../manuscripts/containers/bounds.pdf#page=32) adding isolated vertices gives $M=N$ and $\tau_q=1$, yet the probability of avoidance at $p=4q$ tends to one.

**Fingerprints under either criterion.** For $q\gt0$ and $0\lt\delta\lt4$, a single pair of maps assigns each independent input $I$ a fingerprint $S\subseteq I$ and recovers a container $C\supseteq I$ from $S$. Each cell consists of exactly the independent sets between $S$ and $C$. For every $A\subseteq C$,

$$
|S|\le16m qN/\delta,\qquad \tau_q(H[A])\le\delta q |A\setminus S|.
$$

The [degree proof](lean/degree/DegreeSections.lean) uses the fact that the maximum degree of the minimal edges is preserved as an upper bound after forcing points. The [count proof](lean/degree/DegreeAllowance.lean) has to accommodate restrictions with many edges on few points. For $0\lt q\le1$ it gives a [length estimate valid for every hypergraph](lean/degree/DegreeTotal.lean), even without either size hypothesis.

$$
|S|\le\frac{12m q}{\delta}(N-|C|)+\frac{4q^m}{\delta}(M-|L[C]|).
$$

When a dense restriction must be queried in full, every original edge in it disappears from the container. This pays for the accepted points. In [simultaneous constraints](lean/degree/DegreeRoute.lean) a shared edge is charged once at its largest required weight. See the [integer checks](finite/degree.py).

If $\Delta$ or $|H_0|/N$ grows at most polynomially in $r$, both conclusions of Campos and Cheng follow with multipliers $O(\ln r/\ln\ln r)$ as $r$ grows. Even $\exp(O(\ln r\ln\ln r))$ permits $m=O(\ln r)$.

## Why a density condition matters

A bound on the total number of edges does not by itself give the maximum-degree estimate above. For any $0\lt\gamma\lt1$, $c\gt0$ and integer $d\ge1$, there are [connected uniform examples](lean/degree/DegreeFanSharp.lean) of arbitrarily large rank $r$ with $(r-1)|H|\le(1+1/d)N$, $q=1/(r-1)$ and $\tau_q(H)=1$ for which some $p\ge\gamma q\ln r$ satisfies

$$
Z_H(p)\gt\exp\left(-c(p/q)\tau_q(H)\right).
$$

Every point lies in an edge. The [construction](../manuscripts/containers/bounds.pdf#page=33) augments a complete transversal family by edges through one common point. Here $4q^2N\gt1$, so the density hypothesis above fails at $\delta\ge q$.

**An equivalence at fixed parameters.** Fix $r\ge2$, $q\gt0$, intensity $a\ge0$, $c\ge0$ and any integer $d\ge1$. Write $D_H(a)=-\ln Z_H(1-e^{-a})$. The estimate

$$
c\tau_q(H)\le D_H(a)
$$

holds for all families of rank at most $r$ [if and only if](lean/degree/HubEquivalent.lean) it holds on the following class.

- All edges have size $r$ and $(r-1)|H|\le(1+1/d)(N-1)$.
- A vertex $z$ shares exactly one edge with each other vertex.

The [proof](../manuscripts/containers/bounds.pdf#page=34) first extends short edges to size $r$ in disjoint groups of new points. It adds a central vertex, then removes the additive cost by applying the bound to arbitrarily many disjoint copies. This transformation can increase the number of vertices by an arbitrarily large factor. It does not preserve the density premise of the preceding section.

The [small-price criterion](lean/degree/HubCriterion.lean) lets one test $a=\kappa q$, $c=\kappa/4$ on this class for all sufficiently small $q$. One may prescribe $d$ separately at each price. This test is equivalent to the probability assertion below on arbitrary inputs.

## General estimates

For integers $h\ge1$, $\ell\ge0$ with $r\le 2^h$, define

$$
C_{\ell,h}=\sum_{i=0}^{h-1}\min\lbrace 2^i,\max(1,\ell-i)\rbrace.
$$

The summand and the sum are [`due`](lean/methods/BarrierBlockCost.lean) and [`stageCost`](lean/methods/BarrierPotential.lean).

**Avoidance.** If $4096 C_{\ell,h}q\le p\le1$, then

$$
Z_H(p)\le\exp\left(-\frac{p}{3q}\min\lbrace \tau_q(H),2^\ell/3\rbrace\right).
$$

See [`Barrier.clipped` and `density`](lean/methods/BarrierTail.lean). In particular $\tau_q(H)\ge3\delta qN$ and $9\delta qN\le 2^\ell$ give the desired exponent $\delta pN$. A threshold above one gives no allowed $p$.

**Containers.** For $0\lt \delta\le1$ and $\delta qN\le2^\ell$ there are two maps $f,g$ working simultaneously for all independent sets $I$. For $S=f(I)$ and $A=g(S)$ they give

$$
S\subseteq I\subseteq A,\qquad
|S|\le 2048 C_{\ell,h}(q/\delta)(N-|A|),\qquad
\tau_q(H[A])\le\delta q|A|.
$$

Read the stronger [`route`](lean/methods/BarrierMaps.lean) statement for the charge against removed vertices. The [`maps`](lean/methods/BarrierMaps.lean) corollary uses $N$ in the fingerprint bound. The terminal cost is measured on the actual container.

**A simpler version for applications.** For integers $j,h\ge1$ with $N\le2^j$ and $r\le2^h$, the sufficient condition $4096 jh q\le p\le1$ yields $Z_H(p)\le\exp[-p\tau_q(H)/(3q)]$. [`RatioBound.logarithms`](lean/avoidance/RatioScale.lean) is the version used in the [random graph application](universality.md).

For rank at most two and $t=p/q\gt0$, the [sharp inequality for all graphs](rank-two.md) gives $Z_H(p)\le (2e^{-t}-e^{-2t})^{\tau_q(H)}$. The [integer threshold formula](lean/ranktwo/EdgeExact.lean) holds for the supremum over all finite graphs and common prices at that ratio. In the fixed-rank formulation below the [best avoidance multiplier](rank-two.md#sharp-avoidance-multiplier) at rank two lies strictly between $0.33105960$ and $0.33105961$.

## From probabilities to local covers

For an intensity $a\gt 0$, let $D_H(a)=-\ln Z_H(1-e^{-a})$. Keep the rank bound $r$ and multiplier $\kappa\gt 0$ fixed. The [three equivalent estimates](lean/intervals/WindowEquivalent.lean) hold or fail together across all finite inputs.

1. If $0\lt q\lt\delta\lt1/2$, $\kappa q\le p\le1$ and $\tau_q(H)\ge4\delta qN$, then $Z_H(p)\le e^{-\delta pN}$.
2. The same implication holds at $p=\kappa q$ for each $0\lt\delta\le1/4$ and all sufficiently small positive $p$. The cutoff can depend on $\delta,r,\kappa$. It must be uniform over the hypergraphs.
3. For every $q\gt0$ the untruncated integral price satisfies

$$
\kappa\tau_q(H)\le4D_H(\kappa q).
$$

To see why small prices suffice, replace every vertex by $m$ copies and every edge by all transversals. The [price](lean/methods/HalfCompression.lean) at $q/m$ and the [loss](lean/containers/CloneLoss.lean) at intensity $a/m$ agree with the original values at $q,a$. The price divided by $q$ is nondecreasing. These facts allow one to take $a\gt\kappa q$, apply the boundary estimate and [pass to equality](lean/intervals/WindowEndpoint.lean).

**Conditional implication.** Suppose these estimates hold. For $q\gt0$ and $0\lt\delta\lt4$, there are [two maps](lean/intervals/WindowFingerprint.lean) with $S=f(I)\subseteq I\subseteq C=g(S)$ for every independent input. They satisfy

$$
|S|\le\frac{(4-\delta)\kappa q}{\delta(1+\kappa q)}(N-|C|),
\qquad
\tau_q(H[A])\le\delta q |A\setminus S|
\quad (A\subseteq C).
$$

Tests for $A$ can be chosen inside $A\setminus S$. The cover may vary with $A$. In particular a uniform multiplier $B\ln r$ in [Conjecture 1.3](https://arxiv.org/pdf/2612.07914v1#page=3) would give $4B\ln r$ in [Conjecture 5.2](https://arxiv.org/pdf/2612.07914v1#page=18).

## One fingerprint for many constraints

The [partition theorem](lean/intervals/DecisionCells.lean) itself has no probability hypothesis. For $a\gt0$, $0\lt\beta\lt1$, write $H_S[B]$ for the edges inside $S\cup B$ with the forced points $S$ removed. The independent inputs with a given fingerprint are exactly the independent sets between $S$ and $C$. At the same time

$$
\begin{aligned}
(\beta a-\ln(1-\beta))|S|+\max_{A\subseteq W}\bigl(D_{H[A]}(a)-\beta a|A|\bigr)
&\le (1-\beta)a(N-|C|),\\
D_{H_S[B]}(a)&\le\beta a |B|
\quad (B\subseteq C\setminus S).
\end{aligned}
$$

The maximum includes the empty set. For a triangle and an isolated point at $a=\ln2$, $\beta=1/4$, the full set has zero excess and the triangle has positive excess. The proof uses the entropy estimate of [Campos and Samotij, Proposition 2.2](https://arxiv.org/pdf/2408.06617v2#page=7). Section 18 of the [paper](../manuscripts/containers/bounds.pdf#page=21) explains the relation to their Theorem E.

**An unconditional application.** Take $a=4096 C_{\ell,h}q$ with $r\le2^h$, $h\ge1$, $0\lt\delta\lt3$ and $3\delta qN\lt 2^\ell$. With $\beta=\delta/3$ we get [local covers](lean/intervals/DecisionBarrier.lean) satisfying

$$
\tau_q(H_S[B])\le\delta q |B|,\qquad
|S|\le K(N-|C|),\qquad
K=\frac{(3-\delta)a}{\delta(1+a)}.
$$

For [a collection of such problems](lean/intervals/DecisionFamilies.lean) on the same ground set, take independent sets common to them all. A single pair of maps works with any common upper bound on their coefficients $K$. Each problem can have its own rank, price and tolerance. The fingerprint recovers all earlier steps because it still lies in each preceding interval. The [composition lemma](lean/intervals/DecisionCompose.lean) requires strict shrinkage and charges each step against a single function of the container. See the [integer examples](finite/intervals.py).

## Open range

[Campos and Cheng, Conjectures 1.3 and 5.2](https://arxiv.org/pdf/2612.07914v1#page=3) seek a multiplier of order $\log r$ for avoidance and [fingerprints](https://arxiv.org/pdf/2612.07914v1#page=18), with $0\lt q\lt \delta\lt 1/2$. Their probability hypothesis is $\tau_q(H)\ge4\delta qN$.

**Scope of the avoidance claim.** [Han and Zhan, Section 6.6](https://arxiv.org/pdf/2612.26620v1#page=33) announce a proof of Conjecture 1.3 and defer the argument to separate work. The announcement concerns the avoidance probability. Conjecture 5.2 asks for two maps that work for every independent set. Neither full statement is established by the proofs in this repository. The gap below refers to these proofs.

[Le, Theorem 1.1](https://hexagonmath.org/pdf/2612.04122v6#page=3) also obtains a density-independent probability estimate. Its multiplier has logarithmic order at bounded degree and, more generally, at polynomial degree if each component contains at most $\exp(O(\ln^2(er)))$ minimal edges. [Proposition 6.1](https://hexagonmath.org/pdf/2612.04122v6#page=25) gives containers with tests outside the fingerprint. Theorem 7 here gives a multiplier depending only on degree with a smaller leading coefficient in the basic bound. Theorem 8 uses the total number of long edges. The [general estimates](#general-estimates) instead use the requested cost scale $\delta qN$. The local formulation also gives exact cells, a bound for each restriction and a single fingerprint for a collection.

- Choose the smallest valid $h,\ell$. Since $C_{\ell,h}\le h+\ell\min(\ell,h)$, both estimates have the requested order for $r\ge2$ if $\ln(2+\delta qN)\le A\sqrt{\ln r}$, with a constant depending on fixed $A$. Density may tend to zero.
- At $\delta qN=r$ with $r$ growing, the general formula still costs order $(\ln r)^2$. This is a gap in the sufficient condition. It supplies no lower bound for the general conjectures.
- The [other Conjecture 5.2](https://arxiv.org/pdf/2612.11595v2#page=33) is a separate avoidance question in the universality paper by Campos, P. Morris, R. Morris and Riordan.

## What the proof changes

The main improvement compares two sampling intensities on the **same** downward-closed continuation family. Maximizing that ratio makes every sufficiently costly one-point extension forbidden throughout an optimizer. The resulting loss controls all these forbidden points at once. See the [local ratio](lean/avoidance/RatioLocal.lean), [cost comparison](lean/avoidance/RatioGate.lean), [inductive bound](lean/avoidance/RatioTail.lean) and [finite checks of the maximizing score](finite/optimal.py). The argument uses the residual-edge method of [Park and Pham](https://arxiv.org/abs/2203.17207) and [Campos and Cheng](https://arxiv.org/pdf/2612.07914v1#page=8).

One remaining expense comes from charging every large minimal residual separately after sampling. [`Barrier.repeated`](lean/methods/BarrierStatement.lean) gives instances where even a global cap on this charge fails to rescue the proposed mean estimate in its stated parameter range. The examples themselves satisfy a strong avoidance bound. A promising test for a new proof is to allow many residual edges to share an integral test, then bound the price of a cover chosen after observing the sample. A fractional relaxation alone cannot give a uniform linear estimate at unbounded cost, even allowing a fixed change of price.

For all $r$-sets on $N$ points, weight $1/r$ on each singleton gives fractional cost $CqN/r$ at price $Cq$. At price $0\lt q\le1$, delete one point per purchased test contained in a random $q$-sample. At most $r-1$ points remain. Thus [every integral cover](lean/rounding/RoundComplete.lean) costs at least $qN-r+1$. For fixed $C$ the gap can grow linearly with rank. At $C=1$ the [general upper bound](rounding.md) is $O(r\ln(2r))$ times the fractional cost. The [comparison of expectation thresholds](https://github.com/openai/math/blob/main/preprints/Integral-and-fractional-expectation-thresholds-are-equivalent-September-23-2026/paper.pdf) fixes the budget.

## An additional route

[Selection of an inner downset](regular.md) controls the mean number of blocked vertices together with all individual insertion probabilities. It reduces both questions to a sufficient condition on the links of minimal forbidden sets. The condition is verified at rank two only. The selection lemma does not change the general bounds above.

**A limit on averaging over subfamilies.** Let $D(H)=-\ln Z_H(p)$ for fixed $0\lt p\lt1$. If a random subfamily $G$ retains each edge with probability at least $\alpha\gt0$, then $\mathbb E D(G)\ge(\alpha/r)D(H)$. The [rank factor is sharp](rounding.md#fractional-comparisons-for-log-avoidance) even as $\alpha$ tends to one from below. A rank reduction based on retaining edges separately would need further information about their simultaneous survival.

## Minimal differences after thinning

Given an independent set $Y$, remove points independently to obtain $X$. Among the inclusion-minimal differences $E\setminus Y$, which ones are still minimal differences at $X$? The [persistence estimate](persistence.md) compares their total weight with the logarithmic derivative of the avoidance probability. Its loss is controlled by exchanges that replace one point by two blocked insertions. To obtain a cover one would also have to pay for the edges whose differences disappear during thinning.

## Structural cases

- **Sparse crossings.** If the marked pairs on every edge form a $d$-degenerate graph, the [crossing argument](lean/structure/CrossMaps.lean) gives $B=16+40d$. This condition implies the [two-point bound](lean/structure/ShallowRelation.lean) with parameter $\max(1,d)$.
- **Repeated variables in a monotone formula.** The [probability bound](lean/structure/ReuseTail.lean) and [maps](lean/structure/ReuseMaps.lean) require simple witnesses and control the number of repetitions.
- **Interchangeable vertices.** Suppose [vertices within each class are interchangeable](lean/weights/QuotaClasses.lean) and each edge meets at most $d$ classes. For $L\ge1$ and $p/q\ge1024dL^3$, the [avoidance exponent](lean/weights/QuotaTheorem.lean) is at least $(1-3/(4L))(p/q)\tau_q(H)$. The [fingerprint multiplier](lean/weights/QuotaMaps.lean) is $4096d$. This is useful when $d$ is small.
- **Half-restriction inequality.** The [conditional transfer](lean/methods/HalfTransfer.lean) takes `Step` as a hypothesis. The [random restriction theorem](restriction.md) gives unconditional estimates on cloned families at base price at least one. The [small-price range](restriction.md#the-small-price-question) required by this transfer remains open.

See the [formal index](index.md#directory-map) for rank reduction, local volume and the two-intensity estimates.
