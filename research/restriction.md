# Integral covers after a random restriction

[Paper](../manuscripts/containers/restriction.pdf) · [Proofs](lean/methods) · [Finite examples](finite/expected/centers.txt) · [Other results](README.md)

How high must the price per point rise after half the points are deleted, if the cheapest cover is allowed to change? A single edge gives the right leading price in several ranges. Near the first empty row it can underestimate the price by a factor of order $\ln m$ for $m$ clones per row.

## The two prices

Let $H$ be a finite hypergraph of rank at most $r$ with no empty edge. A cover is a family of nonempty sets, called tests, such that each edge contains a test. At point prices $w_i$, a test $F$ costs $\prod_{i\in F}w_i$. Write $\tau_w(H)$ for the least total cost, with no cap at one. A scalar subscript denotes a common price.

Replace each point by a row of $m$ clones and each edge by all ways to pick one clone from each of its rows. Keep each clone independently with probability $1/2$. If $B_i$ clones survive in row $i$, the [exact cost](lean/methods/HalfCompression.lean) on the induced family at price $y$ per clone is $\tau_{yB}(H)$, even when the tests can distinguish clones in the same row.

Start at $q/m$ per clone, so the initial cost is $\tau_q(H)$. Charge $q/x$ per survivor. Larger $x$ means a lower price. Call $x\gt0$ feasible if

$$
\mathbb E\tau_{(q/x)B}(H)\ge\tau_q(H).
$$

- $A_\ast(m,r)$ is the [supremum](lean/methods/WalkUniform.lean) of the $x$ feasible for **every** such family and every $q\ge1$. There is no size or degree bound. It suffices to test $q=1$ by scaling.
- $A(m,r)$ uses only **one edge** of size $r$ at $q=1$. Thus $A_\ast\le A$.

## Where one edge fails

Let $m,r\to\infty$. Write $g=m\ln 2-\ln r$ and $\lambda=r/2^m$. On a single edge $\lambda$ is the expected number of empty rows.

| Regime | All families | One edge |
| --- | --- | --- |
| $g/\ln m\to\gamma$, $j\lt\gamma\lt j+1$, integer $j\ge0$ | $A_\ast\to\gamma$ [Proof](lean/methods/WalkTransition.lean) | $A\to j+1$ [Proof](lean/methods/WalkStairs.lean) |
| $\lambda\to c\in(0,\infty)$ | $A_\ast=\Theta_c(1/\ln m)$ [Proof](lean/methods/WalkBoundary.lean) | $A\to e^{-c}$ [Proof](lean/methods/WalkCritical.lean) |

The uniform limit holds also at every nonnegative integer $\gamma$. For example, when $\gamma=1/2$ the necessary price is asymptotically twice the one-edge price. In the second row write $J(c)=-\ln(1-e^{-c})$. A [second sample](../manuscripts/containers/restriction.pdf#page=14) and a [construction with increasing block sizes](../manuscripts/containers/restriction.pdf#page=7) give

$$
J(c)\le\liminf A_\ast\ln m\le\limsup A_\ast\ln m\le J(c)+1.
$$

The exact coefficient remains open. For example, for $c=\ln 2$ the interval is from $\ln 2$ to $1+\ln 2$. The one-edge reciprocal price tends to $1/2$.

**How a cover saves several points at once.** Take $n$ centers. Give each center $i$ private blocks $D_{i,u}$ of $un$ new points for $1\le u\le k\lt n$. An edge consists of all centers outside a set $S$, together with the block $D_{i,f(i)}$ for each $i\in S$. Allow any choice of labels with $\sum_{i\in S}f(i)\le k$. This keeps the rank at most $(k+1)n$. At unit price the [cost](lean/methods/WalkOne.lean) is exactly $k+1$. After sampling, if center $i$ has at most $j$ survivors and each of its blocks has an empty row, buying its survivors suffices. Any edge missing this center has disappeared. The [bound](lean/methods/WalkBound.lean) uses the ratio $j/(k+1)$. Varying both integers removes the rounding effect on a single edge. Increasing the block sizes supplies a [factorial gain](lean/methods/WalkFactor.lean) in the probability that all the required blocks lose a row.

**A finite example.** At $m=20$, $r=524288$, $q=1$ and $x=3/5$, the one-edge mean exceeds one. For $n=2^{18}$ and $k=1$, the center family has mean below two. The [calculation](finite/centers.py) uses integer arithmetic with outward rounding. See [page 10](../manuscripts/containers/restriction.pdf#page=10) for the distribution.

## A bound before choosing the cover

For deterministic $u_i\ge1$, nonnegative random $w_i$ with a finite law and $a\gt0$, set $z_i=\exp(a(u_i-w_i))$. Suppose $\beta\ge0$, $r\beta(1+\beta)^r\le1$ and $\mathbb E\prod_{i\in S}z_i\le\beta^{\lvert S\rvert}$ for every set $S$. Then the [moment bound](lean/methods/WalkMoment.lean) is

$$
\mathbb E\exp\left(a(\tau_u(H)-\tau_w(H))\right)\le1.
$$

The coordinates may be dependent. The [proof](../manuscripts/containers/restriction.pdf#page=4) raises low prices on one edge and branches on a point of the test chosen there. If a price enters twice, the two changes cancel. This explains why joint moments with each index used at most once suffice. For independent binomial rows, a [sufficient condition](lean/methods/WalkScale.lean) for $x\gt0$ is $sx+me^{-s}+\ln 2\le g$ for some $s\gt0$.

## Where the leading estimates agree

Let $R$ denote either threshold, still with $m,r\to\infty$.

| Regime | Conclusion |
| --- | --- |
| $\ln r=o(m)$ | [Premium over doubling](lean/methods/WalkLimits.lean) $m/(2R)-1\sim\sqrt{2\ln r/m}$ |
| $(\ln r)/m\to t\tanh t-\ln\cosh t$ for fixed $t\gt0$ | [Linear scale](lean/methods/WalkPhase.lean) $R/m\to(1-\tanh t)/2$ |
| $g/\ln m\to\infty$ and $g=o(m)$ | [Intermediate scale](lean/methods/WalkBridge.lean) $R\sim g/\ln(m/g)$ |
| $\lambda\to\infty$ and $\ln\ln m=o(\lambda)$ | [Logarithmic estimate](lean/methods/WalkLarge.lean) $-\ln R\sim\lambda$ |

For all families, the intermediate formula [extends](lean/methods/WalkUnified.lean) to every sequence with $g\to\infty$ and $g=o(m)$. Thus $A_\ast\sim g/\ln(m/g)$ even when $g$ grows more slowly than $\ln m$.

## The small-price question

The moment proof uses $u_i\ge1$. At lower prices it can be cheaper to buy a test containing several points than any of its singletons. The [hypothesis on page 18](../manuscripts/containers/restriction.pdf#page=18) asks for an estimate covering that range. The [implication for avoidance](lean/methods/HalfTransfer.lean) assumes this hypothesis. See the [logarithmic avoidance theorem](erasure.md) for a proof independent of that hypothesis.
