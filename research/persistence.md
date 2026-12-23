# Persistent remainders and matroid exchange

[Paper](../manuscripts/containers/persistence.pdf) · [Lean](lean/persistence) · [Finite examples](finite/expected/persistence.txt) · [Avoidance](avoidance.md)

Let $H$ be a family of nonempty subsets of a finite set $W$. Call a set legal if it contains no edge. For legal $Y$, write $\mathcal M(Y)$ for the inclusion-minimal sets among $E\setminus Y$, counting each once. A remainder in $\mathcal M(Y)$ completes an edge when added to $Y$.

## The loss starts at order three

Sample each point independently with probability $1-e^{-a}$, where $a\gt0$. Write $e^{-D(a)}$ for the probability of a legal set and $z=e^a-1$ for the odds. Condition the sample $Y$ to be legal. Delete each of its points independently with probability $d$ to get $X$. We ask which minimal remainders at $Y$ are still minimal at $X$.

$$
G(d)=zdD'(a)-\mathbb E\sum_{F\in\mathcal M(Y)\cap\mathcal M(X)} |F|(zd)^{|F|}.
$$

A point is **blocked** at $Y$ if adding it creates an edge. The derivative $D'(a)$ is the expected number of blocked points. Let $N_2(Y)$ count choices of $u\in Y$ and an unordered pair of blocked points that can replace $u$ together, leaving the set legal. Then

$$
G(d)\ge 0,\qquad \lim_{d\downarrow0}\frac{G(d)}{d^3}=z^2\mathbb E N_2(Y).
$$

At any $d\gt0$, equality in the inequality holds exactly when the legal sets form the independent sets of a matroid on $W$. Equivalently, the limit vanishes. [Derivative](lean/persistence/KeepDerivative.lean) · [Equality and limit](lean/persistence/KeepHomogeneous.lean) · [Augmentation](lean/persistence/KeepExchange.lean) · [Mathlib matroid](lean/persistence/KeepMatroid.lean)

On the three-point path, only the singleton consisting of the middle point permits such an exchange. The loss is exactly $z^3d^3/(1+3z+z^2)$. With many leaves on a star the higher powers can dominate.

## Sharp bounds at a fixed total

Put $C_0=z^2\mathbb E N_2(Y)$ and $t=|W|zd$. If edges have size at most $k+1$ for $k\ge1$ and $d\gt0$, then

$$
\left(\frac{1-(1-d)^k}{kd}\right)^2 d^3 C_0
\le G(d)\le
\frac{2(e^t-1-t)}{t^2}d^3 C_0
\qquad (t\gt0).
$$

For prescribed $k,d,t$, the [lower factor](lean/persistence/KeepMinimum.lean) is attained by two edges of size $k+1$ meeting at one point. The [upper factor](lean/persistence/KeepRatios.lean) is approached by [stars with more and more leaves](lean/persistence/KeepStarLimit.lean). Both permit the stated common odds within each example. The same factors work for unequal parameters with $p_v\le d$ and $t=\sum_v z_vp_v$, using the cubic term below.

## Which systems maximize the ratio?

Fix positive odds $z_v$, deletion probabilities $p_v$ and charges $w_v$. Put $x_v=z_vp_v$, $x^F=\prod_{v\in F}x_v$ and $w(F)=\sum_{v\in F}w_v$. Sample $Y$ with probability proportional to $\prod_{v\in Y}z_v$ over legal sets, then delete with the given probabilities. Write $B(Y)$ for the blocked points. Define

$$
G=\mathbb E\left[\sum_{v\in B(Y)} x_v w_v-
\sum_{F\in\mathcal M(Y)\cap\mathcal M(X)} x^F w(F)\right].
$$

For a legal $Y$ and $u\in Y$, let $\mathcal F(Y,u)$ consist of the subsets $R$ of $B(Y)$ with at least two elements for which $(Y\setminus\lbrace u\rbrace)\cup R$ is legal. Scaling every $p_v$ by the same variable, the [cubic coefficient](lean/persistence/KeepLeading.lean) is

$$
C=\mathbb E\sum_{u\in Y}w_up_u\sum_{R\in\mathcal F(Y,u), |R|=2}x^R.
$$

The [formal sums](lean/persistence/KeepDefect.lean) for $G$ and $C$ omit the same normalizing denominator. Over families with $C\gt0$ on at least four points, take a minimizer $u$ of $x_v$ and set $S=W\setminus\lbrace u\rbrace$. Then

$$
\max_H \frac{G}{C}
=\frac{\prod_{v\in S}(1+x_v)-1-\sum_{v\in S}x_v}
{\sum_{\lbrace i,j\rbrace\subseteq S}x_ix_j}.
$$

[Equality](lean/persistence/KeepProfile.lean) holds exactly when the minimal edges form a spanning star centred at a minimizer of $x_v$. On [three points](lean/persistence/KeepPrescribed.lean) every centre gives ratio one. The proof compares the [weighted layers](lean/persistence/KeepOrdering.lean) of the available exchanges and identifies when a [strict loss](lean/persistence/KeepExactTail.lean) must occur.

If only $|W|=n+1$ and $t=\sum_v x_v$ are prescribed, the [supremum](lean/persistence/KeepFixed.lean) is

$$
\frac{(1+t/n)^n-1-t}{\binom n2(t/n)^2}.
$$

It is [strict](lean/persistence/KeepMaximal.lean) for positive weights when $n\ge3$. Send the weight of the centre to zero and distribute the remaining weight equally among the leaves. A [local version](lean/persistence/KeepFinite.lean) needs the size and weight bounds only on the points that can individually replace a given $u$.

## Why exchanges appear

For each illegal set $Z$ take the intersection of all edges in $Z$. The [exact correction](../manuscripts/containers/persistence.pdf#page=2) uses the probability of restoring legality by deleting points **outside** this intersection. A minimal such deletion needs at least two points. A [bijection](lean/persistence/KeepCorrespondence.lean) identifies the minimal deletions, with one marked point in the intersection, with exchanges from a legal set.

The [weighted hitting bound](implicants.md) gives a lower estimate by exchanges of every size. A union bound gives the upper estimate. The [upper formula](lean/persistence/KeepBounds.lean) is exact for graphs, and a [separate identity](lean/persistence/KeepIdentity.lean) holds for linear hypergraphs even with unequal probabilities.

These estimates concern the remainders visible at both observations. Edges whose remainders disappear still require tests in the [integral covering problem](avoidance.md#open-range).
