# Selection of an inner downset and a conditional reduction

[General theorem](erasure.md) · [Structural bounds](avoidance.md) · [Formal index](index.md) · [Finite calculation](finite/core_cases.py) · [PDF](../manuscripts/containers/selection.pdf) · [TeX](../manuscripts/containers/selection/main.tex)

The **selection lemma** holds for every nonempty downset. The reduction uses an additional hypothesis on each link. The proof below verifies the hypothesis at rank two. The [logarithmic bound at all ranks](erasure.md) uses a different selection argument, which also optimizes the probability law.

## One downset and one time

For a nonempty downset $K$ on a finite ground set, let $Z_K(s)$ be the probability that a sample at retention probability $1-e^{-s}$ lies in $K$. Put $D_K(s)=-\ln Z_K(s)$. Let $\mu_s^K$ be the conditional law given membership in $K$. Write $\partial_K X=\lbrace v:X\cup\lbrace v\rbrace\notin K\rbrace$, $J_K=\partial_K\varnothing$ and $B_K(X)=\partial_K X\setminus J_K$.

Given a nonempty downset $H$ and $0\lt p\le1$, put $D=D_H(p)$ and $u=p/8$. There exist a nonempty downset $K\subseteq H$ and $p/2\lt t\le p$ such that, with $Y\sim\mu_t^K$,

$$
D_K(t)\le4D,\qquad p\cdot \mathbb E|\partial_K Y|\le2D.
$$

For every $X\in K$ the same choice gives

$$
p|B_K(X)|\le8|X|\ln8,\qquad
\Pr(Y\cup X\in K)\ge64^{-|X|} e^{u|B_K(X)|}.
$$

For every nonempty downset $A\subseteq K$ one has

$$
\mu_t^K(A)e^{u|J_A\setminus J_K|}\le\mu_u^K(A)^2.
$$

The statement is [`selection`](lean/regular/CoreStatement.lean). The formalization represents a downset by its forbidden sets. Conditional inclusion estimates have a precedent in [Campos and Samotij, Theorem E](https://arxiv.org/pdf/2408.06617v2#page=6). Here the same choice controls the mean, every insertion and the comparison of the two times.

## Proof outline

Define $\Phi(K,s)=D_K(s)-2D_K(u)-u|J_K|$. Minimize $\Phi(K,s)-2Ds/p$ over nonempty downsets in $H$ and $p/2\le s\le p$. The union of four independent samples at $u$ has intensity $4u$. Also every member of $K$ misses $J_K$. These give $\Phi(K,s)\ge D_K(s)/4$. Comparing with $(H,p)$ gives the loss bound and permits a minimizer with $t\gt p/2$. The left derivative at the minimum and the identity $D'_K(t)=\mathbb E|\partial_K Y|$ give the mean bound. Comparison with $(A,t)$ gives the last display. See [choice of time](lean/regular/CoreMinimum.lean) and [the derivative](lean/regular/CoreBoundary.lean).

For $X\in K$, put $a_s=\Pr_{Y\sim\mu_s^K}(Y\cup X\in K)$. By forcing the coordinates of $X$, its conditional inclusion probability is $(1-e^{-s})^{|X|}a_s$. Apply the last display first to the sets missing at least one element of $X$, then to the sets that remain in $K$ on adding $X$. The two bounds give

$$
8^{-|X|}a_u\le a_t,\qquad a_t e^{u|B_K(X)|}\le a_u^2.
$$

Since $0\lt a_u\le1$, these yield both insertion estimates. See [the two comparisons](lean/regular/CoreTwoScales.lean). A [fixed-time variant](lean/regular/CoreRegularity.lean) gives stronger local constants without the derivative bound.

## The additional hypothesis

Call $(K,t)$ admissible if $p/2\lt t\le p$ and $\Phi(K,t)\le\Phi(A,t)$ for every nonempty downset $A\subseteq K$. There is no rank restriction on a description of $K$.

For a vertex $v$, take any family of inclusion-minimal nonmembers of $K$ that contain $v$ and have size at most $r$. Delete $v$ from each to obtain $L_v$. Put $\pi_v=\Pr_{Y\sim\mu_t^K}(Y\cup\lbrace v\rbrace\notin K)$. With the [integral price](avoidance.md) and infinite price for a family containing the empty set, [`LinkBound`](lean/regular/CoreStars.lean) requires

$$
\min\lbrace 1,\tau_q(L_v)\rbrace\le2\pi_v
$$

for every such choice. The members of $L_v$ are themselves legal in $K$. A lower bound on individual inclusion probabilities does not control the probability of their union. The sample is conditioned on $K$.

Suppose the hypothesis holds. For a hypergraph $G$ of rank at most $r$ with no empty edge, apply the selection lemma to $H=\mathcal I(G)$, the family avoiding its edges. Each edge of $G$ contains a minimal nonmember of $K$. At a vertex with $\pi_v\ge1/2$ buy the singleton. Otherwise adjoin $v$ to the tests in the link cover. Taking the union gives

$$
\tau_q(G)\le2q\sum_v\pi_v\le(4q/p)D_{\mathcal I(G)}(p).
$$

See [`integral`](lean/regular/CoreCover.lean). Monotonicity gives the desired probability estimate at retention probability $p$. The [two implications](lean/regular/CoreTransfer.lean) are `density` and `maps`. Obtaining the desired logarithmic multipliers would require the extra hypothesis throughout the relevant parameter range.

## A check at rank two

When $\pi_v\lt 1/2$, the singleton $\lbrace v\rbrace$ is allowed. Apply the second comparison to it to get $(1-\pi_v)\exp(u|B_K(\lbrace v\rbrace)|)\le1$. Therefore $q|B_K(\lbrace v\rbrace)|\le2\pi_v$ for $q\le u$. Every relevant pair has its other vertex in that set. Buying these points proves [`binary`](lean/regular/CoreBinary.lean). At higher rank a link may require several sites to occur together.

The [five-point calculation](finite/expected/core_cases.txt) checks admissibility, insertion estimates and the link prices for fixed intensities using rational arithmetic. This is a small-case test. The additional hypothesis is used only for this particular reduction.
