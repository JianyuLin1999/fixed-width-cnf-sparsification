# Bounded-degree universality in the random graph process

[Research guide](README.md) · [Input from integral covers](avoidance.md) · [Small graphs](finite/universality.py) · [PDF](../manuscripts/probability/universality.pdf) · [TeX](../manuscripts/probability/universality/main.tex)

Fix integers $\Delta\ge 2$ and $h\ge 0$ before taking $n\to\infty$. Put $d=\Delta+1$ and $b=\binom d2$. Expose the pairs on $n$ vertices in uniformly random order, and write $G_i$ for the graph after $i$ steps.

- $U_a(G)$ means that $G$ contains **every** graph on $n-a$ vertices of maximum degree at most $\Delta$ as a subgraph. An embedding may depend on the target. Edges outside the target are allowed.
- $Z(G)$ counts the vertices lying in no copy of $K_d$. A vertex counted by $Z$ can have many neighbours.
- $k_a=a+\mathbf 1_{d\nmid(n-a)}$.

See [`UniversalOn`](lean/universality/WindowTarget.lean), [`isolatedCount`](lean/universality/WindowShadow.lean) and [`cutoff`](lean/universality/WindowCeiling.lean).

## Process and window

With probability tending to one, the following equivalence holds **simultaneously** for all $0\le a\le h$ and every prefix $i$.

$$
U_a(G_i)\quad\Longleftrightarrow\quad Z(G_i)\le k_a.
$$

Consequently the first times also agree. The [formal process statement](lean/universality/OrdersGraph.lean) includes both conclusions. At fixed size the two properties can differ. The [finite test](finite/universality.py) enumerates the small hosts and uses a recurrence over orders to measure the discrepancy.

For the binomial random graph put $x_n(p)=\binom{n-1}{d-1}p^b-\ln n$. Then

$$
\Pr[U_a(G(n,p))]=\Pr[\operatorname{Pois}(e^{-x_n(p)})\le k_a]+o(1).
$$

The [error](lean/universality/OrdersGraph.lean) is **absolute**, uniformly over $p\in[0,1]$ and $a\le h$. It need not be small relative to a vanishing tail. For $\Delta=2$, $a=0$ and $x_n(p)=0$, the approximations are $1/e$ when $3\mid n$ and $2/e$ otherwise.

### External input and what remains to prove

The formal statements take [`EdgeOrders.FactorInput`](lean/universality/OrdersFactor.lean) as a hypothesis. For $d\mid n$ this asserts that the first $K_d$-factor and the first time every vertex belongs to a $K_d$ coincide with high probability, for a uniform ordering. This is the content used from [Heckel, Kaufmann, Müller and Pasch, Theorem 1.7](https://pure.tue.nl/ws/portalfiles/portal/334987413/Random_Struct_Algorithms_-_2024_-_Heckel_-_The_hitting_time_of_clique_factors.pdf#page=5). A factor gives the reverse implication deterministically. The cited theorem is **not formalized here**. In Lean it is a proposition supplied to the process and window theorems, never a new axiom.

A factor alone says little about simultaneous embeddings of other targets. The proof must handle all congruence classes and very short remainders. It arranges an embedding through a prescribed vertex while leaving the complementary vertices available for clique tiling. Check [the prescribed-vertex construction](lean/universality/PinReady.lean), [its loss estimate](lean/universality/PinLoss.lean) and [the transition to the window](lean/universality/LastScale.lean). The quantifiers on the proposed cover and on the subsequent choice of a map matter.

## The one-density lemma and related work

For a finite graph $F$ write $m_1(F)=\max_{J\subseteq F, v(J)\ge2} e(J)/(v(J)-1)$, with the empty maximum set to zero. For fixed $\lambda\ge1$, $\Delta\ge2$, $\eta\gt 0$ and $n^{-1/\lambda+\eta}\le p\le1$, with high probability $G(n,p)$ contains every spanning target with maximum degree at most $\Delta$ and $m_1\le\lambda$.

This is the assertion of [Campos, P. Morris, R. Morris and Riordan, v2, Conjecture 5.1](https://arxiv.org/pdf/2612.11595v2#page=33). Their pre-embedding strategy and reduction are essential precedents. [`one_density_universal`](lean/universality/AnchorTheorem.lean) includes the spanning preparation step and uses no factor hypothesis. The proof uses the unrestricted-cost [two-logarithm estimate](lean/avoidance/RatioScale.lean), which provides enough room for the power slack $n^\eta$. The [rank-only logarithmic theorem](erasure.md) also implies their avoidance Conjecture 5.2 by taking the rank bound equal to the number of vertices. The proof of the one-density lemma is independent of that sharper estimate.

[Le, Theorem 1.2(a)](https://hexagonmath.org/pdf/2612.04122v8#page=4) gives the same spanning assertion with power slack. [Han and Zhan, Corollary 6.2](https://arxiv.org/pdf/2612.26620v1#page=30) give a stronger one-density bound. For each fixed $A\gt 0$ they obtain failure probability at most $n^{-A}$ for $p\ge C_{\Delta,A} n^{-1/\lambda}\log n$, for targets with up to $n$ vertices. The one-density lemma handles large remainders in the proof of the hitting-time criterion.

For the full degree class, [Han and Zhan, Corollary 1.3](https://arxiv.org/pdf/2612.26620v1#page=3) determine the threshold order for every fixed degree bound. [Ferber, Kronenberg and Luh](https://arxiv.org/abs/1612.06026) treated degree two earlier. An order estimate allows unspecified constant factors. [Theorem A](../manuscripts/probability/universality.pdf) concerns equality of hitting times in the same process, the divisibility correction for every bounded omission and the limiting probabilities inside the window. The omission bound $h$ must stay fixed.
