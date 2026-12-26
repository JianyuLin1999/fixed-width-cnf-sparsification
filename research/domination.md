# Counting independent sets with a domination threshold

[Paper](../manuscripts/probability/domination.pdf) · [TeX](../manuscripts/probability/domination/main.tex) · [Lean](lean/confidence/SplitDominating.lean) · [Finite examples](finite/spectrum.py) · [Graph spectrum](confidence.md)

An independent set $X$ is $k$-dominating if every vertex outside $X$ has at least $k$ neighbors in $X$. One can fix the order of the graph or limit how many vertices $X$ can omit. The two questions have different answers.

## Fixing the graph order

For every integer $k\ge1$, a graph on $N$ vertices has at most

$$
1.79^{N/k}
$$

such sets. In fact the [proof](../manuscripts/probability/domination.pdf#page=4) only counts vertices on which the sets vary. A point with a prescribed omission set becomes constant on that set. [Counting its contribution separately](lean/confidence/SplitRecount.lean) gives two inequalities, one for the number of incidences and one for the weight lost on restriction. A [scalar estimate](lean/confidence/SplitCharge.lean) closes the induction.

Write $\zeta_k$ for the limit of the maximum count raised to the power $1/N$. [Nagy](https://arxiv.org/abs/1504.03224) studied this rate. [Gerbner, Keszegh, Methuku, Patkós and Vizer, Theorems 8 and 9](https://arxiv.org/pdf/1709.04720#page=4) proved that $\lim_{k\to\infty}\zeta_k^k$ exists and is at least $36^{1/9}$. Their explicit upper bound on $\zeta_k^k$ is $2.053^{1/(1.053+1/k)}$ for $k\ge3$. The [bound of 1.79](lean/confidence/SplitDominating.lean) improves that expression for $k\ge6$. The limiting value remains open.

## Fixing the complement size

For $1\le k\le5$ and every integer $d\ge0$, the maximum number of such sets with at most $d$ vertices outside, over all finite simple graphs, is exactly

$$
2^{\lfloor d/k\rfloor}.
$$

Take $\lfloor d/k\rfloor$ disjoint copies of $K_{k,k}$ and choose one side of each copy. For example, at $k=5$ and $d=14$ two copies give four sets. No graph of any order gives five. The [construction](lean/confidence/SplitGridSharp.lean) works at every $k$. The upper estimates use the [half and third grids](lean/confidence/SplitGridCosts.lean), [quarters](lean/confidence/SplitQuarterBound.lean) and [fifths](lean/confidence/SplitFifthBound.lean). Integer weights also lie on the half grid.

## A finite test for each threshold

For fixed $k$, failure at any complement size would imply the existence of a family with the following properties for some $\ell\le 2k-2$.

- The ground set has $N\lt2(k(\ell+1)-1)$ points and the family has exactly $2^\ell+1$ distinct members.
- Each member omits fewer than $k(\ell+1)$ points. Every directed difference between distinct members has size at least $k+1$.
- For every member $X$ and every $v$ outside $X$, there are at least $k$ points of $X$ that never occur together with $v$ in any member.

Join two points when no member contains them both. The last property supplies the required neighbors. Conversely such a family violates the proposed bound. See the [finite reduction](../manuscripts/probability/domination.pdf#page=14), [definition of the test](lean/confidence/SplitFiniteTest.lean) and [proof of equivalence](lean/confidence/SplitFiniteEquivalence.lean). At $k=6$ the bounds still permit 129 vertices and 1,025 sets. Finite decidability for each $k$ leaves the assertion for all $k$ open.

## From independent sets to minimum covers

Take the complements $C_i$ of the chosen sets and give each vertex weight $1/k$. Let $P$ index the complements omitting a given vertex. When $P$ is nonempty, every complement outside $P$ must omit weight at least one from the intersection of the complements in $P$. The $k$ neighbors certify this [unit condition](lean/confidence/SplitFamily.lean).

On the $1/k$ grid, cloning a point into as many copies as its weight times $k$ gives the reverse implication. For real weights one can [round upwards](lean/confidence/SplitAllGrid.lean). The unit inequalities persist, and a strict upper limit on each set weight supplies room for the rounding. Thus success of the tests at arbitrarily large thresholds is [equivalent](lean/confidence/SplitUniversal.lean) to the full assertion for real weighted families.

Minimum vertex covers attaining the test price satisfy the same condition. Hence a positive answer would imply $N_2(T)=2^{\lfloor T\rfloor}$ throughout the [rank-two spectrum](confidence.md). The converse for these optima is unknown. To refute the spectrum formula one would need a violation realized by simultaneous optimal covers.

## One cutoff for real weights

Write $z(J)$ for the weight cap minus the weight of the common intersection of the sets with labels in $J$. Let $V(J)$ count the total weight of points that vary on $J$. The [joint estimate](lean/confidence/SplitSpreadBound.lean) gives

$$
|J|\le 2^{(10z(J)+V(J))/12}.
$$

Suppose $|J|\gt 2^m$ and $z(J)\lt m+1$. If restriction to a subfamily saves $j$ integer units in $z$ and retains at least a $2^{-j}$ fraction of the labels, we obtain a smaller example at level $m-j$. After repeating this step, the remaining family has no such restriction. [Sections 17–20](../manuscripts/probability/domination.pdf#page=17) bound its level by $137$. The proof compares the cost of points omitted by close to half the labels with the weight needed to supply all other omissions. See the [cutoff](lean/confidence/SplitCapBound.lean).

It therefore suffices to test the unit condition bound for $0\le m\le137$, independently of $k$. For a fixed level one can retain $2^m+1$ labels and assign an unknown weight to each distinct omission pattern. For each chosen support the feasibility conditions are linear. The [equivalence in Lean](lean/confidence/SplitCapReal.lean) gives the reduction in levels. The linear enumeration follows on paper. The number of candidate supports makes direct enumeration impractical.

For [optimal vertex covers](confidence.md), the [doubling theorem](../manuscripts/probability/domination.pdf#page=22) gives $N_2(T+1)=2N_2(T)$ for all real $T\ge137$. The proof preserves optimality when the common intersection is removed. The unrestricted formula for the count within an interval remains open.
