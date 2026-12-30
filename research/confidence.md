# The high-confidence spectrum of hypergraph containment

[Research guide](README.md) · [Paper](../manuscripts/probability/confidence.pdf) · [TeX](../manuscripts/probability/confidence/main.tex) · [Lean proofs](lean/confidence) · [Finite examples](finite/spectrum.py)

How large can the probability of missing every edge be when every cover of the edges costs at least $T$? At fixed rank, the leading coefficient is a positive integer. It counts how many minimum vertex covers can coexist in **one** system. For every $r\ge3$ it increases from $r$ to $r+1$ at price $r/(r-1)$. The last cover's excess cost gives the entire transition curve.

## The extremal probability

Let $H$ be a finite family of nonempty sets of size at most $r\ge1$. A cover is a family of nonempty tests such that each edge contains a test. Write $\tau_q(H)$ for the minimum cost, paying $q^{|F|}$ for test $F$. For $t\gt0$ define

$$
A_r(T,t)=\sup_{\tau_q(H)\ge T,\ 0\lt p=tq\le1}
\Pr(W_p\text{ contains no edge of }H).
$$

The supremum includes $H$ and $q$. In the weighted model, pay $\prod_{v\in F}w_v$ with $w_v\gt0$, and sample each vertex with probability $1-e^{-tw_v}$. Denote the resulting cost and avoidance probability by $\tau_w$ and $Z(t)$. At every positive time the [two suprema coincide](lean/confidence/SpectrumStrict.lean). Using strict cost $\gt T$ gives the same value. A [cloning argument](lean/confidence/SpectrumUniform.lean) recovers the weighted bound by ordinary sampling. At $T=0$ the supremum is [one](lean/confidence/SpectrumZero.lean).

## The integer at each fixed price

Let $N_r(T)$ be the largest number of distinct vertex covers of weight $T$ in one weighted system with $\tau_w\ge T$. A vertex cover uses only singleton tests. Every possible test still enters the price constraint. For each fixed real $T\ge0$ and integer $r\ge1$ there are $C,c\gt0$ such that, for all sufficiently large $t$,

$$
\left|e^{tT} A_r(T,t)-N_r(T)\right|\le C e^{-ct}.
$$

The maximum defining $N_r(T)$ is [finite](lean/confidence/SpectrumIndex.lean) and [attained](lean/confidence/SpectrumRealize.lean). See the [limit and error](lean/confidence/SpectrumLimit.lean) and [uniform bounds on closed plateaux](lean/confidence/SpectrumUniformLimit.lean). The extremal instance may change with time. An expansion for each individual finite family would leave this supremum uncontrolled.

| Price range | Leading coefficient |
| --- | --- |
| $0\le T\lt1$ | [One](lean/confidence/SpectrumCount.lean) at every rank |
| $T=1$ | $r$ by the [unit-price theorem](lean/confidence/SpectrumProduct.lean) |
| $r=2$, $0\le T\le20/3$ | $2^{\lfloor T\rfloor}$ by [Theorem T](../manuscripts/probability/confidence.pdf#page=143) and [Theorem U](../manuscripts/probability/confidence.pdf#page=172). See the [count and probability limit](lean/confidence/SixtyFiveTests.lean). |
| $r=2$, $T=m+s$, $m$ a nonnegative integer and $0\le s\le 4/9$ | $2^m$ by the [uniform interval theorem](lean/confidence/SplitFour.lean) |
| $r\ge2$, $1\le T\lt r/(r-1)$ | $r$ by the [first plateau theorem](lean/confidence/JumpThreshold.lean) |
| $r\ge3$, $T=r/(r-1)$ and a right neighborhood | $r+1$ by the [star theorem](lean/confidence/JumpValue.lean) |
| $r=3$, $3/2\le T\le11/7$ | [Four](lean/confidence/SpectrumTernary.lean) |

**Why the graph coefficient stays at eight for $3\le T\lt4$.** If nine optima coexist, associate to each vertex the labels of the optima omitting it. The [common weight bounds](lean/confidence/NineCommon.lean) and [neighbor charges](lean/confidence/NineRows.lean) force two disjoint four-sets of labels. Each side then contains an isolated label in the graph of triples through the ninth label. This contradicts the [two-block inequality](lean/confidence/NineSide.lean). Sections 23.1–23.5 of the [paper](../manuscripts/probability/confidence.pdf#page=27) give the eight integer certificates and the classification.

**After every integer.** Write $T=m+s$ with $0\le s\lt1$. The [upper bound](lean/confidence/SplitFour.lean) on the whole interval is

$$
N_2(m+s)\le 2^m\min\left(G(s),\max\left(1,\tfrac52 2^{s-3/2}\right)\right),\qquad G(s)=\max\left(1+\tfrac{s}{2},\tfrac{15}{16}+\tfrac{5s}{8}\right).
$$

The exact value is $2^m$ for $s\le 4/9$. A disjoint union of $m$ unit edges with a compulsory vertex of weight $s$ when $s\gt0$ attains it. The first open case is $m=6$ and $2/3\lt s\lt1$.

**The jump from sixteen to thirty-two.** In a positively weighted graph where every mixed test cover costs at least $T$, take any seventeen distinct vertex covers of weight $T$. Remove the vertices common to all seventeen. [Theorem O](../manuscripts/probability/confidence.pdf#page=112) proves that each remaining cover still costs at least five. Five disjoint unit edges attain the bound. Thus $N_2(T)=16$ for $4\le T\lt5$ and $N_2(5)=32$. The [least price](lean/confidence/SeventeenSpectrum.lean) permitting $n$ optima is five for every $17\le n\le32$.

To see why the covers must be tested together, label each vertex by the covers omitting it. Below price five, the largest such label set on a varying vertex would have size [six](lean/confidence/SeventeenSix.lean), [seven](lean/confidence/SeventeenSeven.lean) or [eight](lean/confidence/SeventeenEight.lean). Restrict the labels to this set. The possible intersections are tightly constrained. The [outside labels](lean/confidence/SeventeenCommon.lean) impose simultaneous demands on the same vertices, excluding all three cases regardless of the spare capacity of the trace classes.

**Why the count jumps from 32 to 64.** Take at least thirty-three distinct vertex covers of weight $T$ in a positively weighted graph in which every mixed test cover costs at least $T$. Delete their common intersection. [Theorem T](../manuscripts/probability/confidence.pdf#page=143) proves that the [remaining weight](lean/confidence/SixSharp.lean) of each cover is at least six. At $T=6$ the intersection must therefore be empty. [Six disjoint unit edges](lean/confidence/SixMatching.lean) attain the bound. Each endpoint belongs to only thirty-two of the sixty-four optima. The [least price](lean/confidence/SixSpectrum.lean) admitting at least $n$ optima is six for $33\le n\le64$.

The mixed test condition is essential. With the same six edges but weight $1/2$ at every endpoint, the sixty-four cheapest vertex covers each cost three. Buying all six edges costs only $3/2$. None of those vertex covers is optimal among all tests. The [finite-sum criterion](lean/confidence/SixTests.lean) checks every set of purchased vertices together with the cost of the remaining edges.

**Omission rows.** Label thirty-three of the covers. For each vertex belonging to some but not all of them, form a row consisting of the labels omitting it. Now suppose the residual weight is below six. [Theorem Q](../manuscripts/probability/confidence.pdf#page=132) restricts the largest row size to [twelve through fifteen](lean/confidence/QuadReduction.lean). On sixteen labels, eight-label restrictions force [four binary coordinates](lean/confidence/QuadRigidity.lean), and an [exterior test at a corner](lean/confidence/QuadSixteen.lean) gives a contradiction.

**Thirteen to fifteen labels.** Intersect all rows with a largest row $P$. The large intersections determine [four coordinates separating its labels](lean/confidence/SixInject.lean). This realizes $P$ as a four-cube with at most three words missing. With [one or two missing words](../manuscripts/probability/confidence.pdf#page=151), an exterior label forces a [final test](lean/confidence/SixExclusion.lean) that cannot be paid alongside four other demands. With [three missing words](../manuscripts/probability/confidence.pdf#page=158), [eight tests with disjoint payments](lean/confidence/SixEightTests.lean) bound the weight of each thirteen-row. Summing the squares of the incidence weights at the thirty-three labels gives an incompatible [second moment bound](lean/confidence/SixThirteen.lean).

**Twelve labels.** [Section N1](../manuscripts/probability/confidence.pdf#page=161) bounds the weight lost to smaller rows. Two complementary six-sets require [extensions in a common pool](lean/confidence/SixForce.lean). Reversing the restriction and testing one of the six-sets again forces the pool weight above two, [excluding this case](lean/confidence/SixTwelveBound.lean). The [finite checks](finite/fourcube.py) independently test local steps in these arguments.

**Sixty-five covers.** [Theorem U](../manuscripts/probability/confidence.pdf#page=172) gives a [strict lower bound](lean/confidence/SixtyFiveSpectrum.lean) of $20/3$ on the residual price. Suppose it were at most $20/3$. We may reduce to sixty-five covers with all exchange weights strictly above one. Every [restriction to twenty-three labels](lean/confidence/SixtyFiveStrict.lean) then retains more than five. Take a largest row $P$ and a largest row $Q$ disjoint from $P$. The unit demands imply $25\le |P|\le32$ and $|Q|\ge20$.

Choose a label $k$ outside both rows. Some row $X$ through $k$ avoids $Q$ and meets $P$ in a set $A$ of at least nine labels. [Three cyclic differences](lean/confidence/SixtyFiveCross.lean) limit the weight of donors that can supply all of $A$. A [two-thirds bound](lean/confidence/SixtyFiveThird.lean) controls the remaining donors. If the pool of rows disjoint from $P$ weighs at least $3/2$, these estimates leave [at most eight labels](lean/confidence/SixtyFiveSlack.lean) in $P$ outside $A$. As $|A|\le16$, this contradicts $|P|\ge25$.

If the pool weighs less than $3/2$, reversing the roles gives an intersection of at least fifteen labels in $Q$. A [half measure](lean/confidence/SixtyFiveMeasure.lean) on it forces [one row](lean/confidence/SixtyFiveUnique.lean) to contain every label outside $P\cup Q$. The three rows together contain at most sixty-four labels. The first open question is whether sixty-five optima can coexist at $20/3\lt T\lt7$.

**A bound for cubes of any dimension.** Suppose a largest row $P$ contains a proper trace that is a full $d$-cube with all coordinate sides present and only faces as traces. If a disjoint row $Q$ has $x_Q\le x_P$ and $z(J)\lt d+3$, then [Sections N6–N7](../manuscripts/probability/confidence.pdf#page=166) give $|J|+2^d\le2|P|+|Q|\le3|P|$. The [corner estimate](lean/confidence/QuadOutside.lean) and the [size bound](lean/confidence/QuadGrowth.lean) use the unit condition on sets. On sixty-five labels with $d=4$ this would require at least twenty-seven labels in $P$ whenever $z(J)\lt7$. The existence of such a cube and partner remains an additional hypothesis.

[Theorem E](../manuscripts/probability/confidence.pdf#page=32) uses only a [condition on sets](lean/confidence/SplitFamily.lean). Label the covers. For a vertex, let $P$ consist of the labels omitting it. If an outside label exists and $P$ is nonempty, that outside cover must omit weight at least one from the intersection of the covers labeled by $P$. Use two disjoint omission sets with [largest total size](lean/confidence/SplitMatch.lean). Either they partition the labels or an [outside label](lean/confidence/SplitLoss.lean) forces a loss on both sides. A [piecewise linear bound](lean/confidence/SplitCurved.lean) controls the count just below an integer. For two low-cost rows, [following the outside label](lean/confidence/SplitThird.lean) can force a third charge. Three rows with cyclic differences force three [disjoint sets of witnesses](lean/confidence/SplitCyclic.lean), even if the third intersection does not shrink.

**Exact doubling.** For every integer $m\ge137$ and $0\le s\lt1$, [Theorem H](../manuscripts/probability/confidence.pdf#page=40) gives

$$
N_2(m+1+s)=2N_2(m+s),\qquad
\frac{N_2(m+s)}{2^m}=\frac{N_2(137+s)}{2^{137}}.
$$

Thus an [extremizer](lean/confidence/SplitCapTail.lean) at $137+s$ with $m-137$ additional disjoint unit edges suffices. For the upper bound, assume the count more than doubles. If a subfamily of covers saves $j$ units after deletion of its common intersection, add $j-1$ unit edges to the residual graph. Comparing with the count one level below shows that such a subfamily contains strictly less than a $2^{-j}$ fraction of all the covers. The [cutoff](domination.md#one-cutoff-for-real-weights) rules this out above level $137$. See the [graph proof](lean/confidence/SplitCapDouble.lean).

Let $b_m$ be the distance from $m$ to the first price with more than $2^m$ optimal vertex covers. We have $b_4=1$ by the [seventeen-cover bound](lean/confidence/SeventeenSpectrum.lean) and $b_5=1$ by the [thirty-three-cover bound](lean/confidence/SixSpectrum.lean). The [sixty-five-cover bound](lean/confidence/SixtyFiveSpectrum.lean) and attainment of the first excess give $b_6\gt2/3$. One disjoint edge gives $b_{m+1}\le b_m$. The distances [stabilize](lean/confidence/SplitCapStable.lean) at $b_{137}\in(4/9,1]$. Consequently the formula $N_2(T)=2^{\lfloor T\rfloor}$ for every real $T\ge0$ is equivalent to the single equality

$$
\min\lbrace T:N_2(T)\ge 2^{137}+1\rbrace=138.
$$

The [finite criterion](../manuscripts/probability/confidence.pdf#page=10) does not give the value of this minimum.

**A grid condition on all vertex weights.** For each integer $1\le k\le5$, if every vertex weight is a multiple of $1/k$, the bound of $2^m$ holds up to $T\lt m+1$ for [all unit families](../manuscripts/probability/confidence.pdf#page=39). At attainable grid prices the same disjoint pairs and compulsory vertex give equality. The [companion paper](domination.md) relates this result to independent sets with a domination threshold. Passing the [finite test](lean/confidence/SplitFiniteTest.lean) at arbitrarily large thresholds would imply the unrestricted graph formula. The grid restriction concerns every vertex, so the denominator of $T$ alone does not suffice.

**Equality on one graph.** At test price at least $m$, a positive weighted graph has $2^m$ vertex covers of weight $m$ if and only if its nontrivial components are $m$ complete bipartite graphs with weight one on each side. Thus attaining the leading count forces equality in the [probability bound](rank-two.md) at every positive time. See the [proof](../manuscripts/probability/confidence.pdf#page=38) and [equivalence in Lean](lean/confidence/SplitEquality.lean). The [finite-time stability theorem](rank-two.md#near-equality) measures proximity to these blocks from the probability deficit at a fixed positive time.

**Stability from counts.** Write $n$ for the number of vertex covers of weight $T$ in one positive weighted graph with test price at least $T$. Write $\rho$ for the [minimum edit cost](rank-two.md#near-equality) of this graph. [Theorem I](../manuscripts/probability/confidence.pdf#page=75) gives

$$
n\le 2^{T-\rho/72}.
$$

If $n\ge 2^{T-\delta}$, then $\rho\le72\delta$ at every graph order and price. The [proof](lean/confidence/CountStable.lean) subtracts the residual edit cost divided by $72$ from the remaining price in the induction on covers. At a complementary split, keeping a [nearly complete block](lean/confidence/CountJoin.lean) avoids a fixed loss even at very large prices.

The [finite-time consequence](lean/confidence/CountTransfer.lean) bounds the logarithmic probability deficit by $72(t^2+4t)\delta$ for each positive time. A single edge with weights $1,1+\varepsilon$ has price one and edit cost at most $\varepsilon$, yet only one minimum vertex cover for every $\varepsilon\gt0$. Small edit cost therefore cannot ensure a nearly maximal count.

The function is nondecreasing and [constant on a right neighborhood](lean/confidence/SpectrumRight.lean) of each price. There are only finitely many jumps on a bounded interval. The [first price](lean/confidence/JumpThreshold.lean) at which $r+1$ optima coexist is $\theta_r=r/(r-1)$ for every $r\ge2$. For graphs, the [sharp finite-time theorem](rank-two.md) gives the exact value at every integer threshold.

## Mixed tests and optimal vertex covers

For a graph with minimum test price $T$, how many vertex covers can attain that same price? The unrestricted bound $2^{\lfloor T\rfloor}$ remains open. [Theorem J](../manuscripts/probability/confidence.pdf#page=80), [Theorem L](../manuscripts/probability/confidence.pdf#page=91) and [Theorem M](../manuscripts/probability/confidence.pdf#page=106) prove it at **every real price** under any one of the following hypotheses.

- The graph is [bipartite](lean/confidence/OmitColor.lean).
- The graph is [2-degenerate](lean/confidence/OmitPeel.lean), so every nonempty induced subgraph has a vertex of degree at most two.
- At each vertex, [among its neighbors of ordinary degree at least four](lean/confidence/OmitSpectrum.lean), there are at most three or their total weight is at most two. This includes all graphs of maximum degree three and all graphs of maximum weighted degree two.
- No symmetric difference of two optimal covers induces a graph containing a five-vertex induced path with both its middle vertex and some endpoint lighter than one. This includes [all graphs with no induced five-vertex path](lean/confidence/JointSpectrum.lean).
- All paths described in the preceding condition [share an edge](lean/confidence/JointEdge.lean).
- For nonadjacent vertices with a common neighbor, at least one of the two [neighborhood differences](lean/confidence/JointSorted.lean) weighs less than one.
- [Deleting at most four vertices](lean/confidence/TraceDeletion.lean) destroys all the indicated paths. More generally, the deleted set may induce at most sixteen independent sets, including the empty set.
- The graph has a [vertex cover of size at most seven](lean/confidence/TraceVolume.lean), or every optimum vertex cover $C$ satisfies $\sum_{v\in C}\max(1-w_v,0)\le3$.
- No edge belongs to two induced claws, one centered at each end, each with its three leaf weights summing to less than two. This includes [all claw-free graphs](lean/confidence/TraceClaw.lean).

Singleton edges can be paid for and removed with the vertices they force. Disjoint unit edges with a compulsory vertex for a positive remainder attain the bound for arbitrary prices.

**An exact test from one cover.** Fix a vertex cover $C$ in a graph without singleton edges. Write $I=W\setminus C$, let $d_A(v)$ be the weight of the neighbors of $v$ in $A$ and let $e(A)$ count the internal edges of $A$ once, with product weights. The cover is [optimal among all tests](lean/confidence/OmitAnchor.lean) exactly when every $A\subseteq C$ satisfies

$$
w(A)\le e(A)+\sum_{v\in I} w_v\min(1,d_A(v)).
$$

After buying $C\setminus A$, one can pay for each vertex of $I$ or its edges to $A$ independently. Once the criterion holds, the [exact count](lean/confidence/OmitMap.lean) is the number of independent $S\subseteq C$ with $w(S)=w(N(S)\cap I)$. Exchange $S$ for those neighbors to obtain the corresponding cover.

**Why several covers matter.** On the singletons and pairs of a four-element set, join disjoint sets and use weights $3/5$ and $1/2$, respectively. The four minimum vertex covers cost $33/10$ each. All pairwise exchange cuts and all 3,460 instances of the [second averaged inequality in F3](lean/confidence/OmitCut.lean) pass. Leave unbought the vertices omitted by [at least two of the four covers](lean/confidence/OmitVote.lean). Buying four vertices and three edges costs only $63/20$. The [exact calculation](finite/omit.py) also detects the failure before averaging. On the six pairs, the first averaged inequality from [F3](../manuscripts/probability/confidence.pdf#page=82) fails by $3/20$. In a graph where every vertex varies among equal-weight candidate covers, requiring that first inequality on **all** subsets is [equivalent to optimality](lean/confidence/OmitEquivalence.lean). This graph has no vertex cover at the mixed optimum.

**Structure of a possible failure.** [Focus](lean/confidence/SplitWidthMinimal.lean) the family by restricting to a subfamily whenever removing its common vertices saves $j\ge1$ whole units and retains at least a $2^{-j}$ proportion. Keep only varying vertices. Let $f_v$ be the fraction of remaining covers omitting $v$ and $d(v)$ its weighted degree there. [Averaging the mixed tests](lean/confidence/OmitBalance.lean) gives

$$
\sum_v w_v(1-2f_v)(2-d(v))\le0.
$$

Every $f_v$ is strictly below $1/2$ and [some exceed](lean/confidence/TraceThird.lean) $1/3$. Such a vertex has $d(v)\lt2$. A [cut argument](lean/confidence/OmitStar.lean) gives an actual edge with $d(u)\lt2\lt d(v)$ and $f_u+f_v\gt1/2$.

**Successive traces.** In each part choose one of its covers and group all members, by their memberships outside it. [Theorem K](../manuscripts/probability/confidence.pdf#page=88) proves that in a focused failure [twelve rounds](lean/confidence/OmitStop.lean) always separate all labels. A vertex still varying after $r$ rounds has [weighted degree](lean/confidence/OmitPath.lean) at least $r+1$ and [ordinary degree](lean/confidence/OmitGrowth.lean) at least $2^{r+1}+r$ in the original varying graph. For any first part $P$, its [residual price](lean/confidence/OmitBudget.lean) after removing common vertices is at most $2z-w(L)\lt12$, where $z$ is the parent residual price and $L$ is the parent varying set. Each part has [fewer than 3,200 covers](lean/confidence/OmitFiber.lean), or at most 2,048 at the least failing integer level. The [proof](../manuscripts/probability/confidence.pdf#page=90) uses expansion of an independent set.

## Summing the trace classes

In a family $J$ remove the common vertices of its covers and let $z(J)$ be the remaining price. Fix a reference $i\in J$. Group the labels according to which vertices outside that cover they select. For the resulting partition $\mathcal P_i(J)$ the [sum in Section G1](../manuscripts/probability/confidence.pdf#page=91) is

$$
\sum_{P\in\mathcal P_i(J)}2^{\lfloor z(P)\rfloor}
\le 2^{\lfloor z(J)\rfloor}.
$$

One such reference in each nonempty subfamily [suffices by induction](lean/confidence/JointInduct.lean). A class can have fewer covers than its capacity, so failure of this stronger inequality alone would leave the spectrum open.

[Section G2](../manuscripts/probability/confidence.pdf#page=92) counts how often the same labels stay together as the reference varies. For a fixed reference, [partial binary words](lean/confidence/JointPaid.lean) give the sum over all classes that can fix separating bits within their budget. One representative per class suffices. The [path condition](lean/confidence/JointCover.lean) guarantees this. A separate [binary decision tree](lean/confidence/JointBinary.lean) proves the sum when tests with intersecting neighborhoods have nested positive sets.

**Small omission multiplicities.** Suppose each varying vertex is omitted by at most $r$ covers in $J$, with $n=|J|$. [Theorem N](../manuscripts/probability/confidence.pdf#page=109) proves the [count](lean/confidence/SixSharp.lean) $n\le2^{\lfloor z(J)\rfloor}$ for $r\le21$. The stronger capacity sum holds at every reference for [multiplicity at most two](lean/confidence/TraceRareTwo.lean), or when [an integer](lean/confidence/TraceRare.lean) $q\ge3$ satisfies $qr\le n\le2^q+3$ with $r\gt0$. The multiplicity-two case covers all subfamilies in the [six-symbol](../manuscripts/probability/confidence.pdf#page=98) and [nine-cell](../manuscripts/probability/confidence.pdf#page=99) examples.

## Purchase overlap and spare capacity

Write $c(P)=2^{\lfloor z(P)\rfloor}$ and let $X_P$ be the vertices bought by the class outside the reference cover. Let $\mathcal S_i(P)$ consist of nonreference classes $Q$ with $w(X_P\cap X_Q)\lt1$. The [product bound](lean/confidence/TraceProduct.lean) holds for any class with $|P|\ge2$ and $z(J)-z(P)\lt4$.

$$
2c(P)\left(1+\sum_{Q\in\mathcal S_i(P)}c(Q)\right)\le c(J).
$$

Every such $Q$ covers [all vertices](lean/confidence/TraceOverlap.lean) varying in $P$. Together with the reference they form a subfamily whose residual price is below three. The classes in this subfamily use their entire capacity.

When $z(J)\lt6$, the product applies to every class with spare capacity $c(P)-|P|\gt0$. Thus two such classes at a fixed reference must share at least one unit of purchase weight. The [sum weighted by spare capacity](lean/confidence/TraceSix.lean) runs over all references. The example of a [four-clique and a disjoint edge](../manuscripts/probability/confidence.pdf#page=105) attains equality in the product.

**A possible counterexample.** Suppose the count fails. Focus at the least failing level $m$, so $n\gt2^m$ and $z(J)\lt m+1$. Every class has $|P|\le c(P)$ by minimality. At each reference [only the reference singleton can pay](lean/confidence/TraceUnpaid.lean) by the binary rule. It fixes no bits and admits every completion. There is no unused fraction of the binary cube.

**Disjoint purchases.** For any nonreference class $P$, at most $2^{m-3}-1$ other nonreference labels have purchases disjoint from $X_P$. The proof finds [three incomparable traces](lean/confidence/TraceTriangle.lean) and [three disjoint differences](lean/confidence/TraceBoundary.lean) of weight at least one each in the neighborhood of $X_P$. [The ordered count](lean/confidence/TraceJoint.lean) over all references is at most $n(n-1)(2^{m-3}-1)$.

The product leaves large pairwise overlaps uncontrolled. If every class is full then the weighted sum vanishes. The general capacity sum and the unrestricted graph spectrum are open.

## Prices that move with time

**Near the first jump.** For all $0\lt T\le1$ simultaneously, as $t\to\infty$,

$$
\frac{A_r(T,t)-e^{-tT}}{(1-e^{-tT})e^{-t}}
=r-1+O_r(e^{-c_rt}),\qquad c_r=\frac1{32768(r+1)^2}.
$$

The factor $1-e^{-tT}$ matters when $T$ tends to zero. If $tT\to x$ then $e^t(A_r-e^{-tT})\to(r-1)(1-e^{-x})$. If $t(1-T)\to x$ then $e^{tT}A_r\to1+(r-1)e^{-x}$. A single edge of weights $T,1,\ldots,1$ gives the matching two terms. See the [finite inequality](lean/confidence/SpectrumUniformSecond.lean), [endpoint limits](lean/confidence/SpectrumEndpoints.lean) and [lower example](lean/confidence/SpectrumUnitLower.lean).

**The first increase after one.** For $r\ge3$ there exist $c,\eta\gt0$ depending only on $r$ such that, uniformly on $1\le T\le\theta_r+\eta$,

$$
e^{tT}A_r(T,t)=r+e^{-t\max(0,r-(r-1)T)}+O_r(e^{-ct}).
$$

For $T=\theta_r-x/t$ the limit is $r+e^{-(r-1)\max(x,0)}$. At $\theta_r$, any $r+1$ optimal vertex covers have a [forced shape](lean/confidence/JumpStar.lean). One cover splits into $r$ parts of weight $1/(r-1)$. Each of the others consists of one part together with a tail of weight one. The tails are pairwise disjoint. The [upper bound](lean/confidence/JumpUpper.lean) controls simultaneous changes in the costs of all these covers.

The [matching example](lean/confidence/JumpLower.lean) has $r$ edges. Edge $i$ contains $a_i$ and every $b_j$ with $j\ne i$. Just below the jump, all $b_j$ have weight one. Give every $a_i$ weight $T-1$ and add $r-(r-1)T$ to $a_1$. The set of all $a_i$ and each pair $\lbrace a_i,b_i\rbrace$ are vertex covers. Only the first pair costs more than $T$. See the [uniform estimate](lean/confidence/JumpTransition.lean), [moving limit](lean/confidence/JumpCritical.lean) and [explicit right endpoint](lean/confidence/SpectrumTransition.lean) of $11/7$ at rank three.

## A finite optimization for every bounded interval

Fix $M\ge0$ and let $K=N_r(M)$. For each $1\le n\le K$ take one row for each subset $D$ of $\lbrace 1,\ldots,n\rbrace$. A set of between one and $r$ rows is an edge if their union is all $n$ indices. Column $i$ consists of the rows containing $i$. Choose row weights in $[0,T+1]$.

- Every cover of this row system by nonempty tests must cost at least $T$.
- For $i\ne j$, the weight in column $i$ outside column $j$ must be at least $1/4$.

Write $c_i$ for the weight of column $i$. The largest $n$ admitting $c_i=T$ for all $i$ is $N_r(T)$. Allowing the column weights to differ, maximize $\sum_i e^{-t(c_i-T)}$ over these finite tables. Denote the [attained maximum](lean/confidence/SpectrumMaximum.lean) by $E_{r,K}(T,t)$. Then, uniformly for $0\le T\le M$,

$$
-K^2 e^{-t/4}\le e^{tT}A_r(T,t)-E_{r,K}(T,t)
\le C_{r,M}\frac{(\ln t)^2}{t}
$$

for sufficiently large $t$. The number of variables and the polynomial constraints are independent of the size of the original hypergraph. They can be very large. This is a structural reduction.

| Step | Proof |
| --- | --- |
| Identify vertices having the same column memberships and transfer product prices | [Table](lean/confidence/SpectrumTable.lean), [lifting](lean/confidence/SpectrumLift.lean), [realization](lean/confidence/SpectrumRealize.lean) |
| Find a bounded list of nearly optimal covers and estimate the probability left over | [Selection](lean/confidence/SpectrumCores.lean), [two exposures](lean/confidence/SpectrumRemainder.lean) |
| Increase the prices of the remaining tests, then add one compulsory row | [Rescaling](lean/confidence/SpectrumScale.lean), [common row](lean/confidence/SpectrumCommon.lean), [loss estimate](lean/confidence/SpectrumExchange.lean) |
| Compare both sides with the finite maximum | [Lower bound](lean/confidence/SpectrumPanelLower.lean), [two-sided estimate](lean/confidence/SpectrumPanelBound.lean), [uniform theorem](lean/confidence/SpectrumEnvelope.lean) |
| Find the least extra cost of retaining $j$ columns | [Attainment](lean/confidence/SpectrumAttained.lean), [bounds](lean/confidence/SpectrumBracket.lean), [limits between scales](lean/confidence/SpectrumBetween.lean) |

The paper also derives a description of the transition scales by rational powers. This deduction uses [Tarski–Seidenberg projection](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=27) outside Lean. The uniform approximation and the two displayed transition laws above have direct Lean proofs.

## The sampling ratio at cost one half

Let $H$ have nonempty edges of size at most $r\ge1$. Let $\tau_q(H)$ be the minimum cost of [a family of nonempty tests](avoidance.md), paying $q^{|F|}$ for a test $F$. For $0\lt \varepsilon\lt 1$ and $q\gt 0$, if $\tau_q(H)\ge1/2$ then

$$
q\left(4\log_2 r+2\ln(1/\varepsilon)+30\right)\le p\le1
\quad\Longrightarrow\quad
\Pr(W_p\text{ contains no edge of }H)\le\varepsilon .
$$

The implication is [`Precision.bernoulli`](lean/confidence/ConfidenceProduct.lean). The threshold uses two different logarithm bases. The coefficient $2$ multiplies the **natural** logarithm. In base two it would be $2\ln 2$.

**Which part is optimal?** Fix a rank bound $r\ge1$. No constant $0\le c\lt 2$ and no fixed nonnegative additive term $a$, even one depending on $r$, suffice in $p=q(a+c\ln(1/\varepsilon))$. [`Precision.sharp`](lean/confidence/ConfidenceSharp.lean) allows arbitrarily small error and even enforces strict cost greater than one half. This example has rank one, which is permitted by the upper bound on rank. The result leaves the best rank coefficient and additive term open.

The lower example is elementary. Take $n$ singleton edges and $q=T/n$ with $T\gt 1/2$ close enough to $1/2$ that $cT\lt 1$. At $p=qt$ the avoidance probability is $(1-Tt/n)^n$, approaching $e^{-Tt}$ for fixed $t$. Choose the error first, then $n$ large. The work in the result is the upper estimate for arbitrary families.

### The weighted bound

If $0\le T\le\min(1/2,\tau_w)$ and $r\le2^h$, then for $t\ge0$

$$
Z(t)\le\exp(2h+13-tT).
$$

See the [model](lean/confidence/ConfidenceBudget.lean), [dyadic and real-log estimates](lean/confidence/ConfidenceFinal.lean) and [product formula](lean/confidence/ConfidenceProduct.lean). For $w_v=q$ and $t=p/q$, monotonicity and $1-e^{-p}\le p$ transfer this bound to ordinary sampling.

The proof first uses the derivative of $-\ln Z(t)$ to handle moderate times at a given rank. For longer times, optimize a cover at inflated weights and isolate its singleton vertices $S$. For each $v\in S$, take the edges meeting $S$ exactly at $v$ and remove $v$. A cheap cover of this link would replace the singleton by tests containing $v$ and reduce the original cost. Thus each such link costs at least one at the inflated weights, unless it has an empty edge. On the branch missing $S$, the remaining tests have length at least two and gain a second factor from inflation. A rank reduction with retries makes the accumulated cost logarithmic in the rank.

| Step | Proof |
| --- | --- |
| Estimate a derivative and integrate it | [Slope](lean/confidence/ConfidenceSlope.lean), [speed](lean/confidence/ConfidenceSpeed.lean) |
| Replace a singleton, then split on whether any singleton is hit | [Exclusive links](lean/confidence/ConfidencePrivate.lean), [split](lean/confidence/ConfidenceSplit.lean), [transfer](lean/confidence/ConfidenceBoost.lean) |
| Charge failed reductions and sum the schedule | [Retries](lean/confidence/ConfidenceRetry.lean), [induction](lean/confidence/ConfidenceInduction.lean) |

### A larger cost range and near equality

For $M\ge1$, set $L=8M+\ln(1+t)$ and $B=9h+2L(1+\ln(1+t/(2L)))$. For $0\le T\le\min(M,\tau_w)$ the [relative estimate](lean/confidence/ConfidenceTensor.lean) gives $Z(t)\le\exp[-(t-2B)T]$. When $M+\ln r=o(t)$, choosing $h=\lceil\log_2 r\rceil$ yields a relative loss tending to zero in the exponent. For $M=1$ and $t\ge8B$, [the correction bound](lean/confidence/ConfidenceCorrection.lean) gives

$$
Z(t)\le e^{-t\tau_w}+e^{-t+6B}.
$$

[`Precision.stability`](lean/confidence/ConfidenceStability.lean) describes near equality under additional separation and slack inequalities. It supplies a set of singletons, bounds the price of covering what remains and controls the probability of a mismatch with simply missing those singletons. Inspect the finite hypotheses before passing to a limit. The statement does not classify all equality cases at cost one.

For $h\ge12$, $r\le 2^h$ and $d_h$ as in the [delay estimate](lean/confidence/PeakDelay.lean), the [all-time estimate](lean/confidence/PeakPolynomial.lean) gives $Z(t)\le e^{-t\tau_w}+e^{4d_h-t}$. This additive error suffices for the local estimates in the finite reduction, even though it can dominate the main term at large prices.

## Critical sampling with few light vertices per edge

Call a vertex light if its weight is less than one. Write $M_{r,d}(T,t)$ for the supremum over weighted examples of rank at most $r$, price at least $T$ and at most $d$ light vertices in each edge. This restriction concerns the weighted model. Cloning can change the number of light vertices.

For $1\le d\le r$, $0\lt T\le1$ and $t\gt0$, the [rank reduction](../manuscripts/probability/confidence.pdf#page=73) is exact.

$$
1-M_{r,d}(T,t)=(1-e^{-t})^{r-d}(1-A_d(T,t)).
$$

[Keep the light part](lean/confidence/HeavyNest.lean) of each edge and complete it to size $d$ with a prefix of the same list of unit vertices. For the reverse bound [append a common set](lean/confidence/HeavyNestSpectrum.lean) of $r-d$ unit vertices to every edge of an example of rank at most $d$. The proof uses $T\le1$ when a test consists entirely of new vertices.

Put $t=\ln r+c$. If $e^{-tT}\to x$ with $0\lt T\le1$, then for fixed $d$ the [limit](lean/confidence/HeavyProfile.lean) is

$$
M_{r,d}(T,t)\longrightarrow1-\exp(-e^{-c})(1-x).
$$

In particular, fixed positive $T$ gives $x=0$ and $T=\lambda/t$ gives $x=e^{-\lambda}$ for $\lambda\gt0$. A [uniform error bound](lean/confidence/HeavyWindow.lean) gives the same limit with varying $d$ whenever $t-4d_h\to\infty$ for $h\ge12$, $d\le2^h$ and [delay](lean/confidence/PeakDelay.lean) $d_h=4h+O(1)$. This includes $d=o(r^{(\ln 2)/16})$. At $d=r$ the rank identity is tautological and the unrestricted critical problem remains open.

For one light vertex per edge at most, [Theorem F](../manuscripts/probability/confidence.pdf#page=69) also treats all integer prices. With $Q_r=1-(1-e^{-t})^r$, the [exact maximum](lean/confidence/HeavyExact.lean) is $Q_r^m$ at integer $m\ge0$ and $1-(1-e^{-tT})(1-e^{-t})^{r-1}$ on $0\le T\le1$. At price one, [two light vertices](lean/confidence/HeavyPairExact.lean) per edge still give the maximum $Q_r$.

## Context and limitations

[Park and Pham](https://arxiv.org/abs/2203.17207) proved the expectation-threshold theorem. [Bell, Theorem 3](https://arxiv.org/pdf/2210.03691#page=2) already obtained the optimal order in both parameters. [Tran and Vu, Section 4](https://arxiv.org/pdf/2303.02144#page=5) also give an error-dependent bound and a slightly smaller asymptotic rank coefficient in their regime. An [aiXiv draft](https://aixiv.online/abs/2612.02573) discusses explicit constants. The sharp confidence coefficient concerns the error term at cost one half.

At every positive price and time the [additive delay bound](erasure.md) gives $e^{tT}A_r(T,t)\le\exp(64L_rT)$ for $L_r=2^{58}\max(1,\lceil\log_2 r\rceil)$. This also [bounds the number of optima](lean/delay/DelaySpectrum.lean) $N_r(T)$. The fixed-price results here identify that integer and describe the finite-time transition as the price moves.
