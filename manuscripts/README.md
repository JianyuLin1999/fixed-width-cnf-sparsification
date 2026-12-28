# Papers and proofs

[Overview](../README.md) · [中文](../research/STATUS.zh-CN.md) · [Mathematical statements](../research/README.md) · [Lean index](../research/index.md)

Each title opens a PDF. Follow the links below it for the TeX source, hypotheses and a corresponding Lean statement.

[CNF sparsification](#cnf-sparsification) · [Projection and typical inputs](#projection-and-typical-inputs) · [Random graphs and containment probabilities](#random-graphs-and-containment-probabilities) · [Integral covers and containers](#integral-covers-and-containers)

## CNF sparsification

### [Exact CNF Sparsification at Fixed and Growing Width](cnf/sparsification.pdf)

Sharp constants for exact covers at width two, including projections with a bound on auxiliary bits. Explicit hard inputs for every fixed width and an obstruction to a uniform budget.

[TeX](cnf/sparsification/main.tex) · [Details](../research/cnf.md) · Lean [`Paper.constants`](../research/lean/binary/PrintedLimits.lean) · [`Lift.constants`](../research/lean/binary/LiftLimits.lean)

### [Prime Implicants and the Measure of a Signed CNF](cnf/implicants.pdf)

At width $k$, the largest base for an exponential weight on all prime implicants against the satisfying fraction is $(1-2^{-k})/k$. In the satisfiable case equality characterizes full clauses on disjoint variables. Two-sided estimates distinguish the cost of same-sign and opposite-sign overlaps.

[TeX](cnf/implicants/main.tex) · [Details](../research/implicants.md) · Lean [`Transversal.Stability.equality`](../research/lean/implicants/BlockEquality.lean) and [`Transversal.Stability.pair_sharp`](../research/lean/implicants/BlockPairSharp.lean)

### [Clause Savings and Overlap in Exact Covers by Binary CNFs](cnf/multiplicity.pdf)

A criterion for saving one clause, a multiplicity exponent for clique products and bounds for disjoint partitions.

[TeX](cnf/multiplicity/main.tex) · [Details](../research/partition.md) · Lean [`Stars.test_all`](../research/lean/multiplicity/BistarCriterion.lean)


## Projection and typical inputs

### [Robust Sparsification of Fixed-Width CNFs](models/projection.pdf)

Worst-case clause and dictionary bounds with existential variables and error measured by symmetric difference.

[TeX](models/projection/main.tex) · [Details](../research/representations.md) · Lean [`Robust.all_scales`](../research/lean/projection/LinkedSharp.lean)

### [Sharp Costs for Unions of Typical CNF Solution Sets](models/typical.pdf)

Optimal dictionary sizes for random positive inputs. Exact and approximate unions can have different leading costs.

[TeX](models/typical/main.tex) · [Details](../research/representations.md) · Lean [`Typical.Profile.sharp_profile`](../research/lean/typical/ProfileLaw.lean)

### [Sharp Auxiliary Budgets for Typical Positive CNFs](models/auxiliary.pdf)

One exact projected piece. At width two, requiring unique witnesses can force the full input clause count.

[TeX](models/auxiliary/main.tex) · [Details](../research/representations.md) · Lean [`entropy_match`](../research/lean/typical/EntropyMatch.lean)

### [Counting Logarithmic Cliques after Adversarial Deletions](models/cliques.pdf)

How many cliques survive when the adversary observes a random graph before deleting edges.

[TeX](models/cliques/main.tex) · [Details](../research/representations.md) · Lean [`Survival.sharp_deletion`](../research/lean/typical/SharpDeletion.lean)


## Random graphs and containment probabilities

### [The Hitting Time of Bounded-Degree Universality](probability/universality.pdf)

A simultaneous criterion at every step with bounded omissions. The process and critical window assume the clique-factor hitting theorem.

[TeX](probability/universality/main.tex) · [Details](../research/universality.md) · Lean [`EdgeOrders.process`](../research/lean/universality/OrdersGraph.lean)

### [The High-Confidence Spectrum of Hypergraph Containment](probability/confidence.pdf)

The integer leading coefficient at every fixed price, a uniform finite optimization for moving prices and two explicit transition laws. For graphs, [Theorem E](probability/confidence.pdf#page=32) gives an interval of length four ninths after every integer and classifies equality. [Theorem H](probability/confidence.pdf#page=40) proves exact doubling of the leading coefficient on adding one to any price at least $137$. [Theorem I](probability/confidence.pdf#page=75) bounds the distance to unit bipartite blocks from the number of optimal vertex covers. [Theorem J](probability/confidence.pdf#page=80) proves the integer spectrum on several graph classes. [Theorem K](probability/confidence.pdf#page=88) bounds the depth of trace partitions in a focused obstruction. [Section F11](probability/confidence.pdf#page=90) bounds the size of each first part. [Theorem L](probability/confidence.pdf#page=91) gives the integer spectrum under weighted path and neighborhood conditions by summing over trace classes. [Theorem M](probability/confidence.pdf#page=106) includes claw-free graphs and graphs with a vertex cover of size at most seven. [Theorem O](probability/confidence.pdf#page=112) proves that seventeen distinct optimal vertex covers have residual price at least five. [Theorem P](probability/confidence.pdf#page=129) shows that thirty-three require strictly more than $11/2$. [Theorem Q](probability/confidence.pdf#page=132) reduces a possible failure below six to a largest omission set of size twelve through fifteen. [Theorem T](probability/confidence.pdf#page=161) excludes all four sizes, giving a sharp lower bound of six. The formula $N_2(T)=2^{\lfloor T\rfloor}$ holds through $58/9$. The first open interval is $58/9\lt T\lt7$. Theorems P and Q and the [cube size bound](probability/confidence.pdf#page=167) in Section N7 have Lean proofs. The complete proof of Theorem T also uses arguments outside Lean. For prices up to one, [Theorem G](probability/confidence.pdf#page=73) reduces the rank to the number of light vertices allowed in each edge. At cost one half, the natural logarithm of inverse failure probability has optimal coefficient two in the sampling ratio.

[TeX](probability/confidence/main.tex) · [Details](../research/confidence.md) · Lean [`Spectrum.all_prices`](../research/lean/confidence/SpectrumEnvelope.lean)

### [Counting Independent Sets with a Domination Threshold](probability/domination.pdf)

A graph on $N$ vertices has at most $1.79^{N/k}$ independent sets that give every outside vertex at least $k$ neighbors inside. With at most $d$ outside vertices, the exact maximum over all graphs is $2^{\lfloor d/k\rfloor}$ for $1\le k\le5$. The complement bound for each fixed $k$ reduces to a finite problem. [Theorem 3](probability/domination.pdf#page=17) bounds the levels needed for real weights independently of the denominator.

[TeX](probability/domination/main.tex) · [Details](../research/domination.md) · Lean [`DominatingIndependent.order`](../research/lean/confidence/SplitDominating.lean) · [`Split.gridTest_five`](../research/lean/confidence/SplitFifthBound.lean) · [`Split.cofinal_iff`](../research/lean/confidence/SplitUniversal.lean) · [`Split.Failure.cutoff`](../research/lean/confidence/SplitCapBound.lean)

### [Sharp Avoidance Bounds for Graphs at a Given Cover Price](probability/rank-two.pdf)

A sharp inequality at every positive time for arbitrary weighted graphs, the order of the deficit between integer prices, and a [two-sided stability theorem](probability/rank-two.pdf#page=24) in terms of vertex and edge edits. The optimal lower coefficient has order $t^6$ by [Theorem D](probability/rank-two.pdf#page=35) as $t$ tends to zero. The sharp avoidance multiplier in the density formulation is determined on [page 23](probability/rank-two.pdf#page=23).

[TeX](probability/rank-two/main.tex) · [Details](../research/rank-two.md) · Lean [`Exact.weighted`](../research/lean/ranktwo/EdgeWeighted.lean) · [`Exact.equality`](../research/lean/ranktwo/EdgeEquality.lean) · [`Exact.integer`](../research/lean/ranktwo/EdgeExact.lean) · [`Gap.order`](../research/lean/ranktwo/BendWorst.lean) · [`Edit.sharp_stability`](../research/lean/ranktwo/RepairStability.lean)


## Integral covers and containers

### [Logarithmic hypergraph containers and the full avoidance exponent](containers/logarithmic.pdf)

At cover price $T\gt0$ the probability of missing every edge is at most $e^{-x}$ after sampling time $x/T+O(\ln r)$ for rank $r\ge2$. The [least time loss](containers/logarithmic.pdf#page=39) has order $\min(t,\ln r)$. This gives both conjectures of Campos and Cheng and the order of the divisor in Campos and Samotij's Question 7.1. [Theorem 5](containers/logarithmic.pdf#page=4) gives one fingerprint for an arbitrary collection of weighted systems.

[TeX](containers/logarithmic/main.tex) · [Details](../research/erasure.md) · Lean [`Delay.power_shift`](../research/lean/delay/DelayPower.lean) · [`Erasure.sharp_regime`](../research/lean/erasure/LogRankCriterion.lean) · [`WeightedCells.cover_everywhere`](../research/lean/weightedcells/FlexSimultaneous.lean)

### [Integral Covers, Containers and Exponential Avoidance](containers/bounds.pdf)

Exponential avoidance, a fixed-rank equivalence and one fingerprint for local cover constraints. Theorems 3–6 link the two conjectures. [Theorems 7–9](containers/bounds.pdf#page=26) give bounds in terms of the maximum degree or the total number of long edges. [Theorem 10](containers/bounds.pdf#page=34) reduces the untruncated inequality at fixed rank to a sparse uniform class. [Theorem 11](containers/bounds.pdf#page=36) gives constant multipliers at bounded pair codegree. [Theorem 12](containers/bounds.pdf#page=42) determines the cost of fractional combinations of pointwise trace tests up to an additive constant at fixed small price and pair codegree two.

[TeX](containers/bounds/main.tex) · [Details](../research/avoidance.md) · Lean [`RatioBound.clipped`](../research/lean/avoidance/RatioTail.lean) · [`Degree.tail`](../research/lean/degree/DegreeTail.lean) · [`Degree.few_maps`](../research/lean/degree/DegreeAllowance.lean) · [`Hub.equivalent`](../research/lean/degree/HubEquivalent.lean) · [`Soft.avoidance`](../research/lean/degree/SoftResults.lean) · [`Soft.Families.sharp`](../research/lean/degree/SoftOrder.lean)

### [The Cost of Averaging Individual Differences in a Rank Reduction](containers/barrier.pdf)

A refined schedule and an obstruction to one way of charging residual edges.

[TeX](containers/barrier/main.tex) · [Details](../research/avoidance.md) · Lean [`Barrier.repeated`](../research/lean/methods/BarrierStatement.lean)

### [Local and Mean Bounds in One Downset](containers/selection.pdf)

An unconditional selection lemma. A transfer to general bounds assumes an additional estimate for links.

[TeX](containers/selection/main.tex) · [Details](../research/regular.md) · Lean [`Regular.selection`](../research/lean/regular/CoreStatement.lean)

### [Exact Hypergraph Containers, Integral Covers and the Probability of Independence](containers/structure.pdf)

Exact cells, insertion tests, structural bounds and counterexamples to candidate proof steps.

[TeX](containers/structure/main.tex) · [Details](../research/avoidance.md) · Lean [`exact_containers`](../research/lean/containers/ExactContainers.lean)

### [Persistent Remainders and Matroid Exchange](containers/persistence.pdf)

Minimal remainders that persist after independent deletions have total weight bounded by the weighted boundary. The cubic coefficient of the loss counts one-for-two exchanges and vanishes exactly for matroids. At fixed positive parameters, the spanning stars that maximize the ratio to the cubic term admit an explicit description.

[TeX](containers/persistence/main.tex) · [Details](../research/persistence.md) · Lean [`Persistence.top_profile`](../research/lean/persistence/KeepProfile.lean) and [`Persistence.homogeneous_iff`](../research/lean/persistence/KeepHomogeneous.lean)

### [Rounding Fractional Covers at the Original Prices](containers/rounding.pdf)

At arbitrary nonnegative vertex prices, an integral cover of targets of size at most $r$ costs at most $O(r\ln(2k))$ times a fractional cover supported on tests of size at most $k$. A merging argument counts minimal sets by total weight. Complete families require a factor approaching $r$. For fractional comparisons of negative log avoidance probabilities, the optimal factor is exactly $r$.

[TeX](containers/rounding/main.tex) · [Details](../research/rounding.md) · Lean [`Rounding.rounding`](../research/lean/rounding/RoundUnit.lean)

### [Integral Covers after a Random Restriction](containers/restriction.pdf)

After independent half sampling of rows of clones, the uniform reciprocal price has a continuous limit where the one-edge limit is a staircase. At the onset of empty rows the required prices differ by a factor of order $\ln m$ for $m$ clones per row.

[TeX](containers/restriction/main.tex) · [Details](../research/restriction.md) · Lean [`Walk.moment`](../research/lean/methods/WalkMoment.lean) · [`Walk.transition`](../research/lean/methods/WalkTransition.lean) · [`Walk.critical_interval`](../research/lean/methods/WalkBoundary.lean)

### [Integral Covers and Avoidance from Local Traces](containers/crossings.pdf)

A linear bound on the number of two-point traces inside each edge gives avoidance and fingerprint bounds at arbitrary rank. When the traces are laminar the multipliers are $4$ and $16$. Uniform examples separate laminarity from bounded degeneracy of the crossing graphs.

[TeX](containers/crossings/main.tex) · [Details](../research/avoidance.md) · Lean [`Traces.avoidance`](../research/lean/structure/ShallowBounds.lean) · [`Laminar.fingerprints`](../research/lean/structure/ShallowLaminarMaps.lean) · [`Rows.gap`](../research/lean/structure/ShallowGap.lean)

### [Exponential Avoidance for Formulas with Repeated Variables](containers/repetitions.pdf)

Logarithmic multipliers under bounded multiplicity and a simple-witness hypothesis.

[TeX](containers/repetitions/main.tex) · [Details](../research/avoidance.md) · Lean [`Reused.price`](../research/lean/structure/ReuseTail.lean)

### [Avoidance and Containers for Interchangeable Vertices](containers/quotas.pdf)

The bounds depend on how many symmetry classes one edge can meet.

[TeX](containers/quotas/main.tex) · [Details](../research/avoidance.md) · Lean [`Routing.Profile.maps`](../research/lean/weights/QuotaMaps.lean)


## Attribution and scope

These papers are preprints. The [proof guide](../research/verification.md) distinguishes formal statements, explicit mathematical hypotheses and finite computations. See [rebuilding the papers](../research/verification.md#rebuild-the-papers) to reproduce the PDFs.

The CNF paper credits its fixed-width source. AI tools contributed to mathematical exploration, formalization and writing. The [software notices](../research/NOTICE) apply to the code. The software license does not grant rights in the papers or figures. Cited works retain their own terms.
