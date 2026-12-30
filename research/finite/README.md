# Independent finite checks

[Proof index](../index.md) · [How to run Lean](../verification.md)

From the repository root, use a standard Python 3.10+ installation with assertions enabled. All tests run locally. They do not read Lean output. For a quick check, run the four-point calculation first.

~~~sh
cd research/finite
python3 run.py --only confidence
python3 run.py --only erasure
python3 run.py --only delay
python3 run.py
~~~

The driver reruns 36 programs and compares their output with the [reference transcripts](expected). The two intensity tests share [`queries.py`](queries.py), so their repeated route counts refer to the same examples.

| Program | What the calculation checks |
| --- | --- |
| [test_folded](test_folded.py) | Direct enumeration vs the [generator](folded.py), local equations and DIMACS formatting on four toy blocks |
| [implicants](implicants.py) | Minimal hitting sets at nonuniform probabilities, prime implicants by truth table, sharp weight, equality, products of gains and two-clause estimates |
| [lifts](lifts.py) | All binary clauses on four coordinates, the two marginal bounds for a section, and whole-packet grouping on a cycle |
| [delay](delay.py) | Shared copies, discounted purchases, conditional availability and the common initial sample |
| [erasure](erasure.py) | Two exposure probabilities, long residuals, weighted query intervals, local prices, the rank recurrence and a nine-leaf star |
| [confidence](confidence.py) | All 167 antichains without an empty edge on four points and 81 weight profiles, including every optimal cover at the rescaled weights |
| [spectrum](spectrum.py) | Minimum test costs and simultaneous optimal vertex covers on five vertices, row compression, a two-event lower bound, moving examples, the first shared point at ranks 3 to 6, nine-cover inequalities, graph equality, light vertices, rank reduction and domination thresholds |
| [omit](omit.py) | Mixed prices and omission frequencies on four vertices, tests on the Petersen graph and a four-cover example separating individual and averaged cuts |
| [jointrace](jointrace.py) | Trace capacities, joint counting across references, disjoint binary completions and the six-symbol example in Section G8 |
| [traceslack](traceslack.py) | Overlap and spare capacity, omission multiplicities, claws and the seven-symbol example in Sections H5–H12 |
| [seventeen](seventeen.py) | Local counts for the seventeen-cover bound, including the seven-label marks and the six-vertex graph classification |
| [fourcube](fourcube.py) | Missing words in the four-cube, disjoint tests, the second moment bound and local six- and seven-point constraints |
| [correction](correction.py) | Residual switching identities at unequal sampling probabilities and every discounted optimum for three singleton discounts |
| [universality](universality.py) | Hosts on up to seven vertices, target types, exceptional vertices, and an exact recurrence over edge orders |
| [restriction](restriction.py) | Exact price identities for small cloned systems |
| [centers](centers.py) | Joint exponential moments, optimal covers on small center families and a finite separation from the one-edge price |
| [transport](transport.py) | Minimal differences and their transport on four points |
| [stretch](stretch.py) | Variable-length decoding on five points |
| [traces](traces.py) | Star costs, pivotal deletions, shallow traces and the exact polynomial on an odd-sized set |
| [crossing](crossing.py) | Legal tests and crossing witnesses on four and five points |
| [formulas](formulas.py) | Projection of covers to repeated variables, followed by examples with structured neighbourhoods |
| [twotime](twotime.py) | Two sampling intensities and the fingerprint decoder |
| [persistence](persistence.py) | Independent deletions, weighted corrections, matroid augmentation, linear hypergraphs and equality for fixed vertex parameters |
| [rounding](rounding.py) | Merging colors, the inverse sample map, exact second-round prices, complete families, 269,192 fractional event comparisons and four word examples |
| [codegrees](codegrees.py) | Shortest witnesses with all ties, a reduced array with 17 edges and the exact pointwise test after coloring on four vertices |
| [degree](degree.py) | Weighted packing inequalities on five points, payment for dense restrictions and one fingerprint across two constraints |
| [intervals](intervals.py) | Exact cells, the worst induced restriction on five points and a single decoder for all ordered pairs of nonempty downsets on four points |
| [optimal](optimal.py) | Maximization over downsets, local changes, inherited bounds and the score decoder |
| [barrier](barrier.py) | An exact six-point downset calculation, numerical estimates at larger scales and 108,455 finite schedule transitions |
| [quota](quota.py) | Critical differences, suffix bounds and lifting tests from classes to vertices |
| [core_cases](core_cases.py) | All 7,580 nonempty downsets on five labelled vertices, two-intensity comparisons and link costs for four choices of time |
| [multiplicity](multiplicity.py) | Every nonempty signed 2-CNF relation on four variables, exact covers and partitions for 41 positive inputs, and concrete product constructions on up to twelve variables |
| [stars](stars.py) | All 65,536 subsets of the four-cube, star products at every positive saving, and the 382-piece partition on twenty variables |
| [ranktwo](ranktwo.py) | Integral price, equality components, edit costs and a walk estimate on weighted graphs, plus the occupied-set inequality on all four-point downsets |
| [dyad](dyad.py) | Weighted simple graphs on four and five points, exact test prices, the derivative identity and a finite-intensity comparison |
| [transport_pairs](transport_pairs.py) | All 512 incidence matrices of size 3 by 3, 51,200 weighted instances, maximum flows, avoidance bounds and the six-cycle identity |

## How to read the examples

The [pair calculation](expected/codegrees.txt) checks the two charges in Sections 35–36 on 643 configurations, including a point with 36 disjoint petals. The small array uses just the labels touched by copies plus one extra point. Its largest mass satisfying the neighbor bound is $23/32$. On four points the script tests all 10,256 hypergraphs of pair codegree at most two, including those with nonminimal edges. It recomputes each star price by integral minimization at $q=1/384$.

The [random restriction calculation](expected/centers.txt) compares the same price on two families. It encloses the mean of a minimum by summing its tail probabilities with integer rounding in both directions. At reciprocal price $3/5$, the single edge passes while the family in [Section 9](../../manuscripts/containers/restriction.pdf#page=10) fails. The derivation uses the entire finite probability law.

At $n=5$, $\Delta=2$ with no omissions, the [transcript](expected/universality.txt) gives 206 universal hosts among 1,024 graphs. For the criterion of at most one vertex outside all triangles there are 200 false positives and 60 false negatives. The first times agree on exactly $1/28$ of edge orderings. The process theorem is asymptotic.

The [edge-count test](expected/degree.txt) uses $q=1/4$. It recomputes the optimum on every restriction of each final interval. Asking for the whole input on a dense set must eliminate enough of its original long edges to pay for the new points in the fingerprint. On four vertices, if both constraints charge the same lost edge, only the larger of the two charges is available. The two independent packing checks use uniform weights and weights proportional to $2^{-|E|}$, each normalized at the busiest vertex.

The [interval test](expected/intervals.txt) uses integer odds and reciprocal integer thresholds. It raises both sides of the exponential comparison to a common power, so equality is tested exactly. In the two-family test, the next step uses the first constraint that fails in the current interval. A positive stage adds at least one new point to the fingerprint. Each local cover price at $q=1/4$ is computed by minimizing over nonempty subsets of one uncovered edge.

The [weighted transcript](expected/confidence.txt) includes 15,111 optimal covers and 1,317 family/weight instances with ties. The calculation checks private links and residual costs under rescaling. It does not test all possible weight vectors or the high-confidence limit.

The [discount transcript](expected/correction.txt) covers 80,160 identities indexed by a candidate test, an input family, a weight profile and a product law. The separate replacement checks include all ties at discounts $0$, $1/3$ and $3/4$.

The [multiplicity transcript](expected/multiplicity.txt) counts labelled graphs without isolated vertices. A strict reduction uses fewer clauses per piece than the input. Within each pair of numbers the first minimum allows overlap, and the second requires a partition. Zero denotes impossibility. The twelve-variable run only verifies the displayed constructions. It does not enumerate all signed formulas on twelve variables.

The [second width-two test](expected/stars.txt) compares the Hall condition to direct representability. First, compute disjoint covers from all signed relations at budget three. Second, count unions of two such covers by subset inversion. All remaining targets have a point missed by every sound piece, even with unbounded load. On twenty variables the program checks the given boxes by packed truth tables. The [Lean checker for the boxes](../lean/multiplicity/TilingCertificate.lean) uses a recursive partition test independent of the Python calculation.

**Additive time loss.** The [replication checks](expected/delay.txt) compute the original and replicated cover prices independently for every split of four vertices. They also evaluate the change in the 96th power of the conditional avoidance probability after every prefix, including illegal prefixes. Raising both sides to a common integer power avoids floating point comparisons. The times in this test are much smaller than the sufficient time in the [general theorem](../../manuscripts/containers/logarithmic.pdf#page=1). The computations concern only these examples.

**Two exposures and weighted containers.** The [switch and query checks](expected/erasure.txt) enumerate the input and output records of the [logarithmic proof](../../manuscripts/containers/logarithmic.pdf#page=16), then follow the weighted decoder on single systems and triples. They recompute all covers on each restriction. Integer odds allow comparisons of logarithmic quantities by rational powers. One scale is below the sufficient threshold and only tests the listed examples. The star checks why conditioning on independence alone cannot guarantee the insertion bound.

**Simultaneous optima.** The [spectrum transcript](expected/spectrum.txt) uses one representative per orbit of rank-at-most-two and rank-at-most-three antichains on five vertices. For each representative it tries all $3^5$ assignments of weights $1/2,1,3/2$. Whenever there is an optimal vertex cover, the script compresses all of them simultaneously and recomputes the minimum cost allowing every test. For each rank from 3 to 6 it checks 67 choices of price and time by summing all sample probabilities and by conditioning on the number of absent unit-weight vertices. The two exact rational values must agree. For the larger tables at ranks 5 and 6, a projected subfamily gives a matching lower certificate for the column costs. The script also sums the charge at the first shared point over all orders for 1,080 private and shared weight profiles.

**Seventeen graph optima.** The [local counts](expected/seventeen.txt) check the seven-point table, the losses on eight points and the neighbor tests in [Sections I6–I9](../../manuscripts/probability/confidence.pdf#page=117). On six points the program checks the twelve endpoint tests and finds ten labelled triangle-free graphs with at least nine edges, all isomorphic to the complete bipartite graph with parts of size three. The [Lean proof](../lean/confidence/SeventeenSpectrum.lean) supplies the reduction from arbitrary positive real weights.

**Thirty-three graph optima.** The [cube calculation](expected/fourcube.txt) checks the joint charge bounds of [Section J11](../../manuscripts/probability/confidence.pdf#page=142) with rational arithmetic. It tests 81 markings on each of sixteen and fifteen labels, 945 cases at each distance between two missing words and the choices for the [last test](../../manuscripts/probability/confidence.pdf#page=156). On all 560 triples of missing words it checks both fractional weights and an [integral choice of eight tests](../../manuscripts/probability/confidence.pdf#page=159). It also checks the numerical contradiction in the second moment bound, the seven-point charges, the 100 labelled six-point graphs satisfying the local degree and triangle conditions and all $6^6$ six-site witness choices. The [Lean proof](../lean/confidence/SixSpectrum.lean) establishes the weighted inequalities for arbitrary positive real weights.

**Exchange neighborhoods.** The [finite calculations](expected/traceslack.txt) test the hypotheses of [Theorems M and N](../../manuscripts/probability/confidence.pdf#page=106) on weighted six-vertex graphs, two disjoint four-cliques and the nine-cell array. On a unit four-clique plus a disjoint unit edge, the [overlap calculation](../../manuscripts/probability/confidence.pdf#page=105) covers 1,024 choices of a subfamily, a reference and a nonsingleton class. The product bound is tight 64 times with both spare capacity and a partner. The calculations also enumerate all $2^{21}$ unbought sets on the pairs of seven symbols joined by disjointness. At weight $4/15$ the seven star complements attain the mixed price four. At $1/4$ the same exchange neighborhoods still meet the unit lower bound, but the mixed price $59/16$ beats the least vertex cover weight $15/4$. Neither case is a counterexample.

**Joint trace counts.** The [trace check](expected/jointrace.txt) takes all 34 unlabelled five-vertex graphs with all assignments from $\lbrace 1/2,1,3/2\rbrace$, and all 156 unlabelled six-vertex graphs with weights in $\lbrace 1/2,1\rbrace$. For each system it computes the exact mixed price and considers every subfamily with at least two pure optima. The [sum of capacities](../confidence.md#summing-the-trace-classes) holds in all 43,066 choices of a subfamily and a reference, with equality in 16,870. The script also checks the counting identity for every group size, the disjointness of binary completions and a seven-vertex example with two marked paths sharing an edge. On the fifteen pairs of six symbols it enumerates all 32,768 unbought sets. All six references in the full family fail both local criteria there. Two weightings of the [nine-cell graph](../../manuscripts/probability/confidence.pdf#page=99) have the same price $40/7$ and six optimal covers. All six references pass the binary word criterion for diagonal weights and all six fail it for uniform weights.

**Mixed test prices.** The [omission check](expected/omit.txt) enumerates all choices of edges and compulsory vertices on four labeled vertices. Across two weight grids it checks 345,088 systems, 367,359 nonempty families of simultaneous optima and 463,083 cuts. On the ten pairs of five symbols with disjoint pairs adjacent, vertex weight $1/2$ gives minimum vertex price $3$ and mixed price $11/4$. At $2/3$ the two prices agree. On the singletons and pairs of four symbols, a [four-cover test](../confidence.md#mixed-tests-and-optimal-vertex-covers) beats the minimum vertex price despite all 384 two-cover exchange cuts and all 3,460 instances of the second averaged inequality of Section F3. The script uses integer arithmetic after scaling.

**Graph intervals and equality.** The same [calculation](spectrum.py) compares three criteria in 6,147 cases with integer price. They count minimum vertex covers, inspect each graph component and evaluate the exact probability at $t=2\ln 2$. It also checks the proof on 1,984 weighted set systems on four labels, including unequal column costs, and tests the matching examples at 153 parameter choices through price $76/9$. The same supports give 183,144 tests of the trace bound and 40,824 nonempty cyclic intersections. See [Theorem E](../../manuscripts/probability/confidence.pdf#page=32).

**Common intersections.** Across the same four-label systems, [spectrum.py](spectrum.py) calculates the intersection and the varying points directly from the sets. It checks the [joint exponent](../../manuscripts/probability/domination.pdf#page=16) on 29,760 nonempty restrictions and its change on 80,740 further restrictions to an omission pattern. These examples test the inequalities used in the cutoff proof.

**Independent sets.** Direct enumeration on all 33,868 labelled simple graphs on zero through six vertices tests [the two bounds](../domination.md). For $1\le k\le N$ and $0\le d\le N$ it compares the count to $2^{\lfloor d/k\rfloor}$ in 1,408,366 cases. At $k=6$ this is a small-instance check only. For the order bound, raising to the power $k$ keeps the calculation integral.

**Light vertices.** In the five-vertex systems, [the same script](spectrum.py) uses $t=2\ln2$ to test the one-light power bound in 34,736 cases and the sharper fractional bound in 4,028. It checks the power bound for at most two light vertices per edge at prices through one in 9,641 cases. For each admissible smaller positive rank, the script builds the [nested projections](../lean/confidence/HeavyNest.lean) directly. All 75,597 comparisons check both the projected cost and the probability inequality using rational arithmetic.

**Nine graph optima.** For each of eight inequalities in Sections 23.2–23.4 of the [paper](../../manuscripts/probability/confidence.pdf#page=28), the script tests the coefficient of every compatible subset of nine labels. It then checks the exclusions under relabeling, including 2,048 and 16 refinements for the two rules with extra cases. With one four-set it examines all 1,024 triple families on the other five labels. With two disjoint four-sets it examines all 4,096 pairs of graphs through the remaining label. The [formal proof](../lean/confidence/NineIndex.lean) uses the structure of paths, stars and matchings instead of this last enumeration.

**Rank two.** The [all-graphs calculation](expected/ranktwo.txt) checks the sharp bound and both directions of the equality classification for 510,976 labelled weighted systems at two times. On four points it includes every subset of forbidden singleton sites alongside every graph. On five points it tests pairs only. For graphs without singleton edges it also counts common neighbours and ordered walks that fail to close, including repeated vertices. A separate test makes 10,688 comparisons for arbitrary site sets in nonempty four-point downsets.

The stability check enumerates all 82,944 four-site systems with weights in $\lbrace 1/2,1,3/2\rbrace$, allowing singleton edges. It compares recursive edits with direct minimization over surviving sites and disjoint target blocks. At $t=2\ln 2$ it tests both bounds by integer powers. The numerical constants in this test apply only to this grid.

The [same instances](expected/ranktwo.txt) test [stability from counts](../../manuscripts/probability/confidence.pdf#page=75). With $T$ the minimum test price, $n$ counts the vertex covers of weight $T$. The script compares $n^{288}$ with $2^{72(4T)-4\rho}$ by integer arithmetic. In 3,034 cases $n=0$. Equality holds in 177 cases, including 96 at positive price. On this grid these are exactly the instances with zero edit cost.

The [derivative calculation](expected/dyad.txt) uses one representative of each unlabelled simple graph and tries every assignment of the listed weights on that representative. It uses integer arithmetic throughout. The [bipartite calculation](expected/transport_pairs.txt) compares an augmenting-path algorithm with direct enumeration of all sets of singleton purchases. It checks exact powers for both the total flow and individual column loads. See [the rank-two note](../rank-two.md).

**Persistent remainders.** The [exact calculation](expected/persistence.txt) forms minimal differences at both observations and computes the correction independently from cores and exchanges. It tests all families of minimal nonempty edges on three and four points and all simple graphs on five points, including unequal parameters and ties. It also checks redundant edges and a family with two edges meeting in one point. See the [extremal theorem](../persistence.md).

**Weighted prime implicants.** The [certificate check](expected/implicants.txt) tests every antichain on four points with two probability vectors and greedy choices of feasible weights. It evaluates all subfamilies of the minimal hitting sets for each choice. It also tests every formula of at most four clauses on three variables and at most two clauses on four variables. The 24,176 formulas include unsatisfiable inputs. For the signed check, it computes prime implicants by considering every completion of a partial assignment, independently of the minimal hitting set calculation. See the [weight and equality theorem](../implicants.md).

**Projected binary pieces.** The [lift check](expected/lifts.txt) tests all 3,600 possible supports on four coordinates with both single-zero events nonempty and the joint zero forbidden. It removes the positive pair and intersects every remaining common clause of width at most two. It also checks both types of prescribed coordinates at every maximizer of score above one in 624 small lift tables. A separate calculation checks all 65,536 trigger sets on a cycle of packets. These small sets test the logic of the argument. The numerical hypotheses for the large folded construction are much stronger.

Most programs use integers or fractions. The large instances in [the method test](expected/barrier.txt) include decimal calculations. Finite enumeration and numerical estimates cannot prove the asymptotic statements. The Python programs themselves have no end-to-end Lean proof.
