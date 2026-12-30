# Verifying the mathematical results

[Results](README.md) · [Lean index](index.md) · [Papers](../manuscripts/README.md) · [Reference data](checks/verification.json)

Run the commands at the repository root. Use Python 3.10 or later with assertions enabled. The file checks and finite examples need only Python. Recompilation uses Lean and Lake 4.33.1 with the dependencies in the [manifest](../lake-manifest.json). Rebuilding the papers uses Tectonic and Poppler.

## Find a theorem and check the files

~~~sh
python3 research/lookup.py Paper.constants --imports
python3 research/lookup.py EdgeOrders.process --paths
python3 research/lookup.py Delay.power_shift
python3 research/lookup.py Erasure.sharp_regime
python3 research/lookup.py Erasure.full_weight
python3 research/lookup.py WeightedCells.cover_everywhere
python3 research/lookup.py Precision.bernoulli
python3 research/lookup.py Spectrum.exponential
python3 research/lookup.py Spectrum.all_prices
python3 research/lookup.py Spectrum.uniform_second
python3 research/lookup.py Spectrum.critical
python3 research/lookup.py Split.plateau
python3 research/lookup.py Split.exact_time
python3 research/lookup.py DominatingIndependent.order
python3 research/lookup.py Split.gridTest_five
python3 research/lookup.py Split.cofinal_iff
python3 research/lookup.py Split.Failure.cutoff
python3 research/lookup.py Split.graph_double
python3 research/lookup.py Split.graph_profile
python3 research/lookup.py Split.single_check_iff
python3 research/lookup.py Split.anchor_iff
python3 research/lookup.py Split.anchor_card
python3 research/lookup.py Split.keep_iff
python3 research/lookup.py Split.four_vote_gap
python3 research/lookup.py Split.boundary_spectrum
python3 research/lookup.py Split.Failure.trace_depth
python3 research/lookup.py Split.Failure.trace_growth
python3 research/lookup.py Split.Failure.trace_stop
python3 research/lookup.py Split.Failure.trace_budget
python3 research/lookup.py Split.Failure.trace_minimal
python3 research/lookup.py Split.joint_moment
python3 research/lookup.py Split.Failure.joint_tally_minimal
python3 research/lookup.py Split.joint_paid_sub
python3 research/lookup.py Split.joint_sorted
python3 research/lookup.py Split.LightPathFree.spectrum
python3 research/lookup.py Split.Failure.joint_deficit
python3 research/lookup.py Split.joint_edge
python3 research/lookup.py Split.Failure.unpaid_total
python3 research/lookup.py Split.Failure.boundary_max
python3 research/lookup.py Split.Failure.cross_capacity
python3 research/lookup.py Split.Failure.overlap_limit
python3 research/lookup.py Split.trace_below_three
python3 research/lookup.py Split.trace_local_product
python3 research/lookup.py Split.trace_product
python3 research/lookup.py Split.trace_six
python3 research/lookup.py Split.trace_six_full
python3 research/lookup.py Split.trace_six_meet
python3 research/lookup.py Split.trace_six_tally
python3 research/lookup.py Split.trace_delete
python3 research/lookup.py Split.trace_small_cover
python3 research/lookup.py Split.ClawFree.spectrum
python3 research/lookup.py Split.seventeen_residual
python3 research/lookup.py Spectrum.threshold_five
python3 research/lookup.py Split.thirty_three_residual
python3 research/lookup.py Spectrum.graph_floor_eleven_halves
python3 research/lookup.py Split.Family.four_cube
python3 research/lookup.py Split.Failure.exclude_sixteen
python3 research/lookup.py Split.Failure.pool_lower
python3 research/lookup.py Split.row_bounds
python3 research/lookup.py Split.Six.no_near
python3 research/lookup.py Split.Six.no_thirteen
python3 research/lookup.py Split.Six.no_twelve
python3 research/lookup.py Spectrum.direct_test_iff
python3 research/lookup.py Spectrum.plain_six
python3 research/lookup.py Split.cover_family_six
python3 research/lookup.py Split.sharp_six
python3 research/lookup.py Split.Matching.equality
python3 research/lookup.py Spectrum.threshold_six
python3 research/lookup.py Spectrum.graph_floor_six
python3 research/lookup.py Split.Family.twenty_three_separated
python3 research/lookup.py Split.Family.half_sample
python3 research/lookup.py Split.Family.majority
python3 research/lookup.py Split.Failure.exclude_sixty_five
python3 research/lookup.py Split.sixty_five_residual
python3 research/lookup.py Spectrum.graph_floor_twenty_thirds
python3 research/lookup.py Split.first_excess_six
python3 research/lookup.py Spectrum.graph_multiplicity_twenty_thirds
python3 research/lookup.py Spectrum.graph_limit_twenty_thirds
python3 research/lookup.py FaceRows.exterior_bound
python3 research/lookup.py FaceRows.large_side
python3 research/lookup.py Split.first_excess_five_eq
python3 research/lookup.py Split.rareRows.twenty_one
python3 research/lookup.py Split.rareRows.two
python3 research/lookup.py Split.rareRows.tally
python3 research/lookup.py Split.optimum_count
python3 research/lookup.py Split.deficit_of_count
python3 research/lookup.py Heavy.light_sup
python3 research/lookup.py Heavy.window_profile
python3 research/lookup.py Walk.transition
python3 research/lookup.py Traces.Rows.gap
python3 research/lookup.py Soft.Families.sharp
python3 research/lookup.py Window.Binary.optimal
python3 research/lookup.py Dyad.Exact.equality
python3 research/lookup.py Dyad.Exact.Gap.order
python3 research/lookup.py Edit.sharp_stability
python3 research/lookup.py Edit.minimum
python3 research/lookup.py Edit.ordinary_stability
python3 research/lookup.py Design.two_orders
python3 research/lookup.py Persistence.top_profile
python3 research/lookup.py Rounding.rounding
python3 research/lookup.py Transversal.Stability.equality
python3 research/verify.py --check-files
python3 manuscripts/check.py
~~~

The lookup gives a source location for each selected Lean statement. The integrity checks compare file digests, configuration, module imports, recorded axiom lists, paper sources, PDFs and local links. They trust the stored records. To check the proofs themselves, run the replay below.

## Compile and replay the proofs

Use a clean checkout. The first command obtains cached dependencies. The second builds the project modules from source in a temporary directory.

~~~sh
lake exe cache get
lake env python3 research/verify.py --jobs 3 --output ../research-check
~~~

To check one topic, use its [directory name](index.md#directory-map) with `--track`. Each check includes transitive project imports.

~~~sh
lake env python3 research/verify.py --track binary --jobs 2
lake env python3 research/verify.py --track universality --jobs 2
lake env python3 research/verify.py --track erasure --jobs 2
lake env python3 research/verify.py --track delay --jobs 2
lake env python3 research/verify.py --track weightedcells --jobs 2
lake env python3 research/verify.py --track ranktwo --jobs 2
lake env python3 research/verify.py --track persistence --jobs 2
lake env python3 research/verify.py --track rounding --jobs 2
lake env python3 research/verify.py --track implicants --jobs 2
~~~

The research driver maps topic directories to Lean import names. A plain `lake build` at the root builds the fixed-width library. Use the research driver to include the other topics.

## What is checked

The base consists of the fixed-width library. The topics column counts the additional modules under `research/`. The total covers both groups.

| Measure | Base | Topics | Total |
| --- | ---: | ---: | ---: |
| Modules | 242 | 3,269 | 3,511 |
| Declarations | 5,891 | 28,848 | 34,739 |
| Theorems | 3,942 | 23,154 | 27,096 |
| Selected names | 27 | 8,799 | 8,826 |

The [record](checks/verification.json) includes compiler-generated declarations. The [selected names](endpoints.txt) receive separate type and axiom checks. The output directory contains `verification.json` and `statements.txt`.

- **Sources.** The driver checks the [fixed-width inventory](../checks/source-sha256.txt), module digests and configuration. Only external libraries may be prebuilt.
- **Declarations.** The driver rejects locally declared axioms and checks the transitive dependencies of each declaration against `propext`, `Classical.choice` and `Quot.sound`. For each selected name it also runs `#check` and `#print axioms`.
- **Dependencies.** The driver follows proof terms from `one_density_universal`, `EdgeOrders.process` and `EdgeOrders.probability` to `RatioBound.logarithms`. An import alone would only show that the statement was available.
- **Replay.** `LeanChecker.replayFromImports` replays every project module with its imports through the same Lean kernel implementation. Counts, locations, dependencies and axiom sets are compared with the reference.

An explicit hypothesis can remain in the type of a checked theorem. In particular, the [process theorem](lean/universality/OrdersGraph.lean) takes [FactorInput](lean/universality/OrdersFactor.lean) as an argument. See the [mathematical source of this input](universality.md#external-input-and-what-remains-to-prove). A reader must also check the correspondence between the mathematical definitions in a paper and their formal versions.

For [Theorem T](../manuscripts/probability/confidence.pdf#page=143), [SixTests](lean/confidence/SixTests.lean) states the mixed test criterion and the residual bound using finite sets, sums and products. The [exclusion of all four row sizes](lean/confidence/SixExclusion.lean) includes a [finite certificate](lean/confidence/SixTournament.lean) checked in Lean. The [matching construction](lean/confidence/SixMatching.lean) proves sharpness independently of the upper bound.

For [Theorem U](../manuscripts/probability/confidence.pdf#page=172), [SixtyFiveSpectrum](lean/confidence/SixtyFiveSpectrum.lean) gives the strict residual bound for sixty-five optima and the graph spectrum through $20/3$. [SixtyFiveTests](lean/confidence/SixtyFiveTests.lean) gives the attainable subfamily sizes in terms of finite sets and sums, and the ordinary sampling limit for both price conventions.

The separate deduction of rational transition exponents and algebraicity in the [paper](../manuscripts/probability/confidence.pdf#page=176) uses classical projection outside Lean.

## Independent finite checks

~~~sh
python3 research/finite/run.py
~~~

The [finite suite](finite/README.md) recomputes 36 sets of examples and compares the outputs with saved reference values. These tests exercise selected definitions on finite inputs.

## Fixed-width library and DIMACS generator

To check only the fixed-width library and generator, run the standalone driver with Python 3.9 or later, Git and the [pinned Lean toolchain](../lean-toolchain).

~~~sh
python3 verify.py --summary-json ../fixed-width-verification.json
~~~

An offline run can use built dependency checkouts at the locked revisions by adding `--packages /path/to/.lake/packages`. The [standalone record](../checks/lean-verification.json) includes the named statements and module counts.

~~~sh
python3 generator/explicit_dimacs.py --width 2 --columns 3 --prime 5 --blocks 2 > toy.cnf
python3 generator/check-explicit.py --dimacs
~~~

The [generator](../generator/README.md) prints the explicit positive clauses. The [oracle](../generator/check-explicit.py) enumerates 79,541 candidate clauses in three small blocks, with widths 2, 3 and 4. Lean verifies the [predicate, variable numbering and clause count](../explicit/ExplicitClassifier.lean). The Python implementation and its running time require separate checks.

## Rebuild the papers

The catalogue links each PDF to a directory containing `main.tex`. The PDF build uses Tectonic 0.17.0. The comparison uses `pdftotext -layout` from Poppler. The first run may download TeX resources. Add `--offline` when those resources are cached.

~~~sh
python3 manuscripts/check.py --rebuild cnf/sparsification
python3 manuscripts/check.py --rebuild all
~~~

Each build takes place in a temporary directory. Matching extracted text does not guarantee identical typography or figure placement. The [SHA-256 manifest](../manuscripts/SHA256SUMS) identifies the exact sources and PDFs.
