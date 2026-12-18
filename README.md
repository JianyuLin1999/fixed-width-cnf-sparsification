# Explicit hard instances for fixed-width CNF sparsification

[中文研究进展](research/STATUS.zh-CN.md) · [Manuscripts and TeX](manuscripts/README.md) · [Lean index](research/index.md) · [Verification](research/verification.md) · [v1.2.0 release](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0)

Lean 4 proof companion and deterministic clause generator for *Explicit Hard Instances for Exact Sparsification of Fixed-Width CNFs*, by Jianyu Lin (Isoplex Intelligence). Version [v1.0.1](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.0.1) preserves the earlier proof using a sampled hard block.

## Reading guide

| Question | Where the result stands | Working manuscripts |
| --- | --- | --- |
| [How sparse can each piece be?](research/cnf.md) | Sharp leading coefficients $1/8$ for clauses per variable and $1$ for peak literal occurrence at width two. A separate obstruction applies at growing width. | [40 · Sparsification](manuscripts/cnf/sparsification.pdf) |
| [How often must a solution occur?](research/multiplicity.md) | A load exponent for a block family and a [partition criterion](research/partition.md) for saving one clause. No cap on the number of pieces. | [111b · Multiplicity](manuscripts/cnf/multiplicity.pdf) |
| [When does a random graph contain every bounded-degree target?](research/universality.md) | A hitting-time criterion with bounded omissions and a critical window. The process uses the published clique-factor theorem as an explicit input. | [81b · Universality](manuscripts/probability/universality.pdf) |
| [What follows from integral cover cost?](research/avoidance.md) | Partial results on logarithmic avoidance and fingerprint bounds. See the [scope and external announcement](research/avoidance.md#open-range). | [101 · Bounds](manuscripts/containers/bounds.pdf) and [103 · Method limits](manuscripts/containers/barrier.pdf) |
| [How much sampling gives high confidence?](research/confidence.md) | Sharp coefficient of $\ln(1/\varepsilon)$ at cost at least $1/2$. A separate [rank-two estimate](research/rank-two.md) covers unbounded cost. | [107 · Confidence](manuscripts/probability/confidence.pdf) and [113 · Rank two](manuscripts/probability/rank-two.pdf) |
| [What changes with projection or random inputs?](research/representations.md) | Model-specific results for witnesses, symmetric error, dictionary size and adaptive deletions. | [Projection and typical inputs](manuscripts/README.md#projection-and-typical-inputs) |

The [research guide](research/README.md) separates results, hypotheses and limitations. The [manuscript catalogue](manuscripts/README.md) identifies the current versions and maps earlier draft numbers to them. Each manuscript shares the proofs in this repository. Verification of a formal statement does not establish novelty or independent peer review.

## Quick checks for the current tree

Run from the repository root with Python 3.10 or later. The first two commands check recorded files and links. The third runs [the independent finite suite](research/finite/README.md). To recompile and replay the Lean proofs, follow the [complete instructions](research/verification.md).

~~~sh
python3 manuscripts/check.py
python3 research/verify.py --check-files
python3 research/finite/run.py
~~~

## Original fixed-width result

For every fixed integer k ≥ 2, explicit positive k-CNF blocks over prime fields p > s^k attain the optimal clause-density order (log₂(1/ε)/ε)^(k−1) as ε tends to zero, with explicit polynomial width constant C ≥ (log₂(1/ε) / (3072 k²(k+1) ε))^(k−1). Each output uses the original variables and may contain either sign and clauses spanning blocks; allowing up to ⌊γn⌋ existential auxiliary variables per output shifts ε to ε + γ (so ⌊εn⌋ auxiliary variables per output preserve the optimal order). The union of the outputs must preserve every satisfying assignment. The number of outputs may include a fixed polynomial factor beyond 2^(εn). The construction bounds the fraction of a specified set of solutions covered by one sound piece.

## Checked statements in the release

| Statement | Lean declaration |
| --- | --- |
| Explicit base-two single-output and exact-cover bounds with explicit c_k = 1 / (3072 k²(k+1)(k−1)) over p > s^k | [ExplicitCNF.Scale.explicit_all_real_polyk](explicit/ExplicitScaleFinal.lean) |
| Backward-compatible existential single-output and exact-cover bounds for every sufficiently large real clause budget | [ExplicitCNF.Scale.explicit_all_real](explicit/ExplicitScaleFinal.lean) |
| Quantitative density lower bound with explicit constant a_k = (3072 k²(k+1))^(−(k−1)) and matching Calabro upper bound | [ExplicitCNF.Release.explicit_density_tight_polyk_log2](explicit/ExplicitRelease.lean) |
| Feasibility restricted to powers of the canonical p > s^k blocks, with block-dependent polynomial prefactors | [ExplicitCNF.Release.family_density_lower_polyk](explicit/ExplicitRelease.lean) |
| Exact elimination of existential auxiliary variables and density lower bounds with up to γn or εn auxiliary variables per piece | [ExplicitCNF.Aux.elim_aux_cover, aux_to_same_var](explicit/ExplicitAux.lean) and [ExplicitCNF.Release.aux_family_density_lower_log2, aux_eps_density_lower_log2](explicit/ExplicitRelease.lean) |
| Bound on the fraction passing a local test with signed literals | [ExplicitCNF.Signed.field_signed_sample](explicit/SignedFinal.lean) |
| Edge test, variable numbering, and number of clauses per block for the generator | [ExplicitCNF.holes_iff_dimacs, dimacsIndex_val and dimacsClauseCount](explicit/ExplicitClassifier.lean) |
| Canonical implementation of Calabro's upper estimate | [ExactWidth.Upper.canonical_eq54](UpperCanonical.lean) |
| Optimal density on the elementary grid family | [ExactWidth.GridReview.manuscript_theorem_two](UpperReviewGrid.lean) |

## Reproduce the original release

Use Python 3.9 or later, Git, and Lean/Lake 4.33.1 as pinned in [lean-toolchain](lean-toolchain). Run this command from the project root in a checkout or an extracted release source ZIP. The source ZIP does not need its own Git metadata.

~~~sh
python3 verify.py --summary-json ../fixed-width-verification.json
~~~

The first run downloads the locked third-party dependencies and the mathlib cache. For an offline run with built dependency checkouts at those same revisions, use

~~~sh
python3 verify.py --packages /path/to/.lake/packages --summary-json ../fixed-width-verification.json
~~~

The verifier checks the [source digests](checks/source-sha256.txt), builds all 242 release modules in an empty temporary directory, and audits every declaration. Only prebuilt external dependencies at the pinned revisions may be reused. LeanChecker replays all 242 compiled modules using the Lean 4.33.1 kernel. This is a second pass within the same implementation. The only permitted axioms are propositional extensionality, classical choice and quotient soundness. The [recorded results](checks/lean-verification.json) contain the named endpoints and per-module counts.

## Run the generator separately

~~~sh
python3 generator/explicit_dimacs.py --width 2 --columns 3 --prime 5 --blocks 2 > toy.cnf
python3 generator/check-explicit.py --dimacs
~~~

The verifier runs both versions of the [independent oracle](generator/check-explicit.py), with and without the DIMACS round trip, and checks both saved JSON files. At widths 2, 3 and 4 the tests visit all 79,541 candidate clauses in the three small blocks. These parameters do not satisfy the asymptotic size thresholds. Lean checks the mathematical clause predicate, variable numbering and clause count. The Python implementation and its execution time have no end-to-end Lean proof. See [the generator guide](generator/README.md) for the parameters and encoding.

## Attribution and licenses

The [sharp zero-count inequality of Datta and Johnsen, Theorem 2.1](https://doi.org/10.1007/s10623-022-01123-2) (*Designs, Codes and Cryptography* 91(3), 747–761, 2023; [arXiv:2201.01930](https://arxiv.org/pdf/2201.01930#page=3)) gives the root-polynomial bound used here. [RootProduct.lean](explicit/RootProduct.lean) proves the needed inequality on unordered subsets. Averaging characters over finite-field lines is classical ([Sin, Sorci and Xiang, Lemma 2.1](https://doi.org/10.1016/j.jcta.2020.105238), *J. Combin. Theory Ser. A* 173, 105238, 2020). The contribution studied here is the restricted family of polynomial graphs, its estimates for signed tests and its application to the density lower bound. The matching upper estimate is due to [Calabro, Chapter 5, equation (5.4)](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=57).

The branching tree and intermediate upper bounds use [Anthropic's formal-math sources](https://github.com/anthropics/formal-math/commit/16a5ce41304fcdaea4e0be7c132e1c361dc26da5). All 151 upstream modules retain their [license](vendor/LICENSE) and [notice](vendor/NOTICE). The [upstream inventory](upstream.json) records per-file paths and digests. The earlier 57 lower-bound and 10 upper-bound modules are retained alongside 23 explicit-construction modules and the release theorem module.

Multiple AI tools assisted the author in exploring the arguments, checking counterexamples and prior work, writing the Lean 4 formalization and scripts, and drafting and editing the paper. The author directed the work and takes full responsibility for all mathematical claims, citations, and presentation.

The original Lean sources, generator and reproduction scripts use [Apache-2.0](LICENSE). Third-party files retain their licenses and attribution. See [NOTICE](NOTICE). The [manuscript catalogue](manuscripts/README.md#attribution-and-scope) describes the scope of the working drafts. The software license does not grant rights in the manuscripts or figures.
