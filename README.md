# Explicit hard instances for fixed-width CNF sparsification

Lean 4 proof companion and deterministic clause generator for *Explicit Hard Instances for Exact Sparsification of Fixed-Width CNFs*, by Jianyu Lin (Isoplex Intelligence). This repository contains software and reproduction materials. Version [v1.0.1](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.0.1) preserves the earlier proof using a sampled hard block.

For every fixed integer k ≥ 2, explicit positive k-CNF blocks over prime fields p > s^k attain the optimal clause-density order (log₂(1/ε)/ε)^(k−1) as ε tends to zero, with explicit polynomial width constant C ≥ (log₂(1/ε) / (3072 k²(k+1) ε))^(k−1). Each output uses the original variables and may contain either sign and clauses spanning blocks; allowing up to ⌊γn⌋ existential auxiliary variables per output shifts ε to ε + γ (so ⌊εn⌋ auxiliary variables per output preserve the optimal order). The union of the outputs must preserve every satisfying assignment. The number of outputs may include a fixed polynomial factor beyond 2^(εn). The construction bounds the fraction of a specified set of solutions covered by one sound piece.

## Research updates

The [research guide](research/README.md) and [中文进展与问题清单](research/STATUS.zh-CN.md) track the work after [v1.2.0](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0). The original release and its verification command remain available below.

| Question | Result and scope |
| --- | --- |
| [How sparse can a 2-CNF piece be?](research/cnf.md) | Sharp leading coefficients $1/8$ for clauses per variable and $1$ for peak literal occurrence on the scale $\log_2(1/\varepsilon)/\varepsilon$. Also a separate obstruction at growing width. |
| [When does a random graph contain every bounded-degree target?](research/universality.md) | A one-density theorem and a process criterion. The latter uses the published clique-factor hitting-time theorem as an explicit input. |
| [What can one infer from integral cover cost?](research/avoidance.md) | Bounds on avoidance and container fingerprints, with a gap at unrestricted cost. |
| [What is the price of high confidence?](research/confidence.md) | An optimal coefficient of $2$ on $\ln(1/\varepsilon)$ at cover cost at least $1/2$. The rank coefficient remains a separate question. |
| [What changes with projection or random inputs?](research/representations.md) | Model-specific results for witnesses, symmetric error, dictionary size and adaptive deletions. |

[Proof index](research/index.md) · [Reproduction instructions](research/verification.md) · [Finite checks](research/finite/README.md). These are working research results. The verification of a formal statement does not establish its originality or the equivalence of every informal formulation.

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

## Reproduce from the source archive or a checkout

Use Python 3.9 or later, Git, and Lean/Lake 4.33.1 as pinned in [lean-toolchain](lean-toolchain). Run this command from the project root in a checkout or an extracted release source ZIP. The source ZIP does not need its own Git metadata.

~~~sh
python3 verify.py --summary-json ../fixed-width-verification.json
~~~

The first run downloads the locked third-party dependencies and the mathlib cache. For an offline run with built dependency checkouts at those same revisions, use

~~~sh
python3 verify.py --packages /path/to/.lake/packages --summary-json ../fixed-width-verification.json
~~~

The verifier checks the [source digests](checks/source-sha256.txt), builds all 242 project modules in an empty temporary directory, and audits every declaration. Only prebuilt external dependencies at the pinned revisions may be reused. LeanChecker replays all 242 compiled modules using the Lean 4.33.1 kernel. This is a second pass within the same implementation. The only permitted axioms are propositional extensionality, classical choice and quotient soundness. The [recorded results](checks/lean-verification.json) contain the named endpoints and per-module counts.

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

The original Lean sources, generator and reproduction scripts use [Apache-2.0](LICENSE). Third-party files retain their licenses and attribution. See [NOTICE](NOTICE). The software license does not grant rights in the separate manuscript.
