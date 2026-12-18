# Working manuscripts

[中文研究进展](../research/STATUS.zh-CN.md) · [Research guide](../research/README.md) · [Lean index](../research/index.md) · [Verification](../research/verification.md)

Start with **40** for the upgrade to the original sparsification paper, **81b** for universality, and **101 with 103** for the general container estimates. For the sharp high-confidence question read **107 with 113**. Each row links to the current PDF, its editable source, a topic summary and one checked entry point. Numbers identify working drafts and supplements within shared projects. They do not count publications.

## CNF sparsification

| Note | PDF | Source | Scope | Lean example |
| --- | --- | --- | --- | --- |
| 40 | [Fixed and growing width](cnf/sparsification.pdf) | [TeX](cnf/sparsification/main.tex) | Clause density and peak occurrence at width two. Separate lower bound at growing width. [Details](../research/cnf.md) | [`Paper.constants`](../research/lean/binary/PrintedLimits.lean) |
| 111b | [Clause savings and overlap](cnf/multiplicity.pdf) | [TeX](cnf/multiplicity/main.tex) | A different resource, the multiplicity of each solution. No cap on the total number of pieces. [Details](../research/partition.md) | [`Stars.test_all`](../research/lean/multiplicity/BistarCriterion.lean) |

## Random graphs and containment probabilities

| Note | PDF | Source | Scope | Lean example |
| --- | --- | --- | --- | --- |
| 81b | [Bounded-degree universality](probability/universality.pdf) | [TeX](probability/universality/main.tex) | Independent random graph question. The process and window use the explicit clique-factor input. [Details](../research/universality.md) | [`EdgeOrders.process`](../research/lean/universality/OrdersGraph.lean) |
| 107 | [High-confidence containment](probability/confidence.pdf) | [TeX](probability/confidence/main.tex) | Sharp confidence coefficient. The two-term expansion fixes the rank and a cost in $(0,1]$. [Details](../research/confidence.md) | [`Precision.coefficient`](../research/lean/confidence/PeakLimit.lean) |
| 113 | [Avoidance in rank two](probability/rank-two.pdf) | [TeX](probability/rank-two/main.tex) | Extends the previous note to unbounded cost in rank two. The leading coefficient is sharp at fixed positive integer cost. [Details](../research/rank-two.md) | [`Dyad.fixed_integer`](../research/lean/ranktwo/DyadLimits.lean) |

## Integral covers and containers

Problem 08 asks for logarithmic multipliers in two general statements. The proofs here cover restricted ranges. [Han and Zhan, Section 6.6](https://arxiv.org/pdf/2612.26620v1#page=33) announce a separate proof for avoidance. See the [scope of the two questions](../research/avoidance.md#open-range) for the distinction from fingerprints.

| Note | PDF | Source | Scope | Lean example |
| --- | --- | --- | --- | --- |
| 101 | [Integral covers and exponential avoidance](containers/bounds.pdf) | [TeX](containers/bounds/main.tex) | General bounds. Read with 103 for the improved schedule and its limitations. [Details](../research/avoidance.md) | [`RatioBound.clipped`](../research/lean/avoidance/RatioTail.lean) |
| 103 | [Cost of averaging individual differences](containers/barrier.pdf) | [TeX](containers/barrier/main.tex) | Companion to 101. The obstruction concerns a proof method. [Details](../research/avoidance.md) | [`Barrier.repeated`](../research/lean/methods/BarrierStatement.lean) |
| 109 | [Local and mean bounds in one downset](containers/selection.pdf) | [TeX](containers/selection/main.tex) | Unconditional selection lemma. The general transfer still needs a link bound. [Details](../research/regular.md) | [`Regular.selection`](../research/lean/regular/CoreStatement.lean) |
| 85 | [Exact containers and structural bounds](containers/structure.pdf) | [TeX](containers/structure/main.tex) | Background report for 08. Includes counterexamples and conditional transfers. [Details](../research/avoidance.md) | [`exact_containers`](../research/lean/containers/ExactContainers.lean) |
| 87 | [Random restriction](containers/restriction.pdf) | [TeX](containers/restriction/main.tex) | A sufficient condition for both general questions. The condition remains open. [Details](../research/avoidance.md) | [`Half.compression`](../research/lean/methods/HalfCompression.lean) |
| 93 | [Sparse crossings](containers/crossings.pdf) | [TeX](containers/crossings/main.tex) | Structural extension of Appendix C of 85. [Details](../research/avoidance.md) | [`Cross.sparse_tail`](../research/lean/structure/CrossMaps.lean) |
| 95 | [Repeated variables](containers/repetitions.pdf) | [TeX](containers/repetitions/main.tex) | Extension of Section 15 of 85. Requires bounds on multiplicity and simple witnesses. [Details](../research/avoidance.md) | [`Reused.price`](../research/lean/structure/ReuseTail.lean) |
| 105 | [Interchangeable vertices](containers/quotas.pdf) | [TeX](containers/quotas/main.tex) | Estimates depend on the number of classes met by one edge. [Details](../research/avoidance.md) | [`Routing.Profile.maps`](../research/lean/weights/QuotaMaps.lean) |

## Projection and typical inputs

| Note | PDF | Source | Scope | Lean example |
| --- | --- | --- | --- | --- |
| 27 | [Robust projected sparsification](models/projection.pdf) | [TeX](models/projection/main.tex) | Worst-case inputs with existential variables and symmetric error. [Details](../research/representations.md) | [`Robust.all_scales`](../research/lean/projection/LinkedSharp.lean) |
| 26 | [Unions of typical CNF solution sets](models/typical.pdf) | [TeX](models/typical/main.tex) | Random positive inputs. Check the dictionary model and error convention. [Details](../research/representations.md) | [`Typical.Profile.sharp_profile`](../research/lean/typical/ProfileLaw.lean) |
| 31 | [Auxiliary budgets for typical CNFs](models/auxiliary.pdf) | [TeX](models/auxiliary/main.tex) | One exact projected piece. Witness uniqueness changes the binary case. [Details](../research/representations.md) | [`entropy_match`](../research/lean/typical/EntropyMatch.lean) |
| 29 | [Clique counts after adaptive deletion](models/cliques.pdf) | [TeX](models/cliques/main.tex) | Supporting estimate for 26. The adversary observes the graph before deleting edges. [Details](../research/representations.md) | [`Survival.sharp_deletion`](../research/lean/typical/SharpDeletion.lean) |

## Finding an earlier result

| Earlier reference | Current location |
| --- | --- |
| 07, 10, 23, 33, 38 | 40 incorporates the fixed-width, growing-width and sharp binary arguments. The original release remains at [v1.2.0](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0). |
| 111 and proof packages 112, 112b | 111b covers the load exponent, the signed refinement and the partition bounds. The proofs share the [multiplicity directory](../research/lean/multiplicity). |
| 49, 52, 54, 55, 57, 58, 60, 67, 73, 76, 81 | 81b brings the universality results together. Use the [dependency guide](../research/universality.md) to distinguish the external input. |
| 08, 48, 63, 65, 69, 71, 79, 83 | 85 consolidates the structural report, including the failure of a proposed general hypothesis. |
| 89, 91, 97, 99 | See 101 and 103 for the general bounds. Earlier arguments are available in [the proof index](../research/index.md). |
| 04, 12 and 05, 13 | 26 covers typical inputs. 27 covers the worst-case projection model. |
| Numbered verification ZIPs | The [shared Lean sources](../research/lean), [selected statements](../research/endpoints.txt) and [finite tests](../research/finite/README.md) replace overlapping copies. |

## Check a manuscript

Use Python 3.10 or later at the repository root. The quick check reads the source and PDF hashes, confirms that the catalogue maps each selected name to its recorded Lean file, and checks local Markdown links. It needs no TeX or Lean installation.

~~~sh
python3 manuscripts/check.py
python3 research/lookup.py Paper.constants
python3 research/verify.py --check-files
~~~

To rebuild from the editable sources, install Tectonic and Poppler. The checked PDFs were built with Tectonic 0.17.0. The first build may download TeX resources. Add `--offline` once the cache is populated. The following commands use temporary build directories and compare extracted page text to the tracked copies.

~~~sh
python3 manuscripts/check.py --rebuild cnf/sparsification
python3 manuscripts/check.py --rebuild all
~~~

To publish a revision, edit the TeX under the existing subject path and run `python3 manuscripts/check.py --update cnf/sparsification` with the relevant path. Review the PDF visually, run the quick checks again and commit the sources, PDF and changed lines in [SHA256SUMS](SHA256SUMS) together. For a new subject, add its row and source directory first. A text match cannot detect every visual change.

## Attribution and scope

These are research drafts for independent review. The original CNF material is credited in 40. AI tools contributed to proof exploration, formalization and writing. The [software notices](../research/NOTICE) apply to code. The software license does not grant rights in the manuscripts or figures. Cited works retain their own terms.

The formal sources and [verification record](../research/checks/verification.json) describe precisely which statements were checked. Some prose consequences, numerical examples and literature inputs are outside the formal proofs. Read the scope sections in each manuscript before citing a result.
