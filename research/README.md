# Research after v1.2.0

**18 December 2026** · [中文进展](STATUS.zh-CN.md) · [Manuscripts and TeX](../manuscripts/README.md) · [Proof index](index.md) · [Reproduce](verification.md) · [Released companion](../README.md)

The first question is how expensive a short exact union of CNFs must be. The next questions change either the representation model or the objects being studied. See the [crosswalk for earlier numbers](../manuscripts/README.md#finding-an-earlier-result) for superseded drafts and independent proof packages.

| Reading order | Main result | Where to start in Lean | Current text |
| --- | --- | --- | --- |
| [Exact sparsification](cnf.md) | Two sharp leading constants at width two and a separate uniform obstruction at growing width | [`Paper.constants`](lean/binary/PrintedLimits.lean), [`Tuned.base_price`](lean/width/TunedBarrier.lean) | [40](../manuscripts/cnf/sparsification.pdf) |
| [Overlap](multiplicity.md) and [partitions](partition.md) | Rate of growth of the load, a structural theorem for all signed pieces, an exact test at one saving and a partition limit | [`Multiplicity.limit`](lean/multiplicity/OverlapLimit.lean), [`Stars.test_all`](lean/multiplicity/BistarCriterion.lean), [`Repetition.joint_limit`](lean/multiplicity/BistarLimit.lean) | [111b](../manuscripts/cnf/multiplicity.pdf) |
| [Universality in random graphs](universality.md) | A hitting-time criterion and a critical window, including bounded omissions | [`one_density_universal`](lean/universality/AnchorTheorem.lean), [`EdgeOrders.process` and `probability`](lean/universality/OrdersGraph.lean) | [81b](../manuscripts/probability/universality.pdf) |
| [Integral covers and containers](avoidance.md) | A general tradeoff, a limit of one proof method and structural cases | [`Barrier.clipped`](lean/methods/BarrierTail.lean), [`Barrier.route`](lean/methods/BarrierMaps.lean) | [101](../manuscripts/containers/bounds.pdf), [103](../manuscripts/containers/barrier.pdf), [109](regular.md) and [structural cases](../manuscripts/README.md#integral-covers-and-containers) |
| [High confidence](confidence.md) | Sharp confidence coefficient and two terms of the extremal failure probability | [`Precision.bernoulli`](lean/confidence/ConfidenceProduct.lean), [`Precision.coefficient`](lean/confidence/PeakLimit.lean) | [107](../manuscripts/probability/confidence.pdf) |
| [All costs in rank two](rank-two.md) | Sharp correction per unit of cost and the leading coefficient for each integer cost | [`Dyad.large_time`](lean/ranktwo/DyadSampling.lean), [`fixed_integer` and `growing_law`](lean/ranktwo/DyadLimits.lean) | [113](../manuscripts/probability/rank-two.pdf) |
| [Representation models](representations.md) | Worst-case projection, typical inputs, auxiliary budgets and clique survival | [`Robust.all_scales`](lean/projection/LinkedSharp.lean), [`Typical.Profile`](lean/typical/ProfileLaw.lean) | [26, 27, 29, 31](../manuscripts/README.md#projection-and-typical-inputs) |

## How the results fit together

- At width two, one degree profile accounts for multiple resource measures. The changing-width argument concerns the range of admissible rates. Both belong to the original sparsification question. The multiplicity result keeps the model of the pieces, lets their total number grow without restriction and asks how frequently the same solution must occur.
- The avoidance estimate in [`RatioBound.logarithms`](lean/avoidance/RatioScale.lean) feeds the universality theorems. The latter do not require the width-two construction. The one-density lemma is proved within the collection. [Han and Zhan, Corollary 6.2](https://arxiv.org/pdf/2612.26620v1#page=30) give a stronger bound. The process theorem has one explicit [literature hypothesis](lean/universality/OrdersFactor.lean).
- The sharp confidence bound treats a cost of one half. The two-term expansion is for fixed cost levels up to one. The [extension to rank two](rank-two.md) controls unbounded cost at high sampling intensities. The full Campos–Cheng problem asks for an exponent proportional to a cost that can grow without bound. [The gap in our estimates](avoidance.md#open-range) matters even at fixed density.
- [Selection of an inner downset](regular.md) gives local and average bounds at the same sample intensity. The reduction to a link estimate retains a hypothesis for rank above two.
- Projected pieces with error and typical positive inputs have different quantifiers from the exact worst-case model. [The model comparison](representations.md) specifies what a dictionary or an auxiliary variable can buy.

## Check before citing

Read the definition linked from each result, including normalizations and hypotheses. [The Lean index](index.md) points to sources by subject. [The audit](verification.md) describes how to inspect the formal types and to recompile and replay the proofs. [The small examples](finite/README.md) test selected definitions independently of Lean.

This snapshot records work in progress. There is no claim of independent peer review, external adoption, or priority. AI tools contributed to proof exploration, formalization, computation and drafting. Methodological precedents and specific external assumptions are identified on the individual pages. Earlier variants are retained where they help to check a dependence or a limitation. The original release has its own [citation file](../CITATION.cff) and [notices](../NOTICE). See [research attribution](NOTICE) for the extension.
