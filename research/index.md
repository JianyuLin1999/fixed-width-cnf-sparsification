# Finding a formal statement

[Research guide](README.md) · [Verification](verification.md) · [Selected names](endpoints.txt) · [Recorded results](checks/verification.json) · [Manuscripts](../manuscripts/README.md)

Use [`lookup.py`](lookup.py) to locate a statement by its Lean name. The module comes from the compiler's declaration inventory. A line number is suggested only when a unique matching declaration is visible. No Lean installation is required for lookup.

~~~sh
python3 research/lookup.py Paper.constants --imports
python3 research/lookup.py EdgeOrders.process --paths
python3 research/lookup.py Barrier.clipped
python3 research/lookup.py Precision.bernoulli
python3 research/lookup.py Precision.coefficient
python3 research/lookup.py Dyad.large_time
python3 research/lookup.py Dyad.fixed_integer
python3 research/lookup.py Regular.selection
python3 research/lookup.py Regular.LinkBound
python3 research/lookup.py Multiplicity.limit
python3 research/lookup.py Parity.critical
python3 research/lookup.py Stars.refine_family
python3 research/lookup.py Stars.test_all
python3 research/lookup.py Balance.exact_one
python3 research/lookup.py Repetition.joint_limit
~~~

## Directory map

| Source group | Subject | Example starting point |
| --- | --- | --- |
| [binary](lean/binary) | Width two, folded construction and joint degree profiles | [Formal model](lean/binary/PrintedModel.lean) and [four limits](lean/binary/PrintedLimits.lean) |
| [multiplicity](lean/multiplicity) | Load of signed covers, [structure of pieces](partition.md) and partitions | [Weighted inequality](lean/multiplicity/OverlapLower.lean), [limit](lean/multiplicity/OverlapLimit.lean), [refinement](lean/multiplicity/BistarRefine.lean), [one-clause test](lean/multiplicity/BistarCriterion.lean) and [partition limit](lean/multiplicity/BistarLimit.lean) |
| [width](lean/width) | Growing width and uniform rate intervals | [Obstruction](lean/width/TunedBarrier.lean) and [sufficiency](lean/width/TunedCutoffs.lean) |
| [projection](lean/projection) | Worst-case projection and witness budgets | [Two-sided bounds](lean/projection/AllScales.lean) and [closing the tree input](lean/projection/LinkedSharp.lean) |
| [typical](lean/typical) | Random inputs, auxiliary variables, dictionaries and adaptive deletions | [Error profile](lean/typical/ProfileLaw.lean), [entropy estimate](lean/typical/EntropyMatch.lean) and [cliques](lean/typical/SharpDeletion.lean) |
| [containers](lean/containers) | Cover definitions, sampling, local bounds and earlier approaches | [Integral cover](lean/containers/FragmentCover.lean) and [local volume](lean/containers/ReachMaps.lean) |
| [avoidance](lean/avoidance) | Rank reduction, two sampling intensities and optimal continuation families | [Fingerprint construction](lean/avoidance/ExpandMaps.lean), [score](lean/avoidance/RatioEarly.lean) and [probability bound](lean/avoidance/RatioScale.lean) |
| [methods](lean/methods) | Conditional arguments, refined schedules and counterexamples to intermediate estimates | [Conditional transfer](lean/methods/HalfTransfer.lean), [refined bound](lean/methods/BarrierTail.lean) and [counterexample](lean/methods/BarrierStatement.lean) |
| [structure](lean/structure) | Crossings and repetition of variables | [Crossings](lean/structure/CrossMaps.lean) and [formula trees](lean/structure/ReuseTail.lean) |
| [weights](lean/weights) | Product measures, derivatives and interchangeable classes | [Differential inequality](lean/weights/ProfileDifferential.lean), [model](lean/weights/QuotaClasses.lean) and [result](lean/weights/QuotaTheorem.lean) |
| [confidence](lean/confidence) | Confidence coefficient, extremal expansion and near equality | [Threshold](lean/confidence/ConfidenceFinal.lean), [lower bound](lean/confidence/ConfidenceSharp.lean) and [extremal limit](lean/confidence/PeakLimit.lean) |
| [ranktwo](lean/ranktwo) | Avoidance at arbitrary cost in rank two | [Changes to a cover](lean/ranktwo/DyadSwap.lean), [uniform estimate](lean/ranktwo/DyadSampling.lean) and [limits](lean/ranktwo/DyadLimits.lean) |
| [regular](lean/regular) | Selection, a sufficient condition on links and the rank-two check | [Main lemma](lean/regular/CoreStatement.lean), [hypothesis](lean/regular/CoreStars.lean) and [implications](lean/regular/CoreTransfer.lean) |
| [universality](lean/universality) | One-density, prescribed vertices, random orders and the Poisson window | [One-density](lean/universality/AnchorTheorem.lean), [external input](lean/universality/OrdersFactor.lean) and [process](lean/universality/OrdersGraph.lean) |

The groups describe topics. They are not separate Lean projects. The verifier stages every module once by its original import name. It follows transitive imports when checking a single group. In particular a group can use the [original release](../README.md) and other groups. An import graph only records available definitions. The verifier separately traverses proof terms for the three claims that use [`RatioBound.logarithms`](lean/avoidance/RatioScale.lean).
