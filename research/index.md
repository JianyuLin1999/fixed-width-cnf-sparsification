# Finding a formal statement

[Research guide](README.md) · [Verification](verification.md) · [Recorded results](checks/verification.json) · [Manuscripts](../manuscripts/README.md)

Start with the [directory map](#directory-map) or search the [selected names](endpoints.txt). To locate the sharp width-two constants, run the following from the repository root with Python 3.10 or later.

~~~sh
cd research
python3 lookup.py Paper.constants
python3 lookup.py Delay.power_shift
python3 lookup.py Erasure.sharp_regime
python3 lookup.py WeightedCells.cover_everywhere
python3 lookup.py Binary.Lift.constants
python3 lookup.py Folded.field_curve
~~~

[`lookup.py`](lookup.py) accepts a full name, suffix or substring. It reads the compiler's inventory and suggests a line number if a declaration is unambiguous. Add `--imports` to list direct imports or `--paths` to display tested proof dependencies. The lookup works without Lean.

## Directory map

| Directory | Subject and formal statements |
| --- | --- |
| [implicants](lean/implicants) | [Minimal hitting sets](lean/implicants/BlockPeak.lean), [signed CNFs](lean/implicants/BlockUniform.lean), [equality](lean/implicants/BlockEquality.lean), [products](lean/implicants/BlockClauses.lean) and [two clauses](lean/implicants/BlockPairSharp.lean) |
| [binary](lean/binary) | Width two, folded construction and joint degree profiles. [Formal model](lean/binary/PrintedModel.lean), [four limits](lean/binary/PrintedLimits.lean), [projected limits](lean/binary/LiftLimits.lean) and [weighted lower bound](lean/binary/LiftExplicit.lean) |
| [multiplicity](lean/multiplicity) | Load of signed covers, [structure of pieces](partition.md) and partitions. [Weighted inequality](lean/multiplicity/OverlapLower.lean), [limit](lean/multiplicity/OverlapLimit.lean), [refinement](lean/multiplicity/BistarRefine.lean), [one-clause test](lean/multiplicity/BistarCriterion.lean) and [partition limit](lean/multiplicity/BistarLimit.lean) |
| [width](lean/width) | Growing width and uniform rate intervals. [Obstruction](lean/width/TunedBarrier.lean) and [sufficiency](lean/width/TunedCutoffs.lean) |
| [projection](lean/projection) | Worst-case projection and witness budgets. [Two-sided bounds](lean/projection/AllScales.lean) and [closing the tree input](lean/projection/LinkedSharp.lean) |
| [typical](lean/typical) | Random inputs, auxiliary variables, dictionaries and adaptive deletions. [Error profile](lean/typical/ProfileLaw.lean), [entropy estimate](lean/typical/EntropyMatch.lean) and [cliques](lean/typical/SharpDeletion.lean) |
| [containers](lean/containers) | Cover definitions, sampling, insertion tests and local bounds. [Integral cover](lean/containers/FragmentCover.lean) and [local volume](lean/containers/ReachMaps.lean) |
| [degree](lean/degree) | [Pair codegrees](lean/degree/SoftResults.lean), [weighted criterion](lean/degree/SoftWeighted.lean), [fractional cost](lean/degree/SoftOrder.lean), [lower construction](lean/degree/SoftSeparation.lean), [maximum degree](lean/degree/DegreeTail.lean), [total number of long edges](lean/degree/DegreeDensity.lean), [local fingerprints](lean/degree/DegreeTotal.lean), [shared costs](lean/degree/DegreeRoute.lean), [connected examples](lean/degree/DegreeFanSharp.lean) and [restricted tests](lean/degree/HubCriterion.lean) |
| [intervals](lean/intervals) | [Equivalent estimates](lean/intervals/WindowEquivalent.lean), [conditional transfer](lean/intervals/WindowFingerprint.lean), [exact intervals](lean/intervals/DecisionCells.lean) and [simultaneous covers](lean/intervals/DecisionFamilies.lean) |
| [delay](lean/delay) | [Two prices](lean/delay/FiberPrices.lean), [availability](lean/delay/DelayWeighted.lean), [time shift inequality](lean/delay/DelayPower.lean), [matching order in rank and time](lean/delay/DelayGraph.lean) and [counting optima](lean/delay/DelaySpectrum.lean) |
| [erasure](lean/erasure) | [Weighted avoidance](lean/erasure/LogRankPower.lean), [sharp growth criterion](lean/erasure/LogRankCriterion.lean), [price divisor](lean/erasure/LogRankQuestion.lean), [Conjecture 1.3](lean/erasure/LogRankAll.lean) and [Conjecture 5.2](lean/erasure/LogRankMaps.lean) |
| [weightedcells](lean/weightedcells) | [Vertex thresholds](lean/weightedcells/FlexTheorem.lean), [arbitrary index families](lean/weightedcells/FlexFamily.lean) and [one decoding with local covers](lean/weightedcells/FlexSimultaneous.lean) |
| [avoidance](lean/avoidance) | Rank reduction, two sampling intensities and optimal continuation families. [Fingerprint construction](lean/avoidance/ExpandMaps.lean), [score](lean/avoidance/RatioEarly.lean) and [probability bound](lean/avoidance/RatioScale.lean) |
| [persistence](lean/persistence) | [Observation law](lean/persistence/KeepMeasure.lean), [matroids](lean/persistence/KeepMatroid.lean), [exchange bounds](lean/persistence/KeepBounds.lean), [extremal stars](lean/persistence/KeepProfile.lean), [fixed total](lean/persistence/KeepRatios.lean) and [fixed size](lean/persistence/KeepFixed.lean) |
| [rounding](lean/rounding) | [Critical sets](lean/rounding/RoundCount.lean), [proportional demand](lean/rounding/RoundDense.lean), [unit fractional covers](lean/rounding/RoundUnit.lean), [gap at constant prices](lean/rounding/RoundGap.lean), [log avoidance](lean/rounding/MixGlobal.lean) and [sharpness](lean/rounding/MixSharp.lean) |
| [methods](lean/methods) | Random restrictions and conditional arguments. [Joint moments](lean/methods/WalkMoment.lean), [centers](lean/methods/WalkBound.lean), [uniform threshold](lean/methods/WalkTransition.lean), [critical coefficient](lean/methods/WalkBoundary.lean) and [intermediate range](lean/methods/WalkUnified.lean). [Conditional transfer](lean/methods/HalfTransfer.lean), [refined bound](lean/methods/BarrierTail.lean) and [counterexample](lean/methods/BarrierStatement.lean) |
| [structure](lean/structure) | [Two-point traces](lean/structure/ShallowBounds.lean), [laminar traces](lean/structure/ShallowLaminarMaps.lean), [separation](lean/structure/ShallowGap.lean), [crossings](lean/structure/CrossMaps.lean) and [formula trees](lean/structure/ReuseTail.lean) |
| [weights](lean/weights) | Product measures, derivatives and interchangeable classes. [Differential inequality](lean/weights/ProfileDifferential.lean), [model](lean/weights/QuotaClasses.lean) and [result](lean/weights/QuotaTheorem.lean) |
| [confidence](lean/confidence) | [Confidence threshold](lean/confidence/ConfidenceFinal.lean), [fixed-price spectrum](lean/confidence/SpectrumLimit.lean), [all moving prices](lean/confidence/SpectrumEnvelope.lean), [second term](lean/confidence/SpectrumUniformSecond.lean), [graphs through price four](lean/confidence/NineIndex.lean), [first four ninths after each integer](lean/confidence/SplitFour.lean), [cyclic charge](lean/confidence/SplitCyclic.lean), [equality on a single graph](lean/confidence/SplitEquality.lean), [first increase after one](lean/confidence/JumpThreshold.lean) and [transition in all ranks above two](lean/confidence/JumpTransition.lean) |
| [ranktwo](lean/ranktwo) | [All-graph inequality](lean/ranktwo/EdgeWeighted.lean), [occupied sets](lean/ranktwo/EdgeOccupied.lean), [equality](lean/ranktwo/EdgeEquality.lean), [integer thresholds](lean/ranktwo/EdgeExact.lean), [spectral rounding](lean/ranktwo/BendInteger.lean), [nonintegral prices](lean/ranktwo/BendWorst.lean), [critical multiplier](lean/ranktwo/EdgeCutoff.lean), [two-sided stability](lean/ranktwo/RepairStability.lean), [minimum edit cost](lean/ranktwo/RepairNormal.lean), [transfer between times](lean/ranktwo/RepairTransfer.lean), [ordinary sampling](lean/ranktwo/RepairOrdinary.lean), [bipartite loads](lean/ranktwo/PairProduct.lean) and [six-cycle](lean/ranktwo/PairSixLaw.lean) |
| [regular](lean/regular) | Selection, a sufficient condition on links and the rank-two check. [Main lemma](lean/regular/CoreStatement.lean), [hypothesis](lean/regular/CoreStars.lean) and [implications](lean/regular/CoreTransfer.lean) |
| [universality](lean/universality) | One-density, prescribed vertices, random orders and the Poisson window. [One-density](lean/universality/AnchorTheorem.lean), [external input](lean/universality/OrdersFactor.lean) and [process](lean/universality/OrdersGraph.lean) |

All topics share one Lean environment. For a single topic the verifier includes its transitive imports from the [fixed-width library](cnf.md#fixed-width-construction) and the other groups. An import graph only records available definitions. The verifier separately traverses proof terms for the three claims that use [`RatioBound.logarithms`](lean/avoidance/RatioScale.lean).
