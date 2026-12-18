# How to verify the extension

[Research guide](README.md) · [Source map](index.md) · [Reference record](checks/verification.json)

Run all commands at the **repository root**. The original release and the extension have separate entry points. Python 3.9 or later is sufficient for the Lean driver. Use Python 3.10 or later for all finite checks. Keep assertions enabled.

## Scope of this record

The [reference record](checks/verification.json) covers 2,054 modules in Lean 4.33.1. All were compiled from source and replayed. The declaration audit includes generated names. The last column counts specific formal statements listed for direct inspection.

| Scope | Modules | Declarations | Theorems | Selected names |
| --- | ---: | ---: | ---: | ---: |
| Released library | 242 | 5,891 | 3,942 | 27 |
| Follow-up sources | 1,812 | 17,976 | 14,072 | 3,386 |
| Combined | 2,054 | 23,867 | 18,014 | 3,413 |

The separate [finite suite](finite/README.md) matched the recorded output in all 17 checks. These counts document the scope of the tests. They give no measure of mathematical novelty.

## 1. Inspect the snapshot without Lean

The [manuscript check](../manuscripts/README.md#check-a-manuscript) uses Python 3.10+. It separately checks the PDF and source inventory, links and example theorem locations.

~~~sh
python3 manuscripts/check.py
~~~

For the Lean source inventory and lookup, run the following commands.

~~~sh
python3 research/verify.py --check-files
python3 research/lookup.py EdgeOrders.process --paths
python3 research/lookup.py Precision.bernoulli
~~~

This compares the release inventory, tracked module hashes, verifier and configuration, selected names, declared project imports and recorded axiom lists. A match is an integrity check only. It trusts the reference file. Use a fixed Git commit to identify a snapshot.

## 2. Rebuild and replay

Install the Lean and Lake version in [`lean-toolchain`](../lean-toolchain). The repository [manifest](../lake-manifest.json) pins mathlib and the other dependencies. Use a clean checkout. The first command below obtains precompiled third-party dependencies. The driver uses a fresh temporary directory for local modules.

~~~sh
lake exe cache get
lake env python3 research/verify.py --jobs 3 --output ../research-check
~~~

For a smaller check, replace the second command with one of the following.

~~~sh
lake env python3 research/verify.py --track binary --jobs 2
lake env python3 research/verify.py --track universality --jobs 2
lake env python3 research/verify.py --track confidence --jobs 2
lake env python3 research/verify.py --track regular --jobs 2
lake env python3 research/verify.py --track multiplicity --jobs 2
lake env python3 research/verify.py --track ranktwo --jobs 2
~~~

A subject includes its transitive project imports. The [directory names](index.md) are the valid values of `--track`. Plain `lake build` at the root retains the original library targets. The research driver maps the topic directories back to Lean import names without installing new libraries or copying proof objects from this repository.

| Check | Evidence and limit |
| --- | --- |
| Source integrity | [Original hashes](../checks/source-sha256.txt) and [combined record](checks/verification.json). The root README digest follows the navigation update. The [v1.2.0 tag](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0) preserves the release text. |
| Clean compilation | A fresh directory, one source per module, local dependency order and warnings treated as errors for the extension. External Lean and mathlib installations are trusted. |
| Declaration audit | Reject locally declared axioms. Check every local declaration transitively against `propext`, `Classical.choice` and `Quot.sound`. Check named entries separately with `#check` and `#print axioms`. |
| Dependency audit | Traverse proof-term references for `one_density_universal`, `EdgeOrders.process` and `EdgeOrders.probability`. All three must reach `RatioBound.logarithms`. |
| Replay | `LeanChecker.replayFromImports` replays each module with its imports in Lean 4.33.1. This is a second pass with the same kernel implementation. |
| Comparison | Compare declaration counts, locations and axiom sets to the reference record. The optional output directory receives `verification.json` and `statements.txt`. |

An explicit hypothesis can occur even if no additional axioms occur. For example, [`FactorInput`](lean/universality/OrdersFactor.lean) remains in the type of [the process theorem](lean/universality/OrdersGraph.lean). Check the mathematical scope of every hypothesis, the cited sources and their correspondence to the Lean objects separately.

## 3. Independent examples and the original release

~~~sh
python3 research/finite/run.py
python3 verify.py --summary-json ../fixed-width-verification.json
~~~

The [example suite](finite/README.md) exercises selected combinatorial definitions. The last command is the original 242-module verifier and generator check. It has no dependence on the new research tree.
