# How to verify the extension

[Research guide](README.md) · [Source map](index.md)

Run all commands at the **repository root**. The original release and the extension have separate entry points. Python 3.9 or later is sufficient for the Lean driver. Use Python 3.10 or later for all finite checks. Keep assertions enabled.

## 1. Status of this source snapshot

The full combined rebuild and replay are in progress. Results from separate development checks do not certify this exact source snapshot. The thirteen [finite programs](finite/README.md) have passed. A combined reference file has not yet been published. For a first run, start with section 2 using `--record` and a clean checkout. Only after that run has succeeded are the following local integrity and lookup commands available.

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
lake env python3 research/verify.py --record --jobs 3 --output ../research-check
~~~

Once a record exists, a single topic can be rechecked with one of the following commands.

~~~sh
lake env python3 research/verify.py --track binary --jobs 2
lake env python3 research/verify.py --track universality --jobs 2
lake env python3 research/verify.py --track confidence --jobs 2
~~~

A subject includes its transitive project imports. The [directory names](index.md) are the valid values of `--track`. Plain `lake build` at the root retains the original library targets. The research driver maps the topic directories back to Lean import names without installing new libraries or copying proof objects from this repository.

| Check | Evidence and limit |
| --- | --- |
| Source integrity | [Original hashes](../checks/source-sha256.txt). The root README digest follows the navigation update. The [v1.2.0 tag](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0) preserves the release text. |
| Clean compilation | A fresh directory, one source per module, local dependency order and warnings treated as errors for the extension. External Lean and mathlib installations are trusted. |
| Declaration audit | Reject locally declared axioms. Check every local declaration transitively against `propext`, `Classical.choice` and `Quot.sound`. Check named entries separately with `#check` and `#print axioms`. |
| Dependency audit | Traverse proof-term references for `one_density_universal`, `EdgeOrders.process` and `EdgeOrders.probability`. All three must reach `RatioBound.logarithms`. |
| Replay | `LeanChecker.replayFromImports` replays each module with its imports in Lean 4.33.1. This is a second pass with the same kernel implementation. |
| Comparison | On subsequent runs without `--record`, compare declaration counts, locations and axiom sets to the reference record. The optional output directory receives `verification.json` and `statements.txt`. |

An explicit hypothesis can occur even if no additional axioms occur. For example, [`FactorInput`](lean/universality/OrdersFactor.lean) remains in the type of [the process theorem](lean/universality/OrdersGraph.lean). Check the mathematical scope of every hypothesis, the cited sources and their correspondence to the Lean objects separately.

## 3. Independent examples and the original release

~~~sh
python3 research/finite/run.py
python3 verify.py --summary-json ../fixed-width-verification.json
~~~

The [example suite](finite/README.md) exercises selected combinatorial definitions. The last command is the original 242-module verifier and generator check. It has no dependence on the new research tree.
