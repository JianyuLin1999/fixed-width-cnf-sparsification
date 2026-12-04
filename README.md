# Fixed-width CNF sparsification in Lean 4

Lean companion to *Optimal Clause Density for Exact Sparsification of Fixed-Width CNFs*, by Jianyu Lin (Isoplex Intelligence).

For every fixed integer k ≥ 2 and sufficiently small positive ε, the optimal total clause density is within width-dependent constant factors of (log₂(1/ε)/ε)^(k−1). Density counts distinct clauses per original variable. The outputs may contain negative literals, overlap, and use any of the input coordinates. Together they must preserve every solution. The lower bound holds even for all-positive inputs of exact width k and allows a polynomial factor beyond 2^(εn) in the number of outputs.

## Where to start

| Paper statement | Checked Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1 | [ExactWidth.Review.manuscript_theorem_one](UpperReviewMain.lean) | The positive-input lower bound, an attainable signed-input budget, and two inequalities for the infimum, all with the same constants. |
| Theorem 2 | [ExactWidth.GridReview.manuscript_theorem_two](UpperReviewGrid.lean) | On the explicit grid family alone, the optimal density has order ε^(−(k−1)). |
| Calabro’s upper estimate | [ExactWidth.Upper.canonical_eq54](UpperCanonical.lean) | The original rational-parameter implementation, with the logarithm retained and simultaneous occurrence bounds on nonempty subclauses. |
| Hard inputs | [ExactWidth.Hard.eventually_hard](lower/KAttained.lean) | One block and one set of solutions work for all repetition counts and all sound outputs within the budget. |

## Reproduce the proofs

Use Git, Python 3.9 or later, and Lean/Lake at the version in [lean-toolchain](lean-toolchain). Run from the repository root.

```sh
python3 verify.py --summary-json local-verification.json
```

The first run needs network access to fetch the locked third-party dependencies and cache. If built copies at those revisions are already available, use the offline command.

```sh
python3 verify.py --packages /absolute/path/to/.lake/packages --summary-json local-verification.json
```

The script builds 218 project modules in an empty directory, audits the axioms of their declarations, and replays the modules with LeanChecker. It reports nine named endpoints. External dependencies may use their pinned build caches. Replay uses the Lean 4.33.1 kernel. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [The recorded verification](checks/lean-verification.json) lists the results per module. The source inventory in [checks/source-sha256.txt](checks/source-sha256.txt) identifies the exact proof and build inputs. This verification covers the stated mathematics. It does not measure a SAT solver or certify novelty.

## Credits and reuse

The matching upper bound is due to [Chris Calabro, thesis, Chapter 5, equation (5.4)](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=57). The branching tree and intermediate results use [Anthropic’s formal-math sources at the exact revision](https://github.com/anthropics/formal-math/commit/16a5ce41304fcdaea4e0be7c132e1c361dc26da5). The 151 modules under [vendor/](vendor/) retain their [Apache-2.0 license](vendor/LICENSE) and [NOTICE](vendor/NOTICE). [upstream.json](upstream.json) records original paths and digests. The 57 modules under [lower/](lower/) and the 10 root Lean modules are the local contribution.

The author selected the problem and model and relayed a suggestion for the general-width construction. OpenAI Codex and collaborating agents helped develop the mathematical arguments, test counterexamples, review prior work, and write and check the Lean proofs and reproducibility scripts. Responsibility for the manuscript rests with its author.

The project's original Lean code and reproduction scripts are licensed under the [Apache License, Version 2.0](LICENSE). The imported files retain their [upstream license](vendor/LICENSE), [notice](vendor/NOTICE) and individual attributions. See [NOTICE](NOTICE) for the source revision. This repository contains the code companion and omits the manuscript and private development logs. The code license does not grant rights in the separate manuscript.
