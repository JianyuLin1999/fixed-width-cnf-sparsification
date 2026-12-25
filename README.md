# Exact CNF sparsification

[Read the paper](manuscripts/cnf/sparsification.pdf) · [中文](research/STATUS.zh-CN.md) · [All papers](manuscripts/README.md) · [Theorems by topic](research/README.md) · [Lean proofs](research/index.md)

How sparse can each piece be if a union of CNFs must describe **exactly the satisfying assignments** of the input?

For **2-CNF**, allow up to $\operatorname{poly}(n)2^{\varepsilon n}$ pieces of width at most two on the same $n$ variables. Write $S=\log_2(1/\varepsilon)/\varepsilon$.

| Cost measured on the most expensive piece | Optimal worst-case budget |
| --- | --- |
| Number of clauses divided by $n$ | $(1/8+o(1))S$ |
| Maximum number of occurrences of one signed literal | $(1+o(1))S$ |

Count only variables occurring after tautologies are removed. Each piece may use either sign and join variables from different input blocks. For each fixed $\varepsilon$, the budgets must work for all sufficiently large $n$. Then $\varepsilon$ tends to zero.

One **disjoint partition** attains both upper bounds, even when both signs of a variable count together. The lower bounds hold for **overlapping covers** and already use positive inputs. The two costs may have different worst inputs. See the [model and proof idea](research/cnf.md), [formal definitions](research/lean/binary/PrintedModel.lean) and [limit theorem](research/lean/binary/PrintedLimits.lean).

**Allowing auxiliary variables.** Both leading constants persist if each piece can use up to $\varepsilon n\ln^c(1/\varepsilon)$ existential bits for any fixed $c\ge0$. The lower bounds count only input clauses still present on the original variables. [Why this survives projection](research/cnf.md#how-much-can-auxiliary-variables-save-at-width-two) · [Lean theorem](research/lean/binary/LiftLimits.lean)

## How the width changes the answer

For each fixed $k\ge2$, the optimal clause density has order $\Theta_k(S^{k-1})$. [Explicit finite-field instances](explicit/ExplicitRelease.lean) attain the lower bound. The matching upper estimate uses [Calabro's branching argument](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=57).

When $k$ grows, the choice $\varepsilon=k^{-k}$ forces $C$ to grow at least as fast as $\ln k$ in a proposed budget $(C/\varepsilon)^k$. This rules out a common constant across widths on a shared interval of rates. [The precise quantifiers](research/cnf.md#growing-width) matter if the interval shrinks with $k$. These bounds concern exact representation of the solution set. They give no running-time lower bound for deciding satisfiability.

## Related results

| Question | Result |
| --- | --- |
| [How much can prime implicants weigh?](research/implicants.md) | For width $k$, the sum of $((1-2^{-k})/k)^{\lvert R\rvert}$ over prime implicants $R$ is at most the satisfying fraction. The base is optimal. For satisfiable formulas, equality requires full clauses on disjoint variables. |
| [How much overlap is necessary?](research/multiplicity.md) | When any number of pieces is allowed, a [Hamming-neighbour criterion](research/partition.md) characterizes when a given set of assignments can be covered using at most $n-1$ clauses per piece at a prescribed multiplicity. |
| [What do projection and typical inputs change?](research/representations.md) | Bounds quantify the tradeoffs among clauses, auxiliary variables and approximation error. At width two, unique witnesses can eliminate the savings for typical positive inputs. |
| [When does a random graph contain every bounded-degree target?](research/universality.md) | A count of vertices outside all cliques of the critical size determines the hitting time and the limiting window, allowing bounded omissions. The proof assumes the [clique-factor hitting theorem](research/lean/universality/OrdersFactor.lean). |
| [When is a random set unlikely to avoid every edge?](research/avoidance.md) | If intersections on each minimal edge are nested or disjoint, the [avoidance and fingerprint multipliers](research/avoidance.md#local-traces) are $4$ and $16$ at every rank. [Bounded pair codegree](research/avoidance.md#pair-codegrees) also gives constant multipliers even when the [pointwise trace method](research/avoidance.md#cost-of-the-pointwise-trace-method) has unbounded cost. |
| [What does rounding cost at fixed prices?](research/rounding.md) | For rank $r$ and fractional tests of size at most $k$, an integral cover costs at most $O(r\ln(2k))$ times as much, with no budget limit. The lower bound is $r$. For comparisons of negative log avoidance probabilities, the exact factor is $r$. |
| [Which minimal remainders persist under thinning?](research/persistence.md) | The loss relative to the weighted boundary starts with one-for-two exchanges. It vanishes exactly for matroid independence. At fixed positive parameters, spanning stars maximize the ratio to the cubic term. |
| [Can one edge predict the cost after sampling?](research/restriction.md) | When $r/2^m\to c\in(0,\infty)$, a single edge underestimates the price needed for all families of rank at most $r$ by a factor of order $\ln m$. |
| [How does cover price affect high-confidence sampling?](research/confidence.md) | At fixed rank and price $T$, the supremum of the avoidance probability is asymptotic to $N e^{-tT}$ as the sampling ratio $t$ grows. The integer $N$ counts simultaneous optima. For every $r\ge3$ it jumps from $r$ to $r+1$ at $T=r/(r-1)$. |
| [What is the worst avoidance probability for a graph?](research/rank-two.md) | At integer cover price threshold $m$ and any $t=p/q\gt0$, the supremum is $(2e^{-t}-e^{-2t})^m$. At fixed $t$ the log deficit from this curve for real thresholds has order the distance to an integer. |

## Proofs and examples

[Find a theorem](research/index.md) · [Recompile and replay the Lean proofs](research/verification.md) · [Generate a DIMACS instance](generator/README.md) · [Run finite examples](research/finite/README.md)

The papers are preprints. The formal statements specify the hypotheses checked by Lean. External mathematical inputs are identified in the relevant papers and topic guides.

## Attribution

Jianyu Lin is the author of the [fixed-width proof companion](CITATION.cff). AI tools assisted with mathematical exploration, formalization, code and writing. The author takes responsibility for the claims and their presentation.

The branching tree uses [Anthropic's formal-math sources](https://github.com/anthropics/formal-math/commit/16a5ce41304fcdaea4e0be7c132e1c361dc26da5). See the [upstream inventory](upstream.json), [license](vendor/LICENSE) and [notice](vendor/NOTICE). Original software uses [Apache-2.0](LICENSE) with [attribution](NOTICE) and [research notices](research/NOTICE). The [papers and figures](manuscripts/README.md#attribution-and-scope) have separate terms.
