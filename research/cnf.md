# Exact CNF sparsification

[Research guide](README.md) · [Overview](../README.md) · [Other representation models](representations.md) · [PDF](../manuscripts/cnf/sparsification.pdf) · [TeX](../manuscripts/cnf/sparsification/main.tex)

## What is being optimized?

The input is a CNF with clauses of width at most $k$. Remove tautological clauses and count the $n$ variables that occur. For fixed $k$ and $\varepsilon\gt 0$, allow up to $A(1+n)^d 2^{\varepsilon n}$ output CNFs of width at most $k$ on the original variables, where $A,d$ are independent of $n$ and the input. Their union must reproduce **all** satisfying assignments. Pieces may overlap and use both signs, including clauses across blocks. The cost is the largest cost of any piece.

Take the infimum over budgets that suffice for every input at every sufficiently large $n$. Only then take $\varepsilon\downarrow 0$. The [formal model](lean/binary/PrintedModel.lean) spells out the quantifiers and the [limit definition](lean/binary/TwoLimits.lean) specifies the normalization. Neither a polynomial-time restriction on the lower bound nor an algorithm for deciding SAT enters this model.

## Width two

Write $S=\log_2(1/\varepsilon)/\varepsilon$. The following limits are the [four conjuncts of `Flagship.Binary.Paper.constants`](lean/binary/PrintedLimits.lean).

| Cost of a piece | Optimal budget divided by $S$ tends to |
| --- | ---: |
| Clauses divided by $n$ | $1/8$ |
| Total literal slots divided by $n$ | $1/4$ |
| Maximum occurrences of one signed literal | $1$ |
| Maximum occurrences of one variable, adding the two signs | $1$ |

One disjoint partition works for all four upper estimates. The lower estimates allow overlapping covers. The worst inputs for distinct resource measures can differ.

**Why do the first and third coefficients differ?** For each fixed $0\lt x\le 1$, positive inputs can force a single piece to retain roughly $(1-x)n$ variables with at least $xS$ occurrences each in original pairs. Summing degrees and dividing by two gives the coefficient $x(1-x)/2$ for clauses per variable. It peaks at $x=1/2$. Letting $x$ approach one instead forces high peak occurrence. At the endpoint one must keep the slack in the formal inequalities. The upper argument lets the value of $x$ depend on the output piece.

The optimization in $x$ is elementary. Two substantive steps are controlling mixed-sign rewrites that use several blocks and connecting the accumulated branching budget to the degree on the remaining variables. Read the [lower envelope](lean/binary/EnvelopeLower.lean) alongside the [partition](lean/binary/EnvelopeTree.lean). An equivalent way to read the profile is to allow each piece to exempt a fraction $\beta\lt 1$ of its own variables. The remaining peak coefficient is $1-\beta$ for fixed $0\le\beta\lt 1$. [Trimmed limits](lean/binary/TrimmedLimit.lean) and [moments](lean/binary/OccurrenceMoments.lean) are consequences of this profile.

The explicit construction uses a folded polynomial evaluation argument related to [Guruswami, Umans and Vadhan, Section 6.1](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/acm2009.pdf#page=26). Repeated occurrences of a pair require additional counting. The [finite generator check](finite/test_folded.py) compares three descriptions at toy parameters. It makes no claim about practical instance sizes.

## How much can auxiliary variables save at width two?

A projected piece $G_i$ may use $b_i$ extra bits. An assignment is accepted when it has at least one satisfying extension. The witnesses can be nonunique and private to that piece. The [projected model](lean/binary/LiftModel.lean) still measures density per **original** variable. One can charge all clauses, or count only clauses entirely on the original variables.

**The four leading constants above hold under either convention** when $b_i\le\gamma(\varepsilon)n$ and, for every fixed $\sigma\gt 0$, the nonnegative allowance satisfies $\gamma(\varepsilon)\le\varepsilon^{1-\sigma}$ for all sufficiently small rates. This includes $C\varepsilon\ln^c(1/\varepsilon)$ for any fixed $C\ge0$ and real $c$. The [four limits](lean/binary/LiftLimits.lean), [exception budgets](lean/binary/LiftQuantiles.lean) and [continuous costs](lean/binary/LiftMoments.lean) follow from a single lower profile. The largest possible allowance is open.

**Why projection matters.** The conjunction of all positive pairs on $h$ variables permits at most one zero. Give each variable a different binary string and require that its zero force that string on $\lceil\log_2 h\rceil$ bits. All clauses are binary and every one mentions an auxiliary bit. The exact projection thus costs nothing under the second convention. At $h\sim xS$ this uses about $\varepsilon n/x$ auxiliary bits across a product of blocks.

**What the hard inputs force.** Fix $0\lt x\le1$ and $0\lt\alpha\lt1$. For each sufficiently small rate there is an [explicit positive block](lean/binary/LiftExplicit.lean) on $h$ variables. Take any $m\ge1$ copies, put $n=mh$ and use their prescribed product law $\mu_m$ on solutions. If the projected union $U$ contains only solutions and

$$
\sum_i\exp(\varepsilon^{\alpha/256}b_i) \lt \mu_m(U) 2^{(1+\alpha/8)\varepsilon n},
$$

one member retains more than $(1-\alpha)x(1-x)nS/2$ original pairs. In **that same member**, more than $(1-\alpha)(1-x)n$ original variables each occur in more than $(1-\alpha)xS$ of those pairs. At $x=1$ strictness still forces one such variable. The [weighted inequality](lean/binary/LiftCurve.lean) allows arbitrary overlap. With the usual piece count and any fixed positive covered mass, [the bit cap](lean/binary/LiftFieldCap.lean) $b_i\le\varepsilon^{1-\alpha/512}n$ suffices for large $m$. The exponents are sufficient bounds.

Fixing all witnesses separately would count $2^{b_i}$ pieces. Instead choose one witness per accepted word and [restrict letters and witness bits together](lean/binary/LiftSections.lean). Few original zeros force many bits, and a bit cannot be forced to one value by too many points. For most forbidden pairs, the two sets of extensions at zero thus have no conflicting coordinates elsewhere. A [width-two clause argument](lean/binary/LiftClause.lean) forces the pair to occur literally. See [the finite examples](finite/lifts.py) or [the proof, Section 3](../manuscripts/cnf/sparsification.pdf#page=12).

## Fixed-width construction

For each fixed $k\ge2$, positive clause blocks over a prime field with $p\gt s^k$ give the following lower bound on the required clause density at sufficiently small $\varepsilon$.

$$
C\ \ge\ \left(\frac{\log_2(1/\varepsilon)}{3072\cdot k^2(k+1)\cdot \varepsilon}\right)^{k-1}.
$$

The proof bounds the fraction of a selected family of solutions accepted by one sound signed piece. With at most $\lfloor\gamma n\rfloor$ existential auxiliary variables per piece, fixing the auxiliaries shifts the rate in the bound to $\varepsilon+\gamma$. In particular $\gamma=\varepsilon$ preserves the order. See the [generator and encoding](../generator/README.md).

The [sharp zero-count inequality of Datta and Johnsen, Theorem 2.1](https://doi.org/10.1007/s10623-022-01123-2) (*Designs, Codes and Cryptography* 91(3), 747–761, 2023, [arXiv:2201.01930](https://arxiv.org/pdf/2201.01930#page=3)) gives the root-polynomial bound used here. [RootProduct.lean](../explicit/RootProduct.lean) proves the needed inequality on unordered subsets. Averaging characters over finite-field lines is classical ([Sin, Sorci and Xiang, Lemma 2.1](https://doi.org/10.1016/j.jcta.2020.105238), *J. Combin. Theory Ser. A* 173, 105238, 2020). The contribution studied here is the restricted family of polynomial graphs, its estimates for signed tests and its application to the density lower bound. The matching upper estimate is due to [Calabro, Chapter 5, equation (5.4)](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=57).

### Formal statements for the construction

- [Single pieces and exact covers](../explicit/ExplicitScaleFinal.lean) use the explicit base-two rate constant $c_k=1/(3072\cdot k^2(k+1)(k-1))$ for $p\gt s^k$. The module also handles every sufficiently large real clause budget.
- [Density bounds](../explicit/ExplicitRelease.lean) combine the explicit lower bound with the matching upper order. The family-specific bound allows a polynomial prefactor depending on the chosen block.
- [Eliminating auxiliary variables](../explicit/ExplicitAux.lean) gives the [corresponding density bounds](../explicit/ExplicitRelease.lean).
- [Signed tests](../explicit/SignedFinal.lean) control the fraction of the retained polynomial graphs accepted by one test.
- [The clause predicate](../explicit/ExplicitClassifier.lean) verifies the generator's interpolation rule, variable numbering and clause count.
- [The canonical branching tree](../UpperCanonical.lean) supplies the upper estimate. [Grid powers](../UpperReviewGrid.lean) give a separate family with a sharp density statement.

## Growing width

The [fixed-width density theorem](../explicit/ExplicitRelease.lean) establishes order $\Theta_k(S^{k-1})$ at each fixed $k$. That asymptotic alone leaves the width dependence of constants and of the admissible rate interval unspecified.

The [bound on the base](lean/width/TunedBarrier.lean) tests the candidate budget $(C/\varepsilon)^k$ at $\varepsilon=x^{-k}$, $x\ge k$. For large $k$ it forces $Cx\gt c k\ln k$ for an absolute $c\gt 0$. Choosing $x=k$ already rules out a common constant $C$ across widths on any shared interval $0\lt \varepsilon\le\varepsilon_0$. This addresses the uniform reading of the first question in [Calabro's thesis, Section 5.5](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=59).

If the interval is allowed to shrink as $\varepsilon\le\eta(k)$, the [necessary condition](lean/width/TunedBarrier.lean) and [sufficient condition](lean/width/TunedCutoffs.lean) leave a factor of order $k$ between the two scales for $\eta(k)^{-1/k}$. The claim does not rule out arbitrary exponents of order $k$ in $(1/\varepsilon)^{O(k)}$. It concerns exact representation. Even the all-true assignment satisfies all the positive hard inputs.

## Minimal certificates for the same function

A prime implicant describes a subcube of solutions. The [sharp weight bound](implicants.md) sums $((1-2^{-k})/k)^{|R|}$ over **all** prime implicants $R$ and compares it with the fraction of satisfying assignments. It requires no choice of a cover and imposes no bound on the number of certificates. For satisfiable formulas, [equality](lean/implicants/BlockEquality.lean) forces full clauses on disjoint variables.

## Allowing unlimited pieces

[Multiplicity on products of positive cliques](multiplicity.md) keeps the same original-variable and signed-piece conventions. The total number of pieces is now unrestricted. The new quantity is the maximum number accepting a common solution. This can be exponential even when a single extra clause per block suffices to make a partition possible.
