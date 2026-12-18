# Exact CNF sparsification

[Research guide](README.md) · [Original fixed-width result](../README.md) · [Other representation models](representations.md) · [PDF](../manuscripts/cnf/sparsification.pdf) · [TeX](../manuscripts/cnf/sparsification/main.tex)

## What is being optimized?

The input is a CNF with clauses of width at most $k$. Remove tautological clauses and count the $n$ variables that occur. For fixed $k$ and $\varepsilon>0$, allow up to $A(1+n)^d 2^{\varepsilon n}$ output CNFs of width at most $k$ on the original variables, where $A,d$ are independent of $n$ and the input. Their union must reproduce **all** satisfying assignments. Pieces may overlap and use both signs, including clauses across blocks. The cost is the largest cost of any piece.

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

**Why do the first and third coefficients differ?** For each fixed $0<x\le 1$, positive inputs can force a single piece to retain roughly $(1-x)n$ variables with at least $xS$ occurrences each in original pairs. Summing degrees and dividing by two gives the coefficient $x(1-x)/2$ for clauses per variable. It peaks at $x=1/2$. Letting $x$ approach one instead forces high peak occurrence. At the endpoint one must keep the slack in the formal inequalities. The upper argument lets the value of $x$ depend on the output piece.

The optimization in $x$ is elementary. Two substantive steps are controlling mixed-sign rewrites that use several blocks and connecting the accumulated branching budget to the degree on the remaining variables. Read the [lower envelope](lean/binary/EnvelopeLower.lean) alongside the [partition](lean/binary/EnvelopeTree.lean). An equivalent way to read the profile is to allow each piece to exempt a fraction $\beta<1$ of its own variables. The remaining peak coefficient is $1-\beta$ for fixed $0\le\beta<1$. [Trimmed limits](lean/binary/TrimmedLimit.lean) and [moments](lean/binary/OccurrenceMoments.lean) are consequences of this profile.

The explicit construction uses a folded polynomial evaluation argument related to [Guruswami, Umans and Vadhan, Section 6.1](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/acm2009.pdf#page=26). Repeated occurrences of a pair require additional counting. The [finite generator check](finite/test_folded.py) compares three descriptions at toy parameters. It makes no claim about practical instance sizes.

## Growing width

The [v1.2.0 result](../explicit/ExplicitRelease.lean) establishes order $\Theta_k(S^{k-1})$ at each fixed $k$. That asymptotic alone leaves the width dependence of constants and of the admissible rate interval unspecified.

The [new bound on the base](lean/width/TunedBarrier.lean) tests the candidate budget $(C/\varepsilon)^k$ at $\varepsilon=x^{-k}$, $x\ge k$. For large $k$ it forces $Cx>c k\ln k$ for an absolute $c>0$. Choosing $x=k$ already rules out a common constant $C$ across widths on any shared interval $0<\varepsilon\le\varepsilon_0$. This addresses the uniform reading of the first question in [Calabro's thesis, Section 5.5](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=59).

If the interval is allowed to shrink as $\varepsilon\le\eta(k)$, the [necessary condition](lean/width/TunedBarrier.lean) and [sufficient condition](lean/width/TunedCutoffs.lean) leave a factor of order $k$ between the two scales for $\eta(k)^{-1/k}$. The claim does not rule out arbitrary exponents of order $k$ in $(1/\varepsilon)^{O(k)}$. It concerns exact representation. Even the all-true assignment satisfies all the positive hard inputs.

## Allowing unlimited pieces

[Multiplicity on products of positive cliques](multiplicity.md) keeps the same original-variable and signed-piece conventions. The total number of pieces is now unrestricted. The new quantity is the maximum number accepting a common solution. This can be exponential even when a single extra clause per block suffices to make a partition possible.

## Review checks

1. Inspect the order of the infimum and limit, the input convention and the polynomial factor.
2. Try mixed signs and implications joining distinct blocks before assuming that a sound piece must copy input pairs.
3. Track the choice of a piece in the profile argument. The same piece carries the lower degree witness for a given input. Changing $x$ can change the input.
4. Substitute $x=k$ directly in the uniform obstruction. Compare the quantifiers with the [fixed-width upper bound in Calabro, Chapter 5](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=57).
