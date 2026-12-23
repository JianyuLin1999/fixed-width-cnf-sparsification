# Projection, typical inputs and adaptive deletion

[Research guide](README.md) · [Exact worst-case model](cnf.md) · [Manuscripts](../manuscripts/README.md#projection-and-typical-inputs)

A projected piece accepts an assignment of the original variables if **some** witness on its auxiliary variables satisfies the piece. Projecting, admitting error, choosing a typical input, and counting a dictionary instead of clauses change different parts of the problem.

## Worst-case projection

For **exact width-two covers** with $\operatorname{poly}(n)2^{\varepsilon n}$ pieces, the sharp clause coefficient $1/8$ and peak coefficient $1$ persist even with $\varepsilon n\ln^c(1/\varepsilon)$ auxiliary bits per piece for each fixed $c\ge0$. See the [full allowance and weighted lower bound](cnf.md#how-much-can-auxiliary-variables-save-at-width-two) and the [Lean statement](lean/binary/LiftLimits.lean). These bounds use sound pieces. The more general estimates below allow two-sided error and control orders of growth.

Fix $k\ge2$. A union of at most $\lfloor e^s\rfloor$ pieces represents the target solution set $S$ with symmetric difference at most $\delta_* |S|$, where $0\le\delta_*\lt 1-1/n$. Witness multiplicities do not count. The cost of a union is its maximum piece cost. Put

$$
z=\max(1,s),\quad x=\min(n,(n/z)\ln(en/z)),\quad P=nx^{k-1},
$$
$$
D=\ln(en/x),\qquad D_a=D+\ln(1+\min(a,n^k)/n).
$$

Uniformly for $0\le s\le c_kn$ with $c_k\gt 0$ sufficiently small and for sufficiently large $n$, the optimal worst-case clause count per piece of width at most $k$ with at most $a$ existential variables is $\Theta_k(PD/D_a)$. The least log size of a universal dictionary is $\Theta_k(PD)$.

Read [`Robust.all_scales`](lean/projection/LinkedSharp.lean) and expand [`Upper.Sharp` and `Bounds`](lean/projection/AllScales.lean) before specializing a budget. The [tree bridge](lean/projection/IndexedTree.lean) supplies the upper-bound hypothesis using the [fixed-width branching tree](../UpperCanonical.lean). A dictionary is fixed **before** seeing an input. Members used in the union may be selected afterwards. A hard input for one dictionary can differ from a hard input for another. The fixed-output-width formula does not settle simultaneous unrestricted witness and output-width budgets.

## Typical inputs

In the dictionary problem, include each possible positive clause of size $k$ independently with probability one half. Put $V=\binom nk$, $R=((k-1)!\log_2 n)^{1/(k-1)}$ and allow $\ln M=(\alpha+o(1))R$ for a nonnegative fixed $\alpha$. At fixed positive relative error below one the leading log dictionary size in **bits** is $(e^{-k\alpha}+o(1))V$. At zero error the $k\ge3$ coefficient becomes $\exp(-k\alpha/k^{1/(k-1)})$. The graph case has a separate transition.

- Read the [profile and error conditions](lean/typical/ProfileLaw.lean) and the [first graph window](lean/typical/WindowLaw.lean). Check the constraint on $\alpha$ before invoking a particular sharp-profile lemma at width two.
- The dictionary is a family of possible sets. An efficient implementation or an extension to other distributions needs its own proof.
- In the related [adaptive deletion problem](lean/typical/SharpDeletion.lean) the adversary sees $G(n,1/2)$ before choosing edges to remove. The uniform estimate concerns clique sizes between $\log_2 n$ and $\gamma\log_2 n$ for fixed $1\lt \gamma\lt 2$, with a small deletion parameter. It does not give a full curve at every budget.

## A single projected piece with an auxiliary budget

Now include each positive $k$-clause independently with fixed probability $0\lt p\lt 1$ and ask for **exact** projection by one CNF of width at most $k$. If $g=\min(a,n^k)/n\to\infty$, the optimal clause count with high probability is

$$
(H(p)+o(1))\frac{\binom nk}{k\ln g},
\qquad H(p)=-p\ln p-(1-p)\ln(1-p).
$$

For $k\ge3$ the bound can also be achieved with unique witnesses. At $k=2$ uniqueness forces the full count of the original input clauses. See [`entropy_match`](lean/typical/EntropyMatch.lean), [`uniform_entropy`](lean/typical/UniformEntropy.lean) and [`unique_binary`](lean/typical/ExactBinary.lean). This is a different objective from selecting an input-dependent union of many approximating pieces.
