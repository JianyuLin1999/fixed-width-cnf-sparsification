# Prime implicants and the measure of a signed CNF

[Theorems](README.md) · [Paper](../manuscripts/cnf/implicants.pdf) · [TeX](../manuscripts/cnf/implicants/main.tex) · [Lean proofs](lean/implicants) · [Finite checks](finite/implicants.py)

A **prime implicant** is a consistent partial assignment that forces the formula and loses that property on deleting any specified literal. Every satisfying assignment extends at least one such certificate, and may extend many. How much weight can we give each certificate while keeping their total within the probability of satisfaction?

## Sharp weight and equality

Consider a CNF $\Phi$ on $n$ variables with clauses of width at most $k$, where $k\ge1$. Treat clauses and the formula as sets, and discard tautologies. Let $\mathcal P$ be the family of prime implicants and $N_{\mathrm{sat}}$ the number of satisfying assignments. For a uniform random assignment, the [sharp bound](lean/implicants/BlockUniform.lean) is

$$
a=\frac{1-2^{-k}}{k},\qquad M=\sum_{R\in\mathcal P}a^{|R|}\le P=\frac{N_{\mathrm{sat}}(\Phi)}{2^n}.
$$

- A single full clause [forces the base](lean/implicants/BlockBest.lean). Its $k$ singleton certificates have total weight $ka$.
- [Equality](lean/implicants/BlockEquality.lean) holds exactly for unsatisfiable formulas and for families of full clauses on disjoint variables, including the empty conjunction.
- For any subfamily of certificates its total weight is at most the probability of extending a certificate in that subfamily. There is also a [version with biases and rewards](lean/implicants/BlockSigned.lean).

## Shared variables and signs

For two clauses $E,F$, let $s$ count variables shared with the same sign and $b$ those shared with opposite signs. Pair a clause with itself if desired. Define

$$
L(E,F)=k^2-ks-(|E|-s)(|F|-s)+b.
$$

For any collection of pairs with **disjoint sets of literals** $E_i\cup F_i$ across indices, the [product bound](lean/implicants/BlockClauses.lean) gives

$$
P\ge M\prod_i\left(1+\frac{L(E_i,F_i)}{5k^2}\right).
$$

This permits different pairs to share a variable with opposite signs. Extra clauses may be arbitrary. A short clause costs $L(E,E)=k(k-|E|)$. For two full clauses $L=s(k-s)+b$.

If the formula consists of two full clauses and $k\ge2$, the [two-sided estimate](lean/implicants/BlockPairSharp.lean) is

$$
\frac{L}{5k^2}\le\frac{P}{M}-1\le\frac{2L}{k^2}.
$$

Thus a single shared variable costs order $1/k$ with the same sign and order $1/k^2$ with opposite signs. For instance, $(x\lor y)\land(x\lor z)$ has $P=5/8$ and $M=33/64$. Replacing the second $x$ by $\neg x$ gives $P=1/2$ and $M=27/64$. The relative gaps are $7/33$ and $5/27$.

## Why a product bound is possible

First sample all literals independently. Prime implicants are precisely the [consistent minimal hitting sets](lean/implicants/BlockPrime.lean) of the clauses. For a family of rows and independent inclusion probabilities $p_v$, any weights $q_v\ge0$ satisfying

$$
\sum_{v\in S} q_v\le 1-\prod_{v\in S}(1-p_v)
\qquad(S\subseteq E,\ E\text{ a row})
$$

give a [lower bound on the expected maximum](lean/implicants/BlockPeak.lean). Assign each minimal hitting set $R$ a reward $b_R\ge0$. The expected maximum reward among those contained in the sample, with zero for an empty list, is at least $\sum_R b_R\prod_{v\in R}q_v$. The conditions are [necessary for a rule covering every system of subrows](lean/implicants/BlockOne.lean).

The proof [queries a row](lean/implicants/BlockAdaptive.lean) in an order chosen using the remaining rewards. For fair bits it retains the slack of the successful branch and uses it [on a second query](lean/implicants/BlockCross.lean). Disjoint sets of queries [multiply the improvement](lean/implicants/BlockPack.lean). Finally [coupling opposite signs](lean/implicants/BlockCouple.lean) can only increase the expected maximum for consistent certificates.

The estimates compare **weighted** certificate counts with the measure of the function. For a different question about how sparse the pieces of an exact union can be, see [CNF sparsification](cnf.md).
