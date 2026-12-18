# Structure of signed pieces below one clause per variable

[Load of covers](multiplicity.md) · [Proof index](index.md) · [Independent test](finite/stars.py) · [PDF](../manuscripts/cnf/multiplicity.pdf) · [TeX](../manuscripts/cnf/multiplicity/main.tex)

Working note 111b uses the original model of signed width-at-most-two formulas on a fixed set of variables. The size of the indexed family is unrestricted. The **load at a point** is the number of indices accepting it, including any repetitions. There are two different inputs below.

- Sections 1 and 2 apply to **any** target set $S\subseteq\{0,1\}^n$, even if $S$ has no single 2-CNF description.
- Sections 3 and 4 use only [products of positive cliques](multiplicity.md#problem). There the entire test for one saved clause has a closed expression.

## 1. A disjoint refinement

Suppose each piece has at most $n-s$ clauses. An atom consists of a centre and $s$ nonempty, pairwise disjoint groups of bit positions of size at most two. In each group allow independently either no change or one flip from the centre. Bits outside all groups are fixed. Each group contributes an edge or a three-vertex path.

**Theorem.** Every signed piece of width at most two and cost at most $n-s$ has a partition into such atoms. Each atom itself has a formula of cost $n-s$. Replacing all the pieces in any indexed cover preserves the load **at every point**. The total number of pieces can increase, so this reduction does not preserve the size constraint of the [small-rate problem](cnf.md).

| Part of the argument | Lean source |
| --- | --- |
| [Definition of the groups and permitted bit changes](lean/multiplicity/BistarShape.lean) | `Shape`, `Guide`, `box` |
| [Disjoint decomposition](lean/multiplicity/BistarInduction.lean) | `normal_form` |
| [Encoding an atom by positive or negative units and pairs](lean/multiplicity/BistarEncode.lean) | `formula_test`, `formula_width`, `formula_budget` |
| [Equal loads](lean/multiplicity/BistarRefine.lean) and [representation theorem](lean/multiplicity/BistarEquivalence.lean) | `refine_family`, `exact_iff` |

**Proof outline.** Keep fixed bits in the ambient space and count only remaining free variables. A bit occurring with both signs permits a split into two values, deleting a satisfied clause in either branch. An isolated bit gives an edge factor. Otherwise, find a minimal set $X$ of free bits incident to fewer clauses than bits. By minimality exactly $|X|-1$ clauses meet it and each contains two distinct bits in $X$. Hence they are entirely inside $X$.

Choose a leaf bit $i$ with unique neighbour $j$. Fix the other bits of $X$. When this fibre is nonempty, setting both $i,j$ to the values satisfying their literals in the pair is allowed, since each bit occurs with only one sign. With $j$ good, $i$ is free. With $j$ bad, $i$ is forced and other clauses may rule out that choice. These [two possible fibres](lean/multiplicity/BistarLeaf.lean) provide one factor. The remaining formula outside $X$ saves at least $s-1$ clauses. Apply induction. For the converse, a two-bit group needs one clause forbidding the opposite corner and a one-bit group needs none.

## 2. Saving one clause

Write $N_S(T)$ for points in $S$ adjacent in the cube to some member of $T$. It may intersect $T$. For an integer $L\ge0$, the [exact criterion](lean/multiplicity/BistarCriterion.lean) for a cover of load at most $L$ with at most $n-1$ clauses per piece is

$$
        |T|\le 2L\, |N_S(T)| \quad\text{for every } T\subseteq S.
$$

Necessity follows by [summing over the atoms](lean/multiplicity/BistarNeighbour.lean). In the opposite direction Hall gives an [injection](lean/multiplicity/BistarHall.lean) taking $x$ to a neighbour $f(x)$, a label among $L$ labels, and one bit.

Choose a set $Z$ of centres with $Z=f(S\setminus Z)$. To do this, let $F(X)=f(S\setminus X)$. The map $F^2$ is monotone. Let $X$ be a fixed point of $F^2$ and put $Y=F(X)$. The even vertices of $X$ and odd vertices of $Y$ together give [the desired set](lean/multiplicity/BistarCentres.lean), because every arrow reverses parity. Group the leaves $x\notin Z$ with the same centre and label. Each nonempty group has size at most two. Together with its centre it gives [one atom](lean/multiplicity/BistarSlots.lean). Each leaf is covered once and each centre at least once and at most $L$ times.

The graph step is a bipartite instance of the classical theory of bounded star factors. See [Amahashi and Kano, 1982](https://doi.org/10.1016/0012-365X(82)90048-6). The formal proof is self-contained. The mathematical point for CNFs is that even arbitrary signed and interacting pieces admit the refinement in Section 1.

## 3. An exact value on blocks

For $t,b\ge1$ set $V=(b+1)^t$, $D=(b-1)^t$. For $b=1$ the input uses a declared set of variables. For all these parameters, the [least load at one saving](lean/multiplicity/BistarMinimum.lean) is

$$
  M_b(t,1)=\left\lceil\frac{V+D}{2(V-D)}\right\rceil .
$$

Indeed the parity classes have sizes $(V+D)/2$ and $(V-D)/2$ in some order. They satisfy [normalized matching](lean/multiplicity/BistarBalanced.lean). For either ordering $P,Q$ of the two classes, if $f(x)\le g(y)$ for every one-bit step $x\sim y$, then

$$
 |Q|\sum_{x\in P}f(x)\le |P|\sum_{y\in Q}g(y).
$$

An induction adding one block compares within the centre and leaf slices, then on the edges joining them. The [linear combinations](lean/multiplicity/BistarSums.lean) have nonnegative coefficients. Apply the result in both orders to the indicators of $T$ and $N_S(T)$. This [reduces the test](lean/multiplicity/BistarSharp.lean) to the two whole classes. A partition exists at this budget exactly when $3D\le V$.

## 4. How much a partition can save

For $b\ge2$ denote the largest possible saving in a partition by $s_*(t,b)$. Put $m=\lceil(b+1)\ln(3)/2\rceil$. Then

$$
 \lfloor t/m\rfloor\le s_*(t,b)\le\frac{t}{\ln3}\ln\frac{b+1}{b-1}.
$$

Use the [parity inequality](lean/multiplicity/ParitySharp.lean) for the upper bound. Section 3 gives one saving per $m$ blocks. [Take products](lean/multiplicity/BistarRepeat.lean) and pin leftover bits. The [finite bounds](lean/multiplicity/BistarWindow.lean) give the [joint limit](lean/multiplicity/BistarLimit.lean)

$$
               \frac{b\,s_*(t,b)}{t}\longrightarrow\frac{2}{\ln3}
        \qquad(b\to\infty,\ t/b\to\infty).
$$

This limit concerns load one. The row construction in the [load bounds](multiplicity.md) allows load up to $b$, which grows in this regime.

For $b=4$ we use two exact partitions. A SAT search helped find the second. The recursive [certificate theorem](lean/multiplicity/TilingCertificate.lean) verifies both partitions without trusting the solver.

| Blocks | Clauses per piece | Pieces in witness | Lean certificate | Truth table checked separately |
| --- | --- | --- | --- | --- |
| 3 | 11 | 43 | [Gray cycle](lean/multiplicity/TilingGray.lean) | [4,096 assignments](finite/expected/multiplicity.txt) |
| 5 | 18 | 382 | [Five blocks](lean/multiplicity/TilingFive.lean) | [1,048,576 assignments](finite/expected/stars.txt) |

In groups of five save two clauses. When three or four blocks remain, save one more. With $P_t=4t-s_*(t,4)$ the [result](lean/multiplicity/TilingJoin.lean) is

$$
 (4-\ln(5/3)/\ln3)t \le P_t \le 4t-\lfloor 2t/5\rfloor .
$$

In particular $P_1,\ldots,P_6$ are $4,8,11,15,18,22$. The optimum number of pieces in these small partitions is not asserted. The general partition threshold for fixed $b$ and the load at all finite intermediate budgets remain open.
