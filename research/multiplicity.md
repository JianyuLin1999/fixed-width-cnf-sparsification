# Clause budgets and multiplicity of exact covers

[Exact sparsification](cnf.md) · [Proof index](index.md) · [Finite check](finite/multiplicity.py) · [Structure and partitions](partition.md) · [PDF](../manuscripts/cnf/multiplicity.pdf) · [TeX](../manuscripts/cnf/multiplicity/main.tex)

**Scope.** Working note 111b studies one input family using the original [assignment and clause definitions](lean/width/Rate.lean). The number of pieces is unrestricted. This lets us ask how many pieces must accept the same solution. The [small-rate constants](cnf.md) concern worst-case inputs and a bound on the *total* number of pieces.

## Problem

Partition $bt$ variables into $t$ blocks of size $b$. In each block include every positive binary pair. A legal assignment has either one zero (a leaf) or no zeros (the centre) in each block. There are $(b+1)^t$ solutions. A full word has one leaf in every block. The [input](lean/multiplicity/OverlapBlocks.lean) uses every variable.

A [scheme](lean/multiplicity/OverlapBalance.lean) is a finite indexed exact union of width-at-most-two CNFs, each with at most $bt-s$ clauses. All pieces use only the original variables. Signs, units and cross-block clauses are unrestricted. The load is the largest number of indices accepting any single assignment. Denote the minimum possible load by $M_b(t,s)$. A partition has load one. The [formal optimum](lean/multiplicity/OverlapEntropy.lean) takes the infimum of feasible real bounds, which gives the same value by integrality.

For $b=4$ the following exact examples illustrate the distinction.

| Budget per piece | Minimum load | Proof |
| --- | --- | --- |
| $3t$ | $2^t$ | [All blocks free](lean/multiplicity/OverlapEndpoint.lean) |
| $7t/2$ for positive even $t$ | $2$ | [Parity obstruction and two layers](lean/multiplicity/ParityCritical.lean) |
| $4t$ | $1$ | Fix every bit with a unit clause |

## The exponential rate

Fix $b\ge3$ and $t\ge1$. Let $s$ be a nonnegative integer. The problem is feasible exactly for $s\le t$. Put $p=2/b$, $x=s/t$ and

$$
D(x\Vert p)=x\ln(x/p)+(1-x)\ln((1-x)/(1-p)),\qquad B=\exp(tD(x\Vert p)).
$$

Use the continuous extension at zero and one. The [finite bounds](lean/multiplicity/OverlapSharp.lean) are

$$
\begin{aligned}
 1\le M_b(t,s)&\le b &&(x\le p),\\
 B\le M_b(t,s)&\le (tb+1)(t+1)B+1 &&(x\ge p).
\end{aligned}
$$

Consequently, along **every** feasible sequence $s_t/t\to\alpha$,

$$
 \lim_{t\to\infty}\frac{\ln M_b(t,s_t)}{t}
 =D(\max\{p,\alpha\}\Vert p).
$$

The [error bound and limit](lean/multiplicity/OverlapLimit.lean) handle both endpoints and the transition at $p$. When $b=2d$ the [exact endpoint](lean/multiplicity/OverlapEndpoint.lean) is $M_{2d}(t,t)=d^t$.

## Why the lower bound survives cross-block clauses

Start at a full word accepted by a sound piece. [Mark one variable per clause](lean/multiplicity/OverlapPins.lean) by choosing a true literal. For a positive pair within one block with both entries true, mark the block's unique zero instead. A true unmarked variable could be flipped to false, creating a second zero in its block without violating the piece. Thus at least $s$ zeros remain unmarked. Any subset of them can be turned into centres simultaneously.

For any one of these blocks, fix the other entries arbitrarily. If two different leaves are accepted, setting both positions to zero must violate a clause. The two accepted fillings force that clause to be [precisely the positive pair](lean/multiplicity/OverlapFibres.lean). Three possible leaves would include two other than the original one. That pair would have marked the original zero. Hence [at most two leaves](lean/multiplicity/OverlapFace.lean) can be restored in each such block.

Choose $s$ erasable coordinates per full word. Weight a retained coordinate by $a$ and an erased one by $c$. In a fixed piece, a resulting pattern with $k$ centres has at most $2^k$ preimages, since each erased coordinate could be restored individually. For every cover of load at most $L$ this gives the [weighted count](lean/multiplicity/OverlapLower.lean)

$$
 b^t a^{t-s}(a+c)^s\le L(ba+2c)^t,\qquad a,c\ge0.
$$

When $x\ge p$, set $a=(1-x)/(1-p)$ and $a+c=x/p$. The resulting lower bound is $B$.

For the upper bound, a row selects a pair in each block. Partition each alphabet into the pair with its centre, costing $b-1$ clauses, and singleton outside leaves costing $b$. Keep products with at least $s$ flexible blocks. These [pieces within a row](lean/multiplicity/OverlapConvert.lean) are disjoint. When $x\le p$, the $b$ rows constantly equal to a cyclic pair suffice by averaging. Otherwise [random rows](lean/multiplicity/OverlapArray.lean) and the [binomial mode estimate](lean/multiplicity/OverlapMode.lean) suffice.

## A stronger obstruction for partitions

For the solution set $S$ of **any** signed width-two formula on $n$ variables with at most $n-s$ clauses, put $A(S)$ equal to the number of solutions with an even number of zeros minus the number with an odd number. Then

$$
 3^s|A(S)|\le |S|.
$$

The [inequality](lean/multiplicity/ParityPartition.lean) persists under disjoint unions. A product of disjoint positive pairs [attains equality](lean/multiplicity/ParitySharp.lean). One proof first branches on variables occurring with both signs. In the remaining sparse part choose a [minimal set](lean/multiplicity/ParitySparse.lean) of variables incident to fewer clauses than its cardinality. All those clauses lie inside that set. An isolated bit cancels the sum. At a leaf, two choices in the balanced branch [accompany every assignment](lean/multiplicity/ParityTriple.lean) in the other branch. Deleting the entire set loses just one unit of saving.

For the block input [the counts](lean/multiplicity/ParityBlocks.lean) give $3^s(b-1)^t\le(b+1)^t$ as a necessary condition for a partition. For $b=4$ its least feasible clause budget $P_t$ satisfies

$$
 (4-\ln(5/3)/\ln3)t\le P_t\le4t-\lfloor 2t/5\rfloor.
$$

The upper bound uses a [three-block partition](lean/multiplicity/TilingGray.lean) and a [five-block partition](lean/multiplicity/TilingFive.lean) in groups. Both certificates have Lean proofs and independent [truth-table checks](finite/README.md). See [Structure and partitions](partition.md) for a disjoint refinement theorem, the exact load when saving one clause, and the largest saving in the joint limit of growing blocks. The general fixed-$b$ partition threshold remains open.

## Context

Critical clauses and Hamming neighbours appear in [Paturi, Pudlák and Zane](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/PaturiPudlakZane_1997_focs.pdf#page=3). Alternating counts of independent sets on trees have a classical bound in [Levit and Mandrescu, Theorem 2.4](https://arxiv.org/pdf/0904.4819#page=6). The random covering argument and binomial estimate are standard. The question here is whether arbitrary signed pieces can improve on the exponential rate of the row construction. The lower bound rules this out on the specified family. The sharp subexponential factor remains open.
