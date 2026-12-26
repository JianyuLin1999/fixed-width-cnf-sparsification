# Logarithmic hypergraph containers and the full avoidance exponent

[Paper](../manuscripts/containers/logarithmic.pdf) · [TeX](../manuscripts/containers/logarithmic/main.tex) · [中文](STATUS.zh-CN.md#超图的避边概率与指纹) · [Lean index](index.md) · [Finite checks](finite/erasure.py) · [Structural bounds](avoidance.md)

To make the probability of missing every edge at most $e^{-x}$ at cover price $T\gt0$, time $x/T+O(\ln r)$ suffices for all ranks $r\ge2$. The coefficient one of $x/T$ is exact, and the additive term has optimal order. The constants in front of $\ln r$ are large.

## The probability bound

Let $H$ be a hypergraph on a finite set $V$, with $1\le |E|\le r$ for every edge $E$. Give each vertex a price $w_v\ge0$. A test is a nonempty subset $F$ of vertices. It covers every edge containing it. Write

$$
\tau_w(H)=\min_{\mathcal G\ \mathrm{covers}\ H}
\sum_{F\in\mathcal G}\prod_{v\in F}w_v.
$$

Include each vertex independently with probability $1-e^{-tw_v}$ and let $Z_{H,w}(t)$ be the probability of containing no edge. Set $L_r=2^{58}\max(1,\lceil\log_2 r\rceil)$. The [time shift](lean/delay/DelayPower.lean) holds for every $s\ge L_r$ and $t\ge0$.

$$
Z_{H,w}(t+96s)\le e^{-t\tau_w(H)} Z_{H,w}(s)^{96}.
$$

In particular, the [all-time estimate](lean/delay/DelayBound.lean) gives

$$
Z_{H,w}(t)\le e^{-(t-64L_r)\tau_w(H)}.
$$

At $t\ge L_r$ we also have $Z_{H,w}(t)\le e^{-t\tau_w(H)/3}$. A [scalar recurrence](lean/erasure/LogRankPower.lean) improves both estimates at some intermediate times.

**Ordinary sampling.** Take $w_v=q\gt0$ and write $P_H(p)$ for avoidance at common inclusion probability $p$. The same bounds on the probability apply with $t=p/q$, since $1-e^{-tq}\le p$. For $p\lt1$ we may use the [exact time](lean/delay/DelaySpectrum.lean) $t=-\ln(1-p)/q$.

## When is the coefficient one optimal?

For $t,T\gt0$ take the supremum $A_r(T,t)$ of $P_H(tq)$ over all finite systems of rank at most $r$ with $q\gt0$, $tq\le1$ and $\tau_q(H)\ge T$. The same supremum results with [strict inequality or weighted sampling](lean/confidence/SpectrumStrict.lean). Along any sequence $t\to\infty$ with $r\ge1$ varying, [the following are equivalent](lean/erasure/LogRankCriterion.lean).

1. $\ln r=o(t)$.
2. $-\ln A_r(T,t)=(1+o(1))tT$ **uniformly over all** $T\gt0$.
3. $-\ln A_r(1,t)=(1+o(1))t$.

A singleton of weight $T$ gives the lower bound $e^{-tT}$ on the supremum. One edge of size $r$ with unit weights has price one and [avoidance probability](lean/erasure/LogRankNecessary.lean) $1-(1-e^{-t})^r\ge re^{-t}/(1+re^{-t})$. This explains why failure of the rank condition can be detected at price one.

## How much time is lost?

Define $d_r(t)$ to be the [least delay](lean/delay/DelayOptimal.lean) such that $A_r(T,t)\le e^{-(t-d_r(t))T}$ for every $T\gt0$. For $r\ge2$ and $t\gt0$ the [matching bounds in order](lean/delay/DelayGraph.lean) are

$$
\frac12\min(t,\ln r)\le d_r(t)\le\min(t,64L_r).
$$

The lower bound holds already at $T=1$. In [rank two](rank-two.md) the exact value is $\ln(2-e^{-t})$. At rank one it is zero.

The [fixed-price spectrum](confidence.md) identifies the limit $N_r(T)$ of $e^{tT}A_r(T,t)$ at each fixed rank and price. The all-time estimate gives a [rank-only exponential bound](lean/delay/DelaySpectrum.lean) $N_r(T)\le \exp(64L_rT)$. Disjoint unit edges give $N_r(m)\ge r^m$ for every positive integer $m$.

## Two conjectures and a question

Take $N=|V|$ and $0\lt q\lt\delta\lt1/2$.

- **[Campos and Cheng, Conjecture 1.3](https://arxiv.org/pdf/2612.07914v1#page=3).** If $\tau_q(H)\ge4\delta qN$, then $p\ge 2^{60}q\ln r$ suffices for $P_H(p)\le e^{-\delta pN}$. For $r\ge2$ use $L_r\le2^{60}\ln r$. The [statement in Lean](lean/erasure/LogRankAll.lean) includes rank one. An empty edge makes avoidance impossible.
- **[Campos and Cheng, Conjecture 5.2](https://arxiv.org/pdf/2612.07914v1#page=18).** One pair of maps gives $S=f(I)\subseteq I\subseteq C=g(S)$ for every independent $I$, with $|S|\le 3\cdot 2^{60}qN\ln r/\delta$ and $\tau_q(H[C])\le\delta q|C|$. Use the [bound](lean/erasure/LogRankIntensity.lean) with multiplier $3L_r$ for $r\ge2$. In rank one the empty fingerprint suffices. The [probability-to-container transfer](lean/erasure/LogRankMaps.lean) also gives the conjecture directly with factor four.
- **[Campos and Samotij, Question 7.1](https://arxiv.org/pdf/2408.06617v2#page=18).** Ask for the smallest $K\gt0$ guaranteeing $P_H(p)\le e^{-\tau_{p/K}(H)}$ at every $p\in[0,1]$ for rank at most $r$. [The upper and lower bounds](lean/erasure/LogRankQuestion.lean) give $K=L_r$ as a sufficient choice and $K\ge\ln r+\ln(e-1)$ as a necessary condition. This determines the order.

The [universality paper of Campos, P. Morris, R. Morris and Riordan](https://arxiv.org/pdf/2612.11595v2#page=33) uses the label *Conjecture 5.2* for an avoidance bound with $\ln N$. It follows from the first item since every edge has size at most $N$. The separate [one-density proof](universality.md) only needs a weaker estimate.

## One fingerprint for all prices

Let $H_i$ be hypergraphs on $V$ with ranks at most $r_i\ge1$, weights $w_{iv}\ge0$ and tolerances $0\lt\delta_i\lt3$. Take finite $b_v\ge0$ such that

$$
b_v\ge \frac{3-\delta_i}{\delta_i}L_{r_i}w_{iv}\qquad\text{for every } i,v.
$$

The index set may be infinite. [One pair of maps](lean/weightedcells/FlexSimultaneous.lean) works for every common independent set $I$. Writing $S=f(I)$ and $C=g(S)$, we have

$$
S\subseteq I\subseteq C,\qquad
|S|\le\sum_{v\in V\setminus C}b_v.
$$

Every common independent set in $[S,C]$ has fingerprint $S$. For each $i$ and each $A\subseteq C$ there is a cover of $H_i[A]$ using only tests in $A\setminus S$, with cost at most $\delta_i\sum_{v\in A\setminus S}w_{iv}$. The covers can vary with $i$ and $A$.

For example, fix one hypergraph and a cap $u_v$ at each vertex. Take one index for every price vector $0\le w\le u$. The maps depend on the caps. The cover bound uses the actual prices, even if only a few are positive. There is also a [version with a different tolerance at each vertex](lean/weightedcells/FlexFamily.lean).

## How the proof works

1. **Select both the support and the law.** Conditioning on independence can make a legal insertion too rare. At probability $1/2$ the center of a star with nine leaves has conditional probability $1/513$. Minimize a [relative entropy expression](lean/erasure/VaryAction.lean) over laws supported on downward-closed subfamilies of independent sets. In a minimizer, every legal $S$ is [present](lean/erasure/VaryInsert.lean) with probability at least $(p/256)^{|S|}$.
2. **Change the exposure.** A [reverse moment inequality](lean/erasure/EraseReverse.lean) lets us combine insertion with a decreasing event at a smaller exposure probability. For each long minimal residual, record a witness to the insertion. The [bound on the number of records per output](lean/erasure/PivotEraseFibers.lean) and a [boundary estimate](lean/erasure/KernelBoundary.lean) control their total cost.
3. **Halve the rank.** The [conditional entropy inequality](lean/erasure/KernelCarry.lean) pays for the short residuals without a fixed multiplicative loss at each step. The [recurrence](lean/erasure/LogRankRecursion.lean) recovers both subtracted entropy terms at smaller times, giving the coefficient tending to one.
4. **Use two prices.** Make copies of one block of vertices and share the rest. Given the shared input, the [success probabilities multiply](lean/delay/FiberPower.lean). A [test meeting a copied block](lean/delay/FiberTariff.lean) costs only a fraction of its original price. The rank argument with [unequal sampling rates](lean/delay/ClockRank.lean) gives a [two-price estimate](lean/delay/FiberPrices.lean).
5. **Control the time loss.** At time $s\ge L_r$ let $a_v$ be the conditional chance that adding $v$ to an independent sample preserves independence. Group vertices by this probability and use the two-price estimate to prove $\tau_w(H)\le\sum_v w_v(1-a_v^{96})$. Apply this [availability inequality](lean/delay/DelayWeighted.lean) after every legal prefix and [integrate the differential inequality](lean/delay/DelayFlow.lean).
6. **Decode.** If a local price constraint fails, refine the current interval by asking about membership in the input. A [common potential](lean/weightedcells/FlexCompose.lean) charges all refinements to the vertices removed from the container. This accounts for the absence of a factor counting the systems.

The [proof guide on page 41](../manuscripts/containers/logarithmic.pdf#page=41) lists the main declarations. The [replay instructions](verification.md) distinguish kernel checks from the finite checks of [switching and decoding](finite/expected/erasure.txt) and [replication and time shifts](finite/expected/delay.txt).

## Comparison and limits

[Campos and Cheng](https://arxiv.org/pdf/2612.07914v1#page=2) obtain a bound involving both rank and ground-set size. [Le, Theorem 1.1](https://hexagonmath.org/pdf/2612.04122v8#page=3) gives density-independent rates with additional alternatives using degree or component sizes. These can give smaller numerical bounds on structured systems. [Han and Zhan, Section 6.6](https://arxiv.org/pdf/2612.26620v1#page=33) announce a proof of Conjecture 1.3 by polynomial transfer and defer that proof to separate work. We make no priority claim for Conjecture 1.3.

The sharp rate at sampling time comparable to $\ln r$ is undetermined in general. A [further question](../manuscripts/containers/logarithmic.pdf#page=39) is whether one unit edge of size $r$ gives the exact delay at every time. This would imply $N_r(T)\le r^T$.
