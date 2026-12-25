# The high-confidence cost in the Park–Pham theorem

[Research guide](README.md) · [General avoidance bounds](avoidance.md) · [Independent finite check](finite/confidence.py) · [PDF](../manuscripts/probability/confidence.pdf) · [TeX](../manuscripts/probability/confidence/main.tex)

## Uniform sampling

Let $H$ have nonempty edges of size at most $r\ge1$. Let $\tau_q(H)$ be the minimum cost of [a family of nonempty tests](avoidance.md), paying $q^{|F|}$ for a test $F$. For $0\lt \varepsilon\lt 1$ and $q\gt 0$, if $\tau_q(H)\ge1/2$ then

$$
q\left(4\log_2 r+2\ln(1/\varepsilon)+30\right)\le p\le1
\quad\Longrightarrow\quad
\Pr(W_p\text{ contains no edge of }H)\le\varepsilon .
$$

The implication is [`Precision.bernoulli`](lean/confidence/ConfidenceProduct.lean). The threshold uses two different logarithm bases. The coefficient $2$ multiplies the **natural** logarithm. In base two it would be $2\ln 2$.

**Which part is optimal?** Fix a rank bound $r\ge1$. No constant $0\le c\lt 2$ and no fixed nonnegative additive term $a$, even one depending on $r$, suffice in $p=q(a+c\ln(1/\varepsilon))$. [`Precision.sharp`](lean/confidence/ConfidenceSharp.lean) allows arbitrarily small error and even enforces strict cost greater than one half. This example has rank one, which is permitted by the upper bound on rank. The result leaves the best rank coefficient and additive term open.

The lower example is elementary. Take $n$ singleton edges and $q=T/n$ with $T\gt 1/2$ close enough to $1/2$ that $cT\lt 1$. At $p=qt$ the avoidance probability is $(1-Tt/n)^n$, approaching $e^{-Tt}$ for fixed $t$. Choose the error first, then $n$ large. The work in the result is the upper estimate for arbitrary families.

## Weighted sampling and the proof

Give each vertex weight $w_v\gt 0$, pay $\prod_{v\in F}w_v$ per test, and denote the minimum by $\tau_w$. Include $v$ independently with probability $1-e^{-t w_v}$. Write $Z(t)$ for the probability of avoiding all edges. If $0\le T\le\min(1/2,\tau_w)$ and $r\le2^h$, then for $t\ge0$

$$
Z(t)\le\exp(2h+13-tT).
$$

See the [model](lean/confidence/ConfidenceBudget.lean), [dyadic and real-log estimates](lean/confidence/ConfidenceFinal.lean) and [product formula](lean/confidence/ConfidenceProduct.lean). For $w_v=q$ and $t=p/q$, monotonicity and $1-e^{-p}\le p$ transfer this bound to ordinary sampling.

The proof first uses the derivative of $-\ln Z(t)$ to handle moderate times at a given rank. For longer times, optimize a cover at inflated weights and isolate its singleton vertices $S$. For each $v\in S$, take the edges meeting $S$ exactly at $v$ and remove $v$. A cheap cover of this link would replace the singleton by tests containing $v$ and reduce the original cost. Thus each such link costs at least one at the inflated weights, unless it has an empty edge. On the branch missing $S$, the remaining tests have length at least two and gain a second factor from inflation. A rank reduction with retries makes the accumulated cost logarithmic in the rank.

| Step | Proof |
| --- | --- |
| Estimate a derivative and integrate it | [Slope](lean/confidence/ConfidenceSlope.lean), [speed](lean/confidence/ConfidenceSpeed.lean) |
| Replace a singleton, then split on whether any singleton is hit | [Exclusive links](lean/confidence/ConfidencePrivate.lean), [split](lean/confidence/ConfidenceSplit.lean), [transfer](lean/confidence/ConfidenceBoost.lean) |
| Charge failed reductions and sum the schedule | [Retries](lean/confidence/ConfidenceRetry.lean), [induction](lean/confidence/ConfidenceInduction.lean) |

## A larger cost range and near equality

For $M\ge1$, set $L=8M+\ln(1+t)$ and $B=9h+2L(1+\ln(1+t/(2L)))$. For $0\le T\le\min(M,\tau_w)$ the [relative estimate](lean/confidence/ConfidenceTensor.lean) gives $Z(t)\le\exp[-(t-2B)T]$. When $M+\ln r=o(t)$, choosing $h=\lceil\log_2 r\rceil$ yields a relative loss tending to zero in the exponent. For $M=1$ and $t\ge8B$, [the correction bound](lean/confidence/ConfidenceCorrection.lean) gives

$$
Z(t)\le e^{-t\tau_w}+e^{-t+6B}.
$$

[`Precision.stability`](lean/confidence/ConfidenceStability.lean) describes near equality under additional separation and slack inequalities. It supplies a set of singletons, bounds the price of covering what remains and controls the probability of a mismatch with simply missing those singletons. Inspect the finite hypotheses before passing to a limit. The statement does not classify all equality cases at cost one.

## The first two terms of the worst probability

For fixed $r\ge1$ and $0\lt T\le1$, let $A_r(T,t)$ be the supremum of the Bernoulli avoidance probability over all finite instances with rank at most $r$, $\tau_q(H)\ge T$ and $p/q=t$. The ground set, edges, $q$ and $p$ may depend on $t$. Then

$$
\lim_{t\to\infty}e^t\left(A_r(T,t)-e^{-tT}\right)=r-1 .
$$

At $T=1$ the terms coincide and the leading coefficient is $r$. Below one, the same statement holds with strict cost $\gt T$. Read the [definition and two-sided estimate](lean/confidence/PeakSupremum.lean), the [limit](lean/confidence/PeakLimit.lean) and its [consequence for confidence levels](lean/confidence/PeakInversion.lean). A single fixed hypergraph need not realize the limit.

**Finite version.** If $0\lt z\le1/64$, $rz\le1$, $tz^{20}\ge8192(r+1)$ and $T\in[z,1-2z^2]\cup\lbrace 1\rbrace$, then

$$
r-1-3z\le e^t\left(A_r(T,t)-e^{-tT}\right)\le r-1+10z .
$$

The time requirement is large. The estimate leaves a gap for moving costs just below one. The upper bound also holds for the weighted avoidance probability with $\tau_w(H)\ge T$.

**Why the coefficient is attainable.** Use all transversals of disjoint classes of sizes $\lfloor Tn\rfloor+1,n,\ldots,n$ with $q=1/n$, $p=t/n$. A uniform transversal certifies the cost lower bound. At fixed $t$ the chance of missing a class tends to $1-(1-e^{-tT})(1-e^{-t})^{r-1}$ as $n$ increases. See the [finite construction](lean/confidence/PeakBoxes.lean) and [estimates](lean/confidence/PeakMatch.lean).

**Why it is an upper bound.** Give singleton tests a small [discount](lean/confidence/PeakDiscount.lean). When the minimizing family has enough singleton mass, avoiding all those sites accounts for at most the first exponential plus a small error. Hitting one site forces a lower-rank link to be avoided. At cost near one it is crucial to keep the original avoidance event in this induction. A [weighted hit count](lean/confidence/PeakCount.lean) and its [exponential moment](lean/confidence/PeakMoment.lean) make that possible. When the singleton mass is small, comparing the discounted and inflated optima pays for the full estimate. See the [joint induction](lean/confidence/PeakPartners.lean), the [second term](lean/confidence/PeakSecondary.lean) and [small-instance checks](finite/correction.py).

For $h\ge12$, $r\le 2^h$ and $d_h=4h+O(1)$ as specified in [the delay estimate](lean/confidence/PeakDelay.lean), the [all-time estimate](lean/confidence/PeakPolynomial.lean) gives $Z(t)\le e^{-t\tau_w(H)}+e^{4d_h-t}$ for every $t\ge0$. The absolute constant is large. For $\tau_w(H)\gg1$ the error can dominate the first term, so this gives no uniform large-cost exponent.

For rank at most two, [the exact bound at every positive time](rank-two.md) gives $A_2(m,t)=(2e^{-t}-e^{-2t})^m$ at each nonnegative integer $m$. At a noninteger threshold $T$ the logarithmic deficit from the same formula with exponent $T$ has order $\operatorname{dist}(T,\mathbb Z)$ at fixed $t$.

## Context and limitations

[Park and Pham](https://arxiv.org/abs/2203.17207) proved the expectation-threshold theorem. [Bell, Theorem 3](https://arxiv.org/pdf/2210.03691#page=2) already obtained the optimal order in both parameters. [Tran and Vu, Section 4](https://arxiv.org/pdf/2303.02144#page=5) also give an error-dependent bound and a slightly smaller asymptotic rank coefficient in their regime. An [aiXiv draft](https://aixiv.online/abs/2612.02573) discusses explicit constants. The comparison here concerns the confidence coefficient and the two-term supremum.

A bound at cost $1/2$ cannot by itself give an exponent proportional to an arbitrarily large cover cost. Nor does a high-time limit prove a finite multiplier of order $\log r$ uniformly over that cost. See the [scope of our estimates and the separate announcement for avoidance](avoidance.md#open-range).
