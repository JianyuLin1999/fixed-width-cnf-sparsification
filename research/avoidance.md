# Integral covers, avoidance and containers

[Research guide](README.md) · [Application to universality](universality.md) · [Sharp confidence coefficient](confidence.md) · [Bounds](../manuscripts/containers/bounds.pdf) · [Supplements](../manuscripts/README.md#integral-covers-and-containers)

Let $H$ be a hypergraph on $W$, with $N=|W|$, no empty edge, and edges of size at most $r$. A test is a nonempty set of vertices. A cover is a family of tests such that every edge contains at least one test. For $q>0$ let

$$
\tau_q(H)=\min_{G\text{ covers }H}\ \sum_{F\in G} q^{|F|}.
$$

This is an integral cost, with no truncation at one. Tests contained in no edge can be discarded. [`Covers`](lean/containers/FragmentCover.lean) makes that convention explicit. Write $W_p$ for independent sampling at probability $p$, and $Z_H(p)$ for the probability that $W_p$ contains no edge.

## Strongest general estimates in this snapshot

For integers $h\ge1$, $\ell\ge0$ with $r\le 2^h$, define

$$
C_{\ell,h}=\sum_{i=0}^{h-1}\min\{2^i,\max(1,\ell-i)\}.
$$

The summand and the sum are [`due`](lean/methods/BarrierBlockCost.lean) and [`stageCost`](lean/methods/BarrierPotential.lean).

**Avoidance.** If $4096 C_{\ell,h}q\le p\le1$, then

$$
Z_H(p)\le\exp\left(-\frac{p}{3q}\min\{\tau_q(H),2^\ell/3\}\right).
$$

See [`Barrier.clipped` and `density`](lean/methods/BarrierTail.lean). In particular $\tau_q(H)\ge3\delta qN$ and $9\delta qN\le 2^\ell$ give the desired exponent $\delta pN$. A threshold above one gives no allowed $p$.

**Containers.** For $0<\delta\le1$ and $\delta qN\le2^\ell$ there are two maps $f,g$ working simultaneously for all independent sets $I$. For $S=f(I)$ and $A=g(S)$ they give

$$
S\subseteq I\subseteq A,\qquad
|S|\le 2048 C_{\ell,h}(q/\delta)(N-|A|),\qquad
\tau_q(H[A])\le\delta q|A|.
$$

Read the stronger [`route`](lean/methods/BarrierMaps.lean) statement for the charge against removed vertices. The [`maps`](lean/methods/BarrierMaps.lean) corollary uses $N$ in the fingerprint bound. The terminal cost is measured on the actual container.

**A simpler version for applications.** For integers $j,h\ge1$ with $N\le2^j$ and $r\le2^h$, the sufficient condition $4096 jh q\le p\le1$ yields $Z_H(p)\le\exp[-p\tau_q(H)/(3q)]$. [`RatioBound.logarithms`](lean/avoidance/RatioScale.lean) is the version used in the [random graph application](universality.md).

For rank at most two there is also [an estimate with a sharp correction term at high sampling intensities](rank-two.md). Its time threshold is independent of the cost.

## Open range

[Campos and Cheng, Conjectures 1.3 and 5.2](https://arxiv.org/pdf/2612.07914v1#page=3) seek a multiplier of order $\log r$ for avoidance and [fingerprints](https://arxiv.org/pdf/2612.07914v1#page=18), with $0<q<\delta<1/2$. Their probability hypothesis is $\tau_q(H)\ge4\delta qN$.

**Scope as of 18 December 2026.** [Han and Zhan, Section 6.6](https://arxiv.org/pdf/2612.26620v1#page=33) announce a proof of Conjecture 1.3 and defer the argument to separate work. The announcement concerns the avoidance probability. Conjecture 5.2 asks for two maps that work for every independent set. Neither full statement is established by the proofs in this repository. The gap below refers to these proofs.

- Choose the smallest valid $h,\ell$. Since $C_{\ell,h}\le h+\ell\min(\ell,h)$, both estimates have the requested order for $r\ge2$ if $\ln(2+\delta qN)\le A\sqrt{\ln r}$, with a constant depending on fixed $A$. Density may tend to zero.
- At $\delta qN=r$ with $r$ growing, this formula still costs order $(\ln r)^2$. This is a gap in the sufficient condition. It supplies no lower bound for the general conjectures.
- The [other Conjecture 5.2](https://arxiv.org/pdf/2612.11595v2#page=33) is a separate avoidance question in the universality paper by Campos, P. Morris, R. Morris and Riordan.

## What the proof changes

The main improvement compares two sampling intensities on the **same** downward-closed continuation family. Maximizing that ratio makes every sufficiently costly one-point extension forbidden throughout an optimizer. The resulting loss controls all these forbidden points at once. See the [local ratio](lean/avoidance/RatioLocal.lean), [cost comparison](lean/avoidance/RatioGate.lean), [inductive bound](lean/avoidance/RatioTail.lean) and [finite checks of the maximizing score](finite/optimal.py). The argument uses the residual-edge method of [Park and Pham](https://arxiv.org/abs/2203.17207) and [Campos and Cheng](https://arxiv.org/pdf/2612.07914v1#page=8).

One remaining expense comes from charging every large minimal residual separately after sampling. [`Barrier.repeated`](lean/methods/BarrierStatement.lean) gives instances where even a global cap on this charge fails to rescue the proposed mean estimate in its stated parameter range. The examples themselves satisfy a strong avoidance bound. A promising test for a new proof is to allow many residual edges to share an integral test, then bound the price of a cover chosen after observing the sample. A fractional relaxation would need a separate rounding argument.

## An additional route

[Selection of an inner downset](regular.md) controls the mean number of blocked vertices together with all individual insertion probabilities. It reduces both questions to a sufficient condition on the links of minimal forbidden sets. The condition is verified at rank two only. The selection lemma does not change the general bounds above.

## Structural cases

| Hypothesis | Result to inspect | Scope |
| --- | --- | --- |
| Sparse crossings | [Probability and fingerprints](lean/structure/CrossMaps.lean) | Permits large total price under a condition on crossings. |
| Repeated variables in a monotone formula | [Probability](lean/structure/ReuseTail.lean) and [maps](lean/structure/ReuseMaps.lean) | The proof controls multiplicities and requires simple witnesses. |
| [Interchangeable vertices within classes](lean/weights/QuotaClasses.lean), each edge meeting at most $d$ classes | [Probability](lean/weights/QuotaTheorem.lean) and [maps](lean/weights/QuotaMaps.lean) | For $L\ge1$ and $p/q\ge1024dL^3$ the exponent is at least $(1-3/(4L))(p/q)\tau_q(H)$. Fingerprint multiplier $4096d$. Useful when $d$ is small. |
| A half-restriction inequality (`Step`) | [Conditional transfer](lean/methods/HalfTransfer.lean) | Inspect all assumptions of each declaration. Proving an implication leaves its premise to be checked. |

The earlier rank-reduction, local-volume, and two-intensity proofs remain in [the index](index.md). Their overlap with the stronger forms is intentional.
