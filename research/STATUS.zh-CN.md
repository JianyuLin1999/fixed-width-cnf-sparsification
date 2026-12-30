# CNF 精确稀疏化与超图容器

[英文首页](../README.md) · [CNF 论文](../manuscripts/cnf/sparsification.pdf) · [超图论文](../manuscripts/containers/logarithmic.pdf) · [全部论文与 TeX](../manuscripts/README.md) · [Lean 定理索引](index.md) · [复现方法](verification.md)

两项主要结论可以独立阅读。第一项给出宽度二精确稀疏化的最优首项。第二项证明[超图的避边概率与指纹](#超图的避边概率与指纹)都只需要对数阶的秩因子，并刻画何时避边指数的首项系数趋于一。

把一个 CNF 的解集写成若干个较稀疏 CNF 的解集之并，要求所有原解都保留，也不能引入新解。允许的片数越多，每片所需的子句可以越少。**每片最少需要多少子句？允许增加辅助变量能省下多少？**

## 宽度二的精确首项

令 $n$ 为删去重言式后实际出现的变量数，允许至多 $\operatorname{poly}(n)2^{\varepsilon n}$ 片。输入和每片的子句宽度都至多为二，且各片只使用原变量。先固定 $\varepsilon$，取对所有充分大的 $n$ 和所有输入都适用的预算下确界，再令 $\varepsilon\downarrow0$。记 $S=\log_2(1/\varepsilon)/\varepsilon$。

| 单片成本 | 最优最坏预算除以 $S$ 的极限 |
| --- | ---: |
| 子句数除以 $n$ | $1/8$ |
| 全部文字的出现次数之和除以 $n$ | $1/4$ |
| 一个带符号文字的最大出现次数 | $1$ |
| 同一变量正负两种文字合计的最大出现次数 | $1$ |

**同一套不相交分割同时达到四个上界。** 即使各片解集允许重叠，子句允许任意使用正负号和跨块变量，下界依然成立。不同成本可以有不同的最坏输入。见[形式化模型](lean/binary/PrintedModel.lean)、[四个极限](lean/binary/PrintedLimits.lean)和[证明概览](cnf.md)。

为什么子句密度的系数是 $1/8$，峰值的系数却是 $1$？对任意固定的 $0\lt x\lt 1$，可以构造输入，迫使某一片有约 $(1-x)n$ 个变量各自出现至少约 $xS$ 次。每条二元子句至多贡献两次出现。求和后得到 $x(1-x)/2$，在 $x=1/2$ 处最大。若只关心出现次数最多的变量，就让 $x$ 逼近一。证明的关键是[在任意合法改写下保住这个下界](lean/binary/EnvelopeLower.lean)，并[构造达到上界的分割](lean/binary/EnvelopeTree.lean)。

## 允许辅助变量后，四个首项仍然成立的范围

每片可使用 $b_i$ 个自己的辅助位。原赋值只要有一个满足该片的扩展就会被接受，扩展可以不唯一。若 $b_i\le\gamma(\varepsilon)n$，且对每个固定的 $\sigma\gt0$，充分小的速率都满足 $0\le\gamma(\varepsilon)\le\varepsilon^{1-\sigma}$，则[四个首项保持不变](lean/binary/LiftLimits.lean)。例如，每片可用 $\varepsilon n\ln^c(1/\varepsilon)$ 位，其中 $c\ge0$ 任意固定。即使只对完全由原变量构成的子句收费，下界也成立。最大允许预算仍未知。

这个限制有实质作用。一个含全部正二元子句的 $h$ 元块至多允许一个零。给每个变量分配不同的二进制编号，用二元子句要求它取零时辅助位等于该编号。只用 $\lceil\log_2 h\rceil$ 位，就能让所有子句都含辅助变量。

[显式困难输入](lean/binary/LiftExplicit.lean)可以抵抗这种替换。固定误差 $0\lt\alpha\lt1$，即使只覆盖指定分布下固定正比例的解，只要不引入错误解，证明给每片计入的权重也只需 $\exp(\varepsilon^{\alpha/256} b_i)$。同一片必须同时保留足够多的原始子句和高频变量。见[完整不等式及适用条件](cnf.md#how-much-can-auxiliary-variables-save-at-width-two)。这里的指数是充分条件。

## 固定宽度和增长宽度

对每个固定 $k\ge2$，最优子句密度为 $\Theta_k(S^{k-1})$。[有限域上的显式正子句构造](../explicit/ExplicitRelease.lean)给出下界，[Calabro 的分支论证](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=57)给出同阶上界。[生成器](../generator/README.md)可输出小规模实例。

若所有宽度共用同一个速率区间，取 $\varepsilon=k^{-k}$ 就能迫使候选预算 $(C/\varepsilon)^k$ 中的 $C$ 至少按 $\ln k$ 增长。速率区间若可随 $k$ 缩小，上下界仍有缺口。[完整量词](cnf.md#growing-width)决定了该结论能回答 [Calabro 第 5.5 节](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=59) 中的哪一种问题。这里的表示下界不能推出 SAT 判定的运行时间下界。

## 极小满足证书能有多大总权重

对宽度至多 $k$ 的 CNF，删去重言式和重复项。能保证每种补全都满足公式、且删去任何一个文字就失去这一性质的相容部分赋值，称为素蕴含项。记它们的集合为 $\mathcal P$。令 $P$ 为均匀随机赋值满足公式的概率，则有[最优指数权重](lean/implicants/BlockUniform.lean)

$$
a=\frac{1-2^{-k}}{k},\qquad M=\sum_{R\in\mathcal P}a^{|R|}\le P.
$$

单条满宽子句已排除更大的底数。可满足时，[等号成立](lean/implicants/BlockEquality.lean)当且仅当每条子句都满宽，且不同子句的变量集互不相交。

若公式仅含两条宽度为 $k\ge2$ 的子句，共有 $s$ 个同号变量和 $b$ 个异号变量，记 $L=s(k-s)+b$，则[双边界](lean/implicants/BlockPairSharp.lean)为

$$
\frac{L}{5k^2}\le\frac{P}{M}-1\le\frac{2L}{k^2}.
$$

在任意公式中，只要不同子句对使用的文字集互不相交，就能把各对的[改进因子相乘](lean/implicants/BlockClauses.lean)。证明先对[极小击中集](lean/implicants/BlockPeak.lean)建立带权不等式，再把相反文字耦合成一个变量的取值。这个问题考察全部极小证书与解集大小的关系。[定理与例子](implicants.md) · [论文](../manuscripts/cnf/implicants.pdf)

## 一个解必须重复出现多少次

[重复覆盖与分割](../manuscripts/cnf/multiplicity.pdf)允许任意多片，同时限制每个解至多被 $L$ 片接受。给定任意 $S_0\subseteq\lbrace 0,1\rbrace^n$ 和正整数 $L$，能否每片只用 $n-1$ 个子句？

[充要条件](partition.md)是对每个 $T\subseteq S_0$ 都有

$$
|T|\le 2L\cdot |N_{S_0}(T)|.
$$

这里 $N_{S_0}(T)$ 是 $S_0$ 中与 $T$ 内某点恰好相差一位的点集。证明先将任意有符号二元公式[细分成保持逐点重复次数的乘积](lean/multiplicity/BistarRefine.lean)，再把问题化为邻接条件。

一个具体例子是 $t$ 个互不相交的块，每块 $b\ge3$ 个变量，块内放入所有正二元子句。每块至多允许一个零。在每片最多使用 $bt-s$ 条子句的条件下，若 $s/t$ 超过 $2/b$ 一个固定正量，某个解就必须出现指数多次。见[精确指数与有限算例](multiplicity.md)。若强制各片不相交，当 $b\to\infty$ 且 $t/b\to\infty$ 时，最多能从 $bt$ 条中节省 $(2/\ln 3+o(1))t/b$ 条。固定 $b$ 时的一般最优分割预算仍有缺口。

## 投影、误差与随机输入

- [最坏情形下的投影](../manuscripts/models/projection.pdf)允许使用辅助变量。只要存在某个辅助赋值满足一片，原赋值就被该片接受。双侧误差按解集的对称差计量。
- [典型正 CNF](../manuscripts/models/typical.pdf)研究预先固定的字典需要多大，输入确定后才从字典中选择若干集合组成并集。严格零误差与固定正误差可以有不同的首项。
- [辅助变量预算](../manuscripts/models/auxiliary.pdf)只允许一个投影片，要求精确保留解集。宽度二时，要求每个原解有唯一见证会迫使子句数回到原输入规模。具体条件见[模型对照](representations.md)。

## 随机图的有界度普适性

固定最大度上限 $\Delta\ge2$ 和漏点上限 $h\ge0$，令 $d=\Delta+1$。将 $n$ 个顶点上的所有可能边均匀随机排序，逐条加入。记 $Z$ 为当前图中不属于任何 $K_d$ 的顶点数。

[命中时刻定理](../manuscripts/probability/universality.pdf)断言，以趋于一的概率，**在同一过程的每一步、对每个 $0\le a\le h$ 同时成立**，当前图包含每个 $n-a$ 点、最大度至多 $\Delta$ 的图当且仅当

$$
Z\le a+\mathbf 1_{d\nmid(n-a)}.
$$

各目标可选不同的嵌入，允许多余边。以 $\Delta=2$ 且 $a=0$ 为例，在[临界窗](universality.md)中心，沿 $3\mid n$ 的成功概率趋于 $1/e$，沿另两个剩余类则趋于 $2/e$。仅知道阈值阶无法区分这两个极限。

[过程与临界窗的形式化定理](lean/universality/OrdersGraph.lean)显式假设了 [Heckel 等人定理 1.7](https://pure.tue.nl/ws/portalfiles/portal/334987413/Random_Struct_Algorithms_-_2024_-_Heckel_-_The_hitting_time_of_clique_factors.pdf#page=5) 对应的[团因子命题](lean/universality/OrdersFactor.lean)。[最大一密度引理](lean/universality/AnchorTheorem.lean)不依赖这一前提，证明采用 [Campos 等人的预嵌入方法](https://arxiv.org/pdf/2612.11595v2#page=33)。Han 与 Zhan 给出了[更强的一密度界](https://arxiv.org/pdf/2612.26620v1#page=30)和[一般有界度类的阈值阶](https://arxiv.org/pdf/2612.26620v1#page=3)。

## 超图的避边概率与指纹

在 $N$ 个点上考虑秩至多 $r$ 的超图，每条边非空。购买非空测试集 $F$ 的费用为 $q^{|F|}$。每条边需包含至少一个买下的测试集，最小总费用记为 $\tau_q$。每个点以概率 $p$ 独立入样，记 $t=p/q$，其中 $q\gt0$。

**让避边概率降至 $e^{-x}$ 需要多少采样时间？** 设 $L_r=2^{58}\max(1,\lceil\log_2 r\rceil)$。若 $\tau_q\ge T\gt0$，则 $t\ge x/T+64L_r$ 足够。第一项的系数一最优，第二项的常数很大。具体地，[对所有时间和费用](lean/delay/DelaySpectrum.lean)都有

$$
\Pr(\text{样本不包含任何一条边})\le\exp(-(t-64L_r)\tau_q).
$$

当 $t\ge L_r$ 时，还可以用 $\exp(-t\tau_q/3)$。对 $r\ge2$，使 $\exp(-(t-d)\tau_q)$ 成为统一上界的[最小损失](lean/delay/DelayGraph.lean)在 $\min(t,\ln r)/2$ 与 $\min(t,64L_r)$ 之间。下界只需考察一条边。

这里和下文的 $\ln$ 都是自然对数。取所有秩至多 $r$ 且 $\tau_q\ge T$ 的有限实例，允许 $q$ 和点数变化，记避边概率的上确界为 $A_r(T,t)$。当 $t\to\infty$ 时，[以下三项等价](lean/erasure/LogRankCriterion.lean)。

1. $\ln r=o(t)$。
2. 对所有 $T\gt0$ 一致地有 $-\ln A_r(T,t)=(1+o(1))tT$。
3. 仅在 $T=1$ 就有 $-\ln A_r(1,t)=(1+o(1))t$。

第二项允许费用趋于零或任意快地增大。[加权版本](lean/delay/DelayPower.lean)允许每个顶点有自己的非负价格 $w_v$，测试集费用为各点价格的乘积，入样概率为 $1-e^{-tw_v}$。记避边概率为 $Z(t)$，对所有 $s\ge L_r$ 及 $t\ge0$ 有 $Z(t+96s)\le e^{-t\tau_w}Z(s)^{96}$。[论文第 1–4 页](../manuscripts/containers/logarithmic.pdf)列出显式误差、常数和假设。

**Campos 与 Cheng 的两项猜想。** 设 $0\lt q\lt\delta\lt1/2$。

- [猜想 1.3](https://arxiv.org/pdf/2612.07914v1#page=3) 要求在 $\tau_q\ge4\delta qN$ 时，由 $p\ge Cq\ln r$ 推出避边概率至多为 $e^{-\delta pN}$。[形式化定理](lean/erasure/LogRankAll.lean)可取 $C=2^{60}$。
- [猜想 5.2](https://arxiv.org/pdf/2612.07914v1#page=18) 要求一对映射对所有独立集 $I$ 给出 $S=f(I)\subseteq I\subseteq C=g(S)$，且 $\tau_q(H[C])\le\delta q|C|$。[指纹长度](lean/erasure/LogRankIntensity.lean)至多为 $3\cdot 2^{60}qN\ln r/\delta$。秩一时直接取空指纹，容器取所有允许的点。

[Han 与 Zhan 第 6.6 节](https://arxiv.org/pdf/2612.26620v1#page=33)已宣布将另文给出避边猜想的证明。这里不主张该猜想的优先权。对于 [Campos 与 Samotij 的问题 7.1](https://arxiv.org/pdf/2408.06617v2#page=18)，使避边概率至多为 $\exp(-\tau_{p/K})$ 的通用除数 $K$ [上下界同为对数阶](lean/erasure/LogRankQuestion.lean)。充分常数仍很大，临界尺度上的最优系数未知。

**共享一枚指纹。** 允许在同一有限点集上指定任意多组超图、价格及容许误差，输入须对所有组同时独立。设每组 $0\lt\delta_i\lt3$。若存在有限的共同上界 $b_v\ge (3-\delta_i)L_{r_i}w_{iv}/\delta_i$，则[一对映射](lean/weightedcells/FlexSimultaneous.lean)保证

$$
|S|\le\sum_{v\notin C} b_v,\qquad
\tau_{w_i}(H_i[A])\le\delta_i\sum_{v\in A\setminus S} w_{iv}
\quad (A\subseteq C).
$$

每个覆盖都可以只用 $A\setminus S$ 中的测试集，且 $S$ 与 $C$ 之间所有共同独立集都编码为 $S$。例如给每点指定价格上限，一对映射就能同时应对所有低于上限的定价。长度按从容器中删去的点付费，无须乘上定价方案数。

**证明思路。** 仅把独立采样限制在独立集上，可能让合法插入的概率过小。新证明在向下封闭的子族及其上的概率分布中，同时优化一个相对熵表达式。这样可以在两个不同的采样强度之间比较长残差的出现概率，缩减秩时也能控制累计损失。见[证明导读](erasure.md#how-the-proof-works)。

## 哪些结构可以降低采样倍率

**只看一条边内部的交集。** 保留所有极小边。对一条极小边的任意子集 $C$，把它与各极小边相交，记不同的二元交集数为 $m_2(C)$。例如完全图在整个点集上给出二次量级的二元交集，在一条边上只有一对。

- 若对所有这样的 $C$ 都有 $m_2(C)\le d|C|$，其中 $d\ge1$ 为整数，则[避边与指纹定理](lean/structure/ShallowBounds.lean)可取 $B=288d$。
- 若每条极小边上的交集两两嵌套或不交，则[概率估计](lean/structure/ShallowLaminarPrice.lean)和[指纹定理](lean/structure/ShallowLaminarMaps.lean)可取 $B=4$。

两种情形下，当 $Bq\le p\le1$ 时避边概率均至多为 $\exp(-p\tau_q/(4q))$。指纹长度至多为 $4BqN/\delta$。边长、最大度和总费用都可以任意大。[证明](../manuscripts/containers/crossings.pdf#page=4)给每个极小差集计价时，允许购买覆盖所有含它的边的最便宜方案。[等长边构造](lean/structure/ShallowGap.lean)表明，即使费用密度固定，也可能找不到能保留正比例费用且交叉图退化度有给定常数上界的子族。

**限制每一对点共同出现的次数。** 对整数 $m\ge1$，假设每对点至多同时出现在 $m^{2m}$ 条长度超过 $4m$ 的极小边里。[定理 11](../manuscripts/containers/bounds.pdf#page=36)给出

$$
256m q\le p\le1\quad\Longrightarrow\quad
\Pr(\forall E\in H,\ E\nsubseteq W_p)\le\exp\left(-\frac{p\tau_q}{4q}\right).
$$

[指纹长度](lean/degree/SoftResults.lean)至多为 $1024m qN/\delta$，容器内每个子集均有局部覆盖。证明给包含完整长边的样本较低的权重。在需要为一条边付费时，找一条[满足条件的最短边](lean/degree/SoftServe.lean)，用它还未入样的两个点控制分摊到这条边的总费用。

这个条件容许同一条边上出现所有二元交集。例如取一条 $u$ 点边，对其中每对点各添加一条由这两点和七个私有点组成的边。每对点最多共同出现两次，原边上却有 $\binom u2$ 个不同的二元交集。

**逐点检验的代价。** 若每对点最多共同出现两次，取 $m=2$ 即可得到与秩无关的倍率。若只许把超图分成若干可重叠的子族，再逐个用[式 (52)](../manuscripts/containers/bounds.pdf#page=41)检验，则情形不同。每组可自选价格、采样强度和通过检验的速率 $c_i$，以 $\alpha_i/c_i$ 的代价为组内每条边贡献 $\alpha_i\ge0$ 的权重。要求每条边的权重至少为一。

对固定 $0\lt q\le1/96$，秩至多 $r$ 时，[最坏情形的最小总费用](lean/degree/SoftOrder.lean)为

$$
h(r)-h(h(r))+O_q(1),
$$

其中 $h$ 是反复取以二为底的对数直到不超过一所需的次数。[定理 12](../manuscripts/containers/bounds.pdf#page=42)给出显式的两侧常数。这个量增长极慢。[下界构造](lean/degree/SoftSeparation.lean)还能保证权重不足的边仍有至少 $qN/2$ 的覆盖费用。这项限制只针对上述证明方法。

**按最大度或长边总数控制。** 只保留包含关系下极小的边。任选整数 $m\ge1$，记最大度为 $\Delta$，大小超过 $m$ 的极小边数为 $M$。当 $4m q\le p\le1$ 时，有以下[两项估计](../manuscripts/containers/bounds.pdf#page=26)。

- 若 $\Delta\le m^m$，则[避边概率](lean/degree/DegreeTail.lean)至多为 $\exp(-p\tau_q/(4q))$，不要求费用达到给定密度。
- 若 $M\le(4m)^{m-1}N$，则在 $q\le\delta$ 且 $\tau_q\ge4\delta qN$ 时，[避边概率](lean/degree/DegreeDensity.lean)至多为 $e^{-\delta pN}$。[横截集例子](../manuscripts/containers/bounds.pdf#page=32)说明这里不能直接删掉 $q\le\delta$。

任一规模条件都给出长度至多 $16m qN/\delta$ 的[指纹](lean/degree/DegreeAllowance.lean)，并保证容器内每个子集均有避开指纹的局部覆盖。总量条件允许少数顶点集中大量长边。[证明](lean/degree/DegreeTotal.lean)按容器实际失去的顶点和原始长边计费，多组约束共享的边按最高费用计一次。

若最大度、最大二元共度或极小边总数与点数之比中的任一项至多是 $r$ 的固定次幂，则两项倍率均可取 $O(\ln r/\ln\ln r)$，无须限制连通分量的大小。

**总边数条件的边界。** 即使每个点都有边经过、全图连通、边长均为 $r$，而且边数几乎是连通所需的最少数量，[无截断估计](lean/degree/DegreeFanSharp.lean)仍需要至少对数阶的采样倍率。这个例子不满足猜想的费用密度前提。

更一般地，固定 $q,a,c$ 后，要让 $c\tau_q(H)\le D_H(a)$ 对秩至多 $r$ 的所有超图成立，等价于要求它对[一个受限的等秩类](lean/degree/HubEquivalent.lean)成立。类中存在一点，与每个其他点恰好共处一条边。对任意预先指定的整数 $d\ge1$，还可要求 $(r-1)|H|\le(1+1/d)(N-1)$。归约保持概率估计的常数，但会改变费用相对于点数的比例。见[论文第 30–32 节](../manuscripts/containers/bounds.pdf#page=33)。

**两个问题的关系。** 固定秩上界 $r$ 和倍率 $\kappa\gt0$，记 $D_H(a)$ 为以概率 $1-e^{-a}$ 独立采样时避边概率的负对数。第一个问题在倍率 $\kappa$ 下的断言，与对所有有限超图和所有 $q\gt0$ 成立的下式[等价](lean/intervals/WindowEquivalent.lean)。

$$
\kappa\tau_q(H)\le4D_H(\kappa q).
$$

若这项概率估计成立，则存在[一对映射](lean/intervals/WindowFingerprint.lean)，对每个输入 $I$ 解出 $S\subseteq I\subseteq A$。它们满足

$$
|S|\le\frac{(4-\delta)\kappa q}{\delta(1+\kappa q)}(N-|A|),
\qquad
\tau_q(H[U])\le\delta q |U\setminus S|
\quad (U\subseteq A).
$$

各个 $U$ 可以分别选择覆盖，测试集都可避开指纹 $S$。因此，若第一个猜想的倍率为 $B\ln r$，第二个猜想可用 $4B\ln r$。

[双强度估计](avoidance.md#general-estimates)在小费用时可以给出更具体的常数。[逐条计算残余边费用的反例](../manuscripts/containers/barrier.pdf)说明该方法的局限。[局部选择引理](regular.md)是另一种归约，它需要一个仅在秩二得到验证的附加条件。一般秩的对数界不依赖该条件。

## 价格不变时，分数覆盖能省多少

[取整定理](rounding.md)允许每个顶点分别定价，非空测试集的价格等于其中各点价格的乘积。分数覆盖要求每条边包含的测试集权重之和至少为一，费用为权重乘价格再求和。整数覆盖可以另选测试集，价格保持不变，总预算没有上限。

边长至多 $r$、分数解所用的测试集大小至多 $k$ 时，[整数费用上界](lean/rounding/RoundUnit.lean)为分数费用的

$$
(r-1/2)\bigl(5+6\ln(288k^6)\bigr)
$$

倍。若每条边 $E$ 内的权重和至少为 $|E|-1/2$，[上界](lean/rounding/RoundDense.lean)可去掉第一项因子，也无需限制边长。关键是[合并颜色的计数引理](lean/rounding/RoundCount.lean)，它把补全样本后可能出现的极小集合数控制在线性总权重内，系数取决于集合大小和测试集大小。

由所有 $r$ 元子集构成的[完全超图](lean/rounding/RoundGap.lean)使费用比任意接近 $r$，即便每点价格固定在任意小的正概率。上下界还差一个对数因子。这是[同价覆盖比较](../manuscripts/containers/rounding.pdf)，与固定预算下比较期望阈值的问题不同。

**几乎保留每条边时的损失。** 记 $D(H)$ 为独立采样避开所有边的概率取负对数。设 $H$ 的秩至多为 $r$，随机子图 $G$ 保留每条边的概率都至少是 $\alpha\gt0$。则有[精确的秩因子](lean/rounding/MixGlobal.lean)

$$
\mathbb E D(G)\ge(\alpha/r)D(H).
$$

即使预先固定采样概率，并让 $\alpha$ 从下方趋近一，[构造出的比值](lean/rounding/MixExamples.lean)仍可逼近 $1/r$。同一构造在整数覆盖费用上也能损失接近 $r$ 倍，目前只给出了这个损失的下界。[证明](../manuscripts/containers/rounding.pdf#page=9)解释了为什么只控制各条边的保留率不足以解决一般秩的避边问题。

## 极小差集在删点后能否保留

对任意有限超图，设所有边非空。取各点入样概率为 $1-e^{-a}$，其中 $a\gt0$。记避开所有边的概率为 $e^{-D(a)}$，在避边的条件下取样 $Y$。再以概率 $d$ 独立删除 $Y$ 中各点，得到 $X$。把所有 $E\setminus Y$ 中按包含关系极小的集合记为 $\mathcal M(Y)$，重复只算一次。令 $z=e^a-1$。

$$
G(d)=zdD'(a)-\mathbb E\sum_{F\in\mathcal M(X)\cap\mathcal M(Y)} |F|(zd)^{|F|}.
$$

[这个差值非负](lean/persistence/KeepDerivative.lean)。它的[三次项](lean/persistence/KeepHomogeneous.lean)为 $d^3 z^2\mathbb E N_2(Y)$。这里 $N_2$ 统计从 $Y$ 删去一个点、换入一对点的方案数。两个新点各自都不能直接加入 $Y$，交换后却仍避开所有边。任一 $d\gt0$ 时差值为零，当且仅当避边集合构成[拟阵的独立集族](lean/persistence/KeepMatroid.lean)。

当三次项为正时，差值与三次项之比有[精确极值](lean/persistence/KeepProfile.lean)。允许各点有不同的正赔率 $z_v$、删除概率 $p_v$ 和正权重。固定这些参数，点数至少为四。删掉冗余边后，达到最大值的恰好是覆盖所有顶点的星图，且中心必须是 $z_vp_v$ 最小的点。只固定 $t=\sum_v z_vp_v$、允许点数变化时，[最小上界](lean/persistence/KeepRatios.lean)为 $2(e^t-1-t)/t^2$。

[定理与例子](persistence.md) · [论文](../manuscripts/containers/persistence.pdf) · [有限检验](finite/expected/persistence.txt)

## 随机删点后重新选择覆盖

[随机限制论文](../manuscripts/containers/restriction.pdf)研究一个单独的问题。把每个点复制成一行 $m$ 个副本。每条边替换成从它的每行各取一个副本的所有方式。每个副本独立保留，概率为 $1/2$。保留结果公开后，允许重新选择最便宜的覆盖。

起价为每个副本 $q/m$，其中 $q\ge1$。删点后每个副本收费 $q/x$，要求期望最优费用不低于原值。参数 $x$ 越大，收费越低。令 $A_\ast$ 为对秩至多 $r$ 的所有超图和所有 $q\ge1$ 都可行的 $x$ 的上确界，令 $A$ 为只检验一条大小为 $r$ 的边、取 $q=1$ 时的上确界。令 $m,r\to\infty$。

- 当 $r=2^m/m^{\gamma+o(1)}$ 且 $\gamma\ge0$ 时，[一致阈值](lean/methods/WalkTransition.lean)趋于 $\gamma$。若 $j\lt\gamma\lt j+1$，其中 $j$ 为非负整数，[单边阈值](lean/methods/WalkStairs.lean)趋于 $j+1$。例如 $\gamma=1/2$ 时，一致要求下的收费约为单边所需的两倍。
- 当 $r/2^m\to c\in(0,\infty)$ 时，[两个极限](lean/methods/WalkCritical.lean)分别为 $A_\ast\to0$ 和 $A\to e^{-c}$。低估的倍数为 $\ln m$ 量级。写 $J(c)=-\ln(1-e^{-c})$，则[临界系数的界](lean/methods/WalkBoundary.lean)为

$$
J(c)\le\liminf A_\ast\ln m\le\limsup A_\ast\ln m\le J(c)+1.
$$

这个区间还有一单位的间隙。令 $g=m\ln2-\ln r$。若 $g\to\infty$ 且 $g=o(m)$，则[一致阈值的首项](lean/methods/WalkUnified.lean)为 $g/\ln(m/g)$。

原因在于[多条边可以同时失效](../manuscripts/containers/restriction.pdf#page=6)。原来要买 $k+1$ 个点，抽样后可能只需买一个中心点的 $j$ 个副本。每个中心配有大小依次为 $n,2n,\ldots,kn$ 的私有块。边上用到的编号之和受限，从而控制了边长。[递增的块长](../manuscripts/containers/restriction.pdf#page=7)则让抽样后同时出现空行的概率足够大。另一方向的[指数矩估计](lean/methods/WalkMoment.lean)允许各行价格相关，且不依赖总点数。这里用到基准价格至少为一。要据此处理一般避边问题，还需解决[低价格情形](restriction.md#the-small-price-question)。

## 高置信度和秩二极值

令 $t=p/q$，给定允许的失败概率 $0\lt \eta\lt 1$。若 $\tau_q\ge1/2$，[高置信度上界](confidence.md)为

$$
t\ge 4\log_2 r+2\ln(1/\eta)+30
\quad\Longrightarrow\quad
\Pr(\text{样本不含完整超边})\le\eta.
$$

[Bell 定理 3](https://arxiv.org/pdf/2210.03691#page=2) 已确定最优量级。这里确定的是失败概率项的最优系数 $2$。秩项的最优系数仍未由此确定。

记 $A_r(T,t)$ 为固定采样比 $t$、秩至多 $r$、费用至少 $T$ 时避边概率的上确界，允许系统和 $q$ 随 $t$ 改变。[普通采样与加权模型](lean/confidence/SpectrumStrict.lean)给出同一个上确界，严格费用门槛也适用。

**固定费用下的整数系数。** 固定 $r\ge1$ 和 $T\ge0$。在一个加权系统中，要求任何测试覆盖都至少花费 $T$。记 $N_r(T)$ 为同一系统中费用恰好为 $T$ 的不同顶点覆盖数所能达到的最大值。这个[最大值可以取到](lean/confidence/SpectrumRealize.lean)。存在依赖于 $r,T$ 的 $c\gt0$，使得[归一化上确界](lean/confidence/SpectrumLimit.lean)满足

$$
e^{tT}A_r(T,t)=N_r(T)+O_{r,T}(e^{-ct}).
$$

$N_r(T)$ 为右连续阶梯函数，在有界区间内只有有限个跳点。固定费用上界 $M$，允许 $T$ 在 $[0,M]$ 内随 $t$ 任意变化。一个[有限维最大化问题](lean/confidence/SpectrumEnvelope.lean)可以一致逼近归一化上确界，误差为 $O_{r,M}((\ln t)^2/t)$。变量个数与原超图大小无关，仍可能很大。[论文](../manuscripts/probability/confidence.pdf)中关于有理数幂过渡尺度的推论还使用了 Lean 之外的实代数几何定理。

**两个显式公式。** 对所有 $0\lt T\le1$，[第二项估计](lean/confidence/SpectrumUniformSecond.lean)一致成立，即使 $T$ 趋于零也适用。可取 $c_r=1/(32768(r+1)^2)$。

$$
A_r(T,t)=e^{-tT}+(1-e^{-tT})e^{-t}
\left(r-1+O_r(e^{-c_rt})\right).
$$

对所有 $r\ge2$，系数 $N_r(T)$ 在 $1\le T\lt r/(r-1)$ 上恒为 $r$。系数首次超过 $r$ 的[临界价格](lean/confidence/JumpThreshold.lean)恰好是 $\theta_r=r/(r-1)$。秩二在这里升至四。对 $r\ge3$，系数只增加一，且同时达到最优的 $r+1$ 个点覆盖必有[星形结构](lean/confidence/JumpStar.lean)。中心被等分成 $r$ 片。每个叶子由其中一片和权重为一的尾部组成，尾部互不相交。

对 $r\ge3$，存在只依赖于 $r$ 的 $\eta,c\gt0$，使得 $1\le T\le\theta_r+\eta$ 上有[一致估计](lean/confidence/JumpTransition.lean)

$$
e^{tT}A_r(T,t)=r+e^{-t\max(0,r-(r-1)T)}+O_r(e^{-ct}).
$$

取 $T=\theta_r-x/t$，固定实数 $x$，则[极限](lean/confidence/JumpCritical.lean)为 $r+e^{-(r-1)\max(x,0)}$。从左边接近跳点时，最后一个覆盖比其他覆盖多花 $r-(r-1)T$，这决定了它能贡献的概率。秩三时[右端点](lean/confidence/SpectrumTransition.lean)可取 $11/7$。

**秩二的渐近系数。** 令 $T=m+s$，其中 $m$ 为非负整数，且 $0\le s\lt1$。以下两个范围内都精确得到 $N_2(T)=2^m$。

- $0\le T\le20/3$。[定理 T](../manuscripts/probability/confidence.pdf#page=143) 证明，任取三十三个不同的最优点覆盖，扣除它们的公共部分后，[每个覆盖的剩余费用至少为六](lean/confidence/SixSharp.lean)。[六条互不相交的单位边](lean/confidence/SixMatching.lean)给出六十四个最优覆盖，每个端点只出现在其中三十二个覆盖里，所以下界可以取到。[定理 U](../manuscripts/probability/confidence.pdf#page=172) 证明，六十五个最优覆盖的剩余费用严格大于 $20/3$。因此 $5\le T\lt6$ 时 $N_2(T)=32$，而 $6\le T\le20/3$ 时 $N_2(T)=64$。见[精确计数与概率极限的 Lean 证明](lean/confidence/SixtyFiveTests.lean)。
- 任意 $m$，只要 $0\le s\le4/9$。[统一证明](../manuscripts/probability/confidence.pdf#page=32)选取两个互不相交、合计标签数最多的遗漏集合。若仍有标签落在两者之外，沿两次限制追踪它，能找到三份两两不交的单位费用。[三重交集界](lean/confidence/SplitThird.lean)利用了这三份费用。见 [Lean 区间定理](lean/confidence/SplitFour.lean)。例如 $T=100.44$ 时首项系数恰为 $2^{100}$。

**为什么最优性要和买边一起比较。** 把上面六条边的每个端点权重改成 $1/2$。只许买点时，最便宜的点覆盖仍有六十四个，每个费用为三。但直接买六条边只需 $6\cdot(1/2)^2=3/2$。这些点覆盖都不满足定理的最优性条件。秩二时，检查混合测试只需[枚举买下的顶点集合](lean/confidence/SixTests.lean)，再加上所有未覆盖边的费用。

**十七个覆盖如何互相限制。** [定理 O](../manuscripts/probability/confidence.pdf#page=112) 给出[剩余费用的下界五](lean/confidence/SeventeenSpectrum.lean)。把每个可变顶点对应的遗漏集合称为一行，行里的编号表示哪些覆盖没有选这个顶点。若剩余费用小于五，最大的编号集合只能有[六个](lean/confidence/SeventeenSix.lean)、[七个](lean/confidence/SeventeenSeven.lean)或[八个](lean/confidence/SeventeenEight.lean)元素。先把其他集合限制到这个最大集合，确定可能的交集形状。再逐个加入外部编号，同一批顶点必须同时满足多项[混合测试约束](lean/confidence/SeventeenCommon.lean)。三个分支都会超出费用上限。这个证明允许各组高度重叠，也允许每组都恰好用尽容量。

**三十三个覆盖的最大行。** 假设剩余费用小于六。[定理 Q](../manuscripts/probability/confidence.pdf#page=132) 把最大行长限制在[十二到十五](lean/confidence/QuadReduction.lean)。十六个编号会组成[四维立方体](lean/confidence/QuadRigidity.lean)，外部编号提出的[角点测试](lean/confidence/QuadSixteen.lean)排除了这种可能。

最大行有十三到十五个编号时，用其他行与它的交集就能确定[区分所有编号的四个坐标](lean/confidence/SixInject.lean)。立方体[缺一两个角点](../manuscripts/probability/confidence.pdf#page=151)时，外部编号提出的[最后一个测试](lean/confidence/SixExclusion.lean)和另外四个测试无法同时满足。[缺三个角点](../manuscripts/probability/confidence.pdf#page=158)时，选出[八个测试](lean/confidence/SixEightTests.lean)，使每个顶点至多为其中一个测试付费。这限制了每个十三元集合所对应的顶点总权重。再对三十三个编号分别计算包含它的十三元行的权重和，比较[平方和的上下界](lean/confidence/SixThirteen.lean)，得到矛盾。

[最大行长为十二](../manuscripts/probability/confidence.pdf#page=161)时，先按行权重累加各行比十二少了几个编号。这个总缺额迫使两个互补的六元集都能[向外延伸](lean/confidence/SixForce.lean)。交换两行的角色，再对同一个六元集计数，得到[不相容的费用要求](lean/confidence/SixTwelveBound.lean)。所以至少容纳 $n$ 个最优覆盖的[最低费用](lean/confidence/SixSpectrum.lean)对所有 $33\le n\le64$ 都是六，特别地 $b_5=1$。

**六十五个覆盖的下界。** 假设剩余费用至多为 $20/3$。按[定理 U](../manuscripts/probability/confidence.pdf#page=172) 的归约，可取六十五个覆盖，使任意两个覆盖交换的权重都严格大于一。此时[任意二十三个编号](lean/confidence/SixtyFiveStrict.lean)的剩余费用都严格大于五。取一条最长的遗漏行 $P$，再取与它不交的最长行 $Q$。由行外每个编号至少需要一单位供给，得到 $25\le |P|\le32$ 和 $|Q|\ge20$。

在两行之外选一个编号 $k$。有一条经过 $k$ 且避开 $Q$ 的行 $X$，使 $A=P\cap X$ 至少有九个编号。[联合计数](lean/confidence/SixtyFiveCross.lean)限制了能同时供给整个 $A$ 的权重。[三分之二界](lean/confidence/SixtyFiveThird.lean)再控制只供给其中一部分的权重。若与 $P$ 不交的行总重至少为 $3/2$，则 $P$ 在 $A$ 外至多有八个编号，因而至多有二十四个编号。

若总重小于 $3/2$，交换两行的角色，便能在 $Q$ 中找到至少含十五个编号的交集。两行外的所有编号都必须落入[同一条延伸行](lean/confidence/SixtyFiveUnique.lean)。三行合起来至多能容纳六十四个编号。又因为[首次超出六十四个覆盖的费用下界可以取到](lean/confidence/SixtyFiveSpectrum.lean)，所以 $b_6\gt2/3$。

**任意维立方体的行长界。** 若最大行 $P$ 中的某个真迹是完整的 $d$ 维立方体，各坐标侧都出现且真迹全是面，另有一条与 $P$ 不交的行 $Q$ 满足 $x_Q\le x_P$，则当 $z(J)\lt d+3$ 时，[角点估计](lean/confidence/QuadOutside.lean)给出[行长界](lean/confidence/QuadGrowth.lean) $|J|+2^d\le 2|P|+|Q|\le3|P|$。这里 $x_P$ 是与 $P$ 不交的所有行的总权重。见[手稿 N6–N7](../manuscripts/probability/confidence.pdf#page=166)。在六十五个覆盖上，若这些条件对四维立方体成立，那么只要 $z(J)\lt7$ 就有 $|P|\ge27$。是否总能找到这样的立方体和行 $Q$ 仍然未知。

在费用至少为 $m$ 的同一张正权图中，权重为 $m$ 的点覆盖[达到上界](lean/confidence/SplitEquality.lean) $2^m$ 个，当且仅当除孤立点外整张图由 $m$ 个互不相交的完全二部图组成，每侧总权重均为一。这也等价于在任意给定正时间达到避边概率上界。第一个未决区间是 $20/3\lt T\lt7$，问题是能否同时出现六十五个最优点覆盖。对 $m\ge7$ 且 $4/9\lt s\lt1$ 的一般首项系数，以及非整数费用下的有限时间精确概率，仍缺少完整公式。

**每个顶点的权重都在同一张网格上时。** 若存在正整数 $k\le5$，使每个顶点的权重都是 $1/k$ 的整数倍，则对所有 $m\ge0$ 和 $T\lt m+1$，权重为 $T$ 且达到测试费用下界的点覆盖至多有 $2^m$ 个。这个条件约束每个顶点。只知道总费用是 $4.8$，不能推出所有点权都在五分之一网格上。

**秩二的倍增定理。** 记 $N_2(T)$ 为费用 $T$ 处的首项系数。[定理 H](../manuscripts/probability/confidence.pdf#page=40) 说明，对任意整数 $m\ge137$ 和任意 $0\le s\lt1$，

$$
N_2(m+1+s)=2N_2(m+s).
$$

例如，费用 $138.8$ 的首项系数恰为 $137.8$ 处的两倍。两个系数的具体值仍未确定。由[归一化公式](lean/confidence/SplitCapTail.lean)，从第 137 层起，区间内每个跳点的位置和相对增幅都一样。给图添一条独立的单位边，就能把任一层的反例传到下一层。因此完整猜想等价于[一个阈值等式](lean/confidence/SplitCapStable.lean)

$$
\min\lbrace T:N_2(T)\ge 2^{137}+1\rbrace=138.
$$

[证明](../manuscripts/probability/domination.pdf#page=17)先研究满足单位条件的一般集合族。若删去某个子族的公共部分能省下 $j$ 个单位的费用，且该子族保留了至少 $2^{-j}$ 比例的标签，就能把反例降到更低一层。对无法再降层的反例，比较不同遗漏频率的点所需的总权重，可证层数至多为 $137$。对图还要证明[删除公共部分保留最优性](lean/confidence/SplitWidthGraph.lean)。一般集合族的命题蕴含图的猜想，反向推论尚不清楚。

**哪些图在所有实数费用下都满足整数谱上界。** 在一张正权图里，设单点和边可以混合买入，最低费用为 $T$。[定理 J](../manuscripts/probability/confidence.pdf#page=80)、[定理 L](../manuscripts/probability/confidence.pdf#page=91) 和[定理 M](../manuscripts/probability/confidence.pdf#page=106) 证明，以下任一条件都保证费用恰为 $T$ 的点覆盖至多有 $2^{\lfloor T\rfloor}$ 个。

- 图是[二分图](lean/confidence/OmitColor.lean)。
- 每个非空诱导子图都有度数至多为二的顶点，即图是[二退化图](lean/confidence/OmitPeel.lean)。
- 对每个顶点，只看它那些度数至少为四的邻点。这些邻点[至多有三个，或者总权重不超过二](lean/confidence/OmitSpectrum.lean)。这包括最大度至多为三的图，也包括最大加权度至多为二的图。
- 任意两个最优点覆盖的对称差中，都找不到中点和至少一个端点的权重同时小于一的五点诱导路径。特别地，[不含五点诱导路径的图](lean/confidence/JointSpectrum.lean) 都满足上界。
- 全图中上述带权路径都[经过同一条边](lean/confidence/JointEdge.lean)。
- 两个不相邻的点若有公共邻点，则至少有一方的[独有邻点](lean/confidence/JointSorted.lean)总权重小于一。
- [删去至多四个点](lean/confidence/TraceDeletion.lean)可以消去上述全部带权路径。更一般地，允许删去的点集诱导的子图有至多十六个独立集，空集计入其中。
- 图有一个[大小至多为七的点覆盖](lean/confidence/TraceVolume.lean)，或者每个费用为 $T$ 的点覆盖 $C$ 都满足 $\sum_{v\in C}\max(1-w_v,0)\le3$。
- 没有一条边同时属于两个诱导爪，分别以它的两个端点为中心，且各自三个叶子的权重之和都小于二。这包括[所有无爪图](lean/confidence/TraceClaw.lean)。

若有单点边，先买下它们强制选取的顶点，再检查剩余图。若干互不相交的单位边加上一个承担正余数的必选点就能达到上界。

**为什么要把几个最优覆盖放在一起检验。** 把四个符号的所有单元素集和二元素集作为十个顶点，不相交的集合之间连边，权重分别取 $3/5$ 和 $1/2$。最低费用的点覆盖有四个，每个费用都是 $33/10$。两两交换检验和附录 F3 第二条平均不等式的 3,460 次检验全部通过。把四个覆盖中[至少两次没被选中的点](lean/confidence/OmitVote.lean)留出来，买下其余四个点和余下三条边，总费用降至 $63/20$。对这六个二元素集顶点，[第一条平均不等式](finite/omit.py)两边恰好相差 $3/20$。在只保留可变点的图中，若候选点覆盖等重，检验所有子集上的第一条平均不等式与[确认混合最优性](lean/confidence/OmitEquivalence.lean)等价。这四个点覆盖都没有达到混合最优价。

**反例还要满足什么条件。** 对无法再降层的假想反例，每轮在各组内任选一个点覆盖作参照，按参照覆盖以外各点的选取情况继续分组。[定理 K](../manuscripts/probability/confidence.pdf#page=88) 证明，[至多十二轮](lean/confidence/OmitStop.lean)就能把所有覆盖两两分开。若经过 $r$ 轮仍有某个点在组内时选时不选，它在最初可变点诱导的图中至少有 $2^{r+1}+r$ 个[邻点](lean/confidence/OmitGrowth.lean)。

对第一轮的任一组，扣掉组内所有覆盖共同选取的点后，[剩余费用](lean/confidence/OmitBudget.lean)严格小于 $12$。因此[每组至多有 3,199 个覆盖](lean/confidence/OmitFiber.lean)。在首次出现反例的整数层上，[每组至多有 2,048 个](../manuscripts/probability/confidence.pdf#page=90)。

**各组的容量能否直接相加。** 记 $z(J)$ 为扣掉公共部分后族 $J$ 的剩余费用，用 $\mathcal{P}_{i}(J)$ 表示以 $i$ 作参照的分组。若每个非空子族都能选到一个参照，使得

$$
\sum_{P\in\mathcal P_i(J)}2^{\lfloor z(P)\rfloor}\le 2^{\lfloor z(J)\rfloor},
$$

那么[按覆盖个数归纳](lean/confidence/JointInduct.lean)就能证明完整整数谱。某组可能用不完容量，即使某个参照的求和超标，也不能据此推翻整数谱。

[附录 G2](../manuscripts/probability/confidence.pdf#page=92) 对全部参照一起计数，给出任意 $t$ 个覆盖落在同一组的次数之和。固定参照后，可以把每组写成[只指定部分位的二进制串](lean/confidence/JointPaid.lean)。不同组只要有一位取值相反，补全后的集合就互不相交。每组只需一个代表满足[带权路径条件](lean/confidence/JointCover.lean)，就能用这个方法证明求和界。当共用邻点的测试所对应的肯定回答集合彼此包含时，还可以用[二叉树](lean/confidence/JointBinary.lean)逐次划分。

**遗漏次数少的情形。** 若每个可变点在 $J$ 中至多被 $r$ 个点覆盖遗漏，记 $n=|J|$。[定理 N](../manuscripts/probability/confidence.pdf#page=109) 在 $r\le21$ 时给出[计数界](lean/confidence/SixSharp.lean) $n\le2^{\lfloor z(J)\rfloor}$。在[遗漏次数至多为二](lean/confidence/TraceRareTwo.lean)时，或 $r\gt0$ 且存在[整数](lean/confidence/TraceRare.lean) $q\ge3$ 满足 $qr\le n\le2^q+3$ 时，每个参照还满足更强的求和界。[六符号例子](../manuscripts/probability/confidence.pdf#page=98)及下面的九格例子中，每个点恰被两个最优覆盖遗漏。两个例子的任意非空子族都适用。

[附录 G9](../manuscripts/probability/confidence.pdf#page=99) 把九个点排成方阵，行和列都不同的两个点之间连边。费用同为 $40/7$，最优点覆盖同为六个。若对角线上的点权重为 $6/7$，其余点权重为一，定理 J 的三个条件都不满足，定理 L 可以证明上界。若所有点权重都取 $20/21$，每个参照都恰有一组无法按上述方法编码。

**剩余容量会出现在哪里。** 记 $c(P)=2^{\lfloor z(P)\rfloor}$ 为组容量，用 $X_P$ 表示组 $P$ 相对参照新增的点集。把满足 $w(X_P\cap X_Q)\lt1$ 的所有非参照组 $Q$ 记为 $\mathcal S_i(P)$。只要 $|P|\ge2$ 且 $z(J)-z(P)\lt4$，就有[联合容量界](lean/confidence/TraceProduct.lean)

$$
2c(P)\left(1+\sum_{Q\in\mathcal S_i(P)}c(Q)\right)\le 2^{\lfloor z(J)\rfloor}.
$$

若一个点在组 $P$ 内有时被选、有时不被选，那么上述各组 $Q$ 中的每个覆盖都[必须选它](lean/confidence/TraceOverlap.lean)。把这些组和参照放在一起，扣掉公共部分，剩余费用小于三，每组都恰好满额。

若 $z(J)\lt6$，凡是 $|P|\lt c(P)$ 的组都适用。因此同一参照下，任意两个未满组的新增点集至少有一个单位的共同权重。按[剩余容量加权求和](lean/confidence/TraceSix.lean)可以合计全部参照。[四点完全图加一条独立边](../manuscripts/probability/confidence.pdf#page=105)给出了乘积界取等的例子。

**假如存在最小层反例。** 选取无法继续降层的反例族，设其所在的最小整数层是 $m$。每个参照下，[只有参照自身的单元素组能按上述规则编码](lean/confidence/TraceUnpaid.lean)。它没有固定位，允许所有二进制补全。其他组仍可能有 $c(P)-|P|$ 的剩余容量。

固定一个非参照组 $P$，与它新增点集不相交的其他非参照组，合计至多含 $2^{m-3}-1$ 个覆盖。证明利用[三个互不包含的迹](lean/confidence/TraceTriangle.lean)，在 $X_P$ 的邻域中找到[三个互不相交的集合](lean/confidence/TraceBoundary.lean)，各重至少一。对所有参照和第一个覆盖一起求和，[有序对总数](lean/confidence/TraceJoint.lean)至多为 $n(n-1)(2^{m-3}-1)$。

[附录 H6](../manuscripts/probability/confidence.pdf#page=105) 说明了乘积界的限制。它没有控制高重叠组的数量。若所有组恰好满额，按剩余容量加权的计数也无法排除反例。一般求和界和完整整数谱都仍未解决。

**从最优点覆盖数推断图的结构。** 在同一张正权图中，设最小测试费用至少为 $T$，权重正好为 $T$ 的点覆盖有 $n$ 个。用 $\rho$ 表示把图改成若干完全二部图与孤立点所需的[最小编辑代价](rank-two.md#near-equality)，其中也计入两侧权重偏离一的代价。[定理 I](../manuscripts/probability/confidence.pdf#page=75) 给出

$$
n\le 2^{T-\rho/72}.
$$

例如，费用为 $m+0.001$ 时，如果有至少 $2^m$ 个最优点覆盖，[编辑代价](lean/confidence/CountLaw.lean)至多为 $0.072$，与 $m$ 多大无关。这也能控制[每个正时间的避边概率](lean/confidence/CountTransfer.lean)。反过来，即使编辑代价任意小，最优点覆盖数也可能只有上界的一半。把一条单位边的一端稍微加重，就只剩另一端是最优选择。

**独立集计数。** 设独立集外的每个点都至少有 $k$ 个邻点在集合内。对于 $k\le5$，若最多允许漏掉 $d$ 个点，则在所有简单图中，这类独立集的[最大个数](domination.md)恰为 $2^{\lfloor d/k\rfloor}$。例如 $k=5,d=14$ 时，两个不相交的完全二部图 $K_{5,5}$ 各选一侧，给出四种选择。任意大图也给不出第五种。固定 $k$ 后，所有 $d$ 上的公式都能归结为[有限检验](../manuscripts/probability/domination.pdf#page=14)。若能对无界多个 $k$ 证明检验通过，就能[推出实权完整谱](lean/confidence/SplitUniversal.lean)。目前缺少这一步。另一个问题固定全图点数 $N$，此时对每个正整数 $k$ 都有[上界](lean/confidence/SplitDominating.lean) $1.79^{N/k}$。

**一般秩的临界窗。** 把权重小于一的点称作轻点。若每条边至多含 $d$ 个轻点，记秩至多 $r$、费用至少 $T$ 时加权避边概率的上确界为 $M_{r,d}(T,t)$。当 $1\le d\le r$ 且 $0\lt T\le1$、 $t\gt0$ 时，[精确降秩公式](../manuscripts/probability/confidence.pdf#page=73)为

$$
1-M_{r,d}(T,t)=(1-e^{-t})^{r-d}(1-A_d(T,t)).
$$

令 $t=\ln r+c$，允许 $T$ 随 $r$ 变化且 $e^{-tT}\to x$。对固定的 $d$，[上确界趋于](lean/confidence/HeavyProfile.lean) $1-\exp(-e^{-c})(1-x)$。例如固定正预算时 $x=0$，预算为 $\lambda/t$ 时 $x=e^{-\lambda}$。结论也允许 $d$ 在[误差界](lean/confidence/HeavyWindow.lean)规定的范围内增长。取 $d=r$ 时公式两边相同，无限制情形仍然开放。若每条边至多含一个轻点，则对所有非负整数预算 $m$，还能给出[精确最大值](lean/confidence/HeavyExact.lean) $[1-(1-e^{-t})^r]^m$。

**秩二的有限时间精确值。** 允许单点边和二元边，按 $p=tq$ 独立采样，对有限图与公共价格 $q$ 一起取上确界。固定任意 $t\gt0$，无论要求 $\tau_q\ge m$ 还是 $\tau_q\gt m$，每个非负整数门槛 $m$ 都满足

$$
A_2(m,t)=(2e^{-t}-e^{-2t})^m.
$$

[加权定理](rank-two.md)允许不同的正顶点权重，顶点 $v$ 以概率 $1-e^{-tw_v}$ 入样。费用为 $\tau_w$ 时，避边概率至多为 $(2e^{-t}-e^{-2t})^{\tau_w}$。[等号条件](lean/ranktwo/EdgeEquality.lean)是去掉孤立点后，各连通分量均为完全二部图，且每一侧的总权重都等于 $1$。

对任意实数 $T\ge0$，设 $g(t)=-\ln(2e^{-t}-e^{-2t})$。固定 $t\gt0$ 时，[对数差额](lean/ranktwo/BendWorst.lean) $-\ln A_2(T,t)-g(t)T$ 与 $T$ 到最近整数的距离同阶，比较常数只依赖 $t$。非整数门槛的精确值仍待确定。在 $T=3/2$ 处，[六环](lean/ranktwo/PairSixLaw.lean)对每个正时间都严格优于两个完全二部图的矩形构造。

**哪些图接近等号？** 对一张给定的正权图，先按点的总权重付费删点，删去所有单点边。再把余图改成互不相交的完全二部图和孤立点。增删一条边的费用是两端权重乘积的两倍。每个两侧总权重为 $a,b$ 的块，另付 $a\lvert1-b\rvert+b\lvert1-a\rvert$。记[最小总费用](lean/ranktwo/RepairNormal.lean)为 $\rho$。对每个 $t\gt0$，[双向稳定性定理](../manuscripts/probability/rank-two.pdf#page=24)给出

$$
c(t)\rho\le -\ln Z_H(t)-g(t)\tau_w(H)\le(t^2+4t)\rho.
$$

其中 $c(t)$ 在任一正的闭有界时间区间上都有正下界。若某个正时间的对数差额很小，则[所有有界正时间](lean/ranktwo/RepairTransfer.lean)的对数差额也小。对普通采样，固定 $t$ 且 $0\lt p=tq\le1/2$ 时，[对数差额](lean/ranktwo/RepairOrdinary.lean)与 $\rho+q\tau_q(H)$ 同阶。即使图的结构已经达到等号条件，有限的采样价格仍会带来损失。

[对数差额上界中的最优系数](lean/ranktwo/RateUpperOrder.lean)介于 $(t+t^2)/45$ 和 $t^2+4t$ 之间。当 $t$ 很小时，单个强制顶点就能说明一次项不可省。当 $t$ 很大时，取一条两端权重都是 $1/t$ 的边，便可说明二次项不可省。

把对所有正权图都成立的最大下界系数记为 $L(t)$。当 $0\lt t\le1$ 时，[双向估计](lean/ranktwo/RateOrder.lean)给出

$$
\frac{e^{-8}}{3072000000000}t^6\le L(t)\le\frac{t^6}{18}.
$$

因此六次方无法统一改成更小的幂。左侧来自对短时间区间内加权度数的控制。右侧需要构造一族[由字符串定义的图](../manuscripts/probability/rank-two.pdf#page=36)，在修复费用很高的同时，让对数差额保持足够小。两个常数相距很远，最优首项常数仍未知。

**秩二的避让乘数。** 在 Campos–Cheng 的密度条件 $\tau_q(H)\ge4\delta qN$ 下，记 $\kappa$ 为 $p\ge\kappa q$ 中的整个乘数。秩至多二时，避让估计对所有实例成立，当且仅当 $\kappa$ 不小于方程 $4g(\kappa)=\kappa$ 的唯一正根。该根[严格位于](lean/ranktwo/EdgeCritical.lean) $0.33105960$ 与 $0.33105961$ 之间。[只检验任意小价格](lean/ranktwo/EdgeCutoff.lean)也得到相同门槛。[一般秩的结果](erasure.md)给出对数阶，尚未确定所有秩的最优乘数。

[查找对应声明](index.md) · [检验小规模实例](finite/README.md) · [复核 Lean 证明及外部前提](verification.md)
