# 研究进展与未解问题

2026 年 12 月 18 日 · [English](README.md) · [手稿、源码与旧稿对照](../manuscripts/README.md) · [证明索引](index.md) · [复核说明](verification.md) · [原版 v1.2.0](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0)

**目前有两项最适合优先复核。** 原论文的直接升级是宽度二的精确首项和增长宽度的统一下界。另一项是随机图普适性的全过程判据，来自超图覆盖研究。两者在数学上可以分别审阅。高置信度概率界有独立的尖锐结论。本仓库对一般超图的两道对数尺度问题只有部分结果。概率问题另有[外部证明预告](https://arxiv.org/pdf/2612.26620v1#page=33)。

可直接阅读[40 号主稿](../manuscripts/cnf/sparsification.pdf)、[81b 号普适性](../manuscripts/probability/universality.pdf)与[101 号一般界](../manuscripts/containers/bounds.pdf)。编号沿用旧稿，多个编号可属于同一项成果。

最新一次[合并复核](verification.md)覆盖原版和后续共 2,054 个模块，核对 3,413 个指定入口。17 项[有限检查](finite/README.md)也已通过。

| 问题 | 当前结论 | 主要限制 | 入口 |
| --- | --- | --- | --- |
| [40，原稿升级](../manuscripts/cnf/sparsification.pdf) | 宽度二子句密度与出现次数的匹配首项。增长宽度下排除一种统一预算 | 精确保留解集。一般宽度常数和缩小速率区间仍有缺口 | [模型](lean/binary/PrintedModel.lean) · [极限](lean/binary/PrintedLimits.lean) · [增长宽度](lean/width/TunedBarrier.lean) |
| [111b，宽度二补充](../manuscripts/cnf/multiplicity.pdf) | 带符号公式的分割结构、少一条子句的充要条件、指定块族的指数和分割极限 | 总片数无限制。固定块大小下的分割预算仍有缺口 | [指数](multiplicity.md) · [结构与分割](partition.md) |
| [81b，独立问题](../manuscripts/probability/universality.pdf) | 允许有界漏点的随机加边过程和临界窗。最大一密度结论用作引理 | 过程与窗口使用一项已发表的团因子定理。最大一密度结论自含 | [预嵌入与一密度](lean/universality/AnchorTheorem.lean) · [外部前提](lean/universality/OrdersFactor.lean) · [过程](lean/universality/OrdersGraph.lean) |
| [08，超图覆盖的结构报告 85](../manuscripts/containers/structure.pdf) | 一般参数下的概率和指纹界，部分区间达到目标阶。另有若干结构特例 | 高费用、缺乏对称性时仍有对数损失 | [概率](lean/methods/BarrierTail.lean) · [指纹](lean/methods/BarrierMaps.lean) · [方法限制](lean/methods/BarrierStatement.lean) |
| [113，高置信度的秩二延伸](../manuscripts/probability/rank-two.pdf) | 任意大覆盖价下，每单位费用的对数修正为 $\ln 2+o(1)$。固定正整数费用给出精确系数 | 只对秩至多二成立，固定非整数费用大于一时尚有缺口 | [说明](rank-two.md) · [一般费用](lean/ranktwo/DyadSampling.lean) · [极限](lean/ranktwo/DyadLimits.lean) |
| [107，高置信度](../manuscripts/probability/confidence.pdf) | 失败概率项的自然对数系数最优。固定秩、覆盖价门槛至多一时给出最坏避边概率的二项展开 | 未确定秩项的最优系数，本文没有给出一般秩、无界费用下的目标指数 | [上界](lean/confidence/ConfidenceProduct.lean) · [下界](lean/confidence/ConfidenceSharp.lean) · [极限](lean/confidence/PeakLimit.lean) |
| [26、27、29、31，表示模型与输入分布](../manuscripts/README.md#projection-and-typical-inputs) | 投影最坏情形、典型输入的字典成本、辅助变量预算、观察随机图后的删边 | 误差、输出宽度、是否唯一扩展、随机输入等条件不能混用 | [模型对照](representations.md) · [投影](lean/projection/LinkedSharp.lean) · [典型输入](lean/typical/ProfileLaw.lean) |

## 1. 原论文到底增加了什么

令 $S=\log_2(1/\varepsilon)/\varepsilon$。删去重言式后，$n$ 只计输入中实际出现的变量。每片用原变量、子句宽度至多二，可以有正负两种文字。允许 $\operatorname{poly}(n)2^{\varepsilon n}$ 片相互重叠，要求所有解恰好保留。先对固定的 $\varepsilon$ 求所有充分大 $n$ 的可行预算下确界，再令 $\varepsilon$ 趋零。

- 最坏单片子句数除以 $n$ 为 $(1/8+o(1))S$。
- 单个文字出现次数峰值为 $(1+o(1))S$。正负号合并按变量计数仍有同一首项。
- 一套不相交分割同时给出上界。两项下界可以使用不同输入。

直观地说，下界能迫使某一片内约 $(1-x)n$ 个变量各自出现至少约 $xS$ 次。度数求和再除以二给出子句密度系数 $x(1-x)/2$，在 $x=1/2$ 取到 $1/8$。考察最重的变量则令 $x$ 逼近一。这个优化是初等计算。实质困难是让出现次数的约束在任意有符号、跨块改写的覆盖下仍有效，并找到同时达到各上界的分割。总文字槽数、豁免变量和矩的公式属于同一条曲线的推论。

对增长宽度，取 $\varepsilon=k^{-k}$ 已能迫使候选预算 $(C/\varepsilon)^k$ 的底数参数 $C$ 至少按 $\ln k$ 增长。这回答了 [Calabro 第 5.5 节](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=59)第一问中速率区间不随宽度变化的版本。若速率区间允许缩为 $\varepsilon\le\eta(k)$，在 $\eta(k)^{-1/k}$ 上仍相差约一个 $k$ 因子。结论不推出 SAT 判定时间下界。[完整范围](cnf.md)

### 1.1 允许同一个解出现几次

[111b 号](multiplicity.md)把原问题的两个限制拆开。考虑 $t$ 个块，每块 $b\ge3$ 个变量，块内放全部正二元子句。每块至多一个零。现在允许任意多片，仍允许正负号和跨块子句。若每片至多 $bt-s$ 条子句，问重复次数最多的解最少必须出现几次，记为 $M_b(t,s)$。这里的 $s$ 从 $bt$ 算起。

对固定 $b$，若 $0\le s_t\le t$ 且 $s_t/t\to\alpha$，令 $p=2/b$。[最优重复次数的指数](lean/multiplicity/OverlapLimit.lean)为

$$
\lim_{t\to\infty}\frac{\ln M_b(t,s_t)}{t}
=D(\max\{p,\alpha\}\Vert p).
$$

这里 $D(x\Vert p)=x\ln(x/p)+(1-x)\ln((1-x)/(1-p))$，端点取连续延拓。当 $s/t\le p$ 时，$b$ 层就够，每层内部互不重叠。超过临界比例一个固定量后，任何覆盖都要让某个解出现指数多次。证明的关键是[在任意有符号改写下，能同时擦去多个零，且每个位置至多有两种恢复方式](lean/multiplicity/OverlapFace.lean)。随机选行与二项式估计是常规步骤。

四变量一块时，$3t$ 条子句的预算对应[精确最小值 $2^t$](lean/multiplicity/OverlapEndpoint.lean)。$t$ 为正偶数且预算为 $7t/2$ 时，[精确最小值为 2](lean/multiplicity/ParityCritical.lean)。要求互不重叠时，最低预算 $P_t$ 仍只知道

$$
(4-\ln(5/3)/\ln 3)t\le P_t\le 4t-\lfloor 2t/5\rfloor .
$$

[下界](lean/multiplicity/ParitySharp.lean)用奇偶解数之差。上界把[三块的 43 片分割](lean/multiplicity/TilingGray.lean)和[五块的 382 片分割](lean/multiplicity/TilingFive.lean)作乘积。两份表都由 Lean 核验，另有独立真值表检查。前六项为 $4,8,11,15,18,22$，是这组界的直接推论。

### 1.2 哪些带符号改写有用

[更一般的结构结论](partition.md)与输入的形状无关。任意有 $n$ 个变量、至多 $n-s$ 条子句的二元公式，其解集都能分割成更简单的片。每片从一个赋值出发，选 $s$ 组互不相交的变量，每组有一个或两个变量，允许在每组内独立地至多翻转一位。其余变量固定。反过来，每个这样的乘积都有 $n-s$ 条子句的描述。这种[细分](lean/multiplicity/BistarRefine.lean)保留每个点的重复次数，总片数可以增大。

具体地，对任何目标解集 $S$，最多 $n-1$ 条子句、重复次数不超过正整数 $L$ 的覆盖存在的[充要条件](lean/multiplicity/BistarCriterion.lean)为

$$
       |T|\le 2L\,|N_S(T)|\quad\text{对所有 }T\subseteq S.
$$

$N_S(T)$ 包含 $S$ 中与 $T$ 中某点恰差一位的点。图论部分与 [Amahashi 和 Kano 的星因子定理](https://doi.org/10.1016/0012-365X(82)90048-6)有关。这里需要论证的是允许任意跨变量改写的公式如何归到这个图论问题。[独立检查](finite/expected/stars.txt)比较了四维布尔立方体全部 65,536 个目标集合。

在正团乘积上，只须检查两个完整的奇偶类。令 $V=(b+1)^t$，$D=(b-1)^t$，就得到[精确重复次数](lean/multiplicity/BistarMinimum.lean)

$$
       M_b(t,1)=\left\lceil\frac{V+D}{2(V-D)}\right\rceil .
$$

记 $s_*(t,b)$ 为分割最多能节省的子句数。当 $b\to\infty$ 且 $t/b\to\infty$ 时，[联合极限](lean/multiplicity/BistarLimit.lean)给出 $b\,s_*(t,b)/t\to2/\ln3$。固定块大小下的一般分割预算仍有缺口。这组问题允许任意多片，不改变旗舰稿的两个最坏情形常数。

## 2. 为什么随机图结果单列

设 $\Delta\ge2$ 和 $h$ 固定。随机排列所有可能的边，逐条加入。设 $Z$ 是当前图中不属于任何 $K_{\Delta+1}$ 的顶点数。以趋于一的概率，**在同一次过程的每一步，对每个 $0\le a\le h$ 同时成立**，当前图能包含全部 $n-a$ 点最大度至多 $\Delta$ 的图，当且仅当

$$
Z\le a+\mathbf 1_{(\Delta+1)\nmid(n-a)}.
$$

目标图各自可以选不同嵌入，允许多余边。这个判据同时确定首次成立的时刻。[临界窗](universality.md)给出对所有抽样概率一致的绝对误差。五点、最大度二、不漏点时，两次命中时刻相同的概率仅为 $1/28$，可查[独立穷举](finite/expected/universality.txt)。

证明沿用 [Campos 等人的预嵌入思想](https://arxiv.org/pdf/2612.11595v2#page=33)，以其猜想 5.1 要求的一密度结论处理大余部。[Han 与 Zhan 的推论 6.2](https://arxiv.org/pdf/2612.26620v1#page=30) 已有更强结论。在 $p\ge C_{\Delta,A} n^{-1/\lambda}\log n$ 时，失败概率至多为 $n^{-A}$，其中 $A>0$ 固定。[推论 1.3](https://arxiv.org/pdf/2612.26620v1#page=3) 也给出一般有界度普适性的阈值阶。评估 81b 时，重点应放在同一过程中命中时刻的相等、漏点的整除修正和临界窗。

全过程结果另用 [Heckel 等人定理 1.7](https://pure.tue.nl/ws/portalfiles/portal/334987413/Random_Struct_Algorithms_-_2024_-_Heckel_-_The_hitting_time_of_clique_factors.pdf#page=5)。这项输入处理可整除点数的团因子。指定顶点嵌入、短余部、所有剩余类和所有过程前缀仍须另证。形式化声明明确列出外部输入。

## 3. 08 的进展和界限

用非空测试集覆盖每条超边，要求每条边至少包含一个测试集。每个测试集 $F$ 付 $q^{|F|}$，总价的最小值为 $\tau_q$。这是整数覆盖。设超图有 $N$ 个点、秩至多 $r$。若 $\tau_q\ge4\delta qN$，[Campos–Cheng 猜想 1.3](https://arxiv.org/pdf/2612.07914v1#page=3)要求在 $p/q$ 达到常数倍 $\log r$ 时，独立抽样避开所有边的概率至多为 $\exp(-\delta pN)$。[猜想 5.2](https://arxiv.org/pdf/2612.07914v1#page=18)另要求两张固定映射，同时处理所有独立集。

[Han 与 Zhan 第 6.6 节](https://arxiv.org/pdf/2612.26620v1#page=33) 宣布有猜想 1.3 的证明，并说明将另文给出。该节没有展开证明，也未声称解决指纹问题。两项完整结论都超出本仓库的证明范围。

[本仓库的一般界](avoidance.md)在 $\ln(2+\delta qN)=O(\sqrt{\ln r})$ 时，两项都达到目标阶，允许 $\delta$ 趋零。取固定正密度、$\delta qN=r$，现有充分倍率仍为对数平方阶。103 号的反例针对逐条支付残余边费用的估计。反例本身满足很强的避边概率界，不能拿来否定原猜想。交叉稀疏、变量重复受控或点可分组交换时，有各自的额外结果。

[109 号的归约](regular.md)在同一个较小的向下封闭族中，同时控制平均被阻塞点数和每个合法集合的插入概率。选择引理 [`selection`](lean/regular/CoreStatement.lean) 无条件成立。若某个点属于一条极小禁集，将该点从这条禁集删去，剩余部分称作该点的一个链接。还需要用该点被阻塞的概率控制其所有链接的整数覆盖价，精确条件见 [`LinkBound`](lean/regular/CoreStars.lean)。[两条推论](lean/regular/CoreTransfer.lean)都保留这个前提。秩二时只需买相邻单点，本仓库尚未证明一般秩下的这个条件。[五点算例](finite/core_cases.py)只检验了四组固定参数。

## 4. 高置信度与极值问题

[107 号的第一条结论](confidence.md)表明，若 $\tau_q\ge1/2$，则

$$
p/q\ge 4\log_2 r+2\ln(1/\varepsilon)+30
\quad\Longrightarrow\quad
\Pr(\text{没有抽到完整超边})\le\varepsilon.
$$

[Bell 定理 3](https://arxiv.org/pdf/2210.03691#page=2)已给出最优量级。这里做准的是失败概率一项的系数。单点边下界很简单，有分量的是对任意边族的上界。第二条结论把最坏情形做到了下一项。

令 $t=p/q$，$A_r(T,t)$ 是在秩至多 $r$、覆盖价至少 $T$ 的所有有限实例上取的避边概率上确界。固定 $r\ge1$ 和 $0<T\le1$，当 $t\to\infty$ 时，

$$
A_r(T,t)=e^{-tT}+(r-1+o(1))e^{-t}.
$$

在 $T=1$ 处两项合并为 $(r+o(1))e^{-t}$。在 $T<1$ 处把费用要求改为严格大于 $T$，结论仍成立。不同的 $t$ 可以选不同的超图。一个完全多部超图族给出下界，困难在于控制任意重叠边族的第二项。证明给单点测试小额折扣，在降秩时保留原来的避边事件。可查[有限形式](lean/confidence/PeakSupremum.lean)、[完整极限](lean/confidence/PeakLimit.lean)及[独立算例](finite/correction.py)。这一展开无法推出一般秩、任意大覆盖价的目标指数或 08 的指纹界。

[113 号](rank-two.md)把秩二情形推广到任意费用。写 $T=m+x$，其中 $m$ 是非负整数，$0\le x<1$。对 $0<z\le1/16$ 和 $t\ge(10^4/z^2)^4$，

$$
(2-e^{-t})^m\le e^{tT}A_2(T,t)\le e^{(\ln 2+4z)T}.
$$

固定正整数 $m$ 时，首项是 $(2^m+o(1))e^{-tm}$。允许正整数 $m$ 任意变化，或实数 $T$ 以任意速度趋于无穷时，每单位费用的对数修正仍趋于 $\ln 2$。条件改成严格大于 $T$ 也成立。下界是互不相交的完全二部图加单点边，核心在上界对任意权重和任意规模同时有效。证明用两次替换覆盖测试，一次删去低度点，一次独立随机删点。固定非整数 $T>1$ 的精确系数和所有有限时间上的最优界尚待解决。[小规模计算](finite/dyad.py)只在有限网格检验更强的不等式。

## 5. 后续复核顺序

1. 逐项复核宽度二的输入、同一分割的四种成本、跨块带符号输出和量词顺序。将原稿、增长宽度与宽度二归为同一研究。
2. 单独复核普适性的预嵌入、指定点和短余部。按文献定理的原始量词核查 `FactorInput`，分开审查一密度结论和有外部输入的过程结论。
3. 区分秩二中固定整数费用的首项与费用增长时的对数极限。对照高置信度界中的自然对数与二进制对数。检查权重放大时单点测试和其余测试的费用差异，单独处理覆盖价靠近一的边界。
4. 对 08 优先检查指纹映射和概率证明预告的适用范围。先攻固定密度且 $\delta qN=r^\alpha$ 的区间。逐项费用已知有障碍，优先尝试让多条残余边共用同一测试。若使用分数覆盖，须核算还原整数覆盖的损失。概率和指纹分别验收。
5. 将投影作为独立模型复核，将典型输入和有限辅助预算放在一起比较。有限测试、Lean 声明数与中间版本数均不计作独立数学贡献。

形式化检查可核实所写命题。文献优先权、模型与原问题是否完全等价、独立复现和后续影响仍须另行评估。
