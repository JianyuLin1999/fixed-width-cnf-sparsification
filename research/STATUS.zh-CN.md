# 研究进展与未解问题

2026 年 12 月 17 日 · [English](README.md) · [证明索引](index.md) · [复核说明](verification.md) · [原版 v1.2.0](https://github.com/JianyuLin1999/fixed-width-cnf-sparsification/tree/v1.2.0)

**核验状态**　13 组有限检验已通过。这次合并后的全库编译和内核回放还在进行。分项核验不能替代对这一份源码的完整复核，详见[复核说明](verification.md)。

**目前有两项最适合优先复核。** 原论文的直接升级是宽度二的精确首项和增长宽度的统一下界。另一项是随机图普适性的全过程判据，来自超图覆盖研究。两者在数学上可以分别审阅。高置信度概率界有独立的尖锐结论。一般超图的两道对数尺度猜想依然开放。

下列编号沿用工作稿，便于找回旧结论。这里按问题归类，不按文件数计算成果。仓库记录形式化源码、证明入口、有限算例和复核程序。

| 问题 | 当前结论 | 主要限制 | 入口 |
| --- | --- | --- | --- |
| 40，原稿升级 | 宽度二子句密度与出现次数的匹配首项。增长宽度下排除一种统一预算 | 精确保留解集。一般宽度常数和缩小速率区间仍有缺口 | [模型](lean/binary/PrintedModel.lean) · [极限](lean/binary/PrintedLimits.lean) · [增长宽度](lean/width/TunedBarrier.lean) |
| 81b，独立问题 | 最大一密度普适性。允许有界漏点的随机加边过程和临界窗 | 过程与窗口使用一项已发表的团因子定理。最大一密度结论自含 | [预嵌入与一密度](lean/universality/AnchorTheorem.lean) · [外部前提](lean/universality/OrdersFactor.lean) · [过程](lean/universality/OrdersGraph.lean) |
| 08，超图覆盖 | 一般参数下的概率和指纹界，部分区间达到目标阶。另有若干结构特例 | 高费用、缺乏对称性时仍有对数损失 | [概率](lean/methods/BarrierTail.lean) · [指纹](lean/methods/BarrierMaps.lean) · [方法限制](lean/methods/BarrierStatement.lean) |
| 107、108，高置信度 | 失败概率项的自然对数系数最优。固定秩下求出最坏避边概率的前两项 | 未确定秩项的最优系数，也未覆盖任意大费用的目标指数 | [上界](lean/confidence/ConfidenceProduct.lean) · [下界](lean/confidence/ConfidenceSharp.lean) · [极限](lean/confidence/PeakLimit.lean) |
| 05、04、29、31，改变表示模型或输入分布 | 投影最坏情形、典型输入的字典成本、辅助变量预算、观察随机图后的删边 | 误差、输出宽度、是否唯一扩展、随机输入等条件不能混用 | [模型对照](representations.md) · [投影](lean/projection/LinkedSharp.lean) · [典型输入](lean/typical/ProfileLaw.lean) |

## 1. 原论文到底增加了什么

令 $S=\log_2(1/\varepsilon)/\varepsilon$。每片用原变量、子句宽度至多二，可以有正负两种文字。允许 $\operatorname{poly}(n)2^{\varepsilon n}$ 片相互重叠，要求所有解恰好保留。先对固定的 $\varepsilon$ 求所有充分大 $n$ 的可行预算下确界，再令 $\varepsilon$ 趋零。

- 最坏单片子句数除以 $n$ 为 $(1/8+o(1))S$。
- 单个文字出现次数峰值为 $(1+o(1))S$。正负号合并按变量计数仍有同一首项。
- 一套不相交分割同时给出上界。两项下界可以使用不同输入。

直观地说，下界能迫使某一片内约 $(1-x)n$ 个变量各自出现至少约 $xS$ 次。度数求和再除以二给出子句密度系数 $x(1-x)/2$，在 $x=1/2$ 取到 $1/8$。考察最重的变量则令 $x$ 逼近一。这个优化是初等计算。实质困难是让出现次数的约束在任意有符号、跨块改写的覆盖下仍有效，并找到同时达到各上界的分割。总文字槽数、豁免变量和矩的公式属于同一条曲线的推论。

对增长宽度，取 $\varepsilon=k^{-k}$ 已能迫使候选预算 $(C/\varepsilon)^k$ 的底数参数 $C$ 至少按 $\ln k$ 增长。这回答了 [Calabro 第 5.5 节](https://cseweb.ucsd.edu/~ccalabro/thesis.pdf#page=59)第一问中速率区间不随宽度变化的版本。若速率区间允许缩为 $\varepsilon\le\eta(k)$，在 $\eta(k)^{-1/k}$ 上仍相差约一个 $k$ 因子。结论不推出 SAT 判定时间下界。[完整范围](cnf.md)

## 2. 为什么随机图结果单列

设 $\Delta\ge2$ 和 $h$ 固定。随机排列所有可能的边，逐条加入。设 $Z$ 是当前图中不属于任何 $K_{\Delta+1}$ 的顶点数。以趋于一的概率，**在同一次过程的每一步，对每个 $0\le a\le h$ 同时成立**，当前图能包含全部 $n-a$ 点最大度至多 $\Delta$ 的图，当且仅当

$$
Z\le a+\mathbf 1_{(\Delta+1)\nmid(n-a)}.
$$

目标图各自可以选不同嵌入，允许多余边。这个判据同时确定首次成立的时刻。[临界窗](universality.md)给出对所有抽样概率一致的绝对误差。五点、最大度二、不漏点时，两次命中时刻相同的概率仅为 $1/28$，可查[独立穷举](finite/expected/universality.txt)。

证明沿用 [Campos 等人的预嵌入思想](https://arxiv.org/pdf/2612.11595v2#page=33)，并给出其猜想 5.1 要求的一密度结论。全过程结果另用 [Heckel 等人定理 1.7](https://pure.tue.nl/ws/portalfiles/portal/334987413/Random_Struct_Algorithms_-_2024_-_Heckel_-_The_hitting_time_of_clique_factors.pdf#page=5)。这项输入处理可整除点数的团因子。指定顶点嵌入、短余部、所有剩余类和所有过程前缀仍须另证。形式化声明明确列出外部输入。

## 3. 08 的进展和界限

用非空测试集覆盖每条超边，要求每条边至少包含一个测试集。每个测试集 $F$ 付 $q^{|F|}$，总价的最小值为 $\tau_q$。这是整数覆盖。设超图有 $N$ 个点、秩至多 $r$。若 $\tau_q\ge4\delta qN$，[Campos–Cheng 猜想 1.3](https://arxiv.org/pdf/2612.07914v1#page=3)要求在 $p/q$ 达到常数倍 $\log r$ 时，独立抽样避开所有边的概率至多为 $\exp(-\delta pN)$。[猜想 5.2](https://arxiv.org/pdf/2612.07914v1#page=18)另要求两张固定映射，同时处理所有独立集。

[现有一般界](avoidance.md)在 $\ln(2+\delta qN)=O(\sqrt{\ln r})$ 时，两项都达到目标阶，允许 $\delta$ 趋零。取固定正密度、$\delta qN=r$，现有充分倍率仍为对数平方阶。103 号的反例针对逐条支付残余边费用的估计。反例本身满足很强的避边概率界，不能拿来否定原猜想。交叉稀疏、变量重复受控或点可分组交换时，有各自的额外结果。

## 4. 高置信度与极值问题

[107 号的第一条结论](confidence.md)表明，若 $\tau_q\ge1/2$，则

$$
p/q\ge 4\log_2 r+2\ln(1/\varepsilon)+30
\quad\Longrightarrow\quad
\Pr(\text{没有抽到完整超边})\le\varepsilon.
$$

[Bell 定理 3](https://arxiv.org/pdf/2210.03691#page=2)已给出最优量级。这里做准的是失败概率一项的系数。单点边下界很简单，有分量的是对任意边族的上界。第二条结论把最坏情形做到了下一项。

令 $t=p/q$，$A_r(T,t)$ 是在秩至多 $r$、覆盖价至少 $T$ 的所有有限实例上取的避边概率上确界。固定 $r\ge1$ 和 $0<T\le1$，当 $t\to\infty$ 时，

$
A_r(T,t)=e^{-tT}+(r-1+o(1))e^{-t}.
$

在 $T=1$ 处两项合并为 $(r+o(1))e^{-t}$。在 $T<1$ 处把费用要求改为严格大于 $T$，结论仍成立。不同的 $t$ 可以选不同的超图。一个完全多部超图族给出下界，困难在于控制任意重叠边族的第二项。证明给单点测试小额折扣，在降秩时保留原来的避边事件。可查[有限形式](lean/confidence/PeakSupremum.lean)、[完整极限](lean/confidence/PeakLimit.lean)及[独立算例](finite/correction.py)。任意大覆盖价下的目标指数以及 08 的指纹问题仍然开放。

## 5. 后续复核顺序

1. 逐一定义宽度二的输入、同一分割的四种成本、跨块带符号输出和量词顺序。将原稿、增长宽度与宽度二归为同一研究。
2. 单独复核普适性的预嵌入、指定点和短余部。按文献定理的原始量词核查 `FactorInput`，分开审查一密度结论和有外部输入的过程结论。
3. 对照高置信度界中的自然对数与二进制对数。检查权重放大时单点测试和其余测试的费用差异，单独处理覆盖价靠近一的边界。
4. 对 08 先攻固定密度且 $\delta qN=r^\alpha$ 的区间。逐项费用已知有障碍，优先尝试让多条残余边共用同一测试。若使用分数覆盖，须核算还原整数覆盖的损失。概率和指纹分别验收。
5. 将投影作为独立模型复核，将典型输入和有限辅助预算放在一起比较。有限测试、Lean 声明数与中间版本数均不计作独立数学贡献。

形式化检查可核实所写命题。文献优先权、模型与原问题是否完全等价、独立复现和后续影响仍须另行评估。
