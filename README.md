# Erdős–Szekeres 凸多边形问题

Research notes, partial results, Lean 4 proofs and computational certificates for the happy ending problem. **The general conjecture remains open in this collection.**

给定平面上任意一组无三点共线的点，至少需要多少个点，才能保证从中选出一个凸 $n$ 边形的全部顶点？所选多边形的内部允许有其他点。把这个最少点数记作 $ES(n)$，猜想为

$$
ES(n)=2^{n-2}+1\qquad(n\ge3).
$$

本仓库保存截至 2026 年 12 月 28 日的研究草稿、反例、程序及证明。**一般上界仍未证出。** 各篇保留推导时的假设与记号，有的以点数计链长，有的以边数计。涉及新结果的文字尚待独立复核。

## 从哪里读起

- [最大多边形的支撑点比例](最大多边形的支撑点比例.md)给出 $N=2^{k-1}$ 且最大凸集恰有 $k$ 点的整数构造。截住全部凸 $k$ 边形最少要 $N/2$ 点，若在每个多边形上取同一方向的支撑点，最小比例却趋于 $17/32$。任意两个方向的支撑点集至少重合约 $N/16$ 点。附[计数的 Lean 证明](SupportFraction.lean)、[方向扫描](support_fraction.py)和[256 点坐标](supports256.csv)。
- [递归中重选方向](递归中重选方向.md)证明，若两条最长链落在相应的重叠弧内，就可以保留一个方向并重选另一个方向，仍得到猜想的界。给出取等构造，在这一族 $N=2^m$ 点上，递归极端二分最少需要 $N/10+O(\sqrt N)$ 个不同方向。[1024 个整数点](flexible-1024.csv)恰需 102 个方向，最大凸子集有 11 点。附[Lean 证明](FlexibleDirections.lean)和[复算程序](flexible_directions.py)。
- [两个方向的交替二分](两个方向的交替二分.md)允许每个结点从两套投影中任选一套做极端分割，另一投影可交错。证明四个半圆及其重叠段的合并上界，从而得到这类点集上的通式和双向杯帽上界。附[递归计数的 Lean 证明](TwoDirections.lean)、[整数点与参数复算](two_directions.py)及不能用单一方向递归二分的六点例子。
- [旋转方向与二进制球](旋转方向与二进制球.md)证明，若点集能沿某个固定方向递归二分，且无凸 $(m+2)$ 边形，那么沿任意新方向测得最长杯为 $p$ 边时都有 $|P|\le\sum_{j=0}^p\binom mj$。文中还给出两方向合并的界及最长帽都穿过同一截点时的精确上界。附[计数的 Lean 证明](RotationBalls.lean)和[整数点检验](rotation_balls.py)。
- [多条长杯的分界次序](多条长杯的分界次序.md)给出两组分别只看起点或终点的单调分数，用它们选择至少增加 2 的随行坐标。常数 2 可在满足标号公理的整数点集上取到。附[Lean 证明](Staircase.lean)和[构造复算](staircase.py)。
- [加长配链的精确条数](加长配链的精确条数.md)证明，在 $N$ 点中禁止四点帽和 $(m+1)$ 点杯，若配链总长至少为 $m+1+a$，则两两交错的 $m$ 点杯的最佳保证数为 $\max\{0,N-\binom m2-\binom{a+2}2+\mathbf1_{\{N=\binom{m+1}2\}}\}$。平面整数点可以取等。见[保证数](LongLacing.lean)和[整数点取等的 Lean 证明](IntegerLacing.lean)、[构造与穷举](long_lacing.py)及[三角格长路的精确界](多格平移的三角格.md)。
- [固定帽长的前两项](固定帽长的前两项.md)给出固定 $d\ge3$ 时的估计。若无 $(d+2)$ 点帽和凸 $(m+1)$ 边形，最大点数为 $\binom md+O_d(m^{d-1-1/8})$，前两项与分层构造吻合。证明用到[多格平移定理](多格平移的三角格.md)。附[有限界的 Lean 证明](FixedCap.lean)、[二维证明](OffsetPath.lean)、[数值复算](fixed_cap.py)和[单射检查](fixed_cap_check.py)。
- 禁止五点帽时，[三层问题的次高次项](三层问题的次高次项.md)和[五点帽的第二次压缩](五点帽的第二次压缩.md)用统一的优先次序把误差进一步降到 $O(m^{7/4})$。[五点帽的树形分块](五点帽的树形分块.md)进一步把两种参数的误差降到 $O(m^{5/3}(1+\log m)^{1/3})$，附[分块检查](tree_caps.py)与[压缩检查](tree_caps_check.py)。[矩形分割](五点帽的矩形分割.md)进一步将余项改进为 $O(m^{3/2}(1+\log m)^6)$，附[矩形与路径](rect_caps.py)及[盒子压缩](rect_caps_check.py)的复算程序。
- [多次压缩与固定帽长](多次压缩与固定帽长.md)证明，固定 $d\ge3$，若无 $(d+2)$ 点帽和凸 $(m+1)$ 边形，则点数至多为 $\binom{m+1}{d}+O_d(m^{d-3/2})$。相比普通杯帽界，次高次项减少了 $(d-2)m^{d-1}/(d-1)!$。附[有限上界的 Lean 证明](MultiShift.lean)和[复算程序](multi_shift.py)。
- [五点帽与相邻切片](五点帽与相邻切片.md)证明，无五点帽和凸 $(k+1)$ 边形时，点数至多为 $\binom{k}{3}+\frac14k^2+O(k\log k)$。关键是把[平移后的相邻首尾定理](平移后的相邻首尾.md)应用到压缩后的切片。附 [Lean 总定理](DoubleSlice.lean)、[二维引理](Shifted.lean)及[数值复算](double_slice.py)。
- [相邻凸包间隙](相邻凸包间隙.md)用三项转向条件证明一般猜想的一个受限情形。关键是把最长杯改成经过指定的凸包前缀，保留原长度。这一步及两条整数标号不等式有 [Lean 证明](AdjacentGaps.lean)，另附[坐标检查与三个障碍](adjacent_gaps.py)。
- [凸包区间与奇数子集](凸包区间与奇数子集.md)给出一个不限制射线组数的充分条件。在此条件下能将每个点分配给不同的奇数子集，子集大小不超过该点的组数。经典构造同时达到每一层的上界。见[区间算法](odd_boxes.py)和 [Lean 核验](OddBoxes.lean)。
- [主文](凸多边形问题.md)给出一般下界的整数构造、等价表述和上界证明遇到的障碍。可用[32 个点的坐标](points32.csv)核对七边形情形。
- [指定顶点与奇数子集](指定顶点与奇数子集.md)证明，若经过某个凸包顶点的凸多边形最多只有四个顶点，则凸包顶点与三组内点合计最多有 $3k-4$ 个。附 [Lean 组合证明](ShortRoot.lean)和 [17 点取等构造](rooted17.csv)。
- [最长杯的空弦与截集](最长杯的空弦与截集.md)给出任意帽长限制下的端点截集。若没有五点帽和凸 $(k+1)$ 边形，点数至多是 $\binom{k}{3}+\frac{5}{12}k^2+O(k)$，附 [Lean 核验](ChordCover.lean)、[复算程序](chord_cover.py)和 [8 点例子](chord8.csv)。
- [四点杯与三组内点](四点杯与三组内点.md)证明，若经过某个凸包顶点的凸多边形至多有五个顶点，且全局最大凸子集大小为 $k\ge5$，则 $M_1\le6k-15$，每个 $k$ 都能取等。见 [21 点坐标](rooted21.csv)、[整数带引理](FourBand.lean)和[有限排除证书](four-cup-proof.zip)。
- [格路离开竖线的高度](格路离开竖线的高度.md)按指定顶点和组数同时计数，对所有参数给出取等构造和充分条件。[复算程序](rooted_paths.py)会逐点列出奇数子集。
- [凸包边与三组内点](凸包边与三组内点.md)证明，若两条相邻凸包边各自能参与的最大凸多边形均只有 $h$ 个顶点，$h$ 为凸包顶点数，则恰有三组正射线的内点最多有 $\binom h3+(k-h)\binom{h-1}2$ 个。附[两类取等构造和编号检查](hull_edge_bounds.py)。
- [三角形凸包与三种边色](三角形凸包与三种边色.md)给出一种三角形凸包的分层情形，最大凸子集大小为 $k$ 时最多有 $k+\binom{k}{3}$ 个点。每个 $k$ 都能取等，附[整数构造](triangle_layers.py)、[26 点例子](triangle26.csv)和 [Lean 核验](TriangleLayers.lean)。
- [三组内点与凸六边形](三组内点与凸六边形.md)证明每个内点有三组正射线时，保证凸六边形恰需 16 点。附 15 点整数例子及 [Lean 与 Python 的独立复核包](six-runs-proof.zip)。
- [三组射线的上界](三组射线的上界.md)给出一个覆盖所有 $n$ 的受限情形。如果每个内点都有三组正射线，$2^{n-2}+1$ 个点足以保证凸 $n$ 边形。附[七张图的独立检查器和证书](ray-rank-proof.zip)。
- [空组与凸链](空组与凸链.md)证明五组内点有相同链长记录时，重数至多为 $k-3$，凸包有 $k$ 个顶点时至多为 $k-4$。两界在允许重复的参数上可达。见[取等构造与坐标核对](hull_ranks.py)。
- [按两条链分层](逐层减少入边组数.md)将入边组数逐层减一，在任意固定的 $t$ 下把格路上界再减去 $\binom{k-2}{2t+1}$。见[递推复算](run_recursion.py)。
- [射线分组与奇数子集](射线分组与奇数子集.md)给出经典下界构造中精确的奇数二项式分布，以及任意点集的逐层上界。见[射线与格路检查](ray_groups.py)。
- [内点与凸包三角形](内点与凸包三角形.md)证明，若凸包已有最大可能的 $k$ 个顶点，则每个三组内点都能分配到一个包含它的不同凸包三角形。上界 $\binom{k}{3}$ 可达。见 [Lean 核验](HullMatch.lean)和[实际分配](hull_triangles.py)。
- [有序符号](有序符号.md)说明如何把平面点集转化为有序三元组的转向，并区分平面可实现性与四点条件。
- [公切线与最大多边形](公切线与最大多边形.md)用支撑方向和交叉计数把截集上界降到 $2048(N/k)^3$，得到 $4096N^2\le(n-1)^3$ 的半数推论。见[有理数复验](tangent_check.py)。
- [换段引理的指数](换段引理的指数.md)给出抽象序列族的下界 $R^2/(8\log_2^2 R)$，说明单靠换段无法把二次指数降低任意固定的正数。
- [最大多边形的截集](最大多边形的截集.md)给出不依赖枚举的超线性范围。用至多 $256(N/k)^4$ 个点可以截住所有最大凸 $k$ 边形。因此 $512N^3\le(n-1)^4$ 时，能从没有凸 $n$ 边形的点集中保留至少一半，避开凸 $(n-1)$ 边形。见 [Lean 核验](EdgeCover.lean)和[选点程序](edge_cuts.py)。
- [用十点组选出一半](用十点组选出一半.md)给出 $N\le2\lfloor(115(n-2)-17)/68\rfloor$ 的统一范围及奇偶改进。用 [half_ten.py](half_ten.py) 可直接从整数坐标中选点。
- [十点中的七边形](十点中的七边形.md)证明每十点有凸七边形时，最大凸子集至少有 $(2N-15)/3$ 个点。另见[单链精确值](十点中的七点杯.md)、[有限排除证书](ten-proof.zip)和[从四点中添三点](从四点中添三点.md)的加权不等式。
- [最近点对的划分](最近点对的划分.md)用首尾链长给出加权二进制树，并用 13 个点说明基于局部最大斜率的两种扫描规则都可能漏掉全部合格半数组。见[复核程序](last_pair_check.py)。
- [支撑方向与半数引理](支撑方向与半数引理.md)区分支撑方向、最大整数环流和实际截集。13 点的最小性有[计算证书](support-proof.zip)，三组整数例子可运行 `python -B support_check.py` 核对。
- [两次取子集](两次取子集.md)给出允许重叠的递推条件，证明没有凸六边形时可指定一个凸包顶点并保留至少一半点，使余下不含凸五边形。附有[排除证书](paired-proof.zip)。
- [指定点与半数引理](指定点与半数引理.md)把前一条的指定范围扩充到任意一个点。指定两个点时，最小反例有 13 点。若要求二者都是内点，最小反例有 15 点。见[坐标与核验](retain_examples.py)。
- [极大凸子集的权重](极大凸子集的权重.md)给出 $\sum 3^{|C|-N}\le1$ 的等号结构与精确第二大值。最大凸 $k$ 边形在 $k\ge4$ 时至多有 $3^{N-k}$ 个。见[形式化计数](FacetWeight.lean)和[整数构造](extreme_weight.py)。
- [极大凸子集的公共顶点](极大凸子集的公共顶点.md)给出所有至多删 $s$ 点的极小方案之并的精确上界。另见[两种加强版半数引理的最小反例](半数与极大子集.md)。
- [三层问题](边界缺格与线性余项.md)说明如何把两侧的缺格用于计数。[终点森林](终点森林.md)处理了内部标号填满的特殊情形。[分块的统一次序](分块后的一致次序.md)给出了长杯首尾必须增加的坐标。
- [任意三元着色](任意着色与强多边形.md)讨论没有几何相容条件的相关问题。其第 8 节区分了形式化的显式上界和仍为纸笔证明的加强版。
- [七边形计算笔记](七边形上界67.md)记录一条得到 67 的计算路线，文首列出了后续更强的外部预印本。仓库中的证书只针对相应笔记所列的子问题。
- [42 点的必要条件](四十二点的必要条件.md)借用该预印本的部分结论，列出将七边形上界从 60 降到 59 所需排除的情形。这一步尚未完成。

## 主要证明与核验范围

| 问题 | 论证 | Lean 4 文件 |
|---|---|---|
| 跨列编号差与两种标记的传递 | [四点杯与三组内点](四点杯与三组内点.md) | [FourBand.lean](FourBand.lean) |
| 计算三角形凸包的分层上界 | [分层计数](三角形凸包与三种边色.md) | [TriangleLayers.lean](TriangleLayers.lean) |
| 给内点分配不同三角形 | [分配定理](内点与凸包三角形.md) | [HullMatch.lean](HullMatch.lean) |
| 最长杯的交错 | [三角格上的整数环流](Baek猜想5.md) | [Weave.lean](Weave.lean) |
| 二维路径 | [相邻首尾](相邻首尾.md) | [Adjacent.lean](Adjacent.lean) |
| 三层切片 | [固定元素降维](固定元素降维.md) | [ThreeLayer.lean](ThreeLayer.lean) |
| 交换与计数 | [交换步与共端帽](交换步与共端帽.md) | [SweepBound.lean](SweepBound.lean) |
| 多条长杯的分界次序 | [分界比较与阶梯引理](多条长杯的分界次序.md) | [Staircase.lean](Staircase.lean) |
| 固定帽长的前两项 | [阈值与分块](固定帽长的前两项.md) · [二维平移](多格平移的三角格.md) | [FixedCap.lean](FixedCap.lean) · [OffsetPath.lean](OffsetPath.lean) |
| 固定帽长下同时缩短多个层级 | [多次压缩与固定帽长](多次压缩与固定帽长.md) | [MultiShift.lean](MultiShift.lean) · [multi_shift.py](multi_shift.py) |
| 合并相邻两层及二维首尾条件 | [五点帽与相邻切片](五点帽与相邻切片.md) · [平移后的相邻首尾](平移后的相邻首尾.md) | [DoubleSlice.lean](DoubleSlice.lean) · [Shifted.lean](Shifted.lean) |
| 最长杯的端点截集与五点帽推论 | [空弦与截集](最长杯的空弦与截集.md) | [ChordCover.lean](ChordCover.lean) |
| 三层显式上界 | [边界缺格与线性余项](边界缺格与线性余项.md) | [LinearBound.lean](LinearBound.lean) |
| 链的拼接和极大区间 | [换色位置与极大区间](换色位置与极大区间.md) | [Splice.lean](Splice.lean) |
| 两条链同时换尾 | [同时交换两条长链](同时交换两条长链.md) | [Exchange.lean](Exchange.lean) · [七点例子与枚举](exchange_check.py) |
| 交替长链与三步上界 | [交替长链的拼接](交替长链的拼接.md) | [Shortcut.lean](Shortcut.lean) |
| 四点杯帽的端点全序 | [交替环与端点次序](交替环与端点次序.md) | [EndpointOrder.lean](EndpointOrder.lean) |
| 混合秩限制 | [双向长链与混合秩](双向长链与混合秩.md) | [DoubleEnd.lean](DoubleEnd.lean) |
| 最长杯的分离数 | [最长杯的共同截线](最长杯的共同截线.md) | [Windows.lean](Windows.lean) |
| 长杯的首尾偏差 | [首尾总和的下降](首尾总和的下降.md) | [Drop.lean](Drop.lean) |
| 首尾偏差的改进误差界 | [分尺度的首尾下降](分尺度的首尾下降.md) | [ScaledDrop.lean](ScaledDrop.lean) |
| 经过截线的首尾匹配 | [截线与首尾错位](截线与首尾错位.md) | [CutCover.lean](CutCover.lean) |
| 内部标号填满时的精确值 | [终点森林](终点森林.md) | [TerminalForest.lean](TerminalForest.lean) |
| 共终点链 | [前缀码与分层](共用终点的前缀码.md) | [Split.lean](Split.lean) |
| 极大杯的公共顶点 | [极大凸子集的公共顶点](极大凸子集的公共顶点.md)第 8 节 | [CommonCup.lean](CommonCup.lean) |
| 局部凸子集 | [五点与八点](五点与八点.md) | [ChainFive.lean](ChainFive.lean) · [HalfPlan.lean](HalfPlan.lean) |
| 循环序列的截集 | [最大多边形的截集](最大多边形的截集.md) | [EdgeCover.lean](EdgeCover.lean) |
| 十至十三点组的整数计数 | [用十点组选出一半](用十点组选出一半.md) | [HalfTen.lean](HalfTen.lean) |
| 任意着色的强多边形 | [共端链](任意着色与强多边形.md) | [Strong.lean](Strong.lean) |

Lean 的检查对象是文件中的定理及其明确假设。以 `LinearBound.lean` 为例，`four_linear` 从四点条件、杯帽长度上限和禁共端条件出发。由实平面得到这些条件的几何论证写在笔记中。计算证书验证具体公式，几何归约及外部引理仍须单独核对。

## 复算

在仓库根目录运行以下命令。前两个例子只需要 Python 3 标准库，分别读入现成的点集和重新生成点集。完整枚举七元子集需要更长时间。

~~~sh
python -B convex_check.py --load points32.csv
python -B convex_check.py 7
python -B convex_check.py 7 --brute
python -B odd_boxes.py points32.csv
python -B adjacent_gaps.py points32.csv --origin 1
python -B chord_cover.py --test
python -B chord_cover.py --points chord8.csv
python -B fixed_cap.py --test
python -B offset_path.py --rounds 2500
~~~

使用 Lean 4.24.0 和自带的 Std。`ChordCover.lean` 使用同目录的 `LinearBound.lean`，检查步骤见[截集定理第 5 节](最长杯的空弦与截集.md)。`MultiShift.lean` 的依赖顺序见[多次压缩第 9 节](多次压缩与固定帽长.md)。`DoubleSlice.lean` 的依赖顺序见[相邻切片第 7 节](五点帽与相邻切片.md)。`FixedCap.lean` 的完整编译顺序见[固定帽长第 10 节](固定帽长的前两项.md)。以下是独立检查的例子。

~~~sh
lean -DwarningAsError=true LinearBound.lean
lean -DwarningAsError=true Strong.lean
lean -DwarningAsError=true Splice.lean
lean -DwarningAsError=true Windows.lean
lean -DwarningAsError=true ScaledDrop.lean
lean -DwarningAsError=true CutCover.lean
lean -DwarningAsError=true Exchange.lean
lean -DwarningAsError=true CommonCup.lean
lean -DwarningAsError=true HalfTen.lean
lean -DwarningAsError=true EdgeCover.lean
lean -DwarningAsError=true OddBoxes.lean
lean -DwarningAsError=true AdjacentGaps.lean
~~~

文件名以 `-proof.zip` 结尾的是独立计算证书包。请分别解压到不同目录，按对应笔记或包内说明运行。部分包需要编译 C++ 检查器。

## PDF 与排版源文件

- [交错长链（中文）](交错长链.pdf) · [TeX](paper-source/note.tex) · [插图和页眉脚本](paper-source/make_note.py)
- [Interweaved laced cups and integer circulations](interweaving.pdf) · [TeX](paper-source/interleaving.tex)
- [Local bounds for monotone paths in ordered triple colorings](local-bounds.pdf) · [TeX](paper-source/local-bounds.tex)

在 `paper-source` 中用 XeLaTeX 对各源文件编译两遍。中文稿还需运行 `python make_note.py`，依赖 `pypdf` 和 `reportlab`。字体配置见各文稿开头。

