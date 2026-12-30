# Erdős–Szekeres 凸多边形问题

Research notes, partial results, Lean 4 proofs and computational certificates for the happy ending problem. **The general conjecture remains open in this collection.**

给定平面上任意一组无三点共线的点，至少需要多少个点，才能保证从中选出一个凸 $n$ 边形的全部顶点？所选多边形的内部允许有其他点。把这个最少点数记作 $ES(n)$，猜想为

$$
ES(n)=2^{n-2}+1\qquad(n\ge3).
$$

本仓库保存截至 2026 年 12 月 30 日的研究草稿、反例、程序及证明。**一般上界仍未证出。** 各篇保留推导时的假设与记号，有的以点数计链长，有的以边数计。涉及新结果的文字尚待独立复核。

## 从哪里读起

- [两族交换次序给出的有限上界](两族交换次序的有限上界.md)把三层问题化成两族全序与共用首尾的两条路。得到 $N(7,5,6)=25$ 和 $41\le N(8,5,7)\le44$。附[可重放的公式和不可满足证明](dual-grid-proof.zip)。这里的点集另受杯、帽长度限制。

- [分段切口的补全与计数](分段切口的补全与计数.md)给出部分边色表的补全公式，精确计算每对目标首尾被选中的次数，另给出一个例子区别两种缺格计数。附[复核程序](cut_extension.py)。

- [分块选择与外积相关性](分块选择与外积相关性.md)用缩并和外乘给出三层问题的目标维数。连续分块的全部选择必迫使满长杯、帽共用两端。非连续分块则给出 12、13、14 个点的降秩例子。附[坐标和核查程序](block_exterior.py)。

- [两侧链长同时受限的上界](两侧链长同时受限的上界.md)研究杯、帽最多分别有 $p,q$ 条边，且禁止 $r$ 边帽与 $s$ 边杯共用首尾的点集。对固定 $r,s$ 给出 $O_{r,s}(p^{r-1}q^{s-1})$ 上界。$r=2$ 时另给出同阶构造。附[复核程序](chord_bounds.py)。

- [下公切线与帽长](下公切线与帽长.md)证明，用下公切线斜率代表各个点组之间的斜率后，杯能还原到指定首尾，原来最长帽有 $B\ge3$ 个点时，新帽最多有 $2B-3$ 组。给出每组两点的取等构造与[程序](tangent_pairs.py)。

- [每点一个参数的外积](每点一个参数的外积.md)证明原来的外积编码在任意固定线性映射下，所有子集上的最大秩亏恰好等于按最长杯计算的最大维数缺口。每点一个参数就足够，无需给每一步另乘标量。附[程序](vertex_exterior.py)。这给出几何计数界的等价表述，仍缺一般上界证明。

- [弦两侧的精确计数](弦两侧的精确计数.md)证明，若每条弦的横坐标居中的点都在弦的同一侧，且杯、帽分别至多有 $A,B$ 个点，则最多有 $\lfloor AB/2\rfloor$ 点。给出所有参数的取等构造，并附 [Lean 上界证明](UniformChord.lean)与[核查程序](endpoint_exterior.py)。

- [共端点图与外积秩](共端点图与外积秩.md)用杯与帽的共同首尾构造图，算出相应外积矩阵的秩。给出一个六点反例，说明只为实际出现的杯帽长度对保留维数会低估点数。

- [分层外积与任意次数的秩](分层外积与任意次数的秩.md)允许每条边在不同步数另乘独立标量，对任意选定的次数，证明所有子集上最大秩亏的精确公式。要靠它解出一般猜想，还需要相应的几何计数界。附[复核程序](layered_exterior.py)。

- [下凸链的外积编码](下凸链的外积编码.md)用任意无凸 $(m+2)$ 边形点集的所有下凸链构造逐点向量，证明零到三次投影的秩达到 $\min(|P|,\sum_{h=0}^d\binom mh)$。三次结论用到 Baek 定理。文中另给出高次的条件性推广，[程序](cup_exterior.py)可复核。最大秩等式本身仍允许行数超过维数。

- [多处分割与补入的次序](多处分割与补入的次序.md)（待独立复核）研究多个切口的重叠计数。在[分簇条件](两列与公共尾段.md)下，排除凸 $(m+2)$ 边形，并要求同一开半圆内的尾段与指定点能取到 $m+1$ 个凸位置点。附[带符号排列复核程序](dummy_order.py)。

- [两项亏损与分簇十八边形](两项亏损与分簇十八边形.md)给出[分簇条件](两列与公共尾段.md)下无凸十八边形的最大点数 **65,536**。若两个缺项的和超标，矩形定理会迫使另外两项各亏至少 1。附 [Lean 整数证明](DoubleLoss.lean)、[核验程序](double_loss.py)和[坐标](arcs65536.csv)。

- [矩形中的偏序计数](矩形中的偏序计数.md)证明带符号排列对应的小矩形在每个左下封闭区域的总贡献不超过其面积。若两块能按指定侧接长且用完全部长度，前者的对侧秩小于块长，分簇模型的二项式上界对所有 $m$ 成立。附[复核](rectangle_order.py)和 [Lean 数值部分](RectOrder.lean)。

- [宽度加权与分簇十七边形](宽度加权与分簇十七边形.md)在[分簇条件](两列与公共尾段.md)下给出无凸十七边形的最大点数 **32,768**。用 48 个已知估计和一次首行面积计算控制缺项。附 [Lean 整数证明](WidthBalance.lean)、[复核程序](width_balance.py)和[取等坐标](arcs32768.csv)。

- [反向块与满长近链](反向块与满长近链.md)用两侧的不同删列规则预留一行。若反向块之前没有长为 $M-s_h$ 的横向块，或最后一个这样的块与反向块之间至多有 $s_h-t+2$ 个正贡献块，得到斜边上界。附 [Lean 数值核验](SingleOpposite.lean)和[构造程序](single_opposite.py)。

- [区间重排与任意截断](区间重排与任意截断.md)给出保留指定数量、控制分界两侧单调长度的重排，不增加任何连续区间的先增后减长度。由此去掉满额块前的截断上限，并允许共同方向条件有一个指定侧任意的半圆尾段。附 [Lean 证明](Reorient.lean)、[重排算法](reorient.py)和[圆周拼接检查](arc_splice.py)。

- [一列两侧的容量](一列两侧的容量.md)对任意 $t\ge4$，若在某个满额块 $h$ 之前各块都以它为指定侧的点，且至多截去 $1+\lfloor t/5\rfloor$，就能证明该宽度估计。小宽度和短远链情形有加强。附 [Lean 有限证明](SplitColumn.lean)和[分列与有理数复核](split_column.py)。

- [满额块前的截断与列数](满额块前的截断与列数.md)证明潜在的斜边计数反例中，第一个预算超过 $t$ 的块必须是非满额块，并限制所有非满额块的个数。宽度 5 时至多 41 个，其中发生截断的至多 6 个。附 [Lean 计数证明](FirstFull.lean)和[分列检查](first_full.py)。

- [共同方向与逆序删列](共同方向与逆序删列.md)对任意 $m$ 证明分簇模型中一类可绕满全圈的点集满足 $|P|\le 1+\sum_{j<l}\binom mj\le2^m$。只要求式 (7) 中各簇的指定侧含有某个共同方向。附 [Lean 删列证明](CommonSide.lean)和[逐次删除复核](common_side.py)。

- [七层缺口与相邻损失](七层缺口与相邻损失.md)证明两个高损失区间之间至少空一层，由此处理 $M-t=7$，得到分簇模型内 $m\le14$ 的精确界。附 [Lean 数值证明](SevenLayers.lean)、[逐层复核](seven_layers.py)和 [16,384 点坐标](arcs16384.csv)。

- [末尾四层与六层缺口](末尾四层与六层缺口.md)将 $M-t=6$ 归结到至多四层补量，得到分簇模型中 $m\le13$ 的精确界。附 [Lean 补量证明](ShortLoss.lean)、[边界证明](SixLayers.lean)、[逐层复核](six_layers.py)和 [8,192 点整数坐标](arcs8192.csv)。

- [五层缺口与首标前的选择](五层缺口与首标前的选择.md)通过缩短最长选择的末块和重选首标前的集合，处理任意宽度下的 $M-t=5$。结合宽度 4 的结果，得到该模型中 $m\le12$ 的精确上界。附 [Lean 数值证明](FiveLayers.lean)、[参数复核](five_layers.py) 和 [4,096 点坐标](arcs4096.csv)。

- [加长后的区间与块长差额](加长后的区间与块长差额.md)证明了任意宽度的半圆估计。向指定侧接长多计 1 时，若所有块长至多为 $c$，则从 $B_t(r)$ 至少能减去 $\min(t,r-c)$。当 $r\le2c+1$ 时可对所有宽度同时取等。附 [Lean 数值证明](StrongArcs.lean)和[投影复算](strong_arcs.py)。

- [圆弧上的六次分割](圆弧上的六次分割.md)通过六次分割证明了分簇模型中的宽度 4 斜边估计，秩上限任意。由此无凸十三边形时至多有 2,048 点，且可取等。附 [Lean 数值证明](FourArcs.lean)与[无界整数检查程序](arc_four.py)。

- [中间坐标与分界费用](中间坐标与分界费用.md)把三坐标循环阈值的整盒上界降到 $O(h^3/\log h)$。要求长边色介于两条短边色之间，在这个抽象模型中 $h=2$ 时最大边长恰为 4。附 [Lean 证明](MiddleRect.lean)、[64 点排序](middle4.txt)和[复核程序](middle_rect.py)。

- [循环阈值的立方界](循环阈值的立方界.md)证明，在分数沿本坐标不减、各维共用点序的模型中，全盒同时落入阈值范围的最大边长为 $\Theta_d(h^d)$。三维给出各组阈值的无解点数，四维说明最优共用阈值仍可能留下随机期望的常数比例。附 [Lean 证明](ThresholdCube.lean)和[检查程序](threshold_cube.py)。

- [删去一块后的双向选择](删去一块后的双向选择.md)给出避免三点及更长有向环的统一选择规则。在间隔足够的块组都有带辅助点的长杯时，固定 $d\ge4$ 的误差可降为 $O_d(m^{d-1-1/4})$。还给出步距任意大的平面例子，说明只凭禁形不能直接得到所需的传递。附 [Lean 证明](OrderedChoice.lean)、[整数坐标](ordered_choice.csv)及[复算程序](ordered_choice.py)。

- [相邻两行的分界传递](相邻两行的分界传递.md)给出一条局部传递律。在相邻行满足首尾比较时，只需每对邻行有各自的分界，就能保证第 $h$ 行的第 $h$ 项至少增加 2 对某个 $h$ 成立。附 [Lean 证明](AdjacentRows.lean)、[三组平面取等例子](adjacent_rows.csv)和[验算程序](adjacent_rows.py)。

- [少坐标限制与循环分界](少坐标限制与循环分界.md)证明，每个条件至多检查 $r$ 个坐标、保留格子中没有逐项向上相隔至少 $h$ 的点对时，至多保留 $L^d-L^{d-r}(L-h)^r$ 格。三组稳定循环分界的局部上界为 $Lh(2L-h)$。附 [Lean 计数证明](Cylinders.lean)、[分界与取等证明](StableScores.lean)和[复算程序](cylinders.py)。

- [分段配对与逐项下降](分段配对与逐项下降.md)证明，各参数的允许区间依次分离、每条参数线连续时，能给每个起点指派不同的缺格或不同的长杯终点，而且终点参数的每一项与起点相等或小 1。附 [Lean 核验](Stages.lean)、[复算程序](staged_paths.py)及所有坐标必须同时改变的七点例子。

- [限定首尾的固定链](限定首尾的固定链.md)证明，取逐项顺序下的任一序凸参数集，在对应固定链的并集里，若不同的缺格数比参数数目少，就能找到首尾都在指定范围内的长链。附 [Lean 证明](BoundaryPaths.lean)、[复算程序](boundary_paths.py)和一个同时说明两处限制的七点平面例子。

- [任意层数的交错缺格](任意层数的交错缺格.md)证明，在一组交错区域中找不到指定长度的换色链时，可以给每个区域的参数各分配一个不同的区内缺格。多次压缩的分配也互不重复。附[单步定理的 Lean 证明](Interlace.lean)和[复算程序](interlace.py)。

- [换色层与区间配对](换色层与区间配对.md)证明，在无四点帽、无 $(m+1)$ 点杯及凸 $(m+1)$ 边形的三角格标号中，除至多一个层号 $r$ 外，每层都能分到不同的缺格 $(i,j)$，满足 $i\le r\le j$。附 [Lean 证明](IntervalHoles.lean)、[复算程序](interval_holes.py)和说明固定链配对为何失败的 [11 点例子](interval11.csv)。

- [两侧满秩与四层缺口](两侧满秩与四层缺口.md)证明，在分簇转向和簇内点数条件下，方向不限，若 $m\le10$ 且无凸 $(m+2)$ 边形，至多有 $2^m$ 点，且可取等。附 [Lean 数值证明](TwoSides.lean)、[复算程序](two_sides.py)及无凸十二边形的 [1,024 点坐标](sides1024.csv)。

- [重复标记与三层斜边](重复标记与三层斜边.md)证明，在分簇转向和簇内点数条件下，方向不限，无凸十边形时至多有 256 点，且可取等。若每簇正链至多含三点，同一方法对所有 $m$ 给出 $2^m$ 上界。另证半圆内任意宽度的斜边计数。附 [Lean 证明](Bands.lean)、[复算程序](bands.py)和 [256 点坐标](bands256.csv)。

- [对侧秩与斜边计数](对侧秩与斜边计数.md)证明，满足逐层转向条件、无凸 $(M+2)$ 边形，且不能在指定边两侧各取 $t$ 个后来点组成两个凸 $(t+2)$ 边形时，最多有 $1+tM-\binom t2$ 个点。带权版本允许每簇有三种长度。另把分簇模型的全部二项式上界归约为一个沿斜边的计数问题。附 [Lean 证明](Pressure.lean)、[复算程序](pressure.py)及 [16 点](pressure16.csv)、[32 点](pressure32.csv)实例。
- [临界高次项与平方误差](临界高次项与平方误差.md)将下文的 $3k>m$ 扩大到 $3k\ge m$，并给出免去状态枚举的新证明。在分簇模型中，方向不受限时，无凸八边形的点集至多有 64 点，且可取等。附 [Lean 数值证明](Critical.lean)、[复算程序](critical.py)和[64 点坐标](critical64.csv)。
- [任意方向的高次项](任意方向的高次项.md)证明，在分簇模型中，对 $3k>m$ 的每个 $k$，相应容量之和至多为 $\binom{m+1}{2k}$，不限制方向。取等例中有正贡献的方向仍可围住指定点。附 [Lean 数值证明](HighTerms.lean)、[Python 递推](high_terms.py)、[独立 C++ 复核](high_terms.cpp)和 [64 点实例](high64.csv)。
- [任意方向的块长差额](任意方向的块长差额.md)用离散凹性给出不限制方向的三角数差额。二项式上界只需要检查部分块的方向。每个 $r\ge3$ 都有指定点严格在内部、总数为 $2^r-r$ 的取等例。附 [Lean 证明](CircleCap.lean)、[复算程序](circle_cap.py)和[58 点实例](circle58.csv)。
- [块长上限与二项式差额](块长上限与二项式差额.md)在半圆模型中加入任意块长上限，按每个偶数大小分别计数。第一项用递增、递减子序列构成的三角形证明，其余项由缩短块长的递推得到。附 [Lean 计数证明](CappedBlocks.lean)、[复算程序](capped_blocks.py)和[49 点取等例](capped49.csv)。
- [首块两侧多一层](首块两侧多一层.md)证明，在分簇模型中，若第一块两侧的最大可选长度之和至多为 $m+1$，则无凸 $(m+2)$ 边形时至多有 $2^m$ 个点。文中还给出半圆内没有单块达到总长度时的精确差额，以及一个五块取等族。附 [Lean 数值证明](OneOverlap.lean)、[复算程序](one_overlap.py)和[64 点实例](overlap64.csv)。
- [嵌套分割与偶子集](嵌套分割与偶子集.md)证明，若能给前段各块选一侧，使该侧的后来块都被每次更早的分割与当前块分开，且尾段方向在开半圆内，则分簇点集满足猜想上界。选侧可以独立于实际接长方向。特别地，删去最早两个方向后其余方向在开半圆内就够了。对每个 $m\ge4$ 都有两族指定点在内部的 $2^m$ 点取等例。附 [Lean 求和证明](NestedCuts.lean)、[原条件复算](nested_cuts.py)、[放宽条件复算](free_cuts.py)和[64 点实例](nested64.csv)。
- [两列与公共尾段](两列与公共尾段.md)允许指定点在凸包内部。对两列任意交错、尾段共用的簇，带权三角形计数给出猜想上界。每个 $m\ge2$ 都有 $2^m$ 点取等例子。文中还给出任意方向、指定全部块参数时的精确容量和整数实现。附 [Lean 计数证明](TurnStrips.lean)、[两列核验](turn_strips.py)、[整数构造与反例检查](circle_blocks.py)和[32 点实例](circle32.csv)。
- [区间秩与外代数](区间秩与外代数.md)证明，方向在同一开半圆、各簇按文中转向条件与链长条件放置时，猜想的上界成立。簇数不限，角度顺序可任意排列，每簇可以单独选择接长的一侧。证明把点数拆成对每个偶数大小子集的维数不等式。指定全部块参数后也给出精确最大值。附[区间秩与外积计算](interval_wedge.py)、[整数坐标构造](wedge_points.py)和[混合方向例子](wedge_mixed.csv)。
- [指定点与两侧的分解](指定点与两侧的分解.md)证明，若能保留同一个点按文中条件递归分组，无凸 $(m+2)$ 边形，经过指定点的最大凸子集有 $l+1$ 点，则总数至多为 $1+\sum_{j<l}\binom mj$。每个 $0\le l\le m$ 都能取等。除根结点的一个例外，第一侧非空就至少损失 $m-2$ 点。附 [Lean 证明](ClusterRoot.lean)及[分组与六点障碍的复算](cluster_root.py)。
- [点簇与半圈计数](点簇与半圈计数.md)把半圈上界推广到有序点簇，用每簇的三条链长计算权重。在 $2^m$ 点的分层构造上，总权重恰好达到 $\binom{m+1}{2}$。附[整数点检验](cluster_half.py)。
- [半圈中的递增子序列](半圈中的递增子序列.md)证明，若点能编号，使过任意 $P_j,P_k$（$j<k$）的直线把编号小于 $j$ 的点全部留在同侧，则保证凸 $n$ 边形恰需 $\binom{n-1}{2}+2$ 点。核心是对满足 $w_{t+N}=-w_t$ 的序列证明精确的半圈上界。附 [Lean 证明](Semicircle.lean)、[整数构造](semicircle.py)、[11 点示例](radial11.csv)和[小规模枚举](radial_enum.cpp)。
- [前段只缺一点](前段只缺一点.md)证明，令 $h+d=n$，在无 $(h+2)$ 点杯、$(d+2)$ 点帽和凸 $n$ 边形的条件下，若前 $\binom{n-1}d-1$ 点中无 $(h+1)$ 点杯，则后段至多有 $\binom{n-2}{d-2}+1$ 点。该界可以取等。证明实际只需检查线性多个标号。附 [Lean 证明](OneVacancy.lean)和[整数构造](prefix_check.py)。
- [删点后的候选集](删点后的候选集.md)证明，预先列出合格子集、保证任意删点后总有一组保留一半，在两族例子上需要的组数都随最大凸多边形的顶点数 $k$ 线性增长。若还要求每点至少入选半数次，奇数族恰需 $k-3$ 组，变体恰需 $k-5$ 组。另给出 32 点例子上最少的四组。附 [Lean 证明](Candidates.lean)、[32 点核验](candidates32.py)、[周期标号](cyclic_choices.py)、[八簇构造](candidate_clusters.py)和 [171 点示例](adjusted9.csv)。
- [共同步与整数覆盖](共同步与整数覆盖.md)给出任意有序三元组着色上的一套二进制标号。固定 $i$ 个 1 和 $j$ 个 0，杯、帽长度上限分别下降 $i,j$。同时求出指定 $u$ 次避开最长杯、$v$ 次避开最长帽时每点入选次数的精确保证。附 [Lean 证明](CommonSteps.lean)和[复算程序](common_steps.py)。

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
- [42 点的必要条件](四十二点的必要条件.md)保留由 60 降到 59 的早期设想。后续已有[上界 56 的外部预印本](https://hexagonmath.org/pdf/2612.09518v2)，依赖尚待独立复核的计算。

## 主要证明与核验范围

| 问题 | 论证 | Lean 4 文件 |
|---|---|---|
| 任意方向的高次项与数值估计 | [任意方向的高次项](任意方向的高次项.md)第 5 节 | [HighTerms.lean](HighTerms.lean)，依赖 [NestedCuts.lean](NestedCuts.lean) |
| 指定点的递推及稳定性 | [指定点与两侧的分解](指定点与两侧的分解.md) | [ClusterRoot.lean](ClusterRoot.lean) |
| 半圈中的递增子序列 | [逐层放大的点集](半圈中的递增子序列.md) | [Semicircle.lean](Semicircle.lean) |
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
| 三层问题，前段少一点 | [前段只缺一点](前段只缺一点.md) | [OneVacancy.lean](OneVacancy.lean)，依赖 [PrefixETV.lean](PrefixETV.lean) |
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
python -B semicircle.py --test
python -B cluster_half.py
python -B cluster_root.py
python -B interval_wedge.py --test
python -B wedge_points.py --test
python -B adjacent_gaps.py points32.csv --origin 1
python -B chord_cover.py --test
python -B chord_cover.py --points chord8.csv
python -B fixed_cap.py --test
python -B offset_path.py --rounds 2500
~~~

使用 Lean 4.24.0 和自带的 Std。`ChordCover.lean` 使用同目录的 `LinearBound.lean`，检查步骤见[截集定理第 5 节](最长杯的空弦与截集.md)。`MultiShift.lean` 的依赖顺序见[多次压缩第 9 节](多次压缩与固定帽长.md)。`DoubleSlice.lean` 的依赖顺序见[相邻切片第 7 节](五点帽与相邻切片.md)。`FixedCap.lean` 的完整编译顺序见[固定帽长第 10 节](固定帽长的前两项.md)。以下是独立检查的例子。

~~~sh
lean -DwarningAsError=true Semicircle.lean
LEAN_PATH=. lean -DwarningAsError=true -o RotationBalls.olean RotationBalls.lean
LEAN_PATH=. lean -DwarningAsError=true ClusterRoot.lean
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

