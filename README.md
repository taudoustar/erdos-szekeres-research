# Erdős–Szekeres 凸多边形问题

Research notes, partial results, Lean 4 proofs and computational certificates for the happy ending problem. **The general conjecture remains open in this collection.**

给定平面上任意一组无三点共线的点，至少需要多少个点，才能保证从中选出一个凸 $n$ 边形的全部顶点？所选多边形的内部允许有其他点。把这个最少点数记作 $ES(n)$，猜想为

$$
ES(n)=2^{n-2}+1\qquad(n\ge3).
$$

本仓库保存截至 2026 年 12 月 26 日的研究草稿、反例、程序及证明。**一般上界仍未证出。** 各篇保留推导时的假设与记号，有的以点数计链长，有的以边数计。涉及新结果的文字尚待独立复核。

## 从哪里读起

- [主文](凸多边形问题.md)给出一般下界的整数构造、等价表述和上界证明遇到的障碍。可用[32 个点的坐标](points32.csv)核对七边形情形。
- [有序符号](有序符号.md)说明如何把平面点集转化为有序三元组的转向，并区分平面可实现性与四点条件。
- [三层问题](边界缺格与线性余项.md)说明如何把两侧的缺格用于计数。[终点森林](终点森林.md)处理了内部标号填满的特殊情形。
- [任意三元着色](任意着色与强多边形.md)讨论没有几何相容条件的相关问题。其第 8 节区分了形式化的显式上界和仍为纸笔证明的加强版。
- [七边形计算笔记](七边形上界67.md)记录一条得到 67 的计算路线，文首列出了后续更强的外部预印本。仓库中的证书只针对相应笔记所列的子问题。

## 主要证明与核验范围

| 问题 | 论证 | Lean 4 文件 |
|---|---|---|
| 最长杯的交错 | [三角格上的整数环流](Baek猜想5.md) | [Weave.lean](Weave.lean) |
| 二维路径 | [相邻首尾](相邻首尾.md) | [Adjacent.lean](Adjacent.lean) |
| 三层切片 | [固定元素降维](固定元素降维.md) | [ThreeLayer.lean](ThreeLayer.lean) |
| 交换与计数 | [交换步与共端帽](交换步与共端帽.md) | [SweepBound.lean](SweepBound.lean) |
| 三层显式上界 | [边界缺格与线性余项](边界缺格与线性余项.md) | [LinearBound.lean](LinearBound.lean) |
| 长杯的首尾偏差 | [首尾总和的下降](首尾总和的下降.md) | [Drop.lean](Drop.lean) |
| 内部标号填满时的精确值 | [终点森林](终点森林.md) | [TerminalForest.lean](TerminalForest.lean) |
| 共终点链 | [前缀码与分层](共用终点的前缀码.md) | [Split.lean](Split.lean) |
| 局部凸子集 | [五点与八点](五点与八点.md) | [ChainFive.lean](ChainFive.lean) · [HalfPlan.lean](HalfPlan.lean) |
| 任意着色的强多边形 | [共端链](任意着色与强多边形.md) | [Strong.lean](Strong.lean) |

Lean 的检查对象是文件中的定理及其明确假设。以 `LinearBound.lean` 为例，`four_linear` 从四点条件、杯帽长度上限和禁共端条件出发。由实平面得到这些条件的几何论证写在笔记中。计算证书验证具体公式，几何归约及外部引理仍须单独核对。

## 复算

在仓库根目录运行以下命令。前两个例子只需要 Python 3 标准库，分别读入现成的点集和重新生成点集。完整枚举七元子集需要更长时间。

~~~sh
python -B convex_check.py --load points32.csv
python -B convex_check.py 7
python -B convex_check.py 7 --brute
~~~

使用 Lean 4.24.0 和自带的 Std。每个 Lean 文件都能独立检查。例如

~~~sh
lean -DwarningAsError=true LinearBound.lean
lean -DwarningAsError=true Strong.lean
~~~

八个 `*-proof.zip` 是独立计算证书包。请分别解压到不同目录，按对应笔记或包内说明运行。部分包需要编译 C++ 检查器。

## PDF 与排版源文件

- [交错长链（中文）](交错长链.pdf) · [TeX](paper-source/note.tex) · [插图和页眉脚本](paper-source/make_note.py)
- [Interweaved laced cups and integer circulations](interweaving.pdf) · [TeX](paper-source/interleaving.tex)
- [Local bounds for monotone paths in ordered triple colorings](local-bounds.pdf) · [TeX](paper-source/local-bounds.tex)

在 `paper-source` 中用 XeLaTeX 对各源文件编译两遍。中文稿还需运行 `python make_note.py`，依赖 `pypdf` 和 `reportlab`。字体配置见各文稿开头。

