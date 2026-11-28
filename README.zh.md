# 受限三元和集的取值范围

[English](README.md)

对有限整数集 $A$，记 $S_j(A)=\{\sum_{a\in B}a\mid B\subseteq A,\ |B|=j\}$。对每个 $k\ge 3$，有

$$
\{\,|S_3(A)|\mid A\subseteq\mathbb Z,\ |A|=k\,\}
=\{3k-8,3k-7,\ldots,\tbinom{k}{3}\}.
$$

三元定理及其在其他群上的推广回答了 Nathanson 的 Problem 5 在 $h=3$ 时的存在性问题。原问题问，在有序阿贝尔群或无界指数群中，若 $3\le h\le k$，则区间 $[h(k-h)+1,\binom{k}{h}]$ 内的每个整数 $t$ 是否都能由某个 $k$ 元集合 $A$ 实现为 $|S_h(A)|$。它还问一般判定问题是否为 NP 完全。[其他群](#other-groups) · [Nathanson，Problem 5，arXiv v5](https://arxiv.org/html/2411.02365v5#Thmproblem5) · [正式发表版，作者提供的 PDF](https://theoryofnumbers.com/melnathanson/pdfs/nath2025-220.pdf)

Lean 中的主定理是 `MathFruit.RestrictedSums.spectrum_three`，见 [Spectrum.lean](MathFruit/RestrictedSums/Spectrum.lean)。和集由 `Finset.powersetCard` 枚举子集，然后取求和函数的像，因此同一个和只计一次。

## 证明

任意 $k$ 元集只有 $\binom{k}{3}$ 个三元子集，给出上界。对下界，从任意三元集出发，按升序加入其余元素。每次加入新最大元 $t$ 时，取旧集合中一个和最大的三元子集。用 $t$ 分别替换其中三个元素，产生三个彼此不同、且严格大于旧最大和的值。故最少有 $1+3(k-3)=3k-8$ 个和。

为证明区间中的每个值都可达到，跟踪计数对 $P(A)=(|S_2(A)|,|S_3(A)|)$。下面归纳构造一条可实现计数对的路径，从 $(2k-3,3k-8)$ 到 $(\binom{k}{2},\binom{k}{3})$，每一步的两个坐标各增加零或一。对 $k=5$，集合 $\{0,1,2,3,u\}$ 取 $u=4,5,6$，再取 $\{0,1,2,4,8\}$，依次给出 $(7,7),(8,8),(9,9),(10,10)$。对 $k=3,4$，三元和集的上下界相等，整数区间即可达到。

设 $A=\{a_0<\cdots<a_{n-1}\}$ 且 $n\ge 5$。令 $t=\max S_3(A)-\min S_2(A)$。由于

$$
t+a_0-\max S_2(A)=a_{n-3}-a_1>0,
$$

$t$ 和 $t+1$ 都大于 $\max A$，分别加入它们时，所有新二元和都严格大于旧二元和。加入 $t$ 时，最小的新三元和等于最大的旧三元和，这就是两部分唯一的公共值。加入 $t+1$ 时，最小的新三元和已经大于最大的旧三元和。于是 $(x,y)=P(A)$ 分别产生

$$
L(x,y)=(x+n,x+y-1),\qquad H(x,y)=(x+n,x+y).
$$

对于旧路径上一对相异的相邻计数 $p,q$，用两步 $H(p)\to L(q)\to H(q)$ 替代旧步。若旧步的坐标增量是 $(d_x,d_y)$，替代后的第一步增量是 $(d_x,d_x+d_y-1)$，仍然每项为零或一。相同计数的旧步可以直接跳过。Pascal 恒等式保证扩张后达到新的上端点。

剩下的起始段用 $B_u=\{0,\ldots,n-1\}\cup\{u\}$ 补上，其中 $u=n,\ldots,3n-6$。旧二元和、三元和分别填满整数区间 $[1,2n-3]$ 和 $[3,3n-6]$。新二元和、三元和分别填满 $[u,u+n-1]$ 和 $[u+1,u+2n-3]$。数这两对区间的并集得到

$$
P(B_u)=\bigl(\min(u+n-1,3n-3),\ u+2n-5\bigr).
$$

两个坐标各以零或一递增，端点分别是 $(2n-1,3n-5)$ 和 $H(2n-3,3n-8)$。接上扩张段后得到 $n+1$ 元集的路径。它的第二坐标取遍所求区间。

## 适用范围和局限

**互补的受限和集。** 对任意 $k$ 元集合 $A$，取子集的补集得到 $S_{k-h}(A)=\sum_{a\in A}a-S_h(A)$，所以三元定理也给出 $h=k-3$ 时的谱，包括 $k=3$ 时的空和。$[h(k-h)+1,\binom{k}{h}]$ 是否总是完整的整数谱，在一般情形下仍是开放问题。[Nathanson，Problem 5](https://arxiv.org/html/2411.02365v5#Thmproblem5)

**有限的高阶情形。** 使用随机种子 `7` 的搜索为下表中的每个目标值生成了一个见证。检查器用动态规划独立重算全部 573 个见证的和集。结合通用界 $h(k-h)+1\le |S_h(A)|\le\binom{k}{h}$，这些见证确定了四组参数的完整谱。[见证表](scripts/small_restricted_sumset_witnesses.txt) · [Python 检查器](scripts/check_spectrum.py) · [通用上下界](https://doi.org/10.1007/s10474-025-01559-7)

| $(h,k)$ | 完整区间 |
| --- | --- |
| $(4,8)$ | $[17,70]$ |
| $(4,9)$ | $[21,126]$ |
| $(4,10)$ | $[25,210]$ |
| $(5,10)$ | $[26,252]$ |

<a name="other-groups"></a>

**其他群。** 同样的三元谱适用于每个非平凡的无挠阿贝尔群。有限子集生成有限秩的自由阿贝尔子群。避开有限多个线性等式后，可以选一个到 $\mathbb Z$ 的同态，使它在该子集及其三元和集上都单射。反过来，原群包含 $\mathbb Z$ 的同构副本，每个整数见证都可以转移过去。[Rajagopal，§5.4](https://arxiv.org/html/2510.23022v3#S5.SS4)

对无界指数群，先把整数见证平移到 $[0,N]$，再取阶大于 $3N$ 的元素 $g$。映射 $a\mapsto ag$ 在 $[0,3N]$ 上单射，所以它在 $g$ 生成的循环子群中保留集合大小及受限三元和集大小。因此，每个非平凡有序阿贝尔群和每个无界指数群都可以实现 Problem 5 在 $h=3$ 时要求的每个值。取子集的补集还给出问题范围内的 $h=k-3$ 情形，此时 $k\ge6$。有挠元时，谱可能包含整数区间外的值。例如，$(\mathbb Z/5\mathbb Z)\oplus\mathbb Z$ 中的五元素子群 $A=(\mathbb Z/5\mathbb Z)\oplus\{0\}$ 的三元和集大小为 $5$，小于整数情形的下界 $7$。[Nathanson，Theorem 3](https://arxiv.org/html/2411.02365v5#Thmtheorem3)

**归纳的局限。** 恰有一次三元碰撞的扩张要求 $n\ge5$。当 $n=4$ 时，同样选取 $t$ 会使 $t+a_0=\max S_2(A)$，因而还会发生二元碰撞。仿照该证明处理 $h=4$ 时，需要跟踪二元、三元与四元和集的大小。若新旧三元和不相交，扩张后的三元坐标增量为 $d_2+d_3$，可能等于 $2$，因此归纳所用的路径不变量失效。这条路径也留下了二元和与三元和的联合取值问题，对应 Rajagopal §5.5 问题的受限版本。[Rajagopal，§5.5](https://arxiv.org/html/2510.23022v3#S5.SS5)

**见证集的直径。** 在上述显式路径中，所有 $k$ 元见证中的最大元素满足 Tribonacci 递推。按升序给各坐标设上界，前五项取 $0,1,2,4,8$，以后每项取前三项之和。整数区间给出的见证满足这些界，而每次扩张中 $\min S_2(A)\ge1$，所以加入的元素至多为旧集合中最大的三个元素之和。从 $\{0,1,2,4,8\}$ 反复取上方扩张可以达到这些界，因为最小的二元和始终为 $1$。当 $k=15$ 时，最大元素为 $3410$，其增长量级为 $\rho^k$，其中 $\rho\approx1.8393$ 是方程 $x^3=x^2+x+1$ 的实根。Nathanson 的 Problem 3 询问 $\widehat N(h,k)$，即在整数上实现每个可取的受限 $h$ 元和集大小所需的最小直径。Knowledge Sense 的预印本声称，达到其门槛后存在多项式直径界。将该界与门槛以下的有限情形合并，可得到适用于所有 $k$ 的界，但常数很大。对所有 $k$ 给出常数更小的直接多项式构造，可以改进这些见证。[Python 检查器](scripts/check_spectrum.py) · [Nathanson，Problem 3](https://arxiv.org/html/2411.02365v5#Thmproblem3) · [预印本，Theorem 1.1](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)

## 文献核对

- Nathanson 的 Problem 1 提出受限和集的取值问题，Theorem 6 解决受限二元和集。取子集的补集也给出 $k=5$ 的受限三元情形。[论文](https://doi.org/10.1007/s10474-025-01559-7) · [作者版 PDF](https://theoryofnumbers.com/melnathanson/pdfs/nath2025-220.pdf)
- Rajagopal 在 §3 对普通三元和集使用二元与三元计数路径以及两种单元素扩张，在 §5.3 提出受限版本。本证明沿用其归纳结构，并利用受限和集极值确定何时只发生一次碰撞。[§3](https://arxiv.org/html/2510.23022v3#S3) · [§5.3](https://arxiv.org/html/2510.23022v3#S5.SS3)
- Knowledge Sense 的 2026 年 10 月预印本在 Theorem 1.1 中声称，当 $k\ge(2h)^{80}$ 时，受限 $h$ 元和集的谱为完整区间，且对固定 $h$ 存在多项式直径界。三元情形的门槛为 $6^{80}$。该预印本使用了 AI 辅助，未经同行评审。[预印本](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)
- Nathanson 的 2026 年综述讨论和集谱及见证直径，综述中的 Problem 5 询问 Rajagopal 的普通和集定理所需的门槛。《A problem on sumset sizes of sets of lattice points》的 Problems 1–2 再次讨论普通和受限和集的见证直径，Problem 3 询问高维盒中的普通和集谱。[2026 年综述](https://arxiv.org/abs/2603.15556) · [格点问题](https://arxiv.org/html/2607.20571)
- Gowers 和 Rajagopal 介绍了用 AI 辅助得到的二元和集多项式直径界，涵盖受限二元和集，并讨论了普通高阶和集的多项式直径构造。[Gowers–Rajagopal 博文](https://gowers.wordpress.com/2026/05/08/a-recent-experience-with-chatgpt-5-5-pro/)
- Wang 研究固定直径下的受限和集下界，其取等构造也使用整数区间加一个点，与本文三元情形的部分起始段重叠。Manna、Mohan 和 Pandey 研究受限和集大小接近下界时的集合结构。Schinina 研究普通和集谱中的可取值。[Wang](https://arxiv.org/abs/2610.25073) · [Manna–Mohan–Pandey](https://arxiv.org/abs/2505.07415) · [Schinina](https://arxiv.org/abs/2505.07679)

截至 2026 年 11 月 28 日，通过题名、问题编号、区间端点和术语变体检索了期刊、arXiv 与公开 GitHub 资料，未找到覆盖全部 $k\ge 3$ 的既有证明。这个结论限于查阅到的公开资料。

## 复现

项目固定在 Lean 和 Mathlib `v4.30.0`。构建需要下载依赖，Mathlib 的缓存可以缩短构建时间。

```bash
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sort Mathlib.Data.Int.Interval Mathlib.Logic.Relation
lake build
lake env leanchecker MathFruit.RestrictedSums
printf 'import MathFruit\n#print axioms MathFruit.RestrictedSums.spectrum_three\n' | lake env lean --stdin
python3 scripts/check_spectrum.py
```

`#print axioms` 的结果是 `propext`、`Classical.choice` 和 `Quot.sound`。Python 脚本核对 $3\le k\le24$ 的每个三元和目标值，并根据见证重算四组有限参数的高阶谱。

## AI 辅助

选题、证明推导、Lean 形式化、文献核对、验证材料和文档编写使用了 AI 辅助。
