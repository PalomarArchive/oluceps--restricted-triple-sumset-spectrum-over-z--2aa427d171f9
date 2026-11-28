# 受限三元和集的取值范围

[English](README.md)

对有限整数集 \(A\)，记 \(S_j(A)=\{\sum_{a\in B}a\mid B\subseteq A,\ |B|=j\}\)。对每个 \(k\ge 3\)，有

\[
\{\,|S_3(A)|\mid A\subseteq\mathbb Z,\ |A|=k\,\}
=\{3k-8,3k-7,\ldots,\tbinom{k}{3}\}.
\]

Lean 中的主定理是 `MathFruit.RestrictedSums.spectrum_three`，见 [Spectrum.lean](MathFruit/RestrictedSums/Spectrum.lean)。和集由 `Finset.powersetCard` 枚举子集，然后取求和函数的像，因此同一个和只计一次。

## 证明

任意 \(k\) 元集只有 \(\binom{k}{3}\) 个三元子集，给出上界。对下界，从任意三元集出发，按升序加入其余元素。每次加入新最大元 \(t\) 时，取旧集合中一个和最大的三元子集。用 \(t\) 分别替换其中三个元素，产生三个彼此不同、且严格大于旧最大和的值。故最少有 \(1+3(k-3)=3k-8\) 个和。

为证明区间中的每个值都可达到，跟踪计数对 \(P(A)=(|S_2(A)|,|S_3(A)|)\)。下面归纳构造一条可实现计数对的路径，从 \((2k-3,3k-8)\) 到 \((\binom{k}{2},\binom{k}{3})\)，每一步的两个坐标各增加零或一。对 \(k=5\)，集合 \(\{0,1,2,3,u\}\) 取 \(u=4,5,6\)，再取 \(\{0,1,2,4,8\}\)，依次给出 \((7,7),(8,8),(9,9),(10,10)\)。对 \(k=3,4\)，三元和集的上下界相等，整数区间即可达到。

设 \(A=\{a_0<\cdots<a_{n-1}\}\) 且 \(n\ge 5\)。令 \(t=\max S_3(A)-\min S_2(A)\)。由于

\[
t+a_0-\max S_2(A)=a_{n-3}-a_1>0,
\]

\(t\) 和 \(t+1\) 都大于 \(\max A\)，分别加入它们时，所有新二元和都严格大于旧二元和。加入 \(t\) 时，最小的新三元和等于最大的旧三元和，这就是两部分唯一的公共值。加入 \(t+1\) 时，最小的新三元和已经大于最大的旧三元和。于是 \((x,y)=P(A)\) 分别产生

\[
L(x,y)=(x+n,x+y-1),\qquad H(x,y)=(x+n,x+y).
\]

对于旧路径上一对相异的相邻计数 \(p,q\)，用两步 \(H(p)\to L(q)\to H(q)\) 替代旧步。若旧步的坐标增量是 \((d_x,d_y)\)，替代后的第一步增量是 \((d_x,d_x+d_y-1)\)，仍然每项为零或一。相同计数的旧步可以直接跳过。Pascal 恒等式保证扩张后达到新的上端点。

剩下的起始段用 \(B_u=\{0,\ldots,n-1\}\cup\{u\}\) 补上，其中 \(u=n,\ldots,3n-6\)。旧二元和、三元和分别填满整数区间 \([1,2n-3]\) 和 \([3,3n-6]\)。新二元和、三元和分别填满 \([u,u+n-1]\) 和 \([u+1,u+2n-3]\)。数这两对区间的并集得到

\[
P(B_u)=\bigl(\min(u+n-1,3n-3),\ u+2n-5\bigr).
\]

两个坐标各以零或一递增，端点分别是 \((2n-1,3n-5)\) 和 \(H(2n-3,3n-8)\)。接上扩张段后得到 \(n+1\) 元集的路径。它的第二坐标取遍所求区间。

## 文献核对

- Nathanson 的 Problem 1 提出受限和集的取值问题，Theorem 6 解决受限二元和集。取子集的补集也给出 \(k=5\) 的受限三元情形。[论文](https://doi.org/10.1007/s10474-025-01559-7) · [作者版 PDF](https://theoryofnumbers.com/melnathanson/pdfs/nath2025-220.pdf)
- Rajagopal 在 §3 对普通三元和集使用二元与三元计数路径以及两种单元素扩张，在 §5.3 提出受限版本。本证明沿用其归纳结构，并利用受限和集极值确定何时只发生一次碰撞。[§3](https://arxiv.org/html/2510.23022v3#S3) · [§5.3](https://arxiv.org/html/2510.23022v3#S5.SS3)
- Knowledge Sense 的 2026 年 10 月预印本 Theorem 1.1 给出 \(k\ge(2h)^{80}\) 时的受限 \(h\) 元和集完整区间，对 \(h=3\) 的门槛为 \(6^{80}\)。它还给出见证元素大小的多项式界。本文结论覆盖所有 \(k\ge 3\)。[预印本](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)
- Wang 研究固定直径下的受限和集下界，其取等构造也使用整数区间加一个点。对受限三元和集，构造与上面的起始段有重叠。[arXiv:2610.25073](https://arxiv.org/html/2610.25073)

截至 2026 年 11 月 28 日，通过题名、问题编号、区间端点和术语变体检索了期刊、arXiv 与公开 GitHub 资料，未找到覆盖全部 \(k\ge 3\) 的既有证明。这个结论限于查阅到的公开资料。

## 复现

项目固定在 Lean 和 Mathlib `v4.30.0`。构建需要下载依赖，Mathlib 的缓存可以缩短构建时间。

```bash
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sort Mathlib.Data.Int.Interval Mathlib.Logic.Relation
lake build
lake env leanchecker MathFruit.RestrictedSums
printf 'import MathFruit\n#print axioms MathFruit.RestrictedSums.spectrum_three\n' | lake env lean --stdin
python3 scripts/check_spectrum.py
```

`#print axioms` 的结果是 `propext`、`Classical.choice` 和 `Quot.sound`。Python 脚本直接枚举每个见证的二元与三元和，核对 \(3\le k\le24\) 的所有目标值。
