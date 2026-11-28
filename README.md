# The restricted triple sumset spectrum

[简体中文](README.zh.md)

For a finite set of integers $A$, write $S_j(A)=\{\sum_{a\in B}a\mid B\subseteq A,\ |B|=j\}$ for the set of sums of $j$ distinct elements of $A$. For every $k\ge 3$,

$$
\{\,|S_3(A)|\mid A\subseteq\mathbb Z,\ |A|=k\,\}
=\{3k-8,3k-7,\ldots,\tbinom{k}{3}\}.
$$

The main Lean theorem is `MathFruit.RestrictedSums.spectrum_three`. The formal definition uses `Finset.powersetCard` to enumerate the subsets of size $j$ and takes their image under summation, so each distinct sum is counted once. [Spectrum.lean](MathFruit/RestrictedSums/Spectrum.lean)

## Proof

A $k$-element set has only $\binom{k}{3}$ three-element subsets, which gives the upper bound. For the lower bound, start with the three smallest elements of $A$ and insert the remaining elements in increasing order. Each time a new maximum $t$ is inserted, choose a triple with the largest old sum. Replacing each of its three elements in turn by $t$ gives three distinct sums strictly larger than the old maximum. This gives at least $1+3(k-3)=3k-8$ sums.

To realize every value in the interval, track the pair $P(A)=(|S_2(A)|,|S_3(A)|)$. We construct a path of realizable pairs from $(2k-3,3k-8)$ to $(\binom{k}{2},\binom{k}{3})$ in which each coordinate increases by zero or one at each step. For $k=5$, the sets $\{0,1,2,3,u\}$ for $u=4,5,6$, followed by $\{0,1,2,4,8\}$, give $(7,7),(8,8),(9,9),(10,10)$. For $k=3,4$, the triple-sum bounds coincide and a consecutive interval realizes the single value.

Let $A=\{a_0<\cdots<a_{n-1}\}$ with $n\ge 5$, and set $t=\max S_3(A)-\min S_2(A)$. Then

$$
t+a_0-\max S_2(A)=a_{n-3}-a_1>0.
$$

Both $t$ and $t+1$ exceed $\max A$, and adjoining either one makes every new pair sum larger than every old pair sum. When adjoining $t$, the smallest new triple sum equals the largest old triple sum, which is the only value the two parts share. When adjoining $t+1$, the smallest new triple sum exceeds the largest old triple sum. The two choices therefore take $(x,y)=P(A)$ to

$$
L(x,y)=(x+n,x+y-1),\qquad H(x,y)=(x+n,x+y),
$$

respectively. For two distinct consecutive pairs $p,q$ on the old path, replace the old step by $H(p)\to L(q)\to H(q)$. If the old coordinate increments were $(d_x,d_y)$, the first replacement step has increments $(d_x,d_x+d_y-1)$, each still zero or one. Skip steps between equal pairs. Pascal’s identity gives the new upper endpoint.

To connect the new lower endpoint to the lifted path, take $B_u=\{0,\ldots,n-1\}\cup\{u\}$ for $u=n,\ldots,3n-6$. The old pair and triple sums fill the integer intervals $[1,2n-3]$ and $[3,3n-6]$. The new sums fill $[u,u+n-1]$ and $[u+1,u+2n-3]$, respectively. Counting the two unions gives

$$
P(B_u)=\bigl(\min(u+n-1,3n-3),\ u+2n-5\bigr).
$$

Each coordinate again increases by zero or one. The endpoints are $(2n-1,3n-5)$ and $H(2n-3,3n-8)$. Joining this segment to the lifted path completes the induction for $(n+1)$-element sets. The second coordinate visits every integer between the required bounds.

## Prior work

- Nathanson posed the restricted sumset spectrum problem in Problem 1 and determined the full spectrum for restricted pairs in Theorem 6. Taking complements of subsets also gives the restricted triple spectrum for $k=5$. [Paper](https://doi.org/10.1007/s10474-025-01559-7) · [Author’s PDF](https://theoryofnumbers.com/melnathanson/pdfs/nath2025-220.pdf)
- Rajagopal used a path of pair and triple cardinalities and two one-element extensions for ordinary triple sumsets in §3, then asked about the restricted analogue in §5.3. This proof adapts that induction and uses the extrema of the restricted sums to produce exactly one collision. [§3](https://arxiv.org/html/2510.23022v3#S3) · [§5.3](https://arxiv.org/html/2510.23022v3#S5.SS3)
- Theorem 1.1 of Knowledge Sense’s October 2026 preprint gives the full restricted $h$-fold interval for $k\ge(2h)^{80}$, which is $k\ge6^{80}$ for triples. It also gives a polynomial bound on the size of the elements in the witnessing sets. The result here covers all $k\ge 3$ for triples. [Preprint](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)
- Wang studied lower bounds for restricted sumsets at fixed diameter. The construction attaining the bound also uses an integer interval with one extra point and overlaps with part of the connecting segment above for restricted triples. [arXiv:2610.25073](https://arxiv.org/html/2610.25073)

As of November 28, 2026, searches of journals, arXiv, and public GitHub repositories by title, problem number, interval endpoints, and variant terminology found no earlier proof covering all $k\ge 3$. This assessment is limited to the public sources reviewed.

## Reproduction

The project pins Lean and Mathlib to `v4.30.0`. Building requires downloading the dependencies. Mathlib’s cache can shorten the build.

```bash
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sort Mathlib.Data.Int.Interval Mathlib.Logic.Relation
lake build
lake env leanchecker MathFruit.RestrictedSums
printf 'import MathFruit\n#print axioms MathFruit.RestrictedSums.spectrum_three\n' | lake env lean --stdin
python3 scripts/check_spectrum.py
```

The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The Python script directly enumerates the pair and triple sums of the constructed witnesses and checks every target triple-sum cardinality for $3\le k\le24$.
