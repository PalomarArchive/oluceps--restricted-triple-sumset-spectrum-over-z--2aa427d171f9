# The restricted triple sumset spectrum

Secia Y. Ng

For a finite set of integers $A$, write $S_j(A)=\{\sum_{a\in B}a\mid B\subseteq A,\ |B|=j\}$ for the set of sums of $j$ distinct elements of $A$. For every $k\ge 3$,

$$
\{\,|S_3(A)|\mid A\subseteq\mathbb Z,\ |A|=k\,\}
=\{\,m\in\mathbb Z\mid 3k-8\le m\le\tbinom{k}{3}\,\}.
$$

The triple theorem and its extension to other groups answer the existence part of Nathanson’s Problem 5 for $h=3$. The problem asks whether, in an ordered abelian group or a group of unbounded exponent, each integer $t$ with $h(k-h)+1\le t\le\binom{k}{h}$ occurs as $|S_h(A)|$ for a $k$-element set when $3\le h\le k$. It also asks whether the general decision problem is NP-complete. [Other groups](#other-groups) · [Nathanson, Problem 5, arXiv v5](https://arxiv.org/html/2411.02365v5#Thmproblem5) · [Published paper, author’s PDF](https://theoryofnumbers.com/melnathanson/pdfs/nath2025-220.pdf)

The Lean statement is `MathFruit.RestrictedSums.spectrum_three` in [Challenge.lean](Challenge.lean), the file to audit. It defines `sums j A` with `Finset.powersetCard`, which enumerates the subsets of size $j$, and takes their image under summation, so each distinct sum is counted once. [Solution.lean](Solution.lean) proves the same statement from the library theorem `exists_card_sums_three_eq_iff` in [Spectrum.lean](MathFruit/RestrictedSums/Spectrum.lean).

## Proof

A $k$-element set has only $\binom{k}{3}$ three-element subsets, which gives the upper bound. For the lower bound, start with the three smallest elements of $A$ and insert the remaining elements in increasing order. Each time a new maximum $t$ is inserted, choose a triple with the largest old sum. Replacing each of its three elements in turn by $t$ gives three distinct sums strictly larger than the old maximum. This gives at least $1+3(k-3)=3k-8$ sums.

To realize every value in the interval, track the pair $P(A)=(|S_2(A)|,|S_3(A)|)$. For every $k\ge5$, we construct a path of realizable pairs from $(2k-3,3k-8)$ to $(\binom{k}{2},\binom{k}{3})$ in which each coordinate increases by zero or one at each step. For $k=5$, the sets $\{0,1,2,3,u\}$ for $u=4,5,6$, followed by $\{0,1,2,4,8\}$, give $(7,7),(8,8),(9,9),(10,10)$. For $k=3,4$, the triple-sum bounds coincide and a consecutive interval realizes the single value.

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

## Scope and limitations

**Complementary sums.** For a $k$-element set $A$, replacing a subset by its complement gives $S_{k-h}(A)=\sum_{a\in A}a-S_h(A)$. Thus the triple theorem also gives the spectrum for $h=k-3$, including the empty sum when $k=3$. Whether $[h(k-h)+1,\binom{k}{h}]$ is always the full integer spectrum remains open in general. [Nathanson, Problem 5](https://arxiv.org/html/2411.02365v5#Thmproblem5)

**Finite higher-fold cases.** A randomized search supplied one witness for each target cardinality in the following four intervals. The checker independently recomputes the sums for all 573 witnesses by dynamic programming. Together with the standard bounds $h(k-h)+1\le |S_h(A)|\le\binom{k}{h}$, these certificates determine the four finite spectra. [Witness table](scripts/small_restricted_sumset_witnesses.txt) · [Python checker](scripts/check_spectrum.py) · [Standard bounds](https://doi.org/10.1007/s10474-025-01559-7)

| $(h,k)$ | Full interval |
| --- | --- |
| $(4,8)$ | $[17,70]$ |
| $(4,9)$ | $[21,126]$ |
| $(4,10)$ | $[25,210]$ |
| $(5,10)$ | $[26,252]$ |

<a name="other-groups"></a>

**Other groups.** The same triple spectrum holds in every nontrivial torsion-free abelian group. Every finite subset generates a free abelian subgroup of finite rank. A homomorphism from this subgroup to $\mathbb Z$ can be chosen injective on the subset and its triple sumset by avoiding finitely many linear equalities. In the other direction, the group contains an isomorphic copy of $\mathbb Z$, so every integer witness transfers. [Rajagopal, §5.4](https://arxiv.org/html/2510.23022v3#S5.SS4)

In a group of unbounded exponent, translate an integer witness into $[0,N]$ and choose an element $g$ of order greater than $3N$. The map $a\mapsto ag$ is injective on $[0,3N]$, so it preserves the set size and the number of restricted triple sums in the cyclic subgroup generated by $g$. Thus every value asked for in Problem 5 for $h=3$ is realized in every nontrivial ordered abelian group and every group of unbounded exponent. Complementing subsets also gives $h=k-3$ within the problem’s range, where $k\ge6$. Torsion can add values outside the integer interval. The five-element subgroup $A=(\mathbb Z/5\mathbb Z)\oplus\{0\}$ of $(\mathbb Z/5\mathbb Z)\oplus\mathbb Z$ has a triple sumset of size $5$, below the integer lower bound $7$. [Nathanson, Theorem 3](https://arxiv.org/html/2411.02365v5#Thmtheorem3)

**Limits of the induction.** The one-collision extension uses $n\ge5$. At $n=4$, the same choice of $t$ gives $t+a_0=\max S_2(A)$, so there is a pair-sum collision too. To imitate the proof for $h=4$, track the pair, triple, and four-fold cardinalities and adjoin $u=\max S_4(A)-\min S_3(A)$ or $u+1$. For $n\ge7$, the new pair and triple sums then avoid the old ones and the four-fold sums have at most one collision, so the counts change by $(x_2,x_3,x_4)\mapsto(x_2+n,\ x_2+x_3,\ x_3+x_4-\varepsilon)$ with $\varepsilon\in\{0,1\}$. Between consecutive lifted points the triple coordinate increases by $d_2+d_3$, which can be $2$. For triples, the same jump occurs in the last coordinate, and the one-collision lift $L$ fills it. Here $\varepsilon$ affects only the four-fold coordinate, so nothing fills the jump in the triple coordinate and the path invariant fails. The path also leaves open which pairs $(|S_2(A)|,|S_3(A)|)$ are jointly realizable, the restricted analogue of Rajagopal’s §5.5 question. [Rajagopal, §5.5](https://arxiv.org/html/2510.23022v3#S5.SS5)

**Witness diameter.** In the explicit path construction, the largest element across all $k$-element witnesses follows the Tribonacci recurrence. To see this, use coordinate bounds starting with $0,1,2,4,8$, then extend the sequence by summing the previous three terms. The interval witnesses satisfy these bounds, and every lift adds at most the sum of the previous three largest elements because $\min S_2(A)\ge1$. Repeated upper lifts of $\{0,1,2,4,8\}$ attain the bounds since the least pair sum stays $1$. The maximum is $3410$ at $k=15$ and grows on the order of $\rho^k$, where $\rho\approx1.8393$ is the real root of $x^3=x^2+x+1$. Nathanson’s Problem 3 asks for an integer $\widehat N(h,k)$ such that every attainable restricted $h$-fold sumset size of a $k$-element set occurs for some $A\subseteq[0,\widehat N(h,k)]$, and for the least such integer. The Knowledge Sense preprint claims a polynomial diameter bound above its threshold. Combining that bound with the finitely many smaller cases would give an all-$k$ bound with a very large constant. A direct polynomial construction with smaller constants across all $k$ would improve these witnesses. [Python checker](scripts/check_spectrum.py) · [Nathanson, Problem 3](https://arxiv.org/html/2411.02365v5#Thmproblem3) · [Preprint, Theorem 1.1](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)

## Prior work

- Nathanson posed the restricted sumset spectrum problem in Problem 1 and determined the full spectrum for restricted pairs in Theorem 6. Taking complements of subsets also gives the restricted triple spectrum for $k=5$. [Paper](https://doi.org/10.1007/s10474-025-01559-7) · [Author’s PDF](https://theoryofnumbers.com/melnathanson/pdfs/nath2025-220.pdf)
- Rajagopal used a path of pair and triple cardinalities and two one-element extensions for ordinary triple sumsets in §3, then asked about the restricted analogue in §5.3. This proof adapts that induction and uses the extrema of the restricted sums to produce exactly one collision. [§3](https://arxiv.org/html/2510.23022v3#S3) · [§5.3](https://arxiv.org/html/2510.23022v3#S5.SS3)
- Theorem 1.1 of Knowledge Sense’s October 2026 preprint claims the full restricted $h$-fold interval and a polynomial diameter bound for fixed $h$ when $k\ge(2h)^{80}$. For triples this threshold is $6^{80}$. The draft is AI-assisted and has not been peer reviewed. Its repository also contains a Lean development of this theorem, `SumsetRanges.restricted_range_eq`, which this project has not rebuilt. [Lean theorem](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/lean/SumsetRanges/RestrictedMain.lean#L42) [Preprint](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)
- Nathanson’s 2026 survey discusses the range and diameter questions. Problem 5 in that survey asks for the threshold in Rajagopal’s ordinary sumset theorem. Problems 1–2 of *A problem on sumset sizes of sets of lattice points* revisit witness diameter for ordinary and restricted sums. Its Problem 3 asks whether $N_n(h,k)\le N(h,k)^{1/n}$. Here $N(h,k)$ is the least $N$ such that $k$-element subsets of $[0,N]$ realize every ordinary $h$-fold sumset size, and $N_n(h,k)$ is the least $N$ that does the same for subsets of the box $[0,N]^n$ in $\mathbb Z^n$. [2026 survey, v4](https://arxiv.org/abs/2603.15556v4) · [Lattice-point problems, v1](https://arxiv.org/html/2607.20571v1)
- Gowers and Rajagopal describe AI-assisted polynomial diameter bounds for pair sums, including restricted pairs, and discuss a polynomial diameter construction for ordinary higher-fold sums. [Gowers–Rajagopal blog post](https://gowers.wordpress.com/2026/05/08/a-recent-experience-with-chatgpt-5-5-pro/)
- Wang studied lower bounds for restricted sumsets at fixed diameter. The construction attaining the bound also uses an integer interval with one extra point and overlaps with part of the connecting segment above for restricted triples. Manna, Mohan, and Pandey studied the structure of sets with near-minimal restricted sumsets. Schinina studied values in the ordinary sumset spectrum. [Wang](https://arxiv.org/abs/2610.25073) · [Manna–Mohan–Pandey](https://arxiv.org/abs/2505.07415) · [Schinina](https://arxiv.org/abs/2505.07679)

As of November 28, 2026, searches of journals, arXiv, and public GitHub repositories by title, problem number, interval endpoints, and variant terminology found no earlier proof covering all $k\ge 3$. This assessment is limited to the public sources reviewed.

## Reproduction

The repository follows the [Palomar](https://palomar-registry.org/) layout. [Challenge.lean](Challenge.lean) states the result with a deliberate `sorry`, [Solution.lean](Solution.lean) proves it, [comparator.json](comparator.json) names the compared theorem, and [formalization.yaml](formalization.yaml) records provenance.

The project pins Lean and Mathlib to `v4.36.0`. On NixOS, run `nix shell nixpkgs#elan` from the project root so Elan selects Lean and Lake from `lean-toolchain`. Building requires downloading the dependencies. Mathlib’s cache can shorten the build.

```bash
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Max Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sort Mathlib.Data.Int.Basic Mathlib.Data.Int.Interval Mathlib.Logic.Relation
lake build
scripts/verify-comparator.sh
(
  for module in Basic Bounds Interval Lift Spectrum; do
    lake env leanchecker "MathFruit.RestrictedSums.$module" || exit $?
  done
)
printf 'import Solution\n#print axioms MathFruit.RestrictedSums.spectrum_three\n' | lake env lean --stdin
python3 scripts/check_spectrum.py
```

Building `Challenge` reports its deliberate `sorry`. `scripts/verify-comparator.sh` runs `lake comparator` as Palomar does, replaying the proof through Lean’s kernel and the toolchain’s NanoDa and con-ron kernels. It checks that `Solution.lean` proves exactly the statement in `Challenge.lean` using only the permitted axioms. On NixOS the sandbox cannot run Elan’s wrapper scripts, so for a local check of this trusted code run `COMPARATOR_FLAGS="--inadvisably-no-sandbox --paranoid" scripts/verify-comparator.sh`, which also replays the proof through every other kernel bundled with Lean. The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The Python script checks every target triple-sum cardinality for $3\le k\le24$ and checks that the witnesses attain every value in the four finite intervals.

## AI assistance

AI tools assisted with finding the problem, developing the proof, formalizing it in Lean, checking the literature, and producing the verification materials and documentation: astra6.2 through the pi coding agent, and Claude Opus 5.5 through Claude Code.

## License

Copyright 2026 Secia Y. Ng. Released under the Apache License 2.0. See [LICENSE](LICENSE).
