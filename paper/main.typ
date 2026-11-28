#import "@preview/arkheion:0.1.3": arkheion

#show: arkheion.with(
  title: "The restricted triple sumset spectrum",
  custom-authors: pad(top: 0.6em, align(center)[*Secia Y. Ng*]),
  abstract: [
    For a finite set $A$ of integers, let $S_3 (A)$ be the set of sums of three distinct elements of $A$. We prove that for every $k >= 3$ the sizes $abs(S_3 (A))$ of $k$-element sets $A subset ZZ$ are exactly the integers from $3k - 8$ to $binom(k, 3)$. By complementation the same holds for sums of $k - 3$ distinct elements, and the integer witnesses transfer to every nontrivial torsion-free abelian group and to every abelian group of unbounded exponent. This answers the existence question in Nathanson's Problem 5 for $h = 3$ and gives the restricted analogue of Rajagopal's description of the sizes of ordinary triple sumsets. In contrast with the ordinary case, every integer between the two bounds occurs. The proof adapts Rajagopal's path argument. It follows the pair $(abs(S_2 (A)), abs(S_3 (A)))$ through two one-element extensions that create exactly one or no new coincidence among triple sums. The main theorem is formalized in Lean 4 with Mathlib.
  ],
  keywords: ("restricted sumset", "sumset sizes", "additive combinatorics", "Lean 4", "formal verification"),
  date: "29 November 2026",
)
#show link: underline
#set math.equation(numbering: none)
#set text(hyphenate: true)

// Theorem-like environments share one counter.
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.2em, below: 1.2em, breakable: true, {
  set align(left)
  set par(justify: true)
  strong[#it.supplement #it.counter.display(it.numbering)]
  if it.caption != none [ (#it.caption.body)]
  [. ]
  it.body
})
#let mkenv(supplement, italic: true) = (body, name: none) => figure(
  kind: "thm",
  supplement: supplement,
  numbering: "1",
  outlined: false,
  caption: name,
  if italic { emph(body) } else { body },
)
#let theorem = mkenv([Theorem])
#let lemma = mkenv([Lemma])
#let proposition = mkenv([Proposition])
#let corollary = mkenv([Corollary])
#let definition = mkenv([Definition], italic: false)
#let remark = mkenv([Remark], italic: false)
#let proof(body, of: none) = block(width: 100%, above: 0.9em, below: 1.2em)[
  #if of == none [_Proof._] else [_Proof of #ref(of)._] #body #h(1fr) #sym.square.stroked
]
#let Rh = $hat(cal(R))$

= Introduction <sec-intro>

For a finite subset $A$ of an abelian group and an integer $j >= 0$, let
$ S_j (A) = lr(\{ sum_(b in B) b mid(|) B subset.eq A, thick abs(B) = j \}) $
be the _restricted $j$-fold sumset_ of $A$, the set of sums of $j$ distinct elements of $A$. It is often written $j^and A$ or $hat(j A)$. Nathanson @nathanson2025problems introduced the sets of possible sizes
$ #Rh (h, k) = lr(\{ abs(S_h (A)) mid(|) A subset ZZ, thick abs(A) = k \}). $
For integers $a <= b$ we write $\[a, b\] = \{ m in ZZ : a <= m <= b \}$.

For $0 <= h <= k$, every $k$-element set $A subset ZZ$ satisfies
$ h(k - h) + 1 <= abs(S_h (A)) <= binom(k, h), $
and both bounds are attained @nathanson2025problems[Theorems 1 and 2]. So $#Rh (h, k)$ lies in the interval $\[h(k - h) + 1, binom(k, h)\]$, and the question is which values inside it occur. For sums of three distinct elements, all of them do.

#theorem(name: [Main theorem])[
  For every integer $k >= 3$,
  $ #Rh (3, k) = [3k - 8, binom(k, 3)]. $
] <thm-main>

== Background

Nathanson posed the problem of computing the sets $#Rh (h, k)$ @nathanson2025problems[Problem 1], together with a more precise existence question @nathanson2025problems[Problem 5]: if $G$ is an ordered abelian group or a group of unbounded exponent, $3 <= h <= k$ and $h(k - h) + 1 <= t <= binom(k, h)$, is there a set $A subset.eq G$ with $abs(A) = k$ and $abs(S_h (A)) = t$? He also asked whether this decision problem is NP-complete. His survey @nathanson2026dei places these questions among further problems on sumset sizes.

The cases $h <= 1$ are trivial. Nathanson proved $#Rh (2, k) = \[2k - 3, binom(k, 2)\]$ for every $k >= 2$ @nathanson2025problems[Theorem 6], and taking complements of subsets gives $#Rh (h, k) = #Rh (k - h, k)$ (@lem-complement). An AI-assisted preprint of Knowledge Sense claims $#Rh (h, k) = \[h(k - h) + 1, binom(k, h)\]$ for $k >= (2h)^80$, which for $h = 3$ means $k >= 6^80$. Its repository also contains a Lean development of that theorem @knowledgesense2026. Inverse theorems describing the sets with $abs(S_h (A))$ close to $h(k - h) + 1$ are due to Mohan and Pandey @mohanpandey2024 and to Manna, Mohan and Pandey @mannamohanpandey2025.

Ordinary sumsets behave differently. For the $h$-fold sumset $h A$, whose elements are sums of $h$ not necessarily distinct elements, the set of possible sizes has gaps once $h, k >= 3$ @nathanson2025problems[Theorem 7] @schinina2026. Rajagopal described this set for each fixed $h$ and all large $k$, and for triples he proved
$ \{ abs(3A) : A subset ZZ, thick abs(A) = k \} = \{3k - 2\} union [3k, binom(k + 2, 3)] quad (k >= 3) $
@rajagopal2026[Theorems 1.4 and 1.7]. Thus $3k - 1$ is never the size of an ordinary triple sumset. Rajagopal asked whether similar results hold for restricted sumsets @rajagopal2026[§5.3]. For triples, @thm-main shows that no value between the bounds is missing.

== Consequences

Complementation and a transfer argument, given in @sec-groups, extend @thm-main as follows.

#corollary(name: [complements])[
  For every integer $k >= 3$, $#Rh (k - 3, k) = \[3k - 8, binom(k, 3)\]$.
] <cor-complement>

#corollary(name: [other groups])[
  Let $G$ be an abelian group, let $k >= 3$, and let $h in \{3, k - 3\}$.
  + If $G$ is nontrivial and torsion-free, then $\{ abs(S_h (A)) : A subset.eq G, thick abs(A) = k \} = \[3k - 8, binom(k, 3)\]$.
  + If $G$ has unbounded exponent, then every $t in \[3k - 8, binom(k, 3)\]$ equals $abs(S_h (A))$ for some $A subset.eq G$ with $abs(A) = k$.
] <cor-groups>

Ordered abelian groups are torsion-free. Hence @cor-groups answers the existence question of Problem 5 affirmatively for $h = 3$ and every $k >= 3$, and for $h = k - 3$ and every $k >= 6$. Together with Nathanson's theorem for $h = 2$ and 573 explicit certificates, it also gives $#Rh (h, k) = \[h(k - h) + 1, binom(k, h)\]$ for all $0 <= h <= k <= 10$ (@cor-small).

== Method and formalization

The proof follows Rajagopal's argument for ordinary triple sumsets @rajagopal2026[§3]. We record the pair $P(A) = (abs(S_2 (A)), abs(S_3 (A)))$. For each $k >= 5$ we build a sequence of pairs realized by $k$-element sets, from $(2k - 3, 3k - 8)$ to $\(binom(k, 2), binom(k, 3)\)$, in which each coordinate increases by $0$ or $1$ at every step. The second coordinates of such a sequence run through every integer in $\[3k - 8, binom(k, 3)\]$. The sequence for $k + 1$ comes from the sequence for $k$ by adjoining one new largest element, either $t = max S_3 (A) - min S_2 (A)$ or $t + 1$. These two choices create exactly one and no new coincidence among triple sums, respectively (@lem-ext). @tab-six shows the resulting sequence for $k = 6$.

@thm-main is formalized in Lean 4 @demoura2021lean4 with Mathlib @mathlib2020. The development is available at @ng2026repo and is described in @sec-formal. The corollaries are proved on paper.

*Organization.* @sec-bounds proves the bounds, @sec-ext the two extensions, and @sec-intervals treats intervals with one extra point. @sec-proof proves @thm-main, and @sec-groups proves the corollaries. @sec-remarks collects remarks and open problems, and @sec-formal describes the formalization.

= Bounds <sec-bounds>

Throughout, a finite set $A subset ZZ$ with $n$ elements is written $A = \{a_0 < a_1 < dots.c < a_(n-1)\}$, and we put $P(A) = (abs(S_2 (A)), abs(S_3 (A))) in NN^2$ and $I_n = \{0, 1, dots, n - 1\}$. We regard pairs as elements of $ZZ^2$, so differences of pairs are taken coordinatewise. For a set $X$ of integers, $t + X = \{t + x : x in X\}$.

#lemma(name: [insertion])[
  Let $A$ be a finite set of integers, let $t in.not A$ and let $j >= 0$. Then
  $ S_(j+1) (A union \{t\}) = S_(j+1) (A) union (t + S_j (A)). $
] <lem-insert>

#proof[
  A $(j+1)$-element subset of $A union \{t\}$ is either contained in $A$ or of the form $\{t\} union U$ with $U subset.eq A$ and $abs(U) = j$. In the second case its sum is $t + sum_(u in U) u$.
]

#lemma(name: [extreme sums])[
  Let $A = \{a_0 < dots.c < a_(n-1)\}$ and $1 <= j <= n$. Then
  $ min S_j (A) = a_0 + dots.c + a_(j-1), quad max S_j (A) = a_(n-j) + dots.c + a_(n-1). $
] <lem-extreme>

#proof[
  Both sums lie in $S_j (A)$. Let $U = \{u_0 < dots.c < u_(j-1)\} subset.eq A$. The element $u_i$ has at least $i$ smaller and at least $j - 1 - i$ larger elements in $A$, so $a_i <= u_i <= a_(n-j+i)$ for each $i$. Summing over $i$ gives both claims.
]

#lemma(name: [bounds])[
  If $A subset ZZ$ and $abs(A) = k >= 3$, then $3k - 8 <= abs(S_3 (A)) <= binom(k, 3)$.
] <lem-bounds>

#proof[
  The set $S_3 (A)$ is the image of the $binom(k, 3)$ three-element subsets of $A$ under summation, which gives the upper bound. We prove the lower bound by induction on $k$. For $k = 3$ we have $abs(S_3 (A)) = 1 = 3k - 8$. Let $k >= 4$, let $t = max A$ and put $A' = A without \{t\}$. Choose a three-element set $\{u_1, u_2, u_3\} subset.eq A'$ whose sum is $s = max S_3 (A')$. Replacing $u_i$ by $t$ gives the sum $s + t - u_i in S_3 (A)$ for $i = 1, 2, 3$. These three sums are distinct, and each exceeds $s$ because $t > u_i$. Hence $S_3 (A)$ contains $S_3 (A')$ and three further elements, and $abs(S_3 (A)) >= 3(k - 1) - 8 + 3 = 3k - 8$.
]

The lower bound is attained by arithmetic progressions (@lem-interval) and the upper bound by sets whose three-element subsets have distinct sums.

= Two one-element extensions <sec-ext>

For $n >= 1$ define maps $L_n, H_n : ZZ^2 -> ZZ^2$ by
$ L_n (x, y) = (x + n, x + y - 1), quad H_n (x, y) = (x + n, x + y). $

#lemma(name: [two extensions])[
  Let $n >= 5$, let $A = \{a_0 < dots.c < a_(n-1)\} subset ZZ$, and put
  $ t = max S_3 (A) - min S_2 (A) = a_(n-3) + a_(n-2) + a_(n-1) - a_0 - a_1. $
  Then $t > a_(n-1)$, and the $(n+1)$-element sets $A union \{t\}$ and $A union \{t + 1\}$ satisfy
  $ P(A union \{t\}) = L_n (P(A)), quad P(A union \{t + 1\}) = H_n (P(A)). $
] <lem-ext>

#proof[
  The formula for $t$ follows from @lem-extreme. Write $(x, y) = P(A)$ and let $v in \{t, t + 1\}$. Since $a_(n-3) + a_(n-2) > a_0 + a_1$, we have $v >= t > a_(n-1)$, so $v in.not A$.

  _Pair sums._ By @lem-insert with $j = 1$, $S_2 (A union \{v\}) = S_2 (A) union (v + A)$. The set $v + A$ has $n$ elements, and its least element satisfies
  $ v + a_0 - max S_2 (A) >= t + a_0 - (a_(n-2) + a_(n-1)) = a_(n-3) - a_1 > 0, $
  because $n - 3 >= 2$. So $v + A$ is disjoint from $S_2 (A)$, and $abs(S_2 (A union \{v\})) = x + n$.

  _Triple sums._ By @lem-insert with $j = 2$, $S_3 (A union \{v\}) = S_3 (A) union (v + S_2 (A))$, and $v + S_2 (A)$ has $x$ elements. Every element of $t + S_2 (A)$ is at least $t + min S_2 (A) = max S_3 (A)$, with equality exactly for the least one, while every element of $S_3 (A)$ is at most $max S_3 (A)$. Hence $S_3 (A) inter (t + S_2 (A)) = \{max S_3 (A)\}$ and $abs(S_3 (A union \{t\})) = x + y - 1$. Every element of $(t + 1) + S_2 (A)$ exceeds $max S_3 (A)$, so $abs(S_3 (A union \{t + 1\})) = x + y$.
]

= Intervals with one extra point <sec-intervals>

#lemma(name: [intervals])[
  For $n >= 2$, $S_2 (I_n) = \[1, 2n - 3\]$. For $n >= 3$, $S_3 (I_n) = \[3, 3n - 6\]$, and so $P(I_n) = (2n - 3, 3n - 8)$.
] <lem-interval>

#proof[
  We induct on $n$ using @lem-insert with $t = n$. First, $S_2 (I_2) = \{1\}$ and
  $ S_2 (I_(n+1)) = [1, 2n - 3] union [n, 2n - 1] = [1, 2n - 1], $
  because $n <= 2n - 2$. Similarly, $S_3 (I_3) = \{3\}$ and
  $ S_3 (I_(n+1)) = [3, 3n - 6] union (n + [1, 2n - 3]) = [3, 3n - 6] union [n + 1, 3n - 3] = [3, 3n - 3], $
  because $n + 1 <= 3n - 5$ for $n >= 3$.
]

#lemma(name: [one extra point])[
  Let $n >= 3$ and $n <= u <= 3n - 6$, and put $B_u = I_n union \{u\}$. Then
  $ P(B_u) = (min(u + n - 1, 3n - 3), thick u + 2n - 5). $
] <lem-Bu>

#proof[
  By Lemmas @lem-insert[] and @lem-interval[], $S_2 (B_u) = \[1, 2n - 3\] union \[u, u + n - 1\]$. If $u <= 2n - 2$ this union is the interval $\[1, u + n - 1\]$. If $u >= 2n - 1$ the two intervals are disjoint and their union has $(2n - 3) + n = 3n - 3$ elements. In both cases $abs(S_2 (B_u)) = min(u + n - 1, 3n - 3)$. Likewise $S_3 (B_u) = \[3, 3n - 6\] union \[u + 1, u + 2n - 3\]$. Since $u + 1 <= 3n - 5$ and $u + 2n - 3 >= 3n - 3$, this union is $\[3, u + 2n - 3\]$, which has $u + 2n - 5$ elements.
]

The sets $B_u$ also appear as equality cases in Wang's diameter-dependent lower bound for restricted sumsets @wang2026[Theorem 1.8].

= Proof of the main theorem <sec-proof>

#definition[
  Let $n >= 1$. A pair $p in NN^2$ is _$n$-realizable_ if $p = P(A)$ for some $A subset ZZ$ with $abs(A) = n$. An _$n$-path_ from $p$ to $q$ is a finite sequence $p = p_0, p_1, dots, p_r = q$ of $n$-realizable pairs such that $p_(i+1) - p_i in \{0, 1\}^2$ for every $i < r$, that is, each coordinate increases by $0$ or $1$ at each step.
] <def-path>

Along an $n$-path the second coordinate changes by $0$ or $1$ at each step, so it takes every integer value between the second coordinates of the two endpoints.

#lemma(name: [lifting])[
  Let $n >= 5$. If there is an $n$-path from $p$ to $q$, then there is an $(n+1)$-path from $H_n (p)$ to $H_n (q)$.
] <lem-lift>

#proof[
  Deleting repeated consecutive terms, we may assume that the path $p_0, dots, p_r$ satisfies $p_(i+1) != p_i$ for every $i$. By @lem-ext, applied to sets realizing the $p_i$, every pair $L_n (p_i)$ and $H_n (p_i)$ is $(n+1)$-realizable. We claim that
  $ H_n (p_0), thick L_n (p_1), thick H_n (p_1), thick L_n (p_2), thick H_n (p_2), thick dots, thick L_n (p_r), thick H_n (p_r) $
  is an $(n+1)$-path. Write $(d_x, d_y) = p_(i+1) - p_i$, which lies in $\{0, 1\}^2$ and differs from $(0, 0)$. Then
  $ L_n (p_(i+1)) - H_n (p_i) = (d_x, thick d_x + d_y - 1), quad H_n (p_(i+1)) - L_n (p_(i+1)) = (0, 1), $
  and $d_x + d_y - 1 in \{0, 1\}$ because $1 <= d_x + d_y <= 2$.
]

The intermediate pairs $L_n (p_(i+1))$ are needed because the step from $H_n (p_i)$ to $H_n (p_(i+1))$ increases the second coordinate by $d_x + d_y$, which can be $2$.

#lemma(name: [connecting segment])[
  Let $n >= 5$. There is an $(n+1)$-path from $(2(n + 1) - 3, thick 3(n + 1) - 8)$ to $H_n (2n - 3, 3n - 8)$.
] <lem-connect>

#proof[
  By @lem-Bu the pairs $P(B_u)$ for $u = n, n + 1, dots, 3n - 6$ are $(n+1)$-realizable. As $u$ increases by $1$, the first coordinate $min(u + n - 1, 3n - 3)$ increases by $0$ or $1$ and the second increases by $1$. The first pair is $P(B_n) = (2n - 1, 3n - 5)$, and the last is $P(B_(3n-6)) = (3n - 3, 5n - 11) = H_n (2n - 3, 3n - 8)$.
]

The last set $B_(3n-6) = I_n union \{3n - 6\}$ is also the set that @lem-ext produces from $I_n$, since $max S_3 (I_n) - min S_2 (I_n) + 1 = 3n - 6$.

#figure(
  table(
    columns: 4,
    align: (left, left, left, center),
    stroke: none,
    table.hline(),
    table.header([$A$], [$S_2 (A)$], [$S_3 (A)$], [$P(A)$]),
    table.hline(stroke: 0.5pt),
    [$\{0, 1, 2, 3, 4\}$], [$\[1, 7\]$], [$\[3, 9\]$], [$(7, 7)$],
    [$\{0, 1, 2, 3, 5\}$], [$\[1, 8\]$], [$\[3, 10\]$], [$(8, 8)$],
    [$\{0, 1, 2, 3, 6\}$], [$\[1, 9\]$], [$\[3, 11\]$], [$(9, 9)$],
    [$\{0, 1, 2, 4, 8\}$], [$\{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$], [$\{3, 5, 6, 7, 9, 10, 11, 12, 13, 14\}$], [$(10, 10)$],
    table.hline(),
  ),
  caption: [A $5$-path from $(7, 7)$ to $(10, 10) = \(binom(5, 2), binom(5, 3)\)$.],
) <tab-base>

#proposition[
  For every $n >= 5$ there is an $n$-path from $(2n - 3, 3n - 8)$ to $\(binom(n, 2), binom(n, 3)\)$.
] <prop-path>

#proof[
  For $n = 5$, the sets in @tab-base give the $5$-path $(7, 7), (8, 8), (9, 9), (10, 10)$. Suppose the statement holds for some $n >= 5$. @lem-lift turns the given $n$-path into an $(n+1)$-path from $H_n (2n - 3, 3n - 8)$ to
  $ H_n (binom(n, 2), binom(n, 3)) = (binom(n, 2) + n, thick binom(n, 2) + binom(n, 3)) = (binom(n + 1, 2), binom(n + 1, 3)), $
  by Pascal's rule. Preceding it by the path of @lem-connect gives an $(n+1)$-path from $(2(n + 1) - 3, 3(n + 1) - 8)$ to $\(binom(n + 1, 2), binom(n + 1, 3)\)$.
]

For example, @tab-six shows the $6$-path produced from the $5$-path of @tab-base. Its second coordinates run through $\[10, 20\] = \[3 dot 6 - 8, binom(6, 3)\]$.

#figure(
  table(
    columns: 6,
    align: (left, center, left, left, center, left),
    stroke: none,
    column-gutter: (0.4em, 0.4em, 1.2em, 0.4em, 0.4em),
    table.hline(),
    table.header([$A$], [$P(A)$], [origin], [$A$], [$P(A)$], [origin]),
    table.hline(stroke: 0.5pt),
    table.vline(x: 3, stroke: 0.5pt),
    [$\{0, 1, 2, 3, 4, 5\}$], [$(9, 10)$], [$B_5$], [$\{0, 1, 2, 3, 5, 10\}$], [$(13, 16)$], [$H_5 (8, 8)$],
    [$\{0, 1, 2, 3, 4, 6\}$], [$(10, 11)$], [$B_6$], [$\{0, 1, 2, 3, 6, 10\}$], [$(14, 17)$], [$L_5 (9, 9)$],
    [$\{0, 1, 2, 3, 4, 7\}$], [$(11, 12)$], [$B_7$], [$\{0, 1, 2, 3, 6, 11\}$], [$(14, 18)$], [$H_5 (9, 9)$],
    [$\{0, 1, 2, 3, 4, 8\}$], [$(12, 13)$], [$B_8$], [$\{0, 1, 2, 4, 8, 13\}$], [$(15, 19)$], [$L_5 (10, 10)$],
    [$\{0, 1, 2, 3, 4, 9\}$], [$(12, 14)$], [$B_9 = H_5$-lift], [$\{0, 1, 2, 4, 8, 14\}$], [$(15, 20)$], [$H_5 (10, 10)$],
    [$\{0, 1, 2, 3, 5, 9\}$], [$(13, 15)$], [$L_5 (8, 8)$], [], [], [],
    table.hline(),
  ),
  caption: [The $6$-path from $(9, 10)$ to $(15, 20)$, read down the left block and then the right block. The sets $B_u$ come from @lem-connect, and $B_9$ is also the $H_5$-lift of $\{0, 1, 2, 3, 4\}$. The remaining sets come from @lem-lift.],
) <tab-six>

#proof(of: <thm-main>)[
  By @lem-bounds, $#Rh (3, k) subset.eq \[3k - 8, binom(k, 3)\]$. For $k in \{3, 4\}$ the two bounds coincide, since $3k - 8 = binom(k, 3) in \{1, 4\}$, and $I_k$ attains the value by @lem-interval. For $k >= 5$ take the $k$-path of @prop-path. Its second coordinates start at $3k - 8$, end at $binom(k, 3)$ and change by $0$ or $1$ at each step. Hence every integer in $\[3k - 8, binom(k, 3)\]$ equals $abs(S_3 (A))$ for some $k$-element set $A subset ZZ$.
]

= Complements and other groups <sec-groups>

#lemma(name: [complements])[
  Let $A$ be a $k$-element subset of an abelian group, let $sigma = sum_(a in A) a$ and let $0 <= h <= k$. Then $S_(k-h) (A) = sigma - S_h (A)$. In particular $abs(S_(k-h) (A)) = abs(S_h (A))$.
] <lem-complement>

#proof[
  The map $B |-> A without B$ is a bijection from the $h$-element subsets of $A$ onto the $(k-h)$-element subsets, and the sum over $A without B$ is $sigma - sum_(b in B) b$. The map $x |-> sigma - x$ is injective.
]

#proof(of: <cor-complement>)[
  Apply @lem-complement with $h = 3$ to every $k$-element set $A subset ZZ$ and use @thm-main.
]

#proof(of: <cor-groups>)[
  By @lem-complement it suffices to treat $h = 3$.

  (1) Since $G$ is nontrivial and torsion-free, it contains an element $g$ of infinite order, and $m |-> m g$ is an injective homomorphism $ZZ -> G$. For $A subset ZZ$ the set $g A = \{a g : a in A\}$ satisfies $abs(g A) = abs(A)$ and $S_3 (g A) = \{s g : s in S_3 (A)\}$, so every value in $#Rh (3, k)$ occurs in $G$.

  Conversely, let $A subset.eq G$ with $abs(A) = k$. The subgroup generated by $A$ is finitely generated and torsion-free, hence isomorphic to $ZZ^d$ for some $d$. The finite set $D = A union S_3 (A)$ has finitely many nonzero differences $v = x - y$ with $x, y in D$. Choose $c in ZZ^d$ with $c dot v != 0$ for all of them, which is possible because finitely many hyperplanes do not cover $ZZ^d$, and put $phi(x) = c dot x$. Then $phi$ is a homomorphism that is injective on $D$. So $phi(A)$ has $k$ elements and $S_3 (phi(A)) = phi(S_3 (A))$ has $abs(S_3 (A))$ elements, and @thm-main gives $abs(S_3 (A)) in \[3k - 8, binom(k, 3)\]$.

  (2) Let $t in \[3k - 8, binom(k, 3)\]$. By @thm-main there is $A subset ZZ$ with $abs(A) = k$ and $abs(S_3 (A)) = t$. After a translation, which shifts $S_3 (A)$, we may assume $A subset.eq \[0, N\]$. Since $G$ has unbounded exponent, it contains an element $g$ whose order exceeds $3N$ or is infinite. The map $m |-> m g$ is then injective on $\[0, 3N\]$, which contains $A$ and $S_3 (A)$. Hence $abs(g A) = k$ and $abs(S_3 (g A)) = t$. This is the argument of @nathanson2025problems[Theorem 3].
]

#remark(name: [torsion])[
  In groups with torsion the set of sizes can be larger. The group $G = ZZ\/5ZZ ⊕ ZZ$ has unbounded exponent, and the subgroup $A = ZZ\/5ZZ ⊕ \{0\}$ satisfies $abs(S_3 (A)) = 5 < 7 = 3 dot 5 - 8$: by @lem-complement, $S_3 (A) = sigma - S_2 (A)$, and $S_2 (ZZ\/5ZZ) = ZZ\/5ZZ$. For a prime $p$ and $A subset.eq ZZ\/p ZZ$ with $abs(A) = k$, Dias da Silva and Hamidoune proved $abs(S_h (A)) >= min(p, h k - h^2 + 1)$ @diasdasilvahamidoune1994.
] <rem-torsion>

#remark(name: [the decision problem])[
  For $h = 3$, and for $h = k - 3$ with $k >= 6$, the decision problem in Problem 5 has the answer "yes" for every admissible $t$. Its complexity for general $h$ is open.
]

= Remarks and open problems <sec-remarks>

== Why the induction starts at five elements

The extension in @lem-ext uses $n >= 5$ only through $a_(n-3) > a_1$. For $n = 4$ the same choice of $t$ gives $t + a_0 = a_2 + a_3 = max S_2 (A)$, so the pair sums also collide. The base case $n = 5$ is therefore checked directly (@tab-base). It also follows from @lem-complement, since $#Rh (3, 5) = #Rh (2, 5)$.

== Four-fold sums

To imitate the proof for $h = 4$, one would follow the triple $(abs(S_2 (A)), abs(S_3 (A)), abs(S_4 (A)))$ and adjoin $u = max S_4 (A) - min S_3 (A)$ or $u + 1$. For $n >= 7$ the new pair and triple sums then avoid the old ones, and the four-fold sums have at most one coincidence, so the counts change by
$ (x_2, x_3, x_4) |-> (x_2 + n, thick x_2 + x_3, thick x_3 + x_4 - epsilon), quad epsilon in \{0, 1\}. $
Between consecutive lifted points the triple coordinate increases by $d_2 + d_3$, which can be $2$. For triples the same jump occurs in the last coordinate, and the one-collision extension fills it (@lem-lift). Here $epsilon$ affects only the four-fold coordinate, so the jump in the triple coordinate remains and the path invariant fails. A proof for $h >= 4$ needs further ideas.

== Size of the witnesses

#proposition[
  Let $T_0, dots, T_4 = 0, 1, 2, 4, 8$ and $T_i = T_(i-1) + T_(i-2) + T_(i-3)$ for $i >= 5$. Let $k >= 5$. In the construction of @prop-path, using the sets of @tab-base, @lem-ext and @lem-Bu, every set $A = \{a_0 < dots.c < a_(k-1)\}$ satisfies $a_i <= T_i$ for all $i$. In particular every value in $#Rh (3, k)$ is attained by a subset of $\[0, T_(k-1)\]$, and the bound $T_(k-1)$ is attained.
] <prop-witness>

#proof[
  All sets in the construction have $0$ and $1$ as their two least elements, so $min S_2 (A) = 1$ and the element adjoined in @lem-ext is at most $t + 1 = a_(n-3) + a_(n-2) + a_(n-1)$. The coordinatewise bound holds for the sets in @tab-base. It holds for $B_u$ because $i <= T_i$ for all $i$ and $u <= 3n - 6 <= T_n$ for $n >= 5$. It passes to $A union \{t\}$ and $A union \{t + 1\}$ because $a_(n-3) + a_(n-2) + a_(n-1) <= T_(n-3) + T_(n-2) + T_(n-1) = T_n$. Starting from $\{0, 1, 2, 4, 8\}$, the sets realizing the upper endpoints $\(binom(n, 2), binom(n, 3)\)$ are $\{T_0, dots, T_(n-1)\}$, which attains the bound.
]

The sequence continues $14, 26, 48, 88, 162, 298, 548, 1008, 1854, 3410$, so $T_(14) = 3410$ for $k = 15$, and $T_(k-1)$ grows like $rho^k$, where $rho approx 1.8393$ is the real root of $x^3 = x^2 + x + 1$. For pairs, Nathanson realized every value of $#Rh (2, k)$ in $\[0, 2^(k-2)\]$ @nathanson2025problems[Theorem 6], an AI-assisted note discussed by Gowers and Rajagopal gives witnesses of size $O(k^2)$ @gowersrajagopal2026, and Nathanson asks for analogous bounds for general $h$ @nathanson2025problems[Problem 3] @nathanson2026lattice[Problems 1 and 2]. The Knowledge Sense preprint claims a polynomial bound for $k >= (2h)^80$ @knowledgesense2026.

== Small higher-fold cases <sec-small>

A randomized search produced one integer set for each value in the four intervals of @tab-small. The repository @ng2026repo contains these 573 certificates and a script that recomputes their restricted sumsets.

#figure(
  table(
    columns: 5,
    align: (left, center, center, center, center),
    stroke: none,
    inset: (x: 6pt, y: 3pt),
    table.hline(),
    [$(h, k)$], [$(4, 8)$], [$(4, 9)$], [$(4, 10)$], [$(5, 10)$],
    table.hline(stroke: 0.5pt),
    [$#Rh (h, k)$], [$\[17, 70\]$], [$\[21, 126\]$], [$\[25, 210\]$], [$\[26, 252\]$],
    [certificates], [54], [106], [186], [227],
    table.hline(),
  ),
  caption: [Four spectra certified by explicit witnesses.],
) <tab-small>

#corollary(name: [computer-assisted])[
  For all integers $0 <= h <= k <= 10$, $#Rh (h, k) = \[h(k - h) + 1, binom(k, h)\]$.
] <cor-small>

#proof[
  For $h in \{0, 1\}$ both bounds coincide with the only possible size, and complementation (@lem-complement) handles $h in \{k - 1, k\}$. The cases $h = 2$ and $h = k - 2$ follow from @nathanson2025problems[Theorem 6], and the cases $h = 3$ and $h = k - 3$ from @thm-main and @cor-complement. The remaining pairs with $4 <= h <= k - 4$ and $k <= 10$ are $(4, 8)$, $(4, 9)$, $(5, 9)$, $(4, 10)$, $(5, 10)$ and $(6, 10)$. Complementation reduces $(5, 9)$ and $(6, 10)$ to $(4, 9)$ and $(4, 10)$, and @tab-small covers the rest.
]

== Open problems

+ Determine $#Rh (4, k)$ for every $k >= 4$. More generally, decide whether $#Rh (h, k) = \[h(k - h) + 1, binom(k, h)\]$ for all $0 <= h <= k$. This is now known for $h <= 3$, for $h >= k - 3$ and for $k <= 10$, and it is claimed for $k >= (2h)^80$ @knowledgesense2026.
+ Find constants $c$ and $e$ such that every value of $#Rh (3, k)$ is attained by a subset of $\[0, c k^e\]$.
+ Determine the set of pairs $(abs(S_2 (A)), abs(S_3 (A)))$ for $abs(A) = k$, the restricted analogue of @rajagopal2026[§5.5]. The paths above realize part of this set.
+ Determine $\{ abs(S_h (A)) : A subset.eq G, thick abs(A) = k \}$ for groups $G$ with torsion, such as $(ZZ\/m ZZ)^n$ @rajagopal2026[§5.4].

= Formal verification <sec-formal>

The repository @ng2026repo contains a Lean 4 development of @thm-main for the toolchain `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`. The library in `MathFruit/RestrictedSums` has about 600 lines in five modules. Following the layout of the Palomar registry @palomar2026, the file `Challenge.lean` contains the statement to audit, with a deliberate `sorry`:

#block(width: 100%, breakable: false, inset: (x: 1em, y: 0.6em), stroke: (left: 1pt + gray), [
```lean
open scoped BigOperators

namespace MathFruit.RestrictedSums

/-- Distinct sums of `j` distinct elements of `A`. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

theorem spectrum_three (k m : ℕ) (hk : 3 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 3 A).card = m) ↔
      3 * k - 8 ≤ m ∧ m ≤ k.choose 3 := by
  sorry
```
])

Here `A.powersetCard j` is the family of $j$-element subsets of $A$, so `sums j A` is $S_j (A)$. The variable `m` ranges over natural numbers, which suffices because sizes are natural numbers. Since $3k - 8 >= 1$ for $k >= 3$, truncated subtraction on $NN$ plays no role. The file `Solution.lean` repeats this statement and proves it from the library theorem `exists_card_sums_three_eq_iff`. The file `comparator.json` names `spectrum_three` and the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. With it, `lake comparator` checks that the theorem of this name in `Solution.lean` has exactly the statement in `Challenge.lean` and depends only on these axioms.

The formal proof follows the argument above. @lem-insert is `sums_insert`, @lem-bounds is `sums_three_upper_bound` and `sums_three_lower_bound`, Lemmas @lem-interval[] and @lem-Bu[] are `interval_witness` and `interval_extension_witness`, and @lem-ext is `lift_witnesses`. The paths of @sec-proof are the reflexive-transitive closure of a step relation in `Spectrum.lean`.

@cor-complement, @cor-groups, @prop-witness and @cor-small are proved on paper and are outside the formalization.

#heading(numbering: none)[Use of AI tools]

AI tools assisted with selecting the problem, developing the proof, formalizing it in Lean, searching the literature, and preparing the verification materials and this manuscript: GPT 6.2 Astra through the pi coding agent, and Claude Opus 5.5 through Claude Code. @sec-formal describes the formalization of the main theorem.

#bibliography("refs.bib", title: "References", style: "ieee")
