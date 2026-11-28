# The restricted triple sumset spectrum

Secia Y. Ng

For a finite set $A$ of integers, let $S_3(A)$ be the set of sums of three distinct elements of $A$. For every $k\ge 3$, the possible sizes $m=\lvert S_3(A)\rvert$ for $k$-element sets $A\subseteq\mathbb{Z}$ are exactly the integers satisfying

```math
3k-8 \le m \le \binom{k}{3}.
```

The Lean theorem `spectrum_three` is in the `MathFruit.RestrictedSums` namespace. [Challenge.lean](Challenge.lean) states it, and [Solution.lean](Solution.lean) proves it using only `propext`, `Classical.choice`, and `Quot.sound`. Lean quantifies over natural numbers $m$, which suffices because set sizes are natural numbers.

The paper gives the full proof and derives the same spectrum for sums of $k-3$ distinct elements and for nontrivial torsion-free abelian groups. It also transfers the integer witnesses to abelian groups of unbounded exponent and verifies four higher-fold cases with explicit witnesses and a Python checker. The Lean proof covers the integer triple-sum theorem. [Paper (PDF)](paper/main.pdf), [Typst source](paper/main.typ), [Witnesses](scripts/small_restricted_sumset_witnesses.txt)

## Sources

The result answers the existence part of Nathanson's [Problem 5](https://arxiv.org/html/2411.02365v5#Thmproblem5) for $h=3$, together with the restricted analogue that Rajagopal asks for in [Section 5.3](https://arxiv.org/html/2510.23022v3#S5.SS3). The proof adapts Rajagopal's path argument for ordinary triple sumsets in [Section 3](https://arxiv.org/html/2510.23022v3#S3).

A Knowledge Sense preprint and its Lean theorem [`SumsetRanges.restricted_range_eq`](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/lean/SumsetRanges/RestrictedMain.lean#L42) claim the interval for $k\ge 6^{80}$. This development is independent of them and covers every $k\ge 3$. A search of journals, arXiv and public GitHub repositories on 28 November 2026 found no earlier proof for all $k\ge 3$.

## Authorship

Secia Y. Ng, assisted by GPT 6.2 Astra through the Pi Coding Agent and by Claude Opus 5.5 through Claude Code. The Lean kernel and `lake comparator` checked the proof, and an independent AI agent audited the statement. No human mathematician has reviewed the proof. [formalization.yaml](formalization.yaml) records the provenance.

## Verification

[Release 1.0](https://github.com/oluceps/restricted-triple-sumset-spectrum-over-z/releases/tag/1.0) passed Palomar's [automated verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46161390664) with Lean 4.36.0. Comparator confirmed that `Solution.lean` proves exactly the statement in `Challenge.lean` using only the permitted axioms, and Lean's kernel, NanoDa and con-ron accepted the proof. The Lean files have not changed since Release 1.0.

Run the following with the toolchain from `lean-toolchain`. The Comparator script fetches the Mathlib cache for the modules this project imports.

```bash
scripts/verify-comparator.sh
lake build
python3 scripts/check_spectrum.py
```

## License

Copyright 2026 Secia Y. Ng. Released under the Apache License 2.0. See [LICENSE](LICENSE).
