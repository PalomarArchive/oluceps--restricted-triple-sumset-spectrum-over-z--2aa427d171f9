# Restricted triple sumset spectrum

Prove in Lean 4 that for every integer $k\ge 3$, the possible sizes of the restricted triple sumset of a $k$-element integer set are exactly the integers in $[3k-8,\binom{k}{3}]$.

## Progress

- [x] Search public sources for candidate problems and select the restricted triple sumset spectrum.
- [x] Find a paper proof for all $k\ge 3$ and check the two inductive extensions and the interval endpoints.
- [x] Check the main references and the scope of their results. Review how the induction handles repeated pairs of cardinalities.
- [x] Compile the restricted sumset definition and the lemma that splits the sumset after an insertion.
- [x] Formalize the two extensions for an arbitrary set, giving one triple-sum collision and zero collisions, respectively.
- [x] Formalize the counts for consecutive integer intervals and their one-element extensions.
- [x] Formalize the base cases, inductive path, bounds, and final equivalence.
- [x] Pass `lake build` and `leanchecker`. Confirm that the main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- [x] Check every target cardinality for $3\le k\le24$ by direct enumeration of the witnesses’ sums.
- [x] Document the proof, references, and reproduction commands, and commit the work to local Git.
- [x] Document the scope and limitations in both READMEs, record AI assistance, and independently verify the witnesses for the four finite higher-fold spectra.
- [x] Check Nathanson’s Problems 3 and 5 against arXiv v5 and the published paper, and document the transfer to groups of unbounded exponent.

## Open directions

- [ ] Determine the restricted four-fold spectrum for all $k\ge4$, or lower the threshold claimed in the Knowledge Sense preprint.
- [ ] Give a direct polynomial diameter bound with smaller constants for the full triple spectrum.
- [ ] Determine which restricted pair and triple cardinalities can occur together.
