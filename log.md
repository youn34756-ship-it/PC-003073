# Work log

Reviewed the supplied PC-003073 task, unchanged registered target periodicAkltScarEqualSpacing, Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Preserved the full analytic proof and all extensions. Re-executed the exact integer audit; all counts in exact-check-output.txt passed. Derived the alternative direct spin-one local-relations proof. Began Lean formalization; the proof modules are initially uncompiled drafts. No official wrapper verdict or intake acceptance is claimed. This log will distinguish successful CI results from work in progress.


## Lean development continuation

- Initial CI run 47688640763 found three algebra/conjugation elaboration errors. Run 47688930942 subsequently compiled all three initial modules, with 10 clean reported axiom checks.
- Run 47689820832 verified the tensor embedding, disjoint commutation, range-preserving iterated commutator and parent-positivity bridge, including the derivation of all five local bond relations. The run as a whole was not green because word combinatorics still needed fixes. The first 23 printed theorems were clean.
- The alternative formal route uses a large-chain cutoff L0=12r+12, rather than formalizing the sharp half-chain cutoff first. For k>2r, the local magnetization filtration forces the iterated commutator to vanish. For 2<=k<=2r, construct a word with k alternating minus/plus pairs on even sites, two separated triples, and all remaining sites zero. The gauge-transformed ground amplitudes reduce to alternating finite words; every even-support amplitude is a nonnegative real multiple of the all-zero amplitude. Raising on the even sublattice thus cannot cancel the witness.
- The full standalone candidate is SolutionDraft.lean; the other modules are development snapshots. It preserves the original registered definitions and target. It is not yet the submission artifact. Run 47690105066 found 39 compiler diagnostics, including parser cascades; subsequent commits address these diagnostics. No official comparator result is claimed until the complete file compiles.
- The published analytic sharp threshold and general integer-spin/quasilocal results are kept separate from the spin-one registered formal theorem.
