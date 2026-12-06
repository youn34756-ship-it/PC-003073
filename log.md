# Work log

Reviewed the supplied PC-003073 task, unchanged registered target periodicAkltScarEqualSpacing, Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Preserved the full analytic proof and all extensions. Re-executed the exact integer audit; all counts in exact-check-output.txt passed. Derived the alternative direct spin-one local-relations proof. Began Lean formalization; the proof modules are initially uncompiled drafts. No official wrapper verdict or intake acceptance is claimed. This log will distinguish successful CI results from work in progress.


## Lean development continuation

- Initial CI run 47688640763 found three algebra/conjugation elaboration errors. Run 47688930942 subsequently compiled all three initial modules, with 10 clean reported axiom checks.
- Run 47689820832 verified the tensor embedding, disjoint commutation, range-preserving iterated commutator and parent-positivity bridge, including the derivation of all five local bond relations. The run as a whole was not green because word combinatorics still needed fixes. The first 23 printed theorems were clean.
- The alternative formal route uses a large-chain cutoff L0=12r+12, rather than formalizing the sharp half-chain cutoff first. For k>2r, the local magnetization filtration forces the iterated commutator to vanish. For 2<=k<=2r, construct a word with k alternating minus/plus pairs on even sites, two separated triples, and all remaining sites zero. The gauge-transformed ground amplitudes reduce to alternating finite words; every even-support amplitude is a nonnegative real multiple of the all-zero amplitude. Raising on the even sublattice thus cannot cancel the witness.
- The full standalone candidate is SolutionDraft.lean; the other modules are development snapshots. It preserves the original registered definitions and target. It is not yet the submission artifact. Run 47690105066 found 39 compiler diagnostics, including parser cascades; subsequent commits address these diagnostics. No official comparator result is claimed until the complete file compiles.
- The published analytic sharp threshold and general integer-spin/quasilocal results are kept separate from the spin-one registered formal theorem.

## Full registered theorem compilation

- Run [47690343450](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690343450) reduced diagnostics to 10 with 33/44 clean printed declarations. Run 47690545943 isolated the final two diagnostics to an implicit range parameter. Commit `591e693e19260acf5fd2bee46fba8dd7642496f9` supplies `(r := r)` explicitly.
- [Run 47690667635](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690667635) completed successfully: all 44 printed declarations, including `periodicAkltScarEqualSpacing`, passed the three-standard-axiom audit. The full integrated file is accepted by Lean without any `sorryAx` dependency.
- Commit `2d7d12627b8e1b62cfaebb8539c7ca5fcbc273d1` places the identical source at `submission/Solution.lean` (blob `e0130455fdeec843a842c14142ad3a48de837e4e`). The official pre-screen was also checked: no forbidden constructs, well below the two-megabyte cap, imports Mathlib directly, and unchanged challenge-definition prefix. The registered cutoff is L0=12r+12. See check_output.txt for the genuine successful compilation output.

- [Run 47690713257](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690713257) completed successfully including the exact registered theorem comparator, with the original Challenge module and the three-standard-axiom whitelist. Actual output: `Lean default kernel accepts the solution` and `Your solution is okay!`. Full verification output is archived in check_output.txt. Under the official theorem-weight and milestone mapping, all targets proved corresponds to A/L4, score 1/1; this is not a claimed run of the official Python sandbox wrapper or an official intake decision.
