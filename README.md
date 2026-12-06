# PC-003073 — Exact locality threshold for AKLT scar spectra

Jing-Hong Han — College of Science, China Agricultural University.

**Status: full registered spin-one theorem compiled successfully in Lean, with all 44 audited declarations depending only on the three standard axioms.** [Standalone compilation and axiom audit](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690667635). [Exact registered theorem comparator: SUCCESS](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690713257). The comparator reports `Lean default kernel accepts the solution` and `Your solution is okay!`. The registered checker assigns weight 1 and milestone L4 for this sole theorem; no official Python sandbox JSON verdict or intake acceptance is claimed.

For every integer spin S>=1 and even L>=4, an arbitrary Hamiltonian built from cyclic intervals of length r<=L/2 that has the entire nonzero AKLT scar tower as eigenvectors must have affine tower energies. A quadratic magnetization Hamiltonian attains nonlinear energies at range L/2+1, proving the sharp threshold. See PROOF.md for the complete mathematical argument, sparse-support and positive-weight VBS extensions, fixed-index quasilocal estimates, and entanglement-freezing consequence. Only the original spin-1 assertion is the registered Lean target. Priority and publication claims remain subject to independent review.

- [Complete proof and extensions](PROOF.md)
- [Exact integer witness audits](PC-003073-exact-check.py) and [actual output](exact-check-output.txt)
- [Direct spin-one ground-state characterization](SPIN1-GROUND-RELATIONS.md)
- [Standalone Lean solution](submission/Solution.lean) — identical to the successfully compiled source (Git blob `e0130455fdeec843a842c14142ad3a48de837e4e`).
- Other Lean files are development snapshots; the authoritative deliverable is `submission/Solution.lean`.
- [Work log](log.md)

## Registered formal target

`periodicAkltScarEqualSpacing`. The original Challenge.lean contains its original placeholder and is only a development target, not a proof. The standalone `submission/Solution.lean` imports Mathlib directly, preserves the registered definitions and statement, and has passed the standard-axiom audit (`propext`, `Classical.choice`, `Quot.sound`). It proves the full registered spin-one assertion with explicit cutoff `L₀ = 12*r + 12`. The sharper half-chain threshold and general integer-spin extensions in PROOF.md are analytic results, not claimed to be Lean-formalized.

The development project pins Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679 from the official task package. It uses direct Mathlib imports; the official Python wrapper's separate Physlib environment has not been reproduced.

## Reproduction

Run `python3 PC-003073-exact-check.py`, then `lake update`, `lake exe cache get`, `lake build Challenge`, and `lake env lean submission/Solution.lean`. The GitHub workflow also copies the packaged solution to the project root and invokes `lake comparator` with the original registered theorem name and permitted-axiom list.

## Sources

- Physics Commons PC-3073: https://openrsi.foundation/openrsi-physics/#commons/p/PC-3073
- Moudgalya and Motrunich, Phys. Rev. X 14, 041069 (2024), https://arxiv.org/abs/2209.03377
- O'Dea, Gioia, Moudgalya and Motrunich, https://arxiv.org/abs/2601.14206
- Additional references and the scope of the generalizations are documented in PROOF.md.
