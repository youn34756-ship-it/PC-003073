# Verification record

This is a retrospective record of the public commits and actual GitHub Actions results, not a raw session export.

- Original task: PC-003073, registered theorem `periodicAkltScarEqualSpacing`.
- Original Challenge.lean blob: `05c4309cd3b9d93356865f2b728f124b31e3dcd4`.
- Analytic proof and extensions: commit [6ffedc54](https://github.com/youn34756-ship-it/PC-003073/commit/6ffedc54bac61e555355c308012bc75d0e5c7408).
- The integrated proof uses finite differences and iterated commutators, the five exact spin-one bond relations from parent positivity, an even-site positive-amplitude witness, and the explicit cutoff L0=12r+12.
- [Initial successful 10 axiom checks](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47688930942).
- [23 clean audited declarations](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47689820832).
- [33/44 clean audited declarations](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690343450).
- [Complete standalone compilation, 44/44 clean audits](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690667635), commit [591e693](https://github.com/youn34756-ship-it/PC-003073/commit/591e693e19260acf5fd2bee46fba8dd7642496f9).
- Packaged proof commit [2d7d126](https://github.com/youn34756-ship-it/PC-003073/commit/2d7d12627b8e1b62cfaebb8539c7ca5fcbc273d1). Its `submission/Solution.lean` has the same blob `e0130455fdeec843a842c14142ad3a48de837e4e` as the successful compilation.
- Genuine compiler output is archived in `check_output.txt`.
- [Exact registered comparator workflow](https://github.com/youn34756-ship-it/PC-003073/actions/runs/47690713257). Completed successfully: `Lean default kernel accepts the solution`; `Your solution is okay!`. A separate reproduction of the official Physlib sandbox and its Python JSON wrapper is not claimed. No Physics Commons intake or review result is claimed.

The proof of the sharper analytic threshold and general integer-spin extensions remains separate from the fully compiled registered spin-one theorem.
