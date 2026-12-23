# Third-Party Notices

This repository (`jsp-000658-lean`) is licensed under the Apache License, Version 2.0 (see `LICENSE`).

## Dependencies

- **Mathlib** (`leanprover-community/mathlib4`, pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean `v4.36.0`), Apache-2.0 license, and its standard transitive dependencies (`plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`).

No third-party Lean proof libraries or external repositories are vendored in this repository.

## Statement Attribution

The theorem statement `Erdos801.erdos_801` in `Challenge.lean`, `Solution.lean`, and `verification/SemanticBridge.lean` matches verbatim the statement in:

- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/801.lean` at `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af` (Apache-2.0 license).

## Mathematical Attribution

Clean-room Lean 4 formalization of the main theorem of Noga Alon, *Independence numbers of locally sparse graphs and a Ramsey type problem*, Random Structures & Algorithms **9**(3) (1996), 271–278 (`doi:10.1002/(sici)1098-2418(199610)9:3<271::aid-rsa1>3.0.co;2-u`), resolving Erdős Problem #801. The Lean proof replaces Alon's $r$-colorability step with a self-contained integral-form formalization of J. B. Shearer, *A note on the independence number of triangle-free graphs*, Discrete Mathematics **46**(1) (1983), 83–87.
