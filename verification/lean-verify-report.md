# Verification Report (`audit.py` & `leanchecker`) — JSP-000658 (Erdős #801)

## Audited Revision

- **Repository:** `https://github.com/haoruilee/jsp-000658-lean`
- **Proof Commit A (immutable):** `c1d07ab712da90da4f327674038659d8a6316d23` (tree `798f0ce28d95512b3d3373b49335a89c80abb6ec`)
- **PR #1 server-signed merge (audited HEAD):** `184d924cd6c820aa3d625b7886dc9fdfa18cb55f` (`verified: true`, `reason: "valid"`, identical tree)
- **Born-immutable release:** `v1.0.0-proof` (`immutable: true`, `target_commitish: c1d07ab712da90da4f327674038659d8a6316d23`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
- **Dependencies:** pure 9-package `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## Official `audit.py` Results

- **`script_sha256`:** `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`
- **`manifest_sha256` (canonicalized by `audit.py`):** `2a919330c333bdc43ecc13973fafdd3a0caaf75efe723a5924224faf6cd1b589`
- **`preflight`:** `ready_for_target_checks: true`, `issues: []`, `exit_code: 0`
- **`run`:** `mechanical_status: "standard_axioms_only"`, `inputs_stable: true`, `exit_code: 0`

| Target ID | Module | Declaration | Status | Axioms |
| --- | --- | --- | --- | --- |
| `erdos-801` | `Solution` | `Erdos801.erdos_801` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `erdos-801-bridge` | `verification.SemanticBridge` | `JSP000658Audit.erdos_801_bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |

Note: `audit.py` reports `semantic_verdict: "not_determined"` by design (`scope: "target_checks_only"`). Statement parity is separately confirmed by `diff -u` against `FormalConjectures/ErdosProblems/801.lean` (`d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`) and strict `Expr` equality (`lpEq=true`, `tyEq=true`, `lp=[]`).

## Strict `--trust=0` & `leanchecker` Replay

All 5 non-`Challenge.lean` files pass `lake env lean --trust=0 -DwarningAsError=true` with exit `0`:
`JSP000658/Shearer.lean`, `JSP000658/Main.lean`, `JSP000658.lean`, `Solution.lean`, `verification/SemanticBridge.lean`.

Per-module `lake env leanchecker` results:

| Module | Exit Code | Wall Time | Peak RSS |
| --- | ---: | ---: | ---: |
| `JSP000658.Shearer` | `0` | `2.86s` | `6,447,712 KB` |
| `JSP000658.Main` | `0` | `2.99s` | `6,457,336 KB` |
| `verification.SemanticBridge` | `0` | `2.82s` | `6,432,652 KB` |
| `Solution` | `0` | `3.34s` | `6,432,520 KB` |
| `JSP000658` (umbrella) | `139` | `4.30s` | `10,963,884 KB` |

Umbrella module `JSP000658` hits a SIGSEGV (`exit 139`) in this container environment where `ulimit -s unlimited` is disallowed; `JSP000658.lean` passes `lake env lean --trust=0 -DwarningAsError=true`, and both `JSP000658.Main` (its sole import) and `verification.SemanticBridge` (its downstream consumer) pass `leanchecker` with exit `0`.

## Commit A File SHA-256 Checksums

```text
5f39eb03a9d99885fd1d81ae271813f609c084b4b58bb9a72adf10881507df1d  Challenge.lean
d70fcfd912beda16dfb5ee95710a50730ee78e90a5d7a56ada5826124bdf584b  Solution.lean
29460bd8aeda82bfdced7d32de9a66c7cbce5e2493a40fb4db4f2bdfd73fe422  JSP000658.lean
5b373584eda596303042d015f4591b7f4f283d8c1f571dab1395db2ec6550b9e  JSP000658/Shearer.lean
4457e1da3064c92db15642a84d706c56ae48012cbbbc7edd541f9a362dbc7922  JSP000658/Main.lean
824b6392f800367afcc666f04b47c5aae46ca481cee1f6c950af557c8fd367ae  verification/SemanticBridge.lean
0e092bf19351c7cf227c17c0d03b0d3a900cecea3fdbf5ece149ab960d9ab4ae  comparator.json
6329286c3fd768e23372d25aba146eb8d2a26fe41c09bc62dd1ce261824d4598  formalization.yaml
e7d1997c7d539a49e4b5df9f80ac60ba61548eabe8975b40044b661ea912bf2f  lakefile.toml
87946ab720cb2ffebcf764d625816da8ec64595d2b4bbb4a9773bd61f74fb879  lake-manifest.json
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
2e5960c3a8bb3dfbe4e4e99a5b52af53a65645149a41bad04a94b9bb5085a3d4  THIRD_PARTY.md
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE
0ba8c267874a383f8018cc323f4c57750e1157e62cc6f90809cc10883072e1ff  .gitignore
```
