# Multi-Kernel Replay Report — JSP-000658 (Erdős #801)

Independent kernel replay of locked Proof Commit A (`c1d07ab712da90da4f327674038659d8a6316d23`, identical tree to PR #1 merge `184d924cd6c820aa3d625b7886dc9fdfa18cb55f`).

## Export Provenance (2× Deterministic)

- **Exporter:** `lean4export 3.1.0` (format `3.1.0`, Lean `4.36.0`, githash `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Modules & targets:** `Solution verification.SemanticBridge -- Erdos801.erdos_801 JSP000658Audit.erdos_801_bridge`
- **Size:** `268,545,924` bytes / `4,973,195` lines
- **Run 1:** `8.43s`, `6,781,356 KB` RSS, SHA-256 `7f0cbe42a7ef0fcbf224ee91442906726951ea1a2cda971575f2871853ed6f79`
- **Run 2:** `8.61s`, `6,929,236 KB` RSS, SHA-256 `7f0cbe42a7ef0fcbf224ee91442906726951ea1a2cda971575f2871853ed6f79`
- **Deterministic match:** `true`
- **Name-table verification on export:**
  - `TARGETS_FOUND`: `['Erdos801.erdos_801', 'JSP000658Audit.erdos_801_bridge']`
  - `AXIOMS`: `['Classical.choice', 'Quot.sound', 'propext']`

## Independent Kernel Verdicts

| Kernel | Command / Config | Exit | Declarations | Wall Time | Peak RSS | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Lean 4 kernel (`v4.36.0`) | `lake env lean --trust=0 -DwarningAsError=true` | `0` | 5/5 non-Challenge modules | — | — | Plus `audit.py` (`standard_axioms_only`) and 4/4 leaf `leanchecker` |
| `con-ron` | `con-ron --verified --jobs=8 exp1.ndjson` | `0` | `42,118` | `10.35s` | `968,496 KB` | `accepted 42118 declarations (--verified)`; 1 inductive block modelled in-process (`Lean.Syntax`, 30 generated records checked by fold) |
| `nanoda_bin 0.4.17` | `nat_extension: true`, `string_extension: true`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`, `unpermitted_axiom_hard_error: true`, `print_success_message: true` | `0` | `44,047` | `12.35s` | `293,568 KB` | `Checked 44047 declarations with no typechecker errors`; 1 non-fatal pretty-printer notice (`"Unable to print axioms"`) |

Temporary export `.ndjson` and scratch audit directories were removed after verification.
