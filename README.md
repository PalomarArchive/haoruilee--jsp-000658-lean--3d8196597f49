# JSP-000658: Erdős Problem #801

Complete, clean-room, pure-Mathlib Lean 4 (`v4.36.0`) formalization of **Erdős Problem #801** ([JSP-000658](https://www.erdosproblems.com/801)), resolving the question proved by Noga Alon (*Independence numbers of locally sparse graphs and a Ramsey type problem*, Random Structures & Algorithms **9**(3) (1996), 271–278; [DOI](https://doi.org/10.1002/(sici)1098-2418(199610)9:3%3C271::aid-rsa1%3E3.0.co;2-u)):

> There exists $c > 0$ such that for all sufficiently large $n$, every $n$-vertex graph $G$ with independence number $\alpha(G) \le \sqrt{n}$ contains a vertex subset $S$ with $|S| \le \sqrt{n}$ and $e(G[S]) \ge c \sqrt{n} \log n$.

This formalization establishes the verbatim statement `Erdos801.erdos_801` from [`FormalConjectures/ErdosProblems/801.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/801.lean) with explicit constant $c = 1/32768$, using only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero custom axioms, and pure 9-package Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Locked Proof Snapshot

- **Proof Commit A (immutable):** [`c1d07ab712da90da4f327674038659d8a6316d23`](https://github.com/haoruilee/jsp-000658-lean/commit/c1d07ab712da90da4f327674038659d8a6316d23) (tree `798f0ce28d95512b3d3373b49335a89c80abb6ec`, 14 tracked files incl. `LICENSE`, `1,799` total Lean lines)
- **PR #1 server-signed merge:** [`184d924cd6c820aa3d625b7886dc9fdfa18cb55f`](https://github.com/haoruilee/jsp-000658-lean/commit/184d924cd6c820aa3d625b7886dc9fdfa18cb55f) (`verified: true`, `reason: "valid"`, identical tree)
- **Born-immutable release:** [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000658-lean/releases/tag/v1.0.0-proof) (`immutable: true`, targeting Commit A)

Post-Commit-A commits add only verification reports, this `README.md`, and `.github/workflows/verify-commit-a.yml` (which checks out exact Commit A `c1d07ab712da90da4f327674038659d8a6316d23`).

## Proof Overview

Rather than formalizing Alon's $r$-colorability lemma, this self-contained proof uses an elementary integral-form proof of **Shearer's (1983) bound** on triangle-free graphs (`J. B. Shearer`, *Discrete Mathematics* **46**(1) (1983), 83–87):

1. **Double-counting edges** (`JSP000658/Main.lean`, `edgeFinset_card_mul_le_of_subsets`): averaging over all $m = \lfloor\sqrt{n}\rfloor$-subsets bounds $e(G) \le 2c\, n^{3/2} \log n$.
2. **Degree pruning**: deleting vertices of degree $> \Delta = 8c\sqrt{n}\log n$ leaves an induced subgraph $G_1$ on $n_1 \ge n/2$ vertices with maximum degree $\le \Delta$.
3. **Triangle bound** (`card_triangles_bound_of_subset_edges`): averaging over $m$-subsets of each neighborhood $N_{G_1}(v)$ bounds $|T(G_1)| \le 128 c^3 n^{3/2} (\log n)^3$.
4. **Vertex sampling + triangle deletion** (`sum_powerset_weight_subset`, `exists_triangle_free_of_sample`): finite independent sampling with $p = n^{-1/4}(\log n)^{-2}$ and deleting one vertex per surviving triangle yields a triangle-free induced subgraph $H$ on $|S| \ge \frac{1}{16} p n$ vertices with average degree $\le D = 128 c n^{1/4} / \log n$.
5. **Shearer's bound** (`JSP000658/Shearer.lean`, `shearer_indepNum`): defining $f(d) = \int_0^1 \frac{1-t}{1+t(d-1)}\,dt$ and $g(d) = -\int_0^1 \frac{t(1-t)}{(1+t(d-1))^2}\,dt$, proving the closed-form identity, tangent inequality, minimum-degree Caro–Wei base case ($d \le 1$), and $f(d) \ge (\log d - 1)/d$ ($d \ge 3$), yields $\alpha(G) \ge \alpha(H) \ge 2\sqrt{n} > \sqrt{n}$, contradiction.

## Repository Layout

| Path | Lines | Role |
| --- | ---: | --- |
| `Challenge.lean` | 50 | Verbatim statement from `FormalConjectures/ErdosProblems/801.lean` (1 expected `sorry`) |
| `Solution.lean` | 30 | Zero-gap solution with private `import JSP000658.Main` |
| `JSP000658.lean` | 23 | Root module exporting `Erdos801.erdos_801` |
| `JSP000658/Shearer.lean` | 755 | Integral-form Shearer (1983) theorem on triangle-free graphs |
| `JSP000658/Main.lean` | 911 | Unconditional proof of `Erdos801.erdos_801` (`c = 1 / 32768`) |
| `verification/SemanticBridge.lean` | 30 | Verbatim bridge + `#guard_msgs in #print axioms` |
| `verification/lean-verify-report.md` | — | Official `audit.py`, `leanchecker`, and Commit A SHA-256 checksums |
| `verification/multi-kernel-report.md` | — | Deterministic 2× `lean4export 3.1.0`, `con-ron --verified`, and `nanoda_bin 0.4.17` |

## Verification Summary

- `lake build JSP000658 Solution Challenge verification.SemanticBridge`: pass (`18,264` jobs; only the expected `Challenge.lean:44:8` `sorry` warning).
- `lake env lean --trust=0 -DwarningAsError=true`: **5/5** non-`Challenge.lean` modules pass.
- Strict `Expr` equality (`Challenge` vs `Solution`): `Erdos801.erdos_801` `lpEq=true`, `tyEq=true`, `lp=[]`.
- Official `audit.py`: `preflight` `ready_for_target_checks: true` (`exit 0`), `run` `standard_axioms_only`, `inputs_stable: true` (`exit 0`, **2/2** targets).
- `leanchecker`: **4/4** leaf modules pass (`JSP000658.Shearer`, `JSP000658.Main`, `verification.SemanticBridge`, `Solution`); umbrella `JSP000658` hits the container stack-limit SIGSEGV (`exit 139`, documented in `verification/lean-verify-report.md`).
- 3-kernel replay (deterministic 2× `lean4export 3.1.0`, `268,545,924` B / `4,973,195` lines, SHA-256 `7f0cbe42a7ef0fcbf224ee91442906726951ea1a2cda971575f2871853ed6f79`):
  - `con-ron --verified --jobs=8`: `accepted 42118 declarations (--verified)` (`exit 0`, `10.35s`, `968,496 KB` RSS).
  - `nanoda_bin 0.4.17`: `Checked 44047 declarations with no typechecker errors` (`exit 0`, `12.35s`, `293,568 KB` RSS; 1 harmless pretty-printer notice).

## Build & Check

```bash
lake exe cache get
lake build JSP000658 Solution Challenge verification.SemanticBridge
for f in JSP000658/Shearer.lean JSP000658/Main.lean JSP000658.lean Solution.lean verification/SemanticBridge.lean; do
  lake env lean --trust=0 -DwarningAsError=true "$f"
done
```

## Provenance & License

Licensed under Apache-2.0 (see `LICENSE` and `THIRD_PARTY.md`). Clean-room formalization by `@haoruilee`; no third-party proof libraries or competitor Lean files were used or consulted. Note that `plby/lean-proofs` independently hosts an upstream formalization of Erdős Problem #801 outside this repository (and open PR `#785` on `TheJustinSunPrize/awards` is a `plby`-reuse wrapper disclaiming first formalization).
