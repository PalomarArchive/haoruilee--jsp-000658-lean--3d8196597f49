module

public import Mathlib
import JSP000658.Main

/-!
# Solution — JSP-000658 (Erdős Problem #801)

Zero-gap solution matching `Challenge.lean` verbatim with private proof import.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos801

/--
If $G$ is a graph on $n$ vertices containing no independent set on $>n^{1/2}$ vertices then there
is a set of $\leq n^{1/2}$ vertices containing $\gg n^{1/2}\log n$ edges.

Proved by Alon [Al96b].
-/
theorem erdos_801 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (G.indepNum : ℝ) ≤ √n →
      ∃ S : Finset (Fin n), (S.card : ℝ) ≤ √n ∧
        c * √n * Real.log n ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard :=
  JSP000658.erdos_801_proof

end Erdos801
