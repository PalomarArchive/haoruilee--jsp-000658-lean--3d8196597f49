module

public import JSP000658.Main

/-!
# JSP-000658: Erdős Problem #801

Root entry point exporting the clean-room pure-Mathlib proof of Erdős Problem #801
(Noga Alon, *Random Structures & Algorithms* 9(3) (1996), 271–278).
-/

@[expose] public section

namespace Erdos801

/-- Unconditional proof of Erdős Problem #801. -/
theorem erdos_801 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ G : SimpleGraph (Fin n), (G.indepNum : ℝ) ≤ √n →
      ∃ S : Finset (Fin n), (S.card : ℝ) ≤ √n ∧
        c * √n * Real.log n ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard :=
  JSP000658.erdos_801_proof

end Erdos801
