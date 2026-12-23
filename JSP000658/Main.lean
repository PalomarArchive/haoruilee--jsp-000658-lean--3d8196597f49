module

public import JSP000658.Shearer

/-!
# Main Proof of Erdős Problem #801 (JSP-000658)

Clean-room pure-Mathlib proof of `Erdos801.erdos_801`:
There exists `c > 0` (`c = 1 / 32768`) such that for all sufficiently large `n`,
every `n`-vertex graph `G` with `α(G) ≤ √n` contains a subset `S` with
`|S| ≤ √n` and `e(G[S]) ≥ c · √n · log n`.

Proof outline:
1. Averaging over all `m = ⌊√n⌋`-subsets gives `e(G) ≤ 2c · n^{3/2} log n`.
2. Delete vertices of degree `> Δ = 8c · √n log n` to obtain an induced subgraph
   `G₁` on `n₁ ≥ n / 2` vertices with max degree `≤ Δ`.
3. Averaging over `m`-subsets of each neighborhood `N_{G₁}(v)` bounds the number
   of triangles in `G₁` by `128c³ · n^{3/2} (log n)³`.
4. Random vertex sampling with `p = n^{-1/4} (log n)^{-2}` and deleting one vertex
   per surviving triangle yields a triangle-free induced subgraph `H` on
   `m_H ≥ (1/16) p n` vertices with average degree `≤ D = 128c · p √n log n`.
5. Shearer's bound (`shearer_indepNum`) yields
   `α(G) ≥ α(H) ≥ m_H · (log D - 1) / D ≥ √n / (16384 c) = 2 √n > √n`, contradiction.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter SimpleGraph

namespace JSP000658

/-! ### Step 1: Double-counting edges across `m`-subsets -/

private lemma choose_two_mul_le {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Nat.choose n m * (m * (m - 1)) = n * (n - 1) * Nat.choose (n - 2) (m - 2) := by
  have h1 : Nat.choose n m * m = n * Nat.choose (n - 1) (m - 1) := by
    have := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at this
    linarith
  have h2 : Nat.choose (n - 1) (m - 1) * (m - 1) = (n - 1) * Nat.choose (n - 2) (m - 2) := by
    have := Nat.add_one_mul_choose_eq (n - 2) (m - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show m - 2 + 1 = m - 1 by omega] at this
    linarith
  calc Nat.choose n m * (m * (m - 1))
      = (Nat.choose n m * m) * (m - 1) := by ring
    _ = n * (Nat.choose (n - 1) (m - 1) * (m - 1)) := by rw [h1]; ring
    _ = n * (n - 1) * Nat.choose (n - 2) (m - 2) := by rw [h2]; ring

private lemma edgeFinset_induce_card_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : W → V) (hf : Function.Injective f)
    (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) :
    H.edgeFinset.card ≤ G.edgeFinset.card :=
  Finset.card_le_card_of_injOn (Sym2.map f)
    (fun e he => by
      induction e using Sym2.ind with | _ a b =>
      change s(f a, f b) ∈ G.edgeFinset
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj a b (SimpleGraph.mem_edgeFinset.mp he))
    (fun _ _ _ _ heq => Sym2.map.injective hf heq)

/-- If every `m`-subset of `V` induces at most `B` edges (with `2 ≤ m ≤ |V|`), then
`e(G) · m(m - 1) ≤ |V|(|V| - 1) · B`. -/
lemma edgeFinset_card_mul_le_of_subsets {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} {B : ℝ} (hm : 2 ≤ m) (hmn : m ≤ Fintype.card V)
    (hB : ∀ S : Finset V, S.card = m → ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ B) :
    (G.edgeFinset.card : ℝ) * (m * (m - 1) : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * B := by
  let subs := (Finset.univ : Finset V).powersetCard m
  have hcount : ∀ e ∈ G.edgeFinset,
      (subs.filter (fun S => ∀ v ∈ e, v ∈ S)).card = Nat.choose (Fintype.card V - 2) (m - 2) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he).ne
    let rest := (Finset.univ : Finset V) \ {a, b}
    have hrest_card : rest.card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hab]
    rw [← hrest_card, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ => S \ {a, b}) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hmem⟩
      have ha : a ∈ S := hmem a (by simp)
      have hb : b ∈ S := hmem b (by simp)
      have hpair : ({a, b} : Finset V) ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha
        · exact (Finset.mem_singleton.mp hx') ▸ hb
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hpair, (Finset.mem_powersetCard.mp hSp).2,
        Finset.card_pair hab]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : ({a, b} : Finset V) ⊆ S₁ := fun x hx => by
        rcases Finset.mem_insert.mp hx with hxa | hx'
        · exact hxa ▸ (Finset.mem_filter.mp hS₁).2 a (by simp)
        · exact (Finset.mem_singleton.mp hx') ▸ (Finset.mem_filter.mp hS₁).2 b (by simp)
      have h2 : ({a, b} : Finset V) ⊆ S₂ := fun x hx => by
        rcases Finset.mem_insert.mp hx with hxa | hx'
        · exact hxa ▸ (Finset.mem_filter.mp hS₂).2 a (by simp)
        · exact (Finset.mem_singleton.mp hx') ▸ (Finset.mem_filter.mp hS₂).2 b (by simp)
      ext x
      by_cases hx : x ∈ ({a, b} : Finset V)
      · exact ⟨fun _ => h2 hx, fun _ => h1 hx⟩
      · have := Finset.ext_iff.mp heq x
        simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at this
        exact this
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint ({a, b} : Finset V) T :=
        Finset.disjoint_left.mpr (fun x hx hTx => (Finset.mem_sdiff.mp (hTsub hTx)).2 hx)
      refine ⟨{a, b} ∪ T, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab, hTcard]; omega
        · intro v hv
          rw [Sym2.mem_iff] at hv
          exact Finset.mem_union_left _ (by rcases hv with rfl | rfl <;> simp)
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hnx⟩
          · exact absurd hx1 hnx
          · exact hx2
        · intro hx
          exact ⟨Or.inr hx, fun hxa => Finset.disjoint_left.mp hdisj hxa hx⟩
  have hdouble : G.edgeFinset.card * Nat.choose (Fintype.card V - 2) (m - 2) =
      ∑ S ∈ subs, (G.induce (S : Set V)).edgeFinset.card := by
    have hL : G.edgeFinset.card * Nat.choose (Fintype.card V - 2) (m - 2) =
        ∑ e ∈ G.edgeFinset, (subs.filter (fun S => ∀ v ∈ e, v ∈ S)).card := by
      rw [Finset.sum_congr rfl hcount, Finset.sum_const, smul_eq_mul]
    rw [hL]
    have h1 : ∀ e ∈ G.edgeFinset,
        (subs.filter (fun S => ∀ v ∈ e, v ∈ S)).card =
          ∑ S ∈ subs, if ∀ v ∈ e, v ∈ S then 1 else 0 := fun e _ => by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
    symm
    refine Finset.card_bij (fun e' _ => Sym2.map Subtype.val e') ?_ ?_ ?_
    · intro e' he'
      induction e' using Sym2.ind with | _ a b =>
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · change s(a.1, b.1) ∈ G.edgeFinset
        rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        exact he'
      · intro v hv
        change v ∈ s(a.1, b.1) at hv
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact Subtype.coe_prop _
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hmem⟩
      induction e using Sym2.ind with | _ a b =>
      refine ⟨s(⟨a, hmem a (by simp)⟩, ⟨b, hmem b (by simp)⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at heG ⊢
      exact heG
  have hsum_le : (∑ S ∈ subs, ((G.induce (S : Set V)).edgeFinset.card : ℝ)) ≤
      (Nat.choose (Fintype.card V) m : ℝ) * B := by
    calc ∑ S ∈ subs, ((G.induce (S : Set V)).edgeFinset.card : ℝ)
        ≤ ∑ _S ∈ subs, B := Finset.sum_le_sum (fun S hS =>
            hB S (Finset.mem_powersetCard.mp hS).2)
      _ = (subs.card : ℝ) * B := by simp
      _ = (Nat.choose (Fintype.card V) m : ℝ) * B := by
          simp [subs, Finset.card_powersetCard]
  have hpos_ch : (0 : ℝ) < (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 2 ≤ Fintype.card V - 2)
  have hdouble_r : (G.edgeFinset.card : ℝ) * (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) ≤
      (Nat.choose (Fintype.card V) m : ℝ) * B := by
    have : (G.edgeFinset.card : ℝ) * (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) =
        ∑ S ∈ subs, ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast hdouble
    linarith
  have hch_id : (Nat.choose (Fintype.card V) m : ℝ) * (m * (m - 1) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) := by
    have hnat := choose_two_mul_le hm hmn
    have hcast : (Nat.choose (Fintype.card V) m : ℝ) * ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) =
        (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) *
          (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_one] at hcast
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hdouble_r hm_nonneg
  have hmul' : (G.edgeFinset.card : ℝ) * (m * (m - 1) : ℝ) *
      (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * B *
        (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) := by
    calc (G.edgeFinset.card : ℝ) * (m * (m - 1) : ℝ) *
            (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ)
        = (G.edgeFinset.card : ℝ) * (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) *
            (m * (m - 1) : ℝ) := by ring
      _ ≤ (Nat.choose (Fintype.card V) m : ℝ) * B * (m * (m - 1) : ℝ) := hmul
      _ = ((Nat.choose (Fintype.card V) m : ℝ) * (m * (m - 1) : ℝ)) * B := by ring
      _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * B *
            (Nat.choose (Fintype.card V - 2) (m - 2) : ℝ) := by rw [hch_id]; ring
  exact le_of_mul_le_mul_right hmul' hpos_ch

/-! ### Step 4: Finite independent vertex sampling -/

/-- Exact finite binomial identity: for `A ⊆ Finset.univ`,
`∑ W ⊆ V, p^|W| (1-p)^{|V|-|W|} · 1_{A ⊆ W} = p^|A|`. -/
lemma sum_powerset_weight_subset {V : Type*} [Fintype V] (p : ℝ) (A : Finset V) :
    ∑ W ∈ (Finset.univ : Finset V).powerset,
      p ^ W.card * (1 - p) ^ (Fintype.card V - W.card) * (if A ⊆ W then (1 : ℝ) else 0) =
      p ^ A.card := by
  let rest := (Finset.univ : Finset V) \ A
  have hsum_eq :
      ∑ W ∈ (Finset.univ : Finset V).powerset,
        p ^ W.card * (1 - p) ^ (Fintype.card V - W.card) * (if A ⊆ W then (1 : ℝ) else 0) =
      ∑ T ∈ rest.powerset,
        p ^ A.card * (p ^ T.card * (1 - p) ^ (rest.card - T.card)) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun T _ => A ∪ T) ?_ ?_ ?_ ?_
    · intro T hT
      have hsub := Finset.mem_powerset.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : Disjoint A T₁ := Finset.disjoint_left.mpr
        (fun x hx hTx => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hTx)).2 hx)
      have h2 : Disjoint A T₂ := Finset.disjoint_left.mpr
        (fun x hx hTx => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hTx)).2 hx)
      ext x
      by_cases hx : x ∈ A
      · exact ⟨fun h => absurd h (Finset.disjoint_left.mp h1 hx),
               fun h => absurd h (Finset.disjoint_left.mp h2 hx)⟩
      · have := Finset.ext_iff.mp heq x
        simp only [Finset.mem_union, hx, false_or] at this
        exact this
    · intro W hW
      have hAW : A ⊆ W := (Finset.mem_filter.mp hW).2
      refine ⟨W \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl),
        Finset.union_sdiff_of_subset hAW⟩
    · intro T hT
      have hsub := Finset.mem_powerset.mp hT
      have hdisj : Disjoint A T := Finset.disjoint_left.mpr
        (fun x hx hTx => (Finset.mem_sdiff.mp (hsub hTx)).2 hx)
      have hrc : rest.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hTc : T.card ≤ rest.card := Finset.card_le_card hsub
      have huc : (A ∪ T).card = A.card + T.card := Finset.card_union_of_disjoint hdisj
      have hsub_eq : Fintype.card V - (A.card + T.card) = rest.card - T.card := by omega
      rw [huc, hsub_eq, pow_add]; ring
  rw [hsum_eq, ← Finset.mul_sum]
  have hbinom : ∀ (U : Finset V),
      ∑ T ∈ U.powerset, p ^ T.card * (1 - p) ^ (U.card - T.card) = 1 := by
    intro U
    induction U using Finset.cons_induction with
    | empty => simp
    | @cons a s ha ih =>
      rw [show Finset.cons a s ha = insert a s by simp, Finset.sum_powerset_insert ha]
      have h1 : ∑ T ∈ s.powerset, p ^ T.card * (1 - p) ^ ((insert a s).card - T.card) =
          (1 - p) * ∑ T ∈ s.powerset, p ^ T.card * (1 - p) ^ (s.card - T.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hle : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [Finset.card_insert_of_notMem ha, show s.card + 1 - T.card = (s.card - T.card) + 1 by omega,
          pow_succ]; ring
      have h2 : ∑ T ∈ s.powerset,
          p ^ (insert a T).card * (1 - p) ^ ((insert a s).card - (insert a T).card) =
          p * ∑ T ∈ s.powerset, p ^ T.card * (1 - p) ^ (s.card - T.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hnot : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem ha,
          Nat.add_sub_add_right, pow_succ]; ring
      rw [h1, h2, ih]
      ring
  rw [hbinom rest, mul_one]

/-- Triangle finsets of a graph: 3-element cliques. -/
private noncomputable def triangles {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard 3 |>.filter (fun t => G.IsClique (t : Set V))

private lemma mem_triangles_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (t : Finset V) :
    t ∈ triangles G ↔ t.card = 3 ∧ G.IsClique (t : Set V) := by
  simp [triangles, Finset.mem_powersetCard]

private lemma card_triangles_bound_of_subset_edges {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ : Finset (Fin n)) {m : ℕ} {B Δ : ℝ}
    (hm2 : 2 ≤ m) (hB_nn : 0 ≤ B) (hn_pos : 0 < (n : ℝ)) (hsqrt_pos : 0 < √(n : ℝ))
    (hΔ_ge_sqrt : √(n : ℝ) ≤ Δ) (hmm1 : (n : ℝ) / 2 ≤ (m : ℝ) * ((m : ℝ) - 1))
    (hS_bound : ∀ S : Finset (Fin n), S.card ≤ m →
      ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ B)
    (hdeg : ∀ v : V₁, ((G.induce (V₁ : Set (Fin n))).degree v : ℝ) ≤ Δ) :
    ((triangles (G.induce (V₁ : Set (Fin n)))).card : ℝ) ≤
      (n : ℝ) * (2 * Δ ^ 2 / (n : ℝ) * B) := by
  let G₁ : SimpleGraph V₁ := G.induce (V₁ : Set (Fin n))
  have hnbhd : ∀ v : V₁,
      ((G₁.induce (G₁.neighborFinset v : Set V₁)).edgeFinset.card : ℝ) ≤
        2 * Δ ^ 2 / (n : ℝ) * B := by
    intro v
    let Nv : Finset V₁ := G₁.neighborFinset v
    have hNv_card : (Nv.card : ℝ) = (G₁.degree v : ℝ) := by
      exact_mod_cast SimpleGraph.card_neighborFinset_eq_degree G₁ v
    have hNv_le_Δ : (Nv.card : ℝ) ≤ Δ := hNv_card.symm ▸ hdeg v
    by_cases hsmall : Nv.card ≤ m
    · have himg_card : (Nv.image Subtype.val).card ≤ m := Finset.card_image_le.trans hsmall
      have hsub_e : (G₁.induce (Nv : Set V₁)).edgeFinset.card ≤
          (G.induce ((Nv.image Subtype.val) : Set (Fin n))).edgeFinset.card :=
        edgeFinset_induce_card_le _ _
          (fun x : Nv => ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩)
          (fun x y h => by
            have hv : x.1.1 = y.1.1 := congrArg (Subtype.val : ↥(Nv.image Subtype.val) → Fin n) h
            exact Subtype.ext (Subtype.ext hv))
          (fun _ _ h => h)
      have hsub_e_r : ((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ) ≤
          ((G.induce ((Nv.image Subtype.val) : Set (Fin n))).edgeFinset.card : ℝ) := by
        exact_mod_cast hsub_e
      have h1 : ((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ) ≤ B :=
        hsub_e_r.trans (hS_bound _ himg_card)
      have hfac : 1 ≤ 2 * Δ ^ 2 / (n : ℝ) := by
        rw [one_le_div hn_pos]
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        nlinarith only [hΔ_ge_sqrt, hsq, hsqrt_pos]
      calc ((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ)
          ≤ B := h1
        _ = 1 * B := by ring
        _ ≤ 2 * Δ ^ 2 / (n : ℝ) * B := mul_le_mul_of_nonneg_right hfac hB_nn
    · push Not at hsmall
      have hNv_fcard : Fintype.card ↥(Nv : Set V₁) = Nv.card := by convert Fintype.card_coe Nv
      have havg := edgeFinset_card_mul_le_of_subsets (G₁.induce (Nv : Set V₁))
        (m := m) (B := B) hm2 (by rw [hNv_fcard]; omega)
        (fun T hT => by
          let img : Finset (Fin n) := T.image (fun x => x.1.1)
          have hcard_img : img.card = m := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Subtype.ext h)), hT]
          have hsub_e : ((G₁.induce (Nv : Set V₁)).induce (T : Set Nv)).edgeFinset.card ≤
              (G.induce (img : Set (Fin n))).edgeFinset.card :=
            edgeFinset_induce_card_le _ _
              (fun x : T => ⟨x.1.1.1, Finset.mem_image_of_mem _ x.2⟩)
              (fun x y h => by
                have hv : x.1.1.1 = y.1.1.1 := congrArg (Subtype.val : ↥img → Fin n) h
                exact Subtype.ext (Subtype.ext (Subtype.ext hv)))
              (fun _ _ h => h)
          have hsub_e_r : (((G₁.induce (Nv : Set V₁)).induce (T : Set Nv)).edgeFinset.card : ℝ) ≤
              ((G.induce (img : Set (Fin n))).edgeFinset.card : ℝ) := by
            exact_mod_cast hsub_e
          exact hsub_e_r.trans (hS_bound img hcard_img.le))
      rw [hNv_fcard] at havg
      have h1 : ((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ) * ((n : ℝ) / 2) ≤
          ((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hmm1 (by positivity)
      have h2 : (Nv.card : ℝ) * ((Nv.card : ℝ) - 1) ≤ Δ ^ 2 := by
        nlinarith only [hNv_le_Δ, show (0 : ℝ) ≤ (Nv.card : ℝ) by positivity]
      have h3 : (Nv.card : ℝ) * ((Nv.card : ℝ) - 1) * B ≤ Δ ^ 2 * B :=
        mul_le_mul_of_nonneg_right h2 hB_nn
      rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
      calc ((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ) * (n : ℝ)
          = 2 * (((G₁.induce (Nv : Set V₁)).edgeFinset.card : ℝ) * ((n : ℝ) / 2)) := by ring
        _ ≤ 2 * (Δ ^ 2 * B) := mul_le_mul_of_nonneg_left (h1.trans (havg.trans h3)) (by norm_num)
        _ = 2 * Δ ^ 2 * B := by ring
  have h1 : ((triangles G₁).card : ℝ) ≤
      ∑ v : V₁, ((G₁.induce (G₁.neighborFinset v : Set V₁)).edgeFinset.card : ℝ) := by
    -- avoid instance mismatch in `card_triangles_le_sum_nbhd'`
    have hnat : (triangles G₁).card ≤
        ∑ v : V₁, (G₁.induce (G₁.neighborFinset v : Set V₁)).edgeFinset.card := by
      let P : Finset ((v : V₁) × Sym2 (G₁.neighborFinset v : Set V₁)) :=
        Finset.univ.sigma (fun v => (G₁.induce (G₁.neighborFinset v : Set V₁)).edgeFinset)
      have hP_card : P.card =
          ∑ v : V₁, (G₁.induce (G₁.neighborFinset v : Set V₁)).edgeFinset.card :=
        Finset.card_sigma _ _
      rw [← hP_card]
      have hsurj : triangles G₁ ⊆ P.image (fun p =>
          Sym2.lift ⟨fun a b => ({p.1, a.1, b.1} : Finset V₁),
            fun a b => by ext x; simp; tauto⟩ p.2) := by
        intro t ht
        rcases (mem_triangles_iff G₁ t).mp ht with ⟨ht3, hcl⟩
        rcases Finset.card_eq_three.mp ht3 with ⟨v, a, b, hva, hvb, hab, rfl⟩
        have hcl_va : G₁.Adj v a := hcl (by simp) (by simp) hva
        have hcl_vb : G₁.Adj v b := hcl (by simp) (by simp) hvb
        have hcl_ab : G₁.Adj a b := hcl (by simp) (by simp) hab
        refine Finset.mem_image.mpr
          ⟨⟨v, s(⟨a, (G₁.mem_neighborFinset _ _).mpr hcl_va⟩,
                 ⟨b, (G₁.mem_neighborFinset _ _).mpr hcl_vb⟩)⟩, ?_, by simp⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ v, SimpleGraph.mem_edgeFinset.mpr hcl_ab⟩
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    exact_mod_cast hnat
  have h2 : ∑ v : V₁, ((G₁.induce (G₁.neighborFinset v : Set V₁)).edgeFinset.card : ℝ) ≤
      ∑ _v : V₁, (2 * Δ ^ 2 / (n : ℝ) * B) :=
    Finset.sum_le_sum (fun v _ => hnbhd v)
  have h3 : (∑ _v : V₁, (2 * Δ ^ 2 / (n : ℝ) * B)) = (V₁.card : ℝ) * (2 * Δ ^ 2 / (n : ℝ) * B) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
  have hn₁_le : (V₁.card : ℝ) ≤ (n : ℝ) := by
    have h : V₁.card ≤ n := (Finset.card_le_card (Finset.subset_univ V₁)).trans (by simp)
    exact_mod_cast h
  have h4 := mul_le_mul_of_nonneg_right hn₁_le (by positivity : 0 ≤ 2 * Δ ^ 2 / (n : ℝ) * B)
  exact h1.trans (h2.trans (h3.symm ▸ h4))

/-- Clean double-counting bound for triangles without any `Classical.choose` clutter. -/
private lemma card_triangles_le_sum_nbhd' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (triangles G).card ≤ ∑ v : V, (G.induce (G.neighborFinset v : Set V)).edgeFinset.card := by
  let P : Finset ((v : V) × Sym2 (G.neighborFinset v : Set V)) :=
    Finset.univ.sigma (fun v => (G.induce (G.neighborFinset v : Set V)).edgeFinset)
  have hP_card : P.card = ∑ v : V, (G.induce (G.neighborFinset v : Set V)).edgeFinset.card :=
    Finset.card_sigma _ _
  rw [← hP_card]
  have hsurj : triangles G ⊆ P.image (fun p =>
      Sym2.lift ⟨fun a b => ({p.1, a.1, b.1} : Finset V),
        fun a b => by ext x; simp; tauto⟩ p.2) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht3, hcl⟩
    rcases Finset.card_eq_three.mp (Finset.mem_powersetCard.mp ht3).2 with ⟨v, a, b, hva, hvb, hab, rfl⟩
    have hcl_va : G.Adj v a := hcl (by simp) (by simp) hva
    have hcl_vb : G.Adj v b := hcl (by simp) (by simp) hvb
    have hcl_ab : G.Adj a b := hcl (by simp) (by simp) hab
    refine Finset.mem_image.mpr
      ⟨⟨v, s(⟨a, (G.mem_neighborFinset _ _).mpr hcl_va⟩,
             ⟨b, (G.mem_neighborFinset _ _).mpr hcl_vb⟩)⟩, ?_, by simp⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ v, SimpleGraph.mem_edgeFinset.mpr hcl_ab⟩
  exact (Finset.card_le_card hsurj).trans Finset.card_image_le

/-- Random vertex sampling + triangle deletion: given `p ∈ (0, 1]`, `K > 0`, and
a positive expectation lower bound on `(|W| - |T(G[W])|) - |E(G[W])| / K`, there
exists a vertex subset `S ⊆ V` inducing a triangle-free subgraph with `|S| ≥ lower`
and `e(G[S]) ≤ K · |S|`. -/
private lemma exists_triangle_free_of_sample {V : Type*} [Fintype V] (G : SimpleGraph V)
    {p K lower : ℝ} (hp_pos : 0 < p) (hp_le1 : p ≤ 1) (hK_pos : 0 < K) (hlow_pos : 0 < lower)
    (hEY : lower ≤ p * (Fintype.card V : ℝ) - p ^ 3 * ((triangles G).card : ℝ) -
        p ^ 2 * (G.edgeFinset.card : ℝ) / K) :
    ∃ S : Finset V,
      (G.induce (S : Set V)).CliqueFree 3 ∧
      lower ≤ (S.card : ℝ) ∧
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ K * (S.card : ℝ) := by
  let wt : Finset V → ℝ := fun W => p ^ W.card * (1 - p) ^ (Fintype.card V - W.card)
  have hwt_nn : ∀ W, 0 ≤ wt W := fun W =>
    mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg (sub_nonneg.mpr hp_le1) _)
  have hwt_sum : ∑ W ∈ (Finset.univ : Finset V).powerset, wt W = 1 := by
    have h := sum_powerset_weight_subset (V := V) p ∅
    simpa [wt] using h
  have hsub_wt : ∀ (A : Finset V) [DecidablePred (fun W : Finset V => A ⊆ W)],
      ∑ W ∈ (Finset.univ : Finset V).powerset,
        wt W * (if A ⊆ W then (1 : ℝ) else 0) = p ^ A.card := fun A _ => by
    have h := sum_powerset_weight_subset (V := V) p A
    refine (Finset.sum_congr rfl (fun W _ => ?_)).trans h
    by_cases hAW : A ⊆ W <;> simp [wt, hAW]
  have hE_W : ∑ W ∈ (Finset.univ : Finset V).powerset, wt W * (W.card : ℝ) =
      p * (Fintype.card V : ℝ) := by
    have hrew : ∀ W : Finset V, (W.card : ℝ) =
        ∑ v : V, if ({v} : Finset V) ⊆ W then (1 : ℝ) else 0 := fun W => by
      rw [Finset.sum_boole]
      norm_cast
      have hf : (Finset.univ.filter (fun v : V => ({v} : Finset V) ⊆ W)) = W := by
        ext v; simp
      rw [hf]
    simp_rw [hrew, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : V, ∑ W ∈ (Finset.univ : Finset V).powerset,
            wt W * (if ({v} : Finset V) ⊆ W then (1 : ℝ) else 0)
        = ∑ v : V, p ^ ({v} : Finset V).card :=
          Finset.sum_congr rfl (fun v _ => hsub_wt {v})
      _ = ∑ _v : V, p := by simp
      _ = p * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hE_edge : ∑ W ∈ (Finset.univ : Finset V).powerset,
      wt W * ((G.induce (W : Set V)).edgeFinset.card : ℝ) =
      p ^ 2 * (G.edgeFinset.card : ℝ) := by
    have hrew : ∀ W : Finset V, ((G.induce (W : Set V)).edgeFinset.card : ℝ) =
        ∑ e ∈ G.edgeFinset, if e.toFinset ⊆ W then (1 : ℝ) else 0 := fun W => by
      rw [Finset.sum_boole]
      norm_cast
      refine Finset.card_bij (fun e' _ => Sym2.map Subtype.val e') ?_ ?_ ?_
      · intro e' he'
        induction e' using Sym2.ind with | _ a b =>
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · change s(a.1, b.1) ∈ G.edgeFinset
          rw [SimpleGraph.mem_edgeFinset] at he' ⊢
          exact he'
        · intro x hx
          change x ∈ (s(a.1, b.1) : Sym2 V).toFinset at hx
          rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> exact Subtype.coe_prop _
      · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hsub⟩
        induction e using Sym2.ind with | _ a b =>
        refine ⟨s(⟨a, hsub (by simp)⟩, ⟨b, hsub (by simp)⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at heG ⊢
        exact heG
    simp_rw [hrew, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ e ∈ G.edgeFinset, e.toFinset.card = 2 := fun e he => by
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he).ne
      simpa [Sym2.toFinset_mk_eq] using Finset.card_pair hab
    calc ∑ e ∈ G.edgeFinset, ∑ W ∈ (Finset.univ : Finset V).powerset,
            wt W * (if e.toFinset ⊆ W then (1 : ℝ) else 0)
        = ∑ e ∈ G.edgeFinset, p ^ e.toFinset.card :=
          Finset.sum_congr rfl (fun e _ => hsub_wt e.toFinset)
      _ = ∑ _e ∈ G.edgeFinset, p ^ 2 := Finset.sum_congr rfl (fun e he => by rw [h2 e he])
      _ = p ^ 2 * (G.edgeFinset.card : ℝ) := by simp [mul_comm]
  have hE_tri : ∑ W ∈ (Finset.univ : Finset V).powerset,
      wt W * ((triangles (G.induce (W : Set V))).card : ℝ) =
      p ^ 3 * ((triangles G).card : ℝ) := by
    have hrew : ∀ W : Finset V, ((triangles (G.induce (W : Set V))).card : ℝ) =
        ∑ t ∈ triangles G, if t ⊆ W then (1 : ℝ) else 0 := fun W => by
      rw [Finset.sum_boole]
      norm_cast
      refine Finset.card_bij (fun t' _ => t'.image Subtype.val) ?_ ?_ ?_
      · intro t' ht'
        rcases (mem_triangles_iff _ t').mp ht' with ⟨ht3, hcl⟩
        refine Finset.mem_filter.mpr ⟨(mem_triangles_iff G _).mpr
          ⟨by rw [Finset.card_image_of_injective _ Subtype.val_injective, ht3], ?_⟩, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
          exact hcl ha hb (fun h => hxy (congrArg (Subtype.val : W → V) h))
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
      · intro t₁ _ t₂ _ heq
        ext x
        have := Finset.ext_iff.mp heq x.1
        simp only [Finset.mem_image, Subtype.val_inj, exists_eq_right] at this
        exact this
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htG, hsub⟩
        rcases (mem_triangles_iff G t).mp htG with ⟨ht3, hcl⟩
        let t' : Finset W := W.attach.filter (fun x => x.1 ∈ t)
        have himg : t'.image Subtype.val = t := by
          ext x; simp only [t', Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
        refine ⟨t', (mem_triangles_iff _ t').mpr ⟨?_, ?_⟩, himg⟩
        · rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, ht3]
        · intro a ha b hb hab
          exact hcl (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (fun h => hab (Subtype.ext h))
    simp_rw [hrew, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ t ∈ triangles G, ∑ W ∈ (Finset.univ : Finset V).powerset,
            wt W * (if t ⊆ W then (1 : ℝ) else 0)
        = ∑ t ∈ triangles G, p ^ t.card :=
          Finset.sum_congr rfl (fun t _ => hsub_wt t)
      _ = ∑ _t ∈ triangles G, p ^ 3 := Finset.sum_congr rfl (fun t ht => by
          rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2])
      _ = p ^ 3 * ((triangles G).card : ℝ) := by simp [mul_comm]
  let Y : Finset V → ℝ := fun W =>
    ((W.card : ℝ) - ((triangles (G.induce (W : Set V))).card : ℝ)) -
      ((G.induce (W : Set V)).edgeFinset.card : ℝ) / K
  have hEY_sum : lower ≤ ∑ W ∈ (Finset.univ : Finset V).powerset, wt W * Y W := by
    have heq : ∑ W ∈ (Finset.univ : Finset V).powerset, wt W * Y W =
        p * (Fintype.card V : ℝ) - p ^ 3 * ((triangles G).card : ℝ) -
          p ^ 2 * (G.edgeFinset.card : ℝ) / K := by
      simp_rw [Y, mul_sub, Finset.sum_sub_distrib, ← hE_W, ← hE_tri]
      congr 1
      have : ∀ W, wt W * (((G.induce (W : Set V)).edgeFinset.card : ℝ) / K) =
          (wt W * ((G.induce (W : Set V)).edgeFinset.card : ℝ)) / K := fun _ => by ring
      simp_rw [this, ← Finset.sum_div, hE_edge]
    rw [heq]; exact hEY
  obtain ⟨W, _, hYW⟩ : ∃ W ∈ (Finset.univ : Finset V).powerset, lower ≤ Y W := by
    by_contra hall; push Not at hall
    have hex_pos : ∃ W ∈ (Finset.univ : Finset V).powerset, 0 < wt W := by
      by_contra hno_pos; push Not at hno_pos
      have h0 : ∑ W ∈ (Finset.univ : Finset V).powerset, wt W ≤ 0 :=
        Finset.sum_nonpos (fun W hW => hno_pos W hW)
      linarith only [hwt_sum, h0]
    rcases hex_pos with ⟨W₀, hW₀, hwt₀⟩
    have hlt : ∑ W ∈ (Finset.univ : Finset V).powerset, wt W * Y W <
        ∑ W ∈ (Finset.univ : Finset V).powerset, wt W * lower :=
      Finset.sum_lt_sum (fun W hW => mul_le_mul_of_nonneg_left (hall W hW).le (hwt_nn W))
        ⟨W₀, hW₀, mul_lt_mul_of_pos_left (hall W₀ hW₀) hwt₀⟩
    rw [← Finset.sum_mul, hwt_sum, one_mul] at hlt
    linarith only [hlt, hEY_sum]
  let GW := G.induce (W : Set V)
  have hW_ne : W.Nonempty := by
    have hpos : (0 : ℝ) < (W.card : ℝ) := by
      dsimp only [Y] at hYW
      have h1 : 0 ≤ ((triangles GW).card : ℝ) := by positivity
      have h2 : 0 ≤ (GW.edgeFinset.card : ℝ) / K := by positivity
      linarith only [hYW, h1, h2, hlow_pos]
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  let pickDel : Finset W → V := fun t => if h : t.Nonempty then (h.choose).1 else hW_ne.choose
  let del : Finset V := (triangles GW).image pickDel
  let S : Finset V := W \ del
  refine ⟨S, ?_, ?_, ?_⟩
  · intro t ht
    let tW' : Finset W := t.attach.image (fun x => ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩)
    have htW_card : tW'.card = 3 := by
      have hinj : Function.Injective
          (fun x : {x // x ∈ t} => (⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ : W)) :=
        fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : W → V) h))
      change (t.attach.image _).card = 3
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, ht.2]
    have htW_tri : tW' ∈ triangles GW := by
      refine (mem_triangles_iff GW tW').mpr ⟨htW_card, ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact ht.1 a.2 b.2 (fun h => hxy (Subtype.ext (congrArg (Subtype.val : ↥(S : Set V) → V) h)))
    have htW_ne : tW'.Nonempty := Finset.card_pos.mp (by omega)
    have hdel_mem : pickDel tW' ∈ del := Finset.mem_image_of_mem pickDel htW_tri
    have hpick_in : htW_ne.choose ∈ tW' := htW_ne.choose_spec
    rcases Finset.mem_image.mp hpick_in with ⟨a, _, ha_eq⟩
    have hval_eq : pickDel tW' = a.1.1 := by
      dsimp only [pickDel]; rw [dite_eq_left htW_ne]
      exact (congrArg (Subtype.val : W → V) ha_eq).symm
    have hnot : a.1.1 ∉ del := (Finset.mem_sdiff.mp a.1.2).2
    exact hnot (hval_eq ▸ hdel_mem)
  · have hdel_le : del.card ≤ (triangles GW).card := Finset.card_image_le
    have hS_sub : (W.card : ℝ) - ((triangles GW).card : ℝ) ≤ (S.card : ℝ) := by
      have hinter : (W ∩ del).card ≤ del.card := Finset.card_le_card Finset.inter_subset_right
      have hSc : S.card = W.card - (W ∩ del).card := by
        rw [show S = W \ (W ∩ del) by ext x; simp [S],
          Finset.card_sdiff_of_subset Finset.inter_subset_left]
      rw [hSc, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
      have h1 : ((W ∩ del).card : ℝ) ≤ ((triangles GW).card : ℝ) := by
        exact_mod_cast hinter.trans hdel_le
      linarith only [h1]
    have hm'_ge : lower ≤ (W.card : ℝ) - ((triangles GW).card : ℝ) := by
      dsimp only [Y] at hYW
      have h2 : 0 ≤ (GW.edgeFinset.card : ℝ) / K := by positivity
      linarith only [hYW, h2]
    exact hm'_ge.trans hS_sub
  · have hsub_e : (G.induce (S : Set V)).edgeFinset.card ≤ GW.edgeFinset.card :=
      edgeFinset_induce_card_le GW (G.induce (S : Set V))
        (fun x : S => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → V) h))
        (fun _ _ h => h)
    have hGW_le : (GW.edgeFinset.card : ℝ) ≤ K * ((W.card : ℝ) - ((triangles GW).card : ℝ)) := by
      dsimp only [Y] at hYW
      have hdiv : (GW.edgeFinset.card : ℝ) / K ≤ (W.card : ℝ) - ((triangles GW).card : ℝ) := by
        linarith only [hYW, hlow_pos]
      rwa [div_le_iff₀ hK_pos, mul_comm] at hdiv
    have hS_ge : (W.card : ℝ) - ((triangles GW).card : ℝ) ≤ (S.card : ℝ) := by
      have hinter : (W ∩ del).card ≤ del.card := Finset.card_le_card Finset.inter_subset_right
      have hSc : S.card = W.card - (W ∩ del).card := by
        rw [show S = W \ (W ∩ del) by ext x; simp [S],
          Finset.card_sdiff_of_subset Finset.inter_subset_left]
      rw [hSc, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
      have h1 : ((W ∩ del).card : ℝ) ≤ ((triangles GW).card : ℝ) := by
        exact_mod_cast hinter.trans Finset.card_image_le
      linarith only [h1]
    have hsub_r : ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (GW.edgeFinset.card : ℝ) := by
      exact_mod_cast hsub_e
    exact hsub_r.trans (hGW_le.trans (mul_le_mul_of_nonneg_left hS_ge hK_pos.le))

/-! ### Main theorem: Erdős Problem #801 -/

/-- Explicit unconditional proof of Erdős Problem #801 (`c = 1 / 32768`). -/
theorem erdos_801_proof : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (G.indepNum : ℝ) ≤ √n →
      ∃ S : Finset (Fin n), (S.card : ℝ) ≤ √n ∧
        c * √n * Real.log n ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard := by
  let c : ℝ := 1 / 32768
  have hc_pos : 0 < c := by positivity
  -- Threshold: log n large enough for every elementary inequality below
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_o : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) + 1 - Real.log (128 * c) ≤ Real.log (n : ℝ) / 8 := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).def (by norm_num : (0 : ℝ) < 1 / 16)
    have h2 : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 16 := by
      filter_upwards [hlog_inf.eventually h1, hlog_inf.eventually_ge_atTop 1] with n hn hge1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1), Real.rpow_one,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hn
      linarith
    have hconst : ∀ᶠ n : ℕ in atTop, 1 - Real.log (128 * c) ≤ Real.log (n : ℝ) / 16 := by
      filter_upwards [hlog_inf.eventually_ge_atTop (16 * (1 - Real.log (128 * c)))] with n hn
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]; linarith
    filter_upwards [h2, hconst] with n h2n hcn
    linarith
  have hD_ge3 : ∀ᶠ n : ℕ in atTop,
      3 ≤ 128 * c * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (n : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).def
      (by positivity : (0 : ℝ) < 128 * c / 3)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 2] with n hn h2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
    have hrp_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_pos.le, Real.norm_eq_abs, abs_of_nonneg hrp_pos.le] at hn
    rw [le_div_iff₀ hlog_pos]
    linarith
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (1 / (8 * c)) (max (1024 * c ^ 3) 4) ≤ Real.log (n : ℝ) :=
    hlog_inf.eventually_ge_atTop _
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 36, hlog_big, hloglog_o, hD_ge3] with n hn36 hlogB hll hD3
  intro G hindep
  by_contra hno
  push Not at hno
  have hS_bound : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ √n →
      ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ c * √n * Real.log n := by
    intro S hS
    have hlt := hno S hS
    have hnc : (G.induce (S : Set (Fin n))).edgeSet.ncard =
        (G.induce (S : Set (Fin n))).edgeFinset.card := by
      rw [← Set.ncard_coe_finset (G.induce (S : Set (Fin n))).edgeFinset]
      congr 1; ext e; simp
    rw [hnc] at hlt
    exact hlt.le
  -- Basic numeric facts on n, m = ⌊√n⌋, log n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_ge_c : 1 / (8 * c) ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlogB
  have hlog_ge_tri : 1024 * c ^ 3 ≤ Real.log (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogB
  have hlog_ge4 : 4 ≤ Real.log (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogB
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let m : ℕ := Nat.sqrt n
  have hm6 : 6 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_le_sqrt : (m : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hm_gt : √(n : ℝ) - 1 < (m : ℝ) := by
    have h : (n : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have := Nat.lt_succ_sqrt n; rw [← sq] at this; exact_mod_cast this
    have : √(n : ℝ) < ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_lt' (by positivity) |>.mpr h
    push_cast at this; linarith
  have hmm1 : (n : ℝ) / 2 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hsqrt6 : (6 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 6 ^ 2 ≤ n))
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hm_le_n : m ≤ n := by
    have : m * m ≤ n := Nat.sqrt_le n
    nlinarith
  -- Step 1: Bound e(G) ≤ 2c · n^{3/2} log n
  have heG : (G.edgeFinset.card : ℝ) ≤ 2 * c * (n : ℝ) * √(n : ℝ) * Real.log (n : ℝ) := by
    have havg := edgeFinset_card_mul_le_of_subsets G (m := m) (B := c * √(n : ℝ) * Real.log (n : ℝ))
      (by omega) (by simpa using hm_le_n) (fun S hS => hS_bound S (by rwa [hS]))
    simp only [Fintype.card_fin] at havg
    have h1 : (G.edgeFinset.card : ℝ) * ((n : ℝ) / 2) ≤
        (G.edgeFinset.card : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hmm1 (by positivity)
    have h2 : (n : ℝ) * ((n : ℝ) - 1) * (c * √(n : ℝ) * Real.log (n : ℝ)) ≤
        (n : ℝ) * (n : ℝ) * (c * √(n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith
  -- Step 2: Delete vertices of degree > Δ = 8c · √n log n
  let Δ : ℝ := 8 * c * √(n : ℝ) * Real.log (n : ℝ)
  have hΔ_ge_sqrt : √(n : ℝ) ≤ Δ := by
    have : 1 ≤ 8 * c * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_ge_c (by positivity : 0 ≤ 8 * c)
      field_simp [hc_pos.ne'] at this; linarith
    dsimp only [Δ]; nlinarith
  have hΔ_pos : 0 < Δ := hsqrt_pos.trans_le hΔ_ge_sqrt
  let V₁ : Finset (Fin n) := Finset.univ.filter (fun v => (G.degree v : ℝ) ≤ Δ)
  let bad : Finset (Fin n) := Finset.univ.filter (fun v => Δ < (G.degree v : ℝ))
  have hbad_le : (bad.card : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : (bad.card : ℝ) * Δ ≤ ∑ v ∈ bad, (G.degree v : ℝ) := by
      calc (bad.card : ℝ) * Δ = ∑ _v ∈ bad, Δ := by simp
        _ ≤ ∑ v ∈ bad, (G.degree v : ℝ) :=
            Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.le)
    have h2 : ∑ v ∈ bad, (G.degree v : ℝ) ≤ ∑ v : Fin n, (G.degree v : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    have hhs : ∑ v : Fin n, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h3 : 2 * (G.edgeFinset.card : ℝ) ≤ ((n : ℝ) / 2) * Δ := by
      have hΔ_rw : ((n : ℝ) / 2) * Δ = 2 * (2 * c * (n : ℝ) * √(n : ℝ) * Real.log (n : ℝ)) := by
        dsimp only [Δ]; ring
      linarith [heG, hΔ_rw]
    nlinarith only [h1, h2, hhs, h3, hΔ_pos]
  let n₁ : ℝ := (V₁.card : ℝ)
  have hn₁_ge : (n : ℝ) / 2 ≤ n₁ := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v => (G.degree v : ℝ) ≤ Δ)
    have hnot : (Finset.univ : Finset (Fin n)).filter (fun v => ¬ (G.degree v : ℝ) ≤ Δ) = bad := by
      ext v; simp [bad, not_le]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hsum
    have hsum_r : n₁ + (bad.card : ℝ) = (n : ℝ) := by
      dsimp only [n₁, V₁]; exact_mod_cast hsum
    linarith
  have hn₁_le : n₁ ≤ (n : ℝ) := by
    have h : V₁.card ≤ n := (Finset.card_le_card (Finset.subset_univ V₁)).trans (by simp)
    dsimp only [n₁]; exact_mod_cast h
  have hn₁_pos : 0 < n₁ := by linarith
  let G₁ : SimpleGraph V₁ := G.induce (V₁ : Set (Fin n))
  have hdeg_G₁ : ∀ v : V₁, (G₁.degree v : ℝ) ≤ Δ := by
    intro v
    have h1 : G₁.degree v ≤ G.degree v.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun x hx => by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx)
        (fun _ _ _ _ h => Subtype.ext h)
    exact (by exact_mod_cast h1 : (G₁.degree v : ℝ) ≤ (G.degree v.1 : ℝ)).trans
      (Finset.mem_filter.mp v.2).2
  have heG₁ : (G₁.edgeFinset.card : ℝ) ≤ n₁ * Δ / 2 := by
    have hhs : ∑ v : V₁, (G₁.degree v : ℝ) = 2 * (G₁.edgeFinset.card : ℝ) := by
      exact_mod_cast G₁.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : V₁, (G₁.degree v : ℝ) ≤ n₁ * Δ := by
      calc ∑ v : V₁, (G₁.degree v : ℝ)
          ≤ ∑ _v : V₁, Δ := Finset.sum_le_sum (fun v _ => hdeg_G₁ v)
        _ = (Fintype.card V₁ : ℝ) * Δ := by simp
        _ = n₁ * Δ := by rw [Fintype.card_coe]
    linarith
  -- Step 3: Bound triangles in G₁ by 128 c³ n^{3/2} (log n)³
  have hT_bound : ((triangles G₁).card : ℝ) ≤
      128 * c ^ 3 * (n : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
    have hraw := card_triangles_bound_of_subset_edges G V₁ (m := m)
      (B := c * √(n : ℝ) * Real.log (n : ℝ)) (Δ := Δ)
      (by omega) (by positivity) hn_pos hsqrt_pos hΔ_ge_sqrt hmm1
      (fun S hS => hS_bound S ((by exact_mod_cast hS : (S.card : ℝ) ≤ m).trans hm_le_sqrt))
      hdeg_G₁
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hrhs_eq : (n : ℝ) * (2 * Δ ^ 2 / (n : ℝ) * (c * √(n : ℝ) * Real.log (n : ℝ))) =
        128 * c ^ 3 * (n : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
      dsimp only [Δ]; field_simp [hn_pos.ne']; nlinarith only [hsq]
    exact hraw.trans_eq hrhs_eq
  -- Step 4 & 5: Random sampling with p = n^{-1/4} (log n)^{-2} + triangle deletion
  let p : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) / (Real.log (n : ℝ)) ^ 2
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    have h1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h2 : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_ge4]
    exact div_le_one_of_le₀ (h1.trans h2) (by positivity)
  let K : ℝ := 64 * c * p * √(n : ℝ) * Real.log (n : ℝ)
  have hK_pos : 0 < K := by positivity
  have hE_tri_le : p ^ 3 * ((triangles G₁).card : ℝ) ≤ (1 / 4 : ℝ) * p * n₁ := by
    have hp2_sqrt : p ^ 2 * √(n : ℝ) = 1 / (Real.log (n : ℝ)) ^ 4 := by
      rw [Real.sqrt_eq_rpow (n : ℝ)]
      dsimp only [p]
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2,
        ← Real.rpow_mul hn_pos.le, div_mul_eq_mul_div, ← Real.rpow_add hn_pos]
      norm_num
      ring
    have hlog4 : p ^ 2 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 3 = 1 / Real.log (n : ℝ) := by
      rw [hp2_sqrt]; field_simp [hlog_pos.ne']
    have hcoef : 256 * c ^ 3 / Real.log (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge_tri (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have heq : (1 / 4 : ℝ) * (1024 * c ^ 3) = 256 * c ^ 3 := by ring
      linarith only [hmul, heq]
    calc p ^ 3 * ((triangles G₁).card : ℝ)
        ≤ p ^ 3 * (128 * c ^ 3 * (n : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hT_bound (by positivity)
      _ = p * (n : ℝ) * (128 * c ^ 3 * (p ^ 2 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 3)) := by ring
      _ = p * (n : ℝ) * (128 * c ^ 3 / Real.log (n : ℝ)) := by rw [hlog4]; ring
      _ ≤ p * (2 * n₁) * (128 * c ^ 3 / Real.log (n : ℝ)) := by
          gcongr; linarith only [hn₁_ge]
      _ = p * n₁ * (256 * c ^ 3 / Real.log (n : ℝ)) := by ring
      _ ≤ p * n₁ * (1 / 4) := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = (1 / 4 : ℝ) * p * n₁ := by ring
  have hE_edge_le : p ^ 2 * (G₁.edgeFinset.card : ℝ) / K ≤ (1 / 16 : ℝ) * p * n₁ := by
    rw [div_le_iff₀ hK_pos]
    calc p ^ 2 * (G₁.edgeFinset.card : ℝ)
        ≤ p ^ 2 * (n₁ * Δ / 2) := mul_le_mul_of_nonneg_left heG₁ (by positivity)
      _ = (1 / 16 : ℝ) * p * n₁ * K := by dsimp only [Δ, K]; ring
  have hEY : (1 / 16 : ℝ) * p * (n : ℝ) ≤
      p * (Fintype.card V₁ : ℝ) - p ^ 3 * ((triangles G₁).card : ℝ) -
        p ^ 2 * (G₁.edgeFinset.card : ℝ) / K := by
    have hcard_V₁ : (Fintype.card V₁ : ℝ) = n₁ := by dsimp only [n₁]; exact_mod_cast Fintype.card_coe V₁
    rw [hcard_V₁]
    nlinarith only [hE_tri_le, hE_edge_le, hn₁_ge, hp_pos]
  obtain ⟨S, htf_H, hmH_ge, heH_le⟩ := exists_triangle_free_of_sample G₁
    hp_pos hp_le1 hK_pos (by positivity : (0 : ℝ) < (1 / 16 : ℝ) * p * (n : ℝ)) hEY
  let H : SimpleGraph S := G₁.induce (S : Set V₁)
  have hmH_fcard : (Fintype.card S : ℝ) = (S.card : ℝ) := by exact_mod_cast Fintype.card_coe S
  have hmH_pos_r : (0 : ℝ) < (Fintype.card S : ℝ) :=
    lt_of_lt_of_le (by positivity) (hmH_ge.trans_eq hmH_fcard.symm)
  have hmH_pos : 0 < Fintype.card S := by exact_mod_cast hmH_pos_r
  let D : ℝ := 2 * K
  have hD_eq : D = 128 * c * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (n : ℝ) := by
    have hp_sqrt : p * √(n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow (n : ℝ)]
      dsimp only [p]
      rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]; norm_num
    dsimp only [D, K]
    have : 2 * (64 * c * p * √(n : ℝ) * Real.log (n : ℝ)) =
        128 * c * (p * √(n : ℝ)) * Real.log (n : ℝ) := by ring
    rw [this, hp_sqrt]
    field_simp [hlog_pos.ne']
  have hD_ge3' : 3 ≤ D := hD_eq ▸ hD3
  have hdH_le : 2 * (H.edgeFinset.card : ℝ) / (Fintype.card S : ℝ) ≤ D := by
    rw [div_le_iff₀ hmH_pos_r, hmH_fcard]
    have hcard_eq : H.edgeFinset.card = (G₁.induce (S : Set V₁)).edgeFinset.card := by
      congr 1
    rw [hcard_eq]
    calc 2 * ((G₁.induce (S : Set V₁)).edgeFinset.card : ℝ)
        ≤ 2 * (K * (S.card : ℝ)) := mul_le_mul_of_nonneg_left heH_le (by norm_num)
      _ = D * (S.card : ℝ) := by dsimp only [D]; ring
  have hlogD : Real.log (n : ℝ) / 8 ≤ Real.log D - 1 := by
    rw [hD_eq, Real.log_div (by positivity) hlog_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hn_pos]
    linarith only [hll]
  -- Apply Shearer's bound and lift independent set to G
  have hsh := shearer_indepNum H htf_H hmH_pos
  have hf_ge : (Real.log (n : ℝ) / 8) / D ≤
      shearerF (2 * (H.edgeFinset.card : ℝ) / (Fintype.card S : ℝ)) := by
    calc (Real.log (n : ℝ) / 8) / D
        ≤ (Real.log D - 1) / D := div_le_div_of_nonneg_right hlogD (by linarith only [hD_ge3'])
      _ ≤ shearerF D := shearerF_ge_log_div hD_ge3'
      _ ≤ shearerF (2 * (H.edgeFinset.card : ℝ) / (Fintype.card S : ℝ)) :=
          shearerF_anti (by positivity) hdH_le
  have halpha_H : 2 * √(n : ℝ) ≤ (H.indepNum : ℝ) := by
    have hcalc : (1 / 16 : ℝ) * p * (n : ℝ) * ((Real.log (n : ℝ) / 8) / D) = 2 * √(n : ℝ) := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      dsimp only [D, K, c]
      field_simp [hp_pos.ne', hsqrt_pos.ne', hlog_pos.ne']
      nlinarith only [hsq]
    calc 2 * √(n : ℝ)
        = (1 / 16 : ℝ) * p * (n : ℝ) * ((Real.log (n : ℝ) / 8) / D) := hcalc.symm
      _ ≤ (Fintype.card S : ℝ) * shearerF (2 * (H.edgeFinset.card : ℝ) / (Fintype.card S : ℝ)) :=
          mul_le_mul (hmH_ge.trans_eq hmH_fcard.symm) hf_ge (by positivity) (by positivity)
      _ ≤ (H.indepNum : ℝ) := hsh
  have halpha_le : H.indepNum ≤ G.indepNum := by
    obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
    let emb : S → Fin n := fun x => x.1.1
    have hemb_inj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.ext h)
    have hind_G : G.IsIndepSet ((I.image emb) : Set (Fin n)) := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      exact hI.isIndepSet hx hy (fun h => hab (congrArg emb h))
    rw [← hI.card_eq, ← Finset.card_image_of_injective I hemb_inj]
    exact hind_G.card_le_indepNum
  have hcontra : 2 * √(n : ℝ) ≤ √(n : ℝ) :=
    halpha_H.trans ((by exact_mod_cast halpha_le : (H.indepNum : ℝ) ≤ (G.indepNum : ℝ)).trans hindep)
  linarith only [hcontra, hsqrt_pos]

end JSP000658
