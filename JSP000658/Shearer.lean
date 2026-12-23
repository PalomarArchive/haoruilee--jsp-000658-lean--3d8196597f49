module

public import Mathlib

/-!
# Shearer's Independence Number Bound for Triangle-Free Graphs (JSP-000658)

Self-contained pure-Mathlib proofs of:
- `caro_wei`: `α(H) ≥ n / (d̄ + 1)` for every nonempty finite graph `H`
  (via the 10-line minimum-degree induction + Cauchy–Schwarz).
- `shearer_indepNum`: Shearer's (1983) bound `α(H) ≥ n · f(d̄)` for every
  nonempty finite triangle-free graph `H`, where
  `f(d) = ∫ t in 0..1, (1 - t) / (1 + t * (d - 1))`.
- `shearerF_ge_log_div`: `f(d) ≥ (log d - 1) / d` for all `d ≥ 3`.
-/

@[expose] public section

open scoped BigOperators Classical
open SimpleGraph intervalIntegral MeasureTheory

namespace JSP000658

/-! ### Shearer's function `f(d)` and its slope `g(d)` -/

/-- Shearer's function `f(d) = ∫₀¹ (1 - t) / (1 + t(d - 1)) dt`. -/
noncomputable def shearerF (d : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) / (1 + t * (d - 1))

/-- Derivative/slope function `g(d) = -∫₀¹ t(1 - t) / (1 + t(d - 1))² dt`. -/
noncomputable def shearerG (d : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..1, t * (1 - t) / (1 + t * (d - 1)) ^ 2

private lemma denom_pos {d t : ℝ} (hd : 0 < d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 + t * (d - 1) := by
  have : 1 + t * (d - 1) = (1 - t) + t * d := by ring
  rw [this]
  by_cases h : t = 0
  · subst h; norm_num
  · have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : 0 < t * d := mul_pos ht0' hd
    linarith

private lemma continuousOn_shearerF_integrand {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun t : ℝ => (1 - t) / (1 + t * (d - 1))) (Set.Icc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro t ht
  exact (denom_pos hd ht.1 ht.2).ne'

private lemma continuousOn_shearerG_integrand {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun t : ℝ => t * (1 - t) / (1 + t * (d - 1)) ^ 2) (Set.Icc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro t ht
  exact pow_ne_zero 2 (denom_pos hd ht.1 ht.2).ne'

lemma shearerF_zero : shearerF 0 = 1 := by
  unfold shearerF
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 → (1 - t) / (1 + t * (0 - 1)) = 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({(1 : ℝ)} : Set ℝ) = 0)] with t ht _
    have ht1 : t ≠ 1 := by simpa using ht
    have heq : 1 + t * (0 - 1) = 1 - t := by ring
    rw [heq, div_self (sub_ne_zero.mpr (Ne.symm ht1))]
  rw [intervalIntegral.integral_congr_ae hae]
  simp

lemma shearerF_one : shearerF 1 = 1 / 2 := by
  unfold shearerF
  have heq : (fun t : ℝ => (1 - t) / (1 + t * (1 - 1))) = fun t => 1 - t := by
    funext t; simp
  rw [heq]
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun _ => (1 : ℝ)) (g := id)
    (intervalIntegrable_const (c := (1 : ℝ))) (continuous_id.intervalIntegrable 0 1)
  change (∫ t in (0 : ℝ)..1, 1 - t) = (∫ _t in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t at hsub
  rw [hsub, intervalIntegral.integral_const, integral_id]
  norm_num

lemma shearerF_pos {d : ℝ} (hd : 0 ≤ d) : 0 < shearerF d := by
  rcases hd.eq_or_lt with rfl | hd'
  · rw [shearerF_zero]; norm_num
  · unfold shearerF
    refine intervalIntegral.integral_pos (by norm_num)
      (continuousOn_shearerF_integrand hd') ?_ ?_
    · intro t ht
      exact div_nonneg (by linarith [ht.2]) (denom_pos hd' ht.1.le ht.2).le
    · refine ⟨1 / 2, by norm_num, ?_⟩
      exact div_pos (by norm_num) (denom_pos hd' (by norm_num) (by norm_num))

lemma shearerG_nonpos {d : ℝ} (_hd : 0 < d) : shearerG d ≤ 0 := by
  unfold shearerG
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 + t * (d - 1)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht =>
      div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (sq_nonneg _))
  linarith

/-- Closed form of `shearerF d` for `d > 0, d ≠ 1`. -/
lemma shearerF_eq_closed {d : ℝ} (hd : 0 < d) (hd1 : d ≠ 1) :
    shearerF d = (d * Real.log d - d + 1) / (d - 1) ^ 2 := by
  let F : ℝ → ℝ := fun t => (d * Real.log (1 + t * (d - 1)) - t * (d - 1)) / (d - 1) ^ 2
  have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - t) / (1 + t * (d - 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hu : 0 < 1 + t * (d - 1) := denom_pos hd ht.1 ht.2
    have hlin : HasDerivAt (fun s : ℝ => 1 + s * (d - 1)) (d - 1) t := by
      have := ((hasDerivAt_id t).mul_const (d - 1)).const_add 1
      simpa using this
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s * (d - 1)))
        ((d - 1) / (1 + t * (d - 1))) t := by
      simpa [div_eq_mul_inv, mul_comm] using hlin.log hu.ne'
    have hnum : HasDerivAt (fun s : ℝ => d * Real.log (1 + s * (d - 1)) - s * (d - 1))
        (d * ((d - 1) / (1 + t * (d - 1))) - (d - 1)) t := by
      exact (hlog.const_mul d).sub (by simpa using (hasDerivAt_id t).mul_const (d - 1))
    have hfull := hnum.div_const ((d - 1) ^ 2)
    convert hfull using 1
    field_simp [hne, hu.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 + t * (d - 1))) volume 0 1 :=
    (continuousOn_shearerF_integrand hd).intervalIntegrable_of_Icc (by norm_num)
  unfold shearerF
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, one_mul, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero, zero_div]
  have heq : 1 + (d - 1) = d := by ring
  rw [heq]; ring

/-- Closed form of `shearerG d` for `d > 0, d ≠ 1`. -/
lemma shearerG_eq_closed {d : ℝ} (hd : 0 < d) (hd1 : d ≠ 1) :
    shearerG d = (2 * d - 2 - (d + 1) * Real.log d) / (d - 1) ^ 3 := by
  let G : ℝ → ℝ := fun t =>
    ((d + 1) * Real.log (1 + t * (d - 1)) - t * (d - 1) + d / (1 + t * (d - 1))) / (d - 1) ^ 3
  have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (t * (1 - t) / (1 + t * (d - 1)) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hu : 0 < 1 + t * (d - 1) := denom_pos hd ht.1 ht.2
    have hlin : HasDerivAt (fun s : ℝ => 1 + s * (d - 1)) (d - 1) t := by
      have := ((hasDerivAt_id t).mul_const (d - 1)).const_add 1
      simpa using this
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s * (d - 1)))
        ((d - 1) / (1 + t * (d - 1))) t := by
      simpa [div_eq_mul_inv, mul_comm] using hlin.log hu.ne'
    have hinv : HasDerivAt (fun s : ℝ => d / (1 + s * (d - 1)))
        (-(d * (d - 1)) / (1 + t * (d - 1)) ^ 2) t := by
      have := (hasDerivAt_const t d).div hlin hu.ne'
      convert this using 1; ring
    have hnum : HasDerivAt
        (fun s : ℝ => (d + 1) * Real.log (1 + s * (d - 1)) - s * (d - 1) + d / (1 + s * (d - 1)))
        ((d + 1) * ((d - 1) / (1 + t * (d - 1))) - (d - 1) + -(d * (d - 1)) / (1 + t * (d - 1)) ^ 2) t := by
      exact ((hlog.const_mul (d + 1)).sub (by simpa using (hasDerivAt_id t).mul_const (d - 1))).add hinv
    have hfull := hnum.div_const ((d - 1) ^ 3)
    convert hfull using 1
    field_simp [hne, hu.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t * (1 - t) / (1 + t * (d - 1)) ^ 2) volume 0 1 :=
    (continuousOn_shearerG_integrand hd).intervalIntegrable_of_Icc (by norm_num)
  unfold shearerG
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, one_mul, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero, div_one]
  have heq : 1 + (d - 1) = d := by ring
  rw [heq, div_self hd.ne']
  ring

/-- Shearer's differential identity: `(d + 1) * f(d) + (d² - d) * g(d) = 1`. -/
lemma shearer_identity {d : ℝ} (hd : 0 < d) (hd1 : d ≠ 1) :
    (d + 1) * shearerF d + (d ^ 2 - d) * shearerG d = 1 := by
  rw [shearerF_eq_closed hd hd1, shearerG_eq_closed hd hd1]
  have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  field_simp [hne]
  ring

/-- `shearerF` is antitone on `[0, ∞)`. -/
lemma shearerF_anti {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₂) :
    shearerF d₂ ≤ shearerF d₁ := by
  have hd₂ : 0 ≤ d₂ := hd₁.trans hle
  rcases hd₁.eq_or_lt with rfl | hd₁'
  · rw [shearerF_zero]
    rcases hd₂.eq_or_lt with rfl | hd₂'
    · rw [shearerF_zero]
    · unfold shearerF
      have hint := (continuousOn_shearerF_integrand hd₂').intervalIntegrable_of_Icc (μ := volume) (by norm_num)
      calc ∫ t in (0 : ℝ)..1, (1 - t) / (1 + t * (d₂ - 1))
          ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const (fun t ht => by
              have hu : 0 < 1 + t * (d₂ - 1) := denom_pos hd₂' ht.1 ht.2
              rw [div_le_one hu]; nlinarith [ht.1])
        _ = 1 := by simp
  · have hd₂' : 0 < d₂ := hd₁'.trans_le hle
    unfold shearerF
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuousOn_shearerF_integrand hd₂').intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      ((continuousOn_shearerF_integrand hd₁').intervalIntegrable_of_Icc (μ := volume) (by norm_num)) ?_
    intro t ht
    refine div_le_div_of_nonneg_left (by linarith [ht.2]) (denom_pos hd₁' ht.1 ht.2) ?_
    nlinarith [ht.1]

/-- Tangent-line convexity inequality: for `d > 1` and `x ≥ 0`,
`f(x) ≥ f(d) + (x - d) * g(d)`. -/
lemma shearerF_tangent {d x : ℝ} (hd : 1 < d) (hx : 0 ≤ x) :
    shearerF d + (x - d) * shearerG d ≤ shearerF x := by
  have hd0 : 0 < d := by linarith
  rcases hx.eq_or_lt with rfl | hx'
  · rw [shearerF_zero, zero_sub]
    have hid := shearer_identity hd0 hd.ne'
    have hnn : 0 ≤ shearerF d + d * shearerG d := by
      unfold shearerF shearerG
      have h1 := (continuousOn_shearerF_integrand hd0).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
      have h2 := (continuousOn_shearerG_integrand hd0).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
      have heq : (∫ t in (0 : ℝ)..1, (1 - t) / (1 + t * (d - 1))) +
          d * -∫ t in (0 : ℝ)..1, t * (1 - t) / (1 + t * (d - 1)) ^ 2 =
          ∫ t in (0 : ℝ)..1, ((1 - t) / (1 + t * (d - 1)) -
            d * (t * (1 - t) / (1 + t * (d - 1)) ^ 2)) := by
        rw [mul_neg, ← sub_eq_add_neg, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub h1 (h2.const_mul d)]
      rw [heq]
      refine intervalIntegral.integral_nonneg (by norm_num) (fun t ht => ?_)
      have hu : 0 < 1 + t * (d - 1) := denom_pos hd0 ht.1 ht.2
      have hval : (1 - t) / (1 + t * (d - 1)) - d * (t * (1 - t) / (1 + t * (d - 1)) ^ 2) =
          (1 - t) ^ 2 / (1 + t * (d - 1)) ^ 2 := by
        field_simp [hu.ne']; ring
      rw [hval]; positivity
    nlinarith
  · unfold shearerF shearerG
    have hf_d := (continuousOn_shearerF_integrand hd0).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have hf_x := (continuousOn_shearerF_integrand hx').intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have hg_d := (continuousOn_shearerG_integrand hd0).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have hlhs : (∫ t in (0 : ℝ)..1, (1 - t) / (1 + t * (d - 1))) +
        (x - d) * -∫ t in (0 : ℝ)..1, t * (1 - t) / (1 + t * (d - 1)) ^ 2 =
        ∫ t in (0 : ℝ)..1, ((1 - t) / (1 + t * (d - 1)) -
          (x - d) * (t * (1 - t) / (1 + t * (d - 1)) ^ 2)) := by
      rw [mul_neg, ← sub_eq_add_neg, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hf_d (hg_d.const_mul (x - d))]
    rw [hlhs]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hf_d.sub (hg_d.const_mul (x - d))) hf_x ?_
    intro t ht
    have ha : 0 < 1 + t * (d - 1) := denom_pos hd0 ht.1 ht.2
    have hb : 0 < 1 + t * (x - 1) := denom_pos hx' ht.1 ht.2
    have hdiff : (1 - t) / (1 + t * (x - 1)) -
        ((1 - t) / (1 + t * (d - 1)) - (x - d) * (t * (1 - t) / (1 + t * (d - 1)) ^ 2)) =
        (1 - t) * t ^ 2 * (x - d) ^ 2 / ((1 + t * (d - 1)) ^ 2 * (1 + t * (x - 1))) := by
      field_simp [ha.ne', hb.ne']; ring
    have hnn : 0 ≤ (1 - t) * t ^ 2 * (x - d) ^ 2 /
        ((1 + t * (d - 1)) ^ 2 * (1 + t * (x - 1))) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith [ht.2]) (sq_nonneg _)) (sq_nonneg _))
        (mul_pos (pow_pos ha 2) hb).le
    linarith

/-- For `d ∈ [0, 1]`, `shearerF d ≤ 1 / (d + 1)`. -/
lemma shearerF_le_inv_add_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    shearerF d ≤ 1 / (d + 1) := by
  rcases hd0.eq_or_lt with rfl | hd0'
  · rw [shearerF_zero]; norm_num
  rcases hd1.eq_or_lt with rfl | hd1'
  · rw [shearerF_one]; norm_num
  rw [shearerF_eq_closed hd0' hd1'.ne]
  have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1'.ne
  have hlog : (d + 1) * Real.log d ≤ 2 * (d - 1) := by
    let φ : ℝ → ℝ := fun x => 2 * (x - 1) - (x + 1) * Real.log x
    let φ' : ℝ → ℝ := fun x => 1 - 1 / x - Real.log x
    have hφ'_mono : ∀ x ∈ Set.Icc d 1, 0 ≤ -φ' x := by
      intro x hx
      have hx0 : 0 < x := hd0'.trans_le hx.1
      have hsub : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub] at hsub
      simp only [φ']; linarith
    have hanti : AntitoneOn φ (Set.Icc d 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc d 1) ?_ ?_ ?_
      · exact ContinuousOn.sub (by fun_prop)
          (ContinuousOn.mul (by fun_prop) (Real.continuousOn_log.mono
            (fun x hx => ne_of_gt (hd0'.trans_le hx.1))))
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hd0'.trans hx.1
        have h1 : HasDerivAt φ (φ' x) x := by
          have ha : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 x := by
            simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
          have hb : HasDerivAt (fun s : ℝ => (s + 1) * Real.log s)
              (1 * Real.log x + (x + 1) * x⁻¹) x :=
            ((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx0.ne')
          convert ha.sub hb using 1
          simp only [φ']; field_simp [hx0.ne']; ring
        exact h1.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hd0'.trans hx.1
        have h1 : HasDerivAt φ (φ' x) x := by
          have ha : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 x := by
            simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
          have hb : HasDerivAt (fun s : ℝ => (s + 1) * Real.log s)
              (1 * Real.log x + (x + 1) * x⁻¹) x :=
            ((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx0.ne')
          convert ha.sub hb using 1
          simp only [φ']; field_simp [hx0.ne']; ring
        rw [h1.deriv]
        have := hφ'_mono x ⟨hx.1.le, hx.2.le⟩
        linarith
    have hge : φ 1 ≤ φ d := hanti ⟨le_rfl, hd1'.le⟩ ⟨hd1'.le, le_rfl⟩ hd1'.le
    simp only [φ, sub_self, mul_zero, Real.log_one] at hge
    linarith
  have hsq : 0 < (d - 1) ^ 2 := sq_pos_of_ne_zero hne
  rw [div_le_div_iff₀ hsq (by linarith : 0 < d + 1)]
  have hdlog : d * ((d + 1) * Real.log d) ≤ d * (2 * (d - 1)) :=
    mul_le_mul_of_nonneg_left hlog hd0'.le
  linarith

/-- For `d ≥ 3`, `shearerF d ≥ (Real.log d - 1) / d`. -/
lemma shearerF_ge_log_div {d : ℝ} (hd : 3 ≤ d) :
    (Real.log d - 1) / d ≤ shearerF d := by
  have hd0 : 0 < d := by linarith
  have hd1 : d ≠ 1 := by linarith
  rw [shearerF_eq_closed hd0 hd1]
  have hlog_ge1 : 1 ≤ Real.log d := by
    have he : Real.exp 1 ≤ d := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hnum_nn : 0 ≤ d * Real.log d - d := by nlinarith
  calc (Real.log d - 1) / d
      = (d * Real.log d - d) / d ^ 2 := by field_simp [hd0.ne']
    _ ≤ (d * Real.log d - d) / (d - 1) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn (by nlinarith) (by nlinarith)
    _ ≤ (d * Real.log d - d + 1) / (d - 1) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by nlinarith)

/-! ### Caro–Wei inequality -/

private lemma indepNum_step {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    let S : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w)
    1 + (H.induce (S : Set V)).indepNum ≤ H.indepNum := by
  intro S
  obtain ⟨I, hI⟩ := (H.induce (S : Set V)).exists_isNIndepSet_indepNum
  let I' : Finset V := insert v (I.image Subtype.val)
  have hv_not : v ∉ I.image Subtype.val := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨w, _, hw⟩
    have := (Finset.mem_filter.mp w.2).2.1
    exact this hw
  have hcard : I'.card = 1 + (H.induce (S : Set V)).indepNum := by
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ Subtype.val_injective,
      hI.card_eq, add_comm]
  have hind : H.IsIndepSet (I' : Set V) := by
    intro a ha b hb hab
    simp only [I', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
    · exact absurd rfl hab
    · exact (Finset.mem_filter.mp b'.2).2.2
    · intro h; exact (Finset.mem_filter.mp a'.2).2.2 h.symm
    · exact hI.isIndepSet ha' hb' (fun h => hab (congr_arg Subtype.val h))
  rw [← hcard]
  exact hind.card_le_indepNum

/-- Caro–Wei bound: `α(H) ≥ ∑ v, 1 / (deg v + 1)`. -/
lemma caro_wei_sum {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∑ v : V, (1 : ℝ) / (H.degree v + 1 : ℝ) ≤ (H.indepNum : ℝ) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    by_cases hE : IsEmpty V
    · simp
    have hne : Nonempty V := not_isEmpty_iff.mp hE
    obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun u => H.degree u) ⟨Classical.arbitrary V, Finset.mem_univ _⟩
    let closedN : Finset V := insert v (H.neighborFinset v)
    let S : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w)
    have hpart : (Finset.univ : Finset V) = closedN ∪ S := by
      ext w
      simp only [closedN, S, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, Finset.mem_filter, true_and, true_iff]
      tauto
    have hdisj : Disjoint closedN S := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [closedN, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw2
      rcases hw1 with rfl | hadj
      · exact hw2.1 rfl
      · exact hw2.2 hadj
    have hN_card : closedN.card = H.degree v + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hN_sum : ∑ u ∈ closedN, (1 : ℝ) / (H.degree u + 1 : ℝ) ≤ 1 := by
      calc ∑ u ∈ closedN, (1 : ℝ) / (H.degree u + 1 : ℝ)
          ≤ ∑ _u ∈ closedN, (1 : ℝ) / (H.degree v + 1 : ℝ) :=
            Finset.sum_le_sum (fun u _ =>
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by exact_mod_cast Nat.add_le_add_right (hv_min u (Finset.mem_univ u)) 1))
        _ = (closedN.card : ℝ) / (H.degree v + 1 : ℝ) := by simp [div_eq_mul_inv]
        _ = 1 := by rw [hN_card]; push_cast; exact div_self (by positivity)
    have hS_lt : Fintype.card S < k := by
      rw [← hn, Fintype.card_coe]
      have : S.card < (Finset.univ : Finset V).card := by
        rw [hpart, Finset.card_union_of_disjoint hdisj, hN_card]; omega
      simpa using this
    let HS := H.induce (S : Set V)
    have hdeg_le : ∀ w : S, HS.degree w ≤ H.degree w.1 := by
      intro w
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro x hx
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢
      exact hx
    have hS_sum : ∑ w ∈ S, (1 : ℝ) / (H.degree w + 1 : ℝ) ≤ (HS.indepNum : ℝ) := by
      have hih := ih (Fintype.card (S : Set V)) hS_lt HS rfl
      calc ∑ w ∈ S, (1 : ℝ) / (H.degree w + 1 : ℝ)
          = ∑ w : S, (1 : ℝ) / (H.degree w.1 + 1 : ℝ) := by
            rw [← Finset.sum_coe_sort S]
        _ ≤ ∑ w : S, (1 : ℝ) / (HS.degree w + 1 : ℝ) :=
            Finset.sum_le_sum (fun w _ =>
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by exact_mod_cast Nat.add_le_add_right (hdeg_le w) 1))
        _ ≤ (HS.indepNum : ℝ) := hih
    have hstep : 1 + (HS.indepNum : ℝ) ≤ (H.indepNum : ℝ) := by
      exact_mod_cast indepNum_step H v
    calc ∑ u : V, (1 : ℝ) / (H.degree u + 1 : ℝ)
        = ∑ u ∈ closedN, (1 : ℝ) / (H.degree u + 1 : ℝ) +
            ∑ w ∈ S, (1 : ℝ) / (H.degree w + 1 : ℝ) := by
          rw [hpart, Finset.sum_union hdisj]
      _ ≤ 1 + (HS.indepNum : ℝ) := add_le_add hN_sum hS_sum
      _ ≤ (H.indepNum : ℝ) := hstep

/-- Average-degree form of Caro–Wei: `α(H) ≥ n / (d̄ + 1)`. -/
lemma caro_wei {V : Type*} [Fintype V] (H : SimpleGraph V) (hn : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1) ≤
      (H.indepNum : ℝ) := by
  have hsum_deg : ∑ v : V, (H.degree v + 1 : ℝ) =
      2 * (H.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) := by
    have hhs := H.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : (∑ v : V, (H.degree v : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast hhs
    rw [this]
  have hcs : ((Fintype.card V : ℝ)) ^ 2 ≤
      (∑ v : V, (H.degree v + 1 : ℝ)) * (∑ v : V, (1 : ℝ) / (H.degree v + 1 : ℝ)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => Real.sqrt (H.degree v + 1 : ℝ))
      (fun v => 1 / Real.sqrt (H.degree v + 1 : ℝ))
    have hL : ∑ v : V, Real.sqrt (H.degree v + 1 : ℝ) * (1 / Real.sqrt (H.degree v + 1 : ℝ)) =
        (Fintype.card V : ℝ) := by
      have h1 : ∀ v : V, Real.sqrt (H.degree v + 1 : ℝ) *
          (1 / Real.sqrt (H.degree v + 1 : ℝ)) = 1 := fun v => by
        have hp : 0 < Real.sqrt (H.degree v + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hp.ne']
      rw [Finset.sum_congr rfl (fun v _ => h1 v)]
      simp
    have hR1 : ∑ v : V, Real.sqrt (H.degree v + 1 : ℝ) ^ 2 = ∑ v : V, (H.degree v + 1 : ℝ) :=
      Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (by positivity))
    have hR2 : ∑ v : V, (1 / Real.sqrt (H.degree v + 1 : ℝ)) ^ 2 =
        ∑ v : V, (1 : ℝ) / (H.degree v + 1 : ℝ) :=
      Finset.sum_congr rfl (fun v _ => by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)])
    rwa [hL, hR1, hR2] at h
  have hpos_n : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hpos_den : (0 : ℝ) < 2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1 := by positivity
  have hle : (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1) ≤
      ∑ v : V, (1 : ℝ) / (H.degree v + 1 : ℝ) := by
    rw [div_le_iff₀ hpos_den]
    have heq : (∑ v : V, (H.degree v + 1 : ℝ)) =
        (Fintype.card V : ℝ) * (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1) := by
      rw [hsum_deg]; field_simp [hpos_n.ne']
    rw [heq] at hcs
    nlinarith
  exact hle.trans (caro_wei_sum H)

/-! ### Shearer's (1983) theorem for triangle-free graphs -/

private lemma edge_count_delete_closed_nbhd {V : Type*} [Fintype V]
    (H : SimpleGraph V) (htf : H.CliqueFree 3) (v : V) :
    let S : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w)
    (H.induce (S : Set V)).edgeFinset.card + ∑ u ∈ H.neighborFinset v, H.degree u =
      H.edgeFinset.card := by
  intro S
  let closedN : Finset V := insert v (H.neighborFinset v)
  let E_S : Finset (Sym2 V) := (H.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let E_N : Finset (Sym2 V) := (H.neighborFinset v).biUnion (fun u => H.incidenceFinset u)
  have hE_union : H.edgeFinset = E_S ∪ E_N := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    constructor
    · intro he
      have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      by_cases ha : a ∈ closedN
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_insert.mp ha with rfl | hna
        · exact Finset.mem_biUnion.mpr ⟨b, (H.mem_neighborFinset _ _).mpr hab,
            by rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
               exact ⟨hab, by simp⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨a, hna,
            by rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
               exact ⟨hab, by simp⟩⟩
      · by_cases hb : b ∈ closedN
        · refine Finset.mem_union_right _ ?_
          rcases Finset.mem_insert.mp hb with rfl | hnb
          · exact Finset.mem_biUnion.mpr ⟨a, (H.mem_neighborFinset _ _).mpr hab.symm,
              by rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
                 exact ⟨hab, by simp⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨b, hnb,
              by rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
                 exact ⟨hab, by simp⟩⟩
        · have haS : a ∈ S := by
            simp only [closedN, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1, ha.2⟩
          have hbS : b ∈ S := by
            simp only [closedN, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hb
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, hb.2⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), by simpa [SimpleGraph.mem_edgeFinset] using hab, rfl⟩)
    · intro he
      rcases Finset.mem_union.mp he with hS | hN
      · rcases Finset.mem_image.mp hS with ⟨e', he', heq⟩
        induction e' using Sym2.ind with | _ x y =>
        have hxy : H.Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.mp he'
        have : s(x.1, y.1) = s(a, b) := heq
        rw [← this]; exact SimpleGraph.mem_edgeFinset.mpr hxy
      · rcases Finset.mem_biUnion.mp hN with ⟨u, _, hu⟩
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet] at hu
        exact SimpleGraph.mem_edgeFinset.mpr hu.1
  have hE_disj : Disjoint E_S E_N := by
    rw [Finset.disjoint_left]
    intro e heS heN
    rcases Finset.mem_image.mp heS with ⟨e', _, rfl⟩
    rcases Finset.mem_biUnion.mp heN with ⟨u, huN, hue⟩
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet] at hue
    induction e' using Sym2.ind with | _ x y =>
    have hmem : u ∈ s(x.1, y.1) := hue.2
    rw [Sym2.mem_iff] at hmem
    have hvu : H.Adj v u := (H.mem_neighborFinset _ _).mp huN
    rcases hmem with rfl | rfl
    · exact (Finset.mem_filter.mp x.2).2.2 hvu
    · exact (Finset.mem_filter.mp y.2).2.2 hvu
  have hE_N_disj : (H.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => H.incidenceFinset u) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (H.incidenceFinset u₁) (H.incidenceFinset u₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet] at he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    have h1 : u₁ ∈ s(a, b) := he₁.2
    have h2 : u₂ ∈ s(a, b) := he₂.2
    rw [Sym2.mem_iff] at h1 h2
    have hadj : H.Adj u₁ u₂ := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact he₁.1
      · exact he₁.1.symm
      · exact absurd rfl hne
    have hvu1 : H.Adj v u₁ := (H.mem_neighborFinset _ _).mp hu₁
    have hvu2 : H.Adj v u₂ := (H.mem_neighborFinset _ _).mp hu₂
    have htri : H.IsNClique 3 {v, u₁, u₂} := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hvu1
        · exact hvu2
        · exact hvu1.symm
        · exact absurd rfl hxy
        · exact hadj
        · exact hvu2.symm
        · exact hadj.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hvu1.ne, hvu2.ne]
    exact htf {v, u₁, u₂} htri
  have hES_card : E_S.card = (H.induce (S : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hEN_card : E_N.card = ∑ u ∈ H.neighborFinset v, H.degree u := by
    rw [Finset.card_biUnion hE_N_disj]
    exact Finset.sum_congr rfl (fun u _ => SimpleGraph.card_incidenceFinset_eq_degree H u)
  rw [hE_union, Finset.card_union_of_disjoint hE_disj, hES_card, hEN_card]

/-- Shearer's (1983) theorem: every nonempty finite triangle-free graph `H` on
`n` vertices with `m` edges satisfies `α(H) ≥ n · shearerF (2m / n)`. -/
theorem shearer_indepNum {V : Type*} [Fintype V] (H : SimpleGraph V)
    (htf : H.CliqueFree 3) (hn : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) * shearerF (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
      (H.indepNum : ℝ) := by
  induction hk : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    set n : ℝ := (Fintype.card V : ℝ) with hn_def
    set m : ℝ := (H.edgeFinset.card : ℝ) with hm_def
    set d : ℝ := 2 * m / n with hd_def
    have hn_pos : 0 < n := by rw [hn_def]; exact_mod_cast hn
    have hd_nn : 0 ≤ d := by positivity
    by_cases hd1 : d ≤ 1
    · calc (k : ℝ) * shearerF (2 * m / (k : ℝ))
          = n * shearerF d := by rw [← hk, ← hn_def, ← hd_def]
        _ ≤ n * (1 / (d + 1)) := mul_le_mul_of_nonneg_left (shearerF_le_inv_add_one hd_nn hd1) hn_pos.le
        _ = n / (d + 1) := by ring
        _ ≤ (H.indepNum : ℝ) := caro_wei H hn
    push Not at hd1
    have havg : (H.indepNum : ℝ) ≥ 1 + (1 / n) *
        ∑ v : V, ((H.induce ((Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w) : Finset V) : Set V)).indepNum : ℝ) := by
      have hsum : ∑ v : V, (1 + ((H.induce ((Finset.univ.filter
          (fun w => w ≠ v ∧ ¬ H.Adj v w) : Finset V) : Set V)).indepNum : ℝ)) ≤
          ∑ _v : V, (H.indepNum : ℝ) :=
        Finset.sum_le_sum (fun v _ => by exact_mod_cast indepNum_step H v)
      rw [Finset.sum_add_distrib] at hsum
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
      have hdiv : n * 1 + ∑ v : V, ((H.induce ((Finset.univ.filter
          (fun w => w ≠ v ∧ ¬ H.Adj v w) : Finset V) : Set V)).indepNum : ℝ) ≤
          n * (H.indepNum : ℝ) := by simpa [n] using hsum
      rw [ge_iff_le]
      have : 1 + 1 / n * ∑ v : V, ((H.induce ((Finset.univ.filter
          (fun w => w ≠ v ∧ ¬ H.Adj v w) : Finset V) : Set V)).indepNum : ℝ) =
          (n * 1 + ∑ v : V, ((H.induce ((Finset.univ.filter
            (fun w => w ≠ v ∧ ¬ H.Adj v w) : Finset V) : Set V)).indepNum : ℝ)) / n := by
        field_simp [hn_pos.ne']
      rw [this, div_le_iff₀ hn_pos]
      linarith
    have hterm : ∀ v : V,
        let S : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w)
        let nv : ℝ := (S.card : ℝ)
        let mv : ℝ := ((H.induce (S : Set V)).edgeFinset.card : ℝ)
        nv * shearerF d + (2 * mv - d * nv) * shearerG d ≤
          ((H.induce (S : Set V)).indepNum : ℝ) := by
      intro v S nv mv
      by_cases hnv0 : S.card = 0
      · have hmv0 : (H.induce (S : Set V)).edgeFinset.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e _
          induction e using Sym2.ind with | _ a _ =>
          have : 0 < S.card := Finset.card_pos.mpr ⟨a.1, a.2⟩
          omega
        simp [nv, mv, hnv0, hmv0]
      · have hnv_pos_n : 0 < S.card := Nat.pos_of_ne_zero hnv0
        have hnv_pos : 0 < nv := Nat.cast_pos.mpr hnv_pos_n
        have hlt : Fintype.card S < k := by
          rw [← hk, Fintype.card_coe]
          have hv_not : v ∉ S := by simp [S]
          calc S.card < (insert v S).card := by rw [Finset.card_insert_of_notMem hv_not]; omega
            _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
            _ = Fintype.card V := rfl
        have htf_S : (H.induce (S : Set V)).CliqueFree 3 := by
          intro t ht
          refine htf (t.image Subtype.val) ⟨?_, ?_⟩
          · intro x hx y hy hxy
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
            exact ht.1 ha hb (fun h => hxy (congr_arg Subtype.val h))
          · rw [Finset.card_image_of_injective _ Subtype.val_injective, ht.2]
        have hih := ih (Fintype.card S) hlt (H.induce (S : Set V)) htf_S
          (show 0 < Fintype.card S by rw [Fintype.card_coe]; exact hnv_pos_n) rfl
        have hih' : nv * shearerF (2 * mv / nv) ≤ ((H.induce (S : Set V)).indepNum : ℝ) := by
          have hc : (Fintype.card S : ℝ) = nv := by rw [Fintype.card_coe]
          rwa [hc] at hih
        have htang := shearerF_tangent hd1 (by positivity : 0 ≤ 2 * mv / nv)
        have hmul := mul_le_mul_of_nonneg_left htang hnv_pos.le
        have hlin : nv * (shearerF d + (2 * mv / nv - d) * shearerG d) =
            nv * shearerF d + (2 * mv - d * nv) * shearerG d := by
          field_simp [hnv_pos.ne']
        exact (hlin ▸ hmul).trans hih'
    let S_of : V → Finset V := fun v => Finset.univ.filter (fun w => w ≠ v ∧ ¬ H.Adj v w)
    have hsum_nv : ∑ v : V, ((S_of v).card : ℝ) = n * (n - 1 - d) := by
      have hcard_v : ∀ v : V, ((S_of v).card : ℝ) = n - 1 - (H.degree v : ℝ) := fun v => by
        let cl : Finset V := insert v (H.neighborFinset v)
        have hcompl : S_of v = Finset.univ \ cl := by
          ext w
          simp only [S_of, cl, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
        have hcl_card : cl.card = H.degree v + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
            SimpleGraph.card_neighborFinset_eq_degree]
        have h1 : (S_of v).card = Fintype.card V - (H.degree v + 1) := by
          rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcl_card]
        have hle : H.degree v + 1 ≤ Fintype.card V := by
          rw [← hcl_card]; exact Finset.card_le_card (Finset.subset_univ _)
        rw [h1, Nat.cast_sub hle]; push_cast; simp only [n]; ring
      simp_rw [hcard_v]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hhs : ∑ v : V, (H.degree v : ℝ) = 2 * m := by
        rw [hm_def]; exact_mod_cast H.sum_degrees_eq_twice_card_edges
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hhs, ← hn_def]
      rw [hd_def]; field_simp [hn_pos.ne']
    have hsum_deg_sq : n * d ^ 2 ≤ ∑ v : V, (∑ u ∈ H.neighborFinset v, (H.degree u : ℝ)) := by
      have hswap : ∑ v : V, (∑ u ∈ H.neighborFinset v, (H.degree u : ℝ)) =
          ∑ u : V, (H.degree u : ℝ) ^ 2 := by
        have hrew : ∀ v : V, ∑ u ∈ H.neighborFinset v, (H.degree u : ℝ) =
            ∑ u : V, if H.Adj v u then (H.degree u : ℝ) else 0 := fun v => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) (fun _ _ => rfl)
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun v : V => H.Adj v u)) = H.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        rw [hfilt, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
      rw [hswap]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun _ => (1 : ℝ)) (fun u => (H.degree u : ℝ))
      have hhs : ∑ u : V, (H.degree u : ℝ) = 2 * m := by
        rw [hm_def]; exact_mod_cast H.sum_degrees_eq_twice_card_edges
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hhs] at hcs
      have heq : (2 * m) ^ 2 = n * (n * d ^ 2) := by
        simp only [d]; field_simp [hn_pos.ne']
      rw [heq] at hcs
      nlinarith
    have hsum_2mv : ∑ v : V, (2 * ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ)) ≤
        n ^ 2 * d - 2 * n * d ^ 2 := by
      have hmv_eq : ∀ v : V, ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ) =
          m - ∑ u ∈ H.neighborFinset v, (H.degree u : ℝ) := fun v => by
        have h := edge_count_delete_closed_nbhd H htf v
        have hR : ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ) +
            ∑ u ∈ H.neighborFinset v, (H.degree u : ℝ) = m := by
          rw [hm_def]; exact_mod_cast h
        linarith
      simp_rw [hmv_eq, mul_sub]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have hm_eq : 2 * m = n * d := by simp only [d]; field_simp [hn_pos.ne']
      nlinarith
    have hsum_bound := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hterm v)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_nv] at hsum_bound
    have hg_np : shearerG d ≤ 0 := shearerG_nonpos (by linarith)
    have hcoeff : (∑ v : V, (2 * ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ)) -
        d * (n * (n - 1 - d))) * shearerG d ≥ n * (d - d ^ 2) * shearerG d := by
      have hle : ∑ v : V, (2 * ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ)) -
          d * (n * (n - 1 - d)) ≤ n * (d - d ^ 2) := by nlinarith
      exact mul_le_mul_of_nonpos_right hle hg_np
    have hid := shearer_identity (by linarith : 0 < d) hd1.ne'
    have hcomb : n * shearerF d ≤ 1 + (1 / n) *
        (n * (n - 1 - d) * shearerF d + n * (d - d ^ 2) * shearerG d) := by
      have heq : 1 + (1 / n) * (n * (n - 1 - d) * shearerF d + n * (d - d ^ 2) * shearerG d) =
          n * shearerF d + (1 - ((d + 1) * shearerF d + (d ^ 2 - d) * shearerG d)) := by
        field_simp [hn_pos.ne']; ring
      rw [heq, hid, sub_self, add_zero]
    calc (k : ℝ) * shearerF (2 * m / (k : ℝ))
        = n * shearerF d := by rw [← hk, ← hn_def, ← hd_def]
      _ ≤ 1 + (1 / n) * (n * (n - 1 - d) * shearerF d + n * (d - d ^ 2) * shearerG d) := hcomb
      _ ≤ 1 + (1 / n) * (n * (n - 1 - d) * shearerF d +
            (∑ v : V, (2 * ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ)) -
              d * (n * (n - 1 - d))) * shearerG d) := by
          gcongr
      _ ≤ 1 + (1 / n) * ∑ v : V, ((H.induce (S_of v : Set V)).indepNum : ℝ) := by
          have : n * (n - 1 - d) * shearerF d +
              (∑ v : V, (2 * ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ)) -
                d * (n * (n - 1 - d))) * shearerG d ≤
              ∑ v : V, ((H.induce (S_of v : Set V)).indepNum : ℝ) := by
            have h1 : (∑ v : V, (2 * ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ))) =
                2 * ∑ v : V, ((H.induce (S_of v : Set V)).edgeFinset.card : ℝ) := by
              rw [Finset.mul_sum]
            have h2 : (∑ x : V, d * ((S_of x).card : ℝ)) = d * (n * (n - 1 - d)) := by
              rw [← Finset.mul_sum, hsum_nv]
            rw [h1, ← h2]
            exact hsum_bound
          gcongr
      _ ≤ (H.indepNum : ℝ) := havg

end JSP000658
