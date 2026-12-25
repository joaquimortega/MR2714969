/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Identities

/-!
# The identity `M ∂∂̄v = v - B v - B̄ v + E v`

The logarithm in `m` is regularized as `log (|ζ - z|² + ε) - log (|1 - ζ̄ z|² + ε)`, which still
vanishes on the circle; then Stokes' formula is applied and `ε → 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology

namespace Tesi.Andersson

open ZB

/-- The rational part `ρ (1 - |ζ z|²) / |1 - ζ̄ z|²` of `π m`. -/
def mRat (z ζ : ℂ) : ℂ :=
  (1 - ζ * conj ζ) * (1 - ζ * conj ζ * (z * conj z)) * (uKer ζ z * conj (uKer ζ z))

/-- The kernel `m` with the logarithm regularized. -/
def mReg (z : ℂ) (ε : ℝ) (ζ : ℂ) : ℂ :=
  ((Real.log (‖ζ - z‖ ^ 2 + ε) : ℂ) - (Real.log (‖1 - conj ζ * z‖ ^ 2 + ε) : ℂ) + mRat z ζ) /
    Real.pi

/-- `∂_ζ` of `mRat`. -/
def dzRat (z ζ : ℂ) : ℂ :=
  (-conj ζ * (1 - ζ * conj ζ * (z * conj z)) - (1 - ζ * conj ζ) * (conj ζ * (z * conj z))) *
      (uKer ζ z * conj (uKer ζ z)) +
    (1 - ζ * conj ζ) * (1 - ζ * conj ζ * (z * conj z)) *
      (uKer ζ z * (conj z * conj (uKer ζ z) ^ 2))

/-- `∂_ζ` of `mReg`. -/
def dzReg (z : ℂ) (ε : ℝ) (ζ : ℂ) : ℂ :=
  (conj (ζ - z) / ((‖ζ - z‖ ^ 2 + ε : ℝ) : ℂ) +
    conj z * (1 - conj ζ * z) / ((‖1 - conj ζ * z‖ ^ 2 + ε : ℝ) : ℂ) + dzRat z ζ) / Real.pi

lemma hasWirtAt_log_add {f : ℂ → ℂ} {a b ζ : ℂ} (h : HasWirtAt f a b ζ) {ε : ℝ} (hε : 0 < ε) :
    HasWirtAt (fun w ↦ (Real.log (‖f w‖ ^ 2 + ε) : ℂ))
      ((a * conj (f ζ) + f ζ * conj b) / ((‖f ζ‖ ^ 2 + ε : ℝ) : ℂ))
      ((b * conj (f ζ) + f ζ * conj a) / ((‖f ζ‖ ^ 2 + ε : ℝ) : ℂ)) ζ := by
  have hg := (h.mul h.star).add (HasWirtAt.const (ε : ℂ) ζ)
  have he : ∀ w, f w * conj (f w) + (ε : ℂ) = ((‖f w‖ ^ 2 + ε : ℝ) : ℂ) := by
    intro w
    rw [mul_conj, normSq_eq_norm_sq]
    push_cast
    ring
  simp only [he] at hg
  have hpos : 0 < ‖f ζ‖ ^ 2 + ε := by positivity
  have hlog := Complex.hasDerivAt_log (z := ((‖f ζ‖ ^ 2 + ε : ℝ) : ℂ))
    (ofReal_mem_slitPlane.2 hpos)
  have h' := HasWirtAt.comp (φ := Complex.log) hlog hg
  refine (h'.congr' ?_ ?_).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  · rw [add_zero, div_eq_inv_mul]
  · rw [add_zero, div_eq_inv_mul]
  · exact ofReal_log (by positivity)

lemma hasWirtAt_mReg {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) {ε : ℝ} (hε : 0 < ε) :
    ∃ b, HasWirtAt (mReg z ε) (dzReg z ε ζ) b ζ := by
  have h1 : HasWirtAt (fun w ↦ w - z) 1 0 ζ :=
    ((HasWirtAt.of_hasDerivAt (hasDerivAt_id ζ)).sub (HasWirtAt.const z ζ)).congr'
      (by ring) (by ring)
  have h2 : HasWirtAt (fun w ↦ 1 - conj w * z) 0 (-z) ζ :=
    ((HasWirtAt.const 1 ζ).sub ((HasWirtAt.conj_id ζ).mul (HasWirtAt.const z ζ))).congr'
      (by ring) (by ring)
  have hid : HasWirtAt (fun w : ℂ ↦ w) 1 0 ζ := HasWirtAt.of_hasDerivAt (hasDerivAt_id ζ)
  have hw := hid.mul (HasWirtAt.conj_id ζ)
  have hu := hasWirtAt_uKer_fst hζ hz
  have hR := (((HasWirtAt.const 1 ζ).sub hw).mul
    ((HasWirtAt.const 1 ζ).sub (hw.mul (HasWirtAt.const (z * conj z) ζ)))).mul (hu.mul hu.star)
  have h := (((hasWirtAt_log_add h1 hε).sub (hasWirtAt_log_add h2 hε)).add hR).const_mul
    (Real.pi : ℂ)⁻¹
  refine ⟨_, (h.congr' ?_ rfl).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)⟩
  · unfold dzReg dzRat
    simp only [map_zero, map_neg, map_mul, map_pow, mul_zero, zero_mul, add_zero, zero_add]
    ring
  · unfold mReg mRat
    ring

lemma contDiffOn_mReg {z : ℂ} {s : Set ℂ} (hq : ∀ ζ ∈ s, 1 - conj ζ * z ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ContDiffOn ℝ 1 (mReg z ε) s := by
  have hc : ContDiff ℝ 1 fun ζ : ℂ ↦ conj ζ := conjCLE.contDiff
  have hl : ∀ f : ℂ → ℂ, ContDiff ℝ 1 f →
      ContDiffOn ℝ 1 (fun ζ ↦ (Real.log (‖f ζ‖ ^ 2 + ε) : ℂ)) s := by
    intro f hf
    exact (ofRealCLM.contDiff.comp (((hf.norm_sq ℝ).add contDiff_const).log
      fun x ↦ (by positivity : (0 : ℝ) < ‖f x‖ ^ 2 + ε).ne')).contDiffOn
  have hw : ContDiff ℝ 1 fun ζ : ℂ ↦ ζ * conj ζ := contDiff_id.mul hc
  have hu := contDiffOn_uKer_fst hq
  have hR : ContDiffOn ℝ 1 (mRat z) s :=
    (((contDiff_const.sub hw).mul (contDiff_const.sub (hw.mul contDiff_const))).contDiffOn).mul
      (hu.mul (contDiffOn_conj hu))
  exact (((hl (fun ζ ↦ ζ - z) (contDiff_id.sub contDiff_const)).sub
    (hl (fun ζ ↦ 1 - conj ζ * z) (contDiff_const.sub (hc.mul contDiff_const)))).add hR).div_const _

lemma ofReal_mKer_eq {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) (hne : ζ ≠ z) :
    (mKer ζ z : ℂ) = ((Real.log (‖ζ - z‖ ^ 2) : ℂ) - (Real.log (‖1 - conj ζ * z‖ ^ 2) : ℂ) +
      mRat z ζ) / Real.pi := by
  have h1 : ‖ζ - z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  have h2 : ‖1 - conj ζ * z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_one_sub_pos hζ hz).ne'
  have h3 : mRat z ζ =
      ((rho ζ * (1 - ‖ζ * z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := fun x ↦ by
      rw [mul_conj, normSq_eq_norm_sq]
    rw [ofReal_div, ofReal_mul, ofReal_sub, ofReal_one, ofReal_rho, h4, h4]
    unfold mRat uKer
    rw [map_inv₀, div_eq_mul_inv, mul_inv, map_mul]
    ring
  unfold mKer
  rw [h3, Real.log_div h1 h2]
  push_cast
  ring

/-- The algebraic identity behind `∂_ζ m = t̄ - s`, with `y = ζ̄` and `c = z̄`. -/
lemma dz_mKer_algebra (ζ y z c : ℂ) {A B D : ℂ} (hA : A = 1 - y * z) (hB : B = 1 - ζ * c)
    (hD : D = ζ - z) (A0 : A ≠ 0) (B0 : B ≠ 0) (D0 : D ≠ 0) :
    D⁻¹ + c * B⁻¹ + ((-y * (1 - ζ * y * (z * c)) - (1 - ζ * y) * (y * (z * c))) * (A⁻¹ * B⁻¹) +
        (1 - ζ * y) * (1 - ζ * y * (z * c)) * (A⁻¹ * (c * B⁻¹ ^ 2))) =
      (1 - ζ * y) * c * (B⁻¹ + B⁻¹ ^ 2) - (1 - ζ * y) / (A * (-D)) := by
  field_simp
  subst hA hB hD
  ring

/-- `∂_ζ m = t̄ - s`. -/
lemma dz_mKer_limit {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) (hne : ζ ≠ z) :
    (conj (ζ - z) / ((‖ζ - z‖ ^ 2 : ℝ) : ℂ) +
      conj z * (1 - conj ζ * z) / ((‖1 - conj ζ * z‖ ^ 2 : ℝ) : ℂ) + dzRat z ζ) / Real.pi =
      conj (tKer ζ z) - sKer ζ z := by
  have h4 : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := fun x ↦ by
    rw [mul_conj, normSq_eq_norm_sq]
  have h1 : ζ - z ≠ 0 := sub_ne_zero.2 hne
  have h2 : 1 - conj ζ * z ≠ 0 := one_sub_conj_mul_ne_zero hζ hz
  have h3 : 1 - ζ * conj z ≠ 0 := one_sub_mul_conj_ne_zero hζ hz
  have h5 : conj (ζ - z) ≠ 0 := (map_ne_zero _).2 h1
  have h6 : conj (1 - conj ζ * z) = 1 - ζ * conj z := by simp
  have h7 : conj (tKer ζ z) = (1 - ζ * conj ζ) * conj z *
      ((1 - ζ * conj z)⁻¹ + (1 - ζ * conj z)⁻¹ ^ 2) / Real.pi := by
    unfold tKer
    rw [ofReal_rho]
    simp only [map_div₀, map_mul, map_add, map_sub, map_one, map_pow, map_inv₀,
      Complex.conj_conj, conj_ofReal, one_div, inv_pow]
    ring
  have h8 : conj (uKer ζ z) = (1 - ζ * conj z)⁻¹ := by
    unfold uKer
    rw [map_inv₀, h6]
  rw [h4, h4, h6, h7]
  have h9 : conj (ζ - z) / ((ζ - z) * conj (ζ - z)) = (ζ - z)⁻¹ := by
    rw [div_mul_cancel_right₀ h5]
  have h10 : conj z * (1 - conj ζ * z) / ((1 - conj ζ * z) * (1 - ζ * conj z)) =
      conj z * (1 - ζ * conj z)⁻¹ := by
    rw [mul_comm (conj z), mul_div_mul_left _ _ h2, div_eq_mul_inv]
  rw [h9, h10]
  unfold dzRat sKer
  rw [h8, ofReal_rho]
  unfold uKer
  have h := dz_mKer_algebra ζ (conj ζ) z (conj z) rfl rfl rfl h2 h3 h1
  rw [neg_sub] at h
  rw [h, sub_div, div_div, mul_comm (_ * (z - ζ))]

/-! ## The limit -/

lemma abs_log_add_le {a δ ε : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (ha4 : a ≤ 4) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : |Real.log (a + ε)| ≤ |Real.log δ| + Real.log 5 := by
  have h1 : Real.log δ ≤ Real.log (a + ε) := Real.log_le_log hδ (by linarith)
  have h2 : Real.log (a + ε) ≤ Real.log 5 := Real.log_le_log (by linarith) (by linarith)
  have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  have h4 := neg_abs_le (Real.log δ)
  have h5 := abs_nonneg (Real.log δ)
  constructor <;> linarith

lemma sq_norm_le_four {x : ℂ} (h : ‖x‖ ≤ 2) : ‖x‖ ^ 2 ≤ 4 := by
  nlinarith [norm_nonneg x]

lemma norm_sub_le_two {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) : ‖ζ - z‖ ≤ 2 := by
  rw [mem_disc] at hζ hz
  exact (norm_sub_le _ _).trans (by linarith)

lemma one_sub_norm_le {ζ z : ℂ} (hζ : ζ ∈ disc) : 1 - ‖z‖ ≤ ‖1 - conj ζ * z‖ := by
  rw [mem_disc] at hζ
  have h := norm_sub_norm_le 1 (conj ζ * z)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg z]

/-- For fixed `ε > 0` the regularized kernel vanishes on the circle. -/
lemma exists_norm_mReg_le {z : ℂ} (hz : z ∈ disc) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ ζ ∈ disc, ‖mReg z ε ζ‖ ≤ C * rho ζ := by
  have hz1 : 0 < 1 - ‖z‖ := by rw [mem_disc] at hz; linarith
  refine ⟨ε⁻¹ + ((1 - ‖z‖) ^ 2)⁻¹, fun ζ hζ ↦ ?_⟩
  have hρ := rho_pos hζ
  set a := ‖ζ - z‖ ^ 2 with ha
  set a' := ‖1 - conj ζ * z‖ ^ 2 with ha'
  have hdiff : a' - a = rho ζ * rho z := sq_norm_sub_sq_norm ζ z
  have hρz : rho z ≤ 1 := rho_le_one z
  have hdiff0 : 0 ≤ a' - a := hdiff ▸ mul_nonneg hρ.le (rho_pos hz).le
  have hdiff1 : a' - a ≤ rho ζ := hdiff ▸ mul_le_of_le_one_right hρ.le hρz
  have hpos : 0 < a + ε := by positivity
  have hlog : ‖(Real.log (a + ε) : ℂ) - (Real.log (a' + ε) : ℂ)‖ ≤ ε⁻¹ * rho ζ := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hpos (by linarith))),
      ← Real.log_div (by linarith : a' + ε ≠ 0) hpos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hpos)).trans ?_
    rw [div_sub_one hpos.ne', inv_mul_eq_div]
    refine div_le_div₀ hρ.le (by linarith) hε ?_
    exact le_add_of_nonneg_left (by positivity)
  have hrat : ‖mRat z ζ‖ ≤ ((1 - ‖z‖) ^ 2)⁻¹ * rho ζ := by
    have h1 : mRat z ζ = ((rho ζ * (1 - ‖ζ * z‖ ^ 2) / a' : ℝ) : ℂ) := by
      have h4 : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := fun x ↦ by
        rw [mul_conj, normSq_eq_norm_sq]
      rw [ofReal_div, ofReal_mul, ofReal_sub, ofReal_one, ofReal_rho, h4, ha', h4]
      unfold mRat uKer
      rw [map_inv₀, div_eq_mul_inv, mul_inv, map_mul]
      ring
    have h2 : ‖ζ * z‖ ≤ 1 := by
      rw [norm_mul]
      rw [mem_disc] at hζ hz
      nlinarith [norm_nonneg ζ, norm_nonneg z]
    have h3 : 0 ≤ 1 - ‖ζ * z‖ ^ 2 := by
      nlinarith [norm_nonneg (ζ * z)]
    have h5 : (1 - ‖z‖) ^ 2 ≤ a' := pow_le_pow_left₀ hz1.le (one_sub_norm_le hζ) 2
    rw [h1, norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hρ.le h3) (by positivity)),
      inv_mul_eq_div]
    exact div_le_div₀ hρ.le (mul_le_of_le_one_right hρ.le (sub_le_self _ (sq_nonneg _)))
      (by positivity) h5
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  unfold mReg
  rw [norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (div_le_self (norm_nonneg _) hpi).trans ?_
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hlog hrat)

lemma integrableOn_log_norm_sub (z : ℂ) : IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) disc := by
  have h : LocallyIntegrable (fun ζ : ℂ ↦ Real.log ‖ζ - z‖) := by
    simpa only [norm_sub_rev z] using TauCeti.locallyIntegrable_log_norm_sub (μ := volume) z
  exact (h.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set disc_subset_closedBall

lemma continuousOn_mRat {z : ℂ} (hz : z ∈ disc) : ContinuousOn (mRat z) (closedBall 0 1) := by
  have hu := continuousOn_uKer_fst hz
  unfold mRat
  exact (by fun_prop : Continuous fun ζ : ℂ ↦
      (1 - ζ * conj ζ) * (1 - ζ * conj ζ * (z * conj z))).continuousOn.mul
    (hu.mul (continuous_conj.comp_continuousOn hu))

lemma tendsto_integral_mReg_mul {z : ℂ} (hz : z ∈ disc) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ζ in disc, mReg z (ε n) ζ * f ζ) atTop
      (𝓝 (∫ ζ in disc, (mKer ζ z : ℂ) * f ζ)) := by
  have hz1 : 0 < 1 - ‖z‖ := by rw [mem_disc] at hz; linarith
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_mRat hz)
  set L := |Real.log ((1 - ‖z‖) ^ 2)| + Real.log 5
  refine tendsto_integral_of_dominated_convergence
    (fun ζ ↦ (2 * |Real.log ‖ζ - z‖| + Real.log 5 + L + E) * D) (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
  · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      ((hf.mono disc_subset_closedBall).aestronglyMeasurable measurableSet_disc)
    unfold mReg mRat uKer
    fun_prop
  · have hc : IntegrableOn (fun _ : ℂ ↦ Real.log 5 + L + E) disc :=
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
        disc_subset_closedBall
    refine ((((integrableOn_log_norm_sub z).abs.const_mul 2).add hc).mul_const D).congr
      (.of_forall fun ζ ↦ ?_)
    simp only [Pi.add_apply]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc z] with ζ hζ hne
    have hn : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [norm_mul]
    refine mul_le_mul ?_ (hD ζ (disc_subset_closedBall hζ)) (norm_nonneg _)
      (by
        have hE0 : (0 : ℝ) ≤ E := (norm_nonneg _).trans (hE ζ (disc_subset_closedBall hζ))
        have h50 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) h50)
          (add_nonneg (abs_nonneg _) h50)) hE0)
    have h1 := abs_log_add_le (pow_pos hn 2) le_rfl
      (sq_norm_le_four (norm_sub_le_two hζ hz)) (hε n).le (hε1 n)
    rw [Real.log_pow, abs_mul] at h1
    have h2 := abs_log_add_le (pow_pos hz1 2)
      (pow_le_pow_left₀ hz1.le (one_sub_norm_le hζ) 2)
      (sq_norm_le_four (norm_one_sub_le_two hζ hz)) (hε n).le (hε1 n)
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    unfold mReg
    rw [norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (div_le_self (norm_nonneg _) hpi).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
      (hE ζ (disc_subset_closedBall hζ)))
    rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num only [Nat.cast_ofNat, abs_of_nonneg] at h1
    exact add_le_add h1 h2
  · filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc z] with ζ hζ hne
    have h1 : ‖ζ - z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
    have h2 : ‖1 - conj ζ * z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_one_sub_pos hζ hz).ne'
    have h : ∀ x : ℝ, x ≠ 0 → Tendsto (fun n ↦ (Real.log (x + ε n) : ℂ)) atTop
        (𝓝 (Real.log x)) := by
      intro x hx
      refine (continuous_ofReal.tendsto _).comp ((Real.continuousAt_log hx).tendsto.comp ?_)
      simpa using tendsto_const_nhds.add hε0
    rw [ofReal_mKer_eq hz hζ hne]
    exact ((((h _ h1).sub (h _ h2)).add_const _).div_const _).mul_const _

lemma tendsto_integral_dzReg_mul {z : ℂ} (hz : z ∈ disc) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ζ in disc, dzReg z (ε n) ζ * f ζ) atTop
      (𝓝 (∫ ζ in disc, (conj (tKer ζ z) - sKer ζ z) * f ζ)) := by
  have hz1 : 0 < 1 - ‖z‖ := by rw [mem_disc] at hz; linarith
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have hu := continuousOn_uKer_fst hz
  have hR : ContinuousOn (dzRat z) (closedBall 0 1) := by
    have hcu : ContinuousOn (fun ζ ↦ conj (uKer ζ z)) (closedBall 0 1) :=
      continuous_conj.comp_continuousOn hu
    unfold dzRat
    exact ((by fun_prop : Continuous fun ζ : ℂ ↦
        -conj ζ * (1 - ζ * conj ζ * (z * conj z)) -
          (1 - ζ * conj ζ) * (conj ζ * (z * conj z))).continuousOn.mul (hu.mul hcu)).add
      ((by fun_prop : Continuous fun ζ : ℂ ↦
        (1 - ζ * conj ζ) * (1 - ζ * conj ζ * (z * conj z))).continuousOn.mul
        (hu.mul (continuousOn_const.mul (hcu.pow 2))))
  obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hR
  set L := ‖z‖ * 2 / (1 - ‖z‖) ^ 2
  refine tendsto_integral_of_dominated_convergence
    (fun ζ ↦ (‖(z - ζ)⁻¹‖ + (L + E)) * D) (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
  · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      ((hf.mono disc_subset_closedBall).aestronglyMeasurable measurableSet_disc)
    unfold dzReg dzRat uKer
    fun_prop
  · have hc : IntegrableOn (fun _ : ℂ ↦ L + E) disc :=
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
        disc_subset_closedBall
    exact ((integrableOn_inv_sub_disc z).norm.add hc).mul_const D
  · filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc z] with ζ hζ hne
    have hn : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h1 : ‖conj (ζ - z) / ((‖ζ - z‖ ^ 2 + ε n : ℝ) : ℂ)‖ ≤ ‖(z - ζ)⁻¹‖ := by
      rw [norm_div, Complex.norm_conj, norm_real,
        Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (hε n).le), norm_inv, norm_sub_rev z,
        div_le_iff₀ (add_pos (pow_pos hn 2) (hε n)), inv_mul_eq_div, le_div_iff₀ hn]
      nlinarith [hε n]
    have h2 : ‖conj z * (1 - conj ζ * z) / ((‖1 - conj ζ * z‖ ^ 2 + ε n : ℝ) : ℂ)‖ ≤ L := by
      have h3 : (1 - ‖z‖) ^ 2 ≤ ‖1 - conj ζ * z‖ ^ 2 :=
        pow_le_pow_left₀ hz1.le (one_sub_norm_le hζ) 2
      rw [norm_div, norm_mul, Complex.norm_conj, norm_real,
        Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (hε n).le)]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (norm_one_sub_le_two hζ hz) (norm_nonneg _))
        (pow_pos hz1 2) (h3.trans (le_add_of_nonneg_right (hε n).le))
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [norm_mul]
    refine mul_le_mul ?_ (hD ζ (disc_subset_closedBall hζ)) (norm_nonneg _) ?_
    · unfold dzReg
      rw [norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      refine (div_le_self (norm_nonneg _) hpi).trans ?_
      rw [← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
        (hE ζ (disc_subset_closedBall hζ)))
    · have h0 : (0 : ℝ) ≤ E := (norm_nonneg _).trans (hE ζ (disc_subset_closedBall hζ))
      positivity
  · filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc z] with ζ hζ hne
    have h1 : ‖ζ - z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
    have h2 : ‖1 - conj ζ * z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_one_sub_pos hζ hz).ne'
    have h : ∀ x : ℝ, x ≠ 0 → Tendsto (fun n ↦ ((x + ε n : ℝ) : ℂ)) atTop (𝓝 (x : ℂ)) := by
      intro x _
      refine (continuous_ofReal.tendsto _).comp ?_
      simpa using tendsto_const_nhds.add hε0
    rw [← dz_mKer_limit hz hζ hne]
    refine ((((tendsto_const_nhds.div (h _ h1) (ofReal_ne_zero.2 h1)).add
      (tendsto_const_nhds.div (h _ h2) (ofReal_ne_zero.2 h2))).add_const _).div_const _).mul_const _

/-- `M ∂∂̄v = v - B v - B̄ v + E v`. -/
theorem integral_mKer_dz_dzbar {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hv : ContDiffOn ℝ 2 v (ball 0 R)) {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, (mKer ζ z : ℂ) * dz₁ (dzbar₁ v) ζ =
      v z - (∫ ζ in disc, bKer ζ z * v ζ) - (∫ ζ in disc, conj (bKer ζ z) * v ζ) +
        ∫ ζ in disc, (1 / Real.pi : ℂ) * v ζ := by
  obtain ⟨R', hR', hRR, hq⟩ := exists_radius hR hz
  have hv1 : ContDiffOn ℝ 1 v (ball 0 R) := hv.of_le one_le_two
  set w := dzbar₁ v
  have hw : ContDiffOn ℝ 1 w (ball 0 R) := by
    have hd : ContDiffOn ℝ 1 (fderiv ℝ v) (ball 0 R) :=
      hv.fderiv_of_isOpen isOpen_ball (by norm_num)
    exact ((hd.clm_apply contDiffOn_const).add
      (contDiffOn_const.mul (hd.clm_apply contDiffOn_const))).div_const 2
  have hw' := hw.mono (ball_subset_ball hRR)
  have hwc : ContinuousOn w (closedBall 0 1) :=
    hw.continuousOn.mono (closedBall_subset_ball hR)
  set ε : ℕ → ℝ := fun n ↦ 1 / (n + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n ↦ by
    rw [hεdef]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hstokes : ∀ n, (∫ ζ in disc, dzReg z (ε n) ζ * w ζ) +
      ∫ ζ in disc, mReg z (ε n) ζ * dz₁ w ζ = 0 := by
    intro n
    have hm := contDiffOn_mReg hq (hε n)
    set G := fun ζ ↦ mReg z (ε n) ζ * w ζ
    have hG : ContDiffOn ℝ 1 G (ball 0 R') := hm.mul hw'
    obtain ⟨C, hC⟩ := exists_norm_mReg_le hz (hε n)
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hwc
    have hGC : ∀ ζ ∈ disc, ‖G ζ‖ ≤ C * D * rho ζ := by
      intro ζ hζ
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul (hC ζ hζ) (hD ζ (disc_subset_closedBall hζ)) (norm_nonneg _)
        ((norm_nonneg _).trans (hC ζ hζ))
    have hz0 : ∫ ζ in disc, dz₁ G ζ = 0 := by
      have hi : ∀ e, IntegrableOn (fun ζ ↦ fderiv ℝ G ζ e) disc := fun e ↦
        integrableOn_disc_of_continuousOn (continuousOn_fderiv_apply_closedBall hR' hG e)
      unfold dz₁
      rw [integral_div, integral_sub (hi 1) ((hi I).const_mul I), integral_const_mul,
        integral_fderiv_disc_eq_zero hR' hG hGC, integral_fderiv_disc_eq_zero hR' hG hGC]
      simp
    have hi1 : IntegrableOn (fun ζ ↦ dzReg z (ε n) ζ * w ζ) disc := by
      have h : IntegrableOn (fun ζ ↦ dz₁ (mReg z (ε n)) ζ * w ζ) disc :=
        integrableOn_disc_of_continuousOn ((continuousOn_dz₁ hR' hm).mul hwc)
      refine h.congr_fun (fun ζ hζ ↦ ?_) measurableSet_disc
      obtain ⟨b, hb⟩ := hasWirtAt_mReg hz hζ (hε n)
      simp only [hb.dz_eq]
    have hi2 : IntegrableOn (fun ζ ↦ mReg z (ε n) ζ * dz₁ w ζ) disc :=
      integrableOn_disc_of_continuousOn
        ((hm.continuousOn.mono (closedBall_subset_ball hR')).mul (continuousOn_dz₁ hR hw))
    rw [← integral_add hi1 hi2, ← hz0]
    refine setIntegral_congr_fun measurableSet_disc fun ζ hζ ↦ ?_
    obtain ⟨b, hb⟩ := hasWirtAt_mReg hz hζ (hε n)
    exact ((hb.mul (HasWirtAt.of_differentiableAt
      (differentiableAt_of_mem_disc hR hw hζ))).dz_eq).symm
  have hlim := (tendsto_integral_dzReg_mul hz hwc hε hε0).add
    (tendsto_integral_mReg_mul hz (continuousOn_dz₁ hR hw) hε hε1 hε0)
  have h0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n ↦ (hstokes n).symm)
  have hS := integral_sKer_dzbar hR hv1 hz
  have hT := integral_conj_tKer_dzbar hR hv1 hz
  have hi1 : IntegrableOn (fun ζ ↦ conj (tKer ζ z) * w ζ) disc :=
    integrableOn_disc_of_continuousOn
      ((continuous_conj.comp_continuousOn (continuousOn_tKer hz)).mul hwc)
  have hi2 : IntegrableOn (fun ζ ↦ sKer ζ z * w ζ) disc :=
    integrableOn_disc_mul (integrableOn_sKer hz) hwc
  simp only [sub_mul] at h0
  rw [integral_sub hi1 hi2, hT, hS] at h0
  linear_combination h0

end Tesi.Andersson
