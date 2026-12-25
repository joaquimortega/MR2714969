/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.NecessityAux

/-!
# Necessity of the density condition: constants, separation, local estimates (M13, D1, D2, D4, D7)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- For an interpolating set the interpolation has a constant; `Λ` is arbitrary. -/
theorem exists_isInterpSup {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolating 𝔻 φ Λ) :
    ∃ K, IsInterpSup φ Λ K := by
  have : IsManifold 𝓘(ℂ) 1 ℂ := inferInstance
  have hind : ∀ (S : Set ℂ) (f : ℂ → ℂ), supNorm S φ (S.indicator f) = supNorm S φ f :=
    fun S f ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ by rw [indicator_of_mem hx]
  obtain ⟨K, hK⟩ := IsInterpN.exists_const (X := ℂ) isOpen_ball (isWeightedNorm_supNorm hφ)
    (isDataNorm_supNorm Λ φ) subset_rfl hΛ (isInterpN_supNorm_iff.2 h)
  refine ⟨K, fun v hv ↦ ?_⟩
  obtain ⟨f, hf, hfv, hfn⟩ := hK v (by rwa [hind])
  rw [hind, hind] at hfn
  exact ⟨f, mdifferentiableOn_iff_differentiableOn.1 hf, hfv, hfn⟩

/-- A set of interpolation is separated, uniformly. -/
theorem exists_sep_of_isInterpSup (C K : ℝ≥0) : ∃ δ > (0 : ℝ),
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ ⊆ 𝔻, IsInterpSup φ Λ K → Sep δ Λ := by
  obtain ⟨C_L, hC_L, hL⟩ := lipschitz_wt C
  have : (1 : ℝ) ≤ max (K : ℝ) 1 := le_max_right _ _
  have hden : 0 < 2 * C_L * max (K : ℝ) 1 := by positivity
  refine ⟨min (1 / 8) (1 / (2 * C_L * max (K : ℝ) 1)), lt_min (by norm_num) (by positivity),
    fun c φ μ h Λ hΛ hi ↦ ⟨hΛ, fun a ha b hb hab ↦ ?_⟩⟩
  have hφ := h.weight.continuousOn
  set v : ℂ → ℂ := fun x ↦ if x = a then (Real.exp (φ a) : ℂ) else 0 with hv
  have hva : ‖v a‖ * Real.exp (-φ a) = 1 := by
    simp only [hv, ite_true, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hvn : supNorm Λ φ v ≤ 1 := by
    refine iSup₂_le fun x _ ↦ ENNReal.ofReal_le_one.2 ?_
    rcases eq_or_ne x a with rfl | hxa
    · exact hva.le
    · simp [hv, hxa]
  obtain ⟨f, hf, hfv, hfn⟩ := hi v (hvn.trans_lt ENNReal.one_lt_top)
  have hfK : supNorm 𝔻 φ f ≤ K := hfn.trans (mul_le_of_le_one_right' hvn)
  have htop : eLpNorm (wt φ f) ∞ dm1 = supNorm 𝔻 φ f := eLpNorm_top_wt hφ hf.continuousOn
  have hmem : MemP ∞ φ f := ⟨hf, htop ▸ hfK.trans_lt ENNReal.coe_lt_top⟩
  have hnrm : nrm φ 𝔻 f = supNorm 𝔻 φ f :=
    iSup_congr fun z ↦ iSup_congr fun _ ↦ enorm_mul_exp f z
  have hN : (nrm φ 𝔻 f).toReal ≤ K := by
    rw [hnrm]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hfK
  have h1 := hL c φ μ h f hmem a (hΛ ha) b (hΛ hb)
  have e1 : ‖wt φ f a‖ = 1 := by rw [norm_wt, hfv a ha, hva]
  have e2 : ‖wt φ f b‖ = 0 := by
    rw [norm_wt, hfv b hb]
    simp [hv, hab.symm]
  rw [e1, e2, sub_zero, abs_one] at h1
  have h2 : 1 ≤ C_L * dd a b * max (K : ℝ) 1 :=
    h1.trans (mul_le_mul_of_nonneg_left (hN.trans (le_max_left _ _))
      (mul_nonneg (by linarith) (dd_nonneg _ _)))
  refine le_trans (min_le_right _ _) ?_
  rw [div_le_iff₀ hden]
  nlinarith [dd_nonneg a b]

/-- For `p = ∞` the norm of the data is the sup norm of `Defs`. -/
theorem eLpNorm_top_cnt1 {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc : Λ.Countable) (φ : ℂ → ℝ) (v : ℂ → ℂ) :
    eLpNorm (wt φ v) ∞ (cnt1 Λ) = supNorm Λ φ v := by
  refine eLpNorm_top_eq_supNorm_of_countable hc (cnt1_compl hc) (fun l hl h0 ↦ ?_) v
  rw [cnt1_singleton hl, ENNReal.ofReal_eq_zero] at h0
  linarith [one_sub_sq_pos (hΛ hl)]

/-- For `p = ∞` the two notions of interpolation with a constant agree. -/
theorem isInterpWith_top_iff {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {Λ : Set ℂ} (hΛ : LocFin Λ)
    (K : ℝ≥0) :
    IsInterpWith ∞ φ Λ K ↔ IsInterpSup φ Λ K := by
  have hc := hΛ.countable
  have hd : ∀ v, eLpNorm (wt φ v) ∞ (cnt1 Λ) = supNorm Λ φ v := eLpNorm_top_cnt1 hΛ.1 hc φ
  have hf : ∀ f, DifferentiableOn ℂ f 𝔻 → eLpNorm (wt φ f) ∞ dm1 = supNorm 𝔻 φ f :=
    fun f hf ↦ eLpNorm_top_wt hφ hf.continuousOn
  constructor
  · intro h v hv
    obtain ⟨f, hfm, hfv, hfn⟩ := h v (by rwa [hd])
    rw [hf f hfm.1, hd] at hfn
    exact ⟨f, hfm.1, hfv, hfn⟩
  · intro h v hv
    rw [hd] at hv
    obtain ⟨f, hfd, hfv, hfn⟩ := h v hv
    refine ⟨f, ⟨hfd, ?_⟩, hfv, ?_⟩
    · rw [hf f hfd]
      exact hfn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)
    · rwa [hf f hfd, hd]

/-- The value at a point is bounded by the local norm; `f` is holomorphic only on `D(l, 1/2)`. For
`p = ∞` the factor is `1`. -/
theorem exists_value_le_eLpNorm (C : ℝ≥0) :
    ∃ C_D : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ l ∈ 𝔻, ∀ p : ℝ≥0∞, 1 ≤ p →
    ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) →
      ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖wt φ f l‖ₑ ≤
        C_D * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := by
  obtain ⟨A, hA⟩ := exists_local_phase C 1
  obtain ⟨C₁, _, hloc⟩ := exists_local_bound A
  refine ⟨(Real.exp A * C₁).toNNReal, fun c φ μ h l hl p hp f hf ↦ ?_⟩
  obtain ⟨H, hH, hHA⟩ := hA c φ μ h l hl
  have := mem_ball_zero_iff.1 hl
  have h1 := (hloc φ l hl H hH hHA p hp f hf).2 0 (mem_closedBall_self (by norm_num))
  rw [discInvolution_zero_right] at h1
  have hll : dd l l < 1 := by
    rw [dd_eq_artanh, discInvolution_self, norm_zero, Real.artanh_zero, mul_zero]
    exact one_pos
  have h2 : ‖wt φ f l‖ₑ ≤ ENNReal.ofReal (Real.exp A) * ‖f l * exp (-H l)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), norm_wt]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_exp, mul_left_comm, ← Real.exp_add, Complex.neg_re]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith [(abs_le.1 (hHA l hl hll)).2]
  refine (mul_le_mul_right h2 _).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

/-- The oscillation at a point, with a local phase `H`, is bounded by the local norm. -/
theorem exists_osc_le_eLpNorm (A : ℝ) : ∃ C_D : ℝ≥0, ∀ φ : ℂ → ℝ, ∀ l ∈ 𝔻, ∀ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1}) → (∀ z ∈ 𝔻, dd z l < 1 → |(H z).re - φ z| ≤ A) →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) → ∀ η ≤ (1 / 8 : ℝ),
    ∀ l' ∈ 𝔻, dd l' l ≤ η →
      ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖f l' * exp (-H l') - f l * exp (-H l)‖ₑ ≤
        C_D * ENNReal.ofReal η * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_local_bound A
  refine ⟨(40 / 3 * C₁).toNNReal, fun φ l hl H hH hHA p hp f hf η hη l' hl' hd ↦ ?_⟩
  have hl1 := mem_ball_zero_iff.1 hl
  have hl'1 := mem_ball_zero_iff.1 hl'
  have hlpos := one_sub_sq_pos hl
  set w' := discInvolution l l'
  have hw'd : ‖w'‖ ≤ η / 2 :=
    (norm_discInvolution_le_dd hl' hl).trans (by linarith)
  have hinv : discInvolution l w' = l' := discInvolution_discInvolution hl1 hl'1.le
  obtain ⟨hGd, hGb⟩ := hloc φ l hl H hH hHA p hp f hf
  set G : ℂ → ℂ := fun w ↦ f (discInvolution l w) * exp (-H (discInvolution l w)) with hG
  have e1 : f l' * exp (-H l') = G w' := by simp only [hG, hinv]
  have e0 : f l * exp (-H l) = G 0 := by simp only [hG, discInvolution_zero_right]
  rw [e1, e0]
  set E := eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1
  set s : ℝ := (1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹
  have hs0 : 0 < s := Real.rpow_pos_of_pos hlpos _
  have hη0 : 0 ≤ η := by linarith [norm_nonneg w']
  rcases eq_or_lt_of_le hη0 with h0 | h0
  · have : w' = 0 := norm_le_zero_iff.1 (by linarith)
    rw [this, sub_self, eNorm_zero, mul_zero]
    exact zero_le
  by_cases hEt : E = ∞
  · rw [hEt, ENNReal.mul_top]
    · exact le_top
    refine mul_ne_zero ?_ (ENNReal.ofReal_pos.2 h0).ne'
    simpa using by positivity
  set B : ℝ := C₁ * E.toReal / s with hB
  have hGB : ∀ w ∈ closedBall (0 : ℂ) (1 / 10), ‖G w‖ ≤ B := by
    intro w hw
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt) (hGb w hw)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0.le,
      ENNReal.toReal_ofReal hC₁.le, toReal_eNorm] at h1
    rw [hB, le_div_iff₀ hs0, mul_comm]
    exact h1
  have hsub : closedBall (0 : ℂ) (1 / 10) ⊆ ball 0 (1 / 5) := closedBall_subset_ball (by norm_num)
  have hlip := norm_sub_le_of_norm_le_closedBall (R₁ := 1 / 16) (R₂ := 1 / 10) (by norm_num)
    (hGd.diffContOnCl_ball hsub) hGB (w := w') (z := 0)
    (mem_closedBall_zero_iff.2 (by linarith)) (mem_closedBall_self (by norm_num))
  rw [sub_zero] at hlip
  have hB0 : 0 ≤ B := by positivity
  have h2 : s * ‖G w' - G 0‖ ≤ 40 / 3 * C₁ * η * E.toReal := by
    have h3 : ‖G w' - G 0‖ ≤ B / (1 / 10 - 1 / 16) * (η / 2) :=
      hlip.trans (mul_le_mul_of_nonneg_left hw'd (div_nonneg hB0 (by norm_num)))
    refine (mul_le_mul_of_nonneg_left h3 hs0.le).trans_eq ?_
    rw [hB]
    field_simp
    ring
  have h4 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul hs0.le, ofReal_norm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hEt, ENNReal.ofReal_mul (by positivity)] at h4
  exact h4

/-- Restricting to the union of the discs of radius `1/2` around countably many points of the
disc does not increase the norm. -/
theorem eLpNorm_indicator_discs_le {Λ : Set ℂ} (hc : Λ.Countable) (hΛ : Λ ⊆ 𝔻) (g : ℂ → ℂ)
    (p : ℝ≥0∞) :
    eLpNorm ((𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}).indicator g) p dm1 ≤ eLpNorm g p dm1 := by
  have e : 𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2} = ⋃ l ∈ Λ, 𝔻 ∩ {z | dd z l < 1 / 2} := by
    ext z
    simp
  refine eLpNorm_indicator_le _ (MeasurableSet.nullMeasurableSet ?_)
  rw [e]
  exact MeasurableSet.biUnion hc fun l hl ↦ measurableSet_disc_dd (hΛ hl) _

/-- The norm on a separated set is bounded by the local norms; `f` is holomorphic only near the
points of `Λ`. -/
theorem exists_eLpNorm_cnt1_le_local (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f,
      (∀ l ∈ Λ, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2})) →
      eLpNorm (wt φ f) p (cnt1 Λ) ≤
        K * eLpNorm ((𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := by
  obtain ⟨C_D, hD⟩ := exists_value_le_eLpNorm C
  refine ⟨(max 1 (pack δ (1 / 2))).toNNReal * C_D, fun c φ μ h Λ hΛ p hp f hf ↦ ?_⟩
  rw [ENNReal.coe_mul]
  exact eLpNorm_cnt1_le_of_local hδ hΛ hp (wt φ f) (wt φ f) C_D fun l hl ↦
    hD c φ μ h l (hΛ.1 hl) p hp f (hf l hl)

/-- The values of a function of the space on a separated set. -/
theorem exists_eLpNorm_cnt1_le (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, MemP p φ f →
      eLpNorm (wt φ f) p (cnt1 Λ) ≤ K * eLpNorm (wt φ f) p dm1 := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_cnt1_le_local C hδ
  refine ⟨K, fun c φ μ h Λ hΛ p hp f hf ↦ ?_⟩
  exact (hK c φ μ h Λ hΛ p hp f fun l _ ↦ hf.1.mono inter_subset_left).trans
    (mul_le_mul_right (eLpNorm_indicator_discs_le (hΛ.locFin hδ).countable hΛ.1 _ _) _)

/-- A test function which vanishes on a separated set away from `z`. -/
theorem exists_vanishing_test_function (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) :
    ∃ K₂ : ℝ≥0, ∀ φ μ, IsDW c C φ μ → ∀ Λ', Sep δ Λ' → ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpWith p φ Λ' K → ∀ z ∈ 𝔻, (∀ l ∈ Λ', 1 / 4 ≤ dd z l) →
        ∃ f, MemP p φ f ∧ (∀ l ∈ Λ', f l = 0) ∧
          f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧
          eLpNorm (wt φ f) p dm1 ≤ K₂ := by
  obtain ⟨K₁, h9⟩ := exists_peak_function c C hc
  obtain ⟨Kp, hpl⟩ := exists_eLpNorm_cnt1_le C hδ
  refine ⟨K₁ + K * (9 * (Kp * K₁)), fun φ μ h Λ hΛ p hp hi z hz hfar ↦ ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  obtain ⟨f₀, hf₀, hf₀z, hf₀n⟩ := h9 φ μ h p hp z hz
  have hc' : Λ.Countable := (hΛ.locFin hδ).countable
  set ψ := discInvolution z
  have hψd : DifferentiableOn ℂ ψ 𝔻 := differentiableOn_discInvolution hz1
  have hψ1 : ∀ w ∈ 𝔻, ‖ψ w‖ < 1 := fun w hw ↦
    mem_ball_zero_iff.1 (mapsTo_discInvolution hz1 hw)
  have hψl : ∀ l ∈ Λ, 1 / 9 ≤ ‖ψ l‖ := by
    intro l hl
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hfar l hl
    have h2 : dd z l = 2 * Real.artanh ‖ψ l‖ := by
      rw [dd, TauCeti.hyperbolicDist_comm, ← dd, dd_eq_artanh]
    have h3 := Real.artanh_le_self_div_one_sub_sq (norm_nonneg (ψ l)) (by linarith)
    have h4 : ‖ψ l‖ / (1 - ‖ψ l‖ ^ 2) < 1 / 8 := by
      rw [div_lt_iff₀ (by nlinarith [norm_nonneg (ψ l)])]
      nlinarith [norm_nonneg (ψ l)]
    linarith
  set w : ℂ → ℂ := fun l ↦ f₀ l / ψ l with hw
  have hwn : eLpNorm (wt φ w) p (cnt1 Λ) ≤ 9 * (Kp * K₁) := by
    have h1 : eLpNorm (wt φ w) p (cnt1 Λ) ≤ 9 * eLpNorm (wt φ f₀) p (cnt1 Λ) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (aestronglyMeasurable_cnt1 hc' _)
        ((ae_cnt1_mem hc').mono fun l hl ↦ ?_)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 9,
        ← ENNReal.ofReal_mul (by norm_num), norm_wt, norm_wt, ← mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      have h2 := hψl l hl
      rw [hw, norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (f₀ l)]
    refine h1.trans (mul_le_mul_right ?_ _)
    exact (hpl c φ μ h Λ hΛ p hp f₀ hf₀).trans (mul_le_mul_right hf₀n _)
  have hfin : (9 : ℝ≥0∞) * (Kp * K₁) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.ofNat_lt_top) (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ENNReal.coe_lt_top)
  obtain ⟨f₁, hf₁, hf₁v, hf₁n⟩ := hi w (hwn.trans_lt hfin)
  have hf₁n' : eLpNorm (wt φ f₁) p dm1 ≤ K * (9 * (Kp * K₁)) :=
    hf₁n.trans (mul_le_mul_right hwn _)
  set f : ℂ → ℂ := fun v ↦ f₀ v - ψ v * f₁ v with hf
  have hfd : DifferentiableOn ℂ f 𝔻 := hf₀.1.sub (hψd.mul hf₁.1)
  have hfn : eLpNorm (wt φ f) p dm1 ≤ (K₁ + K * (9 * (Kp * K₁)) : ℝ≥0) := by
    refine (eLpNorm_wt_sub_mul_le h.weight.continuousOn hψd.continuousOn hf₁.1.continuousOn
      (fun v hv ↦ (hψ1 v hv).le) hp).trans ?_
    push_cast
    exact add_le_add hf₀n hf₁n'
  refine ⟨f, ⟨hfd, hfn.trans_lt ENNReal.coe_lt_top⟩, fun l hl ↦ ?_, ?_, hfn⟩
  · have h1 : ψ l ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hψl l hl))
    simp only [hf, hf₁v l hl, hw, mul_div_cancel₀ _ h1, sub_self]
  · have h1 : ψ z = 0 := discInvolution_self z
    simp only [hf, h1, zero_mul, sub_zero, hf₀z]

end FRS.Disc
