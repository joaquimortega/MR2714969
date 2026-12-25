/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Local

/-!
# A good radius for Jensen's formula with an `L^p` bound (blueprint M13, D5)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Disc

/-- The zeros in the disc of a holomorphic function with `f 0 ≠ 0` form a countable set. -/
private theorem countable_zeros {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f 𝔻) (h0 : f 0 ≠ 0) :
    (𝔻 ∩ f ⁻¹' {0}).Countable := by
  have han : AnalyticOnNhd ℂ f 𝔻 := hf.analyticOnNhd isOpen_ball
  have h1 := han.preimage_zero_mem_codiscreteWithin h0 (mem_ball_self one_pos)
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
  rw [mem_codiscreteWithin] at h1
  set T := 𝔻 ∩ f ⁻¹' {0} with hT
  have : DiscreteTopology T := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    have h2 := h1 x hx.1
    have e : T = 𝔻 \ (f ⁻¹' {0}ᶜ) := by
      ext y
      simp [hT]
    rw [e]
    exact disjoint_iff.1 h2
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- The radii `[tanh (R/2), tanh ((R+1)/2)]` have mass at least `1`. -/
private theorem one_le_mass {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ Real.pi * (Real.log (1 - Real.tanh (R / 2) ^ 2) -
      Real.log (1 - Real.tanh ((R + 1) / 2) ^ 2)) := by
  have h : ∀ x : ℝ, 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := fun x ↦ by
    have hc := (Real.cosh_pos x).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination Real.cosh_sq_sub_sinh_sq x
  rw [h, h, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
  set x := R / 2 with hx
  have e : (R + 1) / 2 = x + 1 / 2 := by rw [hx]; ring
  rw [e]
  have h1 := Real.exp_one_gt_d9
  have h2 : (1 : ℝ) / 2 ≤ Real.sinh (1 / 2) := Real.self_le_sinh_iff.2 (by norm_num)
  have h3 : 2 / 5 ≤ Real.tanh x := by
    have h4 : Real.exp 1 ≤ Real.exp x * Real.exp x := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by rw [hx]; linarith)
    have h5 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    nlinarith [Real.exp_pos x, Real.exp_pos (-x)]
  have h6 : 6 / 5 * Real.cosh x ≤ Real.cosh (x + 1 / 2) := by
    rw [Real.cosh_add]
    have h7 : Real.sinh x = Real.tanh x * Real.cosh x := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos x).ne']
    have h8 : 1 ≤ Real.cosh (1 / 2) := Real.one_le_cosh _
    have h9 := Real.cosh_pos x
    have h10 : 1 / 5 ≤ Real.tanh x * Real.sinh (1 / 2) := by
      have := mul_le_mul h3 h2 (by norm_num) (le_trans (by norm_num) h3)
      linarith
    rw [h7]
    nlinarith [mul_le_mul_of_nonneg_left h10 h9.le, mul_le_mul_of_nonneg_left h8 h9.le]
  have h11 := Real.log_le_log (mul_pos (by norm_num) (Real.cosh_pos x)) h6
  rw [Real.log_mul (by norm_num) (Real.cosh_pos x).ne'] at h11
  have h12 := Real.one_sub_inv_le_log_of_pos (x := 6 / 5) (by norm_num)
  norm_num at h12
  have h13 := Real.pi_gt_three
  push_cast
  have : 1 / 6 ≤ Real.log (Real.cosh (x + 1 / 2)) - Real.log (Real.cosh x) := by linarith
  nlinarith

/-- The integral of `2 π s / (1 - s²)`. -/
private theorem lintegral_radial {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    ∫⁻ s in Icc a b, ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2)) =
      ENNReal.ofReal (Real.pi * (Real.log (1 - a ^ 2) - Real.log (1 - b ^ 2))) := by
  have hpos : ∀ s ∈ Icc a b, 0 < 1 - s ^ 2 := fun s hs ↦ by
    nlinarith [hs.1, hs.2]
  have hc : ContinuousOn (fun s ↦ 2 * Real.pi * s / (1 - s ^ 2)) (Icc a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ (hpos s hs).ne'
  have hint : IntegrableOn (fun s ↦ 2 * Real.pi * s / (1 - s ^ 2)) (Icc a b) :=
    hc.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      div_nonneg (mul_nonneg (by positivity) (ha.trans hs.1)) (hpos s hs).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  congr 1
  have h : ∀ s ∈ uIcc a b, HasDerivAt (fun s ↦ -(Real.pi * Real.log (1 - s ^ 2)))
      (2 * Real.pi * s / (1 - s ^ 2)) s := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    have h1 := ((((hasDerivAt_pow 2 s).const_sub 1).log (hpos s hs).ne').const_mul Real.pi).neg
    refine h1.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (hc.intervalIntegrable_of_Icc hab)]
  ring

/-- In the circles of radius `s < 1` the Lebesgue measure with density `1 / (1 - |z|²)` is read
in polar coordinates: the weighted circle averages of `(|f| e^{-φ})^q` have integral at most the
`q`-th power of the `L^q(dm1)` norm. -/
private theorem lintegral_circleAverage_wt_le {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f 𝔻) {K q a b : ℝ} (hq : 0 < q) (ha0 : 0 < a) (hb1 : b < 1)
    (hn : ∫⁻ z, ‖wt φ f z‖ₑ ^ q ∂dm1 ≤ ENNReal.ofReal (K ^ q)) :
    AEMeasurable (fun s ↦ ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2) *
        Real.circleAverage (fun z ↦ ‖wt φ f z‖ ^ q) 0 s)) (volume.restrict (Icc a b)) ∧
      ∫⁻ s in Icc a b, ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2) *
        Real.circleAverage (fun z ↦ ‖wt φ f z‖ ^ q) 0 s) ≤ ENNReal.ofReal (K ^ q) := by
  classical
  set m : ℝ → ℝ := fun s ↦ Real.circleAverage (fun z ↦ ‖wt φ f z‖ ^ q) 0 s with hm
  have hwc : ContinuousOn (fun z ↦ ‖wt φ f z‖ ^ q) 𝔻 :=
    (continuousOn_wt hφ hf.continuousOn).norm.rpow_const fun _ _ ↦ Or.inr hq.le
  set F : ℂ → ℝ≥0∞ := 𝔻.piecewise
    (fun z ↦ ENNReal.ofReal (‖wt φ f z‖ ^ q / (1 - ‖z‖ ^ 2))) 0 with hF
  have hFm : Measurable F := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_ball
    refine ENNReal.continuous_ofReal.comp_continuousOn (hwc.div (by fun_prop) fun z hz ↦ ?_)
    exact (one_sub_sq_pos hz).ne'
  have htot : ∫⁻ z in ball (0 : ℂ) 1, F z ≤ ENNReal.ofReal (K ^ q) := by
    refine le_trans (le_of_eq ?_) hn
    rw [dm1, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have h1 := one_sub_sq_pos hz
    rw [hF, piecewise_eq_of_mem _ _ _ hz, Pi.mul_apply, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hcirc : ∀ s ∈ Icc a b, ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2) * m s) =
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi), F (circleMap 0 s θ) := by
    intro s hs
    have hs0 : 0 ≤ s := ha0.le.trans hs.1
    have hs1 : s < 1 := hs.2.trans_lt hb1
    have h1 : 0 < 1 - s ^ 2 := by nlinarith
    have hn' : ∀ θ, ‖circleMap 0 s θ‖ = s := fun θ ↦ by
      rw [norm_circleMap_zero, abs_of_nonneg hs0]
    have hmem : ∀ θ, circleMap 0 s θ ∈ 𝔻 := fun θ ↦ mem_ball_zero_iff.2 (by rw [hn']; exact hs1)
    have hc : Continuous fun θ ↦ ‖wt φ f (circleMap 0 s θ)‖ ^ q :=
      hwc.comp_continuous (continuous_circleMap 0 s) hmem
    have e : ∀ θ, F (circleMap 0 s θ) =
        ENNReal.ofReal (‖wt φ f (circleMap 0 s θ)‖ ^ q / (1 - s ^ 2)) := fun θ ↦ by
      rw [hF, piecewise_eq_of_mem _ _ _ (hmem θ), hn']
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hc.div_const _).integrableOn_Ioc)
      (.of_forall fun θ ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) h1.le),
      ← ENNReal.ofReal_mul hs0, integral_div, ← intervalIntegral.integral_of_le (by positivity)]
    congr 1
    rw [hm]
    simp only [Real.circleAverage_def, smul_eq_mul]
    have := Real.pi_pos.ne'
    field_simp
  constructor
  · have h1 : Measurable fun s : ℝ ↦
        ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi), F (circleMap 0 s θ) := by
      refine (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal s).mul ?_
      have h2 : Measurable fun x : ℝ × ℝ ↦ F (circleMap 0 x.1 x.2) :=
        hFm.comp (by unfold circleMap; fun_prop)
      exact h2.lintegral_prod_right'
    refine h1.aemeasurable.congr ?_
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ (hcirc s hs).symm
  · refine le_trans ?_ htot
    rw [setLIntegral_ball_eq_lintegral_circleMap 0 1 hFm,
      setLIntegral_congr_fun measurableSet_Icc hcirc]
    exact lintegral_mono_set fun s hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans_lt hb1⟩

/-- A radius between `tanh (R/2)` and `tanh ((R+1)/2)` on whose circle `f` has no zeros and the
circle average of `(|f| e^{-φ})^q` is controlled by the `L^q(dm1)` norm. -/
private theorem exists_radius_aux {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f 𝔻) (h0 : f 0 ≠ 0) {K q R : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hR : 1 ≤ R) (hn : ∫⁻ z, ‖wt φ f z‖ₑ ^ q ∂dm1 ≤ ENNReal.ofReal (K ^ q)) :
    ∃ s ∈ Icc (Real.tanh (R / 2)) (Real.tanh ((R + 1) / 2)),
      (∀ z : ℂ, ‖z‖ = s → f z ≠ 0) ∧
      Real.circleAverage (fun z ↦ ‖wt φ f z‖ ^ q) 0 s ≤ K ^ q := by
  set a := Real.tanh (R / 2)
  set b := Real.tanh ((R + 1) / 2)
  have ha0 : 0 < a := tanh_pos_of_pos (by linarith)
  have hab : a < b := Real.tanh_strictMono (by linarith)
  have hb1 : b < 1 := Real.tanh_lt_one _
  have hZ : (Norm.norm '' (𝔻 ∩ f ⁻¹' {0})).Countable := (countable_zeros hf h0).image _
  have hgood : ∀ s ∈ Icc a b, s ∉ Norm.norm '' (𝔻 ∩ f ⁻¹' {0}) → ∀ z : ℂ, ‖z‖ = s → f z ≠ 0 :=
    fun s hs hsn z hz h ↦ hsn ⟨z, ⟨mem_ball_zero_iff.2 (hz ▸ hs.2.trans_lt hb1), h⟩, hz⟩
  by_contra hcon
  push Not at hcon
  set m : ℝ → ℝ := fun s ↦ Real.circleAverage (fun z ↦ ‖wt φ f z‖ ^ q) 0 s
  have hbig : ∀ᵐ s ∂volume.restrict (Icc a b), K ^ q < m s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hZ.ae_notMem volume)]
      with s hs hsn
    exact hcon s hs (hgood s hs hsn)
  obtain ⟨hmeas, hle⟩ : AEMeasurable (fun s ↦ ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2) * m s))
        (volume.restrict (Icc a b)) ∧
      ∫⁻ s in Icc a b, ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2) * m s) ≤
        ENNReal.ofReal (K ^ q) :=
    lintegral_circleAverage_wt_le hφ hf hq ha0 hb1 hn
  set g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2)) with hg
  have hmass : ENNReal.ofReal (K ^ q) ≤ ∫⁻ s in Icc a b, g s * ENNReal.ofReal (K ^ q) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_radial ha0.le hab.le hb1]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_mass hR))
  have hlt : ∫⁻ s in Icc a b, g s * ENNReal.ofReal (K ^ q) <
      ∫⁻ s in Icc a b, ENNReal.ofReal (2 * Real.pi * s / (1 - s ^ 2) * m s) := by
    refine lintegral_strict_mono ?_ hmeas ?_ ?_
    · rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]
      linarith
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_radial ha0.le hab.le hb1]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · filter_upwards [hbig, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (volume.ae_ne a)] with s hs hsI _
      have hs0 : 0 < s := ha0.trans_le hsI.1
      have h1 : 0 < 1 - s ^ 2 := by nlinarith [hsI.2]
      have h2 : 0 < 2 * Real.pi * s / (1 - s ^ 2) := by positivity
      rw [hg, ← ENNReal.ofReal_mul h2.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos h2 ((Real.rpow_pos_of_pos hK q).trans hs))).2
        (mul_lt_mul_of_pos_left hs h2)
  exact absurd (hmass.trans_lt (hlt.trans_le hle)) (lt_irrefl _)

/-- A bound for `log (|f| e^{-φ})` on a circle without zeros, by a function of average at most
`log K`, gives Jensen's bound for the average of `log |f|`. -/
private theorem circleAverage_log_norm_le {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f 𝔻) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hz : ∀ z : ℂ, ‖z‖ = s → f z ≠ 0) {g : ℂ → ℝ} (hg : CircleIntegrable g 0 s) {K : ℝ}
    (hgK : Real.circleAverage g 0 s ≤ Real.log K)
    (hbound : ∀ z : ℂ, ‖z‖ = s → Real.log ‖wt φ f z‖ ≤ g z) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 s ≤
      Real.log K + Real.circleAverage φ 0 s := by
  have hsph : sphere (0 : ℂ) |s| ⊆ 𝔻 := fun z hz' ↦ by
    rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at hz'
    exact mem_ball_zero_iff.2 (hz' ▸ hs1)
  have hf0 : ∀ z ∈ sphere (0 : ℂ) |s|, f z ≠ 0 := fun z hz' ↦
    hz z (by rwa [abs_of_pos hs0, mem_sphere_zero_iff_norm] at hz')
  have hφi : CircleIntegrable φ 0 s := (hφ.mono hsph).circleIntegrable'
  have hlf : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 s :=
    (((hf.continuousOn.mono hsph).norm).log fun z hz' ↦
      norm_ne_zero_iff.2 (hf0 z hz')).circleIntegrable'
  have h1 : Real.circleAverage ((fun z ↦ Real.log ‖f z‖) - φ) 0 s ≤
      Real.circleAverage g 0 s := by
    refine Real.circleAverage_mono (hlf.sub hφi) hg fun z hz' ↦ ?_
    have h2 := hf0 z hz'
    rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at hz'
    have h3 := hbound z hz'
    rw [norm_wt, Real.log_mul (norm_ne_zero_iff.2 h2) (Real.exp_pos _).ne', Real.log_exp] at h3
    simpa [sub_eq_add_neg] using h3
  rw [Real.circleAverage_sub hlf hφi] at h1
  linarith

/-- D5: the choice of the radius. For `p < ∞` the mean over a ring of radii loses nothing. -/
theorem exists_radius {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : DifferentiableOn ℂ f 𝔻) (h0 : f 0 ≠ 0) {K R : ℝ} (hK : 0 < K)
    (hR : 1 ≤ R) (hn : eLpNorm (wt φ f) p dm1 ≤ ENNReal.ofReal K) :
    ∃ s ∈ Icc (Real.tanh (R / 2)) (Real.tanh ((R + 1) / 2)), 0 < s ∧ s < 1 ∧
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 s ≤
        Real.log K + Real.circleAverage φ 0 s := by
  have ha0 : 0 < Real.tanh (R / 2) := tanh_pos_of_pos (by linarith)
  -- it is enough to bound `log (|f| e^{-φ})` on the circle by an integrable function
  have main : ∀ s ∈ Icc (Real.tanh (R / 2)) (Real.tanh ((R + 1) / 2)),
      (∀ z : ℂ, ‖z‖ = s → f z ≠ 0) → ∀ g : ℂ → ℝ, CircleIntegrable g 0 s →
      Real.circleAverage g 0 s ≤ Real.log K →
      (∀ z : ℂ, ‖z‖ = s → Real.log ‖wt φ f z‖ ≤ g z) →
      ∃ s ∈ Icc (Real.tanh (R / 2)) (Real.tanh ((R + 1) / 2)), 0 < s ∧ s < 1 ∧
        Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 s ≤
          Real.log K + Real.circleAverage φ 0 s := by
    intro s hs hz g hg hgK hbound
    have hs0 : 0 < s := ha0.trans_le hs.1
    have hs1 : s < 1 := hs.2.trans_lt (Real.tanh_lt_one _)
    exact ⟨s, hs, hs0, hs1, circleAverage_log_norm_le hφ hf hs0 hs1 hz hg hgK hbound⟩
  rcases eq_or_ne p ∞ with rfl | hpt
  · have hsup : ∀ z ∈ 𝔻, ‖wt φ f z‖ ≤ K := by
      intro z hz
      rw [eLpNorm_top_wt hφ hf.continuousOn] at hn
      have h1 := (le_iSup₂ (f := fun v (_ : v ∈ 𝔻) ↦ ENNReal.ofReal (‖f v‖ * Real.exp (-φ v)))
        z hz).trans hn
      rw [norm_wt]
      exact (ENNReal.ofReal_le_ofReal_iff hK.le).1 h1
    have hZ : (Norm.norm '' (𝔻 ∩ f ⁻¹' {0})).Countable := (countable_zeros hf h0).image _
    have hab : Real.tanh (R / 2) < Real.tanh ((R + 1) / 2) := Real.tanh_strictMono (by linarith)
    obtain ⟨s, hsZ, hs⟩ := (hZ.dense_compl ℝ).exists_between hab
    have hs1 : s < 1 := hs.2.trans (Real.tanh_lt_one _)
    have hz : ∀ z : ℂ, ‖z‖ = s → f z ≠ 0 := fun z hz h ↦
      hsZ ⟨z, ⟨mem_ball_zero_iff.2 (hz ▸ hs1), h⟩, hz⟩
    refine main s (Ioo_subset_Icc_self hs) hz (fun _ ↦ Real.log K)
      (circleIntegrable_const _ _ _) (Real.circleAverage_const _ _ _).le fun z hzs ↦ ?_
    have hzD : z ∈ 𝔻 := mem_ball_zero_iff.2 (hzs ▸ hs1)
    refine Real.log_le_log ?_ (hsup z hzD)
    rw [norm_wt]
    exact mul_pos (norm_pos_iff.2 (hz z hzs)) (Real.exp_pos _)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set q := p.toReal with hq'
  have hI : ∫⁻ z, ‖wt φ f z‖ₑ ^ q ∂dm1 ≤ ENNReal.ofReal (K ^ q) := by
    have hm : AEStronglyMeasurable (wt φ f) dm1 :=
      ((continuousOn_wt hφ hf.continuousOn).aestronglyMeasurable measurableSet_ball).mono_ac
        dm1_absolutelyContinuous
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm, ← hq'] at hn
    have h1 := ENNReal.rpow_le_rpow hn hq.le
    rwa [one_div, ENNReal.rpow_inv_rpow hq.ne', ENNReal.ofReal_rpow_of_pos hK] at h1
  obtain ⟨s, hs, hz, hm⟩ := exists_radius_aux hφ hf h0 hK hq hR hI
  have hs0 : 0 < s := ha0.trans_le hs.1
  have hs1 : s < 1 := hs.2.trans_lt (Real.tanh_lt_one _)
  have hsph : sphere (0 : ℂ) |s| ⊆ 𝔻 := fun z hz' ↦ by
    rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at hz'
    exact mem_ball_zero_iff.2 (hz' ▸ hs1)
  set u : ℂ → ℝ := fun z ↦ ‖wt φ f z‖ ^ q with hu
  have hui : CircleIntegrable u 0 s :=
    (((continuousOn_wt hφ hf.continuousOn).norm.rpow_const fun _ _ ↦ Or.inr hq.le).mono
      hsph).circleIntegrable'
  have hKq := Real.rpow_pos_of_pos hK q
  set g : ℂ → ℝ := fun z ↦ (q⁻¹ * (K ^ q)⁻¹) • u z + (Real.log K - q⁻¹) with hg
  have hgi : CircleIntegrable g 0 s :=
    (hui.const_smul (a := q⁻¹ * (K ^ q)⁻¹)).add (circleIntegrable_const _ _ _)
  refine main s hs hz g hgi ?_ fun z hzs ↦ ?_
  · have h1 : Real.circleAverage g 0 s =
        (q⁻¹ * (K ^ q)⁻¹) * Real.circleAverage u 0 s + (Real.log K - q⁻¹) := by
      have hg' : g = (q⁻¹ * (K ^ q)⁻¹) • u + fun _ ↦ (Real.log K - q⁻¹) := rfl
      rw [hg', Real.circleAverage_add (hui.const_smul (a := q⁻¹ * (K ^ q)⁻¹))
        (circleIntegrable_const _ _ _), Real.circleAverage_const]
      congr 1
      exact Real.circleAverage_smul
    have h2 : (q⁻¹ * (K ^ q)⁻¹) * Real.circleAverage u 0 s ≤ q⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
      rw [mul_assoc, inv_mul_cancel₀ hKq.ne', mul_one]
    linarith
  · have : z ∈ 𝔻 := mem_ball_zero_iff.2 (hzs ▸ hs1)
    have h1 : 0 < ‖wt φ f z‖ := by
      rw [norm_wt]
      exact mul_pos (norm_pos_iff.2 (hz z hzs)) (Real.exp_pos _)
    have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos h1 q) hKq)
    rw [Real.log_div (Real.rpow_pos_of_pos h1 q).ne' hKq.ne', Real.log_rpow h1,
      Real.log_rpow hK] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hq.le)
    rw [mul_sub, inv_mul_cancel_left₀ hq.ne', inv_mul_cancel_left₀ hq.ne'] at h3
    simp only [hg, hu, smul_eq_mul]
    have e : q⁻¹ * (‖wt φ f z‖ ^ q / K ^ q - 1) =
        q⁻¹ * (K ^ q)⁻¹ * ‖wt φ f z‖ ^ q - q⁻¹ := by ring
    linarith

end FRS.Disc
