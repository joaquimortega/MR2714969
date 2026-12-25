/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.MeasureTheory.Integral.PolarCoord
public import TauCeti.MeasureTheory.Integral.Circle.Average
public import TauCeti.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The logarithm of the modulus of a holomorphic function of one variable

* `ZB.lintegral_abs_log_norm_le`: the local `L¹` bound of `log |g|` on a disc in terms of an upper
  bound of `|g|` and of the value of `|g|` at the centre;
* `ZB.integral_log_norm_mul_laplacian_eq`: `Δ log |g| = 2π ∑ ord_a(g) δ_a` on any open set, for
  test functions with real values, and `ZB.integral_log_norm_mul_laplacian_eq_complex` for
  complex-valued ones.

## Provenance

`ZB.exists_log_norm_ae_eq` and `ZB.integral_log_norm_mul_laplacian_eq` are adapted from
`BrunaOrtegaCerda/Zeros/LogModulus.lean` of the formalization of MR1612330 (same author), where
they are stated on the unit disc for a zero sequence.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open scoped ENNReal Topology Real Distributions

namespace ZB

/-! ## Local factorization -/

/-- **Local factorization.** Near a compact subset `K` of an open set `U` on which `g` is
holomorphic and vanishes to infinite order at no point, `log |g| = ∑ ord_u(g) log |z - u| + log |G|`
almost everywhere, with a finite sum and `G` holomorphic without zeros. -/
theorem exists_log_norm_ae_eq {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤) :
    ∃ (V : Set ℂ) (F : Finset ℂ) (G : ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ AnalyticOnNhd ℂ G V ∧
      (∀ z ∈ V, G z ≠ 0) ∧
      (∀ᵐ z ∂(volume.restrict V), Real.log ‖g z‖ =
        ∑ u ∈ F, (analyticOrderNatAt g u : ℝ) * Real.log ‖z - u‖ + Real.log ‖G z‖) ∧
      ∀ u ∈ V, analyticOrderNatAt g u ≠ 0 → u ∈ F := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  have hfan : AnalyticOnNhd ℂ g K' := hg.mono hK'U
  have h2 : ∀ u : K', meromorphicOrderAt g u ≠ ⊤ := fun u ↦ by
    rw [(hfan u u.property).meromorphicOrderAt_eq]
    simpa using hne u (hK'U u.property)
  have hdiv : ∀ u ∈ K', MeromorphicOn.divisor g K' u = analyticOrderNatAt g u := fun u hu ↦ by
    exact hfan.meromorphicOn.divisor_eq_analyticOrderNatAt (hfan u hu) hu
  have h3 : (MeromorphicOn.divisor g K').support.Finite :=
    (MeromorphicOn.divisor g K').finiteSupport hK'
  obtain ⟨G, hG1, hG2, hG3⟩ := hfan.meromorphicOn.extract_zeros_poles h2 h3
  have hlog := MeromorphicOn.extract_zeros_poles_log hG2 hG3
  refine ⟨interior K', h3.toFinset, G, isOpen_interior, hKK', interior_subset.trans hK'U,
    hG1.mono interior_subset, fun z hz ↦ hG2 ⟨z, interior_subset hz⟩, ?_, fun u hu hn ↦ ?_⟩
  · have hae := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ))
      hK'.measurableSet hlog
    filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hae] with z hz
    rw [hz, Pi.add_apply]
    congr 1
    rw [finsum_eq_sum_of_support_subset _ (s := h3.toFinset), Finset.sum_apply]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huU : u ∈ K' := (MeromorphicOn.divisor g K').supportWithinDomain (h3.mem_toFinset.1 hu)
      simp [hdiv u huU]
    · intro u hu
      rw [Finset.mem_coe, h3.mem_toFinset, Function.mem_support]
      intro h0
      apply hu
      ext x
      simp [h0]
  · rw [h3.mem_toFinset, Function.mem_support, hdiv u (interior_subset hu)]
    exact_mod_cast hn

/-- `log |z - u|` is locally integrable. -/
theorem locallyIntegrable_log_norm_sub (u : ℂ) :
    LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z - u‖) := by
  simpa only [norm_sub_rev u] using TauCeti.locallyIntegrable_log_norm_sub (μ := volume) u

/-- `log |g|` is locally integrable on an open set where `g` is holomorphic and has no zero of
infinite order. -/
theorem locallyIntegrableOn_log_norm {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤) :
    LocallyIntegrableOn (fun z ↦ Real.log ‖g z‖) U := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK ↦ ?_
  obtain ⟨V, F, G, -, hKV, -, hG1, hG2, hae, -⟩ := exists_log_norm_ae_eq hU hK hKU hg hne
  have h1 : LocallyIntegrable
      (fun z : ℂ ↦ ∑ u ∈ F, (analyticOrderNatAt g u : ℝ) * Real.log ‖z - u‖) :=
    locallyIntegrable_finsetSum F fun u _ ↦
      (locallyIntegrable_log_norm_sub u).smul (analyticOrderNatAt g u : ℝ)
  have h2 : ContinuousOn (fun z ↦ Real.log ‖G z‖) V :=
    ContinuousOn.log hG1.continuousOn.norm fun z hz ↦ norm_ne_zero_iff.2 (hG2 z hz)
  have h3 : IntegrableOn (fun z : ℂ ↦ ∑ u ∈ F, (analyticOrderNatAt g u : ℝ) * Real.log ‖z - u‖ +
      Real.log ‖G z‖) K :=
    (h1.integrableOn_isCompact hK).add ((h2.mono hKV).integrableOn_compact hK)
  refine h3.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKV hae] with z hz using hz.symm

/-! ## The local integrability estimate -/

/-- Sub-mean value property: `π r² log |g(c)| ≤ ∫_{D(c, r)} log |g|`. -/
theorem log_norm_le_integral_closedBall {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (closedBall c r)) (hc : g c ≠ 0)
    (hint : IntegrableOn (fun z ↦ Real.log ‖g z‖) (closedBall c r)) :
    π * r ^ 2 * Real.log ‖g c‖ ≤ ∫ z in closedBall c r, Real.log ‖g z‖ := by
  have hball : closedBall c r = {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} := by
    ext z
    simp [dist_eq_norm]
  have hcst : IntegrableOn (fun _ : ℂ ↦ Real.log ‖g c‖) (closedBall c r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hnonneg : 0 ≤ ∫ z in closedBall c r, (Real.log ‖g z‖ - Real.log ‖g c‖) := by
    have hgi' := hint.sub hcst
    simp only [Pi.sub_def] at hgi'
    rw [hball] at hgi' ⊢
    rw [TauCeti.integral_annulus_eq_integral_circleMap le_rfl hr.le hgi']
    refine intervalIntegral.integral_nonneg hr.le fun s hs ↦ smul_nonneg hs.1 ?_
    have hsr : closedBall c |s| ⊆ closedBall c r :=
      closedBall_subset_closedBall (by rw [abs_of_nonneg hs.1]; exact hs.2)
    have hci : CircleIntegrable (fun z ↦ Real.log ‖g z‖) c s :=
      ((hg.mono hsr).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have h := TauCeti.circleAverage_eq_integral_neg_pi_pi
      (f := fun z ↦ Real.log ‖g z‖ - Real.log ‖g c‖) (c := c) (R := s)
    rw [Real.circleAverage_fun_sub hci (circleIntegrable_const _ _ _), Real.circleAverage_const,
      eq_inv_smul_iff₀ (by positivity)] at h
    rw [← h]
    exact smul_nonneg (by positivity)
      (sub_nonneg.2 ((hg.mono hsr).log_norm_le_circleAverage_log_norm hc))
  rw [integral_sub hint hcst, setIntegral_const, smul_eq_mul, sub_nonneg] at hnonneg
  have hvol : volume.real (closedBall c r) = π * r ^ 2 := by
    simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hr.le, mul_comm]
  rwa [hvol] at hnonneg

/-- If `|g| ≤ M` on `D(c, r)` and `g c ≠ 0`, then
`∫_{D(c, r)} |log |g|| ≤ π r² (2 log M - log |g(c)|)`. -/
theorem lintegral_abs_log_norm_le {g : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hg : AnalyticOnNhd ℂ g (ball c R)) (hc : g c ≠ 0)
    (hbd : ∀ z ∈ closedBall c r, ‖g z‖ ≤ M) :
    ∫⁻ z in closedBall c r, ‖Real.log ‖g z‖‖ₑ ≤
      ENNReal.ofReal (π * r ^ 2 * (2 * Real.log M - Real.log ‖g c‖)) := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hcR : c ∈ ball c R := mem_ball_self (hr.trans hrR)
  have hne : ∀ z ∈ ball c R, analyticOrderAt g z ≠ ⊤ := fun z hz ↦
    hg.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c R).isPreconnected hcR hz
      (by simp [(hg c hcR).analyticOrderAt_eq_zero.2 hc])
  have hint : IntegrableOn (fun z ↦ Real.log ‖g z‖) (closedBall c r) :=
    (locallyIntegrableOn_log_norm isOpen_ball hg hne).integrableOn_compact_subset hsub
      (isCompact_closedBall c r)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hcst : IntegrableOn (fun _ : ℂ ↦ 2 * Real.log M) (closedBall c r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hvol : volume.real (closedBall c r) = π * r ^ 2 := by
    simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hr.le, mul_comm]
  have hle : ∀ z ∈ closedBall c r, ‖Real.log ‖g z‖‖ ≤ 2 * Real.log M - Real.log ‖g z‖ := by
    intro z hz
    have h1 : Real.log ‖g z‖ ≤ Real.log M := by
      rcases eq_or_ne (g z) 0 with h0 | h0
      · simpa [h0] using hlogM
      · exact Real.log_le_log (norm_pos_iff.2 h0) (hbd z hz)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h0 : 0 ≤ᵐ[volume.restrict (closedBall c r)]
      fun z ↦ 2 * Real.log M - Real.log ‖g z‖ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact (norm_nonneg _).trans (hle z hz)
  calc ∫⁻ z in closedBall c r, ‖Real.log ‖g z‖‖ₑ
      ≤ ∫⁻ z in closedBall c r, ENNReal.ofReal (2 * Real.log M - Real.log ‖g z‖) := by
        refine setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hle z hz)
    _ = ENNReal.ofReal (∫ z in closedBall c r, (2 * Real.log M - Real.log ‖g z‖)) :=
        (ofReal_integral_eq_lintegral_ofReal (hcst.sub hint) h0).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub hcst hint, setIntegral_const, hvol, smul_eq_mul, mul_sub]
        linarith [log_norm_le_integral_closedBall hr (hg.mono hsub) hc hint]

/-! ## The Laplacian of `log |g|` -/

/-- `∫ log |z - u| Δχ(z) dm(z) = 2π χ(u)`. -/
theorem integral_log_norm_sub_mul_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (u : ℂ) :
    ∫ z, Real.log ‖z - u‖ * Δ χ z = 2 * π * χ u := by
  have h := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hχ hc u
  simp only [TauCeti.planarNewtonianKernel_def] at h
  have h1 : ∀ z, Real.log ‖z - u‖ * Δ χ z =
      -(2 * π) * (Δ χ z * (-(2 * π)⁻¹ * Real.log ‖z - u‖)) := fun z ↦ by
    field_simp
  simp_rw [h1]
  rw [integral_const_mul, h]
  ring

/-- `log |G|` is weakly harmonic if `G` is holomorphic without zeros. -/
theorem integral_log_norm_mul_laplacian_eq_zero {V : Set ℂ} (hV : IsOpen V) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G V) (hne : ∀ z ∈ V, G z ≠ 0) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) :
    ∫ z, Real.log ‖G z‖ * Δ χ z = 0 := by
  have hharm : HarmonicOnNhd (fun z ↦ Real.log ‖G z‖) ((⟨V, hV⟩ : TopologicalSpace.Opens ℂ)) :=
    fun z hz ↦ (hG z hz).harmonicAt_log_norm (hne z hz)
  have h := (hharm.weaklyHarmonicOn (μ := volume)).integral_laplacian_smul_eq_zero
    ⟨χ, hχ, hc, hs⟩
  simpa [mul_comm] using h

/-- **`Δ log |g| = 2π ∑ ord_a(g) δ_a`** on an open set `U` where `g` is holomorphic and has no zero
of infinite order. -/
theorem integral_log_norm_mul_laplacian_eq {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    ∫ z, Real.log ‖g z‖ * Δ χ z = 2 * π * ∑ᶠ a, (analyticOrderNatAt g a : ℝ) * χ a := by
  obtain ⟨V, F, G, hV, hKV, -, hG1, hG2, hae, hF⟩ := exists_log_norm_ae_eq hU hc hs hg hne
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hΔ (W : TopologicalSpace.Opens ℂ) (hW : tsupport χ ⊆ W) (f : ℂ → ℝ)
      (hf : LocallyIntegrableOn f W) : Integrable fun z ↦ f z * Δ χ z := by
    simpa [mul_comm] using
      (LineDeriv.laplacianCLM ℝ ℂ 𝓓(W, ℝ) ⟨χ, hχ, hc, hW⟩).integrable_smul hf
  have hΔ0 : ∀ z ∉ V, Δ χ z = 0 := fun z hz ↦ by
    simpa using (LineDeriv.laplacianCLM ℝ ℂ 𝓓((⟨V, hV⟩ : TopologicalSpace.Opens ℂ), ℝ)
      ⟨χ, hχ, hc, hKV⟩).zero_on_compl hz
  have hlogint : ∀ u : ℂ, Integrable fun z ↦ Real.log ‖z - u‖ * Δ χ z := fun u ↦
    hΔ ⊤ (subset_univ _) _ ((locallyIntegrable_log_norm_sub u).locallyIntegrableOn _)
  have hGint : Integrable fun z ↦ Real.log ‖G z‖ * Δ χ z := by
    refine hΔ ⟨V, hV⟩ hKV _ (ContinuousOn.locallyIntegrableOn ?_ hV.measurableSet)
    exact ContinuousOn.log hG1.continuousOn.norm fun z hz ↦ norm_ne_zero_iff.2 (hG2 z hz)
  have h1 : ∫ z, Real.log ‖g z‖ * Δ χ z = ∫ z, (∑ u ∈ F, (analyticOrderNatAt g u : ℝ) *
      (Real.log ‖z - u‖ * Δ χ z) + Real.log ‖G z‖ * Δ χ z) := by
    refine integral_congr_ae ?_
    rw [ae_restrict_iff' hV.measurableSet] at hae
    filter_upwards [hae] with z hz
    by_cases hzV : z ∈ V
    · rw [hz hzV, add_mul, Finset.sum_mul]
      simp_rw [mul_assoc]
    · simp [hΔ0 z hzV]
  rw [h1, integral_add (integrable_finsetSum _ fun u _ ↦ (hlogint u).const_mul _) hGint,
    integral_finsetSum _ fun u _ ↦ (hlogint u).const_mul _,
    integral_log_norm_mul_laplacian_eq_zero hV hG1 hG2 hχ hc hKV, add_zero,
    finsum_eq_sum_of_support_subset (s := F), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_const_mul, integral_log_norm_sub_mul_laplacian hχ2 hc u]
    ring
  · intro u hu
    rw [Function.mem_support] at hu
    have h1 : χ u ≠ 0 := right_ne_zero_of_mul hu
    have h2 : analyticOrderNatAt g u ≠ 0 := by
      intro h; simp [h] at hu
    exact hF u (hKV (subset_tsupport _ h1)) h2

/-- The support of `a ↦ ord_a(g) χ(a)` is finite. -/
theorem finite_support_order_mul {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) : {a ∈ K | analyticOrderNatAt g a ≠ 0}.Finite := by
  obtain ⟨V, F, G, -, hKV, -, -, -, -, hF⟩ := exists_log_norm_ae_eq hU hK hKU hg hne
  exact F.finite_toSet.subset fun a ha ↦ hF a (hKV ha.1) ha.2

/-- **`Δ log |g| = 2π ∑ ord_a(g) δ_a`**, for complex-valued test functions. -/
theorem integral_log_norm_mul_laplacian_eq_complex {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤) {χ : ℂ → ℂ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    ∫ z, (Real.log ‖g z‖ : ℂ) * Δ χ z = 2 * π * ∑ᶠ a, (analyticOrderNatAt g a : ℂ) * χ a := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have key (l : ℂ →L[ℝ] ℝ) : Integrable (fun z ↦ Real.log ‖g z‖ * l (Δ χ z)) ∧
      ∫ z, Real.log ‖g z‖ * l (Δ χ z) =
        2 * π * ∑ᶠ a, (analyticOrderNatAt g a : ℝ) * l (χ a) := by
    have hl0 : l 0 = 0 := map_zero l
    have hls : tsupport (l ∘ χ) ⊆ U := (tsupport_comp_subset hl0 χ).trans hs
    have hlc : HasCompactSupport (l ∘ χ) := hc.comp_left hl0
    have hlχ := l.contDiff.comp hχ
    have hΔ : ∀ z, Δ (l ∘ χ) z = l (Δ χ z) := fun z ↦
      hχ2.contDiffAt.laplacian_CLM_comp_left
    have h1 := integral_log_norm_mul_laplacian_eq hU hg hne hlχ hlc hls
    simp only [hΔ, Function.comp_apply] at h1
    refine ⟨?_, h1⟩
    have h2 := (LineDeriv.laplacianCLM ℝ ℂ 𝓓((⟨U, hU⟩ : TopologicalSpace.Opens ℂ), ℝ)
      ⟨l ∘ χ, hlχ, hlc, hls⟩).integrable_smul (locallyIntegrableOn_log_norm hU hg hne)
    simpa [mul_comm, hΔ] using h2
  obtain ⟨hi1, he1⟩ := key Complex.reCLM
  obtain ⟨hi2, he2⟩ := key Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hi1 he1 hi2 he2
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, ∀ a ∈ tsupport χ, analyticOrderNatAt g a ≠ 0 → a ∈ S :=
    ⟨(finite_support_order_mul hU hg hne hc.isCompact hs).toFinset, fun a h1 h2 ↦ by
      simpa using ⟨h1, h2⟩⟩
  have hsupp : (Function.support fun a ↦ (analyticOrderNatAt g a : ℂ) * χ a) ⊆ S := by
    intro a ha
    have h1 : χ a ≠ 0 := right_ne_zero_of_mul ha
    have h2 : (analyticOrderNatAt g a : ℂ) ≠ 0 := left_ne_zero_of_mul ha
    exact hS a (subset_tsupport _ h1) (by exact_mod_cast h2)
  have hdec : ∀ z, (Real.log ‖g z‖ : ℂ) * Δ χ z = ((Real.log ‖g z‖ * (Δ χ z).re : ℝ) : ℂ) +
      ((Real.log ‖g z‖ * (Δ χ z).im : ℝ) : ℂ) * Complex.I := fun z ↦ by
    conv_lhs => rw [← Complex.re_add_im (Δ χ z)]
    push_cast
    ring
  simp_rw [hdec]
  rw [integral_add hi1.ofReal (hi2.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, he1, he2,
    finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset _ (s := S)
      (fun a ha ↦ hsupp (fun h ↦ ha (by simpa using congrArg Complex.re h))),
    finsum_eq_sum_of_support_subset _ (s := S)
      (fun a ha ↦ hsupp (fun h ↦ ha (by simpa using congrArg Complex.im h)))]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (χ a)]
  ring

end ZB
