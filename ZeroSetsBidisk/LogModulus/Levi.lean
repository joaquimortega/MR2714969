/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.LogModulus.Basic

/-!
# The Lelong–Poincaré formula on parallel complex lines

For `h` holomorphic in the bidisc and not identically zero, `c ∈ ℂ` and a test function `φ`,

`∫ log |h| · ∑ ξ_j ξ̄_k ∂_j ∂̄_k φ = (π/2) ∫_w ∑_a ord_a(h(·, w + c ·)) φ(a, w + c a) dm(w)`,

with `ξ = (1, c)` (`ZB.integral_log_norm_mul_levi`).  Positivity of `i∂∂̄ log |h|`, its slices
(`c = 0`) and its invariance under multiplication of `h` by a holomorphic function without zeros
all follow from this formula.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Laplacian InnerProductSpace
open scoped ENNReal Topology ComplexConjugate ComplexOrder Distributions Real

namespace ZB

/-! ## Test functions -/

/-- `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ`, `ξ = (1, c)`, as a test function. -/
def testLevi (c : ℂ) (φ : 𝓓(bidisc, ℂ)) : 𝓓(bidisc, ℂ) :=
  testDz 0 (testDzbar 0 φ) + conj c • testDz 0 (testDzbar 1 φ) + c • testDz 1 (testDzbar 0 φ) +
    (c * conj c) • testDz 1 (testDzbar 1 φ)

theorem testLevi_apply (c : ℂ) (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ) :
    testLevi c φ z = levi c φ z := by
  simp [testLevi, levi, coe_testDzbar]

/-- A real locally integrable function on the bidisc times a test function is integrable. -/
theorem integrable_mul_test {u : ℂ × ℂ → ℝ} (hu : LocallyIntegrableOn u bidisc)
    (φ : 𝓓(bidisc, ℂ)) : Integrable fun z ↦ (u z : ℂ) * φ z := by
  have hu' : LocallyIntegrableOn (fun z ↦ (u z : ℂ)) (bidisc : Set (ℂ × ℂ)) := fun z hz ↦ by
    obtain ⟨s, hs, hi⟩ := hu z hz
    exact ⟨s, hs, hi.ofReal⟩
  have hK := φ.hasCompactSupport.isCompact
  have h1 : IntegrableOn (fun z ↦ (u z : ℂ) * φ z) (tsupport φ) :=
    (hu'.integrableOn_compact_subset φ.tsupport_subset hK).mul_continuousOn
      φ.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1 h1
  exact subset_tsupport _ (right_ne_zero_of_mul hz)

theorem setIntegral_mul_test (u : ℂ × ℂ → ℂ) (φ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), u z * φ z = ∫ z, u z * φ z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    rw [φ.zero_on_compl hz]; simp

/-! ## The shear -/

/-- The shear `(λ, w) ↦ (λ, w + c λ)`. -/
def shear (c : ℂ) : ℂ × ℂ ≃ᵐ ℂ × ℂ := (Homeomorph.mk
  { toFun := fun x ↦ (x.1, x.2 + c * x.1)
    invFun := fun x ↦ (x.1, x.2 - c * x.1)
    left_inv := fun x ↦ by simp
    right_inv := fun x ↦ by simp } (by fun_prop) (by fun_prop)).toMeasurableEquiv

theorem measurePreserving_shear (c : ℂ) : MeasurePreserving (shear c) := by
  have h : MeasurePreserving (fun x : ℂ × ℂ ↦ (x.1, x.2 + c * x.1))
      ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y ↦ y + c * x) (by fun_prop)
      (ae_of_all _ fun x ↦ map_add_right_eq_self volume (c * x))
  exact h

/-- For almost every `w`, `h` vanishes identically near no point of the line `λ ↦ (λ, w + c λ)`. -/
theorem ae_order_line_ne_top {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) (c : ℂ) :
    ∀ᵐ w : ℂ, ∀ a ∈ lineSet c w, analyticOrderAt (fun s ↦ h (s, w + c * s)) a ≠ ⊤ := by
  have h1 : ∀ᵐ z : ℂ × ℂ, z ∈ (bidisc : Set (ℂ × ℂ)) → h z ≠ 0 :=
    (ae_restrict_iff' measurableSet_bidisc).1 (ae_ne_zero hh h0)
  have h2 := (measurePreserving_shear c).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ x : ℂ × ℂ, shear c x.swap ∈ (bidisc : Set (ℂ × ℂ)) → h (shear c x.swap) ≠ 0 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℂ))
      (ν := (volume : Measure ℂ))).quasiMeasurePreserving.ae h2
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with w hw a ha htop
  rw [analyticOrderAt_eq_top] at htop
  have h4 : ∀ᶠ s in 𝓝 a, s ∈ lineSet c w ∧ h (s, w + c * s) = 0 :=
    Filter.Eventually.and ((isOpen_lineSet c w).mem_nhds ha) htop
  refine (Measure.measure_pos_of_mem_nhds volume h4).ne' (measure_mono_null (fun s hs ↦ ?_) hw)
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
  exact ⟨hs.1, fun h' ↦ h' hs.2⟩

/-! ## The formula -/

/-- The restriction of a test function to a line. -/
theorem line_test (φ : 𝓓(bidisc, ℂ)) (c w : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s ↦ φ (s, w + c * s)) ∧
      HasCompactSupport (fun s ↦ φ (s, w + c * s)) ∧
      tsupport (fun s ↦ φ (s, w + c * s)) ⊆ lineSet c w := by
  have hcont : Continuous fun s : ℂ ↦ ((s, w + c * s) : ℂ × ℂ) := by fun_prop
  have hsub : tsupport (fun s ↦ φ (s, w + c * s)) ⊆
      (fun s : ℂ ↦ ((s, w + c * s) : ℂ × ℂ)) ⁻¹' tsupport φ :=
    closure_minimal (fun s hs ↦ subset_tsupport _ hs) ((isClosed_tsupport _).preimage hcont)
  refine ⟨φ.contDiff.comp (by fun_prop), ?_, fun s hs ↦ φ.tsupport_subset (hsub hs)⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (φ.hasCompactSupport.isCompact.image continuous_fst) fun s hs ↦ ?_
  exact ⟨(s, w + c * s), subset_tsupport _ hs, rfl⟩

/-- The inner integral of the formula. -/
theorem integral_line {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) {c w : ℂ}
    (hw : ∀ a ∈ lineSet c w, analyticOrderAt (fun s ↦ h (s, w + c * s)) a ≠ ⊤)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ s, (Real.log ‖h (s, w + c * s)‖ : ℂ) * levi c φ (s, w + c * s) =
      π / 2 * ∑ᶠ a, (analyticOrderNatAt (fun s ↦ h (s, w + c * s)) a : ℂ) * φ (a, w + c * a) := by
  obtain ⟨h1, h2, h3⟩ := line_test φ c w
  have h4 := integral_log_norm_mul_laplacian_eq_complex (isOpen_lineSet c w)
    (analyticOnNhd_line hh c w) hw h1 h2 h3
  simp_rw [levi_eq_laplacian_line (contDiff_two φ), ← mul_div_assoc]
  rw [integral_div, h4]
  ring

/-- Fubini on the lines of direction `(1, c)`. -/
theorem integral_eq_integral_line {F : ℂ × ℂ → ℂ} (hF : Integrable F) (c : ℂ) :
    ∫ z, F z = ∫ w, ∫ s, F (s, w + c * s) := by
  have h1 : Integrable (F ∘ shear c) := (measurePreserving_shear c).integrable_comp_of_integrable hF
  rw [← (measurePreserving_shear c).integral_comp', Measure.volume_eq_prod]
  exact integral_prod_symm _ h1

/-- **Lelong–Poincaré on parallel lines.** -/
theorem integral_log_norm_mul_levi {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) (c : ℂ) (φ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), (Real.log ‖h z‖ : ℂ) * levi c φ z =
      ∫ w, π / 2 * ∑ᶠ a, (analyticOrderNatAt (fun s ↦ h (s, w + c * s)) a : ℂ) *
        φ (a, w + c * a) := by
  have hint := integrable_mul_test (locallyIntegrableOn_log_norm_bidisc hh h0) (testLevi c φ)
  have h1 := setIntegral_mul_test (fun z ↦ (Real.log ‖h z‖ : ℂ)) (testLevi c φ)
  simp only [testLevi_apply] at hint h1
  rw [h1, integral_eq_integral_line hint c]
  refine integral_congr_ae ?_
  filter_upwards [ae_order_line_ne_top hh h0 c] with w hw using integral_line hh hw φ

/-- Positivity on lines. -/
theorem integral_log_norm_mul_levi_nonneg {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) (c : ℂ) {φ : 𝓓(bidisc, ℂ)} (hφ : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z in (bidisc : Set (ℂ × ℂ)), (Real.log ‖h z‖ : ℂ) * levi c φ z := by
  rw [integral_log_norm_mul_levi hh h0]
  refine integral_nonneg fun w ↦ mul_nonneg ?_ (finsum_nonneg fun a ↦ mul_nonneg ?_ (hφ _))
  · have h : (0 : ℝ) ≤ π / 2 := by positivity
    simpa using Complex.zero_le_real.2 h
  · exact_mod_cast Nat.zero_le _

/-- `∫ log |f| ∑ ξ_j ξ̄_k ∂_j ∂̄_k φ` only depends on the zeros of `f`. -/
theorem integral_log_norm_mul_levi_congr {f h : ℂ × ℂ → ℂ} (hf : SameZeros f h)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) (c : ℂ) (φ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), (Real.log ‖f z‖ : ℂ) * levi c φ z =
      ∫ z in (bidisc : Set (ℂ × ℂ)), (Real.log ‖h z‖ : ℂ) * levi c φ z := by
  obtain ⟨hfd, hhd, g, hgd, hg⟩ := hf
  obtain ⟨q, hq, hq0⟩ := h0
  have hf0 : ∃ z ∈ bidisc, f z ≠ 0 :=
    ⟨q, hq, by rw [(hg q hq).2]; exact mul_ne_zero (hg q hq).1 hq0⟩
  rw [integral_log_norm_mul_levi hfd hf0, integral_log_norm_mul_levi hhd ⟨q, hq, hq0⟩]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  congr 1
  refine finsum_congr fun a ↦ ?_
  by_cases ha : a ∈ lineSet c w
  · congr 2
    have h1 : (fun s ↦ f (s, w + c * s)) =ᶠ[𝓝 a]
        (fun s ↦ g (s, w + c * s)) * fun s ↦ h (s, w + c * s) :=
      Filter.eventually_of_mem ((isOpen_lineSet c w).mem_nhds ha) fun s hs ↦ (hg _ hs).2
    have hga := analyticOnNhd_line hgd c w a ha
    rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr h1,
      analyticOrderAt_mul hga (analyticOnNhd_line hhd c w a ha),
      hga.analyticOrderAt_eq_zero.2 (hg _ ha).1, zero_add]
  · rw [φ.zero_on_compl ha]
    simp

end ZB
