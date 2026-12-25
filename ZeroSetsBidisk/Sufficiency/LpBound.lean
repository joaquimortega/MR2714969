/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Sufficiency.Mass

/-!
# The explicit solution and its `Lᵖ` bound

The solution of `i ∂∂̄u = Θ` is `u = A + B + 2 Re C`, with

* `A(z) = ∫ m(ζ, z₁) dκ₁^{z₂}(ζ)` (`ZB.solA`);
* `B(z) = ∫_D h(w, z₁) ∫ m(ζ, z₂) dκ₂^w(ζ) dm(w)` (`ZB.solB`);
* `C(z) = ∫ t(ζ₁, z₁) conj t(ζ₂, z₂) dθ₁₂(ζ)` (`ZB.solC`).

This file proves `‖u‖_p ≤ C ‖f‖_p` with `f = sliceMass κ₁ κ₂ ε`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {κ₁ κ₂ : Kernel ℂ ℂ}

/-! ## The solution -/

/-- The first term of the solution. -/
@[expose] noncomputable def solA (κ₁ : Kernel ℂ ℂ) (z : ℂ × ℂ) : ℝ := ∫ ζ, mKer ζ z.1 ∂κ₁ z.2

/-- The second term of the solution. -/
@[expose] noncomputable def solB (κ₂ : Kernel ℂ ℂ) (z : ℂ × ℂ) : ℝ :=
  ∫ w in disc, hKer w z.1 * ∫ ζ, mKer ζ z.2 ∂κ₂ w

/-- The mixed term of the solution. -/
@[expose] noncomputable def solC (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ)
    (z : ℂ × ℂ) : ℂ :=
  ∫ ζ, tKer ζ.1 z.1 * conj (tKer ζ.2 z.2) * H 0 1 ζ ∂σ

/-- The explicit solution of `i ∂∂̄u = Θ`. -/
@[expose] noncomputable def sol (κ₁ κ₂ : Kernel ℂ ℂ) (σ : Measure (ℂ × ℂ))
    (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ :=
  solA κ₁ z + solB κ₂ z + 2 * (solC σ H z).re

/-! ## Measurability -/

theorem stronglyMeasurable_solA [IsSFiniteKernel κ₁] : StronglyMeasurable (solA κ₁) := by
  have h : StronglyMeasurable fun q : (ℂ × ℂ) × ℂ ↦ mKer q.2 q.1.1 :=
    (measurable_mKer.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).stronglyMeasurable
  exact h.integral_kernel_prod_right' (κ := κ₁.comap Prod.snd measurable_snd)

theorem stronglyMeasurable_solB [IsSFiniteKernel κ₂] : StronglyMeasurable (solB κ₂) := by
  have h1 : StronglyMeasurable fun q : ℂ × ℂ ↦ ∫ ζ, mKer ζ q.2 ∂κ₂ q.1 :=
    stronglyMeasurable_solA (κ₁ := κ₂) |>.comp_measurable measurable_swap
  have h2 : StronglyMeasurable fun q : (ℂ × ℂ) × ℂ ↦
      hKer q.2 q.1.1 * ∫ ζ, mKer ζ q.1.2 ∂κ₂ q.2 :=
    (measurable_hKer.comp (measurable_snd.prodMk
      (measurable_fst.comp measurable_fst))).stronglyMeasurable.mul
      (h1.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact h2.integral_prod_right'

theorem stronglyMeasurable_solC (h : IsDensity Θ σ H) : StronglyMeasurable (solC σ H) := by
  have := h.sigmaFinite
  have h1 : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      tKer q.2.1 q.1.1 * conj (tKer q.2.2 q.1.2) * H 0 1 q.2 :=
    ((measurable_tKer_comp (by fun_prop) (by fun_prop)).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_tKer_comp (by fun_prop) (by fun_prop)))).mul
      ((h.measurable 0 1).comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right' (ν := σ)

theorem stronglyMeasurable_sol [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] (h : IsDensity Θ σ H) :
    StronglyMeasurable (sol κ₁ κ₂ σ H) :=
  (stronglyMeasurable_solA.add stronglyMeasurable_solB).add
    (stronglyMeasurable_const.mul
      (Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_solC h)))

/-! ## Potentials along the slices -/

/-- The kernel `ρ(ζ)³ / |1 - ζ̄ z|³`. -/
@[expose] noncomputable def cubeKer (ζ z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3)

theorem measurable_eNorm_mKer : Measurable (Function.uncurry fun ζ z ↦ ‖mKer ζ z‖ₑ) :=
  measurable_mKer.eNorm

theorem measurable_cubeKer : Measurable (Function.uncurry cubeKer) := by
  unfold cubeKer Function.uncurry rho; fun_prop

theorem measurable_cubeKer_comp {X : Type*} [MeasurableSpace X] {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ cubeKer (f x) (g x) :=
  (measurable_cubeKer.comp (hf.prodMk hg) :)

/-- `(w, z) ↦ ∫ k(ζ, z) dκ_w(ζ)` is measurable. -/
theorem measurable_slicePotential {κ : Kernel ℂ ℂ} [IsSFiniteKernel κ] {k : ℂ → ℂ → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) :
    Measurable fun q : ℂ × ℂ ↦ ∫⁻ ζ, k ζ q.2 ∂κ q.1 := by
  have h : Measurable fun q : (ℂ × ℂ) × ℂ ↦ k q.2 q.1.2 :=
    hk.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact h.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)

theorem lintegral_slicePotential_rpow_le {p : ℝ} {ε : ℝ} {k : ℂ → ℂ → ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, k ζ z ∂μ) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p)
    {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    ∫⁻ w in disc, ∫⁻ z in disc, (∫⁻ ζ, k ζ z ∂κ w) ^ p ≤
      C * ∫⁻ w in disc, ∫⁻ z in disc, κ w (pdisc ε z) ^ p := by
  have := hκ.isSFiniteKernel
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun w ↦ hC (κ w) inferInstance (hκ.measure_compl w)

theorem measurable_bKer_slicePotential {κ : Kernel ℂ ℂ} [IsSFiniteKernel κ] {k : ℂ → ℂ → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) :
    Measurable fun z : ℂ × ℂ ↦ ∫⁻ w in disc, bKer w z.1 * ∫⁻ ζ, k ζ z.2 ∂κ w := by
  have h1 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ ∫⁻ ζ, k ζ q.1.2 ∂κ q.2 :=
    (measurable_slicePotential (κ := κ) hk).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h2 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ bKer q.2 q.1.1 :=
    measurable_bKer_comp measurable_snd (measurable_fst.comp measurable_fst)
  exact (h2.mul h1).lintegral_prod_right'

/-- The operator with kernel `b` in the parameter of the slices, composed with a potential along
the slices. -/
theorem lintegral_bKer_slicePotential_rpow_le {p : ℝ} {ε : ℝ} {k : ℂ → ℂ → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) {C B : ℝ≥0}
    (hC : ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, k ζ z ∂μ) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p)
    (hB : ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p ≤ B * ∫⁻ z in disc, g z ^ p)
    {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    ∫⁻ z in disc, ∫⁻ x in disc, (∫⁻ w in disc, bKer w x * ∫⁻ ζ, k ζ z ∂κ w) ^ p ≤
      B * (C * ∫⁻ w in disc, ∫⁻ z in disc, κ w (pdisc ε z) ^ p) := by
  have := hκ.isSFiniteKernel
  have hm := measurable_slicePotential (κ := κ) hk
  calc ∫⁻ z in disc, ∫⁻ x in disc, (∫⁻ w in disc, bKer w x * ∫⁻ ζ, k ζ z ∂κ w) ^ p
      ≤ ∫⁻ z in disc, B * ∫⁻ w in disc, (∫⁻ ζ, k ζ z ∂κ w) ^ p :=
        lintegral_mono fun z ↦ hB _ (hm.comp measurable_prodMk_right)
    _ = B * ∫⁻ z in disc, ∫⁻ w in disc, (∫⁻ ζ, k ζ z ∂κ w) ^ p :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ = B * ∫⁻ w in disc, ∫⁻ z in disc, (∫⁻ ζ, k ζ z ∂κ w) ^ p := by
        rw [lintegral_lintegral_swap]
        exact ((hm.comp measurable_swap).pow_const p).aemeasurable
    _ ≤ _ := by gcongr; exact lintegral_slicePotential_rpow_le hC hκ

/-! ## Majorants -/

/-- The majorant of `A`. -/
@[expose] noncomputable def majA (κ₁ : Kernel ℂ ℂ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ‖mKer ζ z.1‖ₑ ∂κ₁ z.2

/-- The majorant of `B`. -/
@[expose] noncomputable def majB (κ₂ : Kernel ℂ ℂ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ w in disc, bKer w z.1 * ∫⁻ ζ, ‖mKer ζ z.2‖ₑ ∂κ₂ w

/-- The majorant of `C`. -/
@[expose] noncomputable def majC (κ₁ κ₂ : Kernel ℂ ℂ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  (∫⁻ w in disc, bKer w z.2 * ∫⁻ ζ, cubeKer ζ z.1 ∂κ₁ w) +
    ∫⁻ w in disc, bKer w z.1 * ∫⁻ ζ, cubeKer ζ z.2 ∂κ₂ w

theorem enorm_solA_le (z : ℂ × ℂ) : ‖solA κ₁ z‖ₑ ≤ majA κ₁ z :=
  eNorm_integral_le_lintegral_eNorm _

theorem exists_enorm_solB_le : ∃ C : ℝ≥0, ∀ (κ₂ : Kernel ℂ ℂ), ∀ z ∈ bidisc,
    ‖solB κ₂ z‖ₑ ≤ C * majB κ₂ z := by
  obtain ⟨C, hC⟩ := exists_abs_hKer_le
  refine ⟨C, fun κ₂ z hz ↦ ?_⟩
  rw [majB, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_disc).2 (ae_of_all _ fun w hw ↦ ?_))
  rw [eNorm_mul, ← mul_assoc]
  gcongr
  · rw [bKer, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC w hw z.1 hz.1)
  · exact eNorm_integral_le_lintegral_eNorm _

/-- Positivity: `2 ρ₀ ρ₁ |H₀₁| ≤ ρ₀² H₀₀ + ρ₁² H₁₁`. -/
theorem IsDensity.two_mul_norm_le (h : IsDensity Θ σ H) (a b : ℝ) (ζ : ℂ × ℂ) :
    2 * (a * b * ‖H 0 1 ζ‖) ≤ a ^ 2 * ‖H 0 0 ζ‖ + b ^ 2 * ‖H 1 1 ζ‖ := by
  have h2 := h.norm_sq_le ζ
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (a ^ 2 * ‖H 0 0 ζ‖ - b ^ 2 * ‖H 1 1 ζ‖),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (a * b))]

/-- The pointwise estimate behind the bound of the mixed term. -/
theorem exists_enorm_tKer_mul_le : ∃ C : ℝ≥0, ∀ {Θ : ClosedPositiveCurrent}
    {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}, IsDensity Θ σ H →
    ∀ z ∈ bidisc, ∀ ζ ∈ bidisc,
    ‖tKer ζ.1 z.1 * conj (tKer ζ.2 z.2) * H 0 1 ζ‖ₑ ≤
      C * (bKer ζ.2 z.2 * cubeKer ζ.1 z.1 * ‖H 0 0 ζ‖ₑ +
        bKer ζ.1 z.1 * cubeKer ζ.2 z.2 * ‖H 1 1 ζ‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_norm_tKer_le
  refine ⟨C * C, fun {Θ σ H} h z hz ζ hζ ↦ ?_⟩
  have r0 := (rho_pos hζ.1).le
  have r1 := (rho_pos hζ.2).le
  have t0 := hC ζ.1 hζ.1 z.1 hz.1
  have t1 := hC ζ.2 hζ.2 z.2 hz.2
  have key := h.two_mul_norm_le (rho ζ.1) (rho ζ.2) ζ
  have hreal : ‖tKer ζ.1 z.1 * conj (tKer ζ.2 z.2) * H 0 1 ζ‖ ≤ (C * C : ℝ≥0) *
      (rho ζ.2 / ‖1 - conj ζ.2 * z.2‖ ^ 3 * (rho ζ.1 ^ 3 / ‖1 - conj ζ.1 * z.1‖ ^ 3) *
        ‖H 0 0 ζ‖ + rho ζ.1 / ‖1 - conj ζ.1 * z.1‖ ^ 3 *
        (rho ζ.2 ^ 3 / ‖1 - conj ζ.2 * z.2‖ ^ 3) * ‖H 1 1 ζ‖) := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖tKer ζ.1 z.1‖ * ‖tKer ζ.2 z.2‖ * ‖H 0 1 ζ‖
        ≤ (C * (rho ζ.1 ^ 2 / ‖1 - conj ζ.1 * z.1‖ ^ 3)) *
          (C * (rho ζ.2 ^ 2 / ‖1 - conj ζ.2 * z.2‖ ^ 3)) * ‖H 0 1 ζ‖ := by gcongr
      _ = (C * C : ℝ≥0) * (rho ζ.1 / ‖1 - conj ζ.1 * z.1‖ ^ 3 *
          (rho ζ.2 / ‖1 - conj ζ.2 * z.2‖ ^ 3) * (rho ζ.1 * rho ζ.2 * ‖H 0 1 ζ‖)) := by
          push_cast; ring
      _ ≤ (C * C : ℝ≥0) * (rho ζ.1 / ‖1 - conj ζ.1 * z.1‖ ^ 3 *
          (rho ζ.2 / ‖1 - conj ζ.2 * z.2‖ ^ 3) *
          (rho ζ.1 ^ 2 * ‖H 0 0 ζ‖ + rho ζ.2 ^ 2 * ‖H 1 1 ζ‖)) := by
          have : 0 ≤ rho ζ.1 * rho ζ.2 * ‖H 0 1 ζ‖ := by positivity
          gcongr; linarith
      _ = _ := by ring
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, bKer, cubeKer, bKer,
    cubeKer, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

theorem exists_enorm_solC_le : ∃ C : ℝ≥0, ∀ {Θ : ClosedPositiveCurrent}
    {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {κ₁ κ₂ : Kernel ℂ ℂ},
    IsDensity Θ σ H → IsSlicing Θ κ₁ κ₂ → ∀ z ∈ bidisc,
    ‖solC σ H z‖ₑ ≤ C * majC κ₁ κ₂ z := by
  obtain ⟨C, hC⟩ := exists_enorm_tKer_mul_le
  refine ⟨C, fun {Θ σ H κ₁ κ₂} h hκ z hz ↦ ?_⟩
  have hb1 : Measurable fun ζ : ℂ × ℂ ↦ bKer ζ.2 z.2 * cubeKer ζ.1 z.1 :=
    (measurable_bKer_comp measurable_snd measurable_const).mul
      (measurable_cubeKer_comp measurable_fst measurable_const)
  have hb2 : Measurable fun ζ : ℂ × ℂ ↦ bKer ζ.1 z.1 * cubeKer ζ.2 z.2 :=
    (measurable_bKer_comp measurable_fst measurable_const).mul
      (measurable_cubeKer_comp measurable_snd measurable_const)
  have hb3 : Measurable fun ζ : ℂ × ℂ ↦ bKer ζ.2 z.2 * cubeKer ζ.1 z.1 * ‖H 0 0 ζ‖ₑ :=
    hb1.mul (h.measurable 0 0).eNorm
  calc ‖solC σ H z‖ₑ
      ≤ ∫⁻ ζ, ‖tKer ζ.1 z.1 * conj (tKer ζ.2 z.2) * H 0 1 ζ‖ₑ ∂σ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ ζ, C * (bKer ζ.2 z.2 * cubeKer ζ.1 z.1 * ‖H 0 0 ζ‖ₑ +
          bKer ζ.1 z.1 * cubeKer ζ.2 z.2 * ‖H 1 1 ζ‖ₑ) ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h.ae_mem] with ζ hζ
          using hC h z hz ζ hζ
    _ = C * (∫⁻ ζ, bKer ζ.2 z.2 * cubeKer ζ.1 z.1 * ‖H 0 0 ζ‖ₑ ∂σ +
          ∫⁻ ζ, bKer ζ.1 z.1 * cubeKer ζ.2 z.2 * ‖H 1 1 ζ‖ₑ ∂σ) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left hb3]
    _ = C * majC κ₁ κ₂ z := by
        rw [hκ.lintegral_left h hb1, hκ.lintegral_right h hb2, majC]
        congr 2
        · refine lintegral_congr fun w ↦ ?_
          exact lintegral_const_mul (bKer w z.2)
            (measurable_cubeKer_comp (g := fun _ ↦ z.1) measurable_id' measurable_const)
        · refine lintegral_congr fun w ↦ ?_
          exact lintegral_const_mul (bKer w z.1)
            (measurable_cubeKer_comp (g := fun _ ↦ z.2) measurable_id' measurable_const)

/-! ## The `Lᵖ` bound -/

theorem ENNReal_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := by
        gcongr
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 ^ p * max a b ^ p := ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
    _ ≤ _ := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

/-- Both slice terms are controlled by `f = sliceMass κ₁ κ₂ ε`. -/
theorem lintegral_kernel_pdisc_rpow_le_sliceMass (h₁ : IsSliceKernel κ₁) (h₂ : IsSliceKernel κ₂)
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) :
    ∫⁻ w in disc, ∫⁻ z in disc, κ₁ w (pdisc ε z) ^ p ≤
        ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p ∧
      ∫⁻ w in disc, ∫⁻ z in disc, κ₂ w (pdisc ε z) ^ p ≤
        ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p := by
  have := h₁.isSFiniteKernel
  have := h₂.isSFiniteKernel
  have hm₁ : Measurable fun z : ℂ × ℂ ↦ κ₁ z.2 (pdisc ε z.1) ^ p :=
    ((measurable_kernel_pdisc' κ₁ ε).comp measurable_swap).pow_const p
  have hm₂ : Measurable fun z : ℂ × ℂ ↦ κ₂ z.1 (pdisc ε z.2) ^ p :=
    (measurable_kernel_pdisc' κ₂ ε).pow_const p
  rw [← lintegral_bidisc_symm hm₁, ← lintegral_bidisc hm₂]
  exact ⟨lintegral_mono fun z ↦ ENNReal.rpow_le_rpow le_self_add (by linarith),
    lintegral_mono fun z ↦ ENNReal.rpow_le_rpow le_add_self (by linarith)⟩

theorem lintegral_majA_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ₁ κ₂ : Kernel ℂ ℂ, IsSliceKernel κ₁ → IsSliceKernel κ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), majA κ₁ z ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p := by
  obtain ⟨C, hC⟩ := lintegral_potential_rpow_le hp hε0 hε1
  refine ⟨C, fun κ₁ κ₂ h₁ h₂ ↦ ?_⟩
  have := h₁.isSFiniteKernel
  have hm : Measurable fun z : ℂ × ℂ ↦ majA κ₁ z ^ p :=
    ((measurable_slicePotential (κ := κ₁) measurable_eNorm_mKer).comp measurable_swap).pow_const p
  rw [lintegral_bidisc_symm hm]
  refine (lintegral_slicePotential_rpow_le (k := fun ζ z ↦ ‖mKer ζ z‖ₑ) hC h₁).trans ?_
  gcongr
  exact (lintegral_kernel_pdisc_rpow_le_sliceMass h₁ h₂ hp ε).1

theorem lintegral_majB_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ₁ κ₂ : Kernel ℂ ℂ, IsSliceKernel κ₁ → IsSliceKernel κ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), majB κ₂ z ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p := by
  obtain ⟨C, hC⟩ := lintegral_potential_rpow_le hp hε0 hε1
  obtain ⟨B, hB⟩ := lintegral_bKer_rpow_le hp
  refine ⟨B * C, fun κ₁ κ₂ h₁ h₂ ↦ ?_⟩
  have := h₂.isSFiniteKernel
  have hm : Measurable fun z : ℂ × ℂ ↦ majB κ₂ z ^ p :=
    (measurable_bKer_slicePotential measurable_eNorm_mKer).pow_const p
  rw [lintegral_bidisc_symm hm, ENNReal.coe_mul, mul_assoc]
  refine (lintegral_bKer_slicePotential_rpow_le (k := fun ζ z ↦ ‖mKer ζ z‖ₑ)
    measurable_eNorm_mKer hC hB h₂).trans ?_
  gcongr
  exact (lintegral_kernel_pdisc_rpow_le_sliceMass h₁ h₂ hp ε).2

theorem lintegral_majC_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ₁ κ₂ : Kernel ℂ ℂ, IsSliceKernel κ₁ → IsSliceKernel κ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), majC κ₁ κ₂ z ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p := by
  obtain ⟨C, hC⟩ := lintegral_cubePotential_rpow_le hp hε0 hε1
  obtain ⟨B, hB⟩ := lintegral_bKer_rpow_le hp
  have h2 : ((2 : ℝ≥0) ^ p : ℝ≥0) = (2 : ℝ≥0∞) ^ p := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by linarith)]; rfl
  refine ⟨2 ^ p * (B * C + B * C), fun κ₁ κ₂ h₁ h₂ ↦ ?_⟩
  have := h₁.isSFiniteKernel
  have := h₂.isSFiniteKernel
  have hm₁ : Measurable fun z : ℂ × ℂ ↦
      (∫⁻ w in disc, bKer w z.2 * ∫⁻ ζ, cubeKer ζ z.1 ∂κ₁ w) ^ p :=
    ((measurable_bKer_slicePotential measurable_cubeKer).comp measurable_swap).pow_const p
  have hm₂ : Measurable fun z : ℂ × ℂ ↦
      (∫⁻ w in disc, bKer w z.1 * ∫⁻ ζ, cubeKer ζ z.2 ∂κ₂ w) ^ p :=
    (measurable_bKer_slicePotential measurable_cubeKer).pow_const p
  have hS := lintegral_kernel_pdisc_rpow_le_sliceMass h₁ h₂ hp ε
  calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), majC κ₁ κ₂ z ^ p
      ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), 2 ^ p *
          ((∫⁻ w in disc, bKer w z.2 * ∫⁻ ζ, cubeKer ζ z.1 ∂κ₁ w) ^ p +
            (∫⁻ w in disc, bKer w z.1 * ∫⁻ ζ, cubeKer ζ z.2 ∂κ₂ w) ^ p) :=
        lintegral_mono fun z ↦ ENNReal_add_rpow_le hp _ _
    _ = 2 ^ p * ((∫⁻ z₁ in disc, ∫⁻ z₂ in disc,
            (∫⁻ w in disc, bKer w z₂ * ∫⁻ ζ, cubeKer ζ z₁ ∂κ₁ w) ^ p) +
          ∫⁻ z₂ in disc, ∫⁻ z₁ in disc,
            (∫⁻ w in disc, bKer w z₁ * ∫⁻ ζ, cubeKer ζ z₂ ∂κ₂ w) ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_left hm₁, lintegral_bidisc hm₁,
          lintegral_bidisc_symm hm₂]
    _ ≤ 2 ^ p * ((B * (C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p)) +
          B * (C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p)) := by
        gcongr
        · exact (lintegral_bKer_slicePotential_rpow_le measurable_cubeKer hC hB h₁).trans
            (by gcongr; exact hS.1)
        · exact (lintegral_bKer_slicePotential_rpow_le measurable_cubeKer hC hB h₂).trans
            (by gcongr; exact hS.2)
    _ = _ := by rw [ENNReal.coe_mul, h2, ENNReal.coe_add, ENNReal.coe_mul]; ring

/-- **The `Lᵖ` bound** of the explicit solution. -/
theorem exists_lintegral_sol_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
      {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {κ₁ κ₂ : Kernel ℂ ℂ},
      IsDensity Θ σ H → IsSlicing Θ κ₁ κ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖sol κ₁ κ₂ σ H z‖ₑ ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p := by
  obtain ⟨A, hA⟩ := lintegral_majA_rpow_le hp hε0 hε1
  obtain ⟨B, hB⟩ := lintegral_majB_rpow_le hp hε0 hε1
  obtain ⟨C, hC⟩ := lintegral_majC_rpow_le hp hε0 hε1
  obtain ⟨b, hb⟩ := exists_enorm_solB_le
  obtain ⟨c, hc⟩ := exists_enorm_solC_le
  have hp0 : 0 ≤ p := by linarith
  have h2 : ∀ r : ℝ≥0, ((r ^ p : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) ^ p := fun r ↦
    ENNReal.coe_rpow_of_nonneg _ hp0
  refine ⟨2 ^ p * (2 ^ p * (A + b ^ p * B) + (2 * c) ^ p * C), fun {Θ σ H κ₁ κ₂} h hκ ↦ ?_⟩
  have := hκ.left.isSFiniteKernel
  have := hκ.right.isSFiniteKernel
  have hmA : Measurable fun z ↦ majA κ₁ z ^ p :=
    ((measurable_slicePotential (κ := κ₁) measurable_eNorm_mKer).comp measurable_swap).pow_const p
  have hmB : Measurable fun z ↦ majB κ₂ z ^ p :=
    (measurable_bKer_slicePotential measurable_eNorm_mKer).pow_const p
  have hpt : ∀ z ∈ bidisc, ‖sol κ₁ κ₂ σ H z‖ₑ ^ p ≤
      2 ^ p * (2 ^ p * (majA κ₁ z ^ p + b ^ p * majB κ₂ z ^ p) +
        (2 * c) ^ p * majC κ₁ κ₂ z ^ p) := by
    intro z hz
    have h3 : ‖2 * (solC σ H z).re‖ₑ ≤ 2 * c * majC κ₁ κ₂ z := by
      rw [eNorm_mul, mul_assoc]
      refine mul_le_mul' (le_of_eq (by simp [Real.eNorm_eq_ofReal_abs]))
        (le_trans ?_ (hc h hκ z hz))
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
    calc ‖sol κ₁ κ₂ σ H z‖ₑ ^ p
        ≤ ((majA κ₁ z + b * majB κ₂ z) + 2 * c * majC κ₁ κ₂ z) ^ p := by
          refine ENNReal.rpow_le_rpow ?_ hp0
          refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans ?_) h3)
          exact add_le_add (enorm_solA_le z) (hb κ₂ z hz)
      _ ≤ 2 ^ p * ((majA κ₁ z + b * majB κ₂ z) ^ p + (2 * c * majC κ₁ κ₂ z) ^ p) :=
          ENNReal_add_rpow_le hp _ _
      _ ≤ 2 ^ p * (2 ^ p * (majA κ₁ z ^ p + (b * majB κ₂ z) ^ p) +
            (2 * c * majC κ₁ κ₂ z) ^ p) := by
          gcongr; exact ENNReal_add_rpow_le hp _ _
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  have t2 : (2 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 (by simp)
  have tb : (b : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 (by simp)
  have tc : (2 * c : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 (by finiteness)
  have hmAB : Measurable fun z ↦
      (2 : ℝ≥0∞) ^ p * (majA κ₁ z ^ p + (b : ℝ≥0∞) ^ p * majB κ₂ z ^ p) :=
    (hmA.add (hmB.const_mul ((b : ℝ≥0∞) ^ p))).const_mul ((2 : ℝ≥0∞) ^ p)
  calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖sol κ₁ κ₂ σ H z‖ₑ ^ p
      ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), 2 ^ p * (2 ^ p * (majA κ₁ z ^ p + b ^ p * majB κ₂ z ^ p) +
          (2 * c) ^ p * majC κ₁ κ₂ z ^ p) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_bidisc).2 (ae_of_all _ hpt))
    _ = 2 ^ p * (2 ^ p * ((∫⁻ z in (bidisc : Set (ℂ × ℂ)), majA κ₁ z ^ p) +
          b ^ p * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), majB κ₂ z ^ p) +
          (2 * c) ^ p * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), majC κ₁ κ₂ z ^ p) := by
        rw [lintegral_const_mul' _ _ t2, lintegral_add_left hmAB, lintegral_const_mul' _ _ t2,
          lintegral_add_left hmA, lintegral_const_mul' _ _ tb, lintegral_const_mul' _ _ tc]
    _ ≤ 2 ^ p * (2 ^ p * ((A * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p) +
          b ^ p * (B * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p)) +
          (2 * c) ^ p * (C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p)) := by
        gcongr
        · exact hA κ₁ κ₂ hκ.left hκ.right
        · exact hB κ₁ κ₂ hκ.left hκ.right
        · exact hC κ₁ κ₂ hκ.left hκ.right
    _ = _ := by
        simp only [ENNReal.coe_mul, ENNReal.coe_add, h2, ENNReal.coe_ofNat]; ring

end ZB
