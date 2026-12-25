/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Sufficiency.Decay

/-!
# Pairing the explicit solution with a test function

Under the weighted Blaschke condition (`ZB.HasMass`), Fubini's theorem gives

`∫ u ψ dm = θ₁₁(M₁ψ) + θ₂₂(H₁M₂ψ) + θ₁₂(T₁T̄₂ψ) + θ₂₁(T̄₁T₂ψ)`

for every test function `ψ` (`ZB.integral_sol_mul`; paper indices).
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Distributions

namespace ZB

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {κ₁ κ₂ : Kernel ℂ ℂ}

/-! ## The weighted mass -/

/-- `∫ ρ_j ρ_k |H_jk| dσ < ∞` for all `j, k`. -/
@[expose] def HasMass (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) : Prop :=
  ∀ j k, ∫⁻ ζ, ENNReal.ofReal (rho (coord j ζ) * rho (coord k ζ)) * ‖H j k ζ‖ₑ ∂σ < ∞

theorem hasMass_of_lt_top (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂)
    (hW : (∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w) +
        ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ₂ w < ∞) : HasMass σ H := by
  obtain ⟨hW₁, hW₂⟩ := ENNReal.add_lt_top.1 hW
  have hm₁ : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho ζ.1 ^ 2) :=
    ((measurable_rho.comp measurable_fst).pow_const 2).ennreal_ofReal
  have hm₂ : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho ζ.2 ^ 2) :=
    ((measurable_rho.comp measurable_snd).pow_const 2).ennreal_ofReal
  have h0 : ∫⁻ ζ, ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ ∂σ < ∞ := by
    rw [hκ.lintegral_left h hm₁]; exact hW₁
  have h1 : ∫⁻ ζ, ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ ∂σ < ∞ := by
    rw [hκ.lintegral_right h hm₂]; exact hW₂
  have h01 : ∫⁻ ζ, ENNReal.ofReal (rho ζ.1 * rho ζ.2) * ‖H 0 1 ζ‖ₑ ∂σ < ∞ := by
    have hs : ∫⁻ ζ, (ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ +
        ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ) ∂σ < ∞ := by
      have hm : Measurable fun ζ ↦ ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ :=
        hm₁.mul (h.measurable 0 0).eNorm
      rw [lintegral_add_left hm]
      exact ENNReal.add_lt_top.2 ⟨h0, h1⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hs
    filter_upwards [h.ae_mem] with ζ hζ
    have r0 := (rho_pos hζ.1).le
    have r1 := (rho_pos hζ.2).le
    have key := h.two_mul_norm_le (rho ζ.1) (rho ζ.2) ζ
    have hn : 0 ≤ rho ζ.1 * rho ζ.2 * ‖H 0 1 ζ‖ := by positivity
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro j k
  fin_cases j <;> fin_cases k
  · simpa [coord, sq] using h0
  · simpa [coord] using h01
  · have : ∀ ζ, ‖H 1 0 ζ‖ₑ = ‖H 0 1 ζ‖ₑ := fun ζ ↦ by
      rw [← h.conj_symm 0 1, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
    refine lt_of_eq_of_lt (lintegral_congr fun ζ ↦ ?_) h01
    change ENNReal.ofReal (rho ζ.2 * rho ζ.1) * ‖H 1 0 ζ‖ₑ = _
    rw [this, mul_comm (rho ζ.2)]
  · simpa [coord, sq] using h1

/-- The exponent of `ρ_l` in the weight `ρ_j ρ_k`. -/
@[expose] def wexp (l j k : Fin 2) : ℕ := (if j = l then 1 else 0) + if k = l then 1 else 0

theorem rho_pow_wexp (j k : Fin 2) (ζ : ℂ × ℂ) :
    rho ζ.1 ^ wexp 0 j k * rho ζ.2 ^ wexp 1 j k = rho (coord j ζ) * rho (coord k ζ) := by
  fin_cases j <;> fin_cases k <;> simp [wexp, coord] <;> ring

theorem lintegral_enorm_mul_lt_top (h : IsDensity Θ σ H) (hm : HasMass σ H) {j k : Fin 2}
    {F : ℂ × ℂ → ℂ} (hF : Decay (wexp 0 j k) (wexp 1 j k) F) :
    ∫⁻ ζ, ‖F ζ * H j k ζ‖ₑ ∂σ < ∞ := by
  obtain ⟨C, hC⟩ := hF
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦ C *
    (ENNReal.ofReal (rho (coord j ζ) * rho (coord k ζ)) * ‖H j k ζ‖ₑ)) ?_) ?_
  · filter_upwards [h.ae_mem] with ζ hζ
    have := hC ζ hζ
    rw [rho_pow_wexp] at this
    rw [eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hm j k)

theorem integrable_mul_of_decay (h : IsDensity Θ σ H) (hm : HasMass σ H) {j k : Fin 2}
    {F : ℂ × ℂ → ℂ} (hF : Decay (wexp 0 j k) (wexp 1 j k) F) (hFm : AEStronglyMeasurable F σ) :
    Integrable (fun ζ ↦ F ζ * H j k ζ) σ :=
  ⟨hFm.mul (h.measurable j k).aestronglyMeasurable, lintegral_enorm_mul_lt_top h hm hF⟩

/-! ## The slices as integrals against the density -/

/-- The composition of the Lebesgue measure and the slices is `θ₁₁` (coordinates swapped). -/
theorem map_swap_compProd_left (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) :
    ((volume.restrict disc) ⊗ₘ κ₁).map Prod.swap = σ.withDensity fun ζ ↦ ‖H 0 0 ζ‖ₑ := by
  have := hκ.left.isSFiniteKernel
  ext A hA
  rw [Measure.map_apply measurable_swap hA, Measure.compProd_apply (measurable_swap hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have h1 := hκ.lintegral_left h (F := A.indicator 1) (measurable_one.indicator hA)
  calc _ = ∫⁻ w in disc, ∫⁻ ζ, A.indicator 1 (ζ, w) ∂κ₁ w := by
        refine lintegral_congr fun w ↦ ?_
        have hA' : MeasurableSet ((fun ζ ↦ (ζ, w)) ⁻¹' A) := measurable_prodMk_right hA
        exact (lintegral_indicator_one hA').symm
    _ = _ := by
        rw [← h1]
        refine lintegral_congr fun ζ ↦ ?_
        by_cases hζ : ζ ∈ A <;> simp [hζ]

/-- The composition of the Lebesgue measure and the slices is `θ₂₂`. -/
theorem compProd_right (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) :
    (volume.restrict disc) ⊗ₘ κ₂ = σ.withDensity fun ζ ↦ ‖H 1 1 ζ‖ₑ := by
  have := hκ.right.isSFiniteKernel
  ext A hA
  rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA]
  have h1 := hκ.lintegral_right h (F := A.indicator 1) (measurable_one.indicator hA)
  calc _ = ∫⁻ w in disc, ∫⁻ ζ, A.indicator 1 (w, ζ) ∂κ₂ w := by
        refine lintegral_congr fun w ↦ ?_
        have hA' : MeasurableSet (Prod.mk w ⁻¹' A) := measurable_prodMk_left hA
        exact (lintegral_indicator_one hA').symm
    _ = _ := by
        rw [← h1]
        refine lintegral_congr fun ζ ↦ ?_
        by_cases hζ : ζ ∈ A <;> simp [hζ]

theorem integral_withDensity_diag (h : IsDensity Θ σ H) (j : Fin 2) (F : ℂ × ℂ → ℂ) :
    ∫ ζ, F ζ ∂(σ.withDensity fun ζ ↦ ‖H j j ζ‖ₑ) = ∫ ζ, F ζ * H j j ζ ∂σ := by
  have hH : ∀ ζ, F ζ * H j j ζ = (‖H j j ζ‖ₑ).toReal • F ζ := fun ζ ↦ by
    rw [toReal_eNorm, Complex.real_smul, ← h.diag_eq j ζ, mul_comm]
  simp only [hH]
  exact integral_withDensity_eq_integral_toReal_smul (h.measurable j j).eNorm
    (ae_of_all _ fun ζ ↦ eNorm_lt_top) _

theorem lintegral_withDensity_diag (h : IsDensity Θ σ H) (j : Fin 2) {F : ℂ × ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ζ, F ζ ∂(σ.withDensity fun ζ ↦ ‖H j j ζ‖ₑ) = ∫⁻ ζ, F ζ * ‖H j j ζ‖ₑ ∂σ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (h.measurable j j).eNorm hF]
  exact lintegral_congr fun ζ ↦ mul_comm _ _

/-- A function bounded by the weight `ρ_j²` has finite integral for the measure `θ_jj`. -/
theorem lintegral_diag_lt_top (h : IsDensity Θ σ H) (hm : HasMass σ H) (j : Fin 2) (C : ℝ≥0)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : ∀ ζ ∈ bidisc, F ζ ≤ C * ENNReal.ofReal (rho (coord j ζ) ^ 2)) :
    ∫⁻ ζ, F ζ ∂(σ.withDensity fun ζ ↦ ‖H j j ζ‖ₑ) < ∞ := by
  have hme : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho (coord j ζ) * rho (coord j ζ)) := by
    have : Measurable (coord j) := by
      unfold coord; split_ifs
      · exact measurable_fst
      · exact measurable_snd
    exact ((measurable_rho.comp this).mul (measurable_rho.comp this)).ennreal_ofReal
  have hae : ∀ᵐ ζ ∂(σ.withDensity fun ζ ↦ ‖H j j ζ‖ₑ), ζ ∈ bidisc :=
    (withDensity_absolutelyContinuous _ _).ae_le h.ae_mem
  calc ∫⁻ ζ, F ζ ∂(σ.withDensity fun ζ ↦ ‖H j j ζ‖ₑ)
      ≤ ∫⁻ ζ, C * ENNReal.ofReal (rho (coord j ζ) * rho (coord j ζ))
          ∂(σ.withDensity fun ζ ↦ ‖H j j ζ‖ₑ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ζ hζ
        rw [← sq]; exact hF ζ hζ
    _ = C * ∫⁻ ζ, ENNReal.ofReal (rho (coord j ζ) * rho (coord j ζ)) * ‖H j j ζ‖ₑ ∂σ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_withDensity_diag h j hme]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (hm j j)

/-! ## Fubini -/

/-- Fubini's theorem for `z ↦ ∫ K(z, y) dν(y)` against a function `ψ` on the bidisc. -/
theorem integral_mul_eq_of_lintegral_lt_top {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] {K : (ℂ × ℂ) × Y → ℂ} (hK : Measurable K) {ψ : ℂ × ℂ → ℂ} (hψ : Measurable ψ)
    (hfin : ∫⁻ y, (∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖K (z, y) * ψ z‖ₑ) ∂ν < ∞) :
    (∀ᵐ z ∂volume.restrict (bidisc : Set (ℂ × ℂ)), Integrable (fun y ↦ K (z, y) * ψ z) ν) ∧
    IntegrableOn (fun z ↦ (∫ y, K (z, y) ∂ν) * ψ z) bidisc ∧
    ∫ z in (bidisc : Set (ℂ × ℂ)), (∫ y, K (z, y) ∂ν) * ψ z =
      ∫ y, (∫ z in (bidisc : Set (ℂ × ℂ)), K (z, y) * ψ z) ∂ν := by
  have hm : Measurable fun q : (ℂ × ℂ) × Y ↦ K q * ψ q.1 := hK.mul (hψ.comp measurable_fst)
  have hi : Integrable (fun q : (ℂ × ℂ) × Y ↦ K q * ψ q.1)
      ((volume.restrict (bidisc : Set (ℂ × ℂ))).prod ν) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
    exact hfin
  have h1 : ∀ z, (∫ y, K (z, y) ∂ν) * ψ z = ∫ y, K (z, y) * ψ z ∂ν := fun z ↦
    (integral_mul_const _ _).symm
  refine ⟨hi.prod_right_ae, ?_, ?_⟩
  · simp only [h1]; exact hi.integral_prod_left
  · simp only [h1]
    exact integral_integral_swap hi

theorem measurable_opFst {k : ℂ → ℂ → ℂ} (hk : Measurable (Function.uncurry k)) {F : ℂ × ℂ → ℂ}
    (hF : Measurable F) : Measurable (opFst k F) := by
  have h1 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ k q.1.1 q.2 :=
    hk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ F (q.2, q.1.2) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_opSnd {k : ℂ → ℂ → ℂ} (hk : Measurable (Function.uncurry k)) {F : ℂ × ℂ → ℂ}
    (hF : Measurable F) : Measurable (opSnd k F) :=
  (measurable_opFst hk (hF.comp measurable_swap)).comp measurable_swap

/-- The absolute version of `k₁ ⊗ k₂` acting on a test function. -/
theorem lintegral_tensor_le {k₁ k₂ : ℂ → ℂ → ℂ} {a b : ℕ} (hk₁ : KernelDecay k₁ a)
    (hk₂ : KernelDecay k₂ b) (ψ : 𝓓(bidisc, ℂ)) : ∃ C : ℝ≥0, ∀ ζ ∈ bidisc,
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖k₁ ζ.1 z.1 * k₂ ζ.2 z.2 * ψ z‖ₑ ≤
        C * ENNReal.ofReal (rho ζ.1 ^ a * rho ζ.2 ^ b) := by
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨K₀, h₀, K₁, h₁, hc₀, hc₁, hz⟩ := exists_compact_testFunction ψ
  obtain ⟨C₀, hC₀⟩ := hk₁.lintegral_le K₀ h₀ hc₀
  obtain ⟨C₁, hC₁⟩ := hk₂.lintegral_le K₁ h₁ hc₁
  refine ⟨M.toNNReal * C₀ * C₁, fun ζ hζ ↦ ?_⟩
  have hr := (rho_pos hζ.1).le
  have hm₁ : Measurable fun w ↦ ‖k₁ ζ.1 w‖ₑ := (hk₁.measurable.comp measurable_prodMk_left).eNorm
  have hm₂ : Measurable fun w ↦ ‖k₂ ζ.2 w‖ₑ := (hk₂.measurable.comp measurable_prodMk_left).eNorm
  calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖k₁ ζ.1 z.1 * k₂ ζ.2 z.2 * ψ z‖ₑ
      ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (K₀ ×ˢ K₁).indicator
          (fun z ↦ M.toNNReal * (‖k₁ ζ.1 z.1‖ₑ * ‖k₂ ζ.2 z.2‖ₑ)) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hzK : z ∈ K₀ ×ˢ K₁
        · rw [indicator_of_mem hzK, eNorm_mul, eNorm_mul, mul_comm]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hM z)
        · have : ψ z = 0 := hz z (not_and_or.1 hzK)
          simp [this]
    _ ≤ ∫⁻ z in K₀ ×ˢ K₁, M.toNNReal * (‖k₁ ζ.1 z.1‖ₑ * ‖k₂ ζ.2 z.2‖ₑ) := by
        rw [lintegral_indicator (hc₀.measurableSet.prod hc₁.measurableSet)]
        exact lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl
    _ = M.toNNReal * ((∫⁻ w in K₀, ‖k₁ ζ.1 w‖ₑ) * ∫⁻ w in K₁, ‖k₂ ζ.2 w‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, Measure.volume_eq_prod,
          ← Measure.prod_restrict, lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable]
    _ ≤ M.toNNReal * ((C₀ * ENNReal.ofReal (rho ζ.1 ^ a)) *
          (C₁ * ENNReal.ofReal (rho ζ.2 ^ b))) := by
        gcongr
        · exact hC₀ ζ.1 hζ.1
        · exact hC₁ ζ.2 hζ.2
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, ENNReal.coe_mul]; ring

/-- `k₁ ⊗ k₂` acting on a test function is the composition of the two operators. -/
theorem integral_tensor_eq {k₁ k₂ : ℂ → ℂ → ℂ} {a b : ℕ} (hk₁ : KernelDecay k₁ a)
    (hk₂ : KernelDecay k₂ b) (ψ : 𝓓(bidisc, ℂ)) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), k₁ ζ.1 z.1 * k₂ ζ.2 z.2 * ψ z =
      opFst k₁ (opSnd k₂ ψ) ζ := by
  obtain ⟨C, hC⟩ := lintegral_tensor_le hk₁ hk₂ ψ
  have hm₁ : Measurable fun z : ℂ × ℂ ↦ k₁ ζ.1 z.1 :=
    hk₁.measurable.comp (measurable_const.prodMk measurable_fst)
  have hm₂ : Measurable fun z : ℂ × ℂ ↦ k₂ ζ.2 z.2 :=
    hk₂.measurable.comp (measurable_const.prodMk measurable_snd)
  have hi : Integrable (fun z : ℂ × ℂ ↦ k₁ ζ.1 z.1 * k₂ ζ.2 z.2 * ψ z)
      ((volume.restrict disc).prod (volume.restrict disc)) := by
    rw [← volume_restrict_bidisc]
    exact ⟨((hm₁.mul hm₂).mul ψ.continuous.measurable).aestronglyMeasurable,
      (hC ζ hζ).trans_lt (by finiteness)⟩
  rw [volume_restrict_bidisc, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
  simp only [opSnd, mul_assoc]
  exact integral_const_mul _ _

/-! ## The three terms -/

/-- The mixed term. -/
theorem integral_solC_mul (h : IsDensity Θ σ H) (hm : HasMass σ H) (ψ : 𝓓(bidisc, ℂ)) :
    IntegrableOn (fun z ↦ solC σ H z * ψ z) bidisc ∧
    ∫ z in (bidisc : Set (ℂ × ℂ)), solC σ H z * ψ z =
      ∫ ζ, opFst tKer (opSnd kerTbar ψ) ζ * H 0 1 ζ ∂σ := by
  have := h.sigmaFinite
  obtain ⟨C, hC⟩ := lintegral_tensor_le kernelDecay_tKer kernelDecay_kerTbar ψ
  have hK : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      tKer q.2.1 q.1.1 * conj (tKer q.2.2 q.1.2) * H 0 1 q.2 :=
    ((measurable_tKer_comp (by fun_prop) (by fun_prop)).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_tKer_comp (by fun_prop) (by fun_prop)))).mul
      ((h.measurable 0 1).comp measurable_snd)
  have hfin : ∫⁻ ζ, (∫⁻ z in (bidisc : Set (ℂ × ℂ)),
      ‖tKer ζ.1 z.1 * conj (tKer ζ.2 z.2) * H 0 1 ζ * ψ z‖ₑ) ∂σ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦ C *
      (ENNReal.ofReal (rho (coord 0 ζ) * rho (coord 1 ζ)) * ‖H 0 1 ζ‖ₑ)) ?_) ?_
    · filter_upwards [h.ae_mem] with ζ hζ
      have r0 := (rho_pos hζ.1).le
      have r1 := (rho_pos hζ.2).le
      calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖tKer ζ.1 z.1 * conj (tKer ζ.2 z.2) * H 0 1 ζ * ψ z‖ₑ
          = (∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖tKer ζ.1 z.1 * kerTbar ζ.2 z.2 * ψ z‖ₑ) *
              ‖H 0 1 ζ‖ₑ := by
            rw [← lintegral_mul_const' _ _ eNorm_ne_top]
            refine lintegral_congr fun z ↦ ?_
            rw [← eNorm_mul, kerTbar]; congr 1; ring
        _ ≤ C * ENNReal.ofReal (rho ζ.1 ^ 2 * rho ζ.2 ^ 2) * ‖H 0 1 ζ‖ₑ := by
            gcongr; exact hC ζ hζ
        _ ≤ C * ENNReal.ofReal (rho ζ.1 * rho ζ.2) * ‖H 0 1 ζ‖ₑ := by
            gcongr
            · nlinarith [rho_le_one ζ.1]
            · nlinarith [rho_le_one ζ.2]
        _ = _ := by rw [mul_assoc]; rfl
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hm 0 1)
  obtain ⟨-, h1, h2⟩ := integral_mul_eq_of_lintegral_lt_top hK ψ.continuous.measurable hfin
  refine ⟨h1, h2.trans (integral_congr_ae ?_)⟩
  filter_upwards [h.ae_mem] with ζ hζ
  rw [← integral_tensor_eq kernelDecay_tKer kernelDecay_kerTbar ψ hζ, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [kerTbar]; ring

/-- The second term. -/
theorem integral_solB_mul (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hm : HasMass σ H)
    (ψ : 𝓓(bidisc, ℂ)) :
    IntegrableOn (fun z ↦ (solB κ₂ z : ℂ) * ψ z) bidisc ∧
    ∫ z in (bidisc : Set (ℂ × ℂ)), (solB κ₂ z : ℂ) * ψ z =
      ∫ ζ, opFst kerH (opSnd kerM ψ) ζ * H 1 1 ζ ∂σ := by
  have := hκ.right.isSFiniteKernel
  obtain ⟨C, hC⟩ := lintegral_tensor_le kernelDecay_kerH kernelDecay_kerM ψ
  have hK : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ kerH q.2.1 q.1.1 * kerM q.2.2 q.1.2 :=
    (Complex.measurable_ofReal.comp (measurable_hKer_comp (by fun_prop) (by fun_prop))).mul
      (Complex.measurable_ofReal.comp (measurable_mKer_comp (by fun_prop) (by fun_prop)))
  have hν := compProd_right h hκ
  have hfin : ∫⁻ y, (∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖kerH y.1 z.1 * kerM y.2 z.2 * ψ z‖ₑ)
      ∂((volume.restrict disc) ⊗ₘ κ₂) < ∞ := by
    rw [hν]
    refine lintegral_diag_lt_top h hm 1 C fun ζ hζ ↦ (hC ζ hζ).trans ?_
    gcongr
    have r1 := rho_pos hζ.2
    calc rho ζ.1 ^ 1 * rho ζ.2 ^ 2 ≤ 1 * rho ζ.2 ^ 2 := by
          gcongr; rw [pow_one]; exact rho_le_one _
      _ = _ := one_mul _
  obtain ⟨h0, h1, h2⟩ := integral_mul_eq_of_lintegral_lt_top hK ψ.continuous.measurable hfin
  have heq : ∀ᵐ z ∂volume.restrict (bidisc : Set (ℂ × ℂ)),
      (∫ y, kerH y.1 z.1 * kerM y.2 z.2 ∂((volume.restrict disc) ⊗ₘ κ₂)) * ψ z =
        (solB κ₂ z : ℂ) * ψ z := by
    filter_upwards [h0] with z hz
    by_cases hψ : ψ z = 0
    · simp [hψ]
    have hi : Integrable (fun y : ℂ × ℂ ↦ kerH y.1 z.1 * kerM y.2 z.2)
        ((volume.restrict disc) ⊗ₘ κ₂) := by
      simpa [mul_assoc, hψ] using hz.mul_const (ψ z)⁻¹
    rw [Measure.integral_compProd hi]
    congr 1
    simp only [solB, kerH, kerM, integral_const_mul, integral_complex_ofReal]
    rw [← integral_complex_ofReal]
    simp
  refine ⟨h1.congr heq, ?_⟩
  rw [← integral_congr_ae heq, h2, hν, ← integral_withDensity_diag h 1]
  refine integral_congr_ae ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h.ae_mem] with ζ hζ
  exact integral_tensor_eq kernelDecay_kerH kernelDecay_kerM ψ hζ

/-- The absolute version of `k` acting on the first variable of a test function. -/
theorem lintegral_opFst_le {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : KernelDecay k a) (ψ : 𝓓(bidisc, ℂ)) :
    ∃ C : ℝ≥0, ∀ ζ ∈ bidisc,
      ∫⁻ w in disc, ‖k ζ.1 w * ψ (w, ζ.2)‖ₑ ≤ C * ENNReal.ofReal (rho ζ.1 ^ a) := by
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨K, hK, _, _, hKc, _, hz⟩ := exists_compact_testFunction ψ
  obtain ⟨C, hC⟩ := hk.lintegral_le K hK hKc
  refine ⟨M.toNNReal * C, fun ζ hζ ↦ ?_⟩
  calc ∫⁻ w in disc, ‖k ζ.1 w * ψ (w, ζ.2)‖ₑ
      ≤ ∫⁻ w in disc, K.indicator (fun w ↦ M.toNNReal * ‖k ζ.1 w‖ₑ) w := by
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ K
        · rw [indicator_of_mem hw, eNorm_mul, mul_comm]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hM _)
        · simp [hz (w, ζ.2) (Or.inl hw)]
    _ ≤ ∫⁻ w in K, M.toNNReal * ‖k ζ.1 w‖ₑ := by
        rw [lintegral_indicator hKc.measurableSet]
        exact lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl
    _ ≤ M.toNNReal * (C * ENNReal.ofReal (rho ζ.1 ^ a)) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        gcongr; exact hC ζ.1 hζ.1
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

/-- Absolute integrability behind the first term, on `D × (D × D) ∋ (z₁, (z₂, ζ))`. -/
theorem integrable_solA (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hm : HasMass σ H)
    (ψ : 𝓓(bidisc, ℂ)) : Integrable (fun q : ℂ × (ℂ × ℂ) ↦ kerM q.2.2 q.1 * ψ (q.1, q.2.1))
      ((volume.restrict disc).prod ((volume.restrict disc) ⊗ₘ κ₁)) := by
  have := hκ.left.isSFiniteKernel
  obtain ⟨C, hC⟩ := lintegral_opFst_le kernelDecay_kerM ψ
  have hK : Measurable fun q : ℂ × (ℂ × ℂ) ↦ kerM q.2.2 q.1 * ψ (q.1, q.2.1) :=
    (Complex.measurable_ofReal.comp (measurable_mKer_comp (by fun_prop) (by fun_prop))).mul
      (ψ.continuous.measurable.comp (by fun_prop))
  refine ⟨hK.aestronglyMeasurable, ?_⟩
  have hG : Measurable fun ζ : ℂ × ℂ ↦ ∫⁻ z in disc, ‖kerM ζ.1 z * ψ (z, ζ.2)‖ₑ := by
    have : Measurable fun q : (ℂ × ℂ) × ℂ ↦ ‖kerM q.1.1 q.2 * ψ (q.2, q.1.2)‖ₑ :=
      ((Complex.measurable_ofReal.comp (measurable_mKer_comp (by fun_prop) (by fun_prop))).mul
        (ψ.continuous.measurable.comp (by fun_prop))).eNorm
    exact this.lintegral_prod_right'
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK.eNorm.aemeasurable]
  have h1 := lintegral_diag_lt_top h hm 0 C (F := fun ζ ↦
    ∫⁻ z in disc, ‖kerM ζ.1 z * ψ (z, ζ.2)‖ₑ) hC
  rw [← map_swap_compProd_left h hκ, lintegral_map hG measurable_swap] at h1
  exact h1

/-- The first term. -/
theorem integral_solA_mul (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hm : HasMass σ H)
    (ψ : 𝓓(bidisc, ℂ)) :
    IntegrableOn (fun z ↦ (solA κ₁ z : ℂ) * ψ z) bidisc ∧
    ∫ z in (bidisc : Set (ℂ × ℂ)), (solA κ₁ z : ℂ) * ψ z = ∫ ζ, opFst kerM ψ ζ * H 0 0 ζ ∂σ := by
  have := hκ.left.isSFiniteKernel
  have hi := integrable_solA h hκ hm ψ
  have hψ := ψ.continuous.measurable
  have hpt : ∀ z : ℂ × ℂ, (solA κ₁ z : ℂ) * ψ z = ∫ ζ, kerM ζ z.1 * ψ z ∂κ₁ z.2 := fun z ↦ by
    rw [integral_mul_const]; simp only [solA, kerM, integral_complex_ofReal]
  have hsm : Measurable fun z ↦ (solA κ₁ z : ℂ) * ψ z :=
    (Complex.measurable_ofReal.comp stronglyMeasurable_solA.measurable).mul hψ
  have hint : IntegrableOn (fun z ↦ (solA κ₁ z : ℂ) * ψ z) bidisc := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    have h1 := hi.2
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hi.1.eNorm] at h1
    rw [hasFiniteIntegral_iff_eNorm, lintegral_bidisc hsm.eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun z₁ ↦ ?_) h1
    have hm' : Measurable fun q : ℂ × ℂ ↦ ‖kerM q.2 z₁ * ψ (z₁, q.1)‖ₑ :=
      ((Complex.measurable_ofReal.comp (measurable_mKer_comp (by fun_prop) (by fun_prop))).mul
        (hψ.comp (by fun_prop))).eNorm
    rw [Measure.lintegral_compProd hm']
    refine lintegral_mono fun w ↦ ?_
    rw [hpt]
    exact eNorm_integral_le_lintegral_eNorm _
  refine ⟨hint, ?_⟩
  calc ∫ z in (bidisc : Set (ℂ × ℂ)), (solA κ₁ z : ℂ) * ψ z
      = ∫ z₁ in disc, ∫ w in disc, (solA κ₁ (z₁, w) : ℂ) * ψ (z₁, w) := by
        rw [IntegrableOn, volume_restrict_bidisc] at hint
        rw [volume_restrict_bidisc, integral_prod _ hint]
    _ = ∫ z₁ in disc, ∫ q, kerM q.2 z₁ * ψ (z₁, q.1) ∂((volume.restrict disc) ⊗ₘ κ₁) := by
        refine integral_congr_ae ?_
        filter_upwards [hi.prod_right_ae] with z₁ hz₁
        rw [Measure.integral_compProd hz₁]
        exact integral_congr_ae (ae_of_all _ fun w ↦ hpt (z₁, w))
    _ = ∫ q, (∫ z₁ in disc, kerM q.2 z₁ * ψ (z₁, q.1)) ∂((volume.restrict disc) ⊗ₘ κ₁) :=
        integral_integral_swap hi
    _ = ∫ ζ, opFst kerM ψ ζ ∂(((volume.restrict disc) ⊗ₘ κ₁).map Prod.swap) := by
        rw [integral_map measurable_swap.aemeasurable
          (measurable_opFst kernelDecay_kerM.measurable hψ).aestronglyMeasurable]
        rfl
    _ = _ := by rw [map_swap_compProd_left h hκ, integral_withDensity_diag h 0]

end ZB
