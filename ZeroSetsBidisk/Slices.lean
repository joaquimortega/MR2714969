/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Slices.AbsolutelyContinuous

/-!
# The slices of a closed positive current

The measures `θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)` of the paper (p. 104).

* `ZB.exists_isSlicing`: existence.
* `ZB.IsSlicing.ae_eq`: uniqueness up to null sets.
* `ZB.IsSlicing.lintegral_left`, `ZB.IsSlicing.lintegral_right`: Fubini's formula, that links the
  slices with a density representation `θ_jk = H_jk σ` of the current.
* `ZB.IsSlicing.measurable_sliceMass`: the function (1) of the paper is measurable.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate Distributions

namespace ZB

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-! ### The measures `θ_jj` -/

theorem IsDensity.diagMeasure_compl (h : IsDensity Θ σ H) (j : Fin 2) :
    diagMeasure σ H j (bidisc : Set (ℂ × ℂ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ h.measure_compl

theorem IsDensity.diagMeasure_lt_top (h : IsDensity Θ σ H) (j : Fin 2) (K : Set (ℂ × ℂ))
    (hKb : K ⊆ (bidisc : Set (ℂ × ℂ))) (hK : IsCompact K) : diagMeasure σ H j K < ∞ := by
  rw [diagMeasure, withDensity_apply _ hK.measurableSet]
  refine (lintegral_mono (g := 1) fun z ↦ ?_).trans_lt (by simpa using h.lt_top K hKb hK)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (h.norm_le_one _ _ _)

theorem IsDensity.integral_diagMeasure (h : IsDensity Θ σ H) (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) :
    ∫ z, φ z ∂(diagMeasure σ H j) = Θ.coeff j j φ := by
  rw [h.coeff_eq, diagMeasure, integral_withDensity_eq_integral_toReal_smul
    (h.measurable j j).eNorm (Eventually.of_forall fun z ↦ by simp)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  beta_reduce
  rw [h.diag_eq, Complex.real_smul, mul_comm]
  simp

/-! ### Existence -/

theorem exists_isSliceKernel_left (Θ : ClosedPositiveCurrent) :
    ∃ κ : Kernel ℂ ℂ, IsSliceKernel κ ∧ ∀ φ : 𝓓(bidisc, ℂ),
      Θ.coeff 0 0 φ = ∫ w in disc, ∫ ζ, φ (ζ, w) ∂(κ w) := by
  obtain ⟨σ, H, h⟩ := Θ.exists_density
  obtain ⟨κ, hκ, hcomp⟩ := exists_isSliceKernel (h.diagMeasure_compl 0) (h.diagMeasure_lt_top 0)
    fun N hN hN0 ↦ h.measure_univ_prod_eq_zero hN hN0
  have := hκ.isSFiniteKernel
  refine ⟨κ, hκ, fun φ ↦ ?_⟩
  have he := (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding
  have hi : Integrable (fun x : ℂ × ℂ ↦ φ x.swap) (volume.restrict disc ⊗ₘ κ) := by
    rw [hcomp]
    refine (he.integrable_map_iff (g := fun x : ℂ × ℂ ↦ φ x.swap)).2 ?_
    exact integrable_testFunction (h.diagMeasure_lt_top 0) φ
  refine Eq.trans ?_ (Measure.integral_compProd hi)
  rw [hcomp, ← h.integral_diagMeasure]
  exact (he.integral_map (μ := diagMeasure σ H 0) fun x : ℂ × ℂ ↦ φ x.swap).symm

/-- The slices `θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)` exist. -/
theorem exists_isSlicing (Θ : ClosedPositiveCurrent) : ∃ κ₁ κ₂ : Kernel ℂ ℂ, IsSlicing Θ κ₁ κ₂ := by
  obtain ⟨κ₁, h₁, h₁'⟩ := exists_isSliceKernel_left Θ
  obtain ⟨κ₂, h₂, h₂'⟩ := exists_isSliceKernel_left Θ.swap
  refine ⟨κ₁, κ₂, h₁, h₂, h₁', fun φ ↦ ?_⟩
  have := h₂' (swapTest φ)
  rwa [ClosedPositiveCurrent.swap_coeff, show swapTest (swapTest φ) = φ by ext; simp] at this

namespace IsSlicing

variable {κ₁ κ₂ : Kernel ℂ ℂ}

/-- The exchange of the variables. -/
theorem swap (h : IsSlicing Θ κ₁ κ₂) : IsSlicing Θ.swap κ₂ κ₁ where
  left := h.right
  right := h.left
  coeff_left φ := h.coeff_right (swapTest φ)
  coeff_right φ := h.coeff_left (swapTest φ)

/-! ### Fubini's formula -/

theorem compProd_left (h : IsSlicing Θ κ₁ κ₂) (hd : IsDensity Θ σ H) :
    volume.restrict disc ⊗ₘ κ₁ = (diagMeasure σ H 0).map Prod.swap :=
  h.left.compProd_eq_of_forall_testFunction (hd.diagMeasure_compl 0) (hd.diagMeasure_lt_top 0)
    fun φ ↦ by rw [hd.integral_diagMeasure, h.coeff_left]

/-- **Fubini's formula for `θ₁₁`**: `∫ F dθ₁₁ = ∫ ∫ F(ζ, z₂) dθ₁₁(ζ, z₂) dm(z₂)`. -/
theorem lintegral_left (h : IsSlicing Θ κ₁ κ₂) (hd : IsDensity Θ σ H) {F : ℂ × ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z * ‖H 0 0 z‖ₑ ∂σ = ∫⁻ z₂ in disc, ∫⁻ ζ, F (ζ, z₂) ∂(κ₁ z₂) := by
  have := h.left.isSFiniteKernel
  have h1 := Measure.lintegral_compProd (μ := volume.restrict disc) (κ := κ₁)
    (hF.comp measurable_swap)
  rw [h.compProd_left hd, lintegral_map (hF.comp measurable_swap) measurable_swap] at h1
  refine Eq.trans ?_ h1
  simp only [Function.comp_def, Prod.swap_swap, diagMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (hd.measurable 0 0).eNorm hF]
  simp only [Pi.mul_apply, mul_comm]

/-- **Fubini's formula for `θ₂₂`**: `∫ F dθ₂₂ = ∫ ∫ F(z₁, ζ) dθ₂₂(z₁, ζ) dm(z₁)`. -/
theorem lintegral_right (h : IsSlicing Θ κ₁ κ₂) (hd : IsDensity Θ σ H) {F : ℂ × ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z * ‖H 1 1 z‖ₑ ∂σ = ∫⁻ z₁ in disc, ∫⁻ ζ, F (z₁, ζ) ∂(κ₂ z₁) := by
  refine Eq.trans ?_ (h.swap.lintegral_left hd.swap (hF.comp measurable_swap))
  rw [lintegral_map (f := fun z ↦ (F ∘ Prod.swap) z * ‖H (1 - 0) (1 - 0) z.swap‖ₑ)
    ((hF.comp measurable_swap).mul (hd.swap.measurable 0 0).eNorm) measurable_swap]
  simp

end IsSlicing

/-! ### Uniqueness -/

/-- The slices are unique up to null sets. -/
theorem IsSlicing.ae_eq {Θ : ClosedPositiveCurrent} {κ₁ κ₂ κ₁' κ₂' : Kernel ℂ ℂ}
    (h : IsSlicing Θ κ₁ κ₂) (h' : IsSlicing Θ κ₁' κ₂') :
    (∀ᵐ w ∂volume.restrict disc, κ₁ w = κ₁' w) ∧ ∀ᵐ w ∂volume.restrict disc, κ₂ w = κ₂' w := by
  obtain ⟨σ, H, hd⟩ := Θ.exists_density
  exact ⟨h.left.ae_eq_of_compProd_eq h'.left
    ((h.compProd_left hd).trans (h'.compProd_left hd).symm),
    h.right.ae_eq_of_compProd_eq h'.right
      ((h.swap.compProd_left hd.swap).trans (h'.swap.compProd_left hd.swap).symm)⟩

/-! ### Measurability -/

theorem measurableSet_setOf_mem_pdisc (ε : ℝ) :
    MeasurableSet {x : ℂ × ℂ | x.2 ∈ pdisc ε x.1} := by
  have h1 : MeasurableSet {x : ℂ × ℂ | x.2 ∈ disc} := measurable_snd measurableSet_disc
  have h2 : Measurable fun x : ℂ × ℂ ↦ ‖x.2 - x.1‖ / ‖1 - conj x.2 * x.1‖ := by
    have := Complex.continuous_conj.measurable
    fun_prop
  exact h1.inter (measurableSet_lt h2 measurable_const)

/-- `z ↦ θ₁₁(D_{z₁}, z₂)` is measurable. -/
theorem IsSliceKernel.measurable_pdisc {κ : Kernel ℂ ℂ} (h : IsSliceKernel κ) (ε : ℝ) :
    Measurable fun z : ℂ × ℂ ↦ κ z.2 (pdisc ε z.1) := by
  have := h.isSFiniteKernel
  have hs : MeasurableSet {x : (ℂ × ℂ) × ℂ | x.2 ∈ pdisc ε x.1.1} :=
    (measurable_fst.fst.prodMk measurable_snd) (measurableSet_setOf_mem_pdisc ε)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd) hs

/-- The function (1) of the paper is measurable. -/
theorem IsSlicing.measurable_sliceMass {κ₁ κ₂ : Kernel ℂ ℂ} (h : IsSlicing Θ κ₁ κ₂) (ε : ℝ) :
    Measurable (sliceMass κ₁ κ₂ ε) :=
  (h.left.measurable_pdisc ε).add ((h.right.measurable_pdisc ε).comp measurable_swap)

end ZB
