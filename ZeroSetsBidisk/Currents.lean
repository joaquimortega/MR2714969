/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Currents.Density

/-!
# Closed positive currents on the bidisc

* `ZB.IsDensity.integral_dz_eq`, `ZB.IsDensity.integral_dzbar_eq`: the closedness of the current
  tested against functions without compact support, under integrability conditions with the weight
  `1 / (1 - |z_l|²)`.
* `ZB.ClosedPositiveCurrent.swap`: the image of a current under the exchange of the variables.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter
open scoped Topology ContDiff ComplexConjugate Distributions ComplexOrder

namespace ZB

/-! ### Extended closedness -/

/-- Cutoffs `φ_n = η_n(z₁) η_n(z₂) G` of a function smooth on the bidisc. -/
theorem exists_cutoffTest {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G bidisc) :
    ∃ (φ : ℕ → 𝓓(bidisc, ℂ)) (C : ℝ),
      (∀ l, ∀ z ∈ bidisc, ∀ᶠ n in atTop, dz l (φ n) z = dz l G z) ∧
      ∀ n l, ∀ z ∈ bidisc,
        ‖dz l (φ n) z‖ ≤ ‖dz l G z‖ + C * ‖G z / rho (coord l z)‖ := by
  obtain ⟨η, C, hη, hK, hη1, hηe, hηd⟩ := exists_cutoff
  choose K hKd hKc hK0 using hK
  have hX : ∀ n, ContDiff ℝ ∞ fun z : ℂ × ℂ ↦ η n z.1 * η n z.2 := fun n ↦
    ((hη n).comp contDiff_fst).mul ((hη n).comp contDiff_snd)
  have hφ : ∀ n, ∃ φ : 𝓓(bidisc, ℂ), ⇑φ = fun z ↦ η n z.1 * η n z.2 * G z := fun n ↦
    exists_testFunction_coe_eq ((hX n).contDiffOn.mul hG) ((hKc n).prod (hKc n))
      (prod_mono (hKd n) (hKd n)) fun z hz ↦ by
        by_cases h : z.1 ∈ K n
        · rw [hK0 n z.2 fun h' ↦ hz ⟨h, h'⟩]; ring
        · rw [hK0 n z.1 h]; ring
  choose φ hφ using hφ
  have hηD : ∀ n ζ, DifferentiableAt ℝ (η n) ζ := fun n ζ ↦
    (hη n).contDiffAt.differentiableAt (by simp)
  have hW : ∀ n, ∀ ζ ∈ disc, ‖TauCeti.wirtingerDeriv (η n) ζ 1‖ ≤ C / rho ζ := fun n ζ hζ ↦ by
    simpa using (TauCeti.norm_wirtingerDeriv_apply_le (g := η n) (x := ζ) 1).trans
      (by simpa using hηd n ζ hζ)
  refine ⟨φ, C, fun l z hz ↦ ?_, fun n l z hz ↦ ?_⟩
  · filter_upwards [hηe z.1 hz.1, hηe z.2 hz.2] with n h1 h2
    refine dz_congr_nhds ?_
    filter_upwards [continuous_fst.continuousAt.eventually h1,
      continuous_snd.continuousAt.eventually h2] with w h1 h2
    simp only [hφ, h1, h2, one_mul]
  · have hGd : DifferentiableAt ℝ G z :=
      (hG.contDiffAt (bidisc.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have hρ := rho_pos (coord_mem_disc hz l)
    rw [hφ, dz_mul ((hX n).contDiffAt.differentiableAt (by simp)) hGd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hη1 n _)).trans (hη1 n _))
    · have h : ‖dz l (fun z : ℂ × ℂ ↦ η n z.1 * η n z.2) z‖ ≤ C / rho (coord l z) := by
        fin_cases l
        · refine (congrArg norm (dz_zero_fst_mul_snd (hηD n _) (hηD n _))).trans_le ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hη1 n _)).trans (hW n _ hz.1)
        · refine (congrArg norm (dz_one_fst_mul_snd (hηD n _) (hηD n _))).trans_le ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hη1 n _)).trans (hW n _ hz.2)
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      calc _ ≤ C / rho (coord l z) * ‖G z‖ := by gcongr
        _ = _ := by ring

namespace IsDensity

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

theorem tendsto_coeff_testDz (h : IsDensity Θ σ H) {G : ℂ × ℂ → ℂ} {j k l : Fin 2}
    {φ : ℕ → 𝓓(bidisc, ℂ)} {C : ℝ}
    (h1 : Integrable (fun z ↦ dz l G z * H j k z) σ)
    (h2 : Integrable (fun z ↦ G z / rho (coord l z) * H j k z) σ)
    (hφ : ∀ z ∈ bidisc, ∀ᶠ n in atTop, dz l (φ n) z = dz l G z)
    (hφ' : ∀ n, ∀ z ∈ bidisc, ‖dz l (φ n) z‖ ≤ ‖dz l G z‖ + C * ‖G z / rho (coord l z)‖) :
    Tendsto (fun n ↦ Θ.coeff j k (testDz l (φ n))) atTop (𝓝 (∫ z, dz l G z * H j k z ∂σ)) := by
  simp only [h.coeff_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ ‖dz l G z * H j k z‖ + C * ‖G z / rho (coord l z) * H j k z‖)
    (fun n ↦ (h.integrable_testFunction (testDz l (φ n)) j k).aestronglyMeasurable)
    (h1.norm.add (h2.norm.const_mul C)) (fun n ↦ ?_) ?_
  · filter_upwards [h.ae_mem] with z hz
    rw [norm_mul, norm_mul, norm_mul, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hφ' n z hz) (norm_nonneg _)
  · filter_upwards [h.ae_mem] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ z hz] with n hn
    exact congrArg (· * H j k z) hn.symm

/-- **Extended closedness**, `∂Θ = 0`: for `G` smooth on the bidisc,
`∫ ∂_l G H_jk dσ = ∫ ∂_j G H_lk dσ` whenever the integrals converge, together with those of
`G / ρ(z_l)` and `G / ρ(z_j)`. -/
theorem integral_dz_eq (h : IsDensity Θ σ H) (j k l : Fin 2) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G bidisc)
    (h1 : Integrable (fun z ↦ dz l G z * H j k z) σ)
    (h2 : Integrable (fun z ↦ G z / rho (coord l z) * H j k z) σ)
    (h3 : Integrable (fun z ↦ dz j G z * H l k z) σ)
    (h4 : Integrable (fun z ↦ G z / rho (coord j z) * H l k z) σ) :
    ∫ z, dz l G z * H j k z ∂σ = ∫ z, dz j G z * H l k z ∂σ := by
  obtain ⟨φ, C, hφ, hφ'⟩ := exists_cutoffTest hG
  refine tendsto_nhds_unique (h.tendsto_coeff_testDz h1 h2 (hφ l) fun n ↦ hφ' n l) ?_
  simp only [Θ.closed_dz j k l]
  exact h.tendsto_coeff_testDz h3 h4 (hφ j) fun n ↦ hφ' n j

/-- **Extended closedness**, `∂̄Θ = 0`: for `G` smooth on the bidisc,
`∫ ∂̄_l G H_jk dσ = ∫ ∂̄_k G H_jl dσ` whenever the integrals converge, together with those of
`G / ρ(z_l)` and `G / ρ(z_k)`. -/
theorem integral_dzbar_eq (h : IsDensity Θ σ H) (j k l : Fin 2) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G bidisc)
    (h1 : Integrable (fun z ↦ dzbar l G z * H j k z) σ)
    (h2 : Integrable (fun z ↦ G z / rho (coord l z) * H j k z) σ)
    (h3 : Integrable (fun z ↦ dzbar k G z * H j l z) σ)
    (h4 : Integrable (fun z ↦ G z / rho (coord k z) * H j l z) σ) :
    ∫ z, dzbar l G z * H j k z ∂σ = ∫ z, dzbar k G z * H j l z ∂σ := by
  have hc : ∀ {F : ℂ × ℂ → ℂ}, Integrable F σ → Integrable (fun z ↦ conj (F z)) σ :=
    fun hF ↦ Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have h0 := h.integral_dz_eq k j l (G := fun z ↦ conj (G z))
    (Complex.conjCLE.contDiff.comp_contDiffOn hG)
    (by simpa [dz_conj_comp, h.conj_symm] using hc h1) (by simpa [h.conj_symm] using hc h2)
    (by simpa [dz_conj_comp, h.conj_symm] using hc h3) (by simpa [h.conj_symm] using hc h4)
  have h5 := congrArg conj h0
  rw [← integral_conj, ← integral_conj] at h5
  simpa [dz_conj_comp, h.conj_symm] using h5

end IsDensity

/-! ### The exchange of the variables -/

theorem swapTest_testDz (φ : 𝓓(bidisc, ℂ)) (l : Fin 2) :
    swapTest (testDz l φ) = testDz (1 - l) (swapTest φ) := by
  ext z
  exact (by simpa using (dz_comp_swap φ z (1 - l)).symm :
    dz l φ z.swap = dz (1 - l) (fun w ↦ φ w.swap) z)

theorem swapTest_testDzbar (φ : 𝓓(bidisc, ℂ)) (l : Fin 2) :
    swapTest (testDzbar l φ) = testDzbar (1 - l) (swapTest φ) := by
  ext z
  exact (by simpa using (dzbar_comp_swap φ z (1 - l)).symm :
    dzbar l φ z.swap = dzbar (1 - l) (fun w ↦ φ w.swap) z)

/-- The image of a current under `(z₁, z₂) ↦ (z₂, z₁)`. -/
@[expose] def ClosedPositiveCurrent.swap (Θ : ClosedPositiveCurrent) : ClosedPositiveCurrent where
  coeff j k := Θ.coeff (1 - j) (1 - k) ∘ₗ swapTest
  nonneg φ hφ ξ := by
    have := Θ.nonneg (swapTest φ) (fun z ↦ hφ z.swap) fun j ↦ ξ (1 - j)
    simp only [Fin.sum_univ_two] at this ⊢
    refine this.trans_eq ?_
    simp
    ring
  closed_dz j k l φ := by
    simp only [LinearMap.comp_apply, swapTest_testDz]
    exact Θ.closed_dz _ _ _ _
  closed_dzbar j k l φ := by
    simp only [LinearMap.comp_apply, swapTest_testDzbar]
    exact Θ.closed_dzbar _ _ _ _

@[simp]
theorem ClosedPositiveCurrent.swap_coeff (Θ : ClosedPositiveCurrent) (j k : Fin 2)
    (φ : 𝓓(bidisc, ℂ)) : Θ.swap.coeff j k φ = Θ.coeff (1 - j) (1 - k) (swapTest φ) := rfl

theorem IsDensity.swap {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
    {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} (h : IsDensity Θ σ H) :
    IsDensity Θ.swap (σ.map Prod.swap) fun j k z ↦ H (1 - j) (1 - k) z.swap where
  measure_compl := by
    rw [Measure.map_apply measurable_swap bidisc.isOpen.measurableSet.compl]
    convert h.measure_compl using 2
    ext z
    exact not_congr swap_mem_bidisc
  lt_top K hK hKc := by
    rw [Measure.map_apply measurable_swap hKc.measurableSet]
    refine h.lt_top _ (fun z hz ↦ swap_mem_bidisc.1 (hK hz)) ?_
    exact (Homeomorph.prodComm ℂ ℂ).isCompact_preimage.2 hKc
  measurable j k := (h.measurable _ _).comp measurable_swap
  conj_symm j k z := h.conj_symm _ _ _
  diag_nonneg j z := h.diag_nonneg _ _
  norm_le_one j k z := h.norm_le_one _ _ _
  norm_sq_le z := by
    have := h.norm_sq_le z.swap
    rw [h.norm_symm, mul_comm] at this
    simpa using this
  coeff_eq j k φ := by
    rw [ClosedPositiveCurrent.swap_coeff, h.coeff_eq]
    exact ((MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding.integral_map
      (μ := σ) (fun z ↦ φ z * H (1 - j) (1 - k) z.swap)).symm

end ZB
