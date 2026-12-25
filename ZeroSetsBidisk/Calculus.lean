/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Defs

/-!
# Elementary calculus on the bidisc

The facts about `ZB.dz`, `ZB.dzbar` and test functions that several modules use:

* the unit disc and the bidisc are open;
* the second derivative `ZB.hess`, and the commutation of the operators `∂_j`, `∂̄_k` at a point
  of `C²` regularity;
* the exchange of the variables, for derivatives and for test functions (`ZB.swapTest`);
* the values of `testDz φ`, `testDzbar φ`, and the products `χ(z₁) ψ(z₂)` (`ZB.prodTest`).
-/

@[expose] public noncomputable section

open Set TopologicalSpace Function Filter
open scoped ComplexConjugate Distributions Topology

namespace ZB

/-! ## The disc and the bidisc -/

theorem isOpen_disc : IsOpen disc := Metric.isOpen_ball

theorem isOpen_bidisc : IsOpen (bidisc : Set (ℂ × ℂ)) := bidisc.isOpen

theorem measurableSet_bidisc : MeasurableSet (bidisc : Set (ℂ × ℂ)) := isOpen_bidisc.measurableSet

theorem mem_bidisc {z : ℂ × ℂ} : z ∈ bidisc ↔ z.1 ∈ disc ∧ z.2 ∈ disc := Iff.rfl

theorem swap_mem_bidisc {z : ℂ × ℂ} : z.swap ∈ bidisc ↔ z ∈ bidisc := and_comm

/-! ## Second derivatives -/

/-- The second derivative of `φ`, as a bilinear form. -/
def hess (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ φ) z

variable {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ}

theorem hess_comm (hφ : ContDiffAt ℝ 2 φ z) (v w : ℂ × ℂ) : hess φ z v w = hess φ z w v :=
  (hφ.isSymmSndFDerivAt (by simp)).eq v w

theorem hasFDerivAt_fderiv_apply (hφ : ContDiffAt ℝ 2 φ z) (w : ℂ × ℂ) :
    HasFDerivAt (fun y ↦ fderiv ℝ φ y w) ((hess φ z).flip w) z := by
  have h : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z h.hasFDerivAt

theorem fderiv_dz (hφ : ContDiffAt ℝ 2 φ z) (j : Fin 2) (u : ℂ × ℂ) :
    fderiv ℝ (dz j φ) z u =
      (hess φ z u (dir j) - Complex.I * hess φ z u (Complex.I • dir j)) / 2 := by
  have h : HasFDerivAt (dz j φ) _ z := ((hasFDerivAt_fderiv_apply hφ (dir j)).sub
    ((hasFDerivAt_fderiv_apply hφ (Complex.I • dir j)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
  rw [h.fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

theorem fderiv_dzbar (hφ : ContDiffAt ℝ 2 φ z) (j : Fin 2) (u : ℂ × ℂ) :
    fderiv ℝ (dzbar j φ) z u =
      (hess φ z u (dir j) + Complex.I * hess φ z u (Complex.I • dir j)) / 2 := by
  have h : HasFDerivAt (dzbar j φ) _ z := ((hasFDerivAt_fderiv_apply hφ (dir j)).add
    ((hasFDerivAt_fderiv_apply hφ (Complex.I • dir j)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
  rw [h.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

/-- `∂_j ∂̄_k φ` in terms of the second derivative. -/
theorem dz_dzbar_eq (hφ : ContDiffAt ℝ 2 φ z) (j k : Fin 2) :
    dz j (dzbar k φ) z = (hess φ z (dir j) (dir k) +
      Complex.I * hess φ z (dir j) (Complex.I • dir k) -
      Complex.I * hess φ z (Complex.I • dir j) (dir k) +
      hess φ z (Complex.I • dir j) (Complex.I • dir k)) / 4 := by
  rw [dz, fderiv_dzbar hφ, fderiv_dzbar hφ]
  linear_combination (-(hess φ z (Complex.I • dir j) (Complex.I • dir k)) / 4) * Complex.I_sq

theorem dz_dz_comm (hφ : ContDiffAt ℝ 2 φ z) (j k : Fin 2) :
    dz j (dz k φ) z = dz k (dz j φ) z := by
  rw [dz, dz, fderiv_dz hφ, fderiv_dz hφ, fderiv_dz hφ, fderiv_dz hφ,
    hess_comm hφ (dir j) (dir k), hess_comm hφ (dir j) (Complex.I • dir k),
    hess_comm hφ (Complex.I • dir j) (dir k),
    hess_comm hφ (Complex.I • dir j) (Complex.I • dir k)]
  ring

theorem dzbar_dzbar_comm (hφ : ContDiffAt ℝ 2 φ z) (j k : Fin 2) :
    dzbar j (dzbar k φ) z = dzbar k (dzbar j φ) z := by
  rw [dzbar, dzbar, fderiv_dzbar hφ, fderiv_dzbar hφ, fderiv_dzbar hφ, fderiv_dzbar hφ,
    hess_comm hφ (dir j) (dir k), hess_comm hφ (dir j) (Complex.I • dir k),
    hess_comm hφ (Complex.I • dir j) (dir k),
    hess_comm hφ (Complex.I • dir j) (Complex.I • dir k)]
  ring

theorem dz_dzbar_comm (hφ : ContDiffAt ℝ 2 φ z) (j k : Fin 2) :
    dz j (dzbar k φ) z = dzbar k (dz j φ) z := by
  rw [dz, dzbar, fderiv_dzbar hφ, fderiv_dzbar hφ, fderiv_dz hφ, fderiv_dz hφ,
    hess_comm hφ (dir k) (dir j), hess_comm hφ (dir k) (Complex.I • dir j),
    hess_comm hφ (Complex.I • dir k) (dir j),
    hess_comm hφ (Complex.I • dir k) (Complex.I • dir j)]
  ring

/-! ## Exchange of the variables -/

theorem fderiv_comp_swap (φ : ℂ × ℂ → ℂ) (z v : ℂ × ℂ) :
    fderiv ℝ (fun w ↦ φ w.swap) z v = fderiv ℝ φ z.swap v.swap := by
  have h := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).comp_right_fderiv (f := φ) (x := z)
  exact DFunLike.congr_fun h v

theorem dir_swap (j : Fin 2) : (dir j).swap = dir (1 - j) := by
  fin_cases j <;> simp [dir]

theorem dz_comp_swap (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) (j : Fin 2) :
    dz j (fun w ↦ φ w.swap) z = dz (1 - j) φ z.swap := by
  have h : (Complex.I • dir j).swap = Complex.I • (dir j).swap := rfl
  rw [dz, dz, fderiv_comp_swap, fderiv_comp_swap, h, dir_swap]

theorem dzbar_comp_swap (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) (j : Fin 2) :
    dzbar j (fun w ↦ φ w.swap) z = dzbar (1 - j) φ z.swap := by
  have h : (Complex.I • dir j).swap = Complex.I • (dir j).swap := rfl
  rw [dzbar, dzbar, fderiv_comp_swap, fderiv_comp_swap, h, dir_swap]

/-- The test function `φ(z₂, z₁)`. -/
def swapTest : 𝓓(bidisc, ℂ) →ₗ[ℂ] 𝓓(bidisc, ℂ) where
  toFun φ :=
    { toFun := fun z ↦ φ z.swap
      contDiff' := φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
      hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.prodComm ℂ ℂ)
      tsupport_subset' := by
        refine (closure_minimal (fun z hz ↦ ?_)
          ((isClosed_tsupport φ).preimage continuous_swap)).trans
          (fun z hz ↦ ?_ : Prod.swap ⁻¹' tsupport φ ⊆ (bidisc : Set (ℂ × ℂ)))
        · exact subset_tsupport φ hz
        · exact (φ.tsupport_subset hz).symm }
  map_add' φ ψ := by ext z; rfl
  map_smul' c φ := by ext z; rfl

@[simp]
theorem swapTest_apply (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ) : swapTest φ z = φ z.swap := (rfl)

/-! ## Test functions -/

@[simp]
theorem testDz_apply (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ) : testDz j φ z = dz j φ z := rfl

@[simp]
theorem testDzbar_apply (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ) :
    testDzbar j φ z = dzbar j φ z := rfl

theorem coe_testDz (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) : (testDz j φ : ℂ × ℂ → ℂ) = dz j φ := rfl

theorem coe_testDzbar (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) :
    (testDzbar j φ : ℂ × ℂ → ℂ) = dzbar j φ := rfl

theorem contDiff_two (φ : 𝓓(bidisc, ℂ)) : ContDiff ℝ 2 φ := φ.contDiff.of_le (by simp)

/-- The unit disc as an open set. -/
def discOpens : Opens ℂ := ⟨disc, isOpen_disc⟩

/-- The test function `χ(z₁) ψ(z₂)`. -/
def prodTest (χ ψ : 𝓓(discOpens, ℂ)) : 𝓓(bidisc, ℂ) where
  toFun z := χ z.1 * ψ z.2
  contDiff' := (χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  hasCompactSupport' := HasCompactSupport.intro
    (χ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact) fun z hz ↦ by
      by_cases h : z.1 ∈ tsupport χ
      · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz ⟨h, h'⟩, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  tsupport_subset' := by
    refine (closure_minimal (fun z hz ↦ ?_)
      ((isClosed_tsupport χ).prod (isClosed_tsupport ψ))).trans
      (prod_mono χ.tsupport_subset ψ.tsupport_subset)
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩

@[simp]
theorem prodTest_apply (χ ψ : 𝓓(discOpens, ℂ)) (z : ℂ × ℂ) : prodTest χ ψ z = χ z.1 * ψ z.2 :=
  (rfl)

end ZB
