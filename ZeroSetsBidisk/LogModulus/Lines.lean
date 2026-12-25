/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Calculus

/-!
# The Levi form on complex lines of `ℂ²`

* `ZB.levi_eq_laplacian_line`: `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ = ¼ Δ_λ [φ(λ, w + c λ)]` for `ξ = (1, c)`.
-/

@[expose] public noncomputable section

open Laplacian InnerProductSpace
open scoped ComplexConjugate Distributions

namespace ZB

/-- The sum `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ` for `ξ = (1, c)`. -/
def levi (c : ℂ) (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  dz 0 (dzbar 0 φ) z + conj c * dz 0 (dzbar 1 φ) z + c * dz 1 (dzbar 0 φ) z +
    c * conj c * dz 1 (dzbar 1 φ) z

theorem levi_eq_hess {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (c : ℂ) (z : ℂ × ℂ) :
    levi c φ z =
      (hess φ z (1, c) (1, c) + hess φ z (Complex.I, Complex.I * c) (Complex.I, Complex.I * c)) /
        4 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, c = x + y * Complex.I :=
    ⟨c.re, c.im, (Complex.re_add_im c).symm⟩
  have h1 : ((1, x + y * Complex.I) : ℂ × ℂ) = dir 0 + x • dir 1 + y • Complex.I • dir 1 := by
    ext <;> simp [dir]
  have h2 : ((Complex.I, Complex.I * (x + y * Complex.I)) : ℂ × ℂ) =
      Complex.I • dir 0 + x • Complex.I • dir 1 - y • dir 1 := by
    ext
    · simp [dir]
    · simp only [dir, Fin.isValue, one_ne_zero, ↓reduceIte, Prod.smul_mk, Prod.snd_add,
        Prod.snd_sub, smul_zero, smul_eq_mul, Complex.real_smul, mul_one]
      linear_combination (y : ℂ) * Complex.I_sq
  rw [levi]
  simp only [dz_dzbar_eq hφ.contDiffAt]
  rw [h1, h2]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hess_comm hφ.contDiffAt (dir 1) (dir 0), hess_comm hφ.contDiffAt (dir 1) (Complex.I • dir 0),
    hess_comm hφ.contDiffAt (Complex.I • dir 1) (dir 0),
    hess_comm hφ.contDiffAt (Complex.I • dir 1) (Complex.I • dir 0),
    hess_comm hφ.contDiffAt (Complex.I • dir 1) (dir 1),
    hess_comm hφ.contDiffAt (Complex.I • dir 0) (dir 0)]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ = ¼ Δ_λ [φ(λ, w + c λ)]` for `ξ = (1, c)`. -/
theorem levi_eq_laplacian_line {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (c w l : ℂ) :
    levi c φ (l, w + c * l) = Δ (fun s : ℂ ↦ φ (s, w + c * s)) l / 4 := by
  have key (v : ℂ) : iteratedFDeriv ℝ 2 (fun s : ℂ ↦ φ (s, w + c * s)) l ![v, v] =
      hess φ (l, w + c * l) (v, c * v) (v, c * v) := by
    let L : ℂ →L[ℝ] ℂ × ℂ :=
      (ContinuousLinearMap.id ℝ ℂ).prod (c • ContinuousLinearMap.id ℝ ℂ)
    have hA (s : ℂ) : HasFDerivAt (fun s : ℂ ↦ ((s, w + c * s) : ℂ × ℂ)) L s :=
      (hasFDerivAt_id s).prodMk (((hasFDerivAt_id s).const_smul c).const_add w)
    have h1 : fderiv ℝ (fun s : ℂ ↦ φ (s, w + c * s)) =
        fun s ↦ (fderiv ℝ φ (s, w + c * s)).comp L := by
      ext1 s
      exact (((hφ.differentiable (by norm_num)) _).hasFDerivAt.comp s (hA s)).fderiv
    have h2 : HasFDerivAt (fun s ↦ fderiv ℝ φ (s, w + c * s))
        ((hess φ (l, w + c * l)).comp L) l :=
      ((((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _).hasFDerivAt).comp
        l (hA l)
    have h3 : HasFDerivAt (fun s ↦ (fderiv ℝ φ (s, w + c * s)).comp L) _ l :=
      ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip L).hasFDerivAt.comp l h2
    rw [iteratedFDeriv_two_apply, h1, h3.fderiv]
    simp [L]
  rw [levi_eq_hess hφ, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [key, mul_one, mul_comm c Complex.I]

end ZB
