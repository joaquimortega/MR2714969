/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Calculus

/-!
# Regularity and conjugation of the Wirtinger derivatives `ZB.dz`, `ZB.dzbar`
-/

public section

open Set Filter
open scoped ContDiff ComplexConjugate Topology

namespace Tesi.Bounded

variable {f g : ℂ × ℂ → ℂ} {z : ℂ × ℂ}

/-- `∂_j f` is smooth. -/
theorem contDiff_dz (hf : ContDiff ℝ ∞ f) (j : Fin 2) : ContDiff ℝ ∞ (ZB.dz j f) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact ((h.clm_apply contDiff_const).sub
    (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

/-- `∂̄_j f` is smooth. -/
theorem contDiff_dzbar (hf : ContDiff ℝ ∞ f) (j : Fin 2) : ContDiff ℝ ∞ (ZB.dzbar j f) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact ((h.clm_apply contDiff_const).add
    (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

/-- `∂_j` depends only on the germ. -/
theorem dz_congr (h : f =ᶠ[𝓝 z] g) (j : Fin 2) : ZB.dz j f z = ZB.dz j g z := by
  simp only [ZB.dz, h.fderiv_eq]

/-- `∂̄_j` depends only on the germ. -/
theorem dzbar_congr (h : f =ᶠ[𝓝 z] g) (j : Fin 2) : ZB.dzbar j f z = ZB.dzbar j g z := by
  simp only [ZB.dzbar, h.fderiv_eq]

/-- `∂_j` is additive. -/
theorem dz_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    ZB.dz j (fun w ↦ f w + g w) z = ZB.dz j f z + ZB.dz j g z := by
  simp only [ZB.dz, fderiv_fun_add hf hg, _root_.add_apply]
  ring

/-- `∂̄_j` is additive. -/
theorem dzbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    ZB.dzbar j (fun w ↦ f w + g w) z = ZB.dzbar j f z + ZB.dzbar j g z := by
  simp only [ZB.dzbar, fderiv_fun_add hf hg, _root_.add_apply]
  ring

/-- `∂_j` of a quotient by a constant. -/
theorem dz_div_const (hf : DifferentiableAt ℝ f z) (c : ℂ) (j : Fin 2) :
    ZB.dz j (fun w ↦ f w / c) z = ZB.dz j f z / c := by
  simp only [div_eq_mul_inv, ZB.dz, fderiv_mul_const hf, _root_.smul_apply, smul_eq_mul]
  ring

/-- `∂̄_j` of a quotient by a constant. -/
theorem dzbar_div_const (hf : DifferentiableAt ℝ f z) (c : ℂ) (j : Fin 2) :
    ZB.dzbar j (fun w ↦ f w / c) z = ZB.dzbar j f z / c := by
  simp only [div_eq_mul_inv, ZB.dzbar, fderiv_mul_const hf, _root_.smul_apply, smul_eq_mul]
  ring

private theorem fderiv_conj_apply (v : ℂ × ℂ) :
    fderiv ℝ (fun w ↦ conj (f w)) z v = conj (fderiv ℝ f z v) := by
  have h : (fun w ↦ conj (f w)) = Complex.conjCLE ∘ f := rfl
  rw [h, Complex.conjCLE.comp_fderiv]
  rfl

/-- `∂̄_j (conj f) = conj (∂_j f)`. -/
theorem dzbar_conj (j : Fin 2) : ZB.dzbar j (fun w ↦ conj (f w)) z = conj (ZB.dz j f z) := by
  simp only [ZB.dzbar, ZB.dz, fderiv_conj_apply, map_div₀, map_sub, map_mul, Complex.conj_I,
    map_ofNat]
  ring

/-- `∂_j (conj f) = conj (∂̄_j f)`. -/
theorem dz_conj (j : Fin 2) : ZB.dz j (fun w ↦ conj (f w)) z = conj (ZB.dzbar j f z) := by
  simp only [ZB.dzbar, ZB.dz, fderiv_conj_apply, map_div₀, map_add, map_mul, Complex.conj_I,
    map_ofNat]
  ring

/-- The real derivative in terms of the Wirtinger derivatives. -/
theorem fderiv_eq_dz_dzbar (w v : ℂ × ℂ) :
    fderiv ℝ f w v = v.1 * ZB.dz 0 f w + conj v.1 * ZB.dzbar 0 f w +
      (v.2 * ZB.dz 1 f w + conj v.2 * ZB.dzbar 1 f w) := by
  have e : v = v.1.re • ZB.dir 0 + v.1.im • (Complex.I • ZB.dir 0) +
      (v.2.re • ZB.dir 1 + v.2.im • (Complex.I • ZB.dir 1)) := by
    ext1 <;> simp [ZB.dir, Complex.real_smul, Complex.re_add_im]
  have e1 : conj v.1 = v.1.re - v.1.im * Complex.I := by
    apply Complex.ext <;> simp
  have e2 : conj v.2 = v.2.re - v.2.im * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  simp only [map_add, map_smul, Complex.real_smul, ZB.dz, ZB.dzbar, e1, e2]
  conv_rhs => enter [1, 1, 1]; rw [← Complex.re_add_im v.1]
  conv_rhs => enter [2, 1, 1]; rw [← Complex.re_add_im v.2]
  linear_combination (v.1.im * fderiv ℝ f w (Complex.I • ZB.dir 0) +
    v.2.im * fderiv ℝ f w (Complex.I • ZB.dir 1)) * Complex.I_sq

end Tesi.Bounded
