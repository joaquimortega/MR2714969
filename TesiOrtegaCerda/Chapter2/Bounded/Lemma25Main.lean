/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma25

/-!
# Lemma 2.5: assembly
-/

public section

open MeasureTheory Metric Set Filter Laplacian
open scoped Topology Real ComplexConjugate ContDiff

namespace Tesi.Bounded

variable {u : ℂ × ℂ → ℝ}

/-! ### The functions on the torus -/

/-- The point `(e^{ix}, e^{iy})`. -/
private noncomputable def pt (p : ℝ × ℝ) : ℂ × ℂ := (cis p.1, cis p.2)

private theorem contDiff_cis : ContDiff ℝ ∞ cis := contDiff_circleMap 0 1

private theorem contDiff_pt : ContDiff ℝ ∞ pt :=
  (contDiff_cis.comp contDiff_fst).prodMk (contDiff_cis.comp contDiff_snd)

private theorem pt_add₁ (p : ℝ × ℝ) : pt (p + (2 * π, 0)) = pt p := by
  simp [pt, cis_periodic p.1]

private theorem pt_add₂ (p : ℝ × ℝ) : pt (p + (0, 2 * π)) = pt p := by
  simp [pt, cis_periodic p.2]

private noncomputable def gU (u : ℂ × ℂ → ℝ) (p : ℝ × ℝ) : ℂ := u (pt p)

private noncomputable def gP (u : ℂ × ℂ → ℝ) (p : ℝ × ℝ) : ℂ := fderiv ℝ u (pt p) (cis p.1, 0)

private noncomputable def gQ (u : ℂ × ℂ → ℝ) (p : ℝ × ℝ) : ℂ := fderiv ℝ u (pt p) (0, cis p.2)

/-- The function `a - ā` of Lemma 2.5. -/
private noncomputable def gB (u : ℂ × ℂ → ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.I / 2 * (der (0, 1) (gP u) p - der (1, 0) (gQ u) p)

private theorem smoothTorus_gU (hu : ContDiff ℝ ∞ u) : SmoothTorus (gU u) :=
  ⟨Complex.ofRealCLM.contDiff.comp (hu.comp contDiff_pt), fun p ↦ by rw [gU, gU, pt_add₁],
    fun p ↦ by rw [gU, gU, pt_add₂]⟩

private theorem smoothTorus_gP (hu : ContDiff ℝ ∞ u) : SmoothTorus (gP u) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (((hu.fderiv_right (by simp)).comp contDiff_pt).clm_apply
    ((contDiff_cis.comp contDiff_fst).prodMk contDiff_const)), fun p ↦ ?_, fun p ↦ ?_⟩
  · simp only [gP, pt_add₁, Prod.fst_add, cis_periodic p.1]
  · simp only [gP, pt_add₂, Prod.fst_add, add_zero]

private theorem smoothTorus_gQ (hu : ContDiff ℝ ∞ u) : SmoothTorus (gQ u) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (((hu.fderiv_right (by simp)).comp contDiff_pt).clm_apply
    (contDiff_const.prodMk (contDiff_cis.comp contDiff_snd))), fun p ↦ ?_, fun p ↦ ?_⟩
  · simp only [gQ, pt_add₁, Prod.snd_add, add_zero]
  · simp only [gQ, pt_add₂, Prod.snd_add, cis_periodic p.2]

private theorem smoothTorus_gB (hu : ContDiff ℝ ∞ u) : SmoothTorus (gB u) := by
  have h1 := (smoothTorus_gP hu).der (0, 1)
  have h2 := (smoothTorus_gQ hu).der (1, 0)
  exact ⟨contDiff_const.mul (h1.smooth.sub h2.smooth),
    fun p ↦ by rw [gB, gB, h1.per₁, h2.per₁], fun p ↦ by rw [gB, gB, h1.per₂, h2.per₂]⟩

private theorem cf2_gB (hu : ContDiff ℝ ∞ u) (m n : ℤ) :
    cf2 (fun x y ↦ gB u (x, y)) m n = (m * cf2 (fun x y ↦ gQ u (x, y)) m n
      - n * cf2 (fun x y ↦ gP u (x, y)) m n) / 2 := by
  have h1 := (smoothTorus_gP hu).der (0, 1)
  have h2 := (smoothTorus_gQ hu).der (1, 0)
  have e : cf2 (fun x y ↦ gB u (x, y)) m n
      = Complex.I / 2 * (cf2 (fun x y ↦ der (0, 1) (gP u) (x, y)) m n
        - cf2 (fun x y ↦ der (1, 0) (gQ u) (x, y)) m n) := by
    rw [← cf2_sub (G := fun x y ↦ der (0, 1) (gP u) (x, y))
      (H := fun x y ↦ der (1, 0) (gQ u) (x, y)) h1.smooth.continuous h2.smooth.continuous,
      ← cf2_const_mul]
    rfl
  rw [e, (smoothTorus_gP hu).cf2_der₂, (smoothTorus_gQ hu).cf2_der₁]
  linear_combination (n * cf2 (fun x y ↦ gP u (x, y)) m n
    - m * cf2 (fun x y ↦ gQ u (x, y)) m n) / 2 * Complex.I_sq

private theorem gB_eq (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    gB u (x, y) = cis x * conj (cis y) * leviCoeff u 0 1 (cis x, cis y)
      - conj (cis x * conj (cis y) * leviCoeff u 0 1 (cis x, cis y)) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (cis x, cis y) :=
    ((hu2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have dc : ∀ t, HasDerivAt cis (cis t * Complex.I) t := fun t ↦ hasDerivAt_circleMap 0 1 t
  set H := fderiv ℝ (fderiv ℝ u) (cis x, cis y)
  have d1 : der (0, 1) (gP u) (x, y) = (H (0, cis y * Complex.I) (cis x, 0) : ℂ) := by
    refine ((smoothTorus_gP hu).hasDerivAt₂ x y).unique ?_
    have hpt : HasDerivAt (fun t : ℝ ↦ ((cis x, cis t) : ℂ × ℂ)) (0, cis y * Complex.I) y :=
      (hasDerivAt_const y (cis x)).prodMk (dc y)
    have h1 := hdu.hasFDerivAt.comp_hasDerivAt y hpt
    exact ((ContinuousLinearMap.apply ℝ ℝ ((cis x, 0) : ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt y
      h1).ofReal_comp
  have d2 : der (1, 0) (gQ u) (x, y) = (H (cis x * Complex.I, 0) (0, cis y) : ℂ) := by
    refine ((smoothTorus_gQ hu).hasDerivAt₁ x y).unique ?_
    have hpt : HasDerivAt (fun t : ℝ ↦ ((cis t, cis y) : ℂ × ℂ)) (cis x * Complex.I, 0) x :=
      (dc x).prodMk (hasDerivAt_const x (cis y))
    have h1 := hdu.hasFDerivAt.comp_hasDerivAt x hpt
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0, cis y) : ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt x
      h1).ofReal_comp
  have hat : ContDiffAt ℝ 2 (fun z ↦ (u z : ℂ)) (cis x, cis y) :=
    (Complex.ofRealCLM.contDiff.comp hu2).contDiffAt
  have hh : ∀ a b, ZB.hess (fun z ↦ (u z : ℂ)) (cis x, cis y) a b = (H a b : ℂ) := by
    intro a b
    have h1 : fderiv ℝ (fun z ↦ (u z : ℂ))
        = fun z ↦ Complex.ofRealCLM.comp (fderiv ℝ u z) := by
      funext z
      exact (Complex.ofRealCLM.hasFDerivAt.comp z
        (hu2.differentiable (by norm_num)).differentiableAt.hasFDerivAt).fderiv
    have h := (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp
      (cis x, cis y) hdu.hasFDerivAt
    rw [ZB.hess, h1]
    exact congrArg (fun L ↦ L a b) h.fderiv
  have dec : ∀ w : ℂ, ((w, 0) : ℂ × ℂ) = w.re • (1, 0) + w.im • (Complex.I, 0) ∧
      ((0, w) : ℂ × ℂ) = w.re • (0, 1) + w.im • (0, Complex.I) := fun w ↦ by
    constructor <;> ext1 <;> simp [Complex.real_smul, Complex.re_add_im]
  have e0 : ZB.dir 0 = ((1, 0) : ℂ × ℂ) := by simp [ZB.dir]
  have e1 : ZB.dir 1 = ((0, 1) : ℂ × ℂ) := by simp [ZB.dir]
  have i0 : Complex.I • ((1, 0) : ℂ × ℂ) = (Complex.I, 0) := by ext1 <;> simp
  have i1 : Complex.I • ((0, 1) : ℂ × ℂ) = (0, Complex.I) := by ext1 <;> simp
  have hsymm : ∀ a b, H a b = H b a := fun a b ↦
    (hu2.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  rw [gB, d1, d2, hsymm (0, cis y * Complex.I), leviCoeff, ZB.dz_dzbar_eq hat, e0, e1, i0, i1,
    hh, hh, hh, hh, (dec (cis x)).1, (dec (cis x * Complex.I)).1, (dec (cis y)).2,
    (dec (cis y * Complex.I)).2]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero]
  simp only [map_mul, map_div₀, map_add, map_sub, Complex.conj_conj, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

/-! ### The pluriharmonic correction -/

/-- The coefficients of the holomorphic function whose real part is subtracted from `u`. -/
private noncomputable def coef (u : ℂ × ℂ → ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∧ p.2 = 0 then cf2 (fun x y ↦ gU u (x, y)) 0 0 / 2
  else ((if p.1 = 0 then cf2 (fun x y ↦ gU u (x, y)) p.1 p.2
      else cf2 (fun x y ↦ gP u (x, y)) p.1 p.2 / p.1)
    + (if p.2 = 0 then cf2 (fun x y ↦ gU u (x, y)) p.1 p.2
      else cf2 (fun x y ↦ gQ u (x, y)) p.1 p.2 / p.2)) / 2

private theorem norm_coef_le (p : ℕ × ℕ) : ‖coef u p‖
    ≤ ‖cf2 (fun x y ↦ gU u (x, y)) p.1 p.2‖ + ‖cf2 (fun x y ↦ gP u (x, y)) p.1 p.2‖
      + ‖cf2 (fun x y ↦ gQ u (x, y)) p.1 p.2‖ := by
  set U := cf2 (fun x y ↦ gU u (x, y)) p.1 p.2 with hU
  set P := cf2 (fun x y ↦ gP u (x, y)) p.1 p.2
  set Q := cf2 (fun x y ↦ gQ u (x, y)) p.1 p.2
  have hd : ∀ (k : ℕ) (z : ℂ), k ≠ 0 → ‖z / k‖ ≤ ‖z‖ := fun k z hk ↦ by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk)
  have h2 : ∀ z : ℂ, ‖z / 2‖ = ‖z‖ / 2 := fun z ↦ by rw [norm_div, Complex.norm_two]
  unfold coef
  split_ifs with h h1 h3 h3
  · have e : cf2 (fun x y ↦ gU u (x, y)) 0 0 = U := by
      rw [hU, h.1, h.2, Nat.cast_zero]
    rw [e, h2]
    linarith [norm_nonneg U, norm_nonneg P, norm_nonneg Q]
  · exact absurd ⟨h1, h3⟩ h
  · rw [h2]
    have := (norm_add_le U (Q / p.2)).trans (add_le_add le_rfl (hd p.2 Q h3))
    linarith [norm_nonneg U, norm_nonneg P, norm_nonneg Q]
  · rw [h2]
    have := (norm_add_le (P / p.1) U).trans (add_le_add (hd p.1 P h1) le_rfl)
    linarith [norm_nonneg U, norm_nonneg P, norm_nonneg Q]
  · rw [h2]
    have := (norm_add_le (P / p.1) (Q / p.2)).trans (add_le_add (hd p.1 P h1) (hd p.2 Q h3))
    linarith [norm_nonneg U, norm_nonneg P, norm_nonneg Q]

private theorem summable_one_div_one_add_sq :
    Summable fun a : ℕ ↦ 1 / (1 + (a : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  have : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem rapid_coef (hu : ContDiff ℝ ∞ u) : Rapid (coef u) := by
  intro k
  obtain ⟨C₁, h1⟩ := (smoothTorus_gU hu).decay (k + 1)
  obtain ⟨C₂, h2⟩ := (smoothTorus_gP hu).decay (k + 1)
  obtain ⟨C₃, h3⟩ := (smoothTorus_gQ hu).decay (k + 1)
  have hs := Summable.mul_of_nonneg summable_one_div_one_add_sq summable_one_div_one_add_sq
    (fun a ↦ by positivity) (fun a ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
    (hs.mul_left ((C₁ + C₂ + C₃) * 4 ^ k))
  set a : ℝ := (p.1 : ℝ) with ha
  set b : ℝ := (p.2 : ℝ) with hb
  have h4 : ‖coef u p‖ * ((1 + a ^ 2) ^ (k + 1) * (1 + b ^ 2) ^ (k + 1)) ≤ C₁ + C₂ + C₃ := by
    refine (mul_le_mul_of_nonneg_right (norm_coef_le p) (by positivity)).trans ?_
    rw [add_mul, add_mul]
    have e1 := h1 p.1 p.2
    have e2 := h2 p.1 p.2
    have e3 := h3 p.1 p.2
    simp only [Int.cast_natCast, ← ha, ← hb] at e1 e2 e3
    exact add_le_add (add_le_add e1 e2) e3
  have h5 : ∀ t : ℝ, 0 ≤ t → (t + 1) ^ k ≤ 2 ^ k * (1 + t ^ 2) ^ k := fun t ht ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (t - 1)]) k
  have h6 : (a + 1) ^ k * (b + 1) ^ k ≤ 4 ^ k * ((1 + a ^ 2) ^ k * (1 + b ^ 2) ^ k) := by
    refine (mul_le_mul (h5 a (by positivity)) (h5 b (by positivity)) (by positivity)
      (by positivity)).trans_eq ?_
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    ring
  rw [show (C₁ + C₂ + C₃) * 4 ^ k * (1 / (1 + a ^ 2) * (1 / (1 + b ^ 2)))
      = (C₁ + C₂ + C₃) * 4 ^ k / ((1 + a ^ 2) * (1 + b ^ 2)) by field_simp,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))
    (by positivity)).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 4 ^ k))
  rw [pow_succ, pow_succ]; ring

/-! ### The logarithmic potentials and the term over the torus -/

private noncomputable def w₁ (u : ℂ × ℂ → ℝ) (x y : ℝ) : ℝ :=
  (2 * π)⁻¹ * logPot (fun q ↦ lap₁ u (q.1, cis q.2)) x y

private noncomputable def w₂ (u : ℂ × ℂ → ℝ) (x y : ℝ) : ℝ :=
  (2 * π)⁻¹ * logPot (fun q ↦ lap₂ u (cis q.2, q.1)) y x

private theorem continuous_lap (hu : ContDiff ℝ ∞ u) :
    Continuous (lap₁ u) ∧ Continuous (lap₂ u) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have h : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ⟨((h.clm_apply continuous_const).clm_apply continuous_const).add
      ((h.clm_apply continuous_const).clm_apply continuous_const),
    continuousOn_univ.1 (continuousOn_lap₂ isOpen_univ hu2.contDiffOn)⟩

private theorem continuous_scaled (c : ℝ) (F : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry fun x y ↦ c * F x y) := continuous_const.mul h

private theorem continuous_scaled_swap (c : ℝ) (F : ℝ → ℝ → ℝ)
    (h : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry fun x y ↦ c * F y x) :=
  continuous_const.mul (h.comp continuous_swap)

private theorem continuous_w (hu : ContDiff ℝ ∞ u) :
    Continuous (Function.uncurry (w₁ u)) ∧ Continuous (Function.uncurry (w₂ u)) := by
  obtain ⟨h1, h2⟩ := continuous_lap hu
  have f1 : Continuous fun q : ℂ × ℝ ↦ (q.1, cis q.2) :=
    continuous_fst.prodMk (continuous_cis.comp continuous_snd)
  have f2 : Continuous fun q : ℂ × ℝ ↦ (cis q.2, q.1) :=
    (continuous_cis.comp continuous_snd).prodMk continuous_fst
  have g1 : Continuous fun q : ℂ × ℝ ↦ lap₁ u (q.1, cis q.2) := Continuous.comp (g := lap₁ u) h1 f1
  have g2 : Continuous fun q : ℂ × ℝ ↦ lap₂ u (cis q.2, q.1) := Continuous.comp (g := lap₂ u) h2 f2
  exact ⟨continuous_scaled _ (logPot fun q ↦ lap₁ u (q.1, cis q.2)) (continuous_logPot g1),
    continuous_scaled_swap _ (logPot fun q ↦ lap₂ u (cis q.2, q.1)) (continuous_logPot g2)⟩

private theorem periodic_w (x y : ℝ) :
    (w₁ u (x + 2 * π) y = w₁ u x y ∧ w₁ u x (y + 2 * π) = w₁ u x y) ∧
      (w₂ u (x + 2 * π) y = w₂ u x y ∧ w₂ u x (y + 2 * π) = w₂ u x y) := by
  simp only [w₁, w₂, logPot, cis_periodic x, cis_periodic y, and_self]

private theorem cf2_w₁ (hu : ContDiff ℝ ∞ u) (m n : ℤ) :
    cf2 (fun x y ↦ (w₁ u x y : ℂ)) m n = if m = 0 then 0 else
      cf2 (fun x y ↦ gU u (x, y)) m n
        - cf2 (fun x y ↦ gP u (x, y)) m n / (m.natAbs : ℂ) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have cw : Continuous (Function.uncurry fun x y ↦ (w₁ u x y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_w hu).1
  have cU : Continuous (Function.uncurry fun x y ↦ gU u (x, y)) :=
    (smoothTorus_gU hu).smooth.continuous
  have cP : Continuous (Function.uncurry fun x y ↦ gP u (x, y)) :=
    (smoothTorus_gP hu).smooth.continuous
  have key : ∀ y, cf (fun x ↦ (w₁ u x y : ℂ)) m = if m = 0 then 0 else
      cf (fun x ↦ gU u (x, y)) m - cf (fun x ↦ gP u (x, y)) m / (m.natAbs : ℂ) := by
    intro y
    have hv : ContDiff ℝ 2 fun w ↦ u (w, cis y) := hu2.comp (contDiff_prodMk_left _)
    have hg : Continuous fun q : ℂ × ℝ ↦ lap₁ u (q.1, cis q.2) :=
      (continuous_lap hu).1.comp (continuous_fst.prodMk (continuous_cis.comp continuous_snd))
    have hgv : ∀ ζ, lap₁ u (ζ, cis y) = Δ (fun w ↦ u (w, cis y)) ζ := by
      intro ζ
      have h1 := laplacian_slice_snd (u := u ∘ Prod.swap) (a := cis y) (w := ζ) isOpen_univ
        (hu2.comp (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff).contDiffOn (mem_univ _)
      rw [lap₂_comp_swap isOpen_univ hu2.contDiffOn (mem_univ _)] at h1
      exact h1.symm
    have h := cf_logPot hv hg y hgv m
    have e : (fun x ↦ (fderiv ℝ (fun w ↦ u (w, cis y)) (cis x) (cis x) : ℂ))
        = fun x ↦ gP u (x, y) := by
      funext x
      have hd := ((hu2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp (cis x)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (cis x) (cis y))).fderiv
      exact congrArg (fun L ↦ ((L (cis x) : ℝ) : ℂ)) hd
    rw [e] at h
    exact h
  rw [cf2_swap cw, cf2_swap cU, cf2_swap cP]
  simp only [key]
  split_ifs
  · simp [cf, avg]
  · have i1 := (continuous_cf_slice (G := fun y x ↦ gU u (x, y))
      (cU.comp continuous_swap) m).intervalIntegrable (μ := volume) 0 (2 * π)
    have i2 := (continuous_cf_slice (G := fun y x ↦ gP u (x, y))
      (cP.comp continuous_swap) m).intervalIntegrable (μ := volume) 0 (2 * π)
    simp only [div_eq_mul_inv]
    rw [cf_sub i1 (i2.mul_const _), cf_mul_const]

private theorem cf2_w₂ (hu : ContDiff ℝ ∞ u) (m n : ℤ) :
    cf2 (fun x y ↦ (w₂ u x y : ℂ)) m n = if n = 0 then 0 else
      cf2 (fun x y ↦ gU u (x, y)) m n
        - cf2 (fun x y ↦ gQ u (x, y)) m n / (n.natAbs : ℂ) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have cU : Continuous (Function.uncurry fun x y ↦ gU u (x, y)) :=
    (smoothTorus_gU hu).smooth.continuous
  have cQ : Continuous (Function.uncurry fun x y ↦ gQ u (x, y)) :=
    (smoothTorus_gQ hu).smooth.continuous
  have key : ∀ x, cf (fun y ↦ (w₂ u x y : ℂ)) n = if n = 0 then 0 else
      cf (fun y ↦ gU u (x, y)) n - cf (fun y ↦ gQ u (x, y)) n / (n.natAbs : ℂ) := by
    intro x
    have hv : ContDiff ℝ 2 fun w ↦ u (cis x, w) := hu2.comp (contDiff_prodMk_right _)
    have hg : Continuous fun q : ℂ × ℝ ↦ lap₂ u (cis q.2, q.1) :=
      (continuous_lap hu).2.comp ((continuous_cis.comp continuous_snd).prodMk continuous_fst)
    have hgv : ∀ ζ, lap₂ u (cis x, ζ) = Δ (fun w ↦ u (cis x, w)) ζ := fun ζ ↦
      (laplacian_slice_snd isOpen_univ hu2.contDiffOn (mem_univ _)).symm
    have h := cf_logPot hv hg x hgv n
    have e : (fun y ↦ (fderiv ℝ (fun w ↦ u (cis x, w)) (cis y) (cis y) : ℂ))
        = fun y ↦ gQ u (x, y) := by
      funext y
      have hd := ((hu2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp (cis y)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (cis x) (cis y))).fderiv
      exact congrArg (fun L ↦ ((L (cis y) : ℝ) : ℂ)) hd
    rw [e] at h
    exact h
  unfold cf2
  simp only [key]
  split_ifs
  · simp [cf, avg]
  · have i1 := (continuous_cf_slice (G := fun x y ↦ gU u (x, y)) cU n).intervalIntegrable
      (μ := volume) 0 (2 * π)
    have i2 := (continuous_cf_slice (G := fun x y ↦ gQ u (x, y)) cQ n).intervalIntegrable
      (μ := volume) 0 (2 * π)
    simp only [div_eq_mul_inv]
    rw [cf_sub i1 (i2.mul_const _), cf_mul_const]

private noncomputable def kK (x : ℝ) : ℂ := Complex.log (1 - cis x)

private noncomputable def conv₂ (u : ℂ × ℂ → ℝ) (x y : ℝ) : ℂ :=
  avg fun θ ↦ kK (-θ) * gB u (x, y - θ)

private noncomputable def conv (u : ℂ × ℂ → ℝ) (x y : ℝ) : ℂ :=
  avg fun θ ↦ kK θ * conv₂ u (x - θ) y

private theorem periodic_kK : Function.Periodic kK (2 * π) := fun x ↦ by
  simp only [kK, cis_periodic x]

private theorem integrable_kK : IntervalIntegrable kK volume 0 (2 * π) ∧
    IntervalIntegrable (fun θ ↦ kK (-θ)) volume 0 (2 * π) := by
  have h : IntervalIntegrable kK volume 0 (2 * π) := by
    have h := intervalIntegrable_log_one_sub_ex
    simp only [ex_neg_one] at h
    exact h
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hall : IntervalIntegrable kK volume (-0) (-(2 * π)) :=
    periodic_kK.intervalIntegrable₀ h2π h _ _
  refine ⟨h, ?_⟩
  simpa using (IntervalIntegrable.iff_comp_neg (by simp)).1 hall

private theorem cf_kK (k : ℤ) : cf kK k = if 1 ≤ k then -(1 / (k : ℂ)) else 0 := by
  have h := cf_log (w := 1) (by simp) k
  simp only [one_mul, ex_neg_one, one_pow] at h
  exact h

private theorem continuous_conv (hu : ContDiff ℝ ∞ u) :
    Continuous (Function.uncurry (conv₂ u)) ∧ Continuous (Function.uncurry (conv u)) ∧
      ∃ C : ℝ, (∀ p, ‖gB u p‖ ≤ C) ∧ ∃ D : ℝ, ∀ x y, ‖conv₂ u x y‖ ≤ D := by
  have hB := smoothTorus_gB hu
  obtain ⟨C, hC⟩ := hB.bounded
  have c2 : Continuous (Function.uncurry (conv₂ u)) :=
    continuous_avg integrable_kK.2 (B := fun (p : ℝ × ℝ) θ ↦ gB u (p.1, p.2 - θ))
      (hB.smooth.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub continuous_snd))) fun _ _ ↦ hC _
  have hD : ∃ D : ℝ, ∀ x y, ‖conv₂ u x y‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))).exists_bound_of_continuousOn c2.continuousOn
    refine ⟨D, fun x y ↦ ?_⟩
    have h2π : 0 < 2 * π := by positivity
    have p1 : Function.Periodic (fun x ↦ conv₂ u x y) (2 * π) := fun x ↦ by
      have : ∀ t, gB u (x + 2 * π, t) = gB u (x, t) := fun t ↦ by
        simpa using hB.per₁ (x, t)
      simp only [conv₂, this]
    obtain ⟨x', hx, ex1⟩ := p1.exists_mem_Ico₀ h2π x
    have p2 : Function.Periodic (fun y ↦ conv₂ u x' y) (2 * π) := fun y ↦ by
      have : ∀ θ, gB u (x', y + 2 * π - θ) = gB u (x', y - θ) := fun θ ↦ by
        rw [show y + 2 * π - θ = y - θ + 2 * π by ring]
        simpa using hB.per₂ (x', y - θ)
      simp only [conv₂, this]
    obtain ⟨y', hy, ey1⟩ := p2.exists_mem_Ico₀ h2π y
    rw [show conv₂ u x y = conv₂ u x' y' from ex1.trans ey1]
    exact hD (x', y') ⟨Ico_subset_Icc_self hx, Ico_subset_Icc_self hy⟩
  obtain ⟨D, hD'⟩ := hD
  refine ⟨c2, ?_, C, hC, D, hD'⟩
  exact continuous_avg integrable_kK.1 (B := fun (p : ℝ × ℝ) θ ↦ conv₂ u (p.1 - θ) p.2)
    (c2.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))) fun _ _ ↦ hD' _ _

private theorem periodic_conv (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    conv u (x + 2 * π) y = conv u x y ∧ conv u x (y + 2 * π) = conv u x y := by
  have hB := smoothTorus_gB hu
  have p1 : ∀ x t, gB u (x + 2 * π, t) = gB u (x, t) := fun x t ↦ by simpa using hB.per₁ (x, t)
  have p2 : ∀ x t, gB u (x, t + 2 * π) = gB u (x, t) := fun x t ↦ by simpa using hB.per₂ (x, t)
  have q1 : ∀ x y, conv₂ u (x + 2 * π) y = conv₂ u x y := fun x y ↦ by simp only [conv₂, p1]
  have q2 : ∀ x y, conv₂ u x (y + 2 * π) = conv₂ u x y := fun x y ↦ by
    have : ∀ θ, gB u (x, y + 2 * π - θ) = gB u (x, y - θ) := fun θ ↦ by
      rw [show y + 2 * π - θ = y - θ + 2 * π by ring, p2]
    simp only [conv₂, this]
  constructor
  · have : ∀ θ, conv₂ u (x + 2 * π - θ) y = conv₂ u (x - θ) y := fun θ ↦ by
      rw [show x + 2 * π - θ = x - θ + 2 * π by ring, q1]
    simp only [conv, this]
  · simp only [conv, q2]

private theorem cf2_conv (hu : ContDiff ℝ ∞ u) (m n : ℤ) :
    cf2 (conv u) m n = cf kK m * cf kK (-n) * cf2 (fun x y ↦ gB u (x, y)) m n := by
  have hB := smoothTorus_gB hu
  obtain ⟨c2, -, C, hC, D, hD⟩ := continuous_conv hu
  have cB : Continuous (Function.uncurry fun x y ↦ gB u (x, y)) := hB.smooth.continuous
  have e1 : ∀ x', cf (conv₂ u x') n = cf kK (-n) * cf (fun y ↦ gB u (x', y)) n := fun x' ↦ by
    have h := cf_conv integrable_kK.2 (B := fun y ↦ gB u (x', y)) (continuous_slice cB x')
      (fun y ↦ by simpa using hB.per₂ (x', y)) (fun _ ↦ hC _) n
    rw [cf_reflect periodic_kK] at h
    exact h
  have e2 : ∀ x, cf (conv u x) n = avg fun θ ↦ kK θ * (cf kK (-n)
      * cf (fun y ↦ gB u (x - θ, y)) n) := fun x ↦ by
    have h := cf_avg integrable_kK.1 (B := fun y θ ↦ conv₂ u (x - θ) y)
      (c2.comp ((continuous_const.sub continuous_snd).prodMk continuous_fst))
      (fun _ _ ↦ hD _ _) n
    simp only [e1] at h
    exact h
  have cc := continuous_cf_slice cB n
  have h := cf_conv integrable_kK.1 (B := fun x ↦ cf kK (-n) * cf (fun y ↦ gB u (x, y)) n)
    (C := ‖cf kK (-n)‖ * C) (continuous_const.mul cc)
    (fun x ↦ by
      have : (fun y ↦ gB u (x + 2 * π, y)) = fun y ↦ gB u (x, y) :=
        funext fun y ↦ by simpa using hB.per₁ (x, y)
      simp only [this])
    (fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_cf_le (fun _ ↦ hC _) n) (norm_nonneg _)) m
  rw [cf2]
  simp only [e2]
  rw [h, cf_const_mul, cf2, mul_assoc]

private theorem torusTerm_eq (hu : ContDiff ℝ ∞ u) (φ₁ φ₂ : ℝ) :
    torusTerm u (cis φ₁, cis φ₂) = 2 * (conv u φ₁ φ₂).re := by
  have hB := smoothTorus_gB hu
  set I : ℂ := ∫ s₁ in (0)..(2 * π), ∫ s₂ in (0)..(2 * π),
    kK (φ₁ - s₁) * kK (s₂ - φ₂) * gB u (s₁, s₂) with hI
  have e1 : torusTerm u (cis φ₁, cis φ₂) = 1 / (2 * π ^ 2) * I.re := by
    unfold torusTerm
    congr 2
    refine intervalIntegral.integral_congr fun s₁ _ ↦ intervalIntegral.integral_congr
      fun s₂ _ ↦ ?_
    have a1 : conj (circleMap 0 1 s₁) * cis φ₁ = cis (φ₁ - s₁) := by
      change conj (cis s₁) * cis φ₁ = _
      rw [← ex_neg_one, ← ex_neg_one, ← ex_neg_one, conj_ex, ex, ex, ex, ← Complex.exp_add]
      congr 1; push_cast; ring
    have a2 : circleMap 0 1 s₂ * conj (cis φ₂) = cis (s₂ - φ₂) := by
      change cis s₂ * conj (cis φ₂) = _
      rw [← ex_neg_one, ← ex_neg_one, ← ex_neg_one, conj_ex, ex, ex, ex, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [gB_eq hu]
    unfold kK
    rw [← a1, ← a2]
    rfl
  have e2 : conv u φ₁ φ₂ = (2 * (π : ℂ))⁻¹ * (2 * (π : ℂ))⁻¹ * I := by
    have p2 : ∀ s₁ t, gB u (s₁, t + 2 * π) = gB u (s₁, t) := fun s₁ t ↦ by
      simpa using hB.per₂ (s₁, t)
    have p1 : ∀ t y, gB u (t + 2 * π, y) = gB u (t, y) := fun t y ↦ by
      simpa using hB.per₁ (t, y)
    have h2 : ∀ s₁, conv₂ u s₁ φ₂ = avg fun s₂ ↦ kK (s₂ - φ₂) * gB u (s₁, s₂) := by
      intro s₁
      have hp : Function.Periodic (fun s₂ ↦ kK (s₂ - φ₂) * gB u (s₁, s₂)) (2 * π) := fun s ↦ by
        have : kK (s + 2 * π - φ₂) = kK (s - φ₂) := by
          rw [show s + 2 * π - φ₂ = s - φ₂ + 2 * π by ring, periodic_kK]
        simp only [this, p2]
      rw [← avg_sub_left hp φ₂, conv₂]
      congr 1; funext θ
      rw [show φ₂ - θ - φ₂ = -θ by ring]
    have hp : Function.Periodic (fun s₁ ↦ kK (φ₁ - s₁) * conv₂ u s₁ φ₂) (2 * π) := fun s ↦ by
      have e : kK (φ₁ - (s + 2 * π)) = kK (φ₁ - s) := by
        rw [show φ₁ - (s + 2 * π) = φ₁ - s - 2 * π by ring, periodic_kK.sub_eq]
      have e' : conv₂ u (s + 2 * π) φ₂ = conv₂ u s φ₂ := by simp only [conv₂, p1]
      simp only [e, e']
    have h3 : conv u φ₁ φ₂ = avg fun s₁ ↦ kK (φ₁ - s₁) * conv₂ u s₁ φ₂ := by
      rw [← avg_sub_left hp φ₁, conv]
      congr 1; funext θ
      rw [show φ₁ - (φ₁ - θ) = θ by ring]
    rw [h3, hI]
    simp only [h2, avg]
    rw [mul_assoc, ← intervalIntegral.integral_const_mul (2 * (π : ℂ))⁻¹
      (fun s₁ ↦ ∫ s₂ in (0)..(2 * π), kK (φ₁ - s₁) * kK (s₂ - φ₂) * gB u (s₁, s₂))]
    congr 1
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  have e3 : (2 * (π : ℂ))⁻¹ * (2 * (π : ℂ))⁻¹ = (((2 * π)⁻¹ * (2 * π)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3, Complex.re_ofReal_mul]
  field_simp

/-! ### Lemma 2.5 -/

private noncomputable def coefZ (u : ℂ × ℂ → ℝ) (m n : ℤ) : ℂ :=
  if 0 ≤ m ∧ 0 ≤ n then coef u (m.toNat, n.toNat) else 0

private noncomputable def psi (u : ℂ × ℂ → ℝ) (x y : ℝ) : ℂ := psum (coef u) (cis x, cis y)

private noncomputable def rest (u : ℂ × ℂ → ℝ) (x y : ℝ) : ℂ :=
  gU u (x, y) - (psi u x y + conj (psi u x y))
    - 2⁻¹ * ((w₁ u x y : ℂ) + (w₂ u x y : ℂ)) - (conv u x y + conj (conv u x y))

private theorem conj_cf2_real (G : ℝ → ℝ → ℂ) (hG : ∀ x y, conj (G x y) = G x y) (m n : ℤ) :
    conj (cf2 G (-m) (-n)) = cf2 G m n := by
  rw [← cf2_conj]
  simp only [hG]

private theorem cf2_rest (hu : ContDiff ℝ ∞ u) (m n : ℤ) :
    cf2 (rest u) m n = cf2 (fun x y ↦ gU u (x, y)) m n
      - (coefZ u m n + conj (coefZ u (-m) (-n)))
      - 2⁻¹ * (cf2 (fun x y ↦ (w₁ u x y : ℂ)) m n + cf2 (fun x y ↦ (w₂ u x y : ℂ)) m n)
      - (cf2 (conv u) m n + conj (cf2 (conv u) (-m) (-n))) := by
  have hr := rapid_coef hu
  have cU : Continuous (Function.uncurry fun x y ↦ gU u (x, y)) :=
    (smoothTorus_gU hu).smooth.continuous
  have cψ : Continuous (Function.uncurry (psi u)) := continuous_psum_cis hr
  have cψ' : Continuous (Function.uncurry fun x y ↦ conj (psi u x y)) :=
    Complex.continuous_conj.comp cψ
  have cw₁ : Continuous (Function.uncurry fun x y ↦ (w₁ u x y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_w hu).1
  have cw₂ : Continuous (Function.uncurry fun x y ↦ (w₂ u x y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_w hu).2
  have cF : Continuous (Function.uncurry (conv u)) := (continuous_conv hu).2.1
  have cF' : Continuous (Function.uncurry fun x y ↦ conj (conv u x y)) :=
    Complex.continuous_conj.comp cF
  have s1 : Continuous (Function.uncurry fun x y ↦ psi u x y + conj (psi u x y)) := cψ.add cψ'
  have s2 : Continuous (Function.uncurry fun x y ↦ 2⁻¹ * ((w₁ u x y : ℂ) + (w₂ u x y : ℂ))) :=
    (continuous_const.mul (cw₁.add cw₂) : _)
  have s3 : Continuous (Function.uncurry fun x y ↦ conv u x y + conj (conv u x y)) := cF.add cF'
  have t1 : Continuous (Function.uncurry fun x y ↦
      gU u (x, y) - (psi u x y + conj (psi u x y))) := cU.sub s1
  have t2 : Continuous (Function.uncurry fun x y ↦ gU u (x, y) - (psi u x y + conj (psi u x y))
      - 2⁻¹ * ((w₁ u x y : ℂ) + (w₂ u x y : ℂ))) := t1.sub s2
  have hψ : ∀ m n, cf2 (psi u) m n = coefZ u m n := fun m n ↦ cf2_psum hr m n
  unfold rest
  rw [cf2_sub t2 s3, cf2_sub t1 s2, cf2_sub cU s1, cf2_add cψ cψ', cf2_const_mul,
    cf2_add cw₁ cw₂, cf2_add cF cF', cf2_conj, cf2_conj, hψ, hψ]

private theorem coefZ_eq_zero {k l : ℤ} (h : k < 0 ∨ l < 0) : coefZ u k l = 0 := by
  rw [coefZ, ite_eq_right (by omega)]

private theorem conj_gU (m n : ℤ) : conj (cf2 (fun x y ↦ gU u (x, y)) (-m) (-n))
    = cf2 (fun x y ↦ gU u (x, y)) m n :=
  conj_cf2_real _ (fun _ _ ↦ Complex.conj_ofReal _) m n

private theorem conj_gP (m n : ℤ) : conj (cf2 (fun x y ↦ gP u (x, y)) (-m) (-n))
    = cf2 (fun x y ↦ gP u (x, y)) m n :=
  conj_cf2_real _ (fun _ _ ↦ Complex.conj_ofReal _) m n

private theorem conj_gQ (m n : ℤ) : conj (cf2 (fun x y ↦ gQ u (x, y)) (-m) (-n))
    = cf2 (fun x y ↦ gQ u (x, y)) m n :=
  conj_cf2_real _ (fun _ _ ↦ Complex.conj_ofReal _) m n

private theorem coefZ_add_same {m n : ℤ} (hs : (0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0))
    (h0 : ¬(m = 0 ∧ n = 0)) : coefZ u m n + conj (coefZ u (-m) (-n))
      = ((if m.natAbs = 0 then cf2 (fun x y ↦ gU u (x, y)) m n
            else cf2 (fun x y ↦ gP u (x, y)) m n / m.natAbs)
        + (if n.natAbs = 0 then cf2 (fun x y ↦ gU u (x, y)) m n
            else cf2 (fun x y ↦ gQ u (x, y)) m n / n.natAbs)) / 2 := by
  set U := cf2 (fun x y ↦ gU u (x, y)) m n with hU
  set P := cf2 (fun x y ↦ gP u (x, y)) m n with hP
  set Q := cf2 (fun x y ↦ gQ u (x, y)) m n with hQ
  have h1 : ¬(m.natAbs = 0 ∧ n.natAbs = 0) := by omega
  rcases hs with h | h
  · have ha : (m.natAbs : ℤ) = m := by omega
    have hb : (n.natAbs : ℤ) = n := by omega
    rw [coefZ_eq_zero (k := -m) (l := -n) (by omega), map_zero, add_zero, coefZ,
      ite_eq_left h, coef]
    simp only [show m.toNat = m.natAbs by omega, show n.toNat = n.natAbs by omega,
      ite_eq_right h1, ha, hb, ← hU, ← hP, ← hQ]
  · have ha : (m.natAbs : ℤ) = -m := by omega
    have hb : (n.natAbs : ℤ) = -n := by omega
    rw [coefZ_eq_zero (k := m) (l := n) (by omega), zero_add, coefZ, ite_eq_left (by omega),
      coef]
    simp only [show (-m).toNat = m.natAbs by omega, show (-n).toNat = n.natAbs by omega,
      ite_eq_right h1, ha, hb, map_div₀, map_add, apply_ite conj, conj_gU, conj_gP, conj_gQ,
      map_natCast, map_ofNat, ← hU, ← hP, ← hQ]

private theorem coefZ_add_zero : coefZ u 0 0 + conj (coefZ u (-0) (-0))
    = cf2 (fun x y ↦ gU u (x, y)) 0 0 := by
  have e : coefZ u 0 0 = cf2 (fun x y ↦ gU u (x, y)) 0 0 / 2 := by
    simp [coefZ, coef]
  have eU := conj_gU (u := u) 0 0
  rw [neg_zero] at eU ⊢
  rw [e, map_div₀, map_ofNat, eU]
  ring

/-- The identity between the coefficients, `m < 0`. -/
private theorem coef_identity_neg (m n : ℤ) (hm : m < 0) (U P Q S : ℂ) (h00 : m = 0 → n = 0 → S = U)
    (same : (0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0) → ¬(m = 0 ∧ n = 0) →
      S = ((if m.natAbs = 0 then U else P / m.natAbs)
        + (if n.natAbs = 0 then U else Q / n.natAbs)) / 2)
    (mixed : (0 < m ∧ n < 0) ∨ (m < 0 ∧ 0 < n) → S = 0) :
    U - S - 2⁻¹ * ((if m = 0 then 0 else U - P / (m.natAbs : ℂ))
        + (if n = 0 then 0 else U - Q / (n.natAbs : ℂ)))
      - ((if 1 ≤ m then -(1 / (m : ℂ)) else 0) * (if 1 ≤ -n then -(1 / ((-n : ℤ) : ℂ)) else 0)
          * ((m * Q - n * P) / 2)
        + conj (if 1 ≤ -m then -(1 / ((-m : ℤ) : ℂ)) else 0)
          * conj (if 1 ≤ n then -(1 / (n : ℂ)) else 0) * -((m * Q - n * P) / 2)) = 0 := by
  have absP : ∀ k : ℤ, 0 < k → (k.natAbs : ℂ) = k := fun k hk ↦ by
    rw [Nat.cast_natAbs, abs_of_pos hk]
  have absN : ∀ k : ℤ, k < 0 → (k.natAbs : ℂ) = -k := fun k hk ↦ by
    rw [Nat.cast_natAbs, abs_of_neg hk, Int.cast_neg]
  have ne : ∀ k : ℤ, k ≠ 0 → (k : ℂ) ≠ 0 ∧ k.natAbs ≠ 0 := fun k hk ↦
    ⟨Int.cast_ne_zero.2 hk, by omega⟩
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have m0 := ne m hm.ne
    have n0 := ne n hn.ne
    rw [same (Or.inr (by omega)) (by omega)]
    simp only [ite_eq_right m0.2, ite_eq_right n0.2, ite_eq_right hm.ne, ite_eq_right hn.ne,
      ite_eq_right (show ¬1 ≤ m by omega), ite_eq_left (show 1 ≤ -m by omega),
      ite_eq_left (show 1 ≤ -n by omega), ite_eq_right (show ¬1 ≤ n by omega),
      absN m hm, absN n hn, map_zero, map_neg, map_div₀, map_one, map_intCast]
    have h1 := m0.1
    have h2 := n0.1
    push_cast
    field_simp
    ring
  · have m0 := ne m hm.ne
    subst hn
    rw [same (Or.inr (by omega)) (by omega)]
    simp only [Int.natAbs_zero, ite_true, ite_eq_right m0.2, ite_eq_right hm.ne,
      ite_eq_right (show ¬1 ≤ m by omega), ite_eq_right (show ¬(1 : ℤ) ≤ 0 by omega),
      ite_eq_left (show 1 ≤ -m by omega), neg_zero, absN m hm, map_zero]
    have h1 := m0.1
    field_simp
    ring
  · have m0 := ne m hm.ne
    have n0 := ne n hn.ne'
    rw [mixed (Or.inr ⟨hm, hn⟩)]
    simp only [ite_eq_right hm.ne, ite_eq_right hn.ne',
      ite_eq_right (show ¬1 ≤ m by omega), ite_eq_left (show 1 ≤ -m by omega),
      ite_eq_right (show ¬1 ≤ -n by omega), ite_eq_left (show 1 ≤ n by omega),
      absN m hm, absP n hn, map_neg, map_div₀, map_one, map_intCast]
    have h1 := m0.1
    have h2 := n0.1
    push_cast
    field_simp
    ring

/-- The identity between the coefficients, `m = 0`. -/
private theorem coef_identity_zero (m n : ℤ) (hm : m = 0) (U P Q S : ℂ)
    (h00 : m = 0 → n = 0 → S = U)
    (same : (0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0) → ¬(m = 0 ∧ n = 0) →
      S = ((if m.natAbs = 0 then U else P / m.natAbs)
        + (if n.natAbs = 0 then U else Q / n.natAbs)) / 2)
    (mixed : (0 < m ∧ n < 0) ∨ (m < 0 ∧ 0 < n) → S = 0) :
    U - S - 2⁻¹ * ((if m = 0 then 0 else U - P / (m.natAbs : ℂ))
        + (if n = 0 then 0 else U - Q / (n.natAbs : ℂ)))
      - ((if 1 ≤ m then -(1 / (m : ℂ)) else 0) * (if 1 ≤ -n then -(1 / ((-n : ℤ) : ℂ)) else 0)
          * ((m * Q - n * P) / 2)
        + conj (if 1 ≤ -m then -(1 / ((-m : ℤ) : ℂ)) else 0)
          * conj (if 1 ≤ n then -(1 / (n : ℂ)) else 0) * -((m * Q - n * P) / 2)) = 0 := by
  have absP : ∀ k : ℤ, 0 < k → (k.natAbs : ℂ) = k := fun k hk ↦ by
    rw [Nat.cast_natAbs, abs_of_pos hk]
  have absN : ∀ k : ℤ, k < 0 → (k.natAbs : ℂ) = -k := fun k hk ↦ by
    rw [Nat.cast_natAbs, abs_of_neg hk, Int.cast_neg]
  have ne : ∀ k : ℤ, k ≠ 0 → (k : ℂ) ≠ 0 ∧ k.natAbs ≠ 0 := fun k hk ↦
    ⟨Int.cast_ne_zero.2 hk, by omega⟩
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have n0 := ne n hn.ne
    subst hm
    rw [same (Or.inr (by omega)) (by omega)]
    simp only [Int.natAbs_zero, ite_true, ite_eq_right n0.2, ite_eq_right hn.ne,
      ite_eq_right (show ¬1 ≤ n by omega), ite_eq_right (show ¬(1 : ℤ) ≤ 0 by omega),
      ite_eq_left (show 1 ≤ -n by omega), neg_zero, absN n hn, map_zero]
    have h1 := n0.1
    field_simp
    ring
  · rw [h00 hm hn]
    subst hm hn
    simp
  · have n0 := ne n hn.ne'
    subst hm
    rw [same (Or.inl (by omega)) (by omega)]
    simp only [Int.natAbs_zero, ite_true, ite_eq_right n0.2, ite_eq_right hn.ne',
      ite_eq_right (show ¬1 ≤ -n by omega), ite_eq_right (show ¬(1 : ℤ) ≤ 0 by omega),
      ite_eq_left (show 1 ≤ n by omega), neg_zero, absP n hn, map_zero]
    have h1 := n0.1
    field_simp
    ring

/-- The identity between the coefficients, `0 < m`. -/
private theorem coef_identity_pos (m n : ℤ) (hm : 0 < m) (U P Q S : ℂ) (h00 : m = 0 → n = 0 → S = U)
    (same : (0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0) → ¬(m = 0 ∧ n = 0) →
      S = ((if m.natAbs = 0 then U else P / m.natAbs)
        + (if n.natAbs = 0 then U else Q / n.natAbs)) / 2)
    (mixed : (0 < m ∧ n < 0) ∨ (m < 0 ∧ 0 < n) → S = 0) :
    U - S - 2⁻¹ * ((if m = 0 then 0 else U - P / (m.natAbs : ℂ))
        + (if n = 0 then 0 else U - Q / (n.natAbs : ℂ)))
      - ((if 1 ≤ m then -(1 / (m : ℂ)) else 0) * (if 1 ≤ -n then -(1 / ((-n : ℤ) : ℂ)) else 0)
          * ((m * Q - n * P) / 2)
        + conj (if 1 ≤ -m then -(1 / ((-m : ℤ) : ℂ)) else 0)
          * conj (if 1 ≤ n then -(1 / (n : ℂ)) else 0) * -((m * Q - n * P) / 2)) = 0 := by
  have absP : ∀ k : ℤ, 0 < k → (k.natAbs : ℂ) = k := fun k hk ↦ by
    rw [Nat.cast_natAbs, abs_of_pos hk]
  have absN : ∀ k : ℤ, k < 0 → (k.natAbs : ℂ) = -k := fun k hk ↦ by
    rw [Nat.cast_natAbs, abs_of_neg hk, Int.cast_neg]
  have ne : ∀ k : ℤ, k ≠ 0 → (k : ℂ) ≠ 0 ∧ k.natAbs ≠ 0 := fun k hk ↦
    ⟨Int.cast_ne_zero.2 hk, by omega⟩
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have m0 := ne m hm.ne'
    have n0 := ne n hn.ne
    rw [mixed (Or.inl ⟨hm, hn⟩)]
    simp only [ite_eq_right hm.ne', ite_eq_right hn.ne,
      ite_eq_left (show 1 ≤ m by omega), ite_eq_right (show ¬1 ≤ -m by omega),
      ite_eq_left (show 1 ≤ -n by omega), ite_eq_right (show ¬1 ≤ n by omega),
      absP m hm, absN n hn, map_zero]
    have h1 := m0.1
    have h2 := n0.1
    push_cast
    field_simp
    ring
  · have m0 := ne m hm.ne'
    subst hn
    rw [same (Or.inl (by omega)) (by omega)]
    simp only [Int.natAbs_zero, ite_true, ite_eq_right m0.2, ite_eq_right hm.ne',
      ite_eq_right (show ¬1 ≤ -m by omega), ite_eq_right (show ¬(1 : ℤ) ≤ 0 by omega),
      ite_eq_left (show 1 ≤ m by omega), neg_zero, absP m hm, map_zero]
    have h1 := m0.1
    field_simp
    ring
  · have m0 := ne m hm.ne'
    have n0 := ne n hn.ne'
    rw [same (Or.inl (by omega)) (by omega)]
    simp only [ite_eq_right m0.2, ite_eq_right n0.2, ite_eq_right hm.ne', ite_eq_right hn.ne',
      ite_eq_left (show 1 ≤ m by omega), ite_eq_right (show ¬1 ≤ -m by omega),
      ite_eq_right (show ¬1 ≤ -n by omega), ite_eq_left (show 1 ≤ n by omega),
      absP m hm, absP n hn, map_zero]
    have h1 := m0.1
    have h2 := n0.1
    field_simp
    ring

/-- The identity between the coefficients, for each pair of signs of the frequencies. -/
private theorem coef_identity (m n : ℤ) (U P Q S : ℂ) (h00 : m = 0 → n = 0 → S = U)
    (same : (0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0) → ¬(m = 0 ∧ n = 0) →
      S = ((if m.natAbs = 0 then U else P / m.natAbs)
        + (if n.natAbs = 0 then U else Q / n.natAbs)) / 2)
    (mixed : (0 < m ∧ n < 0) ∨ (m < 0 ∧ 0 < n) → S = 0) :
    U - S - 2⁻¹ * ((if m = 0 then 0 else U - P / (m.natAbs : ℂ))
        + (if n = 0 then 0 else U - Q / (n.natAbs : ℂ)))
      - ((if 1 ≤ m then -(1 / (m : ℂ)) else 0) * (if 1 ≤ -n then -(1 / ((-n : ℤ) : ℂ)) else 0)
          * ((m * Q - n * P) / 2)
        + conj (if 1 ≤ -m then -(1 / ((-m : ℤ) : ℂ)) else 0)
          * conj (if 1 ≤ n then -(1 / (n : ℂ)) else 0) * -((m * Q - n * P) / 2)) = 0 := by
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exact coef_identity_neg m n hm U P Q S h00 same mixed
  · exact coef_identity_zero m n hm U P Q S h00 same mixed
  · exact coef_identity_pos m n hm U P Q S h00 same mixed

private theorem cf2_rest_eq_zero (hu : ContDiff ℝ ∞ u) (m n : ℤ) : cf2 (rest u) m n = 0 := by
  have rB : conj (cf2 (fun x y ↦ gB u (x, y)) (-m) (-n))
      = -cf2 (fun x y ↦ gB u (x, y)) m n := by
    rw [cf2_gB hu, cf2_gB hu, map_div₀, map_sub, map_mul, map_mul, conj_gP, conj_gQ, map_ofNat,
      map_intCast, map_intCast]
    push_cast; ring
  rw [cf2_rest hu, cf2_w₁ hu, cf2_w₂ hu, cf2_conv hu, cf2_conv hu, map_mul, map_mul, rB,
    cf2_gB hu]
  simp only [cf_kK, neg_neg]
  refine coef_identity m n _ _ _ _ (fun hm hn ↦ ?_) coefZ_add_same fun h ↦ ?_
  · subst hm hn
    exact coefZ_add_zero
  · rw [coefZ_eq_zero (k := m) (l := n) (by omega),
      coefZ_eq_zero (k := -m) (l := -n) (by omega), map_zero, add_zero]

/-- **Lemma 2.5**, with the sign of the last term corrected, for `Θ = i∂∂̄u` with `u` smooth in
`ℂ²`: the equation `i∂∂̄v = Θ` has a solution, smooth up to the boundary, with explicit values on
the torus. The thesis starts from a real form `Θ`, smooth in the closed bidisc; it must be closed.
For a closed real form `Θ` see `lemma2_5_form`. -/
theorem lemma2_5 {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ v : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ z ∈ ball 0 1, v z = u z + (G z).re) ∧
        ∀ z ∈ COC.torus 1 1, v z = slicePotential u z + torusTerm u z := by
  have hr := rapid_coef hu
  set G : ℂ × ℂ → ℂ := fun z ↦ (-2) * psum (coef u) z with hG
  refine ⟨fun z ↦ u z + (G z).re, ?_, ⟨G, ?_, fun z _ ↦ rfl⟩, fun z hz ↦ ?_⟩
  · exact hu.contDiffOn.add (Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_psum hr)))
  · exact (differentiableOn_psum hr).const_mul _
  have hcis : ∀ w : ℂ, ‖w‖ = 1 → ∃ x, cis x = w := fun w hw ↦ by
    obtain ⟨x, hx⟩ := (Complex.norm_eq_one_iff w).1 hw
    exact ⟨x, by rw [cis, circleMap_zero, ← hx]; simp⟩
  obtain ⟨x, hx⟩ := hcis z.1 hz.1
  obtain ⟨y, hy⟩ := hcis z.2 hz.2
  have hz' : z = (cis x, cis y) := Prod.ext hx.symm hy.symm
  have h0 : rest u x y = 0 := by
    have hcont : Continuous (Function.uncurry (rest u)) := by
      have cU : Continuous (Function.uncurry fun x y ↦ gU u (x, y)) :=
        (smoothTorus_gU hu).smooth.continuous
      have cψ : Continuous (Function.uncurry (psi u)) := continuous_psum_cis hr
      have cw₁ : Continuous (Function.uncurry fun x y ↦ (w₁ u x y : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_w hu).1
      have cw₂ : Continuous (Function.uncurry fun x y ↦ (w₂ u x y : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_w hu).2
      have cF : Continuous (Function.uncurry (conv u)) := (continuous_conv hu).2.1
      exact (((cU.sub (cψ.add (Complex.continuous_conj.comp cψ))).sub
        (continuous_const.mul (cw₁.add cw₂))).sub
          (cF.add (Complex.continuous_conj.comp cF)) : _)
    have per : ∀ x y : ℝ, rest u (x + 2 * π) y = rest u x y ∧
        rest u x (y + 2 * π) = rest u x y := by
      intro x y
      have hU1 : gU u (x + 2 * π, y) = gU u (x, y) := by simpa using (smoothTorus_gU hu).per₁ (x, y)
      have hU2 : gU u (x, y + 2 * π) = gU u (x, y) := by simpa using (smoothTorus_gU hu).per₂ (x, y)
      have hψ1 : psi u (x + 2 * π) y = psi u x y := by simp only [psi, cis_periodic x]
      have hψ2 : psi u x (y + 2 * π) = psi u x y := by simp only [psi, cis_periodic y]
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := periodic_w (u := u) x y
      obtain ⟨c1, c2⟩ := periodic_conv hu x y
      constructor
      · simp only [rest, hU1, hψ1, a1, b1, c1]
      · simp only [rest, hU2, hψ2, a2, b2, c2]
    exact eq_zero_of_cf2_eq_zero hcont (fun y x ↦ (per x y).1) (fun x y ↦ (per x y).2)
      (cf2_rest_eq_zero hu) x y
  have hs : slicePotential u z = 2⁻¹ * (w₁ u x y + w₂ u x y) := by
    have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
    have e1 : ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * z.1‖ * (leviCoeff u 0 0 (ζ, z.2)).re
        = logPot (fun q ↦ lap₁ u (q.1, cis q.2)) x y / 8 := by
      rw [logPot, ← integral_div, hz']
      refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
      simp only [leviCoeff_re_fst hu2.contDiffAt]
      ring
    have e2 : ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * z.2‖ * (leviCoeff u 1 1 (z.1, ζ)).re
        = logPot (fun q ↦ lap₂ u (cis q.2, q.1)) y x / 8 := by
      rw [logPot, ← integral_div, hz']
      refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
      simp only [leviCoeff_re_snd hu2.contDiffAt]
      ring
    have hπ := Real.pi_ne_zero
    rw [slicePotential, e1, e2, w₁, w₂]
    field_simp
    ring
  have ht : torusTerm u z = 2 * (conv u x y).re := by rw [hz']; exact torusTerm_eq hu x y
  have h1 := congrArg Complex.re h0
  have h2 : (gU u (x, y)).re = u z := by rw [hz']; rfl
  have h3 : (G z).re = -2 * (psi u x y).re := by
    rw [hz']; simp [hG, psi]
  simp only [rest, Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.zero_re, h2] at h1
  have h4 : ((2 : ℂ)⁻¹ * ((w₁ u x y : ℂ) + (w₂ u x y : ℂ))).re
      = 2⁻¹ * (w₁ u x y + w₂ u x y) := by
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  rw [h4] at h1
  change u z + (G z).re = _
  rw [h3, hs, ht]
  linarith

end Tesi.Bounded
