/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Green
public import TesiOrtegaCerda.Chapter2.Bounded.PowerSeries

/-!
# Fourier coefficients on the torus

Coefficients of functions of two angles: exchange of the variables, decay for smooth functions,
convolutions, and the coefficients of a double power series.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology Real ComplexConjugate ContDiff

namespace Tesi.Bounded

/-- The Fourier coefficient of order `(m, n)`. -/
noncomputable def cf2 (G : ℝ → ℝ → ℂ) (m n : ℤ) : ℂ := cf (fun x ↦ cf (G x) n) m

theorem cf_reflect {f : ℝ → ℂ} (hp : Function.Periodic f (2 * π)) (n : ℤ) :
    cf (fun θ ↦ f (-θ)) n = cf f (-n) := by
  have hper : Function.Periodic (fun θ ↦ f θ * ex (-n) θ) (2 * π) :=
    fun θ ↦ by simp only [hp θ, ex_periodic (-n) θ]
  unfold cf avg
  congr 1
  have e : (fun θ ↦ f (-θ) * ex n θ) = fun θ ↦ (fun t ↦ f t * ex (-n) t) (-θ) := by
    funext θ
    have : ex n θ = ex (-n) (-θ) := by unfold ex; congr 1; push_cast; ring
    rw [this]
  rw [e, intervalIntegral.integral_comp_neg (fun t ↦ f t * ex (-n) t), neg_zero]
  have h := hper.intervalIntegral_add_eq (-(2 * π)) 0
  rwa [neg_add_cancel, zero_add] at h

/-- The mean is invariant under `θ ↦ φ - θ`. -/
theorem avg_sub_left {f : ℝ → ℂ} (hp : Function.Periodic f (2 * π)) (φ : ℝ) :
    avg (fun θ ↦ f (φ - θ)) = avg f := by
  unfold avg
  congr 1
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  have h := hp.intervalIntegral_add_eq (φ - 2 * π) 0
  rwa [sub_add_cancel, zero_add] at h

theorem cf_shift {B : ℝ → ℂ} (hp : Function.Periodic B (2 * π)) (x : ℝ) (m : ℤ) :
    cf (fun φ ↦ B (φ - x)) m = ex m x * cf B m := by
  have hper : Function.Periodic (fun θ ↦ B θ * ex m θ) (2 * π) :=
    fun θ ↦ by simp only [hp θ, ex_periodic m θ]
  have e : (fun φ ↦ B (φ - x) * ex m φ)
      = fun φ ↦ ex m x * (fun t ↦ B t * ex m t) (φ - x) := by
    funext φ
    have : ex m φ = ex m x * ex m (φ - x) := by rw [← ex_add]; congr 1; ring
    rw [this]; ring
  rw [cf, e, avg_const_mul, cf]
  congr 1
  unfold avg
  congr 1
  rw [intervalIntegral.integral_comp_sub_right (fun t ↦ B t * ex m t), zero_sub]
  have h := hper.intervalIntegral_add_eq (-x) 0
  rwa [zero_add, show -x + 2 * π = 2 * π - x by ring] at h

theorem continuous_avg {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : ℝ → ℂ} (hK : IntervalIntegrable K volume 0 (2 * π)) {B : X → ℝ → ℂ}
    (hB : Continuous (Function.uncurry B)) {C : ℝ} (hC : ∀ p θ, ‖B p θ‖ ≤ C) :
    Continuous fun p ↦ avg fun θ ↦ K θ * B p θ := by
  refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval
    (bound := fun θ ↦ ‖K θ‖ * C) (fun p ↦ ?_) (fun p ↦ ae_of_all _ fun θ _ ↦ ?_)
    (hK.norm.mul_const C) (ae_of_all _ fun θ _ ↦ ?_))
  · exact hK.def'.aestronglyMeasurable.mul
      (hB.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC p θ) (norm_nonneg _)
  · exact continuous_const.mul (hB.comp (continuous_id.prodMk continuous_const))

/-- Fubini for the mean against an integrable kernel. -/
theorem cf_avg {K : ℝ → ℂ} (hK : IntervalIntegrable K volume 0 (2 * π)) {B : ℝ → ℝ → ℂ}
    (hB : Continuous (Function.uncurry B)) {C : ℝ} (hC : ∀ φ θ, ‖B φ θ‖ ≤ C) (m : ℤ) :
    cf (fun φ ↦ avg fun θ ↦ K θ * B φ θ) m = avg fun θ ↦ K θ * cf (fun φ ↦ B φ θ) m := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hswap : ∫ φ in (0)..(2 * π), ∫ θ in (0)..(2 * π), K θ * B φ θ * ex m φ
      = ∫ θ in (0)..(2 * π), ∫ φ in (0)..(2 * π), K θ * B φ θ * ex m φ := by
    simp only [intervalIntegral.integral_of_le h2π]
    refine integral_integral_swap ?_
    have h1 : Integrable K (volume.restrict (Ioc 0 (2 * π))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).1 hK
    refine Integrable.mono' ((integrable_const C).mul_prod h1.norm)
      (h1.aestronglyMeasurable.comp_snd.mul
        (hB.aestronglyMeasurable.mul ((continuous_ex m).comp continuous_fst).aestronglyMeasurable)
        |>.congr (ae_of_all _ fun p ↦ by simp [Function.uncurry, mul_assoc])) (ae_of_all _ ?_)
    intro p
    simp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_ex, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  unfold cf avg
  congr 1
  have e1 : ∀ φ, (2 * (π : ℂ))⁻¹ * (∫ θ in (0)..(2 * π), K θ * B φ θ) * ex m φ
      = (2 * (π : ℂ))⁻¹ * ∫ θ in (0)..(2 * π), K θ * B φ θ * ex m φ := fun φ ↦ by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  have e2 : ∀ θ, K θ * ((2 * (π : ℂ))⁻¹ * ∫ φ in (0)..(2 * π), B φ θ * ex m φ)
      = (2 * (π : ℂ))⁻¹ * ∫ φ in (0)..(2 * π), K θ * B φ θ * ex m φ := fun θ ↦ by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    simp only [mul_assoc]
  simp only [e1, e2, intervalIntegral.integral_const_mul, hswap]

/-- The coefficients of a convolution. -/
theorem cf_conv {K B : ℝ → ℂ} (hK : IntervalIntegrable K volume 0 (2 * π))
    (hB : Continuous B) (hp : Function.Periodic B (2 * π)) {C : ℝ} (hC : ∀ θ, ‖B θ‖ ≤ C)
    (m : ℤ) : cf (fun φ ↦ avg fun θ ↦ K θ * B (φ - θ)) m = cf K m * cf B m := by
  rw [cf_avg hK (B := fun φ θ ↦ B (φ - θ)) (C := C)
    (hB.comp (continuous_fst.sub continuous_snd)) fun _ _ ↦ hC _]
  have e : (fun θ ↦ K θ * cf (fun φ ↦ B (φ - θ)) m) = fun θ ↦ (K θ * ex m θ) * cf B m := by
    funext θ; rw [cf_shift hp]; ring
  rw [e, avg_mul_const]
  rfl

theorem cf2_swap {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) (m n : ℤ) :
    cf2 G m n = cf (fun y ↦ cf (fun x ↦ G x y) m) n := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have key : ∫ x in (0)..(2 * π), ∫ y in (0)..(2 * π), G x y * ex n y * ex m x
      = ∫ y in (0)..(2 * π), ∫ x in (0)..(2 * π), G x y * ex n y * ex m x := by
    simp only [intervalIntegral.integral_of_le h2π]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry fun x y ↦ G x y * ex n y * ex m x) :=
      (hG.mul ((continuous_ex n).comp continuous_snd)).mul ((continuous_ex m).comp continuous_fst)
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold cf2 cf avg
  congr 1
  have e1 : ∀ x, (2 * (π : ℂ))⁻¹ * (∫ y in (0)..(2 * π), G x y * ex n y) * ex m x
      = (2 * (π : ℂ))⁻¹ * ∫ y in (0)..(2 * π), G x y * ex n y * ex m x := fun x ↦ by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  have e2 : ∀ y, (2 * (π : ℂ))⁻¹ * (∫ x in (0)..(2 * π), G x y * ex m x) * ex n y
      = (2 * (π : ℂ))⁻¹ * ∫ x in (0)..(2 * π), G x y * ex n y * ex m x := fun y ↦ by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  simp only [e1, e2, intervalIntegral.integral_const_mul, key]

theorem continuous_cf_slice {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) (n : ℤ) :
    Continuous fun x ↦ cf (G x) n := by
  have h : Continuous (Function.uncurry fun x y ↦ G x y * ex n y) :=
    hG.mul ((continuous_ex n).comp continuous_snd)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (2 * π))

theorem continuous_slice {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) (x : ℝ) :
    Continuous (G x) := hG.comp (continuous_const.prodMk continuous_id)

theorem cf2_sub {G H : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    (hH : Continuous (Function.uncurry H)) (m n : ℤ) :
    cf2 (fun x y ↦ G x y - H x y) m n = cf2 G m n - cf2 H m n := by
  have e : (fun x ↦ cf (fun y ↦ G x y - H x y) n) = fun x ↦ cf (G x) n - cf (H x) n :=
    funext fun x ↦ cf_sub ((continuous_slice hG x).intervalIntegrable _ _)
      ((continuous_slice hH x).intervalIntegrable _ _) n
  rw [cf2, e, cf_sub ((continuous_cf_slice hG n).intervalIntegrable _ _)
    ((continuous_cf_slice hH n).intervalIntegrable _ _), cf2, cf2]

theorem cf2_add {G H : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    (hH : Continuous (Function.uncurry H)) (m n : ℤ) :
    cf2 (fun x y ↦ G x y + H x y) m n = cf2 G m n + cf2 H m n := by
  have e : (fun x ↦ cf (fun y ↦ G x y + H x y) n) = fun x ↦ cf (G x) n + cf (H x) n :=
    funext fun x ↦ cf_add ((continuous_slice hG x).intervalIntegrable _ _)
      ((continuous_slice hH x).intervalIntegrable _ _) n
  rw [cf2, e, cf_add ((continuous_cf_slice hG n).intervalIntegrable _ _)
    ((continuous_cf_slice hH n).intervalIntegrable _ _), cf2, cf2]

theorem cf2_const_mul (c : ℂ) (G : ℝ → ℝ → ℂ) (m n : ℤ) :
    cf2 (fun x y ↦ c * G x y) m n = c * cf2 G m n := by
  simp only [cf2, cf_const_mul]

theorem cf2_conj (G : ℝ → ℝ → ℂ) (m n : ℤ) :
    cf2 (fun x y ↦ conj (G x y)) m n = conj (cf2 G (-m) (-n)) := by
  simp only [cf2, cf_conj]

/-- A continuous doubly periodic function with vanishing coefficients is zero. -/
theorem eq_zero_of_cf2_eq_zero {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    (h1 : ∀ y, Function.Periodic (fun x ↦ G x y) (2 * π))
    (h2 : ∀ x, Function.Periodic (G x) (2 * π)) (h : ∀ m n, cf2 G m n = 0) (x y : ℝ) :
    G x y = 0 := by
  have h3 : ∀ n x, cf (G x) n = 0 := fun n x ↦
    eq_zero_of_cf_eq_zero (f := fun x ↦ cf (G x) n) (continuous_cf_slice hG n)
      (fun x ↦ by
        have e : G (x + 2 * π) = G x := funext fun y ↦ h1 y x
        simp only [e]) (fun m ↦ h m n) x
  exact eq_zero_of_cf_eq_zero (continuous_slice hG x) (h2 x) (fun n ↦ h3 n x) y

/-! ### Decay of the coefficients -/

/-- Smooth and `2π`-periodic in both variables. -/
structure SmoothTorus (G : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ G
  per₁ : ∀ p, G (p + (2 * π, 0)) = G p
  per₂ : ∀ p, G (p + (0, 2 * π)) = G p

variable {G : ℝ × ℝ → ℂ}

/-- The derivative in the direction `e`. -/
noncomputable def der (e : ℝ × ℝ) (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ G p e

theorem SmoothTorus.der (h : SmoothTorus G) (e : ℝ × ℝ) : SmoothTorus (der e G) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const, fun p ↦ ?_, fun p ↦ ?_⟩
  · have e1 : (fun q ↦ G (q + (2 * π, 0))) = G := funext h.per₁
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := p) (2 * π, 0)
    rw [e1] at this
    simp only [Tesi.Bounded.der, ← this]
  · have e1 : (fun q ↦ G (q + (0, 2 * π))) = G := funext h.per₂
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := p) (0, 2 * π)
    rw [e1] at this
    simp only [Tesi.Bounded.der, ← this]

theorem SmoothTorus.bounded (h : SmoothTorus G) : ∃ C, ∀ p, ‖G p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
  refine ⟨C, fun p ↦ ?_⟩
  have h2π : 0 < 2 * π := by positivity
  have p1 : ∀ y, Function.Periodic (fun x ↦ G (x, y)) (2 * π) := fun y x ↦ by
    simpa using h.per₁ (x, y)
  have p2 : ∀ x, Function.Periodic (fun y ↦ G (x, y)) (2 * π) := fun x y ↦ by
    simpa using h.per₂ (x, y)
  obtain ⟨x, hx, ex1⟩ := (p1 p.2).exists_mem_Ico₀ h2π p.1
  obtain ⟨y, hy, ey1⟩ := (p2 x).exists_mem_Ico₀ h2π p.2
  have : G p = G (x, y) := ex1.trans ey1
  rw [this]
  exact hC _ ⟨Ico_subset_Icc_self hx, Ico_subset_Icc_self hy⟩

theorem SmoothTorus.hasDerivAt₁ (h : SmoothTorus G) (x y : ℝ) :
    HasDerivAt (fun x ↦ G (x, y)) (Tesi.Bounded.der (1, 0) G (x, y)) x :=
  ((h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem SmoothTorus.hasDerivAt₂ (h : SmoothTorus G) (x y : ℝ) :
    HasDerivAt (fun y ↦ G (x, y)) (Tesi.Bounded.der (0, 1) G (x, y)) y :=
  ((h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem SmoothTorus.cf2_der₂ (h : SmoothTorus G) (m n : ℤ) :
    cf2 (fun x y ↦ Tesi.Bounded.der (0, 1) G (x, y)) m n
      = n * Complex.I * cf2 (fun x y ↦ G (x, y)) m n := by
  have e : (fun x ↦ cf (fun y ↦ Tesi.Bounded.der (0, 1) G (x, y)) n)
      = fun x ↦ n * Complex.I * cf (fun y ↦ G (x, y)) n := funext fun x ↦
    cf_deriv (fun y ↦ h.hasDerivAt₂ x y)
      (continuous_slice (G := fun x y ↦ Tesi.Bounded.der (0, 1) G (x, y))
        (h.der (0, 1)).smooth.continuous x) (fun y ↦ by simpa using h.per₂ (x, y)) n
  rw [cf2, e, cf_const_mul, cf2]

theorem SmoothTorus.cf2_der₁ (h : SmoothTorus G) (m n : ℤ) :
    cf2 (fun x y ↦ Tesi.Bounded.der (1, 0) G (x, y)) m n
      = m * Complex.I * cf2 (fun x y ↦ G (x, y)) m n := by
  have hc : Continuous (Function.uncurry fun x y ↦ Tesi.Bounded.der (1, 0) G (x, y)) :=
    (h.der (1, 0)).smooth.continuous
  have hc' : Continuous (Function.uncurry fun x y ↦ G (x, y)) := h.smooth.continuous
  rw [cf2_swap hc, cf2_swap hc']
  have e : (fun y ↦ cf (fun x ↦ Tesi.Bounded.der (1, 0) G (x, y)) m)
      = fun y ↦ m * Complex.I * cf (fun x ↦ G (x, y)) m := funext fun y ↦
    cf_deriv (fun x ↦ h.hasDerivAt₁ x y)
      ((h.der (1, 0)).smooth.continuous.comp (continuous_id.prodMk continuous_const))
      (fun x ↦ by simpa using h.per₁ (x, y)) m
  rw [e, cf_const_mul]

private theorem SmoothTorus.step (h : SmoothTorus G) (e : ℝ × ℝ) :
    SmoothTorus fun p ↦ G p - Tesi.Bounded.der e (Tesi.Bounded.der e G) p := by
  have h' := (h.der e).der e
  exact ⟨h.smooth.sub h'.smooth, fun p ↦ by rw [h.per₁, h'.per₁],
    fun p ↦ by rw [h.per₂, h'.per₂]⟩

theorem SmoothTorus.decay (h : SmoothTorus G) (k : ℕ) : ∃ C, ∀ m n : ℤ,
    ‖cf2 (fun x y ↦ G (x, y)) m n‖ * ((1 + (m : ℝ) ^ 2) ^ k * (1 + (n : ℝ) ^ 2) ^ k) ≤ C := by
  have main : ∀ a b : ℕ, ∀ G : ℝ × ℝ → ℂ, SmoothTorus G → ∃ C, ∀ m n : ℤ,
      ‖cf2 (fun x y ↦ G (x, y)) m n‖ * ((1 + (m : ℝ) ^ 2) ^ a * (1 + (n : ℝ) ^ 2) ^ b) ≤ C := by
    have nr : ∀ (m : ℤ), ‖(1 + (m : ℂ) ^ 2)‖ = 1 + (m : ℝ) ^ 2 := fun m ↦ by
      rw [show (1 + (m : ℂ) ^ 2) = ((1 + (m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    intro a b
    induction a with
    | succ a ih =>
      intro G h
      obtain ⟨C, hC⟩ := ih _ (h.step (1, 0))
      refine ⟨C, fun m n ↦ ?_⟩
      have e : cf2 (fun x y ↦ G (x, y) - Tesi.Bounded.der (1, 0)
            (Tesi.Bounded.der (1, 0) G) (x, y)) m n
          = (1 + (m : ℂ) ^ 2) * cf2 (fun x y ↦ G (x, y)) m n := by
        rw [cf2_sub (G := fun x y ↦ G (x, y)) (H := fun x y ↦ Tesi.Bounded.der (1, 0)
          (Tesi.Bounded.der (1, 0) G) (x, y)) h.smooth.continuous
          ((h.der (1, 0)).der (1, 0)).smooth.continuous,
          (h.der (1, 0)).cf2_der₁, h.cf2_der₁]
        linear_combination -(m : ℂ) ^ 2 * cf2 (fun x y ↦ G (x, y)) m n * Complex.I_sq
      have := hC m n
      rw [e, norm_mul, nr] at this
      refine le_of_eq_of_le ?_ this
      rw [pow_succ]; ring
    | zero =>
      induction b with
      | succ b ih =>
        intro G h
        obtain ⟨C, hC⟩ := ih _ (h.step (0, 1))
        refine ⟨C, fun m n ↦ ?_⟩
        have e : cf2 (fun x y ↦ G (x, y) - Tesi.Bounded.der (0, 1)
              (Tesi.Bounded.der (0, 1) G) (x, y)) m n
            = (1 + (n : ℂ) ^ 2) * cf2 (fun x y ↦ G (x, y)) m n := by
          rw [cf2_sub (G := fun x y ↦ G (x, y)) (H := fun x y ↦ Tesi.Bounded.der (0, 1)
            (Tesi.Bounded.der (0, 1) G) (x, y)) h.smooth.continuous
            ((h.der (0, 1)).der (0, 1)).smooth.continuous,
            (h.der (0, 1)).cf2_der₂, h.cf2_der₂]
          linear_combination -(n : ℂ) ^ 2 * cf2 (fun x y ↦ G (x, y)) m n * Complex.I_sq
        have := hC m n
        rw [e, norm_mul, nr] at this
        refine le_of_eq_of_le ?_ this
        rw [pow_succ]; ring
      | zero =>
        intro G h
        obtain ⟨C, hC⟩ := h.bounded
        refine ⟨C, fun m n ↦ ?_⟩
        rw [pow_zero, pow_zero, mul_one, mul_one]
        exact norm_cf_le (fun x ↦ norm_cf_le (fun y ↦ hC (x, y)) n) m
  exact main k k G h

/-! ### The coefficients of a double power series -/

theorem cf_tsum {ι : Type*} [Countable ι] {f : ι → ℝ → ℂ} (hf : ∀ i, Continuous (f i))
    {M : ι → ℝ} (hM : Summable M) (hb : ∀ i θ, ‖f i θ‖ ≤ M i) (m : ℤ) :
    HasSum (fun i ↦ cf (f i) m) (cf (fun θ ↦ ∑' i, f i θ) m) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2 * π) (μ := volume) (F := fun i θ ↦ f i θ * ex m θ) (fun i _ ↦ M i)
    (fun i ↦ ((hf i).mul (continuous_ex m)).aestronglyMeasurable)
    (fun i ↦ ae_of_all _ fun θ _ ↦ by rw [norm_mul, norm_ex, mul_one]; exact hb i θ)
    (ae_of_all _ fun _ _ ↦ hM) intervalIntegrable_const
    (f := fun θ ↦ (∑' i, f i θ) * ex m θ)
    (ae_of_all _ fun θ _ ↦ ((Summable.of_norm_bounded hM fun i ↦ hb i θ).hasSum.mul_right _))
  exact h.mul_left _

theorem cf_cis_pow (k : ℕ) (m : ℤ) : cf (fun θ ↦ cis θ ^ k) m = if m = k then 1 else 0 := by
  have e : (fun θ ↦ cis θ ^ k * ex m θ) = ex (m - k) := by
    funext θ
    have : cis θ ^ k = ex (-k) θ := by
      rw [← ex_neg_one, ex, ex, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [this, ex_mul_ex, neg_add_eq_sub]
  rw [cf, e, avg_ex]
  simp only [sub_eq_zero]

theorem mem_closedBall_cis (x y : ℝ) : (cis x, cis y) ∈ closedBall (0 : ℂ × ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, norm_cis, norm_cis, max_self]

theorem continuous_psum_cis {c : ℕ × ℕ → ℂ} (hc : Rapid c) :
    Continuous (Function.uncurry fun x y ↦ psum c (cis x, cis y)) :=
  (continuousOn_psum hc).comp_continuous
    ((continuous_cis.comp continuous_fst).prodMk (continuous_cis.comp continuous_snd))
    fun _ ↦ mem_closedBall_cis _ _

theorem cf2_psum {c : ℕ × ℕ → ℂ} (hc : Rapid c) (m n : ℤ) :
    cf2 (fun x y ↦ psum c (cis x, cis y)) m n
      = if 0 ≤ m ∧ 0 ≤ n then c (m.toNat, n.toNat) else 0 := by
  set d : ℕ × ℕ → ℂ := fun p ↦ if n = p.2 then c p else 0 with hd
  have hdb : ∀ p, ‖d p‖ ≤ ‖c p‖ := fun p ↦ by
    simp only [hd]; split_ifs <;> simp
  have h1 : ∀ x, cf (fun y ↦ psum c (cis x, cis y)) n = ∑' p : ℕ × ℕ, d p * cis x ^ p.1 := by
    intro x
    have h := cf_tsum (f := fun (p : ℕ × ℕ) y ↦ c p * cis x ^ p.1 * cis y ^ p.2)
      (fun p ↦ by fun_prop) (M := fun p ↦ ‖c p‖) hc.summable_norm
      (fun p y ↦ by simp [norm_cis]) n
    refine h.unique ((Summable.of_norm_bounded hc.summable_norm fun p ↦ ?_).hasSum.congr_fun
      fun p ↦ ?_)
    · rw [norm_mul, norm_pow, norm_cis, one_pow, mul_one]; exact hdb p
    · rw [cf_const_mul, cf_cis_pow]
      simp only [hd]
      split_ifs <;> ring
  have h2 := cf_tsum (f := fun (p : ℕ × ℕ) x ↦ d p * cis x ^ p.1) (fun p ↦ by fun_prop)
    (M := fun p ↦ ‖c p‖) hc.summable_norm
    (fun p x ↦ by rw [norm_mul, norm_pow, norm_cis, one_pow, mul_one]; exact hdb p) m
  simp only [cf2, h1]
  have h3 : ∀ p : ℕ × ℕ, cf (fun x ↦ d p * cis x ^ p.1) m
      = if m = p.1 ∧ n = p.2 then c p else 0 := by
    intro p
    rw [cf_const_mul, cf_cis_pow]
    simp only [hd, ite_and]
    split_ifs <;> simp
  refine h2.unique ?_
  simp only [h3]
  split_ifs with h
  · have e : (m = (m.toNat : ℤ)) ∧ n = (n.toNat : ℤ) := by omega
    have := hasSum_single (f := fun p : ℕ × ℕ ↦ if m = p.1 ∧ n = p.2 then c p else 0)
      (m.toNat, n.toNat) fun p hp ↦ by
        rw [ite_eq_right]
        rintro ⟨a, b⟩
        exact hp (Prod.ext (by simp only; omega) (by simp only; omega))
    rwa [ite_eq_left e] at this
  · refine hasSum_zero.congr_fun fun p ↦ ?_
    rw [ite_eq_right]
    rintro ⟨a, b⟩
    omega

end Tesi.Bounded
