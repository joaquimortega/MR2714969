/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Double power series with rapidly decaying coefficients

If the coefficients decay faster than any power, the sum is holomorphic in the bidisc and smooth
up to the boundary.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology ContDiff

namespace Tesi.Bounded

/-- The coefficients decay faster than any power. -/
def Rapid (c : ℕ × ℕ → ℂ) : Prop :=
  ∀ k : ℕ, Summable fun p : ℕ × ℕ ↦ ‖c p‖ * ((p.1 + 1 : ℝ) ^ k * (p.2 + 1 : ℝ) ^ k)

/-- The sum `∑ c_{mn} z₁^m z₂^n`. -/
noncomputable def psum (c : ℕ × ℕ → ℂ) (z : ℂ × ℂ) : ℂ := ∑' p : ℕ × ℕ, c p * z.1 ^ p.1 * z.2 ^ p.2

/-- The coefficients of the derivative in `z₁`. -/
def d₁ (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ := (p.1 + 1) * c (p.1 + 1, p.2)

/-- The coefficients of the derivative in `z₂`. -/
def d₂ (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ := (p.2 + 1) * c (p.1, p.2 + 1)

variable {c : ℕ × ℕ → ℂ}

theorem Rapid.summable_norm (hc : Rapid c) : Summable fun p ↦ ‖c p‖ := by
  simpa using hc 0

private theorem norm_term_le {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) (p : ℕ × ℕ) :
    ‖c p * z.1 ^ p.1 * z.2 ^ p.2‖ ≤ ‖c p‖ := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hz
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz.2)).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.1)

theorem Rapid.summable_term (hc : Rapid c) {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    Summable fun p : ℕ × ℕ ↦ c p * z.1 ^ p.1 * z.2 ^ p.2 :=
  Summable.of_norm_bounded hc.summable_norm (norm_term_le hz)

theorem continuousOn_psum (hc : Rapid c) : ContinuousOn (psum c) (closedBall 0 1) :=
  continuousOn_tsum (fun p ↦ (by fun_prop : Continuous fun z : ℂ × ℂ ↦
    c p * z.1 ^ p.1 * z.2 ^ p.2).continuousOn) hc.summable_norm fun p _ hz ↦ norm_term_le hz p

private theorem Rapid.shift (hc : Rapid c) (e : ℕ × ℕ → ℕ × ℕ) (he : Function.Injective e)
    (w : ℕ × ℕ → ℂ) (j : ℕ)
    (h : ∀ k p, ‖w p‖ * ‖c (e p)‖ * ((p.1 + 1 : ℝ) ^ k * (p.2 + 1 : ℝ) ^ k)
      ≤ ‖c (e p)‖ * (((e p).1 + 1 : ℝ) ^ (k + j) * ((e p).2 + 1 : ℝ) ^ (k + j))) :
    Rapid fun p ↦ w p * c (e p) := by
  intro k
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
    ((hc (k + j)).comp_injective he)
  rw [norm_mul]
  exact h k p

private theorem shift_bound {x y x' y' a : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x ≤ x')
    (hy' : y ≤ y') (ha : a ≤ x' * y') (k : ℕ) :
    a * (x ^ k * y ^ k) ≤ x' ^ (k + 1) * y' ^ (k + 1) := by
  have h0 : 0 ≤ x := zero_le_one.trans hx
  have h1 : 0 ≤ y := zero_le_one.trans hy
  have h2 : 0 ≤ x' := h0.trans hx'
  have h3 : 0 ≤ y' := h1.trans hy'
  have h4 : x ^ k * y ^ k ≤ x' ^ k * y' ^ k := by gcongr
  refine (mul_le_mul ha h4 (by positivity) (by positivity)).trans_eq ?_
  ring

theorem Rapid.d₁ (hc : Rapid c) : Rapid (d₁ c) := by
  refine hc.shift (fun p ↦ (p.1 + 1, p.2)) (fun p q h ↦ ?_) (fun p ↦ (p.1 + 1 : ℂ)) 1 fun k p ↦ ?_
  · simp only [Prod.mk.injEq] at h; exact Prod.ext (by lia) h.2
  have e : ‖(p.1 + 1 : ℂ)‖ = (p.1 : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (p.1 + 1)
  rw [e, mul_comm ((p.1 : ℝ) + 1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : (1 : ℝ) ≤ p.1 + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2 : (1 : ℝ) ≤ p.2 + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine shift_bound h1 h2 (by push_cast; linarith) le_rfl ?_ k
  push_cast
  nlinarith

theorem Rapid.d₂ (hc : Rapid c) : Rapid (d₂ c) := by
  refine hc.shift (fun p ↦ (p.1, p.2 + 1)) (fun p q h ↦ ?_) (fun p ↦ (p.2 + 1 : ℂ)) 1 fun k p ↦ ?_
  · simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by lia)
  have e : ‖(p.2 + 1 : ℂ)‖ = (p.2 : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (p.2 + 1)
  rw [e, mul_comm ((p.2 : ℝ) + 1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : (1 : ℝ) ≤ p.1 + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2 : (1 : ℝ) ≤ p.2 + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine shift_bound h1 h2 le_rfl (by push_cast; linarith) ?_ k
  push_cast
  nlinarith

/-- The derivative of the sum of the series. -/
noncomputable def psumD (c : ℕ × ℕ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  psum (d₁ c) z • ContinuousLinearMap.fst ℂ ℂ ℂ + psum (d₂ c) z • ContinuousLinearMap.snd ℂ ℂ ℂ

private noncomputable def termD₁ (c : ℕ × ℕ → ℂ) (z : ℂ × ℂ) (p : ℕ × ℕ) : ℂ :=
  c p * (p.1 * z.1 ^ (p.1 - 1)) * z.2 ^ p.2

private noncomputable def termD₂ (c : ℕ × ℕ → ℂ) (z : ℂ × ℂ) (p : ℕ × ℕ) : ℂ :=
  c p * z.1 ^ p.1 * (p.2 * z.2 ^ (p.2 - 1))

private theorem tsum_termD₁ (z : ℂ × ℂ) : ∑' p, termD₁ c z p = psum (d₁ c) z := by
  have hi : Function.Injective fun p : ℕ × ℕ ↦ (p.1 + 1, p.2) := fun p q h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by lia) h.2
  rw [psum, ← hi.tsum_eq (f := termD₁ c z)]
  · refine tsum_congr fun p ↦ ?_
    simp only [termD₁, Tesi.Bounded.d₁, Nat.add_sub_cancel]
    push_cast; ring
  · intro p hp
    have : p.1 ≠ 0 := fun h ↦ hp (by simp [termD₁, h])
    exact ⟨(p.1 - 1, p.2), Prod.ext (by simp only; lia) rfl⟩

private theorem tsum_termD₂ (z : ℂ × ℂ) : ∑' p, termD₂ c z p = psum (d₂ c) z := by
  have hi : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.2 + 1) := fun p q h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by lia)
  rw [psum, ← hi.tsum_eq (f := termD₂ c z)]
  · refine tsum_congr fun p ↦ ?_
    simp only [termD₂, Tesi.Bounded.d₂, Nat.add_sub_cancel]
    push_cast; ring
  · intro p hp
    have : p.2 ≠ 0 := fun h ↦ hp (by simp [termD₂, h])
    exact ⟨(p.1, p.2 - 1), Prod.ext rfl (by simp only; lia)⟩

theorem hasFDerivAt_psum (hc : Rapid c) {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    HasFDerivAt (psum c) (psumD c z) z := by
  set F₁ := ContinuousLinearMap.fst ℂ ℂ ℂ
  set F₂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hb : ∀ y ∈ ball (0 : ℂ × ℂ) 1, ‖y.1‖ ≤ 1 ∧ ‖y.2‖ ≤ 1 := fun y hy ↦ by
    have := ball_subset_closedBall hy
    rwa [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at this
  have hu : Summable fun p : ℕ × ℕ ↦ ‖c p‖ * ((p.1 + 1 : ℝ) ^ 1 * (p.2 + 1 : ℝ) ^ 1) := hc 1
  have h1 : ∀ y ∈ ball (0 : ℂ × ℂ) 1, ∀ p, ‖termD₁ c y p‖ ≤ ‖c p‖ * p.1 := by
    intro y hy p
    rw [termD₁, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hb y hy).2)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hb y hy).1)
  have h2 : ∀ y ∈ ball (0 : ℂ × ℂ) 1, ∀ p, ‖termD₂ c y p‖ ≤ ‖c p‖ * p.2 := by
    intro y hy p
    rw [termD₂, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hb y hy).1)) ?_ (by positivity) (norm_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hb y hy).2)
  have hle : ∀ p : ℕ × ℕ, ‖c p‖ * p.1 + ‖c p‖ * p.2
      ≤ ‖c p‖ * ((p.1 + 1 : ℝ) ^ 1 * (p.2 + 1 : ℝ) ^ 1) := fun p ↦ by
    rw [← mul_add, pow_one, pow_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.1) (Nat.cast_nonneg (α := ℝ) p.2)]
  have s1 : ∀ y ∈ ball (0 : ℂ × ℂ) 1, Summable (termD₁ c y) := fun y hy ↦
    Summable.of_norm_bounded hu fun p ↦ (h1 y hy p).trans
      ((le_add_of_nonneg_right (by positivity)).trans (hle p))
  have s2 : ∀ y ∈ ball (0 : ℂ × ℂ) 1, Summable (termD₂ c y) := fun y hy ↦
    Summable.of_norm_bounded hu fun p ↦ (h2 y hy p).trans
      ((le_add_of_nonneg_left (by positivity)).trans (hle p))
  have h := hasFDerivAt_tsum_of_isPreconnected
    (f := fun p (y : ℂ × ℂ) ↦ c p * y.1 ^ p.1 * y.2 ^ p.2)
    (f' := fun p y ↦ termD₁ c y p • F₁ + termD₂ c y p • F₂) hu
    (s := ball (0 : ℂ × ℂ) 1) isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_
    (mem_ball_self one_pos) (hc.summable_term (mem_closedBall_self zero_le_one)) hz
  · refine h.congr_fderiv ?_
    rw [psumD, ← tsum_termD₁, ← tsum_termD₂,
      ((s1 z hz).smul_const F₁).tsum_add ((s2 z hz).smul_const F₂),
      (s1 z hz).tsum_smul_const, (s2 z hz).tsum_smul_const]
  · intro p y _
    have d1 := ((F₁.hasFDerivAt (x := y)).pow p.1).const_mul (c p)
    have d2 := (F₂.hasFDerivAt (x := y)).pow p.2
    refine (d1.mul d2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [F₁, F₂, termD₁, termD₂, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  · intro p y hy
    have n1 : ‖F₁‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
    have n2 : ‖F₂‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (hle p))
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) n1).trans (h1 y hy p)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) n2).trans (h2 y hy p)

theorem differentiableOn_psum (hc : Rapid c) : DifferentiableOn ℂ (psum c) (ball 0 1) :=
  fun _ hz ↦ (hasFDerivAt_psum hc hz).differentiableAt.differentiableWithinAt

private theorem hasFDerivWithinAt_psum (hc : Rapid c) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    HasFDerivWithinAt (psum c) ((psumD c z).restrictScalars ℝ) (closedBall 0 1) z := by
  have hcl : closure (ball (0 : ℂ × ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hD : ContinuousOn (fun y ↦ (psumD c y).restrictScalars ℝ) (closedBall 0 1) := by
    refine (ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) ℂ ℝ ℝ).continuous.comp_continuousOn ?_
    exact ((continuousOn_psum hc.d₁).smul continuousOn_const).add
      ((continuousOn_psum hc.d₂).smul continuousOn_const)
  have hd : ∀ y ∈ ball (0 : ℂ × ℂ) 1,
      HasFDerivAt (𝕜 := ℝ) (psum c) ((psumD c y).restrictScalars ℝ) y :=
    fun y hy ↦ (hasFDerivAt_psum hc hy).restrictScalars ℝ
  rw [← hcl]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt) (convex_ball _ _) isOpen_ball
    (fun y hy ↦ ?_) ?_
  · rw [hcl] at hy
    exact ((continuousOn_psum hc) y hy).mono ball_subset_closedBall
  · refine Tendsto.congr' ?_ ((hD z hz).mono ball_subset_closedBall)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm

theorem contDiffOn_psum (hc : Rapid c) : ContDiffOn ℝ ∞ (psum c) (closedBall 0 1) := by
  have hud : UniqueDiffOn ℝ (closedBall (0 : ℂ × ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  have main : ∀ (n : ℕ) (c : ℕ × ℕ → ℂ), Rapid c → ContDiffOn ℝ n (psum c) (closedBall 0 1) := by
    intro n
    induction n with
    | zero => exact fun c hc ↦ contDiffOn_zero.2 (continuousOn_psum hc)
    | succ n ih =>
      intro c hc
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hud]
      refine ⟨fun y hy ↦ (hasFDerivWithinAt_psum hc hy).differentiableWithinAt, by simp, ?_⟩
      have h : ContDiffOn ℝ n (fun y ↦ (psumD c y).restrictScalars ℝ) (closedBall 0 1) := by
        refine (ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) ℂ ℝ ℝ).contDiff.comp_contDiffOn ?_
        exact ((ih _ hc.d₁).smul contDiffOn_const).add ((ih _ hc.d₂).smul contDiffOn_const)
      exact h.congr fun y hy ↦ (hasFDerivWithinAt_psum hc hy).fderivWithin (hud y hy)
  exact contDiffOn_infty.2 fun n ↦ main n c hc

end Tesi.Bounded
