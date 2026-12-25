/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Laurent.Projection
public import CharpentierOrtegaCerda.Defs

/-!
# M04 (part 3) — Laurent projections in two variables

The one-variable projections `lplus`, `lminus` act on a function `Φ` of two variables in the first
(`lplus₁`, `lminus₁`) or in the second (`lplus₂`, `lminus₂`) variable, the other variable being a
parameter.  Iterated projections are always nested **outer = first variable, inner = second
variable**, e.g. `lplus₁ ρ' (lplus₂ ρ' Φ) z = ∮∮ ξ₁/(ξ₁ - z₁) · ξ₂/(ξ₂ - z₂) · Φ(ξ₁, ξ₂)`, which is
the order of `COC.torusAverage`; with this convention no change of the order of integration is
needed anywhere.

Main facts, for `Φ` holomorphic on a product of annuli `A × A`, `A = {r₁ < |w| < r₂}`,
`r₁ < ρ < 1 < ρ' < r₂`:

* `sub_lminus₁_sub_lminus₂`: on `ρ < |z₁|, |z₂| < ρ'`,
  `Φ - P₁⁻Φ - P₂⁻Φ = P₁⁺P₂⁺Φ - P₁⁻P₂⁻Φ` (the identity `I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻`);
* `differentiableOn_lplus₁_lplus₂`: `P₁⁺P₂⁺Φ` is holomorphic on `D_{ρ'} × D_{ρ'}`;
* `reflectMinus ρ Φ`, the function `z ↦ conj (P₁⁻P₂⁻Φ (1/z̄₁, 1/z̄₂))` written as a torus integral,
  is holomorphic on `D_{1/ρ} × D_{1/ρ}` (`differentiableOn_reflectMinus`), vanishes at `0`, and
  equals `conj (P₁⁻P₂⁻Φ)` on `T²` (`reflectMinus_eq_conj`);
* `lplus₁_lplus₂_zero`: `P₁⁺P₂⁺Φ(0)` is the mean of `Φ` over `T²`.

Blueprint `M04_Laurent.md`, §3.3.
-/

@[expose] public section

open Metric Set Filter Topology Complex ComplexConjugate
open scoped Real

namespace COC

/-- `P₁⁺` at radius `ρ`: `lplus` in the first variable. -/
noncomputable def lplus₁ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lplus ρ (fun ξ ↦ Φ (ξ, z.2)) z.1

/-- `P₂⁺` at radius `ρ`: `lplus` in the second variable. -/
noncomputable def lplus₂ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lplus ρ (fun ξ ↦ Φ (z.1, ξ)) z.2

/-- `P₁⁻` at radius `ρ`: `lminus` in the first variable. -/
noncomputable def lminus₁ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lminus ρ (fun ξ ↦ Φ (ξ, z.2)) z.1

/-- `P₂⁻` at radius `ρ`: `lminus` in the second variable. -/
noncomputable def lminus₂ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lminus ρ (fun ξ ↦ Φ (z.1, ξ)) z.2

/-- The kernel `z ξ̄ / (1 - z ξ̄)` of the reflected projection: on `|z| = 1` it is
`conj (ξ / (z - ξ))`, and it is holomorphic in `z` for `|z| < 1/|ξ|`. -/
noncomputable def reflKernel (z ξ : ℂ) : ℂ :=
  z * conj ξ / (1 - z * conj ξ)

/-- The reflected term `z ↦ conj (P₁⁻ P₂⁻ Φ (1/z̄₁, 1/z̄₂))` of Lemma 3, as a torus integral over
`|ξ₁| = |ξ₂| = ρ` (outer variable `ξ₁`):
`∮∮ ξ̄₁z₁/(1 - ξ̄₁z₁) · ξ̄₂z₂/(1 - ξ̄₂z₂) · conj Φ(ξ₁, ξ₂) dσ(ξ₂) dσ(ξ₁)`. -/
noncomputable def reflectMinus (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  Real.circleAverage (fun ξ₁ ↦ Real.circleAverage
    (fun ξ₂ ↦ reflKernel z.1 ξ₁ * reflKernel z.2 ξ₂ * conj (Φ (ξ₁, ξ₂))) 0 ρ) 0 ρ

/-- A constant factor can be moved inside a circle average. -/
theorem circleAverage_const_mul (a : ℂ) (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun x ↦ a * f x) c R = a * Real.circleAverage f c R := by
  simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (𝕜 := ℂ) (a := a) (f := f)
    (c := c) (R := R)

/-- For `η ∈ A`, `ξ ↦ Φ(ξ, η)` is holomorphic on `A`. -/
theorem differentiableOn_laurentSlice_fst {Φ : ℂ × ℂ → ℂ} {A : Set ℂ}
    (hΦ : DifferentiableOn ℂ Φ (A ×ˢ A))
    {η : ℂ} (hη : η ∈ A) : DifferentiableOn ℂ (fun ξ ↦ Φ (ξ, η)) A :=
  hΦ.comp (differentiableOn_id.prodMk (differentiableOn_const _)) fun _ hξ ↦ ⟨hξ, hη⟩

/-- For `η ∈ A`, `ξ ↦ Φ(η, ξ)` is holomorphic on `A`. -/
theorem differentiableOn_laurentSlice_snd {Φ : ℂ × ℂ → ℂ} {A : Set ℂ}
    (hΦ : DifferentiableOn ℂ Φ (A ×ˢ A))
    {η : ℂ} (hη : η ∈ A) : DifferentiableOn ℂ (fun ξ ↦ Φ (η, ξ)) A :=
  hΦ.comp ((differentiableOn_const _).prodMk differentiableOn_id) fun _ hξ ↦ ⟨hη, hξ⟩

/-- The denominator `η - z₂` does not vanish on the circle `|η| = ρ` if `|z₂| ≠ ρ`. -/
theorem sub_ne_zero_of_mem_sphere {ρ : ℝ} {z η : ℂ} (hz : ‖z‖ ≠ ρ) (hη : η ∈ sphere (0 : ℂ) ρ) :
    η - z ≠ 0 := by
  intro h
  rw [mem_sphere_zero_iff_norm] at hη
  exact hz (by rw [← hη, sub_eq_zero.mp h])

/-- The kernel `w ↦ ξ/(ξ - w)` is holomorphic on the disc `|w| < |ξ|`. -/
theorem differentiableOn_kernel_ball {ρ : ℝ} {ξ : ℂ} (hξ : ‖ξ‖ = ρ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ξ / (ξ - w)) (ball 0 ρ) := by
  refine DifferentiableOn.div (c := fun _ : ℂ ↦ ξ) (d := fun w : ℂ ↦ ξ - w)
    (differentiableOn_const _) (by fun_prop) fun w hw h ↦ ?_
  rw [mem_ball_zero_iff, ← sub_eq_zero.mp h] at hw
  exact absurd hξ hw.ne

/-- `z ∈ D_ρ × D_ρ` gives `z.1 ∈ D_ρ`. -/
theorem fst_mem_ball {ρ : ℝ} {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) ρ) : z.1 ∈ ball (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  exact mem_ball_zero_iff.2 hz.1

/-- `z ∈ D_ρ × D_ρ` gives `z.2 ∈ D_ρ`. -/
theorem snd_mem_ball {ρ : ℝ} {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) ρ) : z.2 ∈ ball (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  exact mem_ball_zero_iff.2 hz.2

/-- Holomorphy in the first variable of `ξ ↦ P₂⁺Φ(ξ, z₂)` on the annulus. -/
theorem differentiableOn_lplus₂_left {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ ≠ ρ) :
    DifferentiableOn ℂ (fun ξ ↦ lplus₂ ρ Φ (ξ, z₂)) (annulus r₁ r₂) := by
  have hsph := sphere_subset_annulus h₁ h₂
  refine differentiableOn_circleAverage (f := fun ξ η ↦ η / (η - z₂) * Φ (ξ, η))
    (isOpen_annulus _ _) (hr₁.trans h₁.le) ?_ fun η hη ↦ ?_
  · refine ContinuousOn.mul (ContinuousOn.div (f := fun p : ℂ × ℂ ↦ p.2)
      (g := fun p : ℂ × ℂ ↦ p.2 - z₂) (by fun_prop) (by fun_prop) fun p hp ↦
        sub_ne_zero_of_mem_sphere hz₂ hp.2) ?_
    exact hΦ.continuousOn.mono (prod_mono subset_rfl hsph)
  · exact (differentiableOn_const _).mul (differentiableOn_laurentSlice_fst hΦ (hsph hη))

/-- Holomorphy in the first variable of `ξ ↦ P₂⁻Φ(ξ, z₂)` on the annulus. -/
theorem differentiableOn_lminus₂_left {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ ≠ ρ) :
    DifferentiableOn ℂ (fun ξ ↦ lminus₂ ρ Φ (ξ, z₂)) (annulus r₁ r₂) := by
  have hsph := sphere_subset_annulus h₁ h₂
  refine differentiableOn_circleAverage (f := fun ξ η ↦ η / (z₂ - η) * Φ (ξ, η))
    (isOpen_annulus _ _) (hr₁.trans h₁.le) ?_ fun η hη ↦ ?_
  · refine ContinuousOn.mul (ContinuousOn.div (f := fun p : ℂ × ℂ ↦ p.2)
      (g := fun p : ℂ × ℂ ↦ z₂ - p.2) (by fun_prop) (by fun_prop) fun p hp h ↦
        sub_ne_zero_of_mem_sphere hz₂ hp.2 (neg_eq_zero.mp (by rw [← h]; ring))) ?_
    exact hΦ.continuousOn.mono (prod_mono subset_rfl hsph)
  · exact (differentiableOn_const _).mul (differentiableOn_laurentSlice_fst hΦ (hsph hη))

/-- **The operator identity** `I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻`, at points of the product of the
annuli `ρ < |z_i| < ρ'`. -/
theorem sub_lminus₁_sub_lminus₂ {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ' < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z : ℂ × ℂ} (hz₁ : ρ < ‖z.1‖) (hz₁' : ‖z.1‖ < ρ') (hz₂ : ρ < ‖z.2‖) (hz₂' : ‖z.2‖ < ρ') :
    Φ z - lminus₁ ρ Φ z - lminus₂ ρ Φ z =
      lplus₁ ρ' (lplus₂ ρ' Φ) z - lminus₁ ρ (lminus₂ ρ Φ) z := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr₁ h₁
  have hρρ' : ρ < ρ' := (hz₁.trans hz₁')
  have hρ'0 : 0 < ρ' := hρ0.trans hρρ'
  have hρ₂ : ρ < r₂ := hρρ'.trans h₂
  have hz₂A : z.2 ∈ annulus r₁ r₂ := ⟨h₁.trans hz₂, hz₂'.trans h₂⟩
  have hsρ' := sphere_subset_annulus (h₁.trans hρρ') h₂
  -- (a) splitting in the first variable
  have ha : lplus₁ ρ' Φ z + lminus₁ ρ Φ z = Φ z :=
    lplus_add_lminus hr₁ h₁ h₂ (differentiableOn_laurentSlice_fst hΦ hz₂A) hz₁ hz₁'
  -- (b) splitting in the second variable, on the circle `|ξ₁| = ρ'`
  have hb : lplus₁ ρ' Φ z = lplus₁ ρ' (lplus₂ ρ' Φ) z + lplus₁ ρ' (lminus₂ ρ Φ) z := by
    have hcp : ContinuousOn (fun ξ ↦ lplus₂ ρ' Φ (ξ, z.2)) (sphere 0 ρ') :=
      (differentiableOn_lplus₂_left hr₁ (h₁.trans hρρ') h₂ hΦ hz₂'.ne).continuousOn.mono hsρ'
    have hcm : ContinuousOn (fun ξ ↦ lminus₂ ρ Φ (ξ, z.2)) (sphere 0 ρ') :=
      (differentiableOn_lminus₂_left hr₁ h₁ hρ₂ hΦ hz₂.ne').continuousOn.mono hsρ'
    have hsplit : EqOn (fun ξ ↦ Φ (ξ, z.2))
        (fun ξ ↦ lplus₂ ρ' Φ (ξ, z.2) + lminus₂ ρ Φ (ξ, z.2)) (sphere 0 |ρ'|) := by
      intro ξ hξ
      rw [abs_of_pos hρ'0] at hξ
      exact (lplus_add_lminus hr₁ h₁ h₂ (differentiableOn_laurentSlice_snd hΦ (hsρ' hξ)) hz₂
        hz₂').symm
    exact (lplus_congr hsplit z.1).trans (lplus_add hρ'0.le hcp hcm hz₁'.ne)
  -- (c) splitting of `P₂⁻Φ` in the first variable
  have hc : lplus₁ ρ' (lminus₂ ρ Φ) z + lminus₁ ρ (lminus₂ ρ Φ) z = lminus₂ ρ Φ z :=
    lplus_add_lminus hr₁ h₁ h₂ (differentiableOn_lminus₂_left hr₁ h₁ hρ₂ hΦ hz₂.ne') hz₁ hz₁'
  linear_combination -ha + hb + hc

/-- `P₁⁺P₂⁺Φ` is holomorphic on the polydisc `D_{ρ'} × D_{ρ'}`. -/
theorem differentiableOn_lplus₁_lplus₂ {Φ : ℂ × ℂ → ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) ρ' ×ˢ sphere (0 : ℂ) ρ')) :
    DifferentiableOn ℂ (lplus₁ ρ' (lplus₂ ρ' Φ)) (ball 0 ρ') := by
  have hfun : lplus₁ ρ' (lplus₂ ρ' Φ) = fun z ↦ Real.circleAverage (fun ξ₁ ↦ Real.circleAverage
      (fun ξ₂ ↦ ξ₁ / (ξ₁ - z.1) * (ξ₂ / (ξ₂ - z.2) * Φ (ξ₁, ξ₂))) 0 ρ') 0 ρ' := by
    funext z
    simp only [lplus₁, lplus₂, lplus, circleAverage_const_mul]
  rw [hfun]
  have hne : ∀ (z : ℂ × ℂ) (ξ : ℂ), z ∈ ball (0 : ℂ × ℂ) ρ' → ξ ∈ sphere (0 : ℂ) ρ' →
      ξ - z.1 ≠ 0 ∧ ξ - z.2 ≠ 0 := by
    intro z ξ hz hξ
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
    exact ⟨sub_ne_zero_of_mem_sphere hz.1.ne hξ, sub_ne_zero_of_mem_sphere hz.2.ne hξ⟩
  refine differentiableOn_circleAverage_circleAverage (U := ball (0 : ℂ × ℂ) ρ')
    (f := fun z ξ₁ ξ₂ ↦ ξ₁ / (ξ₁ - z.1) * (ξ₂ / (ξ₂ - z.2) * Φ (ξ₁, ξ₂))) isOpen_ball hρ'.le
    hρ'.le ?_ fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_
  · refine ContinuousOn.mul (ContinuousOn.div (f := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.2.1)
      (g := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.2.1 - p.1.1) (by fun_prop) (by fun_prop)
      fun p hp ↦ (hne p.1 p.2.1 hp.1 hp.2.1).1) (ContinuousOn.mul (ContinuousOn.div
      (f := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.2.2) (g := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.2.2 - p.1.2)
      (by fun_prop) (by fun_prop) fun p hp ↦ (hne p.1 p.2.2 hp.1 hp.2.2).2) ?_)
    exact hΦ.comp continuousOn_snd fun p hp ↦ hp.2
  · have h1 : DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ ξ₁ / (ξ₁ - z.1)) (ball 0 ρ') :=
      (differentiableOn_kernel_ball (mem_sphere_zero_iff_norm.1 hξ₁)).comp differentiableOn_fst
        fun z hz ↦ fst_mem_ball hz
    have h2 : DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ ξ₂ / (ξ₂ - z.2)) (ball 0 ρ') :=
      (differentiableOn_kernel_ball (mem_sphere_zero_iff_norm.1 hξ₂)).comp differentiableOn_snd
        fun z hz ↦ snd_mem_ball hz
    exact h1.mul (h2.mul_const _)

/-- The denominator of `reflKernel z ξ` does not vanish for `|z| < 1/ρ`, `|ξ| = ρ`. -/
theorem one_sub_mul_conj_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {z ξ : ℂ} (hz : ‖z‖ < ρ⁻¹)
    (hξ : ‖ξ‖ = ρ) : 1 - z * conj ξ ≠ 0 := by
  intro h
  have h1 : ‖z * conj ξ‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, RCLike.norm_conj, hξ] at h1
  have : ‖z‖ * ρ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_right hz hρ
  rw [inv_mul_cancel₀ hρ.ne'] at this
  linarith

/-- The reflected kernel is holomorphic in `z` on the disc `|z| < 1/ρ`. -/
theorem differentiableOn_reflKernel {ρ : ℝ} (hρ : 0 < ρ) {ξ : ℂ} (hξ : ‖ξ‖ = ρ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ reflKernel z ξ) (ball 0 ρ⁻¹) := by
  refine DifferentiableOn.div (c := fun z : ℂ ↦ z * conj ξ) (d := fun z : ℂ ↦ 1 - z * conj ξ)
    (by fun_prop) (by fun_prop) fun z hz ↦ one_sub_mul_conj_ne_zero hρ ?_ hξ
  exact mem_ball_zero_iff.1 hz

/-- Continuity of the reflected kernel. -/
theorem continuousOn_reflKernel {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X → ℂ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hne : ∀ p ∈ S, 1 - a p * conj (b p) ≠ 0) :
    ContinuousOn (fun p ↦ reflKernel (a p) (b p)) S := by
  have hc : ContinuousOn (fun p ↦ conj (b p)) S := Complex.continuous_conj.comp_continuousOn hb
  exact ContinuousOn.div (f := fun p ↦ a p * conj (b p)) (g := fun p ↦ 1 - a p * conj (b p))
    (ha.mul hc) (continuousOn_const.sub (ha.mul hc)) hne

/-- The reflected term is holomorphic on the polydisc `D_{1/ρ} × D_{1/ρ}`. -/
theorem differentiableOn_reflectMinus {Φ : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ)) :
    DifferentiableOn ℂ (reflectMinus ρ Φ) (ball 0 ρ⁻¹) := by
  have hne : ∀ (z : ℂ × ℂ) (ξ : ℂ), z ∈ ball (0 : ℂ × ℂ) ρ⁻¹ → ξ ∈ sphere (0 : ℂ) ρ →
      1 - z.1 * conj ξ ≠ 0 ∧ 1 - z.2 * conj ξ ≠ 0 := by
    intro z ξ hz hξ
    have hξ' := mem_sphere_zero_iff_norm.1 hξ
    exact ⟨one_sub_mul_conj_ne_zero hρ (mem_ball_zero_iff.1 (fst_mem_ball hz)) hξ',
      one_sub_mul_conj_ne_zero hρ (mem_ball_zero_iff.1 (snd_mem_ball hz)) hξ'⟩
  unfold reflectMinus
  refine differentiableOn_circleAverage_circleAverage (U := ball (0 : ℂ × ℂ) ρ⁻¹)
    (f := fun z ξ₁ ξ₂ ↦ reflKernel z.1 ξ₁ * reflKernel z.2 ξ₂ * conj (Φ (ξ₁, ξ₂))) isOpen_ball
    hρ.le hρ.le ?_ fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_
  · refine ContinuousOn.mul (ContinuousOn.mul
      (continuousOn_reflKernel (a := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.1.1)
        (b := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.2.1) (by fun_prop) (by fun_prop)
        fun p hp ↦ (hne p.1 p.2.1 hp.1 hp.2.1).1)
      (continuousOn_reflKernel (a := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.1.2)
        (b := fun p : (ℂ × ℂ) × ℂ × ℂ ↦ p.2.2) (by fun_prop) (by fun_prop)
        fun p hp ↦ (hne p.1 p.2.2 hp.1 hp.2.2).2)) ?_
    exact Complex.continuous_conj.comp_continuousOn (hΦ.comp continuousOn_snd fun p hp ↦ hp.2)
  · have h1 : DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ reflKernel z.1 ξ₁) (ball 0 ρ⁻¹) :=
      (differentiableOn_reflKernel hρ (mem_sphere_zero_iff_norm.1 hξ₁)).comp differentiableOn_fst
        fun z hz ↦ fst_mem_ball hz
    have h2 : DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ reflKernel z.2 ξ₂) (ball 0 ρ⁻¹) :=
      (differentiableOn_reflKernel hρ (mem_sphere_zero_iff_norm.1 hξ₂)).comp differentiableOn_snd
        fun z hz ↦ snd_mem_ball hz
    exact (h1.mul h2).mul_const _

/-- The reflected term vanishes at the origin. -/
theorem reflectMinus_zero (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) : reflectMinus ρ Φ 0 = 0 := by
  simp [reflectMinus, reflKernel, Real.circleAverage_def]

/-- Complex conjugation commutes with circle averages. -/
theorem circleAverage_conj (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    conj (Real.circleAverage f c R) = Real.circleAverage (fun x ↦ conj (f x)) c R := by
  simp only [Real.circleAverage_def]
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
    intervalIntegral.intervalIntegral_conj]

/-- On the unit circle, `conj (ξ/(z - ξ)) = reflKernel z ξ`. -/
theorem conj_div_sub_eq_reflKernel {z : ℂ} (hz : ‖z‖ = 1) (ξ : ℂ) :
    conj (ξ / (z - ξ)) = reflKernel z ξ := by
  have hzc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h1 : 1 - z * conj ξ = z * (conj z - conj ξ) := by linear_combination -hzc
  rw [map_div₀, map_sub, reflKernel, h1, ← mul_div_mul_left (conj ξ) (conj z - conj ξ) hz0]

/-- On `T²` the reflected term is `conj (P₁⁻P₂⁻Φ)`. -/
theorem reflectMinus_eq_conj (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    reflectMinus ρ Φ z = conj (lminus₁ ρ (lminus₂ ρ Φ) z) := by
  have hz1 : ‖z.1‖ = 1 := hz.1
  have hz2 : ‖z.2‖ = 1 := hz.2
  change reflectMinus ρ Φ z = conj (Real.circleAverage (fun ξ₁ ↦ ξ₁ / (z.1 - ξ₁) *
    Real.circleAverage (fun ξ₂ ↦ ξ₂ / (z.2 - ξ₂) * Φ (ξ₁, ξ₂)) 0 ρ) 0 ρ)
  rw [circleAverage_conj]
  unfold reflectMinus
  refine congrArg (fun f ↦ Real.circleAverage f 0 ρ) (funext fun ξ₁ ↦ ?_)
  rw [map_mul, circleAverage_conj, conj_div_sub_eq_reflKernel hz1, ← circleAverage_const_mul]
  refine congrArg (fun f ↦ Real.circleAverage f 0 ρ) (funext fun ξ₂ ↦ ?_)
  rw [map_mul, conj_div_sub_eq_reflKernel hz2, mul_assoc]

/-- `P₁⁺P₂⁺Φ(0)` is the mean of `Φ` over the torus `T²` (radius independence, inner variable
first). -/
theorem lplus₁_lplus₂_zero {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ' : ℝ} (hr₁ : 0 ≤ r₁) (h1 : r₁ < 1)
    (h1' : 1 < r₂) (hρ' : r₁ < ρ') (hρ'' : ρ' < r₂)
    (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂)) :
    lplus₁ ρ' (lplus₂ ρ' Φ) 0 =
      Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1 := by
  have hρ'0 : 0 < ρ' := lt_of_le_of_lt hr₁ hρ'
  have hρ'ne : ρ' ≠ 0 := hρ'0.ne'
  have hsph := sphere_subset_annulus hρ' hρ''
  have e1 : lplus₁ ρ' (lplus₂ ρ' Φ) 0 =
      Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 ρ') 0 ρ' := by
    change lplus ρ' (fun ξ ↦ lplus ρ' (fun η ↦ Φ (ξ, η)) 0) 0 = _
    rw [lplus_zero hρ'ne]
    exact congrArg (fun f ↦ Real.circleAverage f 0 ρ') (funext fun ξ ↦ lplus_zero hρ'ne _)
  have e2 : Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 ρ') 0 ρ' =
      Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 ρ' := by
    refine Real.circleAverage_congr_sphere fun ξ hξ ↦ ?_
    rw [abs_of_pos hρ'0] at hξ
    exact circleAverage_eq_of_annulus (F := fun η ↦ Φ (ξ, η)) hr₁ hρ' hρ'' h1 h1'
      (differentiableOn_laurentSlice_snd hΦ (hsph hξ))
  have hsph1 := sphere_subset_annulus (r₁ := r₁) (r₂ := r₂) (ρ := 1) h1 h1'
  have hG : DifferentiableOn ℂ (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1)
      (annulus r₁ r₂) := by
    refine differentiableOn_circleAverage (f := fun ξ₁ ξ₂ ↦ Φ (ξ₁, ξ₂)) (isOpen_annulus _ _)
      zero_le_one ?_ fun ξ hξ ↦ differentiableOn_laurentSlice_fst hΦ (hsph1 hξ)
    exact hΦ.continuousOn.mono (prod_mono subset_rfl hsph1)
  rw [e1, e2]
  exact circleAverage_eq_of_annulus hr₁ hρ' hρ'' h1 h1' hG

end COC
