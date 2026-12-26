/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma25Main
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Homotopy
public import TesiOrtegaCerda.Chapter2.Bounded.Form.CauchyParameter
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Extension

/-!
# Lemma 2.5 for closed real `(1,1)`-forms

Every closed real `(1,1)`-form with coefficients in `C^∞(D̄²)` is `i∂∂̄u` for a smooth real `u`;
`lemma2_5` applied to `u` then gives Lemma 2.5 of chapter 2 for the form.

## Implementation notes

* The potential is `u = 2 Re v`, where `v` solves `∂̄v = a` for the homotopy form `a` of
  `Form/Homotopy.lean`. The equation is solved by two Cauchy transforms in one variable; between
  them the datum is extended so as to be holomorphic in `z₁` for every `z₂` (`Form/Extension.lean`).
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff ComplexConjugate Topology

namespace Tesi.Bounded

variable {θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-! ### The equation `∂̄v = a` -/

private theorem exists_dbar_solution (hθ : IsClosedRealForm θ) :
    ∃ v : ℂ × ℂ → ℂ, ContDiff ℝ ∞ v ∧ ∀ k, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1,
      ZB.dzbar k v z = formHomotopy θ k z := by
  have ha := contDiff_formHomotopy hθ.contDiff
  let χ₀ : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩
  let χ : ℂ → ℂ := fun w ↦ (χ₀ w : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp χ₀.contDiff
  have hχc : HasCompactSupport χ := χ₀.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ1 : ∀ w : ℂ, ‖w‖ ≤ 2 → χ w = 1 := fun w hw ↦ by
    change ((χ₀ w : ℝ) : ℂ) = 1
    rw [χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw), Complex.ofReal_one]
  set v₁ := cauchyParam χ (formHomotopy θ 0) with hv₁
  have h1 : ContDiff ℝ ∞ v₁ := contDiff_cauchyParam hχ hχc (ha 0)
  have h10 : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → ZB.dzbar 0 v₁ =ᶠ[𝓝 z] formHomotopy θ 0 := by
    intro z hz
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
      (show ‖z.1‖ < 2 by linarith)] with w hw
    rw [hv₁, dzbar_zero_cauchyParam hχ hχc (ha 0), hχ1 _ (le_of_lt hw), one_mul]
  set b : ℂ × ℂ → ℂ := fun z ↦ formHomotopy θ 1 z - ZB.dzbar 1 v₁ z with hbdef
  have hb : ContDiff ℝ ∞ b := (ha 1).sub (contDiff_dzbar h1 1)
  have hsub : ∀ (j : Fin 2) (f g : ℂ × ℂ → ℂ) (z : ℂ × ℂ), DifferentiableAt ℝ f z →
      DifferentiableAt ℝ g z →
      ZB.dzbar j (fun w ↦ f w - g w) z = ZB.dzbar j f z - ZB.dzbar j g z := by
    intro j f g z hf hg
    simp only [ZB.dzbar, fderiv_fun_sub hf hg, _root_.sub_apply]
    ring
  have hb0 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ZB.dzbar 0 b z = 0 := by
    intro z hz
    have hz1 : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz)
    rw [hbdef, hsub 0 _ _ z ((ha 1).differentiable (by simp)).differentiableAt
      ((contDiff_dzbar h1 1).differentiable (by simp)).differentiableAt,
      ZB.dzbar_dzbar_comm (h1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
      dzbar_congr (h10 z hz1), dzbar_formHomotopy_symm hθ 1 0 hz, sub_self]
  obtain ⟨β, hβ, hβb, hβ0⟩ := exists_dzbar_extension hb hb0
  have hβs : ContDiff ℝ ∞ fun w : ℂ × ℂ ↦ β w.swap :=
    hβ.comp (contDiff_snd.prodMk contDiff_fst)
  set w₂ := cauchyParam χ (fun w ↦ β w.swap) with hw₂
  have h2 : ContDiff ℝ ∞ w₂ := contDiff_cauchyParam hχ hχc hβs
  have h2s : ContDiff ℝ ∞ fun z : ℂ × ℂ ↦ w₂ z.swap :=
    h2.comp (contDiff_snd.prodMk contDiff_fst)
  have hadd : ∀ (j : Fin 2) (z : ℂ × ℂ), ZB.dzbar j (fun w ↦ v₁ w + w₂ w.swap) z =
      ZB.dzbar j v₁ z + ZB.dzbar (1 - j) w₂ z.swap := fun j z ↦ by
    rw [← ZB.dzbar_comp_swap, dzbar_add (h1.differentiable (by simp)).differentiableAt
      (h2s.differentiable (by simp)).differentiableAt]
  refine ⟨fun z ↦ v₁ z + w₂ z.swap, h1.add h2s, fun k z hz ↦ ?_⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  have hz1 : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans hz'
  have hz2 : ‖z.2‖ ≤ 1 := (norm_snd_le z).trans hz'
  rw [hadd]
  fin_cases k
  · have e : (fun w : ℂ ↦ χ w * ZB.dzbar 1 (fun q ↦ β q.swap) (w, z.1)) = 0 := by
      funext w
      rw [ZB.dzbar_comp_swap, sub_self, Prod.swap_prod_mk, hβ0 (z.1, w) hz1, mul_zero,
        Pi.zero_apply]
    change ZB.dzbar 0 v₁ z + ZB.dzbar 1 w₂ z.swap = formHomotopy θ 0 z
    rw [(h10 z hz1).eq_of_nhds, hw₂, dzbar_one_cauchyParam hχ hχc hβs, cauchyParam,
      Prod.snd_swap, e]
    simp [TauCeti.cauchyTransform_apply]
  · change ZB.dzbar 1 v₁ z + ZB.dzbar 0 w₂ z.swap = formHomotopy θ 1 z
    rw [hw₂, dzbar_zero_cauchyParam hχ hχc hβs, Prod.fst_swap, hχ1 _ (by linarith), one_mul,
      Prod.swap_swap, hβb z hz, hbdef]
    ring

/-! ### The potential -/

private theorem exists_potential (hθ : IsClosedRealForm θ) :
    ∃ u : ℂ × ℂ → ℝ, ContDiff ℝ ∞ u ∧
      ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ∀ j k, leviCoeff u j k z = θ j k z := by
  obtain ⟨v, hv, hva⟩ := exists_dbar_solution hθ
  refine ⟨fun z ↦ 2 * (v z).re, contDiff_const.mul (Complex.reCLM.contDiff.comp hv), ?_⟩
  set u : ℂ × ℂ → ℝ := fun z ↦ 2 * (v z).re with hu
  have hus : ContDiff ℝ ∞ fun z ↦ (u z : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Complex.reCLM.contDiff.comp hv))
  have hvc : ContDiff ℝ ∞ fun z ↦ conj (v z) := Complex.conjCLE.contDiff.comp hv
  have eu : (fun z ↦ (u z : ℂ)) = fun z ↦ v z + conj (v z) := by
    funext z
    rw [hu, Complex.add_conj]
  intro z hz j k
  have key : EqOn (leviCoeff u j k) (θ j k) (ball 0 1) := by
    intro y hy
    have ek : ZB.dzbar k (fun z ↦ (u z : ℂ)) =
        fun w ↦ ZB.dzbar k v w + conj (ZB.dz k v w) := by
      funext w
      rw [eu, ← dzbar_conj, dzbar_add (hv.differentiable (by simp)).differentiableAt
        (hvc.differentiable (by simp)).differentiableAt]
    have hd1 := contDiff_dzbar hv k
    have hd2 := contDiff_dz hv k
    have hd2c : ContDiff ℝ ∞ fun w ↦ conj (ZB.dz k v w) := Complex.conjCLE.contDiff.comp hd2
    have hsplit : ZB.dz j (fun w ↦ ZB.dzbar k v w + conj (ZB.dz k v w)) y =
        ZB.dz j (ZB.dzbar k v) y + conj (ZB.dzbar j (ZB.dz k v) y) := by
      rw [← dz_conj, dz_add (hd1.differentiable (by simp)).differentiableAt
        (hd2c.differentiable (by simp)).differentiableAt]
    have hy' : ∀ᶠ w in 𝓝 y, w ∈ closedBall (0 : ℂ × ℂ) 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      exact ball_subset_closedBall hw
    have e1 : ZB.dzbar k v =ᶠ[𝓝 y] formHomotopy θ k := hy'.mono fun w hw ↦ hva k w hw
    have e2 : ZB.dzbar j v =ᶠ[𝓝 y] formHomotopy θ j := hy'.mono fun w hw ↦ hva j w hw
    rw [leviCoeff, ek, hsplit,
      ← ZB.dz_dzbar_comm (hv.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
      dz_congr e1, dz_congr e2, dz_formHomotopy_add hθ j k (ball_subset_closedBall hy)]
  have h' := key.closure (contDiff_dz (contDiff_dzbar hus k) j).continuous
    (hθ.contDiff j k).continuous
  rw [closure_ball _ one_ne_zero] at h'
  exact h' hz

/-! ### Lemma 2.5 -/

private theorem leviCoeff_eq_of_add_re {u v : ℂ × ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    {G : ℂ × ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hv : ∀ z ∈ ball (0 : ℂ × ℂ) 1, v z = u z + (G z).re)
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) 1) (j k : Fin 2) :
    leviCoeff v j k z = leviCoeff u j k z := by
  have hus : ContDiff ℝ ∞ fun z ↦ (u z : ℂ) := Complex.ofRealCLM.contDiff.comp hu
  have hGs : ContDiffOn ℝ ∞ G (ball 0 1) :=
    (hG.contDiffOn_of_finiteDimensional isOpen_ball).restrict_scalars ℝ
  have hGat : ∀ y ∈ ball (0 : ℂ × ℂ) 1, ContDiffAt ℝ ∞ G y := fun y hy ↦
    hGs.contDiffAt (isOpen_ball.mem_nhds hy)
  have hG0 : ∀ y ∈ ball (0 : ℂ × ℂ) 1, ∀ i, ZB.dzbar i G y = 0 := by
    intro y hy i
    have h := (hG.differentiableAt (isOpen_ball.mem_nhds hy)).fderiv_restrictScalars ℝ
    rw [ZB.dzbar, h]
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
    linear_combination (fderiv ℂ G y (ZB.dir i) / 2) * Complex.I_sq
  have ek : ZB.dzbar k (fun z ↦ (v z : ℂ)) =ᶠ[𝓝 z] fun y ↦
      ZB.dzbar k (fun z ↦ (u z : ℂ)) y + conj (ZB.dz k G y) / 2 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    have e : (fun z ↦ (v z : ℂ)) =ᶠ[𝓝 y] fun w ↦ (u w : ℂ) + (G w + conj (G w)) / 2 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      rw [hv w hw, Complex.ofReal_add, Complex.re_eq_add_conj]
    have hd := (hGat y hy).differentiableAt (by simp)
    have hdc : DifferentiableAt ℝ (fun w ↦ conj (G w)) y :=
      Complex.conjCLE.differentiableAt.comp y hd
    have hu' := (hus.differentiable (by simp)).differentiableAt (x := y)
    have hs := hd.fun_add hdc
    have hs2 : DifferentiableAt ℝ (fun w ↦ (G w + conj (G w)) / 2) y := by
      simpa only [div_eq_mul_inv] using hs.mul_const (2 : ℂ)⁻¹
    rw [dzbar_congr e, dzbar_add hu' hs2, dzbar_div_const hs, dzbar_add hd hdc, hG0 y hy,
      zero_add, dzbar_conj]
  have hdzG : ContDiffAt ℝ ∞ (ZB.dz k G) z := by
    have h : ContDiffAt ℝ ∞ (fderiv ℝ G) z := (hGat z hz).fderiv_right (by simp)
    exact ((h.clm_apply contDiffAt_const).sub
      (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2
  have h0 : ZB.dzbar j (ZB.dz k G) z = 0 := by
    rw [← ZB.dz_dzbar_comm ((hGat z hz).of_le (WithTop.coe_le_coe.2 le_top))]
    have e : ZB.dzbar j G =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hG0 y hy j
    rw [dz_congr e]
    simp [ZB.dz]
  have hd1 : DifferentiableAt ℝ (ZB.dzbar k fun z ↦ (u z : ℂ)) z :=
    ((contDiff_dzbar hus k).differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y ↦ conj (ZB.dz k G y)) z :=
    Complex.conjCLE.differentiableAt.comp z (hdzG.differentiableAt (by simp))
  have hd2' : DifferentiableAt ℝ (fun y ↦ conj (ZB.dz k G y) / 2) z := by
    simpa only [div_eq_mul_inv] using hd2.mul_const (2 : ℂ)⁻¹
  rw [leviCoeff, leviCoeff, dz_congr ek, dz_add hd1 hd2', dz_div_const hd2, dz_conj, h0,
    map_zero, zero_div, add_zero]

/-- **Lemma 2.5** for every closed real form `Θ` with coefficients in `C^∞(D̄²)`, with the sign of
the last term corrected: `i∂∂̄v = Θ` has a real solution, smooth up to the boundary, with explicit
values on the torus. -/
theorem lemma2_5_form {θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} (hθ : IsClosedRealForm θ) :
    ∃ v : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ∀ j k, leviCoeff v j k z = θ j k z) ∧
        ∀ z ∈ COC.torus 1 1, v z = formSlicePotential θ z + formTorusTerm θ z := by
  obtain ⟨u, hu, huθ⟩ := exists_potential hθ
  obtain ⟨v, hv, ⟨G, hG, hvG⟩, htor⟩ := lemma2_5 hu
  refine ⟨v, hv, fun z hz j k ↦ ?_, fun z hz ↦ ?_⟩
  · rw [leviCoeff_eq_of_add_re hu hG hvG hz, huθ z (ball_subset_closedBall hz)]
  have hmem : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (x, y) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun x y hx hy ↦ mem_closedBall_zero_iff.2 (max_le hx hy)
  have h1 : ‖z.1‖ = 1 := hz.1
  have h2 : ‖z.2‖ = 1 := hz.2
  have hs : slicePotential u z = formSlicePotential θ z := by
    unfold slicePotential formSlicePotential
    refine congrArg (fun r : ℝ ↦ 2 / Real.pi * r) (congrArg₂ (· + ·) ?_ ?_) <;>
      refine setIntegral_congr_fun (μ := volume) (s := ZB.disc) ZB.isOpen_disc.measurableSet
        fun ζ hζ ↦ ?_
    · have h := (mem_ball_zero_iff.1 (show ζ ∈ ball (0 : ℂ) 1 from hζ)).le
      simp only [huθ _ (hmem _ _ h h2.le)]
    · have h := (mem_ball_zero_iff.1 (show ζ ∈ ball (0 : ℂ) 1 from hζ)).le
      simp only [huθ _ (hmem _ _ h1.le h)]
  have ht : torusTerm u z = formTorusTerm θ z := by
    unfold torusTerm formTorusTerm
    refine congrArg (fun I : ℂ ↦ 1 / (2 * Real.pi ^ 2) * I.re) ?_
    refine intervalIntegral.integral_congr fun s₁ _ ↦
      intervalIntegral.integral_congr fun s₂ _ ↦ ?_
    have h : ∀ s : ℝ, ‖circleMap 0 1 s‖ ≤ 1 := fun s ↦ by simp
    simp only [huθ _ (hmem _ _ (h s₁) (h s₂))]
  rw [htor z hz, hs, ht]

end Tesi.Bounded
