/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import CharpentierOrtegaCerda.Laurent
public import CharpentierOrtegaCerda.Lemma3.Slice
public import CharpentierOrtegaCerda.Polydisc

/-!
# M07 — Lemma 3 (divisor form)

Explicit boundary values on `T²` of a solution of `i∂∂̄u = θ_H` (blueprint `M07_Lemma3.md`).

The paper proves Lemma 3 with Andersson's minimal-`L²(T²)` solution operator and Stokes' formula
on `Δ = {|ξ₁| = |ξ₂|}`.  At the divisor level we use a Laurent-series argument instead.  On a
product of annuli `A × A` around `T²` (`A = {s₀ < |w| < R}`), `H = z₁ ^ m z₂ ^ n e^Φ`
(`exists_log_prod_annulus`).  Put
`G = -P₁⁺P₂⁺Φ + conj (P₁⁻P₂⁻Φ (1/z̄₁, 1/z̄₂)) + i Im P₁⁺P₂⁺Φ(0)` (`lemma3Correction`).  On `T²`,
`I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` gives `log |H| + Re G = Re P₁⁻Φ + Re P₂⁻Φ`, and
`Re P₁⁻Φ(·, z₂) = Σ_a log |z₁ - a|` over the zeros of `H(·, z₂)` (`re_lminus_eq_finsum`).
-/

@[expose] public section

open Metric Set Filter Topology Complex ComplexConjugate
open scoped Real

namespace COC

/-- The holomorphic correction `G` of Lemma 3, built from a logarithm `Φ` of `H / (z₁^m z₂^n)` on a
product of annuli containing the tori of radii `ρ < 1 < ρ'`:
`G = -P₁⁺P₂⁺Φ + reflectMinus ρ Φ + i · Im (P₁⁺P₂⁺Φ (0))`. -/
noncomputable def lemma3Correction (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  -lplus₁ ρ' (lplus₂ ρ' Φ) z + reflectMinus ρ Φ z + I * ((lplus₁ ρ' (lplus₂ ρ' Φ) 0).im : ℂ)

/-- The real part of the iterated circle mean of `Φ` over `T²` is the torus mean of `Re Φ`. -/
theorem re_circleAverage_circleAverage {Φ : ℂ × ℂ → ℂ}
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1)) :
    (Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1).re =
      torusAverage (fun z ↦ (Φ z).re) 1 1 := by
  have hin : ∀ ξ₁ ∈ sphere (0 : ℂ) 1, CircleIntegrable (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1 := fun ξ₁ h ↦
    ContinuousOn.circleIntegrable zero_le_one
      (hΦ.comp (by fun_prop : Continuous fun ξ₂ : ℂ ↦ (ξ₁, ξ₂)).continuousOn
        (fun ξ₂ h2 ↦ ⟨h, h2⟩))
  have hcont : ContinuousOn (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1)
      (sphere 0 1) :=
    continuousOn_circleAverage (X := ℂ) (f := fun ξ₁ ξ₂ ↦ Φ (ξ₁, ξ₂)) zero_le_one hΦ
  have hout := ContinuousOn.circleIntegrable zero_le_one hcont
  have h1 : (Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1).re =
      Real.circleAverage (fun ξ₁ ↦ (Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1).re) 0 1 :=
    (Complex.reCLM.circleAverage_comp_comm hout).symm
  rw [h1, torusAverage]
  refine Real.circleAverage_congr_sphere fun ξ₁ h ↦ ?_
  rw [abs_one] at h
  exact (Complex.reCLM.circleAverage_comp_comm (hin ξ₁ h)).symm

/-- On `T²`, `log |z₁ ^ m z₂ ^ n e^{Φ(z)}| = Re Φ(z)`. -/
theorem log_norm_eq_re_of_eq {H Φ : ℂ × ℂ → ℂ} {m n : ℤ} {z : ℂ × ℂ} (hz : z ∈ torus 1 1)
    (h : H z = z.1 ^ m * z.2 ^ n * exp (Φ z)) : Real.log ‖H z‖ = (Φ z).re := by
  have h1 : ‖z.1‖ = 1 := hz.1
  have h2 : ‖z.2‖ = 1 := hz.2
  rw [h, norm_mul, norm_mul, norm_zpow, norm_zpow, h1, h2, one_zpow, one_zpow, one_mul, one_mul,
    Complex.norm_exp, Real.log_exp]

/-- The value of the correction at the origin. -/
theorem lemma3Correction_zero (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) :
    lemma3Correction ρ ρ' Φ 0 = ((-(lplus₁ ρ' (lplus₂ ρ' Φ) 0).re : ℝ) : ℂ) := by
  rw [lemma3Correction, reflectMinus_zero]
  apply Complex.ext <;> simp

/-- The correction is holomorphic on the polydisc of radius `min ρ' ρ⁻¹`. -/
theorem differentiableOn_lemma3Correction {Φ : ℂ × ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hΦρ : ContinuousOn Φ (sphere (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ))
    (hΦρ' : ContinuousOn Φ (sphere (0 : ℂ) ρ' ×ˢ sphere (0 : ℂ) ρ')) :
    DifferentiableOn ℂ (lemma3Correction ρ ρ' Φ) (ball 0 (min ρ' ρ⁻¹)) := by
  have h1 := (differentiableOn_lplus₁_lplus₂ hρ' hΦρ').neg.mono
    (ball_subset_ball (min_le_left ρ' ρ⁻¹))
  have h2 := (differentiableOn_reflectMinus hρ hΦρ).mono (ball_subset_ball (min_le_right ρ' ρ⁻¹))
  exact (h1.add h2).add (differentiableOn_const _)

/-- The real part of the correction on `T²`. -/
theorem re_lemma3Correction (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lemma3Correction ρ ρ' Φ z).re =
      -(lplus₁ ρ' (lplus₂ ρ' Φ) z).re + (lminus₁ ρ (lminus₂ ρ Φ) z).re := by
  rw [lemma3Correction, reflectMinus_eq_conj ρ Φ hz]
  simp

/-- The slice identity in the first variable: `Re P₁⁻Φ(z) = Σ_a log |z₁ - a|` on `T²`, the sum
over the zeros of `H(·, z₂)` in `D`. -/
theorem re_lminus₁_eq_finsum {H Φ : ℂ × ℂ → ℂ} {R s ρ : ℝ} {m n : ℤ} (hR : 1 < R) (hs : 0 < s)
    (hsρ : s < ρ) (hρ : ρ < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hΦ : DifferentiableOn ℂ Φ (annulus s R ×ˢ annulus s R))
    (hHΦ : ∀ z ∈ annulus s R ×ˢ annulus s R, H z = z.1 ^ m * z.2 ^ n * exp (Φ z))
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lminus₁ ρ Φ z).re =
      ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
        Real.log ‖z.1 - a‖ := by
  have hz1 : ‖z.1‖ = 1 := hz.1
  have hz2 : ‖z.2‖ = 1 := hz.2
  have hz2A : z.2 ∈ annulus s R := ⟨by linarith, by linarith⟩
  have hz20 : z.2 ≠ 0 := by rintro h; rw [h, norm_zero] at hz2; norm_num at hz2
  have hmaps : MapsTo (fun w : ℂ ↦ (w, z.2)) (ball 0 R) (ball 0 R) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢; rw [Prod.norm_def]; exact max_lt hw (by linarith)
  have hg : DifferentiableOn ℂ (fun w ↦ H (w, z.2)) (ball 0 R) :=
    hH.comp (differentiableOn_id.prodMk (differentiableOn_const _)) hmaps
  have hsph : sphere (0 : ℂ) ρ ⊆ annulus s R := sphere_subset_annulus hsρ (by linarith)
  have hcont : ContinuousOn (fun w ↦ Φ (w, z.2)) (sphere 0 ρ) :=
    hΦ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun w hw ↦ ⟨hsph hw, hz2A⟩)
  have key := re_lminus_eq_finsum (g := fun w ↦ H (w, z.2))
    (φ := fun w ↦ Φ (w, z.2) + n * log z.2) (k := m) hs.le hsρ hρ hR hg
    (fun w h1 h2 ↦ hne _ h1 h2 (by rw [hz2]; linarith) (by rw [hz2]; linarith))
    (hcont.add continuousOn_const)
    (fun w hw ↦ by
      rw [hHΦ (w, z.2) ⟨hsph hw, hz2A⟩, exp_add, exp_intCast_mul, exp_log hz20]; ring) hz1
  rw [← key, lminus_add (by linarith) hcont continuousOn_const (by rw [hz1]; linarith),
    lminus_eq_zero (r := R) (by linarith) (by linarith) (differentiableOn_const _)
      (by rw [hz1]; linarith), add_zero]
  rfl

/-- The slice identity in the second variable: `Re P₂⁻Φ(z) = Σ_b log |z₂ - b|` on `T²`, the sum
over the zeros of `H(z₁, ·)` in `D`. -/
theorem re_lminus₂_eq_finsum {H Φ : ℂ × ℂ → ℂ} {R s ρ : ℝ} {m n : ℤ} (hR : 1 < R) (hs : 0 < s)
    (hsρ : s < ρ) (hρ : ρ < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hΦ : DifferentiableOn ℂ Φ (annulus s R ×ˢ annulus s R))
    (hHΦ : ∀ z ∈ annulus s R ×ˢ annulus s R, H z = z.1 ^ m * z.2 ^ n * exp (Φ z))
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lminus₂ ρ Φ z).re =
      ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
        Real.log ‖z.2 - b‖ := by
  have hz1 : ‖z.1‖ = 1 := hz.1
  have hz2 : ‖z.2‖ = 1 := hz.2
  have hz1A : z.1 ∈ annulus s R := ⟨by linarith, by linarith⟩
  have hz10 : z.1 ≠ 0 := by rintro h; rw [h, norm_zero] at hz1; norm_num at hz1
  have hmaps : MapsTo (fun w : ℂ ↦ (z.1, w)) (ball 0 R) (ball 0 R) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢; rw [Prod.norm_def]; exact max_lt (by linarith) hw
  have hg : DifferentiableOn ℂ (fun w ↦ H (z.1, w)) (ball 0 R) :=
    hH.comp ((differentiableOn_const _).prodMk differentiableOn_id) hmaps
  have hsph : sphere (0 : ℂ) ρ ⊆ annulus s R := sphere_subset_annulus hsρ (by linarith)
  have hcont : ContinuousOn (fun w ↦ Φ (z.1, w)) (sphere 0 ρ) :=
    hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw ↦ ⟨hz1A, hsph hw⟩)
  have key := re_lminus_eq_finsum (g := fun w ↦ H (z.1, w))
    (φ := fun w ↦ Φ (z.1, w) + m * log z.1) (k := n) hs.le hsρ hρ hR hg
    (fun w h1 h2 ↦ hne _ (by rw [hz1]; linarith) (by rw [hz1]; linarith) h1 h2)
    (hcont.add continuousOn_const)
    (fun w hw ↦ by
      rw [hHΦ (z.1, w) ⟨hz1A, hsph hw⟩, exp_add, exp_intCast_mul, exp_log hz10]; ring) hz2
  rw [← key, lminus_add (by linarith) hcont continuousOn_const (by rw [hz2]; linarith),
    lminus_eq_zero (r := R) (by linarith) (by linarith) (differentiableOn_const _)
      (by rw [hz2]; linarith), add_zero]
  rfl

/-- **Lemma 3** (p. 334, divisor form).  If `H` is holomorphic near the closed bidisc and has no
zeros near `T²`, there is a solution `ũ = log |H| + Re G` of `i∂∂̄ũ = θ_H` (`G` holomorphic near
`D̄²`) whose boundary values on `T²` are the explicit expression
`(1/π) ∫ log |1 - ξ₁ z̄₁| θ₁₁(ξ₁, z₂) + (1/π) ∫ log |1 - ξ̄₂ z₂| θ₂₂(z₁, ξ₂)`, i.e. the sums over
the zeros of the slices of `log |z₁ - a|` and `log |z₂ - b|`; normalized by
`G(0) = -∫_{T²} log |H| dσ`. -/
theorem lemma3 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ, (∃ R' > 1, DifferentiableOn ℂ G (ball 0 R')) ∧
      G 0 = ((-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1 : ℝ) : ℂ) ∧
      ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
        (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
            Real.log ‖z.1 - a‖) +
          ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
            Real.log ‖z.2 - b‖ := by
  set s₀ := max s (1 / 2)
  have hs₀ : 0 < s₀ := lt_max_of_lt_right (by norm_num)
  have hs₀1 : s₀ < 1 := max_lt hs (by norm_num)
  have hss₀ : s ≤ s₀ := le_max_left _ _
  have hne₀ : ∀ z : ℂ × ℂ, s₀ < ‖z.1‖ → ‖z.1‖ < R → s₀ < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0 :=
    fun z h1 h1' h2 h2' ↦ hne z (hss₀.trans_lt h1) h1' (hss₀.trans_lt h2) h2'
  set ρ := (s₀ + 1) / 2 with hρdef
  set ρ' := (1 + R) / 2 with hρ'def
  have hρ : 0 < ρ := by positivity
  have hρ' : 0 < ρ' := by rw [hρ'def]; linarith
  have hsρ : s₀ < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have h1ρ' : 1 < ρ' := by rw [hρ'def]; linarith
  have hρ'R : ρ' < R := by rw [hρ'def]; linarith
  have hAA : annulus s₀ R ×ˢ annulus s₀ R ⊆ ball 0 R := by
    rintro z ⟨h1, h2⟩
    rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt h1.2 h2.2
  obtain ⟨m, n, Φ, hΦ, hHΦ⟩ := exists_log_prod_annulus hs₀ (hH.mono hAA)
    (fun z hz ↦ hne₀ z hz.1.1 hz.1.2 hz.2.1 hz.2.2)
  have hT : ∀ r, s₀ < r → r < R → sphere (0 : ℂ) r ×ˢ sphere (0 : ℂ) r ⊆
      annulus s₀ R ×ˢ annulus s₀ R := fun r h h' ↦
    prod_mono (sphere_subset_annulus h h') (sphere_subset_annulus h h')
  have hT1 : torus 1 1 ⊆ annulus s₀ R ×ˢ annulus s₀ R := by
    rw [torus_eq_prod]; exact hT 1 hs₀1 hR
  refine ⟨lemma3Correction ρ ρ' Φ, ⟨min ρ' ρ⁻¹, lt_min h1ρ' ((one_lt_inv₀ hρ).mpr hρ1),
    differentiableOn_lemma3Correction hρ hρ' (hΦ.continuousOn.mono (hT ρ hsρ (by linarith)))
      (hΦ.continuousOn.mono (hT ρ' (by linarith) hρ'R))⟩, ?_, ?_⟩
  · have hc : torusAverage (fun z ↦ (Φ z).re) 1 1 =
        torusAverage (fun z ↦ Real.log ‖H z‖) 1 1 := by
      refine torusAverage_congr fun z hz ↦ ?_
      rw [abs_one] at hz
      exact (log_norm_eq_re_of_eq hz (hHΦ z (hT1 hz))).symm
    rw [lemma3Correction_zero, lplus₁_lplus₂_zero hs₀.le hs₀1 hR (by linarith) hρ'R hΦ,
      re_circleAverage_circleAverage (hΦ.continuousOn.mono (by rw [← torus_eq_prod]; exact hT1)),
      hc]
  · intro z hz
    have hz1 : ‖z.1‖ = 1 := hz.1
    have hz2 : ‖z.2‖ = 1 := hz.2
    rw [log_norm_eq_re_of_eq hz (hHΦ z (hT1 hz)), re_lemma3Correction ρ ρ' Φ hz,
      ← re_lminus₁_eq_finsum hR hs₀ hsρ hρ1 hH hne₀ hΦ hHΦ hz,
      ← re_lminus₂_eq_finsum hR hs₀ hsρ hρ1 hH hne₀ hΦ hHΦ hz]
    have key := sub_lminus₁_sub_lminus₂ hs₀.le hsρ hρ'R hΦ (z := z) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have := congrArg Complex.re key
    simp only [Complex.sub_re] at this
    linarith

end COC
