/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.TheoremFProof

/-!
# Theorem 4.2 of chapter 3 (Berndtsson) in one variable

`BOC.theoremF_holds` takes in `ψ̃` the supremum of the weight with Lean's value `Real.log 0 = 0` at
the poles. This enlarges `ψ̃`, by an amount that has no bound, and weakens the estimate. Here the
supremum is taken off the poles, where it is the true one. The proof is that of
`BOC.tf_pointwise`; the bound of the datum passes to the poles by continuity.
-/

open MeasureTheory Metric Set Complex Filter BOC
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace Tesi.Chapter3

/-- The pointwise estimate `BOC.tf_pointwise`, for any upper bound `Sz` of the weight off the
poles in `ball z 1`. -/
private theorem pointwise_of_le {ψ₀ : ℂ → ℝ} {S : Finset ℂ} {f u : ℂ → ℂ}
    {B K : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfB : ∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B)
    (hsol : IsWeakDbarSol univ u f) (hK0 : 0 ≤ K) (z₀ : ℂ)
    (hK : ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) ≤
      ENNReal.ofReal (K * B ^ 2)) :
    ∀ᵐ z, z ∈ ball z₀ (1 / 4) → ∀ Sz : ℝ,
      (∀ ζ ∈ ball z 1, ζ ∉ S → logPoleWeight ψ₀ S ζ ≤ Sz) →
        ‖u z‖ * Real.exp (-Sz / 2) ≤ Real.sqrt (54 + 64 * K / Real.pi) * B := by
  set ψ := logPoleWeight ψ₀ S
  have hB0 : 0 ≤ B := le_trans (by positivity) (hfB 0)
  -- the cut-off and the Cauchy transform
  set χ := tfBump z₀
  have hrIn : χ.rIn = 1 / 2 := rfl
  have hrOut : χ.rOut = 3 / 4 := rfl
  set χf : ℂ → ℂ := fun z ↦ ((χ z : ℝ) : ℂ) * f z with hχfdef
  have hχf : ContDiff ℝ (⊤ : ℕ∞) χf := (contDiff_cplx χ.contDiff).mul hf
  have hχfc : HasCompactSupport χf := hfc.mul_left
  have hχfs : tsupport χf ⊆ closedBall z₀ (3 / 4) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    have hχz : χ z ≠ 0 := fun h ↦ hz (by simp [hχfdef, h])
    have : z ∈ Function.support χ := hχz
    rw [χ.support_eq, hrOut] at this
    exact ball_subset_closedBall this
  set T := cauchyTransform χf
  have hT : IsWeakDbarSol univ T χf := isWeakDbarSol_cauchyTransform hχf.continuous hχfc
  have hD : IsWeakDbarSol (ball z₀ (1 / 2)) (u - T) 0 := by
    refine ((hsol.sub hT).mono (subset_univ _)).congr isOpen_ball fun z hz ↦ ?_
    have : χ z = 1 := χ.one_of_mem_closedBall (by rw [hrIn]; exact ball_subset_closedBall hz)
    simp [hχfdef, this]
  obtain ⟨H, hH, hHae⟩ := hD.exists_holomorphic isOpen_ball
  have hHae' : ∀ᵐ z, z ∈ ball z₀ (1 / 2) → (u - T) z = H z :=
    (ae_restrict_iff' measurableSet_ball).1 hHae
  filter_upwards [hHae'] with z hzH hz Sz hSz
  have hz2 : z ∈ ball z₀ (1 / 2) := ball_subset_ball (by norm_num) hz
  have hzH' := hzH hz2
  set M := B * Real.exp (Sz / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨hcb, hbz, hbz1, hbz3⟩ := tf_ball_subsets hz
  -- bounds for `f`, `χ f` and `T`
  have hfle : ∀ ζ ∈ ball z 1, ‖f ζ‖ ≤ M := by
    have hoff : ∀ ζ ∈ ball z 1, ζ ∉ S → ‖f ζ‖ ≤ M := fun ζ hζ hζS ↦
      (tf_le_mul_exp_of_mul_exp_le (hfB ζ)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [hSz ζ hζ hζS])) hB0)
    intro ζ hζ
    -- the poles are limits of points where the bound holds
    have hd : ζ ∈ closure ((S : Set ℂ)ᶜ) := S.finite_toSet.countable.dense_compl ℝ ζ
    have hcl : ζ ∈ closure (ball z 1 ∩ (S : Set ℂ)ᶜ) := isOpen_ball.inter_closure ⟨hζ, hd⟩
    have hsub : ball z 1 ∩ (S : Set ℂ)ᶜ ⊆ {w | ‖f w‖ ≤ M} := fun w hw ↦ hoff w hw.1 hw.2
    exact closure_minimal hsub (isClosed_le hf.continuous.norm continuous_const) hcl
  have hχfle : ∀ ζ, ‖χf ζ‖ ≤ M := by
    intro ζ
    by_cases hζ : ζ ∈ closedBall z₀ (3 / 4)
    · rw [hχfdef]; dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      calc χ ζ * ‖f ζ‖ ≤ 1 * ‖f ζ‖ :=
            mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hfle ζ (hcb hζ)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hζ (hχfs h)), norm_zero]; exact hM0
  have hTle : ∀ w ∈ closedBall z₀ (3 / 4), ‖T w‖ ≤ 3 * M := by
    intro w hw
    have := norm_cauchyTransform_le hχfle hχfs hw
    linarith
  -- mean value inequality for `H` on `B(z, 1/4)`
  have hmv := norm_sq_le_lintegral_ball (by norm_num : (0 : ℝ) < 1 / 4) (hH.mono hbz)
  have hHae2 : ∀ᵐ ζ ∂(volume.restrict (ball z (1 / 4))), (u - T) ζ = H ζ :=
    ae_restrict_of_ae_restrict_of_subset hbz hHae
  have hKB : 0 ≤ K * B ^ 2 := mul_nonneg hK0 (sq_nonneg B)
  -- the weight lowered to `min ψ Sz`, equal to `ψ` off the poles
  have hmin : ∫⁻ ζ in ball z (1 / 4), ENNReal.ofReal (‖u ζ‖ ^ 2 * Real.exp (-min (ψ ζ) Sz)) =
      ∫⁻ ζ in ball z (1 / 4), ENNReal.ofReal (‖u ζ‖ ^ 2 * Real.exp (-ψ ζ)) := by
    refine setLIntegral_congr_fun_ae measurableSet_ball ?_
    filter_upwards [S.finite_toSet.countable.ae_notMem volume] with ζ hζS hζ
    rw [min_eq_left (hSz ζ (ball_subset_ball (by norm_num) hζ) hζS)]
  have hint := tf_lintegral_H_le hHae2 (ψ := fun ζ ↦ min (ψ ζ) Sz) (fun ζ _ ↦ min_le_right _ _)
    (fun ζ hζ ↦ hTle ζ (hbz3 (hbz hζ))) (hmin.le.trans ((lintegral_mono_set hbz1).trans hK))
  -- from `ℝ≥0∞` to `ℝ`
  have hreal : Real.pi * (1 / 4) ^ 2 * ‖H z‖ ^ 2 ≤
      2 * Real.exp Sz * (K * B ^ 2) + 18 * M ^ 2 * (Real.pi * (1 / 4) ^ 2) := by
    have := hmv.trans hint
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) hKB) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) hKB)
        (by positivity))] at this
    exact this
  have hM2 : M ^ 2 = B ^ 2 * Real.exp Sz := by
    rw [hM, mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have hHz := tf_Hz_aux hM2 hreal
  have hTz : ‖T z‖ ^ 2 ≤ 9 * (B ^ 2 * Real.exp Sz) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hTle z (hbz3 hz2)) 2
    rw [← hM2]; nlinarith
  have e : u z = T z + H z := by rw [← hzH', Pi.sub_apply]; ring
  exact tf_pointwise_arith hK0 hB0 e hHz hTz

/-- **Theorem 4.2.** (Berndtsson), in one variable, for `ψ = ψ₀ + ∑_{s ∈ S} log |z - s|²` with
`ψ₀ ∈ C²(ℂ)`, `Δψ₀ ≥ δ > 0` and `S` finite, and for smooth data with compact support: there is `C`,
depending only on `δ`, such that the `L²(e^{-ψ})`-minimal solution `u` of `∂̄u = f` satisfies
`|u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}` a.e., with `ψ̃(z) = sup_{|ζ - z| < 1} ψ(ζ)`. The supremum is
over the `ζ` that are not poles, where `ψ = -∞`. -/
theorem theorem4_2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (ψ₀ : ℂ → ℝ) (S : Finset ℂ), ContDiff ℝ 2 ψ₀ → (∀ z, δ ≤ lap ψ₀ z) →
      ∀ (f u : ℂ → ℂ) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B) →
        IsCanonicalSol univ (logPoleWeight ψ₀ S) u f →
        ∀ᵐ z, ‖u z‖ * Real.exp (-(⨆ ζ : ↥(ball z 1 \ ↑S), logPoleWeight ψ₀ S ζ) / 2) ≤
          C * B := by
  refine ⟨Real.sqrt (54 + 64 * tfK1 δ / Real.pi),
    fun ψ₀ S hψ₀ hlap f u B hf hfc hfB hu ↦ ?_⟩
  refine tf_ae_of_forall_ball (r := 1 / 4) (by norm_num) fun z₀ ↦ ?_
  filter_upwards [pointwise_of_le hf hfc hfB hu.1 (tf_K1_nonneg hδ) z₀
    (tf_local_L2 hδ hψ₀ hlap hfB hu z₀)] with z hz hzb
  refine hz hzb _ fun ζ hζ hζS ↦ ?_
  refine le_ciSup (f := fun ζ : ↥(ball z 1 \ ↑S) ↦ logPoleWeight ψ₀ S ζ) ?_ ⟨ζ, hζ, hζS⟩
  obtain ⟨M, hM⟩ := tf_bddAbove_supBall hψ₀.continuous S z 1
  exact ⟨M, by rintro _ ⟨⟨w, hw, -⟩, rfl⟩; exact hM ⟨⟨w, hw⟩, rfl⟩⟩

end Tesi.Chapter3
