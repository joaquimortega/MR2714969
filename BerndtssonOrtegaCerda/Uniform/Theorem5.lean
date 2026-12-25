/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Averaged
import BerndtssonOrtegaCerda.Uniform.Theorem5Aux

/-!
# M20(a) — Theorem 5: interpolation for `BF_φ`, conditional on Theorem F

See `blueprint/M20_Uniform.md`, §3.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Bounded perturbations of the weight preserve interpolation for `BF_φ`. -/
theorem isBFInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsBFInterpolating φ' Γ) : IsBFInterpolating φ Γ := by
  intro c ⟨C, hC⟩
  have hK' : ∀ z, |φ' z - φ z| ≤ K := fun z ↦ by rw [abs_sub_comm]; exact hK z
  obtain ⟨f, ⟨hfd, C', hC'⟩, hfc⟩ := h c ⟨Real.exp K * C, fun z hz ↦ by
    calc ‖c z‖ ^ 2 * Real.exp (-φ' z) ≤ ‖c z‖ ^ 2 * (Real.exp K * Real.exp (-φ z)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_of_abs_sub_le (hK' z)) (by positivity)
      _ = Real.exp K * (‖c z‖ ^ 2 * Real.exp (-φ z)) := by ring
      _ ≤ Real.exp K * C := mul_le_mul_of_nonneg_left (hC z hz) (Real.exp_pos K).le⟩
  refine ⟨f, ⟨hfd, Real.exp K * C', fun z ↦ ?_⟩, hfc⟩
  calc ‖f z‖ ^ 2 * Real.exp (-φ z) ≤ ‖f z‖ ^ 2 * (Real.exp K * Real.exp (-φ' z)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_of_abs_sub_le (hK z)) (by positivity)
    _ = Real.exp K * (‖f z‖ ^ 2 * Real.exp (-φ' z)) := by ring
    _ ≤ Real.exp K * C' := mul_le_mul_of_nonneg_left (hC' z) (Real.exp_pos K).le

/-- Theorem 5 under the pointwise thinness hypothesis (Steps 1–3 of the blueprint). -/
theorem t5_of_isThin (hF : TheoremF) (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ)
    (hΓ : IsSeparated Γ) (ht : IsThin φ Γ) : IsBFInterpolating φ Γ := by
  intro c ⟨C₀, hC₀⟩
  have hc : ∀ w ∈ Γ, ‖c w‖ * Real.exp (-φ w / 2) ≤ Real.sqrt (max C₀ 0) := fun w hw ↦
    t5_le_sqrt_of_sq_le (norm_nonneg _) ((hC₀ w hw).trans (le_max_left _ _))
  obtain ⟨C, hC⟩ := t5_exists_finite hF hφ hΓ ht (Real.sqrt_nonneg _) hc
  -- Step 3: a normal-family cluster point of `S ↦ H_S` along `atTop` on `Finset Γ`.
  have hsub : ∀ S : Finset Γ, (↑(S.map (Function.Embedding.subtype _)) : Set ℂ) ⊆ Γ := by
    intro S z hz
    rw [Finset.mem_coe, Finset.mem_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact x.2
  choose H hHd hHc hHb using fun S : Finset Γ ↦ hC _ (hsub S)
  obtain ⟨H₀, hH₀d, hH₀b, hH₀cl⟩ := exists_holomorphic_clusterPt
    (l := (atTop : Filter (Finset Γ))) isOpen_univ (F := H)
    (fun S ↦ (hHd S).differentiableOn) (M := fun z ↦ C * Real.exp (φ z / 2))
    (continuous_const.mul (hφ.contDiff.continuous.div_const 2).rexp).continuousOn
    (fun S z _ ↦ t5_le_mul_exp_of_mul_exp_le (hHb S z))
  refine ⟨H₀, ⟨differentiableOn_univ.1 hH₀d, C ^ 2, fun z ↦
    t5_sq_mul_exp_le (norm_nonneg _) (hH₀b z (mem_univ z))⟩, fun w hw ↦ ?_⟩
  have hev : ∀ᶠ S in (atTop : Filter (Finset Γ)), H S w = c w := by
    filter_upwards [eventually_ge_atTop {⟨w, hw⟩}] with S hS
    exact hHc S w (Finset.mem_map.2 ⟨⟨w, hw⟩, hS (Finset.mem_singleton_self _), rfl⟩)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨S, h1, h2⟩ := ((hH₀cl w (mem_univ w) ε hε).and_eventually hev).exists
  rw [h2] at h1
  rw [dist_eq_norm, norm_sub_rev]
  exact h1.le

/-- **Theorem 5** (conditional on Theorem F of [Be3]): a uniformly separated sequence satisfying
the hypothesis of Theorem 2(a) is interpolating for `BF_φ`. -/
theorem theorem5_of_theoremF (hF : TheoremF) (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ)
    (hΓ : IsSeparated Γ) (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ := by
  obtain ⟨r, hr, δ, hδ, hthin⟩ := ht
  obtain ⟨M, hM⟩ := abs_lap_le_of_goodWeight hφ
  have hthin' : IsThin (phiAvg φ r) Γ :=
    ⟨r, hr, δ, hδ, fun z ↦ by rw [lap_phiAvg hφ.contDiff r]; exact hthin z⟩
  exact isBFInterpolating_of_abs_sub_le (K := 128 * M * r ^ 2)
    (fun z ↦ by rw [abs_sub_comm]; exact abs_phiAvg_sub_le hφ.contDiff hM hr z)
    (t5_of_isThin hF (phiAvg φ r) (goodWeight_phiAvg hφ hr) Γ hΓ hthin')

end BOC
