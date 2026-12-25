/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary
import BeurlingDensity.InterpStability
import BeurlingDensity.InterpNecessity.ConvolutionAux
import BeurlingDensity.InterpNecessity.JensenAux
import BeurlingDensity.InterpNecessity.TestFunctionAux

/-!
# M10 — Strict necessary conditions for interpolation (Section 6, Theorem 2 necessity)

Applies Jensen's formula (`AnalyticOnNhd.circleAverage_log_norm`), the Riesz–Jensen formula (M01),
and the repaired perturbation/extension lemmas (M09) to establish inequality (6.1) (with fixed `δ`
independent of `ε, R` and the missing `+ log R` restored, NOTEBOOK N-19, N-21), followed by
convolution with a large disc (with `τ > 4 M`, NOTEBOOK N-21) to prove `D^+_φ(Γ) < 2/π` for all
`1 ≤ p ≤ ∞`.

See `blueprint/M10_InterpNecessity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Inequality (6.1) (pp. 262–263, repaired, NOTEBOOK N-19 & N-21):** For an interpolating
sequence `Γ` in `𝓕^p_φ` (`1 ≤ p ≤ ∞`), there exist fixed `δ > 0` and `K > 0` such that for all
`R ≥ 4`, `0 < ε ≤ 1/2`, and `z ∈ ℂ`,
`∫₂ᴿ (n(z, s) / s) ds ≤ (1 - δ/R) (2/π) ∫₀ᴿ ((μ(D(z, s)) + ε π s²) / s) ds + K log(1/ε) + log R`. -/
theorem jensen_density_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
      ∀ (R ε : ℝ), 4 ≤ R → 0 < ε → ε ≤ 1 / 2 → ∀ z : ℂ,
        ∫ s in Ioo 2 R, ((Γ ∩ ball z s).ncard : ℝ) / s ≤
          (1 - δ / R) * (2 / Real.pi) *
            (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s) +
          K * Real.log (1 / ε) + Real.log R := by
  obtain ⟨δ, Cs, hδ, hδ1, hCs, htest⟩ := exists_test_function hφ hp hI
  obtain ⟨C₁, hC₁, hpt⟩ := exists_pointwise_const hφ hp
  set K : ℝ := 1 / 2 + max 0 (Real.log (C₁ * Cs)) / Real.log 2 with hKdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 : 0 < K := by positivity
  refine ⟨δ, K, hδ, hδ1, hK0, fun R ε hR hε hε2 z ↦ ?_⟩
  obtain ⟨f, hf, hfz, hfn, hcnt⟩ := htest z ε hε hε2
  have hbd : ∀ w, ‖f w‖ ≤ C₁ * Cs * ε ^ (-(1 / 2 : ℝ)) *
      Real.exp (φ w + ε * ‖w - z‖ ^ 2) := fun w ↦ by
    refine (hpt z ε hε (by linarith) f hf w).trans ?_
    rw [mul_assoc C₁ Cs]
    gcongr
  have hL : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log two_pos (by
    rw [le_div_iff₀ hε]; linarith)
  have hKL : Real.log (C₁ * Cs * ε ^ (-(1 / 2 : ℝ))) ≤ K * Real.log (1 / ε) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hε]
    have hLe : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have h1 : Real.log (C₁ * Cs) ≤
        max 0 (Real.log (C₁ * Cs)) / Real.log 2 * Real.log (1 / ε) :=
      calc Real.log (C₁ * Cs) ≤ max 0 (Real.log (C₁ * Cs)) := le_max_right _ _
        _ = max 0 (Real.log (C₁ * Cs)) / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ _ := by gcongr
    rw [hKdef, add_mul]
    linarith
  exact jensen_bound_of_test_function hφ hR hδ hδ1 (by positivity) hf.1 hfz hbd hcnt hKL
    (mul_nonneg hK0.le (hlog2.le.trans hL))

/-- **Theorem 2, necessity (pp. 249, 259–264):** If `Γ` is interpolating for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `Γ` is uniformly separated and `D^+_φ(Γ) < 2/π`. -/
theorem theorem2_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ ∧ upperDensity μ Γ < criticalDensity := by
  have hsep := prop3 hφ hp hI
  refine ⟨hsep, ?_⟩
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  have : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_of_le hφ.measure_le
  obtain ⟨δ, K, hδ, -, hK, hJ⟩ := jensen_density_bound hφ hp hI
  obtain ⟨r₀, hr₀, hτ⟩ := exists_large_tau (M := M) hδ hφ.hm hK
  exact upperDensity_lt_of_pointwise hM hφ.measure_le hsep (r₀ := r₀) (by linarith) hτ
    fun w ↦ pointwise_of_jensen hφ.hm hM.le hφ.measure_le hφ.measure_ge hδ hJ hr₀ w

end BD
