/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Uniform.Theorem6Aux
import BerndtssonOrtegaCerda.Disc.Theorem3Interp
import BerndtssonOrtegaCerda.Disc.Theorem4

/-!
# M20(b) — Theorem 6: interpolation for `BF_φ(𝔻)`, conditional on Theorem G

See `blueprint/M20_Uniform.md`, §4.  Uses the corrected definition `IsDiskBFInterpolating`
(NOTEBOOK N-20).
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Bounded perturbations of the weight on `𝔻` preserve interpolation for `BF_φ(𝔻)`. -/
theorem isDiskBFInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ} (hΓ : Γ ⊆ 𝔻)
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskBFInterpolating φ' Γ) :
    IsDiskBFInterpolating φ Γ := by
  rintro c ⟨C, hC⟩
  have hexp : ∀ {ψ ψ' : ℂ → ℝ}, (∀ z ∈ 𝔻, |ψ z - ψ' z| ≤ K) → ∀ z ∈ 𝔻,
      Real.exp (-ψ' z) ≤ Real.exp (-ψ z) * Real.exp K := by
    intro ψ ψ' h z hz
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h z hz)).2])
  have hK' : ∀ z ∈ 𝔻, |φ' z - φ z| ≤ K := fun z hz ↦ by rw [abs_sub_comm]; exact hK z hz
  obtain ⟨f, ⟨hfd, C', hC'⟩, hfc⟩ := h c ⟨max C 0 * Real.exp K, fun z hz ↦ by
    calc ‖c z‖ ^ 2 * Real.exp (-φ' z) ≤ ‖c z‖ ^ 2 * (Real.exp (-φ z) * Real.exp K) := by
          gcongr; exact hexp hK z (hΓ hz)
      _ = (‖c z‖ ^ 2 * Real.exp (-φ z)) * Real.exp K := by ring
      _ ≤ max C 0 * Real.exp K := by gcongr; exact (hC z hz).trans (le_max_left _ _)⟩
  refine ⟨f, ⟨hfd, max C' 0 * Real.exp K, fun z hz ↦ ?_⟩, hfc⟩
  calc ‖f z‖ ^ 2 * Real.exp (-φ z) ≤ ‖f z‖ ^ 2 * (Real.exp (-φ' z) * Real.exp K) := by
        gcongr; exact hexp hK' z hz
    _ = (‖f z‖ ^ 2 * Real.exp (-φ' z)) * Real.exp K := by ring
    _ ≤ max C' 0 * Real.exp K := by gcongr; exact (hC' z hz).trans (le_max_left _ _)

/-- **Theorem 6** (conditional on Theorem G of [Be2]): a separated sequence in the disc satisfying
the hypothesis of Theorem 4(a) is interpolating for `BF_φ(𝔻)`. -/
theorem theorem6_of_theoremG (hG : TheoremG) (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ := by
  classical
  -- Step 0: smoothing (Theorem 4) and extension by `0` off `𝔻` (measurability)
  obtain ⟨r, hr, hr1, δ, hδ, hthin⟩ := ht
  obtain ⟨φ', hφ', ⟨C, hC⟩, hclose⟩ := t4_smoothed_weight hφ hr hr1 hδ
  have hthin' : IsDiskThin φ' Γ := by
    refine ⟨r, hr, hr1, δ / 2, by positivity, fun z hz ↦ ?_⟩
    have h := hclose z hz
    change |invLap φ' z - invConvXi (invLap φ) r z| ≤ δ / 2 at h
    exact (hthin z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).1]))
  set φ'' : ℂ → ℝ := 𝔻.piecewise φ' 0
  have heq : ∀ z ∈ 𝔻, φ'' z = φ' z := fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz
  have hlap : ∀ z ∈ 𝔻, lap φ'' z = lap φ' z := fun z hz ↦
    lap_congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)
  have hinv : ∀ z ∈ 𝔻, invLap φ'' z = invLap φ' z := fun z hz ↦ by
    unfold invLap; rw [hlap z hz]
  have hφ'' : GoodDiskWeight φ'' := by
    obtain ⟨M, hM⟩ := hφ'.invLap_bdd
    exact ⟨hφ'.contDiffOn.congr heq, fun z hz ↦ (hlap z hz) ▸ hφ'.lap_nonneg z hz,
      ⟨M, fun z hz ↦ (hinv z hz) ▸ hM z hz⟩⟩
  have hm : Measurable φ'' :=
    ContinuousOn.measurable_piecewise hφ'.contDiffOn.continuousOn continuousOn_const
      measurableSet_ball
  have hthin'' : IsDiskThin φ'' Γ := by
    obtain ⟨r', hr', hr1', δ', hδ', h⟩ := hthin'
    exact ⟨r', hr', hr1', δ', hδ', fun z hz ↦ by rw [hinv z hz]; exact h z hz⟩
  exact isDiskBFInterpolating_of_abs_sub_le hΓ.1 (fun z hz ↦ by rw [heq z hz]; exact hC z hz)
    (t6_isDiskBFInterpolating_of_thin hG hφ'' hm hΓ hthin'')

end BOC
