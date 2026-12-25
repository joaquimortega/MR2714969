/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Theorem3
import BerndtssonOrtegaCerda.Disc.Theorem4Aux

/-!
# M19 — Theorem 4: averaged conditions in the disc

See `blueprint/M19_Theorem4.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Invariant convolution with a (smooth) radial kernel. -/
def invConv (f : ℂ → ℝ) (K : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ in 𝔻, K (mobius z ζ) * f ζ * invDensity ζ
theorem isDiskSampling_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskSampling φ' Γ) : IsDiskSampling φ Γ := by
  obtain ⟨A, B, hA, hAB⟩ := h
  have hK' : ∀ z ∈ 𝔻, |φ' z - φ z| ≤ K := fun z hz ↦ by rw [abs_sub_comm]; exact hK z hz
  refine ⟨A * (Real.exp (-(2 * K))).toNNReal, B * (Real.exp (2 * K)).toNNReal,
    mul_pos hA (Real.toNNReal_pos.mpr (Real.exp_pos _)), fun g hg ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hAB g (t4_memBergman_of_abs_sub_le hK' hg)
  have e1 := t4_bergmanNormSq_le hK g
  have e2 := t4_bergmanNormSq_le hK' g
  have s1 := t4_diskSeqNormSq_le hK Γ g
  have s2 := t4_diskSeqNormSq_le hK' Γ g
  set eK := ENNReal.ofReal (Real.exp K)
  have hprod : ∀ a : ℝ, ENNReal.ofReal (Real.exp a) * eK * eK =
      ENNReal.ofReal (Real.exp (a + 2 * K)) := by
    intro a
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  change (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * K))) * bergmanNormSq φ g ≤
      diskSeqNormSq φ Γ g ∧
    diskSeqNormSq φ Γ g ≤ (B : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * K)) * bergmanNormSq φ g
  constructor
  · calc (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * K))) * bergmanNormSq φ g
        ≤ (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * K))) * (eK * bergmanNormSq φ' g) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-(2 * K))) * eK * (A * bergmanNormSq φ' g) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * K))) * eK * diskSeqNormSq φ' Γ g := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * K))) * eK * (eK * diskSeqNormSq φ Γ g) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(2 * K))) * eK * eK * diskSeqNormSq φ Γ g := by ring
      _ = diskSeqNormSq φ Γ g := by
          rw [hprod, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · calc diskSeqNormSq φ Γ g ≤ eK * diskSeqNormSq φ' Γ g := s1
      _ ≤ eK * (B * bergmanNormSq φ' g) := by gcongr
      _ ≤ eK * (B * (eK * bergmanNormSq φ g)) := by gcongr
      _ = B * (ENNReal.ofReal (Real.exp 0) * eK * eK) * bergmanNormSq φ g := by
          rw [Real.exp_zero, ENNReal.ofReal_one]; ring
      _ = B * ENNReal.ofReal (Real.exp (2 * K)) * bergmanNormSq φ g := by
          rw [hprod, zero_add]
theorem isDiskInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskInterpolating φ' Γ) :
    IsDiskInterpolating φ Γ := by
  intro c hc
  have hK' : ∀ z ∈ 𝔻, |φ' z - φ z| ≤ K := fun z hz ↦ by rw [abs_sub_comm]; exact hK z hz
  obtain ⟨g, hg, hgc⟩ := h c ((t4_diskSeqNormSq_le hK' Γ c).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc))
  exact ⟨g, t4_memBergman_of_abs_sub_le hK hg, hgc⟩
/-- **Theorem 4(a).** -/
theorem theorem4a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThinAvg φ Γ) : IsDiskInterpolating φ Γ := by
  obtain ⟨r, hr, hr1, δ, hδ, hthin⟩ := ht
  obtain ⟨φ', hφ', ⟨C, hC⟩, hclose⟩ := t4_smoothed_weight hφ hr hr1 hδ
  have hthin' : IsDiskThin φ' Γ := by
    refine ⟨r, hr, hr1, δ / 2, by positivity, fun z hz ↦ ?_⟩
    have h := hclose z hz
    change |invLap φ' z - invConvXi (invLap φ) r z| ≤ δ / 2 at h
    exact (hthin z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).1]))
  exact isDiskInterpolating_of_abs_sub_le hC (theorem3a φ' hφ' Γ hΓ hthin')
/-- **Theorem 4(b).** -/
theorem theorem4b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDenseAvg φ Γ) : IsDiskSampling φ Γ := by
  obtain ⟨r, hr, hr1, δ, hδ, hdense⟩ := hd
  obtain ⟨φ', hφ', ⟨C, hC⟩, hclose⟩ := t4_smoothed_weight hφ hr hr1 hδ
  have hdense' : IsDiskDense φ' Γ := by
    refine ⟨r, hr, hr1, δ / 2, by positivity, fun z hz ↦ ?_⟩
    have h := hclose z hz
    change |invLap φ' z - invConvXi (invLap φ) r z| ≤ δ / 2 at h
    exact (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2])).trans_lt (hdense z hz)
  exact isDiskSampling_of_abs_sub_le hC (theorem3b φ' hφ' Γ hΓ hdense')

end BOC
