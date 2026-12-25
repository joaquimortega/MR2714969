/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.Smoothing
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Sampling
import BerndtssonOrtegaCerda.Uniform.Theorem5Unconditional

/-!
# Interpolation and sampling in the plane (chapter 3, Theorems 2.3, 2.4 and 4.1)

The theorems for bounded weights follow from those of MR1340337 (for `C²` weights), applied to a
mollification of the weight.

## Implementation notes

* CLARIFICATION: "`φ` subharmonic with bounded Laplacian" is `IsBoundedWeight φ g`; the thin and
  dense conditions of Theorem 2.3 are asked almost everywhere.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Tesi.Interpolation

variable {φ g : ℂ → ℝ} {Γ : Set ℂ} {α p : ℝ}

lemma fockPow_two (φ : ℂ → ℝ) (f : ℂ → ℂ) : fockPow 2 φ f = BOC.fockNormSq φ f := by
  simp only [fockPow, BOC.fockNormSq, Real.rpow_two]

lemma seqPow_two (φ : ℂ → ℝ) (Γ : Set ℂ) (c : ℂ → ℂ) : seqPow 2 φ Γ c = BOC.seqNormSq φ Γ c := by
  simp only [seqPow, BOC.seqNormSq, Real.rpow_two]

lemma isInterpolating_two_iff : IsInterpolating 2 φ Γ ↔ BOC.IsInterpolating φ Γ := by
  simp only [IsInterpolating, BOC.IsInterpolating, MemFock, BOC.MemFock, fockPow_two, seqPow_two]

lemma isSampling_two_iff : IsSampling 2 φ Γ ↔ BOC.IsSampling φ Γ := by
  simp only [IsSampling, BOC.IsSampling, MemFock, BOC.MemFock, fockPow_two, seqPow_two]

/-- **Theorem 2.3**, interpolation. -/
theorem theorem2_3a (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsThin g Γ) :
    IsInterpolating 2 φ Γ := by
  obtain ⟨φ', K, hw, hK, ht⟩ := exists_smooth_thin hφ h
  exact isInterpolating_two_iff.2
    (BOC.isInterpolating_of_abs_sub_le hK (BOC.theorem1a φ' hw Γ hΓ ht))

/-- **Theorem 2.3**, sampling. -/
theorem theorem2_3b (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsDenseFor g Γ) :
    IsSampling 2 φ Γ := by
  obtain ⟨φ', K, hw, hK, ht⟩ := exists_smooth_dense hφ h
  exact isSampling_two_iff.2 (BOC.isSampling_of_abs_sub_le hK (BOC.theorem1b φ' hw Γ hΓ ht))

/-- **Theorem 2.4 a)**. -/
theorem theorem2_4a (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsThinAvg g Γ) :
    IsInterpolating 2 φ Γ := by
  obtain ⟨φ', K, hw, hK, ht⟩ := exists_smooth_thinAvg hφ h
  exact isInterpolating_two_iff.2
    (BOC.isInterpolating_of_abs_sub_le hK (BOC.theorem2a φ' hw Γ hΓ ht))

/-- **Theorem 2.4 b)**. -/
theorem theorem2_4b (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsDenseAvg g Γ) :
    IsSampling 2 φ Γ := by
  obtain ⟨φ', K, hw, hK, ht⟩ := exists_smooth_denseAvg hφ h
  exact isSampling_two_iff.2 (BOC.isSampling_of_abs_sub_le hK (BOC.theorem2b φ' hw Γ hΓ ht))

/-- **Theorem 4.1**: interpolation in `BF_φ`, with the norm `sup |f|² e^{-φ}`. -/
theorem theorem4_1 (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsThinAvg g Γ) :
    BOC.IsBFInterpolating φ Γ := by
  obtain ⟨φ', K, hw, hK, ht⟩ := exists_smooth_thinAvg hφ h
  exact BOC.isBFInterpolating_of_abs_sub_le hK (BOC.theorem5 φ' hw Γ hΓ ht)

end Tesi.Interpolation
