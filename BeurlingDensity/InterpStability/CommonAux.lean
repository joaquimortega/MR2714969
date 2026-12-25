/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs

/-!
# Interpolation stability: common weighted-space helpers

Basic facts about `seqNorm` and `interpConst` used throughout the proofs of
Lemmas 5, 6, 7 (`InterpStability.lean`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- If `interpConst φ p Γ < M₀`, every `a` of finite `ℓ^p`-norm on `Γ` has an interpolant
in `𝓕^p_φ` of norm at most `M₀ ‖a‖`. -/
lemma mem_interpConst_set_of_lt {φ : ℂ → ℝ} {p : ℝ≥0∞} {Γ : Set ℂ} {M₀ : ℝ≥0∞}
    (h : interpConst φ p Γ < M₀) (a : ℂ → ℂ) (ha : seqNorm φ p Γ a < ∞) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧ fockNorm φ p f ≤ M₀ * seqNorm φ p Γ a := by
  unfold interpConst at h
  obtain ⟨M₁, hM₁, hM₁_lt⟩ := sInf_lt_iff.mp h
  obtain ⟨f, hf, hfa, hfn⟩ := hM₁ a ha
  exact ⟨f, hf, hfa, hfn.trans (mul_le_mul_of_nonneg_right hM₁_lt.le zero_le)⟩

/-- A single weighted sample is bounded by the sequence norm. -/
lemma seqNorm_apply_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (a : ℂ → ℂ) {γ : ℂ} (hγ : γ ∈ Γ) :
    ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ≤ seqNorm φ p Γ a := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte]
    exact le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) γ hγ
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, ite_eq_right hp']
    have hle : ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal ≤
        ∑' x : Γ, ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) ^ p.toReal :=
      le_tsum (f := fun x : Γ ↦ ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) ^ p.toReal) ⟨γ, hγ⟩
    have hpow := ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hq.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow

/-- The sequence norm is monotone in the index set. -/
lemma seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ' Γ : Set ℂ}
    (hsub : Γ' ⊆ Γ) (a : ℂ → ℂ) : seqNorm φ p Γ' a ≤ seqNorm φ p Γ a := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte]
    exact iSup₂_le fun γ hγ ↦
      le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) γ (hsub hγ)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, ite_eq_right hp']
    exact ENNReal.rpow_le_rpow
      (tsum_mono_subtype (fun γ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal) hsub)
      (by positivity)

end BD
