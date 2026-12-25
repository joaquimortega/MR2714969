/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Sufficiency.SamplingAux
import BeurlingDensity.Sufficiency.GaussianFactorAux

/-!
# M12 auxiliary: the sampling lower bound from `(⋆)`

Given the pointwise inequality `(⋆)` over a countable `Γ' ⊆ Γ` and the Gaussian sum bound
`(12.3)`, we obtain `‖f‖_{φ,p} ≤ C ‖f|Γ‖_{φ,p}` for `1 ≤ p < ∞` and `p = ∞`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Monotonicity of the `ℓ^p` sum in the index set (for `p < ∞`). -/
lemma tsum_seq_le_of_subset {φ : ℂ → ℝ} {Γ Γ' : Set ℂ} (hsub : Γ' ⊆ Γ) (f : ℂ → ℂ) (q : ℝ) :
    ∑' γ : Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ q ≤
      ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ q :=
  tsum_comp_le_tsum_of_injective (Set.inclusion_injective hsub)
    (fun γ : Γ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ q)

/-- Lower sampling bound for `p = ∞` from `(⋆)` and `(12.3)`. -/
theorem lower_bound_top {φ : ℂ → ℝ} {Γ Γ' : Set ℂ} (hsub : Γ' ⊆ Γ) {ε K S₀ : ℝ}
    (hK : 0 < K) (hS : 0 < S₀)
    (hstar : ∀ f : ℂ → ℂ, MemFock φ ∞ f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal K * (∑' γ : Γ',
        (ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) *
          ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hsum : ∀ z : ℂ, ∑' γ : Γ', ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal S₀) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, MemFock φ ∞ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f := by
  have hCr : 0 < K * S₀ ^ (1 / 2 : ℝ) := by positivity
  refine ⟨(K * S₀ ^ (1 / 2 : ℝ)).toNNReal, Real.toNNReal_pos.2 hCr, fun f hf ↦ ?_⟩
  simp only [fockNorm, seqNorm, ↓reduceIte]
  refine iSup_le fun z ↦ (sup_bound (hstar f hf) hsum z).trans ?_
  have h1 : (⨆ γ : Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) ≤
      ⨆ γ ∈ Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) :=
    iSup_le fun γ ↦ le_iSup₂_of_le (γ : ℂ) (hsub γ.2) le_rfl
  have h2 : ((K * S₀ ^ (1 / 2 : ℝ)).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal K * ENNReal.ofReal S₀ ^ (1 / 2 : ℝ) := by
    change ENNReal.ofReal (K * S₀ ^ (1 / 2 : ℝ)) = _
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_rpow_of_pos hS]
  rw [h2]
  gcongr

/-- Lower sampling bound for `1 ≤ p < ∞` from `(⋆)` and `(12.3)`. -/
theorem lower_bound_fin {φ : ℂ → ℝ} (hφ : Continuous φ) {Γ Γ' : Set ℂ} [Countable Γ']
    (hsub : Γ' ⊆ Γ) {ε K S₀ : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hstar : ∀ f : ℂ → ℂ, MemFock φ p f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal K * (∑' γ : Γ',
        (ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) *
          ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hsum : ∀ z : ℂ, ∑' γ : Γ', ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal S₀) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → fockNorm φ p f ≤ C * seqNorm φ p Γ f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp' hp
  obtain ⟨c, hc, hkey⟩ : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ f : ℂ → ℂ, MemFock φ p f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p.toReal ≤
        c * ∑' γ : Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal := by
    rcases le_or_gt 2 p.toReal with h2 | h2
    · refine ⟨ENNReal.ofReal K ^ p.toReal * ENNReal.ofReal S₀ ^ (p.toReal / 2 - 1) *
        ENNReal.ofReal (Real.pi / (ε * 2)), ?_, fun f hf ↦ ?_⟩
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
          ENNReal.ofReal_ne_top
      · rw [mul_assoc]
        exact lintegral_bound_ge_two hε h2 (hstar f hf) hsum
    · refine ⟨ENNReal.ofReal K ^ p.toReal * ENNReal.ofReal (Real.pi / (ε * p.toReal)), ?_,
        fun f hf ↦ ?_⟩
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      · rw [mul_assoc]
        exact lintegral_bound_lt_two hε hq h2.le (hstar f hf)
  refine ⟨(c ^ (1 / p.toReal)).toNNReal, fun f hf ↦ ?_⟩
  have hq0 : 0 < 1 / p.toReal := by positivity
  rw [fockNorm_eq_lintegral hφ hf.1.continuous hp0 hp']
  simp only [seqNorm, hp', ↓reduceIte]
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hq0.le hc)]
  calc _ ≤ (c * ∑' γ : Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (hkey f hf) hq0.le
    _ = c ^ (1 / p.toReal) *
        (∑' γ : Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le
    _ ≤ _ := by
        gcongr
        exact tsum_seq_le_of_subset hsub f _

end BD
