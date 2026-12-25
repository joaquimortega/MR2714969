/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.InterpStability.CommonAux

/-!
# Interpolation stability: auxiliary results for the proof of Lemma 7

Building blocks of the proof of `lemma7`: the exponential factor shifting the weight
`φ + ε|z|²` to `φ + ε|z - γ|²`, the extension of data on `Γ` by the linear interpolation
operator of Lemma 5, and the final ENNReal bookkeeping for the correction at the new point `γ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Multiplying by an entire factor `E` with `‖E‖ = e^{ψ - ψ̃}` identifies the norms for the
weights `ψ` and `ψ̃`. -/
lemma fockNorm_mul_exp_shift {ψ ψ_tilde : ℂ → ℝ} {E : ℂ → ℂ}
    (hE_cont : Continuous E) (hψc : Continuous ψ) (hψtc : Continuous ψ_tilde)
    (hE_norm : ∀ z : ℂ, ‖E z‖ = Real.exp (ψ z - ψ_tilde z))
    (p : ℝ≥0∞) {F : ℂ → ℂ} (hF : Continuous F) :
    fockNorm ψ p (fun z ↦ E z * F z) = fockNorm ψ_tilde p F := by
  have hpt0 : ∀ z : ℂ, ‖E z * F z‖ * Real.exp (-ψ z) = ‖F z‖ * Real.exp (-ψ_tilde z) := by
    intro z
    rw [norm_mul, hE_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  by_cases hp' : p = ∞
  · simp only [fockNorm, hp', ↓reduceIte, hpt0]
  · simp only [fockNorm, hp', ↓reduceIte]
    have hnorm_eq : ∀ z : ℂ,
        ‖E z * F z * (Real.exp (-ψ z) : ℂ)‖ = ‖F z * (Real.exp (-ψ_tilde z) : ℂ)‖ := fun z ↦ by
      calc ‖E z * F z * (Real.exp (-ψ z) : ℂ)‖
          = ‖E z * F z‖ * Real.exp (-ψ z) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ = ‖F z‖ * Real.exp (-ψ_tilde z) := hpt0 z
        _ = ‖F z * (Real.exp (-ψ_tilde z) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine eLpNorm_congr_eNorm_ae
      (((hE_cont.mul hF).mul (Complex.continuous_ofReal.comp hψc.neg.rexp)).aestronglyMeasurable)
      ((hF.mul (Complex.continuous_ofReal.comp hψtc.neg.rexp)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [← ofReal_norm, ← ofReal_norm, hnorm_eq z])


/-- The entire factor `e^{ε(-2 γ̄ z + |γ|²)}` shifting the weight `φ + ε|z|²` to
`φ + ε|z - γ|²`. -/
def shiftFactor (ε : ℝ) (γ : ℂ) : ℂ → ℂ := fun z ↦
  Complex.exp ((ε : ℂ) * (-2 * conj γ * z + ((‖γ‖ ^ 2 : ℝ) : ℂ)))

/-- `shiftFactor` is entire. -/
lemma differentiable_shiftFactor (ε : ℝ) (γ : ℂ) : Differentiable ℂ (shiftFactor ε γ) :=
  (((differentiable_id.const_mul (-2 * conj γ)).add_const _).const_mul _).cexp

/-- `shiftFactor` has the modulus `e^{ψ - ψ̃}` for `ψ = φ + ε|z - γ|²`, `ψ̃ = φ + ε|z|²`. -/
lemma norm_shiftFactor (φ : ℂ → ℝ) (ε : ℝ) (γ z : ℂ) :
    ‖shiftFactor ε γ z‖ =
      Real.exp ((φ z + ε * ‖z - γ‖ ^ 2) - (φ z + ε * ‖z‖ ^ 2)) := by
  unfold shiftFactor
  rw [Complex.norm_exp]
  congr 1
  have hnorm : ‖z - γ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj γ * z).re + ‖γ‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re,
      conj_re, conj_im, neg_mul, sub_neg_eq_add]
    ring
  have hre_E : ((ε : ℂ) * (-2 * conj γ * z + ((‖γ‖ ^ 2 : ℝ) : ℂ))).re =
      ε * (-2 * (conj γ * z).re + ‖γ‖ ^ 2) := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, ofReal_re, mul_assoc,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre_E, hnorm]
  ring

/-- Multiplying the data by `E⁻¹`, with `‖E⁻¹‖ = e^{ψ̃ - ψ}`, identifies the sequence norms. -/
lemma seqNorm_inv_mul_eq {ψ ψ_tilde : ℂ → ℝ} {E : ℂ → ℂ}
    (hE_inv_norm : ∀ z : ℂ, ‖(E z)⁻¹‖ = Real.exp (ψ_tilde z - ψ z)) (p : ℝ≥0∞) (Γ : Set ℂ)
    (a : ℂ → ℂ) : seqNorm ψ_tilde p Γ (fun z ↦ (E z)⁻¹ * a z) = seqNorm ψ p Γ a := by
  have hpt_eq : ∀ γ' : ℂ,
      ‖(E γ')⁻¹ * a γ'‖ * Real.exp (-ψ_tilde γ') = ‖a γ'‖ * Real.exp (-ψ γ') := fun γ' ↦ by
    rw [norm_mul, hE_inv_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  by_cases hp' : p = ∞
  · simp only [seqNorm, hp', ↓reduceIte]
    exact iSup_congr fun γ' ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal (hpt_eq γ')
  · simp only [seqNorm, hp', ↓reduceIte]
    exact congrArg (· ^ (1 / p.toReal))
      (tsum_congr fun γ' ↦ congrArg (· ^ p.toReal) (congrArg ENNReal.ofReal (hpt_eq γ')))

/-- Extension of data `a` on `insert γ Γ` to a function of `𝓕^p_{φ + ε|z - γ|²}` interpolating `a`
on `Γ`, obtained from the linear interpolation operator `L` for the weight `φ + ε|z|²`, with
control of its size at `γ`. -/
lemma exists_shifted_extension {φ : ℂ → ℝ} (hφc : Continuous φ) {ε : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (γ : ℂ) {T : ℝ≥0∞} (hT : T < ∞) {C₁ : ℝ}
    (hpt1 : ∀ F : ℂ → ℂ, MemFock (fun z ↦ φ z + ε * ‖z‖ ^ 2) p F → ∀ z : ℂ,
      ENNReal.ofReal (‖F z‖ * Real.exp (-(φ z + ε * ‖z‖ ^ 2))) ≤
        ENNReal.ofReal C₁ * fockNorm (fun z ↦ φ z + ε * ‖z‖ ^ 2) p F)
    {L : (ℂ → ℂ) → ℂ → ℂ}
    (hL : ∀ b : ℂ → ℂ, seqNorm (fun z ↦ φ z + ε * ‖z‖ ^ 2) p Γ b < ∞ →
      MemFock (fun z ↦ φ z + ε * ‖z‖ ^ 2) p (L b) ∧ (∀ γ' ∈ Γ, L b γ' = b γ') ∧
        fockNorm (fun z ↦ φ z + ε * ‖z‖ ^ 2) p (L b) ≤
          T * seqNorm (fun z ↦ φ z + ε * ‖z‖ ^ 2) p Γ b)
    (a : ℂ → ℂ) (ha : seqNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) a < ∞) :
    ∃ f₁ : ℂ → ℂ, MemFock (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f₁ ∧ (∀ γ' ∈ Γ, f₁ γ' = a γ') ∧
      fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f₁ ≤
        T * seqNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) a ∧
      ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) ≤
        ENNReal.ofReal C₁ * T * seqNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) a := by
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z - γ‖ ^ 2
  set ψ_tilde : ℂ → ℝ := fun z ↦ φ z + ε * ‖z‖ ^ 2
  have hψc : Continuous ψ := hφc.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hψtc : Continuous ψ_tilde := hφc.add (continuous_const.mul (continuous_norm.pow 2))
  set E : ℂ → ℂ := shiftFactor ε γ
  have hE_diff : Differentiable ℂ E := differentiable_shiftFactor ε γ
  have hE_ne : ∀ z : ℂ, E z ≠ 0 := fun z ↦ Complex.exp_ne_zero _
  have hE_norm : ∀ z : ℂ, ‖E z‖ = Real.exp (ψ z - ψ_tilde z) := norm_shiftFactor φ ε γ
  have hE_inv_norm : ∀ z : ℂ, ‖(E z)⁻¹‖ = Real.exp (ψ_tilde z - ψ z) := fun z ↦ by
    rw [norm_inv, hE_norm, ← Real.exp_neg, neg_sub]
  let b : ℂ → ℂ := fun z ↦ (E z)⁻¹ * a z
  have hb_eq : seqNorm ψ_tilde p Γ b ≤ seqNorm ψ p (insert γ Γ) a := by
    rw [seqNorm_inv_mul_eq hE_inv_norm]
    exact seqNorm_mono hp (subset_insert γ Γ) a
  obtain ⟨hF₁, hF₁_Γ, hF₁_norm⟩ := hL b (hb_eq.trans_lt ha)
  let F₁ : ℂ → ℂ := L b
  let f₁ : ℂ → ℂ := fun z ↦ E z * F₁ z
  have hf₁_norm : fockNorm ψ p f₁ ≤ T * seqNorm ψ p (insert γ Γ) a := by
    rw [show f₁ = fun z ↦ E z * F₁ z from rfl,
      fockNorm_mul_exp_shift hE_diff.continuous hψc hψtc hE_norm p hF₁.1.continuous]
    exact hF₁_norm.trans (mul_le_mul_of_nonneg_left hb_eq zero_le)
  refine ⟨f₁, ⟨hE_diff.mul hF₁.1, hf₁_norm.trans_lt (ENNReal.mul_lt_top hT ha)⟩,
    fun γ' hγ' ↦ ?_, hf₁_norm, ?_⟩
  · dsimp [f₁, F₁]
    rw [hF₁_Γ γ' hγ']
    dsimp [b]
    rw [← mul_assoc, mul_inv_cancel₀ (hE_ne γ'), one_mul]
  · have hψγ : ψ γ = φ γ := by simp [ψ]
    have heq : ‖f₁ γ‖ * Real.exp (-φ γ) = ‖F₁ γ‖ * Real.exp (-ψ_tilde γ) := by
      rw [← hψγ]
      dsimp [f₁]
      rw [norm_mul, hE_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      ring_nf
    rw [heq, mul_assoc]
    exact (hpt1 F₁ hF₁ γ).trans (mul_le_mul_of_nonneg_left
      (hF₁_norm.trans (mul_le_mul_of_nonneg_left hb_eq zero_le)) zero_le)

/-- Size of the correction coefficient `(a γ - f₁ γ) e^{-φ γ}` in terms of the sizes of `a γ`
and `f₁ γ`. -/
lemma ofReal_norm_correction_le {x : ℝ} {aγ f₁γ : ℂ} {S A : ℝ≥0∞}
    (haγ : ENNReal.ofReal (‖aγ‖ * Real.exp (-x)) ≤ S)
    (hf₁ : ENNReal.ofReal (‖f₁γ‖ * Real.exp (-x)) ≤ A * S) :
    ENNReal.ofReal ‖(aγ - f₁γ) * (Real.exp (-x) : ℂ)‖ ≤ (1 + A) * S := by
  have hc_norm : ‖(aγ - f₁γ) * (Real.exp (-x) : ℂ)‖ ≤
      ‖aγ‖ * Real.exp (-x) + ‖f₁γ‖ * Real.exp (-x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
  calc ENNReal.ofReal ‖(aγ - f₁γ) * (Real.exp (-x) : ℂ)‖
      ≤ ENNReal.ofReal (‖aγ‖ * Real.exp (-x) + ‖f₁γ‖ * Real.exp (-x)) :=
        ENNReal.ofReal_le_ofReal hc_norm
    _ = ENNReal.ofReal (‖aγ‖ * Real.exp (-x)) + ENNReal.ofReal (‖f₁γ‖ * Real.exp (-x)) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ 1 * S + A * S := by rw [one_mul]; exact add_le_add haγ hf₁
    _ = (1 + A) * S := by ring

/-- ENNReal bookkeeping for the constant in Lemma 7: the norm of `f₁ + c f₀` is bounded by
`K ε^{-3/2} ‖a‖`. -/
lemma correction_arith {K₅ K₇ : ℝ≥0} {C₁ ε : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {S X Y Z : ℝ≥0∞} (hX : X ≤ ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞) * S)
    (hY : Y ≤ (1 + ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞)) * S)
    (hZ : Z ≤ K₇ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) :
    X + Y * Z ≤ ((K₅ + (1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * S := by
  have h1_le_inv : (1 : ℝ≥0∞) ≤ ((Real.toNNReal ε)⁻¹ : ℝ≥0∞) := by
    rw [← ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne', ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_inv, Real.coe_toNNReal _ hε.le]
    exact ENNReal.one_le_ofReal.mpr (one_le_inv₀ hε |>.mpr hε1)
  have hε_inv_eq : ((Real.toNNReal ε)⁻¹ : ℝ≥0∞) = ENNReal.ofReal ε⁻¹ := by
    rw [← ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne', ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_inv, Real.coe_toNNReal _ hε.le]
  have hε_inv_le : ENNReal.ofReal ε⁻¹ ≤ ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
  have hε_mul : ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add hε]
    norm_num
  have hC₁_coe : ENNReal.ofReal C₁ = (Real.toNNReal C₁ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC₁.le]
  have hYZ : Y * Z ≤ ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) *
      ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * S := by
    calc Y * Z ≤ ((1 + ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞)) * S) *
            (K₇ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) := mul_le_mul hY hZ zero_le zero_le
      _ ≤ ((1 * ((Real.toNNReal ε)⁻¹ : ℝ≥0∞) +
              Real.toNNReal C₁ * K₅ * ((Real.toNNReal ε)⁻¹ : ℝ≥0∞)) * S) *
            (K₇ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) := by
          rw [hC₁_coe, ENNReal.coe_mul, ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne',
            ← mul_assoc (Real.toNNReal C₁ : ℝ≥0∞)]
          gcongr
          simpa using h1_le_inv
      _ = ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) *
            (ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) * S := by
          rw [hε_inv_eq]
          ring
      _ = ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) *
            S := by rw [hε_mul]
  have hX' : X ≤ (K₅ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * S := by
    refine hX.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne', hε_inv_eq]
    gcongr
  calc X + Y * Z ≤ (K₅ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * S +
        ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * S :=
        add_le_add hX' hYZ
    _ = _ := by push_cast; ring

end BD
