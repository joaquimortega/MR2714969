/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Gaussian
import BeurlingDensity.Regularization

/-!
# M12 auxiliary: the Gaussian-factor trick

For `f ∈ 𝓕^p_φ`, `ψ = φ + ε|·|²` and `z ∈ ℂ`, the function
`g_z(w) = f(w) exp(2ε w z̄ - ε|z|²)` satisfies `|g_z(w)| e^{-ψ(w)} = |f(w)| e^{-φ(w)} e^{-ε|w-z|²}`.
If `Γ'` is sampling for `𝓕^2_ψ` this gives the pointwise inequality `(⋆)` of the paper (p. 249).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- The Gaussian-shifted function `g_z(w) = f(w) exp(2ε w z̄ - ε|z|²)`. -/
def gaussShift (ε : ℝ) (f : ℂ → ℂ) (z : ℂ) (w : ℂ) : ℂ :=
  f w * Complex.exp (((2 * ε : ℝ) : ℂ) * (w * conj z) - ((ε * ‖z‖ ^ 2 : ℝ) : ℂ))

lemma gaussShift_differentiable {ε : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Differentiable ℂ (gaussShift ε f z) := by
  unfold gaussShift
  fun_prop

/-- The key identity (12.2): `|g_z(w)| e^{-ψ(w)} = |f(w)| e^{-φ(w)} e^{-ε|w-z|²}`. -/
lemma gaussShift_norm_mul_exp (φ : ℂ → ℝ) (ε : ℝ) (f : ℂ → ℂ) (z w : ℂ) :
    ‖gaussShift ε f z w‖ * Real.exp (-(φ w + ε * ‖w‖ ^ 2)) =
      ‖f w‖ * Real.exp (-φ w) * Real.exp (-ε * ‖z - w‖ ^ 2) := by
  have hnorm : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (w * conj z).re + ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re,
      conj_re, conj_im]
    ring
  have hre : (((2 * ε : ℝ) : ℂ) * (w * conj z) - ((ε * ‖z‖ ^ 2 : ℝ) : ℂ)).re =
      2 * ε * (w * conj z).re - ε * ‖z‖ ^ 2 := by
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  unfold gaussShift
  rw [norm_mul, Complex.norm_exp, hre, hnorm]
  have : Real.exp (2 * ε * (w * conj z).re - ε * ‖z‖ ^ 2) * Real.exp (-(φ w + ε * ‖w‖ ^ 2)) =
      Real.exp (-φ w) * Real.exp (-ε * (‖z‖ ^ 2 - 2 * (w * conj z).re + ‖w‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = ‖f w‖ * (Real.exp (2 * ε * (w * conj z).re - ε * ‖z‖ ^ 2) *
        Real.exp (-(φ w + ε * ‖w‖ ^ 2))) := by ring
    _ = _ := by rw [this]; ring

lemma gaussShift_ofReal_eq (φ : ℂ → ℝ) (ε : ℝ) (f : ℂ → ℂ) (z w : ℂ) :
    ENNReal.ofReal (‖gaussShift ε f z w‖ * Real.exp (-(φ w + ε * ‖w‖ ^ 2))) =
      ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) * ENNReal.ofReal (Real.exp (-ε * ‖z - w‖ ^ 2)) := by
  rw [gaussShift_norm_mul_exp, ENNReal.ofReal_mul (by positivity)]

lemma enorm_mul_exp_eq (φ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- For continuous `f, φ` and `0 < p < ∞`, the Fock norm is the `L^p` integral norm. -/
lemma fockNorm_eq_lintegral {φ : ℂ → ℝ} {f : ℂ → ℂ} (hφ : Continuous φ) (hf : Continuous f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    fockNorm φ p f =
      (∫⁻ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p.toReal) ^ (1 / p.toReal) := by
  have hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) volume :=
    (hf.mul (Complex.continuous_ofReal.comp hφ.neg.rexp)).aestronglyMeasurable
  simp only [fockNorm, hp, ↓reduceIte, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    enorm_mul_exp_eq]

/-- `g_z ∈ 𝓕^2_ψ` as soon as `|f| e^{-φ}` is bounded by a finite constant. -/
lemma gaussShift_memFock {φ : ℂ → ℝ} {ε : ℝ} (hφ : Continuous φ) (hε : 0 < ε)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbd : ∀ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ≤ c) (z : ℂ) :
    MemFock (fun z ↦ φ z + ε * ‖z‖ ^ 2) 2 (gaussShift ε f z) := by
  have hψ : Continuous fun z : ℂ ↦ φ z + ε * ‖z‖ ^ 2 :=
    hφ.add (continuous_const.mul (continuous_norm.pow 2))
  have hg := gaussShift_differentiable (ε := ε) hf z
  refine ⟨hg, ?_⟩
  rw [fockNorm_eq_lintegral hψ hg.continuous (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lt_top_iff_ne_top.1 ?_))
  have hle : ∀ w,
      ENNReal.ofReal (‖gaussShift ε f z w‖ * Real.exp (-(φ w + ε * ‖w‖ ^ 2))) ^ (2 : ℝ) ≤
      c ^ (2 : ℝ) * ENNReal.ofReal (Real.exp (-(2 * ε) * ‖w - z‖ ^ 2)) := fun w ↦ by
    rw [gaussShift_ofReal_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
    · exact hbd w
    · rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, norm_sub_rev]
      refine le_of_eq ?_
      congr 2
      ring
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc),
    lintegral_exp_neg_mul_normSq (2 * ε) (by positivity) z]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc))
    ENNReal.ofReal_lt_top

/-- **The pointwise inequality `(⋆)`** (p. 249): if `Γ'` is sampling for `𝓕^2_{φ+ε|z|²}`, then
for every `1 ≤ p ≤ ∞`, `f ∈ 𝓕^p_φ` and `z ∈ ℂ`,
`|f(z)| e^{-φ(z)} ≤ K (∑_{γ ∈ Γ'} (|f(γ)| e^{-φ(γ)} e^{-ε|z-γ|²})²)^{1/2}`. -/
theorem gaussShift_pointwise {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 < ε) {Γ' : Set ℂ}
    (hS : IsSampling (fun z ↦ φ z + ε * ‖z‖ ^ 2) 2 Γ') :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, MemFock φ p f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal K *
        (∑' γ : Γ', (ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) *
          ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C₁, _, hC₁'⟩ := lemma1_pointwise M hM
  obtain ⟨C₃, hC₃, hC₃'⟩ := lemma1_pointwise (M + ε) (by linarith)
  obtain ⟨C₂, hC₂, hC₂'⟩ := hS
  have hψ := isBoundedLapWeight_add_quadratic hφ hε.le
  refine ⟨C₃ * C₂, by positivity, fun p hp f hf z ↦ ?_⟩
  have hN : fockNorm φ p f ≠ ∞ := hf.2.ne
  have hbd : ∀ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ≤
      ENNReal.ofReal C₁ * fockNorm φ p f := hC₁' φ μ m hφ p hp f hf
  have hg := gaussShift_memFock hφ.subharmonic.continuous hε hf.1
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN) hbd z
  have h1 := hC₃' _ _ _ hψ 2 (by norm_num) _ hg z
  have h2 := (hC₂' _ hg).2
  have hat : ENNReal.ofReal (‖gaussShift ε f z z‖ * Real.exp (-(φ z + ε * ‖z‖ ^ 2))) =
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
    rw [gaussShift_ofReal_eq]; simp
  have hseq : seqNorm (fun z ↦ φ z + ε * ‖z‖ ^ 2) 2 Γ' (gaussShift ε f z) =
      (∑' γ : Γ', (ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) *
          ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simp only [seqNorm, ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat,
      gaussShift_ofReal_eq]
  rw [← hseq]
  calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
      = ENNReal.ofReal (‖gaussShift ε f z z‖ * Real.exp (-(φ z + ε * ‖z‖ ^ 2))) := hat.symm
    _ ≤ ENNReal.ofReal C₃ * fockNorm _ 2 (gaussShift ε f z) := h1
    _ ≤ ENNReal.ofReal C₃ * (C₂ * seqNorm _ 2 Γ' (gaussShift ε f z)) := by gcongr
    _ = ENNReal.ofReal (C₃ * C₂) * seqNorm _ 2 Γ' (gaussShift ε f z) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hC₃.le]
        simp

end BD
