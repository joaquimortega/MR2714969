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
import BeurlingDensity.Gaussian

/-!
# Interpolation stability: auxiliary results for Lemma 5

Building blocks of the proof of `lemma5` (linear interpolation in `𝓕^{p'}_{φ + ε|z|²}`):
a Lagrange-type family of functions, the interpolation operator `lagSum`, and the Gaussian
estimates showing that it is bounded from `ℓ^{p'}` to `𝓕^{p'}_{φ + ε|z|²}`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Algebraic identity for the exponent of the Lagrange-type interpolation kernel. -/
lemma quad_weight_identity (φ : ℂ → ℝ) (ε : ℝ) (γ z : ℂ) :
    (φ z - φ γ) + (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2) -
      (φ z + ε * ‖z‖ ^ 2) + (φ γ + ε * ‖γ‖ ^ 2) = -ε * ‖z - γ‖ ^ 2 := by
  have hnorm : ‖z - γ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj γ * z).re + ‖γ‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re,
      conj_re, conj_im, neg_mul, sub_neg_eq_add]
    ring
  rw [hnorm]
  ring

/-- If `Γ` is interpolating with `interpConst φ p Γ < M₀`, there is a function of `𝓕^p_φ`
equal to `1` at `γ ∈ Γ`, vanishing on the rest of `Γ`, with norm at most `M₀ e^{-φ γ}`. -/
lemma exists_lagrange_function {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ} {M₀ : ℝ}
    (hM₀_pos : 0 < M₀) (hI_lt_M₀ : interpConst φ p Γ < ENNReal.ofReal M₀) (γ : Γ) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ f γ = 1 ∧ (∀ γ' ∈ Γ, γ' ≠ (γ : ℂ) → f γ' = 0) ∧
      fockNorm φ p f ≤ ENNReal.ofReal (M₀ * Real.exp (-φ γ)) := by
  let d : ℂ → ℂ := fun z ↦ if z = (γ : ℂ) then 1 else 0
  have hd_norm : seqNorm φ p Γ d = ENNReal.ofReal (Real.exp (-φ γ)) := by
    by_cases hp' : p = ∞
    · subst hp'
      simp only [seqNorm, ↓reduceIte]
      refine le_antisymm (iSup₂_le fun γ' _ ↦ ?_) ?_
      · by_cases hγ' : γ' = (γ : ℂ)
        · simp [d, hγ']
        · simp [d, hγ']
      · exact (by simp [d] : ENNReal.ofReal (Real.exp (-φ γ)) ≤
          ENNReal.ofReal (‖d γ‖ * Real.exp (-φ γ))).trans
          (le_iSup₂ (f := fun γ' _ ↦ ENNReal.ofReal (‖d γ'‖ * Real.exp (-φ γ'))) γ.1 γ.2)
    · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
      rw [seqNorm, ite_eq_right hp']
      have htsum : (∑' γ' : Γ, ENNReal.ofReal (‖d γ'‖ * Real.exp (-φ γ')) ^ p.toReal) =
          ENNReal.ofReal (Real.exp (-φ γ)) ^ p.toReal := by
        rw [tsum_eq_single γ]
        · simp [d]
        · intro γ' hγ'
          have hne : (γ' : ℂ) ≠ (γ : ℂ) := fun h ↦ hγ' (Subtype.ext h)
          simp [d, hne, ENNReal.zero_rpow_of_pos hq]
      rw [htsum, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  obtain ⟨f, hf, hfd, hf_norm⟩ :=
    mem_interpConst_set_of_lt hI_lt_M₀ d (hd_norm ▸ ENNReal.ofReal_lt_top)
  refine ⟨f, hf, by simpa [d] using hfd γ.1 γ.2,
    fun γ' hγ' hne ↦ by simpa [d, hne] using hfd γ' hγ', ?_⟩
  rw [ENNReal.ofReal_mul hM₀_pos.le, ← hd_norm]
  exact hf_norm

/-- A Lagrange-type family: for each `γ ∈ Γ` an entire function `f γ` equal to `1` at `γ`,
vanishing on `Γ \ {γ}`, with the pointwise bound `‖f γ z‖ ≤ C₁ M₀ e^{φ z - φ γ}`. -/
lemma exists_lagrange_family {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ} {M₀ : ℝ}
    (hM₀_pos : 0 < M₀) (hI_lt_M₀ : interpConst φ p Γ < ENNReal.ofReal M₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ f_lag : Γ → ℂ → ℂ, (∀ γ, Differentiable ℂ (f_lag γ)) ∧
      (∀ γ : Γ, f_lag γ γ = 1) ∧ (∀ γ : Γ, ∀ γ' ∈ Γ, γ' ≠ (γ : ℂ) → f_lag γ γ' = 0) ∧
      ∀ (γ : Γ) (z : ℂ), ‖f_lag γ z‖ ≤ C₁ * M₀ * Real.exp (φ z - φ γ) := by
  choose f_lag hf_lag hf_lag_one hf_lag_zero hf_lag_norm using
    fun γ : Γ ↦ exists_lagrange_function hp hM₀_pos hI_lt_M₀ γ
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C₁, hC₁, hpt⟩ := lemma1_pointwise M hM_pos
  refine ⟨C₁, hC₁, f_lag, fun γ ↦ (hf_lag γ).1, hf_lag_one, hf_lag_zero, fun γ z ↦ ?_⟩
  have h1 := (hpt φ μ m hφ p hp (f_lag γ) (hf_lag γ) z).trans
    (mul_le_mul_of_nonneg_left (hf_lag_norm γ) zero_le)
  rw [← ENNReal.ofReal_mul hC₁.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (φ z)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  calc ‖f_lag γ z‖ ≤ C₁ * (M₀ * Real.exp (-φ γ)) * Real.exp (φ z) := hmul
    _ = C₁ * M₀ * Real.exp (φ z - φ γ) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

/-- The `γ`-term `c · f(z) · e^{2ε(γ̄ z - |γ|²)}` of the interpolation operator for the weight
`φ + ε|z|²`. -/
def lagTerm (ε : ℝ) (f : ℂ → ℂ) (γ c : ℂ) : ℂ → ℂ := fun z ↦
  c * f z * Complex.exp (((2 * ε : ℝ) : ℂ) * (conj γ * z - ((‖γ‖ ^ 2 : ℝ) : ℂ)))

/-- The interpolation operator `L b z = ∑_{γ ∈ Γ} b(γ) f_γ(z) e^{2ε(γ̄ z - |γ|²)}`. -/
def lagSum {Γ : Set ℂ} (ε : ℝ) (f : Γ → ℂ → ℂ) (b : ℂ → ℂ) : ℂ → ℂ := fun z ↦
  ∑' γ : Γ, lagTerm ε (f γ) γ (b γ) z

/-- Each term of the interpolation operator is entire. -/
lemma differentiable_lagTerm {ε : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (γ c : ℂ) :
    Differentiable ℂ (lagTerm ε f γ c) :=
  (hf.const_mul c).mul
    ((((differentiable_id.const_mul (conj γ)).sub_const _).const_mul _).cexp)

/-- Weighted pointwise bound for a single term of the interpolation operator. -/
lemma norm_lagTerm_mul_exp_le {φ : ℂ → ℝ} {ε C : ℝ} {f : ℂ → ℂ} {γ : ℂ}
    (hf : ∀ z, ‖f z‖ ≤ C * Real.exp (φ z - φ γ)) (c z : ℂ) :
    ‖lagTerm ε f γ c z‖ * Real.exp (-(φ z + ε * ‖z‖ ^ 2)) ≤
      C * (‖c‖ * Real.exp (-(φ γ + ε * ‖γ‖ ^ 2))) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
  have hexp_norm :
      ‖Complex.exp (((2 * ε : ℝ) : ℂ) * (conj γ * z - ((‖γ‖ ^ 2 : ℝ) : ℂ)))‖ =
        Real.exp (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
    ring
  simp only [lagTerm]
  rw [norm_mul, norm_mul, hexp_norm]
  have h1 := mul_le_mul_of_nonneg_left (hf z) (norm_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right h1
    (Real.exp_pos (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2)).le
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(φ z + ε * ‖z‖ ^ 2))).le
  refine h3.trans_eq ?_
  have hexp_eq : Real.exp (φ z - φ γ) *
      Real.exp (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2) *
        Real.exp (-(φ z + ε * ‖z‖ ^ 2)) =
      Real.exp (-(φ γ + ε * ‖γ‖ ^ 2)) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [quad_weight_identity φ ε γ z]
  calc ‖c‖ * (C * Real.exp (φ z - φ γ)) *
        Real.exp (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2) *
          Real.exp (-(φ z + ε * ‖z‖ ^ 2))
      = C * ‖c‖ * (Real.exp (φ z - φ γ) *
          Real.exp (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2) *
          Real.exp (-(φ z + ε * ‖z‖ ^ 2))) := by ring
    _ = C * (‖c‖ * Real.exp (-(φ γ + ε * ‖γ‖ ^ 2))) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
        rw [hexp_eq]; ring

/-- The interpolation operator reproduces the data on `Γ`. -/
lemma lagSum_apply_of_mem {Γ : Set ℂ} {ε : ℝ} {f : Γ → ℂ → ℂ} (hone : ∀ γ : Γ, f γ γ = 1)
    (hzero : ∀ γ : Γ, ∀ γ' ∈ Γ, γ' ≠ (γ : ℂ) → f γ γ' = 0) (b : ℂ → ℂ) {γ₀ : ℂ}
    (hγ₀ : γ₀ ∈ Γ) : lagSum ε f b γ₀ = b γ₀ := by
  dsimp only [lagSum]
  rw [tsum_eq_single ⟨γ₀, hγ₀⟩]
  · simp only [lagTerm, hone ⟨γ₀, hγ₀⟩, mul_one, Complex.ofReal_pow]
    rw [Complex.conj_mul', sub_self, mul_zero, Complex.exp_zero, mul_one]
  · intro γ hγ
    have hne : γ₀ ≠ (γ : ℂ) := fun h ↦ hγ (Subtype.ext h.symm)
    simp [lagTerm, hzero γ γ₀ hγ₀ hne]

/-- Gaussian domination of a family of functions implies summability of their norms. -/
lemma summable_norm_of_gaussian_bound {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {ψ : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {S : ℝ} (T : Γ → ℂ → ℂ) (z : ℂ)
    (hbd : ∀ γ : Γ, ‖T γ z‖ * Real.exp (-ψ z) ≤ S * Real.exp (-ε * ‖z - γ‖ ^ 2)) :
    Summable (fun γ : Γ ↦ ‖T γ z‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_)
    ((gaussian_summable hη hsep hε hε1 z).mul_left (S * Real.exp (ψ z)))
  have hmul := mul_le_mul_of_nonneg_right (hbd γ) (Real.exp_pos (ψ z)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul.trans_eq (by ring)

/-- Gaussian domination (locally uniform in the weight `e^{ψ}`) implies that the sum of a family
of entire functions is entire. -/
lemma differentiable_tsum_of_gaussian_bound {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {S : ℝ} (hS : 0 ≤ S) (T : Γ → ℂ → ℂ)
    (hT : ∀ γ, Differentiable ℂ (T γ))
    (hbd : ∀ (γ : Γ) (z : ℂ), ‖T γ z‖ * Real.exp (-ψ z) ≤ S * Real.exp (-ε * ‖z - γ‖ ^ 2)) :
    Differentiable ℂ (fun z ↦ ∑' γ : Γ, T γ z) := by
  rw [← differentiableOn_univ]
  refine differentiableOn_univ.mpr fun z ↦ ?_
  set R : ℝ := ‖z‖ + 1
  obtain ⟨A_R, hA_R⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hψ_cont.continuousOn
  let u : Γ → ℝ := fun γ ↦
    S * Real.exp (A_R + ε * R ^ 2) * Real.exp (-(ε / 2) * ‖(0 : ℂ) - γ‖ ^ 2)
  have hu : Summable u :=
    (gaussian_summable hη hsep (half_pos hε) (by linarith) 0).mul_left _
  have hdiff_ball : DifferentiableOn ℂ (fun z ↦ ∑' γ : Γ, T γ z) (ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm hu
      (fun γ ↦ (hT γ).differentiableOn) isOpen_ball fun γ w hw ↦ ?_
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    have hψw : ψ w ≤ A_R := (le_abs_self _).trans (hA_R w (mem_closedBall_zero_iff.mpr hwR))
    have hsq : ‖(γ : ℂ)‖ ^ 2 ≤ 2 * ‖w - (γ : ℂ)‖ ^ 2 + 2 * R ^ 2 := by
      have htri : ‖(γ : ℂ)‖ ≤ ‖w - (γ : ℂ)‖ + ‖w‖ := by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (γ : ℂ) w 0
      have h1 : (‖w - (γ : ℂ)‖ + ‖w‖) ^ 2 ≤ 2 * ‖w - (γ : ℂ)‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w - (γ : ℂ)‖ - ‖w‖)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        pow_le_pow_left₀ (norm_nonneg _) hwR 2]
    have hmul := mul_le_mul_of_nonneg_right (hbd γ w) (Real.exp_pos (ψ w)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    refine hmul.trans ?_
    have hexp_le : Real.exp (-ε * ‖w - (γ : ℂ)‖ ^ 2) * Real.exp (ψ w) ≤
        Real.exp (A_R + ε * R ^ 2) * Real.exp (-(ε / 2) * ‖(0 : ℂ) - γ‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, zero_sub, norm_neg]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc S * Real.exp (-ε * ‖w - γ‖ ^ 2) * Real.exp (ψ w)
        = S * (Real.exp (-ε * ‖w - (γ : ℂ)‖ ^ 2) * Real.exp (ψ w)) := by ring
      _ ≤ S * (Real.exp (A_R + ε * R ^ 2) * Real.exp (-(ε / 2) * ‖(0 : ℂ) - γ‖ ^ 2)) := by
          gcongr
      _ = u γ := by dsimp [u]; ring
  exact hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))

/-- Pointwise estimate of a sum of terms with a Gaussian bound, as an `ℝ≥0∞` inequality. -/
lemma ofReal_norm_tsum_mul_exp_le {Γ : Set ℂ} {ψ : ℂ → ℝ} {ε c : ℝ} (hc : 0 ≤ c)
    (T : Γ → ℂ → ℂ) (B : Γ → ℝ) (hB : ∀ γ, 0 ≤ B γ) (z : ℂ)
    (hs : Summable fun γ : Γ ↦ ‖T γ z‖)
    (hbd : ∀ γ : Γ, ‖T γ z‖ * Real.exp (-ψ z) ≤ c * (B γ * Real.exp (-ε * ‖z - γ‖ ^ 2))) :
    ENNReal.ofReal (‖∑' γ : Γ, T γ z‖ * Real.exp (-ψ z)) ≤
      ENNReal.ofReal c * ∑' γ : Γ, ENNReal.ofReal (B γ) *
        ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := by
  have hsumm_w : Summable (fun γ : Γ ↦ ‖T γ z‖ * Real.exp (-ψ z)) := hs.mul_right _
  have hle : ‖∑' γ : Γ, T γ z‖ * Real.exp (-ψ z) ≤ ∑' γ : Γ, ‖T γ z‖ * Real.exp (-ψ z) := by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (Real.exp_pos _).le
  calc ENNReal.ofReal (‖∑' γ : Γ, T γ z‖ * Real.exp (-ψ z))
      ≤ ENNReal.ofReal (∑' γ : Γ, ‖T γ z‖ * Real.exp (-ψ z)) := ENNReal.ofReal_le_ofReal hle
    _ = ∑' γ : Γ, ENNReal.ofReal (‖T γ z‖ * Real.exp (-ψ z)) :=
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_w
    _ ≤ ∑' γ : Γ, ENNReal.ofReal c * (ENNReal.ofReal (B γ) *
          ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) := by
        refine tsum_le_tsum fun γ ↦ ?_
        rw [← ENNReal.ofReal_mul (hB γ), ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal (hbd γ)
    _ = _ := ENNReal.tsum_mul_left

/-- Weighted sup-norm bound (case `p' = ∞`) for a function dominated pointwise by a Gaussian
convolution of the data `b` on `Γ`. -/
lemma fockNorm_top_le_of_gaussian_bound {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {ψ : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {c : ℝ} (hc : 0 ≤ c) (b F : ℂ → ℂ)
    (hpt : ∀ z : ℂ, ENNReal.ofReal (‖F z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal c *
      ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
        ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) :
    fockNorm ψ ∞ F ≤ ENNReal.ofReal (c * gaussConst η / ε) * seqNorm ψ ∞ Γ b := by
  simp only [fockNorm, ↓reduceIte]
  refine iSup_le fun z ↦ (hpt z).trans ?_
  have h1 : ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
      ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) ≤
      seqNorm ψ ∞ Γ b * ∑' γ : Γ, ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun γ ↦
      mul_le_mul_of_nonneg_right (seqNorm_apply_le le_top b γ.2) zero_le
  calc ENNReal.ofReal c * ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
        ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))
      ≤ ENNReal.ofReal c * (seqNorm ψ ∞ Γ b * ENNReal.ofReal (gaussConst η / ε)) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left (gaussian_tsum_le_div hη hsep hε hε1 z) zero_le)
    _ = ENNReal.ofReal (c * gaussConst η / ε) * seqNorm ψ ∞ Γ b := by
        rw [mul_comm (seqNorm ψ ∞ Γ b), ← mul_assoc, ← ENNReal.ofReal_mul hc, mul_div_assoc]

/-- Hölder step: pointwise `r`-th power bound for a function dominated by a Gaussian convolution
of the data `b` on `Γ`. -/
lemma enorm_rpow_le_of_gaussian_bound {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {ψ : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {c : ℝ} {r : ℝ} (hr : 1 ≤ r) (b F : ℂ → ℂ) (z : ℂ)
    (hpt : ENNReal.ofReal (‖F z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal c *
      ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
        ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) :
    ‖F z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ r ≤
      ENNReal.ofReal c ^ r * ENNReal.ofReal (gaussConst η / ε) ^ (r - 1) *
        ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) ^ r *
          ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := by
  have hr0 : 0 < r := by linarith
  have : Countable Γ := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
  let B : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ))
  let Kε : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))
  have hnorm_eq : ‖F z * (Real.exp (-ψ z) : ℂ)‖ₑ =
      ENNReal.ofReal (‖F z‖ * Real.exp (-ψ z)) := by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm_eq]
  have h1 := ENNReal.rpow_le_rpow hpt hr0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le] at h1
  have hhold : (∑' γ : Γ, B γ * Kε γ) ^ r ≤
      (∑' γ : Γ, Kε γ) ^ (r - 1) * ∑' γ : Γ, B γ ^ r * Kε γ := by
    have h := lintegral_mul_rpow_le_of_one_le (ν := Measure.count)
      (measurable_of_countable Kε).aemeasurable (measurable_of_countable B).aemeasurable hr
    simp_rw [lintegral_count] at h
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · congr 2; ext γ; exact mul_comm _ _
    · congr 2; ext γ; exact mul_comm _ _
  have hKε_sum : ∑' γ : Γ, Kε γ ≤ ENNReal.ofReal (gaussConst η / ε) :=
    gaussian_tsum_le_div hη hsep hε hε1 z
  calc ENNReal.ofReal (‖F z‖ * Real.exp (-ψ z)) ^ r
      ≤ ENNReal.ofReal c ^ r * (∑' γ : Γ, B γ * Kε γ) ^ r := h1
    _ ≤ ENNReal.ofReal c ^ r *
          ((∑' γ : Γ, Kε γ) ^ (r - 1) * ∑' γ : Γ, B γ ^ r * Kε γ) := by
        gcongr
    _ ≤ ENNReal.ofReal c ^ r *
          (ENNReal.ofReal (gaussConst η / ε) ^ (r - 1) * ∑' γ : Γ, B γ ^ r * Kε γ) := by
        gcongr
    _ = ENNReal.ofReal c ^ r * ENNReal.ofReal (gaussConst η / ε) ^ (r - 1) *
          ∑' γ : Γ, B γ ^ r * Kε γ := by ring

/-- Integration of the pointwise `r`-th power bound over `ℂ`, using the Gaussian integral. -/
lemma lintegral_rpow_le_of_gaussian_bound {Γ : Set ℂ} [Countable Γ] {ε : ℝ} (hε : 0 < ε)
    {c G : ℝ} (hc : 0 ≤ c) (hG : Real.pi ≤ G) {r : ℝ} (hr : 1 ≤ r) (Fn : ℂ → ℝ≥0∞)
    (B : Γ → ℝ≥0∞)
    (hpt : ∀ z : ℂ, Fn z ≤ ENNReal.ofReal c ^ r * ENNReal.ofReal (G / ε) ^ (r - 1) *
      ∑' γ : Γ, B γ ^ r * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) :
    ∫⁻ z, Fn z ≤ ENNReal.ofReal (c * G / ε) ^ r * ∑' γ : Γ, B γ ^ r := by
  have hr0 : 0 < r := by linarith
  have hK_meas : ∀ γ : Γ, Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := fun γ ↦ by fun_prop
  have hKε_meas : ∀ γ : Γ, Measurable fun z : ℂ ↦
      B γ ^ r * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := fun γ ↦
    measurable_const.mul (hK_meas γ)
  have hcoeff_ne_top :
      ENNReal.ofReal c ^ r * ENNReal.ofReal (G / ε) ^ (r - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr) ENNReal.ofReal_ne_top)
  have hinner : ∀ γ : Γ, ∫⁻ z : ℂ, B γ ^ r * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) =
      B γ ^ r * ENNReal.ofReal (Real.pi / ε) := fun γ ↦ by
    rw [lintegral_const_mul _ (hK_meas γ), lintegral_exp_neg_mul_normSq ε hε γ.1]
  have hpow_r : ENNReal.ofReal (G / ε) ^ (r - 1) * ENNReal.ofReal (G / ε) =
      ENNReal.ofReal (G / ε) ^ r := by
    nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal (G / ε))]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr) zero_le_one, sub_add_cancel]
  calc ∫⁻ z, Fn z
      ≤ ∫⁻ z : ℂ, ENNReal.ofReal c ^ r * ENNReal.ofReal (G / ε) ^ (r - 1) *
          ∑' γ : Γ, B γ ^ r * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := lintegral_mono hpt
    _ = ENNReal.ofReal c ^ r * ENNReal.ofReal (G / ε) ^ (r - 1) *
          ∑' γ : Γ, ∫⁻ z : ℂ, B γ ^ r * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ hcoeff_ne_top,
          lintegral_tsum fun γ ↦ (hKε_meas γ).aemeasurable]
    _ = ENNReal.ofReal c ^ r * ENNReal.ofReal (G / ε) ^ (r - 1) *
          (ENNReal.ofReal (Real.pi / ε) * ∑' γ : Γ, B γ ^ r) := by
        congr 1
        simp_rw [hinner, ENNReal.tsum_mul_right, mul_comm (∑' γ : Γ, B γ ^ r)]
    _ ≤ ENNReal.ofReal c ^ r * ENNReal.ofReal (G / ε) ^ (r - 1) *
          (ENNReal.ofReal (G / ε) * ∑' γ : Γ, B γ ^ r) := by
        gcongr
    _ = ENNReal.ofReal (c * G / ε) ^ r * ∑' γ : Γ, B γ ^ r := by
        rw [mul_assoc (ENNReal.ofReal c ^ r), ← mul_assoc (ENNReal.ofReal (G / ε) ^ (r - 1)),
          hpow_r, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ← ENNReal.ofReal_mul hc, mul_div_assoc]

/-- Weighted `𝓕^{p'}`-norm bound for a continuous function dominated pointwise by a Gaussian
convolution of the data `b` on the separated set `Γ`. -/
lemma fockNorm_le_of_gaussian_bound {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {ψ : ℂ → ℝ} (hψ : Continuous ψ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {p' : ℝ≥0∞} (hp' : 1 ≤ p') {c : ℝ} (hc : 0 ≤ c) (b F : ℂ → ℂ)
    (hF : Continuous F)
    (hpt : ∀ z : ℂ, ENNReal.ofReal (‖F z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal c *
      ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
        ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) :
    fockNorm ψ p' F ≤ ENNReal.ofReal (c * gaussConst η / ε) * seqNorm ψ p' Γ b := by
  by_cases hp'_inf : p' = ∞
  · subst hp'_inf
    exact fockNorm_top_le_of_gaussian_bound hη hsep hε hε1 hc b F hpt
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp').ne'
  set r : ℝ := p'.toReal
  have hr : 1 ≤ r := ENNReal.toReal_mono hp'_inf hp'
  have hr0 : 0 < r := by linarith
  have hL_meas : AEStronglyMeasurable (fun z ↦ F z * (Real.exp (-ψ z) : ℂ)) volume :=
    (hF.mul (Complex.continuous_ofReal.comp hψ.neg.rexp)).aestronglyMeasurable
  have : Countable Γ := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
  let B : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ))
  have hint_pow : ∫⁻ z, ‖F z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ r ≤
      ENNReal.ofReal (c * gaussConst η / ε) ^ r * ∑' γ : Γ, B γ ^ r :=
    lintegral_rpow_le_of_gaussian_bound hε hc (pi_le_gaussConst η) hr _ B fun z ↦
      enorm_rpow_le_of_gaussian_bound hη hsep hε hε1 hr b F z (hpt z)
  have hpow_root := ENNReal.rpow_le_rpow hint_pow (one_div_nonneg.mpr hr0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at hpow_root
  simpa only [fockNorm, hp'_inf, ↓reduceIte, seqNorm, B,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_inf hL_meas] using hpow_root

end BD
