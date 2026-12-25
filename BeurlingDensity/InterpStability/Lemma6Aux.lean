/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Regularization
import BeurlingDensity.InterpStability.CommonAux

/-!
# Interpolation stability: auxiliary results for Lemma 6

Building blocks of the proof of `lemma6` (stability of interpolating sequences under small
perturbations): the local perturbation estimates, the transport of data along the perturbation,
one contraction step, the geometric iteration, and the comparison of the weights `φ` and `ψ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- A sufficiently small perturbation of a separated set is injective. -/
lemma injective_of_dist_lt {Γ : Set ℂ} {η δ : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) (hδ_eta : δ ≤ η / 4) {e : Γ → ℂ}
    (he : ∀ γ : Γ, dist (e γ) γ < δ) :
    Function.Injective e := by
  intro γ₁ γ₂ heq
  by_contra hne
  have hne' : (γ₁ : ℂ) ≠ (γ₂ : ℂ) := fun h ↦ hne (Subtype.ext h)
  have h1 := hsep γ₁.1 γ₁.2 γ₂.1 γ₂.2 hne'
  have h2 : dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (e γ₁) (γ₁ : ℂ) + dist (e γ₂) (γ₂ : ℂ) := by
    calc dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (γ₁ : ℂ) (e γ₁) + dist (e γ₁) (γ₂ : ℂ) :=
          dist_triangle _ _ _
      _ = dist (e γ₁) (γ₁ : ℂ) + dist (e γ₂) (γ₂ : ℂ) := by rw [heq, dist_comm (γ₁ : ℂ)]
  linarith [he γ₁, he γ₂]

/-- The sequence norm over the range of an injective map, expressed through its parameter set. -/
lemma seqNorm_range_eq {ψ : ℂ → ℝ} {p : ℝ≥0∞} {Γ : Set ℂ} {e : Γ → ℂ}
    (he_inj : Function.Injective e) (u : ℂ → ℂ) :
    seqNorm ψ p (Set.range e) u =
      if p = ∞ then ⨆ γ : Γ, ENNReal.ofReal (‖u (e γ)‖ * Real.exp (-ψ (e γ)))
      else (∑' γ : Γ, ENNReal.ofReal (‖u (e γ)‖ * Real.exp (-ψ (e γ))) ^ p.toReal) ^
        (1 / p.toReal) := by
  let e_eq : Γ ≃ Set.range e := Equiv.ofBijective
    (fun γ ↦ ⟨e γ, Set.mem_range_self γ⟩)
    ⟨fun _ _ h ↦ he_inj (congrArg Subtype.val h), fun ⟨_, γ, rfl⟩ ↦ ⟨γ, rfl⟩⟩
  by_cases hp' : p = ∞
  · simp only [seqNorm, hp', ↓reduceIte, iSup_range]
  · simp only [seqNorm, hp', ↓reduceIte]
    congr 1
    exact (e_eq.tsum_eq
      (fun w : Set.range e ↦ ENNReal.ofReal (‖u w‖ * Real.exp (-ψ w)) ^ p.toReal)).symm

/-- The local estimate of `exists_local_complex_perturbation` at all points of `Γ`: `h γ` is a
holomorphic phase near `γ` with `‖f w - f γ e^{h γ w}‖ e^{-ψ w}` controlled by the local norm
of `f e^{-ψ}` on `B(γ, 2)`. -/
def LocalPertBound (ψ : ℂ → ℝ) (C_loc : ℝ) (Γ : Set ℂ) (h : Γ → ℂ → ℂ) : Prop :=
  ∀ γ : Γ, ∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (γ : ℂ) 2) →
    ∀ w ∈ ball (γ : ℂ) (1 / 2),
      ENNReal.ofReal (‖f w - f γ * Complex.exp (h γ w)‖ * Real.exp (-ψ w)) ≤
        ENNReal.ofReal (C_loc * dist w γ) *
          (if p' = ∞ then ⨆ ζ ∈ ball (γ : ℂ) 2, ENNReal.ofReal (‖f ζ‖ * Real.exp (-ψ ζ))
           else eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p'
             (volume.restrict (ball (γ : ℂ) 2)))

/-- Local holomorphic phases at all points of `Γ`, from `exists_local_complex_perturbation`. -/
lemma exists_local_phase_family {ψ : ℂ → ℝ} {M : ℝ} (hM : 0 < M) (hψ : ContDiff ℝ 2 ψ)
    (hlap : ∀ z, |paperLap ψ z| ≤ M) (Γ : Set ℂ) :
    ∃ C_loc : ℝ, 0 < C_loc ∧ ∃ h : Γ → ℂ → ℂ,
      (∀ γ : Γ, ∀ w ∈ ball (γ : ℂ) 2, |ψ w - ψ γ - (h γ w).re| ≤ 96 * M) ∧
        LocalPertBound ψ C_loc Γ h := by
  obtain ⟨C_loc, hC_loc, hpert⟩ := exists_local_complex_perturbation M hM
  have hloc_ex : ∀ γ : Γ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball (γ : ℂ) 2) ∧ h γ = 0 ∧
      (∀ w ∈ ball (γ : ℂ) 2, |ψ w - ψ γ - (h w).re| ≤ 96 * M) ∧
      (∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (γ : ℂ) 2) →
        ∀ w ∈ ball (γ : ℂ) (1 / 2),
          ENNReal.ofReal (‖f w - f γ * Complex.exp (h w)‖ * Real.exp (-ψ w)) ≤
            ENNReal.ofReal (C_loc * dist w γ) *
              (if p' = ∞ then ⨆ ζ ∈ ball (γ : ℂ) 2, ENNReal.ofReal (‖f ζ‖ * Real.exp (-ψ ζ))
               else eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ))
                 p' (volume.restrict (ball (γ : ℂ) 2)))) :=
    fun γ ↦ hpert ψ hψ hlap γ
  choose hloc _hh_diff _hh_zero hh_re hh_bd using hloc_ex
  exact ⟨C_loc, hC_loc, hloc, hh_re, hh_bd⟩

/-- Overlap constant: balls of radius `2` around the points of an `η`-separated set overlap at most
`ovConst η` times. -/
def ovConst (η : ℝ) : ℝ := max ((⌊(2 * 2 / η + 1) ^ 2⌋₊ : ℕ) : ℝ) 1

/-- `1 ≤ ovConst η`. -/
lemma one_le_ovConst (η : ℝ) : 1 ≤ ovConst η := le_max_right _ _

/-- Case `p = ∞` of the perturbation estimate: the error of replacing `f γ` by the perturbed
values `f (e γ)` is a small multiple of `‖f‖`. -/
lemma perturbation_error_top_le {ψ : ℂ → ℝ} {C_loc : ℝ} (hC_loc : 0 < C_loc) {Γ : Set ℂ}
    {h : Γ → ℂ → ℂ} (hb : LocalPertBound ψ C_loc Γ h) {N δ : ℝ} (hN : 1 ≤ N) {e : Γ → ℂ}
    (hδ_half : δ ≤ 1 / 2) (he : ∀ γ : Γ, dist (e γ) γ < δ) {f : ℂ → ℂ} (hf : MemFock ψ ∞ f) :
    ⨆ γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
        Real.exp (-ψ (e γ))) ≤
      ENNReal.ofReal (C_loc * N * δ) * fockNorm ψ ∞ f := by
  simp only [fockNorm, ↓reduceIte]
  refine iSup_le fun γ ↦ ?_
  have hw : e γ ∈ ball (γ : ℂ) (1 / 2) := mem_ball.mpr ((he γ).trans_le hδ_half)
  have h1 := hb γ ∞ le_top f hf.1.differentiableOn (e γ) hw
  simp only [↓reduceIte] at h1
  refine h1.trans (mul_le_mul ?_ (iSup₂_le fun ζ _ ↦
    le_iSup (fun u ↦ ENNReal.ofReal (‖f u‖ * Real.exp (-ψ u))) ζ) zero_le zero_le)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_mul_of_one_le_right hC_loc.le hN)
    (he γ).le dist_nonneg (mul_pos hC_loc (zero_lt_one.trans_le hN)).le)

/-- Single-point estimate for `p < ∞`: the `p`-th power of the perturbation error at `γ` is bounded
by the `p`-th power of the local norm on `B(γ, 2)`. -/
lemma perturbation_term_rpow_le {ψ : ℂ → ℝ} (hψ : Continuous ψ) {C_loc : ℝ} (hC_loc : 0 < C_loc)
    {Γ : Set ℂ} {h : Γ → ℂ → ℂ} (hb : LocalPertBound ψ C_loc Γ h) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {δ : ℝ} {e : Γ → ℂ} (hδ_half : δ ≤ 1 / 2) (he : ∀ γ : Γ, dist (e γ) γ < δ)
    {f : ℂ → ℂ} (hf : MemFock ψ p f) (γ : Γ) :
    ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ * Real.exp (-ψ (e γ))) ^ p.toReal ≤
      ENNReal.ofReal (C_loc * δ) ^ p.toReal *
        ∫⁻ ζ in ball (γ : ℂ) 2, ‖f ζ * (Real.exp (-ψ ζ) : ℂ)‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := ENNReal.toReal_mono hp' hp
  have hr0 : 0 < p.toReal := by linarith
  have hf_cont : Continuous fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ) :=
    hf.1.continuous.mul (Complex.continuous_ofReal.comp hψ.neg.rexp)
  have hw : e γ ∈ ball (γ : ℂ) (1 / 2) := mem_ball.mpr ((he γ).trans_le hδ_half)
  have h1 := hb γ p hp f hf.1.differentiableOn (e γ) hw
  simp only [hp', ↓reduceIte] at h1
  have h2 := ENNReal.rpow_le_rpow (h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (he γ).le hC_loc.le)) zero_le))
    hr0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le] at h2
  refine h2.trans_eq ?_
  congr 1
  have hmeas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ))
      (volume.restrict (ball (γ : ℂ) 2)) :=
    hf_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmeas, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]

/-- Case `1 ≤ p < ∞` of the perturbation estimate, using the bounded overlap of the balls
`B(γ, 2)`, `γ ∈ Γ`. -/
lemma perturbation_error_finite_le {ψ : ℂ → ℝ} (hψ : Continuous ψ) {C_loc : ℝ}
    (hC_loc : 0 < C_loc) {η : ℝ} (hη : 0 < η) {Γ : Set ℂ}
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {h : Γ → ℂ → ℂ}
    (hb : LocalPertBound ψ C_loc Γ h) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {δ : ℝ}
    (hδ : 0 < δ) {e : Γ → ℂ} (hδ_half : δ ≤ 1 / 2) (he : ∀ γ : Γ, dist (e γ) γ < δ)
    {f : ℂ → ℂ} (hf : MemFock ψ p f) :
    (∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
        Real.exp (-ψ (e γ))) ^ p.toReal) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (C_loc * ovConst η * δ) * fockNorm ψ p f := by
  simp only [fockNorm, hp', ↓reduceIte]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set r : ℝ := p.toReal
  have hr : 1 ≤ r := ENNReal.toReal_mono hp' hp
  have hr0 : 0 < r := by linarith
  have hN0 : 0 ≤ ovConst η := zero_le_one.trans (one_le_ovConst η)
  have : Countable Γ := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
  let F : ℂ → ℝ≥0∞ := fun ζ ↦ ‖f ζ * (Real.exp (-ψ ζ) : ℂ)‖ₑ ^ r
  have hf_cont : Continuous fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ) :=
    hf.1.continuous.mul (Complex.continuous_ofReal.comp hψ.neg.rexp)
  have hF_meas : Measurable F := (continuous_eNorm.comp hf_cont).measurable.pow_const r
  have hsum : ∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
        Real.exp (-ψ (e γ))) ^ r ≤
      ENNReal.ofReal (C_loc * δ) ^ r * (ENNReal.ofReal (ovConst η) *
        eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p volume ^ r) := by
    calc ∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
          Real.exp (-ψ (e γ))) ^ r
        ≤ ∑' γ : Γ, ENNReal.ofReal (C_loc * δ) ^ r * ∫⁻ ζ in ball (γ : ℂ) 2, F ζ :=
          tsum_le_tsum fun γ ↦ perturbation_term_rpow_le hψ hC_loc hb hp hp' hδ_half he hf γ
      _ = ENNReal.ofReal (C_loc * δ) ^ r * ∑' γ : Γ, ∫⁻ ζ in ball (γ : ℂ) 2, F ζ :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C_loc * δ) ^ r *
            (((⌊(2 * 2 / η + 1) ^ 2⌋₊ : ℕ) : ℝ≥0∞) * ∫⁻ ζ, F ζ) := by
          gcongr
          exact BOC.tsum_lintegral_ball_le_of_card_le
            (fun z t ht ↦ BOC.card_le_floor_of_sep hη hsep t ht) F hF_meas
      _ ≤ ENNReal.ofReal (C_loc * δ) ^ r * (ENNReal.ofReal (ovConst η) *
            eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p volume ^ r) := by
          gcongr
          · rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf_cont.aestronglyMeasurable,
              one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
  have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hr0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  refine hpow.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN_pow : ovConst η ^ (1 / r) ≤ ovConst η :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_ovConst η)
      (div_le_one_of_le₀ hr hr0.le)).trans_eq (Real.rpow_one _)
  calc C_loc * δ * ovConst η ^ (1 / r) ≤ C_loc * δ * ovConst η := by gcongr
    _ = C_loc * ovConst η * δ := by ring

/-- Perturbation estimate for `1 ≤ p ≤ ∞`: `‖(f(e γ) - f(γ) e^{h γ (e γ)}) e^{-ψ(e γ)}‖_{ℓ^p}`
is at most `C_loc · ovConst η · δ · ‖f‖`. -/
lemma perturbation_error_le {ψ : ℂ → ℝ} (hψ : Continuous ψ) {C_loc : ℝ} (hC_loc : 0 < C_loc)
    {η : ℝ} (hη : 0 < η) {Γ : Set ℂ} (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b)
    {h : Γ → ℂ → ℂ} (hb : LocalPertBound ψ C_loc Γ h) {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) {e : Γ → ℂ} (hδ_half : δ ≤ 1 / 2) (he : ∀ γ : Γ, dist (e γ) γ < δ)
    {f : ℂ → ℂ} (hf : MemFock ψ p f) :
    (if p = ∞ then ⨆ γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
          Real.exp (-ψ (e γ)))
     else (∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
          Real.exp (-ψ (e γ))) ^ p.toReal) ^ (1 / p.toReal)) ≤
      ENNReal.ofReal (C_loc * ovConst η * δ) * fockNorm ψ p f := by
  by_cases hp' : p = ∞
  · subst hp'
    simpa using perturbation_error_top_le hC_loc hb (one_le_ovConst η) hδ_half he hf
  · simpa [hp'] using perturbation_error_finite_le hψ hC_loc hη hsep hb hp hp' hδ hδ_half he hf

open Classical in
/-- Data on `Γ` obtained from data `a'` on the perturbed set `range e` by undoing the local
holomorphic phase. -/
def transportedData {Γ : Set ℂ} (e : Γ → ℂ) (h : Γ → ℂ → ℂ) (a' : ℂ → ℂ) : ℂ → ℂ := fun z ↦
  if hz : z ∈ Γ then a' (e ⟨z, hz⟩) * Complex.exp (-h ⟨z, hz⟩ (e ⟨z, hz⟩)) else 0

/-- Transporting data to the unperturbed set costs at most a factor `e^{96 M}` in the weighted
sequence norm. -/
lemma seqNorm_transportedData_le {ψ : ℂ → ℝ} {M : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    {e : Γ → ℂ} (he_inj : Function.Injective e) {h : Γ → ℂ → ℂ}
    (hh_re : ∀ γ : Γ, ∀ w ∈ ball (γ : ℂ) 2, |ψ w - ψ γ - (h γ w).re| ≤ 96 * M)
    (he2 : ∀ γ : Γ, dist (e γ) γ < 2) (a' : ℂ → ℂ) :
    seqNorm ψ p Γ (transportedData e h a') ≤
      ENNReal.ofReal (Real.exp (96 * M)) * seqNorm ψ p (Set.range e) a' := by
  have hpt_γ : ∀ γ : Γ, ENNReal.ofReal (‖transportedData e h a' γ‖ * Real.exp (-ψ γ)) ≤
      ENNReal.ofReal (Real.exp (96 * M)) *
        ENNReal.ofReal (‖a' (e γ)‖ * Real.exp (-ψ (e γ))) := fun γ ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem2 : e γ ∈ ball (γ : ℂ) 2 := mem_ball.mpr (he2 γ)
    have hre := (abs_le.mp (hh_re γ (e γ) hmem2)).2
    have haγ : transportedData e h a' γ = a' (e γ) * Complex.exp (-h γ (e γ)) := by
      simp [transportedData, γ.2]
    rw [haγ, norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add]
    calc ‖a' (e γ)‖ * Real.exp (-(h γ (e γ)).re + -ψ γ)
        ≤ ‖a' (e γ)‖ * Real.exp (96 * M + -ψ (e γ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre])) (norm_nonneg _)
      _ = Real.exp (96 * M) * (‖a' (e γ)‖ * Real.exp (-ψ (e γ))) := by
          rw [Real.exp_add]; ring
  rw [seqNorm_range_eq he_inj a']
  by_cases hp' : p = ∞
  · simp only [seqNorm, hp', ↓reduceIte, ENNReal.mul_iSup]
    exact iSup₂_le fun γ hγ ↦ le_iSup_of_le ⟨γ, hγ⟩ (hpt_γ ⟨γ, hγ⟩)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, hp', ↓reduceIte]
    have hsum : ∑' γ : Γ, ENNReal.ofReal (‖transportedData e h a' γ‖ * Real.exp (-ψ γ)) ^
          p.toReal ≤
        ENNReal.ofReal (Real.exp (96 * M)) ^ p.toReal *
          ∑' γ : Γ, ENNReal.ofReal (‖a' (e γ)‖ * Real.exp (-ψ (e γ))) ^ p.toReal := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun γ ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      exact ENNReal.rpow_le_rpow (hpt_γ γ) hq.le
    have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow

/-- One contraction step: from data `a'` on `range e` of finite norm one finds `f ∈ 𝓕^p_ψ` with
norm `≲ ‖a'‖` that interpolates `a'` up to an error of half its size. -/
lemma exists_contraction_step {ψ : ℂ → ℝ} {M M₀ θ : ℝ} (hM₀ : 0 < M₀) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : interpConst ψ p Γ < ENNReal.ofReal M₀) {e : Γ → ℂ}
    (he_inj : Function.Injective e) {h : Γ → ℂ → ℂ}
    (hh_re : ∀ γ : Γ, ∀ w ∈ ball (γ : ℂ) 2, |ψ w - ψ γ - (h γ w).re| ≤ 96 * M)
    (he2 : ∀ γ : Γ, dist (e γ) γ < 2) (hθ : 0 ≤ θ)
    (hE : ∀ f : ℂ → ℂ, MemFock ψ p f →
      (if p = ∞ then ⨆ γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
          Real.exp (-ψ (e γ)))
       else (∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ *
          Real.exp (-ψ (e γ))) ^ p.toReal) ^ (1 / p.toReal)) ≤
        ENNReal.ofReal θ * fockNorm ψ p f)
    (hcontr : θ * (M₀ * Real.exp (96 * M)) ≤ 1 / 2) :
    ∀ a' : ℂ → ℂ, seqNorm ψ p (Set.range e) a' < ∞ →
      ∃ f : ℂ → ℂ, MemFock ψ p f ∧
        fockNorm ψ p f ≤ ENNReal.ofReal (M₀ * Real.exp (96 * M)) * seqNorm ψ p (Set.range e) a' ∧
        seqNorm ψ p (Set.range e) (a' - f) ≤
          ENNReal.ofReal (1 / 2) * seqNorm ψ p (Set.range e) a' := by
  intro a' ha'
  have ha_le := seqNorm_transportedData_le hp he_inj hh_re he2 a'
  have ha_fin : seqNorm ψ p Γ (transportedData e h a') < ∞ :=
    ha_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
  obtain ⟨f, hf, hfa, hf_norm⟩ := mem_interpConst_set_of_lt hI _ ha_fin
  have hf_le : fockNorm ψ p f ≤
      ENNReal.ofReal (M₀ * Real.exp (96 * M)) * seqNorm ψ p (Set.range e) a' := by
    refine hf_norm.trans ?_
    rw [ENNReal.ofReal_mul hM₀.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left ha_le zero_le
  refine ⟨f, hf, hf_le, ?_⟩
  have heq_res : ∀ γ : Γ, ‖(a' - f) (e γ)‖ =
      ‖f (e γ) - f γ * Complex.exp (h γ (e γ))‖ := fun γ ↦ by
    have h1 : f γ = a' (e γ) * Complex.exp (-h γ (e γ)) := by
      rw [hfa γ.1 γ.2]; simp [transportedData, γ.2]
    have h2 : f γ * Complex.exp (h γ (e γ)) = a' (e γ) := by
      rw [h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [Pi.sub_apply, h2, norm_sub_rev]
  rw [seqNorm_range_eq he_inj (a' - f)]
  simp_rw [heq_res]
  refine (hE f hf).trans ?_
  refine (mul_le_mul_of_nonneg_left hf_le zero_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hθ]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcontr) zero_le

/-- Iterating a contraction step produces a sequence `f_k` with geometrically decaying norms whose
partial sums approximate the data with geometrically decaying error. -/
lemma exists_geometric_decomposition {ψ : ℂ → ℝ} {p : ℝ≥0∞} {S : Set ℂ} {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hstep : ∀ a' : ℂ → ℂ, seqNorm ψ p S a' < ∞ →
      ∃ f : ℂ → ℂ, MemFock ψ p f ∧ fockNorm ψ p f ≤ ENNReal.ofReal K₀ * seqNorm ψ p S a' ∧
        seqNorm ψ p S (a' - f) ≤ ENNReal.ofReal (1 / 2) * seqNorm ψ p S a')
    (a' : ℂ → ℂ) (ha' : seqNorm ψ p S a' < ∞) :
    ∃ f_seq : ℕ → ℂ → ℂ, ∀ k : ℕ,
      seqNorm ψ p S (fun z ↦ a' z - ∑ j ∈ Finset.range k, f_seq j z) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * seqNorm ψ p S a' ∧
      MemFock ψ p (f_seq k) ∧
      fockNorm ψ p (f_seq k) ≤ ENNReal.ofReal (K₀ * (1 / 2 : ℝ) ^ k) * seqNorm ψ p S a' := by
  let step : (ℂ → ℂ) → (ℂ → ℂ) := fun u ↦
    if hu : seqNorm ψ p S u < ∞ then Classical.choose (hstep u hu) else 0
  let a_seq : ℕ → ℂ → ℂ := Nat.rec a' fun _ u ↦ u - step u
  let f_seq : ℕ → ℂ → ℂ := fun k ↦ step (a_seq k)
  have hind : ∀ k : ℕ,
      seqNorm ψ p S (a_seq k) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * seqNorm ψ p S a' ∧
      MemFock ψ p (f_seq k) ∧
      fockNorm ψ p (f_seq k) ≤
        ENNReal.ofReal (K₀ * (1 / 2 : ℝ) ^ k) *
          seqNorm ψ p S a' ∧
      (∀ z, a_seq k z = a' z - ∑ j ∈ Finset.range k, f_seq j z) := by
    intro k
    induction k with
    | zero =>
      have ha0 : seqNorm ψ p S (a_seq 0) < ∞ := ha'
      have hs0 := Classical.choose_spec (hstep (a_seq 0) ha0)
      have hf0_eq : f_seq 0 = Classical.choose (hstep (a_seq 0) ha0) := by
        simp only [f_seq, step, ha0, ↓reduceDIte]
      refine ⟨by simp [a_seq], ?_, ?_, fun z ↦ by simp [a_seq]⟩
      · rw [hf0_eq]; exact hs0.1
      · rw [hf0_eq]; simpa [a_seq] using hs0.2.1
    | succ k ih =>
      have hak_fin : seqNorm ψ p S (a_seq k) < ∞ :=
        ih.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
      have hsk := Classical.choose_spec (hstep (a_seq k) hak_fin)
      have hfk_eq : f_seq k = Classical.choose (hstep (a_seq k) hak_fin) := by
        simp only [f_seq, step, hak_fin, ↓reduceDIte]
      have ha_succ : a_seq (k + 1) = a_seq k - f_seq k := rfl
      have ha_norm : seqNorm ψ p S (a_seq (k + 1)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * seqNorm ψ p S a' := by
        rw [ha_succ, hfk_eq]
        refine hsk.2.2.trans ((mul_le_mul_of_nonneg_left ih.1 zero_le).trans ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ']
      have ha_succ_fin : seqNorm ψ p S (a_seq (k + 1)) < ∞ :=
        ha_norm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
      have hsk1 := Classical.choose_spec (hstep (a_seq (k + 1)) ha_succ_fin)
      have hfk1_eq : f_seq (k + 1) = Classical.choose (hstep (a_seq (k + 1)) ha_succ_fin) := by
        simp only [f_seq, step, ha_succ_fin, ↓reduceDIte]
      refine ⟨ha_norm, ?_, ?_, fun z ↦ ?_⟩
      · rw [hfk1_eq]; exact hsk1.1
      · rw [hfk1_eq]
        refine hsk1.2.1.trans ((mul_le_mul_of_nonneg_left ha_norm zero_le).trans ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      · rw [ha_succ, Pi.sub_apply, ih.2.2.2 z, Finset.sum_range_succ]; ring
  refine ⟨f_seq, fun k ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hind k
  have h5 : a_seq k = fun z ↦ a' z - ∑ j ∈ Finset.range k, f_seq j z := funext h4
  exact ⟨h5 ▸ h1, h2, h3⟩

/-- Geometric iteration of a contraction step yields an interpolant of norm `≤ 2 K₀ ‖a'‖`. -/
lemma exists_interpolant_of_contraction_step {ψ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hψ_bw : IsBoundedLapWeight ψ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {S : Set ℂ} {K₀ : ℝ}
    (hK₀ : 0 ≤ K₀)
    (hstep : ∀ a' : ℂ → ℂ, seqNorm ψ p S a' < ∞ →
      ∃ f : ℂ → ℂ, MemFock ψ p f ∧ fockNorm ψ p f ≤ ENNReal.ofReal K₀ * seqNorm ψ p S a' ∧
        seqNorm ψ p S (a' - f) ≤ ENNReal.ofReal (1 / 2) * seqNorm ψ p S a')
    (a' : ℂ → ℂ) (ha' : seqNorm ψ p S a' < ∞) :
    ∃ f : ℂ → ℂ, MemFock ψ p f ∧ (∀ w ∈ S, f w = a' w) ∧
      fockNorm ψ p f ≤ ENNReal.ofReal (2 * K₀) * seqNorm ψ p S a' := by
  obtain ⟨f_seq, hind⟩ := exists_geometric_decomposition hK₀ hstep a' ha'
  let a_seq : ℕ → ℂ → ℂ := fun N z ↦ a' z - ∑ j ∈ Finset.range N, f_seq j z
  have hsum_f : (∑' k : ℕ, fockNorm ψ p (f_seq k)) ≤
      ENNReal.ofReal (2 * K₀) * seqNorm ψ p S a' := by
    calc ∑' k : ℕ, fockNorm ψ p (f_seq k)
        ≤ ∑' k : ℕ, ENNReal.ofReal (K₀ * (1 / 2 : ℝ) ^ k) *
            seqNorm ψ p S a' := tsum_le_tsum fun k ↦ (hind k).2.2
      _ = (∑' k : ℕ, ENNReal.ofReal (K₀ * (1 / 2 : ℝ) ^ k)) *
            seqNorm ψ p S a' := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' k : ℕ, K₀ * (1 / 2 : ℝ) ^ k) *
            seqNorm ψ p S a' := by
          congr 1
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)).symm
      _ = ENNReal.ofReal (2 * K₀) * seqNorm ψ p S a' := by
          rw [tsum_mul_left, tsum_geometric_two]
          congr 2; ring
  have hsum_lt : (∑' k : ℕ, fockNorm ψ p (f_seq k)) < ∞ :=
    hsum_f.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
  obtain ⟨hf_mem, hf_norm, hf_loc⟩ := fock_tsum_memFock hψ_bw hp (fun k ↦ (hind k).2.1) hsum_lt
  refine ⟨fun z ↦ ∑' k : ℕ, f_seq k z, hf_mem, fun w hw ↦ ?_, hf_norm.trans hsum_f⟩
  have ha_tend : Tendsto (fun N : ℕ ↦ a_seq N w) atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ, ‖a_seq N w‖ ≤
        (1 / 2 : ℝ) ^ N * (seqNorm ψ p S a').toReal * Real.exp (ψ w) := fun N ↦ by
      have h1 := (seqNorm_apply_le hp (a_seq N) hw).trans (hind N).1
      rw [← ENNReal.ofReal_toReal ha'.ne, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ψ w)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (1 / 2 : ℝ) ^ N * (seqNorm ψ p S a').toReal * Real.exp (ψ w))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const _).mul_const _
    exact squeeze_zero_norm hbound hlim_rhs
  have ha_tend2 : Tendsto (fun N : ℕ ↦ a_seq N w) atTop
      (𝓝 (a' w - ∑' k : ℕ, f_seq k w)) := by
    have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f_seq k w) atTop
        (𝓝 (∑' k : ℕ, f_seq k w)) :=
      hf_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w)
    exact (tendsto_const_nhds.sub hlim_sum).congr fun N ↦ rfl
  have heq0 : a' w - ∑' k : ℕ, f_seq k w = 0 := tendsto_nhds_unique ha_tend2 ha_tend
  exact (sub_eq_zero.mp heq0).symm

/-- Transfer of an interpolation property between two comparable weights `φ` and `ψ`
(`|ψ - φ| ≤ M`): a bound `C_ψ` for `ψ` gives the bound `e^{2M} C_ψ` for `φ`. -/
lemma interpolant_of_comparable {φ ψ : ℂ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) {M : ℝ}
    (hsub : ∀ z, |ψ z - φ z| ≤ M) (hsub' : ∀ z, |φ z - ψ z| ≤ M) (p : ℝ≥0∞) {S : Set ℂ}
    {C_ψ : ℝ} (hC_ψ : 0 ≤ C_ψ)
    (hψ_int : ∀ a : ℂ → ℂ, seqNorm ψ p S a < ∞ →
      ∃ f : ℂ → ℂ, MemFock ψ p f ∧ (∀ w ∈ S, f w = a w) ∧
        fockNorm ψ p f ≤ ENNReal.ofReal C_ψ * seqNorm ψ p S a)
    (a : ℂ → ℂ) (ha : seqNorm φ p S a < ∞) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ w ∈ S, f w = a w) ∧
      fockNorm φ p f ≤ ENNReal.ofReal (Real.exp (2 * M) * C_ψ) * seqNorm φ p S a := by
  have haψ : seqNorm ψ p S a ≤ ENNReal.ofReal (Real.exp M) * seqNorm φ p S a :=
    seqNorm_le_of_abs_sub_le hsub p S a
  obtain ⟨f, hfψ, hfa, hf_norm⟩ :=
    hψ_int a (haψ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha))
  have hfφ : MemFock φ p f := (memFock_iff_of_abs_sub_le hψ hφ hsub p f).mp hfψ
  refine ⟨f, hfφ, hfa, ?_⟩
  calc fockNorm φ p f
      ≤ ENNReal.ofReal (Real.exp M) * fockNorm ψ p f := fockNorm_le_of_abs_sub_le hφ hψ hsub' p f
    _ ≤ ENNReal.ofReal (Real.exp M) * (ENNReal.ofReal C_ψ * seqNorm ψ p S a) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp M) *
          (ENNReal.ofReal C_ψ * (ENNReal.ofReal (Real.exp M) * seqNorm φ p S a)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (2 * M) * C_ψ) * seqNorm φ p S a := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [mul_right_comm (Real.exp M), ← Real.exp_add, two_mul]

end BD
