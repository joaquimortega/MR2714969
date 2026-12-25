/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs
public import TesiOrtegaCerda.Chapter2.Complements.InfiniteAreaParseval
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# A Rudin variety of infinite area far from the torus

If `g` is an inner function of the disc which is not a finite Blaschke product, then `∫_𝔻 |g'|²`
is infinite; hence the variety `z₂ = g(z₁) / 2` of the bidisc has infinite area.

## Implementation notes

* SIMPLIFICATION: the thesis quotes Frostman's theorem.  Here, if `∫_𝔻 |g'|²` is finite then
  `|g| → 1` uniformly at the circle, by Parseval's identity for `η ↦ g(r φ_z(η)) - g(r z)`, where
  `φ_z` is the disc involution; then `g` has finitely many zeros and the maximum principle shows
  that `g` is a finite Blaschke product.  No Littlewood–Paley formula is used.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal Topology ComplexConjugate Real

@[expose] public noncomputable section

namespace Tesi.Chapter2

/-- `g` is an **inner function** of the disc: holomorphic, `|g| ≤ 1`, with radial limits of modulus
`1` at almost every point of the circle. -/
structure IsInnerFunction (g : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ g (ball 0 1)
  norm_le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1
  tendsto_norm : ∀ᵐ t : ℝ, Tendsto (fun r : ℝ ↦ ‖g (circleMap 0 r t)‖) (𝓝[<] 1) (𝓝 1)

/-- `g` is a **finite Blaschke product** on the disc (constants of modulus `1` included). -/
def IsFiniteBlaschke (g : ℂ → ℂ) : Prop :=
  ∃ (c : ℂ) (n : ℕ) (a : Fin n → ℂ), ‖c‖ = 1 ∧ (∀ i, ‖a i‖ < 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, g z = c * ∏ i, (z - a i) / (1 - conj (a i) * z)

/-! ### The example `exp(-(1 + z) / (1 - z))` -/

private theorem re_neg_div (z : ℂ) :
    (-(1 + z) / (1 - z)).re = -(1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.div_re, ← add_div]
  congr 1
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.sub_re, Complex.neg_im,
    Complex.add_im, Complex.one_im, Complex.sub_im, Complex.normSq_apply]
  ring

private theorem norm_exp_example (z : ℂ) :
    ‖Complex.exp (-(1 + z) / (1 - z))‖ =
      Real.exp (-(1 - ‖z‖ ^ 2) / Complex.normSq (1 - z)) := by
  rw [Complex.norm_exp, re_neg_div]

/-- There are such functions: `g(z) = exp(-(1 + z) / (1 - z))`. -/
theorem exists_innerFunction_not_finiteBlaschke :
    IsInnerFunction (fun z ↦ Complex.exp (-(1 + z) / (1 - z))) ∧
      ¬ IsFiniteBlaschke (fun z ↦ Complex.exp (-(1 + z) / (1 - z))) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h ↦ by
    rw [mem_ball_zero_iff, ← sub_eq_zero.1 h, norm_one] at hz
    exact lt_irrefl _ hz
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have := hne z hz
    exact (DifferentiableAt.cexp (by fun_prop (disch := assumption))).differentiableWithinAt
  · intro z hz
    rw [norm_exp_example, Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
    have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le
    linarith
  · have hcount : {t : ℝ | circleMap 0 1 t = 1}.Countable := by
      refine (countable_range fun n : ℤ ↦ (n : ℝ) * (2 * π)).mono fun t ht ↦ ?_
      have h : Complex.exp ((t : ℂ) * I) = 1 := by simpa [circleMap] using ht
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simpa using this.symm
    filter_upwards [hcount.ae_notMem volume] with t ht
    have h1 : (1 : ℂ) - circleMap 0 1 t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have hc : Continuous fun r : ℝ ↦ circleMap 0 r t := by
      unfold circleMap
      fun_prop
    have hlim : Tendsto (fun r : ℝ ↦
        Real.exp (-(1 - ‖circleMap 0 r t‖ ^ 2) / Complex.normSq (1 - circleMap 0 r t)))
        (𝓝 1) (𝓝 (Real.exp (-(1 - ‖circleMap 0 1 t‖ ^ 2) /
          Complex.normSq (1 - circleMap 0 1 t)))) := by
      refine (Real.continuous_exp.tendsto _).comp (Tendsto.div ?_ ?_ ?_)
      · exact ((continuous_const.sub (hc.norm.pow 2)).neg).tendsto _
      · exact (Complex.continuous_normSq.comp (continuous_const.sub hc)).tendsto _
      · exact (Complex.normSq_pos.2 h1).ne'
    have h0 : Real.exp (-(1 - ‖circleMap 0 1 t‖ ^ 2) / Complex.normSq (1 - circleMap 0 1 t)) =
        1 := by simp
    rw [h0] at hlim
    simp only [norm_exp_example]
    exact hlim.mono_left nhdsWithin_le_nhds
  · rintro ⟨c, n, a, hc, ha, h⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · have h0 := congrArg (‖·‖) (h 0 (mem_ball_self zero_lt_one))
      simp [Complex.norm_exp, hc] at h0
    · have h0 := h (a ⟨0, hn⟩) (mem_ball_zero_iff.2 (ha _))
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp), mul_zero] at h0
      exact Complex.exp_ne_zero _ h0

/-! ### The disc involution `φ_z` -/

/-- The involution `η ↦ (z - η) / (1 - z̄ η)` of the disc. -/
private def phi (z η : ℂ) : ℂ := (z - η) / (1 - conj z * η)

private theorem den_ne {z η : ℂ} (hz : ‖z‖ < 1) (hη : ‖η‖ ≤ 1) : 1 - conj z * η ≠ 0 := by
  intro h
  have h1 : ‖conj z * η‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  have := mul_le_of_le_one_right (norm_nonneg z) hη
  linarith

private theorem one_sub_norm_sq_phi {z η : ℂ} (h : 1 - conj z * η ≠ 0) :
    1 - ‖phi z η‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) / ‖1 - conj z * η‖ ^ 2 := by
  have h' : ‖1 - conj z * η‖ ^ 2 ≠ 0 := by positivity
  have key : ‖1 - conj z * η‖ ^ 2 - ‖z - η‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [phi, norm_div, div_pow, ← key, sub_div, div_self h']

private theorem norm_phi_le {z η : ℂ} (hz : ‖z‖ < 1) (hη : ‖η‖ ≤ 1) : ‖phi z η‖ ≤ 1 := by
  have h := one_sub_norm_sq_phi (den_ne hz hη)
  have : 0 ≤ 1 - ‖phi z η‖ ^ 2 := by
    rw [h]
    refine div_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
    · exact sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz.le)
    · exact sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hη)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

private theorem phi_phi {z η : ℂ} (hz : ‖z‖ < 1) (hη : ‖η‖ ≤ 1) : phi z (phi z η) = η := by
  have h1 := den_ne hz hη
  have h3 : 1 - conj z * z ≠ 0 := den_ne hz hz.le
  have e1 : z - phi z η = η * (1 - conj z * z) / (1 - conj z * η) := by
    rw [phi, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  have e2 : 1 - conj z * phi z η = (1 - conj z * z) / (1 - conj z * η) := by
    rw [phi, eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [show phi z (phi z η) = (z - phi z η) / (1 - conj z * phi z η) from rfl, e1, e2,
    div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h3]

private theorem hasDerivAt_phi {z η : ℂ} (h : 1 - conj z * η ≠ 0) :
    HasDerivAt (phi z) ((conj z * z - 1) / (1 - conj z * η) ^ 2) η := by
  have h1 : HasDerivAt (fun w : ℂ ↦ z - w) (-1) η := (hasDerivAt_id η).const_sub z
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 - conj z * w) (-(conj z * 1)) η :=
    ((hasDerivAt_id η).const_mul (conj z)).const_sub 1
  refine (h1.div h2 h).congr_deriv ?_
  ring

private theorem norm_deriv_phi {z η : ℂ} (hz : ‖z‖ < 1) (hη : ‖η‖ < 1) :
    ‖(conj z * z - 1) / (1 - conj z * η) ^ 2‖ = (1 - ‖phi z η‖ ^ 2) / (1 - ‖η‖ ^ 2) := by
  have h := den_ne hz hη.le
  have h1 : 1 - ‖η‖ ^ 2 ≠ 0 := by
    have : ‖η‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hη two_ne_zero
    linarith
  have h2 : ‖conj z * z - 1‖ = 1 - ‖z‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonpos, neg_sub]
    exact sub_nonpos.2 (pow_le_one₀ (norm_nonneg _) hz.le)
  have h3 : ‖1 - conj z * η‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [one_sub_norm_sq_phi h, norm_div, norm_pow, h2]
  field_simp

/-! ### The angle of `φ_z(e^{iθ})` -/

private def tau (z : ℂ) (θ : ℝ) : ℝ := θ + π + 2 * arg (1 - z * Complex.exp (-(θ * I)))

private theorem den_slit {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    1 - z * Complex.exp (-(θ * I)) ∈ slitPlane := by
  refine Or.inl ?_
  have h : ‖z * Complex.exp (-(θ * I))‖ = ‖z‖ := by
    rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have := (re_le_norm (z * Complex.exp (-(θ * I)))).trans_eq h
  rw [sub_re, one_re]
  linarith

private theorem phi_circleMap {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    phi z (circleMap 0 1 θ) = circleMap 0 1 (tau z θ) := by
  set w := 1 - z * Complex.exp (-(θ * I)) with hw
  have hw0 : w ≠ 0 := slitPlane_ne_zero (den_slit hz θ)
  have hconj : 1 - conj z * Complex.exp (θ * I) = conj w := by
    rw [hw, map_sub, map_one, map_mul, ← Complex.exp_conj]
    simp
  have he : Complex.exp ((arg w : ℂ) * I) * Complex.exp ((arg w : ℂ) * I) = w / conj w := by
    have hp := Complex.norm_mul_exp_arg_mul_I w
    have hq : (‖w‖ : ℂ) * Complex.exp (-((arg w : ℂ) * I)) = conj w := by
      conv_rhs => rw [← hp]
      rw [map_mul, ← Complex.exp_conj]
      simp
    have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
    conv_rhs => rw [← hq]
    conv_rhs => arg 1; rw [← hp]
    rw [mul_div_mul_left _ _ hn, ← Complex.exp_sub]
    rw [sub_neg_eq_add, Complex.exp_add]
  have hτ : Complex.exp ((tau z θ : ℂ) * I) = -(Complex.exp (θ * I) * (w / conj w)) := by
    rw [← he, tau, ← hw]
    push_cast
    rw [show ((θ : ℂ) + π + 2 * (arg w : ℂ)) * I =
        θ * I + π * I + ((arg w : ℂ) * I + (arg w : ℂ) * I) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hc : ∀ t : ℝ, circleMap 0 1 t = Complex.exp (t * I) := fun t ↦ by simp [circleMap]
  have hee : Complex.exp (-(θ * I)) * Complex.exp (θ * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hc, hc, hτ, phi, hconj, ← mul_div_assoc, ← neg_div]
  congr 1
  rw [hw]
  linear_combination (-z) * hee

private theorem ae_tau {z : ℂ} (hz : ‖z‖ < 1) {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, P t) :
    ∀ᵐ θ : ℝ, P (tau z θ) := by
  have hd : Differentiable ℝ (tau z) := fun θ ↦ by
    have h1 : DifferentiableAt ℝ (fun θ : ℝ ↦ 1 - z * Complex.exp (-(θ * I))) θ := by
      have : Differentiable ℝ fun θ : ℝ ↦ (θ : ℂ) := Complex.ofRealCLM.differentiable
      fun_prop
    have h3 : DifferentiableAt ℝ (fun θ : ℝ ↦ log (1 - z * Complex.exp (-(θ * I)))) θ :=
      (h1.hasDerivAt.clog_real (den_slit hz θ)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun θ : ℝ ↦ (log (1 - z * Complex.exp (-(θ * I)))).im) θ :=
      Complex.imCLM.differentiableAt.comp θ h3
    simp only [log_im] at h2
    unfold tau
    fun_prop
  set B := {t : ℝ | ¬ P t}
  have hB0 : volume B = 0 := ae_iff.1 hP
  have himg : volume (tau z '' B) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn hB0
  have hU : volume (⋃ k : ℤ, (fun x ↦ x + k * (2 * π)) ⁻¹' (tau z '' B)) = 0 :=
    measure_iUnion_null fun k ↦ by rw [measure_preimage_add_right]; exact himg
  refine ae_iff.2 (measure_mono_null (fun θ hθ ↦ ?_) hU)
  have h1 : ‖circleMap 0 1 θ‖ ≤ 1 := by simp
  have h2 : circleMap 0 1 (tau z (tau z θ)) = circleMap 0 1 θ := by
    rw [← phi_circleMap hz, ← phi_circleMap hz, phi_phi hz h1]
  have h3 : Complex.exp ((tau z (tau z θ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    simpa [circleMap] using h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h4 : tau z (tau z θ) = θ + n * (2 * π) := by
    simpa using congrArg Complex.im hn
  exact mem_iUnion.2 ⟨n, tau z θ, hθ, h4⟩

/-! ### Finite Dirichlet integral -/

variable {g : ℂ → ℂ}

/-- The sub-mean value inequality for `|g'|²` on a disc. -/
private theorem pi_mul_norm_deriv_sq_le (hg : DifferentiableOn ℂ g (ball 0 1)) {v : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : closedBall v ρ ⊆ ball 0 1) :
    π * ρ ^ 2 * ‖deriv g v‖ ^ 2 ≤ ∫ w in ball v ρ, ‖deriv g w‖ ^ 2 := by
  have hd : DifferentiableOn ℂ (fun w ↦ deriv g w ^ 2) (ball 0 1) := (hg.deriv isOpen_ball).pow 2
  have hc : ContinuousOn (fun w ↦ ‖deriv g w‖ ^ 2) (closedBall v ρ) :=
    ((hg.deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2
  have hint : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball v ρ) :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage v hρ.le hint]
  have hmean : ∀ s ∈ Icc (0 : ℝ) ρ, ‖deriv g v‖ ^ 2 ≤
      Real.circleAverage (fun w ↦ ‖deriv g w‖ ^ 2) v s := fun s hs ↦ by
    have hsub' : closedBall v |s| ⊆ ball 0 1 := by
      rw [abs_of_nonneg hs.1]
      exact (closedBall_subset_closedBall hs.2).trans hsub
    have h1 : Real.circleAverage (fun w ↦ deriv g w ^ 2) v s = deriv g v ^ 2 :=
      DiffContOnCl.circleAverage
        ((hd.mono hsub').diffContOnCl_ball (Subset.refl _))
    have h2 := congrArg (‖·‖) h1
    simp only [norm_pow] at h2
    rw [← h2]
    unfold Real.circleAverage
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
      (by simp only [norm_pow])
  have hcont : ContinuousOn (fun s ↦ (2 * π * s) •
      Real.circleAverage (fun w ↦ ‖deriv g w‖ ^ 2) v s) (uIcc 0 ρ) := by
    rw [uIcc_of_le hρ.le]
    refine (by fun_prop : Continuous fun s : ℝ ↦ 2 * π * s).continuousOn.smul ?_
    unfold Real.circleAverage
    refine ContinuousOn.fun_const_smul ?_ (2 * π)⁻¹
    have hm : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ θ, circleMap v s θ ∈ closedBall v ρ := fun s hs θ ↦ by
      rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
        abs_of_nonneg hs.1]
      exact hs.2
    have hF : ContinuousOn (Function.uncurry fun s θ : ℝ ↦ ‖deriv g (circleMap v s θ)‖ ^ 2)
        (Icc 0 ρ ×ˢ univ) := by
      refine hc.comp (by unfold circleMap; fun_prop) fun p hp ↦ hm p.1 hp.1 p.2
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    exact hF.comp_continuous (f := fun p : Icc (0 : ℝ) ρ × ℝ ↦ ((p.1 : ℝ), p.2))
      (by fun_prop) fun p ↦ ⟨p.1.property, mem_univ _⟩
  have e : π * ρ ^ 2 * ‖deriv g v‖ ^ 2 = ∫ s in (0 : ℝ)..ρ, 2 * π * s * ‖deriv g v‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [e]
  refine intervalIntegral.integral_mono_on hρ.le
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hcont.intervalIntegrable fun s hs ↦ ?_
  rw [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hmean s hs) (by have := hs.1; positivity)

/-- A function with finite Dirichlet integral is in the little Bloch space. -/
private theorem little_bloch (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball 0 1)) {β : ℝ} (hβ : 0 < β) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ v : ℂ, s < ‖v‖ → ‖v‖ < 1 →
      ‖deriv g v‖ * (1 - ‖v‖ ^ 2) ≤ β := by
  set A : ℕ → Set ℂ := fun n ↦ ball 0 1 \ closedBall 0 (1 - 1 / (n + 1 : ℝ))
  have hlim : Tendsto (fun n ↦ ∫ w in A n, ‖deriv g w‖ ^ 2) atTop (𝓝 0) := by
    have hanti : Antitone A := fun m n hmn ↦ by
      refine sdiff_subset_sdiff_right (closedBall_subset_closedBall ?_)
      gcongr
    have hempty : ⋂ n, A n = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw ↦ ?_
      rw [mem_iInter] at hw
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hw 0).1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
      refine (hw n).2 (mem_closedBall_zero_iff.2 ?_)
      linarith
    have := tendsto_setIntegral_of_antitone (μ := volume) (f := fun w ↦ ‖deriv g w‖ ^ 2)
      (fun n ↦ measurableSet_ball.diff measurableSet_closedBall) hanti
      ⟨0, hi.mono_set sdiff_subset⟩
    rw [hempty, setIntegral_empty] at this
    exact this
  have hpos : (0 : ℝ) < π * β ^ 2 / 16 := by positivity
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  set t : ℝ := 1 - 1 / (n + 1 : ℝ) with ht
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, div_le_one (by positivity)]
    simp
  have ht1 : t < 1 := by
    rw [ht]
    exact sub_lt_self _ (by positivity)
  refine ⟨(2 * t + 1) / 3, by positivity, by linarith, fun v hv hv1 ↦ ?_⟩
  set ρ := (1 - ‖v‖) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hsub : closedBall v ρ ⊆ ball 0 1 := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w v
    linarith
  have hsubA : ball v ρ ⊆ A n := fun w hw ↦ by
    refine ⟨hsub (ball_subset_closedBall hw), fun h ↦ ?_⟩
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
    rw [mem_closedBall_zero_iff, ← ht] at h
    have := norm_le_norm_add_norm_sub' v w
    linarith
  have h1 : π * ρ ^ 2 * ‖deriv g v‖ ^ 2 ≤ π * β ^ 2 / 16 := by
    refine (pi_mul_norm_deriv_sq_le hg hρ0 hsub).trans (le_trans ?_ hn.le)
    exact setIntegral_mono_set (hi.mono_set sdiff_subset)
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsubA)
  have h2 : (ρ * ‖deriv g v‖) ^ 2 ≤ (β / 4) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ Real.pi_pos
    calc π * (ρ * ‖deriv g v‖) ^ 2 = π * ρ ^ 2 * ‖deriv g v‖ ^ 2 := by ring
      _ ≤ π * β ^ 2 / 16 := h1
      _ = π * (β / 4) ^ 2 := by ring
  have h3 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have h4 : 1 - ‖v‖ ^ 2 ≤ 4 * ρ := by
    rw [hρ]
    nlinarith [sq_nonneg (1 - ‖v‖)]
  calc ‖deriv g v‖ * (1 - ‖v‖ ^ 2) ≤ ‖deriv g v‖ * (4 * ρ) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = 4 * (ρ * ‖deriv g v‖) := by ring
    _ ≤ β := by linarith

/-- The bound on `‖h‖` on the circle of radius `1/2`, for `h(η) = g(r φ_z η) - g(r z)`. -/
private theorem norm_le_of_deriv_comp_phi {β s0 r R : ℝ} (hβ : 0 ≤ β)
    (hbl : ∀ v : ℂ, s0 < ‖v‖ → ‖v‖ < 1 → ‖deriv g v‖ * (1 - ‖v‖ ^ 2) ≤ β) {z : ℂ}
    (hz : ‖z‖ < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hrs : ∀ η : ℂ, ‖η‖ ≤ 1 / 2 → s0 < r * ‖phi z η‖) (hR1 : 1 < R) {h : ℂ → ℂ} (h0 : h 0 = 0)
    (hcomp : ∀ η ∈ ball (0 : ℂ) R, HasDerivAt h
      (deriv g (r * phi z η) * (r * ((conj z * z - 1) / (1 - conj z * η) ^ 2))) η)
    {w : ℂ} (hw : ‖w‖ = 1 / 2) : ‖h w‖ ≤ β := by
  set f : ℂ → ℂ := fun η ↦ r * phi z η with hf
  have hfmem : ∀ η : ℂ, ‖η‖ ≤ 1 → ‖f η‖ < 1 := fun η hη ↦ by
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (norm_phi_le hz hη)).trans_lt hr1
  have h1R : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR1.le
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 R :=
    (closedBall_subset_ball (by norm_num)).trans h1R
  have hder : ∀ η ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv h η‖ ≤ 4 / 3 * β := fun η hη ↦ by
    have hηR := hsub hη
    rw [mem_closedBall_zero_iff] at hη
    have hη1 : ‖η‖ < 1 := hη.trans_lt (by norm_num)
    have hη2 : (3 / 4 : ℝ) ≤ 1 - ‖η‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hη 2
      norm_num at this
      linarith
    have hv1 : ‖f η‖ < 1 := hfmem η hη1.le
    have hnf : ‖f η‖ = r * ‖phi z η‖ := by
      simp only [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hB := hbl (f η) (hnf ▸ hrs η hη) hv1
    have hφ : 0 ≤ 1 - ‖phi z η‖ ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (norm_phi_le hz hη1.le))
    have hle : r * (1 - ‖phi z η‖ ^ 2) ≤ 1 - ‖f η‖ ^ 2 := by
      rw [hnf]
      have h1 : r * (1 - ‖phi z η‖ ^ 2) ≤ 1 - ‖phi z η‖ ^ 2 := mul_le_of_le_one_left hφ hr1.le
      have h2 : (r * ‖phi z η‖) ^ 2 ≤ ‖phi z η‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hr1.le) 2
      linarith
    rw [(hcomp η hηR).deriv, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, norm_deriv_phi hz hη1, ← mul_div_assoc, ← mul_div_assoc,
      div_le_iff₀ (lt_of_lt_of_le (by norm_num) hη2)]
    calc ‖deriv g (f η)‖ * (r * (1 - ‖phi z η‖ ^ 2))
        ≤ ‖deriv g (f η)‖ * (1 - ‖f η‖ ^ 2) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ β := hB
      _ ≤ 4 / 3 * β * (1 - ‖η‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hη2 hβ
        linarith
  have := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun η hη ↦ (hcomp η (hsub hη)).differentiableAt) hder
    (mem_closedBall_self (by norm_num)) (mem_closedBall_zero_iff.2 hw.le)
  rw [h0, sub_zero, sub_zero, hw] at this
  linarith

/-- The Dirichlet integral of `g ∘ f` over the disc is at most that of `g`, for injective `f`. -/
private theorem integral_norm_deriv_comp_sq_le
    (hi : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball 0 1)) {f h f' : ℂ → ℂ}
    (hf : ∀ η ∈ ball (0 : ℂ) 1, HasDerivAt f (f' η) η)
    (hh : ∀ η ∈ ball (0 : ℂ) 1, HasDerivAt h (deriv g (f η) * f' η) η)
    (hinj : InjOn f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    ∫ η in ball (0 : ℂ) 1, ‖deriv h η‖ ^ 2 ≤ ∫ w in ball (0 : ℂ) 1, ‖deriv g w‖ ^ 2 := by
  have hfdiff : ∀ η ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f η := fun η hη ↦
    (hf η hη).differentiableAt
  have key := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hfdiff measurableSet_ball
    hinj (fun w ↦ ‖deriv g w‖ₑ ^ 2)
  have hconv : ∀ (u : ℂ → ℂ) (S : Set ℂ),
      ∫ w in S, ‖deriv u w‖ ^ 2 = (∫⁻ w in S, ‖deriv u w‖ₑ ^ 2).toReal := fun u S ↦ by
    rw [← integral_toReal ((measurable_deriv u).eNorm.pow_const 2).aemeasurable
      (.of_forall fun _ ↦ by finiteness)]
    simp
  have hfin : ∫⁻ w in ball (0 : ℂ) 1, ‖deriv g w‖ₑ ^ 2 ≠ ∞ := by
    have := hi.hasFiniteIntegral
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun w ↦ ?_) this)
    simp
  rw [hconv h, hconv g]
  refine ENNReal.toReal_mono hfin ?_
  have e : ∫⁻ η in ball (0 : ℂ) 1, ‖deriv h η‖ₑ ^ 2 =
      ∫⁻ w in f '' ball 0 1, ‖deriv g w‖ₑ ^ 2 := by
    rw [key]
    refine setLIntegral_congr_fun measurableSet_ball fun η hη ↦ ?_
    rw [(hh η hη).deriv, (hf η hη).deriv, eNorm_mul, mul_pow, mul_comm]
  rw [e]
  exact lintegral_mono_set hmaps.image_subset

/-- The mean of `‖c + h‖²` for a holomorphic `h` which vanishes at the centre. -/
private theorem circleAverage_norm_const_add_sq {h : ℂ → ℂ} {R : ℝ} (hR1 : 1 < R)
    (hhd : DifferentiableOn ℂ h (ball 0 R)) (h0 : h 0 = 0) (c : ℂ) :
    Real.circleAverage (fun η ↦ ‖c + h η‖ ^ 2) 0 1 =
      ‖c‖ ^ 2 + Real.circleAverage (fun η ↦ ‖h η‖ ^ 2) 0 1 := by
  have hcl : closedBall (0 : ℂ) |1| ⊆ ball 0 R := by
    rw [abs_one]
    exact closedBall_subset_ball hR1
  have hmean : Real.circleAverage h 0 1 = 0 :=
    (DiffContOnCl.circleAverage ((hhd.mono hcl).diffContOnCl_ball (Subset.refl _))).trans h0
  have hci : CircleIntegrable h 0 1 :=
    (hhd.continuousOn.mono (sphere_subset_closedBall.trans
      (closedBall_subset_ball hR1))).circleIntegrable zero_le_one
  have hsq : CircleIntegrable (fun η ↦ ‖h η‖ ^ 2) 0 1 :=
    ((hhd.continuousOn.mono (sphere_subset_closedBall.trans
      (closedBall_subset_ball hR1))).norm.pow 2).circleIntegrable zero_le_one
  set L : ℂ →L[ℝ] ℝ := innerSL ℝ c with hL
  have hLi : CircleIntegrable (fun η ↦ 2 * L (h η)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one ?_
    exact continuousOn_const.mul (L.continuous.comp_continuousOn
      (hhd.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR1))))
  have hLavg : Real.circleAverage (fun η ↦ 2 * L (h η)) 0 1 = 0 := by
    have h1 : Real.circleAverage (L ∘ h) 0 1 = L (Real.circleAverage h 0 1) :=
      L.circleAverage_comp_comm hci
    rw [hmean, map_zero] at h1
    have h2 := Real.circleAverage_fun_smul (c := (0 : ℂ)) (R := 1) (a := (2 : ℝ)) (f := L ∘ h)
    simp only [smul_eq_mul, Function.comp_apply] at h2
    rw [h2]
    exact mul_eq_zero_of_right 2 h1
  have e : (fun η ↦ ‖c + h η‖ ^ 2) =
      fun η ↦ (‖h η‖ ^ 2 + 2 * L (h η)) + ‖c‖ ^ 2 := by
    funext η
    rw [norm_add_sq_real, hL, innerSL_apply_apply]
    ring
  have h1 : CircleIntegrable (fun η ↦ ‖h η‖ ^ 2 + 2 * L (h η)) 0 1 := hsq.add hLi
  rw [e, Real.circleAverage_fun_add h1 (circleIntegrable_const _ _ _),
    Real.circleAverage_fun_add hsq hLi, hLavg, Real.circleAverage_const, add_zero, add_comm]

/-- The estimate for `h(η) = g(r φ_z η) - g(r z)`. -/
private theorem circleAverage_comp_le (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball 0 1)) {β s0 : ℝ} (hβ : 0 ≤ β)
    (hbl : ∀ v : ℂ, s0 < ‖v‖ → ‖v‖ < 1 → ‖deriv g v‖ * (1 - ‖v‖ ^ 2) ≤ β) {z : ℂ}
    (hz : ‖z‖ < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hrs : ∀ η : ℂ, ‖η‖ ≤ 1 / 2 → s0 < r * ‖phi z η‖) (N : ℕ) :
    Real.circleAverage (fun η ↦ ‖g (r * phi z η)‖ ^ 2) 0 1 ≤
      ‖g (r * z)‖ ^ 2 +
        (4 ^ N * β ^ 2 + (∫ w in ball (0 : ℂ) 1, ‖deriv g w‖ ^ 2) / (π * (N + 1))) := by
  set f : ℂ → ℂ := fun η ↦ r * phi z η with hf
  have hfmem : ∀ η : ℂ, ‖η‖ ≤ 1 → f η ∈ ball (0 : ℂ) 1 := fun η hη ↦ by
    rw [mem_ball_zero_iff, hf]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (norm_phi_le hz hη)).trans_lt hr1
  have hfd : ∀ η : ℂ, 1 - conj z * η ≠ 0 →
      HasDerivAt f (r * ((conj z * z - 1) / (1 - conj z * η) ^ 2)) η := fun η hη ↦
    (hasDerivAt_phi hη).const_mul (r : ℂ)
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧
      ∀ η ∈ ball (0 : ℂ) R, 1 - conj z * η ≠ 0 ∧ f η ∈ ball (0 : ℂ) 1 := by
    have hO : IsOpen {η : ℂ | 1 - conj z * η ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have hcf : ContinuousOn f {η : ℂ | 1 - conj z * η ≠ 0} := fun η hη ↦
      (hfd η hη).continuousAt.continuousWithinAt
    have hU := hcf.isOpen_inter_preimage hO (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU
      fun η hη ↦ by
        rw [mem_closedBall_zero_iff] at hη
        exact ⟨den_ne hz hη, hfmem η hη⟩
    rw [thickening_closedBall hδ zero_le_one] at h
    exact ⟨δ + 1, by linarith, fun η hη ↦ h hη⟩
  set h : ℂ → ℂ := fun η ↦ g (f η) - g (r * z) with hh
  have hcomp : ∀ η ∈ ball (0 : ℂ) R, HasDerivAt h
      (deriv g (f η) * (r * ((conj z * z - 1) / (1 - conj z * η) ^ 2))) η := fun η hη ↦
    ((hg.differentiableAt (isOpen_ball.mem_nhds (hR η hη).2)).hasDerivAt.comp η
      (hfd η (hR η hη).1)).sub_const _
  have hhd : DifferentiableOn ℂ h (ball 0 R) := fun η hη ↦
    (hcomp η hη).differentiableAt.differentiableWithinAt
  have h1R : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR1.le
  have h0 : h 0 = 0 := by simp [hh, hf, phi]
  have hsmall : ∀ w ∈ sphere (0 : ℂ) (1 / 2), ‖h w‖ ≤ β := fun w hw ↦
    norm_le_of_deriv_comp_phi hβ hbl hz hr0 hr1 hrs hR1 h0 hcomp (mem_sphere_zero_iff_norm.1 hw)
  have hinj : InjOn f (ball 0 1) := fun a ha b hb hab ↦ by
    rw [mem_ball_zero_iff] at ha hb
    have h1 : phi z a = phi z b := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') hab
    rw [← phi_phi hz ha.le, h1, phi_phi hz hb.le]
  have hD : ∫ η in ball (0 : ℂ) 1, ‖deriv h η‖ ^ 2 ≤ ∫ w in ball (0 : ℂ) 1, ‖deriv g w‖ ^ 2 :=
    integral_norm_deriv_comp_sq_le hi (fun η hη ↦ hfd η (hR η (h1R hη)).1)
      (fun η hη ↦ hcomp η (h1R hη)) hinj fun η hη ↦ (hR η (h1R hη)).2
  have hmain := circleAverage_norm_sq_le hhd hR1 hsmall hD N
  have e : (fun η ↦ ‖g (r * phi z η)‖ ^ 2) = fun η ↦ ‖g (r * z) + h η‖ ^ 2 := by
    funext η
    have h1 : g (r * phi z η) = g (r * z) + h η := by simp [hh, hf]
    rw [h1]
  rw [e, circleAverage_norm_const_add_sq hR1 hhd h0]
  exact add_le_add le_rfl hmain

/-- The means of `‖g (r φ_z η)‖²` tend to `1`. -/
private theorem tendsto_circleAverage_comp (hg : IsInnerFunction g) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun r : ℝ ↦ Real.circleAverage (fun η ↦ ‖g (r * phi z η)‖ ^ 2) 0 1) (𝓝[<] 1)
      (𝓝 1) := by
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hmem : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ, (r : ℂ) * phi z (circleMap 0 1 θ) ∈ ball (0 : ℂ) 1 :=
    fun r hr θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_right hr.1.le (norm_phi_le hz (by simp))).trans_lt hr.2
  have hae : ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ ↦ ‖g (circleMap 0 r (tau z θ))‖) (𝓝[<] 1) (𝓝 1) :=
    ae_tau hz hg.tendsto_norm
  have hlim : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * π,
      ‖g (r * phi z (circleMap 0 1 θ))‖ ^ 2) (𝓝[<] 1) (𝓝 (∫ _ in (0 : ℝ)..2 * π, (1 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
      intervalIntegrable_const ?_
    · refine hr.mono fun r hr ↦ Continuous.aestronglyMeasurable ?_
      refine (Continuous.norm ?_).pow 2
      refine hg.differentiableOn.continuousOn.comp_continuous ?_ (hmem r hr)
      exact continuous_const.mul ((continuous_const.sub (continuous_circleMap 0 1)).div
        (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 1)))
        fun θ ↦ den_ne hz (by simp))
    · refine hr.mono fun r hr ↦ .of_forall fun θ _ ↦ ?_
      rw [norm_pow, norm_norm]
      exact pow_le_one₀ (norm_nonneg _) (hg.norm_le_one _ (hmem r hr θ))
    · filter_upwards [hae] with θ hθ _
      have e : ∀ r : ℝ, (r : ℂ) * phi z (circleMap 0 1 θ) = circleMap 0 r (tau z θ) := fun r ↦ by
        rw [phi_circleMap hz]
        simp [circleMap]
      simp only [e]
      simpa using hθ.pow 2
  have h := hlim.const_mul (2 * π)⁻¹
  have e : (2 * π)⁻¹ * ∫ _ in (0 : ℝ)..2 * π, (1 : ℝ) = 1 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      inv_mul_cancel₀ Real.two_pi_pos.ne']
  rw [e] at h
  exact h

/-- An inner function with finite Dirichlet integral has modulus tending to `1` uniformly. -/
private theorem uniform_norm_sq (hg : IsInnerFunction g)
    (hi : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → 1 - ε ≤ ‖g z‖ ^ 2 := by
  set D := ∫ w in ball (0 : ℂ) 1, ‖deriv g w‖ ^ 2 with hD
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D / (π * ε))
  have hN' : D / (π * (N + 1)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    have : 0 < π * ε := by positivity
    linarith
  set β := Real.sqrt (ε / (2 * 4 ^ N)) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβ2 : 4 ^ N * β ^ 2 = ε / 2 := by
    rw [hβ, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨s0, hs00, hs01, hbl⟩ := little_bloch hg.differentiableOn hi hβ0
  have hs02 : s0 ^ 2 < 1 := pow_lt_one₀ hs00 hs01 two_ne_zero
  refine ⟨1 - (1 - s0 ^ 2) / 16, by linarith, fun z hzs hz ↦ ?_⟩
  have hz2 : 1 - ‖z‖ ^ 2 ≤ (1 - s0 ^ 2) / 8 := by
    nlinarith [sq_nonneg (1 - ‖z‖)]
  have hphi : ∀ η : ℂ, ‖η‖ ≤ 1 / 2 → (1 + s0 ^ 2) / 2 ≤ ‖phi z η‖ ^ 2 := fun η hη ↦ by
    have hη1 : ‖η‖ ≤ 1 := hη.trans (by norm_num)
    have h := one_sub_norm_sq_phi (den_ne hz hη1)
    have hden : 1 / 2 ≤ ‖1 - conj z * η‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (conj z * η)
      rw [norm_one, norm_mul, RCLike.norm_conj] at h1
      have := mul_le_of_le_one_left (norm_nonneg η) hz.le
      linarith
    have h2 : 1 - ‖phi z η‖ ^ 2 ≤ (1 - ‖z‖ ^ 2) * 4 := by
      have hz0 : 0 ≤ 1 - ‖z‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz.le)
      have hd2 : (1 / 4 : ℝ) ≤ ‖1 - conj z * η‖ ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 2
        norm_num at this ⊢
        linarith
      rw [h, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd2)]
      have h3 : (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 :=
        mul_le_of_le_one_right hz0 (sub_le_self _ (sq_nonneg _))
      have h4 := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hz0 (by norm_num : (0 : ℝ) ≤ 4))
      linarith
    linarith
  have hcont : Continuous fun r : ℝ ↦ r ^ 2 * ((1 + s0 ^ 2) / 2) := by fun_prop
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, s0 ^ 2 < r ^ 2 * ((1 + s0 ^ 2) / 2) := by
    refine nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds ?_))
    linarith
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hgz : Tendsto (fun r : ℝ ↦ ‖g (r * z)‖ ^ 2 + ε) (𝓝[<] 1) (𝓝 (‖g z‖ ^ 2 + ε)) := by
    refine ((Tendsto.norm ?_).pow 2).add_const ε
    have h1 : ContinuousAt g z := (hg.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).continuousAt
    have h2 : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝 1) (𝓝 z) := by
      have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mul_const z
      simpa using this
    exact h1.tendsto.comp (h2.mono_left nhdsWithin_le_nhds)
  have hle := le_of_tendsto_of_tendsto (tendsto_circleAverage_comp hg hz) hgz (by
    filter_upwards [hev, hr] with r h1 h2
    have hrs : ∀ η : ℂ, ‖η‖ ≤ 1 / 2 → s0 < r * ‖phi z η‖ := fun η hη ↦ by
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg h2.1.le (norm_nonneg _)) (h1.trans_le ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hphi η hη) (sq_nonneg _)
    refine (circleAverage_comp_le hg.differentiableOn hi hβ0.le hbl hz h2.1 h2.2 hrs N).trans ?_
    rw [hβ2, ← hD]
    linarith)
  linarith

/-! ### The conclusion -/

private theorem uniform_norm (hg : IsInnerFunction g)
    (hi : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → 1 - ε ≤ ‖g z‖ := by
  obtain ⟨s, hs, h⟩ := uniform_norm_sq hg hi hε
  refine ⟨s, hs, fun z h1 h2 ↦ (h z h1 h2).trans ?_⟩
  exact pow_le_of_le_one (norm_nonneg _) (hg.norm_le_one z (mem_ball_zero_iff.2 h2)) two_ne_zero

/-- A holomorphic `B` of modulus `1` on the circle has modulus tending to `1` uniformly. -/
private theorem uniform_norm_of_sphere {B : ℂ → ℂ} (hB : ContinuousOn B (closedBall 0 1))
    (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → 1 - ε ≤ ‖B z‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hB) ε hε
  refine ⟨max 0 (1 - δ), max_lt zero_lt_one (by linarith), fun z hz hz1 ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hzδ : 1 - δ < ‖z‖ := (le_max_right _ _).trans_lt hz
  set w : ℂ := (‖z‖⁻¹ : ℝ) * z with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hz0.ne']
  have hd : dist z w < δ := by
    have e : w - z = ((‖z‖⁻¹ - 1 : ℝ) : ℂ) * z := by
      rw [hw]
      push_cast
      ring
    have hinv : 0 ≤ ‖z‖⁻¹ - 1 := sub_nonneg.2 (one_le_inv_iff₀.2 ⟨hz0, hz1.le⟩)
    rw [dist_comm, dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv,
      sub_mul, inv_mul_cancel₀ hz0.ne']
    linarith
  have := h z (mem_closedBall_zero_iff.2 hz1.le) w (mem_closedBall_zero_iff.2 hw1.le) hd
  rw [dist_eq_norm] at this
  have h2 := norm_sub_norm_le (B w) (B z)
  rw [norm_sub_rev, h1 w hw1] at h2
  linarith

/-- A holomorphic function of the disc with modulus asymptotically `≤ 1` has modulus `≤ 1`. -/
private theorem norm_le_one_of_uniform {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (h : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → ‖H z‖ ≤ 1 + ε)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖H z‖ ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs, hsH⟩ := h ε hε
  obtain ⟨ρ, h1, h2⟩ := exists_between (max_lt hz hs)
  have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt ((le_max_left _ _).trans_lt h1)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
    ?_ (fun w hw ↦ ?_) (subset_closure ?_)
  · exact (hH.mono (closedBall_subset_ball h2)).diffContOnCl_ball (Subset.refl _)
  · rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hw
    exact hsH w (hw ▸ (le_max_right _ _).trans_lt h1) (hw ▸ h2)
  · exact mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt h1)

/-- A holomorphic function of the disc without zeros for `r ≤ |z| < 1` is, on the closed disc of
radius `r`, a finite Blaschke product times a holomorphic function without zeros. -/
private theorem exists_blaschke_mul_closedBall (hg : DifferentiableOn ℂ g (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hgne : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 → g z ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℂ) (n : ι → ℕ) (K : ℂ → ℂ), (∀ i, ‖b i‖ < r) ∧
      (∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ K z ∧ K z ≠ 0) ∧
        ∀ z : ℂ, ‖z‖ ≤ r → g z = (∏ i, ((z - b i) / (1 - conj (b i) * z)) ^ n i) * K z := by
  have hga : AnalyticOnNhd ℂ g (closedBall 0 r) :=
    (hg.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr1)
  obtain ⟨ι, _, a, n, G, ha, hG, hG0, hfac⟩ := hga.exists_blaschkeProduct_div_mul_eq
    fun w hw ↦ by
      rw [mem_sphere_zero_iff_norm] at hw
      exact hgne w hw.ge (hw ▸ hr1)
  set b : ι → ℂ := fun i ↦ r * a i with hb
  have hbr : ∀ i, ‖b i‖ < r := fun i ↦ by
    simp only [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 (ha i)
  have hb1 : ∀ i, ‖b i‖ < 1 := fun i ↦ (hbr i).trans hr1
  set B : ℂ → ℂ := fun z ↦ ∏ i, ((z - b i) / (1 - conj (b i) * z)) ^ n i with hB
  set K : ℂ → ℂ := fun z ↦ ∏ i, ((1 - conj (b i) * z) / (r * (1 - conj (a i) * (z / r)))) ^ n i
    with hK
  have hd1 : ∀ i (z : ℂ), ‖z‖ ≤ 1 → 1 - conj (b i) * z ≠ 0 := fun i z hz ↦ den_ne (hb1 i) hz
  have hd2 : ∀ i (z : ℂ), ‖z‖ ≤ r → 1 - conj (a i) * (z / r) ≠ 0 := fun i z hz ↦
    den_ne (ha i) (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (div_le_one hr0).2 hz)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hgBK : ∀ z : ℂ, ‖z‖ ≤ r → g z = B z * (K z * G z) := fun z hz ↦ by
    rw [hfac z (mem_closedBall_zero_iff.2 hz), TauCeti.blaschkeProduct_apply, ← mul_assoc, hB, hK,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_pow, TauCeti.blaschkeFactor_of_norm_lt_one (ha i)]
    congr 1
    have h1 := hd1 i z (hz.trans hr1.le)
    have e : z / r - a i = (z - b i) / r := by
      rw [hb, sub_div, mul_div_cancel_left₀ _ hrC]
    rw [e]
    field_simp
    exact (mul_div_mul_right _ _ (by rwa [mul_comm])).symm
  have hK0 : ∀ z : ℂ, ‖z‖ ≤ r → K z ≠ 0 := fun z hz ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _
      (div_ne_zero (hd1 i z (hz.trans hr1.le)) (mul_ne_zero hrC (hd2 i z hz)))
  have hKd : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ K z := fun z hz ↦ by
    refine DifferentiableAt.fun_finsetProd fun i _ ↦ DifferentiableAt.pow ?_ _
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hrC (hd2 i z hz))
  exact ⟨ι, inferInstance, b, n, fun z ↦ K z * G z, hbr, fun z hz ↦
    ⟨(hKd z hz).mul (hG z (mem_closedBall_zero_iff.2 hz)).differentiableAt,
      mul_ne_zero (hK0 z hz) (hG0 z (mem_closedBall_zero_iff.2 hz))⟩, hgBK⟩

/-- A factorisation `g = B K` near the origin, with `B` and `g` without zeros near the circle,
extends to a factorisation of `g` in the disc with a factor without zeros. -/
private theorem exists_eq_mul_of_closedBall (hg : DifferentiableOn ℂ g (ball 0 1))
    {B K : ℂ → ℂ} {m r : ℝ} (hmr : m < r)
    (hgne : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 → g z ≠ 0)
    (hBd : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ B z)
    (hBne : ∀ z : ℂ, m < ‖z‖ → ‖z‖ < 1 → B z ≠ 0)
    (hK : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ K z ∧ K z ≠ 0)
    (hgBK : ∀ z : ℂ, ‖z‖ ≤ r → g z = B z * K z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ (∀ z : ℂ, ‖z‖ < 1 → H z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ < 1 → g z = B z * H z) ∧ ∀ z : ℂ, m < ‖z‖ → ‖z‖ < 1 → H z = g z / B z := by
  set H : ℂ → ℂ := fun z ↦ if ‖z‖ < r then K z else g z / B z with hH
  have hout : ∀ z : ℂ, m < ‖z‖ → ‖z‖ < 1 → H z = g z / B z := fun z hz hz1 ↦ by
    by_cases h : ‖z‖ < r
    · rw [hH]
      simp only [h, ite_true]
      rw [eq_div_iff (hBne z hz hz1), hgBK z h.le, mul_comm]
    · rw [hH]
      simp only [h, ite_false]
  refine ⟨H, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, hout⟩
  · rw [mem_ball_zero_iff] at hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h : ‖z‖ < r
    · have hev : H =ᶠ[𝓝 z] K := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
        exact ite_eq_left hw
      exact (hK z h.le).1.congr_of_eventuallyEq hev
    · have hzm : m < ‖z‖ := hmr.trans_le (not_lt.1 h)
      have hev : H =ᶠ[𝓝 z] fun w ↦ g w / B w := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzm,
          (isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w h1 h2
        exact hout w h1 h2
      exact ((hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).div
        (hBd z hz) (hBne z hzm hz)).congr_of_eventuallyEq hev
  · by_cases h : ‖z‖ < r
    · rw [hH]
      simp only [h, ite_true]
      exact (hK z h.le).2
    · have hzm : m < ‖z‖ := hmr.trans_le (not_lt.1 h)
      rw [hout z hzm hz]
      exact div_ne_zero (hgne z (not_lt.1 h) hz) (hBne z hzm hz)
  · by_cases h : ‖z‖ < r
    · rw [hH]
      simp only [h, ite_true]
      exact hgBK z h.le
    · have hzm : m < ‖z‖ := hmr.trans_le (not_lt.1 h)
      rw [hout z hzm hz, mul_div_cancel₀ _ (hBne z hzm hz)]

/-- A finite Blaschke product is holomorphic near the closed disc, has modulus at most `1` in the
disc and its modulus tends to `1` at the circle. -/
private theorem blaschke_prod_properties {ι : Type*} [Fintype ι] {b : ι → ℂ} (n : ι → ℕ)
    (hb1 : ∀ i, ‖b i‖ < 1) {B : ℂ → ℂ}
    (hB : B = fun z ↦ ∏ i, ((z - b i) / (1 - conj (b i) * z)) ^ n i) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ B z) ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖B z‖ ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → 1 - ε ≤ ‖B z‖ := by
  have hd1 : ∀ i (z : ℂ), ‖z‖ ≤ 1 → 1 - conj (b i) * z ≠ 0 := fun i z hz ↦ den_ne (hb1 i) hz
  have hBd : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ B z := fun z hz ↦ by
    rw [hB]
    refine DifferentiableAt.fun_finsetProd fun i _ ↦ DifferentiableAt.pow ?_ _
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hd1 i z hz)
  have hBsph : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1 := fun z hz ↦ by
    rw [hB]
    simp only [norm_prod, norm_pow]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h := TauCeti.norm_blaschkeFactor_eq_one (hb1 i).le hz
    rw [TauCeti.blaschkeFactor_of_norm_lt_one (hb1 i)] at h
    rw [h, one_pow]
  have hBle : ∀ z : ℂ, ‖z‖ < 1 → ‖B z‖ ≤ 1 := fun z hz ↦ by
    rw [hB]
    simp only [norm_prod, norm_pow]
    refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦ pow_le_one₀ (norm_nonneg _) ?_
    have h := TauCeti.norm_blaschkeFactor_le_one (hb1 i).le hz.le
    rwa [TauCeti.blaschkeFactor_of_norm_lt_one (hb1 i)] at h
  exact ⟨hBd, hBle, fun ε hε ↦ uniform_norm_of_sphere
    (fun z hz ↦ (hBd z (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt) hBsph hε⟩

/-- A holomorphic function of the disc without zeros, whose modulus and the modulus of whose
inverse are asymptotically at most `1`, has modulus `1`. -/
private theorem norm_eq_one_of_uniform {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hH0 : ∀ z : ℂ, ‖z‖ < 1 → H z ≠ 0)
    (hle : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → ‖H z‖ ≤ 1 + ε)
    (hge : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, s < 1 ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → ‖(H z)⁻¹‖ ≤ 1 + ε)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖H z‖ = 1 := by
  refine le_antisymm (norm_le_one_of_uniform hH hle hz) ?_
  have h := norm_le_one_of_uniform (H := fun w ↦ (H w)⁻¹)
    (hH.inv fun w hw ↦ hH0 w (mem_ball_zero_iff.1 hw)) hge hz
  rw [norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.2 (hH0 z hz))).1 h

/-- An inner function with finite Dirichlet integral is a finite Blaschke product. -/
private theorem isFiniteBlaschke_of_integrable (hg : IsInnerFunction g)
    (hi : IntegrableOn (fun w ↦ ‖deriv g w‖ ^ 2) (ball 0 1)) : IsFiniteBlaschke g := by
  obtain ⟨s, hs, hsg⟩ := uniform_norm hg hi (ε := 1 / 2) (by norm_num)
  obtain ⟨r, hsr, hr1⟩ := exists_between (max_lt hs zero_lt_one)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hsr
  have hgne : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 → g z ≠ 0 := fun z h1 h2 h ↦ by
    have := hsg z (((le_max_left _ _).trans_lt hsr).trans_le h1) h2
    rw [h, norm_zero] at this
    linarith
  obtain ⟨ι, _, b, n, K, hbr, hK, hgBK⟩ :=
    exists_blaschke_mul_closedBall hg.differentiableOn hr0 hr1 hgne
  have hb1 : ∀ i, ‖b i‖ < 1 := fun i ↦ (hbr i).trans hr1
  set B : ℂ → ℂ := fun z ↦ ∏ i, ((z - b i) / (1 - conj (b i) * z)) ^ n i with hB
  obtain ⟨hBd, hBle, hBu⟩ := blaschke_prod_properties n hb1 (B := B) hB
  obtain ⟨m, hmr, hbm⟩ : ∃ m : ℝ, m < r ∧ ∀ i, ‖b i‖ ≤ m := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨0, hr0, fun i ↦ (h.false i).elim⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i ↦ ‖b i‖
    exact ⟨‖b j‖, hbr j, hj⟩
  have hBne : ∀ z : ℂ, m < ‖z‖ → ‖z‖ < 1 → B z ≠ 0 := fun z hz hz1 ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (div_ne_zero
      (sub_ne_zero.2 fun h ↦ (h ▸ hbm i).not_gt hz) (den_ne (hb1 i) hz1.le))
  obtain ⟨H, hHd, hH0, hgBH, hout⟩ := exists_eq_mul_of_closedBall hg.differentiableOn hmr hgne
    (fun z hz ↦ hBd z hz.le) hBne hK hgBK
  -- `1 / (1 - δ) ≤ 1 + ε` for `δ = ε / (1 + ε)`
  have hinv : ∀ ε x : ℝ, 0 < ε → 1 - ε / (1 + ε) ≤ x → x⁻¹ ≤ 1 + ε := fun ε x hε hx ↦ by
    have e : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by
      field_simp
      ring
    rw [e] at hx
    exact inv_le_of_inv_le₀ (by positivity) hx
  have hHnorm : ∀ z : ℂ, ‖z‖ < 1 → ‖H z‖ = 1 := by
    refine fun z hz ↦ norm_eq_one_of_uniform hHd hH0 (fun ε hε ↦ ?_) (fun ε hε ↦ ?_) hz
    · obtain ⟨t, ht, hBt⟩ := hBu (ε / (1 + ε)) (by positivity)
      refine ⟨max t m, max_lt ht (hmr.trans hr1), fun w hw hw1 ↦ ?_⟩
      have hwm : m < ‖w‖ := (le_max_right _ _).trans_lt hw
      rw [hout w hwm hw1, norm_div, div_eq_mul_inv]
      refine (mul_le_of_le_one_left (by positivity)
        (hg.norm_le_one w (mem_ball_zero_iff.2 hw1))).trans ?_
      exact hinv ε _ hε (hBt w ((le_max_left _ _).trans_lt hw) hw1)
    · obtain ⟨t, ht, hgt⟩ := uniform_norm hg hi (ε := ε / (1 + ε)) (by positivity)
      refine ⟨max t m, max_lt ht (hmr.trans hr1), fun w hw hw1 ↦ ?_⟩
      have hwm : m < ‖w‖ := (le_max_right _ _).trans_lt hw
      rw [hout w hwm hw1, inv_div, norm_div, div_eq_mul_inv]
      refine (mul_le_of_le_one_left (by positivity) (hBle w hw1)).trans ?_
      exact hinv ε _ hε (hgt w ((le_max_left _ _).trans_lt hw) hw1)
  have hconst : EqOn H (Function.const ℂ (H 0)) (ball 0 1) := by
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hHd (mem_ball_self zero_lt_one)
      fun w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    change ‖H w‖ ≤ ‖H 0‖
    rw [hHnorm w hw, hHnorm 0 (by simp)]
  set e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  refine ⟨H 0, _, fun j ↦ b (e j).1, hHnorm 0 (by simp), fun j ↦ hb1 _, fun z hz ↦ ?_⟩
  have hz' := mem_ball_zero_iff.1 hz
  rw [hgBH z hz', show H z = H 0 from hconst hz, mul_comm]
  congr 1
  rw [Equiv.prod_comp e fun p : Σ i, Fin (n i) ↦ (z - b p.1) / (1 - conj (b p.1) * z),
    Fintype.prod_sigma]
  simp only [hB, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **§2, a Rudin variety of infinite area.** If `g` is an inner function and not a finite Blaschke
product, the variety `E = {z₂ = g(z₁) / 2}` of the bidisc is the zero set of the bounded function
`z₂ - g(z₁) / 2`, it lies in `|z₂| ≤ 1/2`, far from the torus, and its area is infinite: the area
of the disc `z ↦ (z, g(z) / 2)` is `∫_𝔻 (1 + |g'|² / 4) dm`. -/
theorem example_infiniteArea {g : ℂ → ℂ} (hg : IsInnerFunction g) (hB : ¬ IsFiniteBlaschke g) :
    COC.IsBoundedHolomorphicOn (fun z : ℂ × ℂ ↦ z.2 - g z.1 / 2) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, z.2 - g z.1 / 2 = 0 → ‖z.2‖ ≤ 1 / 2) ∧
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (1 + ‖deriv g z‖ ^ 2 / 4) = ∞ := by
  have h12 : ∀ z ∈ ball (0 : ℂ × ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ∧ ‖z.2‖ < 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    exact ⟨mem_ball_zero_iff.2 ((norm_fst_le z).trans_lt hz), (norm_snd_le z).trans_lt hz⟩
  have hg2 : ∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖g z.1 / 2‖ ≤ 1 / 2 := fun z hz ↦ by
    rw [norm_div]
    norm_num
    linarith [hg.norm_le_one _ (h12 z hz).1]
  refine ⟨⟨?_, 2, fun z hz ↦ ?_⟩, fun z hz h ↦ ?_, ?_⟩
  · refine differentiable_snd.differentiableOn.sub (DifferentiableOn.mul_const ?_ (2 : ℂ)⁻¹)
    exact hg.differentiableOn.comp differentiable_fst.differentiableOn fun z hz ↦ (h12 z hz).1
  · have := norm_sub_le z.2 (g z.1 / 2)
    have := hg2 z hz
    have := (h12 z hz).2
    linarith
  · rw [sub_eq_zero.1 h]
    exact hg2 z hz
  · by_contra hfin
    refine hB (isFiniteBlaschke_of_integrable hg ⟨?_, ?_⟩)
    · exact ((measurable_deriv g).norm.pow_const 2).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
      have hle : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤
          ∫⁻ z in ball (0 : ℂ) 1, 4 * ENNReal.ofReal (1 + ‖deriv g z‖ ^ 2 / 4) := by
        refine lintegral_mono fun z ↦ ?_
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [lintegral_const_mul' _ _ (by norm_num)] at hle
      exact hle.trans_lt (ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.2 hfin))

end Tesi.Chapter2
