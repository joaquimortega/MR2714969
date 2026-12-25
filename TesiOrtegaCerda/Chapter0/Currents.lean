/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.CousinTwo
public import ZeroSetsBidisk.Currents
public import ZeroSetsBidisk.ZeroVarieties

/-!
# Theorems 3.1 and 3.2: positive currents and the Lelong–Poincaré equation in the bidisc

## Implementation notes

* NOTEBOOK: Theorem 3.1 is proved for closed currents; closedness is used neither in the thesis
  nor in the proof.
* NOTEBOOK: in Theorem 3.2 the solution `u` is a real locally integrable function, whereas the
  thesis allows a distribution.
-/

open Set Metric Complex Filter MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate ComplexOrder Distributions

public noncomputable section

namespace Tesi.Cousin

universe v

/-! ### Theorem 3.1 -/

/-- **Theorem 3.1** in the bidisc: the coefficients of a positive closed current are measures. The
thesis does not assume that the current is closed. -/
theorem theorem3_1 (Θ : ZB.ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), ZB.IsDensity Θ σ H :=
  Θ.exists_density

/-- Cauchy–Schwarz for a positive Hermitian form in two variables. -/
private theorem norm_sq_le_of_nonneg {a : Fin 2 → Fin 2 → ℂ}
    (h : ∀ ξ : Fin 2 → ℂ, 0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * a j k) :
    ‖a 0 1‖ ^ 2 ≤ ‖a 0 0‖ * ‖a 1 1‖ ∧ a 1 0 = conj (a 0 1) := by
  have q0 : 0 ≤ a 0 0 := by simpa [Fin.sum_univ_two] using h ![1, 0]
  have q1 : 0 ≤ a 1 1 := by simpa [Fin.sum_univ_two] using h ![0, 1]
  have q2 : 0 ≤ a 0 0 + a 0 1 + (a 1 0 + a 1 1) := by
    simpa [Fin.sum_univ_two] using h ![1, 1]
  have q3 : 0 ≤ a 0 0 + -(I * a 0 1) + (I * a 1 0 + a 1 1) := by
    have e : (∑ j, ∑ k, (![1, I]) j * conj ((![1, I]) k) * a j k) =
        a 0 0 + -(I * a 0 1) + (I * a 1 0 + a 1 1) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_one, conj_I]
      linear_combination (-(a 1 1)) * I_sq
    exact e ▸ h ![1, I]
  have h0 := Complex.nonneg_iff.1 q0
  have h1 := Complex.nonneg_iff.1 q1
  have h2 := (Complex.nonneg_iff.1 q2).2
  have h3 := (Complex.nonneg_iff.1 q3).2
  simp only [add_im, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add] at h2 h3
  have hb : a 1 0 = conj (a 0 1) := by
    refine Complex.ext ?_ ?_
    · rw [conj_re]; linarith [h0.2, h1.2, h3]
    · rw [conj_im]; linarith [h0.2, h1.2, h2]
  refine ⟨?_, hb⟩
  have e0 : ‖a 0 0‖ = (a 0 0).re := by
    rw [← abs_of_nonneg h0.1]; exact (abs_re_eq_norm.2 h0.2.symm).symm
  have e1 : ‖a 1 1‖ = (a 1 1).re := by
    rw [← abs_of_nonneg h1.1]; exact (abs_re_eq_norm.2 h1.2.symm).symm
  set b := a 0 1 with hbdef
  have key : ∀ t : ℝ, 0 ≤ (‖b‖ ^ 2 * (a 0 0).re) * (t * t) + (-2 * ‖b‖ ^ 2) * t +
      (a 1 1).re := fun t ↦ by
    have := (Complex.nonneg_iff.1 (h ![(t : ℂ) * conj b, -1])).1
    have e : (∑ j, ∑ k, (![(t : ℂ) * conj b, -1]) j * conj ((![(t : ℂ) * conj b, -1]) k) * a j k) =
        (t : ℂ) ^ 2 * (b * conj b) * a 0 0 - 2 * t * (b * conj b) + a 1 1 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_neg, map_one, conj_ofReal, conj_conj, hb, ← hbdef]
      ring
    rw [e, mul_conj, normSq_eq_norm_sq] at this
    have e' : ((t : ℂ) ^ 2 * ((‖b‖ ^ 2 : ℝ) : ℂ) * a 0 0 - 2 * t * ((‖b‖ ^ 2 : ℝ) : ℂ) +
        a 1 1).re = t ^ 2 * ‖b‖ ^ 2 * (a 0 0).re - 2 * t * ‖b‖ ^ 2 + (a 1 1).re := by
      simp only [← ofReal_pow, add_re, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat,
        im_ofNat]
      ring
    rw [e'] at this
    linear_combination this
  have hd := discrim_le_zero key
  rw [discrim] at hd
  rw [e0, e1]
  rcases eq_or_ne b 0 with hb0 | hb0
  · simp [hb0, mul_nonneg h0.1 h1.1]
  have hpos : 0 < ‖b‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith [hd]

/-- **Theorem 3.1** in the bidisc, the inequality
`|(θ_jk, ψ)|² ≤ (θ_jj, ψ) (θ_kk, ψ)` for `ψ ≥ 0`. -/
theorem theorem3_1_inequality (Θ : ZB.ClosedPositiveCurrent) {ψ : 𝓓(ZB.bidisc, ℂ)}
    (hψ : ∀ z, 0 ≤ ψ z) (j k : Fin 2) :
    ‖Θ.coeff j k ψ‖ ^ 2 ≤ ‖Θ.coeff j j ψ‖ * ‖Θ.coeff k k ψ‖ := by
  obtain ⟨h, hs⟩ := norm_sq_le_of_nonneg (a := fun j k ↦ Θ.coeff j k ψ) (Θ.nonneg ψ hψ)
  fin_cases j <;> fin_cases k
  · exact (sq _).le
  · exact h
  · change ‖Θ.coeff 1 0 ψ‖ ^ 2 ≤ ‖Θ.coeff 1 1 ψ‖ * ‖Θ.coeff 0 0 ψ‖
    rw [hs, RCLike.norm_conj, mul_comm]
    exact h
  · exact (sq _).le

/-- A positive semidefinite `2 × 2` matrix gives a nonnegative form. -/
private theorem form_nonneg {a : Fin 2 → Fin 2 → ℂ} (h00 : 0 ≤ a 0 0) (h11 : 0 ≤ a 1 1)
    (hs : a 1 0 = conj (a 0 1)) (hle : ‖a 0 1‖ ^ 2 ≤ ‖a 0 0‖ * ‖a 1 1‖) (ξ : Fin 2 → ℂ) :
    0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * a j k := by
  obtain ⟨p, hp, hp'⟩ : ∃ p : ℝ, 0 ≤ p ∧ a 0 0 = p :=
    ⟨(a 0 0).re, (Complex.nonneg_iff.1 h00).1, Complex.ext rfl (Complex.nonneg_iff.1 h00).2.symm⟩
  obtain ⟨q, hq, hq'⟩ : ∃ q : ℝ, 0 ≤ q ∧ a 1 1 = q :=
    ⟨(a 1 1).re, (Complex.nonneg_iff.1 h11).1, Complex.ext rfl (Complex.nonneg_iff.1 h11).2.symm⟩
  rw [hp', hq', Complex.norm_of_nonneg hp, Complex.norm_of_nonneg hq] at hle
  set w := ξ 0 * conj (ξ 1) * a 0 1 with hw
  have e : ∑ j, ∑ k, ξ j * conj (ξ k) * a j k =
      ((p * ‖ξ 0‖ ^ 2 + 2 * w.re + q * ‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ξ 1 * conj (ξ 0) * a 1 0 = conj w := by
      simp only [hw, hs, map_mul, conj_conj]; ring
    have h3 := add_conj w
    simp only [Fin.sum_univ_two, h2, hp', hq', mul_conj, normSq_eq_norm_sq, ← hw]
    push_cast at h3 ⊢
    linear_combination h3
  rw [e]
  refine Complex.zero_le_real.2 ?_
  have hwn : ‖w‖ = ‖ξ 0‖ * ‖ξ 1‖ * ‖a 0 1‖ := by
    rw [hw, norm_mul, norm_mul, RCLike.norm_conj]
  have h1 : ‖w‖ ^ 2 ≤ (p * ‖ξ 0‖ ^ 2) * (q * ‖ξ 1‖ ^ 2) := by
    rw [hwn]
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (‖ξ 0‖ * ‖ξ 1‖))
    linear_combination this
  have h2 := neg_abs_le w.re
  have h3 := abs_re_le_norm w
  have h6 : 2 * ‖w‖ ≤ p * ‖ξ 0‖ ^ 2 + q * ‖ξ 1‖ ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (p * ‖ξ 0‖ ^ 2 - q * ‖ξ 1‖ ^ 2)]
  linarith

private theorem integrable_test_mul {σ : Measure (ℂ × ℂ)}
    (hσ : ∀ K ⊆ (ZB.bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ⊤) (ψ : 𝓓(ZB.bidisc, ℂ))
    {H : ℂ × ℂ → ℂ} (hH : Measurable H) (h1 : ∀ z, ‖H z‖ ≤ 1) :
    Integrable (fun z ↦ ψ z * H z) σ := by
  have hK := ψ.hasCompactSupport.isCompact
  have hψ : IntegrableOn ψ (tsupport ψ) σ := by
    obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    exact IntegrableOn.of_bound (hσ _ ψ.tsupport_subset hK)
      ψ.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  have : Integrable ψ σ :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 hψ
  exact this.mul_bdd hH.aestronglyMeasurable (ae_of_all _ h1)

/-- **Theorem 3.1** in the bidisc: positivity with constant `λ` implies the positivity of
Definition 3.2, with variable coefficients. The converse is the choice `l_j = λ_j χ`, with `χ = 1`
on the support of `φ`. -/
theorem theorem3_1_positive (Θ : ZB.ClosedPositiveCurrent) {φ : 𝓓(ZB.bidisc, ℂ)}
    (hφ : ∀ z, 0 ≤ φ z) (l : Fin 2 → 𝓓(ZB.bidisc, ℂ)) (ψ : Fin 2 → Fin 2 → 𝓓(ZB.bidisc, ℂ))
    (hψ : ∀ j k z, ψ j k z = φ z * (l j z * conj (l k z))) :
    0 ≤ ∑ j, ∑ k, Θ.coeff j k (ψ j k) := by
  obtain ⟨σ, H, h⟩ := Θ.exists_density
  have hi : ∀ j k, Integrable (fun z ↦ ψ j k z * H j k z) σ := fun j k ↦
    integrable_test_mul h.lt_top (ψ j k) (h.measurable j k) (h.norm_le_one j k)
  have e : ∑ j, ∑ k, Θ.coeff j k (ψ j k) = ∫ z, ∑ j, ∑ k, ψ j k z * H j k z ∂σ := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hi j k]
    exact Finset.sum_congr rfl fun k _ ↦ h.coeff_eq j k _
  rw [e]
  refine integral_nonneg fun z ↦ ?_
  have e' : ∑ j, ∑ k, ψ j k z * H j k z =
      φ z * ∑ j, ∑ k, l j z * conj (l k z) * H j k z := by
    simp only [Finset.mul_sum, hψ, mul_assoc]
  rw [Pi.zero_apply, e']
  exact mul_nonneg (hφ z) (form_nonneg (a := fun j k ↦ H j k z) (h.diag_nonneg 0 z)
    (h.diag_nonneg 1 z) (h.conj_symm 0 1 z).symm (h.norm_sq_le z) fun j ↦ l j z)

/-! ### `i∂∂̄ log |g| = 0` for a holomorphic `g` without zeros -/

/-- Integration by parts against a function smooth near the support of the test function. -/
private theorem integral_mul_fderiv_eq {V : Set (ℂ × ℂ)} (hV : IsOpen V) {u ψ : ℂ × ℂ → ℂ}
    (hu : ContDiffOn ℝ ∞ u V) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ V) (v : ℂ × ℂ) :
    ∫ z, u z * fderiv ℝ ψ z v = -∫ z, fderiv ℝ u z v * ψ z := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have key : ∀ (F G : ℂ × ℂ → ℂ), ContinuousOn F V → Continuous G → HasCompactSupport G →
      tsupport G ⊆ V → Integrable fun z ↦ F z * G z := by
    intro F G hF hG hGc hGs
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport G) fun z hz ↦ ?_).1
      ((hF.mono hGs).mul hG.continuousOn |>.integrableOn_compact hGc.isCompact)
    exact subset_tsupport _ (right_ne_zero_of_mul hz)
  have hψ' : Continuous fun z ↦ fderiv ℝ ψ z v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hu' : ContinuousOn (fun z ↦ fderiv ℝ u z v) V :=
    (hu.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  have hψ's : tsupport (fun z ↦ fderiv ℝ ψ z v) ⊆ tsupport ψ := tsupport_fderiv_apply_subset ℝ v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (key _ _ hu' hψ.continuous hc hs)
    (key _ _ hu.continuousOn hψ' (hc.fderiv_apply ℝ v) (hψ's.trans hs))
    (key _ _ hu.continuousOn hψ.continuous hc hs)
    (fun x hx ↦ (hu.contDiffAt (hV.mem_nhds (hs hx))).differentiableAt (by simp))
    (fun x _ ↦ (hψ.differentiable (by simp)) x)

/-- `∫ u ∂_j ∂̄_k φ = 0` if `∂_j ∂̄_k u = 0` near the support of `φ`. -/
private theorem integral_mul_dz_dzbar_eq_zero {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {u : ℂ × ℂ → ℂ} (hu : ContDiffOn ℝ ∞ u V) (j k : Fin 2)
    (h0 : ∀ z ∈ V, ZB.dz j (ZB.dzbar k u) z = 0) (φ : 𝓓(ZB.bidisc, ℂ)) (hs : tsupport φ ⊆ V) :
    ∫ z, u z * ZB.dz j (ZB.dzbar k φ) z = 0 := by
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ2 : ∀ z, ContDiffAt ℝ 2 φ z := fun z ↦ (ZB.contDiff_two φ).contDiffAt
  have hu2 : ∀ z ∈ V, ContDiffAt ℝ 2 u z := fun z hz ↦
    (hu.contDiffAt (hV.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ b : ℂ × ℂ, ContDiff ℝ ∞ fun z ↦ fderiv ℝ φ z b := fun b ↦
    (hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hds : ∀ b : ℂ × ℂ, tsupport (fun z ↦ fderiv ℝ φ z b) ⊆ V := fun b ↦
    (tsupport_fderiv_apply_subset ℝ b).trans hs
  have hdu : ∀ a : ℂ × ℂ, ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ u z a) V := fun a ↦
    (hu.fderiv_of_isOpen (m := ∞) hV le_rfl).clm_apply contDiffOn_const
  have htwice : ∀ a b : ℂ × ℂ, ∫ z, u z * ZB.hess φ z a b = ∫ z, ZB.hess u z b a * φ z := by
    intro a b
    have e1 : ∀ z, ZB.hess φ z a b = fderiv ℝ (fun y ↦ fderiv ℝ φ y b) z a := fun z ↦ by
      rw [(ZB.hasFDerivAt_fderiv_apply (hφ2 z) b).fderiv]; rfl
    simp only [e1]
    rw [integral_mul_fderiv_eq hV hu (hd b) (φ.hasCompactSupport.fderiv_apply ℝ b) (hds b) a,
      integral_mul_fderiv_eq hV (hdu a) hφ φ.hasCompactSupport hs b, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ V
    · dsimp only
      rw [(ZB.hasFDerivAt_fderiv_apply (hu2 z hz) a).fderiv]; rfl
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]
  have hi : ∀ a b : ℂ × ℂ, Integrable fun z ↦ u z * ZB.hess φ z a b := by
    intro a b
    have hc : Continuous fun z ↦ ZB.hess φ z a b :=
      (((hφ.fderiv_right (m := ∞) le_rfl).continuous_fderiv (by simp)).clm_apply
        continuous_const).clm_apply continuous_const
    have hsub : Function.support (fun z ↦ ZB.hess φ z a b) ⊆ tsupport φ := fun z hz ↦ by
      by_contra h
      have : fderiv ℝ (fderiv ℝ φ) z = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦
        h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h'))
      exact hz (by simp [ZB.hess, this])
    have hK := φ.hasCompactSupport.isCompact
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun z hz ↦
      hsub (right_ne_zero_of_mul hz)).1 ?_
    exact ((hu.continuousOn.mono hs).mul hc.continuousOn).integrableOn_compact hK
  have hi' : ∀ a b : ℂ × ℂ, Integrable fun z ↦ ZB.hess u z b a * φ z := by
    intro a b
    have hc : ContinuousOn (fun z ↦ ZB.hess u z b a) V :=
      (((hu.fderiv_of_isOpen (m := ∞) hV le_rfl).continuousOn_fderiv_of_isOpen hV
        (by simp)).clm_apply continuousOn_const).clm_apply continuousOn_const
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun z hz ↦
      subset_tsupport _ (right_ne_zero_of_mul hz)).1 ?_
    exact ((hc.mono hs).mul φ.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport.isCompact
  have hsum : ∀ (F : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℂ), (∀ a b, Integrable (F a b)) →
      ∫ z, (F (ZB.dir j) (ZB.dir k) z + I * F (ZB.dir j) (I • ZB.dir k) z -
        I * F (I • ZB.dir j) (ZB.dir k) z + F (I • ZB.dir j) (I • ZB.dir k) z) / 4 =
      ((∫ z, F (ZB.dir j) (ZB.dir k) z) + I * (∫ z, F (ZB.dir j) (I • ZB.dir k) z) -
        I * (∫ z, F (I • ZB.dir j) (ZB.dir k) z) +
        ∫ z, F (I • ZB.dir j) (I • ZB.dir k) z) / 4 := by
    intro F hF
    have i1 : Integrable fun z ↦ F (ZB.dir j) (ZB.dir k) z + I * F (ZB.dir j) (I • ZB.dir k) z :=
      (hF _ _).add ((hF _ _).const_mul I)
    have i2 : Integrable fun z ↦ F (ZB.dir j) (ZB.dir k) z + I * F (ZB.dir j) (I • ZB.dir k) z -
        I * F (I • ZB.dir j) (ZB.dir k) z := i1.sub ((hF _ _).const_mul I)
    rw [integral_div, integral_add i2 (hF _ _), integral_sub i1 ((hF _ _).const_mul I),
      integral_add (hF _ _) ((hF _ _).const_mul I), integral_const_mul, integral_const_mul]
  have e1 : (fun z ↦ u z * ZB.dz j (ZB.dzbar k φ) z) = fun z ↦
      (u z * ZB.hess φ z (ZB.dir j) (ZB.dir k) +
        I * (u z * ZB.hess φ z (ZB.dir j) (I • ZB.dir k)) -
        I * (u z * ZB.hess φ z (I • ZB.dir j) (ZB.dir k)) +
        u z * ZB.hess φ z (I • ZB.dir j) (I • ZB.dir k)) / 4 := by
    funext z
    rw [ZB.dz_dzbar_eq (hφ2 z)]; ring
  rw [e1, hsum (fun a b z ↦ u z * ZB.hess φ z a b) hi]
  simp only [htwice]
  rw [← hsum (fun a b z ↦ ZB.hess u z b a * φ z) hi']
  refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ V
  · have h := h0 z hz
    rw [ZB.dz_dzbar_eq (hu2 z hz)] at h
    simp only [Pi.zero_apply, ZB.hess_comm (hu2 z hz) (ZB.dir k),
      ZB.hess_comm (hu2 z hz) (I • ZB.dir k)]
    linear_combination φ z * h
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]

/-- `log |g|` is pluriharmonic where `g` is holomorphic without zeros. -/
private theorem contDiffOn_and_dz_dzbar_log {V : Set (ℂ × ℂ)} (hV : IsOpen V) {g : ℂ × ℂ → ℂ}
    (hg : IsUnitOn g V) {z : ℂ × ℂ} (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (fun w ↦ (Real.log ‖g w‖ : ℂ)) z ∧
      ∀ j k, ZB.dz j (ZB.dzbar k fun w ↦ (Real.log ‖g w‖ : ℂ)) z = 0 := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV z hz
  obtain ⟨L, hL, hLg⟩ := COC.exists_log_of_convex isOpen_ball (convex_ball z r)
    (hg.1.mono hrV) fun w hw ↦ hg.2 w (hrV hw)
  have hLa : AnalyticOnNhd ℂ L (ball z r) :=
    DifferentiableOn.analyticOnNhd_of_finiteDimensional hL isOpen_ball
  set R : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM with hR
  set u : ℂ × ℂ → ℂ := fun w ↦ (Real.log ‖g w‖ : ℂ) with hu
  have huL : EqOn u (fun w ↦ R (L w)) (ball z r) := fun w hw ↦ by
    simp only [hu, hR, ← hLg w hw, norm_exp, Real.log_exp]; rfl
  have hev : ∀ w ∈ ball z r, u =ᶠ[𝓝 w] fun y ↦ R (L y) := fun w hw ↦
    huL.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
  have hzb : z ∈ ball z r := mem_ball_self hr
  have hsm : ContDiffAt ℝ ∞ u z :=
    (R.contDiff.contDiffAt.comp z ((hLa z hzb).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      (hev z hzb)
  refine ⟨hsm, fun j k ↦ ?_⟩
  have hsm2 : ContDiffAt ℝ 2 u z := hsm.of_le (WithTop.coe_le_coe.2 le_top)
  set B := fderiv ℂ (fderiv ℂ L) z with hB
  have hess : ∀ a b, ZB.hess u z a b = R (B a b) := by
    intro a b
    have h1 : (fun y ↦ fderiv ℝ u y b) =ᶠ[𝓝 z] fun y ↦ R (fderiv ℂ L y b) := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
      have h := (R.hasFDerivAt.comp y
        ((hLa y hy).differentiableAt.hasFDerivAt.restrictScalars ℝ)).fderiv
      rw [(hev y hy).fderiv_eq]
      exact congrArg (fun T : ℂ × ℂ →L[ℝ] ℂ ↦ T b) h
    have h2 : HasFDerivAt (𝕜 := ℂ) (fun y ↦ fderiv ℂ L y b) (B.flip b) z := by
      have := (hLa z hzb).fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
      simpa [hB] using this
    have h3 := (R.hasFDerivAt.comp z (h2.restrictScalars ℝ)).fderiv
    have h4 := (ZB.hasFDerivAt_fderiv_apply hsm2 b).fderiv
    rw [h1.fderiv_eq] at h4
    have h5 := congrArg (fun T : ℂ × ℂ →L[ℝ] ℂ ↦ T a) (h4.symm.trans h3)
    exact h5
  have hR2 : ∀ x : ℂ, R (I * (I * x)) = -R x := fun x ↦ by
    rw [← mul_assoc, I_mul_I, neg_one_mul, map_neg]
  have m1 : ∀ a b, B a (I • b) = I * B a b := fun a b ↦ by rw [map_smul, smul_eq_mul]
  have m2 : ∀ a b, B (I • a) b = I * B a b := fun a b ↦ by
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [ZB.dz_dzbar_eq hsm2]
  simp only [hess, m1, m2, hR2]
  ring

/-! ### The current of a divisor -/

private theorem tsupport_dz_dzbar_subset (j k : Fin 2) (φ : ℂ × ℂ → ℂ) :
    tsupport (ZB.dz j (ZB.dzbar k φ)) ⊆ tsupport φ := by
  have h1 : Function.support (ZB.dz j (ZB.dzbar k φ)) ⊆
      Function.support (fderiv ℝ (ZB.dzbar k φ)) := fun z hz h ↦ hz (by simp [ZB.dz, h])
  have h2 : Function.support (ZB.dzbar k φ) ⊆ Function.support (fderiv ℝ φ) :=
    fun z hz h ↦ hz (by simp [ZB.dzbar, h])
  exact ((closure_mono h1).trans (tsupport_fderiv_subset ℝ)).trans
    ((closure_mono h2).trans (tsupport_fderiv_subset ℝ))

/-- The current of a function that defines the divisor is the current of the divisor. -/
private theorem isDivisorCurrent_logCurrent {ι : Type v} {U : ι → Set (ℂ × ℂ)}
    {f : ι → ℂ × ℂ → ℂ} (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F ZB.bidisc) (h0 : ∃ z ∈ ZB.bidisc, F z ≠ 0)
    (hFf : ∀ i, SameDivisorOn F (f i) (U i)) :
    IsDivisorCurrent U f (ZB.logCurrent F hF h0) := by
  intro i φ hφ j k
  obtain ⟨g, hg, hFg⟩ := hFf i
  rw [(ZB.isSolution_logCurrent hF h0).coeff_eq]
  set D := ZB.testDz j (ZB.testDzbar k φ)
  have hDe : ∀ z, ZB.dz j (ZB.dzbar k φ) z = D z := fun _ ↦ rfl
  have hDs : tsupport D ⊆ tsupport φ := tsupport_dz_dzbar_subset j k φ
  have hUi := hf.isOpen i
  have i1 := (ZB.integrable_mul_test (ZB.locallyIntegrableOn_log_norm_bidisc hF h0) D)
  have i2 : Integrable fun z ↦ (Real.log ‖g z‖ : ℂ) * D z := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport D) fun z hz ↦
      subset_tsupport _ (right_ne_zero_of_mul hz)).1 ?_
    refine (ContinuousOn.mul (fun z hz ↦ ?_) D.continuous.continuousOn).integrableOn_compact
      D.hasCompactSupport.isCompact
    exact (contDiffOn_and_dz_dzbar_log hUi hg
      (hφ (hDs hz))).1.continuousAt.continuousWithinAt
  have hz0 : ∫ z, (Real.log ‖g z‖ : ℂ) * D z = 0 :=
    integral_mul_dz_dzbar_eq_zero hUi
      (fun z hz ↦ (contDiffOn_and_dz_dzbar_log hUi hg hz).1.contDiffWithinAt) j k
      (fun z hz ↦ (contDiffOn_and_dz_dzbar_log hUi hg hz).2 j k) φ hφ
  simp only [hDe]
  rw [ZB.setIntegral_mul_test (fun z ↦ (Real.log ‖F z‖ : ℂ)) D,
    ZB.setIntegral_mul_test (fun z ↦ (Real.log ‖f i z‖ : ℂ)) D]
  have hae : ∀ᵐ z : ℂ × ℂ, (Real.log ‖f i z‖ : ℂ) * D z =
      (Real.log ‖F z‖ : ℂ) * D z - (Real.log ‖g z‖ : ℂ) * D z := by
    filter_upwards [(ae_restrict_iff' ZB.measurableSet_bidisc).1 (ZB.ae_ne_zero hF h0)] with z hz
    by_cases hzD : D z = 0
    · simp [hzD]
    have hzU : z ∈ U i := hφ (hDs (subset_tsupport _ hzD))
    have hF0 := hz (hf.iUnion_eq ▸ mem_iUnion.2 ⟨i, hzU⟩)
    rw [hFg z hzU] at hF0 ⊢
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (left_ne_zero_of_mul hF0))
      (norm_ne_zero_iff.2 (right_ne_zero_of_mul hF0))]
    push_cast
    ring
  rw [integral_congr_ae hae, integral_sub i1 i2, hz0, sub_zero]

/-- A divisor of the bidisc is defined by a function, whose current is the current of the
divisor. -/
private theorem exists_defining_function {ι : Type v} {U : ι → Set (ℂ × ℂ)}
    {f : ι → ℂ × ℂ → ℂ} (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) :
    ∃ (F : ℂ × ℂ → ℂ) (hF : DifferentiableOn ℂ F ZB.bidisc) (h0 : ∃ z ∈ ZB.bidisc, F z ≠ 0),
      (∀ i, SameDivisorOn F (f i) (U i)) ∧ IsDivisorCurrent U f (ZB.logCurrent F hF h0) := by
  obtain ⟨F, hF, hFf⟩ := theorem1_3_bidisc hf
  have h0 : ∃ z ∈ ZB.bidisc, F z ≠ 0 := by
    have hz : (0 : ℂ × ℂ) ∈ (ZB.bidisc : Set (ℂ × ℂ)) := by
      constructor <;> simp [ZB.disc]
    rw [← hf.iUnion_eq] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨z, hzU, hz0⟩ := hf.exists_ne_zero i (U i) Subset.rfl (hf.isOpen i) ⟨0, hi⟩
    obtain ⟨g, hg, hFg⟩ := hFf i
    have hzb : z ∈ (ZB.bidisc : Set (ℂ × ℂ)) := hf.iUnion_eq ▸ mem_iUnion.2 ⟨i, hzU⟩
    exact ⟨z, hzb, by rw [hFg z hzU]; exact mul_ne_zero (hg.2 z hzU) hz0⟩
  exact ⟨F, hF, h0, hFf, isDivisorCurrent_logCurrent hf hF h0 hFf⟩

/-- Two currents of the same divisor are equal: partition of unity. -/
private theorem isDivisorCurrent_unique {ι : Type v} {U : ι → Set (ℂ × ℂ)}
    {f : ι → ℂ × ℂ → ℂ} (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f)
    {Θ Θ' : ZB.ClosedPositiveCurrent} (h : IsDivisorCurrent U f Θ)
    (h' : IsDivisorCurrent U f Θ') : Θ = Θ' := by
  classical
  have key : Θ.coeff = Θ'.coeff := by
    funext j k
    ext φ
    have hK := φ.hasCompactSupport.isCompact
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ × ℂ) hK.isClosed U
      hf.isOpen (hf.iUnion_eq.symm ▸ φ.tsupport_subset)
    have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hK
    have hρs : ∀ i, ContDiff ℝ ∞ fun z ↦ (ρ i z : ℂ) := fun i ↦
      ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (ρ i).contMDiff)
    let χ : ι → 𝓓(ZB.bidisc, ℂ) := fun i ↦
      { toFun := fun z ↦ (ρ i z : ℂ) * φ z
        contDiff' := (hρs i).mul φ.contDiff
        hasCompactSupport' := φ.hasCompactSupport.mul_left
        tsupport_subset' := (tsupport_mul_subset_right).trans φ.tsupport_subset }
    have hχ : ∀ i, tsupport (χ i) ⊆ U i := fun i ↦ by
      refine (closure_mono fun z hz ↦ ?_).trans (hρ i)
      exact fun h0 ↦ hz (show (ρ i z : ℂ) * φ z = 0 by simp [h0])
    have hsum : φ = ∑ i ∈ hfin.toFinset, χ i := by
      ext z
      have e : (∑ i ∈ hfin.toFinset, χ i) z = ∑ i ∈ hfin.toFinset, (ρ i z : ℂ) * φ z := by
        rw [FunLike.coe_sum, Finset.sum_apply]; rfl
      rw [e, ← Finset.sum_mul]
      by_cases hz : z ∈ tsupport φ
      · have h1 : ∑ i ∈ hfin.toFinset, ρ i z = 1 := by
          rw [← finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_]
          · exact ρ.sum_eq_one hz
          · rw [Finite.coe_toFinset]
            exact ⟨z, hi, hz⟩
        rw [← ofReal_sum, h1, ofReal_one, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    rw [hsum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i _ (hχ i), h' i _ (hχ i)]
  cases Θ; cases Θ'; simp_all

/-- Each divisor of the bidisc has exactly one current `Θ = i∂∂̄ log|f_i|`. -/
theorem existsUnique_isDivisorCurrent {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ℂ × ℂ → ℂ}
    (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) :
    ∃! Θ : ZB.ClosedPositiveCurrent, IsDivisorCurrent U f Θ := by
  obtain ⟨F, hF, h0, -, h⟩ := exists_defining_function hf
  exact ⟨_, h, fun Θ hΘ ↦ isDivisorCurrent_unique hf hΘ h⟩

/-- **Theorem 3.2 (Lelong-Poincaré)** in the bidisc: if `Θ` is the current of a divisor, each
solution `u` of `i∂∂̄u = Θ` is `log|F|` for a function `F` that defines the divisor. Here `u` is a
real locally integrable function; the thesis allows a distribution. -/
theorem theorem3_2 {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ℂ × ℂ → ℂ}
    (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) {Θ : ZB.ClosedPositiveCurrent}
    (hΘ : IsDivisorCurrent U f Θ) {u : ℂ × ℂ → ℝ} (hu : ZB.IsSolution Θ u) :
    ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F ZB.bidisc ∧ (∀ i, SameDivisorOn F (f i) (U i)) ∧
      (fun z ↦ Real.log ‖F z‖) =ᵐ[volume.restrict (ZB.bidisc : Set (ℂ × ℂ))] u := by
  obtain ⟨h, hh, h0, hhf, hdc⟩ := exists_defining_function hf
  obtain rfl := isDivisorCurrent_unique hf hΘ hdc
  obtain ⟨F, hFh, hFu⟩ := ZB.exists_sameZeros_of_isSolution hh h0 hu
  obtain ⟨hF, -, a, ha, haF⟩ := hFh
  refine ⟨F, hF, fun i ↦ ?_, hFu⟩
  obtain ⟨g, hg, hhg⟩ := hhf i
  have hUb : U i ⊆ (ZB.bidisc : Set (ℂ × ℂ)) := hf.iUnion_eq ▸ subset_iUnion U i
  refine ⟨fun z ↦ a z * g z, ⟨(ha.mono hUb).mul hg.1, fun z hz ↦
    mul_ne_zero (haF z (hUb hz)).1 (hg.2 z hz)⟩, fun z hz ↦ ?_⟩
  rw [(haF z (hUb hz)).2, hhg z hz, mul_assoc]

end Tesi.Cousin
