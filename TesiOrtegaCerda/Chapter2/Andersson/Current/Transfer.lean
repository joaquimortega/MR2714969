/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Product
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Smooth

/-!
# Andersson's formula for currents: passage to the limit

For `g` continuous in the bidisc with `|g| ≤ C ω`, `ω` a weight, and `F ∈ L¹(ω dν)`, the integrals
of `g` against the regularisations of `F dν` tend to `∫ g F dν` (blueprint `M50_GeneralData.md`,
steps C2 and C3).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The radius of the `n`-th regularisation. -/
def eps (n : ℕ) : ℝ := 1 / (n + 5)

/-- The dilation of the `n`-th regularisation. -/
def dil (n : ℕ) : ℝ := 1 - 2 * eps n

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_le (n : ℕ) : eps n ≤ 1 / 5 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma tendsto_eps : Tendsto eps atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + 5) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine h.inv_tendsto_atTop.congr fun n ↦ ?_
  simp [eps, one_div]

lemma half_le_dil (n : ℕ) : 1 / 2 ≤ dil n := by unfold dil; linarith [eps_le n]

lemma dil_pos (n : ℕ) : 0 < dil n := by linarith [half_le_dil n]

lemma dil_add (n : ℕ) : dil n + 2 * eps n = 1 := by unfold dil; ring

lemma finrank_C2 : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- The regularisation of the test function `g`. -/
def testReg (g : ℂ × ℂ → ℂ) (n : ℕ) (t : ℂ × ℂ) : ℂ :=
  ∫ z in (bidisc : Set (ℂ × ℂ)), g z * (bump (eps n) (t - dil n • z) : ℂ)

lemma integrable_bump_dil (n : ℕ) (t : ℂ × ℂ) :
    Integrable fun z : ℂ × ℂ ↦ bump (eps n) (t - dil n • z) := by
  have h : Integrable fun y ↦ bump (eps n) (t - y) := by
    refine (integrable_bump_sub (eps_pos n) t).congr (ae_of_all _ fun y ↦ ?_)
    beta_reduce
    rw [← bump_neg, neg_sub]
  exact h.comp_smul (dil_pos n).ne'

lemma integral_bump_dil (n : ℕ) (t : ℂ × ℂ) :
    ∫ z : ℂ × ℂ, bump (eps n) (t - dil n • z) = (dil n ^ 4)⁻¹ := by
  rw [Measure.integral_comp_smul volume (fun y ↦ bump (eps n) (t - y)), finrank_C2,
    abs_of_nonneg (by have := dil_pos n; positivity), smul_eq_mul]
  have e : (fun y ↦ bump (eps n) (t - y)) = fun y ↦ bump (eps n) (y - t) := by
    funext y
    rw [← bump_neg, neg_sub]
  rw [e, integral_bump_sub (eps_pos n), mul_one]

lemma inv_dil_pow_le (n : ℕ) : (dil n ^ 4)⁻¹ ≤ 16 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_le_dil n) 4
  have h' := inv_anti₀ (by positivity) h
  norm_num at h' ⊢
  exact h'

/-- On the support of the bump the weight at `z` is controlled by the weight at `t`. -/
lemma rho_le_of_norm_sub {n : ℕ} {t z : ℂ} (hz : z ∈ disc) (h : ‖t - dil n • z‖ < eps n) :
    t ∈ disc ∧ rho z ≤ 4 * rho t := by
  have hz1 := norm_lt_one_of_mem_disc hz
  have hl := dil_pos n
  have h1 : ‖t‖ ≤ dil n * ‖z‖ + eps n := by
    have h2 := norm_sub_norm_le t (dil n • z)
    rw [norm_smul, Real.norm_of_nonneg hl.le] at h2
    linarith
  have h3 : dil n * (1 - ‖z‖) ≤ 1 - ‖t‖ := by
    have := dil_add n
    have := eps_pos n
    linarith
  have h4 : 0 < 1 - ‖t‖ := lt_of_lt_of_le (mul_pos hl (by linarith)) h3
  refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
  have h5 : 1 / 2 * (1 - ‖z‖) ≤ 1 - ‖t‖ :=
    (mul_le_mul_of_nonneg_right (half_le_dil n) (by linarith)).trans h3
  have h6 : rho z ≤ 2 * (1 - ‖z‖) := by
    simp only [rho]; nlinarith [sq_nonneg (1 - ‖z‖)]
  have h7 : 1 - ‖t‖ ≤ rho t := by
    simp only [rho]; nlinarith [norm_nonneg t]
  linarith

lemma weight_le_of_bump {a b n : ℕ} {t z : ℂ × ℂ} (hz : z ∈ (bidisc : Set (ℂ × ℂ)))
    (h : bump (eps n) (t - dil n • z) ≠ 0) :
    t ∈ (bidisc : Set (ℂ × ℂ)) ∧ weight a b z ≤ 4 ^ (a + b) * weight a b t := by
  have h' := bump_ne_zero (eps_pos n) h
  rw [Prod.norm_def, max_lt_iff] at h'
  obtain ⟨m1, l1⟩ := rho_le_of_norm_sub hz.1 h'.1
  obtain ⟨m2, l2⟩ := rho_le_of_norm_sub hz.2 h'.2
  refine ⟨⟨m1, m2⟩, ?_⟩
  have r1 := (rho_pos m1).le
  calc weight a b z ≤ (4 * rho t.1) ^ a * (4 * rho t.2) ^ b := by
        refine mul_le_mul (pow_le_pow_left₀ (rho_pos hz.1).le l1 a)
          (pow_le_pow_left₀ (rho_pos hz.2).le l2 b) (pow_nonneg (rho_pos hz.2).le b)
          (pow_nonneg (mul_nonneg (by norm_num) r1) a)
    _ = 4 ^ (a + b) * weight a b t := by
        rw [weight, mul_pow, mul_pow, pow_add]
        ring

variable {g : ℂ × ℂ → ℂ} {a b : ℕ} {C : ℝ}

lemma norm_mul_bump_le (hC : 0 ≤ C) (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z)
    (n : ℕ) {t z : ℂ × ℂ} (hz : z ∈ (bidisc : Set (ℂ × ℂ))) :
    ‖g z * (bump (eps n) (t - dil n • z) : ℂ)‖
      ≤ C * 4 ^ (a + b) * weight a b t * bump (eps n) (t - dil n • z) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg (eps_pos n) _)]
  by_cases h : bump (eps n) (t - dil n • z) = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_right ((hg z hz).trans ?_) (bump_nonneg (eps_pos n) _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_le_of_bump hz h).2 hC

lemma integrableOn_mul_bump (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z) (n : ℕ) (t : ℂ × ℂ) :
    IntegrableOn (fun z ↦ g z * (bump (eps n) (t - dil n • z) : ℂ)) (bidisc : Set (ℂ × ℂ)) := by
  have hc : Continuous fun z : ℂ × ℂ ↦ (bump (eps n) (t - dil n • z) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_bump _).comp (by fun_prop))
  refine Integrable.mono' (((integrable_bump_dil n t).const_mul
    (C * 4 ^ (a + b) * weight a b t)).integrableOn)
    ((hgc.aestronglyMeasurable measurableSet_bidisc).mul hc.aestronglyMeasurable) ?_
  exact (ae_restrict_mem measurableSet_bidisc).mono fun z hz ↦ norm_mul_bump_le hC hg n hz

lemma integral_norm_mul_bump_le (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z) (n : ℕ) {t : ℂ × ℂ}
    (ht : t ∈ (bidisc : Set (ℂ × ℂ))) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), ‖g z * (bump (eps n) (t - dil n • z) : ℂ)‖
      ≤ C * 4 ^ (a + b) * 16 * weight a b t := by
  have hw : 0 ≤ C * 4 ^ (a + b) * weight a b t :=
    mul_nonneg (mul_nonneg hC (by positivity)) (weight_nonneg ht)
  have hi := (integrable_bump_dil n t).const_mul (C * 4 ^ (a + b) * weight a b t)
  calc _ ≤ ∫ z in (bidisc : Set (ℂ × ℂ)),
          C * 4 ^ (a + b) * weight a b t * bump (eps n) (t - dil n • z) :=
        integral_mono_ae (integrableOn_mul_bump hgc hC hg n t).norm hi.integrableOn
          ((ae_restrict_mem measurableSet_bidisc).mono fun z hz ↦ norm_mul_bump_le hC hg n hz)
    _ ≤ ∫ z, C * 4 ^ (a + b) * weight a b t * bump (eps n) (t - dil n • z) :=
        setIntegral_le_integral hi (ae_of_all _ fun z ↦ mul_nonneg hw (bump_nonneg (eps_pos n) _))
    _ ≤ C * 4 ^ (a + b) * weight a b t * 16 := by
        rw [integral_const_mul, integral_bump_dil]
        exact mul_le_mul_of_nonneg_left (inv_dil_pow_le n) hw
    _ = _ := by ring

/-- The regularisations of `g` converge to `g` in the bidisc. -/
lemma tendsto_testReg (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) {t : ℂ × ℂ}
    (ht : t ∈ (bidisc : Set (ℂ × ℂ))) : Tendsto (fun n ↦ testReg g n t) atTop (𝓝 (g t)) := by
  set G : ℂ × ℂ → ℂ := (bidisc : Set (ℂ × ℂ)).indicator g
  have e : ∀ n, testReg g n t =
      ((dil n ^ 4)⁻¹ : ℝ) • ∫ w, G ((dil n)⁻¹ • (w + t)) * (bump (eps n) w : ℂ) := by
    intro n
    have h1 : testReg g n t = ∫ z, G ((dil n)⁻¹ • (dil n • z)) *
        (bump (eps n) (dil n • z - t) : ℂ) := by
      rw [testReg, ← integral_indicator measurableSet_bidisc]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only
      rw [inv_smul_smul₀ (dil_pos n).ne', show dil n • z - t = -(t - dil n • z) by abel,
        bump_neg]
      exact indicator_mul_left _ _ fun z ↦ (bump (eps n) (t - dil n • z) : ℂ)
    rw [h1, Measure.integral_comp_smul volume
      (fun y ↦ G ((dil n)⁻¹ • y) * (bump (eps n) (y - t) : ℂ)), finrank_C2,
      abs_of_nonneg (by have := dil_pos n; positivity),
      ← integral_add_right_eq_self (fun y ↦ G ((dil n)⁻¹ • y) * (bump (eps n) (y - t) : ℂ)) t]
    simp only [add_sub_cancel_right]
  have hl : Tendsto dil atTop (𝓝 1) := by
    change Tendsto (fun n ↦ 1 - 2 * eps n) atTop (𝓝 1)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_eps.const_mul 2)
    rwa [mul_zero, sub_zero] at h
  have hI : Tendsto (fun n ↦ ∫ w, G ((dil n)⁻¹ • (w + t)) * (bump (eps n) w : ℂ)) atTop
      (𝓝 (g t)) := by
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    have hca : ContinuousAt g t := hgc.continuousAt (bidisc.isOpen.mem_nhds ht)
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1
      ((Metric.tendsto_nhds.1 hca (η / 2) (half_pos hη)).and (bidisc.isOpen.mem_nhds ht))
    have hsmall : Tendsto (fun n ↦ (dil n)⁻¹ * eps n + |(dil n)⁻¹ - 1| * ‖t‖) atTop (𝓝 0) := by
      have h1 := hl.inv₀ one_ne_zero
      have h2 := (h1.mul tendsto_eps).add ((h1.sub_const 1).abs.mul_const ‖t‖)
      simpa using h2
    filter_upwards [hsmall.eventually_lt_const hδ] with n hn
    have hb : Integrable fun w ↦ (bump (eps n) w : ℂ) :=
      ((continuous_bump _).integrable_of_hasCompactSupport
        (hasCompactSupport_bump (eps_pos n))).ofReal
    have h1 : ∫ w, (bump (eps n) w : ℂ) = 1 := by
      rw [integral_complex_ofReal]
      have h := integral_bump_sub (eps_pos n) 0
      simp only [sub_zero] at h
      rw [h, Complex.ofReal_one]
    have hle : ∀ w, ‖(G ((dil n)⁻¹ • (w + t)) - g t) * (bump (eps n) w : ℂ)‖
        ≤ η / 2 * bump (eps n) w := by
      intro w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg (eps_pos n) _)]
      by_cases hw : bump (eps n) w = 0
      · simp [hw]
      have hw' := bump_ne_zero (eps_pos n) hw
      have hd : dist ((dil n)⁻¹ • (w + t)) t < δ := by
        have e2 : (dil n)⁻¹ • (w + t) - t = (dil n)⁻¹ • w + ((dil n)⁻¹ - 1) • t := by
          rw [smul_add, sub_smul, one_smul]
          abel
        rw [dist_eq_norm, e2]
        refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hn
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (dil_pos n).le),
          Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hw'.le (inv_nonneg.2 (dil_pos n).le)) le_rfl
      obtain ⟨h3, h4⟩ := H hd
      refine mul_le_mul_of_nonneg_right ?_ (bump_nonneg (eps_pos n) _)
      rw [show G ((dil n)⁻¹ • (w + t)) = g _ from indicator_of_mem h4 g, ← dist_eq_norm]
      exact h3.le
    have hbr : Integrable fun w ↦ bump (eps n) w :=
      (continuous_bump _).integrable_of_hasCompactSupport (hasCompactSupport_bump (eps_pos n))
    have hdi : Integrable fun w ↦ (G ((dil n)⁻¹ • (w + t)) - g t) * (bump (eps n) w : ℂ) := by
      have hGm : AEStronglyMeasurable G volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_bidisc).2
          (hgc.aestronglyMeasurable measurableSet_bidisc)
      have hq : QuasiMeasurePreserving (fun w : ℂ × ℂ ↦ (dil n)⁻¹ • (w + t))
          volume volume := by
        refine (show QuasiMeasurePreserving (fun y : ℂ × ℂ ↦ (dil n)⁻¹ • y)
          volume volume from ⟨by fun_prop, ?_⟩).comp
          (measurePreserving_add_right volume t).quasiMeasurePreserving
        rw [Measure.map_addHaar_smul volume (inv_ne_zero (dil_pos n).ne')]
        exact Measure.smul_absolutelyContinuous
      exact Integrable.mono' (hbr.const_mul (η / 2))
        (((hGm.comp_quasiMeasurePreserving hq).sub aestronglyMeasurable_const).mul
          hb.aestronglyMeasurable) (ae_of_all _ hle)
    have hsum : Integrable fun w ↦ G ((dil n)⁻¹ • (w + t)) * (bump (eps n) w : ℂ) :=
      (hdi.add (hb.const_mul (g t))).congr (ae_of_all _ fun w ↦ by
        simp only [Pi.add_apply]; ring)
    have hdiff : (∫ w, G ((dil n)⁻¹ • (w + t)) * (bump (eps n) w : ℂ)) - g t
        = ∫ w, (G ((dil n)⁻¹ • (w + t)) - g t) * (bump (eps n) w : ℂ) := by
      simp only [sub_mul]
      rw [integral_sub hsum (hb.const_mul _), integral_const_mul, h1, mul_one]
    rw [dist_eq_norm, hdiff]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hbr.const_mul (η / 2))
      (ae_of_all _ hle)) ?_
    have h5 := integral_bump_sub (eps_pos n) 0
    simp only [sub_zero] at h5
    rw [integral_const_mul, h5, mul_one]
    exact half_lt_self hη
  have h := ((hl.pow 4).inv₀ (by norm_num)).smul hI
  simp only [one_pow, inv_one, one_smul] at h
  exact h.congr fun n ↦ (e n).symm

/-! ### The transfer -/

variable {ν : Measure (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}

lemma ae_mem_bidisc_of_compl (hν : ν (bidisc : Set (ℂ × ℂ))ᶜ = 0) :
    ∀ᵐ t ∂ν, t ∈ (bidisc : Set (ℂ × ℂ)) := measure_eq_zero_iff_ae_notMem.1 hν |>.mono
  fun _ h ↦ not_not.1 h

variable [SFinite ν]

lemma integrable_prod_bump (hν : ν (bidisc : Set (ℂ × ℂ))ᶜ = 0) (hF : AEStronglyMeasurable F ν)
    (hFi : Integrable (fun t ↦ weight a b t * ‖F t‖) ν)
    (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z) (n : ℕ) :
    Integrable (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
        g q.1 * (bump (eps n) (q.2 - dil n • q.1) : ℂ) * F q.2)
      ((volume.restrict (bidisc : Set (ℂ × ℂ))).prod ν) := by
  have hm : AEStronglyMeasurable (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      g q.1 * (bump (eps n) (q.2 - dil n • q.1) : ℂ) * F q.2)
      ((volume.restrict (bidisc : Set (ℂ × ℂ))).prod ν) := by
    have hc : Continuous fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
        (bump (eps n) (q.2 - dil n • q.1) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_bump _).comp (by fun_prop))
    exact ((hgc.aestronglyMeasurable measurableSet_bidisc).comp_fst.mul
      hc.aestronglyMeasurable).mul hF.comp_snd
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · filter_upwards with t
    exact (integrableOn_mul_bump hgc hC hg n t).mul_const _
  refine Integrable.mono' (hFi.const_mul (C * 4 ^ (a + b) * 16))
    hm.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [ae_mem_bidisc_of_compl hν] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul _ (F t)]
  rw [integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (integral_norm_mul_bump_le hgc hC hg n ht) (norm_nonneg _)

/-- **Fubini** at the level of the regularisations. -/
lemma integral_mul_reg (hν : ν (bidisc : Set (ℂ × ℂ))ᶜ = 0) (hF : AEStronglyMeasurable F ν)
    (hFi : Integrable (fun t ↦ weight a b t * ‖F t‖) ν)
    (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z) (n : ℕ) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), g z * ∫ t, (bump (eps n) (t - dil n • z) : ℂ) * F t ∂ν
      = ∫ t, testReg g n t * F t ∂ν := by
  simp only [testReg, ← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  exact integral_integral_swap (integrable_prod_bump hν hF hFi hgc hC hg n)

/-- **The limit** of the regularised integrals. -/
lemma tendsto_integral_testReg (hν : ν (bidisc : Set (ℂ × ℂ))ᶜ = 0)
    (hF : AEStronglyMeasurable F ν) (hFi : Integrable (fun t ↦ weight a b t * ‖F t‖) ν)
    (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z) :
    Tendsto (fun n ↦ ∫ t, testReg g n t * F t ∂ν) atTop (𝓝 (∫ t, g t * F t ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun t ↦ C * 4 ^ (a + b) * 16 * (weight a b t * ‖F t‖)) (fun n ↦ ?_)
    (hFi.const_mul _) (fun n ↦ ?_) ?_
  · have h := (integrable_prod_bump hν hF hFi hgc hC hg n).integral_prod_right
    refine h.aestronglyMeasurable.congr (ae_of_all _ fun t ↦ ?_)
    simp only [testReg, ← integral_mul_const]
  · filter_upwards [ae_mem_bidisc_of_compl hν] with t ht
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans
      (integral_norm_mul_bump_le hgc hC hg n ht)) (norm_nonneg _)
  · filter_upwards [ae_mem_bidisc_of_compl hν] with t ht
    exact (tendsto_testReg hgc ht).mul_const _

end Tesi.Andersson
