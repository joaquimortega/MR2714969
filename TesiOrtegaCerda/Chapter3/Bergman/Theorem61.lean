/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter3.Bergman.Stability
public import AnalysisToolkit.Complex.JensenZeros
public import AnalysisToolkit.Disc.PseudoHyperbolic
public import TauCeti.MeasureTheory.Integral.Circle.Average

/-!
# Necessity for interpolation in `B^p_α` (M36)

Chapter 3, §6 of the thesis: Lemma 6.6 and Theorem 6.1, that an interpolating sequence for
`B^p_α`, `1 ≤ p < ∞`, `α > -1`, is separated and has upper density less than `(α + 1) / p`.

## Implementation notes

### Part B

* CORRECTION. In the proof of Theorem 6.1 the thesis bounds the means of `log |f|` by
  `((α + 1) / p) log (1 / (1 - r))` without proof; the pointwise bound of Lemma 6.2 gives only
  `(α + 2) / p`. Jensen's inequality for `|f|^p` on each circle `|z| = t`, `r < t < 1`, and the
  integral of `|f|^p (1 - |z|²)^α` over the ring `r < |z| < 1` give the bound
  (`jensen_bound`). No monotonicity of the circle means is used.
* NOTEBOOK. The perturbation of the sequence in Theorem 6.1 is not defined at `a = 0`: only the
  points with `|a| > 1/2` are moved, which are the only ones that count in the density.
* SIMPLIFICATION. In Jensen's inequality for `|f|^p` on a circle, the zeros of `f` on the circle
  form a null set, so no lower bound for the mean is needed.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Bergman

variable {p α : ℝ}

/-! ### Integrals with the weight -/

/-- The integral with respect to `(1 - |z|²)^α dm` in polar coordinates. -/
theorem lintegral_weight_eq_polar {G : ℂ → ℝ≥0∞} (hG : Measurable G) (α : ℝ) :
    ∫⁻ z, G z ∂weight α = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t * (1 - t ^ 2) ^ α) *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 t θ) := by
  set H : ℂ → ℝ≥0∞ := disc.indicator fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * G z with hH
  have hHm : Measurable H :=
    ((by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)).mul
      hG).indicator measurableSet_ball
  have h1 : ∫⁻ z, G z ∂weight α = ∫⁻ z, H z := by
    rw [weight, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG, hH,
      lintegral_indicator measurableSet_ball]
    rfl
  have hcm : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * H (circleMap 0 q.1 q.2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hHm.comp ?_)
    unfold circleMap
    fun_prop
  have h2 : ∫⁻ z, H z =
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal q.1 * H (circleMap 0 q.1 q.2) := by
    rw [← Complex.lintegral_comp_polarCoord_symm H, polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ ↦ ?_
    have : Complex.polarCoord.symm q = circleMap 0 q.1 q.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    simp only [this, smul_eq_mul]
  rw [h1, h2, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hcm.aemeasurable,
    ← Ioo_union_Ici_eq_Ioi zero_lt_one,
    lintegral_union measurableSet_Ici (Set.disjoint_left.2
      fun t (ht : t ∈ Ioo (0 : ℝ) 1) (h : t ∈ Ici (1 : ℝ)) ↦ ht.2.not_ge h)]
  have hmem : ∀ t : ℝ, 0 < t → ∀ θ, circleMap 0 t θ ∈ disc ↔ t < 1 := fun t ht θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos ht]
  have h3 : ∫⁻ t in Ici (1 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal t * H (circleMap 0 t θ) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ici fun t (ht : 1 ≤ t) ↦ ?_
    have h0 : ∀ θ, H (circleMap 0 t θ) = 0 := fun θ ↦
      indicator_of_notMem (fun h ↦ ht.not_gt ((hmem t (one_pos.trans_le ht) θ).1 h)) _
    simp [h0]
  rw [h3, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h4 : ∀ θ, ENNReal.ofReal t * H (circleMap 0 t θ) =
      ENNReal.ofReal (t * (1 - t ^ 2) ^ α) * G (circleMap 0 t θ) := by
    intro θ
    rw [hH, indicator_of_mem ((hmem t ht.1 θ).2 ht.2), norm_circleMap_zero, abs_of_pos ht.1,
      ← mul_assoc, ← ENNReal.ofReal_mul ht.1.le]
  simp only [h4]
  rw [lintegral_const_mul]
  refine hG.comp ?_
  unfold circleMap
  fun_prop

/-- The integral of the radial weight over `(r, 1)`. -/
theorem lintegral_Ioo_weight (hα : -1 < α) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ t in Ioo r 1, ENNReal.ofReal (t * (1 - t ^ 2) ^ α) =
      ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1) / (2 * (α + 1))) := by
  have hα1 : 0 < α + 1 := by linarith
  set Φ : ℝ → ℝ := fun t ↦ -((1 - t ^ 2) ^ (α + 1) / (2 * (α + 1))) with hΦ
  have hcont : ContinuousOn Φ (Icc r 1) :=
    (((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
      fun _ _ ↦ Or.inr hα1.le).div_const _).neg
  have hpos : ∀ t ∈ Ioo r 1, 0 < 1 - t ^ 2 := fun t ht ↦ by
    nlinarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ Ioo r 1, HasDerivAt Φ (t * (1 - t ^ 2) ^ α) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := ((h1.rpow_const (p := α + 1) (Or.inl (hpos t ht).ne')).div_const
      (2 * (α + 1))).neg
    refine h2.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp
  have hnn : ∀ t ∈ Ioo r 1, 0 ≤ t * (1 - t ^ 2) ^ α := fun t ht ↦
    mul_nonneg (hr.trans ht.1.le) (Real.rpow_nonneg (hpos t ht).le _)
  have hint : IntegrableOn (fun t ↦ t * (1 - t ^ 2) ^ α) (Ioc r 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1.le hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr1.le).2 hint)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_mem measurableSet_Ioo).mono hnn), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr1.le, hFTC]
  congr 1
  simp [hΦ, Real.zero_rpow hα1.ne']

/-- A function with all its circle integrals over `(r, 1)` at least `2π B` has a large integral. -/
theorem le_lintegral_weight (hα : -1 < α) {G : ℂ → ℝ≥0∞} (hG : Measurable G) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) {B : ℝ≥0∞}
    (h : ∀ t ∈ Ioo r 1, B * ENNReal.ofReal (2 * Real.pi) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 t θ)) :
    B * ENNReal.ofReal (Real.pi * (1 - r ^ 2) ^ (α + 1) / (α + 1)) ≤ ∫⁻ z, G z ∂weight α := by
  have hα1 : 0 < α + 1 := by linarith
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hsplit : ENNReal.ofReal (Real.pi * (1 - r ^ 2) ^ (α + 1) / (α + 1)) =
      ENNReal.ofReal ((1 - r ^ 2) ^ (α + 1) / (2 * (α + 1))) *
        ENNReal.ofReal (2 * Real.pi) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg h1 _) (by positivity))]
    congr 1
    field_simp
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (t * (1 - t ^ 2) ^ α) := by fun_prop
  rw [lintegral_weight_eq_polar hG]
  calc B * ENNReal.ofReal (Real.pi * (1 - r ^ 2) ^ (α + 1) / (α + 1))
      = ∫⁻ t in Ioo r 1, ENNReal.ofReal (t * (1 - t ^ 2) ^ α) *
          (B * ENNReal.ofReal (2 * Real.pi)) := by
        rw [lintegral_mul_const _ hm, lintegral_Ioo_weight hα hr hr1, hsplit]
        ring
    _ ≤ ∫⁻ t in Ioo r 1, ENNReal.ofReal (t * (1 - t ^ 2) ^ α) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 t θ) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul_right (h t ht) _
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_left hr)

theorem weight_univ_lt_top (hα : -1 < α) : weight α univ < ∞ := by
  have h := lintegral_weight_eq_polar (G := fun _ ↦ 1) measurable_const α
  rw [lintegral_one] at h
  simp only [setLIntegral_const, one_mul, Real.volume_Ioo] at h
  rw [h, lintegral_mul_const _ (by fun_prop), lintegral_Ioo_weight hα le_rfl zero_lt_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ### Lemma 6.6 -/

theorem norm_mobius (z a : ℂ) : ‖mobius z a‖ = rho z a := norm_div _ _

theorem rho_zero_left (a : ℂ) : rho 0 a = ‖a‖ := by simp [rho]

theorem injOn_mobius {z : ℂ} (hz : z ∈ disc) : InjOn (mobius z) disc :=
  (AnalysisToolkit.bijOn_discInvolution (mem_ball_zero_iff.1 hz)).injOn

/-- The `ℓ^p` norm of the data `1 / a` on a sequence which stays away from the origin. -/
private theorem seqNorm_inv_le (hp : 1 ≤ p) {Γ : Set ℂ} (hΓ : Γ ⊆ disc) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ a ∈ Γ, δ ≤ ‖a‖) {S : ℝ≥0∞}
    (hS : ∑' a : Γ, ENNReal.ofReal ((1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + (α + 1))) ≤ S) :
    seqNorm p α Γ (fun a ↦ a⁻¹) ≤ ENNReal.ofReal δ⁻¹ * S ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hsum : ∑' a : Γ, ENNReal.ofReal
      (‖(a : ℂ)⁻¹‖ ^ p * (1 - ‖(a : ℂ)‖ ^ 2) ^ (α + 2)) ≤ ENNReal.ofReal δ⁻¹ ^ p * S := by
    have hterm : ∀ a : Γ, ENNReal.ofReal
        (‖(a : ℂ)⁻¹‖ ^ p * (1 - ‖(a : ℂ)‖ ^ 2) ^ (α + 2)) ≤
        ENNReal.ofReal δ⁻¹ ^ p * ENNReal.ofReal ((1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + (α + 1))) := by
      intro a
      rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hδ.le) hp0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.2 hδ.le) _),
        show 1 + (α + 1) = α + 2 by ring]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ?_ _))
      · refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
        rw [norm_inv]
        exact inv_anti₀ hδ (hfar a a.property)
      · have := mem_ball_zero_iff.1 (hΓ a.property)
        nlinarith [norm_nonneg (a : ℂ)]
    refine (_root_.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
  refine (ENNReal.rpow_le_rpow hsum (one_div_nonneg.2 hp0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The norm of `1 - w f(w)` is at most the norm of `1` plus the norm of `f`. -/
private theorem bergmanNorm_one_sub_mul_le (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disc) :
    bergmanNorm p α (fun w ↦ 1 - w * f w) ≤
      bergmanNorm p α (fun _ ↦ 1) + bergmanNorm p α f := by
  have hwfd : DifferentiableOn ℂ (fun w ↦ w * f w) disc := differentiableOn_id.mul hf
  have hwfn : bergmanNorm p α (fun w ↦ w * f w) ≤ bergmanNorm p α f := by
    refine eLpNorm_mono_ae (aestronglyMeasurable_weight hwfd α) ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hw).le
  exact (eLpNorm_sub_le (f := fun _ ↦ 1) (g := fun w ↦ w * f w)
    (ENNReal.one_le_ofReal.2 hp)).trans (add_le_add le_rfl hwfn)

/-- Dividing by a bound of the norm gives a function of the unit ball. -/
private theorem bergmanNorm_inv_mul_le_one {f : ℂ → ℂ} {A : ℝ} (hA : 0 < A)
    (hf : bergmanNorm p α f ≤ ENNReal.ofReal A) :
    bergmanNorm p α (fun w ↦ (A⁻¹ : ℂ) * f w) ≤ 1 := by
  have hsmul : (fun w ↦ (A⁻¹ : ℂ) * f w) = (A⁻¹ : ℂ) • f := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]
  have h2 : bergmanNorm p α (fun w ↦ (A⁻¹ : ℂ) * f w) = ‖(A⁻¹ : ℂ)‖ₑ * bergmanNorm p α f := by
    rw [hsmul]
    exact eLpNorm_const_smul _ _ _ _
  have h3 : ‖(A⁻¹ : ℂ)‖ₑ = ENNReal.ofReal A⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le]
  rw [h2, h3]
  refine (mul_le_mul_right hf _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]

/-- **Lemma 6.6.** -/
theorem lemma6_6 (hp : 1 ≤ p) (hα : -1 < α) {δ : ℝ} (hδ : 0 < δ) (l : ℝ≥0) : ∃ c : ℝ, 0 < c ∧
    ∀ Γ ⊆ disc, InterpolatesWith p α Γ l → ∀ z ∈ disc, (∀ a ∈ Γ, δ ≤ rho z a) →
      ∃ f, MemBergman p α f ∧ bergmanNorm p α f ≤ 1 ∧ (∀ a ∈ Γ, f a = 0) ∧
        c ≤ (1 - ‖z‖ ^ 2) ^ ((α + 2) / p) * ‖f z‖ := by
  have hp0 : 0 < p := by linarith
  set L : ℝ≥0 := max l 1
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨K, hK0, hK⟩ := proposition6_3 hp hα
  set δs : ℝ := min (K / L) 1
  have hδs0 : 0 < δs := lt_min (div_pos hK0 hL0) one_pos
  obtain ⟨C, hC⟩ := lemma6_5_sum hδs0
  set S : ℝ≥0∞ := ENNReal.ofReal (C * (1 + (α + 1)) / (α + 1))
  set B : ℝ≥0∞ := ENNReal.ofReal δ⁻¹ * S ^ (1 / p)
  have hBt : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (weight α) := ⟨weight_univ_lt_top hα⟩
  have h1m : MemLp (fun _ : ℂ ↦ (1 : ℂ)) (ENNReal.ofReal p) (weight α) := memLp_const 1
  set A : ℝ≥0∞ := bergmanNorm p α (fun _ ↦ 1) + L * B
  have hAt : A ≠ ∞ := ENNReal.add_ne_top.2
    ⟨h1m.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hBt.ne⟩
  set A' : ℝ := max A.toReal 1
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨A'⁻¹, inv_pos.2 hA'0, fun Γ hΓ h z hz hfar ↦ ?_⟩
  -- the sequence moved by the automorphism
  set Γ' := mobius z '' Γ
  have hΓ'd : Γ' ⊆ disc := image_subset_iff.2 fun a ha ↦ mapsTo_mobius hz (hΓ ha)
  have hhL : InterpolatesWith p α Γ L := h.mono (le_max_left _ _)
  have h' : InterpolatesWith p α Γ' L := hhL.image_mobius hp hz hΓ
  have hsep : SeparatedBy δs Γ' := fun a ha b hb hab ↦
    (min_le_left _ _).trans (hK Γ' hΓ'd L hL0 h' a ha b hb hab)
  have hfar' : ∀ a ∈ Γ', δ ≤ ‖a‖ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [norm_mobius]
    exact hfar a ha
  -- the data `1 / a`
  have hN : seqNorm p α Γ' (fun a ↦ a⁻¹) ≤ B :=
    seqNorm_inv_le hp hΓ'd hδ hfar' (hC Γ' hΓ'd hsep (α + 1) (by linarith))
  obtain ⟨f, hf, hfb, hfn⟩ := h' _ (hN.trans_lt hBt)
  -- the function `1 - w f(w)`
  set wf : ℂ → ℂ := fun w ↦ w * f w with hwf
  have hwfd : DifferentiableOn ℂ wf disc := differentiableOn_id.mul hf.1
  set g : ℂ → ℂ := fun w ↦ (A'⁻¹ : ℂ) * (1 - wf w) with hg
  have hgd : DifferentiableOn ℂ g disc := ((differentiableOn_const 1).sub hwfd).const_mul _
  have hgn : bergmanNorm p α g ≤ 1 := by
    refine bergmanNorm_inv_mul_le_one hA'0 ?_
    have h4 : A ≤ ENNReal.ofReal A' := by
      rw [← ENNReal.ofReal_toReal hAt]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine le_trans ((bergmanNorm_one_sub_mul_le hp hf.1).trans ?_) h4
    exact add_le_add le_rfl (hfn.trans (mul_le_mul_right hN _))
  have hgmem : MemBergman p α g := ⟨hgd, hgn.trans_lt ENNReal.one_lt_top⟩
  -- back to `Γ`
  obtain ⟨G, hG, hGn, hGv⟩ := exists_transform hp hz hgmem
  refine ⟨G, hG, hGn ▸ hgn, fun a ha ↦ ?_, ?_⟩
  · have ha' : mobius z a ∈ Γ' := mem_image_of_mem _ ha
    have h0 : mobius z a ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hfar' _ ha'))
    have hg0 : g (mobius z a) = 0 := by
      simp only [hg, hwf, hfb _ ha', mul_inv_cancel₀ h0, sub_self, mul_zero]
    have h1 := hGv a (hΓ ha)
    rw [show normalized p α g (mobius z a) = 0 by simp [normalized, hg0], norm_zero,
      norm_eq_zero] at h1
    exact eq_of_normalized_eq (p := p) (α := α) (g := fun _ ↦ 0) (hΓ ha)
      (h1.trans (by simp [normalized]))
  · have h1 := hGv z hz
    have h2 : mobius z z = 0 := by simp [mobius]
    have h3 : ‖normalized p α g 0‖ = A'⁻¹ := by
      simp [normalized, hg, hwf, abs_of_pos hA'0]
    rw [h2, h3, normalized, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weightFactor_pos hz p α).le] at h1
    exact h1.ge

/-! ### Jensen's inequality -/

/-- If the mean of `log |g|` on a circle is at least `m`, the integral of `|g|^p` on it is at least
`2π e^{pm}`. -/
theorem le_lintegral_circle_of_le_circleAverage (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g disc) (hg0 : g 0 ≠ 0) {t m : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hm : m ≤ Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 t) :
    ENNReal.ofReal (Real.exp (p * m)) * ENNReal.ofReal (2 * Real.pi) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖g (circleMap 0 t θ)‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have han : AnalyticOnNhd ℂ g disc := hg.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) t ⊆ disc := closedBall_subset_ball ht1
  have hmem : ∀ θ, circleMap 0 t θ ∈ closedBall (0 : ℂ) t := fun θ ↦
    circleMap_mem_closedBall 0 ht.le θ
  set H : ℝ → ℝ := fun θ ↦ ‖g (circleMap 0 t θ)‖ with hH
  have hHc : Continuous H :=
    (hg.continuousOn.comp_continuous (continuous_circleMap 0 t) fun θ ↦ hsub (hmem θ)).norm
  have hHp : Continuous fun θ ↦ H θ ^ p := hHc.rpow_const fun _ ↦ Or.inr hp0.le
  -- the zeros of `g` on the circle form a null set
  have hfin : (closedBall (0 : ℂ) t ∩ g ⁻¹' {0}).Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall (0 : ℂ) t) inter_subset_left
    have hfr : ∃ᶠ y in 𝓝[≠] x, g y = 0 :=
      (accPt_iff_frequently_nhdsNE.1 hacc).mono fun y hy ↦ hy.2
    exact hg0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 1).isPreconnected (hsub hx) hfr (mem_ball_self one_pos))
  have hae : ∀ᵐ θ : ℝ, g (circleMap 0 t θ) ≠ 0 := by
    have h := (hfin.countable.preimage_circleMap 0 ht.ne').ae_notMem volume
    filter_upwards [h] with θ hθ h0 using hθ ⟨hmem θ, h0⟩
  -- integrability of `log |g|`
  have hlog : IntervalIntegrable (fun θ ↦ Real.log (H θ)) volume (-Real.pi) Real.pi := by
    have h1 : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 t := by
      refine (han.mono ?_).meromorphicOn.circleIntegrable_log_norm
      rw [abs_of_pos ht]
      exact sphere_subset_closedBall.trans hsub
    have hper : Function.Periodic (fun θ ↦ Real.log (H θ)) (2 * Real.pi) := fun θ ↦ by
      simp only [hH, periodic_circleMap 0 t θ]
    refine hper.intervalIntegrable Real.two_pi_pos.ne' (t := 0) ?_ _ _
    rw [zero_add]
    exact h1
  have hI : 2 * Real.pi * m ≤ ∫ θ in (-Real.pi)..Real.pi, Real.log (H θ) := by
    rw [TauCeti.circleAverage_eq_integral_neg_pi_pi, smul_eq_mul,
      le_inv_mul_iff₀ Real.two_pi_pos] at hm
    exact hm
  set E : ℝ := Real.exp (p * m) with hE
  have hint : IntervalIntegrable (fun θ ↦ E * (1 - p * m) + E * p * Real.log (H θ)) volume
      (-Real.pi) Real.pi := intervalIntegrable_const.add (hlog.const_mul _)
  have hle : E * (2 * Real.pi) ≤ ∫ θ in (-Real.pi)..Real.pi, H θ ^ p := by
    have h1 : ∫ θ in (-Real.pi)..Real.pi, (E * (1 - p * m) + E * p * Real.log (H θ)) ≤
        ∫ θ in (-Real.pi)..Real.pi, H θ ^ p := by
      refine intervalIntegral.integral_mono_ae hπ hint (hHp.intervalIntegrable _ _) ?_
      filter_upwards [hae] with θ hθ
      have h0 : 0 < H θ := norm_pos_iff.2 hθ
      have h2 := Real.add_one_le_exp (p * Real.log (H θ) - p * m)
      rw [Real.rpow_def_of_pos h0, mul_comm (Real.log (H θ))]
      calc E * (1 - p * m) + E * p * Real.log (H θ)
          = E * (p * Real.log (H θ) - p * m + 1) := by ring
        _ ≤ E * Real.exp (p * Real.log (H θ) - p * m) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (p * Real.log (H θ)) := by
            rw [hE, ← Real.exp_add]
            ring_nf
    rw [intervalIntegral.integral_add intervalIntegrable_const (hlog.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left hI (mul_nonneg (Real.exp_pos (p * m)).le hp0.le)
    rw [← hE] at h3
    linarith
  refine (ENNReal.ofReal_mul (Real.exp_pos _).le).symm.le.trans
    ((ENNReal.ofReal_le_ofReal hle).trans_eq ?_)
  rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hHp.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun θ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]

/-- Jensen's inequality for a function of the unit ball of `B^p_α` with `|g(0)| ≥ c`: the sum
`∑ log (r / |u|)` over zeros `u` with `|u| ≤ r` is at most `((α+1)/p) log (1/(1-r)) + C`. -/
theorem jensen_bound (hp : 1 ≤ p) (hα : -1 < α) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ,
    ∀ g : ℂ → ℂ, DifferentiableOn ℂ g disc → bergmanNorm p α g ≤ 1 → c ≤ ‖g 0‖ →
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ Z : Finset ℂ, (∀ u ∈ Z, g u = 0 ∧ ‖u‖ ≤ r) →
        ∑ u ∈ Z, Real.log (r / ‖u‖) ≤ C + (α + 1) / p * Real.log (1 / (1 - r)) := by
  classical
  have hp0 : 0 < p := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hA : 0 < Real.pi / (α + 1) := div_pos Real.pi_pos hα1
  refine ⟨-Real.log c - Real.log (Real.pi / (α + 1)) / p, fun g hg hgn hg0 r hr Z hZ ↦ ?_⟩
  set L : ℝ := ∑ u ∈ Z, Real.log (r / ‖u‖)
  have h0 : g 0 ≠ 0 := norm_pos_iff.1 (hc.trans_le hg0)
  set G : ℂ → ℝ≥0∞ := disc.indicator fun z ↦ ‖g z‖ₑ ^ p with hG
  have hGm : Measurable G := by
    have h1 : ContinuousOn (fun z ↦ ‖g z‖ₑ ^ p) disc :=
      ENNReal.continuous_rpow_const.comp_continuousOn hg.continuousOn.eNorm
    have h2 := h1.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const measurableSet_ball
    rwa [hG, ← piecewise_eq_indicator]
  have hGn : ∫⁻ z, G z ∂weight α ≤ 1 := by
    have h1 : ∫⁻ z, G z ∂weight α = ∫⁻ z, ‖g z‖ₑ ^ p ∂weight α := by
      refine lintegral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact indicator_of_mem hz _
    rw [h1, lintegral_enorm_rpow_eq hp hg]
    exact (ENNReal.rpow_le_rpow hgn hp0.le).trans_eq (ENNReal.one_rpow _)
  set m : ℝ := Real.log c + L with hm
  have hring : ENNReal.ofReal (Real.exp (p * m)) *
      ENNReal.ofReal (Real.pi * (1 - r ^ 2) ^ (α + 1) / (α + 1)) ≤ 1 := by
    refine le_trans (le_lintegral_weight hα hGm hr.1.le hr.2 fun t ht ↦ ?_) hGn
    have ht0 : 0 < t := hr.1.trans ht.1
    have han : AnalyticOnNhd ℂ g (closedBall 0 t) :=
      (hg.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball ht.2)
    have hJ := AnalysisToolkit.sum_log_div_norm_add_le_circleAverage ht0 han h0 Z fun u hu ↦
      ⟨(hZ u hu).1, by rw [sub_zero]; exact (hZ u hu).2.trans ht.1.le⟩
    simp only [sub_zero] at hJ
    have hmJ : m ≤ Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 t := by
      refine le_trans ?_ hJ
      rw [hm, add_comm]
      refine add_le_add (Finset.sum_le_sum fun u hu ↦ ?_) (Real.log_le_log hc hg0)
      have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h ↦ h0 (h ▸ (hZ u hu).1)
      exact Real.log_le_log (div_pos hr.1 hu0) (div_le_div_of_nonneg_right ht.1.le hu0.le)
    refine (le_lintegral_circle_of_le_circleAverage hp hg h0 ht0 ht.2 hmJ).trans_eq ?_
    refine lintegral_congr fun θ ↦ ?_
    have : circleMap 0 t θ ∈ disc := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos ht0]
      exact ht.2
    rw [hG, indicator_of_mem this]
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h1r2 : 1 - r ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h2 : 0 < 1 - r ^ 2 := h1r.trans_le h1r2
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_one] at hring
  have h3 := Real.log_le_log (by positivity) hring
  rw [show Real.pi * (1 - r ^ 2) ^ (α + 1) / (α + 1) =
      Real.pi / (α + 1) * (1 - r ^ 2) ^ (α + 1) by ring,
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hA (Real.rpow_pos_of_pos h2 _)).ne',
    Real.log_mul hA.ne' (Real.rpow_pos_of_pos h2 _).ne', Real.log_exp, Real.log_rpow h2,
    Real.log_one] at h3
  have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log h1r h1r2) hα1.le
  have h5 : p * m ≤ -Real.log (Real.pi / (α + 1)) - (α + 1) * Real.log (1 - r) := by linarith
  rw [← le_div_iff₀' hp0] at h5
  have h6 : (-Real.log (Real.pi / (α + 1)) - (α + 1) * Real.log (1 - r)) / p =
      -(Real.log (Real.pi / (α + 1)) / p) + (α + 1) / p * Real.log (1 / (1 - r)) := by
    rw [one_div, Real.log_inv]
    ring
  rw [h6, hm] at h5
  linarith

/-! ### The perturbation of Theorem 6.1 -/

/-- The logarithmic inequality: moving the modulus `x` by the pseudohyperbolic distance `d`
towards the origin multiplies `log (1/x)` at least by `1 + d`. -/
theorem one_add_mul_log_le {d x : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) (hx : 1 / 2 < x)
    (hx1 : x < 1) :
    (1 + d) * Real.log (1 / x) ≤ Real.log (1 / ((x - d) / (1 - d * x))) := by
  set F : ℝ → ℝ := fun y ↦ Real.log (y - d) - Real.log (1 - d * y) - (1 + d) * Real.log y
    with hF
  have hpos : ∀ y ∈ Icc x 1, 0 < y - d ∧ 0 < 1 - d * y ∧ 0 < y := fun y hy ↦ by
    have h1 : 1 / 2 < y := hx.trans_le hy.1
    have h2 := mul_le_mul_of_nonneg_left hy.2 hd.le
    exact ⟨by linarith, by linarith, by linarith⟩
  have hderiv : ∀ y ∈ Icc x 1,
      HasDerivAt F (1 / (y - d) - -d / (1 - d * y) - (1 + d) * y⁻¹) y := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hpos y hy
    have h4 : HasDerivAt (fun y ↦ 1 - d * y) (-d) y := by
      simpa using ((hasDerivAt_id y).const_mul d).const_sub 1
    exact ((((hasDerivAt_id y).sub_const d).log h1.ne').sub (h4.log h2.ne')).sub
      ((Real.hasDerivAt_log h3.ne').const_mul (1 + d))
  have hmono : MonotoneOn F (Icc x 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x 1)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ ?_
    have hy' : y ∈ Icc x 1 := interior_subset hy
    obtain ⟨h1, h2, h3⟩ := hpos y hy'
    have h5 : 1 / (y - d) - -d / (1 - d * y) - (1 + d) * y⁻¹ =
        d * (1 / (y * (y - d)) - 1 / y) + d / (1 - d * y) := by
      field_simp
      ring
    have h6 : 1 / y ≤ 1 / (y * (y - d)) := by
      refine one_div_le_one_div_of_le (mul_pos h3 h1) ?_
      exact mul_le_of_le_one_right h3.le (by linarith [hy'.2])
    rw [h5]
    exact add_nonneg (mul_nonneg hd.le (sub_nonneg.2 h6)) (div_nonneg hd.le h2.le)
  have h := hmono (left_mem_Icc.2 hx1.le) (right_mem_Icc.2 hx1.le) hx1.le
  have h1 : F 1 = 0 := by simp [hF]
  rw [h1] at h
  obtain ⟨h2, h3, -⟩ := hpos x (left_mem_Icc.2 hx1.le)
  rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div h2.ne' h3.ne']
  simp only [hF] at h
  linarith

/-- The point of the radius of `a` at pseudohyperbolic distance `d` of `a`, towards the origin. -/
private noncomputable def pull (d : ℝ) (a : ℂ) : ℂ :=
  (((‖a‖ - d) / (1 - d * ‖a‖) / ‖a‖ : ℝ) : ℂ) * a

private theorem pull_spec {d : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) {a : ℂ} (ha : 1 / 2 < ‖a‖)
    (ha1 : ‖a‖ < 1) : ‖pull d a‖ = (‖a‖ - d) / (1 - d * ‖a‖) ∧ 1 / 4 ≤ ‖pull d a‖ ∧
      ‖pull d a‖ < ‖a‖ ∧ rho a (pull d a) = d := by
  have hx0 : 0 < ‖a‖ := by linarith
  have h1 : d * ‖a‖ ≤ d := mul_le_of_le_one_right hd.le ha1.le
  have h2 : 0 < 1 - d * ‖a‖ := by linarith
  set T : ℝ := (‖a‖ - d) / (1 - d * ‖a‖) with hT
  have hT0 : 0 < T := div_pos (by linarith) h2
  have hsq : 0 < 1 - ‖a‖ ^ 2 := by nlinarith
  have hxT : ‖a‖ - T = d * (1 - ‖a‖ ^ 2) / (1 - d * ‖a‖) := by
    rw [hT, eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne']
    ring
  have h1xT : 1 - ‖a‖ * T = (1 - ‖a‖ ^ 2) / (1 - d * ‖a‖) := by
    rw [hT, eq_div_iff h2.ne', sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h2.ne']
    ring
  have hTx : T < ‖a‖ := by
    have : 0 < ‖a‖ - T := hxT ▸ div_pos (mul_pos hd hsq) h2
    linarith
  have hn : ‖pull d a‖ = T := by
    rw [pull, ← hT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hT0 hx0).le,
      div_mul_cancel₀ _ hx0.ne']
  refine ⟨hn, ?_, hn ▸ hTx, ?_⟩
  · rw [hn, hT, le_div_iff₀ h2]
    nlinarith
  have hsub : a - pull d a = (((‖a‖ - T) / ‖a‖ : ℝ) : ℂ) * a := by
    rw [pull, ← hT, sub_div, div_self hx0.ne', Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hmul : 1 - conj a * pull d a = ((1 - ‖a‖ * T : ℝ) : ℂ) := by
    have : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    rw [pull, ← hT, mul_left_comm, Complex.conj_mul']
    push_cast
    field_simp
  have h4 : 0 ≤ ‖a‖ - T := by linarith
  have h5 : 0 ≤ 1 - ‖a‖ * T := h1xT ▸ (div_pos hsq h2).le
  rw [rho, hsub, hmul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg h4 hx0.le), Real.norm_of_nonneg h5,
    div_mul_cancel₀ _ hx0.ne', hxT, h1xT]
  field_simp

/-- A subset of an interpolating sequence has the same constant of interpolation. -/
theorem InterpolatesWith.subset {Γ Γ₁ : Set ℂ} {M : ℝ≥0} (h : InterpolatesWith p α Γ M)
    (hs : Γ₁ ⊆ Γ) (hp : 1 ≤ p) : InterpolatesWith p α Γ₁ M := by
  intro c hc
  have hp0 : 0 < p := by linarith
  have hN : seqNorm p α Γ (Γ₁.indicator c) = seqNorm p α Γ₁ c := by
    unfold seqNorm
    congr 1
    rw [tsum_subtype Γ (fun z ↦ ENNReal.ofReal
        (‖Γ₁.indicator c z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α + 2))),
      tsum_subtype Γ₁ (fun z ↦ ENNReal.ofReal (‖c z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α + 2)))]
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ Γ₁
    · simp [hz, hs hz]
    · by_cases hz' : z ∈ Γ <;> simp [hz, hz', Real.zero_rpow hp0.ne']
  obtain ⟨f, hf, hfc, hfn⟩ := h (Γ₁.indicator c) (hN ▸ hc)
  refine ⟨f, hf, fun a ha ↦ ?_, hN ▸ hfn⟩
  rw [hfc a (hs ha), indicator_of_mem ha]

/-- The uniform estimate of Theorem 6.1 at the origin, for all the sequences with a given constant
of interpolation and separation. -/
theorem exists_sum_log_le (hp : 1 ≤ p) (hα : -1 < α) (M : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ Γ ⊆ disc, InterpolatesWith p α Γ M →
      SeparatedBy δ Γ → ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ F : Finset ℂ,
        (∀ a ∈ F, a ∈ Γ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) →
          (1 + d) * ∑ a ∈ F, Real.log (1 / ‖a‖) ≤
            C + (α + 1) / p * Real.log (1 / (1 - r)) := by
  classical
  obtain ⟨K, hK0, hK⟩ := lemma6_4 hp hα hδ
  obtain ⟨c, hc0, hc⟩ := lemma6_6 hp hα (δ := 1 / 4) (by norm_num) (2 * M)
  obtain ⟨Cn, hCn⟩ := lemma6_5_count hδ
  obtain ⟨CJ, hCJ⟩ := jensen_bound hp hα hc0
  have hMK : 0 ≤ (M : ℝ) * K := mul_nonneg (NNReal.coe_nonneg M) hK0.le
  set d : ℝ := min (min (1 / 4) (δ / 4)) (1 / (2 * (M * K + 1)))
  have hd0 : 0 < d := lt_min (lt_min (by norm_num) (by linarith)) (one_div_pos.2 (by linarith))
  have hd4 : d ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdδ : d ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hq : (M : ℝ) * K * d ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hMK).trans ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨d, max (CJ + 2 * max Cn 0) 0, hd0, le_max_right _ _, fun Γ hΓ hM hsep r hr F hF ↦ ?_⟩
  have hr0 : 0 < r := by linarith [hr.1]
  have h1r : 0 < 1 - r := by linarith [hr.2]
  set Γ₁ : Set ℂ := {a ∈ Γ | 1 / 2 < ‖a‖}
  have hΓ₁s : Γ₁ ⊆ Γ := fun a ha ↦ ha.1
  have hspec : ∀ a ∈ Γ₁, _ := fun a (ha : a ∈ Γ₁) ↦
    pull_spec hd0 hd4 ha.2 (mem_ball_zero_iff.1 (hΓ ha.1))
  have hed : ∀ a ∈ Γ₁, pull d a ∈ disc := fun a ha ↦
    mem_ball_zero_iff.2 ((hspec a ha).2.2.1.trans (mem_ball_zero_iff.1 (hΓ ha.1)))
  -- the perturbed sequence
  have hint : InterpolatesWith p α (pull d '' Γ₁) (2 * M) := by
    have h1 := hK Γ₁ (hΓ₁s.trans hΓ) (fun a ha b hb ↦ hsep a ha.1 b hb.1) M
      (hM.subset hΓ₁s hp) (pull d) d hd0.le (by linarith)
      fun a ha ↦ ⟨hed a ha, (hspec a ha).2.2.2.le⟩
    refine h1.mono (Real.toNNReal_le_iff_le_coe.2 ?_)
    rw [NNReal.coe_mul, NNReal.coe_ofNat, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg zero_le_two (NNReal.coe_nonneg M))
    have := NNReal.coe_nonneg M
    nlinarith
  obtain ⟨g, hg, hgn, hgz, hg0⟩ := hc (pull d '' Γ₁) (image_subset_iff.2 hed) hint 0
    (mem_ball_self one_pos) (by
      rintro _ ⟨a, ha, rfl⟩
      rw [rho_zero_left]
      exact (hspec a ha).2.1)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.one_rpow, one_mul] at hg0
  have hFΓ : ∀ a ∈ F, a ∈ Γ₁ := fun a ha ↦ ⟨(hF a ha).1, (hF a ha).2.1⟩
  have hinj : InjOn (pull d) F :=
    (SeparatedBy.injOn_map (h := d) (Γ := Γ₁) (fun a ha b hb ↦ hsep a ha.1 b hb.1)
      (hΓ₁s.trans hΓ) (fun a ha ↦ ⟨hed a ha, (hspec a ha).2.2.2.le⟩) (by linarith)).mono hFΓ
  have hJ := hCJ g hg.1 hgn hg0 r ⟨hr0, hr.2⟩ (F.image (pull d)) (by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨hgz _ (mem_image_of_mem _ (hFΓ a ha)),
      ((hspec a (hFΓ a ha)).2.2.1.trans (hF a ha).2.2).le⟩)
  rw [Finset.sum_image hinj] at hJ
  -- the number of points
  have hcard : (F.card : ℝ) ≤ max Cn 0 / (1 - r) := by
    obtain ⟨hfin, hle⟩ := hCn Γ hΓ hsep r ⟨hr0, hr.2⟩
    have h1 : (F : Set ℂ) ⊆ Γ ∩ closedBall 0 r := fun a ha ↦
      ⟨(hF a ha).1, mem_closedBall_zero_iff.2 (hF a ha).2.2.le⟩
    have h2 := ncard_le_ncard h1 hfin
    rw [ncard_coe_finset] at h2
    exact (Nat.cast_le.2 h2).trans
      (hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) h1r.le))
  have hlogr : Real.log (1 / r) ≤ 2 * (1 - r) := by
    refine (Real.log_le_sub_one_of_pos (one_div_pos.2 hr0)).trans ?_
    rw [div_sub_one hr0.ne', div_le_iff₀ hr0]
    nlinarith [hr.1]
  have hlogr0 : 0 ≤ Real.log (1 / r) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hr0]
    exact hr.2.le
  have h2 : (F.card : ℝ) * Real.log (1 / r) ≤ 2 * max Cn 0 := by
    refine (mul_le_mul hcard hlogr hlogr0
      (div_nonneg (le_max_right _ _) h1r.le)).trans_eq ?_
    field_simp
  have hsum : (1 + d) * ∑ a ∈ F, Real.log (1 / ‖a‖) ≤
      ∑ a ∈ F, Real.log (r / ‖pull d a‖) + F.card * Real.log (1 / r) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have h3 := hspec a (hFΓ a ha)
    have h4 : 0 < ‖pull d a‖ := lt_of_lt_of_le (by norm_num) h3.2.1
    have h5 : Real.log (r / ‖pull d a‖) + Real.log (1 / r) = Real.log (1 / ‖pull d a‖) := by
      rw [← Real.log_mul (div_pos hr0 h4).ne' (one_div_pos.2 hr0).ne']
      congr 1
      field_simp
    rw [h5, h3.1]
    exact one_add_mul_log_le hd0 hd4 (hF a ha).2.1 ((hF a ha).2.2.trans hr.2)
  have h6 := le_max_left (CJ + 2 * max Cn 0) 0
  linarith

/-! ### Theorem 6.1 -/

/-- **Theorem 6.1.** An interpolating sequence for `B^p_α`, `1 ≤ p < ∞`, `α > -1`, is separated and
its upper density is less than `(α + 1) / p`. -/
theorem theorem6_1 (hp : 1 ≤ p) (hα : -1 < α) {Γ : Set ℂ} (hΓ : Γ ⊆ disc)
    (h : IsInterpolating p α Γ) :
    (∃ δ : ℝ, 0 < δ ∧ SeparatedBy δ Γ) ∧ upperDensity Γ < ENNReal.ofReal ((α + 1) / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hτ : 0 < (α + 1) / p := div_pos (by linarith) hp0
  set τ : ℝ := (α + 1) / p
  obtain ⟨M₀, hM₀⟩ := exists_interpolatesWith hp hΓ h
  set M : ℝ≥0 := max M₀ 1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM : InterpolatesWith p α Γ M := hM₀.mono (le_max_left _ _)
  obtain ⟨K, hK0, hK⟩ := proposition6_3 hp hα
  set δ : ℝ := K / M
  have hδ : 0 < δ := div_pos hK0 hM0
  have hsep : ∀ Γ' ⊆ disc, InterpolatesWith p α Γ' M → SeparatedBy δ Γ' :=
    fun Γ' hΓ' h' ↦ hK Γ' hΓ' M hM0 h'
  refine ⟨⟨δ, hδ, hsep Γ hΓ hM⟩, ?_⟩
  obtain ⟨d, C, hd, hC, hmain⟩ := exists_sum_log_le hp hα M hδ
  have h1d : 0 < 1 + d := by linarith
  have hlog : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, 0 < Real.log (1 / (1 - r)) := by
    intro r hr
    have h1 : 0 < 1 - r := by linarith [hr.2]
    refine Real.log_pos ?_
    rw [one_lt_div h1]
    linarith [hr.1]
  have hbound : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ z ∈ disc,
      logSum Γ r z ≤ ENNReal.ofReal ((C + τ * Real.log (1 / (1 - r))) / (1 + d)) := by
    intro r hr z hz
    have hΓz : mobius z '' Γ ⊆ disc :=
      image_subset_iff.2 fun a ha ↦ mapsTo_mobius hz (hΓ ha)
    have hMz : InterpolatesWith p α (mobius z '' Γ) M := hM.image_mobius hp hz hΓ
    unfold logSum
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
    have hinj : InjOn (fun a : {a ∈ Γ | 1 / 2 < rho z a ∧ rho z a < r} ↦ mobius z a) F :=
      fun a _ b _ hab ↦ Subtype.ext
        (injOn_mobius hz (hΓ a.property.1) (hΓ b.property.1) hab)
    have h1 := hmain _ hΓz hMz (hsep _ hΓz hMz) r hr
      (F.image fun a ↦ mobius z a.val) (by
        intro b hb
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
        rw [norm_mobius]
        exact ⟨mem_image_of_mem _ a.property.1, a.property.2⟩)
    rw [Finset.sum_image hinj] at h1
    simp only [norm_mobius] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀' h1d]
      exact h1
    · intro a _
      refine Real.log_nonneg ?_
      rw [one_le_div (lt_trans (by norm_num) a.property.2.1)]
      exact (a.property.2.2.trans hr.2).le
  set v : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal ((C / Real.log (1 / (1 - r)) + τ) / (1 + d)) with hv
  have hev : (fun r : ℝ ↦ (⨆ z ∈ disc, logSum Γ r z) /
      ENNReal.ofReal (Real.log (1 / (1 - r)))) ≤ᶠ[𝓝[<] 1] v := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    have h1 := hlog r hr
    refine (ENNReal.div_le_div_right (iSup₂_le (hbound r hr)) _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos h1, hv]
    congr 1
    field_simp
  have hlim : Tendsto v (𝓝[<] 1) (𝓝 (ENNReal.ofReal (τ / (1 + d)))) := by
    have h1 : Tendsto (fun r : ℝ ↦ Real.log (1 / (1 - r))) (𝓝[<] 1) atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      have h2 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.const_sub 1
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_pos.2 (mem_Iio.1 hr)
      simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h2
    have h3 := ((h1.const_div_atTop C).add_const τ).div_const (1 + d)
    rw [zero_add] at h3
    exact ENNReal.tendsto_ofReal h3
  refine lt_of_le_of_lt ((limsup_le_limsup hev).trans_eq hlim.limsup_eq) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hτ).2 (div_lt_self hτ (by linarith))

end Tesi.Bergman
