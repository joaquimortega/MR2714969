/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Defs
public import ZeroSetsBidisk.Disc
public import ZeroSetsBidisk.ZeroVarieties.Weyl

/-!
# The pull-back of a closed positive current by a dilation

For `R(z) = (a z₁, b z₂)` with `0 < a, b < 1`, the current `R* Θ`, its slices and its Blaschke
mass.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff Distributions ComplexOrder

namespace Tesi.Bounded

/-- The dilation `z ↦ (s z₁, t z₂)`, as a real-linear map. -/
def scale (s t : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (s • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (t • ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem scale_apply (s t : ℝ) (z : ℂ × ℂ) : scale s t z = (s • z.1, t • z.2) := rfl

theorem scale_scale {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (z : ℂ × ℂ) :
    scale s⁻¹ t⁻¹ (scale s t z) = z :=
  Prod.ext (inv_smul_smul₀ hs _) (inv_smul_smul₀ ht _)

theorem scale_inv_scale {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (z : ℂ × ℂ) :
    scale s t (scale s⁻¹ t⁻¹ z) = z :=
  Prod.ext (smul_inv_smul₀ hs _) (smul_inv_smul₀ ht _)

/-- `φ ∘ scale s t`, as a test function of the bidisc. -/
def compScale (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (φ : 𝓓(ZB.bidisc, ℂ))
    (h : ∀ z ∈ tsupport φ, scale s⁻¹ t⁻¹ z ∈ (ZB.bidisc : Set (ℂ × ℂ))) :
    𝓓(ZB.bidisc, ℂ) where
  toFun z := φ (scale s t z)
  contDiff' := φ.contDiff.comp (scale s t).contDiff
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image (scale s⁻¹ t⁻¹).continuous) fun z hz ↦ ?_
    exact ⟨scale s t z, subset_tsupport φ hz, scale_scale hs ht z⟩
  tsupport_subset' := by
    refine (closure_minimal (t := scale s⁻¹ t⁻¹ '' tsupport φ) (fun z hz ↦ ?_)
      (φ.hasCompactSupport.isCompact.image (scale s⁻¹ t⁻¹).continuous).isClosed).trans ?_
    · exact ⟨scale s t z, subset_tsupport φ hz, scale_scale hs ht z⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact h z hz

theorem tsupport_compScale_subset {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (φ : 𝓓(ZB.bidisc, ℂ))
    (h : ∀ z ∈ tsupport φ, scale s⁻¹ t⁻¹ z ∈ (ZB.bidisc : Set (ℂ × ℂ))) :
    tsupport (compScale s t hs ht φ h) ⊆ scale s⁻¹ t⁻¹ '' tsupport φ :=
  closure_minimal (fun z hz ↦ ⟨scale s t z, subset_tsupport φ hz, scale_scale hs ht z⟩)
    (φ.hasCompactSupport.isCompact.image (scale s⁻¹ t⁻¹).continuous).isClosed

/-- The radius of the `j`-th variable. -/
def radius (a b : ℝ) (j : Fin 2) : ℝ := if j = 0 then a else b

theorem radius_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : Fin 2) : 0 < radius a b j := by
  unfold radius; split <;> assumption

theorem scale_dir (a b : ℝ) (j : Fin 2) (c : ℂ) :
    scale a b (c • ZB.dir j) = radius a b j • (c • ZB.dir j) := by
  fin_cases j <;> simp [scale_apply, ZB.dir, radius]

private theorem fderiv_comp_scale {f : ℂ × ℂ → ℂ} (hf : Differentiable ℝ f) (a b : ℝ)
    (z : ℂ × ℂ) (j : Fin 2) (c : ℂ) :
    fderiv ℝ (fun w ↦ f (scale a b w)) z (c • ZB.dir j)
      = (radius a b j : ℂ) * fderiv ℝ f (scale a b z) (c • ZB.dir j) := by
  have h : fderiv ℝ (fun w ↦ f (scale a b w)) z
      = (fderiv ℝ f (scale a b z)).comp (scale a b) :=
    (hf.differentiableAt.hasFDerivAt.comp z (scale a b).hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.comp_apply, scale_dir, map_smul, Complex.real_smul]

theorem dz_comp_scale {f : ℂ × ℂ → ℂ} (hf : Differentiable ℝ f) (a b : ℝ) (j : Fin 2)
    (z : ℂ × ℂ) :
    ZB.dz j (fun w ↦ f (scale a b w)) z = (radius a b j : ℂ) * ZB.dz j f (scale a b z) := by
  have h1 := fderiv_comp_scale hf a b z j 1
  have h2 := fderiv_comp_scale hf a b z j Complex.I
  rw [one_smul] at h1
  simp only [ZB.dz, h1, h2]
  ring

theorem dzbar_comp_scale {f : ℂ × ℂ → ℂ} (hf : Differentiable ℝ f) (a b : ℝ) (j : Fin 2)
    (z : ℂ × ℂ) :
    ZB.dzbar j (fun w ↦ f (scale a b w)) z
      = (radius a b j : ℂ) * ZB.dzbar j f (scale a b z) := by
  have h1 := fderiv_comp_scale hf a b z j 1
  have h2 := fderiv_comp_scale hf a b z j Complex.I
  rw [one_smul] at h1
  simp only [ZB.dzbar, h1, h2]
  ring

theorem dz_dzbar_comp_scale {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ 2 f) (a b : ℝ) (j k : Fin 2)
    (z : ℂ × ℂ) :
    ZB.dz j (ZB.dzbar k fun w ↦ f (scale a b w)) z
      = (radius a b j : ℂ) * (radius a b k : ℂ) * ZB.dz j (ZB.dzbar k f) (scale a b z) := by
  have hd : Differentiable ℝ (ZB.dzbar k f) :=
    (ZB.contDiff_dzbar (m := 1) hf (by norm_num) k).differentiable one_ne_zero
  have e : (ZB.dzbar k fun w ↦ f (scale a b w))
      = fun w ↦ (radius a b k : ℂ) * ZB.dzbar k f (scale a b w) :=
    funext fun w ↦ dzbar_comp_scale (hf.differentiable two_ne_zero) a b k w
  have e2 : ZB.dz j (fun w ↦ (radius a b k : ℂ) * ZB.dzbar k f (scale a b w)) z
      = (radius a b k : ℂ) * ZB.dz j (fun w ↦ ZB.dzbar k f (scale a b w)) z := by
    have hdc : DifferentiableAt ℝ (fun w ↦ ZB.dzbar k f (scale a b w)) z :=
      (hd.comp (scale a b).differentiable).differentiableAt
    simp only [ZB.dz, fderiv_const_mul hdc, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, e2, dz_comp_scale hd]
  ring

/-! ### Changes of variables -/

private theorem map_mul_volume {s : ℝ} (hs : 0 < s) :
    Measure.map (fun w : ℂ ↦ s • w) volume = ENNReal.ofReal (s ^ 2)⁻¹ • volume := by
  refine (Measure.map_addHaar_smul (volume : Measure ℂ) hs.ne').trans ?_
  rw [Complex.finrank_real_complex, abs_of_pos (by positivity)]

theorem map_scale_volume {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Measure.map (scale s t) volume = ENNReal.ofReal ((s ^ 2)⁻¹ * (t ^ 2)⁻¹) • volume := by
  have e : ⇑(scale s t) = Prod.map (fun w : ℂ ↦ s • w) (fun w : ℂ ↦ t • w) := rfl
  rw [e, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_mul_volume hs, map_mul_volume ht, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ENNReal.ofReal_mul (by positivity)]

theorem measurableEmbedding_scale {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    MeasurableEmbedding (scale s t) :=
  MeasurableEquiv.measurableEmbedding
    { toFun := scale s t
      invFun := scale s⁻¹ t⁻¹
      left_inv := scale_scale hs ht
      right_inv := scale_inv_scale hs ht
      measurable_toFun := (scale s t).continuous.measurable
      measurable_invFun := (scale s⁻¹ t⁻¹).continuous.measurable }

theorem integral_comp_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : ℂ × ℂ → ℂ) :
    ∫ z, f (scale s t z) = (((s ^ 2)⁻¹ * (t ^ 2)⁻¹ : ℝ) : ℂ) * ∫ z, f z := by
  rw [← (measurableEmbedding_scale hs.ne' ht.ne').integral_map, map_scale_volume hs ht,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem setLIntegral_comp_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : ℂ × ℂ → ℝ≥0∞)
    (S : Set (ℂ × ℂ)) :
    ∫⁻ z in scale s t ⁻¹' S, f (scale s t z)
      = ENNReal.ofReal ((s ^ 2)⁻¹ * (t ^ 2)⁻¹) * ∫⁻ z in S, f z := by
  have he := measurableEmbedding_scale hs.ne' ht.ne'
  rw [← he.lintegral_map, ← he.restrict_map, map_scale_volume hs ht, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

private theorem lintegral_comp_mul {s : ℝ} (hs : 0 < s) (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f (s • w) = ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ w, f w := by
  have he : MeasurableEmbedding (fun w : ℂ ↦ s • w) :=
    (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
  rw [← he.lintegral_map, map_mul_volume hs, lintegral_smul_measure, smul_eq_mul]

/-- The substitution `u = s w` in an integral over the disc of a function which lives on the disc
of radius `s`. -/
private theorem setLIntegral_disc_comp_mul {s : ℝ} (hs : 0 < s) (f : ℂ → ℝ≥0∞) :
    ∫⁻ w in ZB.disc, f (s • w) = ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ u in ball (0 : ℂ) s, f u := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_comp_mul hs,
    ← lintegral_indicator (show MeasurableSet ZB.disc from measurableSet_ball)]
  refine lintegral_congr fun w ↦ ?_
  have h : s • w ∈ ball (0 : ℂ) s ↔ w ∈ ZB.disc := by
    rw [ZB.disc, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_iff_lt_one_right hs
  by_cases hw : w ∈ ZB.disc
  · rw [indicator_of_mem hw, indicator_of_mem (h.2 hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.1 hw)]

private theorem setIntegral_disc_comp_mul {s : ℝ} (hs : 0 < s) (f : ℂ → ℂ)
    (hf : ∀ u, s ≤ ‖u‖ → f u = 0) :
    ∫ w in ZB.disc, f (s • w) = (((s ^ 2)⁻¹ : ℝ) : ℂ) * ∫ u in ZB.disc, f u
      ∨ 1 < s := by
  by_cases hs1 : 1 < s
  · exact Or.inr hs1
  refine Or.inl ?_
  have h1 : ∫ w in ZB.disc, f (s • w) = ∫ w, f (s • w) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ hf _ ?_
    rw [ZB.disc, mem_ball_zero_iff, not_lt] at hw
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact le_mul_of_one_le_right hs.le hw
  have h2 : ∫ u in ZB.disc, f u = ∫ u, f u := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ hf _ ?_
    rw [ZB.disc, mem_ball_zero_iff, not_lt] at hu
    exact (not_lt.1 hs1).trans hu
  rw [h1, h2, Measure.integral_comp_smul volume f s, Complex.finrank_real_complex,
    abs_of_pos (by positivity), Complex.real_smul]

/-! ### The slices -/

/-- The slices of the pulled-back current: the image under `ζ ↦ ζ / t` of `κ (s w)` restricted to
the disc of radius `t`. -/
def pullKernel (κ : Kernel ℂ ℂ) (s t : ℝ) : Kernel ℂ ℂ :=
  Kernel.map (Kernel.restrict (Kernel.comap κ (fun w ↦ s • w) (measurable_const_smul s))
    (measurableSet_ball (x := (0 : ℂ)) (ε := t))) fun ζ ↦ t⁻¹ • ζ

theorem pullKernel_apply (κ : Kernel ℂ ℂ) (s t : ℝ) (w : ℂ) :
    pullKernel κ s t w = Measure.map (fun ζ ↦ t⁻¹ • ζ) ((κ (s • w)).restrict (ball 0 t)) := by
  rw [pullKernel, Kernel.map_apply _ (measurable_const_smul t⁻¹), Kernel.restrict_apply,
    Kernel.comap_apply]

theorem lintegral_pullKernel (κ : Kernel ℂ ℂ) (s : ℝ) {t : ℝ} (ht : 0 < t) (w : ℂ)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ η, f η ∂pullKernel κ s t w = ∫⁻ ζ in ball (0 : ℂ) t, f (t⁻¹ • ζ) ∂κ (s • w) := by
  have he : MeasurableEmbedding (fun ζ : ℂ ↦ t⁻¹ • ζ) :=
    (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')).measurableEmbedding
  rw [pullKernel_apply, he.lintegral_map]

private theorem preimage_disc {t : ℝ} (ht : 0 < t) :
    (fun ζ : ℂ ↦ t⁻¹ • ζ) ⁻¹' ZB.disc = ball (0 : ℂ) t := by
  ext ζ
  rw [mem_preimage, ZB.disc, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, norm_inv,
    Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht, mul_one]

theorem pullKernel_disc (κ : Kernel ℂ ℂ) (s : ℝ) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    pullKernel κ s t w ZB.disc = κ (s • w) (ball 0 t) := by
  have hm : MeasurableSet ZB.disc := measurableSet_ball
  rw [pullKernel_apply, Measure.map_apply (measurable_const_smul t⁻¹) hm, preimage_disc ht,
    Measure.restrict_apply_self]

theorem isSliceKernel_pullKernel {κ : Kernel ℂ ℂ} (hκ : ZB.IsSliceKernel κ) {s t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1) :
    ZB.IsSliceKernel (pullKernel κ s t) := by
  have himg : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ K ⊆ ZB.disc, (fun z : ℂ ↦ r • z) '' K ⊆ ZB.disc := by
    rintro r hr hr1 K hK _ ⟨z, hz, rfl⟩
    have h := mem_ball_zero_iff.1 (hK hz)
    refine mem_ball_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le h.le).trans_lt hr1
  have hle : ∀ w (K : Set ℂ), MeasurableSet K →
      pullKernel κ s t w K ≤ κ (s • w) ((fun z : ℂ ↦ t • z) '' K) := by
    intro w K hK
    rw [pullKernel_apply, Measure.map_apply (measurable_const_smul t⁻¹) hK]
    refine (Measure.restrict_apply_le _ _).trans (measure_mono fun ζ hζ ↦ ?_)
    exact ⟨t⁻¹ • ζ, hζ, smul_inv_smul₀ ht.ne' ζ⟩
  refine ⟨fun w ↦ ?_, fun w K hK hKc ↦ ?_, fun K hK hKc ↦ ?_⟩
  · have hm : MeasurableSet (ZB.discᶜ : Set ℂ) := measurableSet_ball.compl
    rw [pullKernel_apply, Measure.map_apply (measurable_const_smul t⁻¹) hm, preimage_compl,
      preimage_disc ht, Measure.restrict_apply measurableSet_ball.compl, compl_inter_self,
      measure_empty]
  · exact (hle w K hKc.measurableSet).trans_lt
      (hκ.lt_top _ _ (himg ht ht1 K hK) (hKc.image (continuous_const_smul t)))
  · set K₁ := (fun z : ℂ ↦ s • z) '' K
    set K₂ := (fun z : ℂ ↦ t • z) '' K
    have hK₁ : IsCompact K₁ := hKc.image (continuous_const_smul s)
    have hK₂ : IsCompact K₂ := hKc.image (continuous_const_smul t)
    have h1 : ∫⁻ w in K, pullKernel κ s t w K
        ≤ ∫⁻ w in ZB.disc, K₁.indicator (fun u ↦ κ u K₂) (s • w) := by
      refine le_trans ?_ (lintegral_mono_set hK)
      refine setLIntegral_mono' hKc.measurableSet fun w hw ↦ ?_
      rw [indicator_of_mem (mem_image_of_mem _ hw)]
      exact hle w K hKc.measurableSet
    refine h1.trans_lt ?_
    rw [setLIntegral_disc_comp_mul hs]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have h3 := hκ.lintegral_lt_top (K₁ ∪ K₂)
      (union_subset (himg hs hs1 K hK) (himg ht ht1 K hK)) (hK₁.union hK₂)
    refine lt_of_le_of_lt ?_ h3
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator hK₁.measurableSet]
    refine (lintegral_mono fun w ↦ ?_).trans (lintegral_mono_set subset_union_left)
    exact measure_mono subset_union_right

/-- The part of the Blaschke mass given by the slices `κ`. -/
theorem lintegral_min_pullKernel_le (κ : Kernel ℂ ℂ) {s t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hsh : 1 / 2 ≤ s) (ht : 0 < t) (ht1 : t < 1) :
    ∫⁻ w in ZB.disc, ∫⁻ η, ENNReal.ofReal (min (1 - ‖η‖) (1 - ‖w‖)) ∂pullKernel κ s t w
      ≤ 4 * ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ w := by
  set g : ℂ → ℝ≥0∞ := fun u ↦ ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖u‖)) ∂κ u
  have h1 : ∫⁻ w in ZB.disc, ∫⁻ η, ENNReal.ofReal (min (1 - ‖η‖) (1 - ‖w‖)) ∂pullKernel κ s t w
      ≤ ∫⁻ w in ZB.disc, g (s • w) := by
    refine lintegral_mono fun w ↦ ?_
    rw [lintegral_pullKernel κ s ht]
    refine le_trans (lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal ?_)
      (setLIntegral_le_lintegral _ _)
    have h2 : ‖a‖ ≤ ‖t⁻¹ • a‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ ht |>.2 ht1.le)
    have h3 : ‖s • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1.le
    exact min_le_min (by linarith) (by linarith)
  refine h1.trans ?_
  rw [setLIntegral_disc_comp_mul hs]
  refine mul_le_mul' ?_ (lintegral_mono_set (ball_subset_ball hs1.le))
  rw [← ENNReal.ofReal_ofNat 4]
  refine ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by norm_num) ?_)
  nlinarith

/-! ### The current -/

/-- `φ ∘ R⁻¹` as a test function. -/
def pullTest (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (φ : 𝓓(ZB.bidisc, ℂ)) : 𝓓(ZB.bidisc, ℂ) :=
  compScale a⁻¹ b⁻¹ (inv_ne_zero ha.ne') (inv_ne_zero hb.ne') φ fun z hz ↦ by
    have h := φ.tsupport_subset hz
    have h1 := mem_ball_zero_iff.1 h.1
    have h2 := mem_ball_zero_iff.1 h.2
    rw [inv_inv, inv_inv, scale_apply]
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact (mul_le_of_le_one_right ha.le h1.le).trans_lt ha1
    · rw [norm_smul, Real.norm_of_nonneg hb.le]
      exact (mul_le_of_le_one_right hb.le h2.le).trans_lt hb1

section

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1)

theorem pullTest_apply (φ : 𝓓(ZB.bidisc, ℂ)) (z : ℂ × ℂ) :
    pullTest a b ha hb ha1 hb1 φ z = φ (scale a⁻¹ b⁻¹ z) := rfl

/-- `φ ↦ φ ∘ R⁻¹`. -/
def pullL : 𝓓(ZB.bidisc, ℂ) →ₗ[ℂ] 𝓓(ZB.bidisc, ℂ) where
  toFun := pullTest a b ha hb ha1 hb1
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

theorem radius_inv (j : Fin 2) : radius a⁻¹ b⁻¹ j = (radius a b j)⁻¹ := by
  unfold radius; split <;> rfl

theorem pullL_testDz (l : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    pullL ha hb ha1 hb1 (ZB.testDz l φ)
      = (radius a b l : ℂ) • ZB.testDz l (pullL ha hb ha1 hb1 φ) := by
  ext z
  change ZB.dz l φ (scale a⁻¹ b⁻¹ z)
    = (radius a b l : ℂ) * ZB.dz l (fun w ↦ φ (scale a⁻¹ b⁻¹ w)) z
  rw [dz_comp_scale (φ.contDiff.differentiable (by simp)), radius_inv, ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.2 (radius_pos ha hb l).ne'

theorem pullL_testDzbar (l : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    pullL ha hb ha1 hb1 (ZB.testDzbar l φ)
      = (radius a b l : ℂ) • ZB.testDzbar l (pullL ha hb ha1 hb1 φ) := by
  ext z
  change ZB.dzbar l φ (scale a⁻¹ b⁻¹ z)
    = (radius a b l : ℂ) * ZB.dzbar l (fun w ↦ φ (scale a⁻¹ b⁻¹ w)) z
  rw [dzbar_comp_scale (φ.contDiff.differentiable (by simp)), radius_inv, ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.2 (radius_pos ha hb l).ne'

/-- The factor of the coefficient `θ_jk` in the pull-back. -/
def pullFactor (a b : ℝ) (j k : Fin 2) : ℂ :=
  (radius a b j : ℂ) * radius a b k / ((a : ℂ) * b) ^ 2

/-- The pull-back of `Θ` by the dilation `z ↦ (a z₁, b z₂)`. -/
def pullCurrent (Θ : ZB.ClosedPositiveCurrent) : ZB.ClosedPositiveCurrent where
  coeff j k := pullFactor a b j k • (Θ.coeff j k ∘ₗ pullL ha hb ha1 hb1)
  nonneg φ hφ ξ := by
    have h := Θ.nonneg (pullL ha hb ha1 hb1 φ) (fun z ↦ hφ _) fun j ↦ radius a b j * ξ j
    have e : ∑ j, ∑ k, ξ j * conj (ξ k) * (pullFactor a b j k • (Θ.coeff j k ∘ₗ
          pullL ha hb ha1 hb1)) φ
        = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ j, ∑ k, (radius a b j * ξ j)
            * conj (radius a b k * ξ k) * Θ.coeff j k (pullL ha hb ha1 hb1 φ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [pullFactor, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, map_mul,
        Complex.conj_ofReal]
      push_cast
      ring
    rw [e]
    exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) h
  closed_dz j k l φ := by
    have h := Θ.closed_dz j k l (pullL ha hb ha1 hb1 φ)
    have h' : Θ.coeff l k (pullL ha hb ha1 hb1 (ZB.testDz j φ))
        = radius a b j * Θ.coeff l k (ZB.testDz j (pullL ha hb ha1 hb1 φ)) := by
      rw [pullL_testDz, map_smul, smul_eq_mul]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [h', pullL_testDz, map_smul, smul_eq_mul, h]
    simp only [pullFactor]
    ring
  closed_dzbar j k l φ := by
    have h := Θ.closed_dzbar j k l (pullL ha hb ha1 hb1 φ)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [pullL_testDzbar, pullL_testDzbar, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h]
    simp only [pullFactor]
    ring

theorem pullCurrent_coeff (Θ : ZB.ClosedPositiveCurrent) (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    (pullCurrent ha hb ha1 hb1 Θ).coeff j k φ
      = pullFactor a b j k * Θ.coeff j k (pullL ha hb ha1 hb1 φ) := rfl

/-- The pull-back of `φ` vanishes outside the image of the support of `φ`. -/
theorem pullCurrent_vanishes {Θ : ZB.ClosedPositiveCurrent} {U S : Set (ℂ × ℂ)}
    (hU : VanishesOn Θ U) (hS : ∀ z ∈ S, scale a b z ∈ U) :
    VanishesOn (pullCurrent ha hb ha1 hb1 Θ) S := by
  intro φ hφ
  rw [pullCurrent_coeff, hU, mul_zero]
  have h : tsupport (pullL ha hb ha1 hb1 φ) ⊆ scale a b '' tsupport φ :=
    closure_minimal (fun z hz ↦ ⟨scale a⁻¹ b⁻¹ z, subset_tsupport φ hz,
        scale_inv_scale ha.ne' hb.ne' z⟩)
      (φ.hasCompactSupport.isCompact.image (scale a b).continuous).isClosed
  refine h.trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hS z (hφ hz)

theorem isSlicing_pullCurrent {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    ZB.IsSlicing (pullCurrent ha hb ha1 hb1 Θ) (pullKernel κ₁ b a) (pullKernel κ₂ a b) := by
  -- the common computation for the two variables
  have key : ∀ (κ : Kernel ℂ ℂ) (s t : ℝ), 0 < s → s < 1 → 0 < t → ∀ (g : ℂ → ℂ → ℂ),
      (∀ η u, s ≤ ‖u‖ → g η (s⁻¹ • u) = 0) → (∀ η w, 1 ≤ ‖η‖ → g η w = 0) →
      ∫ w in ZB.disc, ∫ η, g η w ∂pullKernel κ s t w
        = (((s ^ 2)⁻¹ : ℝ) : ℂ) * ∫ u in ZB.disc, ∫ ζ, g (t⁻¹ • ζ) (s⁻¹ • u) ∂κ u := by
    intro κ s t hs hs1 ht g hg1 hg2
    have hin : ∀ w, ∫ η, g η w ∂pullKernel κ s t w = ∫ ζ, g (t⁻¹ • ζ) w ∂κ (s • w) := by
      intro w
      have he : MeasurableEmbedding (fun ζ : ℂ ↦ t⁻¹ • ζ) :=
        (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')).measurableEmbedding
      rw [pullKernel_apply, he.integral_map]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ hg2 _ _ ?_
      rw [mem_ball_zero_iff, not_lt] at hζ
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, le_inv_mul_iff₀ ht, mul_one]
      exact hζ
    set f : ℂ → ℂ := fun u ↦ ∫ ζ, g (t⁻¹ • ζ) (s⁻¹ • u) ∂κ u
    have e : ∀ w, ∫ ζ, g (t⁻¹ • ζ) w ∂κ (s • w) = f (s • w) := fun w ↦ by
      simp only [f, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only [hin, e]
    have hf : ∀ u, s ≤ ‖u‖ → f u = 0 := fun u hu ↦
      integral_eq_zero_of_ae (ae_of_all _ fun ζ ↦ hg1 _ u hu)
    exact (setIntegral_disc_comp_mul hs f hf).resolve_right (not_lt.2 hs1.le)
  have hsupp : ∀ (φ : 𝓓(ZB.bidisc, ℂ)) (z : ℂ × ℂ), (1 ≤ ‖z.1‖ ∨ 1 ≤ ‖z.2‖) → φ z = 0 := by
    intro φ z hz
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have h' := φ.tsupport_subset h
    rcases hz with hz | hz
    exacts [(not_lt.2 hz) (mem_ball_zero_iff.1 h'.1), (not_lt.2 hz) (mem_ball_zero_iff.1 h'.2)]
  have hbig : ∀ (s : ℝ) (u : ℂ), 0 < s → s ≤ ‖u‖ → 1 ≤ ‖s⁻¹ • u‖ := by
    intro s u hs h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs, mul_one]
    exact h
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  refine ⟨isSliceKernel_pullKernel hκ.left hb hb1 ha ha1,
    isSliceKernel_pullKernel hκ.right ha ha1 hb hb1, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [pullCurrent_coeff, hκ.coeff_left, key κ₁ b a hb hb1 ha (fun η w ↦ φ (η, w))
      (fun η u hu ↦ hsupp φ _ (Or.inr (hbig b u hb hu))) (fun η w h ↦ hsupp φ _ (Or.inl h))]
    have e : pullFactor a b 0 0 = (((b ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp only [pullFactor, radius, ite_eq_left]
      push_cast
      field_simp
    rw [e]
    rfl
  · rw [pullCurrent_coeff, hκ.coeff_right, key κ₂ a b ha ha1 hb (fun η w ↦ φ (w, η))
      (fun η u hu ↦ hsupp φ _ (Or.inl (hbig a u ha hu))) (fun η w h ↦ hsupp φ _ (Or.inr h))]
    have e : pullFactor a b 1 1 = (((a ^ 2)⁻¹ : ℝ) : ℂ) := by
      have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
      simp only [pullFactor, radius, h10, ite_false]
      push_cast
      field_simp
    rw [e]
    rfl

/-- If `u` solves the pulled-back equation, then `u ∘ R⁻¹` solves the equation on the smaller
bidisc. -/
theorem integral_comp_eq_coeff {Θ : ZB.ClosedPositiveCurrent} {u : ℂ × ℂ → ℝ}
    (hu : ZB.IsSolution (pullCurrent ha hb ha1 hb1 Θ) u) (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ))
    (hφ : ∀ z ∈ tsupport φ, scale a⁻¹ b⁻¹ z ∈ (ZB.bidisc : Set (ℂ × ℂ))) :
    ∫ z, (u (scale a⁻¹ b⁻¹ z) : ℂ) * ZB.dz j (ZB.dzbar k φ) z = Θ.coeff j k φ := by
  set ψ := compScale a b ha.ne' hb.ne' φ hφ
  have hpull : pullL ha hb ha1 hb1 ψ = φ := by
    ext z
    exact congrArg φ (scale_inv_scale ha.ne' hb.ne' z)
  have h := hu.coeff_eq j k ψ
  rw [pullCurrent_coeff, hpull] at h
  have h2 : ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z : ℂ) * ZB.dz j (ZB.dzbar k ψ) z
      = ∫ z, (u z : ℂ) * ZB.dz j (ZB.dzbar k ψ) z :=
    ZB.setIntegral_mul_test _ (ZB.testDz j (ZB.testDzbar k ψ))
  have h3 : ∀ z, ZB.dz j (ZB.dzbar k ψ) z
      = (radius a b j : ℂ) * radius a b k * ZB.dz j (ZB.dzbar k φ) (scale a b z) :=
    fun z ↦ dz_dzbar_comp_scale (φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) a b j k z
  have h4 : ∫ z, (u z : ℂ) * ZB.dz j (ZB.dzbar k ψ) z
      = pullFactor a b j k * ∫ z, (u (scale a⁻¹ b⁻¹ z) : ℂ) * ZB.dz j (ZB.dzbar k φ) z := by
    have h5 := integral_comp_scale ha hb
      (fun x ↦ (u (scale a⁻¹ b⁻¹ x) : ℂ) * ZB.dz j (ZB.dzbar k φ) x)
    simp only [scale_scale ha.ne' hb.ne'] at h5
    simp only [h3, mul_left_comm (u _ : ℂ)]
    rw [integral_const_mul, h5, pullFactor]
    push_cast
    ring
  rw [h2, h4] at h
  have hne : pullFactor a b j k ≠ 0 := by
    have hr : ∀ i, (radius a b i : ℂ) ≠ 0 := fun i ↦
      Complex.ofReal_ne_zero.2 (radius_pos ha hb i).ne'
    exact div_ne_zero (mul_ne_zero (hr j) (hr k)) (pow_ne_zero _ (mul_ne_zero
      (Complex.ofReal_ne_zero.2 ha.ne') (Complex.ofReal_ne_zero.2 hb.ne')))
  exact (mul_left_cancel₀ hne h).symm

end

end Tesi.Bounded
