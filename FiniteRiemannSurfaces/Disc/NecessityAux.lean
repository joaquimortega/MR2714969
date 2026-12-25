/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Local

/-!
# Tools for the necessity of the density condition (blueprint M13, part D)

The norms of `cnt1`, the local estimates of a holomorphic function, the bounded overlap of the
discs around a separated set, the change of the weight under an automorphism of the disc, and the
choice of a good radius in Jensen's formula.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Disc

/-! ### The distance -/

/-- The pseudohyperbolic distance is at most half of the distance `dd`. -/
theorem norm_discInvolution_le_dd {z w : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    ‖discInvolution w z‖ ≤ dd z w / 2 := by
  have h1 : 0 ≤ ‖discInvolution w z‖ := norm_nonneg _
  have h2 : ‖discInvolution w z‖ < 1 :=
    mem_ball_zero_iff.1 (mapsTo_discInvolution (mem_ball_zero_iff.1 hw) hz)
  have h3 : ‖discInvolution w z‖ ≤ Real.artanh ‖discInvolution w z‖ := Real.self_le_artanh h1 h2
  rw [dd_eq_artanh]
  linarith

/-- The disc of radius `1/2` for `dd` is measurable. -/
theorem measurableSet_disc_dd {a : ℂ} (ha : a ∈ 𝔻) (r : ℝ) :
    MeasurableSet (𝔻 ∩ {z | dd z a < r}) :=
  (isOpen_disc_dd ha r).measurableSet

/-- The points at pseudohyperbolic distance less than `1/5` of `0` go into the disc of radius
`1/2` for `dd`. -/
theorem discInvolution_mem_disc {l w : ℂ} (hl : l ∈ 𝔻) (hw : w ∈ ball (0 : ℂ) (1 / 5)) :
    discInvolution l w ∈ 𝔻 ∩ {z | dd z l < 1 / 2} := by
  have hl1 := mem_ball_zero_iff.1 hl
  have hw' := mem_ball_zero_iff.1 hw
  have hw1 : w ∈ 𝔻 := ball_subset_ball (by norm_num) hw
  refine ⟨mapsTo_discInvolution hl1 hw1, ?_⟩
  change dd (discInvolution l w) l < 1 / 2
  rw [dd_eq_artanh, discInvolution_discInvolution hl1 (mem_ball_zero_iff.1 hw1).le]
  have h1 : Real.artanh ‖w‖ ≤ Real.artanh (1 / 5) :=
    Real.artanh_le_artanh (by linarith [norm_nonneg w]) (by norm_num) hw'.le
  have h2 : Real.artanh (1 / 5) < 1 / 4 := by
    rw [Real.artanh_eq_half_log ⟨by norm_num, by norm_num⟩]
    have h3 : Real.log ((1 + 1 / 5) / (1 - 1 / 5)) < 1 / 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
      norm_num at this ⊢
      linarith
    linarith
  linarith

/-! ### The measure of the data -/

/-- The measure of the data does not charge the complement of `Λ`. -/
theorem cnt1_compl {Λ : Set ℂ} (hc : Λ.Countable) : cnt1 Λ Λᶜ = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply hc.measurableSet.compl, compl_inter_self, measure_empty]

/-- The mass of a point of `Λ`. -/
theorem cnt1_singleton {Λ : Set ℂ} {l : ℂ} (hl : l ∈ Λ) :
    cnt1 Λ {l} = ENNReal.ofReal (1 - ‖l‖ ^ 2) := by
  rw [cnt1, withDensity_apply _ (measurableSet_singleton l),
    Measure.restrict_restrict (measurableSet_singleton l),
    inter_eq_self_of_subset_left (singleton_subset_iff.2 hl), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, Measure.count_singleton, one_smul]

/-- Every point of `Λ` has positive mass, so a property which holds almost everywhere holds on
`Λ`. -/
theorem of_ae_cnt1 {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) {P : ℂ → Prop} (h : ∀ᵐ x ∂cnt1 Λ, P x) {l : ℂ}
    (hl : l ∈ Λ) : P l := by
  by_contra hP
  have h0 : cnt1 Λ {l} = 0 := measure_mono_null (by simpa using hP) (ae_iff.1 h)
  rw [cnt1_singleton hl, ENNReal.ofReal_eq_zero] at h0
  linarith [one_sub_sq_pos (hΛ hl)]

/-- Almost every point for `cnt1 Λ` lies in `Λ`. -/
theorem ae_cnt1_mem {Λ : Set ℂ} (hc : Λ.Countable) : ∀ᵐ x ∂cnt1 Λ, x ∈ Λ := by
  filter_upwards [compl_mem_ae_iff.2 (cnt1_compl hc)] with x hx using by simpa using hx

/-- A set which is finite in the compact subsets of the disc is countable. -/
theorem LocFin.countable {Λ : Set ℂ} (h : LocFin Λ) : Λ.Countable := by
  have hsub : Λ ⊆ ⋃ n : ℕ, Λ ∩ closedBall 0 (1 - 1 / (n + 1)) := by
    intro l hl
    have h1 := mem_ball_zero_iff.1 (h.1 hl)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    exact mem_iUnion.2 ⟨n, hl, mem_closedBall_zero_iff.2 (by linarith)⟩
  refine (countable_iUnion fun n : ℕ ↦ (h.2 _ ?_ (isCompact_closedBall _ _)).countable).mono hsub
  exact closedBall_subset_ball (sub_lt_self _ (by positivity))

/-- Functions are measurable for the measure of a countable set of data. -/
theorem aestronglyMeasurable_cnt1 {Λ : Set ℂ} (hc : Λ.Countable) (u : ℂ → ℂ) :
    AEStronglyMeasurable u (cnt1 Λ) :=
  aestronglyMeasurable_of_countable hc (cnt1_compl hc) u

/-- The integral for the measure of the data is a sum. -/
theorem lintegral_cnt1 {Λ : Set ℂ} (hc : Λ.Countable) (g : ℂ → ℝ≥0∞) :
    ∫⁻ x, g x ∂cnt1 Λ = ∑' l : Λ, ENNReal.ofReal (1 - ‖(l : ℂ)‖ ^ 2) * g l := by
  have h : (cnt1 Λ).restrict Λ = cnt1 Λ :=
    Measure.restrict_eq_self_of_ae_mem (ae_cnt1_mem hc)
  conv_lhs => rw [← h]
  rw [lintegral_countable _ hc]
  exact tsum_congr fun l ↦ by rw [cnt1_singleton l.property, mul_comm]

/-- The `L^p` norm of the data, `p` finite. -/
theorem eLpNorm_cnt1 {Λ : Set ℂ} (hc : Λ.Countable) (u : ℂ → ℂ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) : eLpNorm u p (cnt1 Λ) =
      (∑' l : Λ, ENNReal.ofReal (1 - ‖(l : ℂ)‖ ^ 2) * ‖u l‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (aestronglyMeasurable_cnt1 hc u),
    lintegral_cnt1 hc fun x ↦ ‖u x‖ₑ ^ p.toReal]

/-- The value at a point of `Λ` is controlled by the norm of the data. -/
theorem enorm_le_eLpNorm_cnt1 {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc : Λ.Countable) (u : ℂ → ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {l : ℂ} (hl : l ∈ Λ) :
    ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖u l‖ₑ ≤ eLpNorm u p (cnt1 Λ) := by
  have h1 := one_sub_sq_pos (hΛ hl)
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      eLpNorm_exponent_top (aestronglyMeasurable_cnt1 hc u)]
    exact of_ae_cnt1 hΛ (ae_le_eLpNormEssSup (f := u) (μ := cnt1 Λ)) hl
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_cnt1 hc u hp0 hpt, one_div]
  refine le_trans ?_ (ENNReal.rpow_le_rpow (le_tsum _ (⟨l, hl⟩ : Λ))
    (inv_nonneg.2 hq.le))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.ofReal_rpow_of_pos h1]

/-! ### Local estimates -/

/-- The volume of the disc of radius `1/5` moved to `l` is dominated by `dm1` on the disc of
radius `1/2` around `l`. -/
private theorem map_volume_le {l : ℂ} (hl : l ∈ 𝔻) :
    (volume.restrict (ball (0 : ℂ) (1 / 5))).map (discInvolution l) ≤
      ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) • dm1.restrict (𝔻 ∩ {z | dd z l < 1 / 2}) := by
  have hl1 := mem_ball_zero_iff.1 hl
  have hlpos := one_sub_sq_pos hl
  set D := 𝔻 ∩ {z | dd z l < 1 / 2}
  have hDm : MeasurableSet D := measurableSet_disc_dd hl _
  have hm : Measurable (discInvolution l) := by unfold discInvolution; fun_prop
  have h1 : volume.restrict (ball (0 : ℂ) (1 / 5)) ≤
      hyperbolicArea.restrict (ball (0 : ℂ) (1 / 5)) := by
    have hsub : ball (0 : ℂ) (1 / 5) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    rw [hyperbolicArea, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict_of_subset hsub]
    conv_lhs => rw [← withDensity_one (μ := volume.restrict (ball (0 : ℂ) (1 / 5)))]
    refine withDensity_mono ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ ?_)
    have h2 := one_sub_sq_pos (hsub hw)
    rw [Pi.one_apply, ENNReal.one_le_ofReal]
    exact one_le_pow₀ (one_le_inv_iff₀.2 ⟨h2, sub_le_self _ (sq_nonneg _)⟩)
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hm hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  refine (h1 _).trans ?_
  rw [Measure.restrict_apply (hm hs)]
  have h2 : discInvolution l ⁻¹' s ∩ ball 0 (1 / 5) ⊆ discInvolution l ⁻¹' (s ∩ D) :=
    fun w hw ↦ ⟨hw.1, discInvolution_mem_disc hl hw.2⟩
  refine (measure_mono h2).trans ?_
  rw [(measurePreserving_discInvolution hl1).measure_preimage (hs.inter hDm).nullMeasurableSet,
    dm1_eq_withDensity, withDensity_apply _ (hs.inter hDm),
    ← lintegral_const_mul _ (by fun_prop), ← setLIntegral_one]
  refine setLIntegral_mono (by fun_prop) fun z hz ↦ ?_
  have h3 := (one_sub_sq_le_three_mul hl hz.2.1 ?_).2
  · rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, div_mul_eq_mul_div,
      one_le_div hlpos]
    exact h3
  have h4 := norm_discInvolution_le_dd hz.2.1 hl
  have h5 : dd z l < 1 / 2 := hz.2.2
  linarith

/-- The `L^p` norm near `0` of a function moved to `l`. -/
private theorem eLpNorm_comp_le {l : ℂ} (hl : l ∈ 𝔻) (F : ℂ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (F ∘ discInvolution l) p (volume.restrict (ball (0 : ℂ) (1 / 5))) ≤
      ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) ^ (p.toReal)⁻¹ *
        eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator F) p dm1 := by
  have hlpos := one_sub_sq_pos hl
  have hm : Measurable (discInvolution l) := by unfold discInvolution; fun_prop
  have hc : ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have he : (1 / p).toReal = (p.toReal)⁻¹ := by rw [one_div, ENNReal.toReal_inv]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_disc_dd hl _).nullMeasurableSet, ← he,
    ← smul_eq_mul, ← eLpNorm_smul_measure_of_ne_zero hc]
  set ν := ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) • dm1.restrict (𝔻 ∩ {z | dd z l < 1 / 2})
  by_cases hF : AEStronglyMeasurable F ν
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top
  rw [← eLpNorm_map_measure (hF.mono_measure (map_volume_le hl)) hm.aemeasurable]
  exact eLpNorm_mono_measure _ (map_volume_le hl)

/-- The value of a holomorphic function at the centre of a disc of radius `1/10`, uniformly in
`p`. -/
private theorem exists_enorm_le_eLpNorm : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℝ≥0∞), 1 ≤ p →
    ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (ball a (1 / 10)) →
      ‖g a‖ₑ ≤ ENNReal.ofReal C₀ * eLpNorm g p (volume.restrict (ball a (1 / 10))) := by
  refine ⟨max 1 (Real.pi * (1 / 10) ^ 2)⁻¹, lt_max_of_lt_left one_pos, fun p hp g a hg ↦ ?_⟩
  rcases eq_or_ne p ∞ with rfl | hpt
  swap
  · exact enorm_le_max_mul_eLpNorm_ball hp hpt (by norm_num) hg
  have hgm : AEStronglyMeasurable g (volume.restrict (ball a (1 / 10))) :=
    hg.continuousOn.aestronglyMeasurable measurableSet_ball
  refine le_mul_of_one_le_of_le (ENNReal.one_le_ofReal.2 (le_max_left _ _)) ?_
  rw [eLpNorm_exponent_top hgm]
  by_contra hlt
  rw [not_le] at hlt
  have h := ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (ball a (1 / 10)))
  rw [ae_restrict_iff' measurableSet_ball] at h
  have hopen := hg.continuousOn.eNorm.isOpen_inter_preimage isOpen_ball
    (isOpen_Ioi (a := eLpNormEssSup g (volume.restrict (ball a (1 / 10)))))
  refine (hopen.measure_pos volume ⟨a, mem_ball_self (by norm_num), hlt⟩).ne'
    (measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 h))
  exact fun h' ↦ absurd (h' hw.1) (not_le.2 hw.2)

/-- The local estimate: near `l` the function `f e^{-H}`, moved to `0`, is bounded by the local
`L^p` norm of `f e^{-φ}`. -/
theorem exists_local_bound (A : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (φ : ℂ → ℝ), ∀ l ∈ 𝔻, ∀ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1}) →
    (∀ z ∈ 𝔻, dd z l < 1 → |(H z).re - φ z| ≤ A) →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) →
      DifferentiableOn ℂ (fun w ↦ f (discInvolution l w) * exp (-H (discInvolution l w)))
        (ball 0 (1 / 5)) ∧
      ∀ w ∈ closedBall (0 : ℂ) (1 / 10),
        ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) *
            ‖f (discInvolution l w) * exp (-H (discInvolution l w))‖ₑ ≤
          ENNReal.ofReal C₁ *
            eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_enorm_le_eLpNorm
  refine ⟨3 * C₀ * Real.exp A, by positivity, fun φ l hl H hH hA p hp f hf ↦ ?_⟩
  have hl1 := mem_ball_zero_iff.1 hl
  have hlpos := one_sub_sq_pos hl
  set G : ℂ → ℂ := fun w ↦ f (discInvolution l w) * exp (-H (discInvolution l w)) with hG
  have hsub : ball (0 : ℂ) (1 / 5) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hψ : DifferentiableOn ℂ (discInvolution l) (ball 0 (1 / 5)) :=
    (differentiableOn_discInvolution hl1).mono hsub
  have hGd : DifferentiableOn ℂ G (ball 0 (1 / 5)) := by
    refine (hf.comp hψ fun w hw ↦ discInvolution_mem_disc hl hw).mul
      (DifferentiableOn.cexp (hH.comp hψ fun w hw ↦ ?_).neg)
    have h1 := discInvolution_mem_disc hl hw
    exact ⟨h1.1, lt_trans h1.2 (by norm_num : (1 / 2 : ℝ) < 1)⟩
  refine ⟨hGd, fun w hw ↦ ?_⟩
  have hball : ball w (1 / 10) ⊆ ball 0 (1 / 5) := by
    refine ball_subset_ball' ?_
    rw [mem_closedBall] at hw
    linarith
  have h1 : ‖G w‖ₑ ≤ ENNReal.ofReal C₀ *
      eLpNorm G p (volume.restrict (ball (0 : ℂ) (1 / 5))) :=
    (h0 p hp G w (hGd.mono hball)).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)) _)
  have h2 : eLpNorm G p (volume.restrict (ball (0 : ℂ) (1 / 5))) ≤ ENNReal.ofReal (Real.exp A) *
      eLpNorm (wt φ f ∘ discInvolution l) p (volume.restrict (ball (0 : ℂ) (1 / 5))) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (hGd.continuousOn.aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_mem measurableSet_ball).mono fun v hv ↦ ?_)
    have h3 := discInvolution_mem_disc hl hv
    have h4 := hA _ h3.1 (lt_trans h3.2 (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Function.comp_apply, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      norm_wt, hG]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_exp, mul_left_comm, ← Real.exp_add, Complex.neg_re]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith [(abs_le.1 h4).1]
  have hq : (p.toReal)⁻¹ ≤ 1 := inv_toReal_le_one hp
  have : (0 : ℝ) ≤ (p.toReal)⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have h5 : ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) *
      ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) ^ (p.toReal)⁻¹ ≤ ENNReal.ofReal 3 := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow hlpos.le (by positivity), mul_div_cancel₀ _ hlpos.ne']
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hq).trans_eq (Real.rpow_one _))
  refine (mul_le_mul_right (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right
    (eLpNorm_comp_le hl (wt φ f) p) _)) _)) _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
  set E := eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1
  calc ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * (ENNReal.ofReal C₀ *
        (ENNReal.ofReal (Real.exp A) * (ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) ^ (p.toReal)⁻¹ * E)))
      = ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) *
          ENNReal.ofReal (3 / (1 - ‖l‖ ^ 2)) ^ (p.toReal)⁻¹ *
            (ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp A) * E) := by ring
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp A) * E) :=
        mul_le_mul_left h5 _
    _ = _ := by ring

/-! ### Bounded overlap -/

/-- The integrals over the discs of radius `1/2` around the points of a separated set add up to at
most a constant times the integral over their union. -/
private theorem tsum_setLIntegral_disc_le {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : Sep δ Λ)
    {F : ℂ → ℝ≥0∞} (hF : AEMeasurable F (dm1.restrict (𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}))) :
    ∑' l : Λ, ∫⁻ z in 𝔻 ∩ {z | dd z l < 1 / 2}, F z ∂dm1 ≤
      ENNReal.ofReal (max 1 (pack δ (1 / 2))) *
        ∫⁻ z in 𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}, F z ∂dm1 := by
  have hc : Λ.Countable := (hΛ.locFin hδ).countable
  have : Countable Λ := hc.to_subtype
  set D : ℂ → Set ℂ := fun l ↦ 𝔻 ∩ {z | dd z l < 1 / 2} with hD
  set U : Set ℂ := 𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2} with hU
  have hUD : U = ⋃ l ∈ Λ, D l := by
    ext z
    simp [hU, hD]
  have hDU : ∀ l ∈ Λ, D l ⊆ U := fun l hl ↦ hUD ▸ subset_biUnion_of_mem (u := D) hl
  have hDm : ∀ l ∈ Λ, MeasurableSet (D l) := fun l hl ↦ measurableSet_disc_dd (hΛ.1 hl) _
  have hUm : MeasurableSet U := hUD ▸ MeasurableSet.biUnion hc hDm
  have h1 : ∀ l : Λ, ∫⁻ z in D l, F z ∂dm1 = ∫⁻ z, (D l).indicator F z ∂dm1.restrict U :=
    fun l ↦ by
      rw [lintegral_indicator (hDm l l.property),
        Measure.restrict_restrict_of_subset (hDU l l.property)]
  change ∑' l : Λ, ∫⁻ z in D l, F z ∂dm1 ≤ _
  simp_rw [h1]
  rw [← lintegral_tsum fun l : Λ ↦ hF.indicator (hDm l l.property),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_mem hUm).mono fun z hz ↦ ?_)
  have hfin := ncard_le_pack (R := 1 / 2) hδ (by norm_num) hΛ hz.1
  set s := Λ ∩ {w | dd z w < 1 / 2} with hs
  have h2 : ∀ l : ℂ, l ∈ Λ → (D l).indicator F z = s.indicator (fun _ ↦ F z) l := by
    intro l hl
    by_cases h3 : dd z l < 1 / 2
    · rw [indicator_of_mem (show z ∈ D l from ⟨hz.1, h3⟩),
        indicator_of_mem (show l ∈ s from ⟨hl, h3⟩)]
    · rw [indicator_of_notMem (fun h' : z ∈ D l ↦ h3 h'.2),
        indicator_of_notMem (fun h' : l ∈ s ↦ h3 h'.2)]
  rw [tsum_congr fun l : Λ ↦ h2 l l.property, tsum_subtype Λ (s.indicator fun _ ↦ F z),
    indicator_indicator, inter_eq_self_of_subset_right (hs ▸ inter_subset_left),
    ← tsum_subtype s (fun _ ↦ F z), ENNReal.tsum_set_const]
  refine mul_le_mul_left ?_ _
  rw [← hfin.1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hfin.2.trans (le_max_right _ _))

/-- Local estimates at the points of a separated set add up to an estimate in `ℓ^p`. -/
theorem eLpNorm_cnt1_le_of_local {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : Sep δ Λ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (a g : ℂ → ℂ) (C' : ℝ≥0∞)
    (h : ∀ l ∈ Λ, ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖a l‖ₑ ≤
      C' * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator g) p dm1) :
    eLpNorm a p (cnt1 Λ) ≤ ENNReal.ofReal (max 1 (pack δ (1 / 2))) * C' *
      eLpNorm ((𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}).indicator g) p dm1 := by
  have hc : Λ.Countable := (hΛ.locFin hδ).countable
  set D : ℂ → Set ℂ := fun l ↦ 𝔻 ∩ {z | dd z l < 1 / 2} with hD
  set U : Set ℂ := 𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2} with hU
  set N := max 1 (pack δ (1 / 2))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN0 : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hUD : U = ⋃ l ∈ Λ, D l := by
    ext z
    simp [hU, hD]
  have hDU : ∀ l ∈ Λ, D l ⊆ U := fun l hl ↦ hUD ▸ subset_biUnion_of_mem (u := D) hl
  have hDm : ∀ l ∈ Λ, MeasurableSet (D l) := fun l hl ↦ measurableSet_disc_dd (hΛ.1 hl) _
  have hUm : MeasurableSet U := hUD ▸ MeasurableSet.biUnion hc hDm
  change ∀ l ∈ Λ, _ ≤ C' * eLpNorm ((D l).indicator g) p dm1 at h
  rcases eq_or_ne C' 0 with rfl | hC'
  · have h0 : a =ᵐ[cnt1 Λ] 0 := by
      filter_upwards [ae_cnt1_mem hc] with l hl
      have h1 := h l hl
      rw [zero_mul, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos (one_sub_sq_pos (hΛ.1 hl)) _))
      · simpa using h1
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet]
  by_cases hg : AEStronglyMeasurable g (dm1.restrict U)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg,
      ENNReal.mul_top (mul_ne_zero hN0 hC')]
    exact le_top
  have hmono : ∀ l ∈ Λ, eLpNorm ((D l).indicator g) p dm1 = eLpNorm g p (dm1.restrict (D l)) :=
    fun l hl ↦ eLpNorm_indicator_eq_eLpNorm_restrict (hDm l hl).nullMeasurableSet
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_cnt1 hc a)]
    refine essSup_le_of_ae_le _ ((ae_cnt1_mem hc).mono fun l hl ↦ ?_)
    have h1 := h l hl
    rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      hmono l hl] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_of_le (ENNReal.one_le_ofReal.2 hN1) (mul_le_mul_right ?_ _)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (hDU l hl) le_rfl)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  set q := p.toReal with hq'
  have hq0 : 0 < q := by linarith
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖g z‖ₑ ^ q
  have hFm : AEMeasurable F (dm1.restrict U) := hg.eNorm.pow_const q
  have hint : ∀ s, MeasurableSet s → s ⊆ U → AEStronglyMeasurable g (dm1.restrict s) →
      eLpNorm g p (dm1.restrict s) ^ q = ∫⁻ z in s, F z ∂dm1 := fun s _ _ hs ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hs, ← hq', one_div,
      ENNReal.rpow_inv_rpow hq0.ne']
  have hsum : ∑' l : Λ, ∫⁻ z in D l, F z ∂dm1 ≤ ENNReal.ofReal N * ∫⁻ z in U, F z ∂dm1 :=
    tsum_setLIntegral_disc_le hδ hΛ hFm
  have hgD : ∀ l ∈ Λ, AEStronglyMeasurable g (dm1.restrict (D l)) := fun l hl ↦
    hg.mono_measure (Measure.restrict_mono (hDU l hl) le_rfl)
  have hmain : ∑' l : Λ, ENNReal.ofReal (1 - ‖(l : ℂ)‖ ^ 2) * ‖a l‖ₑ ^ q ≤
      C' ^ q * (ENNReal.ofReal N * ∫⁻ z in U, F z ∂dm1) := by
    refine le_trans ?_ (mul_le_mul_right hsum _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l ↦ ?_
    have hpos := one_sub_sq_pos (hΛ.1 l.property)
    have h1 := ENNReal.rpow_le_rpow (h l l.property) hq0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      hmono l l.property, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos.le _) hq0.le,
      Real.rpow_inv_rpow hpos.le hq0.ne',
      hint _ (hDm l l.property) (hDU l l.property) (hgD l l.property)] at h1
  rw [eLpNorm_cnt1 hc a hp0 hpt, ← hq']
  refine (ENNReal.rpow_le_rpow hmain (by positivity)).trans ?_
  rw [← hint U hUm subset_rfl hg, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne',
    ENNReal.rpow_rpow_inv hq0.ne']
  have h1 : ENNReal.ofReal N ^ q⁻¹ ≤ ENNReal.ofReal N :=
    (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hN1)
      (inv_le_one_of_one_le₀ hq)).trans_eq (ENNReal.rpow_one _)
  refine (mul_le_mul_right (mul_le_mul_left h1 _) _).trans_eq ?_
  ring

/-! ### Comparison of the norms of data -/

/-- Data on `S` which are controlled by data on `T` through an injective map have a controlled
norm. -/
theorem eLpNorm_cnt1_le_of_map {S T : Set ℂ} (hSc : S.Countable) (hT : T ⊆ 𝔻)
    (hTc : T.Countable) (e u w : ℂ → ℂ) {M B : ℝ} (hM : 1 ≤ M)
    (h : ∀ x ∈ S, u x ≠ 0 → e x ∈ T ∧ 1 - ‖x‖ ^ 2 ≤ M * (1 - ‖e x‖ ^ 2) ∧
      ‖u x‖ₑ ≤ ENNReal.ofReal B * ‖w (e x)‖ₑ)
    (hinj : InjOn e {x | x ∈ S ∧ u x ≠ 0}) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm u p (cnt1 S) ≤ ENNReal.ofReal M * ENNReal.ofReal B * eLpNorm w p (cnt1 T) := by
  have hM1 : 1 ≤ ENNReal.ofReal M := ENNReal.one_le_ofReal.2 hM
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_cnt1 hSc u)]
    refine essSup_le_of_ae_le _ ((ae_cnt1_mem hSc).mono fun x hx ↦ ?_)
    rcases eq_or_ne (u x) 0 with h0 | h0
    · simp [h0]
    obtain ⟨h1, -, h3⟩ := h x hx h0
    have h4 := enorm_le_eLpNorm_cnt1 hT hTc w (p := ∞) le_top h1
    rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h4
    refine h3.trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_of_le hM1 (mul_le_mul_right h4 _)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  rw [eLpNorm_cnt1 hSc u hp0 hpt, eLpNorm_cnt1 hTc w hp0 hpt]
  set q := p.toReal
  have hq0 : 0 < q := by linarith
  set F : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - ‖(x : ℂ)‖ ^ 2) * ‖u x‖ₑ ^ q with hF
  set G : T → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (1 - ‖(y : ℂ)‖ ^ 2) * ‖w y‖ₑ ^ q with hG
  have hsupp : ∀ x : Function.support F, u (x : S) ≠ 0 := fun x h0 ↦ x.property (by
    simp [hF, h0, ENNReal.zero_rpow_of_pos hq0])
  set ι : Function.support F → T := fun x ↦ ⟨e (x : S), (h _ (x : S).property (hsupp x)).1⟩ with hι
  have hιinj : Function.Injective ι := fun x y hxy ↦ by
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext
      (hinj ⟨(x : S).property, hsupp x⟩ ⟨(y : S).property, hsupp y⟩ h1))
  have hsum : ∑' x, F x ≤ ENNReal.ofReal M * ENNReal.ofReal B ^ q * ∑' y, G y := by
    rw [← tsum_subtype_support F]
    refine le_trans ?_ (mul_le_mul_right (tsum_comp_le_tsum_of_injective hιinj G) _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    obtain ⟨-, h2, h3⟩ := h _ (x : S).property (hsupp x)
    have h4 := ENNReal.rpow_le_rpow h3 hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le] at h4
    have h5 : ENNReal.ofReal (1 - ‖((x : S) : ℂ)‖ ^ 2) ≤
        ENNReal.ofReal M * ENNReal.ofReal (1 - ‖e (x : S)‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal h2
    refine (mul_le_mul' h5 h4).trans_eq ?_
    simp only [hG, hι]
    ring
  have h1 : ENNReal.ofReal M ^ (1 / q) ≤ ENNReal.ofReal M :=
    (ENNReal.rpow_le_rpow_of_exponent_le hM1
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hq)).trans_eq (ENNReal.rpow_one _)
  refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div q, ENNReal.rpow_rpow_inv hq0.ne',
    ← one_div]
  exact mul_le_mul_left (mul_le_mul_left h1 _) _

/-! ### The change of the weight under an automorphism -/

/-- The exponent which the change of weight adds to `-φ`. -/
private noncomputable def shiftExp (t n a : ℝ) : ℝ := t * Real.log a - 2 * t * Real.log n

/-- The weight after the change of variables by `discInvolution z`; `t` is `1/p`. -/
noncomputable def shiftW (φ : ℂ → ℝ) (z : ℂ) (t : ℝ) : ℂ → ℝ := fun w ↦
  φ (discInvolution z w) + (2 * t * Real.log ‖1 - conj z * w‖ - t * Real.log (1 - ‖z‖ ^ 2))

/-- The class `IsDW c C` is preserved by the change of weight. -/
theorem isDW_shiftW {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {z : ℂ}
    (hz : z ∈ 𝔻) (t : ℝ) :
    IsDW c C (shiftW φ z t) ((μ.restrict 𝔻).map (discInvolution z)) := by
  have hz1 := mem_ball_zero_iff.1 hz
  have h' := isDW_comp h hz
  refine ⟨h'.weight.add_harmonicOnNhd isOpen_ball fun w hw ↦ ?_, h'.lower, h'.upper⟩
  have hne : 1 - conj z * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.1 hw).le hz1
  have ha : AnalyticAt ℂ (fun w ↦ 1 - conj z * w) w := by fun_prop
  have h1 := (ha.harmonicAt_log_norm hne).const_smul (c := 2 * t)
  have h2 := h1.sub (InnerProductSpace.harmonicAt_const (x := w) (t * Real.log (1 - ‖z‖ ^ 2)))
  exact h2

/-- The norm for `dm1` does not change under the change of variables and of weight. -/
theorem eLpNorm_shiftW {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f 𝔻) {z : ℂ} (hz : z ∈ 𝔻) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (wt (shiftW φ z (p.toReal)⁻¹) (f ∘ discInvolution z)) p dm1 =
      eLpNorm (wt φ f) p dm1 := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hzpos := one_sub_sq_pos hz
  have hmaps : MapsTo (discInvolution z) 𝔻 𝔻 := mapsTo_discInvolution hz1
  have hψc : ContinuousOn (discInvolution z) 𝔻 :=
    (differentiableOn_discInvolution hz1).continuousOn
  have hinv : ∀ w ∈ 𝔻, discInvolution z (discInvolution z w) = w := fun w hw ↦
    discInvolution_discInvolution hz1 (mem_ball_zero_iff.1 hw).le
  have hne : ∀ w ∈ 𝔻, 1 - conj z * w ≠ 0 := fun w hw ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.1 hw).le hz1
  have hfc : ContinuousOn (f ∘ discInvolution z) 𝔻 := hf.continuousOn.comp hψc hmaps
  have hsc : ContinuousOn (shiftW φ z (p.toReal)⁻¹) 𝔻 := by
    refine (hφ.comp hψc hmaps).add ((continuousOn_const.mul ?_).sub continuousOn_const)
    exact (by fun_prop : ContinuousOn (fun w ↦ ‖1 - conj z * w‖) 𝔻).log fun w hw ↦
      norm_ne_zero_iff.2 (hne w hw)
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_top_wt hsc hfc, eLpNorm_top_wt hφ hf.continuousOn]
    have e : ∀ w, ‖(f ∘ discInvolution z) w‖ * Real.exp (-shiftW φ z (∞ : ℝ≥0∞).toReal⁻¹ w) =
        ‖f (discInvolution z w)‖ * Real.exp (-φ (discInvolution z w)) := fun w ↦ by
      simp [shiftW]
    refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (iSup₂_le fun w hw ↦ ?_)
    · rw [e]
      exact le_iSup₂ (f := fun v (_ : v ∈ 𝔻) ↦ ENNReal.ofReal (‖f v‖ * Real.exp (-φ v)))
        _ (hmaps hw)
    · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun v (_ : v ∈ 𝔻) ↦
        ENNReal.ofReal (‖(f ∘ discInvolution z) v‖ *
          Real.exp (-shiftW φ z (∞ : ℝ≥0∞).toReal⁻¹ v))) _ (hmaps hw))
      rw [e, hinv w hw]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hm : ∀ (ψ : ℂ → ℝ) (g : ℂ → ℂ), ContinuousOn ψ 𝔻 → ContinuousOn g 𝔻 →
      AEStronglyMeasurable (wt ψ g) dm1 := fun ψ g hψ hg ↦
    ((continuousOn_wt hψ hg).aestronglyMeasurable measurableSet_ball).mono_ac
      dm1_absolutelyContinuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hm _ _ hsc hfc),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hm _ _ hφ hf.continuousOn)]
  congr 1
  set q := p.toReal
  set G : ℂ → ℝ≥0∞ := fun v ↦ ‖wt φ f v‖ₑ ^ q with hG
  have key : ∀ F : ℂ → ℝ≥0∞, ∫⁻ w, F w ∂dm1 =
      ∫⁻ w, ENNReal.ofReal (1 - ‖w‖ ^ 2) * F w ∂hyperbolicArea := fun F ↦ by
    rw [dm1_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    rfl
  rw [key, key, ← lintegral_hyperbolicArea_comp_discInvolution hz1
    (fun v ↦ ENNReal.ofReal (1 - ‖v‖ ^ 2) * G v)]
  refine lintegral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun w hw ↦ ?_)
  have hwpos := one_sub_sq_pos hw
  have hn : 0 < ‖1 - conj z * w‖ := norm_pos_iff.2 (hne w hw)
  have h1 : 1 - ‖discInvolution z w‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj z * w‖ ^ 2 :=
    one_sub_norm_sq_discInvolution (hne w hw)
  have h2 : ‖wt (shiftW φ z q⁻¹) (f ∘ discInvolution z) w‖ ^ q =
      ‖wt φ f (discInvolution z w)‖ ^ q * ((1 - ‖z‖ ^ 2) / ‖1 - conj z * w‖ ^ 2) := by
    have e1 : ‖wt (shiftW φ z q⁻¹) (f ∘ discInvolution z) w‖ =
        ‖wt φ f (discInvolution z w)‖ *
          Real.exp (shiftExp q⁻¹ ‖1 - conj z * w‖ (1 - ‖z‖ ^ 2)) := by
      rw [norm_wt, norm_wt, mul_assoc, ← Real.exp_add]
      simp only [shiftW, shiftExp, Function.comp_apply]
      ring_nf
    have e2 : Real.exp (shiftExp q⁻¹ ‖1 - conj z * w‖ (1 - ‖z‖ ^ 2)) ^ q =
        (1 - ‖z‖ ^ 2) / ‖1 - conj z * w‖ ^ 2 := by
      rw [← Real.exp_mul]
      have : shiftExp q⁻¹ ‖1 - conj z * w‖ (1 - ‖z‖ ^ 2) * q =
          Real.log ((1 - ‖z‖ ^ 2) / ‖1 - conj z * w‖ ^ 2) := by
        rw [Real.log_div hzpos.ne' (pow_ne_zero _ hn.ne'), Real.log_pow, shiftExp]
        field_simp
        push_cast
        ring
      rw [this, Real.exp_log (div_pos hzpos (pow_pos hn _))]
    rw [e1, Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), e2]
  simp only [hG]
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ← ENNReal.ofReal_mul hwpos.le,
    ← ENNReal.ofReal_mul (one_sub_sq_pos (hmaps hw)).le, h2, h1]
  congr 1
  ring

end FRS.Disc
