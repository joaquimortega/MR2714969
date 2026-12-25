/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Projection

/-!
# `Π` is the orthogonal projection on the pluriharmonic functions of `L²(D²)`

`Π u = B u + conj (B ū) - E u`, with `B` the Bergman projection of the bidisc. If `f + ḡ ∈ L²`
with `g 0 = 0`, then `f, g ∈ L²`, because `f(r ·)` and `conj (g (r ·))` are orthogonal.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

/-- Lebesgue measure on the bidisc. -/
local notation "μ₂" => volume.restrict (bidisc : Set (ℂ × ℂ))

/-- `E u = (1 / π²) ∫ u`, the mean on the bidisc. -/
def mean (u : ℂ × ℂ → ℂ) : ℂ := (1 / Real.pi ^ 2 : ℂ) * ∫ ζ in (bidisc : Set (ℂ × ℂ)), u ζ

lemma pluriharmonicPart_eq_bergman {u : ℂ × ℂ → ℂ} (hu : Integrable u μ₂) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : pluriharmonicPart u z =
      bergman u z + conj (bergman (fun ζ ↦ conj (u ζ)) z) - mean u := by
  have h1 := integrable_bKer₂_mul hu hz
  have h2 : Integrable (fun ζ ↦ conj (bKer₂ ζ z) * u ζ) μ₂ := by
    obtain ⟨C, hC⟩ := exists_norm_bKer₂_le hz
    refine hu.bdd_mul (c := C) (continuous_conj.comp_aestronglyMeasurable
      (((continuousOn_bKer₂ hz).mono bidisc_subset_cbidisc).aestronglyMeasurable
        measurableSet_bidisc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_bidisc] with ζ hζ
    rw [Complex.norm_conj]
    exact hC ζ hζ
  have hc : conj (bergman (fun ζ ↦ conj (u ζ)) z) =
      ∫ ζ in (bidisc : Set (ℂ × ℂ)), conj (bKer₂ ζ z) * u ζ := by
    unfold bergman
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [map_mul, Complex.conj_conj]
  have h3 : Integrable (fun ζ ↦ (1 / Real.pi ^ 2 : ℂ) * u ζ) μ₂ := hu.const_mul _
  unfold mean
  rw [hc, ← integral_const_mul]
  unfold bergman pluriharmonicPart
  rw [← integral_add h1 h2, ← integral_sub (h1.fun_add h2) h3]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [bKer₂]
  ring

/-- The one-variable Bergman kernel `1 / (π (1 - c x)²)`, with `c = ζ̄`. -/
def holKer (c x : ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * ((1 - c * x) ^ 2)⁻¹

/-- The derivative of `holKer c`. -/
def holKer' (c x : ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * (2 * c * ((1 - c * x) ^ 3)⁻¹)

lemma bKer_eq_holKer (ζ x : ℂ) : bKer ζ x = holKer (conj ζ) x := by
  simp only [holKer, bKer, one_div, mul_inv]

lemma one_sub_le_norm_one_sub_mul {c x : ℂ} {r : ℝ} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ < r) :
    1 - r ≤ ‖1 - c * x‖ := by
  have h := norm_sub_norm_le 1 (c * x)
  rw [norm_one, norm_mul] at h
  nlinarith [norm_nonneg x, norm_nonneg c]

lemma hasDerivAt_holKer {c x : ℂ} {r : ℝ} (hr : r < 1) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ < r) :
    HasDerivAt (holKer c) (holKer' c x) x := by
  have h0 : 1 - c * x ≠ 0 :=
    norm_pos_iff.1 ((sub_pos.2 hr).trans_le (one_sub_le_norm_one_sub_mul hc hx))
  have h := (((((hasDerivAt_id x).const_mul c).const_sub 1).pow 2).inv
    (pow_ne_zero 2 h0)).const_mul (Real.pi : ℂ)⁻¹
  refine h.congr_deriv ?_
  simp only [holKer', id_eq, Pi.pow_apply]
  field_simp
  push_cast
  ring

lemma norm_holKer_le {c x : ℂ} {r : ℝ} (hr : r < 1) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ < r) :
    ‖holKer c x‖ ≤ ((1 - r) ^ 2)⁻¹ ∧ ‖holKer' c x‖ ≤ 2 * ((1 - r) ^ 3)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.2 hr
  have hpi : ‖(Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hp : ∀ n : ℕ, ‖((1 - c * x) ^ n)⁻¹‖ ≤ ((1 - r) ^ n)⁻¹ := by
    intro n
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos h1r n)
      (pow_le_pow_left₀ h1r.le (one_sub_le_norm_one_sub_mul hc hx) n)
  constructor
  · simp only [holKer, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hpi).trans (hp 2)
  · simp only [holKer', norm_mul, RCLike.norm_ofNat]
    refine (mul_le_of_le_one_left (by positivity) hpi).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right zero_le_two hc) (hp 3) (norm_nonneg _) zero_le_two

lemma differentiableOn_bergman {u : ℂ × ℂ → ℂ} (hu : Integrable u μ₂) :
    DifferentiableOn ℂ (bergman u) bidisc := by
  intro z₀ hz₀
  obtain ⟨h1, h2⟩ := mem_bidisc.1 hz₀
  rw [mem_disc] at h1 h2
  obtain ⟨r, hr0, hr1⟩ := exists_between (max_lt h1 h2)
  set F' : ℂ × ℂ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun z ζ ↦
    u ζ • (holKer (conj ζ.1) z.1 • (holKer' (conj ζ.2) z.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) +
      holKer (conj ζ.2) z.2 • (holKer' (conj ζ.1) z.1 • ContinuousLinearMap.fst ℂ ℂ ℂ)) with hF'
  set B := ((1 - r) ^ 2)⁻¹ * (2 * ((1 - r) ^ 3)⁻¹)
  have hball : ∀ z ∈ ball (0 : ℂ × ℂ) r, ‖z.1‖ < r ∧ ‖z.2‖ < r := by
    intro z hz
    rwa [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  have hz₀r : z₀ ∈ ball (0 : ℂ × ℂ) r := by
    rwa [mem_ball_zero_iff, Prod.norm_def]
  have hzb : ∀ z ∈ ball (0 : ℂ × ℂ) r, z ∈ bidisc := by
    intro z hz
    exact mem_bidisc.2 ⟨mem_disc.2 ((hball z hz).1.trans hr1),
      mem_disc.2 ((hball z hz).2.trans hr1)⟩
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := μ₂)
    (F := fun z ζ ↦ bKer₂ ζ z * u ζ) (F' := F') (bound := fun ζ ↦ ‖u ζ‖ * (B + B))
    (s := ball (0 : ℂ × ℂ) r) (isOpen_ball.mem_nhds hz₀r)
    (by
      filter_upwards [isOpen_ball.mem_nhds hz₀r] with z hz
      exact (integrable_bKer₂_mul hu (hzb z hz)).aestronglyMeasurable)
    (integrable_bKer₂_mul hu hz₀)
    (by
      refine hu.aestronglyMeasurable.smul (Measurable.aestronglyMeasurable ?_)
      unfold holKer holKer'
      fun_prop)
    (by
      filter_upwards [ae_restrict_mem measurableSet_bidisc] with ζ hζ z hz
      have hc : ∀ x ∈ disc, ‖conj x‖ ≤ 1 := fun x hx ↦ by
        rw [Complex.norm_conj]
        exact (mem_disc.1 hx).le
      have hc1 := hc _ (mem_bidisc.1 hζ).1
      have hc2 := hc _ (mem_bidisc.1 hζ).2
      obtain ⟨a1, a2⟩ := norm_holKer_le hr1 hc1 (hball z hz).1
      obtain ⟨b1, b2⟩ := norm_holKer_le hr1 hc2 (hball z hz).2
      simp only [hF', norm_smul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _)
      · rw [norm_smul, norm_smul]
        exact mul_le_mul a1 ((mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ)).trans b2) (by positivity) (by positivity)
      · rw [norm_smul, norm_smul]
        exact mul_le_mul b1 ((mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ)).trans a2) (by positivity) (by positivity))
    (hu.norm.mul_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_bidisc] with ζ hζ z hz
      have hc : ∀ x ∈ disc, ‖conj x‖ ≤ 1 := fun x hx ↦ by
        rw [Complex.norm_conj]
        exact (mem_disc.1 hx).le
      have d1 := (hasDerivAt_holKer hr1 (hc _ (mem_bidisc.1 hζ).1)
        (hball z hz).1).comp_hasFDerivAt z
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
      have d2 := (hasDerivAt_holKer hr1 (hc _ (mem_bidisc.1 hζ).2)
        (hball z hz).2).comp_hasFDerivAt z
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
      have d := (d1.mul d2).mul_const (u ζ)
      refine d.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
      simp only [bKer₂, bKer_eq_holKer, Pi.mul_apply, Function.comp_apply])
  exact hmain.differentiableAt.differentiableWithinAt

/-- The holomorphic and antiholomorphic parts of `Π u`. -/
lemma exists_pluriharmonicPart_eq {u : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂) :
    ∃ f g : ℂ × ℂ → ℂ, DifferentiableOn ℂ f bidisc ∧ DifferentiableOn ℂ g bidisc ∧
      MemLp f 2 μ₂ ∧ MemLp g 2 μ₂ ∧ ∀ z ∈ bidisc, pluriharmonicPart u z = f z + conj (g z) := by
  have hcu : MemLp (fun ζ ↦ conj (u ζ)) 2 μ₂ := hu.star
  have hi := hu.integrable one_le_two
  have hci := hcu.integrable one_le_two
  refine ⟨bergman u, fun z ↦ bergman (fun ζ ↦ conj (u ζ)) z - conj (mean u),
    differentiableOn_bergman hi, (differentiableOn_bergman hci).sub_const _, memLp_bergman hu,
    (memLp_bergman hcu).sub (memLp_const _), fun z hz ↦ ?_⟩
  rw [pluriharmonicPart_eq_bergman hi hz, map_sub, Complex.conj_conj]
  ring

/-- `u - Π u` is orthogonal to the holomorphic functions of `L²`. -/
lemma integral_sub_pluriharmonicPart_mul_conj {u w : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂)
    (hwd : DifferentiableOn ℂ w bidisc) (hw : MemLp w 2 μ₂) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (w z) = 0 := by
  have hcu : MemLp (fun ζ ↦ conj (u ζ)) 2 μ₂ := hu.star
  have hcw : MemLp (fun ζ ↦ conj (w ζ)) 2 μ₂ := hw.star
  have hi := hu.integrable one_le_two
  have hwi := hw.integrable one_le_two
  have i0 : Integrable (fun z ↦ u z * conj (w z)) μ₂ := hu.integrable_mul hcw
  have i1 : Integrable (fun z ↦ bergman u z * conj (w z)) μ₂ :=
    (memLp_bergman hu).integrable_mul hcw
  have i2 : Integrable (fun z ↦ conj (bergman (fun ζ ↦ conj (u ζ)) z) * conj (w z)) μ₂ :=
    MemLp.integrable_mul (p := 2) (q := 2) (memLp_bergman hcu).star hcw
  have i3 : Integrable (fun z ↦ mean u * conj (w z)) μ₂ :=
    (hcw.integrable one_le_two).const_mul _
  have e : ∫ z in (bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (w z) =
      (∫ z in (bidisc : Set (ℂ × ℂ)), u z * conj (w z)) -
        (∫ z in (bidisc : Set (ℂ × ℂ)), bergman u z * conj (w z)) -
        (∫ z in (bidisc : Set (ℂ × ℂ)), conj (bergman (fun ζ ↦ conj (u ζ)) z) * conj (w z)) +
        ∫ z in (bidisc : Set (ℂ × ℂ)), mean u * conj (w z) := by
    have i01 : Integrable (fun z ↦ u z * conj (w z) - bergman u z * conj (w z)) μ₂ :=
      i0.sub i1
    have i012 : Integrable (fun z ↦ u z * conj (w z) - bergman u z * conj (w z) -
        conj (bergman (fun ζ ↦ conj (u ζ)) z) * conj (w z)) μ₂ := i01.sub i2
    rw [← integral_sub i0 i1, ← integral_sub i01 i2, ← integral_add i012 i3]
    refine setIntegral_congr_fun measurableSet_bidisc fun z hz ↦ ?_
    simp only [pluriharmonicPart_eq_bergman hi hz]
    ring
  have h0 : (0 : ℂ × ℂ) ∈ bidisc := by simp [mem_bidisc, mem_disc]
  have e1 : ∫ z in (bidisc : Set (ℂ × ℂ)), bergman u z * conj (w z) =
      ∫ z in (bidisc : Set (ℂ × ℂ)), u z * conj (w z) := by
    rw [integral_bergman_mul_conj hu hw]
    refine setIntegral_congr_fun measurableSet_bidisc fun z hz ↦ ?_
    simp only [(bergman_of_holomorphic hwd hwi hz).1]
  have e2 : ∫ z in (bidisc : Set (ℂ × ℂ)), conj (bergman (fun ζ ↦ conj (u ζ)) z) * conj (w z) =
      (∫ z in (bidisc : Set (ℂ × ℂ)), u z) * conj (w 0) := by
    have h := integral_bergman_mul_conj hcu hcw
    simp only [Complex.conj_conj] at h
    have h' : ∫ z in (bidisc : Set (ℂ × ℂ)), bergman (fun ζ ↦ conj (u ζ)) z * w z =
        (∫ z in (bidisc : Set (ℂ × ℂ)), conj (u z)) * w 0 := by
      rw [h, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_bidisc fun z hz ↦ ?_
      simp only [(bergman_of_holomorphic hwd hwi hz).2, Complex.conj_conj]
    have h'' := congrArg conj h'
    rw [map_mul, ← integral_conj, ← integral_conj] at h''
    simpa only [map_mul, Complex.conj_conj] using h''
  have e3 : ∫ z in (bidisc : Set (ℂ × ℂ)), mean u * conj (w z) =
      (∫ z in (bidisc : Set (ℂ × ℂ)), u z) * conj (w 0) := by
    have hm : ∫ z in (bidisc : Set (ℂ × ℂ)), w z = Real.pi ^ 2 * w 0 := by
      have h := (bergman_of_holomorphic hwd hwi h0).1
      have hb : ∀ ζ : ℂ × ℂ, bKer₂ ζ 0 = 1 / Real.pi ^ 2 := by
        intro ζ
        simp [bKer₂, bKer, sq]
      unfold bergman at h
      simp only [hb] at h
      rw [integral_const_mul] at h
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← h]
      field_simp
    rw [integral_const_mul, integral_conj, hm, map_mul, map_pow, conj_ofReal]
    unfold mean
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  rw [e, e1, e2, e3]
  ring

lemma conj_pluriharmonicPart (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    pluriharmonicPart (fun ζ ↦ conj (u ζ)) z = conj (pluriharmonicPart u z) := by
  unfold pluriharmonicPart
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [map_mul, map_sub, map_add, Complex.conj_conj, map_div₀, map_one, map_pow,
    conj_ofReal]
  ring

/-- `u - Π u` is orthogonal to the antiholomorphic functions of `L²`. -/
lemma integral_sub_pluriharmonicPart_mul {u w : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂)
    (hwd : DifferentiableOn ℂ w bidisc) (hw : MemLp w 2 μ₂) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * w z = 0 := by
  have h := congrArg conj (integral_sub_pluriharmonicPart_mul_conj
    (u := fun ζ ↦ conj (u ζ)) hu.star hwd hw)
  rw [← integral_conj, map_zero] at h
  simpa only [conj_pluriharmonicPart, map_mul, map_sub, Complex.conj_conj] using h

/-- `Π` is the orthogonal projection of `L²(D²)` on the pluriharmonic functions `f + ḡ`, with `f`,
`g` in the Bergman space of the bidisc. -/
theorem pluriharmonicPart_isProjection {u : ℂ × ℂ → ℂ}
    (hu : MemLp u 2 (volume.restrict ZB.bidisc)) :
    (∃ f g : ℂ × ℂ → ℂ, DifferentiableOn ℂ f ZB.bidisc ∧ DifferentiableOn ℂ g ZB.bidisc ∧
      MemLp f 2 (volume.restrict ZB.bidisc) ∧ MemLp g 2 (volume.restrict ZB.bidisc) ∧
        ∀ z ∈ ZB.bidisc, pluriharmonicPart u z = f z + conj (g z)) ∧
      ∀ w : ℂ × ℂ → ℂ, DifferentiableOn ℂ w ZB.bidisc → MemLp w 2 (volume.restrict ZB.bidisc) →
        ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (w z) = 0 ∧
          ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * w z = 0 :=
  ⟨exists_pluriharmonicPart_eq hu, fun _ hwd hw ↦
    ⟨integral_sub_pluriharmonicPart_mul_conj hu hwd hw,
      integral_sub_pluriharmonicPart_mul hu hwd hw⟩⟩

/-! ## Pluriharmonic functions of `L²` -/

/-- `∫_{D²} ‖F(r ζ)‖² ≤ r⁻⁴ ∫_{D²} ‖F‖²`. -/
lemma lintegral_dilate_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (F : ℂ × ℂ → ℂ) :
    ∫⁻ ζ in (bidisc : Set (ℂ × ℂ)), ‖F ((r : ℂ) • ζ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (r ^ 4)⁻¹ * ∫⁻ ζ in (bidisc : Set (ℂ × ℂ)), ‖F ζ‖ₑ ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  set G : ℂ × ℂ → ℝ≥0∞ := (bidisc : Set (ℂ × ℂ)).indicator fun ζ ↦ ‖F ζ‖ₑ ^ 2 with hG
  have h1 : ∫⁻ ζ in (bidisc : Set (ℂ × ℂ)), ‖F ((r : ℂ) • ζ)‖ₑ ^ 2 ≤
      ∫⁻ ζ, G (r • ζ) := by
    rw [← lintegral_indicator measurableSet_bidisc]
    refine lintegral_mono fun ζ ↦ indicator_apply_le' (fun hζ ↦ ?_) fun _ ↦ zero_le
    have hm : (r : ℂ) • ζ ∈ bidisc := by
      have key : ∀ x ∈ disc, (r : ℂ) * x ∈ disc := by
        intro x hx
        rw [mem_disc] at hx
        rw [mem_disc, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [norm_nonneg x]
      exact mem_bidisc.2 ⟨key _ (mem_bidisc.1 hζ).1, key _ (mem_bidisc.1 hζ).2⟩
    rw [← Complex.coe_smul, hG, indicator_of_mem (s := (bidisc : Set (ℂ × ℂ))) hm]
  refine h1.trans (le_of_eq ?_)
  have h2 := Measure.map_addHaar_smul (volume : Measure (ℂ × ℂ)) hr0.ne'
  rw [finrank_prod_complex, abs_of_pos (by positivity)] at h2
  have h3 : ∫⁻ ζ, G (r • ζ) = ∫⁻ η, G η ∂(Measure.map (fun ζ : ℂ × ℂ ↦ r • ζ) volume) :=
    ((Homeomorph.smulOfNeZero r hr0.ne').measurableEmbedding.lintegral_map G).symm
  rw [h3, h2, lintegral_smul_measure, hG, lintegral_indicator measurableSet_bidisc, smul_eq_mul]

lemma norm_add_conj_sq (a b : ℂ) : ‖a + conj b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * b).re := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, conj_re, conj_im, mul_re]
  ring

/-- If `f(0) g(0) = 0`, then `‖f‖ ≤ ‖f + ḡ‖` for `f, g` holomorphic near the closed bidisc. -/
lemma lintegral_le_of_holomorphic_nhds {f g : ℂ × ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (h0 : f 0 * g 0 = 0) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ 2 ≤
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖f z + conj (g z)‖ₑ ^ 2 := by
  have hcf : ContinuousOn f cbidisc := hf.continuousOn.mono (cbidisc_subset_ball hR)
  have hcg : ContinuousOn g cbidisc := hg.continuousOn.mono (cbidisc_subset_ball hR)
  have hint : ∀ {E : Type} [NormedAddCommGroup E] (F : ℂ × ℂ → E), ContinuousOn F cbidisc →
      Integrable F μ₂ := fun F hF ↦
    (hF.integrableOn_compact ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_closedBall (0 : ℂ) 1))).mono_set bidisc_subset_cbidisc
  have i1 : Integrable (fun z ↦ ‖f z‖ ^ 2) μ₂ := hint _ (hcf.norm.pow 2)
  have i2 : Integrable (fun z ↦ ‖g z‖ ^ 2) μ₂ := hint _ (hcg.norm.pow 2)
  have i3 : Integrable (fun z ↦ f z * g z) μ₂ := hint _ (hcf.mul hcg)
  have i4 : Integrable (fun z ↦ ‖f z + conj (g z)‖ ^ 2) μ₂ :=
    hint _ ((hcf.add (continuous_conj.comp_continuousOn hcg)).norm.pow 2)
  have h00 : (0 : ℂ × ℂ) ∈ bidisc := by simp [mem_bidisc, mem_disc]
  have hmean : ∫ z in (bidisc : Set (ℂ × ℂ)), f z * g z = 0 := by
    have h := (bergman_of_holomorphic_nhds hR (hf.mul hg) h00).1
    have hb : ∀ ζ : ℂ × ℂ, bKer₂ ζ 0 = 1 / Real.pi ^ 2 := by
      intro ζ
      simp [bKer₂, bKer, sq]
    unfold bergman at h
    simp only [hb, Pi.mul_apply, h0] at h
    rw [integral_const_mul] at h
    refine (mul_eq_zero.1 h).resolve_left (div_ne_zero one_ne_zero ?_)
    exact pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hre : ∫ z in (bidisc : Set (ℂ × ℂ)), (f z * g z).re = 0 := by
    have h := integral_re i3
    simp only [RCLike.re_to_complex] at h
    rw [h, hmean, zero_re]
  have key : ∫ z in (bidisc : Set (ℂ × ℂ)), ‖f z‖ ^ 2 ≤
      ∫ z in (bidisc : Set (ℂ × ℂ)), ‖f z + conj (g z)‖ ^ 2 := by
    have h : ∫ z in (bidisc : Set (ℂ × ℂ)), ‖f z + conj (g z)‖ ^ 2 =
        (∫ z in (bidisc : Set (ℂ × ℂ)), ‖f z‖ ^ 2) +
          (∫ z in (bidisc : Set (ℂ × ℂ)), ‖g z‖ ^ 2) +
          2 * ∫ z in (bidisc : Set (ℂ × ℂ)), (f z * g z).re := by
      have i5 : Integrable (fun z ↦ 2 * (f z * g z).re) μ₂ := i3.re.const_mul 2
      rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add (i1.fun_add i2) i5]
      exact integral_congr_ae (.of_forall fun z ↦ norm_add_conj_sq _ _)
    have h2 : 0 ≤ ∫ z in (bidisc : Set (ℂ × ℂ)), ‖g z‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [h, hre]
    linarith
  have conv : ∀ F : ℂ × ℂ → ℂ, Integrable (fun z ↦ ‖F z‖ ^ 2) μ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖F z‖ₑ ^ 2 =
        ENNReal.ofReal (∫ z in (bidisc : Set (ℂ × ℂ)), ‖F z‖ ^ 2) := by
    intro F hF
    rw [ofReal_integral_eq_lintegral_ofReal hF (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [conv f i1, conv (fun z ↦ f z + conj (g z)) i4]
  exact ENNReal.ofReal_le_ofReal key

/-- If `f + ḡ ∈ L²` and `f(0) g(0) = 0`, then `f ∈ L²`. -/
lemma memLp_of_add_conj {f g : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f bidisc)
    (hg : DifferentiableOn ℂ g bidisc) (h0 : f 0 * g 0 = 0)
    (hfg : MemLp (fun z ↦ f z + conj (g z)) 2 μ₂) : MemLp f 2 μ₂ := by
  have hfm : AEStronglyMeasurable f μ₂ :=
    hf.continuousOn.aestronglyMeasurable measurableSet_bidisc
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hfm).2 ?_
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  set M := ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖f z + conj (g z)‖ₑ ^ 2
  have hMfin : M < ⊤ := by
    have h := lintegral_sq_lt_top hfg
    simpa only [ENNReal.rpow_two] using h
  have hn : ∀ n, ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖f ((radius n : ℂ) • z)‖ₑ ^ 2 ≤
      ENNReal.ofReal (radius n ^ 4)⁻¹ * M := by
    intro n
    obtain ⟨h1, h2⟩ := differentiableOn_dilate hf (radius_pos n) (radius_lt_one n)
    obtain ⟨-, h3⟩ := differentiableOn_dilate hg (radius_pos n) (radius_lt_one n)
    refine (lintegral_le_of_holomorphic_nhds h1 h2 h3 (by simpa only [smul_zero] using h0)).trans ?_
    exact lintegral_dilate_le (radius_pos n) (radius_lt_one n).le fun z ↦ f z + conj (g z)
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (radius n ^ 4)⁻¹ * M) atTop (𝓝 M) := by
    have h : Tendsto radius atTop (𝓝 1) := by
      simpa only [Function.comp_def, ofReal_re, one_re] using
        (continuous_re.tendsto 1).comp tendsto_radius
    have h' : Tendsto (fun n ↦ ((radius n ^ 4)⁻¹ : ℝ)) atTop (𝓝 1) := by
      simpa using (h.pow 4).inv₀ (by norm_num)
    have h'' := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h') (Or.inr hMfin.ne)
    rwa [ENNReal.ofReal_one, one_mul] at h''
  have hmeas : ∀ n, AEMeasurable (fun z ↦ ‖f ((radius n : ℂ) • z)‖ₑ ^ 2) μ₂ := by
    intro n
    obtain ⟨h1, h2⟩ := differentiableOn_dilate hf (radius_pos n) (radius_lt_one n)
    have hc : ContinuousOn (fun z ↦ f ((radius n : ℂ) • z)) bidisc :=
      h2.continuousOn.mono (bidisc_subset_cbidisc.trans (cbidisc_subset_ball h1))
    exact (hc.aestronglyMeasurable measurableSet_bidisc).eNorm.pow_const 2
  have hF := lintegral_liminf_le' (u := atTop) hmeas
  have he : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ 2 =
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)),
        liminf (fun n ↦ ‖f ((radius n : ℂ) • z)‖ₑ ^ 2) atTop := by
    refine setLIntegral_congr_fun measurableSet_bidisc fun z hz ↦ ?_
    have h : Tendsto (fun n ↦ ‖f ((radius n : ℂ) • z)‖ₑ) atTop (𝓝 ‖f z‖ₑ) :=
      (continuous_eNorm.tendsto _).comp (tendsto_dilate hf hz)
    exact (ENNReal.Tendsto.pow (n := 2) h).liminf_eq.symm
  rw [he]
  exact (hF.trans ((liminf_le_liminf (.of_forall hn)).trans_eq hlim.liminf_eq)).trans_lt hMfin

/-- `u - Π u` is orthogonal to every pluriharmonic function `f + ḡ` of `L²(D²)`, where `f` and `g`
are only assumed holomorphic. -/
theorem pluriharmonicPart_orthogonal {u f g : ℂ × ℂ → ℂ}
    (hu : MemLp u 2 (volume.restrict ZB.bidisc)) (hf : DifferentiableOn ℂ f ZB.bidisc)
    (hg : DifferentiableOn ℂ g ZB.bidisc)
    (hfg : MemLp (fun z ↦ f z + conj (g z)) 2 (volume.restrict ZB.bidisc)) :
    ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (f z + conj (g z)) =
      0 := by
  set f₀ : ℂ × ℂ → ℂ := fun z ↦ f z + conj (g 0) with hf₀
  set g₀ : ℂ × ℂ → ℂ := fun z ↦ g z - g 0 with hg₀
  have hfd : DifferentiableOn ℂ f₀ bidisc := hf.add_const _
  have hgd : DifferentiableOn ℂ g₀ bidisc := hg.sub_const _
  have he : (fun z ↦ f₀ z + conj (g₀ z)) = fun z ↦ f z + conj (g z) := by
    funext z
    simp only [hf₀, hg₀, map_sub]
    ring
  have h0 : f₀ 0 * g₀ 0 = 0 := by simp [hg₀]
  have hf2 : MemLp f₀ 2 μ₂ := memLp_of_add_conj hfd hgd h0 (by rw [he]; exact hfg)
  have hg2 : MemLp g₀ 2 μ₂ := by
    have h : MemLp (fun z ↦ conj (g₀ z)) 2 μ₂ :=
      (hfg.sub hf2).ae_eq (.of_forall fun z ↦ by
        have := congrFun he z
        simp only [Pi.sub_apply] at this ⊢
        rw [← this]
        ring)
    have h' : MemLp (fun z ↦ conj (conj (g₀ z))) 2 μ₂ := h.star
    simpa only [Complex.conj_conj] using h'
  obtain ⟨p, q, -, -, hp, hq, hsum⟩ := exists_pluriharmonicPart_eq hu
  have hd : MemLp (fun z ↦ u z - pluriharmonicPart u z) 2 μ₂ := by
    have hq' : MemLp (fun z ↦ conj (q z)) 2 μ₂ := hq.star
    refine (hu.sub (hp.add hq')).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_bidisc] with z hz
    simp only [Pi.sub_apply, Pi.add_apply, hsum z hz]
  have i1 : Integrable (fun z ↦ (u z - pluriharmonicPart u z) * conj (f₀ z)) μ₂ :=
    MemLp.integrable_mul (p := 2) (q := 2) hd hf2.star
  have i2 : Integrable (fun z ↦ (u z - pluriharmonicPart u z) * g₀ z) μ₂ :=
    hd.integrable_mul hg2
  have e : ∀ z, (u z - pluriharmonicPart u z) * conj (f z + conj (g z)) =
      (u z - pluriharmonicPart u z) * conj (f₀ z) +
        (u z - pluriharmonicPart u z) * g₀ z := by
    intro z
    rw [← congrFun he z, map_add, Complex.conj_conj, mul_add]
  simp only [e]
  rw [integral_add i1 i2, integral_sub_pluriharmonicPart_mul_conj hu hfd hf2,
    integral_sub_pluriharmonicPart_mul hu hgd hg2, add_zero]

end Tesi.Andersson
