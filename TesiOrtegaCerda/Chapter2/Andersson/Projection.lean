/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Formula

/-!
# The Bergman projection of the bidisc

`B = B₁B₂`: it is bounded on `L²(D²)` (Schur test of the vendored library) and self-adjoint, and
`B w = w`, `B w̄ = conj (w 0)` for `w` holomorphic and integrable (dilate `w`). Used in
`Andersson/Orthogonal.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

/-- Lebesgue measure on the bidisc. -/
local notation "μ₂" => volume.restrict (bidisc : Set (ℂ × ℂ))

/-- The Bergman kernel of the bidisc. -/
def bKer₂ (ζ z : ℂ × ℂ) : ℂ := bKer ζ.1 z.1 * bKer ζ.2 z.2

/-- The Bergman projection `B = B₁B₂` of the bidisc. -/
def bergman (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := ∫ ζ in (bidisc : Set (ℂ × ℂ)), bKer₂ ζ z * u ζ

/-- The same integral with absolute values. -/
def absBergman (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ in (bidisc : Set (ℂ × ℂ)), ‖bKer₂ ζ z‖ₑ * ‖u ζ‖ₑ

instance : IsFiniteMeasure μ₂ := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  exact (measure_mono bidisc_subset_cbidisc).trans_lt
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).measure_lt_top

lemma measurable_bKer₂ : Measurable fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ bKer₂ p.1 p.2 := by
  unfold bKer₂ bKer
  fun_prop

lemma conj_bKer (ζ z : ℂ) : conj (bKer ζ z) = bKer z ζ := by
  simp only [bKer, map_div₀, map_one, map_mul, map_pow, map_sub, Complex.conj_conj, conj_ofReal]
  rw [mul_comm ζ]

lemma conj_bKer₂ (ζ z : ℂ × ℂ) : conj (bKer₂ ζ z) = bKer₂ z ζ := by
  unfold bKer₂
  rw [map_mul, conj_bKer, conj_bKer]

lemma continuousOn_bKer₂ {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    ContinuousOn (fun ζ ↦ bKer₂ ζ z) cbidisc :=
  ((continuousOn_bKer (mem_bidisc.1 hz).1).comp continuousOn_fst
    fun x (h : x ∈ cbidisc) ↦ (mem_prod.1 h).1).mul
    ((continuousOn_bKer (mem_bidisc.1 hz).2).comp continuousOn_snd
    fun x (h : x ∈ cbidisc) ↦ (mem_prod.1 h).2)

lemma exists_norm_bKer₂_le {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    ∃ C, ∀ ζ ∈ (bidisc : Set (ℂ × ℂ)), ‖bKer₂ ζ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn (continuousOn_bKer₂ hz)
  exact ⟨C, fun ζ hζ ↦ hC ζ (bidisc_subset_cbidisc hζ)⟩

lemma integrable_bKer₂_mul {u : ℂ × ℂ → ℂ} (hu : Integrable u μ₂) {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    Integrable (fun ζ ↦ bKer₂ ζ z * u ζ) μ₂ := by
  obtain ⟨C, hC⟩ := exists_norm_bKer₂_le hz
  refine hu.bdd_mul (c := C)
    (((continuousOn_bKer₂ hz).mono bidisc_subset_cbidisc).aestronglyMeasurable
      measurableSet_bidisc) ?_
  filter_upwards [ae_restrict_mem measurableSet_bidisc] with ζ hζ
  exact hC ζ hζ

/-! ## `B` is bounded on `L²` -/

lemma enorm_bKer_le_pKer (ζ z : ℂ) : ‖bKer ζ z‖ₑ ≤ pKer ζ z := by
  unfold pKer
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  unfold bKer
  rw [norm_div, norm_one, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    mul_comm, ← div_div]
  exact div_le_self (by positivity) hpi

lemma lintegral_absBergman_sq_lt_top_of_measurable {u : ℂ × ℂ → ℂ} (hu : Measurable u)
    (hfin : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ (2 : ℝ) < ⊤) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), absBergman u z ^ (2 : ℝ) < ⊤ := by
  obtain ⟨C, hC⟩ := lintegral_pKer_rpow_le (p := 2) one_lt_two
  set T : (ℂ → ℝ≥0∞) → ℂ → ℝ≥0∞ := fun g x ↦ ∫⁻ w in disc, pKer w x * g w
  set H : ℂ × ℂ → ℝ≥0∞ := fun x ↦ T (fun b ↦ ‖u (x.1, b)‖ₑ) x.2 with hH
  have hHm : Measurable H := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : (ℂ × ℂ) × ℂ ↦ pKer p.2 p.1.2 * ‖u (p.1.1, p.2)‖ₑ) ?_
    exact (measurable_pKer.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      (hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).eNorm
  have h1 : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), H z ^ (2 : ℝ) ≤
      C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ (2 : ℝ) := by
    rw [restrict_bidisc]
    exact lintegral_rpow_prod_snd_le (T := T) (G := fun z ↦ ‖u z‖ₑ) hC hu.eNorm.aemeasurable
  have h2 : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), T (fun a ↦ H (a, z.2)) z.1 ^ (2 : ℝ) ≤
      C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), H z ^ (2 : ℝ) := by
    rw [restrict_bidisc]
    exact lintegral_rpow_prod_fst_le (T := T) (G := H) hC hHm.aemeasurable
  have h3 : ∀ z, absBergman u z ≤ T (fun a ↦ H (a, z.2)) z.1 := by
    intro z
    unfold absBergman
    rw [restrict_bidisc]
    refine (lintegral_prod_le _).trans (lintegral_mono fun a ↦ ?_)
    simp only [hH, T]
    rw [← lintegral_const_mul' _ _ (by simp [pKer])]
    refine lintegral_mono fun b ↦ ?_
    simp only [bKer₂, eNorm_mul]
    rw [mul_assoc]
    exact mul_le_mul' (enorm_bKer_le_pKer _ _) (mul_le_mul' (enorm_bKer_le_pKer _ _) le_rfl)
  refine (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (h3 z) zero_le_two).trans_lt ?_
  refine h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (h1.trans_lt ?_))
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin

lemma lintegral_sq_lt_top {u : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ (2 : ℝ) < ⊤ := by
  simpa using (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable).1 hu

lemma lintegral_absBergman_sq_lt_top {u : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), absBergman u z ^ (2 : ℝ) < ⊤ := by
  set v := hu.aestronglyMeasurable.mk u
  have he : u =ᵐ[μ₂] v := hu.aestronglyMeasurable.ae_eq_mk
  have h := lintegral_absBergman_sq_lt_top_of_measurable (u := v)
    hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable (lintegral_sq_lt_top (hu.ae_eq he))
  have hA : absBergman u = absBergman v := by
    funext z
    exact lintegral_congr_ae (he.mono fun ζ h ↦ by simp only [h])
  rw [hA]
  exact h

lemma aestronglyMeasurable_bergman {u : ℂ × ℂ → ℂ} (hu : AEStronglyMeasurable u μ₂) :
    AEStronglyMeasurable (bergman u) μ₂ := by
  have h : AEStronglyMeasurable (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ bKer₂ p.2 p.1 * u p.2)
      ((μ₂).prod μ₂) :=
    (measurable_bKer₂.comp measurable_swap).aestronglyMeasurable.mul hu.comp_snd
  exact h.integral_prod_right'

lemma memLp_bergman {u : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂) : MemLp (bergman u) 2 μ₂ := by
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (aestronglyMeasurable_bergman hu.aestronglyMeasurable)).2 ?_
  refine (lintegral_mono fun z ↦ ?_).trans_lt (lintegral_absBergman_sq_lt_top hu)
  rw [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ zero_le_two
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun ζ ↦ eNorm_mul _ _

/-- `B` is self-adjoint. -/
lemma integral_bergman_mul_conj {u w : ℂ × ℂ → ℂ} (hu : MemLp u 2 μ₂) (hw : MemLp w 2 μ₂) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), bergman u z * conj (w z) =
      ∫ ζ in (bidisc : Set (ℂ × ℂ)), u ζ * conj (bergman w ζ) := by
  have hcw : AEStronglyMeasurable (fun z ↦ conj (w z)) μ₂ :=
    continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (Function.uncurry fun z ζ ↦ bKer₂ ζ z * u ζ * conj (w z)) ((μ₂).prod μ₂) :=
    ((measurable_bKer₂.comp measurable_swap).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.comp_snd).mul
      hcw.comp_fst
  have hint : Integrable (Function.uncurry fun z ζ ↦ bKer₂ ζ z * u ζ * conj (w z))
      ((μ₂).prod μ₂) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have h1 : ∀ z, ∫⁻ ζ in (bidisc : Set (ℂ × ℂ)), ‖bKer₂ ζ z * u ζ * conj (w z)‖ₑ =
        ‖w z‖ₑ * absBergman u z := by
      intro z
      unfold absBergman
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun ζ ↦ ?_
      rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj, mul_comm]
    simp only [Function.uncurry, h1]
    have hA : AEMeasurable (absBergman u) μ₂ := by
      have h : AEMeasurable (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ ‖bKer₂ p.2 p.1‖ₑ * ‖u p.2‖ₑ)
          ((μ₂).prod μ₂) :=
        (measurable_bKer₂.comp measurable_swap).eNorm.aemeasurable.mul
          hu.aestronglyMeasurable.comp_snd.eNorm
      exact h.lintegral_prod_right'
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ₂ Real.HolderConjugate.two_two
      hw.aestronglyMeasurable.eNorm hA).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top hw).ne
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_absBergman_sq_lt_top hu).ne
  have h2 : ∀ z, bergman u z * conj (w z) =
      ∫ ζ in (bidisc : Set (ℂ × ℂ)), bKer₂ ζ z * u ζ * conj (w z) :=
    fun z ↦ (integral_mul_const _ _).symm
  simp only [h2]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [bergman]
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [map_mul, conj_bKer₂]
  ring

/-! ## `B` reproduces holomorphic functions -/

/-- `B v = v` in one variable, for `v` holomorphic near the closed disc. -/
lemma integral_bKer_mul_of_holomorphic {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hv : DifferentiableOn ℂ v (ball 0 R)) {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, bKer ζ z * v ζ = v z := by
  have hv1 : ContDiffOn ℝ 1 v (ball 0 R) :=
    (hv.contDiffOn (n := 1) isOpen_ball).restrict_scalars ℝ
  have h := integral_sKer_dzbar hR hv1 hz
  have h0 : ∫ ζ in disc, sKer ζ z * dzbar₁ v ζ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
    have hd := (hv.differentiableAt (isOpen_ball.mem_nhds (disc_subset_ball hR hζ))).hasDerivAt
    rw [(HasWirtAt.of_hasDerivAt hd).dzbar_eq, mul_zero]
  rw [h0] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- The mean value property against the conjugate kernel: `∫ b̄(ζ, z) v(ζ) = v 0`. -/
lemma integral_conj_bKer_mul_of_holomorphic {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hv : DifferentiableOn ℂ v (ball 0 R)) {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, conj (bKer ζ z) * v ζ = v 0 := by
  have hz' : conj z ∈ disc := by
    rw [mem_disc, Complex.norm_conj]
    exact mem_disc.1 hz
  obtain ⟨R', hR', hRR, hq⟩ := exists_radius hR hz'
  have hq' : ∀ ζ ∈ ball (0 : ℂ) R', 1 - ζ * conj z ≠ 0 := by
    intro ζ hζ h
    refine hq (conj ζ) ?_ (by rw [Complex.conj_conj]; exact h)
    rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  set f : ℂ → ℂ := fun ζ ↦ ((1 - ζ * conj z) ^ 2)⁻¹ * v ζ with hf
  have hfd : DifferentiableOn ℂ f (ball 0 R') :=
    (((differentiableOn_const 1).sub (differentiableOn_id.mul_const _)).pow 2 |>.inv
      fun ζ hζ ↦ pow_ne_zero _ (hq' ζ hζ)).mul (hv.mono (ball_subset_ball hRR))
  have h0 : (0 : ℂ) ∈ disc := by simp [mem_disc]
  have h := integral_bKer_mul_of_holomorphic hR' hfd h0
  have hf0 : f 0 = v 0 := by simp [hf]
  rw [hf0] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_disc fun ζ _ ↦ ?_
  have h1 : bKer ζ 0 = 1 / Real.pi := by simp [bKer]
  have h2 : conj (bKer ζ z) = ((1 - ζ * conj z) ^ 2)⁻¹ / Real.pi := by
    rw [conj_bKer]
    unfold bKer
    rw [one_div, mul_inv, mul_comm ζ, div_eq_mul_inv, mul_comm]
  simp only [h1, h2, hf]
  ring

/-- The dilations of a holomorphic function of the bidisc are holomorphic near its closure. -/
lemma differentiableOn_dilate {w : ℂ × ℂ → ℂ} (hw : DifferentiableOn ℂ w bidisc) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    1 < r⁻¹ ∧ DifferentiableOn ℂ (fun ζ ↦ w ((r : ℂ) • ζ)) (ball 0 r⁻¹) := by
  refine ⟨(one_lt_inv₀ hr0).2 hr1, hw.comp (differentiable_id.const_smul (r : ℂ)).differentiableOn
    fun ζ hζ ↦ ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hζ
  have h : ∀ x : ℂ, ‖x‖ < r⁻¹ → (r : ℂ) * x ∈ disc := by
    intro x hx
    rw [mem_disc, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    have := mul_lt_mul_of_pos_left hx hr0
    rwa [mul_inv_cancel₀ hr0.ne'] at this
  exact mem_bidisc.2 ⟨h _ hζ.1, h _ hζ.2⟩

/-- `B w = w` and `B w̄ = conj (w 0)` for `w` holomorphic near the closed bidisc. -/
lemma bergman_of_holomorphic_nhds {w : ℂ × ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hw : DifferentiableOn ℂ w (ball 0 R)) {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    bergman w z = w z ∧ bergman (fun ζ ↦ conj (w ζ)) z = conj (w 0) := by
  obtain ⟨hz1, hz2⟩ := mem_bidisc.1 hz
  have hc : ContinuousOn w cbidisc := hw.continuousOn.mono (cbidisc_subset_ball hR)
  have hs : ∀ a ∈ disc, DifferentiableOn ℂ (fun b ↦ w (a, b)) (ball 0 R) := by
    intro a ha
    refine hw.comp ((differentiableOn_const a).prodMk differentiableOn_id) fun b hb ↦ ?_
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((mem_disc.1 ha).trans hR) (mem_ball_zero_iff.1 hb)
  have hf : ∀ b ∈ disc, DifferentiableOn ℂ (fun a ↦ w (a, b)) (ball 0 R) := by
    intro b hb
    refine hw.comp (differentiableOn_id.prodMk (differentiableOn_const b)) fun a ha ↦ ?_
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.1 ha) ((mem_disc.1 hb).trans hR)
  have h0 : (0 : ℂ) ∈ disc := by simp [mem_disc]
  constructor
  · unfold bergman bKer₂
    rw [integral_tensor_snd (k₁ := fun a ↦ bKer a z.1) (k₂ := fun b ↦ bKer b z.2)
      (integrableOn_bK hz1) (integrableOn_bK hz2) hc]
    rw [← integral_bKer_mul_of_holomorphic hR (hf z.2 hz2) hz1]
    refine setIntegral_congr_fun measurableSet_disc fun a ha ↦ ?_
    simp only [integral_bKer_mul_of_holomorphic hR (hs a ha) hz2]
  · have h : ∫ ζ in (bidisc : Set (ℂ × ℂ)), conj (bKer₂ ζ z) * w ζ = w 0 := by
      unfold bKer₂
      simp only [map_mul]
      rw [integral_tensor_snd (k₁ := fun a ↦ conj (bKer a z.1))
        (k₂ := fun b ↦ conj (bKer b z.2)) (integrableOn_bcK hz1) (integrableOn_bcK hz2) hc]
      rw [Prod.zero_eq_mk, ← integral_conj_bKer_mul_of_holomorphic hR (hf 0 h0) hz1]
      refine setIntegral_congr_fun measurableSet_disc fun a ha ↦ ?_
      simp only [integral_conj_bKer_mul_of_holomorphic hR (hs a ha) hz2]
    rw [← h, ← integral_conj]
    unfold bergman
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [map_mul, Complex.conj_conj]

/-- The radii `1 - 1 / (n + 2)`. -/
def radius (n : ℕ) : ℝ := 1 - 1 / (n + 2)

lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  rw [sub_pos, div_lt_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

lemma radius_lt_one (n : ℕ) : radius n < 1 := by
  unfold radius
  exact sub_lt_self _ (by positivity)

lemma tendsto_radius : Tendsto (fun n ↦ (radius n : ℂ)) atTop (𝓝 1) := by
  have h : Tendsto radius atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_zero] at h2
  exact (continuous_ofReal.tendsto 1).comp h

lemma finrank_prod_complex : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- Change of variables `η = r ζ` in an integral over the bidisc. -/
lemma integral_dilate {r : ℝ} (hr0 : 0 < r) (F G : ℂ × ℂ → ℂ) :
    ∫ ζ in (bidisc : Set (ℂ × ℂ)), G ζ * F ((r : ℂ) • ζ) =
      ((r ^ 4)⁻¹ : ℝ) • ∫ η, (bidisc : Set (ℂ × ℂ)).indicator G ((r : ℂ)⁻¹ • η) * F η := by
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  set h : ℂ × ℂ → ℂ := fun η ↦ (bidisc : Set (ℂ × ℂ)).indicator G ((r : ℂ)⁻¹ • η) * F η with hh
  have e : ∀ ζ, (bidisc : Set (ℂ × ℂ)).indicator (fun ζ ↦ G ζ * F ((r : ℂ) • ζ)) ζ =
      h (r • ζ) := by
    intro ζ
    simp only [hh, ← Complex.coe_smul, inv_smul_smul₀ hr]
    by_cases hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))
    · rw [indicator_of_mem hζ, indicator_of_mem hζ]
    · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, zero_mul]
  rw [← integral_indicator measurableSet_bidisc]
  simp only [e]
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Measure.integral_comp_smul, finrank_prod_complex, abs_of_pos (by positivity)]

lemma smul_mem_bidisc_of_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {η : ℂ × ℂ}
    (h : (r : ℂ)⁻¹ • η ∈ bidisc) : η ∈ bidisc := by
  have key : ∀ x : ℂ, (r : ℂ)⁻¹ * x ∈ disc → x ∈ disc := by
    intro x hx
    rw [mem_disc, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le,
      inv_mul_lt_iff₀ hr0, mul_one] at hx
    exact mem_disc.2 (hx.trans_le hr1)
  exact mem_bidisc.2 ⟨key _ (mem_bidisc.1 h).1, key _ (mem_bidisc.1 h).2⟩

/-- `∫ K(ζ) w(r ζ) → ∫ K(ζ) w(ζ)` for a bounded continuous `K` and an integrable `w`. -/
lemma tendsto_integral_mul_dilate {K w : ℂ × ℂ → ℂ} {C : ℝ} (hKm : Measurable K)
    (hKc : ContinuousOn K bidisc) (hK : ∀ ζ ∈ bidisc, ‖K ζ‖ ≤ C) (hw : Integrable w μ₂) :
    Tendsto (fun n ↦ ∫ ζ in (bidisc : Set (ℂ × ℂ)), K ζ * w ((radius n : ℂ) • ζ)) atTop
      (𝓝 (∫ ζ in (bidisc : Set (ℂ × ℂ)), K ζ * w ζ)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hK 0 (by simp [mem_bidisc, mem_disc]))
  set W := (bidisc : Set (ℂ × ℂ)).indicator w with hW
  have hWi : Integrable W := (integrable_indicator_iff measurableSet_bidisc).2 hw
  set g : ℕ → ℂ × ℂ → ℂ := fun n η ↦
    (bidisc : Set (ℂ × ℂ)).indicator K (((radius n : ℂ))⁻¹ • η) * W η with hg
  have hlim : Tendsto (fun n ↦ ∫ η, g n η) atTop
      (𝓝 (∫ η, (bidisc : Set (ℂ × ℂ)).indicator (fun ζ ↦ K ζ * w ζ) η)) := by
    refine tendsto_integral_of_dominated_convergence (fun η ↦ C * ‖W η‖) (fun n ↦ ?_)
      (hWi.norm.const_mul C) (fun n ↦ .of_forall fun η ↦ ?_) (.of_forall fun η ↦ ?_)
    · exact (((hKm.indicator measurableSet_bidisc).comp
        (measurable_const_smul _)).aestronglyMeasurable).mul hWi.aestronglyMeasurable
    · rw [hg, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_indicator_eq_indicator_norm _ _).trans_le ?_
      exact indicator_apply_le' (hK _) fun _ ↦ hC
    · by_cases hη : η ∈ (bidisc : Set (ℂ × ℂ))
      swap
      · have h0 : W η = 0 := indicator_of_notMem hη _
        simp only [hg, h0, mul_zero, indicator_of_notMem hη]
        exact tendsto_const_nhds
      have hr : Tendsto (fun n ↦ ((radius n : ℂ))⁻¹ • η) atTop (𝓝 η) := by
        have h := (tendsto_radius.inv₀ one_ne_zero).smul_const η
        rwa [inv_one, one_smul] at h
      have hcont : ContinuousAt ((bidisc : Set (ℂ × ℂ)).indicator K) η := by
        refine (hKc.continuousAt (isOpen_bidisc.mem_nhds hη)).congr ?_
        filter_upwards [isOpen_bidisc.mem_nhds hη] with x hx
        rw [indicator_of_mem hx]
      have h := (hcont.tendsto.comp hr).mul_const (W η)
      rw [indicator_of_mem hη, hW, indicator_of_mem hη] at h
      rw [indicator_of_mem hη]
      simpa only [hg, hW, indicator_of_mem hη, Function.comp_def] using h
  rw [integral_indicator measurableSet_bidisc] at hlim
  have hr : Tendsto (fun n ↦ ((radius n ^ 4)⁻¹ : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto radius atTop (𝓝 1) := by
      simpa only [Function.comp_def, ofReal_re, one_re] using
        (continuous_re.tendsto 1).comp tendsto_radius
    simpa using (h.pow 4).inv₀ (by norm_num)
  have h := hr.smul hlim
  rw [one_smul] at h
  refine h.congr fun n ↦ ?_
  rw [integral_dilate (radius_pos n)]
  congr 1
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  by_cases hη : (radius n : ℂ)⁻¹ • η ∈ (bidisc : Set (ℂ × ℂ))
  · have h' := smul_mem_bidisc_of_inv (radius_pos n) (radius_lt_one n).le hη
    simp only [hg, hW, indicator_of_mem h']
  · simp only [hg, indicator_of_notMem hη, zero_mul]

lemma tendsto_dilate {w : ℂ × ℂ → ℂ} (hw : DifferentiableOn ℂ w bidisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : Tendsto (fun n ↦ w ((radius n : ℂ) • z)) atTop (𝓝 (w z)) := by
  have h := tendsto_radius.smul_const z
  rw [one_smul] at h
  exact (hw.continuousOn.continuousAt (isOpen_bidisc.mem_nhds hz)).tendsto.comp h

/-- `B w = w` and `B w̄ = conj (w 0)` for `w` holomorphic and integrable on the bidisc. -/
theorem bergman_of_holomorphic {w : ℂ × ℂ → ℂ} (hw : DifferentiableOn ℂ w bidisc)
    (hwi : Integrable w μ₂) {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    bergman w z = w z ∧ bergman (fun ζ ↦ conj (w ζ)) z = conj (w 0) := by
  obtain ⟨C, hC⟩ := exists_norm_bKer₂_le hz
  have hm : Measurable fun ζ ↦ bKer₂ ζ z := by
    unfold bKer₂ bKer
    fun_prop
  have hn : ∀ n : ℕ, bergman (fun ζ ↦ w ((radius n : ℂ) • ζ)) z = w ((radius n : ℂ) • z) ∧
      bergman (fun ζ ↦ conj (w ((radius n : ℂ) • ζ))) z = conj (w 0) := by
    intro n
    obtain ⟨h1, h2⟩ := differentiableOn_dilate hw (radius_pos n) (radius_lt_one n)
    simpa only [smul_zero] using bergman_of_holomorphic_nhds h1 h2 hz
  constructor
  · have h : Tendsto (fun n ↦ bergman (fun ζ ↦ w ((radius n : ℂ) • ζ)) z) atTop
        (𝓝 (bergman w z)) :=
      tendsto_integral_mul_dilate (K := fun ζ ↦ bKer₂ ζ z) (C := C) hm
        ((continuousOn_bKer₂ hz).mono bidisc_subset_cbidisc) hC hwi
    exact tendsto_nhds_unique h ((tendsto_dilate hw hz).congr fun n ↦ (hn n).1.symm)
  · have h := tendsto_integral_mul_dilate (K := fun ζ ↦ conj (bKer₂ ζ z)) (C := C)
      (continuous_conj.measurable.comp hm)
      (continuous_conj.comp_continuousOn ((continuousOn_bKer₂ hz).mono bidisc_subset_cbidisc))
      (fun ζ hζ ↦ by rw [Complex.norm_conj]; exact hC ζ hζ) hwi
    have e : ∀ v : ℂ × ℂ → ℂ, ∫ ζ in (bidisc : Set (ℂ × ℂ)), conj (bKer₂ ζ z) * v ζ =
        conj (bergman (fun ζ ↦ conj (v ζ)) z) := by
      intro v
      unfold bergman
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      simp only [map_mul, Complex.conj_conj]
    simp only [e] at h
    have h' := tendsto_nhds_unique (h.congr fun n ↦ by rw [(hn n).2, Complex.conj_conj])
      tendsto_const_nhds
    rw [← h', Complex.conj_conj]

end Tesi.Andersson
