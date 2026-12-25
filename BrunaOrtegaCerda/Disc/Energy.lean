/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Biharmonic
import BrunaOrtegaCerda.Disc.Theorem42

/-!
# The finite energy interpretation for `p = 2` (M13, §4.2, p. 584)

See `blueprint/M13_Section42.md`, §5.

* `energy_identity`: if `Δu = μ` has an `L²(𝔻)` solution, then `∬ G dμ dμ < ∞` and
  `∫_𝔻 𝕂[μ]² dA = ∬ H dμ dμ = ∬ G dμ dμ` (truncation, Fatou, and the pairing
  `∫ K(·, η) u = ∫ G(η, ·) dμ` of `Disc/Biharmonic.lean`); `energy_identity_lintegral`: the same
  identity in `[0, ∞]` under `∫_𝔻 (1 − |ζ|²)² dμ < ∞` only.
* `l2_criterion`: `Δu = μ` has an `L²(𝔻)` solution iff
  `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞`.
* `l2_criterion_localMaximal`: this is equivalent to `μ*_λ ∈ L²(𝔻)`, `0 < λ < 1`.

## Implementation notes

* New helpers: `lintegral_enorm_sq_eq`, `memLp_two_iff_lintegral`, `eLpNorm_two_le_of_lintegral`
  (`L²` ↔ `lintegral`), `integral_integral_discKernel_swap` (Fubini for `K`),
  `integral_integral_green_eq` (Bochner ↔ `toReal` of the double `lintegral`),
  `lintegral_double_eq_iSup` (exhaustion by closed balls), `triIndic` and its lemmas for
  `l2_criterion_localMaximal`.
* `energy_identity` follows the blueprint (pairing inequality `setIntegral_green_le`, then monotone
  convergence); `setIntegral_green_le` uses `disc_decomposition` and `harmonicProj_bounded`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- `∫⁻ ‖f‖ₑ² = ‖f‖₂²`. -/
theorem lintegral_enorm_sq_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- `f ∈ L²` iff `∫⁻ ‖f‖ₑ² < ∞`. -/
theorem memLp_two_iff_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) : MemLp f 2 ν ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ∞ := by
  have e := lintegral_enorm_sq_eq hf
  rw [e, memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  constructor
  · intro h
    exact ENNReal.pow_lt_top h
  · intro h
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc] at h
    simp at h

/-- `‖f‖₂ ≤ √M` when `∫⁻ ‖f‖ₑ² ≤ M`. -/
theorem eLpNorm_two_le_of_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f ν) {M : ℝ}
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal M) : eLpNorm f 2 ν ≤ ENNReal.ofReal √M := by
  rw [lintegral_enorm_sq_eq hf] at h
  rcases le_or_gt 0 M with hM | hM
  · rw [← Real.sq_sqrt hM, ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at h
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
  · rw [ENNReal.ofReal_of_nonpos hM.le, nonpos_iff_eq_zero] at h
    have : eLpNorm f 2 ν = 0 := by simpa using h
    rw [this]
    exact bot_le

/-- `‖K(·, ζ)‖_{L²(𝔻)}` is bounded uniformly in `ζ ∈ 𝔻`. -/
theorem exists_eLpNorm_discKernel_le :
    ∃ C : ℝ, ∀ ζ ∈ disc,
      eLpNorm (fun z ↦ discKernel z ζ) 2 (volume.restrict disc) ≤ ENNReal.ofReal C := by
  set c : ℝ := 16 / Real.pi with hc
  set a : ℝ := 1 + Real.log 2
  set c₁ : ℝ := 2 * c ^ 2 * a ^ 2 with hc₁
  set c₂ : ℝ := 8 * c ^ 2 with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  -- pointwise bound
  have hpt : ∀ z ∈ disc, ∀ ζ ∈ disc, discKernel z ζ ^ 2 ≤ c₁ + c₂ * ‖z - ζ‖⁻¹ := by
    intro z hz ζ hζ
    have h1 := abs_discKernel_le_log hz hζ
    have h2 : discKernel z ζ ^ 2 ≤ (c * (a + |Real.log ‖z - ζ‖|)) ^ 2 := by
      rw [← sq_abs (discKernel z ζ)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have : 1 + Real.log 2 + |Real.log ‖z - ζ‖| = a + |Real.log ‖z - ζ‖| := rfl
      rw [hc, ← this]; exact h1
    refine h2.trans ?_
    rcases eq_or_ne z ζ with hzζ | hzζ
    · subst hzζ
      simp only [sub_self, norm_zero, Real.log_zero, abs_zero, add_zero, inv_zero, mul_zero]
      nlinarith [sq_nonneg (c * a)]
    · have hr : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hzζ)
      have hr2 : ‖z - ζ‖ ≤ 2 := by
        have h1 := OC.norm_lt_one_of_mem_disc hz
        have h2 := OC.norm_lt_one_of_mem_disc hζ
        have := norm_sub_le z ζ
        linarith
      have hlog := sq_log_le_four_div hr hr2
      have e : (c * (a + |Real.log ‖z - ζ‖|)) ^ 2 =
          c ^ 2 * (a + |Real.log ‖z - ζ‖|) ^ 2 := by ring
      rw [e]
      have h3 : (a + |Real.log ‖z - ζ‖|) ^ 2 ≤ 2 * (a ^ 2 + Real.log ‖z - ζ‖ ^ 2) := by
        nlinarith [sq_abs (Real.log ‖z - ζ‖), sq_nonneg (a - |Real.log ‖z - ζ‖|)]
      calc c ^ 2 * (a + |Real.log ‖z - ζ‖|) ^ 2
          ≤ c ^ 2 * (2 * (a ^ 2 + 4 / ‖z - ζ‖)) :=
            mul_le_mul_of_nonneg_left (h3.trans (by linarith)) (sq_nonneg _)
        _ = c₁ + c₂ * ‖z - ζ‖⁻¹ := by simp only [hc₁, hc₂]; field_simp; ring
  refine ⟨√(4 * Real.pi * c₁ + 4 * Real.pi * c₂), fun ζ hζ ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun z ↦ discKernel z ζ) (volume.restrict disc) :=
    (measurable_discKernel.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine eLpNorm_two_le_of_lintegral hmeas ?_
  obtain ⟨hi, hI⟩ := integrableOn_ball_const_add_inv ζ (s := 2) two_pos c₁ c₂
  have hball : disc ⊆ ball ζ 2 := by
    intro z hz
    rw [mem_ball_iff_norm]
    have h1 := OC.norm_lt_one_of_mem_disc hz
    have h2 := OC.norm_lt_one_of_mem_disc hζ
    have := norm_sub_le z ζ
    linarith
  calc ∫⁻ z in disc, ‖discKernel z ζ‖ₑ ^ 2
      ≤ ∫⁻ z in disc, ENNReal.ofReal (c₁ + c₂ * ‖z - ζ‖⁻¹) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        exact ENNReal.ofReal_le_ofReal (hpt z hz ζ hζ)
    _ ≤ ∫⁻ z in ball ζ 2, ENNReal.ofReal (c₁ + c₂ * ‖z - ζ‖⁻¹) := lintegral_mono_set hball
    _ = ENNReal.ofReal (∫ z in ball ζ 2, (c₁ + c₂ * ‖z - ζ‖⁻¹)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall fun z ↦
            add_nonneg hc₁0 (mul_nonneg hc₂0 (by positivity)))]
    _ = ENNReal.ofReal (4 * Real.pi * c₁ + 4 * Real.pi * c₂) := by
        rw [hI]; congr 1; ring

theorem closedBall_subset_disc {r : ℝ} (hr : r < 1) : closedBall (0 : ℂ) r ⊆ disc := fun w hw ↦ by
  rw [mem_closedBall_zero_iff] at hw
  rw [mem_ball_zero_iff]; linarith

theorem measure_closedBall_lt_top {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    μ (closedBall (0 : ℂ) r) < ∞ :=
  hμ _ (isCompact_closedBall _ _) (closedBall_subset_disc hr)

/-- For a finite `μ` carried by `closedBall 0 r ⊆ 𝔻`:
`𝕂[μ] ∈ L²(𝔻)` with `‖𝕂[μ]‖₂ ≤ C μ(𝔻)` (Cauchy–Schwarz in `ζ`, Tonelli,
`exists_eLpNorm_discKernel_le`). -/
theorem memLp_discSolution_restrict_closedBall {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    MemLp (discSolution (μ.restrict (closedBall 0 r))) 2 (volume.restrict disc) := by
  have hfin : μ (closedBall (0 : ℂ) r) < ∞ := measure_closedBall_lt_top hμ hr
  set ν : Measure ℂ := μ.restrict (closedBall 0 r) with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hfin⟩
  have hν' : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞ := fun K hK hKd ↦
    (Measure.restrict_apply_le _ _).trans_lt (hμ K hK hKd)
  have hmeas := (stronglyMeasurable_discSolution hν').aestronglyMeasurable
    (μ := volume.restrict disc)
  rw [memLp_two_iff_lintegral hmeas]
  obtain ⟨C, hC⟩ := exists_eLpNorm_discKernel_le
  have hKm : Measurable (fun q : ℂ × ℂ ↦ ‖discKernel q.1 q.2‖ₑ ^ 2) :=
    (measurable_discKernel.eNorm).pow_const 2
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ z : ℂ, ‖discSolution ν z‖ₑ ^ 2 ≤
      ν disc * ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ^ 2 ∂ν := by
    intro z
    have h1 : ‖discSolution ν z‖ₑ ≤ ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂ν :=
      eNorm_integral_le_lintegral_eNorm _
    have h2 := rpow_setLIntegral_le (p := 2) one_le_two ν disc
      (g := fun ζ ↦ ‖discKernel z ζ‖ₑ)
      ((measurable_discKernel.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable)
    simp only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h2
    calc ‖discSolution ν z‖ₑ ^ 2 ≤ (∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂ν) ^ 2 :=
          pow_le_pow_left' h1 2
      _ ≤ _ := h2
  have hinner : ∀ ζ ∈ disc, ∫⁻ z in disc, ‖discKernel z ζ‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
    intro ζ hζ
    have hm : AEStronglyMeasurable (fun z ↦ discKernel z ζ) (volume.restrict disc) :=
      (measurable_discKernel.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [lintegral_enorm_sq_eq hm]
    exact pow_le_pow_left' (hC ζ hζ) 2
  calc ∫⁻ z in disc, ‖discSolution ν z‖ₑ ^ 2
      ≤ ∫⁻ z in disc, ν disc * ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ^ 2 ∂ν := lintegral_mono hpt
    _ = ν disc * ∫⁻ ζ in disc, ∫⁻ z in disc, ‖discKernel z ζ‖ₑ ^ 2 ∂volume ∂ν := by
        rw [lintegral_const_mul' _ _ (measure_lt_top ν disc).ne]
        congr 1
        exact lintegral_lintegral_swap (μ := volume.restrict disc) (ν := ν.restrict disc)
          (f := fun z ζ ↦ ‖discKernel z ζ‖ₑ ^ 2) hKm.aemeasurable
    _ ≤ ν disc * ∫⁻ ζ in disc, ENNReal.ofReal C ^ 2 ∂ν := by
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_ball hinner) _
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (measure_lt_top ν disc) (ENNReal.mul_lt_top
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _))

/-- The kernel is in `L²(ν × dA)` for a finite measure `ν` carried by `𝔻`. -/
theorem memLp_discKernel_prod {ν : Measure ℂ} [IsFiniteMeasure ν] (hνd : ν discᶜ = 0) :
    MemLp (fun q : ℂ × ℂ ↦ discKernel q.2 q.1) 2 (ν.prod (volume.restrict disc)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_discKernel_le
  have hm : Measurable (fun q : ℂ × ℂ ↦ discKernel q.2 q.1) :=
    by
      have h := measurable_discKernel.comp
        (measurable_snd.prodMk (measurable_fst (α := ℂ) (β := ℂ)))
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  rw [memLp_two_iff_lintegral hm.aestronglyMeasurable,
    lintegral_prod _ (hm.eNorm.pow_const 2).aemeasurable]
  have hae : ∀ᵐ η ∂ν, η ∈ disc := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνd] with η h using not_not.1 h
  calc ∫⁻ η, ∫⁻ z, ‖discKernel z η‖ₑ ^ 2 ∂(volume.restrict disc) ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal C ^ 2 ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with η hη
        have hm' : AEStronglyMeasurable (fun z ↦ discKernel z η) (volume.restrict disc) :=
          (measurable_discKernel.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        rw [lintegral_enorm_sq_eq hm']
        exact pow_le_pow_left' (hC η hη) 2
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _)

/-- Fubini: `∫_{η ∈ B} ∫_𝔻 K(z, η) v(z) dA dμ = ∫_𝔻 v 𝕂[μ|_B] dA`. -/
theorem integral_integral_discKernel_swap {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) {v : ℂ → ℝ}
    (hv : MemLp v 2 (volume.restrict disc)) :
    ∫ η in closedBall (0 : ℂ) r, (∫ z in disc, discKernel z η * v z) ∂μ =
      ∫ z in disc, v z * discSolution (μ.restrict (closedBall 0 r)) z := by
  set ν : Measure ℂ := μ.restrict (closedBall 0 r) with hν
  have : IsFiniteMeasure ν :=
    ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top hμ hr⟩
  have hBd := closedBall_subset_disc hr
  have hνd : ν discᶜ = 0 := by
    rw [hν, Measure.restrict_apply (measurableSet_ball.compl)]
    have : discᶜ ∩ closedBall (0 : ℂ) r = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ hw.1 (hBd hw.2)
    rw [this]; simp
  have hrest : ν.restrict disc = ν := Measure.restrict_eq_self_of_ae_mem (by
    have := measure_eq_zero_iff_ae_notMem.1 hνd
    filter_upwards [this] with w hw using not_not.1 hw)
  have hint : Integrable (Function.uncurry fun (η z : ℂ) ↦ discKernel z η * v z)
      (ν.prod (volume.restrict disc)) :=
    (memLp_discKernel_prod hνd).integrable_mul (hv.comp_snd ν)
  have := integral_integral_swap hint
  rw [hν] at this
  refine this.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [integral_mul_const, mul_comm]
  congr 1
  unfold discSolution
  rw [← hν, hrest]

/-- **Energy of a compactly supported piece**: for `μ_r = μ|_{|ζ| ≤ r}`, `r < 1`,
`𝕂[μ_r] ∈ L²(𝔻)` and `∫ 𝕂[μ_r]² = ∬ G dμ_r dμ_r`. -/
theorem energy_restrict_closedBall {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    MemLp (discSolution (μ.restrict (closedBall 0 r))) 2 (volume.restrict disc) ∧
      ∫ z in disc, discSolution (μ.restrict (closedBall 0 r)) z ^ 2 =
        ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ := by
  have hL2 := memLp_discSolution_restrict_closedBall hμ hr
  refine ⟨hL2, ?_⟩
  set ν : Measure ℂ := μ.restrict (closedBall 0 r) with hν
  have hfinν : ν univ < ∞ := by
    rw [hν, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top hμ hr
  have hν' : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞ := fun K hK hKd ↦
    (Measure.restrict_apply_le _ _).trans_lt (hμ K hK hKd)
  have hBd := closedBall_subset_disc hr
  have hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂ν < ∞ := by
    calc ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂ν ≤ ∫⁻ _ in disc, 1 ∂ν := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖ζ‖ ^ 2 ≤ 1 := by
            have := OC.norm_lt_one_of_mem_disc hζ
            nlinarith [norm_nonneg ζ]
          nlinarith [sq_nonneg ‖ζ‖]
      _ < ∞ := by
          rw [setLIntegral_const, one_mul]
          exact lt_of_le_of_lt (measure_mono (subset_univ _)) hfinν
  have hΔ := isWeakLaplacian_discSolution hfin
  -- pairing for `η ∈ B`
  have hpair : ∀ η ∈ closedBall (0 : ℂ) r,
      ∫ z in disc, discKernel z η * discSolution ν z =
        ∫ ζ in closedBall (0 : ℂ) r, biharmonicGreen η ζ ∂μ := by
    intro η hη
    have := (integral_discKernel_mul_eq_integral_green hν' hL2 hΔ (hBd hη)).2
    rw [this, hν, Measure.restrict_restrict measurableSet_ball, inter_eq_right.2 hBd]
  calc ∫ z in disc, discSolution ν z ^ 2
      = ∫ z in disc, discSolution ν z * discSolution ν z := by congr 1; ext z; ring
    _ = ∫ η in closedBall (0 : ℂ) r, (∫ z in disc, discKernel z η * discSolution ν z) ∂μ :=
        (integral_integral_discKernel_swap hμ hr hL2).symm
    _ = _ := setIntegral_congr_fun measurableSet_closedBall hpair

/-- `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞` forces `μ` to be finite on compact subsets of
`𝔻` (the integrand is `≥ (1 − r²)⁴/4` on `closedBall 0 r × closedBall 0 r`). -/
theorem measure_lt_top_of_energy {μ : Measure ℂ}
    (hA : ∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := by
  intro K hK hKd
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  set r : ℝ := ‖x‖
  have hr1 : r < 1 := OC.norm_lt_one_of_mem_disc (hKd hxK)
  have hKr : ∀ y ∈ K, ‖y‖ ≤ r := fun y hy ↦ hx hy
  set c : ℝ := (1 - r ^ 2) ^ 4 / 4 with hc
  have hr0 : 0 ≤ r := norm_nonneg _
  have hcpos : 0 < c := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  -- lower bound for the integrand on `K × K`
  have hlow : ∀ ζ ∈ K, ∀ η ∈ K, ENNReal.ofReal c ≤
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) := by
    intro ζ hζ η hη
    refine ENNReal.ofReal_le_ofReal ?_
    have hζ1 := hKr ζ hζ
    have hη1 := hKr η hη
    have hz0 := norm_nonneg ζ
    have hη0 := norm_nonneg η
    have hD : ‖1 - conj ζ * η‖ ^ 2 ≤ 4 := by
      have h1 : ‖1 - conj ζ * η‖ ≤ 2 := by
        calc ‖1 - conj ζ * η‖ ≤ ‖(1 : ℂ)‖ + ‖conj ζ * η‖ := norm_sub_le _ _
          _ ≤ 2 := by
            rw [norm_one, norm_mul, RCLike.norm_conj]
            nlinarith
      nlinarith [norm_nonneg (1 - conj ζ * η)]
    have hDpos : 0 < ‖1 - conj ζ * η‖ := OC.norm_one_sub_conj_mul_pos
      (hKd hζ) (hKd hη)
    have hA1 : (1 - r ^ 2) ^ 2 ≤ (1 - ‖ζ‖ ^ 2) ^ 2 := by
      apply pow_le_pow_left₀ (by nlinarith)
      nlinarith
    have hA2 : (1 - r ^ 2) ^ 2 ≤ (1 - ‖η‖ ^ 2) ^ 2 := by
      apply pow_le_pow_left₀ (by nlinarith)
      nlinarith
    rw [hc, le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul hA1 hA2 (by positivity) (by positivity)
    nlinarith [sq_nonneg ‖1 - conj ζ * η‖,
      mul_nonneg (sq_nonneg (1 - r ^ 2)) (sq_nonneg (1 - r ^ 2))]
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hlb : ENNReal.ofReal c * μ K * μ K ≤
      ∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ := by
    calc ENNReal.ofReal c * μ K * μ K
        = ∫⁻ _ in K, ENNReal.ofReal c * μ K ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ζ in K, ∫⁻ η in K,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ := by
          refine setLIntegral_mono' hKm fun ζ hζ ↦ ?_
          calc ENNReal.ofReal c * μ K = ∫⁻ _ in K, ENNReal.ofReal c ∂μ := by
                rw [setLIntegral_const]
            _ ≤ _ := setLIntegral_mono' hKm fun η hη ↦ hlow ζ hζ η hη
      _ ≤ ∫⁻ ζ in K, ∫⁻ η in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ :=
          lintegral_mono fun ζ ↦ lintegral_mono_set hKd
      _ ≤ _ := lintegral_mono_set hKd
  rw [hcon, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcpos).ne', ENNReal.top_mul_top] at hlb
  exact absurd (top_le_iff.1 hlb) hA.ne

/-- Comparison of the two double integrals: `∬ A ≤ 32π ∬ G`. -/
theorem lintegral_A_le_green (μ : Measure ℂ) :
    ∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ ≤
      ENNReal.ofReal (32 * Real.pi) *
        ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun η hη ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (biharmonicGreen_comparable hζ hη).1
  generalize (1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2 = a at h ⊢
  calc a = 32 * Real.pi * ((32 * Real.pi)⁻¹ * a) := by field_simp
    _ ≤ 32 * Real.pi * biharmonicGreen ζ η :=
        mul_le_mul_of_nonneg_left h (by positivity)

/-- Comparison of the two double integrals: `∬ G ≤ (16π)⁻¹ ∬ A`. -/
theorem lintegral_green_le_A (μ : Measure ℂ) :
    ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ ≤
      ENNReal.ofReal (16 * Real.pi)⁻¹ *
        ∫⁻ ζ in disc, ∫⁻ η in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun η hη ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (biharmonicGreen_comparable hζ hη).2

/-- `∬ G dμ dμ < ∞` implies `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (`μ` is locally finite on `𝔻` by
`measure_lt_top_of_energy`, as `A ≤ 32π G`; if `μ|𝔻 ≠ 0`, use `G(ζ, η) ≳ (1 − |ζ|²)²` for `η` in a
disc `|η| ≤ r₀` of positive mass). -/
theorem lintegral_one_sub_sq_lt_top_of_energy {μ : Measure ℂ}
    (hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  by_cases h0 : μ disc = 0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  -- a closed ball of positive mass
  obtain ⟨r0, hr00, hr0, hB⟩ : ∃ r0 : ℝ, 0 ≤ r0 ∧ r0 < 1 ∧ μ (closedBall (0 : ℂ) r0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h0
    refine measure_mono_null (fun ζ hζ ↦ ?_)
      (measure_iUnion_null (s := fun n : ℕ ↦ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)))
        fun n ↦ hcon _ ?_ ?_)
    · have hζ1 := OC.norm_lt_one_of_mem_disc hζ
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hζ1)
      refine mem_iUnion.2 ⟨n, mem_closedBall_zero_iff.2 ?_⟩
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      linarith
    · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  set B : Set ℂ := closedBall (0 : ℂ) r0
  have hBd : B ⊆ disc := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]; linarith
  set c : ℝ := (128 * Real.pi)⁻¹ * (1 - r0 ^ 2) ^ 2 with hc
  have hcpos : 0 < c := by
    have : 0 < 1 - r0 ^ 2 := by nlinarith
    positivity
  have hμ := measure_lt_top_of_energy
    (lt_of_le_of_lt (lintegral_A_le_green μ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG))
  have hBfin : μ B < ∞ := hμ B (isCompact_closedBall _ _) hBd
  by_contra hX
  rw [not_lt, top_le_iff] at hX
  have hpt : ∀ ζ ∈ disc, ENNReal.ofReal (c * (1 - ‖ζ‖ ^ 2) ^ 2) * μ B ≤
      ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ := by
    intro ζ hζ
    calc ENNReal.ofReal (c * (1 - ‖ζ‖ ^ 2) ^ 2) * μ B
        = ∫⁻ _ in B, ENNReal.ofReal (c * (1 - ‖ζ‖ ^ 2) ^ 2) ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ η in B, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ := by
          refine setLIntegral_mono' measurableSet_closedBall fun η hη ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hη' := hBd hη
          have hηr : ‖η‖ ≤ r0 := mem_closedBall_zero_iff.1 hη
          have hζ1 := OC.norm_lt_one_of_mem_disc hζ
          have h1 := (biharmonicGreen_comparable hζ hη').1
          have hD : ‖1 - conj ζ * η‖ ^ 2 ≤ 4 := by
            have h1 : ‖1 - conj ζ * η‖ ≤ 2 := by
              calc ‖1 - conj ζ * η‖ ≤ ‖(1 : ℂ)‖ + ‖conj ζ * η‖ := norm_sub_le _ _
                _ ≤ 2 := by
                  rw [norm_one, norm_mul, RCLike.norm_conj]
                  nlinarith [norm_nonneg ζ, norm_nonneg η]
            nlinarith [norm_nonneg (1 - conj ζ * η)]
          have hDpos : 0 < ‖1 - conj ζ * η‖ := OC.norm_one_sub_conj_mul_pos hζ hη'
          have hA2 : (1 - r0 ^ 2) ^ 2 ≤ (1 - ‖η‖ ^ 2) ^ 2 := by
            apply pow_le_pow_left₀ (by nlinarith)
            nlinarith [norm_nonneg η]
          refine le_trans ?_ h1
          have hq : (1 - r0 ^ 2) ^ 2 / 4 ≤ (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2 :=
            div_le_div₀ (by positivity) hA2 (by positivity) hD
          calc c * (1 - ‖ζ‖ ^ 2) ^ 2
              = (32 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) ^ 2 * ((1 - r0 ^ 2) ^ 2 / 4)) := by
                rw [hc]; field_simp; ring
            _ ≤ (32 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) ^ 2 *
                ((1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
                  (by positivity)
            _ = _ := by ring
      _ ≤ _ := lintegral_mono_set hBd
  have hsum : ENNReal.ofReal c * (∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ) * μ B ≤
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ := by
    calc _ = ∫⁻ ζ in disc, ENNReal.ofReal (c * (1 - ‖ζ‖ ^ 2) ^ 2) * μ B ∂μ := by
          rw [lintegral_mul_const' _ _ hBfin.ne]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ζ ↦ ?_
          rw [ENNReal.ofReal_mul hcpos.le]
      _ ≤ _ := setLIntegral_mono' measurableSet_ball hpt
  rw [hX, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcpos).ne', ENNReal.top_mul hB] at hsum
  exact absurd (top_le_iff.1 hsum) hG.ne

theorem measurable_biharmonicGreen_prod : Measurable fun q : ℂ × ℂ ↦ biharmonicGreen q.1 q.2 := by
  unfold biharmonicGreen
  fun_prop

/-- For `A ⊆ 𝔻`, the Bochner double integral of `G` is the `toReal` of the `lintegral` one. -/
theorem integral_integral_green_eq {μ : Measure ℂ} {A : Set ℂ} (hA : MeasurableSet A)
    (hAd : A ⊆ disc) [SFinite (μ.restrict A)]
    (h : ∫⁻ ζ in A, ∫⁻ η in A, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    ∫ ζ in A, ∫ η in A, biharmonicGreen ζ η ∂μ ∂μ =
      (∫⁻ ζ in A, ∫⁻ η in A, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ).toReal := by
  have hGm := measurable_biharmonicGreen_prod
  have hmeas : Measurable fun ζ ↦ ∫⁻ η in A, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ :=
    (hGm.ennreal_ofReal).lintegral_prod_right' (ν := μ.restrict A)
  have e1 : ∀ ζ ∈ A, ∫ η in A, biharmonicGreen ζ η ∂μ =
      (∫⁻ η in A, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ).toReal := by
    intro ζ hζ
    refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
    · filter_upwards [ae_restrict_mem hA] with η hη
      exact (biharmonicGreen_pos (hAd hζ) (hAd hη)).le
    · exact (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [setIntegral_congr_fun hA e1]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hmeas.ennreal_toReal.aestronglyMeasurable]
  have e3 : ∫⁻ ζ in A, ENNReal.ofReal (∫⁻ η in A, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ).toReal ∂μ
      = ∫⁻ ζ in A, ∫⁻ η in A, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hmeas h.ne] with ζ hζ
    exact ENNReal.ofReal_toReal hζ.ne
  rw [e3]

/-- `∫⁻ ‖f‖ₑ² = ofReal ∫ f²` for `f ∈ L²`. -/
theorem lintegral_enorm_sq_eq_ofReal_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ x, f x ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `𝕂[μ|_{|ζ| ≤ 1 − 1/(n+2)}] → 𝕂[μ]` a.e. on `𝔻` (dominated convergence in `ζ`). -/
theorem ae_tendsto_discSolution_restrict {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ᵐ z ∂(volume.restrict disc),
      Tendsto (fun n : ℕ ↦ discSolution (μ.restrict (closedBall 0 (1 - 1 / ((n : ℝ) + 2)))) z)
        atTop (𝓝 (discSolution μ z)) := by
  filter_upwards [ae_integrable_discKernel hfin] with z hz
  set r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrlt : ∀ n, r n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    change 1 - 1 / ((n : ℝ) + 2) < 1
    linarith
  have hsub : ∀ n, closedBall (0 : ℂ) (r n) ⊆ disc := fun n w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]; linarith [hrlt n]
  have e : ∀ n, discSolution (μ.restrict (closedBall 0 (r n))) z =
      ∫ ζ in disc, (closedBall (0 : ℂ) (r n)).indicator (discKernel z) ζ ∂μ := by
    intro n
    unfold discSolution
    rw [integral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_ball,
      Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 (hsub n),
      inter_eq_right.2 (hsub n)]
  change Tendsto (fun n : ℕ ↦ discSolution (μ.restrict (closedBall 0 (r n))) z) atTop _
  refine (tendsto_congr e).2 ?_
  unfold discSolution
  refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖discKernel z ζ‖) ?_ hz.norm ?_ ?_
  · intro n
    exact (hz.aestronglyMeasurable).indicator measurableSet_closedBall
  · intro n
    refine Filter.Eventually.of_forall fun ζ ↦ ?_
    by_cases h : ζ ∈ closedBall (0 : ℂ) (r n)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; simp
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have hζ1 : ‖ζ‖ < 1 := OC.norm_lt_one_of_mem_disc hζ
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ n : ℕ in atTop, ‖ζ‖ ≤ r n := by
      have h1 : Tendsto r atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        rw [sub_zero] at this
        exact this
      exact h1.eventually (Ici_mem_nhds hζ1) |>.mono fun n hn ↦ hn
    filter_upwards [this] with n hn
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 hn)]

/-- If `∬ G dμ dμ < ∞`, then `𝕂[μ] ∈ L²(𝔻)` solves `Δu = μ` (truncation and Fatou; `μ` is
locally finite on `𝔻` by `measure_lt_top_of_energy`). -/
theorem memLp_discSolution_of_energy {μ : Measure ℂ}
    (hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧ IsWeakLaplacian disc (discSolution μ) μ ∧
      ∫ z in disc, discSolution μ z ^ 2 ≤
        ∫ ζ in disc, ∫ η in disc, biharmonicGreen ζ η ∂μ ∂μ := by
  have hμ := measure_lt_top_of_energy
    (lt_of_le_of_lt (lintegral_A_le_green μ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG))
  have hfin := lintegral_one_sub_sq_lt_top_of_energy hG
  have hS := sigmaFinite_restrict_disc hμ
  set R := ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ
  set r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrlt : ∀ n, r n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    change 1 - 1 / ((n : ℝ) + 2) < 1
    linarith
  have hn : ∀ n, ∫⁻ z in disc, ‖discSolution (μ.restrict (closedBall 0 (r n))) z‖ₑ ^ 2 ≤ R := by
    intro n
    obtain ⟨hL2, hint⟩ := energy_restrict_closedBall hμ (hrlt n)
    have hBd := closedBall_subset_disc (hrlt n)
    have hfinB : ∫⁻ ζ in closedBall (0 : ℂ) (r n), ∫⁻ η in closedBall (0 : ℂ) (r n),
        ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ ≤ R :=
      (lintegral_mono fun ζ ↦ lintegral_mono_set hBd).trans (lintegral_mono_set hBd)
    have hfm : IsFiniteMeasure (μ.restrict (closedBall (0 : ℂ) (r n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top hμ (hrlt n)⟩
    rw [lintegral_enorm_sq_eq_ofReal_integral hL2, hint,
      integral_integral_green_eq measurableSet_closedBall hBd (hfinB.trans_lt hG),
      ENNReal.ofReal_toReal (hfinB.trans_lt hG).ne]
    exact hfinB
  have hmeas : ∀ n, AEMeasurable (fun z ↦ ‖discSolution (μ.restrict (closedBall 0 (r n))) z‖ₑ ^ 2)
      (volume.restrict disc) := fun n ↦
    ((stronglyMeasurable_discSolution (fun K hK hKd ↦
      (Measure.restrict_apply_le _ _).trans_lt (hμ K hK hKd))).measurable.eNorm.pow_const 2
      ).aemeasurable
  have hL : ∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2 ≤ R := by
    calc ∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2
        = ∫⁻ z in disc, liminf (fun n ↦
            ‖discSolution (μ.restrict (closedBall 0 (r n))) z‖ₑ ^ 2) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_tendsto_discSolution_restrict hfin] with z hz
          have : Tendsto (fun n ↦ ‖discSolution (μ.restrict (closedBall 0 (r n))) z‖ₑ ^ 2) atTop
              (𝓝 (‖discSolution μ z‖ₑ ^ 2)) :=
            ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp hz)
          exact this.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ z in disc,
            ‖discSolution (μ.restrict (closedBall 0 (r n))) z‖ₑ ^ 2) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ R := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn'⟩ := hb.exists
          exact hn'.trans (hn n)
  have hmeasμ := (stronglyMeasurable_discSolution hμ).aestronglyMeasurable
    (μ := volume.restrict disc)
  have hL2 : MemLp (discSolution μ) 2 (volume.restrict disc) :=
    (memLp_two_iff_lintegral hmeasμ).2 (hL.trans_lt hG)
  refine ⟨hL2, isWeakLaplacian_discSolution hfin, ?_⟩
  rw [integral_integral_green_eq measurableSet_ball (subset_refl _) hG]
  have h1 := lintegral_enorm_sq_eq_ofReal_integral hL2
  have h2 : ∫ z in disc, discSolution μ z ^ 2 =
      (∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2).toReal := by
    rw [h1, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ sq_nonneg _)]
  rw [h2]
  exact ENNReal.toReal_mono hG.ne hL

/-- Monotone convergence for the double `lintegral` over the exhaustion by closed balls. -/
theorem lintegral_double_eq_iSup {μ : Measure ℂ} (hS : SigmaFinite (μ.restrict disc))
    {g : ℂ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ζ in disc, ∫⁻ η in disc, g ζ η ∂μ ∂μ = ⨆ n : ℕ,
      ∫⁻ ζ in closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)),
        ∫⁻ η in closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)), g ζ η ∂μ ∂μ := by
  set B : ℕ → Set ℂ := fun n ↦ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) with hB
  have hrlt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hBd : ∀ n, B n ⊆ disc := fun n ↦ closedBall_subset_disc (hrlt n)
  have hmono : Monotone B := by
    intro n m hnm
    refine closedBall_subset_closedBall ?_
    have : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity)
        (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
            linarith)
    linarith
  set ν : Measure ℂ := μ.restrict disc with hν
  have hνν : ν.restrict disc = ν := by
    rw [hν, Measure.restrict_restrict measurableSet_ball, inter_self]
  have hνB : ∀ n, ν.restrict (B n) = μ.restrict (B n) := fun n ↦ by
    rw [hν, Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 (hBd n)]
  have hP : ∀ (s : Set ℂ), ∫⁻ ζ in s, ∫⁻ η in s, g ζ η ∂ν ∂ν =
      ∫⁻ q in s ×ˢ s, Function.uncurry g q ∂(ν.prod ν) := by
    intro s
    rw [← Measure.prod_restrict, lintegral_prod _ hg.aemeasurable]
    rfl
  have e1 : ∫⁻ ζ in disc, ∫⁻ η in disc, g ζ η ∂μ ∂μ =
      ∫⁻ q in disc ×ˢ disc, Function.uncurry g q ∂(ν.prod ν) := by
    rw [← hP disc, hνν]
  have e2 : ∀ n, ∫⁻ ζ in B n, ∫⁻ η in B n, g ζ η ∂μ ∂μ =
      ∫⁻ q in B n ×ˢ B n, Function.uncurry g q ∂(ν.prod ν) := fun n ↦ by
    rw [← hP (B n), hνB]
  have hU : disc ×ˢ disc = ⋃ n, B n ×ˢ B n := by
    ext ⟨ζ, η⟩
    simp only [mem_prod, mem_iUnion]
    constructor
    · rintro ⟨hζ, hη⟩
      have h1 := OC.norm_lt_one_of_mem_disc hζ
      have h2 := OC.norm_lt_one_of_mem_disc hη
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
      refine ⟨n, ?_, ?_⟩
      · simp only [hB, mem_closedBall_zero_iff]
        have := min_le_left (1 - ‖ζ‖) (1 - ‖η‖)
        have h3 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · simp only [hB, mem_closedBall_zero_iff]
        have := min_le_right (1 - ‖ζ‖) (1 - ‖η‖)
        have h3 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
    · rintro ⟨n, hζ, hη⟩
      exact ⟨hBd n hζ, hBd n hη⟩
  have hmono2 : Monotone fun n ↦ B n ×ˢ B n := fun a b h ↦ Set.prod_mono (hmono h) (hmono h)
  rw [e1, hU, setLIntegral_iUnion_of_directed _ hmono2.directed_le]
  exact iSup_congr fun n ↦ (e2 n).symm

/-- For `η ∈ B`, the pairing identity with `𝕂[μ]` in place of `u`. -/
theorem integral_green_eq_integral_discKernel_mul {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {η : ℂ}
    (hη : η ∈ disc) :
    ∫ ζ in disc, biharmonicGreen η ζ ∂μ = ∫ z in disc, discKernel z η * discSolution μ z := by
  have hv : IntegrableOn u disc := hu.integrable one_le_two
  obtain ⟨hL2, -, -⟩ := discSolution_minimal hμ hu hΔ
  obtain ⟨-, -, hdec⟩ := disc_decomposition hv hμ hΔ
  obtain ⟨Cp, -, hCp⟩ := harmonicProj_bounded (p := 2) one_lt_two
  have hP : MemLp (harmonicProj u) 2 (volume.restrict disc) := by
    have := (hCp u (by simpa using hu)).1
    simpa using this
  have hPh : IsWeakLaplacian disc (harmonicProj u) 0 := isWeakLaplacian_harmonicProj hv
  have hμ0 : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → (0 : Measure ℂ) K < ∞ := fun K _ _ ↦ by simp
  have h1 := (integral_discKernel_mul_eq_integral_green hμ hu hΔ hη).2
  have h0 := (integral_discKernel_mul_eq_integral_green hμ0 hP hPh hη).2
  simp only [Measure.restrict_zero, integral_zero_measure] at h0
  have hK := memLp_two_discKernel_left hη
  have hi1 : Integrable (fun z ↦ discKernel z η * harmonicProj u z) (volume.restrict disc) :=
    hK.integrable_mul hP
  have hi2 : Integrable (fun z ↦ discKernel z η * discSolution μ z) (volume.restrict disc) :=
    hK.integrable_mul hL2
  rw [← h1]
  have hae : (fun z ↦ discKernel z η * u z) =ᵐ[volume.restrict disc]
      fun z ↦ discKernel z η * harmonicProj u z + discKernel z η * discSolution μ z := by
    filter_upwards [hdec] with z hz
    rw [hz]; ring
  rw [integral_congr_ae hae, integral_add hi1 hi2, h0, zero_add]

/-- Lower bound: `∬_{B²} G ≤ ∫_B ∫_𝔻 G` when `G(η, ·) ∈ L¹(μ|𝔻)` and
`∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem setIntegral_green_le_aux {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1)
    (hGint : ∀ η ∈ disc, Integrable (fun ζ ↦ biharmonicGreen η ζ) (μ.restrict disc)) :
    ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ ≤
      ∫ η in closedBall (0 : ℂ) r, (∫ ζ in disc, biharmonicGreen η ζ ∂μ) ∂μ := by
  have hBd := closedBall_subset_disc hr
  have hIntSq : Integrable (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ 2) (μ.restrict disc) :=
    isFlat_one_sub_normSq_sq.integrable hfin
  have hSF := sigmaFinite_restrict_disc hμ
  have hGm := measurable_biharmonicGreen_prod
  -- inner inequality
  have hin : ∀ η ∈ closedBall (0 : ℂ) r, ∫ ζ in closedBall (0 : ℂ) r, biharmonicGreen η ζ ∂μ ≤
      ∫ ζ in disc, biharmonicGreen η ζ ∂μ := by
    intro η hη
    refine setIntegral_mono_set (hGint η (hBd hη)) ?_ (Filter.Eventually.of_forall hBd)
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    exact (biharmonicGreen_pos (hBd hη) hζ).le
  -- bound for the right side
  have hbound : ∀ η ∈ disc, ∫ ζ in disc, biharmonicGreen η ζ ∂μ ≤
      ∫ ζ in disc, Real.pi⁻¹ * (1 - ‖ζ‖ ^ 2) ^ 2 ∂μ := by
    intro η hη
    refine integral_mono_of_nonneg ?_ (hIntSq.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      exact (biharmonicGreen_pos hη hζ).le
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hζ1 : ‖ζ‖ < 1 := OC.norm_lt_one_of_mem_disc hζ
      rw [biharmonicGreen_comm]
      refine (biharmonicGreen_le hζ hη).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h0 : 0 ≤ 1 - ‖ζ‖ := by linarith
      have h1 : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
      exact pow_le_pow_left₀ h0 h1 2
  have hmeas : AEStronglyMeasurable (fun η ↦ ∫ ζ in disc, biharmonicGreen η ζ ∂μ)
      (μ.restrict (closedBall (0 : ℂ) r)) := by
    have := (hGm.stronglyMeasurable.integral_prod_right' (ν := μ.restrict disc))
    exact this.aestronglyMeasurable
  have hfm : IsFiniteMeasure (μ.restrict (closedBall (0 : ℂ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top hμ hr⟩
  have hint2 : Integrable (fun η ↦ ∫ ζ in disc, biharmonicGreen η ζ ∂μ)
      (μ.restrict (closedBall (0 : ℂ) r)) := by
    refine Integrable.mono' (integrable_const (∫ ζ in disc, Real.pi⁻¹ * (1 - ‖ζ‖ ^ 2) ^ 2 ∂μ))
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with η hη
    have hnn : 0 ≤ ∫ ζ in disc, biharmonicGreen η ζ ∂μ :=
      setIntegral_nonneg measurableSet_ball fun ζ hζ ↦ (biharmonicGreen_pos (hBd hη) hζ).le
    rw [Real.norm_of_nonneg hnn]
    exact hbound η (hBd hη)
  refine integral_mono_of_nonneg ?_ hint2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with η hη
    exact setIntegral_nonneg measurableSet_closedBall fun ζ hζ ↦
      (biharmonicGreen_pos (hBd hη) (hBd hζ)).le
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with η hη
    exact hin η hη

/-- **The pairing inequality**: if `Δu = μ` has an `L²(𝔻)` solution, then for `r < 1`,
`∬_{|ζ|, |η| ≤ r} G dμ dμ ≤ ∫_𝔻 𝕂[μ]²`. -/
theorem setIntegral_green_le {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {r : ℝ}
    (hr : r < 1) :
    ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ ≤
      ∫ z in disc, discSolution μ z ^ 2 := by
  have hv : IntegrableOn u disc := hu.integrable one_le_two
  obtain ⟨hL2, -, -⟩ := discSolution_minimal hμ hu hΔ
  obtain ⟨hfin, -, -⟩ := disc_decomposition hv hμ hΔ
  have hBd := closedBall_subset_disc hr
  set ν : Measure ℂ := μ.restrict (closedBall 0 r) with hν
  obtain ⟨hνL2, hνint⟩ := energy_restrict_closedBall hμ hr
  rw [← hν] at hνL2 hνint
  set X : ℝ := ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r,
    biharmonicGreen ζ η ∂μ ∂μ
  have hX0 : 0 ≤ X := by
    refine setIntegral_nonneg measurableSet_closedBall fun ζ hζ ↦ ?_
    refine setIntegral_nonneg measurableSet_closedBall fun η hη ↦ ?_
    exact (biharmonicGreen_pos (hBd hζ) (hBd hη)).le
  have hup : ∫ η in closedBall (0 : ℂ) r, (∫ ζ in disc, biharmonicGreen η ζ ∂μ) ∂μ ≤
      √(∫ z in disc, discSolution μ z ^ 2) * √X := by
    rw [setIntegral_congr_fun measurableSet_closedBall fun η hη ↦
        integral_green_eq_integral_discKernel_mul hμ hu hΔ (hBd hη),
      integral_integral_discKernel_swap hμ hr hL2]
    have := integral_mul_le_sqrt_mul_sqrt hL2 hνL2
    rw [hνint] at this
    exact this
  have hlow : X ≤ ∫ η in closedBall (0 : ℂ) r, (∫ ζ in disc, biharmonicGreen η ζ ∂μ) ∂μ :=
    setIntegral_green_le_aux hfin hμ hr fun η hη ↦
      (integral_discKernel_mul_eq_integral_green hμ hu hΔ hη).1
  have hA0 : 0 ≤ ∫ z in disc, discSolution μ z ^ 2 := integral_nonneg fun z ↦ sq_nonneg _
  have h1 := hlow.trans hup
  rcases hX0.eq_or_lt with h | h
  · rw [← h]; exact hA0
  · have ht : 0 < √X := Real.sqrt_pos.2 h
    have h2 : √X ≤ √(∫ z in disc, discSolution μ z ^ 2) := by
      have : √X * √X ≤ √(∫ z in disc, discSolution μ z ^ 2) * √X := by
        rwa [Real.mul_self_sqrt hX0]
      exact le_of_mul_le_mul_right this ht
    exact (Real.sqrt_le_sqrt_iff hA0).1 h2

/-- **The energy identity** (p. 584): if `Δu = μ` has a solution in `L²(𝔻)`, then
`∬ G dμ dμ < ∞` and `∫_𝔻 𝕂[μ]² dA = ∬ H dμ dμ = ∬ G dμ dμ`. -/
theorem energy_identity {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hu : ∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞ ∧
        ∫ z in disc, discSolution μ z ^ 2 =
          ∫ ζ in disc, ∫ η in disc, biharmonicGreen ζ η ∂μ ∂μ := by
  obtain ⟨u, hu, hΔ⟩ := hu
  have hL2 := (discSolution_minimal hμ hu hΔ).1
  have hS := sigmaFinite_restrict_disc hμ
  set A : ℝ := ∫ z in disc, discSolution μ z ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun z ↦ sq_nonneg _
  set R := ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ with hR
  have hRle : R ≤ ENNReal.ofReal A := by
    rw [hR, lintegral_double_eq_iSup hS
      (g := fun ζ η ↦ ENNReal.ofReal (biharmonicGreen ζ η))
      (measurable_biharmonicGreen_prod.ennreal_ofReal)]
    refine iSup_le fun n ↦ ?_
    have hrlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hBd := closedBall_subset_disc hrlt
    have hfm : IsFiniteMeasure (μ.restrict (closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top hμ hrlt⟩
    have hIfin : ∫⁻ ζ in closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)),
        ∫⁻ η in closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)),
          ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞ := by
      calc _ ≤ ∫⁻ ζ in closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)),
            ∫⁻ _ in closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)),
              ENNReal.ofReal Real.pi⁻¹ ∂μ ∂μ := by
            refine setLIntegral_mono' measurableSet_closedBall fun ζ hζ ↦
              setLIntegral_mono' measurableSet_closedBall fun η hη ↦
                ENNReal.ofReal_le_ofReal ?_
            have hζ1 := OC.norm_lt_one_of_mem_disc (hBd hζ)
            refine (biharmonicGreen_le (hBd hζ) (hBd hη)).trans ?_
            have : (1 - ‖ζ‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
            nlinarith [inv_pos.2 Real.pi_pos]
        _ < ∞ := by
            simp only [setLIntegral_const]
            have hμB := measure_closedBall_lt_top hμ hrlt
            exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμB) hμB
    rw [← ENNReal.ofReal_toReal hIfin.ne, ← integral_integral_green_eq measurableSet_closedBall
      hBd hIfin]
    exact ENNReal.ofReal_le_ofReal (setIntegral_green_le hμ hu hΔ hrlt)
  have hRfin : R < ∞ := hRle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨-, -, hle⟩ := memLp_discSolution_of_energy hRfin
  refine ⟨hL2, hRfin, le_antisymm hle ?_⟩
  rw [integral_integral_green_eq measurableSet_ball (subset_refl _) hRfin]
  calc R.toReal ≤ (ENNReal.ofReal A).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRle
    _ = A := ENNReal.toReal_ofReal hA0

/-- **The energy identity in `[0, ∞]`** (p. 584, `∫ 𝕂[μ]² dA = ∬ H dμ dμ` with no `L²` hypothesis):
if `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (so that `𝕂[μ]` is defined a.e.), then
`∫_𝔻 |𝕂[μ]|² dA = ∬ G dμ dμ` in `[0, ∞]`. -/
theorem energy_identity_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2 =
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ := by
  have hμ := measure_lt_top_of_lintegral hfin
  have hmeas := (stronglyMeasurable_discSolution hμ).aestronglyMeasurable
    (μ := volume.restrict disc)
  set L := ∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2 with hL
  set R := ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ
  have hcore : L < ∞ → R < ∞ ∧ L = R := by
    intro hLfin
    have hL2 : MemLp (discSolution μ) 2 (volume.restrict disc) :=
      (memLp_two_iff_lintegral hmeas).2 hLfin
    obtain ⟨-, hRfin, hEq⟩ := energy_identity hμ ⟨_, hL2, isWeakLaplacian_discSolution hfin⟩
    refine ⟨hRfin, ?_⟩
    have hS := sigmaFinite_restrict_disc hμ
    have := integral_integral_green_eq (μ := μ) measurableSet_ball (subset_refl disc) hRfin
    rw [hL, lintegral_enorm_sq_eq_ofReal_integral hL2, hEq, this,
      ENNReal.ofReal_toReal hRfin.ne]
  by_cases hRfin : R < ∞
  · obtain ⟨hL2, -, -⟩ := memLp_discSolution_of_energy hRfin
    exact (hcore ((memLp_two_iff_lintegral hmeas).1 hL2)).2
  · by_cases hLfin : L < ∞
    · exact absurd (hcore hLfin).1 hRfin
    · rw [not_lt, top_le_iff] at hRfin hLfin
      rw [hLfin, hRfin]

/-- **The `L²` criterion** (p. 584): `Δu = μ` has a solution `u ∈ L²(𝔻)` iff
`∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ(ζ) dμ(η) < ∞`. -/
theorem l2_criterion {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      ∫⁻ ζ in disc, ∫⁻ η in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ <
        ∞ := by
  constructor
  · rintro hu
    obtain ⟨-, hG, -⟩ := energy_identity hμ hu
    refine lt_of_le_of_lt (lintegral_A_le_green μ) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG
  · intro hA
    have hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞ :=
      lt_of_le_of_lt (lintegral_green_le_A μ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)
    obtain ⟨h1, h2, -⟩ := memLp_discSolution_of_energy hG
    exact ⟨_, h1, h2⟩

/-- **Geometric bound** (proof of `l2_criterion_localMaximal`): for `0 < λ < 1` and `ζ, η ∈ 𝔻`,
`|{z ∈ 𝔻 : ζ, η ∈ D(z, λ(1 − |z|))}| ≤ C_λ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|²`,
`C_λ = 36π λ²(1 + λ)²/(1 − λ)⁶`. -/
theorem volume_setOf_mem_ball_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {ζ η : ℂ}
    (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    volume {z | z ∈ disc ∧ ζ ∈ ball z (lam * (1 - ‖z‖)) ∧ η ∈ ball z (lam * (1 - ‖z‖))} ≤
      ENNReal.ofReal (36 * Real.pi * lam ^ 2 * (1 + lam) ^ 2 / (1 - lam) ^ 6 *
        ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2)) := by
  set S : Set ℂ := {z | z ∈ disc ∧ ζ ∈ ball z (lam * (1 - ‖z‖)) ∧ η ∈ ball z (lam * (1 - ‖z‖))}
  rcases S.eq_empty_or_nonempty with hSe | ⟨z₀, hz₀, hζz, hηz⟩
  · rw [hSe]; simp
  have hq : 0 < 1 - lam := by linarith
  have hζ1 := OC.norm_lt_one_of_mem_disc hζ
  have hη1 := OC.norm_lt_one_of_mem_disc hη
  have hz1 := OC.norm_lt_one_of_mem_disc hz₀
  have hd0 : 0 < 1 - ‖z₀‖ := by linarith
  set d0 : ℝ := 1 - ‖z₀‖ with hd0def
  rw [mem_ball_iff_norm] at hζz hηz
  have hζ' : |‖ζ‖ - ‖z₀‖| ≤ ‖ζ - z₀‖ := abs_norm_sub_norm_le _ _
  have hη' : |‖η‖ - ‖z₀‖| ≤ ‖η - z₀‖ := abs_norm_sub_norm_le _ _
  have hζl := abs_le.1 hζ'
  have hηl := abs_le.1 hη'
  -- comparison of distances to the boundary
  have hδζ1 : (1 - lam) * d0 ≤ 1 - ‖ζ‖ := by nlinarith
  have hδζ2 : 1 - ‖ζ‖ ≤ (1 + lam) * d0 := by nlinarith
  have hδη1 : (1 - lam) * d0 ≤ 1 - ‖η‖ := by nlinarith
  have hζη : ‖ζ - η‖ ≤ 2 * (lam * d0) := by
    calc ‖ζ - η‖ = ‖(ζ - z₀) - (η - z₀)‖ := by ring_nf
      _ ≤ ‖ζ - z₀‖ + ‖η - z₀‖ := norm_sub_le _ _
      _ ≤ 2 * (lam * d0) := by linarith
  -- `D = |1 - ζ̄ η| ≤ 6 d₀`
  have hD : ‖1 - conj ζ * η‖ ≤ 6 * d0 := by
    have e : 1 - conj ζ * η = (1 - conj ζ * ζ) + conj ζ * (ζ - η) := by ring
    calc ‖1 - conj ζ * η‖ ≤ ‖1 - conj ζ * ζ‖ + ‖conj ζ * (ζ - η)‖ := by
          rw [e]; exact norm_add_le _ _
      _ ≤ (1 - ‖ζ‖ ^ 2) + ‖ζ - η‖ := by
          rw [OC.norm_one_sub_conj_mul_self hζ, norm_mul, RCLike.norm_conj]
          nlinarith [norm_nonneg ζ, norm_nonneg (ζ - η)]
      _ ≤ 6 * d0 := by nlinarith [norm_nonneg ζ]
  have hDpos : 0 < ‖1 - conj ζ * η‖ := OC.norm_one_sub_conj_mul_pos hζ hη
  -- lower bound for `A`
  have hA : (1 - lam) ^ 4 * d0 ^ 2 / 36 ≤
      (1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2 := by
    have h1 : ((1 - lam) * d0) ^ 2 ≤ (1 - ‖ζ‖ ^ 2) ^ 2 := by
      apply pow_le_pow_left₀ (mul_pos hq hd0).le
      nlinarith [norm_nonneg ζ, hδζ1]
    have h2 : ((1 - lam) * d0) ^ 2 ≤ (1 - ‖η‖ ^ 2) ^ 2 := by
      apply pow_le_pow_left₀ (mul_pos hq hd0).le
      nlinarith [norm_nonneg η, hδη1]
    have h3 : ‖1 - conj ζ * η‖ ^ 2 ≤ (6 * d0) ^ 2 := pow_le_pow_left₀ hDpos.le hD 2
    rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h5 : 0 ≤ (1 - lam) ^ 4 * d0 ^ 2 / 36 := by positivity
    calc (1 - lam) ^ 4 * d0 ^ 2 / 36 * ‖1 - conj ζ * η‖ ^ 2
        ≤ (1 - lam) ^ 4 * d0 ^ 2 / 36 * (6 * d0) ^ 2 := mul_le_mul_of_nonneg_left h3 h5
      _ = ((1 - lam) * d0) ^ 2 * ((1 - lam) * d0) ^ 2 := by ring
      _ ≤ _ := h4
  -- the volume
  have hsub : S ⊆ ball ζ (lam / (1 - lam) * (1 - ‖ζ‖)) := by
    intro z ⟨_, hzζ, _⟩
    rw [mem_ball_iff_norm] at hzζ ⊢
    rw [norm_sub_rev]
    exact norm_sub_lt_of_norm_sub_lt hlam0.le hlam1 hzζ
  calc volume S ≤ volume (ball ζ (lam / (1 - lam) * (1 - ‖ζ‖))) := measure_mono hsub
    _ = ENNReal.ofReal (Real.pi * (lam / (1 - lam) * (1 - ‖ζ‖)) ^ 2) :=
        OC.volume_ball_complex ζ (mul_nonneg (div_nonneg hlam0.le hq.le) (by linarith))
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.pi * (lam / (1 - lam) * (1 - ‖ζ‖)) ^ 2 ≤
            Real.pi * (lam / (1 - lam) * ((1 + lam) * d0)) ^ 2 := by
          gcongr
        refine h1.trans ?_
        have h2 := mul_le_mul_of_nonneg_left hA
          (by positivity : 0 ≤ 36 * Real.pi * lam ^ 2 * (1 + lam) ^ 2 / (1 - lam) ^ 6)
        refine le_trans (le_of_eq ?_) h2
        field_simp

/-- The indicator of `{ζ, η ∈ D(z, λ(1 − |z|))}` as a function of `(z, ζ, η)`. -/
def triIndic (lam : ℝ) (z ζ η : ℂ) : ℝ≥0∞ :=
  (if ‖ζ - z‖ < lam * (1 - ‖z‖) then 1 else 0) * (if ‖η - z‖ < lam * (1 - ‖z‖) then 1 else 0)

theorem measurable_triIndic {α : Type*} [MeasurableSpace α] (lam : ℝ) {z ζ η : α → ℂ}
    (hz : Measurable z) (hζ : Measurable ζ) (hη : Measurable η) :
    Measurable (fun a ↦ triIndic lam (z a) (ζ a) (η a)) := by
  unfold triIndic
  refine Measurable.mul ?_ ?_
  · exact Measurable.ite (measurableSet_lt ((hζ.sub hz).norm)
      (measurable_const.mul (measurable_const.sub hz.norm))) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_lt ((hη.sub hz).norm)
      (measurable_const.mul (measurable_const.sub hz.norm))) measurable_const measurable_const

theorem localMaximal_sq_eq_lintegral {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    localMaximal disc lam μ z ^ (2 : ℝ) = ∫⁻ ζ in disc, ∫⁻ η in disc, triIndic lam z ζ η ∂μ ∂μ := by
  have hz1 := OC.norm_lt_one_of_mem_disc hz
  have hindic : ∀ w : ℂ, (if ‖w - z‖ < lam * (1 - ‖z‖) then (1 : ℝ≥0∞) else 0) =
      (ball z (lam * (1 - ‖z‖))).indicator 1 w := by
    intro w
    simp [Set.indicator, dist_eq_norm]
  have hBd : ball z (lam * (1 - ‖z‖)) ⊆ disc := by
    intro w hw
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le w z
    nlinarith [norm_nonneg w]
  have hcnt : ∫⁻ η in disc, (ball z (lam * (1 - ‖z‖))).indicator 1 η ∂μ =
      μ (ball z (lam * (1 - ‖z‖))) := by
    rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.2 hBd]
  rw [localMaximal_disc_eq hlam0 μ hz, ENNReal.rpow_two, sq]
  have e : ∀ ζ η, triIndic lam z ζ η = (ball z (lam * (1 - ‖z‖))).indicator 1 ζ *
      (ball z (lam * (1 - ‖z‖))).indicator 1 η := by
    intro ζ η; simp only [triIndic, hindic]
  simp_rw [e]
  have e2 : ∀ ζ, ∫⁻ η in disc, (ball z (lam * (1 - ‖z‖))).indicator 1 ζ *
      (ball z (lam * (1 - ‖z‖))).indicator 1 η ∂μ =
      (ball z (lam * (1 - ‖z‖))).indicator 1 ζ * μ (ball z (lam * (1 - ‖z‖))) := by
    intro ζ
    rw [lintegral_const_mul' _ _ (by by_cases h : ζ ∈ ball z (lam * (1 - ‖z‖)) <;> simp [h]),
      hcnt]
  simp_rw [e2]
  rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_ball),
    lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.2 hBd]

theorem lintegral_triIndic_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {ζ η : ℂ}
    (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    ∫⁻ z in disc, triIndic lam z ζ η ≤
      ENNReal.ofReal (36 * Real.pi * lam ^ 2 * (1 + lam) ^ 2 / (1 - lam) ^ 6) *
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) := by
  set S' : Set ℂ := {z | ‖ζ - z‖ < lam * (1 - ‖z‖) ∧ ‖η - z‖ < lam * (1 - ‖z‖)} with hS'
  have hS'm : MeasurableSet S' :=
    (measurableSet_lt (f := fun z : ℂ ↦ ‖ζ - z‖) (g := fun z : ℂ ↦ lam * (1 - ‖z‖))
      (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun z : ℂ ↦ ‖η - z‖) (g := fun z : ℂ ↦ lam * (1 - ‖z‖))
        (by fun_prop) (by fun_prop))
  have e : ∀ z, triIndic lam z ζ η = S'.indicator 1 z := by
    intro z
    simp only [triIndic, hS', Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h1 : ‖ζ - z‖ < lam * (1 - ‖z‖) <;> by_cases h2 : ‖η - z‖ < lam * (1 - ‖z‖) <;>
      simp [h1, h2]
  simp_rw [e]
  rw [lintegral_indicator_one hS'm, Measure.restrict_apply hS'm]
  refine le_trans (measure_mono ?_) ((volume_setOf_mem_ball_le hlam0 hlam1 hζ hη).trans_eq
    (ENNReal.ofReal_mul (by positivity)))
  intro z ⟨⟨h1, h2⟩, hz⟩
  exact ⟨hz, by rw [mem_ball_iff_norm]; exact h1, by rw [mem_ball_iff_norm]; exact h2⟩

theorem lintegral_triIndic_swap (lam : ℝ) (μ : Measure ℂ) (hS : SigmaFinite (μ.restrict disc)) :
    ∫⁻ z in disc, ∫⁻ ζ in disc, ∫⁻ η in disc, triIndic lam z ζ η ∂μ ∂μ =
      ∫⁻ ζ in disc, ∫⁻ η in disc, ∫⁻ z in disc, triIndic lam z ζ η ∂volume ∂μ ∂μ := by
  have := hS
  have h1 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ triIndic lam q.1.1 q.1.2 q.2 :=
    measurable_triIndic lam (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  have h2 : Measurable fun q : ℂ × ℂ ↦ ∫⁻ η, triIndic lam q.1 q.2 η ∂(μ.restrict disc) :=
    h1.lintegral_prod_right' (ν := μ.restrict disc)
  have e1 := lintegral_lintegral_swap (μ := volume.restrict disc) (ν := μ.restrict disc)
    (f := fun z ζ ↦ ∫⁻ η, triIndic lam z ζ η ∂(μ.restrict disc)) h2.aemeasurable
  have e2 : ∀ ζ : ℂ, ∫⁻ z, ∫⁻ η, triIndic lam z ζ η ∂(μ.restrict disc) ∂(volume.restrict disc) =
      ∫⁻ η, ∫⁻ z, triIndic lam z ζ η ∂(volume.restrict disc) ∂(μ.restrict disc) := fun ζ ↦
    lintegral_lintegral_swap (μ := volume.restrict disc) (ν := μ.restrict disc)
      (f := fun z η ↦ triIndic lam z ζ η)
      (measurable_triIndic lam measurable_fst measurable_const measurable_snd).aemeasurable
  rw [e1]
  exact lintegral_congr e2

/-- **"Its equivalence with the condition `μ*_λ ∈ L²(𝔻)` can be checked directly"** (p. 584):
for `0 < λ < 1`, `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞` iff `μ*_λ ∈ L²(𝔻)`. -/
theorem l2_criterion_localMaximal {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {μ : Measure ℂ} :
    (∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ < ∞) ↔
      ∫⁻ z in disc, localMaximal disc lam μ z ^ (2 : ℝ) < ∞ := by
  constructor
  · intro hA
    have hμ := measure_lt_top_of_energy hA
    have hS := sigmaFinite_restrict_disc hμ
    calc ∫⁻ z in disc, localMaximal disc lam μ z ^ (2 : ℝ)
        = ∫⁻ z in disc, ∫⁻ ζ in disc, ∫⁻ η in disc, triIndic lam z ζ η ∂μ ∂μ :=
          setLIntegral_congr_fun measurableSet_ball fun z hz ↦
            localMaximal_sq_eq_lintegral hlam0 hlam1 μ hz
      _ = _ := lintegral_triIndic_swap lam μ hS
      _ ≤ ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal
          (36 * Real.pi * lam ^ 2 * (1 + lam) ^ 2 / (1 - lam) ^ 6) *
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ :=
          setLIntegral_mono' measurableSet_ball fun ζ hζ ↦
            setLIntegral_mono' measurableSet_ball fun η hη ↦
              lintegral_triIndic_le hlam0 hlam1 hζ hη
      _ < ∞ := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
  · intro hM
    have hae : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞ := by
      have h1 := ae_lt_top' ((measurable_localMaximal disc lam μ).pow_const (2 : ℝ)).aemeasurable
        hM.ne
      filter_upwards [h1] with z hz
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [hc] at hz
      simp at hz
    have hμ := measure_lt_top_of_ae_localMaximal_lt_top hlam0 hae
    obtain ⟨-, h2, h3⟩ := theorem4_2 (p := 2) one_lt_two hlam0 hM
    have h2' : MemLp (discSolution μ) 2 (volume.restrict disc) := by
      simpa using h2
    exact (l2_criterion hμ).1 ⟨_, h2', h3⟩

end Disc

end BrOC
