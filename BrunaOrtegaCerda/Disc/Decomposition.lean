/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.RegKernel
import BrunaOrtegaCerda.WeakLaplacian

/-!
# The decomposition `v = ℙ[v] + 𝕂[Δv]` (M12, §4.1, p. 582)

See `blueprint/M12_DiscKernels.md`, §5.  The paper's "regularization argument" ([And], [Pas]) is
replaced by the extended Green identity for flat functions (`Disc/Flat.lean`) applied to the
regularized kernel (`Disc/RegKernel.lean`), and Lebesgue points.

Consequences: `BrOC.disc_decomposition`, `ℙ h = h` for weakly harmonic `h ∈ L¹(𝔻)`, the smooth
case, `Δ 𝕂[μ] = μ`, "`Δu = μ` has a solution in `L^p` iff `𝕂[μ] ∈ L^p`" (`solution_memLp_iff`),
and "`𝕂[μ]` is the solution of minimal `L²` norm" (`discSolution_minimal`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

/-- **The decomposition `v = ℙ[v] + 𝕂[Δv]`** (p. 582). Let `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0` in the
sense of distributions, `μ` finite on compact subsets of `𝔻` (i.e. `v` is subharmonic).  Then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
and `v = ℙ[v] + 𝕂[μ]` a.e. on `𝔻`. -/
theorem disc_decomposition {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ ∧
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        ∀ᵐ z ∂(volume.restrict disc), v z = harmonicProj v z + discSolution μ z := by
  have hfin := Disc.lintegral_one_sub_normSq_sq_lt_top hv hμ hΔ
  refine ⟨hfin, Disc.ae_integrable_discKernel hfin, ?_⟩
  have hg : LocallyIntegrable (disc.indicator v) :=
    (hv.integrable_indicator measurableSet_ball).locallyIntegrable
  filter_upwards [ae_restrict_mem measurableSet_ball, Disc.ae_measure_singleton_eq_zero hμ,
    Disc.ae_integrableOn_log_norm_sub hμ,
    ae_restrict_of_ae (OC.ae_tendsto_integral_bumpKernel_mul hg)] with z hz h1 hlog hlim
  obtain ⟨r, hr, hr'⟩ := hlog
  obtain ⟨-, hK⟩ := Disc.tendsto_integral_regKernel hfin hz h1 hr hr'
  have hA : Tendsto (fun s ↦ ∫ w, OC.bumpKernel s (w - z) * disc.indicator v w) (𝓝[>] 0)
      (𝓝 (v z)) := by
    simpa [Set.indicator_of_mem hz] using hlim
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 ((1 - ‖z‖) / 2) := by
    have : 0 < (1 - ‖z‖) / 2 := by
      have : ‖z‖ < 1 := by simpa using hz
      linarith
    filter_upwards [Ioo_mem_nhdsGT this] with s hs using ⟨hs.1, hs.2.le⟩
  have hB : Tendsto (fun s ↦ ∫ ζ in disc, Disc.regKernel s z ζ ∂μ) (𝓝[>] 0)
      (𝓝 (v z - harmonicProj v z)) := by
    refine (hA.sub_const (harmonicProj v z)).congr' ?_
    filter_upwards [hev] with s hs
    rw [Disc.integral_regKernel_eq hv hμ hΔ hz hs.1 hs.2]
    congr 1
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [Set.indicator]
    split_ifs <;> simp [mul_comm]
  have := tendsto_nhds_unique hK hB
  linarith

namespace Disc

/-- **`ℙ` reproduces harmonic functions in `L¹(𝔻)`** (the case `μ = 0`). -/
theorem harmonicProj_ae_eq_self {h : ℂ → ℝ} (hh : IntegrableOn h disc)
    (hΔ : IsWeakLaplacian disc h 0) :
    ∀ᵐ z ∂(volume.restrict disc), harmonicProj h z = h z := by
  have := (disc_decomposition (μ := 0) hh (fun K _ _ ↦ by simp) hΔ).2.2
  filter_upwards [this] with z hz
  simp [discSolution] at hz
  linarith

/-- `K(z, ·) g` is integrable on `𝔻` for bounded measurable `g`, `z ∈ 𝔻`. -/
theorem integrableOn_discKernel_mul_of_bdd {g : ℂ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict disc)) {C : ℝ} (hC : ∀ ζ ∈ disc, ‖g ζ‖ ≤ C)
    {z : ℂ} (hz : z ∈ disc) : IntegrableOn (fun ζ ↦ discKernel z ζ * g ζ) disc :=
  integrableOn_mul_of_bdd (integrableOn_discKernel_right hz) hg hC

/-- Integrals against a Laplacian density: `𝕂[(Δw) dA|𝔻](z) = ∫_𝔻 K(z, ζ) Δw(ζ) dA`. -/
theorem discSolution_withDensity {U : Set ℂ} (hcl : closedBall (0 : ℂ) 1 ⊆ U)
    {w : ℂ → ℝ} (hw : ContDiffOn ℝ 2 w U) (hpos : ∀ ζ ∈ disc, 0 ≤ Δ w ζ) (z : ℂ) :
    discSolution (volume.withDensity (disc.indicator fun x ↦ ENNReal.ofReal (Δ w x))) z =
      ∫ ζ in disc, discKernel z ζ * Δ w ζ := by
  classical
  set f : ℂ → ℝ≥0∞ := disc.indicator fun x ↦ ENNReal.ofReal (Δ w x) with hf
  have hcont := continuousOn_laplacian (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    (hw.mono (ball_subset_closedBall.trans hcl))
  have hmeas : Measurable f := by
    rw [hf, ← Set.piecewise_eq_indicator]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).measurable_piecewise
      continuousOn_const measurableSet_ball
  unfold discSolution
  rw [restrict_withDensity measurableSet_ball,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x ↦ ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with ζ hζ
    simp [hf, hζ, ENNReal.toReal_ofReal (hpos ζ hζ), mul_comm]
  · simp only [hf, indicator]
    split_ifs <;> simp

/-- The decomposition for `C²` functions with `Δw ≥ 0` on `𝔻`. -/
theorem decomp_aux {w : ℂ → ℝ} {U : Set ℂ} (hcl : closedBall (0 : ℂ) 1 ⊆ U)
    (hw : ContDiffOn ℝ 2 w U) (hpos : ∀ ζ ∈ disc, 0 ≤ Δ w ζ) :
    ∀ᵐ z ∂(volume.restrict disc),
      w z = harmonicProj w z + ∫ ζ in disc, discKernel z ζ * Δ w ζ := by
  have hwd : ContDiffOn ℝ 2 w disc := hw.mono (ball_subset_closedBall.trans hcl)
  have hint : IntegrableOn w disc :=
    ((hw.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hΔ := isWeakLaplacian_of_contDiffOn isOpen_ball hwd hpos
  have hμ := fun K (hK : IsCompact K) (hKs : K ⊆ disc) ↦
    withDensity_laplacian_lt_top isOpen_ball hwd hK hKs
  filter_upwards [(disc_decomposition hint hμ hΔ).2.2] with z hz
  rw [← discSolution_withDensity hcl hw hpos z]
  exact hz

/-- **The decomposition for smooth `v`** (p. 582, "for smooth `v`"; `Δv` of any sign): if `v` is
`C²` on a neighbourhood of the closed disc, then `v = ℙ[v] + ∫_𝔻 K(·, ζ) Δv(ζ) dA(ζ)` a.e. on `𝔻`
(apply `disc_decomposition` to `v + M|z|²` and `M|z|²`, with M02's
`BrOC.isWeakLaplacian_of_contDiffOn`). -/
theorem disc_decomposition_smooth {v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hcl : closedBall (0 : ℂ) 1 ⊆ U) (hv : ContDiffOn ℝ 2 v U) :
    ∀ᵐ z ∂(volume.restrict disc),
      v z = harmonicProj v z + ∫ ζ in disc, discKernel z ζ * Δ v ζ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((continuousOn_laplacian hU hv).mono hcl)
  set c : ℝ := max B 0
  have hc0 : 0 ≤ c := le_max_right _ _
  set α : ℝ := c / 4 with hα
  have hv₂ : ContDiffOn ℝ 2 (fun w : ℂ ↦ α * ‖w‖ ^ 2) U :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have hΔ₂ : ∀ w : ℂ, Δ (fun w : ℂ ↦ α * ‖w‖ ^ 2) w = c := fun w ↦ by
    rw [OC.laplacian_eq_four_mul_lap, OC.lap_const_mul_normSq, hα]; ring
  have hv₁ : ContDiffOn ℝ 2 (fun w ↦ v w + α * ‖w‖ ^ 2) U := hv.add hv₂
  have hΔ₁ : ∀ w ∈ U, Δ (fun w ↦ v w + α * ‖w‖ ^ 2) w = Δ v w + c := fun w hw ↦ by
    have h1 : ContDiffAt ℝ 2 v w := hv.contDiffAt (hU.mem_nhds hw)
    have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ α * ‖w‖ ^ 2) w := hv₂.contDiffAt (hU.mem_nhds hw)
    have := h1.laplacian_add h2
    simp only [Pi.add_def] at this
    rw [this, hΔ₂]
  have hdisc : disc ⊆ U := ball_subset_closedBall.trans hcl
  have hpos₁ : ∀ ζ ∈ disc, 0 ≤ Δ (fun w ↦ v w + α * ‖w‖ ^ 2) ζ := fun ζ hζ ↦ by
    rw [hΔ₁ ζ (hdisc hζ)]
    have := (abs_le.1 (by simpa using hB ζ (ball_subset_closedBall hζ))).1
    have := le_max_left B 0
    linarith
  have hpos₂ : ∀ ζ ∈ disc, 0 ≤ Δ (fun w : ℂ ↦ α * ‖w‖ ^ 2) ζ := fun ζ _ ↦ by rw [hΔ₂]; exact hc0
  filter_upwards [decomp_aux hcl hv₁ hpos₁, decomp_aux hcl hv₂ hpos₂,
    ae_restrict_mem measurableSet_ball] with z h1 h2 hz
  have hvI : IntegrableOn v disc :=
    ((hv.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hv₂I : IntegrableOn (fun w : ℂ ↦ α * ‖w‖ ^ 2) disc :=
    ((hv₂.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hP : harmonicProj (fun w ↦ v w + α * ‖w‖ ^ 2) z =
      harmonicProj v z + harmonicProj (fun w : ℂ ↦ α * ‖w‖ ^ 2) z := by
    unfold harmonicProj
    rw [← mul_add, ← integral_add (integrableOn_mul_harmonicBergmanKernel hvI hz)
      (integrableOn_mul_harmonicBergmanKernel hv₂I hz)]
    simp only [add_mul]
  have hg1 : AEStronglyMeasurable (Δ v) (volume.restrict disc) :=
    ((continuousOn_laplacian hU hv).mono hdisc).aestronglyMeasurable measurableSet_ball
  have hI1 := integrableOn_discKernel_mul_of_bdd hg1 (C := B) (fun ζ hζ ↦ by
    simpa using hB ζ (ball_subset_closedBall hζ)) hz
  have hI2 := integrableOn_discKernel_mul_of_bdd (g := fun _ ↦ c)
    aestronglyMeasurable_const (C := c) (fun ζ _ ↦ by simp [abs_of_nonneg hc0]) hz
  have hI : ∫ ζ in disc, discKernel z ζ * Δ (fun w ↦ v w + α * ‖w‖ ^ 2) ζ =
      (∫ ζ in disc, discKernel z ζ * Δ v ζ) + ∫ ζ in disc, discKernel z ζ * c := by
    rw [← integral_add hI1 hI2]
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    rw [hΔ₁ ζ (hdisc hζ)]
    ring
  have hI₂ : ∫ ζ in disc, discKernel z ζ * Δ (fun w : ℂ ↦ α * ‖w‖ ^ 2) ζ =
      ∫ ζ in disc, discKernel z ζ * c := by simp only [hΔ₂]
  rw [hP, hI] at h1
  rw [hI₂] at h2
  linarith

/-- `𝕂[μ]` is strongly measurable when `μ` is locally finite on `𝔻`. -/
theorem stronglyMeasurable_discSolution {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    StronglyMeasurable (discSolution μ) := by
  have := sigmaFinite_restrict_disc hμ
  exact measurable_discKernel.stronglyMeasurable.integral_prod_right
    (ν := μ.restrict disc)

/-- **Local `L¹` bound for `𝕂[μ]`**: for `r < 1`,
`∫_{|z| ≤ r} ∫_𝔻 |K(z, ζ)| dμ(ζ) dA(z) ≤ C_r ∫_𝔻 (1 − |ζ|²)² dμ` (Tonelli and
`exists_integral_abs_discKernel_le`). -/
theorem exists_lintegral_discKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in closedBall (0 : ℂ) r, ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ ≤
        ENNReal.ofReal C * ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_abs_discKernel_le hr
  refine ⟨C, hC0, fun μ hμ ↦ ?_⟩
  have := sigmaFinite_restrict_disc hμ
  have hmeas : Measurable fun p : ℂ × ℂ ↦ ‖discKernel p.1 p.2‖ₑ :=
    measurable_discKernel.eNorm
  rw [lintegral_lintegral_swap (hmeas.aemeasurable)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_ball] with ζ hζ
  obtain ⟨hi, hb⟩ := hC ζ hζ
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ← ENNReal.ofReal_mul hC0]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Real.norm_eq_abs] using hb

/-- A compact subset of `𝔻` lies in a closed disc of radius `< 1`. -/
theorem exists_tsupport_subset_closedBall {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) :
    ∃ r : ℝ, r < 1 ∧ tsupport Φ ⊆ closedBall 0 r := by
  rcases (tsupport Φ).eq_empty_or_nonempty with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  · obtain ⟨x, hx, hmax⟩ := hΦ.hasCompactSupport.isCompact.exists_isMaxOn h
      continuous_norm.continuousOn
    refine ⟨‖x‖, by simpa using hΦ.tsupport_subset hx, fun y hy ↦ ?_⟩
    simpa using hmax hy

/-- `𝕂[μ]` is integrable on `closedBall 0 r`, `r < 1`, when `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem integrableOn_closedBall_discSolution {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {r : ℝ} (hr : r < 1) :
    IntegrableOn (discSolution μ) (closedBall 0 r) := by
  have hμ := measure_lt_top_of_lintegral hfin
  obtain ⟨C, -, hC⟩ := exists_lintegral_discKernel_le hr
  refine ⟨(stronglyMeasurable_discSolution hμ).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ z in closedBall 0 r, ‖discSolution μ z‖ₑ
      ≤ ∫⁻ z in closedBall 0 r, ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ :=
        lintegral_mono fun z ↦ eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := hC μ hμ
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- The pairing of `𝕂[μ]` with `ΔΦ` (Fubini). -/
theorem integral_discSolution_mul_laplacian {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {Φ : ℂ → ℝ}
    (hΦ : IsTestFunction disc Φ) : ∫ z, discSolution μ z * Δ Φ z = ∫ ζ, Φ ζ ∂μ := by
  have hμ := measure_lt_top_of_lintegral hfin
  have := sigmaFinite_restrict_disc hμ
  obtain ⟨r, hr, hsub⟩ := exists_tsupport_subset_closedBall hΦ
  obtain ⟨C, -, hC⟩ := exists_lintegral_discKernel_le hr
  obtain ⟨B, hB⟩ := (hΦ.laplacian.contDiff (k := 0)).continuous.bounded_above_of_compact_support
    hΦ.laplacian.hasCompactSupport
  have hzero : ∀ z, z ∉ closedBall (0 : ℂ) r → Δ Φ z = 0 := fun z hz ↦
    laplacian_eq_zero_of_notMem_tsupport fun h ↦ hz (hsub h)
  set F : ℂ → ℂ → ℝ := fun z ζ ↦ discKernel z ζ * Δ Φ z with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℂ × ℂ ↦ Δ Φ p.1 :=
      (hΦ.laplacian.contDiff (k := 0)).continuous.measurable.comp measurable_fst
    exact measurable_discKernel.mul h1
  have hint : Integrable (Function.uncurry F) ((volume.restrict (closedBall (0 : ℂ) r)).prod
      (μ.restrict disc)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hFm.eNorm.aemeasurable]
    calc ∫⁻ z in closedBall (0 : ℂ) r, ∫⁻ ζ in disc, ‖Function.uncurry F (z, ζ)‖ₑ ∂μ
        ≤ ∫⁻ z in closedBall (0 : ℂ) r, ENNReal.ofReal B * ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ := by
          refine lintegral_mono fun z ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun ζ ↦ ?_
          simp only [Function.uncurry_apply_pair, hF, eNorm_mul]
          rw [mul_comm]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hB z)
      _ = ENNReal.ofReal B * ∫⁻ z in closedBall (0 : ℂ) r, ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hC μ hμ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  have h1 : ∫ z, discSolution μ z * Δ Φ z =
      ∫ z in closedBall (0 : ℂ) r, ∫ ζ in disc, F z ζ ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) r)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
      simp only [discSolution, hF]
      rw [integral_mul_const]
    · intro z hz
      simp [hzero z hz]
  rw [h1, integral_integral_swap hint]
  have h2 : ∀ ζ ∈ disc, ∫ z in closedBall (0 : ℂ) r, F z ζ = Φ ζ := by
    intro ζ hζ
    rw [← integral_discKernel_mul_laplacian hζ hΦ.contDiff hΦ.hasCompactSupport
      hΦ.tsupport_subset]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    simp [hF, hzero z hz]
  rw [setIntegral_congr_fun measurableSet_ball h2,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hΦ.eq_zero_of_notMem hx)]

/-- **`Δ 𝕂[μ] = μ`** on `𝔻` whenever `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fubini and
`integral_discKernel_mul_laplacian`). -/
theorem isWeakLaplacian_discSolution {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    IsWeakLaplacian disc (discSolution μ) μ := by
  have hμ := measure_lt_top_of_lintegral hfin
  have := sigmaFinite_restrict_disc hμ
  refine ⟨fun x hx ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have hx' : ‖x‖ < 1 := by simpa using hx
    refine ⟨ball 0 ((‖x‖ + 1) / 2), ?_, ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (by simp; linarith))
    · exact (integrableOn_closedBall_discSolution hfin (by linarith : (‖x‖ + 1) / 2 < 1)).mono_set
        ball_subset_closedBall
  · exact integral_discSolution_mul_laplacian hfin hΦ

/-- If the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻` (`μ` locally finite
on `𝔻`), then `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (by `discKernel_le_neg` at one good `z` with
`|z| ≤ 1/4`). -/
theorem lintegral_lt_top_of_ae_integrable {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hint : ∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  have hB : (ball (0 : ℂ) (1 / 4)) ⊆ disc := ball_subset_ball (by norm_num)
  have hne : (volume.restrict (ball (0 : ℂ) (1 / 4))) ≠ 0 := by
    intro h
    have h' := congrArg (fun m : Measure ℂ ↦ m univ) h
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h'
    exact (measure_ball_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)).ne' h'
  have : (ae (volume.restrict (ball (0 : ℂ) (1 / 4)))).NeBot := ae_neBot.2 hne
  obtain ⟨z₀, hz₀, hi⟩ := ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae_restrict_of_subset hB hint)).exists
  have hz₀' : ‖z₀‖ ≤ 1 / 4 := (mem_ball_zero_iff.1 hz₀).le.trans (by norm_num)
  have key : ∀ ζ ∈ disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ≤
      (closedBall (0 : ℂ) (3 / 4)).indicator 1 ζ +
        ENNReal.ofReal (64 * Real.pi) * ‖discKernel z₀ ζ‖ₑ := by
    intro ζ hζ
    by_cases hc : ζ ∈ closedBall (0 : ℂ) (3 / 4)
    · rw [Set.indicator_of_mem hc]
      have h1 : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ 1 := by
        have : 0 ≤ ‖ζ‖ ^ 2 := by positivity
        have h2 : ‖ζ‖ ^ 2 ≤ 1 := by
          have : ‖ζ‖ < 1 := by simpa using hζ
          nlinarith [norm_nonneg ζ]
        nlinarith
      calc ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ≤ 1 := by simpa using h1
        _ = (1 : ℂ → ℝ≥0∞) ζ := rfl
        _ ≤ _ := le_self_add
    · rw [Set.indicator_of_notMem hc, zero_add]
      have h34 : 3 / 4 ≤ ‖ζ‖ := (not_le.1 (mem_closedBall_zero_iff.not.1 hc)).le
      have := discKernel_le_neg hz₀' h34 hζ
      have h3 : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ 64 * Real.pi * ‖discKernel z₀ ζ‖ := by
        have hπ := Real.pi_pos
        have : -discKernel z₀ ζ ≤ ‖discKernel z₀ ζ‖ := by
          rw [Real.norm_eq_abs]; exact neg_le_abs _
        have h4 : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ -(64 * Real.pi) * discKernel z₀ ζ := by
          have : (64 * Real.pi)⁻¹ * (1 - ‖ζ‖ ^ 2) ^ 2 ≤ -discKernel z₀ ζ := by linarith
          have h5 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 64 * Real.pi)
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity)] at h5
          linarith
        nlinarith
      calc ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2)
          ≤ ENNReal.ofReal (64 * Real.pi * ‖discKernel z₀ ζ‖) := ENNReal.ofReal_le_ofReal h3
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have hν : (μ.restrict disc) (closedBall (0 : ℂ) (3 / 4)) < ∞ := by
    rw [Measure.restrict_apply measurableSet_closedBall]
    exact (measure_mono Set.inter_subset_left).trans_lt
      (hμ _ (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num)))
  calc ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ
      ≤ ∫⁻ ζ in disc, ((closedBall (0 : ℂ) (3 / 4)).indicator 1 ζ +
        ENNReal.ofReal (64 * Real.pi) * ‖discKernel z₀ ζ‖ₑ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ := μ) measurableSet_ball] with ζ hζ using key ζ hζ
    _ = (μ.restrict disc) (closedBall (0 : ℂ) (3 / 4)) +
        ENNReal.ofReal (64 * Real.pi) * ∫⁻ ζ in disc, ‖discKernel z₀ ζ‖ₑ ∂μ := by
        rw [lintegral_add_left (measurable_one.indicator measurableSet_closedBall),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← lintegral_indicator_one measurableSet_closedBall]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hν, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2⟩

/-- Lebesgue measure restricted to the disc is finite. -/
instance isFiniteMeasure_volume_restrict_disc : IsFiniteMeasure (volume.restrict disc) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

/-- **`Δu = μ` has a solution in `L^p(𝔻)`, `1 < p < ∞`, iff `𝕂[μ] ∈ L^p(𝔻)`** (p. 582), where
"`𝕂[μ] ∈ L^p`" means that the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z` and
the resulting function is in `L^p`. -/
theorem solution_memLp_iff {p : ℝ} (hp : 1 < p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) := by
  constructor
  · rintro ⟨u, hu, hΔ⟩
    have hu1 : IntegrableOn u disc :=
      hu.integrable (ENNReal.one_le_ofReal.2 hp.le)
    obtain ⟨-, hint, hdec⟩ := disc_decomposition hu1 hμ hΔ
    refine ⟨hint, ?_⟩
    obtain ⟨C, -, hC⟩ := harmonicProj_bounded hp
    have := hu.sub (hC u hu).1
    refine this.ae_eq ?_
    filter_upwards [hdec] with z hz
    simp only [Pi.sub_apply]
    linarith
  · rintro ⟨hint, hL⟩
    exact ⟨_, hL, isWeakLaplacian_discSolution (lintegral_lt_top_of_ae_integrable hμ hint)⟩

/-- **`𝕂[μ]` is orthogonal to the harmonic functions in `L²(𝔻)`** (when `Δu = μ` has an `L²`
solution): `𝕂[μ] = u − ℙu`, `ℙ` is symmetric and `ℙh = h`. -/
theorem integral_discSolution_mul_eq_zero {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {h : ℂ → ℝ}
    (hh : MemLp h 2 (volume.restrict disc)) (hhΔ : IsWeakLaplacian disc h 0) :
    ∫ z in disc, discSolution μ z * h z = 0 := by
  have hu1 : IntegrableOn u disc := hu.integrable (by norm_num)
  have hh1 : IntegrableOn h disc := hh.integrable (by norm_num)
  obtain ⟨-, -, hdec⟩ := disc_decomposition hu1 hμ hΔ
  have hPu : MemLp (harmonicProj u) 2 (volume.restrict disc) := by
    obtain ⟨C, -, hC⟩ := harmonicProj_bounded (p := 2) one_lt_two
    simpa using (hC u (by simpa using hu)).1
  have h1 : ∫ z in disc, discSolution μ z * h z =
      ∫ z in disc, (u z * h z - harmonicProj u z * h z) := by
    refine integral_congr_ae ?_
    filter_upwards [hdec] with z hz
    rw [← sub_mul]
    congr 1
    linarith
  have i1 : Integrable (fun z ↦ u z * h z) (volume.restrict disc) := hu.integrable_mul hh
  have i2 : Integrable (fun z ↦ harmonicProj u z * h z) (volume.restrict disc) :=
    hPu.integrable_mul hh
  rw [h1, integral_sub i1 i2, integral_harmonicProj_mul_eq hu hh, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [harmonicProj_ae_eq_self hh1 hhΔ] with z hz
  rw [hz]

/-- **`𝕂[μ]` is the solution of `Δu = μ` with minimal `L²(𝔻)` norm** (p. 582). -/
theorem discSolution_minimal {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧ IsWeakLaplacian disc (discSolution μ) μ ∧
      ∫ z in disc, discSolution μ z ^ 2 ≤ ∫ z in disc, u z ^ 2 := by
  have hu1 : IntegrableOn u disc := hu.integrable (by norm_num)
  obtain ⟨hfin, -, hdec⟩ := disc_decomposition hu1 hμ hΔ
  have hPu : MemLp (harmonicProj u) 2 (volume.restrict disc) := by
    obtain ⟨C, -, hC⟩ := harmonicProj_bounded (p := 2) one_lt_two
    simpa using (hC u (by simpa using hu)).1
  have hK : MemLp (discSolution μ) 2 (volume.restrict disc) := by
    refine (hu.sub hPu).ae_eq ?_
    filter_upwards [hdec] with z hz
    simp only [Pi.sub_apply]
    linarith
  refine ⟨hK, isWeakLaplacian_discSolution hfin, ?_⟩
  have horth := integral_discSolution_mul_eq_zero hμ hu hΔ hPu
    (isWeakLaplacian_harmonicProj hu1)
  have i1 : Integrable (fun z ↦ harmonicProj u z ^ 2) (volume.restrict disc) := hPu.integrable_sq
  have i2 : Integrable (fun z ↦ discSolution μ z * harmonicProj u z) (volume.restrict disc) :=
    hK.integrable_mul hPu
  have i3 : Integrable (fun z ↦ discSolution μ z ^ 2) (volume.restrict disc) := hK.integrable_sq
  have h1 : ∫ z in disc, u z ^ 2 = ∫ z in disc, (harmonicProj u z ^ 2 +
      2 * (discSolution μ z * harmonicProj u z) + discSolution μ z ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [hdec] with z hz
    rw [hz]; ring
  have i4 : Integrable (fun z ↦ 2 * (discSolution μ z * harmonicProj u z))
      (volume.restrict disc) := i2.const_mul 2
  have i5 : Integrable (fun z ↦ harmonicProj u z ^ 2 + 2 * (discSolution μ z * harmonicProj u z))
      (volume.restrict disc) := i1.add i4
  rw [h1, integral_add i5 i3, integral_add i1 i4, integral_const_mul, horth]
  have : 0 ≤ ∫ z in disc, harmonicProj u z ^ 2 := integral_nonneg fun z ↦ sq_nonneg _
  linarith

end Disc

end BrOC
