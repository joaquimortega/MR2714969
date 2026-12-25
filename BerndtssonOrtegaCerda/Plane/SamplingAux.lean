/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer
import BerndtssonOrtegaCerda.Geometry.Separated

/-!
# Auxiliary lemmas for M12 (Theorem 1(b))

* Scaling of the Laplacian and a family of smooth cut-offs `χ(z/R)` with `|Δχ_R| ≤ C/R²`.
* Step A of `blueprint/M12_SamplingPlane.md`: `∫ |h|² e^{-ψ} Δψ ≥ 0`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Scaling of the Laplacian -/

/-- `Δ (g(c·)) = c² (Δg)(c·)`. -/
theorem lap_comp_smul {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (c : ℝ) (z : ℂ) :
    lap (fun w ↦ g (c • w)) z = c ^ 2 * lap g (c • z) := by
  have hL : (fun w : ℂ ↦ g (c • w)) = g ∘ (c • ContinuousLinearMap.id ℝ ℂ) := by
    ext w; simp
  simp only [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hL]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h1 : (fun i : Fin 2 ↦ (c • ContinuousLinearMap.id ℝ ℂ) (![(1 : ℂ), 1] i)) =
      fun i ↦ c • ![(1 : ℂ), 1] i := by
    ext i; simp
  have h2 : (fun i : Fin 2 ↦ (c • ContinuousLinearMap.id ℝ ℂ) (![I, I] i)) =
      fun i ↦ c • ![I, I] i := by
    ext i; simp
  rw [h1, h2, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    smul_apply, ContinuousLinearMap.id_apply]
  ring

/-! ### A family of smooth cut-offs -/

/-- The base cut-off `χ(z) = cutProfile 1 4 (|z|²)`: `1` on `|z| ≤ 1`, `0` on `|z| ≥ 2`. -/
def baseCutoff (z : ℂ) : ℝ := cutProfile 1 4 (‖z‖ ^ 2)

theorem contDiff_baseCutoff : ContDiff ℝ (⊤ : ℕ∞) baseCutoff :=
  (contDiff_cutProfile 1 4).comp (contDiff_norm_sq ℝ)

theorem baseCutoff_mem_Icc (z : ℂ) : baseCutoff z ∈ Set.Icc (0 : ℝ) 1 :=
  cutProfile_mem_Icc 1 4 _

theorem baseCutoff_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : baseCutoff z = 1 := by
  apply cutProfile_of_le (by norm_num)
  nlinarith [norm_nonneg z]

theorem baseCutoff_of_le_norm {z : ℂ} (hz : 2 ≤ ‖z‖) : baseCutoff z = 0 := by
  apply cutProfile_of_ge (by norm_num)
  nlinarith [norm_nonneg z]

theorem hasCompactSupport_baseCutoff : HasCompactSupport baseCutoff := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
  intro z hz
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  exact baseCutoff_of_le_norm hz.le

theorem lap_baseCutoff_eq_zero {z : ℂ} (hz : 2 < ‖z‖) : lap baseCutoff z = 0 := by
  have hev : baseCutoff =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    have : {w : ℂ | 2 < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    filter_upwards [this] with w hw
    exact baseCutoff_of_le_norm (le_of_lt hw)
  rw [lap_congr hev]
  simp [lap]

theorem exists_abs_lap_baseCutoff_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |lap baseCutoff z| ≤ K := by
  have hc : Continuous (lap baseCutoff) := by
    have := continuousOn_lap isOpen_univ
      ((contDiff_baseCutoff.of_le (by simp)).contDiffOn (s := univ))
    exact continuousOn_univ.1 this
  have hs : HasCompactSupport (lap baseCutoff) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
    intro z hz
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact lap_baseCutoff_eq_zero hz
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun z ↦ (hC z).trans (le_max_left _ _)⟩

/-- `χ_n(z) = χ(z/(n+1))`. -/
def cutoffSeq (n : ℕ) (z : ℂ) : ℝ := baseCutoff (((n : ℝ) + 1)⁻¹ • z)

theorem contDiff_cutoffSeq (n : ℕ) : ContDiff ℝ 2 (cutoffSeq n) :=
  (contDiff_baseCutoff.of_le (by simp)).comp (contDiff_const_smul _)

theorem hasCompactSupport_cutoffSeq (n : ℕ) : HasCompactSupport (cutoffSeq n) :=
  hasCompactSupport_baseCutoff.comp_smul (inv_ne_zero (by positivity))

theorem cutoffSeq_mem_Icc (n : ℕ) (z : ℂ) : cutoffSeq n z ∈ Set.Icc (0 : ℝ) 1 :=
  baseCutoff_mem_Icc _

theorem abs_lap_cutoffSeq_le {K : ℝ} (hK : ∀ z, |lap baseCutoff z| ≤ K) (n : ℕ) (z : ℂ) :
    |lap (cutoffSeq n) z| ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * K := by
  have : lap (cutoffSeq n) z = ((n : ℝ) + 1)⁻¹ ^ 2 * lap baseCutoff (((n : ℝ) + 1)⁻¹ • z) :=
    lap_comp_smul (contDiff_baseCutoff.of_le (by simp)) _ z
  rw [this, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hK _) (by positivity)

theorem tendsto_cutoffSeq (z : ℂ) : Tendsto (fun n ↦ cutoffSeq n z) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply baseCutoff_of_norm_le
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_one]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Step A -/

/-- Step A of M12: for `h` entire, `ψ ∈ C²` with bounded Laplacian and `|h|²e^{-ψ} ∈ L¹`,
`∫ |h|² e^{-ψ} Δψ ≥ 0`. -/
theorem integral_normSq_exp_mul_lap_nonneg_aux {h : ℂ → ℂ} {ψ : ℂ → ℝ}
    (hh : Differentiable ℂ h) (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    0 ≤ ∫ z, ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z := by
  set U : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z)
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ by positivity
  have hhC : ContDiff ℝ 2 h := (hh.contDiff (n := 2)).restrict_scalars ℝ
  have hUC : ContDiff ℝ 2 U :=
    ((contDiff_norm_sq ℝ).comp hhC).mul (Real.contDiff_exp.comp hψ.neg)
  have hUc : Continuous U := hUC.continuous
  have hlapc : Continuous (lap ψ) :=
    continuousOn_univ.1 (continuousOn_lap isOpen_univ hψ.contDiffOn)
  have hUi : Integrable U := by
    refine ⟨hUc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hU0)]
    exact hfin
  have hVi : Integrable (fun z ↦ U z * lap ψ z) := by
    refine (hUi.mul_const L).mono' (hUc.mul hlapc).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hU0 z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL z) (hU0 z)
  obtain ⟨K, -, hK⟩ := exists_abs_lap_baseCutoff_le
  have key : ∀ n : ℕ, -(((n : ℝ) + 1)⁻¹ ^ 2 * K * ∫ z, U z) ≤
      ∫ z, cutoffSeq n z * (U z * lap ψ z) := by
    intro n
    have hχ := contDiff_cutoffSeq n
    have hχs := hasCompactSupport_cutoffSeq n
    have hIBP : ∫ z, cutoffSeq n z * lap U z = ∫ z, lap (cutoffSeq n) z * U z :=
      integral_mul_lap hχ hχs hUC
    have hlapU : ∀ z, lap U z = ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - U z * lap ψ z := fun z ↦ lap_normSq_mul_exp hh hψ.contDiffAt
    have hlapUc : Continuous (lap U) :=
      continuousOn_univ.1 (continuousOn_lap isOpen_univ hUC.contDiffOn)
    have hlapχc : Continuous (lap (cutoffSeq n)) :=
      continuousOn_univ.1 (continuousOn_lap isOpen_univ hχ.contDiffOn)
    have hi1 : Integrable (fun z ↦ cutoffSeq n z * lap U z) :=
      (hχ.continuous.mul hlapUc).integrable_of_hasCompactSupport hχs.mul_right
    have hi2 : Integrable (fun z ↦ cutoffSeq n z * (U z * lap ψ z)) := by
      refine hVi.norm.mono' (hχ.continuous.mul (hUc.mul hlapc)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have := cutoffSeq_mem_Icc n z
      rw [norm_mul, Real.norm_of_nonneg this.1]
      exact mul_le_of_le_one_left (norm_nonneg (U z * lap ψ z)) this.2
    have hi3 : Integrable (fun z ↦ lap (cutoffSeq n) z * U z) := by
      refine (hUi.const_mul (((n : ℝ) + 1)⁻¹ ^ 2 * K)).mono'
        (hlapχc.mul hUc).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hU0 z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_lap_cutoffSeq_le hK n z) (hU0 z)
    have h1 : -∫ z, cutoffSeq n z * (U z * lap ψ z) ≤ ∫ z, cutoffSeq n z * lap U z := by
      rw [← integral_neg]
      refine integral_mono hi2.neg hi1 fun z ↦ ?_
      have hc := (cutoffSeq_mem_Icc n z).1
      have hpos : 0 ≤ ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z) := by positivity
      simp only [hlapU z]
      nlinarith [mul_nonneg hc hpos]
    have h2 : ∫ z, lap (cutoffSeq n) z * U z ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * K * ∫ z, U z := by
      rw [← integral_const_mul]
      refine integral_mono hi3 (hUi.const_mul _) fun z ↦ ?_
      have := abs_lap_cutoffSeq_le hK n z
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) (hU0 z)
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ z, cutoffSeq n z * (U z * lap ψ z)) atTop
      (𝓝 (∫ z, U z * lap ψ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖U z * lap ψ z‖)
      (fun n ↦ ((contDiff_cutoffSeq n).continuous.mul (hUc.mul hlapc)).aestronglyMeasurable)
      hVi.norm (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have := cutoffSeq_mem_Icc n z
      rw [norm_mul, Real.norm_of_nonneg this.1]
      exact mul_le_of_le_one_left (norm_nonneg (U z * lap ψ z)) this.2
    · simpa using (tendsto_cutoffSeq z).mul_const (U z * lap ψ z)
  have hlim2 : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ ^ 2 * K * ∫ z, U z)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
    simpa using ((h0.pow 2).mul_const K).mul_const (∫ z, U z) |>.neg
  exact le_of_tendsto_of_tendsto' hlim2 hlim1 key

/-! ### Sums over separated sets -/

/-- `lap` of a difference. -/
theorem lap_sub {φ ψ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    lap (fun w ↦ φ w - ψ w) z = lap φ z - lap ψ z := by
  simp only [lap]
  rw [show (fun w ↦ φ w - ψ w) = φ - ψ from rfl, hφ.laplacian_sub hψ]
  ring

/-- `lap` of a finite sum. -/
theorem lap_sum_finset {ι : Type*} (T : Finset ι) {F : ι → ℂ → ℝ} {z : ℂ}
    (hF : ∀ i ∈ T, ContDiffAt ℝ 2 (F i) z) :
    lap (fun w ↦ ∑ i ∈ T, F i w) z = ∑ i ∈ T, lap (F i) z := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [lap]
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have hT : ∀ j ∈ T, ContDiffAt ℝ 2 (F j) z := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ 2 (fun w ↦ ∑ j ∈ T, F j w) z :=
      ContDiffAt.sum fun j hj ↦ hT j hj
    rw [lap_add (hF i (Finset.mem_insert_self i T)) hsum, ih hT]

/-- A sum over a separated set of terms vanishing off `ball z R` is a finite sum. -/
theorem IsSeparated.tsum_eq_sum_of_vanish {Γ : Set ℂ} (hΓ : IsSeparated Γ) {z : ℂ} {R : ℝ}
    {g : ℂ → ℝ} (hg : ∀ w ∈ Γ, w ∉ Metric.ball z R → g w = 0) :
    ∑' w : Γ, g w = ∑ w ∈ (hΓ.finite_inter_ball z R).toFinset, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := (hΓ.finite_inter_ball z R).toFinset)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      exact hg w hwΓ fun h ↦ hw ⟨hwΓ, h⟩
    · exact Set.indicator_of_notMem hwΓ _

/-- Bound for a sum over a separated set of bounded terms vanishing off `ball z R`. -/
theorem IsSeparated.abs_tsum_le_of_vanish {Γ : Set ℂ} (hΓ : IsSeparated Γ) {z : ℂ} {R C : ℝ}
    {N : ℕ} (hN : (Γ ∩ Metric.ball z R).ncard ≤ N) (hC : 0 ≤ C) {g : ℂ → ℝ}
    (hg : ∀ w ∈ Γ, w ∉ Metric.ball z R → g w = 0) (hgC : ∀ w ∈ Γ, |g w| ≤ C) :
    |∑' w : Γ, g w| ≤ N * C := by
  rw [hΓ.tsum_eq_sum_of_vanish hg]
  have hfin := hΓ.finite_inter_ball z R
  calc |∑ w ∈ hfin.toFinset, g w| ≤ ∑ w ∈ hfin.toFinset, |g w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ hfin.toFinset, C := Finset.sum_le_sum fun w hw ↦ by
        rw [Set.Finite.mem_toFinset] at hw; exact hgC w hw.1
    _ = hfin.toFinset.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * C := by
        gcongr
        rw [← Set.ncard_eq_toFinset_card _ hfin]
        exact_mod_cast hN

/-! ### The radial function `Q_ε` -/

/-- `Q_ε(z) = sFun a b (|z|²) − sFun (ε²/4) ε² (|z|²)` (blueprint M12). -/
def sampQ (a b ε : ℝ) (z : ℂ) : ℝ :=
  sFun a b (‖z‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖z‖ ^ 2)

section sampQ

variable {a b ε : ℝ}

theorem eps_sq_div_four_pos (hε : 0 < ε) : 0 < ε ^ 2 / 4 := by positivity

theorem eps_sq_div_four_lt (hε : 0 < ε) : ε ^ 2 / 4 < ε ^ 2 := by
  have : 0 < ε ^ 2 := by positivity
  linarith

theorem contDiff_sampQ (ha : 0 < a) (hab : a < b) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (sampQ a b ε) :=
  ((contDiff_sFun ha hab).comp (contDiff_norm_sq ℝ)).sub
    ((contDiff_sFun (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)).comp (contDiff_norm_sq ℝ))

theorem sampQ_eq_zero (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) {z : ℂ}
    (hz : b ≤ ‖z‖ ^ 2) : sampQ a b ε z = 0 := by
  rw [sampQ, sFun_of_ge ha hab hz,
    sFun_of_ge (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) (by linarith), sub_self]

theorem sampQ_eq_zero_of_le_norm (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a)
    {z : ℂ} (hz : Real.sqrt b ≤ ‖z‖) : sampQ a b ε z = 0 := by
  apply sampQ_eq_zero ha hab hε hεa
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ ≤ ‖z‖ ^ 2 := by gcongr

theorem support_sampQ_sub_subset (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a)
    (w : ℂ) : Function.support (fun z ↦ sampQ a b ε (z - w)) ⊆ Metric.ball w (Real.sqrt b) := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra h
  exact hz (sampQ_eq_zero_of_le_norm ha hab hε hεa (not_lt.1 h))

theorem sampQ_nonpos (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) (z : ℂ) :
    sampQ a b ε z ≤ 0 :=
  sub_nonpos.2 (sFun_le_sFun (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) hab hεa _)

theorem lap_sampQ (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (z : ℂ) :
    lap (sampQ a b ε) z =
      Real.pi * kernel (ε ^ 2 / 4) (ε ^ 2) z - Real.pi * kernel a b z := by
  have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ sFun a b (‖w‖ ^ 2)) z :=
    (((contDiff_sFun ha hab).comp (contDiff_norm_sq ℝ)).of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ sFun (ε ^ 2 / 4) (ε ^ 2) (‖w‖ ^ 2)) z :=
    (((contDiff_sFun (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)).comp
      (contDiff_norm_sq ℝ)).of_le (by simp)).contDiffAt
  have := lap_sub h1 h2
  rw [show sampQ a b ε = fun w ↦ sFun a b (‖w‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖w‖ ^ 2) from rfl,
    this, lap_sFun_normSq ha hab, lap_sFun_normSq (eps_sq_div_four_pos hε)
      (eps_sq_div_four_lt hε)]
  ring

/-- `Q_ε` is bounded (for fixed `ε`). -/
theorem exists_abs_sampQ_le (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |sampQ a b ε z| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_sFun_le ha hab b
  obtain ⟨C₂, hC₂⟩ := exists_abs_sFun_le (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) b
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 ⟨le_rfl, by linarith⟩)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 ⟨le_rfl, by linarith⟩)
  refine ⟨C₁ + C₂, by positivity, fun z ↦ ?_⟩
  rcases le_or_gt b (‖z‖ ^ 2) with hz | hz
  · rw [sampQ_eq_zero ha hab hε hεa hz, abs_zero]; positivity
  · have hmem : ‖z‖ ^ 2 ∈ Set.Icc (0 : ℝ) b := ⟨by positivity, hz.le⟩
    exact (abs_sub _ _).trans (add_le_add (hC₁ _ hmem) (hC₂ _ hmem))

/-- The own term: `|Q_ε(z) − log ε²| ≤ C` on `|z| < ε`, with `C` independent of `ε`. -/
theorem exists_abs_sampQ_sub_log_le (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ^ 2 ≤ a → ∀ z : ℂ, ‖z‖ < ε →
      |sampQ a b ε z - Real.log (ε ^ 2)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_sFun_le ha hab b
  obtain ⟨C₂, hC₂⟩ := exists_abs_sFun_le (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) 1
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 ⟨le_rfl, by linarith⟩)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C₁ + C₂, by positivity, fun ε hε hεa z hz ↦ ?_⟩
  have hscale := sFun_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) hε (‖z‖ ^ 2)
  rw [show ε ^ 2 * (1 / 4) = ε ^ 2 / 4 by ring, mul_one] at hscale
  have hε2 : 0 < ε ^ 2 := by positivity
  have hz2 : ‖z‖ ^ 2 < ε ^ 2 := by gcongr
  have e : sampQ a b ε z - Real.log (ε ^ 2) =
      sFun a b (‖z‖ ^ 2) - sFun (1 / 4) 1 (‖z‖ ^ 2 / ε ^ 2) := by
    rw [sampQ, hscale]; ring
  rw [e]
  have hm1 : ‖z‖ ^ 2 ∈ Set.Icc (0 : ℝ) b := ⟨by positivity, by linarith⟩
  have hm2 : ‖z‖ ^ 2 / ε ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hε2).2 hz2.le⟩
  exact (abs_sub _ _).trans (add_le_add (hC₁ _ hm1) (hC₂ _ hm2))

/-- Far from the origin `Q_ε = W_ρ`. -/
theorem sampQ_eq_wFun (hε : 0 < ε) {z : ℂ} (hz : ε ≤ ‖z‖) : sampQ a b ε z = wFun a b z := by
  have hz2 : ε ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
  rw [sampQ, sFun_of_ge (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) hz2]
  change _ = Real.log (‖z‖ ^ 2) + sFn (planeProfile a b) b (‖z‖ ^ 2)
  rw [sub_neg_eq_add, add_comm]
  rfl

/-- Far terms: `-C ≤ Q_ε(z) ≤ 0` for `|z| ≥ max(η, ε)`, with `C` independent of `ε`. -/
theorem exists_abs_sampQ_far_le (ha : 0 < a) (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, η ≤ ‖z‖ → ε ≤ ‖z‖ →
      |sampQ a b ε z| ≤ C := by
  obtain ⟨C, hC⟩ := exists_wFun_ge ha hab hη
  refine ⟨max C 0, le_max_right _ _, fun ε hε z hηz hεz ↦ ?_⟩
  rw [sampQ_eq_wFun hε hεz]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hηz; linarith
  have h1 := wFun_nonpos ha hab hz0
  have h2 := hC z hηz
  rw [abs_of_nonpos h1]
  have := le_max_left C 0
  linarith

end sampQ

end BOC
