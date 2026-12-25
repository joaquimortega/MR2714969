/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Translations.L1FunctionalAux

/-!
# M05 Riesz measure of an `L¹` functional (`BeurlingDensity.Translations.RieszMeasureAux`)

An `L¹` functional `L` (see `IsL1Functional`) with `m ∫ f ≤ L f ≤ M ∫ f` for `f ≥ 0` is integration
against a unique measure `ν` with `m vol ≤ ν ≤ M vol`.  The measure is built on measurable sets as
the supremum of `L` applied to the indicators of `E ∩ B(0, n)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Indicators of `E ∩ B(0, n)` -/

/-- The indicator of `E ∩ B(0, n)`. -/
def ballIndicator (E : Set ℂ) (n : ℕ) : ℂ → ℝ := (E ∩ ball (0 : ℂ) n).indicator 1

lemma integrable_ballIndicator {E : Set ℂ} (hE : MeasurableSet E) (n : ℕ) :
    Integrable (ballIndicator E n) volume :=
  (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
    measure_ball_lt_top |>.ne)).integrable_indicator (hE.inter measurableSet_ball)

lemma ballIndicator_nonneg (E : Set ℂ) (n : ℕ) (z : ℂ) : 0 ≤ ballIndicator E n z :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) z

lemma ballIndicator_mono {E F : Set ℂ} {a b : ℕ} (hEF : E ⊆ F) (hab : a ≤ b) (z : ℂ) :
    ballIndicator E a z ≤ ballIndicator F b z :=
  indicator_le_indicator_of_subset
    (inter_subset_inter hEF (ball_subset_ball (by exact_mod_cast hab))) zero_le_one z

lemma ballIndicator_le_indicator (E : Set ℂ) (n : ℕ) (z : ℂ) :
    ballIndicator E n z ≤ E.indicator (1 : ℂ → ℝ) z :=
  indicator_le_indicator_of_subset inter_subset_left zero_le_one z

lemma integral_ballIndicator {E : Set ℂ} (hE : MeasurableSet E) (n : ℕ) :
    ∫ z, ballIndicator E n z = (volume (E ∩ ball (0 : ℂ) n)).toReal := by
  simp [ballIndicator, integral_indicator (hE.inter measurableSet_ball), Measure.real]

lemma volume_inter_ball_ne_top (E : Set ℂ) (n : ℕ) : volume (E ∩ ball (0 : ℂ) n) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

lemma volume_eq_iSup_inter_ball (E : Set ℂ) :
    volume E = ⨆ n : ℕ, volume (E ∩ ball (0 : ℂ) n) := by
  have hunion : E = ⋃ n : ℕ, E ∩ ball (0 : ℂ) n := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
    exact ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_gt ‖z‖; ⟨n, hz, hn⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  conv_lhs => rw [hunion]
  exact Monotone.measure_iUnion fun a b hab ↦
    inter_subset_inter_right E (ball_subset_ball (by exact_mod_cast hab))

/-! ### `L` on indicators -/

section Functional

variable {m M : ℝ} {L : (ℂ → ℝ) → ℝ}

lemma IsL1Functional.nonneg (hL : IsL1Functional m M L) {f : ℂ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ z, 0 ≤ f z) : 0 ≤ L f :=
  (mul_nonneg hL.hm (integral_nonneg hf0)).trans (hL.pos_bounds hf hf0).1

/-- `m vol (E ∩ B(0,n)) ≤ L (1_{E ∩ B(0,n)}) ≤ M vol (E ∩ B(0,n))`. -/
lemma IsL1Functional.ofReal_ballIndicator_bounds (hL : IsL1Functional m M L) {E : Set ℂ}
    (hE : MeasurableSet E) (n : ℕ) :
    ENNReal.ofReal m * volume (E ∩ ball (0 : ℂ) n) ≤ ENNReal.ofReal (L (ballIndicator E n)) ∧
      ENNReal.ofReal (L (ballIndicator E n)) ≤ ENNReal.ofReal M * volume (E ∩ ball (0 : ℂ) n) := by
  have hfin := volume_inter_ball_ne_top E n
  have hbd := hL.pos_bounds (integrable_ballIndicator hE n) (ballIndicator_nonneg E n)
  rw [integral_ballIndicator hE n] at hbd
  constructor
  · calc ENNReal.ofReal m * volume (E ∩ ball (0 : ℂ) n)
        = ENNReal.ofReal m * ENNReal.ofReal (volume (E ∩ ball (0 : ℂ) n)).toReal := by
          rw [ENNReal.ofReal_toReal hfin]
      _ = ENNReal.ofReal (m * (volume (E ∩ ball (0 : ℂ) n)).toReal) :=
          (ENNReal.ofReal_mul hL.hm).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbd.1
  · calc ENNReal.ofReal (L (ballIndicator E n))
        ≤ ENNReal.ofReal (M * (volume (E ∩ ball (0 : ℂ) n)).toReal) :=
          ENNReal.ofReal_le_ofReal hbd.2
      _ = ENNReal.ofReal M * ENNReal.ofReal (volume (E ∩ ball (0 : ℂ) n)).toReal :=
          ENNReal.ofReal_mul hL.hM
      _ = ENNReal.ofReal M * volume (E ∩ ball (0 : ℂ) n) := by rw [ENNReal.ofReal_toReal hfin]

lemma IsL1Functional.ofReal_ballIndicator_mono (hL : IsL1Functional m M L) {E : Set ℂ}
    (hE : MeasurableSet E) :
    Monotone fun n : ℕ ↦ ENNReal.ofReal (L (ballIndicator E n)) := fun _ _ hab ↦
  ENNReal.ofReal_le_ofReal (hL.mono (integrable_ballIndicator hE _) (integrable_ballIndicator hE _)
    fun z ↦ ballIndicator_mono subset_rfl hab z)

lemma IsL1Functional.map_sum (hL : IsL1Functional m M L) {g : ℕ → ℂ → ℝ}
    (hg : ∀ i, Integrable (g i) volume) (s : Finset ℕ) :
    L (fun z ↦ ∑ i ∈ s, g i z) = ∑ i ∈ s, L (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hL.map_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact hL.add (hg a) (integrable_finsetSum s fun i _ ↦ hg i)

end Functional

/-! ### Countable additivity -/

section Union

variable {f : ℕ → Set ℂ}

lemma sum_ballIndicator_eq (hdisj : Pairwise (Function.onFun Disjoint f)) (n N : ℕ) (z : ℂ) :
    ∑ i ∈ Finset.range N, ballIndicator (f i) n z =
      ((⋃ i ∈ Finset.range N, f i) ∩ ball (0 : ℂ) n).indicator (1 : ℂ → ℝ) z := by
  rw [Set.iUnion₂_inter, Finset.indicator_biUnion_apply (Finset.range N)
    (fun i ↦ f i ∩ ball (0 : ℂ) n)
    (fun i _ j _ hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left)]
  rfl

lemma sum_ballIndicator_le (hdisj : Pairwise (Function.onFun Disjoint f)) (n N : ℕ) (z : ℂ) :
    ∑ i ∈ Finset.range N, ballIndicator (f i) n z ≤ (ball (0 : ℂ) n).indicator (1 : ℂ → ℝ) z := by
  rw [sum_ballIndicator_eq hdisj]
  exact indicator_le_indicator_of_subset inter_subset_right zero_le_one z

lemma tendsto_sum_ballIndicator (hdisj : Pairwise (Function.onFun Disjoint f)) (n : ℕ) (z : ℂ) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ballIndicator (f i) n z) atTop
      (𝓝 (ballIndicator (⋃ i, f i) n z)) := by
  simp_rw [sum_ballIndicator_eq hdisj n]
  by_cases hz : z ∈ (⋃ i, f i) ∩ ball (0 : ℂ) n
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hz.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (i₀ + 1)] with N hN
    have hzN : z ∈ (⋃ i ∈ Finset.range N, f i) ∩ ball (0 : ℂ) n :=
      ⟨mem_iUnion₂.mpr ⟨i₀, Finset.mem_range.mpr (by omega), hi₀⟩, hz.2⟩
    rw [indicator_of_mem hzN, ballIndicator, indicator_of_mem hz]
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hzN : z ∉ (⋃ i ∈ Finset.range N, f i) ∩ ball (0 : ℂ) n := fun h ↦ hz
      ⟨by obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h.1; exact mem_iUnion.mpr ⟨i, hi⟩, h.2⟩
    rw [indicator_of_notMem hzN, ballIndicator, indicator_of_notMem hz]

/-- `∑_{i<N} 1_{f i ∩ B(0,n)} → 1_{(⋃ f i) ∩ B(0,n)}` in `L¹`. -/
lemma tendsto_integral_abs_sum_ballIndicator (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (n : ℕ) :
    Tendsto (fun N ↦ ∫ z, |(∑ i ∈ Finset.range N, ballIndicator (f i) n z) -
      ballIndicator (⋃ i, f i) n z|) atTop (𝓝 0) := by
  have hS : ∀ N, Integrable (fun z ↦ ∑ i ∈ Finset.range N, ballIndicator (f i) n z) volume :=
    fun N ↦ integrable_finsetSum _ fun i _ ↦ integrable_ballIndicator (hf i) n
  have hF := integrable_ballIndicator (MeasurableSet.iUnion hf) n
  have hb_int : Integrable ((ball (0 : ℂ) n).indicator (1 : ℂ → ℝ)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have h_bound : ∀ N z, ‖|(∑ i ∈ Finset.range N, ballIndicator (f i) n z) -
      ballIndicator (⋃ i, f i) n z|‖ ≤ (ball (0 : ℂ) n).indicator (1 : ℂ → ℝ) z := by
    intro N z
    have h1 := sum_ballIndicator_le hdisj n N z
    have h2 : 0 ≤ ∑ i ∈ Finset.range N, ballIndicator (f i) n z :=
      Finset.sum_nonneg fun i _ ↦ ballIndicator_nonneg _ _ _
    have h3 : ballIndicator (⋃ i, f i) n z ≤ (ball (0 : ℂ) n).indicator (1 : ℂ → ℝ) z :=
      indicator_le_indicator_of_subset inter_subset_right zero_le_one z
    have h4 := ballIndicator_nonneg (⋃ i, f i) n z
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith
  have h_pt : ∀ z, Tendsto (fun N ↦ |(∑ i ∈ Finset.range N, ballIndicator (f i) n z) -
      ballIndicator (⋃ i, f i) n z|) atTop (𝓝 0) := fun z ↦ by
    simpa using ((tendsto_sum_ballIndicator hdisj n z).sub_const (ballIndicator (⋃ i, f i) n z)).abs
  simpa using tendsto_integral_of_dominated_convergence _
    (fun N ↦ ((hS N).sub hF).abs.aestronglyMeasurable) hb_int
    (fun N ↦ ae_of_all _ (h_bound N)) (ae_of_all _ h_pt)

variable {m M : ℝ} {L : (ℂ → ℝ) → ℝ}

lemma IsL1Functional.ofReal_ballIndicator_iUnion (hL : IsL1Functional m M L)
    (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Function.onFun Disjoint f)) (n : ℕ) :
    ENNReal.ofReal (L (ballIndicator (⋃ i, f i) n)) =
      ∑' i, ENNReal.ofReal (L (ballIndicator (f i) n)) := by
  have hg : ∀ i, Integrable (ballIndicator (f i) n) volume := fun i ↦
    integrable_ballIndicator (hf i) n
  have h_lim := hL.tendsto_of_tendsto_L1
    (F := fun N z ↦ ∑ i ∈ Finset.range N, ballIndicator (f i) n z)
    (fun N ↦ integrable_finsetSum _ fun i _ ↦ hg i)
    (integrable_ballIndicator (MeasurableSet.iUnion hf) n)
    (tendsto_integral_abs_sum_ballIndicator hf hdisj n)
  simp_rw [hL.map_sum hg] at h_lim
  have hg_nn : ∀ i, 0 ≤ L (ballIndicator (f i) n) := fun i ↦
    hL.nonneg (hg i) (ballIndicator_nonneg _ _)
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg hg_nn _).mpr h_lim
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hg_nn hsum.summable]

end Union

/-! ### The measure -/

/-- The set function `E ↦ sup_n L (1_{E ∩ B(0,n)})`. -/
def rieszSetFun (L : (ℂ → ℝ) → ℝ) (E : Set ℂ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (L (ballIndicator E n))

section Measure

variable {m M : ℝ} {L : (ℂ → ℝ) → ℝ}

lemma IsL1Functional.rieszSetFun_empty (hL : IsL1Functional m M L) : rieszSetFun L ∅ = 0 := by
  have h : ∀ n, ballIndicator ∅ n = fun _ ↦ (0 : ℝ) := fun n ↦ by ext z; simp [ballIndicator]
  simp [rieszSetFun, h, hL.map_zero]

lemma IsL1Functional.rieszSetFun_iUnion (hL : IsL1Functional m M L) {f : ℕ → Set ℂ}
    (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Function.onFun Disjoint f)) :
    rieszSetFun L (⋃ i, f i) = ∑' i, rieszSetFun L (f i) := by
  simp_rw [rieszSetFun, hL.ofReal_ballIndicator_iUnion hf hdisj, ← lintegral_count]
  exact (lintegral_iSup (fun _ ↦ measurable_of_countable _) fun a b hab i ↦
    hL.ofReal_ballIndicator_mono (hf i) hab).symm

/-- The measure `ν` with `∫ f dν = L f`. -/
def l1Measure (hL : IsL1Functional m M L) : Measure ℂ :=
  Measure.ofMeasurable (fun E _ ↦ rieszSetFun L E) hL.rieszSetFun_empty
    (fun _ hf hdisj ↦ hL.rieszSetFun_iUnion hf hdisj)

lemma l1Measure_apply (hL : IsL1Functional m M L) {E : Set ℂ} (hE : MeasurableSet E) :
    l1Measure hL E = ⨆ n : ℕ, ENNReal.ofReal (L (ballIndicator E n)) :=
  Measure.ofMeasurable_apply E hE

lemma le_l1Measure (hL : IsL1Functional m M L) {E : Set ℂ} (hE : MeasurableSet E) :
    ENNReal.ofReal m * volume E ≤ l1Measure hL E := by
  rw [l1Measure_apply hL hE, volume_eq_iSup_inter_ball E, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ (hL.ofReal_ballIndicator_bounds hE n).1

lemma l1Measure_le (hL : IsL1Functional m M L) {E : Set ℂ} (hE : MeasurableSet E) :
    l1Measure hL E ≤ ENNReal.ofReal M * volume E := by
  rw [l1Measure_apply hL hE]
  refine iSup_le fun n ↦ (hL.ofReal_ballIndicator_bounds hE n).2.trans ?_
  gcongr
  exact inter_subset_left

lemma l1Measure_le_smul (hL : IsL1Functional m M L) :
    l1Measure hL ≤ ENNReal.ofReal M • volume :=
  Measure.le_iff.mpr fun E hE ↦ by rw [smul_apply, smul_eq_mul]; exact l1Measure_le hL hE

lemma smul_le_l1Measure (hL : IsL1Functional m M L) :
    ENNReal.ofReal m • volume ≤ l1Measure hL :=
  Measure.le_iff.mpr fun E hE ↦ by rw [smul_apply, smul_eq_mul]; exact le_l1Measure hL hE

lemma isLocallyFiniteMeasure_l1Measure (hL : IsL1Functional m M L) :
    IsLocallyFiniteMeasure (l1Measure hL) := by
  refine ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩⟩
  exact (l1Measure_le hL measurableSet_ball).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

end Measure

/-! ### Integration against the measure -/

section Integral

variable {m M : ℝ} {L : (ℂ → ℝ) → ℝ}

/-- `1_{E ∩ B(0,n)} → 1_E` in `L¹` when `vol E < ∞`. -/
lemma tendsto_integral_abs_ballIndicator {E : Set ℂ} (hE : MeasurableSet E)
    (hEfin : volume E < ⊤) :
    Tendsto (fun n ↦ ∫ z, |ballIndicator E n z - E.indicator (1 : ℂ → ℝ) z|) atTop (𝓝 0) := by
  have hE_int : Integrable (E.indicator (1 : ℂ → ℝ)) volume :=
    (integrableOn_const (hs := hEfin.ne)).integrable_indicator hE
  have h_pt : ∀ z, Tendsto (fun n ↦ |ballIndicator E n z - E.indicator (1 : ℂ → ℝ) z|) atTop
      (𝓝 0) := by
    intro z
    by_cases hz : z ∈ E
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hz_ball : z ∈ ball (0 : ℂ) n := by
        rw [mem_ball, dist_zero_right]
        exact hN.trans_le (by exact_mod_cast hn)
      simp [ballIndicator, hz, hz_ball]
    · simp [ballIndicator, hz]
  have h_bound : ∀ n z, ‖|ballIndicator E n z - E.indicator (1 : ℂ → ℝ) z|‖ ≤
      E.indicator (1 : ℂ → ℝ) z := by
    intro n z
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    have := ballIndicator_nonneg E n z
    have := ballIndicator_le_indicator E n z
    constructor <;> linarith
  simpa using tendsto_integral_of_dominated_convergence _
    (fun n ↦ ((integrable_ballIndicator hE n).sub hE_int).abs.aestronglyMeasurable)
    hE_int (fun n ↦ ae_of_all _ (h_bound n)) (ae_of_all _ h_pt)

lemma toReal_l1Measure_eq (hL : IsL1Functional m M L) {E : Set ℂ} (hE : MeasurableSet E)
    (hEfin : volume E < ⊤) : (l1Measure hL E).toReal = L (E.indicator 1) := by
  have hE_int : Integrable (E.indicator (1 : ℂ → ℝ)) volume :=
    (integrableOn_const (hs := hEfin.ne)).integrable_indicator hE
  have h_lim := hL.tendsto_of_tendsto_L1 (fun n ↦ integrable_ballIndicator hE n) hE_int
    (tendsto_integral_abs_ballIndicator hE hEfin)
  have h_enn : Tendsto (fun n ↦ ENNReal.ofReal (L (ballIndicator E n))) atTop
      (𝓝 (ENNReal.ofReal (L (E.indicator 1)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lim
  have hνE : l1Measure hL E = ENNReal.ofReal (L (E.indicator 1)) := by
    rw [l1Measure_apply hL hE]
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hL.ofReal_ballIndicator_mono hE)) h_enn
  rw [hνE, ENNReal.toReal_ofReal (hL.nonneg hE_int fun z ↦ indicator_nonneg
    (fun _ _ ↦ zero_le_one) z)]

lemma integral_l1Measure_indicator (hL : IsL1Functional m M L) (c : ℝ) {s : Set ℂ}
    (hs : MeasurableSet s) (hsfin : volume s < ⊤) :
    ∫ z, s.indicator (fun _ ↦ c) z ∂(l1Measure hL) = L (s.indicator fun _ ↦ c) := by
  have h_int_s : Integrable (s.indicator (1 : ℂ → ℝ)) volume :=
    (integrableOn_const (hs := hsfin.ne)).integrable_indicator hs
  have h_eq : s.indicator (fun _ ↦ c) = fun z ↦ c * s.indicator (1 : ℂ → ℝ) z := by
    ext z; by_cases hz : z ∈ s <;> simp [hz]
  rw [h_eq, integral_const_mul, hL.smul c h_int_s, ← toReal_l1Measure_eq hL hs hsfin,
    integral_indicator hs]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, Measure.real, one_mul, mul_comm]

/-- `∫ f dν = L f` for `f ∈ L¹(vol)`. -/
theorem integral_l1Measure (hL : IsL1Functional m M L) {f : ℂ → ℝ} (hf : Integrable f volume) :
    ∫ z, f z ∂(l1Measure hL) = L f := by
  have hν := l1Measure_le_smul hL
  have hLν : IsL1Functional 0 M (fun f ↦ ∫ z, f z ∂(l1Measure hL)) :=
    isL1Functional_integral le_rfl hL.hM
      (by rw [ENNReal.ofReal_zero, zero_smul]; exact Measure.zero_le _) hν
  refine Integrable.induction (P := fun g ↦ ∫ z, g z ∂(l1Measure hL) = L g) ?_ ?_ ?_ ?_ hf
  · exact fun c s hs hsfin ↦ integral_l1Measure_indicator hL c hs hsfin
  · intro f₁ f₂ _ hf₁ hf₂ h1 h2
    rw [hL.add hf₁ hf₂, ← h1, ← h2]
    exact integral_add ((hf₁.smul_measure ENNReal.ofReal_ne_top).mono_measure hν)
      ((hf₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hν)
  · exact isClosed_eq hLν.continuous_L1 hL.continuous_L1
  · intro f₁ f₂ hae hf₁ h1
    rw [← integral_congr_ae ((Measure.absolutelyContinuous_of_le_smul hν).ae_eq hae), h1,
      hL.congr_ae hf₁ hae]

/-- Riesz representation: an `L¹` functional is integration against a measure `ν` with
`m vol ≤ ν ≤ M vol`. -/
theorem IsL1Functional.exists_measure (hL : IsL1Functional m M L) :
    ∃ ν : Measure ℂ, IsLocallyFiniteMeasure ν ∧
      (∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ ν E) ∧
      (∀ E : Set ℂ, MeasurableSet E → ν E ≤ ENNReal.ofReal M * volume E) ∧
      ∀ f : ℂ → ℝ, Integrable f volume → ∫ z, f z ∂ν = L f :=
  ⟨l1Measure hL, isLocallyFiniteMeasure_l1Measure hL, fun _ hE ↦ le_l1Measure hL hE,
    fun _ hE ↦ l1Measure_le hL hE, fun _ hf ↦ integral_l1Measure hL hf⟩

end Integral

end BD
