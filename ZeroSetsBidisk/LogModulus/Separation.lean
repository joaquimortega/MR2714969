/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Defs

/-!
# A countable family of test functions that separates measures

`ZB.exists_countable_separating`: there is a countable family of nonnegative smooth functions with
compact support in the disc such that two measures carried by the disc, finite on compact subsets,
with the same integrals against the family are equal.
-/

public noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace ZB

/-- Smooth nonnegative function with compact support in the disc. -/
structure IsDiscTest (χ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ disc
  nonneg : ∀ z, 0 ≤ χ z

/-- A measure carried by the disc and finite on its compact subsets. -/
structure IsDiscMeasure (μ : Measure ℂ) : Prop where
  measure_compl : μ discᶜ = 0
  lt_top : ∀ K ⊆ disc, IsCompact K → μ K < ∞

/-- For an open set `U` relatively compact in the disc there are test functions `χ_n → 1_U`. -/
theorem exists_seq_discTest {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : r < 1)
    (hUr : U ⊆ closedBall 0 r) : ∃ χ : ℕ → ℂ → ℝ, (∀ n, IsDiscTest (χ n)) ∧
      ∀ μ ν : Measure ℂ, IsDiscMeasure μ → IsDiscMeasure ν →
        (∀ n, ∫ z, χ n z ∂μ = ∫ z, χ n z ∂ν) → μ U = ν U := by
  obtain ⟨f, hfs, hfd, hfr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have h0 : ∀ z, 0 ≤ f z := fun z ↦ (hfr ⟨z, rfl⟩).1
  have h1 : ∀ z, f z ≤ 1 := fun z ↦ (hfr ⟨z, rfl⟩).2
  have hzero : ∀ z ∉ U, f z = 0 := fun z hz ↦ by
    rw [← hfs] at hz; exact Function.notMem_support.1 hz
  set χ : ℕ → ℂ → ℝ := fun n z ↦ 1 - (1 - f z) ^ n
  have hp0 : ∀ n z, 0 ≤ (1 - f z) ^ n := fun n z ↦ pow_nonneg (by linarith [h1 z]) n
  have hp1 : ∀ n z, (1 - f z) ^ n ≤ 1 := fun n z ↦
    pow_le_one₀ (by linarith [h1 z]) (by linarith [h0 z])
  have hsupp : ∀ n, Function.support (χ n) ⊆ U := fun n z hz ↦ by
    by_contra h
    exact hz (by simp [χ, hzero z h])
  have hts : ∀ n, tsupport (χ n) ⊆ closedBall 0 r := fun n ↦
    closure_minimal ((hsupp n).trans hUr) isClosed_closedBall
  have hcb : closedBall (0 : ℂ) r ⊆ disc := closedBall_subset_ball hr
  have hχ : ∀ n, IsDiscTest (χ n) := fun n ↦
    { contDiff := contDiff_const.sub ((contDiff_const.sub hfd).pow n)
      hasCompactSupport := (isCompact_closedBall 0 r).of_isClosed_subset
        (isClosed_tsupport _) (hts n)
      tsupport_subset := (hts n).trans hcb
      nonneg := fun z ↦ sub_nonneg.2 (hp1 n z) }
  refine ⟨χ, hχ, ?_⟩
  have key : ∀ μ : Measure ℂ, IsDiscMeasure μ →
      Tendsto (fun n ↦ ∫ z, χ n z ∂μ) atTop (𝓝 (μ U).toReal) := by
    intro μ hμ
    have hUfin : μ U < ∞ :=
      (measure_mono hUr).trans_lt (hμ.lt_top _ hcb (isCompact_closedBall 0 r))
    have h2 : (μ U).toReal = ∫ z, U.indicator (fun _ ↦ (1 : ℝ)) z ∂μ := by
      rw [integral_indicator hU.measurableSet]; simp [Measure.real]
    rw [h2]
    refine tendsto_integral_of_dominated_convergence (U.indicator fun _ ↦ (1 : ℝ))
      (fun n ↦ (hχ n).contDiff.continuous.aestronglyMeasurable) ?_ ?_ ?_
    · exact (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hUfin.ne)
    · refine fun n ↦ ae_of_all _ fun z ↦ ?_
      rw [Real.norm_of_nonneg ((hχ n).nonneg z)]
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]
        linarith [hp0 n z]
      · simp [χ, hz, hzero z hz]
    · refine ae_of_all _ fun z ↦ ?_
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]
        have hz0 : 0 < f z := (h0 z).lt_of_ne' (by rw [← hfs] at hz; exact hz)
        simpa [χ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - f z)
          (by linarith [h1 z]) (by linarith)).const_sub 1
      · simp [χ, hz, hzero z hz]
  intro μ ν hμ hν heq
  have h3 := tendsto_nhds_unique (key μ hμ) ((tendsto_congr heq).2 (key ν hν))
  have hfin : ∀ μ : Measure ℂ, IsDiscMeasure μ → μ U ≠ ∞ := fun μ hμ ↦
    ((measure_mono hUr).trans_lt (hμ.lt_top _ hcb (isCompact_closedBall 0 r))).ne
  exact (ENNReal.toReal_eq_toReal_iff' (hfin μ hμ) (hfin ν hν)).1 h3

/-- **A countable separating family.** -/
theorem exists_countable_separating : ∃ S : Set (ℂ → ℝ), S.Countable ∧ (∀ χ ∈ S, IsDiscTest χ) ∧
    ∀ μ ν : Measure ℂ, IsDiscMeasure μ → IsDiscMeasure ν →
      (∀ χ ∈ S, ∫ z, χ z ∂μ = ∫ z, χ z ∂ν) → μ = ν := by
  set b := countableBasis ℂ
  set P : Set (Set ℂ) := (fun f ↦ ⋂₀ f) '' {f : Set (Set ℂ) | f.Finite ∧ f ⊆ b}
  have hPc : P.Countable := (countable_ofPred_finite_subset (countable_countableBasis ℂ)).image _
  have hb : IsTopologicalBasis P :=
    isTopologicalBasis_of_subbasis (isBasis_countableBasis ℂ).eq_generateFrom
  have hPpi : IsPiSystem P := by
    rintro _ ⟨f, ⟨hf, hfb⟩, rfl⟩ _ ⟨g, ⟨hg, hgb⟩, rfl⟩ -
    exact ⟨f ∪ g, ⟨hf.union hg, union_subset hfb hgb⟩, sInter_union f g⟩
  have huniv : univ ∈ P := ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩
  set r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 1)
  have hr1 : ∀ m, r m < 1 := fun m ↦ sub_lt_self _ (by positivity)
  have hex (U : P) (m : ℕ) := exists_seq_discTest
    (((hb.isOpen U.property).inter isOpen_ball) : IsOpen ((U : Set ℂ) ∩ ball 0 (r m))) (hr1 m)
    (inter_subset_right.trans ball_subset_closedBall)
  choose χ hχ hsep using hex
  have : Countable P := hPc.to_subtype
  refine ⟨range fun x : P × ℕ × ℕ ↦ χ x.1 x.2.1 x.2.2, countable_range _, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hχ _ _ _
  intro μ ν hμ hν heq
  have hU (U : P) (m : ℕ) : μ ((U : Set ℂ) ∩ ball 0 (r m)) = ν ((U : Set ℂ) ∩ ball 0 (r m)) :=
    hsep U m μ ν hμ hν fun n ↦ heq _ ⟨(U, m, n), rfl⟩
  have hdisc : disc = ⋃ m, ball (0 : ℂ) (r m) := by
    ext z
    simp only [disc, mem_iUnion, mem_ball_zero_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨m, hm⟩ ↦ hm.trans (hr1 m)⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
    exact ⟨m, by simp only [r]; linarith⟩
  have hres (m : ℕ) : μ.restrict (ball 0 (r m)) = ν.restrict (ball 0 (r m)) := by
    have hfin : IsFiniteMeasure (μ.restrict (ball 0 (r m))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt
        (hμ.lt_top _ (closedBall_subset_ball (hr1 m)) (isCompact_closedBall 0 _))⟩
    refine ext_of_generate_finite P (by rw [BorelSpace.measurable_eq (α := ℂ),
      hb.borel_eq_generateFrom]) hPpi (fun U hUP ↦ ?_) ?_
    · rw [Measure.restrict_apply (hb.isOpen hUP).measurableSet,
        Measure.restrict_apply (hb.isOpen hUP).measurableSet]
      exact hU ⟨U, hUP⟩ m
    · simpa using hU ⟨univ, huniv⟩ m
  have h1 : μ.restrict disc = ν.restrict disc := by
    rw [hdisc]; exact Measure.restrict_iUnion_congr.2 hres
  rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ.measure_compl),
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hν.measure_compl)] at h1

end ZB
