/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma1
public import ZeroSetsBidisk.LogModulus
public import TesiOrtegaCerda.Chapter0.Currents
public import TesiOrtegaCerda.Chapter2.Bounded.Defs

/-!
# Lemma 2.4, first part: the slices near the tori of the curve

## Implementation notes

* NOTEBOOK: the masses of the slices are `π / 2` times the numbers of zeros, `M, N ≥ 0` (the thesis
  writes `M, N > 0` and omits the factor).
-/

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Distributions

public noncomputable section

namespace Tesi.Bounded

/-- The unit ball of `ℂ²` is the bidisc. -/
theorem coe_bidisc_eq_ball : ball (0 : ℂ × ℂ) 1 = (ZB.bidisc : Set (ℂ × ℂ)) := by
  rw [COC.ball_zero_eq_prod]; rfl

/-- A function that avoids the tori is not identically zero. -/
theorem exists_ne_zero_of_avoidsTori {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂) :
    ∃ z ∈ ZB.bidisc, h z ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  have h1 := hη.mapsTo_fst h0
  have h2 := hη.mapsTo_snd h0
  obtain ⟨z, hz⟩ := COC.torus_nonempty h1.1 h2.1
  refine ⟨z, ?_, hE 0 h0 z hz⟩
  change z ∈ (ZB.bidisc : Set (ℂ × ℂ))
  rw [← coe_bidisc_eq_ball]
  exact COC.torus_subset_ball h1.2 h2.2 hz

/-- The mass of the disc of radius `ρ < 1` for the measure of zeros is `π / 2` times the number of
zeros. -/
theorem zeroMeasure_ball {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g ZB.disc)
    (hne : ∀ a ∈ ZB.disc, analyticOrderAt g a ≠ ⊤) {ρ : ℝ} (hρ : ρ < 1) :
    ZB.zeroMeasure g (ball 0 ρ) =
      ENNReal.ofReal (Real.pi / 2) * (COC.zeroCount g ρ : ℝ≥0∞) := by
  have hsub : ball (0 : ℂ) ρ ⊆ ZB.disc := ball_subset_ball hρ.le
  rw [ZB.zeroMeasure_apply g measurableSet_ball hsub]
  congr 1
  have hsub' : closedBall (0 : ℂ) ρ ⊆ ZB.disc := closedBall_subset_ball hρ
  set T := {a ∈ closedBall (0 : ℂ) ρ | analyticOrderNatAt g a ≠ 0}
  have hfin : T.Finite :=
    ZB.finite_support_order_mul ZB.isOpen_disc hg hne (isCompact_closedBall _ _) hsub'
  classical
  set F : Finset ℂ := hfin.toFinset.filter (· ∈ ball (0 : ℂ) ρ)
  have hmem : ∀ a ∈ ball (0 : ℂ) ρ, analyticOrderNatAt g a ≠ 0 → a ∈ F := fun a ha h0 ↦
    Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨ball_subset_closedBall ha, h0⟩, ha⟩
  have h1 : COC.zeroCount g ρ = ∑ a ∈ F, analyticOrderNatAt g a := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩)
    · exact ⟨hmem a ha.1 ha.2, ha.2⟩
    · exact ⟨(Finset.mem_filter.1 ha.1).2, ha.2⟩
  rw [h1, ZB.zeroCount, tsum_subtype (ball (0 : ℂ) ρ) (fun a ↦ (analyticOrderAt g a : ℝ≥0∞)),
    Nat.cast_sum, tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haρ := (Finset.mem_filter.1 ha).2
    rw [indicator_of_mem haρ, ← Nat.cast_analyticOrderNatAt (hne a (hsub haρ)),
      ENat.toENNReal_coe]
  · intro a ha
    refine indicator_apply_eq_zero.2 fun haρ ↦ ?_
    have h0 : analyticOrderNatAt g a = 0 := by
      by_contra h0
      exact ha (hmem a haρ h0)
    rw [← Nat.cast_analyticOrderNatAt (hne a (hsub haρ)), h0]
    simp

/-- `θ₁₂` vanishes on an open subset of the bidisc on which `h` has no zeros. -/
theorem vanishesOn_of_forall_ne_zero {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (h0 : ∃ z ∈ ZB.bidisc, h z ≠ 0) {Θ : ZB.ClosedPositiveCurrent}
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hUb : U ⊆ ball 0 1) (hne : ∀ z ∈ U, h z ≠ 0) : VanishesOn Θ U := by
  intro φ hφ
  rw [coe_bidisc_eq_ball] at hh hUb
  let V : Bool → Set (ℂ × ℂ) := fun b ↦ bif b then ZB.bidisc else U
  let f : Bool → ℂ × ℂ → ℂ := fun b ↦ bif b then h else fun _ ↦ 1
  have hunit : Tesi.Cousin.IsUnitOn h U := ⟨hh.mono hUb, hne⟩
  have hf : Tesi.Cousin.IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) V f := by
    refine ⟨fun b ↦ ?_, ?_, fun b ↦ ?_, fun b W hW hWo hWne ↦ ?_, fun a b ↦ ?_⟩
    · cases b
      exacts [hU, ZB.bidisc.isOpen]
    · refine subset_antisymm (iUnion_subset fun b ↦ ?_) (subset_iUnion V true)
      cases b
      exacts [hUb, Subset.rfl]
    · cases b
      exacts [differentiableOn_const _, hh]
    · cases b
      · obtain ⟨z, hz⟩ := hWne
        exact ⟨z, hz, one_ne_zero⟩
      · obtain ⟨a, ha⟩ := hWne
        obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo a ha
        obtain ⟨p, hp, hp0⟩ := ZB.exists_ne_zero_near hh h0 hr (hrW.trans hW)
        exact ⟨p, hrW hp, hp0⟩
    · have hone : ∀ W : Set (ℂ × ℂ), Tesi.Cousin.IsUnitOn (fun _ : ℂ × ℂ ↦ (1 : ℂ)) W :=
        fun W ↦ ⟨differentiableOn_const _, fun _ _ ↦ one_ne_zero⟩
      cases a <;> cases b
      · exact ⟨_, hone _, fun z _ ↦ (one_mul _).symm⟩
      · refine ⟨fun z ↦ (h z)⁻¹, ⟨?_, fun z hz ↦ inv_ne_zero (hne z hz.1)⟩, fun z hz ↦ ?_⟩
        · exact (hunit.1.mono inter_subset_left).inv fun z hz ↦ hne z hz.1
        · exact (inv_mul_cancel₀ (hne z hz.1)).symm
      · refine ⟨h, ⟨hunit.1.mono inter_subset_right, fun z hz ↦ hne z hz.2⟩, fun z _ ↦ ?_⟩
        exact (mul_one _).symm
      · exact ⟨_, hone _, fun z _ ↦ (one_mul _).symm⟩
  obtain ⟨Θ', hΘ', -⟩ := Tesi.Cousin.existsUnique_isDivisorCurrent hf
  have heq : Θ.coeff 0 1 φ = Θ'.coeff 0 1 φ := by
    rw [hΘ' true φ φ.tsupport_subset, hΘ.coeff_eq]
    rfl
  rw [heq, hΘ' false φ hφ]
  simp [f]

variable {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}

/-- **Lemma 2.4**, first part: near the tori of the curve `θ₁₂` vanishes and the masses of the
slices are constant, `π / 2` times the numbers of zeros. -/
theorem lemma2_4_slices {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖) (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (η₁ t) (η₂ t) ⊆ U ∧
      VanishesOn Θ U ∧ ∀ᵐ z ∂volume.restrict (U ∩ ball 0 1),
        κ₁ z.2 (ball 0 (η₁ t)) = ENNReal.ofReal (Real.pi / 2) * M ∧
          κ₂ z.1 (ball 0 (η₂ t)) = ENNReal.ofReal (Real.pi / 2) * N := by
  obtain ⟨M, N, hMN⟩ := COC.lemma1 hh hη hE
  refine ⟨M, N, fun t ht ↦ ?_⟩
  obtain ⟨U₀, hU₀, hT, -, hcount⟩ := hMN t ht
  have h0 := exists_ne_zero_of_avoidsTori hη hE
  have h1 := hη.mapsTo_fst ht
  have h2 := hη.mapsTo_snd ht
  have hopen : IsOpen (ball (0 : ℂ × ℂ) 1 ∩ h ⁻¹' {0}ᶜ) :=
    hh.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  set U := U₀ ∩ (ball (0 : ℂ × ℂ) 1 ∩ h ⁻¹' {0}ᶜ)
  have hUo : IsOpen U := hU₀.inter hopen
  have hUb : U ⊆ ball 0 1 := fun z hz ↦ hz.2.1
  have hUne : ∀ z ∈ U, h z ≠ 0 := fun z hz ↦ hz.2.2
  refine ⟨U, hUo, fun z hz ↦ ⟨hT hz, COC.torus_subset_ball h1.2 h2.2 hz, hE t ht z hz⟩,
    vanishesOn_of_forall_ne_zero hh h0 hΘ hUo hUb hUne, ?_⟩
  have hh' : DifferentiableOn ℂ h ZB.bidisc := coe_bidisc_eq_ball ▸ hh
  obtain ⟨s1, s2⟩ := ZB.ae_slice_eq hh' h0 hΘ hκ
  have hprod : (volume : Measure (ℂ × ℂ)).restrict (ZB.bidisc : Set (ℂ × ℂ)) =
      (volume.restrict ZB.disc).prod (volume.restrict ZB.disc) :=
    (Measure.prod_restrict _ _).symm
  have hle : volume.restrict (U ∩ ball 0 1) ≤ volume.restrict (ZB.bidisc : Set (ℂ × ℂ)) :=
    Measure.restrict_mono (coe_bidisc_eq_ball ▸ inter_subset_right) le_rfl
  have a1 : ∀ᵐ z ∂volume.restrict (U ∩ ball 0 1), κ₁ z.2 = ZB.zeroMeasure fun s ↦ h (s, z.2) := by
    refine ae_mono hle ?_
    rw [hprod]
    exact Measure.quasiMeasurePreserving_snd.ae s1
  have a2 : ∀ᵐ z ∂volume.restrict (U ∩ ball 0 1), κ₂ z.1 = ZB.zeroMeasure fun s ↦ h (z.1, s) := by
    refine ae_mono hle ?_
    rw [hprod]
    exact Measure.quasiMeasurePreserving_fst.ae s2
  filter_upwards [a1, a2, ae_restrict_mem (hUo.inter isOpen_ball).measurableSet]
    with z e1 e2 hz
  have hzU : z ∈ U := hz.1
  have hzb : z ∈ (ZB.bidisc : Set (ℂ × ℂ)) := coe_bidisc_eq_ball ▸ hz.2
  have hc := hcount z hzU.1
  have hz0 := hUne z hzU
  have g1 := ZB.analyticOnNhd_fst hh' hzb.2
  have g2 := ZB.analyticOnNhd_snd hh' hzb.1
  rw [e1, e2, zeroMeasure_ball g1 (ZB.order_ne_top g1 hzb.1 hz0) h1.2,
    zeroMeasure_ball g2 (ZB.order_ne_top g2 hzb.2 hz0) h2.2, hc.1, hc.2]
  exact ⟨rfl, rfl⟩

end Tesi.Bounded
