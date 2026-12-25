/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Defs
public import ZeroSetsBidisk.LogModulus.OneVariable
public import ZeroSetsBidisk.LogModulus.Lines

/-!
# The logarithm of the modulus of a holomorphic function of two variables

For `h` holomorphic in the bidisc and not identically zero:

* `ZB.ae_ne_zero`: `h ≠ 0` almost everywhere;
* `ZB.locallyIntegrableOn_log_norm_bidisc`: `log |h| ∈ L¹_loc(D²)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Laplacian InnerProductSpace
open scoped ENNReal Topology ComplexConjugate Distributions Real

namespace ZB

/-! ## Slices -/

/-- The part of the line `λ ↦ (λ, w + c λ)` in the bidisc. -/
def lineSet (c w : ℂ) : Set ℂ := {s | (s, w + c * s) ∈ (bidisc : Set (ℂ × ℂ))}

theorem isOpen_lineSet (c w : ℂ) : IsOpen (lineSet c w) :=
  bidisc.isOpen.preimage (by fun_prop)

/-- The restriction of `h` to a complex line is holomorphic. -/
theorem analyticOnNhd_line {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) (c w : ℂ) :
    AnalyticOnNhd ℂ (fun s ↦ h (s, w + c * s)) (lineSet c w) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lineSet c w)
  exact hh.comp (by fun_prop) fun s hs ↦ hs

theorem analyticOnNhd_fst {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) {w : ℂ}
    (hw : w ∈ disc) : AnalyticOnNhd ℂ (fun s ↦ h (s, w)) disc :=
  DifferentiableOn.analyticOnNhd (hh.comp (by fun_prop) fun _ hs ↦ ⟨hs, hw⟩) isOpen_disc

theorem analyticOnNhd_snd {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) {w : ℂ}
    (hw : w ∈ disc) : AnalyticOnNhd ℂ (fun s ↦ h (w, s)) disc :=
  DifferentiableOn.analyticOnNhd (hh.comp (by fun_prop) fun _ hs ↦ ⟨hw, hs⟩) isOpen_disc

theorem isPreconnected_disc : IsPreconnected disc := (convex_ball 0 1).isPreconnected

/-- A holomorphic function on the disc that is not identically zero has zeros of finite order. -/
theorem order_ne_top {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g disc) {a : ℂ} (ha : a ∈ disc)
    (h0 : g a ≠ 0) : ∀ z ∈ disc, analyticOrderAt g z ≠ ⊤ := fun _ hz ↦
  hg.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_disc ha hz
    (by simp [(hg a ha).analyticOrderAt_eq_zero.2 h0])

/-- A holomorphic function on the disc that is not identically zero is a.e. nonzero. -/
theorem ae_disc_ne_zero {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g disc) {a : ℂ} (ha : a ∈ disc)
    (h0 : g a ≠ 0) : ∀ᵐ z ∂(volume.restrict disc), g z ≠ 0 :=
  ae_restrict_le_codiscreteWithin isOpen_disc.measurableSet
    (hg.preimage_zero_mem_codiscreteWithin h0 ha ⟨⟨a, ha⟩, isPreconnected_disc⟩)

/-! ## The zero set is negligible -/

/-- `h` does not vanish on any open subset of the bidisc. -/
theorem exists_ne_zero_near {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {a : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball a r ⊆ bidisc) : ∃ p ∈ ball a r, h p ≠ 0 := by
  by_contra! hcon
  obtain ⟨q, hq, hq0⟩ := h0
  have hball : ∀ x ∈ ball a.1 r, ∀ y ∈ ball a.2 r, (x, y) ∈ ball a r := fun x hx y hy ↦ by
    rw [← ball_prod_same]; exact ⟨hx, hy⟩
  have ha : a ∈ (bidisc : Set (ℂ × ℂ)) := hsub (mem_ball_self hr)
  have h1 : ∀ y ∈ ball a.2 r, h (q.1, y) = 0 := by
    intro y hy
    have hy' : y ∈ disc := (hsub (hball _ (mem_ball_self hr) y hy)).2
    exact (analyticOnNhd_fst hh hy').eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_disc ha.1
      (Filter.eventually_of_mem (ball_mem_nhds _ hr) fun x hx ↦ hcon _ (hball x hx y hy)) hq.1
  exact hq0 ((analyticOnNhd_snd hh hq.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_disc ha.2 (Filter.eventually_of_mem (ball_mem_nhds _ hr) h1) hq.2)

/-- For almost every `z₂` the slice `h(·, z₂)` has only zeros of finite order. -/
theorem ae_order_fst_ne_top {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) :
    ∀ᵐ w ∂(volume.restrict disc), ∀ a ∈ disc, analyticOrderAt (fun s ↦ h (s, w)) a ≠ ⊤ := by
  obtain ⟨q, hq, hq0⟩ := h0
  filter_upwards [ae_disc_ne_zero (analyticOnNhd_snd hh hq.1) hq.2 hq0,
    ae_restrict_mem isOpen_disc.measurableSet] with w hw hwd
  exact order_ne_top (analyticOnNhd_fst hh hwd) hq.1 hw

/-- `h ≠ 0` almost everywhere on the bidisc. -/
theorem ae_ne_zero {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) : ∀ᵐ z ∂(volume.restrict (bidisc : Set (ℂ × ℂ))), h z ≠ 0 := by
  obtain ⟨q, hq, hq0⟩ := h0
  have hopen : IsOpen {z ∈ (bidisc : Set (ℂ × ℂ)) | h z ≠ 0} :=
    hh.continuousOn.isOpen_inter_preimage bidisc.isOpen isOpen_compl_singleton
  have hS : MeasurableSet ((bidisc : Set (ℂ × ℂ)) \ {z ∈ (bidisc : Set (ℂ × ℂ)) | h z ≠ 0}) :=
    measurableSet_bidisc.diff hopen.measurableSet
  rw [ae_restrict_iff' measurableSet_bidisc]
  suffices hnull : volume ((bidisc : Set (ℂ × ℂ)) \ {z ∈ (bidisc : Set (ℂ × ℂ)) | h z ≠ 0}) = 0 by
    refine measure_mono_null (fun z hz ↦ ?_) hnull
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hz
    exact ⟨hz.1, fun h' ↦ hz.2 h'.2⟩
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
  have h1 : ∀ᵐ x : ℂ, x ∈ disc → h (x, q.2) ≠ 0 :=
    (ae_restrict_iff' isOpen_disc.measurableSet).1
      (ae_disc_ne_zero (analyticOnNhd_fst hh hq.2) hq.1 hq0)
  filter_upwards [h1] with x hx
  by_cases hxd : x ∈ disc
  · have h2 := (ae_restrict_iff' isOpen_disc.measurableSet).1
      (ae_disc_ne_zero (analyticOnNhd_snd hh hxd) hq.2 (hx hxd))
    refine measure_mono_null (fun y hy ↦ ?_) h2
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
    exact ⟨hy.1.2, fun h' ↦ hy.2 ⟨hy.1, h'⟩⟩
  · refine measure_mono_null (t := ∅) (fun y hy ↦ hxd hy.1.1) (by simp)

/-! ## Local integrability -/

theorem aestronglyMeasurable_log_norm {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) :
    AEStronglyMeasurable (fun z ↦ Real.log ‖h z‖) (volume.restrict (bidisc : Set (ℂ × ℂ))) :=
  (Real.measurable_log.comp_aemeasurable
    (hh.continuousOn.aestronglyMeasurable measurableSet_bidisc).norm.aemeasurable
    ).aestronglyMeasurable

/-- The key estimate: `log |h|` is integrable on a polydisc whose centre is not a zero of `h`. -/
theorem integrableOn_log_norm_closedBall {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    {p : ℂ × ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hsub : ball p R ⊆ bidisc)
    (hp : h p ≠ 0) : IntegrableOn (fun z ↦ Real.log ‖h z‖) (closedBall p r) := by
  have hcb : closedBall p r ⊆ (bidisc : Set (ℂ × ℂ)) := (closedBall_subset_ball hrR).trans hsub
  have hpb : p ∈ (bidisc : Set (ℂ × ℂ)) := hcb (mem_closedBall_self hr.le)
  have hprod : closedBall p r = closedBall p.1 r ×ˢ closedBall p.2 r :=
    (closedBall_prod_same p.1 p.2 r).symm
  have hms : AEStronglyMeasurable (fun z ↦ Real.log ‖h z‖) (volume.restrict (closedBall p r)) :=
    (aestronglyMeasurable_log_norm hh).mono_measure (Measure.restrict_mono hcb le_rfl)
  refine ⟨hms, ?_⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    (hh.continuousOn.mono hcb)
  set M := max M₀ 1
  have h2sub : closedBall p.2 r ⊆ disc := fun y hy ↦
    (hcb (by rw [hprod]; exact ⟨mem_closedBall_self hr.le, hy⟩ : (p.1, y) ∈ closedBall p r)).2
  have hne := order_ne_top (analyticOnNhd_snd hh hpb.1) hpb.2 hp
  have hint2 : IntegrableOn (fun y ↦ Real.log ‖h (p.1, y)‖) (closedBall p.2 r) :=
    (locallyIntegrableOn_log_norm isOpen_disc (analyticOnNhd_snd hh hpb.1)
      hne).integrableOn_compact_subset h2sub (isCompact_closedBall _ _)
  have hcst : IntegrableOn (fun _ : ℂ ↦ 2 * Real.log M) (closedBall p.2 r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hae0 : ∀ᵐ y ∂(volume.restrict (closedBall p.2 r)), h (p.1, y) ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset h2sub
      (ae_disc_ne_zero (analyticOnNhd_snd hh hpb.1) hpb.2 hp)
  have hfin := ((hcst.sub hint2).const_mul (π * r ^ 2)).lintegral_lt_top
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ hfin
  rw [hprod, Measure.volume_eq_prod, ← Measure.prod_restrict] at hms ⊢
  rw [lintegral_prod_symm _ hms.eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [hae0, ae_restrict_mem measurableSet_closedBall] with y hy hyb
  have hbR : ∀ x ∈ ball p.1 R, (x, y) ∈ ball p R := fun x hx ↦ by
    rw [← ball_prod_same]; exact ⟨hx, closedBall_subset_ball hrR hyb⟩
  refine lintegral_abs_log_norm_le hr hrR (le_max_right M₀ 1) ?_ hy fun x hx ↦ ?_
  · exact (analyticOnNhd_fst hh (h2sub hyb)).mono fun x hx ↦ (hsub (hbR x hx)).1
  · exact (hM₀ (x, y) (by rw [hprod]; exact ⟨hx, hyb⟩)).trans (le_max_left _ _)

/-- **`log |h| ∈ L¹_loc(D²)`.** -/
theorem locallyIntegrableOn_log_norm_bidisc {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) : LocallyIntegrableOn (fun z ↦ Real.log ‖h z‖) bidisc := by
  intro a ha
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 bidisc.isOpen a ha
  obtain ⟨p, hp, hp0⟩ := exists_ne_zero_near hh h0 (r := s / 4) (by positivity)
    ((ball_subset_ball (by linarith)).trans hsub)
  have hd : dist p a < s / 4 := hp
  refine ⟨ball a (s / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (by positivity)), ?_⟩
  refine (integrableOn_log_norm_closedBall hh (r := s / 2) (R := 3 * s / 4) (by positivity)
    (by linarith) ((ball_subset_ball' (by linarith)).trans hsub) hp0).mono_set ?_
  exact (ball_subset_ball' (by rw [dist_comm]; linarith)).trans ball_subset_closedBall

end ZB
