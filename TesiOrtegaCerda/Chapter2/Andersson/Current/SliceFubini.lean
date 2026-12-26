/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Fubini

/-!
# Andersson's formula for currents: Fubini for the slice term

`∫ φ(z) ∫ a(w, z₁) G(w, z₂) dκ(z₂)(w) dm(z) = ∫∫ (∫ a(w, x) φ(x, y) dm(x)) G(w, y) dκ(y)(w) dm(y)`
(blueprint `M50_GeneralData.md`, step C4).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

variable {a : ℂ → ℂ → ℂ} {p : ℕ} {r : ℝ} {φ G : ℂ × ℂ → ℂ} {κ : Kernel ℂ ℂ}
  [IsSFiniteKernel κ]

lemma stronglyMeasurable_slice (ha : NiceKer a p) (hG : Measurable G) :
    StronglyMeasurable fun z : ℂ × ℂ ↦ ∫ w, a w z.1 * G (w, z.2) ∂(κ z.2) := by
  have h : StronglyMeasurable fun x : (ℂ × ℂ) × ℂ ↦ a x.2 x.1.1 * G (x.2, x.1.2) :=
    ((ha.meas.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hG.comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
  exact StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd) h

/-- The slice term is integrable in `z`. -/
lemma integrableOn_slice (ha : NiceKer a p) (hG : Measurable G)
    (hfin : ∫⁻ z in box r, ∫⁻ w, ‖a w z.1 * G (w, z.2)‖ₑ ∂(κ z.2) < ∞) :
    IntegrableOn (fun z : ℂ × ℂ ↦ ∫ w, a w z.1 * G (w, z.2) ∂(κ z.2)) (box r) :=
  ⟨(stronglyMeasurable_slice ha hG).aestronglyMeasurable,
    (lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _).trans_lt hfin⟩

/-- Fubini for the slice term, against a test function. -/
lemma integral_mul_slice (ha : NiceKer a p) (hG : Measurable G) (hφ : Continuous φ)
    (hs : ∀ z ∉ box r, φ z = 0) (hr : r < 1)
    (hfin : ∫⁻ z in box r, ∫⁻ w, ‖a w z.1 * G (w, z.2)‖ₑ ∂(κ z.2) < ∞) :
    ∫ z in box r, φ z * ∫ w, a w z.1 * G (w, z.2) ∂(κ z.2)
      = ∫ y in disc, ∫ w, sliceInt a φ (w, y) * G (w, y) ∂(κ y) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_support hφ hs
  have hm : ∀ y, Measurable fun q : ℂ × ℂ ↦ a q.2 q.1 * G (q.2, y) := fun y ↦
    (ha.meas.comp measurable_swap).mul (hG.comp (measurable_snd.prodMk measurable_const))
  have hout : IntegrableOn (fun z : ℂ × ℂ ↦ φ z * ∫ w, a w z.1 * G (w, z.2) ∂(κ z.2)) (box r) :=
    (integrableOn_slice ha hG hfin).bdd_mul (c := M) hφ.aestronglyMeasurable (ae_of_all _ hM)
  have hbox : (volume.restrict (box r) : Measure (ℂ × ℂ))
      = (volume.restrict (closedBall (0 : ℂ) r)).prod (volume.restrict (closedBall (0 : ℂ) r)) := by
    rw [box, Measure.volume_eq_prod, Measure.prod_restrict]
  have h2 : ∀ᵐ y ∂volume.restrict (closedBall (0 : ℂ) r),
      ∫⁻ x in closedBall (0 : ℂ) r, ∫⁻ w, ‖a w x * G (w, y)‖ₑ ∂(κ y) < ∞ := by
    have hmm : Measurable fun z : ℂ × ℂ ↦ ∫⁻ w, ‖a w z.1 * G (w, z.2)‖ₑ ∂(κ z.2) := by
      have h : Measurable fun x : (ℂ × ℂ) × ℂ ↦ ‖a x.2 x.1.1 * G (x.2, x.1.2)‖ₑ :=
        ((ha.meas.comp (measurable_snd.prodMk measurable_fst.fst)).mul
          (hG.comp (measurable_snd.prodMk measurable_fst.snd))).eNorm
      exact Measurable.lintegral_kernel_prod_right (κ := κ.comap Prod.snd measurable_snd) h
    rw [hbox, lintegral_prod_symm _ hmm.aemeasurable] at hfin
    exact ae_lt_top (hmm.lintegral_prod_left') hfin.ne
  have key : ∀ᵐ y ∂volume.restrict (closedBall (0 : ℂ) r),
      ∫ x in closedBall (0 : ℂ) r, φ (x, y) * ∫ w, a w x * G (w, y) ∂(κ y)
        = ∫ w, sliceInt a φ (w, y) * G (w, y) ∂(κ y) := by
    filter_upwards [h2] with y hy
    have h0 : Integrable (fun q : ℂ × ℂ ↦ a q.2 q.1 * G (q.2, y))
        ((volume.restrict (closedBall (0 : ℂ) r)).prod (κ y)) := by
      refine ⟨(hm y).aestronglyMeasurable, ?_⟩
      change ∫⁻ q, ‖a q.2 q.1 * G (q.2, y)‖ₑ
        ∂((volume.restrict (closedBall (0 : ℂ) r)).prod (κ y)) < ∞
      rw [lintegral_prod _ (hm y).eNorm.aemeasurable]
      exact hy
    have h1 : Integrable (Function.uncurry fun x w : ℂ ↦ φ (x, y) * (a w x * G (w, y)))
        ((volume.restrict (closedBall (0 : ℂ) r)).prod (κ y)) := by
      have hc : Continuous fun q : ℂ × ℂ ↦ φ (q.1, y) := by fun_prop
      exact h0.bdd_mul (c := M) hc.aestronglyMeasurable (ae_of_all _ fun q ↦ hM _)
    simp only [← integral_const_mul]
    rw [integral_integral_swap h1]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [sliceInt_eq_setIntegral hs, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  rw [IntegrableOn, hbox] at hout
  rw [hbox, integral_prod_symm _ hout, integral_congr_ae key]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_disc
    (closedBall_subset_ball hr) fun y hy ↦ ?_).symm
  have h0 : ∀ w, sliceInt a φ (w, y) = 0 := fun w ↦ by
    rw [sliceInt]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    change a w x * φ (x, y) = 0
    rw [hs (x, y) fun h ↦ hy.2 h.2, mul_zero]
  simp [h0]

end Tesi.Andersson
