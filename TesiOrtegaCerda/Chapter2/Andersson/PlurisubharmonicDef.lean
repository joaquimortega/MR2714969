/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import TesiOrtegaCerda.Chapter2.Andersson.CurrentDefs

/-!
# The two definitions of plurisubharmonic function agree

`Tesi.Andersson.IsPlurisubharmonicOn` follows the definition of the thesis, by complex lines, with
the upper semicontinuity that it leaves out and with the mean value inequality for all discs in the
set, not only for small ones (equivalent by a standard theorem); `Complex.IsPlurisubharmonicOn` is
the one of PaperLib.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Tesi.Andersson

/-- The definition of plurisubharmonic function used here agrees with the one of PaperLib. -/
theorem isPlurisubharmonicOn_iff (Ω : Set (ℂ × ℂ)) (u : ℂ × ℂ → EReal) :
    IsPlurisubharmonicOn Ω u ↔ Complex.IsPlurisubharmonicOn u Ω := by
  have h2 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simp [Real.pi_pos]
  constructor
  · refine fun h ↦ ⟨fun z hz ↦ ?_, h.upperSemicontinuousOn, fun z _ v hv M hM ↦ ?_⟩
    · simpa using (h.subharmonicOn_line z 0).lt_top 0 (by simpa using hz)
    · rw [ENNReal.inv_mul_le_iff h2 ENNReal.ofReal_ne_top]
      have := (h.subharmonicOn_line z v).submean 0 1 one_pos
          (fun ζ hζ ↦ hv ⟨ζ, hζ, rfl⟩) M fun w hw ↦ by
        rw [← abs_one (α := ℝ), ← image_circleMap_Ioc] at hw
        obtain ⟨t, ht, rfl⟩ := hw
        exact hM t ht
      simpa using this
  · refine fun h ↦ ⟨h.2.1, fun z v ↦
      ⟨fun l hl y hy ↦ ?_, fun l hl ↦ h.1 _ hl, fun l r hr hd M hM ↦ ?_⟩⟩
    · have hc : ContinuousWithinAt (fun l : ℂ ↦ z + l • v) {l : ℂ | z + l • v ∈ Ω} l := by fun_prop
      exact (hc.tendsto_nhdsWithin fun _ hx ↦ hx).eventually (h.2.1 _ hl y hy)
    · have e : ∀ ζ : ℂ, (z + l • v) + ζ • ((r : ℂ) • v) = z + (l + r * ζ) • v := fun ζ ↦ by
        module
      have e2 : ∀ t, l + r * circleMap 0 1 t = circleMap l r t := fun t ↦ by simp [circleMap]
      have := h.2.2 (z + l • v) (hd (mem_closedBall_self hr.le)) ((r : ℂ) • v) (by
        rintro _ ⟨ζ, hζ, rfl⟩
        simp only [e]
        refine hd ?_
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (by simpa using hζ)) M (fun t _ ↦ by
        rw [e, e2]; exact hM _ (circleMap_mem_sphere l hr.le t))
      rw [ENNReal.inv_mul_le_iff h2 ENNReal.ofReal_ne_top] at this
      simpa only [e, e2] using this

end Tesi.Andersson
