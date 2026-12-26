/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Dilations of the plane

Integrals, local integrability and null sets under `z ↦ ρ z`, `ρ > 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace Tesi

private lemma finrank_two : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex

/-- Integrals under a dilation. -/
lemma integral_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ}
    (hρ : 0 < ρ) (g : ℂ → F) : ∫ z, g ((ρ : ℂ) * z) = (ρ ^ 2)⁻¹ • ∫ z, g z := by
  have h := Measure.integral_comp_smul (volume : Measure ℂ) g ρ
  rw [finrank_two, abs_of_pos (by positivity)] at h
  simpa only [Complex.real_smul] using h

/-- Integrals of nonnegative functions under a dilation. -/
lemma lintegral_scale {ρ : ℝ} (hρ : 0 < ρ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g ((ρ : ℂ) * z) = ENNReal.ofReal (ρ ^ 2)⁻¹ * ∫⁻ z, g z := by
  have h := Measure.lintegral_comp_smul (volume : Measure ℂ) g (r := ρ)
  rw [finrank_two, abs_of_pos (by positivity)] at h
  simpa only [Complex.real_smul] using h hρ.ne'

/-- Local integrability is preserved by dilations. -/
lemma locallyIntegrable_scale {F : Type*} [NormedAddCommGroup F] {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → F} (hg : LocallyIntegrable g) : LocallyIntegrable fun z ↦ g ((ρ : ℂ) * z) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h := (locallyIntegrable_map_homeomorph (Homeomorph.mulLeft₀ (ρ : ℂ) hρ') (f := g)
    (μ := volume)).1
  refine h ?_
  have e : Measure.map (Homeomorph.mulLeft₀ (ρ : ℂ) hρ') volume =
      ENNReal.ofReal (ρ ^ 2)⁻¹ • (volume : Measure ℂ) := by
    have h1 := Measure.map_addHaar_smul (volume : Measure ℂ) hρ.ne'
    rw [finrank_two, abs_of_pos (by positivity)] at h1
    rw [← h1]
    congr 1
  rw [e]
  intro x
  obtain ⟨s, hs, hi⟩ := hg x
  refine ⟨s, hs, ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact Integrable.smul_measure hi ENNReal.ofReal_ne_top

/-- A dilation preserves null sets. -/
lemma quasiMeasurePreserving_scale {ρ : ℝ} (hρ : 0 < ρ) :
    QuasiMeasurePreserving (fun z : ℂ ↦ (ρ : ℂ) * z) :=
  ⟨by fun_prop, by
    have h1 := Measure.map_addHaar_smul (volume : Measure ℂ) hρ.ne'
    simp only [Complex.real_smul] at h1
    rw [h1]
    exact Measure.smul_absolutelyContinuous⟩

end Tesi
