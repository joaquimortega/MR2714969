/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Theorem34
public import ZeroSetsBidisk.ZeroVarieties

/-!
# Corollary 3.5

A zero variety satisfying the cylinder condition is the zero variety of a function of `A^{-∞}(D²)`.

## Implementation notes, Part D

* NOTEBOOK. The variety is given by a global holomorphic function `h ≢ 0` of the bidisc, and the
  integral over `V` is taken against `θ₁₁ + θ₂₂`, its area measure with multiplicities up to a
  constant factor.
* SIMPLIFICATION. The bound of `|f|`, obtained almost everywhere, holds everywhere by continuity; no
  sub-mean value property is needed.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace Tesi.Growth

variable {Θ : ZB.ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-- A holomorphic function with `log |f| ≤ C log (e / δ)` almost everywhere is in `A^{-∞}`. -/
theorem memAInfty_of_growthBound {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f ZB.bidisc)
    (h : GrowthBound fun z ↦ Real.log ‖f z‖) : MemAInfty f := by
  obtain ⟨C, hC⟩ := h
  set n : ℕ := ⌈C⌉₊
  have hrho : Continuous ZB.rho := by unfold ZB.rho; fun_prop
  have hδ : Continuous deltaTop := (hrho.comp continuous_fst).min (hrho.comp continuous_snd)
  have hpos : ∀ z ∈ ZB.bidisc, 0 < deltaTop z ∧ deltaTop z ≤ 1 := fun z hz ↦
    ⟨lt_min (rho_pos_of_mem hz.1) (rho_pos_of_mem hz.2), (min_le_left _ _).trans (rho_le_one _)⟩
  have hae : ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)),
      ‖f z‖ * deltaTop z ^ n ≤ Real.exp n := by
    filter_upwards [hC, ae_restrict_mem ZB.bidisc.isOpen.measurableSet] with z hz hzb
    obtain ⟨h0, h1⟩ := hpos z hzb
    rcases eq_or_ne ‖f z‖ 0 with hf0 | hf0
    · rw [hf0, zero_mul]; positivity
    have hf1 : 0 < ‖f z‖ := (norm_nonneg _).lt_of_ne' hf0
    have hL : 0 ≤ Real.log (Real.exp 1 / deltaTop z) := by
      rw [Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp]
      linarith [Real.log_nonpos h0.le h1]
    have h2 := hz.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) hL)
    rw [Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp] at h2
    rw [← Real.log_le_log_iff (mul_pos hf1 (pow_pos h0 n)) (Real.exp_pos _),
      Real.log_mul hf0 (pow_ne_zero n h0.ne'), Real.log_pow, Real.log_exp]
    linear_combination h2
  have hc : ContinuousOn (fun z ↦ ‖f z‖ * deltaTop z ^ n) ZB.bidisc :=
    hf.continuousOn.norm.mul (hδ.pow n).continuousOn
  have hall : ∀ z ∈ ZB.bidisc, ‖f z‖ * deltaTop z ^ n ≤ Real.exp n := by
    have hmin : (fun z ↦ min (‖f z‖ * deltaTop z ^ n) (Real.exp n))
        =ᵐ[volume.restrict (ZB.bidisc : Set (ℂ × ℂ))] fun z ↦ ‖f z‖ * deltaTop z ^ n := by
      filter_upwards [hae] with z hz
      exact min_eq_left hz
    intro z hz
    have := Measure.eqOn_open_of_ae_eq hmin ZB.bidisc.isOpen (hc.inf continuousOn_const) hc hz
    exact min_eq_left_iff.1 this
  refine ⟨hf, Real.exp n, n, fun z hz ↦ ?_⟩
  rw [le_div_iff₀ (pow_pos (hpos z hz).1 n)]
  exact hall z hz

/-- **Corollary 3.5**, for the zero variety `V`, with multiplicities, of a holomorphic function
`h ≢ 0` in the bidisc. The current of `V` is `i∂∂̄ log |h|`, and `θ₁₁ + θ₂₂` is the area measure of
`V` up to a constant factor. -/
theorem corollary3_5' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h ZB.bidisc)
    (h0 : ∃ z ∈ ZB.bidisc, h z ≠ 0) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖)
    (hH : ZB.IsDensity Θ σ H) {C : ℝ} (hC : CylinderCondition σ H C) :
    ∃ f, ZB.SameZeros f h ∧ MemAInfty f := by
  obtain ⟨u, hu, C', hC'⟩ := theorem3_4' hH hC
  have hu' : ZB.IsSolution (ZB.logCurrent h hh h0) u :=
    ⟨hu.locallyIntegrableOn, fun j k φ ↦ by
      rw [(ZB.isSolution_logCurrent hh h0).coeff_eq, ← hΘ.coeff_eq, hu.coeff_eq]⟩
  obtain ⟨f, hf, hfu⟩ := ZB.exists_sameZeros_of_isSolution hh h0 hu'
  refine ⟨f, hf, memAInfty_of_growthBound hf.1 ⟨C', ?_⟩⟩
  filter_upwards [hC', hfu] with z hz he
  rwa [he]

end Tesi.Growth
