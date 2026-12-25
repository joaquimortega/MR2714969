/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# Helpers for Amar's example

The restriction `ξ ↦ h (ξ², ξ)` to the curve `{z₁ = z₂²}` and a square root on the disc
(blueprint `M12_Examples.md`, §3.6–§3.7).
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- A fixed square root, `csq a = a ^ (1/2)`. -/
noncomputable def csq (a : ℂ) : ℂ := a ^ (2⁻¹ : ℂ)

theorem csq_sq (a : ℂ) : csq a ^ 2 = a := by
  unfold csq
  exact Complex.cpow_nat_inv_pow a two_ne_zero

theorem norm_csq_sq (a : ℂ) : ‖csq a‖ ^ 2 = ‖a‖ := by
  rw [← norm_pow, csq_sq]

theorem csq_injective : Function.Injective csq := fun a b h ↦ by
  rw [← csq_sq a, ← csq_sq b, h]

theorem norm_csq_lt_one {a : ℂ} (ha : ‖a‖ < 1) : ‖csq a‖ < 1 := by
  have := norm_csq_sq a
  nlinarith [norm_nonneg (csq a)]

/-- `1 - |a| ≤ 2 (1 - |√a|)`. -/
theorem one_sub_norm_le_two_mul_csq (a : ℂ) (ha : ‖a‖ < 1) :
    1 - ‖a‖ ≤ 2 * (1 - ‖csq a‖) := by
  have h1 := norm_csq_sq a
  have h2 := norm_csq_lt_one ha
  nlinarith [norm_nonneg (csq a)]

/-- The curve `ξ ↦ (ξ², ξ)` maps the unit disc into the bidisc. -/
theorem mapsTo_sq_id : MapsTo (fun ξ : ℂ ↦ ((ξ ^ 2, ξ) : ℂ × ℂ)) (ball 0 1) (ball 0 1) :=
  fun ξ hξ ↦ by
    have h : ‖ξ‖ < 1 := mem_ball_zero_iff.1 hξ
    simp [Prod.norm_def, h]

/-- Restriction of a bounded holomorphic function to the curve `{z₁ = z₂²}`. -/
theorem restrict_curve {h : ℂ × ℂ → ℂ} (hh : IsBoundedHolomorphicOn h (ball 0 1)) :
    DifferentiableOn ℂ (fun ξ : ℂ ↦ h (ξ ^ 2, ξ)) (ball 0 1) ∧
      ∃ C : ℝ, ∀ ξ ∈ ball (0 : ℂ) 1, ‖h (ξ ^ 2, ξ)‖ ≤ C := by
  obtain ⟨hd, C, hC⟩ := hh
  exact ⟨hd.comp (by fun_prop) mapsTo_sq_id, C, fun ξ hξ ↦ hC _ (mapsTo_sq_id hξ)⟩

/-- Orders along the curve: if `Hf = U · f(ξ²)` on the disc with `U` a unit, then
`ord_{ζ²} f ≤ ord_ζ Hf`. -/
theorem analyticOrderAt_le_of_eq_mul {f Hf U : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hU : AnalyticOnNhd ℂ U (ball 0 1)) (hU0 : ∀ ξ ∈ ball (0 : ℂ) 1, U ξ ≠ 0)
    (hHf : ∀ ξ ∈ ball (0 : ℂ) 1, Hf ξ = U ξ * f (ξ ^ 2)) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    analyticOrderAt f (ζ ^ 2) ≤ analyticOrderAt Hf ζ := by
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by
    have h : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero
  have hg : AnalyticAt ℂ (fun ξ : ℂ ↦ ξ ^ 2) ζ := by fun_prop
  have hfa : AnalyticAt ℂ f ((fun ξ : ℂ ↦ ξ ^ 2) ζ) := hf _ hζ2
  have hcomp : AnalyticAt ℂ (f ∘ fun ξ : ℂ ↦ ξ ^ 2) ζ := AnalyticAt.comp_of_eq hfa hg rfl
  have hev : Hf =ᶠ[𝓝 ζ] U * (f ∘ fun ξ : ℂ ↦ ξ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with ξ hξ
    exact hHf ξ hξ
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (hU ζ hζ) hcomp,
    (hU ζ hζ).analyticOrderAt_eq_zero.2 (hU0 ζ hζ), zero_add,
    AnalyticAt.analyticOrderAt_comp (g := fun ξ : ℂ ↦ ξ ^ 2) (z₀ := ζ) hfa hg]
  have hk : analyticOrderAt (fun ξ : ℂ ↦ ξ ^ 2 - (fun ξ : ℂ ↦ ξ ^ 2) ζ) ζ ≠ 0 :=
    (by fun_prop : AnalyticAt ℂ (fun ξ : ℂ ↦ ξ ^ 2 - (fun ξ : ℂ ↦ ξ ^ 2) ζ) ζ
      ).analyticOrderAt_ne_zero.2 (by simp)
  exact le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.2 hk)

end COC
