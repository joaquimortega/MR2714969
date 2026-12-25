/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import CharpentierOrtegaCerda.OneVar
public import CharpentierOrtegaCerda.OneVar.Jensen

/-!
# M06 — Lemma 2, one-variable tools

One-variable facts used in the proof of Lemma 2 (blueprint `M06_Lemma2.md`, §4):

* `zeroCount_eq_of_forall_ne_zero_min_max`: the zero count does not change across a closed annulus
  without zeros, radii in either order (symmetric form of `zeroCount_eq_of_forall_ne_zero` of
  `Basic.lean`);
* `circleAverage_log_norm_sub_of_nonneg`: Jensen's formula on an annulus without zeros, for radii
  in either order and allowing radius `0` (where it is the mean value property of the harmonic
  function `log |g|`).

Also used: `zeroCount_of_nonpos`, `analyticOrderNatAt_eq_zero_of_ne_zero`,
`zeroCount_eq_of_forall_ne_zero` (`Basic.lean`, M00) and the monotonicity of circle means
`circleAverage_log_norm_mono` (`OneVar/Jensen.lean`, M03; a proof is in `M06_Lemma2.md`,
Appendix).  These are variants of contract lemmas of M00 and M03; they can be moved to
`OneVar/` later.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- The zero count does not change across a closed annulus without zeros (radii in either
order). -/
theorem zeroCount_eq_of_forall_ne_zero_min_max {g : ℂ → ℂ} {ρ ρ' : ℝ}
    (hne : ∀ w : ℂ, min ρ ρ' ≤ ‖w‖ → ‖w‖ ≤ max ρ ρ' → g w ≠ 0) :
    zeroCount g ρ = zeroCount g ρ' := by
  unfold zeroCount
  apply finsum_mem_inter_support_eq'
  intro x hx
  have hgx : g x = 0 := by
    by_contra h
    exact hx (analyticOrderNatAt_eq_zero_of_ne_zero h)
  simp only [mem_ball_zero_iff]
  constructor
  · intro h1; by_contra h2; push Not at h2
    exact hne x (min_le_iff.2 (Or.inr h2)) (le_max_iff.2 (Or.inl h1.le)) hgx
  · intro h1; by_contra h2; push Not at h2
    exact hne x (min_le_iff.2 (Or.inl h2)) (le_max_iff.2 (Or.inr h1.le)) hgx

/-- **Jensen's formula on an annulus, signed version.**  For radii `ρ, ρ' ≥ 0` in either order,
if `g` is holomorphic on a neighbourhood of the closed disc of radius `max ρ ρ'` and has no zeros
in the closed annulus `min ρ ρ' ≤ |w| ≤ max ρ ρ'`, then
`∫_{T_{ρ'}} log |g| dσ - ∫_{T_ρ} log |g| dσ = (number of zeros in D_ρ) · log (ρ'/ρ)`.
(If one radius is `0` both sides vanish: mean value property, `Real.log 0 = 0`.) -/
theorem circleAverage_log_norm_sub_of_nonneg {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) (max ρ ρ') ⊆ U)
    (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, min ρ ρ' ≤ ‖w‖ → ‖w‖ ≤ max ρ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ) := by
  -- mean value property when the smaller radius is 0
  have mvp : min ρ ρ' = 0 → ∀ R, 0 ≤ R → R ≤ max ρ ρ' →
      Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R = Real.log ‖g 0‖ := by
    intro hmin R hR hRm
    have hsub : closedBall (0 : ℂ) |R| ⊆ closedBall 0 (max ρ ρ') := by
      rw [abs_of_nonneg hR]; exact closedBall_subset_closedBall hRm
    exact AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
      ((hg.analyticOnNhd hU).mono (hsub.trans hρU)) (fun u hu ↦ hne u
        (by rw [hmin]; exact norm_nonneg _) (by simpa using (hsub hu)))
  rcases le_total ρ ρ' with hle | hle
  · rcases eq_or_lt_of_le hρ with h0 | hpos
    · subst h0
      have hmin : min 0 ρ' = 0 := min_eq_left hρ'
      rw [mvp hmin ρ' hρ' (le_max_right _ _), mvp hmin 0 le_rfl (le_max_left _ _),
        zeroCount_of_nonpos _ le_rfl]
      simp
    · have := circleAverage_log_norm_sub hpos hle hU (by simpa [max_eq_right hle] using hρU) hg
        (fun w h1 h2 ↦ hne w (by simpa [min_eq_left hle] using h1)
          (by simpa [max_eq_right hle] using h2))
      exact this
  · rcases eq_or_lt_of_le hρ' with h0 | hpos
    · subst h0
      have hmin : min ρ 0 = 0 := min_eq_right hρ
      rw [mvp hmin ρ hρ (le_max_left _ _), mvp hmin 0 le_rfl (le_max_right _ _)]
      simp
    · have := circleAverage_log_norm_sub hpos hle hU (by simpa [max_eq_left hle] using hρU) hg
        (fun w h1 h2 ↦ hne w (by simpa [min_eq_right hle] using h1)
          (by simpa [max_eq_left hle] using h2))
      have hz : zeroCount g ρ' = zeroCount g ρ := zeroCount_eq_of_forall_ne_zero_min_max
        (fun w h1 h2 ↦ hne w (by rwa [min_comm]) (by rwa [max_comm]))
      rw [hz] at this
      have hlog : Real.log (ρ / ρ') = - Real.log (ρ' / ρ) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog] at this
      linarith

end COC
