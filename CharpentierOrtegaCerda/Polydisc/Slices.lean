/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# M02 helpers — slices, the one-variable maximum principle, Lipschitz bounds on polydiscs

Helper statements for `CharpentierOrtegaCerda/Polydisc.lean` (blueprint `M02_Polydisc.md`, §4):

* the slices `w ↦ f (w, b)`, `w ↦ f (a, w)` of a complex differentiable function of two
  variables are complex differentiable;
* the maximum principle on a closed disc `|w| ≤ r` centred at `0` (also for `r = 0`), for a
  function complex differentiable at every point of the closed disc;
* the Lipschitz bound `C / r` on `D(c, r)` for a function bounded by `C` on `D̄(c, 2r)` (Cauchy
  estimate), and its two-variable version `2 C / r` on a polydisc (one variable at a time).
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- The first slice of a complex differentiable function of two variables is complex
differentiable. -/
theorem differentiableAt_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (w, b)) a :=
  hf.comp a (differentiableAt_id.prodMk (differentiableAt_const b))

/-- The second slice of a complex differentiable function of two variables is complex
differentiable. -/
theorem differentiableAt_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (a, w)) b :=
  hf.comp b ((differentiableAt_const a).prodMk differentiableAt_id)

/-- **Maximum principle on a closed disc** `|w| ≤ r` (one variable; `r = 0` allowed).  If `g` is
complex differentiable at every point of the closed disc and `‖g‖ ≤ C` on the circle `|w| = r`,
then `‖g‖ ≤ C` on the closed disc. -/
theorem norm_le_of_forall_mem_sphere_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {r C : ℝ}
    (hg : ∀ w : ℂ, ‖w‖ ≤ r → DifferentiableAt ℂ g w) (hC : ∀ w : ℂ, ‖w‖ = r → ‖g w‖ ≤ C)
    {w : ℂ} (hw : ‖w‖ ≤ r) : ‖g w‖ ≤ C := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hC w (le_antisymm hw (norm_nonneg w))
  have hd : DiffContOnCl ℂ g (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ (hg z ?_).differentiableWithinAt
    rw [closure_ball 0 hr, mem_closedBall_zero_iff] at hz
    exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz ↦ ?_) ?_
  · rw [frontier_ball 0 hr, mem_sphere_zero_iff_norm] at hz
    exact hC z hz
  · rw [closure_ball 0 hr, mem_closedBall_zero_iff]
    exact hw

/-- **Lipschitz bound from the Cauchy estimate** (one variable).  If `g` is complex differentiable
on the closed disc `D̄(c, 2r)` and bounded by `C` there, then `g` is `C / r`-Lipschitz on the open
disc `D(c, r)`. -/
theorem norm_sub_le_of_ball {g : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hg : ∀ w ∈ closedBall c (2 * r), DifferentiableAt ℂ g w)
    (hC : ∀ w ∈ closedBall c (2 * r), ‖g w‖ ≤ C) {a a' : ℂ} (ha : a ∈ ball c r)
    (ha' : a' ∈ ball c r) : ‖g a - g a'‖ ≤ C / r * ‖a - a'‖ := by
  have hsub : ∀ y ∈ ball c r, closedBall y r ⊆ closedBall c (2 * r) := by
    intro y hy w hw
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle w y c]
  have hderiv : ∀ y ∈ ball c r, ‖deriv g y‖ ≤ C / r := by
    intro y hy
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ (fun w hw ↦
      hC w (hsub y hy (sphere_subset_closedBall hw)))
    exact DifferentiableOn.diffContOnCl_ball (U := closedBall c (2 * r))
      (fun w hw ↦ (hg w hw).differentiableWithinAt) (hsub y hy)
  exact (convex_ball c r).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ hg y (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy))
    hderiv ha' ha

/-- **Lipschitz bound on a polydisc** (two variables).  If `g` is holomorphic on an open set
containing the closed polydisc `D̄(x, 2r)` (sup norm) and bounded by `C` there, then `g` is
`2 C / r`-Lipschitz on the open polydisc `D(x, r)`. -/
theorem norm_sub_le_of_polydisc {g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {x : ℂ × ℂ} {r C : ℝ} (hr : 0 < r)
    (hsub : closedBall x (2 * r) ⊆ U) (hC : ∀ y ∈ closedBall x (2 * r), ‖g y‖ ≤ C)
    {y y' : ℂ × ℂ} (hy : y ∈ ball x r) (hy' : y' ∈ ball x r) :
    ‖g y - g y'‖ ≤ 2 * (C / r) * ‖y - y'‖ := by
  have hmem : ∀ a b : ℂ, a ∈ closedBall x.1 (2 * r) → b ∈ closedBall x.2 (2 * r) →
      (a, b) ∈ closedBall x (2 * r) := fun a b ha hb ↦ by
    rw [← closedBall_prod_same]; exact ⟨ha, hb⟩
  have hball : ∀ p : ℂ × ℂ, p ∈ ball x r → p.1 ∈ ball x.1 r ∧ p.2 ∈ ball x.2 r := fun p hp ↦ by
    rw [← ball_prod_same] at hp; exact hp
  have hcl : ∀ {c : ℂ} {w : ℂ}, w ∈ ball c r → w ∈ closedBall c (2 * r) := fun hw ↦
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw
  have hdiff : ∀ p ∈ closedBall x (2 * r), DifferentiableAt ℂ g p := fun p hp ↦
    hg.differentiableAt (hU.mem_nhds (hsub hp))
  obtain ⟨hy1, hy2⟩ := hball y hy
  obtain ⟨hy1', hy2'⟩ := hball y' hy'
  -- first variable at height `y.2`
  have e1 : ‖g (y.1, y.2) - g (y'.1, y.2)‖ ≤ C / r * ‖y.1 - y'.1‖ :=
    norm_sub_le_of_ball (g := fun w ↦ g (w, y.2)) hr
      (fun w hw ↦ (hdiff _ (hmem w y.2 hw (hcl hy2))).comp w
        (differentiableAt_id.prodMk (differentiableAt_const _)))
      (fun w hw ↦ hC _ (hmem w y.2 hw (hcl hy2))) hy1 hy1'
  have e2 : ‖g (y'.1, y.2) - g (y'.1, y'.2)‖ ≤ C / r * ‖y.2 - y'.2‖ :=
    norm_sub_le_of_ball (g := fun w ↦ g (y'.1, w)) hr
      (fun w hw ↦ (hdiff _ (hmem y'.1 w (hcl hy1') hw)).comp w
        ((differentiableAt_const _).prodMk differentiableAt_id))
      (fun w hw ↦ hC _ (hmem y'.1 w (hcl hy1') hw)) hy2 hy2'
  have hC0 : 0 ≤ C / r := by
    have := hC x (mem_closedBall_self (by linarith))
    exact div_nonneg ((norm_nonneg _).trans this) hr.le
  have n1 : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := norm_fst_le (y - y')
  have n2 : ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := norm_snd_le (y - y')
  calc ‖g y - g y'‖ = ‖(g (y.1, y.2) - g (y'.1, y.2)) + (g (y'.1, y.2) - g (y'.1, y'.2))‖ := by
        congr 1; abel
    _ ≤ C / r * ‖y.1 - y'.1‖ + C / r * ‖y.2 - y'.2‖ := (norm_add_le _ _).trans (add_le_add e1 e2)
    _ ≤ C / r * ‖y - y'‖ + C / r * ‖y - y'‖ := by gcongr
    _ = 2 * (C / r) * ‖y - y'‖ := by ring

end COC
