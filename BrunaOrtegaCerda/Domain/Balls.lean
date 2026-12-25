/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Distance

/-!
# M05 — Bounded `C²` domains: uniform interior and exterior balls, the reflected point

See `blueprint/M05_Domains.md`, §§2–3.

A bounded `C²` domain (`IsC2Domain`) satisfies the **uniform two-sided ball condition**
(`HasUniformBalls Ω R`): at every boundary point `ξ` there is a unit vector `ν` (the outer normal)
with `B(ξ − Rν, R) ⊆ Ω` and `B(ξ + Rν, R) ∩ Ω = ∅`.  Everything else in M05 is derived from this
condition by elementary Euclidean geometry: the outer normal at a closest point `p` of `x` is
`(p − x)/δ(x)` (tangency), the closest-point map is `2`-Lipschitz on `{δ ≤ R/2}` (Federer), the
normal segments `ξ − hν` have `δ = h`, and the reflected point `z = 2p(x) − x` satisfies
`|x − z| = 2δ(x)` and `|z − y| ≥ δ(x)` for `y ∈ Ω` (used for the kernel of Theorems 3.3/3.4).

## Main declarations

* `BrOC.HasUniformBalls`, `BrOC.IsC2Domain.exists_hasUniformBalls`.
* `BrOC.sub_eq_bdist_smul_of_disjoint` (tangency), `BrOC.HasUniformBalls.dist_le_two_mul`
  (Lipschitz closest-point map), `BrOC.bdist_sub_smul` (normal segments; no ball condition
  needed).
* `BrOC.IsC2Domain.exists_reflection`: a measurable reflected point `z(x)`.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

/-- `Ω` satisfies the uniform interior and exterior ball condition with radius `R`: at every
boundary point `ξ` there is a unit vector `ν` with `B(ξ − Rν, R) ⊆ Ω` and `B(ξ + Rν, R) ∩ Ω = ∅`. -/
def HasUniformBalls (Ω : Set E) (R : ℝ) : Prop :=
  ∀ ξ ∈ frontier Ω, ∃ ν : E, ‖ν‖ = 1 ∧ ball (ξ - R • ν) R ⊆ Ω ∧ Disjoint (ball (ξ + R • ν) R) Ω

/-- Distance between two points on the same line through `a` with unit direction `ν`. -/
theorem dist_add_smul_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a ν : E)
    (hν : ‖ν‖ = 1) (u v : ℝ) : dist (a + u • ν) (a + v • ν) = |u - v| := by
  rw [dist_eq_norm, show a + u • ν - (a + v • ν) = (u - v) • ν by module, norm_smul, hν]
  simp

/-- The ball condition passes to smaller radii. -/
theorem HasUniformBalls.mono {R R' : ℝ} (h : HasUniformBalls Ω R) (hR' : R' ≤ R) :
    HasUniformBalls Ω R' := by
  intro ξ hξ
  obtain ⟨ν, hν, hin, hout⟩ := h ξ hξ
  have hd : dist (ξ + R' • ν) (ξ + R • ν) = R - R' := by
    rw [dist_add_smul_add_smul _ _ hν, abs_of_nonpos (by linarith)]
    ring
  have hd' : dist (ξ - R' • ν) (ξ - R • ν) = R - R' := by
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [dist_add_smul_add_smul _ _ hν, abs_of_nonneg (by linarith)]
    ring
  refine ⟨ν, hν, ?_, ?_⟩
  · exact (ball_subset_ball' (by rw [hd']; linarith)).trans hin
  · exact Disjoint.mono_left (ball_subset_ball' (by rw [hd]; linarith)) hout

/-! ### Basic properties of `C²` domains -/

theorem IsC2Domain.isOpen (hΩ : IsC2Domain Ω) : IsOpen Ω := by
  obtain ⟨-, ρ, hρ, rfl, -⟩ := hΩ
  exact isOpen_lt hρ.continuous continuous_const

theorem IsC2Domain.isBounded (hΩ : IsC2Domain Ω) : Bornology.IsBounded Ω :=
  hΩ.1

/-- A bounded set of a nontrivial normed space is not the whole space. -/
theorem IsC2Domain.ne_univ [Nontrivial E] (hΩ : IsC2Domain Ω) : Ω ≠ univ := by
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ E hΩ.1

/-! ### Geometry of closest points under the ball condition -/

/-- **Tangency.** If `p` is a closest point of `Ωᶜ` to `x` and the ball `B(p + Rν, R)` (`R > 0`,
`‖ν‖ = 1`) does not meet `Ω`, then `p − x = δ(x) ν`: the exterior ball at `p` lies on the
opposite side of the interior ball `B(x, δ(x))`. -/
theorem sub_eq_bdist_smul_of_disjoint {x p ν : E} {R : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    (hp : dist x p = bdist Ω x) (hdisj : Disjoint (ball (p + R • ν) R) Ω) :
    p - x = bdist Ω x • ν := by
  have hδ0 := bdist_nonneg Ω x
  rcases hδ0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_smul, sub_eq_zero]
    exact (dist_eq_zero.1 (hp.trans h0.symm)).symm
  have hball : ball x (bdist Ω x) ⊆ Ω := Metric.ball_infDist_compl_subset
  have h1 := (disjoint_ball_ball_iff hR hpos).1 (hdisj.mono_right hball)
  have hw : ‖p - x‖ = bdist Ω x := by rw [← hp, dist_comm, dist_eq_norm]
  have h2 : dist (p + R • ν) x = ‖(p - x) + R • ν‖ := by
    rw [dist_eq_norm]; congr 1; abel
  rw [h2] at h1
  have hRν : ‖R • ν‖ = R := by rw [norm_smul, hν, Real.norm_of_nonneg hR.le, mul_one]
  have h3 : (R + bdist Ω x) ^ 2 ≤ ‖(p - x) + R • ν‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [norm_add_sq_real, hw, hRν, inner_smul_right] at h3
  have : bdist Ω x ≤ inner ℝ (p - x) ν := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  have h4 : ‖(p - x) - bdist Ω x • ν‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hw, inner_smul_right, norm_smul, hν, Real.norm_of_nonneg hδ0]
    nlinarith
  have h5 : ‖(p - x) - bdist Ω x • ν‖ = 0 := by
    have := sq_nonneg ‖(p - x) - bdist Ω x • ν‖
    nlinarith [norm_nonneg ((p - x) - bdist Ω x • ν)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- One half of Federer's estimate: the interior ball at `p` does not contain `p'`. -/
private theorem federer_aux {x p p' ν : E} {R δ : ℝ} (hΩo : IsOpen Ω) (hR : 0 < R)
    (hν : ‖ν‖ = 1) (hin : ball (p - R • ν) R ⊆ Ω) (hp' : p' ∈ frontier Ω) (hδ : 0 ≤ δ)
    (htan : p - x = δ • ν) :
    0 ≤ δ * ‖p - p'‖ ^ 2 + 2 * R * inner ℝ (p' - p) (p - x) := by
  have hp'Ω : p' ∉ Ω := fun h => hΩo.inter_frontier_eq.subset ⟨h, hp'⟩
  have h1 : R ≤ ‖(p' - p) + R • ν‖ := by
    have : p' ∉ ball (p - R • ν) R := fun h => hp'Ω (hin h)
    rw [mem_ball, not_lt, dist_eq_norm] at this
    rwa [show (p' - p) + R • ν = p' - (p - R • ν) by abel]
  have hRν : ‖R • ν‖ = R := by rw [norm_smul, hν, Real.norm_of_nonneg hR.le, mul_one]
  have h2 : R ^ 2 ≤ ‖(p' - p) + R • ν‖ ^ 2 := pow_le_pow_left₀ hR.le h1 2
  rw [norm_add_sq_real, hRν, inner_smul_right, norm_sub_rev] at h2
  rw [htan, inner_smul_right]
  nlinarith [mul_nonneg hδ (show 0 ≤ ‖p - p'‖ ^ 2 + 2 * R * inner ℝ (p' - p) ν by nlinarith)]

/-- **The closest-point map is `2`-Lipschitz near the boundary** (Federer). If `p, p'` are closest
boundary points of `x, x'` and `δ(x), δ(x') ≤ R/2`, then `|p − p'| ≤ 2|x − x'|`. -/
theorem HasUniformBalls.dist_le_two_mul {R : ℝ} (hΩo : IsOpen Ω) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) {x x' p p' : E} (hp : p ∈ frontier Ω) (hp' : p' ∈ frontier Ω)
    (hxp : dist x p = bdist Ω x) (hxp' : dist x' p' = bdist Ω x') (hx : bdist Ω x ≤ R / 2)
    (hx' : bdist Ω x' ≤ R / 2) : dist p p' ≤ 2 * dist x x' := by
  obtain ⟨ν, hν, hin, hout⟩ := hb p hp
  obtain ⟨ν', hν', hin', hout'⟩ := hb p' hp'
  have htan := sub_eq_bdist_smul_of_disjoint hR hν hxp hout
  have htan' := sub_eq_bdist_smul_of_disjoint hR hν' hxp' hout'
  have hA := federer_aux hΩo hR hν hin hp' (bdist_nonneg Ω x) htan
  have hB := federer_aux hΩo hR hν' hin' hp (bdist_nonneg Ω x') htan'
  rw [norm_sub_rev p' p] at hB
  have hsum : inner ℝ (p' - p) (p - x) + inner ℝ (p - p') (p' - x') =
      -‖p - p'‖ ^ 2 + inner ℝ (p' - p) (x' - x) := by
    have e : p - p' = -(p' - p) := (neg_sub p' p).symm
    rw [e, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
      show p - x - (p' - x') = -(p' - p) + (x' - x) by abel, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_neg]
  have hcs : inner ℝ (p' - p) (x' - x) ≤ ‖p - p'‖ * dist x x' := by
    calc inner ℝ (p' - p) (x' - x) ≤ ‖p' - p‖ * ‖x' - x‖ := real_inner_le_norm _ _
      _ = ‖p - p'‖ * dist x x' := by rw [norm_sub_rev p' p, dist_comm, dist_eq_norm]
  have hD := norm_nonneg (p - p')
  have hmain : R * ‖p - p'‖ ^ 2 ≤ 2 * R * (‖p - p'‖ * dist x x') := by
    nlinarith [mul_nonneg hD hD,
      mul_nonneg (mul_nonneg hD hD) (show 0 ≤ R - bdist Ω x - bdist Ω x' by linarith)]
  have : ‖p - p'‖ * (‖p - p'‖ - 2 * dist x x') ≤ 0 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  rw [dist_eq_norm]
  rcases hD.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have := (mul_nonpos_iff_pos_imp_nonpos.1 this).1 hpos
    linarith

/-- **Normal segments.** If `B(ξ − Rν, R) ⊆ Ω` (`ξ ∈ ∂Ω`, `‖ν‖ = 1`, `Ω` open) and
`0 ≤ h ≤ R`, then `δ(ξ − hν) = h`. -/
theorem bdist_sub_smul {ξ ν : E} {R h : ℝ} (hΩo : IsOpen Ω) (hξ : ξ ∈ frontier Ω) (hν : ‖ν‖ = 1)
    (hin : ball (ξ - R • ν) R ⊆ Ω) (hh : 0 ≤ h) (hhR : h ≤ R) : bdist Ω (ξ - h • ν) = h := by
  have hξΩ : ξ ∉ Ω := fun h => by
    have := hΩo.inter_frontier_eq
    exact (this.subset ⟨h, hξ⟩)
  have hne : Ωᶜ.Nonempty := ⟨ξ, hξΩ⟩
  have hdist : dist (ξ - h • ν) ξ = h := by
    rw [dist_eq_norm, show ξ - h • ν - ξ = -(h • ν) by abel, norm_neg, norm_smul, hν,
      Real.norm_of_nonneg hh, mul_one]
  apply le_antisymm
  · exact (bdist_le_dist_of_notMem hξΩ _).trans hdist.le
  · have hsub : ball (ξ - h • ν) h ⊆ Ω := by
      refine (ball_subset_ball' ?_).trans hin
      have : dist (ξ - h • ν) (ξ - R • ν) = R - h := by
        simp only [sub_eq_add_neg, ← neg_smul]
        rw [dist_add_smul_add_smul _ _ hν, abs_of_nonneg (by linarith)]
        ring
      rw [this]; linarith
    change h ≤ Metric.infDist _ _
    refine (Metric.le_infDist hne).2 fun y hy => ?_
    by_contra hlt
    rw [not_le] at hlt
    exact hy (hsub (mem_ball.2 (by rwa [dist_comm])))

/-- The two balls at one boundary point, given the gradient direction: if `ρ(ξ) = 0`,
`Dρ(ξ) h = G ⟪ν, h⟫` with `‖ν‖ = 1`, the Taylor remainder at `ξ` is at most `M |y − ξ|²` on
`B̄(ξ, 1)`, `M ≥ 0`, `R ≤ 1/2` and `2MR < G`, then `B(ξ − Rν, R) ⊆ {ρ < 0}` and
`B(ξ + Rν, R) ∩ {ρ < 0} = ∅`. -/
theorem balls_of_inner_taylor {ρ : E → ℝ} {ξ ν : E} {M G R : ℝ} (hM : 0 ≤ M) (hR1 : R ≤ 1 / 2)
    (hRG : 2 * M * R < G) (hν : ‖ν‖ = 1) (hρξ : ρ ξ = 0)
    (hD : ∀ h, fderiv ℝ ρ ξ h = G * inner ℝ ν h)
    (htaylor : ∀ y, dist y ξ ≤ 1 → |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2) :
    ball (ξ - R • ν) R ⊆ {x | ρ x < 0} ∧ Disjoint (ball (ξ + R • ν) R) {x | ρ x < 0} := by
  have hRν : ∀ r : ℝ, 0 ≤ r → ‖r • ν‖ = r := fun r hr => by
    rw [norm_smul, hν, Real.norm_of_nonneg hr, mul_one]
  constructor
  · intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hy
    set w := y - (ξ - R • ν) with hw
    have hh : y - ξ = w - R • ν := by rw [hw]; abel
    have hhn : ‖y - ξ‖ ≤ 2 * R := by
      rw [hh]
      calc ‖w - R • ν‖ ≤ ‖w‖ + ‖R • ν‖ := norm_sub_le _ _
        _ ≤ 2 * R := by rw [hRν R hR0.le]; linarith
    have hT := htaylor y (by rw [dist_eq_norm]; linarith)
    have hin : |inner ℝ ν w| ≤ ‖w‖ := by
      simpa [hν] using abs_real_inner_le_norm ν w
    have ha : 0 < R - inner ℝ ν w := by
      have := (abs_le.1 hin).2; linarith
    have hDh : fderiv ℝ ρ ξ (y - ξ) = -G * (R - inner ℝ ν w) := by
      rw [hD, hh, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring
    have hsq : ‖y - ξ‖ ^ 2 < 2 * R * (R - inner ℝ ν w) := by
      rw [hh, norm_sub_sq_real, inner_smul_right, hRν R hR0.le, real_inner_comm]
      nlinarith [norm_nonneg w]
    have hMh : M * ‖y - ξ‖ ^ 2 ≤ M * (2 * R * (R - inner ℝ ν w)) :=
      mul_le_mul_of_nonneg_left hsq.le hM
    have := (abs_le.1 hT).2
    rw [hρξ, hDh] at this
    rw [mem_ofPred_eq]
    nlinarith
  · rw [Set.disjoint_left]
    intro y hy hy'
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ofPred_eq] at hy'
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hy
    set w := y - (ξ + R • ν) with hw
    have hh : y - ξ = w + R • ν := by rw [hw]; abel
    have hhn : ‖y - ξ‖ ≤ 2 * R := by
      rw [hh]
      calc ‖w + R • ν‖ ≤ ‖w‖ + ‖R • ν‖ := norm_add_le _ _
        _ ≤ 2 * R := by rw [hRν R hR0.le]; linarith
    have hT := htaylor y (by rw [dist_eq_norm]; linarith)
    have hin : |inner ℝ ν w| ≤ ‖w‖ := by
      simpa [hν] using abs_real_inner_le_norm ν w
    have ha : 0 < R + inner ℝ ν w := by
      have := (abs_le.1 hin).1; linarith
    have hDh : fderiv ℝ ρ ξ (y - ξ) = G * (R + inner ℝ ν w) := by
      rw [hD, hh, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring
    have hsq : ‖y - ξ‖ ^ 2 < 2 * R * (R + inner ℝ ν w) := by
      rw [hh, norm_add_sq_real, inner_smul_right, hRν R hR0.le, real_inner_comm]
      nlinarith [norm_nonneg w]
    have hMh : M * ‖y - ξ‖ ^ 2 ≤ M * (2 * R * (R + inner ℝ ν w)) :=
      mul_le_mul_of_nonneg_left hsq.le hM
    have := (abs_le.1 hT).1
    rw [hρξ, hDh] at this
    nlinarith

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem IsC2Domain.isCompact_closure (hΩ : IsC2Domain Ω) : IsCompact (closure Ω) := by
  exact hΩ.1.isCompact_closure

/-! ### From the defining function to the ball condition -/

/-- Uniform first-order Taylor bound for a `C²` function near a compact set:
`|ρ(y) − ρ(ξ) − Dρ(ξ)(y − ξ)| ≤ M |y − ξ|²` for `ξ ∈ K`, `|y − ξ| ≤ 1`. -/
theorem exists_taylor_bound {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) {K : Set E} (hK : IsCompact K) :
    ∃ M, 0 ≤ M ∧ ∀ ξ ∈ K, ∀ y, dist y ξ ≤ 1 →
      |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2 := by
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) (by norm_num)
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hfd : Differentiable ℝ (fderiv ℝ ρ) := hρ1.differentiable one_ne_zero
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ ρ)) := hρ1.continuous_fderiv one_ne_zero
  have hD2n : Continuous fun x => ‖fderiv ℝ (fderiv ℝ ρ) x‖ :=
    hD2.norm (E := E →L[ℝ] E →L[ℝ] ℝ)
  obtain ⟨C, hC'⟩ := (hK.cthickening (r := 1)).bddAbove_image hD2n.continuousOn
  have hC : ∀ x ∈ cthickening 1 K, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ C := fun x hx => hC' ⟨x, hx, rfl⟩
  refine ⟨max C 0, le_max_right _ _, fun ξ hξ y hy => ?_⟩
  have hB : closedBall ξ 1 ⊆ cthickening 1 K := Metric.closedBall_subset_cthickening hξ 1
  have h3 : ∀ w ∈ closedBall ξ 1, ‖fderiv ℝ ρ w - fderiv ℝ ρ ξ‖ ≤ max C 0 * ‖w - ξ‖ := by
    intro w hw
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ ρ) (fun x _ => hfd x)
      (fun x hx => (hC x (hB hx)).trans (le_max_left _ _)) (convex_closedBall ξ 1)
      (mem_closedBall_self zero_le_one) hw
  set r := ‖y - ξ‖ with hr
  have hr1 : r ≤ 1 := by rw [hr, ← dist_eq_norm]; exact hy
  have hξB : ξ ∈ closedBall ξ r := mem_closedBall_self (norm_nonneg _)
  have hyB : y ∈ closedBall ξ r := by
    rw [mem_closedBall, dist_eq_norm]
  have hsub : closedBall ξ r ⊆ closedBall ξ 1 := closedBall_subset_closedBall hr1
  have hφ : ∀ w, HasFDerivAt (fun w => ρ w - fderiv ℝ ρ ξ (w - ξ))
      (fderiv ℝ ρ w - fderiv ℝ ρ ξ) w := by
    intro w
    have h1 := ((fderiv ℝ ρ ξ).hasFDerivAt (x := w - ξ)).comp w
      ((hasFDerivAt_id w).sub_const ξ)
    have h2 : HasFDerivAt (fun w => ρ w - fderiv ℝ ρ ξ (w - ξ))
        (fderiv ℝ ρ w - (fderiv ℝ ρ ξ).comp (ContinuousLinearMap.id ℝ E)) w :=
      (hρd w).hasFDerivAt.sub h1
    simpa using h2
  have h4 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => ρ w - fderiv ℝ ρ ξ (w - ξ)) (s := closedBall ξ r)
    (f' := fun w => fderiv ℝ ρ w - fderiv ℝ ρ ξ) (C := max C 0 * r)
    (fun w _ => (hφ w).hasFDerivWithinAt)
    (fun w hw => (h3 w (hsub hw)).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact mem_closedBall.1 hw) (le_max_right _ _) |>.trans le_rfl))
    (convex_closedBall ξ r) hξB hyB
  simp only [sub_self, map_zero, sub_zero, Real.norm_eq_abs] at h4
  rw [sq]
  calc _ = |ρ y - fderiv ℝ ρ ξ (y - ξ) - ρ ξ| := by ring_nf
    _ ≤ max C 0 * r * r := h4
    _ = max C 0 * (r * r) := by ring

/-- The two balls at one boundary point: if `ρ(ξ) = 0`, `‖Dρ(ξ)‖ ≥ m`, the Taylor remainder at `ξ`
is at most `M |y − ξ|²` on `B̄(ξ, 1)`, `0 ≤ R ≤ 1/2` and `2MR < m`, then with
`ν = ∇ρ(ξ)/|∇ρ(ξ)|`, `B(ξ − Rν, R) ⊆ {ρ < 0}` and `B(ξ + Rν, R) ∩ {ρ < 0} = ∅`. -/
theorem uniformBalls_of_taylor {ρ : E → ℝ} {ξ : E} {M m R : ℝ} (hM : 0 ≤ M) (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1 / 2) (hRm : 2 * M * R < m) (hρξ : ρ ξ = 0) (hgrad : m ≤ ‖fderiv ℝ ρ ξ‖)
    (htaylor : ∀ y, dist y ξ ≤ 1 → |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ball (ξ - R • ν) R ⊆ {x | ρ x < 0} ∧
      Disjoint (ball (ξ + R • ν) R) {x | ρ x < 0} := by
  have hne : 0 < ‖fderiv ℝ ρ ξ‖ := by
    have : 0 ≤ 2 * M * R := by positivity
    linarith
  have := FiniteDimensional.completeSpace ℝ E
  set g := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ ξ)
  have hgi : ∀ h, inner ℝ g h = fderiv ℝ ρ ξ h := fun h =>
    InnerProductSpace.toDual_symm_apply
  have hgn : ‖g‖ = ‖fderiv ℝ ρ ξ‖ := LinearIsometryEquiv.norm_map _ _
  have hG : 0 < ‖g‖ := by rw [hgn]; exact hne
  refine ⟨‖g‖⁻¹ • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hG.ne'], ?_⟩
  refine balls_of_inner_taylor (G := ‖g‖) hM hR1 (by linarith) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hG.ne']) hρξ (fun h => ?_) htaylor
  rw [← hgi, inner_smul_left]
  simp [hG.ne']

/-- **Uniform interior and exterior balls.** A bounded `C²` domain satisfies the uniform
two-sided ball condition for some radius `R > 0`. -/
theorem IsC2Domain.exists_hasUniformBalls (hΩ : IsC2Domain Ω) :
    ∃ R, 0 < R ∧ HasUniformBalls Ω R := by
  have hΩ' := hΩ
  obtain ⟨-, ρ, hρ, hΩρ, hgrad⟩ := hΩ'
  have hfr : frontier Ω ⊆ {x | ρ x = 0} := by
    rw [hΩρ]; exact frontier_lt_subset_eq hρ.continuous continuous_const
  have hK : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcont : Continuous fun x => ‖fderiv ℝ ρ x‖ :=
    (hρ.continuous_fderiv (by norm_num)).norm (E := E →L[ℝ] ℝ)
  obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' hcont.continuousOn
    (fun x hx => norm_pos_iff.2 (hgrad x (hfr hx)))
  obtain ⟨M, hM, hT⟩ := exists_taylor_bound hρ hK
  refine ⟨min (1 / 2) (m / (4 * (M + 1))), by positivity, fun ξ hξ => ?_⟩
  have hR2 : 2 * M * min (1 / 2) (m / (4 * (M + 1))) < m := by
    have h1 : min (1 / 2) (m / (4 * (M + 1))) ≤ m / (4 * (M + 1)) := min_le_right _ _
    have h2 : 2 * M * (m / (4 * (M + 1))) < m := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  obtain ⟨ν, hν, h1, h2⟩ := uniformBalls_of_taylor hM (by positivity) (min_le_left _ _) hR2
    (hfr hξ) (hmle ξ hξ) (hT ξ hξ)
  rw [← hΩρ] at h1 h2
  exact ⟨ν, hν, h1, h2⟩

/-! ### The reflected point -/

/-- `nearestPt Ω` is `2`-Lipschitz on `{x ∈ Ω | δ(x) ≤ R/2}`. -/
theorem HasUniformBalls.lipschitzOnWith_nearestPt {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    (hR : 0 < R) (hb : HasUniformBalls Ω R) :
    LipschitzOnWith 2 (nearestPt Ω) {x | x ∈ Ω ∧ bdist Ω x ≤ R / 2} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
  have := hb.dist_le_two_mul hΩo hR (nearestPt_mem_frontier hne hx.1)
    (nearestPt_mem_frontier hne hx'.1) (dist_nearestPt hne hx.1) (dist_nearestPt hne hx'.1)
    hx.2 hx'.2
  simpa using this

variable [MeasurableSpace E] [BorelSpace E]

/-- **Reflected point** (p. 578). For `x ∈ Ω` with `δ(x) ≤ R/2`, `z(x) = 2p(x) − x` satisfies
`|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for every `y ∈ Ω`; `z` can be chosen measurable. -/
theorem HasUniformBalls.exists_reflection {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) :
    ∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, bdist Ω x ≤ R / 2 →
      dist x (z x) = 2 * bdist Ω x ∧ ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y := by
  classical
  set S : Set E := {x | x ∈ Ω ∧ bdist Ω x ≤ R / 2}
  have hSm : MeasurableSet S :=
    hΩo.measurableSet.inter (measurableSet_le (measurable_bdist Ω) measurable_const)
  have hLip := hb.lipschitzOnWith_nearestPt hΩo hne hR
  refine ⟨S.piecewise (fun x => (2 : ℝ) • nearestPt Ω x - x) id, ?_, ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_id hSm
    exact (hLip.continuousOn.const_smul (2 : ℝ)).sub continuousOn_id
  · intro x hxΩ hxδ
    have hxS : x ∈ S := ⟨hxΩ, hxδ⟩
    rw [Set.piecewise_eq_of_mem _ _ _ hxS]
    have hp := nearestPt_mem_frontier hne hxΩ
    have hd := dist_nearestPt hne hxΩ
    set p := nearestPt Ω x
    obtain ⟨ν, hν, -, hout⟩ := hb p hp
    have htan := sub_eq_bdist_smul_of_disjoint hR hν hd hout
    have hz : (2 : ℝ) • p - x = p + bdist Ω x • ν := by
      rw [← htan, two_smul]; abel
    refine ⟨?_, fun y hy => ?_⟩
    · rw [dist_eq_norm, show x - ((2 : ℝ) • p - x) = (2 : ℝ) • (x - p) by module, norm_smul,
        ← dist_eq_norm, hd]
      simp
    · by_contra hlt
      rw [not_le, hz] at hlt
      have hy' : y ∈ ball (p + R • ν) R := by
        rw [mem_ball]
        calc dist y (p + R • ν)
            ≤ dist y (p + bdist Ω x • ν) + dist (p + bdist Ω x • ν) (p + R • ν) :=
              dist_triangle _ _ _
          _ < bdist Ω x + (R - bdist Ω x) := by
              rw [dist_comm y, dist_add_smul_add_smul _ _ hν,
                abs_of_nonpos (by linarith [hxδ, bdist_nonneg Ω x])]
              exact add_lt_add_of_lt_of_le hlt (le_of_eq (by ring))
          _ = R := by ring
      exact Set.disjoint_left.1 hout hy' hy

/-- **Reflected point for `C²` domains.** There are `R₁ > 0` and a measurable `z : E → E` such
that for `x ∈ Ω` with `δ(x) ≤ R₁`: `|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for all `y ∈ Ω`. -/
theorem IsC2Domain.exists_reflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ R₁, 0 < R₁ ∧ ∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, bdist Ω x ≤ R₁ →
      dist x (z x) = 2 * bdist Ω x ∧ ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y := by
  obtain ⟨R, hR, hb⟩ := hΩ.exists_hasUniformBalls
  obtain ⟨z, hz, h⟩ := hb.exists_reflection hΩ.isOpen hΩ.ne_univ hR
  exact ⟨R / 2, by positivity, z, hz, h⟩

end FiniteDimensional

end BrOC
