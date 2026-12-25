/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Defs

/-!
# M05 — The distance to the boundary `δ = bdist Ω`

See `blueprint/M05_Domains.md`, §1.

Elementary facts about `δ(x) = dist(x, Ωᶜ)` that hold for **every** set `Ω ⊆ E` (or every open
`Ω ≠ univ`): `δ` is `1`-Lipschitz, comparable on the balls `B(x, τδ(x))`, the ball inclusions used
in §§3.2–3.5 of the paper, compactness of `{δ ≥ ε}`, and existence of a closest boundary point
(`nearestPt`).

## Main declarations

* `BrOC.lipschitzWith_bdist`, `BrOC.continuous_bdist`, `BrOC.measurable_bdist`.
* `BrOC.bdist_comparable`: `dist x y ≤ τ δ(x) → (1 − τ) δ(x) ≤ δ(y) ≤ (1 + τ) δ(x)`.
* `BrOC.ball_subset_ball_of_dist_lt`: `B(x, bδ(x)) ⊆ B(y, (a + b)/(1 − a) δ(y))` if
  `|x − y| < aδ(x)` (the inclusions `B(x, τδ(x)) ⊆ B(y, εδ(y))` of p. 580).
* `BrOC.isCompact_setOf_le_bdist`: `{δ ≥ ε}` is a compact subset of `Ω` (`ε > 0`).
* `BrOC.nearestPt`: a closest point of `frontier Ω`.
* `BrOC.card_mul_pow_le_of_pairwiseDisjoint`: counting disjoint balls by volume.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E}

/-! ### Lipschitz continuity and elementary bounds -/

/-- `δ = bdist Ω` is `1`-Lipschitz. -/
theorem lipschitzWith_bdist (Ω : Set E) : LipschitzWith 1 (bdist Ω) := by
  exact Metric.lipschitz_infDist_pt _

/-- `δ = bdist Ω` is continuous. -/
theorem continuous_bdist (Ω : Set E) : Continuous (bdist Ω) := by
  exact (lipschitzWith_bdist Ω).continuous

/-- `δ = bdist Ω` is Borel measurable. -/
theorem measurable_bdist [MeasurableSpace E] [OpensMeasurableSpace E] (Ω : Set E) :
    Measurable (bdist Ω) := by
  exact (continuous_bdist Ω).measurable

theorem bdist_nonneg (Ω : Set E) (x : E) : 0 ≤ bdist Ω x := by
  exact Metric.infDist_nonneg

/-- `δ(y) ≤ δ(x) + |x − y|`. -/
theorem bdist_le_bdist_add_dist (Ω : Set E) (x y : E) : bdist Ω y ≤ bdist Ω x + dist x y := by
  have := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Ωᶜ)
  rw [dist_comm] at this
  exact this

/-- `δ = 0` off `Ω`. -/
theorem bdist_eq_zero_of_notMem {x : E} (hx : x ∉ Ω) : bdist Ω x = 0 := by
  exact Metric.infDist_zero_of_mem (by simpa using hx)

/-- `δ(x) ≤ |x − y|` for every `y ∉ Ω`. -/
theorem bdist_le_dist_of_notMem {y : E} (hy : y ∉ Ω) (x : E) : bdist Ω x ≤ dist x y := by
  exact Metric.infDist_le_dist_of_mem (by simpa using hy)

/-- `B(x, cδ(x)) ⊆ Ω` for `c ≤ 1` (any set `Ω`; the ball is empty if `x ∉ Ω`). -/
theorem ball_subset_of_le_one {c : ℝ} (hc : c ≤ 1) (x : E) : ball x (c * bdist Ω x) ⊆ Ω := by
  refine (ball_subset_ball ?_).trans Metric.ball_infDist_compl_subset
  have := bdist_nonneg Ω x
  unfold bdist at this ⊢
  nlinarith

/-- On an open set `Ω ≠ univ`, `δ > 0` exactly on `Ω`. -/
theorem bdist_pos_iff (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} : 0 < bdist Ω x ↔ x ∈ Ω := by
  have hne' : Ωᶜ.Nonempty := nonempty_compl.2 hne
  unfold bdist
  rw [← Metric.infDist_pos_iff_notMem_closure hne', hΩo.isClosed_compl.closure_eq]
  simp

/-- `δ(x) > 0` for `x` in an open set `Ω ≠ univ`. -/
theorem bdist_pos (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) : 0 < bdist Ω x :=
  (bdist_pos_iff hΩo hne).2 hx

/-! ### Comparability of `δ` on the balls `B(x, τδ(x))` -/

/-- If `|x − y| ≤ τ δ(x)` then `(1 − τ) δ(x) ≤ δ(y) ≤ (1 + τ) δ(x)` (p. 575: "`δ(x) ≃ δ(y)`
whenever `|x − y| ≤ λδ(x)`"). -/
theorem bdist_comparable {τ : ℝ} {x y : E} (h : dist x y ≤ τ * bdist Ω x) :
    (1 - τ) * bdist Ω x ≤ bdist Ω y ∧ bdist Ω y ≤ (1 + τ) * bdist Ω x := by
  have h1 := bdist_le_bdist_add_dist Ω y x
  have h2 := bdist_le_bdist_add_dist Ω x y
  rw [dist_comm] at h1
  constructor <;> nlinarith

/-- If `|x − y| < a δ(x)` with `a < 1`, then `B(x, b δ(x)) ⊆ B(y, (a + b)/(1 − a) · δ(y))`.
With `a = b = τ` this is `B(x, τδ(x)) ⊆ B(y, εδ(y))`, `ε = 2τ/(1 − τ)` (p. 580). -/
theorem ball_subset_ball_of_dist_lt {a b : ℝ} (ha : a < 1) {x y : E}
    (h : dist x y < a * bdist Ω x) :
    ball x (b * bdist Ω x) ⊆ ball y ((a + b) / (1 - a) * bdist Ω y) := by
  intro w hw
  rw [mem_ball] at hw ⊢
  have hd := dist_nonneg (x := x) (y := y)
  have hw0 := dist_nonneg (x := w) (y := x)
  have hδ := bdist_nonneg Ω x
  have : 0 < bdist Ω x := by nlinarith
  have ha0 : 0 < a := by nlinarith
  have hb0 : 0 < b := by nlinarith
  have h1 := (bdist_comparable (τ := a) h.le).1
  have h1a : 0 < 1 - a := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1a]
  have := dist_triangle w x y
  nlinarith

/-- The points `x` with `y ∈ B(x, τδ(x))` lie in `B(y, τ/(1 − τ) · δ(y))` (`τ < 1`). -/
theorem setOf_dist_lt_subset_ball {τ : ℝ} (hτ : τ < 1) (y : E) :
    {x | dist x y < τ * bdist Ω x} ⊆ ball y (τ / (1 - τ) * bdist Ω y) := by
  intro x hx
  simp only [mem_ofPred_eq] at hx
  rw [mem_ball]
  have hd := dist_nonneg (x := x) (y := y)
  have hδ := bdist_nonneg Ω x
  have : 0 < bdist Ω x := by nlinarith
  have hτ0 : 0 < τ := by nlinarith
  have h1 := (bdist_comparable (τ := τ) hx.le).1
  have h1a : 0 < 1 - τ := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1a]
  nlinarith [mul_lt_mul_of_pos_right hx h1a, mul_le_mul_of_nonneg_left h1 hτ0.le]

/-- `{δ ≥ ε} ⊆ Ω` for `ε > 0`. -/
theorem setOf_le_bdist_subset {ε : ℝ} (hε : 0 < ε) : {x | ε ≤ bdist Ω x} ⊆ Ω := by
  intro x hx
  by_contra h
  have := bdist_eq_zero_of_notMem h
  simp only [mem_ofPred_eq] at hx
  linarith

open Classical in
/-- A closest boundary point of `x` (a junk value, `x` itself, when there is none). -/
def nearestPt (Ω : Set E) (x : E) : E :=
  if h : ∃ p ∈ frontier Ω, dist x p = bdist Ω x then h.choose else x

/-! ### Boundedness, compactness, closest points (finite dimension) -/

section FiniteDimensional

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For bounded `Ω`, `δ ≤ diam Ω` everywhere. -/
theorem bdist_le_diam (hΩb : Bornology.IsBounded Ω) (x : E) : bdist Ω x ≤ diam Ω := by
  by_cases hx : x ∈ Ω
  · by_cases hu : Ω = univ
    · subst hu
      simp [bdist, Metric.diam_nonneg]
    · obtain ⟨p, hp, h⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hu
      rw [show bdist Ω x = dist x p from h]
      calc dist x p ≤ diam (closure Ω) :=
            Metric.dist_le_diam_of_mem hΩb.closure (subset_closure hx) (frontier_subset_closure hp)
        _ = diam Ω := Metric.diam_closure Ω
  · rw [bdist_eq_zero_of_notMem hx]
    exact Metric.diam_nonneg

/-- For bounded `Ω` and `ε > 0`, `{δ ≥ ε}` is compact (and contained in `Ω`). -/
theorem isCompact_setOf_le_bdist (hΩb : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x | ε ≤ bdist Ω x} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (hΩb.subset (setOf_le_bdist_subset hε))
  exact isClosed_le continuous_const (continuous_bdist Ω)

/-- Every `x ∈ Ω` (`Ω ≠ univ`) has a closest point `p ∈ ∂Ω`: `|x − p| = δ(x)`. -/
theorem exists_mem_frontier_dist_eq_bdist (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    ∃ p ∈ frontier Ω, dist x p = bdist Ω x := by
  obtain ⟨y, hy, h⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  exact ⟨y, hy, h.symm⟩

theorem nearestPt_mem_frontier (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    nearestPt Ω x ∈ frontier Ω := by
  have h := exists_mem_frontier_dist_eq_bdist hne hx
  unfold nearestPt
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.1

theorem dist_nearestPt (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    dist x (nearestPt Ω x) = bdist Ω x := by
  have h := exists_mem_frontier_dist_eq_bdist hne hx
  unfold nearestPt
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.2

end FiniteDimensional

/-! ### Packing by volume -/

section Packing

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Packing by volume.** If finitely many pairwise disjoint balls `B(cᵢ, rᵢ)`, `i ∈ I`, with
radii `rᵢ ≥ ρ > 0`, lie in `B(y, P)` (`P ≥ 0`), then `#I · ρⁿ ≤ Pⁿ`. (The statement does not
involve a measure; the proof compares Lebesgue measures.) -/
theorem card_mul_pow_le_of_pairwiseDisjoint {ι : Type*} {I : Finset ι} {c : ι → E} {r : ι → ℝ}
    {y : E} {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P) (hr : ∀ i ∈ I, ρ ≤ r i)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ ball (c i) (r i))
    (hsub : ∀ i ∈ I, ball (c i) (r i) ⊆ ball y P) :
    (I.card : ℝ) * ρ ^ finrank ℝ E ≤ P ^ finrank ℝ E := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simpa using pow_nonneg hP _
  have hPpos : 0 < P := by
    have hmem : c i₀ ∈ ball y P := hsub i₀ hi₀ (mem_ball_self (lt_of_lt_of_le hρ (hr i₀ hi₀)))
    exact lt_of_le_of_lt dist_nonneg (mem_ball.1 hmem)
  set V := volume (ball (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hVt : V ≠ ⊤ := (measure_ball_lt_top).ne
  have hball : ∀ (x : E) (t : ℝ), 0 < t →
      volume (ball x t) = ENNReal.ofReal (t ^ finrank ℝ E) * V := fun x t ht =>
    Measure.addHaar_ball_of_pos volume x ht
  have h1 : ∑ i ∈ I, volume (ball (c i) (r i)) ≤ volume (ball y P) := by
    rw [← measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have h2 : ∀ i ∈ I, ENNReal.ofReal (ρ ^ finrank ℝ E) * V ≤ volume (ball (c i) (r i)) := by
    intro i hi
    rw [← hball _ _ hρ]
    exact measure_mono (ball_subset_ball (hr i hi))
  have h3 : (I.card : ℝ≥0∞) * (ENNReal.ofReal (ρ ^ finrank ℝ E) * V) ≤
      ENNReal.ofReal (P ^ finrank ℝ E) * V := by
    calc (I.card : ℝ≥0∞) * (ENNReal.ofReal (ρ ^ finrank ℝ E) * V)
        = ∑ _i ∈ I, ENNReal.ofReal (ρ ^ finrank ℝ E) * V := by simp
      _ ≤ ∑ i ∈ I, volume (ball (c i) (r i)) := Finset.sum_le_sum h2
      _ ≤ volume (ball y P) := h1
      _ = _ := hball y P hPpos
  have h4 : ENNReal.ofReal ((I.card : ℝ) * ρ ^ finrank ℝ E) ≤
      ENNReal.ofReal (P ^ finrank ℝ E) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← mul_assoc] at h3
    exact (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h3
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hP _)).1 h4

end Packing

end BrOC
