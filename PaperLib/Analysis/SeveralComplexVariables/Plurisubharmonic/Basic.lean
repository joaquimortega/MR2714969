/-
From PaperLib (https://github.com/google-deepmind/formal-papers, commit da9b15a), by The Formal
Papers Authors, Apache 2.0 license. Modified in this repository: see VENDORED.md.
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Data.Finset.Lattice.Fold
import TauCeti.Data.EReal.Operations
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral

/-!
# Plurisubharmonic Functions: Definitions, Circle Averages, and Permanence Laws

Defines `EReal`-valued plurisubharmonic functions (`Complex.IsPlurisubharmonicOn`) on subsets of
an arbitrary complex normed space `V` via upper semicontinuity and `[0, ∞]` circle-deficit
integrals along closed complex affine unit discs, then establishes continuous circle-average
equivalences and cone-lattice permanence laws.

## Main declarations

* `Complex.IsPlurisubharmonicOn`, `Complex.isPlurisubharmonicOn_def`,
  `Complex.isPlurisubharmonicOn_iff`, `Complex.IsPlurisubharmonicOn.lt_top`,
  `Complex.IsPlurisubharmonicOn.ne_top`, `Complex.IsPlurisubharmonicOn.upperSemicontinuousOn`,
  `Complex.IsPlurisubharmonicOn.deficit_lintegral_le`, `Complex.IsPlurisubharmonicOn.congr`,
  `Complex.isPlurisubharmonicOn_empty`, `Complex.IsPlurisubharmonicOn.le_of_forall_circle_le`:
  definition, projections, congruence, and center upper bound.
* `Complex.isPlurisubharmonicOn_coe_iff`, `Complex.isPlurisubharmonicOn_coe_iff_forall_pos_radius`,
  `Complex.IsPlurisubharmonicOn.le_circleAverage`,
  `Complex.IsPlurisubharmonicOn.le_circleAverage_of_pos`: continuous circle-average equivalences.
* `Complex.IsPlurisubharmonicOn.mono`, `Complex.isPlurisubharmonicOn_const`,
  `Complex.isPlurisubharmonicOn_bot`, `Complex.isPlurisubharmonicOn_coe_const`,
  `Complex.IsPlurisubharmonicOn.add`, `Complex.IsPlurisubharmonicOn.const_mul`,
  `Complex.IsPlurisubharmonicOn.sup`, `Complex.IsPlurisubharmonicOn.max`,
  `Complex.IsPlurisubharmonicOn.comp_continuousLinearMap_add_const`,
  `Complex.IsPlurisubharmonicOn.comp_continuousLinearMap`,
  `Complex.IsPlurisubharmonicOn.comp_convexOn_monotone`: cone, lattice,
  complex-affine pullback, and convex monotone post-composition permanence laws.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Complex

/-! ### Definition, basic API, and deficit integral shift invariance -/

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A function `u : V → EReal` on a subset `U` of a complex normed space `V` is
**plurisubharmonic on `U`** if `u` never takes the value `⊤` on `U`, `u` is upper semicontinuous
within `U`, and along every closed complex affine unit disc
`{z + ζ • v : ζ ∈ closedBall (0 : ℂ) 1} ⊆ U` and every real upper bound `M` of `u` on the boundary
circle, the normalized Lebesgue integral of `((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal`
over `Ioc 0 (2 * Real.pi)` is at most `((M : EReal) - u z).toENNReal`. -/
def IsPlurisubharmonicOn (u : V → EReal) (U : Set V) : Prop :=
  (∀ z ∈ U, u z < ⊤) ∧
    UpperSemicontinuousOn u U ∧
    ∀ z ∈ U, ∀ v : V, (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U →
      ∀ M : ℝ, (∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ (M : EReal)) →
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
          ((M : EReal) - u z).toENNReal

/-- Explicit unfolding of `Complex.IsPlurisubharmonicOn`. -/
theorem isPlurisubharmonicOn_def (u : V → EReal) (U : Set V) :
    IsPlurisubharmonicOn u U = ((∀ z ∈ U, u z < ⊤) ∧ UpperSemicontinuousOn u U ∧
      ∀ z ∈ U, ∀ v : V, (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U →
        ∀ M : ℝ, (∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ (M : EReal)) →
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
            ((M : EReal) - u z).toENNReal) :=
  rfl

/-- Equivalence characterization of `Complex.IsPlurisubharmonicOn`. -/
@[simp, grind =]
theorem isPlurisubharmonicOn_iff {u : V → EReal} {U : Set V} :
    IsPlurisubharmonicOn u U ↔ (∀ z ∈ U, u z < ⊤) ∧ UpperSemicontinuousOn u U ∧
      ∀ z ∈ U, ∀ v : V, (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U →
        ∀ M : ℝ, (∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ (M : EReal)) →
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
            ((M : EReal) - u z).toENNReal :=
  Iff.rfl

/-- A plurisubharmonic function on `U` is strictly less than `⊤` at every point of `U`. -/
theorem IsPlurisubharmonicOn.lt_top {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) {z : V} (hz : z ∈ U) : u z < ⊤ :=
  hu.1 z hz

/-- A plurisubharmonic function on `U` never takes the value `⊤` on `U`. -/
theorem IsPlurisubharmonicOn.ne_top {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) {z : V} (hz : z ∈ U) : u z ≠ ⊤ :=
  (hu.lt_top hz).ne

/-- A plurisubharmonic function on `U` is upper semicontinuous within `U`. -/
theorem IsPlurisubharmonicOn.upperSemicontinuousOn {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) : UpperSemicontinuousOn u U :=
  hu.2.1

/-- The `[0, ∞]` circle-deficit inequality for a plurisubharmonic function along a closed unit
complex affine disc in `U`. -/
theorem IsPlurisubharmonicOn.deficit_lintegral_le {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) {z : V} (hz : z ∈ U) {v : V}
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) {M : ℝ}
    (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ (M : EReal)) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
      ((M : EReal) - u z).toENNReal :=
  hu.2.2 z hz v hD M hM

/-- Plurisubharmonicity depends only on the values of `u` on `U`. -/
theorem IsPlurisubharmonicOn.congr {u₁ u₂ : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u₁ U) (h : EqOn u₁ u₂ U) :
    IsPlurisubharmonicOn u₂ U := by
  have husc : UpperSemicontinuousOn u₂ U := fun x hx y hy ↦ by
    filter_upwards [hu.upperSemicontinuousOn x hx y ((h hx).trans_lt hy), self_mem_nhdsWithin]
      with z hz hzU using (h hzU).symm.trans_lt hz
  refine ⟨fun z hz ↦ h hz ▸ hu.lt_top hz, husc, fun z hz v hD M hM ↦ ?_⟩
  have hθ_eq : ∀ θ : ℝ, u₁ (z + circleMap 0 1 θ • v) = u₂ (z + circleMap 0 1 θ • v) := fun θ ↦
    h (hD (mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))))
  have hM₁ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u₁ (z + circleMap 0 1 θ • v) ≤ M :=
    fun θ hθ ↦ (hθ_eq θ).trans_le (hM θ hθ)
  simpa only [hθ_eq, h hz] using hu.deficit_lintegral_le hz hD hM₁

/-- Every function is vacuously plurisubharmonic on the empty set. -/
theorem isPlurisubharmonicOn_empty (u : V → EReal) : IsPlurisubharmonicOn u ∅ :=
  ⟨by simp, fun _ hx ↦ False.elim hx, by simp⟩

private lemma circleMap_mem_disc_image (z v : V) (θ : ℝ) :
    z + circleMap 0 1 θ • v ∈ (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 :=
  mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))

private lemma center_mem_disc_image (z v : V) :
    z ∈ (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 :=
  ⟨0, mem_closedBall_self zero_le_one, by simp⟩

private lemma exists_real_upper_bound_of_usc {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {u : X → EReal} (hu_top : ∀ x ∈ K, u x < ⊤)
    (hu_usc : UpperSemicontinuousOn u K) :
    ∃ M : ℝ, ∀ x ∈ K, u x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hu_usc.exists_isMaxOn hne hK
    have hmax_le : ∀ x ∈ K, u x ≤ u x₀ := isMaxOn_iff.1 hmax
    rcases eq_bot_or_bot_lt (u x₀) with hbot | hbot
    · exact ⟨0, fun x hx ↦ (hmax_le x hx).trans (hbot.trans_le (by simp))⟩
    · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot.ne'⟩ with r
      exact ⟨r, hmax_le⟩

private lemma measurable_circle_deficit {u : V → EReal} {U : Set V}
    (hu : UpperSemicontinuousOn u U) {z v : V}
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) (M : ℝ) :
    Measurable fun θ : ℝ ↦ ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal := by
  let γ : ℝ → U := fun θ ↦ ⟨z + circleMap 0 1 θ • v, hD (circleMap_mem_disc_image z v θ)⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hu_θ : UpperSemicontinuous fun θ : ℝ ↦ u (z + circleMap 0 1 θ • v) :=
    (upperSemicontinuous_restrict_iff.2 hu).comp hγ
  have hsub : LowerSemicontinuous fun θ : ℝ ↦ (M : EReal) - u (z + circleMap 0 1 θ • v) := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ ?_
    have hpre : (fun θ : ℝ ↦ (M : EReal) - u (z + circleMap 0 1 θ • v)) ⁻¹' Iic y =
        (fun θ : ℝ ↦ u (z + circleMap 0 1 θ • v)) ⁻¹' Ici ((M : EReal) - y) := by
      ext θ
      simp [EReal.coe_sub_le_comm]
    rw [hpre]
    exact upperSemicontinuous_iff_isClosed_preimage.1 hu_θ _
  exact EReal.continuous_toENNReal.measurable.comp hsub.measurable

private lemma toENNReal_coe_add_sub {M Δ : ℝ} (hΔ : 0 ≤ Δ) {a : EReal} (ha_top : a < ⊤)
    (haM : a ≤ M) :
    (((M + Δ : ℝ) : EReal) - a).toENNReal =
      ((M : EReal) - a).toENNReal + ENNReal.ofReal Δ := by
  rcases eq_bot_or_bot_lt a with rfl | ha_bot
  · simp
  · lift a to ℝ using ⟨ha_top.ne, ha_bot.ne'⟩ with r
    have hrM : r ≤ M := EReal.coe_le_coe_iff.1 haM
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_add (sub_nonneg.2 hrM) hΔ]
    congr 1
    ring

private lemma circle_deficit_add_shift {u : V → EReal} {U : Set V}
    (hu_top : ∀ w ∈ U, u w < ⊤) {z v : V}
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) {M Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ M) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (((M + Δ : ℝ) : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) + ENNReal.ofReal Δ := by
  have hpoint : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      (((M + Δ : ℝ) : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal =
        ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal + ENNReal.ofReal Δ := fun θ hθ ↦
    toENNReal_coe_add_sub hΔ (hu_top _ (hD (circleMap_mem_disc_image z v θ))) (hM θ hθ)
  have htwo_pi_ne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  rw [setLIntegral_congr_fun measurableSet_Ioc hpoint, lintegral_add_right _ measurable_const,
    setLIntegral_const, Real.volume_Ioc, sub_zero, mul_add, mul_comm (ENNReal.ofReal Δ),
    ← mul_assoc, ENNReal.inv_mul_cancel htwo_pi_ne0 ENNReal.ofReal_ne_top, one_mul]

private lemma forall_deficit_le_of_exists_bound {u : V → EReal} {U : Set V}
    (hu_top : ∀ w ∈ U, u w < ⊤) {z v : V} (hz : z ∈ U)
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) {M₀ : ℝ}
    (hM₀_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ M₀)
    (hM₀_z : u z ≤ M₀)
    (hM₀_ineq : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M₀ : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
      ((M₀ : EReal) - u z).toENNReal)
    {M : ℝ} (hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ M) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
      ((M : EReal) - u z).toENNReal := by
  let M_star : ℝ := max M M₀
  let Δ₀ : ℝ := M_star - M₀
  let Δ : ℝ := M_star - M
  have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.2 (le_max_right M M₀)
  have hΔ : 0 ≤ Δ := sub_nonneg.2 (le_max_left M M₀)
  have h0_eq : M₀ + Δ₀ = M_star := add_sub_cancel _ _
  have h_eq : M + Δ = M_star := add_sub_cancel _ _
  have hlhs₀ := circle_deficit_add_shift hu_top hD hΔ₀ hM₀_θ
  have hlhs := circle_deficit_add_shift hu_top hD hΔ hM_θ
  rw [h0_eq] at hlhs₀
  rw [h_eq] at hlhs
  rcases eq_bot_or_bot_lt (u z) with hz_bot | hz_bot
  · simp [hz_bot]
  · lift u z to ℝ using ⟨(hu_top z hz).ne, hz_bot.ne'⟩ with rz
    have hrz_M₀ : rz ≤ M₀ := EReal.coe_le_coe_iff.1 hM₀_z
    have hrhs₀ : ((M_star : EReal) - (rz : EReal)).toENNReal =
        ((M₀ : EReal) - (rz : EReal)).toENNReal + ENNReal.ofReal Δ₀ := by
      simpa only [h0_eq] using toENNReal_coe_add_sub hΔ₀ (EReal.coe_lt_top rz) hM₀_z
    have hstar : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M_star : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) ≤
        ((M_star : EReal) - (rz : EReal)).toENNReal := by
      rw [hlhs₀, hrhs₀]
      exact add_le_add_left hM₀_ineq _
    rw [hlhs, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hstar
    have hrz_M : rz ≤ M := by
      have hΔ_le : Δ ≤ M_star - rz :=
        (ENNReal.ofReal_le_ofReal_iff
          (sub_nonneg.2 (hrz_M₀.trans (le_max_right M M₀)))).1 (le_add_self.trans hstar)
      linarith
    have hrhs : ENNReal.ofReal (M_star - rz) =
        ((M : EReal) - (rz : EReal)).toENNReal + ENNReal.ofReal Δ := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_add (sub_nonneg.2 hrz_M) hΔ]
      congr 1
      linarith
    rw [hrhs] at hstar
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hstar

/-- If `u` is plurisubharmonic on `U`, any real boundary upper bound `M` on a closed unit complex
affine disc in `U` also bounds `u z` at the center `z`. -/
theorem IsPlurisubharmonicOn.le_of_forall_circle_le {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) {z : V} (hz : z ∈ U) {v : V}
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) {M : ℝ}
    (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ M) :
    u z ≤ M := by
  rcases eq_bot_or_bot_lt (u z) with hz_bot | hz_bot
  · simp [hz_bot]
  · lift u z to ℝ using ⟨hu.ne_top hz, hz_bot.ne'⟩ with rz hrz
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have h1 := hu.deficit_lintegral_le hz hD (M := (M + rz) / 2) fun θ hθ ↦
      (hM θ hθ).trans (EReal.coe_le_coe_iff.2 (by linarith))
    rw [← hrz] at h1
    have hzero1 : (((((M + rz) / 2 : ℝ) : EReal) - (rz : EReal))).toENNReal = 0 :=
      EReal.toENNReal_of_nonpos (by rw [← EReal.coe_sub]; exact EReal.coe_nonpos.2 (by linarith))
    have hlhs1 : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((((M + rz) / 2 : ℝ) : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal) = 0 :=
      nonpos_iff_eq_zero.1 (h1.trans_eq hzero1)
    have hshift := circle_deficit_add_shift hu.1 hD (M := M) (Δ := (rz - M) / 2)
      (by linarith) hM
    have hsum : M + (rz - M) / 2 = (M + rz) / 2 := by ring
    rw [hsum, hlhs1] at hshift
    have hΔ_zero : ENNReal.ofReal ((rz - M) / 2) = 0 :=
      nonpos_iff_eq_zero.1 (le_add_self.trans_eq hshift.symm)
    have : (rz - M) / 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hΔ_zero
    linarith

end Defs

/-! ### Continuous circle-average equivalence and cone-lattice permanence -/

section ConeLattice

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma neZero_volume_restrict_two_pi :
    NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨fun h ↦ by
    have h0 := Measure.ext_iff.1 h (Ioc 0 (2 * Real.pi)) measurableSet_Ioc
    simp only [Measure.restrict_apply_self, Real.volume_Ioc, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h0
    linarith [Real.pi_pos]⟩

private lemma average_restrict_two_pi_eq_circleAverage (g : ℂ → ℝ) :
    (⨍ θ, g (circleMap 0 1 θ) ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_eq_intervalAverage, ← uIoc_of_le Real.two_pi_pos.le]

private lemma circle_deficit_coe_eq_ofReal {φ : V → ℝ} {z v : V}
    (hγ_cont : Continuous fun θ : ℝ ↦ φ (z + circleMap 0 1 θ • v)) {M : ℝ}
    (hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), φ (z + circleMap 0 1 θ • v) ≤ M) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (φ (z + circleMap 0 1 θ • v) : EReal)).toENNReal) =
      ENNReal.ofReal (M - Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 1) := by
  have hint : IntegrableOn (fun θ : ℝ ↦ M - φ (z + circleMap 0 1 θ • v))
      (Ioc (0 : ℝ) (2 * Real.pi)) :=
    ((continuous_const.sub hγ_cont).intervalIntegrable 0 (2 * Real.pi)).1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
      fun θ : ℝ ↦ M - φ (z + circleMap 0 1 θ • v) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ sub_nonneg.2 (hM_θ θ hθ)
  have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - (φ (z + circleMap 0 1 θ • v) : EReal)).toENNReal) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - φ (z + circleMap 0 1 θ • v))) := by
    simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)]
  congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hγ_cont.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, Real.circleAverage_def, smul_eq_mul]

/-- **Continuous circle-average equivalence (unit radius).** For a real-valued function `φ : V → ℝ`
continuous on `U`, `z ↦ (φ z : EReal)` is plurisubharmonic on `U` if and only if
`φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 1` along every closed complex affine unit disc
in `U`. -/
theorem isPlurisubharmonicOn_coe_iff {φ : V → ℝ} {U : Set V} (hφ : ContinuousOn φ U) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U ↔
      ∀ z ∈ U, ∀ v : V, (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U →
        φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 1 := by
  have husc : UpperSemicontinuousOn (fun z ↦ (φ z : EReal)) U :=
    ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hφ).upperSemicontinuousOn
  have hex_M : ∀ z v : V, (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U →
      ∃ M₀ : ℝ, φ z ≤ M₀ ∧ (∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), φ (z + circleMap 0 1 θ • v) ≤ M₀) ∧
        Continuous fun θ : ℝ ↦ φ (z + circleMap 0 1 θ • v) := fun z v hD ↦ by
    have hγ : Continuous fun θ : ℝ ↦ φ (z + circleMap 0 1 θ • v) :=
      hφ.comp_continuous (by fun_prop) fun θ ↦ hD (circleMap_mem_disc_image z v θ)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hγ.continuousOn
    exact ⟨max (φ z) B, le_max_left _ _, fun θ hθ ↦
      (le_abs_self _).trans ((hB θ (Ioc_subset_Icc_self hθ)).trans (le_max_right _ _)), hγ⟩
  constructor
  · intro h z hz v hD
    obtain ⟨M, hM_z, hM_θ, hγ_cont⟩ := hex_M z v hD
    have hdef := h.deficit_lintegral_le hz hD fun θ hθ ↦ EReal.coe_le_coe_iff.2 (hM_θ θ hθ)
    rw [circle_deficit_coe_eq_ofReal hγ_cont hM_θ, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      at hdef
    linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hM_z)).1 hdef]
  · intro havg
    refine ⟨fun _ _ ↦ EReal.coe_lt_top _, husc, fun z hz v hD M hM ↦ ?_⟩
    obtain ⟨M₀, hM₀_z, hM₀_θ, hγ_cont⟩ := hex_M z v hD
    refine forall_deficit_le_of_exists_bound (fun _ _ ↦ EReal.coe_lt_top _) hz hD
      (M₀ := M₀) (fun θ hθ ↦ EReal.coe_le_coe_iff.2 (hM₀_θ θ hθ))
      (EReal.coe_le_coe_iff.2 hM₀_z) ?_ hM
    rw [circle_deficit_coe_eq_ofReal hγ_cont hM₀_θ, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (havg z hz v hD) M₀)

/-- A continuous real-valued plurisubharmonic function satisfies the unit circle-average inequality
along every closed complex affine unit disc in `U`. -/
theorem IsPlurisubharmonicOn.le_circleAverage {φ : V → ℝ} {U : Set V}
    (hφ : ContinuousOn φ U) (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    {z : V} (hz : z ∈ U) {v : V} (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) :
    φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 1 :=
  (isPlurisubharmonicOn_coe_iff hφ).1 hu z hz v hD

/-- **Continuous circle-average equivalence (arbitrary positive radii).** For `φ : V → ℝ`
continuous on `U`, `z ↦ (φ z : EReal)` is plurisubharmonic on `U` if and only if
`φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 r` whenever `0 < r` and the closed radius-`r`
disc `{z + ζ • v : ‖ζ‖ ≤ r}` lies in `U`. -/
theorem isPlurisubharmonicOn_coe_iff_forall_pos_radius {φ : V → ℝ} {U : Set V}
    (hφ : ContinuousOn φ U) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U ↔
      ∀ z ∈ U, ∀ v : V, ∀ r : ℝ, 0 < r →
        (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) r ⊆ U →
          φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 r := by
  rw [isPlurisubharmonicOn_coe_iff hφ]
  constructor
  · intro h z hz v r hr hD
    have hsmul_eq : ∀ ζ : ℂ, ((r : ℂ) * ζ) • v = ζ • (r • v) := fun ζ ↦ by
      rw [mul_comm, mul_smul, coe_smul]
    have hD1 : (fun ζ : ℂ ↦ z + ζ • (r • v)) '' closedBall (0 : ℂ) 1 ⊆ U := by
      rintro _ ⟨ζ, hζ, rfl⟩
      refine hD ⟨(r : ℂ) * ζ, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hζ)
      · dsimp only
        rw [hsmul_eq]
    have h1 := h z hz (r • v) hD1
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    have hfn : (fun ζ : ℂ ↦ φ (z + ((r : ℂ) * ζ + 0) • v)) =
        fun ζ : ℂ ↦ φ (z + ζ • (r • v)) := by
      funext ζ
      rw [add_zero, hsmul_eq]
    rwa [hfn]
  · exact fun h z hz v hD ↦ h z hz v 1 zero_lt_one hD

/-- A continuous real-valued plurisubharmonic function satisfies the radius-`r` circle-average
inequality whenever `0 < r` and `{z + ζ • v : ‖ζ‖ ≤ r} ⊆ U`. -/
theorem IsPlurisubharmonicOn.le_circleAverage_of_pos {φ : V → ℝ} {U : Set V}
    (hφ : ContinuousOn φ U) (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    {z : V} (hz : z ∈ U) {v : V} {r : ℝ} (hr : 0 < r)
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) r ⊆ U) :
    φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 r :=
  (isPlurisubharmonicOn_coe_iff_forall_pos_radius hφ).1 hu z hz v r hr hD

/-- Restriction of a plurisubharmonic function to a subset `U' ⊆ U` remains plurisubharmonic. -/
theorem IsPlurisubharmonicOn.mono {u : V → EReal} {U U' : Set V}
    (hu : IsPlurisubharmonicOn u U) (hsub : U' ⊆ U) :
    IsPlurisubharmonicOn u U' :=
  ⟨fun _ hz ↦ hu.lt_top (hsub hz), hu.upperSemicontinuousOn.mono hsub,
    fun _ hz _ hD _ hM ↦ hu.deficit_lintegral_le (hsub hz) (hD.trans hsub) hM⟩

/-- Any constant function `z ↦ c` with `c < ⊤` (including `c = ⊥`) is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_const {c : EReal} (hc : c < ⊤) (U : Set V) :
    IsPlurisubharmonicOn (fun _ : V ↦ c) U := by
  refine ⟨fun _ _ ↦ hc, upperSemicontinuousOn_const, fun _ _ _ _ M _ ↦ ?_⟩
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
    mul_comm ((M : EReal) - c).toENNReal, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- The identically `-∞` function `z ↦ ⊥` is plurisubharmonic on every subset `U`. -/
theorem isPlurisubharmonicOn_bot (U : Set V) :
    IsPlurisubharmonicOn (fun _ : V ↦ (⊥ : EReal)) U :=
  isPlurisubharmonicOn_const bot_lt_top U

/-- Every finite real constant function `z ↦ (r : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_coe_const (r : ℝ) (U : Set V) :
    IsPlurisubharmonicOn (fun _ : V ↦ (r : EReal)) U :=
  isPlurisubharmonicOn_const (EReal.coe_lt_top r) U

private lemma toENNReal_coe_add_sub_add {M₁ M₂ : ℝ} {a b : EReal}
    (ha_top : a < ⊤) (hb_top : b < ⊤) (ha : a ≤ M₁) (hb : b ≤ M₂) :
    (((M₁ + M₂ : ℝ) : EReal) - (a + b)).toENNReal =
      ((M₁ : EReal) - a).toENNReal + ((M₂ : EReal) - b).toENNReal := by
  rcases eq_bot_or_bot_lt a with rfl | ha_bot
  · simp
  · rcases eq_bot_or_bot_lt b with rfl | hb_bot
    · simp
    · lift a to ℝ using ⟨ha_top.ne, ha_bot.ne'⟩ with ra
      lift b to ℝ using ⟨hb_top.ne, hb_bot.ne'⟩ with rb
      have hraM : ra ≤ M₁ := EReal.coe_le_coe_iff.1 ha
      have hrbM : rb ≤ M₂ := EReal.coe_le_coe_iff.1 hb
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_add (sub_nonneg.2 hraM) (sub_nonneg.2 hrbM)]
      congr 1
      ring

/-- Pointwise sums `u₁ + u₂` of plurisubharmonic functions on `U` are plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.add {u₁ u₂ : V → EReal} {U : Set V}
    (hu₁ : IsPlurisubharmonicOn u₁ U) (hu₂ : IsPlurisubharmonicOn u₂ U) :
    IsPlurisubharmonicOn (u₁ + u₂) U := by
  have htop : ∀ z ∈ U, (u₁ + u₂) z < ⊤ := fun z hz ↦
    (EReal.add_ne_top (hu₁.ne_top hz) (hu₂.ne_top hz)).lt_top
  have husc : UpperSemicontinuousOn (u₁ + u₂) U :=
    hu₁.upperSemicontinuousOn.add' hu₂.upperSemicontinuousOn fun z hz ↦
      EReal.continuousAt_add (.inl (hu₁.ne_top hz)) (.inr (hu₂.ne_top hz))
  refine ⟨htop, husc, fun z hz v hD M hM ↦ ?_⟩
  let D : Set V := (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1
  have hD_comp : IsCompact D := (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := exists_real_upper_bound_of_usc hD_comp
    (fun w hw ↦ hu₁.lt_top (hD hw)) (hu₁.upperSemicontinuousOn.mono hD)
  obtain ⟨M₂, hM₂⟩ := exists_real_upper_bound_of_usc hD_comp
    (fun w hw ↦ hu₂.lt_top (hD hw)) (hu₂.upperSemicontinuousOn.mono hD)
  have hM₁_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u₁ (z + circleMap 0 1 θ • v) ≤ M₁ := fun θ _ ↦
    hM₁ _ (circleMap_mem_disc_image z v θ)
  have hM₂_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u₂ (z + circleMap 0 1 θ • v) ≤ M₂ := fun θ _ ↦
    hM₂ _ (circleMap_mem_disc_image z v θ)
  have hM₁_z : u₁ z ≤ M₁ := hM₁ z (center_mem_disc_image z v)
  have hM₂_z : u₂ z ≤ M₂ := hM₂ z (center_mem_disc_image z v)
  have hsum_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      (u₁ + u₂) (z + circleMap 0 1 θ • v) ≤ ((M₁ + M₂ : ℝ) : EReal) := fun θ hθ ↦ by
    rw [Pi.add_apply, EReal.coe_add]
    exact add_le_add (hM₁_θ θ hθ) (hM₂_θ θ hθ)
  have hsum_z : (u₁ + u₂) z ≤ ((M₁ + M₂ : ℝ) : EReal) := by
    rw [Pi.add_apply, EReal.coe_add]
    exact add_le_add hM₁_z hM₂_z
  refine forall_deficit_le_of_exists_bound (u := u₁ + u₂) htop hz hD hsum_θ hsum_z ?_ hM
  have hpoint : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      (((M₁ + M₂ : ℝ) : EReal) - (u₁ + u₂) (z + circleMap 0 1 θ • v)).toENNReal =
        ((M₁ : EReal) - u₁ (z + circleMap 0 1 θ • v)).toENNReal +
          ((M₂ : EReal) - u₂ (z + circleMap 0 1 θ • v)).toENNReal := fun θ hθ ↦
    toENNReal_coe_add_sub_add
      (hu₁.lt_top (hD (circleMap_mem_disc_image z v θ)))
      (hu₂.lt_top (hD (circleMap_mem_disc_image z v θ)))
      (hM₁_θ θ hθ) (hM₂_θ θ hθ)
  have hm₁ := measurable_circle_deficit hu₁.upperSemicontinuousOn hD M₁
  rw [setLIntegral_congr_fun measurableSet_Ioc hpoint, lintegral_add_left hm₁, mul_add,
    Pi.add_apply, toENNReal_coe_add_sub_add (hu₁.lt_top hz) (hu₂.lt_top hz) hM₁_z hM₂_z]
  exact add_le_add (hu₁.deficit_lintegral_le hz hD hM₁_θ) (hu₂.deficit_lintegral_le hz hD hM₂_θ)

private lemma toENNReal_coe_sub_mul_of_pos {M c : ℝ} (hc : 0 < c) {a : EReal}
    (ha_top : a < ⊤) (ha : (c : EReal) * a ≤ M) :
    ((M : EReal) - (c : EReal) * a).toENNReal =
      ENNReal.ofReal c * (((M / c : ℝ) : EReal) - a).toENNReal := by
  rcases eq_bot_or_bot_lt a with rfl | ha_bot
  · rw [EReal.coe_mul_bot_of_pos hc]
    simp [(ENNReal.ofReal_pos.2 hc).ne']
  · lift a to ℝ using ⟨ha_top.ne, ha_bot.ne'⟩ with ra
    rw [← EReal.coe_mul] at ha ⊢
    have hc_ra : c * ra ≤ M := EReal.coe_le_coe_iff.1 ha
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    field_simp [hc.ne']

/-- Scaling a plurisubharmonic function by a nonnegative real constant `0 ≤ c` (where `0 * ⊥ = 0`
in `EReal`) preserves plurisubharmonicity. -/
theorem IsPlurisubharmonicOn.const_mul {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    IsPlurisubharmonicOn (fun z ↦ (c : EReal) * u z) U := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using isPlurisubharmonicOn_coe_const 0 U
  · have htop : ∀ z ∈ U, (c : EReal) * u z < ⊤ := fun z hz ↦
      ((EReal.mul_ne_top (c : EReal) (u z)).2
        ⟨.inl (EReal.coe_ne_bot c), .inl (EReal.coe_nonneg.2 hc),
          .inl (EReal.coe_ne_top c), .inr (hu.ne_top hz)⟩).lt_top
    have hcont : Continuous fun x : EReal ↦ (c : EReal) * x :=
      continuous_iff_continuousAt.2 fun _ ↦ EReal.Tendsto.const_mul tendsto_id
        (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))
    have husc : UpperSemicontinuousOn (fun z ↦ (c : EReal) * u z) U :=
      hcont.comp_upperSemicontinuousOn hu.upperSemicontinuousOn
        fun _ _ h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc)
    refine ⟨htop, husc, fun z hz v hD M hM ↦ ?_⟩
    have hmul_div : (c : EReal) * ((M / c : ℝ) : EReal) = M := by
      rw [← EReal.coe_mul, mul_div_cancel₀ M hc_pos.ne']
    have hM_div : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        u (z + circleMap 0 1 θ • v) ≤ ((M / c : ℝ) : EReal) := fun θ hθ ↦
      (EReal.coe_mul_le_coe_mul_iff hc_pos _ _).1 ((hM θ hθ).trans_eq hmul_div.symm)
    have huz_mul : (c : EReal) * u z ≤ M :=
      (mul_le_mul_of_nonneg_left (hu.le_of_forall_circle_le hz hD hM_div)
        (EReal.coe_nonneg.2 hc)).trans_eq hmul_div
    have hpoint : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (c : EReal) * u (z + circleMap 0 1 θ • v)).toENNReal =
          ENNReal.ofReal c *
            (((M / c : ℝ) : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal := fun θ hθ ↦
      toENNReal_coe_sub_mul_of_pos hc_pos
        (hu.lt_top (hD (circleMap_mem_disc_image z v θ))) (hM θ hθ)
    have hm := measurable_circle_deficit hu.upperSemicontinuousOn hD (M / c)
    rw [setLIntegral_congr_fun measurableSet_Ioc hpoint, lintegral_const_mul _ hm,
      ← mul_assoc, mul_comm _ (ENNReal.ofReal c), mul_assoc,
      toENNReal_coe_sub_mul_of_pos hc_pos (hu.lt_top hz) huz_mul]
    exact mul_le_mul_of_nonneg_left (hu.deficit_lintegral_le hz hD hM_div) zero_le

/-- Pointwise supremum `u₁ ⊔ u₂` of two plurisubharmonic functions on `U` is plurisubharmonic on
`U`. -/
theorem IsPlurisubharmonicOn.sup {u₁ u₂ : V → EReal} {U : Set V}
    (hu₁ : IsPlurisubharmonicOn u₁ U) (hu₂ : IsPlurisubharmonicOn u₂ U) :
    IsPlurisubharmonicOn (u₁ ⊔ u₂) U := by
  refine ⟨fun z hz ↦ sup_lt_iff.2 ⟨hu₁.lt_top hz, hu₂.lt_top hz⟩,
    hu₁.upperSemicontinuousOn.sup hu₂.upperSemicontinuousOn, fun z hz v hD M hM ↦ ?_⟩
  have hM₁ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u₁ (z + circleMap 0 1 θ • v) ≤ M :=
    fun θ hθ ↦ le_sup_left.trans (hM θ hθ)
  have hM₂ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u₂ (z + circleMap 0 1 θ • v) ≤ M :=
    fun θ hθ ↦ le_sup_right.trans (hM θ hθ)
  rcases le_total (u₂ z) (u₁ z) with hle | hle
  · rw [Pi.sup_apply, sup_eq_left.2 hle]
    refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_)
      zero_le).trans (hu₁.deficit_lintegral_le hz hD hM₁)
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl le_sup_left)
  · rw [Pi.sup_apply, sup_eq_right.2 hle]
    refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_)
      zero_le).trans (hu₂.deficit_lintegral_le hz hD hM₂)
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl le_sup_right)

/-- Pointwise maximum `fun z ↦ max (u₁ z) (u₂ z)` of two plurisubharmonic functions on `U` is
plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.max {u₁ u₂ : V → EReal} {U : Set V}
    (hu₁ : IsPlurisubharmonicOn u₁ U) (hu₂ : IsPlurisubharmonicOn u₂ U) :
    IsPlurisubharmonicOn (fun z ↦ max (u₁ z) (u₂ z)) U :=
  hu₁.sup hu₂

/-- **Complex-affine pullback.** If `u` is plurisubharmonic on `U ⊆ V`, `L : W →L[ℂ] V` is a
continuous `ℂ`-linear map, and `z₀ ∈ V`, then `w ↦ u (L w + z₀)` is plurisubharmonic on
`{w : W | L w + z₀ ∈ U}`. -/
theorem IsPlurisubharmonicOn.comp_continuousLinearMap_add_const {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) (L : W →L[ℂ] V) (z₀ : V) :
    IsPlurisubharmonicOn (fun w ↦ u (L w + z₀)) {w : W | L w + z₀ ∈ U} := by
  let g : W → V := fun w ↦ L w + z₀
  have hg_cont : Continuous g := L.continuous.add continuous_const
  refine ⟨fun _ hw ↦ hu.lt_top hw,
    hu.upperSemicontinuousOn.comp hg_cont.continuousOn (mapsTo_preimage g U),
    fun w hw v hD M hM ↦ ?_⟩
  have haff : ∀ ζ : ℂ, L (w + ζ • v) + z₀ = (L w + z₀) + ζ • L v := fun ζ ↦ by
    rw [map_add, map_smul, add_right_comm]
  have hD_V : (fun ζ : ℂ ↦ (L w + z₀) + ζ • L v) '' closedBall (0 : ℂ) 1 ⊆ U := by
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [← haff ζ]
    exact hD (mem_image_of_mem _ hζ)
  have hM_V : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      u ((L w + z₀) + circleMap 0 1 θ • L v) ≤ M := fun θ hθ ↦ by
    rw [← haff]
    exact hM θ hθ
  simpa only [haff] using hu.deficit_lintegral_le hw hD_V hM_V

/-- Precomposition with a continuous `ℂ`-linear map `L : W →L[ℂ] V` preserves plurisubharmonicity
on `L ⁻¹' U`. -/
theorem IsPlurisubharmonicOn.comp_continuousLinearMap {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) (L : W →L[ℂ] V) :
    IsPlurisubharmonicOn (fun w ↦ u (L w)) (L ⁻¹' U) := by
  change IsPlurisubharmonicOn (fun w ↦ u (L w)) {w : W | L w ∈ U}
  simpa only [add_zero] using hu.comp_continuousLinearMap_add_const L 0

/-- **Post-composition with a convex nondecreasing function.** If `φ : V → ℝ` is continuous and
plurisubharmonic on `U`, and `χ : ℝ → ℝ` is convex on `univ` and monotone, then `χ ∘ φ` is
continuous and plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.comp_convexOn_monotone {φ : V → ℝ} {U : Set V}
    (hφ : ContinuousOn φ U) (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    {χ : ℝ → ℝ} (hχ_conv : ConvexOn ℝ univ χ) (hχ_mono : Monotone χ) :
    ContinuousOn (fun z ↦ χ (φ z)) U ∧
      IsPlurisubharmonicOn (fun z ↦ (χ (φ z) : EReal)) U := by
  have hχ_cont : Continuous χ := continuousOn_univ.1 (hχ_conv.continuousOn isOpen_univ)
  have hcomp_cont : ContinuousOn (fun z ↦ χ (φ z)) U := hχ_cont.comp_continuousOn hφ
  refine ⟨hcomp_cont, (isPlurisubharmonicOn_coe_iff hcomp_cont).2 fun z hz v hD ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : NeZero μ := neZero_volume_restrict_two_pi
  have hγ_cont : Continuous fun θ : ℝ ↦ φ (z + circleMap 0 1 θ • v) :=
    hφ.comp_continuous (by fun_prop) fun θ ↦ hD (circleMap_mem_disc_image z v θ)
  have hjensen := hχ_conv.map_average_le (μ := μ) hχ_cont.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hγ_cont.intervalIntegrable 0 (2 * Real.pi)).1
    ((hχ_cont.comp hγ_cont).intervalIntegrable 0 (2 * Real.pi)).1
  rw [show μ = volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) from rfl,
    average_restrict_two_pi_eq_circleAverage (fun ζ ↦ φ (z + ζ • v)),
    average_restrict_two_pi_eq_circleAverage (fun ζ ↦ χ (φ (z + ζ • v)))] at hjensen
  exact (hχ_mono (hu.le_circleAverage hφ hz hD)).trans hjensen

end ConeLattice

end Complex
