/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Tent

/-!
# M04 (part 1): Theorem 2.1

Blueprint: `blueprint/M04_Theorem21.md`, §§1–3.  Paper: pp. 573–574.

**Theorem 2.1.** Let `μ` be a positive measure on `E`, `n = dim E`, `0 < α < n` and `1 < p < ∞`.
Then `T_α μ ∈ L^p(E)` if and only if `μ*_α ∈ L^p(E)`.

The paper assumes `n > 2`; this is not needed (NOTEBOOK S-entry).  The proof follows the paper:
`T_α μ = (n − α) A(μ̃)` for `μ̃ = μ ⊗ t^{α−1} dt` (`rieszPotential_eq_mul_coneIntegral`), the
`A`–`C` estimate of M03 (proved there; cited from [CMS, §6] in the paper), and `C(μ̃) ≲ μ*_α`
(`carlesonFn_rieszLift_le`).  We prove the quantitative form
`∫ (T_α μ)^p ≤ C ∫ (μ*_α)^p` (`rieszPotential_lintegral_rpow_le`), for every Borel measure `μ`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weight `t^{α−1} dt` on `(0, ∞)`. -/
def rieszWeight (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (t ^ (α - 1))

/-- The lifted measure `μ̃ = μ ⊗ t^{α−1} dt` on `E × (0, ∞)` of the proof of Theorem 2.1. -/
def rieszLift (α : ℝ) (μ : Measure E) : Measure (E × ℝ) :=
  μ.prod (rieszWeight α)

instance (α : ℝ) : SFinite (rieszWeight α) := by
  unfold rieszWeight; infer_instance

instance (α : ℝ) (μ : Measure E) [SFinite μ] : SFinite (rieszLift α μ) := by
  unfold rieszLift; infer_instance

omit [FiniteDimensional ℝ E] in
/-- `μ*_α ≤ T_α μ` pointwise (the paper: "`μ*_α` is pointwise dominated by `T_α μ`"; with the
normalisation of `fracMaximal` the constant is `1`). -/
theorem fracMaximal_le_rieszPotential {α : ℝ} (hα : α ≤ finrank ℝ E) (μ : Measure E) (x : E) :
    fracMaximal α μ x ≤ rieszPotential α μ x := by
  refine iSup₂_le fun t _ => ?_
  calc μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E)
      = ∫⁻ _ in ball x t, ENNReal.ofReal t ^ (α - finrank ℝ E) ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in ball x t, edist x y ^ (α - finrank ℝ E) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        refine ennreal_rpow_le_rpow_of_nonpos ?_ (by linarith)
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_ball'.1 hy).le
    _ ≤ rieszPotential α μ x := setLIntegral_le_lintegral _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Each radius gives a bound: `μ(B(x, t)) ≤ μ*_α(x) t^{n−α}`. -/
theorem measure_ball_le_fracMaximal (α : ℝ) (μ : Measure E) (x : E) {t : ℝ} (ht : 0 < t) :
    μ (ball x t) ≤ fracMaximal α μ x * ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α) := by
  have h1 : fracMaximal α μ x ≥ μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E) :=
    le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) =>
      μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E)) t ht
  have h0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have h2 : ENNReal.ofReal t ^ (α - finrank ℝ E) * ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α)
      = 1 := by
    rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]
    simp
  calc μ (ball x t) = μ (ball x t) * (ENNReal.ofReal t ^ (α - finrank ℝ E) *
        ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α)) := by rw [h2, mul_one]
    _ = μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E) *
        ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α) := by rw [mul_assoc]
    _ ≤ _ := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The one-dimensional identity behind `T_α μ(x) = (n − α) ∫_0^∞ t^{α−n−1} μ(B(x,t)) dt`:
`|x − y|^{α−n} = (n − α) ∫_{|x−y|}^∞ t^{α−n−1} dt` (both sides are `∞` when `x = y`). -/
theorem edist_rpow_eq_lintegral {α : ℝ} (hα : α < finrank ℝ E) (x y : E) :
    edist x y ^ (α - finrank ℝ E) =
      ENNReal.ofReal (finrank ℝ E - α) *
        ∫⁻ t in Ioi (dist x y), ENNReal.ofReal (t ^ (α - finrank ℝ E - 1)) := by
  have hd := dist_nonneg (x := x) (y := y)
  have hs : α - finrank ℝ E - 1 < -1 := by linarith
  rcases hd.eq_or_lt with h0 | hpos
  · have : edist x y = 0 := by rw [edist_dist, ← h0]; simp
    rw [← h0, this, ENNReal.zero_rpow_of_neg (by linarith)]
    have h1 : ∫⁻ t in Ioo 0 (1 : ℝ), ENNReal.ofReal (t ^ (α - finrank ℝ E - 1)) = ∞ :=
      Harmonic.lintegral_Ioo_rpow_eq_top one_pos hs.le
    have h2 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (α - finrank ℝ E - 1)) = ∞ :=
      top_unique (h1 ▸ lintegral_mono_set Ioo_subset_Ioi_self)
    rw [h2, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · rw [Harmonic.lintegral_Ioi_rpow hpos hs]
    have e1 : α - finrank ℝ E - 1 + 1 = α - finrank ℝ E := by ring
    have e2 : -(α - finrank ℝ E) = finrank ℝ E - α := by ring
    rw [e1, e2, ← ENNReal.ofReal_mul (by linarith),
      mul_div_cancel₀ _ (by linarith : (finrank ℝ E : ℝ) - α ≠ 0),
      ← ENNReal.ofReal_rpow_of_pos hpos, ← edist_dist]

omit [FiniteDimensional ℝ E] in
/-- `T_α μ = (n − α) A(μ̃)` (the second display of the proof of Theorem 2.1). -/
theorem rieszPotential_eq_mul_coneIntegral {α : ℝ} (hα : α < finrank ℝ E) (μ : Measure E)
    (x : E) :
    rieszPotential α μ x = ENNReal.ofReal (finrank ℝ E - α) * coneIntegral (rieszLift α μ) x := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (α - 1))) := by fun_prop
  have h1 : coneIntegral (rieszLift α μ) x = ∫⁻ y, (∫⁻ t in Ioi (dist x y),
      ENNReal.ofReal (t ^ (α - finrank ℝ E - 1))) ∂μ := by
    unfold rieszLift rieszWeight
    rw [coneIntegral_prod_withDensity μ (Ioi 0) hw x]
    refine lintegral_congr fun y => ?_
    rw [Set.Ioi_inter_Ioi, max_eq_left dist_nonneg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := lt_of_le_of_lt dist_nonneg ht
    rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← Real.rpow_add ht]
    congr 2
    ring
  rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rieszPotential]
  exact lintegral_congr fun y => edist_rpow_eq_lintegral hα x y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ̃` lives on the tent over `E`, i.e. on `{t > 0}`. -/
theorem rieszLift_tent_univ_compl (α : ℝ) (μ : Measure E) :
    rieszLift α μ (tent (univ : Set E))ᶜ = 0 := by
  have : (tent (univ : Set E))ᶜ = univ ×ˢ Iic (0 : ℝ) := by
    ext p
    simp [tent, not_lt]
  rw [this, rieszLift, Measure.prod_prod, rieszWeight, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by
    ext t; simp
  simp [this]

/-- `∫_0^r t^{α−1} dt = r^α / α`. -/
theorem rieszWeight_Ioc {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    rieszWeight α (Ioc 0 r) = ENNReal.ofReal (r ^ α / α) := by
  rw [rieszWeight, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have h1 : Ioc 0 r ∩ Ioi 0 = Ioc 0 r := by
    ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; tauto
  rw [h1, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
    Harmonic.lintegral_Ioo_rpow hr (by linarith : (-1 : ℝ) < α - 1)]
  rw [show α - 1 + 1 = α by ring]

/-- `C(μ̃) ≲ μ*_α` (the end of the proof of Theorem 2.1):
`C(μ̃)(x) ≤ 2^{n−α} / (α |B(0,1)|) · μ*_α(x)`. -/
theorem carlesonFn_rieszLift_le [Nontrivial E] {α : ℝ} (hα : 0 < α) (μ : Measure E) (x : E) :
    carlesonFn (rieszLift α μ) x ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) / volume (ball (0 : E) 1) *
        fracMaximal α μ x := by
  unfold carlesonFn ballMaximal
  refine iSup_le fun c => iSup_le fun r => iSup_le fun hx' => ?_
  have hr : 0 < r := by
    have := dist_nonneg (x := x) (y := c)
    have := mem_ball.1 hx'
    linarith
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  have hball : volume (ball c r) = ENNReal.ofReal (r ^ finrank ℝ E) * ω := by
    rw [Measure.addHaar_ball_of_pos _ _ hr]
  refine ENNReal.div_le_of_le_mul ?_
  have hmid : rieszLift α μ (tent (ball c r)) ≤ μ (ball c r) * ENNReal.ofReal (r ^ α / α) := by
    calc rieszLift α μ (tent (ball c r))
        ≤ rieszLift α μ (ball c r ×ˢ Ioc 0 r) := measure_mono (tent_ball_subset c r)
      _ = μ (ball c r) * ENNReal.ofReal (r ^ α / α) := by
        rw [rieszLift, Measure.prod_prod, rieszWeight_Ioc hα hr.le]
  have h2 : μ (ball c r) ≤ μ (ball x (2 * r)) := by
    refine measure_mono (Metric.ball_subset_ball' ?_)
    have := mem_ball.1 hx'
    rw [dist_comm] at this
    linarith [dist_comm c x]
  have h3 := measure_ball_le_fracMaximal α μ x (by linarith : 0 < 2 * r)
  have hreal : ENNReal.ofReal (2 * r) ^ ((finrank ℝ E : ℝ) - α) * ENNReal.ofReal (r ^ α / α)
      = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) *
        ENNReal.ofReal (r ^ finrank ℝ E) := by
    rw [ENNReal.ofReal_rpow_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hrn : r ^ finrank ℝ E = r ^ ((finrank ℝ E : ℝ) - α) * r ^ α := by
      rw [← Real.rpow_add hr]; simp
    rw [Real.mul_rpow (by norm_num) hr.le, hrn]
    ring
  calc rieszLift α μ (tent (ball c r))
      ≤ μ (ball x (2 * r)) * ENNReal.ofReal (r ^ α / α) := hmid.trans (by gcongr)
    _ ≤ fracMaximal α μ x * ENNReal.ofReal (2 * r) ^ ((finrank ℝ E : ℝ) - α) *
          ENNReal.ofReal (r ^ α / α) := by gcongr
    _ = fracMaximal α μ x * (ENNReal.ofReal (2 * r) ^ ((finrank ℝ E : ℝ) - α) *
          ENNReal.ofReal (r ^ α / α)) := by rw [mul_assoc]
    _ = _ := by
      have hK : ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) / ω * ω =
          ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) := ENNReal.div_mul_cancel hω0 hωt
      rw [hreal, hball]
      calc _ = (ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) / ω * ω) *
              fracMaximal α μ x * ENNReal.ofReal (r ^ finrank ℝ E) := by rw [hK]; ring
        _ = _ := by ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If some ball has infinite `μ`-measure, then `μ*_α ≡ ∞`. -/
theorem fracMaximal_eq_top_of_measure_ball_eq_top {α : ℝ} {μ : Measure E} {x₀ : E} {r₀ : ℝ}
    (h : μ (ball x₀ r₀) = ∞) (x : E) : fracMaximal α μ x = ∞ := by
  have hr₀ : 0 < r₀ := by
    by_contra hh
    rw [Metric.ball_eq_empty.2 (not_lt.1 hh)] at h
    simp at h
  have ht : 0 < r₀ + dist x₀ x := by positivity
  have h1 : μ (ball x (r₀ + dist x₀ x)) = ∞ :=
    top_unique (h ▸ measure_mono (Metric.ball_subset_ball' le_rfl))
  have h2 : ENNReal.ofReal (r₀ + dist x₀ x) ^ (α - finrank ℝ E) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = μ (ball x (r₀ + dist x₀ x)) *
        ENNReal.ofReal (r₀ + dist x₀ x) ^ (α - finrank ℝ E) := by
        rw [h1, ENNReal.top_mul h2]
    _ ≤ fracMaximal α μ x := le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) =>
      μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E)) _ ht

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A measure that is finite on balls is σ-finite. -/
theorem sigmaFinite_of_measure_ball_lt_top {μ : Measure E}
    (h : ∀ (x : E) (r : ℝ), 0 < r → μ (ball x r) < ∞) : SigmaFinite μ := by
  exact Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ)
    { set := fun k => ball 0 ((k : ℝ) + 1)
      set_mem := fun _ => trivial
      finite := fun k => h 0 _ (by positivity)
      spanning := Metric.iUnion_ball_nat_succ 0 }

/-- **Theorem 2.1, quantitative form**: `∫ (T_α μ)^p ≤ C ∫ (μ*_α)^p` for every Borel measure `μ`
on `E`, with `C` depending only on `α`, `p` and `E`. -/
theorem rieszPotential_lintegral_rpow_le {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E)
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure E,
      ∫⁻ x, rieszPotential α μ x ^ p ≤ ENNReal.ofReal C * ∫⁻ x, fracMaximal α μ x ^ p := by
  have hn : 0 < finrank ℝ E := Nat.cast_pos.1 (hα₀.trans hαn)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨C₀, hC₀, hCMS⟩ := Harmonic.lintegral_coneIntegral_rpow_le (E := E) hp
  have hω0 : volume (ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hωt : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hωr : 0 < (volume (ball (0 : E) 1)).toReal := ENNReal.toReal_pos hω0 hωt
  have hp0 : 0 < p := by linarith
  set K₁r : ℝ := (2 ^ ((finrank ℝ E : ℝ) - α) / α) / (volume (ball (0 : E) 1)).toReal with hK₁r
  have hK₁pos : 0 < K₁r := by
    have : 0 < α := hα₀
    positivity
  have hK₁ : ENNReal.ofReal K₁r = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) /
      volume (ball (0 : E) 1) := by
    rw [hK₁r, ENNReal.ofReal_div_of_pos hωr, ENNReal.ofReal_toReal hωt]
  have hna : 0 < (finrank ℝ E : ℝ) - α := by linarith
  refine ⟨(finrank ℝ E - α) ^ p * C₀ * K₁r ^ p, by positivity, fun μ => ?_⟩
  by_cases hA : ∃ (x₀ : E) (r₀ : ℝ), μ (ball x₀ r₀) = ∞
  · obtain ⟨x₀, r₀, h⟩ := hA
    have hvol : volume (univ : Set E) ≠ 0 := by
      intro h0
      exact hω0 (measure_mono_null (subset_univ _) h0)
    have : ∫⁻ x, fracMaximal α μ x ^ p = ∞ := by
      simp_rw [fracMaximal_eq_top_of_measure_ball_eq_top h, ENNReal.top_rpow_of_pos hp0]
      rw [lintegral_const, ENNReal.top_mul hvol]
    rw [this, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · push Not at hA
    have hfin : ∀ (x : E) (r : ℝ), 0 < r → μ (ball x r) < ∞ := fun x r _ =>
      lt_top_iff_ne_top.2 (hA x r)
    have : SigmaFinite μ := sigmaFinite_of_measure_ball_lt_top hfin
    have h1 : ∫⁻ x, rieszPotential α μ x ^ p =
        ENNReal.ofReal (finrank ℝ E - α) ^ p * ∫⁻ x, coneIntegral (rieszLift α μ) x ^ p := by
      simp_rw [rieszPotential_eq_mul_coneIntegral hαn μ,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul']
      exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have h2 := hCMS (rieszLift α μ) univ (rieszLift_tent_univ_compl α μ)
    rw [Measure.restrict_univ] at h2
    have h3 : ∫⁻ x, carlesonFn (rieszLift α μ) x ^ p ≤
        ENNReal.ofReal K₁r ^ p * ∫⁻ x, fracMaximal α μ x ^ p := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [hK₁]
      exact carlesonFn_rieszLift_le hα₀ μ x
    calc ∫⁻ x, rieszPotential α μ x ^ p
        = ENNReal.ofReal (finrank ℝ E - α) ^ p * ∫⁻ x, coneIntegral (rieszLift α μ) x ^ p := h1
      _ ≤ ENNReal.ofReal (finrank ℝ E - α) ^ p * (ENNReal.ofReal C₀ *
          ∫⁻ x, carlesonFn (rieszLift α μ) x ^ p) := by gcongr
      _ ≤ ENNReal.ofReal (finrank ℝ E - α) ^ p * (ENNReal.ofReal C₀ *
          (ENNReal.ofReal K₁r ^ p * ∫⁻ x, fracMaximal α μ x ^ p)) := by gcongr
      _ = ENNReal.ofReal ((finrank ℝ E - α) ^ p * C₀ * K₁r ^ p) *
          ∫⁻ x, fracMaximal α μ x ^ p := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hna.le hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hK₁pos.le hp0.le]
        ring

/-- **Theorem 2.1** (p. 573).  Let `μ` be a positive measure on `E` (`n = dim E`, the hypothesis
`n > 2` of the paper is not needed), `1 < p < ∞` and `0 < α < n`.  Then `T_α μ ∈ L^p(E)` if and
only if `μ*_α ∈ L^p(E)`. -/
theorem theorem2_1 {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E) (hp : 1 < p)
    (μ : Measure E) :
    ∫⁻ x, rieszPotential α μ x ^ p < ∞ ↔ ∫⁻ x, fracMaximal α μ x ^ p < ∞ := by
  constructor
  · intro h
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h
    exact ENNReal.rpow_le_rpow (fracMaximal_le_rieszPotential hαn.le μ x) (by linarith)
  · intro h
    obtain ⟨C, _, hC⟩ := rieszPotential_lintegral_rpow_le hα₀ hαn hp (E := E)
    exact lt_of_le_of_lt (hC μ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

end BrOC
