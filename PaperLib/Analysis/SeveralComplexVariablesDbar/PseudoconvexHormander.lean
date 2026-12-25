/-
From PaperLib (https://github.com/google-deepmind/formal-papers, commit da9b15a), by The Formal
Papers Authors, Apache 2.0 license. Modified in this repository: see VENDORED.md.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension
public import TauCeti.Analysis.Complex.Wirtinger.Forms
public import TauCeti.Analysis.Complex.Wirtinger.Polydisc
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.ExhaustionHormander
import PaperLib.Analysis.SeveralComplexVariablesDbar.Hypoellipticity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Hörmander's Weighted `L²` `∂̄`-Existence Theorem on Pseudoconvex Domains

Pure-proof under standard Lean axioms of Hörmander's weighted `L²` existence theorem for `(0, 1)`
`∂̄`-equations on
arbitrary pseudoconvex open sets `Ω ⊆ ι → ℂ`, together with its standard corollaries (Kohn
canonical solution, smooth `C^∞` classical upgrade, constant-curvature and arbitrary `C²`
plurisubharmonic weights, unweighted decay, sharp `e * R ^ 2` bounded-domain estimates, and
global smooth `(0, 1)`-exactness on domains admitting a smooth strictly plurisubharmonic
exhaustion).

## Main declarations

* `Complex.exists_hasWeakDelBarOn_hormander_l2_of_isPseudoconvex`: Hörmander's weighted `L²`
  existence theorem on arbitrary pseudoconvex domains (Hörmander 1965, Theorems 2.2.1' and 2.2.3;
  Hörmander 1990, Theorem 4.4.1).
* `Complex.exists_hasWeakDelBarOn_hormander_l2_orthogonal_of_isPseudoconvex`,
  `Complex.exists_contDiffOn_hormander_l2_of_isPseudoconvex`,
  `Complex.exists_hasWeakDelBarOn_hormander_l2_const_of_isPseudoconvex`,
  `Complex.exists_contDiffOn_hormander_l2_const_of_isPseudoconvex`: Kohn canonical solution, `C^∞`
  classical upgrade, and constant-curvature specializations.
* `Complex.exists_hasWeakDelBarOn_hormander_l2_psh_weight_of_isPseudoconvex`,
  `Complex.exists_hasWeakDelBarOn_hormander_l2_unweighted_of_isPseudoconvex`,
  `Complex.exists_hasWeakDelBarOn_hormander_l2_of_subset_euclideanBall`,
  `Complex.exists_hasWeakDelBarOn_unweighted_of_subset_euclideanBall`: arbitrary `C²`
  plurisubharmonic weights (Hörmander 1990, Theorem 4.4.2) and sharp `e * R ^ 2` bounded estimates.
* `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_hasSmoothStrictlyPshExhaustion`:
  global smooth `(0, 1)`-exactness.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

/-! ### standard Lean axioms Auxiliary Lemmas for Weight Constructions -/

section StandardAxiomsHelpers

private lemma contDiff_one_add_sum_norm_sq {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ι → ℂ ↦ 1 + ∑ j : ι, ‖z j‖ ^ 2) :=
  contDiff_const.add (.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j))

private lemma one_add_sum_norm_sq_pos {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    0 < 1 + ∑ j : ι, ‖z j‖ ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma fderiv_one_add_sum_norm_sq_apply {ι : Type*} [Fintype ι] (z v : ι → ℂ) :
    fderiv ℝ (fun y : ι → ℂ ↦ 1 + ∑ j : ι, ‖y j‖ ^ 2) z v =
      2 * ∑ j : ι, (conj (z j) * v j).re := by
  let pR (j : ι) : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j
  have hd_term (j : ι) : HasFDerivAt (fun y : ι → ℂ ↦ ‖y j‖ ^ 2)
      ((2 • innerSL ℝ (z j)).comp (pR j)) z :=
    HasFDerivAt.comp (g := fun w : ℂ ↦ ‖w‖ ^ 2) z
      (hasStrictFDerivAt_norm_sq (z j)).hasFDerivAt (pR j).hasFDerivAt
  have hd : HasFDerivAt (fun y : ι → ℂ ↦ 1 + ∑ j : ι, ‖y j‖ ^ 2)
      (0 + ∑ j : ι, (2 • innerSL ℝ (z j)).comp (pR j)) z :=
    (hasFDerivAt_const (1 : ℝ) z).add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hd_term j)
  rw [hd.fderiv, zero_add]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, pR,
    ContinuousLinearMap.proj_apply, Complex.inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add]; ring

private lemma leviForm_one_add_sum_norm_sq_re_self {ι : Type*} [Fintype ι] (z v : ι → ℂ) :
    (TauCeti.leviForm (fun y : ι → ℂ ↦ 1 + ∑ j : ι, ‖y j‖ ^ 2) z v v).re =
      ∑ j : ι, ‖v j‖ ^ 2 := by
  have heq : (fun y : ι → ℂ ↦ 1 + ∑ j : ι, ‖y j‖ ^ 2) =
      (fun _ : ι → ℂ ↦ ((1 : ℂ)).re) + bargmannFockWeight 1 := by
    ext y; simp [bargmannFockWeight_def]
  rw [heq, TauCeti.leviForm_add contDiff_const.contDiffAt
    (contDiff_bargmannFockWeight 1).contDiffAt,
    TauCeti.leviForm_re_eq_zero (g := fun _ : ι → ℂ ↦ (1 : ℂ)) contDiffAt_const]
  simp only [zero_add, re_leviForm_bargmannFockWeight_self, one_mul]

private lemma inv_sq_mul_sum_norm_sq_le_re_leviForm_log {ι : Type*} [Fintype ι] (z v : ι → ℂ) :
    ((1 + ∑ j : ι, ‖z j‖ ^ 2) ^ 2)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 ≤
      (TauCeti.leviForm (fun y : ι → ℂ ↦ Real.log (1 + ∑ j : ι, ‖y j‖ ^ 2)) z v v).re := by
  set s : (ι → ℂ) → ℝ := fun y ↦ 1 + ∑ j : ι, ‖y j‖ ^ 2
  have hs_pos : 0 < s z := one_add_sum_norm_sq_pos z
  have hs_c2 : ContDiffAt ℝ 2 s z := (contDiff_one_add_sum_norm_sq (n := 2)).contDiffAt
  have hlog_c2 : ContDiffAt ℝ 2 Real.log (s z) := (Real.contDiffAt_log.mpr hs_pos.ne').of_le le_top
  have hd2 : iteratedDeriv 2 Real.log (s z) = -((s z) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv Real.log =ᶠ[𝓝 (s z)] fun t : ℝ ↦ t⁻¹ :=
      Filter.mem_of_superset (isOpen_ne.mem_nhds hs_pos.ne') fun t _ ↦ Real.deriv_log t
    rw [hev.deriv_eq, deriv_inv]
  have hlevi_eq : (TauCeti.leviForm (Real.log ∘ s) z v v).re =
      (s z)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 -
        ((s z) ^ 2)⁻¹ * ((fderiv ℝ s z v ^ 2 + fderiv ℝ s z (I • v) ^ 2) / 4) := by
    rw [TauCeti.re_leviForm_apply, TauCeti.fderiv_fderiv_scalar_comp_apply hlog_c2 hs_c2,
      TauCeti.fderiv_fderiv_scalar_comp_apply hlog_c2 hs_c2, Real.deriv_log (s z), hd2]
    have hre : (fderiv ℝ (fderiv ℝ s) z v v + fderiv ℝ (fderiv ℝ s) z (I • v) (I • v)) / 4 =
        ∑ j : ι, ‖v j‖ ^ 2 := by
      rw [← TauCeti.re_leviForm_apply, leviForm_one_add_sum_norm_sq_re_self]
    simp only [smul_eq_mul]; linear_combination (s z)⁻¹ * hre
  have hcs : (fderiv ℝ s z v ^ 2 + fderiv ℝ s z (I • v) ^ 2) / 4 ≤
      (∑ j : ι, ‖z j‖ ^ 2) * ∑ j : ι, ‖v j‖ ^ 2 := by
    set w : ℂ := ∑ j : ι, conj (z j) * v j
    have hv1 : fderiv ℝ s z v = 2 * w.re := by rw [fderiv_one_add_sum_norm_sq_apply, re_sum]
    have hv2 : fderiv ℝ s z (I • v) = -2 * w.im := by
      rw [fderiv_one_add_sum_norm_sq_apply, im_sum]
      have hterm : ∀ j : ι, (conj (z j) * (I • v) j).re = -(conj (z j) * v j).im := fun j ↦ by
        simp [Pi.smul_apply, smul_eq_mul, mul_comm I (v j), ← mul_assoc]
      simp_rw [hterm, Finset.sum_neg_distrib]; ring
    rw [show (fderiv ℝ s z v ^ 2 + fderiv ℝ s z (I • v) ^ 2) / 4 = ‖w‖ ^ 2 by
      rw [hv1, hv2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    have hle1 : ‖w‖ ≤ ∑ j : ι, ‖z j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_conj])
    exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z j‖) (fun j ↦ ‖v j‖))
  have hbound := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ ((s z) ^ 2)⁻¹)
  have halg : ((s z) ^ 2)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 =
      (s z)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 -
        ((s z) ^ 2)⁻¹ * ((∑ j : ι, ‖z j‖ ^ 2) * ∑ j : ι, ‖v j‖ ^ 2) := by
    have hne : s z ≠ 0 := hs_pos.ne'
    have hsub : s z - ∑ j : ι, ‖z j‖ ^ 2 = 1 := by simp [s]
    field_simp [hne]; linear_combination (∑ j : ι, ‖v j‖ ^ 2) * hsub
  change ((s z) ^ 2)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm (Real.log ∘ s) z v v).re
  linarith

private lemma re_leviForm_translated_norm_sq_self {ι : Type*} [Fintype ι]
    (z₀ : ι → ℂ) (κ : ℝ) (z v : ι → ℂ) :
    (TauCeti.leviForm (fun y : ι → ℂ ↦ κ * ∑ j : ι, ‖y j - z₀ j‖ ^ 2) z v v).re =
      κ * ∑ j : ι, ‖v j‖ ^ 2 := by
  let g : (ι → ℂ) → (ι → ℂ) := id - fun _ ↦ z₀
  have hg_c2 : ContDiffAt ℂ 2 g z := (contDiff_id.sub contDiff_const).contDiffAt
  have hfg : (fun y : ι → ℂ ↦ κ * ∑ j : ι, ‖y j - z₀ j‖ ^ 2) = bargmannFockWeight κ ∘ g := by
    ext y; simp [g, bargmannFockWeight_def]
  have hdg : fderiv ℂ g z = ContinuousLinearMap.id ℂ (ι → ℂ) := by
    simpa [g] using ((hasFDerivAt_id z).sub (hasFDerivAt_const z₀ z)).fderiv
  rw [hfg, TauCeti.leviForm_comp_apply (contDiff_bargmannFockWeight κ).contDiffAt hg_c2,
    hdg, ContinuousLinearMap.id_apply, re_leviForm_bargmannFockWeight_self]

/-! #### Smooth Convex Rapidly-Growing Ramp and Piecewise-Linear Lower Bound -/

private noncomputable def cubicRamp (t : ℝ) : ℝ := if t ≤ 0 then 0 else t ^ 3

private noncomputable def cubicRampDeriv (t : ℝ) : ℝ := if t ≤ 0 then 0 else 3 * t ^ 2

private noncomputable def cubicRampDeriv2 (t : ℝ) : ℝ := if t ≤ 0 then 0 else 6 * t

private lemma cubicRamp_nonneg (t : ℝ) : 0 ≤ cubicRamp t := by
  dsimp only [cubicRamp]; split_ifs with h <;> [exact le_rfl; exact pow_nonneg (le_of_not_ge h) 3]

private lemma hasDerivAt_cubicRamp (t : ℝ) : HasDerivAt cubicRamp (cubicRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicRamp =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [cubicRamp, hx.le]
    simpa [cubicRampDeriv, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [cubicRampDeriv, le_rfl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ x ^ 2) (fun x ↦ ?_)
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, cubicRamp, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    split_ifs with hx
    · simp [sq_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), show x⁻¹ * x ^ 3 = x ^ 2 by field_simp [hxpos.ne']]
  · have hev : cubicRamp =ᶠ[𝓝 t] fun x ↦ x ^ 3 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [cubicRamp, not_le.mpr hx]
    simpa [cubicRampDeriv, not_le.mpr ht, mul_comm] using
      (hasDerivAt_pow 3 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_cubicRampDeriv (t : ℝ) :
    HasDerivAt cubicRampDeriv (cubicRampDeriv2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicRampDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [cubicRampDeriv, hx.le]
    simpa [cubicRampDeriv2, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [cubicRampDeriv2, le_rfl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ 3 * |x|) (fun x ↦ ?_) (by
      simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 3 * |x|).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    simp only [zero_add, cubicRampDeriv, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    split_ifs with hx
    · simp [abs_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), abs_of_pos hxpos,
        show x⁻¹ * (3 * x ^ 2) = 3 * x by field_simp [hxpos.ne']]
  · have hev : cubicRampDeriv =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [cubicRampDeriv, not_le.mpr hx]
    have h : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring
    simpa [cubicRampDeriv2, not_le.mpr ht] using h.congr_of_eventuallyEq hev

private lemma contDiff_cubicRamp : ContDiff ℝ 2 cubicRamp := by
  have hcont2 : Continuous cubicRampDeriv2 := by
    rw [show cubicRampDeriv2 = fun t : ℝ ↦ 6 * max 0 t by
      ext t; dsimp only [cubicRampDeriv2]; split_ifs with h
      · simp [max_eq_left h]
      · simp [max_eq_right (le_of_not_ge h)]]; fun_prop
  have h1 : ContDiff ℝ 1 cubicRampDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_cubicRampDeriv t).differentiableAt,
      by rw [show deriv cubicRampDeriv = cubicRampDeriv2 from
        funext fun t ↦ (hasDerivAt_cubicRampDeriv t).deriv]; exact hcont2⟩
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_cubicRamp t).differentiableAt, by simp, ?_⟩
  rwa [show deriv cubicRamp = cubicRampDeriv from funext fun t ↦ (hasDerivAt_cubicRamp t).deriv]

private noncomputable def convexRampSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  t + ∑' k : ℕ, a k * cubicRamp (t - k)

private lemma convexRampSum_eq_finset_sum (a : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t < N) :
    convexRampSum a t = t + ∑ k ∈ Finset.range N, a k * cubicRamp (t - k) := by
  dsimp only [convexRampSum]; congr 1
  refine tsum_eq_sum fun k hk ↦ ?_
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
  simp [cubicRamp, show t - k ≤ 0 by linarith]

private lemma contDiff_convexRampSum (a : ℕ → ℝ) : ContDiff ℝ 2 (convexRampSum a) := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hev : convexRampSum a =ᶠ[𝓝 t] fun x ↦ x + ∑ k ∈ Finset.range N, a k * cubicRamp (x - k) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds hN) fun x hx ↦ convexRampSum_eq_finset_sum a hx
  exact (contDiff_id.add (.sum fun k _ ↦
    contDiff_const.mul (contDiff_cubicRamp.comp (contDiff_id.sub contDiff_const)))).contDiffAt
    |>.congr_of_eventuallyEq hev

private lemma one_le_deriv_convexRampSum {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    1 ≤ deriv (convexRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hev : convexRampSum a =ᶠ[𝓝 t] fun x ↦ x + ∑ k ∈ Finset.range N, a k * cubicRamp (x - k) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds hN) fun x hx ↦ convexRampSum_eq_finset_sum a hx
  have hd : HasDerivAt (fun x : ℝ ↦ x + ∑ k ∈ Finset.range N, a k * cubicRamp (x - k))
      (1 + ∑ k ∈ Finset.range N, a k * cubicRampDeriv (t - k)) t :=
    (hasDerivAt_id t).add (HasDerivAt.fun_sum fun k _ ↦ by
      simpa using ((hasDerivAt_cubicRamp (t - k)).comp t
        ((hasDerivAt_id t).sub_const (k : ℝ))).const_mul (a k))
  rw [hev.deriv_eq, hd.deriv]
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, a k * cubicRampDeriv (t - k) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (ha k) (by dsimp only [cubicRampDeriv]; split_ifs <;> positivity)
  linarith

private lemma iteratedDeriv_two_convexRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (convexRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hev_d : deriv (convexRampSum a) =ᶠ[𝓝 t]
      fun x ↦ 1 + ∑ k ∈ Finset.range N, a k * cubicRampDeriv (x - k) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds hN) fun x (hx : x < N) ↦ by
      have hevx : convexRampSum a =ᶠ[𝓝 x]
          fun y ↦ y + ∑ k ∈ Finset.range N, a k * cubicRamp (y - k) :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hx) fun y hy ↦ convexRampSum_eq_finset_sum a hy
      have hdx : HasDerivAt (fun y : ℝ ↦ y + ∑ k ∈ Finset.range N, a k * cubicRamp (y - k))
          (1 + ∑ k ∈ Finset.range N, a k * cubicRampDeriv (x - k)) x :=
        (hasDerivAt_id x).add (HasDerivAt.fun_sum fun k _ ↦ by
          simpa using ((hasDerivAt_cubicRamp (x - k)).comp x
            ((hasDerivAt_id x).sub_const (k : ℝ))).const_mul (a k))
      exact hevx.deriv_eq.trans hdx.deriv
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + ∑ k ∈ Finset.range N, a k * cubicRampDeriv (x - k))
      (0 + ∑ k ∈ Finset.range N, a k * cubicRampDeriv2 (t - k)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (HasDerivAt.fun_sum fun k _ ↦ by
      simpa using ((hasDerivAt_cubicRampDeriv (t - k)).comp t
        ((hasDerivAt_id t).sub_const (k : ℝ))).const_mul (a k))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq, hd2.deriv, zero_add]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (ha k) (by dsimp only [cubicRampDeriv2]; split_ifs with h <;> linarith)

private lemma le_convexRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {k : ℕ} {t : ℝ}
    (ht : (k : ℝ) + 1 ≤ t) : a k ≤ convexRampSum a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.cast_lt.mp (by linarith : (k : ℝ) < N))
  rw [convexRampSum_eq_finset_sum a hN]
  have h1 : 1 ≤ cubicRamp (t - k) := by
    have hpos : ¬ t - k ≤ 0 := by linarith
    simp only [cubicRamp, hpos, ↓reduceIte]; nlinarith [sq_nonneg (t - k)]
  have hsingle : a k ≤ a k * cubicRamp (t - k) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (ha k)
  have hsum : a k * cubicRamp (t - k) ≤ ∑ j ∈ Finset.range N, a j * cubicRamp (t - j) :=
    Finset.single_le_sum (f := fun j ↦ a j * cubicRamp (t - j))
      (fun j _ ↦ mul_nonneg (ha j) (cubicRamp_nonneg _)) hkN
  have ht0 : 0 ≤ t := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  linarith

private noncomputable def piecewiseLinearBound (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then b 1
  else let k := ⌊t⌋₊; (1 - (t - k)) * b (k + 1) + (t - k) * b (k + 2)

private lemma piecewiseLinearBound_eq_on_Icc (b : ℕ → ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) (k + 1 : ℝ)) :
    piecewiseLinearBound b t = (1 - (t - k)) * b (k + 1) + (t - k) * b (k + 2) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hpos : ¬ (k : ℝ) + 1 ≤ 0 := not_le.mpr (by positivity)
    have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    simp only [piecewiseLinearBound, hpos, ↓reduceIte, hfl]; push_cast; ring
  · rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rcases k with _ | k
      · simp [piecewiseLinearBound]
      · have hpos : ¬ ((k + 1 : ℕ) : ℝ) ≤ 0 := not_le.mpr (by positivity)
        simp only [piecewiseLinearBound, hpos, ↓reduceIte, Nat.floor_natCast]
    · have htpos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg k) hgt
      have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff htpos.le).mpr ⟨ht.1, hlt⟩
      simp only [piecewiseLinearBound, not_le.mpr htpos, ↓reduceIte, hfl]

private lemma continuous_piecewiseLinearBound (b : ℕ → ℝ) :
    Continuous (piecewiseLinearBound b) := by
  have hIic : ∀ N : ℕ, ContinuousOn (piecewiseLinearBound b) (Iic (N : ℝ)) := fun N ↦ by
    induction N with
    | zero =>
      exact (continuousOn_const (c := b 1)).congr fun t (ht : t ≤ ((0 : ℕ) : ℝ)) ↦ by
        simp [piecewiseLinearBound, show t ≤ 0 by simpa using ht]
    | succ N ih =>
      have hunion : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) ((N : ℝ) + 1) := by
        ext t; push_cast; simp only [mem_Iic, mem_union, mem_Icc]
        exact ⟨fun h ↦ (le_total t N).imp id fun h2 ↦ ⟨h2, h⟩,
          fun h ↦ h.elim (fun h1 ↦ by linarith) And.right⟩
      rw [hunion]
      have hIcc : ContinuousOn (piecewiseLinearBound b) (Icc (N : ℝ) ((N : ℝ) + 1)) :=
        ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const |>.add
          ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn.congr
          fun t ht ↦ piecewiseLinearBound_eq_on_Icc b N ht
      exact ih.union_of_isClosed hIcc isClosed_Iic isClosed_Icc
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt t
  exact (hIic N).continuousAt (Iic_mem_nhds hN)

private lemma exists_continuousOn_pos_levi_lower_bound {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ_open : IsOpen Ω) {ψ : (ι → ℂ) → ℝ} (hψ_sm : ContDiffOn ℝ ∞ ψ Ω)
    (hψ_strict : ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z)
    (hψ_exh : ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}) :
    ∃ c : (ι → ℂ) → ℝ, ContinuousOn c Ω ∧ (∀ z ∈ Ω, 0 < c z) ∧
      ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm ψ z v v).re := by
  have hψ_c2 : ContDiffOn ℝ 2 ψ Ω := hψ_sm.of_le (by simp)
  have hhess_cont : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ ψ) z) Ω :=
    ((hψ_c2.fderiv_of_isOpen hΩ_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_of_isOpen
      hΩ_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hkn : ∀ n : ℕ, ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ Ω, ψ z ≤ (n : ℝ) → ∀ v : ι → ℂ,
      lam * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm ψ z v v).re := fun n ↦ by
    obtain ⟨c₀, hc₀, hle⟩ := (hψ_exh n).exists_pos_mul_sq_norm_le_re_leviForm
      (hhess_cont.mono fun _ hz ↦ hz.1) (fun z hz v hv ↦ by
        rw [← TauCeti.leviForm_def]
        exact (TauCeti.isStrictlyPlurisubharmonicAt_iff.mp (hψ_strict z hz.1)) v hv)
    refine ⟨c₀ / ((Fintype.card ι : ℝ) + 1), by positivity, fun z hz hzn v ↦ ?_⟩
    have hsum_le : ∑ j : ι, ‖v j‖ ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 := by
      calc ∑ j : ι, ‖v j‖ ^ 2 ≤ ∑ _j : ι, ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
        _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp
        _ ≤ ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    calc c₀ / ((Fintype.card ι : ℝ) + 1) * ∑ j : ι, ‖v j‖ ^ 2
        ≤ c₀ / ((Fintype.card ι : ℝ) + 1) * (((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = c₀ * ‖v‖ ^ 2 := by field_simp
      _ ≤ (TauCeti.leviForm ψ z v v).re := by rw [TauCeti.leviForm_def]; exact hle z ⟨hz, hzn⟩ v
  choose lam hlam_pos hlam_le using hkn
  let b : ℕ → ℝ := Nat.rec (lam 0) (fun n prev ↦ min prev (lam (n + 1)))
  have hb_pos : ∀ n, 0 < b n := Nat.rec (hlam_pos 0) fun n ih ↦ lt_min ih (hlam_pos (n + 1))
  have hb_anti : ∀ n, b (n + 1) ≤ b n := fun _ ↦ min_le_left _ _
  have hb_le_lam : ∀ n, b n ≤ lam n := fun n ↦ by cases n <;> [exact le_rfl; exact min_le_right _ _]
  refine ⟨fun z ↦ piecewiseLinearBound b (ψ z),
    (continuous_piecewiseLinearBound b).comp_continuousOn hψ_sm.continuousOn, fun z _ ↦ ?_,
    fun z hz v ↦ ?_⟩
  · dsimp only [piecewiseLinearBound]; split_ifs with ht
    · exact hb_pos 1
    · have h0 : 0 ≤ ψ z - ⌊ψ z⌋₊ := sub_nonneg.mpr (Nat.floor_le (le_of_not_ge ht))
      have h1 : ψ z - ⌊ψ z⌋₊ < 1 := by linarith [Nat.lt_floor_add_one (ψ z)]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hb_pos (⌊ψ z⌋₊ + 1)))
        (mul_nonneg h0 (hb_pos (⌊ψ z⌋₊ + 2)).le)
  · by_cases hψ0 : ψ z ≤ 0
    · simp only [piecewiseLinearBound, hψ0, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right ((hb_anti 0).trans (hb_le_lam 0))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (hlam_le 0 z hz (by simpa using hψ0) v)
    · set k := ⌊ψ z⌋₊
      have hbound : piecewiseLinearBound b (ψ z) ≤ lam (k + 1) := by
        simp only [piecewiseLinearBound, hψ0, ↓reduceIte]
        have hconv : (1 - (ψ z - k)) * b (k + 1) + (ψ z - k) * b (k + 2) ≤ b (k + 1) := by
          nlinarith [hb_anti (k + 1), sub_nonneg.mpr (Nat.floor_le (not_le.mp hψ0).le)]
        exact hconv.trans (hb_le_lam (k + 1))
      exact (mul_le_mul_of_nonneg_right hbound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (hlam_le (k + 1) z hz (by push_cast; exact (Nat.lt_floor_add_one (ψ z)).le) v)

end StandardAxiomsHelpers

/-! ### Hörmander's Weighted `L²` Existence Theorem on Pseudoconvex Domains -/

/-- **Hörmander's Weighted `L²` Existence Theorem for `∂̄` on Pseudoconvex Domains**
(Hörmander 1965, *Acta Math.* 113, 89–152, Theorems 2.2.1' and 2.2.3; Hörmander 1990,
Theorem 4.4.1). Let `μ` be an additive Haar measure on `ι → ℂ`, let `Ω ⊆ ι → ℂ` be a
pseudoconvex open set, let `φ : (ι → ℂ) → ℝ` be `C²` on `Ω`, and let `c : (ι → ℂ) → ℝ` be
continuous and strictly positive on `Ω` with `c z * ∑ j, ‖v j‖² ≤ (TauCeti.leviForm φ z v v).re`
for all `z ∈ Ω` and `v : ι → ℂ`. Every distributionally `∂̄`-closed `(0, 1)`-family `f` on `Ω`
satisfying `∫ z in Ω, (∑ j, ‖f j z‖²) / c z * exp (-φ z) ∂μ < ∞` admits a distributional
`∂̄`-primitive `u` on `Ω` with
`∫ z in Ω, ‖u z‖² * exp (-φ z) ∂μ ≤ ∫ z in Ω, (∑ j, ‖f j z‖²) / c z * exp (-φ z) ∂μ`. -/
theorem exists_hasWeakDelBarOn_hormander_l2_of_isPseudoconvex
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn c Ω)
    (hc_pos : ∀ z ∈ Ω, 0 < c z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z in Ω, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ := by
  rcases Ω.eq_empty_or_nonempty with rfl | _
  · refine ⟨0, ⟨fun _ hx ↦ hx.elim, fun _ _ hx ↦ hx.elim,
      fun η _ _ hηe j₀ ↦ ?_⟩, integrableOn_empty, by simp⟩
    have hη0 : ∀ z, η z = 0 := fun z ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := hηe hm; exact this
    have hd0 : ∀ z, TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) = 0 := fun z ↦ by
      rw [show η = 0 from funext hη0, TauCeti.conjWirtingerDeriv_apply]; simp
    simp [hη0, hd0]
  obtain ⟨hΩ_open, ψ_exh, hψ_cont, hψ_psh, hψ_exh⟩ := hΩ
  let I_Ω : ℝ := ∫ z in Ω, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ
  have hI_nn : 0 ≤ I_Ω := setIntegral_nonneg hΩ_open.measurableSet fun z hz ↦
    mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hc_pos z hz).le)
      (Real.exp_nonneg _)
  let H := Lp ℂ 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ))
  let K (m : ℕ) : Set (ι → ℂ) := {z ∈ Ω | ψ_exh z ≤ (m : ℝ) + 1}
  have hstep (m : ℕ) :
      ∃ (D : Set (ι → ℂ)) (u_m : (ι → ℂ) → ℂ) (V_m : H),
        IsOpen D ∧ K m ⊆ D ∧ D ⊆ Ω ∧
        HasWeakDelBarOn μ D u_m f ∧
        (∀ᵐ z ∂(μ.restrict (K m)), (V_m : (ι → ℂ) → ℂ) z = u_m z) ∧
        ‖V_m‖ ^ 2 ≤ (1 + ((m : ℝ) + 1)⁻¹) * I_Ω := by
    obtain ⟨D, η, c_η, hD_open, hKm_sub, hD_cl_sub, hD_cl_cpt, hη_sm, hη_nn, hc_η, hη_levi,
      hη_exh⟩ := exists_smooth_strictlyPsh_exhausting_subdomain hΩ_open hψ_cont hψ_psh hψ_exh m
    have hD_sub : D ⊆ Ω := subset_closure.trans hD_cl_sub
    obtain ⟨M_raw, hM_raw⟩ := (hψ_exh ((m : ℝ) + 1)).exists_bound_of_continuousOn
      (hη_sm.continuousOn.mono hKm_sub)
    let M₀ : ℝ := max 0 M_raw
    have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
    have hη_le_M₀ {z : ι → ℂ} (hz : z ∈ K m) : η z ≤ M₀ := by
      have hb := hM_raw z hz
      rw [Real.norm_of_nonneg (hη_nn z (hKm_sub hz))] at hb
      exact hb.trans (le_max_right _ _)
    obtain ⟨Cc, hCc⟩ := hD_cl_cpt.exists_bound_of_continuousOn (hc.mono hD_cl_sub)
    have hf_var_D : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) D μ :=
      hf_int.mono_set hD_sub
    have hf_l2_D (j : ι) : IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) D μ := by
      have hmeas_j : AEStronglyMeasurable (f j) (μ.restrict D) :=
        ((hf_closed.locallyIntegrableOn j).mono_set hD_sub).aestronglyMeasurable
      have hexp_m : AEStronglyMeasurable (fun z ↦ Real.exp (-φ z)) (μ.restrict D) :=
        (Real.continuous_exp.comp_continuousOn
          (hφ.continuousOn.mono hD_sub).neg).aestronglyMeasurable hD_open.measurableSet
      refine (hf_var_D.const_mul (max 0 Cc)).mono' ((hmeas_j.norm.pow 2).mul hexp_m) ?_
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
      have hcz_pos : 0 < c z := hc_pos z (hD_sub hz)
      have hcz_le : c z ≤ max 0 Cc := by
        have hb := hCc z (subset_closure hz)
        rw [Real.norm_of_nonneg hcz_pos.le] at hb
        exact hb.trans (le_max_right _ _)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖f j z‖ ^ 2 * Real.exp (-φ z)
          ≤ (∑ i : ι, ‖f i z‖ ^ 2) * Real.exp (-φ z) :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖f i z‖) (Finset.mem_univ j))
              (Real.exp_nonneg _)
        _ = c z * ((∑ i : ι, ‖f i z‖ ^ 2) / c z * Real.exp (-φ z)) := by
            field_simp [hcz_pos.ne']
        _ ≤ max 0 Cc * ((∑ i : ι, ‖f i z‖ ^ 2) / c z * Real.exp (-φ z)) :=
            mul_le_mul_of_nonneg_right hcz_le (by positivity)
    have hf_closed_D : IsWeakDelBarClosedOn μ D f :=
      ⟨fun j ↦ (hf_closed.locallyIntegrableOn j).mono_set hD_sub,
        fun _ hη_s hη_c hη_ts j k ↦
          hf_closed.integral_mul_conjWirtingerDeriv_comm hη_s hη_c (hη_ts.trans hD_sub) j k⟩
    obtain ⟨ρ, u_m, hρ_c2, hρ_nn, hρ_zero, hu_meas, hu_weak, hu_int, hu_le⟩ :=
      exists_hasWeakDelBarOn_exhausted_domain hD_open hη_sm hη_nn hc_η hη_levi hη_exh
        (hφ.mono hD_sub) (hc.mono hD_sub) (fun z hz ↦ hc_pos z (hD_sub hz))
        (fun z hz v ↦ hlevi z (hD_sub hz) v) hM₀_nn (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)
        hf_closed_D hf_var_D hf_l2_D
    let v_m : (ι → ℂ) → ℂ := D.indicator fun z ↦ (Real.exp (-ρ z / 2) : ℂ) * u_m z
    have hv_meas : AEStronglyMeasurable v_m (μ.restrict Ω) := by
      refine (aestronglyMeasurable_indicator_iff hD_open.measurableSet).2 ?_
      rw [Measure.restrict_restrict_of_subset hD_sub]
      have hfac_m : AEStronglyMeasurable (fun z ↦ (Real.exp (-ρ z / 2) : ℂ)) (μ.restrict D) :=
        (ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          (hρ_c2.continuousOn.neg.div_const 2))).aestronglyMeasurable hD_open.measurableSet
      exact hfac_m.mul hu_meas
    have hv_norm_eq : (fun z ↦ ‖v_m z‖ ^ 2 * Real.exp (-φ z)) =
        D.indicator (fun z ↦ ‖u_m z‖ ^ 2 * Real.exp (-(φ z + ρ z))) := by
      ext z
      by_cases hz : z ∈ D
      · simp only [v_m, indicator_of_mem hz, norm_mul, mul_pow, norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_natCast_mul]
        have hexp : Real.exp (2 * (-ρ z / 2)) * Real.exp (-φ z) = Real.exp (-(φ z + ρ z)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination ‖u_m z‖ ^ 2 * hexp
      · simp [v_m, indicator_of_notMem hz]
    have hv_int : IntegrableOn (fun z ↦ ‖v_m z‖ ^ 2 * Real.exp (-φ z)) Ω μ := by
      rw [hv_norm_eq]
      exact (integrable_indicator_iff hD_open.measurableSet).2
        (by rw [IntegrableOn, Measure.restrict_restrict_of_subset hD_sub]; exact hu_int)
    have hv_mem : MemLp v_m 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)) :=
      (memLp_two_expWeightMeasure_restrict_iff hΩ_open hφ.continuousOn).2 ⟨hv_meas, hv_int⟩
    let V_m : H := hv_mem.toLp v_m
    have hV_norm_sq : ‖V_m‖ ^ 2 ≤ (1 + ((m : ℝ) + 1)⁻¹) * I_Ω := by
      rw [norm_toLp_expWeightMeasure_restrict_sq hΩ_open hφ.continuousOn hv_mem, hv_norm_eq,
        setIntegral_indicator hD_open.measurableSet, inter_eq_right.2 hD_sub]
      have hI_mono : ∫ z in D, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ ≤ I_Ω :=
        setIntegral_mono_set hf_int (by
          filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
          exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hc_pos z hz).le)
            (Real.exp_nonneg _)) (Eventually.of_forall hD_sub)
      exact hu_le.trans (mul_le_mul_of_nonneg_left hI_mono (by positivity))
    have hV_ae_K : ∀ᵐ z ∂(μ.restrict (K m)), (V_m : (ι → ℂ) → ℂ) z = u_m z := by
      have h1 : ∀ᵐ z ∂(μ.restrict Ω), (V_m : (ι → ℂ) → ℂ) z = v_m z :=
        (ae_expWeightMeasure_iff (measurable_indicator_of_continuousOn hΩ_open hφ.continuousOn)).1
          hv_mem.coeFn_toLp
      have hKm_sub_Ω : K m ⊆ Ω := fun _ hz ↦ hz.1
      have h2 := ae_mono (Measure.restrict_mono hKm_sub_Ω le_rfl) h1
      filter_upwards [h2, ae_restrict_mem (hψ_exh ((m : ℝ) + 1)).measurableSet] with z hzv hzK
      rw [hzv]
      simp only [v_m, indicator_of_mem (hKm_sub hzK), hρ_zero z (hKm_sub hzK) (hη_le_M₀ hzK),
        neg_zero, zero_div, Real.exp_zero, ofReal_one, one_mul]
    exact ⟨D, u_m, V_m, hD_open, hKm_sub, hD_sub, hu_weak, hV_ae_K, hV_norm_sq⟩
  choose D u_seq V hD_open hKm_sub hD_sub hu_weak hV_ae_K hV_norm_sq using hstep
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (E := ℂ) (p := 2)
      (by norm_num) (by simp)
  let R : ℝ := √(2 * I_Ω)
  have hV_ball (m : ℕ) : V m ∈ closedBall (0 : H) R := by
    rw [mem_closedBall_zero_iff]
    have hm1 : 1 + ((m : ℝ) + 1)⁻¹ ≤ 2 := by
      have hle : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hsq : ‖V m‖ ^ 2 ≤ 2 * I_Ω :=
      (hV_norm_sq m).trans (mul_le_mul_of_nonneg_right hm1 hI_nn)
    rw [← Real.sqrt_sq (norm_nonneg (V m))]
    exact Real.sqrt_le_sqrt hsq
  have hseq_cpt : IsSeqCompact (toWeakSpace ℂ H '' closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : H) R)
  obtain ⟨Uw, ⟨U, -, rfl⟩, τ, hτ_mono, hτ_lim⟩ :=
    hseq_cpt (fun m ↦ mem_image_of_mem _ (hV_ball m))
  have hweak (ℓ : StrongDual ℂ H) : Tendsto (fun k ↦ ℓ (V (τ k))) atTop (𝓝 (ℓ U)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hτ_lim) ℓ
  let u : (ι → ℂ) → ℂ := (U : (ι → ℂ) → ℂ)
  have hu_mem : MemLp u 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)) := Lp.memLp U
  obtain ⟨hu_meas, hu_int⟩ :=
    (memLp_two_expWeightMeasure_restrict_iff hΩ_open hφ.continuousOn).1 hu_mem
  have hU_eq_toLp : U = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
  have hU_norm_sq : ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤ I_Ω := by
    rw [← norm_toLp_expWeightMeasure_restrict_sq hΩ_open hφ.continuousOn hu_mem, ← hU_eq_toLp]
    have hlim_lhs : Tendsto (fun k ↦ ‖⟪U, V (τ k)⟫_ℂ‖) atTop (𝓝 (‖U‖ ^ 2)) := by
      have h1 := (hweak (innerSL ℂ U)).norm
      simpa only [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg U)] using h1
    have hinv_lim : Tendsto (fun k ↦ ((τ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hτ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hlim_rhs : Tendsto (fun k ↦ ‖U‖ * √((1 + ((τ k : ℝ) + 1)⁻¹) * I_Ω))
        atTop (𝓝 (‖U‖ * √I_Ω)) := by
      have h1 : Tendsto (fun k ↦ (1 + ((τ k : ℝ) + 1)⁻¹) * I_Ω) atTop (𝓝 I_Ω) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_lim).mul_const I_Ω
      exact (Real.continuous_sqrt.tendsto _ |>.comp h1).const_mul ‖U‖
    have hle_k (k : ℕ) : ‖⟪U, V (τ k)⟫_ℂ‖ ≤ ‖U‖ * √((1 + ((τ k : ℝ) + 1)⁻¹) * I_Ω) :=
      (norm_inner_le_norm U (V (τ k))).trans (mul_le_mul_of_nonneg_left
        (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hV_norm_sq (τ k)))
        (norm_nonneg _))
    have hsq_le : ‖U‖ ^ 2 ≤ ‖U‖ * √I_Ω :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hle_k)
    rcases eq_or_lt_of_le (norm_nonneg U) with h0 | hpos
    · rw [← h0]; simpa using hI_nn
    · have hnorm_le : ‖U‖ ≤ √I_Ω := le_of_mul_le_mul_left (by nlinarith) hpos
      exact (pow_le_pow_left₀ (norm_nonneg U) hnorm_le 2).trans_eq (Real.sq_sqrt hI_nn)
  have hu_weak_Ω : HasWeakDelBarOn μ Ω u f := by
    refine ⟨locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hΩ_open hφ.continuousOn hu_meas
      hu_int, hf_closed.locallyIntegrableOn, fun η hη hηc hηΩ j₀ ↦ ?_⟩
    let w_test : (ι → ℂ) → ℂ := Ω.indicator fun z ↦
      (Real.exp (φ z) : ℂ) * conj (TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1))
    have hw_ts : tsupport w_test ⊆ tsupport η :=
      closure_minimal (fun z hz ↦ by_contra fun hnot ↦ hz (by
        have hd0 : TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.1 hnot).conjWirtingerDeriv_eq,
            TauCeti.conjWirtingerDeriv_apply]
          simp
        by_cases hzΩ : z ∈ Ω
        · simp [w_test, indicator_of_mem hzΩ, hd0]
        · simp [w_test, indicator_of_notMem hzΩ])) (isClosed_tsupport η)
    have hw_cpt : HasCompactSupport w_test :=
      HasCompactSupport.of_support_subset_isCompact hηc ((subset_tsupport _).trans hw_ts)
    have hdb_cont : Continuous fun z ↦ TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) := by
      have hfd := (hη.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero
      have h1 : Continuous fun z ↦ fderiv ℝ η z (Pi.single j₀ 1) := hfd.clm_apply continuous_const
      have h2 : Continuous fun z ↦ fderiv ℝ η z (Complex.I • Pi.single j₀ 1) :=
        hfd.clm_apply continuous_const
      refine ((h1.add (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹).congr fun z ↦ ?_
      simp [TauCeti.conjWirtingerDeriv_apply]
    have hw_cont : ContinuousOn w_test Ω :=
      ((ofRealCLM.continuous.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hφ.continuousOn)).mul
        (conjCLE.continuous.comp hdb_cont).continuousOn).congr fun z hz ↦ indicator_of_mem hz _
    have hw_mem : MemLp w_test 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)) :=
      memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hΩ_open hφ.continuousOn
        hw_cont hw_cpt (hw_ts.trans hηΩ)
    let W : H := hw_mem.toLp w_test
    have hinner_eq (X : H) : ⟪W, X⟫_ℂ =
        ∫ z, (X : (ι → ℂ) → ℂ) z * TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ := by
      have hX_eq : X = (Lp.memLp X).toLp (X : (ι → ℂ) → ℂ) := Lp.ext (Lp.memLp X).coeFn_toLp.symm
      conv_lhs => rw [hX_eq]
      rw [inner_toLp_expWeightMeasure_restrict hΩ_open hφ.continuousOn hw_mem (Lp.memLp X)]
      have hset : ∫ z in Ω, conj (w_test z) * (X : (ι → ℂ) → ℂ) z * Real.exp (-φ z) ∂μ =
          ∫ z in Ω, (X : (ι → ℂ) → ℂ) z * TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ :=
        setIntegral_congr_fun hΩ_open.measurableSet fun z hz ↦ by
          simp only [w_test, indicator_of_mem hz, map_mul, conj_ofReal, conj_conj]
          have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
            rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
          linear_combination
            (X : (ι → ℂ) → ℂ) z * TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) * hexp
      rw [hset]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ tsupport η := fun hm ↦ hz (hηΩ hm)
        rw [(notMem_tsupport_iff_eventuallyEq.1 hnot).conjWirtingerDeriv_eq,
          TauCeti.conjWirtingerDeriv_apply]
        simp
    obtain ⟨Mη, hMη⟩ := hηc.exists_bound_of_continuousOn (hψ_cont.mono hηΩ)
    let N : ℕ := Nat.ceil (max 0 Mη)
    have hts_sub_K {k : ℕ} (hk : N ≤ k) : tsupport η ⊆ K (τ k) := fun z hz ↦ by
      refine ⟨hηΩ hz, ?_⟩
      have hb := (le_abs_self (ψ_exh z)).trans (by simpa only [Real.norm_eq_abs] using hMη z hz)
      have hle_N : max 0 Mη ≤ (N : ℝ) := Nat.le_ceil _
      have hN_le : (N : ℝ) ≤ (τ k : ℝ) := Nat.cast_le.2 (hk.trans (hτ_mono.id_le k))
      linarith [le_max_right (0 : ℝ) Mη]
    have hconst_ev : ∀ᶠ k in atTop, ⟪W, V (τ k)⟫_ℂ = -∫ z, f j₀ z * η z ∂μ :=
      (Filter.eventually_ge_atTop N).mono fun k hk ↦ by
        have htsK : tsupport η ⊆ K (τ k) := hts_sub_K hk
        have htsD : tsupport η ⊆ D (τ k) := htsK.trans (hKm_sub (τ k))
        rw [hinner_eq (V (τ k)), ← (hu_weak (τ k)).2.2 η hη hηc htsD j₀]
        have hcompl (p : (ι → ℂ) → ℂ) :
            ∫ z, p z * TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ =
              ∫ z in K (τ k), p z * TauCeti.conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            have hnot : z ∉ tsupport η := fun hm ↦ hz (htsK hm)
            rw [(notMem_tsupport_iff_eventuallyEq.1 hnot).conjWirtingerDeriv_eq,
              TauCeti.conjWirtingerDeriv_apply]
            simp).symm
        rw [hcompl _, hcompl _]
        refine integral_congr_ae ?_
        filter_upwards [hV_ae_K (τ k)] with z hz
        rw [hz]
    have hlim_W : Tendsto (fun k ↦ ⟪W, V (τ k)⟫_ℂ) atTop (𝓝 ⟪W, U⟫_ℂ) :=
      hweak (innerSL ℂ W)
    have hlim_const : Tendsto (fun k ↦ ⟪W, V (τ k)⟫_ℂ) atTop (𝓝 (-∫ z, f j₀ z * η z ∂μ)) :=
      tendsto_const_nhds.congr' (hconst_ev.mono fun _ hk ↦ hk.symm)
    rw [← hinner_eq U]
    exact tendsto_nhds_unique hlim_W hlim_const
  exact ⟨u, hu_weak_Ω, hu_int, hU_norm_sq⟩

/-! ### Standard Corollaries of Hörmander's `L²` Theorem on Pseudoconvex Domains -/

section PseudoconvexL2Corollaries
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

/-- **Kohn canonical weighted-`L²` `∂̄`-solution on pseudoconvex domains.** Under the hypotheses
of `Complex.exists_hasWeakDelBarOn_hormander_l2_of_isPseudoconvex`, there exists a distributional
`∂̄`-primitive `u` on `Ω` orthogonal in `L²(Ω, e^{-φ} dμ)` to every holomorphic function in
`L²(Ω, e^{-φ} dμ)` and satisfying the same weighted `L²` bound. -/
theorem exists_hasWeakDelBarOn_hormander_l2_orthogonal_of_isPseudoconvex
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn c Ω)
    (hc_pos : ∀ z ∈ Ω, 0 < c z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      (∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
        ∫ z in Ω, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z in Ω, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ := by
  obtain ⟨u₀, hu₀, hu₀_int, hu₀_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_of_isPseudoconvex hΩ hφ hc hc_pos hlevi hf_closed hf_int
  obtain ⟨u, hu, hu_int, hu_orth, hu_le⟩ :=
    exists_hasWeakDelBarOn_orthogonal_of_hasWeakDelBarOn hΩ.isOpen hφ.continuousOn hu₀ hu₀_int
  exact ⟨u, hu, hu_int, hu_orth, hu_le.trans hu₀_le⟩

/-- **Smooth classical Hörmander `L²` `∂̄`-existence and Kohn canonical solution on pseudoconvex
domains.** When `f` is `C^∞` and classically `∂̄`-closed on `Ω`, the Kohn canonical weighted-`L²`
solution `u` is `C^∞` on `Ω`, solves `∂u / ∂(conj z_j) = f j` pointwise on `Ω`, is orthogonal to
all holomorphic functions in `L²(Ω, e^{-φ} dμ)`, and satisfies the weighted `L²` bound. -/
theorem exists_contDiffOn_hormander_l2_of_isPseudoconvex
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn c Ω)
    (hc_pos : ∀ z ∈ Ω, 0 < c z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω)
    (hf_int : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiffOn ℝ ∞ u Ω ∧
      (∀ z ∈ Ω, ∀ j : ι, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z) ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      (∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
        ∫ z in Ω, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z in Ω, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ := by
  have hf_weak : IsWeakDelBarClosedOn μ Ω f :=
    hf_cl.isWeakDelBarClosedOn hΩ.isOpen fun j ↦ (hf_sm j).of_le (by simp)
  obtain ⟨u₀, hu₀, hu₀_int, hu₀_orth, hu₀_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_orthogonal_of_isPseudoconvex hΩ hφ hc hc_pos hlevi
      hf_weak hf_int
  obtain ⟨u, hu_sm, hu_dbar, hae⟩ :=
    exists_contDiffOn_ae_eq_of_hasWeakDelBarOn hΩ.isOpen hf_sm hf_cl hu₀
  have hae_sq : (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) =ᵐ[μ.restrict Ω]
      fun z ↦ ‖u₀ z‖ ^ 2 * Real.exp (-φ z) := hae.mono fun z hz ↦ by simp [hz]
  refine ⟨u, hu_sm, hu_dbar, hu₀_int.congr hae_sq.symm, fun h hh hh_int ↦ ?_, ?_⟩
  · have hae_ip : (fun z ↦ conj (u z) * h z * Real.exp (-φ z)) =ᵐ[μ.restrict Ω]
        fun z ↦ conj (u₀ z) * h z * Real.exp (-φ z) := hae.mono fun z hz ↦ by simp [hz]
    rw [integral_congr_ae hae_ip, hu₀_orth h hh hh_int]
  · rw [integral_congr_ae hae_sq]; exact hu₀_le

/-- **Constant-curvature distributional Hörmander `L²` `∂̄`-existence on pseudoconvex domains.**
When `0 < c₀` is a uniform lower bound on the Levi form of `φ` on `Ω` and each `f j` lies in
`L²(Ω, e^{-φ} dμ)`, the Kohn canonical distributional solution satisfies
`∫ z in Ω, ‖u z‖² e^{-φ z} dμ ≤ c₀⁻¹ * ∑ j, ∫ z in Ω, ‖f j z‖² e^{-φ z} dμ`. -/
theorem exists_hasWeakDelBarOn_hormander_l2_const_of_isPseudoconvex
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c₀ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      (∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
        ∫ z in Ω, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        c₀⁻¹ * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  have heq : (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c₀ * Real.exp (-φ z)) =
      fun z ↦ c₀⁻¹ * ∑ j : ι, ‖f j z‖ ^ 2 * Real.exp (-φ z) := by
    ext z; rw [div_eq_mul_inv, mul_comm _ c₀⁻¹, mul_assoc, Finset.sum_mul]
  have hint_sum : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c₀ * Real.exp (-φ z)) Ω μ := by
    rw [heq]; exact (integrable_finsetSum Finset.univ fun j _ ↦ hf_int j).const_mul c₀⁻¹
  obtain ⟨u, hu, hu_int, hu_orth, hu_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_orthogonal_of_isPseudoconvex hΩ hφ continuousOn_const
      (fun _ _ ↦ hc₀) hlevi hf_closed hint_sum
  refine ⟨u, hu, hu_int, hu_orth, hu_le.trans_eq ?_⟩
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hf_int j]

/-- **Constant-curvature smooth classical Hörmander `L²` `∂̄`-existence on pseudoconvex domains.**
Smooth `C^∞` upgrade of `Complex.exists_hasWeakDelBarOn_hormander_l2_const_of_isPseudoconvex`. -/
theorem exists_contDiffOn_hormander_l2_const_of_isPseudoconvex
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c₀ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω)
    (hf_int : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiffOn ℝ ∞ u Ω ∧
      (∀ z ∈ Ω, ∀ j : ι, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z) ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      (∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
        ∫ z in Ω, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        c₀⁻¹ * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  have heq : (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c₀ * Real.exp (-φ z)) =
      fun z ↦ c₀⁻¹ * ∑ j : ι, ‖f j z‖ ^ 2 * Real.exp (-φ z) := by
    ext z; rw [div_eq_mul_inv, mul_comm _ c₀⁻¹, mul_assoc, Finset.sum_mul]
  have hint_sum : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c₀ * Real.exp (-φ z)) Ω μ := by
    rw [heq]; exact (integrable_finsetSum Finset.univ fun j _ ↦ hf_int j).const_mul c₀⁻¹
  obtain ⟨u, hu_sm, hu_dbar, hu_int, hu_orth, hu_le⟩ :=
    exists_contDiffOn_hormander_l2_of_isPseudoconvex hΩ hφ continuousOn_const
      (fun _ _ ↦ hc₀) hlevi hf_sm hf_cl hint_sum
  refine ⟨u, hu_sm, hu_dbar, hu_int, hu_orth, hu_le.trans_eq ?_⟩
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hf_int j]

/-- **Hörmander's `L²` `∂̄`-Existence Theorem for Arbitrary `C²` Plurisubharmonic Weights**
(Hörmander 1990, Theorem 4.4.2). For any `C²` plurisubharmonic weight `φ` on a pseudoconvex open
set `Ω ⊆ ι → ℂ`, every distributionally `∂̄`-closed `(0, 1)`-family `f` in `L²(Ω, e^{-φ} dμ)`
admits a distributional `∂̄`-primitive `u` satisfying
`∫ z in Ω, ‖u z‖² / (1 + ∑ j, ‖z j‖²)² * e^{-φ z} dμ ≤ 2⁻¹ * ∑ j, ∫ z in Ω, ‖f j z‖² e^{-φ z} dμ`.
-/
theorem exists_hasWeakDelBarOn_hormander_l2_psh_weight_of_isPseudoconvex
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 / (1 + ∑ j : ι, ‖z j‖ ^ 2) ^ 2 * Real.exp (-φ z)) Ω μ ∧
      ∫ z in Ω, ‖u z‖ ^ 2 / (1 + ∑ j : ι, ‖z j‖ ^ 2) ^ 2 * Real.exp (-φ z) ∂μ ≤
        2⁻¹ * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  let s : (ι → ℂ) → ℝ := fun z ↦ 1 + ∑ j : ι, ‖z j‖ ^ 2
  let logS : (ι → ℂ) → ℝ := fun z ↦ Real.log (s z)
  let φ' : (ι → ℂ) → ℝ := φ + (2 : ℝ) • logS
  let c : (ι → ℂ) → ℝ := fun z ↦ 2 / s z ^ 2
  have hs_pos : ∀ z : ι → ℂ, 0 < s z := one_add_sum_norm_sq_pos
  have hlog_c2 : ContDiff ℝ 2 logS := contDiff_one_add_sum_norm_sq.log fun z ↦ (hs_pos z).ne'
  have hφ'_c2 : ContDiffOn ℝ 2 φ' Ω := hφ.add (hlog_c2.const_smul (2 : ℝ)).contDiffOn
  have hc_cont : ContinuousOn c Ω :=
    continuousOn_const.div ((contDiff_one_add_sum_norm_sq (n := 0)).continuous.pow 2).continuousOn
      fun z _ ↦ pow_ne_zero 2 (hs_pos z).ne'
  have hc_pos : ∀ z ∈ Ω, 0 < c z := fun z _ ↦ div_pos zero_lt_two (sq_pos_of_pos (hs_pos z))
  have hφ_levi : ∀ z ∈ Ω, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ z v v).re :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ.isOpen hφ).mp hφ_psh
  have hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ' z v v).re := by
    intro z hz v
    have h2log : ContDiffAt ℝ 2 ((2 : ℝ) • logS) z := (hlog_c2.const_smul (2 : ℝ)).contDiffAt
    rw [show φ' = φ + (2 : ℝ) • logS from rfl,
      TauCeti.leviForm_add (hφ.contDiffAt (hΩ.isOpen.mem_nhds hz)) h2log,
      TauCeti.leviForm_smul (2 : ℝ) logS z]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_re, re_ofReal_mul]
    have hlog_le : (s z ^ 2)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm logS z v v).re :=
      inv_sq_mul_sum_norm_sq_le_re_leviForm_log z v
    have hc_eq : c z * ∑ j : ι, ‖v j‖ ^ 2 = 2 * ((s z ^ 2)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2) := by
      simp only [c, div_eq_mul_inv]; ring
    linarith [hφ_levi z hz v]
  have hexp_eq : ∀ z : ι → ℂ, Real.exp (-φ' z) = (s z ^ 2)⁻¹ * Real.exp (-φ z) := fun z ↦ by
    have hlog : Real.exp (-(2 * Real.log (s z))) = (s z ^ 2)⁻¹ := by
      rw [Real.exp_neg, show 2 * Real.log (s z) = Real.log (s z) + Real.log (s z) by ring,
        Real.exp_add, Real.exp_log (hs_pos z), sq]
    simp only [φ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, logS, neg_add, Real.exp_add, hlog]
    ring
  have hf_eq : (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ' z)) =
      fun z ↦ 2⁻¹ * ∑ j : ι, ‖f j z‖ ^ 2 * Real.exp (-φ z) := by
    ext z
    have hne : s z ^ 2 ≠ 0 := pow_ne_zero 2 (hs_pos z).ne'
    have hcancel : (c z)⁻¹ * (s z ^ 2)⁻¹ = 2⁻¹ := by
      simp only [c, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hne, one_div]
    rw [hexp_eq z, ← Finset.sum_mul, div_eq_mul_inv]
    linear_combination (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (-φ z) * hcancel
  have hf_int' : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ' z)) Ω μ := by
    rw [hf_eq]; exact (integrable_finsetSum Finset.univ fun j _ ↦ hf_int j).const_mul 2⁻¹
  obtain ⟨u, hu, hu_int, hu_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_of_isPseudoconvex hΩ hφ'_c2 hc_cont hc_pos hlevi
      hf_closed hf_int'
  have hu_eq : (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ' z)) =
      fun z ↦ ‖u z‖ ^ 2 / s z ^ 2 * Real.exp (-φ z) := by
    ext z; rw [hexp_eq z, div_eq_mul_inv]; ring
  rw [hu_eq] at hu_int hu_le
  refine ⟨u, hu, hu_int, hu_le.trans_eq ?_⟩
  rw [hf_eq, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hf_int j]

/-- **Unweighted `L²` `∂̄`-existence with polynomial decay on arbitrary pseudoconvex domains.**
Specialization of `Complex.exists_hasWeakDelBarOn_hormander_l2_psh_weight_of_isPseudoconvex` to the
zero weight `φ ≡ 0`. -/
theorem exists_hasWeakDelBarOn_hormander_l2_unweighted_of_isPseudoconvex
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 / (1 + ∑ j : ι, ‖z j‖ ^ 2) ^ 2) Ω μ ∧
      ∫ z in Ω, ‖u z‖ ^ 2 / (1 + ∑ j : ι, ‖z j‖ ^ 2) ^ 2 ∂μ ≤
        2⁻¹ * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 ∂μ := by
  simpa only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] using
    exists_hasWeakDelBarOn_hormander_l2_psh_weight_of_isPseudoconvex hΩ
      (φ := 0) contDiffOn_const (isPlurisubharmonicOn_coe_const 0 Ω) hf_closed
      (fun j ↦ by simpa only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] using hf_int j)

/-- **Hörmander's sharp `e * R ^ 2` weighted `L²` estimate on bounded pseudoconvex domains.**
If `Ω ⊆ euclideanBall z₀ R` (`0 < R`) is pseudoconvex and `φ` is `C²` plurisubharmonic on `Ω`,
every distributionally `∂̄`-closed `f` in `L²(Ω, e^{-φ} dμ)` admits a distributional `∂̄`-primitive
`u` satisfying
`∫ z in Ω, ‖u z‖² e^{-φ z} dμ ≤ e * R ^ 2 * ∑ j, ∫ z in Ω, ‖f j z‖² e^{-φ z} dμ`. -/
theorem exists_hasWeakDelBarOn_hormander_l2_of_subset_euclideanBall
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω) {z₀ : ι → ℂ} {R : ℝ} (hR : 0 < R)
    (hΩ_sub : Ω ⊆ euclideanBall z₀ R)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        Real.exp 1 * R ^ 2 * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  let q : (ι → ℂ) → ℝ := fun z ↦ (R ^ 2)⁻¹ * ∑ j : ι, ‖z j - z₀ j‖ ^ 2
  let φ' : (ι → ℂ) → ℝ := φ + q
  have hq_c2 : ContDiff ℝ 2 q :=
    contDiff_const.mul (.sum fun j _ ↦
      (contDiff_norm_sq ℂ).comp ((contDiff_apply ℝ _ j).sub contDiff_const))
  have hφ'_c2 : ContDiffOn ℝ 2 φ' Ω := hφ.add hq_c2.contDiffOn
  have hq_bounds : ∀ z ∈ Ω, 0 ≤ q z ∧ q z ≤ 1 := fun z hz ↦ by
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
    rw [show q z = (∑ j : ι, ‖z j - z₀ j‖ ^ 2) / R ^ 2 by simp [q, div_eq_inv_mul]]
    exact (div_le_one (sq_pos_of_pos hR)).mpr (hΩ_sub hz).le
  have hφ_levi : ∀ z ∈ Ω, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ z v v).re :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ.isOpen hφ).mp hφ_psh
  have hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ,
      (R ^ 2)⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ' z v v).re := fun z hz v ↦ by
    rw [TauCeti.leviForm_add (hφ.contDiffAt (hΩ.isOpen.mem_nhds hz)) hq_c2.contDiffAt,
      LinearMap.add_apply, LinearMap.add_apply, add_re, re_leviForm_translated_norm_sq_self]
    linarith [hφ_levi z hz v]
  have hf_le_ae : ∀ j, ∀ᵐ z ∂μ.restrict Ω,
      ‖f j z‖ ^ 2 * Real.exp (-φ' z) ≤ ‖f j z‖ ^ 2 * Real.exp (-φ z) := fun j ↦ by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      simp only [φ', Pi.add_apply]; linarith [(hq_bounds z hz).1])) (sq_nonneg _)
  have hf_int' : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ' z)) Ω μ := fun j ↦
    (hf_int j).mono'
      (((hf_closed.locallyIntegrableOn j).aestronglyMeasurable.norm.pow 2).mul
        ((Real.continuous_exp.comp_continuousOn hφ'_c2.continuousOn.neg).aestronglyMeasurable
          hΩ.isOpen.measurableSet))
      ((hf_le_ae j).mono fun z hz ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))])
  obtain ⟨u, hu, hu_int', _, hu_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_const_of_isPseudoconvex hΩ hφ'_c2
      (by positivity : 0 < (R ^ 2)⁻¹) hlevi hf_closed hf_int'
  have hu_le_ae : ∀ᵐ z ∂μ.restrict Ω,
      ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ Real.exp 1 * (‖u z‖ ^ 2 * Real.exp (-φ' z)) := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with z hz
    rw [mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      simp only [φ', Pi.add_apply]; linarith [(hq_bounds z hz).2])) (sq_nonneg _)
  have hu_int : IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ :=
    (hu_int'.const_mul (Real.exp 1)).mono'
      ((hu.locallyIntegrableOn.aestronglyMeasurable.norm.pow 2).mul
        ((Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg).aestronglyMeasurable
          hΩ.isOpen.measurableSet))
      (hu_le_ae.mono fun z hz ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))])
  refine ⟨u, hu, hu_int, ?_⟩
  calc ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ
      ≤ Real.exp 1 * ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ' z) ∂μ := by
        rw [← integral_const_mul]; exact integral_mono_ae hu_int (hu_int'.const_mul _) hu_le_ae
    _ ≤ Real.exp 1 * (((R ^ 2)⁻¹)⁻¹ * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ' z) ∂μ) :=
        mul_le_mul_of_nonneg_left hu_le (Real.exp_nonneg _)
    _ ≤ Real.exp 1 * (R ^ 2 * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ) := by
        rw [inv_inv]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg R))
          (Real.exp_nonneg _)
        exact Finset.sum_le_sum fun j _ ↦ integral_mono_ae (hf_int' j) (hf_int j) (hf_le_ae j)
    _ = Real.exp 1 * R ^ 2 * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by ring

/-- **Unweighted sharp `e * R ^ 2` `L²` `∂̄`-estimate on bounded pseudoconvex domains.**
Specialization of `Complex.exists_hasWeakDelBarOn_hormander_l2_of_subset_euclideanBall` to
`φ ≡ 0`. -/
theorem exists_hasWeakDelBarOn_unweighted_of_subset_euclideanBall
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω) {z₀ : ι → ℂ} {R : ℝ} (hR : 0 < R)
    (hΩ_sub : Ω ⊆ euclideanBall z₀ R)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2) Ω μ ∧
      ∫ z in Ω, ‖u z‖ ^ 2 ∂μ ≤ Real.exp 1 * R ^ 2 * ∑ j : ι, ∫ z in Ω, ‖f j z‖ ^ 2 ∂μ := by
  simpa only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] using
    exists_hasWeakDelBarOn_hormander_l2_of_subset_euclideanBall hΩ hR hΩ_sub
      (φ := 0) contDiffOn_const (isPlurisubharmonicOn_coe_const 0 Ω) hf_closed
      (fun j ↦ by simpa only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] using hf_int j)

end PseudoconvexL2Corollaries

section SmoothExactnessAndCousin

/-- **Global smooth `(0, 1)` `∂̄`-exactness on domains with a smooth strictly plurisubharmonic
exhaustion (no `L²` growth condition).** Every `C^∞` `∂̄`-closed `(0, 1)`-family `f` on an open set
`Ω ⊆ ι → ℂ` admitting a smooth strictly plurisubharmonic exhaustion has a `C^∞` primitive `u` on
`Ω` solving `∂u / ∂(conj z_j) = f j` pointwise on `Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_eq_of_hasSmoothStrictlyPshExhaustion
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (ι → ℂ)} (hΩ : HasSmoothStrictlyPshExhaustion Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiffOn ℝ ∞ u Ω ∧
      ∀ z ∈ Ω, ∀ j : ι, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z := by
  have hΩ_pc : IsPseudoconvex Ω := hΩ.isPseudoconvex
  obtain ⟨hΩ_open, ψ, hψ_sm, hψ_strict, hψ_exh⟩ := hΩ
  obtain ⟨c_ψ, hc_cont, hc_pos, hc_levi⟩ :=
    exists_continuousOn_pos_levi_lower_bound hΩ_open hψ_sm hψ_strict hψ_exh
  let F : (ι → ℂ) → ℝ := fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c_ψ z
  have hF_nonneg : ∀ z ∈ Ω, 0 ≤ F z := fun z hz ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hc_pos z hz).le
  have hF_cont : ContinuousOn F Ω :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦ (hf_sm j).continuousOn.norm.pow 2).div hc_cont
      fun z hz ↦ (hc_pos z hz).ne'
  let S0 : Set (ι → ℂ) := {z ∈ Ω | ψ z < 1}
  let A : ℕ → Set (ι → ℂ) := fun k ↦ {z ∈ Ω | (k : ℝ) + 1 ≤ ψ z ∧ ψ z < (k : ℝ) + 2}
  have hopen_lt : ∀ r : ℝ, IsOpen {z ∈ Ω | ψ z < r} := fun r ↦
    hψ_sm.continuousOn.isOpen_inter_preimage hΩ_open isOpen_Iio
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    have heq : A k = {z ∈ Ω | ψ z < (k : ℝ) + 2} \ {z ∈ Ω | ψ z < (k : ℝ) + 1} := by
      ext z; simp only [A, mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
      exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨⟨hz, h2⟩, fun _ ↦ h1⟩, fun ⟨⟨hz, h2⟩, h1⟩ ↦ ⟨hz, h1 hz, h2⟩⟩
    rw [heq]
    exact (hopen_lt ((k : ℝ) + 2)).measurableSet.diff (hopen_lt ((k : ℝ) + 1)).measurableSet
  have hF_int_A : ∀ k : ℕ, IntegrableOn F (A k) (volume : Measure (ι → ℂ)) := fun k ↦
    ((hF_cont.mono fun _ (hz : _ ∈ {z ∈ Ω | ψ z ≤ (k : ℝ) + 2}) ↦ hz.1).integrableOn_compact
      (hψ_exh ((k : ℝ) + 2))).mono_set fun _ hz ↦ ⟨hz.1, hz.2.2.le⟩
  let M : ℕ → ℝ := fun k ↦ ∫ z in A k, F z ∂(volume : Measure (ι → ℂ))
  have hM_nonneg : ∀ k, 0 ≤ M k := fun k ↦
    setIntegral_nonneg (hA_meas k) fun z hz ↦ hF_nonneg z hz.1
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * M k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (by positivity) (hM_nonneg k)
  let χ : ℝ → ℝ := convexRampSum a
  let φ : (ι → ℂ) → ℝ := χ ∘ ψ
  have hχ_c2 : ContDiff ℝ 2 χ := contDiff_convexRampSum a
  have hφ_c2 : ContDiffOn ℝ 2 φ Ω := hχ_c2.comp_contDiffOn (hψ_sm.of_le (by simp))
  have hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ,
      c_ψ z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re := fun z hz v ↦ by
    have h1 := TauCeti.le_re_leviForm_scalar_comp_apply_self hχ_c2.contDiffAt
      ((hψ_sm.of_le (by simp)).contDiffAt (hΩ_open.mem_nhds hz))
      (iteratedDeriv_two_convexRampSum_nonneg ha_nonneg (ψ z)) v
    have h2 := hc_levi z hz v
    have h3 : 0 ≤ (TauCeti.leviForm ψ z v v).re :=
      (mul_nonneg (hc_pos z hz).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h2
    nlinarith [one_le_deriv_convexRampSum ha_nonneg (ψ z)]
  let G : (ι → ℂ) → ℝ := fun z ↦ F z * Real.exp (-φ z)
  have hG_cont : ContinuousOn G Ω :=
    hF_cont.mul (Real.continuous_exp.comp_continuousOn hφ_c2.continuousOn.neg)
  have hG_nonneg : ∀ z ∈ Ω, 0 ≤ G z := fun z hz ↦ mul_nonneg (hF_nonneg z hz) (Real.exp_nonneg _)
  have hΩ_cover : Ω ⊆ S0 ∪ ⋃ k : ℕ, A k := fun z hz ↦ by
    by_cases hlt : ψ z < 1
    · exact Or.inl ⟨hz, hlt⟩
    · exact Or.inr (mem_iUnion.mpr ⟨⌊ψ z - 1⌋₊, hz,
        by linarith [Nat.floor_le (sub_nonneg.mpr (not_lt.mp hlt))],
        by linarith [Nat.lt_floor_add_one (ψ z - 1)]⟩)
  have hG_int_S0 : ∫⁻ z in S0, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) < ⊤ :=
    (lintegral_mono_set (show S0 ⊆ {z ∈ Ω | ψ z ≤ 1} from fun _ hz ↦ ⟨hz.1, hz.2.le⟩)).trans_lt
      ((hG_cont.mono fun _ (hz : _ ∈ {z ∈ Ω | ψ z ≤ 1}) ↦ hz.1).integrableOn_compact (hψ_exh 1)).2
  have hG_lint_A : ∀ k : ℕ,
      ∫⁻ z in A k, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    have h1 : ∫⁻ z in A k, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) ≤
        ∫⁻ z in A k, ENNReal.ofReal (Real.exp (-a k) * F z) ∂(volume : Measure (ι → ℂ)) :=
      setLIntegral_mono_ae' (hA_meas k) (ae_of_all _ fun z hz ↦ by
        rw [Real.eNorm_eq_ofReal (hG_nonneg z hz.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm (Real.exp (-a k))]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (le_convexRampSum_of_ge ha_nonneg hz.2.1)))
          (hF_nonneg z hz.1))
    have h2 : ∫⁻ z in A k, ENNReal.ofReal (Real.exp (-a k) * F z) ∂(volume : Measure (ι → ℂ)) =
        ENNReal.ofReal (Real.exp (-a k) * M k) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hF_int_A k).const_mul (Real.exp (-a k)))
        ((ae_restrict_iff' (hA_meas k)).mpr (ae_of_all _ fun z hz ↦
          mul_nonneg (Real.exp_nonneg _) (hF_nonneg z hz.1))), integral_const_mul]
    have h3 : Real.exp (-a k) * M k ≤ (2⁻¹ : ℝ) ^ k := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a k)] :
        a k ≤ Real.exp (a k)) (mul_nonneg (Real.exp_nonneg (-a k)) (by positivity :
        (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k))
      have hlhs : Real.exp (-a k) * (2⁻¹ : ℝ) ^ k * a k = Real.exp (-a k) * M k := by
        dsimp only [a]; rw [mul_assoc, ← mul_assoc ((2⁻¹ : ℝ) ^ k), ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      have hrhs : Real.exp (-a k) * (2⁻¹ : ℝ) ^ k * Real.exp (a k) = (2⁻¹ : ℝ) ^ k := by
        rw [mul_comm (Real.exp (-a k)), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
      rwa [hlhs, hrhs] at hmul
    calc ∫⁻ z in A k, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ))
        ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := (h2 ▸ h1).trans (ENNReal.ofReal_le_ofReal h3)
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
  have hG_int : IntegrableOn G Ω (volume : Measure (ι → ℂ)) := by
    refine ⟨hG_cont.aestronglyMeasurable hΩ_open.measurableSet, ?_⟩
    change ∫⁻ z in Ω, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) < ⊤
    have hgeom : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k < ⊤ := by
      rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num)
    calc ∫⁻ z in Ω, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ))
        ≤ ∫⁻ z in S0, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) +
            ∫⁻ z in ⋃ k : ℕ, A k, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) :=
          (lintegral_mono_set hΩ_cover).trans (lintegral_union_le _ _ _)
      _ ≤ ∫⁻ z in S0, ‖G z‖ₑ ∂(volume : Measure (ι → ℂ)) + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
          gcongr; exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hG_lint_A)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hG_int_S0, hgeom⟩
  obtain ⟨u, hu_sm, hu_dbar, _, _, _⟩ :=
    exists_contDiffOn_hormander_l2_of_isPseudoconvex (μ := (volume : Measure (ι → ℂ)))
      hΩ_pc hφ_c2 hc_cont hc_pos hlevi hf_sm hf_cl hG_int
  exact ⟨u, hu_sm, hu_dbar⟩

end SmoothExactnessAndCousin

end Complex
