/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Sharp Bargmann–Fock Optimality and Weighted `L²` Hyperplane Extension

Multivariate Bargmann–Fock weight
`PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ z = κ * ∑ j, ‖z j‖ ^ 2` on
`ι → ℂ`, Gaussian integrability and exact coordinate second moment (`0 < κ`), sharp `κ⁻¹` lower
bound for distributional `∂̄`-solutions (`Complex.HasWeakDelBarOn`) attained by
`z ↦ conj (z j₀)` across arbitrary finite index sets `ι` and additive Haar measures `μ`,
coordinate splitting
`PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι : (Option ι → ℂ) ≃L[ℂ] ℂ × (ι → ℂ)`,
and the Ohsawa–Takegoshi / Berndtsson hyperplane extension reduction from a global smooth weighted
`L²` `∂̄`-solver (compatibility `Complex.IsDelBarClosedOn`, curvature via `TauCeti.leviForm`).
All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight`: multivariate Bargmann–Fock
  quadratic weight `κ * ∑ j, ‖z j‖ ^ 2`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE`: continuous `ℂ`-linear equivalence
  `(Option ι → ℂ) ≃L[ℂ] ℂ × (ι → ℂ)`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiHaarMeasure`: product Haar measure on
  `Option ι → ℂ` pushed forward from `(volume : Measure ℂ).prod μ'`.

## Main results

* `PaperLib.Analysis.SeveralComplexVariablesDbar.wirtingerDeriv_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.leviForm_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.re_leviForm_bargmannFockWeight_self`: Wirtinger
  derivative and `TauCeti.leviForm` of `bargmannFockWeight`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.integrable_exp_neg_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.integral_exp_neg_bargmannFockWeight_pos`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.integrable_norm_sq_mul_exp_neg_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.contDiff_conj_eval`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.hasWeakDelBarOn_conj_eval_single`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.mul_integral_norm_sq_exp_neg_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.le_integral_norm_sq_of_weak_delBar_bargmannFock`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.exists_bargmannFock_sharp_extremizer`:
  Gaussian integrability, exact coordinate second moment, sharp `κ⁻¹` lower bound, and universal
  extremizer `z ↦ conj (z j₀)`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.leviForm_comp_optionPiCLE`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.re_leviForm_comp_optionPiCLE_self_ge`, and
  `exists_differentiable_hyperplane_extension_of_dbar_solver` (under
  `PaperLib.Analysis.SeveralComplexVariablesDbar`): Levi-form pullback and Ohsawa–Takegoshi /
  Berndtsson hyperplane extension reduction from a global smooth weighted `L²` `∂̄`-solver on
  `Option ι → ℂ` (discharged unconditionally in
  `PaperLib.Analysis.SeveralComplexVariablesDbar.HormanderL2`).

## References

* V. Bargmann (1961), "On a Hilbert space of analytic functions and an associated integral
  transform, Part I", *Comm. Pure Appl. Math.*, DOI `10.1002/cpa.3160140303`.
* L. Hörmander (1965), "L² estimates and existence theorems for the ∂̄ operator",
  *Acta Math.* 113, 89–152, DOI `10.1007/bf02391775`.
* T. Ohsawa and K. Takegoshi (1987), "On the extension of L² holomorphic functions",
  *Math. Z.* 195, 197–204, DOI `10.1007/BF01166457`.
* G. B. Folland (1989), *Harmonic Analysis in Phase Space*, Princeton Univ. Press,
  DOI `10.1515/9781400882427`.
* B. Berndtsson (1996), "The extension theorem of Ohsawa–Takegoshi and the theorem of
  Donnelly–Fefferman", *Ann. Inst. Fourier (Grenoble)* 46(4), 1083–1094, DOI `10.5802/aif.1541`.
* T. Ohsawa (2015), *L2 Approaches in Several Complex Variables*, Springer, Tokyo,
  ISBN 978-4-431-55746-3, DOI `10.1007/978-4-431-55747-0`.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace PaperLib.Analysis.SeveralComplexVariablesDbar

open Complex

section BargmannFockWeight
variable {ι : Type*} [Fintype ι]

/-- Multivariate Bargmann–Fock quadratic weight `φ_κ(z) = κ * ∑ j : ι, ‖z j‖ ^ 2` on `ι → ℂ`. -/
noncomputable def bargmannFockWeight (κ : ℝ) (z : ι → ℂ) : ℝ := κ * ∑ j : ι, ‖z j‖ ^ 2

/-- Defining formula for `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight`. -/
theorem bargmannFockWeight_def (κ : ℝ) (z : ι → ℂ) : bargmannFockWeight κ z = κ * ∑ j, ‖z j‖ ^ 2 :=
  by rfl

/-- `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight` vanishes identically when the
weight parameter `κ = 0`. -/
@[simp, grind =] theorem bargmannFockWeight_zero_left (z : ι → ℂ) : bargmannFockWeight 0 z = 0 := by
  simp [bargmannFockWeight]

/-- `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight` vanishes at the origin
`0 : ι → ℂ`. -/
@[simp, grind =] theorem bargmannFockWeight_zero_right (κ : ℝ) :
    bargmannFockWeight κ (0 : ι → ℂ) = 0 := by simp [bargmannFockWeight]

/-- Nonnegativity of `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ` for
`0 ≤ κ`. -/
theorem bargmannFockWeight_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (z : ι → ℂ) :
    0 ≤ bargmannFockWeight κ z := mul_nonneg hκ (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Smoothness (`C^n` over `ℝ`) of
`PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ`. -/
theorem contDiff_bargmannFockWeight {n : WithTop ℕ∞} (κ : ℝ) :
    ContDiff ℝ n (bargmannFockWeight (ι := ι) κ) :=
  contDiff_const.mul (.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j))

/-- The `(1, 0)` Wirtinger derivative of
`PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ` is
`κ * ∑ j, conj (z j) * v j`. -/
theorem wirtingerDeriv_bargmannFockWeight (κ : ℝ) (z v : ι → ℂ) :
    wirtingerDeriv (fun y : ι → ℂ ↦ (bargmannFockWeight κ y : ℂ)) z v =
      (κ : ℂ) * ∑ j : ι, conj (z j) * v j := by
  let pR (j : ι) : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j
  have hd_term (j : ι) : HasFDerivAt (fun y : ι → ℂ ↦ ‖y j‖ ^ 2) ((2 • innerSL ℝ (z j)).comp (pR j))
      z := HasFDerivAt.comp (g := fun w : ℂ ↦ ‖w‖ ^ 2) z
        (hasStrictFDerivAt_norm_sq (z j)).hasFDerivAt (pR j).hasFDerivAt
  have hdf := HasFDerivAt.comp (g := fun r : ℝ ↦ (r : ℂ)) z ofRealCLM.hasFDerivAt
    ((HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hd_term j).const_mul κ)
  rw [show (fun y : ι → ℂ ↦ (bargmannFockWeight κ y : ℂ)) =
      (fun r : ℝ ↦ (r : ℂ)) ∘ fun y : ι → ℂ ↦ κ * (∑ j : ι, fun y' : ι → ℂ ↦ ‖y' j‖ ^ 2) y by
    ext y; simp [bargmannFockWeight], wirtingerDeriv_apply, hdf.fderiv]
  have hf_ap (u : ι → ℂ) :
      (ofRealCLM.comp (κ • ∑ i : ι, (2 • innerSL ℝ (z i)).comp (pR i))) u =
        ((κ * ∑ j : ι, (2 * ((u j).re * (z j).re) + 2 * ((u j).im * (z j).im)) : ℝ) : ℂ) := by
    simp [pR, Complex.inner]
  change (2 : ℂ)⁻¹ • (_ - I • _) = _; rw [hf_ap v, hf_ap (I • v)]; apply Complex.ext
  · suffices 2⁻¹ * (κ * ∑ j : ι, (2 * ((v j).re * (z j).re) + 2 * ((v j).im * (z j).im))) =
        κ * ∑ j : ι, ((z j).re * (v j).re + (z j).im * (v j).im) by simpa
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  · suffices -(2⁻¹ * (κ * ∑ j : ι, (-(2 * ((v j).im * (z j).re)) + 2 * ((v j).re * (z j).im)))) =
        κ * ∑ j : ι, ((z j).re * (v j).im + -((z j).im * (v j).re)) by simpa
    rw [← neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

/-- The Levi form of `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ` is
`(v, w) ↦ κ * ∑ j, conj (v j) * w j`. -/
theorem leviForm_bargmannFockWeight (κ : ℝ) (z v w : ι → ℂ) :
    leviForm (bargmannFockWeight κ) z v w = (κ : ℂ) * ∑ j : ι, conj (v j) * w j := by
  have hc2 : ∀ j ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ ‖y j‖ ^ 2) z := fun j _ ↦
    ((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j)).contDiffAt
  rw [show bargmannFockWeight (ι := ι) κ = κ • ∑ j : ι, fun y : ι → ℂ ↦ ‖y j‖ ^ 2 by
    ext y; simp [bargmannFockWeight], leviForm_smul, leviForm_sum Finset.univ hc2]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  let pj : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j
  change leviForm ((fun ζ : ℂ ↦ ‖ζ‖ ^ 2) ∘ pj) z v w = _
  rw [leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt (pj.contDiff (n := 2)).contDiffAt,
    pj.fderiv, leviForm_norm_sq]; simp [pj, mul_comm]

/-- On the diagonal, `(TauCeti.leviForm (bargmannFockWeight κ) z v v).re = κ * ∑ j, ‖v j‖ ^ 2`. -/
theorem re_leviForm_bargmannFockWeight_self (κ : ℝ) (z v : ι → ℂ) :
    (leviForm (bargmannFockWeight κ) z v v).re = κ * ∑ j : ι, ‖v j‖ ^ 2 := by
  rw [leviForm_bargmannFockWeight, show (∑ j : ι, conj (v j) * v j) = ↑(∑ j : ι, ‖v j‖ ^ 2) by
    rw [ofReal_sum]; exact sum_congr rfl fun j _ ↦ by rw [mul_comm, mul_conj, normSq_eq_norm_sq],
    ← ofReal_mul, ofReal_re]

end BargmannFockWeight

section BargmannFockMomentsAndSharpness

private lemma integrable_exp_neg_bargmannFock_pi {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun z : ι → ℂ ↦ Real.exp (-bargmannFockWeight κ z)) (volume : Measure (ι → ℂ)) ∧
      0 < ∫ z : ι → ℂ, Real.exp (-bargmannFockWeight κ z) := by
  have h1d_pos : 0 < ∫ w : ℂ, Real.exp (-κ * ‖w‖ ^ 2) := by
    rw [show (fun w : ℂ ↦ Real.exp (-κ * ‖w‖ ^ 2)) = fun w : ℂ ↦ Real.exp (-κ * ‖w‖ ^ (2 : ℝ)) by
      ext w; rw [Real.rpow_two], Complex.integral_exp_neg_mul_rpow one_le_two hκ]
    have hg := Real.Gamma_pos_of_pos (s := 2 / 2 + 1) (by positivity); positivity
  have hprod_eq : (fun z : ι → ℂ ↦ Real.exp (-bargmannFockWeight κ z)) =
      fun z : ι → ℂ ↦ ∏ j : ι, Real.exp (-κ * ‖z j‖ ^ 2) := by
    ext z; rw [bargmannFockWeight_def, ← Real.exp_sum, Finset.mul_sum]
    congr 1; simp [neg_mul, Finset.sum_neg_distrib]
  have hpi : Integrable (fun z : ι → ℂ ↦ ∏ j : ι, Real.exp (-κ * ‖z j‖ ^ 2))
      (Measure.pi fun _ : ι ↦ (volume : Measure ℂ)) :=
    Integrable.fintype_prod (𝕜 := ℝ) (E := ℂ) (μ := fun _ : ι ↦ (volume : Measure ℂ))
      (f := fun _ w ↦ Real.exp (-κ * ‖w‖ ^ 2)) fun _ ↦ Integrable.of_integral_ne_zero h1d_pos.ne'
  refine ⟨by rwa [hprod_eq, volume_pi], ?_⟩
  rw [hprod_eq, integral_fintype_prod_volume_eq_pow fun w : ℂ ↦ Real.exp (-κ * ‖w‖ ^ 2)]
  exact pow_pos h1d_pos _

/-- `z ↦ Real.exp (-bargmannFockWeight κ z)` is integrable (`0 < κ`, additive Haar `μ`). -/
theorem integrable_exp_neg_bargmannFockWeight {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) : Integrable (fun z : ι → ℂ ↦ Real.exp (-bargmannFockWeight κ z)) μ := by
  have hm := (BorelSpace.measurable_eq (α := ι → ℂ)).trans
    (@BorelSpace.measurable_eq (ι → ℂ) _ MeasurableSpace.pi Pi.borelSpace).symm
  subst hm
  let ν : Measure (ι → ℂ) := (volume : Measure (ι → ℂ))
  have hν : ν.IsAddHaarMeasure := inferInstance; rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  exact (integrable_exp_neg_bargmannFock_pi (ι := ι) hκ).1.smul_measure ENNReal.coe_ne_top

/-- Strict positivity `0 < ∫ z, Real.exp (-bargmannFockWeight κ z) ∂μ` (`0 < κ`). -/
theorem integral_exp_neg_bargmannFockWeight_pos {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) : 0 < ∫ z : ι → ℂ, Real.exp (-bargmannFockWeight κ z) ∂μ := by
  have hm := (BorelSpace.measurable_eq (α := ι → ℂ)).trans
    (@BorelSpace.measurable_eq (ι → ℂ) _ MeasurableSpace.pi Pi.borelSpace).symm
  subst hm
  let ν : Measure (ι → ℂ) := (volume : Measure (ι → ℂ))
  have hν : ν.IsAddHaarMeasure := inferInstance; rw [Measure.isAddLeftInvariant_eq_smul μ ν,
    integral_smul_nnreal_measure]
  exact mul_pos (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν)
    (integrable_exp_neg_bargmannFock_pi (ι := ι) hκ).2

/-- Integrability of `z ↦ ‖z j₀‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)` (`0 < κ`). -/
theorem integrable_norm_sq_mul_exp_neg_bargmannFockWeight {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) (j₀ : ι) :
    Integrable (fun z : ι → ℂ ↦ ‖z j₀‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ := by
  have hhalf : 0 < κ / 2 := half_pos hκ
  refine ((integrable_exp_neg_bargmannFockWeight hhalf).const_mul (2 / κ)).mono'
    (((continuous_apply j₀).norm.pow 2).mul (Real.continuous_exp.comp
      (contDiff_bargmannFockWeight (n := 0) κ).continuous.neg)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  have hle2 : ‖z j₀‖ ^ 2 ≤ (2 / κ) * Real.exp ((κ / 2) * ‖z j₀‖ ^ 2) :=
    (by field_simp : ‖z j₀‖ ^ 2 = (2 / κ) * ((κ / 2) * ‖z j₀‖ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp ((κ / 2) * ‖z j₀‖ ^ 2))) (div_nonneg zero_le_two hκ.le))
  have hsum : (κ / 2) * ‖z j₀‖ ^ 2 ≤ bargmannFockWeight (κ / 2) z :=
    mul_le_mul_of_nonneg_left
      (single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ j₀)) hhalf.le
  refine (mul_le_mul_of_nonneg_right (hle2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hsum) (by positivity))) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [bargmannFockWeight]; ring

private lemma exists_radial_cutoff_seq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ (χn : ℕ → (ι → ℂ) → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ n, ContDiff ℝ ∞ (χn n)) ∧
      (∀ n, HasCompactSupport (χn n)) ∧ (∀ n z, 0 ≤ χn n z ∧ χn n z ≤ 1) ∧
      (∀ n z (j : ι), ‖conjWirtingerDeriv (fun y ↦ (χn n y : ℂ)) z (Pi.single j 1)‖ ≤
        M * ((n : ℝ) + 1)⁻¹) ∧ ∀ z, Tendsto (fun n ↦ χn n z) atTop (𝓝 1) := by
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_cpt, -⟩ :=
    (isCompact_singleton (x := (0 : ι → ℂ))).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_univ (subset_univ _)
  obtain ⟨C, hC⟩ := (hχ_smooth.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hχ_cpt.fderiv ℝ).norm
  obtain ⟨r₀, hr₀, hχ_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hχ_one 0 (mem_singleton 0))
  let M : ℝ := max 0 C
  let χn : ℕ → (ι → ℂ) → ℝ := fun n z ↦ χ (((n : ℝ) + 1)⁻¹ • z)
  have hR_pos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨χn, M, le_max_left _ _, fun n ↦ hχ_smooth.comp (contDiff_id.const_smul ((n : ℝ) + 1)⁻¹),
    fun n ↦ hχ_cpt.comp_homeomorph
      (Homeomorph.smul (Units.mk0 (((n : ℝ) + 1)⁻¹) (inv_ne_zero (hR_pos n).ne'))),
    fun n z ↦ hχ_range (mem_range_self _), fun n z j ↦ ?_, fun z ↦ ?_⟩
  · have hej : ‖(Pi.single j (1 : ℂ) : ι → ℂ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; by_cases hi : i = j <;> simp [hi]
    have hd : HasFDerivAt (χn n) (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • z)) z :=
      ((hχ_smooth.differentiable (by simp) (((n : ℝ) + 1)⁻¹ • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul ((n : ℝ) + 1)⁻¹)).congr_fderiv (by ext v; simp)
    calc ‖conjWirtingerDeriv (fun y ↦ (χn n y : ℂ)) z (Pi.single j 1)‖
        ≤ ‖fderiv ℝ (fun y ↦ (χn n y : ℂ)) z‖ * ‖(Pi.single j (1 : ℂ) : ι → ℂ)‖ :=
          norm_conjWirtingerDeriv_apply_le _ _ _
      _ ≤ ‖fderiv ℝ (χn n) z‖ * 1 := by gcongr; exact norm_fderiv_ofReal_comp_le (χn n) z
      _ = ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • z)‖ := by
          rw [mul_one, hd.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hR_pos n).le)]
      _ ≤ ((n : ℝ) + 1)⁻¹ * M := mul_le_mul_of_nonneg_left
          ((hC ⟨_, rfl⟩).trans (le_max_right _ _)) (inv_nonneg.2 (hR_pos n).le)
      _ = M * ((n : ℝ) + 1)⁻¹ := mul_comm _ _
  · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • z) atTop (𝓝 (0 : ι → ℂ)) := by
      simpa using hinv.smul_const z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmul (Metric.ball_mem_nhds 0 hr₀)] with n hn; exact (hχ_ball _ hn).symm

private lemma conjWirtingerDeriv_cutoff_mul_exp_neg_bargmannFock
    {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : (ι → ℂ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (κ : ℝ) (j₀ : ι) (z : ι → ℂ) :
    conjWirtingerDeriv (fun y ↦ (χ y : ℂ) * Real.exp (-bargmannFockWeight κ y)) z
        (Pi.single j₀ 1) = (conjWirtingerDeriv (fun y ↦ (χ y : ℂ)) z (Pi.single j₀ 1) -
        (κ : ℂ) * z j₀ * (χ z : ℂ)) * Real.exp (-bargmannFockWeight κ z) := by
  let ψ : (ι → ℂ) → ℂ := fun y ↦ (χ y : ℂ) * Real.exp (-bargmannFockWeight κ y)
  have hreal_eq : ψ = fun y ↦ ((χ y * Real.exp (-bargmannFockWeight κ y) : ℝ) : ℂ) := by
    ext y; simp [ψ]
  change conjWirtingerDeriv ψ z (Pi.single j₀ 1) = _
  rw [hreal_eq, conjWirtingerDeriv_ofReal_comp_apply, ← hreal_eq]
  have hmul : Real.exp (-bargmannFockWeight κ z) *
      (Real.exp (bargmannFockWeight κ z) * wirtingerDeriv ψ z (Pi.single j₀ 1)) =
      Real.exp (-bargmannFockWeight κ z) *
        twistedWirtingerDeriv (bargmannFockWeight κ) j₀ (fun y ↦ (χ y : ℂ)) z := by
    rw [show ψ = fun y ↦ (Real.exp (-bargmannFockWeight κ y) : ℂ) * (χ y : ℂ) by
      ext y; simp [ψ, mul_comm]]
    exact congrArg ((Real.exp (-bargmannFockWeight κ z) : ℂ) * ·)
      (exp_mul_wirtingerDeriv_exp_neg_mul
        ((contDiff_bargmannFockWeight (ι := ι) (n := 1) κ).differentiable one_ne_zero z)
        ((ofRealCLM.contDiff.comp hχ).differentiable (by simp) z) j₀)
  rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
    one_mul] at hmul
  rw [hmul, twistedWirtingerDeriv_def, wirtingerDeriv_bargmannFockWeight,
    show (∑ j : ι, conj (z j) * Pi.single (M := fun _ : ι ↦ ℂ) j₀ 1 j) = conj (z j₀) by
      rw [sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp]
  change conj ((Real.exp (-bargmannFockWeight κ z) : ℂ) *
    (wirtingerDeriv (fun y ↦ (χ y : ℂ)) z (Pi.single j₀ 1) -
      (κ : ℂ) * conj (z j₀) * (χ z : ℂ))) = _
  rw [map_mul, map_sub, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_ofReal, conj_conj,
    (conjWirtingerDeriv_ofReal_comp_apply χ z (Pi.single j₀ 1)).symm]; ring

private lemma integral_re_mul_exp_neg_bargmannFock_of_weak_delBar
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) (j₀ : ι)
    {u : (ι → ℂ) → ℂ}
    (hu : HasWeakDelBarOn μ Set.univ u (fun j _ ↦ if j = j₀ then 1 else 0))
    (hu_int : Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ) :
    Integrable (fun z ↦ (u z * z j₀).re * Real.exp (-bargmannFockWeight κ z)) μ ∧
      κ * ∫ z, (u z * z j₀).re * Real.exp (-bargmannFockWeight κ z) ∂μ =
        ∫ z, Real.exp (-bargmannFockWeight κ z) ∂μ := by
  have hu_meas : AEStronglyMeasurable u μ := by
    simpa using hu.locallyIntegrableOn.aestronglyMeasurable
  obtain ⟨χn, M, hM0, hχn_smooth, hχn_cpt, hχn_bdd, hχn_deriv, hχn_tendsto⟩ :=
    exists_radial_cutoff_seq (ι := ι)
  let ej₀ : ι → ℂ := Pi.single j₀ 1
  let ψn : ℕ → (ι → ℂ) → ℂ := fun n z ↦ (χn n z : ℂ) * Real.exp (-bargmannFockWeight κ z)
  have hψn_smooth (n : ℕ) : ContDiff ℝ ∞ (ψn n) := (ofRealCLM.contDiff.comp (hχn_smooth n)).mul
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_bargmannFockWeight κ).neg))
  have hψn_cpt (n : ℕ) : HasCompactSupport (ψn n) :=
    HasCompactSupport.of_support_subset_isCompact (hχn_cpt n) fun z hz ↦
      by_contra fun hnot ↦ hz (by simp [ψn, image_eq_zero_of_notMem_tsupport hnot])
  have hψn_dbar (n : ℕ) (z : ι → ℂ) :=
    conjWirtingerDeriv_cutoff_mul_exp_neg_bargmannFock (hχn_smooth n) κ j₀ z
  have hexp_meas : AEStronglyMeasurable (fun z : ι → ℂ ↦ Real.exp (-bargmannFockWeight κ z)) μ :=
    (Real.continuous_exp.comp
      (contDiff_bargmannFockWeight (n := 0) κ).continuous.neg).aestronglyMeasurable
  have hu_l1 : Integrable (fun z ↦ ‖u z‖ * Real.exp (-bargmannFockWeight κ z)) μ :=
    (hu_int.add (integrable_exp_neg_bargmannFockWeight hκ)).mono' (hu_meas.norm.mul hexp_meas)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)), Pi.add_apply]
        nlinarith [sq_nonneg (‖u z‖ - 1), Real.exp_nonneg (-bargmannFockWeight κ z)])
  have huz_l1 : Integrable (fun z ↦ ‖u z‖ * ‖z j₀‖ * Real.exp (-bargmannFockWeight κ z)) μ :=
    (hu_int.add (integrable_norm_sq_mul_exp_neg_bargmannFockWeight hκ j₀)).mono'
      ((hu_meas.norm.mul (continuous_apply j₀).norm.aestronglyMeasurable).mul hexp_meas)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.exp_nonneg _)), Pi.add_apply]
        nlinarith [sq_nonneg (‖u z‖ - ‖z j₀‖), mul_nonneg (norm_nonneg (u z)) (norm_nonneg (z j₀)),
          Real.exp_nonneg (-bargmannFockWeight κ z)])
  have hLHS_tend : Tendsto (fun n ↦ ∫ z, u z * conjWirtingerDeriv (ψn n) z ej₀ ∂μ) atTop
      (𝓝 (∫ z, -(κ : ℂ) * u z * z j₀ * Real.exp (-bargmannFockWeight κ z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ M * (‖u z‖ * Real.exp (-bargmannFockWeight κ z)) +
        κ * (‖u z‖ * ‖z j₀‖ * Real.exp (-bargmannFockWeight κ z)))
      (fun n ↦ hu_meas.mul ((continuous_iff_continuousAt.mpr fun z ↦
        ((hψn_smooth n).contDiffAt (x := z)).conjWirtingerDeriv_apply (m := 0) (by simp)
          ej₀ |>.continuousAt).aestronglyMeasurable))
      ((hu_l1.const_mul M).add (huz_l1.const_mul κ)) (fun n ↦ .of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ ?_)
    · change ‖u z * conjWirtingerDeriv (ψn n) z (Pi.single j₀ 1)‖ ≤ _; rw [hψn_dbar]
      have hle_n := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
      have hsub_le : ‖conjWirtingerDeriv (fun y ↦ (χn n y : ℂ)) z ej₀ -
          (κ : ℂ) * z j₀ * (χn n z : ℂ)‖ ≤ M + κ * ‖z j₀‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((hχn_deriv n z j₀).trans (by nlinarith)) ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le,
          Complex.norm_real, Real.norm_of_nonneg (hχn_bdd n z).1]
        exact mul_le_of_le_one_right (mul_nonneg hκ.le (norm_nonneg _)) (hχn_bdd n z).2
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _)) (Real.exp_nonneg _)).trans_eq (by ring)
    · simp_rw [show ∀ n, conjWirtingerDeriv (ψn n) z ej₀ = _ from fun n ↦ hψn_dbar n z]
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hd0 : Tendsto (fun n ↦ conjWirtingerDeriv (fun y ↦ (χn n y : ℂ)) z ej₀) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ hχn_deriv n z j₀) (by simpa using h0.const_mul M))
      have hlim1 := (tendsto_const_nhds (x := u z)).mul
        ((hd0.sub ((tendsto_const_nhds (x := (κ : ℂ) * z j₀)).mul
          (continuous_ofReal.tendsto 1 |>.comp (hχn_tendsto z)))).mul
          (tendsto_const_nhds (x := (Real.exp (-bargmannFockWeight κ z) : ℂ))))
      rwa [show u z * (((0 : ℂ) - (κ : ℂ) * z j₀ * (1 : ℝ)) *
          (Real.exp (-bargmannFockWeight κ z) : ℂ)) =
          -(κ : ℂ) * u z * z j₀ * Real.exp (-bargmannFockWeight κ z) by
        simp only [ofReal_one, mul_one, zero_sub]; ring] at hlim1
  have hRHS_tend : Tendsto (fun n ↦ -∫ z, (if j₀ = j₀ then (1 : ℂ) else 0) * ψn n z ∂μ) atTop
      (𝓝 (-(∫ z, (Real.exp (-bargmannFockWeight κ z) : ℂ) ∂μ))) := by
    simp only [↓reduceIte, one_mul]
    refine Filter.Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun z ↦ Real.exp (-bargmannFockWeight κ z))
      (fun n ↦ (hψn_smooth n).continuous.aestronglyMeasurable)
      (integrable_exp_neg_bargmannFockWeight hκ) (fun n ↦ .of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ ?_))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχn_bdd n z).1,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (hχn_bdd n z).2
    · have h1 := (continuous_ofReal.tendsto 1 |>.comp (hχn_tendsto z)).mul
        (tendsto_const_nhds (x := (Real.exp (-bargmannFockWeight κ z) : ℂ)))
      rwa [ofReal_one, one_mul] at h1
  have hlim_eq := tendsto_nhds_unique
    (hLHS_tend.congr fun n ↦
      hu.integral_mul_conjWirtingerDeriv_eq_neg (hψn_smooth n) (hψn_cpt n) (subset_univ _) j₀)
    hRHS_tend
  have hint_c : Integrable (fun z ↦ u z * z j₀ * (Real.exp (-bargmannFockWeight κ z) : ℂ)) μ :=
    huz_l1.mono' ((hu_meas.mul (continuous_apply j₀).aestronglyMeasurable).mul
      (continuous_ofReal.comp_aestronglyMeasurable hexp_meas))
      (.of_forall fun z ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)])
  have hofR : ∫ z, (Real.exp (-bargmannFockWeight κ z) : ℂ) ∂μ =
      ↑(∫ z, Real.exp (-bargmannFockWeight κ z) ∂μ) := integral_ofReal
  rw [show (fun z ↦ -(κ : ℂ) * u z * z j₀ * (Real.exp (-bargmannFockWeight κ z) : ℂ)) =
      fun z ↦ -(κ : ℂ) * (u z * z j₀ * (Real.exp (-bargmannFockWeight κ z) : ℂ)) by ext z; ring,
    integral_const_mul, hofR] at hlim_eq
  have hre_raw := congrArg re hlim_eq
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_mul, neg_inj] at hre_raw
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    at hre_raw
  have hre_fn : (fun z ↦ Complex.reCLM (u z * z j₀ * (Real.exp (-bargmannFockWeight κ z) : ℂ))) =
      fun z ↦ (u z * z j₀).re * Real.exp (-bargmannFockWeight κ z) := funext fun z ↦ by
    rw [Complex.reCLM_apply, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact ⟨hre_fn ▸ Complex.reCLM.integrable_comp hint_c, hre_fn ▸ hre_raw⟩

/-- Smoothness (`C^n` over `ℝ`) of the extremal primitive `z ↦ conj (z j₀)` on `ι → ℂ`. -/
theorem contDiff_conj_eval {ι : Type*} [Fintype ι] (j₀ : ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ι → ℂ ↦ conj (z j₀)) :=
  conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j₀)

/-- Coordinate conjugate Wirtinger derivatives `∂(conj z_{j₀}) / ∂(conj z_j) = δ_{j, j₀}`. -/
theorem conjWirtingerDeriv_conj_eval_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j₀ j : ι) (z : ι → ℂ) : conjWirtingerDeriv (fun y : ι → ℂ ↦ conj (y j₀)) z (Pi.single j 1) =
      if j = j₀ then 1 else 0 := by
  let pj₀ : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j₀
  have hp : DifferentiableAt ℂ pj₀ z := pj₀.differentiableAt
  have hc_fd : fderiv ℝ (fun y : ι → ℂ ↦ conj (pj₀ y)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ pj₀ z) :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hp.restrictScalars ℝ).hasFDerivAt).fderiv
  change conjWirtingerDeriv (fun y : ι → ℂ ↦ conj (pj₀ y)) z (Pi.single j 1) = _
  rw [conjWirtingerDeriv_apply, hc_fd, hp.fderiv_restrictScalars ℝ, pj₀.fderiv]
  by_cases h : j = j₀
  · subst h; apply Complex.ext
    · simp [pj₀]; norm_num
    · simp [pj₀]
  · simp [pj₀, h]

/-- The extremal primitive `z ↦ conj (z j₀)` solves distributional `∂̄ u = (j ↦ δ_{j, j₀})` on
`Set.univ`. -/
theorem hasWeakDelBarOn_conj_eval_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    (j₀ : ι) :
    HasWeakDelBarOn μ Set.univ (fun z : ι → ℂ ↦ conj (z j₀))
      (fun j _ ↦ if j = j₀ then 1 else 0) := by
  simpa only [conjWirtingerDeriv_conj_eval_single] using
    hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_univ (contDiff_conj_eval (n := 1) j₀).contDiffOn

/-- Distributional equation `∂̄(conj z_{j₀}) = δ_{·, j₀}` against `C¹_c` test functions. -/
theorem integral_conj_eval_mul_conjWirtingerDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    (j₀ : ι) {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (j : ι) :
    ∫ z : ι → ℂ, conj (z j₀) * conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ =
      -∫ z : ι → ℂ, (if j = j₀ then (1 : ℂ) else 0) * ψ z ∂μ := by
  have hibp := integral_conj_conjWirtingerDeriv_mul_exp_neg (μ := μ) isOpen_univ (φ := 0)
    (u := fun z ↦ conj (z j₀)) (w := fun z ↦ conj (ψ z)) contDiffOn_const
    (contDiff_conj_eval j₀).contDiffOn (conjCLE.toContinuousLinearMap.contDiff.comp hψ).contDiffOn
    (Or.inr ⟨hψ_cpt.comp_left (map_zero _), subset_univ _⟩) j
  have hL (z : ι → ℂ) : conj (conjWirtingerDeriv (fun y ↦ conj (y j₀)) z (Pi.single j 1)) *
      conj (ψ z) * Real.exp (-(0 : (ι → ℂ) → ℝ) z) =
      conj ((if j = j₀ then (1 : ℂ) else 0) * ψ z) := by
    rw [conjWirtingerDeriv_conj_eval_single]; by_cases h : j = j₀ <;> simp [h]
  have hR (z : ι → ℂ) : conj (conj (z j₀)) * twistedWirtingerDeriv 0 j (fun y ↦ conj (ψ y)) z *
      Real.exp (-(0 : (ι → ℂ) → ℝ) z) =
      conj (conj (z j₀) * conjWirtingerDeriv ψ z (Pi.single j 1)) := by
    have hd : fderiv ℝ (fun y ↦ conj (ψ y)) z = conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ z) :=
      (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
        (hψ.differentiable one_ne_zero z).hasFDerivAt).fderiv
    have hw : wirtingerDeriv (fun y ↦ conj (ψ y)) z (Pi.single j 1) =
        conj (conjWirtingerDeriv ψ z (Pi.single j 1)) := by
      rw [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hd]; apply Complex.ext <;> (simp; ring)
    simp [twistedWirtingerDeriv_zero_weight, hw]
  simp_rw [hL, hR, integral_conj] at hibp
  have hc := congrArg conj hibp
  simp only [map_neg, conj_conj] at hc; exact neg_eq_iff_eq_neg.mp hc.symm

/-- **Exact Bargmann–Fock coordinate second-moment identity**:
`κ * ∫ ‖z j₀‖² e^{-φ_κ(z)} dμ = ∫ e^{-φ_κ(z)} dμ` for `0 < κ`. -/
theorem mul_integral_norm_sq_exp_neg_bargmannFockWeight {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) (j₀ : ι) :
    κ * ∫ z : ι → ℂ, ‖z j₀‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ =
      ∫ z : ι → ℂ, Real.exp (-bargmannFockWeight κ z) ∂μ := by
  classical
  have hint : Integrable (fun z : ι → ℂ ↦ ‖conj (z j₀)‖ ^ 2 *
      Real.exp (-bargmannFockWeight κ z)) μ := by
    simp_rw [norm_conj]; exact integrable_norm_sq_mul_exp_neg_bargmannFockWeight hκ j₀
  obtain ⟨-, hmom⟩ := integral_re_mul_exp_neg_bargmannFock_of_weak_delBar hκ j₀
    (hasWeakDelBarOn_conj_eval_single (μ := μ) j₀) hint
  simpa only [show ∀ z : ι → ℂ, (conj (z j₀) * z j₀).re = ‖z j₀‖ ^ 2 from fun z ↦ by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_re]] using hmom

/-- Attainment of `κ⁻¹` by `u_*(z) = conj (z j₀)`:
`∫ ‖conj (z j₀)‖² e^{-φ_κ(z)} dμ = κ⁻¹ * ∫ e^{-φ_κ(z)} dμ`. -/
theorem integral_norm_conj_eval_sq_exp_neg_bargmannFockWeight {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) (j₀ : ι) :
    ∫ z : ι → ℂ, ‖conj (z j₀)‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ =
      κ⁻¹ * ∫ z : ι → ℂ, Real.exp (-bargmannFockWeight κ z) ∂μ := by
  simp_rw [norm_conj]; rw [← mul_integral_norm_sq_exp_neg_bargmannFockWeight hκ j₀,
    inv_mul_cancel_left₀ hκ.ne']

/-- **Sharpness of the `κ⁻¹` constant in the Bargmann–Fock `L²` `∂̄`-theorem.** Every weighted `L²`
distributional solution `u` of `∂̄ u = (j ↦ δ_{j, j₀})` (`0 < κ`) satisfies
`κ⁻¹ * ∫ e^{-φ_κ(z)} dμ ≤ ∫ ‖u(z)‖² e^{-φ_κ(z)} dμ`. -/
theorem le_integral_norm_sq_of_weak_delBar_bargmannFock {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) (j₀ : ι) {u : (ι → ℂ) → ℂ}
    (hu : HasWeakDelBarOn μ Set.univ u (fun j _ ↦ if j = j₀ then 1 else 0))
    (hu_int : Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ) :
    κ⁻¹ * ∫ z, Real.exp (-bargmannFockWeight κ z) ∂μ ≤
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ := by
  obtain ⟨hre_int, hre_raw⟩ := integral_re_mul_exp_neg_bargmannFock_of_weak_delBar hκ j₀ hu hu_int
  have h2_int := integrable_norm_sq_mul_exp_neg_bargmannFockWeight (μ := μ) hκ j₀
  have h12_int : Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) -
      2 * ((u z * z j₀).re * Real.exp (-bargmannFockWeight κ z))) μ :=
    hu_int.sub (hre_int.const_mul 2)
  have hpw_nn (z : ι → ℂ) : 0 ≤ (‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) -
      2 * ((u z * z j₀).re * Real.exp (-bargmannFockWeight κ z))) +
      ‖z j₀‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) := by
    have hnorm (w : ℂ) : ‖w‖ ^ 2 = (w * conj w).re := by rw [mul_conj, normSq_eq_norm_sq, ofReal_re]
    have hsq : ‖u z - conj (z j₀)‖ ^ 2 = ‖u z‖ ^ 2 - 2 * (u z * z j₀).re + ‖z j₀‖ ^ 2 := by
      rw [hnorm, hnorm, hnorm, map_sub, conj_conj]
      simp only [sub_mul, mul_sub, sub_re, mul_re, conj_re, conj_im]; ring
    nlinarith [sq_nonneg ‖u z - conj (z j₀)‖, hsq, Real.exp_nonneg (-bargmannFockWeight κ z)]
  have hint_nn : 0 ≤ ∫ z, ((‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) -
      2 * ((u z * z j₀).re * Real.exp (-bargmannFockWeight κ z))) +
      ‖z j₀‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) ∂μ := integral_nonneg hpw_nn
  rw [integral_add h12_int h2_int, integral_sub hu_int (hre_int.const_mul 2),
    integral_const_mul] at hint_nn
  linarith [hint_nn, show ∫ z, (u z * z j₀).re * Real.exp (-bargmannFockWeight κ z) ∂μ =
      κ⁻¹ * ∫ z, Real.exp (-bargmannFockWeight κ z) ∂μ by
    rw [← hre_raw, inv_mul_cancel_left₀ hκ.ne'],
    show ∫ z, ‖z j₀‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ =
      κ⁻¹ * ∫ z, Real.exp (-bargmannFockWeight κ z) ∂μ by
    rw [← mul_integral_norm_sq_exp_neg_bargmannFockWeight hκ j₀, inv_mul_cancel_left₀ hκ.ne']]

/-- **Sharp Bargmann–Fock extremizer**: for any finite index set `ι`, additive Haar measure `μ`
on `ι → ℂ`, `0 < κ`, and `j₀ : ι`, the function `u_* z = conj (z j₀)` solves distributional
`∂̄ u_* = (j ↦ δ_{j, j₀})`, has positive finite Gaussian integral, and attains exact equality
`κ⁻¹ * ∫ e^{-φ_κ(z)} dμ` in
`PaperLib.Analysis.SeveralComplexVariablesDbar.le_integral_norm_sq_of_weak_delBar_bargmannFock`. -/
theorem exists_bargmannFock_sharp_extremizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {κ : ℝ} (hκ : 0 < κ) (j₀ : ι) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Set.univ u (fun j _ ↦ if j = j₀ then 1 else 0) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ ∧
      0 < ∫ z : ι → ℂ, Real.exp (-bargmannFockWeight κ z) ∂μ ∧
      ∫ z : ι → ℂ, ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ =
        κ⁻¹ * ∫ z : ι → ℂ, Real.exp (-bargmannFockWeight κ z) ∂μ :=
  ⟨fun z ↦ conj (z j₀), hasWeakDelBarOn_conj_eval_single j₀,
    by simp_rw [norm_conj]; exact integrable_norm_sq_mul_exp_neg_bargmannFockWeight hκ j₀,
    integral_exp_neg_bargmannFockWeight_pos hκ,
    integral_norm_conj_eval_sq_exp_neg_bargmannFockWeight hκ j₀⟩

example :
    ∃ u : (Fin 2 → ℂ) → ℂ,
      HasWeakDelBarOn volume Set.univ u (fun j _ ↦ if j = 0 then 1 else 0) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z)) volume ∧
      0 < ∫ z : Fin 2 → ℂ, Real.exp (-bargmannFockWeight 1 z) ∧
      ∫ z : Fin 2 → ℂ, ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z) =
        (1 : ℝ)⁻¹ * ∫ z : Fin 2 → ℂ, Real.exp (-bargmannFockWeight 1 z) :=
  exists_bargmannFock_sharp_extremizer (κ := 1) one_pos 0

end BargmannFockMomentsAndSharpness

section OptionPiSplitting

/-- Continuous `ℂ`-linear equivalence `(Option ι → ℂ) ≃L[ℂ] ℂ × (ι → ℂ)` sending `w` to
`(w none, fun j ↦ w (some j))`. -/
def optionPiCLE (ι : Type*) : (Option ι → ℂ) ≃L[ℂ] ℂ × (ι → ℂ) where
  toLinearEquiv := LinearEquiv.piOptionEquivProd ℂ
  continuous_toFun := continuous_prodMk.mpr
    ⟨continuous_apply none, continuous_pi fun j ↦ continuous_apply (some j)⟩
  continuous_invFun := continuous_pi fun o ↦
    Option.casesOn o continuous_fst fun j ↦ (continuous_apply j).comp continuous_snd

section BasicOptionPiCLE
variable {ι : Type*}

/-- Defining formula for `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE`. -/
@[simp, grind =] theorem optionPiCLE_apply (w : Option ι → ℂ) :
    optionPiCLE ι w = (w none, fun j ↦ w (some j)) := by rfl

/-- Evaluation of `(PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι).symm` at the
`none` coordinate. -/
@[simp, grind =] theorem optionPiCLE_symm_apply_none (p : ℂ × (ι → ℂ)) :
    (optionPiCLE ι).symm p none = p.1 := by rfl

/-- Coordinatewise formula for `(PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι).symm`.
-/
theorem optionPiCLE_symm_apply (p : ℂ × (ι → ℂ)) (o : Option ι) :
    (optionPiCLE ι).symm p o = Option.casesOn o p.1 p.2 := by cases o <;> rfl

/-- Evaluation of `(PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι).symm` at a
`some j` coordinate. -/
@[simp, grind =] theorem optionPiCLE_symm_apply_some (p : ℂ × (ι → ℂ)) (j : ι) :
    (optionPiCLE ι).symm p (some j) = p.2 j := by rfl

end BasicOptionPiCLE

variable {ι : Type*} [Fintype ι]

/-- Compatibility of `TauCeti.leviForm` with pullback along
`PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι`. -/
theorem leviForm_comp_optionPiCLE {φ : ℂ × (ι → ℂ) → ℝ} {w : Option ι → ℂ}
    (hφ : ContDiffAt ℝ 2 φ (optionPiCLE ι w)) (u v : Option ι → ℂ) :
    leviForm (φ ∘ optionPiCLE ι) w u v =
      leviForm φ (optionPiCLE ι w) (optionPiCLE ι u) (optionPiCLE ι v) := by
  rw [leviForm_comp_apply hφ ((optionPiCLE ι).contDiff (n := 2)).contDiffAt,
    (optionPiCLE ι).fderiv]; rfl

/-- Transfer of uniform Levi-form coercivity along
`PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι`. -/
theorem re_leviForm_comp_optionPiCLE_self_ge {φ : ℂ × (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) {c₀ : ℝ}
    (hlevi : ∀ p v : ℂ × (ι → ℂ), c₀ * (‖v.1‖ ^ 2 + ∑ j : ι, ‖v.2 j‖ ^ 2) ≤ (leviForm φ p v v).re)
    (w v : Option ι → ℂ) :
    c₀ * ∑ o : Option ι, ‖v o‖ ^ 2 ≤ (leviForm (φ ∘ optionPiCLE ι) w v v).re := by
  rw [Fintype.sum_option, leviForm_comp_optionPiCLE hφ.contDiffAt]
  exact hlevi (optionPiCLE ι w) (optionPiCLE ι v)

end OptionPiSplitting

section OptionPiMeasure

/-- Pushforward of `(volume : Measure ℂ).prod μ'` along
`(PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι).symm`. -/
noncomputable def optionPiHaarMeasure {ι : Type*} [MeasurableSpace (ι → ℂ)]
    (μ' : Measure (ι → ℂ)) : Measure (Option ι → ℂ) :=
  ((volume : Measure ℂ).prod μ').map (optionPiCLE ι).symm

/-- Defining formula for `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiHaarMeasure`. -/
theorem optionPiHaarMeasure_def {ι : Type*} [MeasurableSpace (ι → ℂ)] (μ' : Measure (ι → ℂ)) :
    optionPiHaarMeasure μ' = ((volume : Measure ℂ).prod μ').map (optionPiCLE ι).symm := by rfl

/-- `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiHaarMeasure μ'` is an additive Haar
measure when `μ'` is. -/
instance instIsAddHaarMeasureOptionPiHaarMeasure {ι : Type*} [Finite ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] (μ' : Measure (ι → ℂ)) [μ'.IsAddHaarMeasure] :
    (optionPiHaarMeasure μ').IsAddHaarMeasure :=
  (optionPiCLE ι).symm.isAddHaarMeasure_map ((volume : Measure ℂ).prod μ')

/-- Integrability against `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiHaarMeasure μ'` via
`(volume : Measure ℂ).prod μ'`. -/
theorem integrable_optionPiHaarMeasure_iff {ι E : Type*} [Countable ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] [NormedAddCommGroup E] (μ' : Measure (ι → ℂ))
    {h : (Option ι → ℂ) → E} : Integrable h (optionPiHaarMeasure μ') ↔
      Integrable (fun p : ℂ × (ι → ℂ) ↦ h ((optionPiCLE ι).symm p))
        ((volume : Measure ℂ).prod μ') :=
  (optionPiCLE ι).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff

/-- Bochner integral against `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiHaarMeasure μ'`
via `(volume : Measure ℂ).prod μ'`. -/
theorem integral_optionPiHaarMeasure {ι E : Type*} [Countable ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ' : Measure (ι → ℂ)) (h : (Option ι → ℂ) → E) : ∫ w, h w ∂optionPiHaarMeasure μ' =
      ∫ p : ℂ × (ι → ℂ), h ((optionPiCLE ι).symm p) ∂((volume : Measure ℂ).prod μ') :=
  (optionPiCLE ι).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map h

end OptionPiMeasure

/-! ### Hyperplane Extension Reduction from Weighted L² ∂̄-Solvability -/

section HyperplaneExtensionReduction

private lemma exists_planar_cutoff_profile {r : ℝ} (hr : 0 < r) :
    ∃ (χ : ℂ → ℝ) (η : ℂ → ℂ) (K : ℝ), 0 < K ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧ χ 0 = 1 ∧
      (∀ z₀, 0 ≤ χ z₀ ∧ χ z₀ ≤ 1) ∧ (∀ z₀, r ≤ ‖z₀‖ → χ z₀ = 0) ∧
      (∀ z₀, z₀ * η z₀ = conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z₀ 1) ∧
      ∀ z₀, ‖η z₀‖ ≤ if ‖z₀‖ < r then K else 0 := by
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := ℂ)
  have hr2 : 0 < r / 2 := half_pos hr
  have hr34 : r / 2 < 3 * r / 4 := by linarith
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_tsupp, hχ_grad, -⟩ := hcut 0 hr2.le hr34
  let M : ℝ := c / (3 * r / 4 - r / 2) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (div_nonneg hc0 (by linarith)) zero_lt_one
  let K : ℝ := 2 * M / r
  have hK : 0 < K := by positivity
  let dχ : ℂ → ℂ := fun z₀ ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z₀ 1
  have hdχ_smooth : ContDiff ℝ ∞ dχ := contDiff_iff_contDiffAt.mpr fun z₀ ↦
    (ofRealCLM.contDiff.comp hχ_smooth).contDiffAt.conjWirtingerDeriv_apply (by simp) 1
  have hdχ_le (z₀ : ℂ) : ‖dχ z₀‖ ≤ M := by
    have h1 := norm_conjWirtingerDeriv_apply_le (fun w : ℂ ↦ (χ w : ℂ)) z₀ 1
    rw [norm_one, mul_one] at h1
    have h2 : ‖fderiv ℝ χ z₀‖ = ‖gradient χ z₀‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    exact h1.trans ((norm_fderiv_ofReal_comp_le χ z₀).trans
      (h2.trans_le ((hχ_grad z₀).trans (le_add_of_nonneg_right zero_le_one))))
  have hχ_out {z₀ : ℂ} (hz₀ : 3 * r / 4 < ‖z₀‖) : χ z₀ = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      not_lt_of_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hχ_tsupp hm) hz₀
  have hdχ_small {z₀ : ℂ} (hz₀ : ‖z₀‖ < r / 2) : dχ z₀ = 0 := by
    have hev : (fun w : ℂ ↦ (χ w : ℂ)) =ᶠ[𝓝 z₀] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds z₀ (sub_pos.mpr hz₀)] with w hw
      have hw_le : ‖w‖ ≤ r / 2 := by
        linarith [show ‖w - z₀‖ < r / 2 - ‖z₀‖ by simpa [dist_eq_norm] using hw,
          norm_sub_norm_le w z₀]
      simp [hχ_one (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_le)]
    change conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z₀ 1 = 0
    rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero]; rfl
  have hdχ_large {z₀ : ℂ} (hz₀ : r ≤ ‖z₀‖) : dχ z₀ = 0 := by
    have hz34 : 3 * r / 4 < ‖z₀‖ := by linarith
    have hev : (fun w : ℂ ↦ (χ w : ℂ)) =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds z₀ (sub_pos.mpr hz34)] with w hw
      have htri : ‖z₀‖ - ‖w‖ ≤ ‖w - z₀‖ := norm_sub_rev w z₀ ▸ norm_sub_norm_le z₀ w
      have hw_gt : 3 * r / 4 < ‖w‖ := by
        linarith [show ‖w - z₀‖ < ‖z₀‖ - 3 * r / 4 by simpa [dist_eq_norm] using hw]
      simp [hχ_out hw_gt]
    change conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z₀ 1 = 0
    rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; rfl
  let η : ℂ → ℂ := fun z₀ ↦ z₀⁻¹ * dχ z₀
  have hη_smooth : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.mpr fun z₀ ↦ by
    by_cases hz : z₀ = 0
    · subst hz; refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr2] with w hw
      simp [η, hdχ_small (by simpa [dist_zero_right] using hw)]
    · exact (((contDiffAt_id (𝕜 := ℂ)).inv hz).restrict_scalars ℝ).mul hdχ_smooth.contDiffAt
  refine ⟨χ, η, K, hK, hχ_smooth, hη_smooth, hχ_one (by simp [hr2.le]),
    fun z₀ ↦ hχ_range (mem_range_self z₀), fun z₀ hz₀ ↦ hχ_out (by linarith), fun z₀ ↦ ?_,
    fun z₀ ↦ ?_⟩
  · by_cases hz : z₀ = 0
    · subst hz; simpa [η, dχ] using (hdχ_small (by simpa using hr2)).symm
    · change z₀ * (z₀⁻¹ * dχ z₀) = dχ z₀; rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · by_cases hlt : ‖z₀‖ < r
    · simp only [hlt, ↓reduceIte]; by_cases hsm : ‖z₀‖ < r / 2
      · simp [η, hdχ_small hsm, hK.le]
      · push Not at hsm; rw [norm_mul, norm_inv]
        exact (mul_le_mul (inv_anti₀ hr2 hsm) (hdχ_le z₀) (norm_nonneg _)
          (by positivity)).trans_eq (by simp only [K]; ring)
    · push Not at hlt; simp [hlt.not_gt, η, hdχ_large hlt]

private lemma conjWirtingerDeriv_prod_optionPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℂ → ℂ} {b : (ι → ℂ) → ℂ} (ha : Differentiable ℝ a) (hb : Differentiable ℂ b)
    (w : Option ι → ℂ) :
    conjWirtingerDeriv (fun y : Option ι → ℂ ↦ a (y none) * b (fun j ↦ y (some j))) w
        (Pi.single none 1) = conjWirtingerDeriv a (w none) 1 * b (fun j ↦ w (some j)) ∧
      ∀ j : ι, conjWirtingerDeriv (fun y : Option ι → ℂ ↦ a (y none) * b (fun j ↦ y (some j))) w
        (Pi.single (some j) 1) = 0 := by
  let p0 : (Option ι → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option ι ↦ ℂ) none
  let p' : (Option ι → ℂ) →L[ℂ] (ι → ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ (ι → ℂ)).comp (optionPiCLE ι).toContinuousLinearMap
  have hb_zero := ((hb (p' w)).comp w p'.differentiableAt).conjWirtingerDeriv_eq_zero
  have ha_fderiv : fderiv ℝ (a ∘ p0) w = (fderiv ℝ a (w none)).comp (p0.restrictScalars ℝ) := by
    have h1 := ((ha (p0 w)).hasFDerivAt.comp w
      (p0.differentiableAt.restrictScalars ℝ).hasFDerivAt).fderiv
    rw [p0.differentiableAt.fderiv_restrictScalars ℝ, p0.fderiv] at h1; exact h1
  have hleib := conjWirtingerDeriv_fun_mul (x := w)
    ((ha (p0 w)).comp w (p0.differentiableAt.restrictScalars ℝ))
    (((hb (p' w)).comp w p'.differentiableAt).restrictScalars ℝ)
  rw [show (fun y : Option ι → ℂ ↦ a (y none) * b (fun j ↦ y (some j))) =
    fun y ↦ (a ∘ p0) y * (b ∘ p') y from rfl]
  refine ⟨?_, fun j ↦ ?_⟩
  · have h1 := congrArg (fun L ↦ L (Pi.single none 1)) hleib
    simp only [hb_zero, smul_zero, zero_add, smul_apply, smul_eq_mul] at h1
    rw [h1, conjWirtingerDeriv_apply (a ∘ p0), conjWirtingerDeriv_apply a, ha_fderiv]
    have hp0_1 : p0 (Pi.single none 1) = 1 := by simp [p0]
    have hp0_I : p0 (I • Pi.single none 1) = I • (1 : ℂ) := by rw [p0.map_smul, hp0_1]
    rw [show (b ∘ p') w = b (fun j ↦ w (some j)) from rfl]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      hp0_1, hp0_I, smul_eq_mul]; ring
  · have h1 := congrArg (fun L ↦ L (Pi.single (some j) 1)) hleib
    simp only [hb_zero, smul_zero, zero_add, smul_apply, smul_eq_mul] at h1
    rw [h1, conjWirtingerDeriv_apply (a ∘ p0), ha_fderiv]
    have hp0_0 : p0 (Pi.single (some j) 1) = 0 := by simp [p0]
    simp [hp0_0, show p0 (I • Pi.single (some j) 1) = 0 by rw [p0.map_smul, hp0_0, smul_zero]]

private lemma differentiable_extension_candidate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : ℂ → ℝ} {η : ℂ → ℂ} (hχ_smooth : ContDiff ℝ ∞ χ)
    (hη_eq : ∀ z₀, z₀ * η z₀ = conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z₀ 1)
    {g : (ι → ℂ) → ℂ} (hg : Differentiable ℂ g) {u : (Option ι → ℂ) → ℂ}
    (hu_smooth : ContDiff ℝ ∞ u)
    (hu_dbar : ∀ w (o : Option ι), conjWirtingerDeriv u w (Pi.single o 1) =
      match o with | none => η (w none) * g (fun j ↦ w (some j)) | some _ => 0) :
    Differentiable ℂ (fun p : ℂ × (ι → ℂ) ↦
      (χ p.1 : ℂ) * g p.2 - p.1 * u ((optionPiCLE ι).symm p)) := by
  let F_opt : (Option ι → ℂ) → ℂ := fun w ↦
    (χ (w none) : ℂ) * g (fun j ↦ w (some j)) - w none * u w
  have hg_smooth := (hg.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  have hχg_smooth : ContDiff ℝ ∞ (fun y : Option ι → ℂ ↦
      (χ (y none) : ℂ) * g (fun j ↦ y (some j))) :=
    ((ofRealCLM.contDiff.comp hχ_smooth).comp
      (contDiff_apply ℝ (fun _ : Option ι ↦ ℂ) none)).mul
      (hg_smooth.comp (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Option ι ↦ ℂ) (some j)))
  refine Differentiable.comp (g := F_opt) (fun w ↦ ?_) (optionPiCLE ι).symm.differentiable
  have hχg_R := (hχg_smooth.differentiable (by simp)) w
  let p0 : (Option ι → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option ι ↦ ℂ) none
  have hp0_C : DifferentiableAt ℂ p0 w := p0.differentiableAt
  have hu_R : DifferentiableAt ℝ u w := (hu_smooth.differentiable (by simp)) w
  have hwu_R : DifferentiableAt ℝ (fun y : Option ι → ℂ ↦ y none * u y) w :=
    DifferentiableAt.mul (hp0_C.restrictScalars ℝ) hu_R
  have hF_R : DifferentiableAt ℝ F_opt w := hχg_R.sub hwu_R
  rw [differentiableAt_iff_conjWirtingerDeriv_eq_zero hF_R]; ext v
  rw [show v = ∑ o : Option ι, v o • Pi.single o (1 : ℂ) by
    ext o; rw [Finset.sum_apply, Finset.sum_eq_single o
      (fun o' _ ho' ↦ by simp [Pi.single_eq_of_ne (Ne.symm ho')])
      (fun ho ↦ absurd (Finset.mem_univ o) ho)]; simp, _root_.map_sum]
  simp only [zero_apply]; refine sum_eq_zero fun o _ ↦ ?_
  rw [ContinuousLinearMap.map_smulₛₗ]
  suffices conjWirtingerDeriv F_opt w (Pi.single o 1) = 0 by rw [this, smul_zero]
  have hsub_o := congrArg (fun L ↦ L (Pi.single o 1)) (conjWirtingerDeriv_sub hχg_R hwu_R)
  change conjWirtingerDeriv F_opt w (Pi.single o 1) = _ at hsub_o; rw [hsub_o, sub_apply]
  have hmul_o := congrArg (fun L ↦ L (Pi.single o 1))
    (conjWirtingerDeriv_fun_mul (hp0_C.restrictScalars ℝ) hu_R)
  simp only [p0, ContinuousLinearMap.proj_apply, hp0_C.conjWirtingerDeriv_eq_zero,
    smul_zero, add_zero, smul_apply, smul_eq_mul] at hmul_o
  rw [hmul_o, hu_dbar w o]
  have hχ_diff : Differentiable ℝ (fun w₀ : ℂ ↦ (χ w₀ : ℂ)) :=
    (ofRealCLM.contDiff.comp hχ_smooth).differentiable (by simp)
  have hχ_prod := conjWirtingerDeriv_prod_optionPi hχ_diff hg w
  cases o <;> simp [hχ_prod.1, hχ_prod.2, ← mul_assoc, hη_eq (w none)]

/-- **Ohsawa–Takegoshi / Berndtsson hyperplane extension reduction from weighted `L²`
`∂̄`-solvability.** Reduces weighted `L²` holomorphic extension of an entire function
`g : (ι → ℂ) → ℂ` from the complex hyperplane `{0} × (ι → ℂ)` to `ℂ × (ι → ℂ)` to a global smooth
weighted `L²` `∂̄`-solver on `Option ι → ℂ` with respect to `optionPiHaarMeasure μ'` (discharged
unconditionally in `PaperLib.Analysis.SeveralComplexVariablesDbar.HormanderL2`). Specifically, for
every `c₀ > 0` and `r > 0` there exists `C > 0` (depending only on `r` and `c₀`) such that for
every `C²` weight `φ : ℂ × (ι → ℂ) → ℝ` with
`(TauCeti.leviForm φ p v v).re ≥ c₀ * (‖v.1‖² + ∑ j, ‖v.2 j‖²)` and every entire `g` integrable on
`B(0, r) × ℂ^ι`, there exists an entire `F : ℂ × (ι → ℂ) → ℂ` satisfying `F (0, z') = g z'` and
`∫ ‖F p‖² / (1 + ‖p.1‖²) * e^{-φ p} ≤ C * ∫_{B(0, r) × ℂ^ι} ‖g p.2‖² e^{-φ p}`. -/
theorem exists_differentiable_hyperplane_extension_of_dbar_solver
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ' : Measure (ι → ℂ)}
    (hsolver : ∀ {φ_opt : (Option ι → ℂ) → ℝ} {c : ℝ}, ContDiff ℝ 2 φ_opt → 0 < c →
      (∀ w v : Option ι → ℂ, c * ∑ o : Option ι, ‖v o‖ ^ 2 ≤ (leviForm φ_opt w v v).re) →
      ∀ α : Option ι → (Option ι → ℂ) → ℂ, (∀ o, ContDiff ℝ ∞ (α o)) → IsDelBarClosedOn α Set.univ →
        (∀ o, Integrable (fun w ↦ ‖α o w‖ ^ 2 * Real.exp (-φ_opt w)) (optionPiHaarMeasure μ')) →
        ∃ u : (Option ι → ℂ) → ℂ, ContDiff ℝ ∞ u ∧
          (∀ w (o : Option ι), conjWirtingerDeriv u w (Pi.single o 1) = α o w) ∧
          Integrable (fun w ↦ ‖u w‖ ^ 2 * Real.exp (-φ_opt w)) (optionPiHaarMeasure μ') ∧
          ∫ w, ‖u w‖ ^ 2 * Real.exp (-φ_opt w) ∂optionPiHaarMeasure μ' ≤
            c⁻¹ * ∑ o : Option ι,
              ∫ w, ‖α o w‖ ^ 2 * Real.exp (-φ_opt w) ∂optionPiHaarMeasure μ')
    {c₀ : ℝ} (hc₀ : 0 < c₀) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℂ × (ι → ℂ) → ℝ}, ContDiff ℝ 2 φ →
      (∀ p v : ℂ × (ι → ℂ), c₀ * (‖v.1‖ ^ 2 + ∑ j : ι, ‖v.2 j‖ ^ 2) ≤ (leviForm φ p v v).re) →
      ∀ {g : (ι → ℂ) → ℂ}, Differentiable ℂ g →
        IntegrableOn (fun p : ℂ × (ι → ℂ) ↦ ‖g p.2‖ ^ 2 * Real.exp (-φ p))
          (Metric.ball (0 : ℂ) r ×ˢ Set.univ) ((volume : Measure ℂ).prod μ') →
        ∃ F : ℂ × (ι → ℂ) → ℂ, Differentiable ℂ F ∧ (∀ z' : ι → ℂ, F (0, z') = g z') ∧
          Integrable (fun p : ℂ × (ι → ℂ) ↦ ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p))
            ((volume : Measure ℂ).prod μ') ∧
          ∫ p : ℂ × (ι → ℂ), ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p)
              ∂((volume : Measure ℂ).prod μ') ≤ C * ∫ p in Metric.ball (0 : ℂ) r ×ˢ Set.univ,
              ‖g p.2‖ ^ 2 * Real.exp (-φ p) ∂((volume : Measure ℂ).prod μ') := by
  obtain ⟨χ, η, K, hK, hχ_smooth, hη_smooth, hχ0, hχ_bdd, hχ_out, hη_eq, hη_le⟩ :=
    exists_planar_cutoff_profile hr
  refine ⟨2 + 2 * K ^ 2 / c₀, by positivity, fun {φ} hφ hlevi {g} hg hg_int ↦ ?_⟩
  let B : Set (ℂ × (ι → ℂ)) := Metric.ball (0 : ℂ) r ×ˢ Set.univ
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  let G_ball : ℂ × (ι → ℂ) → ℝ := B.indicator (fun p ↦ ‖g p.2‖ ^ 2 * Real.exp (-φ p))
  have hG_ball_int := (integrable_indicator_iff hB_meas).mpr hg_int
  have hg_smooth := (hg.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  let α : Option ι → (Option ι → ℂ) → ℂ := fun o w ↦
    match o with | none => η (w none) * g (fun j ↦ w (some j)) | some _ => 0
  have hα_smooth (o : Option ι) : ContDiff ℝ ∞ (α o) := by
    cases o with
    | none =>
      exact (hη_smooth.comp (contDiff_apply ℝ (fun _ : Option ι ↦ ℂ) none)).mul
        (hg_smooth.comp (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Option ι ↦ ℂ) (some j)))
    | some _ => exact contDiff_const
  have hα_closed : IsDelBarClosedOn α Set.univ := isDelBarClosedOn_iff.mpr fun w _ o₁ o₂ ↦ by
    have h0 (v : Option ι → ℂ) : conjWirtingerDeriv (fun _ : Option ι → ℂ ↦ (0 : ℂ)) w v = 0 := by
      rw [(differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; rfl
    have hprod := (conjWirtingerDeriv_prod_optionPi (hη_smooth.differentiable (by simp)) hg w).2
    cases o₁ <;> cases o₂ <;> simp only [α, h0, hprod]
  have hα_pw (p : ℂ × (ι → ℂ)) :
      ‖α none ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p) ≤ K ^ 2 * G_ball p := by
    simp only [α, optionPiCLE_symm_apply_none, optionPiCLE_symm_apply_some, norm_mul, mul_pow]
    by_cases hp : ‖p.1‖ < r
    · have hpB : p ∈ B := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hp, mem_univ _⟩
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (by simpa [hp] using hη_le p.1) 2
      rw [show G_ball p = ‖g p.2‖ ^ 2 * Real.exp (-φ p) from indicator_of_mem hpB _]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
        (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _)
    · have hpB : p ∉ B := fun hm ↦ hp (by simpa [Metric.mem_ball, dist_zero_right] using hm.1)
      have hη0 : ‖η p.1‖ = 0 := le_antisymm (by simpa [hp] using hη_le p.1) (norm_nonneg _)
      simp [hη0, G_ball, indicator_of_notMem hpB]
  have hα_int (o : Option ι) : Integrable
      (fun w ↦ ‖α o w‖ ^ 2 * Real.exp (-φ (optionPiCLE ι w))) (optionPiHaarMeasure μ') := by
    rw [integrable_optionPiHaarMeasure_iff]
    cases o with
    | none =>
      refine (hG_ball_int.const_mul (K ^ 2)).mono'
        ((((hα_smooth none).continuous.comp (optionPiCLE ι).symm.continuous).norm.pow 2).mul
          (Real.continuous_exp.comp hφ.continuous.neg)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]; exact hα_pw p
    | some _ => simp [α]
  obtain ⟨u, hu_smooth, hu_dbar, hu_int_opt, hu_est_opt⟩ :=
    hsolver (hφ.comp ((optionPiCLE ι).contDiff (n := 2).restrict_scalars ℝ)) hc₀
      (re_leviForm_comp_optionPiCLE_self_ge hφ hlevi) α hα_smooth hα_closed hα_int
  let F : ℂ × (ι → ℂ) → ℂ := fun p ↦ (χ p.1 : ℂ) * g p.2 - p.1 * u ((optionPiCLE ι).symm p)
  have hF_diff := differentiable_extension_candidate hχ_smooth hη_eq hg hu_smooth hu_dbar
  have hu_int : Integrable (fun p : ℂ × (ι → ℂ) ↦
      ‖u ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p)) ((volume : Measure ℂ).prod μ') := by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using
      (integrable_optionPiHaarMeasure_iff μ').mp hu_int_opt
  have hu_est : ∫ p : ℂ × (ι → ℂ), ‖u ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p)
      ∂((volume : Measure ℂ).prod μ') ≤
      c₀⁻¹ * K ^ 2 * ∫ p, G_ball p ∂((volume : Measure ℂ).prod μ') := by
    rw [show ∫ w, ‖u w‖ ^ 2 * Real.exp (-(φ ∘ optionPiCLE ι) w) ∂optionPiHaarMeasure μ' =
        ∫ p, ‖u ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p) ∂((volume : Measure ℂ).prod μ') by
      rw [integral_optionPiHaarMeasure]; simp [ContinuousLinearEquiv.apply_symm_apply],
      show (∑ o : Option ι, ∫ w, ‖α o w‖ ^ 2 * Real.exp (-(φ ∘ optionPiCLE ι) w)
          ∂optionPiHaarMeasure μ') = ∫ p, ‖α none ((optionPiCLE ι).symm p)‖ ^ 2 *
          Real.exp (-φ p) ∂((volume : Measure ℂ).prod μ') by
        rw [Fintype.sum_option, show ∑ j : ι, ∫ w, ‖α (some j) w‖ ^ 2 *
          Real.exp (-(φ ∘ optionPiCLE ι) w) ∂optionPiHaarMeasure μ' = 0 by simp [α],
          add_zero, integral_optionPiHaarMeasure]; simp [ContinuousLinearEquiv.apply_symm_apply]]
      at hu_est_opt
    have hnone_int : Integrable (fun p : ℂ × (ι → ℂ) ↦
        ‖α none ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p))
        ((volume : Measure ℂ).prod μ') := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (integrable_optionPiHaarMeasure_iff μ').mp (hα_int none)
    have hmono := integral_mono hnone_int (hG_ball_int.const_mul (K ^ 2)) hα_pw
    rw [integral_const_mul] at hmono; exact hu_est_opt.trans
      ((mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hc₀.le)).trans_eq (mul_assoc _ _ _).symm)
  have hF_pw (p : ℂ × (ι → ℂ)) : ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p) ≤
      2 * G_ball p + 2 * (‖u ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p)) := by
    have hden_pos : 0 < 1 + ‖p.1‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    have hF_norm : ‖F p‖ ^ 2 ≤
        2 * ‖(χ p.1 : ℂ) * g p.2‖ ^ 2 + 2 * (‖p.1‖ ^ 2 * ‖u ((optionPiCLE ι).symm p)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖(χ p.1 : ℂ) * g p.2‖ - ‖p.1 * u ((optionPiCLE ι).symm p)‖),
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((χ p.1 : ℂ) * g p.2)
          (p.1 * u ((optionPiCLE ι).symm p))) 2, show ‖p.1 * u ((optionPiCLE ι).symm p)‖ ^ 2 =
          ‖p.1‖ ^ 2 * ‖u ((optionPiCLE ι).symm p)‖ ^ 2 by rw [norm_mul, mul_pow]]
    have hχg_bound : ‖(χ p.1 : ℂ) * g p.2‖ ^ 2 * Real.exp (-φ p) ≤ G_ball p := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bdd p.1).1, mul_pow]
      by_cases hp : ‖p.1‖ < r
      · have hpB : p ∈ B := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hp, mem_univ _⟩
        rw [show G_ball p = ‖g p.2‖ ^ 2 * Real.exp (-φ p) from indicator_of_mem hpB _]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by nlinarith [(hχ_bdd p.1).1, (hχ_bdd p.1).2] : χ p.1 ^ 2 ≤ 1) (sq_nonneg _))
          (Real.exp_nonneg _)).trans_eq (by ring)
      · push Not at hp
        have hpB : p ∉ B := fun hm ↦
          not_lt_of_ge hp (by simpa [Metric.mem_ball, dist_zero_right] using hm.1)
        simp [hχ_out p.1 hp, G_ball, indicator_of_notMem hpB]
    have hdiv1 : (2 * ‖(χ p.1 : ℂ) * g p.2‖ ^ 2 +
        2 * (‖p.1‖ ^ 2 * ‖u ((optionPiCLE ι).symm p)‖ ^ 2)) / (1 + ‖p.1‖ ^ 2) ≤
        2 * ‖(χ p.1 : ℂ) * g p.2‖ ^ 2 + 2 * ‖u ((optionPiCLE ι).symm p)‖ ^ 2 := by
      rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg ‖(χ p.1 : ℂ) * g p.2‖, sq_nonneg ‖p.1‖,
        sq_nonneg ‖u ((optionPiCLE ι).symm p)‖,
        mul_nonneg (sq_nonneg ‖(χ p.1 : ℂ) * g p.2‖) (sq_nonneg ‖p.1‖)]
    exact (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hF_norm hden_pos.le).trans
      hdiv1) (Real.exp_nonneg _)).trans (by linarith)
  have hdom_F : Integrable (fun p : ℂ × (ι → ℂ) ↦
      2 * G_ball p + 2 * (‖u ((optionPiCLE ι).symm p)‖ ^ 2 * Real.exp (-φ p)))
      ((volume : Measure ℂ).prod μ') := (hG_ball_int.const_mul 2).add (hu_int.const_mul 2)
  have hF_int : Integrable (fun p : ℂ × (ι → ℂ) ↦
      ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p)) ((volume : Measure ℂ).prod μ') := by
    refine hdom_F.mono' (((hF_diff.continuous.norm.pow 2).div
      (continuous_const.add (continuous_fst.norm.pow 2))
      (fun p ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.1‖)).ne')).mul
      (Real.continuous_exp.comp hφ.continuous.neg)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).le) (Real.exp_nonneg _))]
    exact hF_pw p
  have hmono_F := integral_mono hF_int hdom_F hF_pw
  rw [integral_add (hG_ball_int.const_mul 2) (hu_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono_F
  refine ⟨F, hF_diff, fun z' ↦ by simp [F, hχ0], hF_int,
    (by linarith : ∫ p, ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p)
      ∂((volume : Measure ℂ).prod μ') ≤ 2 * ∫ p, G_ball p ∂((volume : Measure ℂ).prod μ') +
        2 * (c₀⁻¹ * K ^ 2 * ∫ p, G_ball p ∂((volume : Measure ℂ).prod μ'))).trans_eq ?_⟩
  rw [integral_indicator hB_meas, div_eq_mul_inv]; ring

end HyperplaneExtensionReduction

end PaperLib.Analysis.SeveralComplexVariablesDbar
