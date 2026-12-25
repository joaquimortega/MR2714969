module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DomainMollifier
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexExhaustion

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Hörmander's Weighted `L²` `∂̄`-Existence on Smoothly Exhausted Domains

Proves Hörmander's weighted `L²` existence theorem with `(1 + ε)`-sharp constant on open sets
`D ⊆ ι → ℂ` admitting a nonnegative `C^∞` strictly plurisubharmonic exhaustion `η`, via the
three-weight convex-ramp exhaustion method (`φ₁ = φ + ρ₁`, `φ₂ = φ₁ + ψ`, `φ₃ = φ₁ + 2 ψ`)
and Riesz representation in `L²(D, e^{-φ₁} dμ)`.

## Main declarations

* `Complex.exists_hasWeakDelBarOn_exhausted_domain`: weighted `L²` `∂̄`-solvability with
  `(1 + ε)`-sharp constant on any open domain `D` admitting a nonnegative `C^∞` strictly
  plurisubharmonic exhaustion `η`, with an auxiliary weight `ρ ≥ 0` vanishing on `{η ≤ M₀}`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

/-! ### Local Helpers for Three-Weight Coercivity and Riesz Representation -/

section ExhaustionHelpers

private def c2CompactOneFormsOn (ι : Type*) [Fintype ι] (D : Set (ι → ℂ)) :
    Submodule ℂ (ι → (ι → ℂ) → ℂ) where
  carrier := {ψ | ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ D}
  zero_mem' := fun _ ↦ ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun h₁ h₂ j ↦ ⟨(h₁ j).1.add (h₂ j).1, (h₁ j).2.1.add (h₂ j).2.1,
    (tsupport_add _ _).trans (union_subset (h₁ j).2.2 (h₂ j).2.2)⟩
  smul_mem' := fun c ψ h j ↦ ⟨(h j).1.const_smul c,
    HasCompactSupport.smul_left (R := ℂ) (M := ℂ) (f' := ψ j) (h j).2.1,
    (tsupport_smul_subset_right (fun _ ↦ c) (ψ j)).trans (h j).2.2⟩

variable {ι : Type*} [Fintype ι]

private lemma real_young_sq {δ a b : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  suffices 0 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 by linarith
  rw [show (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 =
    δ⁻¹ * (δ * a - b) ^ 2 by field_simp [hδ.ne']; ring]
  positivity

private lemma norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] {δ : ℝ} (hδ : 0 < δ)
    (u v : E) : ‖u + v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans (real_young_sq hδ)

private lemma norm_sub_sq_le_young {E : Type*} [SeminormedAddCommGroup E] {δ : ℝ} (hδ : 0 < δ)
    (u v : E) : ‖u - v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_young hδ u (-v)

private lemma norm_sum_mul_sq_le (a b : ι → ℂ) :
    ‖∑ j : ι, a j * b j‖ ^ 2 ≤ (∑ j : ι, ‖a j‖ ^ 2) * (∑ j : ι, ‖b j‖ ^ 2) := by
  have h1 : ‖∑ j : ι, a j * b j‖ ≤ ∑ j : ι, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : ι ↦ ‖a j‖) (fun j : ι ↦ ‖b j‖)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  simpa only [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using h3

private lemma norm_sum_sq_le_card (a : ι → ℂ) :
    ‖∑ j : ι, a j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, ‖a j‖ ^ 2 := by
  simpa using norm_sum_mul_sq_le (fun _ : ι ↦ (1 : ℂ)) a

private lemma norm_dbar_and_wderiv_ofReal_le [DecidableEq ι] {χ : (ι → ℂ) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (j : ι) (z : ι → ℂ) :
    ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1)‖ ≤ ‖fderiv ℝ χ z‖ ∧
      ‖wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1)‖ ≤ ‖fderiv ℝ χ z‖ := by
  have hfd : ‖fderiv ℝ (fun t ↦ (χ t : ℂ)) z‖ ≤ ‖fderiv ℝ χ z‖ := by
    have hc : HasFDerivAt (fun t ↦ (χ t : ℂ)) (ofRealCLM.comp (fderiv ℝ χ z)) z :=
      ofRealCLM.hasFDerivAt.comp z (hχ.differentiable one_ne_zero z).hasFDerivAt
    rw [hc.fderiv]
    exact opNorm_le_bound _ (norm_nonneg _) fun v ↦ by simpa using (fderiv ℝ χ z).le_opNorm v
  have hej : ‖(Pi.single j (1 : ℂ) : ι → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun r ↦ by by_cases hr : r = j <;> simp [hr]
  exact ⟨(norm_conjWirtingerDeriv_apply_le _ _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hej).trans hfd),
    (norm_wirtingerDeriv_apply_le _ _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hej).trans hfd)⟩

private lemma continuousOn_wirtingerDeriv_of_contDiffOn {D : Set (ι → ℂ)} (hD : IsOpen D)
    {u : (ι → ℂ) → ℂ} (hu : ContDiffOn ℝ 2 u D) (v : ι → ℂ) :
    ContinuousOn (fun z ↦ wirtingerDeriv u z v) D := by
  have hfd : ContinuousOn (fderiv ℝ u) D :=
    (hu.fderiv_of_isOpen hD (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z v) D := hfd.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun z ↦ fderiv ℝ u z (Complex.I • v)) D :=
    hfd.clm_apply continuousOn_const
  exact ((h1.sub (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹).congr fun z _ ↦ by
    simp [wirtingerDeriv_apply]

private lemma continuousOn_hasCompactSupport_weightedDelBarAdjOne_on [DecidableEq ι]
    {D : Set (ι → ℂ)} (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D)
    {ψ : ι → (ι → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ D) :
    ContinuousOn (weightedDelBarAdjOne φ ψ) D ∧
      HasCompactSupport (weightedDelBarAdjOne φ ψ) ∧
      tsupport (weightedDelBarAdjOne φ ψ) ⊆ D := by
  have hcont : ContinuousOn (weightedDelBarAdjOne φ ψ) D := by
    have hterm (j : ι) : ContinuousOn (fun z ↦ twistedWirtingerDeriv φ j (ψ j) z) D :=
      ((continuousOn_wirtingerDeriv_of_contDiffOn hD (hψ j).1.contDiffOn (Pi.single j 1)).sub
        ((continuousOn_wirtingerDeriv_of_contDiffOn hD
          (ofRealCLM.contDiff.comp_contDiffOn hφ) (Pi.single j 1)).mul
          (hψ j).1.continuous.continuousOn)).congr fun z _ ↦ by
        simp [twistedWirtingerDeriv_def, Function.comp_def, ofRealCLM_apply]
    have hsum : ContinuousOn (fun z ↦ -∑ j : ι, twistedWirtingerDeriv φ j (ψ j) z) D :=
      (continuousOn_finsetSum Finset.univ fun j _ ↦ hterm j).neg
    exact hsum.congr fun z _ ↦ by simp [weightedDelBarAdjOne_def]
  let Kψ : Set (ι → ℂ) := ⋃ j : ι, tsupport (ψ j)
  have hKψ_cpt : IsCompact Kψ := isCompact_iUnion fun j ↦ (hψ j).2.1
  have hKψ_sub : Kψ ⊆ D := iUnion_subset fun j ↦ (hψ j).2.2
  have hts : tsupport (weightedDelBarAdjOne φ ψ) ⊆ Kψ :=
    closure_minimal (fun z hz ↦ by_contra fun hnot ↦ hz (by
      rw [weightedDelBarAdjOne_def, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : z ∉ tsupport (ψ j) := fun hm ↦ hnot (mem_iUnion.2 ⟨j, hm⟩)
      have hev := notMem_tsupport_iff_eventuallyEq.1 hj
      rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds, wirtingerDeriv_apply]
      simp)) hKψ_cpt.isClosed
  exact ⟨hcont, HasCompactSupport.of_support_subset_isCompact hKψ_cpt
    ((subset_tsupport _).trans hts), hts.trans hKψ_sub⟩

private lemma contDiff_indicator_exp_mul {D : Set (ι → ℂ)} (hD : IsOpen D)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D) {w : (ι → ℂ) → ℂ} (hw : ContDiff ℝ 2 w)
    (hwc : HasCompactSupport w) (hwD : tsupport w ⊆ D) :
    ContDiff ℝ 2 (D.indicator fun t ↦ (Real.exp (φ t) : ℂ) * w t) ∧
      HasCompactSupport (D.indicator fun t ↦ (Real.exp (φ t) : ℂ) * w t) ∧
      tsupport (D.indicator fun t ↦ (Real.exp (φ t) : ℂ) * w t) ⊆ tsupport w := by
  let h : (ι → ℂ) → ℂ := D.indicator fun t ↦ (Real.exp (φ t) : ℂ) * w t
  have hts : tsupport h ⊆ tsupport w :=
    closure_minimal (fun z hz ↦ by_contra fun hnot ↦ hz (by
      have hw0 : w z = 0 := image_eq_zero_of_notMem_tsupport hnot
      by_cases hzD : z ∈ D
      · simp [h, indicator_of_mem hzD, hw0]
      · simp [h, indicator_of_notMem hzD])) (isClosed_tsupport w)
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hwc ((subset_tsupport h).trans hts), hts⟩
  by_cases hz : z ∈ D
  · have hev : h =ᶠ[𝓝 z] fun t ↦ (Real.exp (φ t) : ℂ) * w t :=
      Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
    exact ((ofRealCLM.contDiff.contDiffAt.comp z
      (Real.contDiff_exp.contDiffAt.comp z (hφ.contDiffAt (hD.mem_nhds hz)))).mul
      hw.contDiffAt).congr_of_eventuallyEq hev
  · have hnot : z ∉ tsupport h := fun hm ↦ hz (hwD (hts hm))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hnot)

private lemma weightedDelBarAdjOne_single_exp_mul_conj_on [DecidableEq ι] {D : Set (ι → ℂ)}
    (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D) {η : (ι → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (j₀ : ι) {z : ι → ℂ} (hz : z ∈ D) :
    conj (weightedDelBarAdjOne φ
      (fun j y ↦ if j = j₀ then D.indicator (fun t ↦ (Real.exp (φ t) : ℂ) * conj (η t)) y else 0)
        z) * Real.exp (-φ z) = -conjWirtingerDeriv η z (Pi.single j₀ 1) := by
  let h : (ι → ℂ) → ℂ := D.indicator fun t ↦ (Real.exp (φ t) : ℂ) * conj (η t)
  have hev : h =ᶠ[𝓝 z] fun t ↦ (Real.exp (φ t) : ℂ) * conj (η t) :=
    Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
  rw [weightedDelBarAdjOne_def, map_neg, neg_mul, neg_inj]
  have hsum : ∑ j : ι, twistedWirtingerDeriv φ j (fun y ↦ if j = j₀ then h y else 0) z =
      twistedWirtingerDeriv φ j₀ (fun t ↦ (Real.exp (φ t) : ℂ) * conj (η t)) z := by
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
      (fun h0 ↦ absurd (Finset.mem_univ j₀) h0)).trans ?_
    · simp only [hj, ↓reduceIte]
      exact twistedWirtingerDeriv_zero_right φ j z
    · simp only [↓reduceIte, twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds]
  rw [hsum]
  have hφd : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
  have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ) (w := fun y ↦ conj (η y))
    hφd.neg ((conjCLE.contDiff.comp hη).differentiable (by simp) z) j₀
  simp only [Pi.neg_apply, neg_neg] at htw
  have hd_negφ : wirtingerDeriv (fun t ↦ ((-φ t : ℝ) : ℂ)) z (Pi.single j₀ 1) =
      -wirtingerDeriv (fun t ↦ (φ t : ℂ)) z (Pi.single j₀ 1) := by
    rw [show (fun t ↦ ((-φ t : ℝ) : ℂ)) = -(fun t ↦ (φ t : ℂ)) by ext; simp,
      wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
    simp only [neg_apply, smul_eq_mul]; ring
  have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have hmul : (Real.exp (φ z) : ℂ) * ((Real.exp (-φ z) : ℂ) *
        wirtingerDeriv (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z (Pi.single j₀ 1)) =
      (Real.exp (φ z) : ℂ) * twistedWirtingerDeriv (-φ) j₀ (fun y ↦ conj (η y)) z :=
    congrArg ((Real.exp (φ z) : ℂ) * ·) htw
  rw [← mul_assoc, hexp, one_mul, twistedWirtingerDeriv_def] at hmul
  dsimp only [Pi.neg_apply] at hmul
  rw [hd_negφ] at hmul
  have hdiff : twistedWirtingerDeriv φ j₀ (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z =
      (Real.exp (φ z) : ℂ) * wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j₀ 1) := by
    rw [twistedWirtingerDeriv_def, hmul]; ring
  have hw_conj : wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j₀ 1) =
      conj (conjWirtingerDeriv η z (Pi.single j₀ 1)) := by
    have hc : HasFDerivAt (fun y ↦ conj (η y)) _ z :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hη.differentiable (by simp) z).hasFDerivAt
    apply Complex.ext <;>
      simp [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hc.fderiv] <;> ring
  rw [hdiff, hw_conj, map_mul, conj_ofReal, conj_conj]
  linear_combination conjWirtingerDeriv η z (Pi.single j₀ 1) * hexp

private lemma conj_conjWirtingerDeriv_ofReal_eq_wirtingerDeriv {ψ : (ι → ℂ) → ℝ} {z v : ι → ℂ}
    (hψ : DifferentiableAt ℝ ψ z) :
    conj (conjWirtingerDeriv (fun t ↦ (ψ t : ℂ)) z v) =
      wirtingerDeriv (fun t ↦ (ψ t : ℂ)) z v := by
  have hfd : HasFDerivAt (fun t ↦ (ψ t : ℂ)) (ofRealCLM.comp (fderiv ℝ ψ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hψ.hasFDerivAt
  apply Complex.ext <;>
    simp [conjWirtingerDeriv_apply, wirtingerDeriv_apply, hfd.fderiv]

omit [Fintype ι] in
private lemma integrableOn_mul_of_locallyIntegrableOn_tsupport_subset [Finite ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} {D : Set (ι → ℂ)}
    (hD : IsOpen D) {a p : (ι → ℂ) → ℂ} (hp : LocallyIntegrableOn p D μ) (ha : ContinuousOn a D)
    (hac : HasCompactSupport a) (haD : tsupport a ⊆ D) :
    IntegrableOn (fun z ↦ a z * p z) D μ := by
  have hK_cpt : IsCompact (tsupport a) := hac
  have hloc := (hp.mono_set haD).integrableOn_isCompact hK_cpt
  obtain ⟨Ma, hMa⟩ := hK_cpt.exists_bound_of_continuousOn (ha.mono haD)
  have hmeas : AEStronglyMeasurable (fun z ↦ a z * p z) (μ.restrict D) :=
    (ha.aestronglyMeasurable hD.measurableSet).mul hp.aestronglyMeasurable
  have hdom : IntegrableOn (fun z ↦ (tsupport a).indicator (fun y ↦ max 0 Ma * ‖p y‖) z) D μ :=
    (integrable_indicator_iff hK_cpt.measurableSet).2 (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset haD]
      exact hloc.norm.const_mul (max 0 Ma))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hD.measurableSet] with z _
  by_cases hzK : z ∈ tsupport a
  · rw [indicator_of_mem hzK, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMa z hzK).trans (le_max_right _ _)) (norm_nonneg _)
  · rw [indicator_of_notMem hzK, image_eq_zero_of_notMem_tsupport hzK, zero_mul, norm_zero]

private lemma weak_div_shift_weight [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} {D : Set (ι → ℂ)} (hD : IsOpen D)
    {φ₂ ψ : (ι → ℂ) → ℝ} (hφ₂ : ContDiffOn ℝ 2 φ₂ D) (hψ : ContDiffOn ℝ 2 ψ D)
    {g : ι → (ι → ℂ) → ℂ} {θ₂ : (ι → ℂ) → ℂ}
    (hg_loc : ∀ j, LocallyIntegrableOn (g j) D μ) (hθ₂_loc : LocallyIntegrableOn θ₂ D μ)
    (hg_div₂ : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
      ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ₂ z) ∂μ =
        ∫ z in D, conj (w z) * θ₂ z * Real.exp (-φ₂ z) ∂μ) :
    ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
      ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-(φ₂ z + ψ z)) ∂μ =
        ∫ z in D, conj (w z) *
            (θ₂ z + ∑ j : ι, wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z) *
          Real.exp (-(φ₂ z + ψ z)) ∂μ := by
  intro w hw hwc hwD
  let w' : (ι → ℂ) → ℂ := D.indicator fun t ↦ (Real.exp (-ψ t) : ℂ) * w t
  obtain ⟨hw'_c2, hw'_cpt, hw'_ts⟩ := contDiff_indicator_exp_mul hD hψ.neg hw hwc hwD
  have htest := hg_div₂ w' hw'_c2 hw'_cpt (hw'_ts.trans hwD)
  have hRHS_eq : ∫ z in D, conj (w' z) * θ₂ z * Real.exp (-φ₂ z) ∂μ =
      ∫ z in D, conj (w z) * θ₂ z * Real.exp (-(φ₂ z + ψ z)) ∂μ :=
    setIntegral_congr_fun hD.measurableSet fun z hz ↦ by
      simp only [w', indicator_of_mem hz, map_mul, conj_ofReal]
      have hexp : (Real.exp (-ψ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) =
          (Real.exp (-(φ₂ z + ψ z)) : ℂ) := by
        rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
      linear_combination conj (w z) * θ₂ z * hexp
  have hdψ_cont (j : ι) : ContinuousOn
      (fun z ↦ wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1)) D :=
    continuousOn_wirtingerDeriv_of_contDiffOn hD (ofRealCLM.contDiff.comp_contDiffOn hψ) _
  have hpt (j : ι) {z : ι → ℂ} (hz : z ∈ D) :
      conj (conjWirtingerDeriv w' z (Pi.single j 1)) * g j z * Real.exp (-φ₂ z) =
        conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-(φ₂ z + ψ z)) -
          conj (w z) * (wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z) *
            Real.exp (-(φ₂ z + ψ z)) := by
    have hev : w' =ᶠ[𝓝 z] fun t ↦ (Real.exp (-ψ t) : ℂ) * w t :=
      Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
    have hψd : DifferentiableAt ℝ ψ z :=
      (hψ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
    have hexp_d : DifferentiableAt ℝ (fun t ↦ (Real.exp (-ψ t) : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z (Real.differentiableAt_exp.comp z hψd.neg)
    have hprod := DFunLike.congr_fun
      (conjWirtingerDeriv_fun_mul hexp_d (hw.differentiable (by norm_num) z)) (Pi.single j 1)
    have hexp_db : conjWirtingerDeriv (fun t ↦ (Real.exp (-ψ t) : ℂ)) z (Pi.single j 1) =
        -(Real.exp (-ψ z) : ℂ) * conjWirtingerDeriv (fun t ↦ (ψ t : ℂ)) z (Pi.single j 1) := by
      have hfd1 : HasFDerivAt (fun t ↦ (Real.exp (-ψ t) : ℂ))
          (ofRealCLM.comp (Real.exp (-ψ z) • -(fderiv ℝ ψ z))) z := by
        have h1 : HasFDerivAt (Real.exp ∘ (-ψ)) (Real.exp (-ψ z) • -(fderiv ℝ ψ z)) z :=
          (Real.hasDerivAt_exp (-ψ z)).comp_hasFDerivAt z hψd.hasFDerivAt.neg
        exact ofRealCLM.hasFDerivAt.comp z h1
      have hfd2 : HasFDerivAt (fun t ↦ (ψ t : ℂ)) (ofRealCLM.comp (fderiv ℝ ψ z)) z :=
        ofRealCLM.hasFDerivAt.comp z hψd.hasFDerivAt
      simp only [conjWirtingerDeriv_apply, hfd1.fderiv, hfd2.fderiv, comp_apply, smul_apply,
        neg_apply, ofRealCLM_apply, smul_eq_mul, ofReal_mul, ofReal_neg]
      ring
    rw [hev.conjWirtingerDeriv_eq, hprod]
    simp only [add_apply, smul_apply, smul_eq_mul, hexp_db, map_add, map_mul, map_neg, conj_ofReal,
      conj_conjWirtingerDeriv_ofReal_eq_wirtingerDeriv hψd]
    have hexp : (Real.exp (-ψ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) =
        (Real.exp (-(φ₂ z + ψ z)) : ℂ) := by
      rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
    linear_combination
      (conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z -
        conj (w z) * (wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z)) * hexp
  have hexp3_cont : ContinuousOn (fun z ↦ (Real.exp (-(φ₂ z + ψ z)) : ℂ)) D :=
    ofRealCLM.continuous.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ₂.continuousOn.add hψ.continuousOn).neg)
  have hwc_cpt : HasCompactSupport (fun z ↦ conj (w z)) := hwc.comp_left (map_zero _)
  have hwc_ts : tsupport (fun z ↦ conj (w z)) ⊆ D :=
    (tsupport_comp_subset (map_zero _) w).trans hwD
  have hint1 (j : ι) : IntegrableOn (fun z ↦
      conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-(φ₂ z + ψ z))) D μ := by
    have hdb_cont : Continuous fun z ↦ conj (conjWirtingerDeriv w z (Pi.single j 1)) := by
      have hfd := (hw.of_le (by norm_num)).continuous_fderiv one_ne_zero
      have h1 : Continuous fun z ↦ fderiv ℝ w z (Pi.single j 1) := hfd.clm_apply continuous_const
      have h2 : Continuous fun z ↦ fderiv ℝ w z (Complex.I • Pi.single j 1) :=
        hfd.clm_apply continuous_const
      refine conjCLE.continuous.comp
        (((h1.add (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹).congr fun z ↦ ?_)
      simp [conjWirtingerDeriv_apply]
    have hdb_ts : tsupport (fun z ↦ conj (conjWirtingerDeriv w z (Pi.single j 1))) ⊆ tsupport w :=
      (tsupport_comp_subset (map_zero _) _).trans (closure_minimal (fun z hz ↦ by_contra fun hn ↦
        hz (by dsimp only; rw [(notMem_tsupport_iff_eventuallyEq.1 hn).conjWirtingerDeriv_eq,
          conjWirtingerDeriv_apply]; simp)) (isClosed_tsupport w))
    have hdb_cpt : HasCompactSupport (fun z ↦ conj (conjWirtingerDeriv w z (Pi.single j 1))) :=
      HasCompactSupport.of_support_subset_isCompact hwc ((subset_tsupport _).trans hdb_ts)
    exact (integrableOn_mul_of_locallyIntegrableOn_tsupport_subset hD (hg_loc j)
      (hdb_cont.continuousOn.mul hexp3_cont) hdb_cpt.mul_right
      (tsupport_mul_subset_left.trans (hdb_ts.trans hwD))).congr_fun
      (fun z _ ↦ by simp only [Pi.mul_apply]; ring) hD.measurableSet
  have hint2 (j : ι) : IntegrableOn (fun z ↦
      conj (w z) * (wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z) *
        Real.exp (-(φ₂ z + ψ z))) D μ :=
    (integrableOn_mul_of_locallyIntegrableOn_tsupport_subset hD (hg_loc j)
      (((conjCLE.continuous.comp hw.continuous).continuousOn.mul (hdψ_cont j)).mul hexp3_cont)
      (hwc_cpt.mul_right.mul_right)
      ((tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hwc_ts)).congr_fun
      (fun z _ ↦ by simp only [Pi.mul_apply, Function.comp_apply, conjCLE_apply]; ring)
      hD.measurableSet
  have hθ₂_int : IntegrableOn (fun z ↦ conj (w z) * θ₂ z * Real.exp (-(φ₂ z + ψ z))) D μ :=
    (integrableOn_mul_of_locallyIntegrableOn_tsupport_subset hD hθ₂_loc
      ((conjCLE.continuous.comp hw.continuous).continuousOn.mul hexp3_cont)
      hwc_cpt.mul_right (tsupport_mul_subset_left.trans hwc_ts)).congr_fun
      (fun z _ ↦ by simp only [Pi.mul_apply, Function.comp_apply, conjCLE_apply]; ring)
      hD.measurableSet
  have hLHS_eq : ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w' z (Pi.single j 1)) * g j z *
        Real.exp (-φ₂ z) ∂μ =
      (∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-(φ₂ z + ψ z)) ∂μ) -
        ∑ j : ι, ∫ z in D, conj (w z) *
            (wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z) *
          Real.exp (-(φ₂ z + ψ z)) ∂μ := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_congr_fun hD.measurableSet fun z hz ↦ hpt j hz,
      integral_sub (hint1 j) (hint2 j)]
  rw [hLHS_eq, hRHS_eq] at htest
  have hsum_eq : ∫ z in D, conj (w z) *
        (θ₂ z + ∑ j : ι, wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z) *
        Real.exp (-(φ₂ z + ψ z)) ∂μ =
      ∫ z in D, conj (w z) * θ₂ z * Real.exp (-(φ₂ z + ψ z)) ∂μ +
        ∑ j : ι, ∫ z in D, conj (w z) *
            (wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1) * g j z) *
          Real.exp (-(φ₂ z + ψ z)) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint2 j,
      ← integral_add hθ₂_int (integrable_finsetSum Finset.univ fun j _ ↦ hint2 j)]
    refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
    simp only [mul_add, add_mul, mul_sum, sum_mul]
  rw [hsum_eq]
  exact eq_add_of_sub_eq htest

omit [Fintype ι] in
private lemma memLp_mul_of_memLp_restrict_of_zero_outside_compact [MeasurableSpace (ι → ℂ)]
    [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} {D K : Set (ι → ℂ)} (hD : IsOpen D)
    {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D) (hK : IsCompact K) (hKD : K ⊆ D)
    {p a : (ι → ℂ) → ℂ} (hp : MemLp p 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)))
    (ha : ContinuousOn a D) (ha0 : ∀ z, z ∉ K → a z = 0) :
    MemLp (fun z ↦ a z * p z) 2 μ := by
  obtain ⟨hp_meas, hp_int⟩ := (memLp_two_expWeightMeasure_restrict_iff hD hφ).1 hp
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn (ha.mono hKD)
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp_continuousOn hφ).mono hKD)
  have hmeas_D : AEStronglyMeasurable (fun z ↦ a z * p z) (μ.restrict D) :=
    (ha.aestronglyMeasurable hD.measurableSet).mul hp_meas
  have hind : D.indicator (fun z ↦ a z * p z) = fun z ↦ a z * p z := by
    ext z
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, ha0 z fun hm ↦ hz (hKD hm), zero_mul]
  have hmeas : AEStronglyMeasurable (fun z ↦ a z * p z) μ := by
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff hD.measurableSet).2 hmeas_D
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hdom : Integrable (D.indicator fun z ↦
      ((max 0 Ma) ^ 2 * max 0 Mφ) * (‖p z‖ ^ 2 * Real.exp (-φ z))) μ :=
    (integrable_indicator_iff hD.measurableSet).2 (hp_int.const_mul _)
  refine hdom.mono' (hmeas.norm.pow 2) (.of_forall fun z ↦ ?_)
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem (hKD hzK), Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h1 : ‖a z‖ ≤ max 0 Ma := (hMa z hzK).trans (le_max_right _ _)
    have h2 : Real.exp (φ z) ≤ max 0 Mφ := by
      have hb := hMφ z hzK
      dsimp only [Function.comp_apply] at hb
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
      exact hb.trans (le_max_right _ _)
    have hexp : Real.exp (φ z) * Real.exp (-φ z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖a z‖ ^ 2 * ‖p z‖ ^ 2
        = ‖a z‖ ^ 2 * Real.exp (φ z) * (‖p z‖ ^ 2 * Real.exp (-φ z)) := by
          linear_combination -‖a z‖ ^ 2 * ‖p z‖ ^ 2 * hexp
      _ ≤ (max 0 Ma) ^ 2 * max 0 Mφ * (‖p z‖ ^ 2 * Real.exp (-φ z)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (Real.exp_nonneg _)
              (by positivity)) (by positivity)
  · rw [ha0 z hzK, zero_mul, norm_zero, zero_pow two_ne_zero, norm_zero]
    by_cases hzD : z ∈ D
    · rw [indicator_of_mem hzD]; positivity
    · rw [indicator_of_notMem hzD]

private lemma norm_inner_proj_le_three_weight [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} {D : Set (ι → ℂ)} (hD : IsOpen D)
    {φ ρ₁ ψ c : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D) (hρ₁ : ContinuousOn ρ₁ D)
    (hψ : ContinuousOn ψ D) (hc : ContinuousOn c D) (hρ₁_nn : ∀ z ∈ D, 0 ≤ ρ₁ z)
    (hc_pos : ∀ z ∈ D, 0 < c z) {f g : ι → (ι → ℂ) → ℂ}
    (hf_meas : ∀ j, AEStronglyMeasurable (f j) (μ.restrict D))
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure (μ.restrict D) (D.indicator (φ + ρ₁ + ψ))))
    (hvar_int : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) D μ)
    (hg_c_int : IntegrableOn
      (fun z ↦ c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-(φ z + ρ₁ z + 2 * ψ z))) D μ) :
    ‖∑ j : ι, ∫ z in D, conj (f j z) * g j z * Real.exp (-(φ z + ρ₁ z + ψ z)) ∂μ‖ ≤
      √(∫ z in D, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ) *
        √(∫ z in D, c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-(φ z + ρ₁ z + 2 * ψ z)) ∂μ) := by
  let φ₂ : (ι → ℂ) → ℝ := φ + ρ₁ + ψ
  have hφ₂_cont : ContinuousOn φ₂ D := (hφ.add hρ₁).add hψ
  have hmk {w : (ι → ℂ) → ℝ} (hw : ContinuousOn w D) {q : ι → (ι → ℂ) → ℂ}
      (hq : ∀ j, AEStronglyMeasurable (q j) (μ.restrict D)) {B : (ι → ℂ) → ℝ}
      (hB : IntegrableOn B D μ)
      (hsq : ∀ z ∈ D, (∑ j : ι, ‖w z • q j z‖ ^ 2) * Real.exp (-φ₂ z) ≤ B z) :
      ∃ hm : ∀ j, MemLp (fun z ↦ w z • q j z) 2
          (expWeightMeasure (μ.restrict D) (D.indicator φ₂)),
        ‖WithLp.toLp 2 fun j ↦ (hm j).toLp _‖ ≤ √(∫ z in D, B z ∂μ) := by
    have hm (j : ι) : MemLp (fun z ↦ w z • q j z) 2
        (expWeightMeasure (μ.restrict D) (D.indicator φ₂)) :=
      (memLp_two_expWeightMeasure_restrict_iff hD hφ₂_cont).2
        ⟨(hw.aestronglyMeasurable hD.measurableSet).smul (hq j),
          hB.mono' ((((hw.aestronglyMeasurable hD.measurableSet).smul (hq j)).norm.pow 2).mul
            ((Real.continuous_exp.comp_continuousOn hφ₂_cont.neg).aestronglyMeasurable
              hD.measurableSet))
            (by
              filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
              rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_right
                (single_le_sum (fun i _ ↦ sq_nonneg ‖w z • q i z‖) (mem_univ j))
                (Real.exp_nonneg _)).trans (hsq z hz))⟩
    refine ⟨hm, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [fun j ↦ norm_toLp_expWeightMeasure_restrict_sq hD hφ₂_cont (hm j),
      ← integral_finsetSum Finset.univ fun j _ ↦
        ((memLp_two_expWeightMeasure_restrict_iff hD hφ₂_cont).1 (hm j)).2, ← sum_mul]
    exact integral_mono_ae
      ((integrable_finsetSum Finset.univ fun j _ ↦
        ((memLp_two_expWeightMeasure_restrict_iff hD hφ₂_cont).1 (hm j)).2).congr
        (.of_forall fun _ ↦ (sum_mul _ _ _).symm))
      hB (by filter_upwards [ae_restrict_mem hD.measurableSet] with z hz; exact hsq z hz)
  let wF : (ι → ℂ) → ℝ := fun z ↦ (√(c z))⁻¹ * Real.exp (ψ z / 2)
  let wG : (ι → ℂ) → ℝ := fun z ↦ √(c z) * Real.exp (-ψ z / 2)
  have hwF_cont : ContinuousOn wF D :=
    ((Real.continuous_sqrt.comp_continuousOn hc).inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (hc_pos z hz)).ne').mul
      (Real.continuous_exp.comp_continuousOn (hψ.div_const 2))
  have hwG_cont : ContinuousOn wG D :=
    (Real.continuous_sqrt.comp_continuousOn hc).mul
      (Real.continuous_exp.comp_continuousOn (hψ.neg.div_const 2))
  obtain ⟨hSF_m, hSF_n⟩ := hmk hwF_cont hf_meas hvar_int fun z hz ↦ by
    have hwF_sq : wF z ^ 2 * Real.exp (-φ₂ z) = (c z)⁻¹ * Real.exp (-(φ z + ρ₁ z)) := by
      dsimp only [wF, φ₂, Pi.add_apply]
      rw [mul_pow, inv_pow, Real.sq_sqrt (hc_pos z hz).le, ← Real.exp_natCast_mul, mul_assoc,
        ← Real.exp_add]
      congr 2; ring
    have hnorm_sum : (∑ j : ι, ‖wF z • f j z‖ ^ 2) * Real.exp (-φ₂ z) =
        (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-(φ z + ρ₁ z)) := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum]
      rw [mul_right_comm, hwF_sq, div_eq_mul_inv]; ring
    rw [hnorm_sum]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hρ₁_nn z hz]))
      (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (hc_pos z hz).le)
  obtain ⟨hSG_m, hSG_n⟩ := hmk hwG_cont
    (fun j ↦ ((memLp_two_expWeightMeasure_restrict_iff hD hφ₂_cont).1 (hg_mem j)).1) hg_c_int
    fun z hz ↦ by
      have hwG_sq : wG z ^ 2 * Real.exp (-φ₂ z) = c z * Real.exp (-(φ z + ρ₁ z + 2 * ψ z)) := by
        dsimp only [wG, φ₂, Pi.add_apply]
        rw [mul_pow, Real.sq_sqrt
            (hc_pos z hz).le, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum]
      rw [mul_right_comm, hwG_sq]
      exact le_of_eq (by ring)
  let SF := WithLp.toLp 2 fun j ↦ (hSF_m j).toLp _
  let SG := WithLp.toLp 2 fun j ↦ (hSG_m j).toLp _
  have heq : ∑ j : ι, ∫ z in D, conj (f j z) * g j z * Real.exp (-(φ z + ρ₁ z + ψ z)) ∂μ =
      ⟪SF, SG⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = ⟪(hSF_m j).toLp _, (hSG_m j).toLp _⟫_ℂ
    rw [inner_toLp_expWeightMeasure_restrict hD hφ₂_cont]
    refine setIntegral_congr_fun hD.measurableSet fun z hz ↦ ?_
    have hw1 : (wF z : ℂ) * (wG z : ℂ) = 1 := by
      have hreal : wF z * wG z = 1 := by
        dsimp only [wF, wG]
        have h1 : (√(c z))⁻¹ * √(c z) = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 (hc_pos z hz)).ne'
        have h2 : Real.exp (ψ z / 2) * Real.exp (-ψ z / 2) = 1 := by
          rw [← Real.exp_add, show ψ z / 2 + -ψ z / 2 = 0 by ring, Real.exp_zero]
        linear_combination (Real.exp (ψ z / 2) * Real.exp (-ψ z / 2)) * h1 + h2
      exact_mod_cast hreal
    simp only [real_smul, map_mul, conj_ofReal, φ₂, Pi.add_apply]
    linear_combination -(conj (f j z) * g j z * (Real.exp (-(φ z + ρ₁ z + ψ z)) : ℂ)) * hw1
  rw [heq]
  exact (norm_inner_le_norm SF SG).trans
    (mul_le_mul hSF_n hSG_n (norm_nonneg _) (Real.sqrt_nonneg _))

end ExhaustionHelpers

/-! ### Three-Weight Hörmander Existence on Smoothly Exhausted Domains -/

section ExhaustedDomainHormander

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-- **Hörmander's weighted `L²` `∂̄`-existence on smoothly exhausted strictly plurisubharmonic
domains** with `(1 + ε)`-sharp constant and auxiliary convex-ramp weight `ρ ≥ 0` vanishing on
`{z ∈ D | η z ≤ M₀}`. -/
theorem exists_hasWeakDelBarOn_exhausted_domain {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {D : Set (ι → ℂ)} (hD : IsOpen D)
    {η : (ι → ℂ) → ℝ} (hη_sm : ContDiffOn ℝ ∞ η D) (hη_nn : ∀ z ∈ D, 0 ≤ η z)
    {c_η : ℝ} (hc_η : 0 < c_η)
    (hη_levi : ∀ z ∈ D, ∀ v : ι → ℂ, c_η * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm η z v v).re)
    (hη_exh : ∀ r : ℝ, IsCompact {z ∈ D | η z ≤ r})
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D) (hc : ContinuousOn c D)
    (hc_pos : ∀ z ∈ D, 0 < c z)
    (hlevi : ∀ z ∈ D, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {M₀ ε : ℝ} (hM₀ : 0 ≤ M₀) (hε : 0 < ε)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ D f)
    (hf_var : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) D μ)
    (hf_l2 : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) D μ) :
    ∃ (ρ : (ι → ℂ) → ℝ) (u : (ι → ℂ) → ℂ),
      ContDiffOn ℝ 2 ρ D ∧
      (∀ z ∈ D, 0 ≤ ρ z) ∧
      (∀ z ∈ D, η z ≤ M₀ → ρ z = 0) ∧
      AEStronglyMeasurable u (μ.restrict D) ∧
      HasWeakDelBarOn μ D u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-(φ z + ρ z))) D μ ∧
      ∫ z in D, ‖u z‖ ^ 2 * Real.exp (-(φ z + ρ z)) ∂μ ≤
        (1 + ε) * ∫ z in D, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ := by
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_sq_le : (1 + δ) ^ 2 ≤ 1 + ε := by nlinarith [min_le_left (ε / 3) 1]
  -- Step 1: Build convex ramp `ψ = zeroRampSum b (M₀ + 1) ∘ η` absorbing `‖fderiv η‖²`.
  have hη_c2 : ContDiffOn ℝ 2 η D := hη_sm.of_le (by simp)
  have hη_fd_cont : ContinuousOn (fderiv ℝ η) D :=
    (hη_c2.fderiv_of_isOpen hD (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  have hB_ex (k : ℕ) : ∃ B : ℝ, ∀ z ∈ {z ∈ D | η z ≤ M₀ + 3 + k}, ‖fderiv ℝ η z‖ ≤ B :=
    (hη_exh (M₀ + 3 + k)).exists_bound_of_continuousOn (hη_fd_cont.mono fun _ hz ↦ hz.1)
  choose B hB using hB_ex
  let b (k : ℕ) : ℝ := Real.log (1 + B k ^ 2)
  have hb_nn (k : ℕ) : 0 ≤ b k := Real.log_nonneg (by nlinarith [sq_nonneg (B k)])
  let ψ : (ι → ℂ) → ℝ := fun z ↦ zeroRampSum b (M₀ + 1) (η z)
  have hψ_c2 : ContDiffOn ℝ 2 ψ D := (contDiff_zeroRampSum b (M₀ + 1)).comp_contDiffOn hη_c2
  have hψ_nn (z : ι → ℂ) : 0 ≤ ψ z := zeroRampSum_nonneg hb_nn _ _
  have hψ_levi (z : ι → ℂ) (hz : z ∈ D) (v : ι → ℂ) : 0 ≤ (leviForm ψ z v v).re := by
    have hcomp := TauCeti.le_re_leviForm_scalar_comp_apply_self
      (contDiff_zeroRampSum b (M₀ + 1)).contDiffAt (hη_c2.contDiffAt (hD.mem_nhds hz))
      (iteratedDeriv_two_zeroRampSum_nonneg hb_nn (M₀ + 1) (η z)) v
    exact (mul_nonneg (deriv_zeroRampSum_nonneg hb_nn _ _)
      ((mul_nonneg hc_η.le (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hη_levi z hz v))).trans hcomp
  have hfderiv_η_le_exp_ψ {z : ι → ℂ} (hz : z ∈ D) (hge : M₀ + 2 ≤ η z) :
      ‖fderiv ℝ η z‖ ^ 2 ≤ Real.exp (ψ z) := by
    set k : ℕ := ⌊η z - (M₀ + 2)⌋₊
    have hk_le : (k : ℝ) ≤ η z - (M₀ + 2) := Nat.floor_le (sub_nonneg.2 hge)
    have hlt_k1 : η z - (M₀ + 2) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbk : b k ≤ ψ z := le_zeroRampSum_of_ge hb_nn (by linarith)
    have hfd_le : ‖fderiv ℝ η z‖ ≤ B k := hB k z ⟨hz, by linarith⟩
    calc ‖fderiv ℝ η z‖ ^ 2 ≤ B k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfd_le 2
      _ ≤ 1 + B k ^ 2 := by linarith
      _ = Real.exp (b k) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (ψ z) := Real.exp_le_exp.2 hbk
  -- Step 2: Build convex ramp `ρ₁ = zeroRampSum a M₀ ∘ η` dominating `(1 + δ⁻¹) ∑ ‖∂_j ψ‖²`.
  let dψ (j : ι) (z : ι → ℂ) : ℂ := wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z (Pi.single j 1)
  have hdψ_cont (j : ι) : ContinuousOn (dψ j) D :=
    continuousOn_wirtingerDeriv_of_contDiffOn hD (ofRealCLM.contDiff.comp_contDiffOn hψ_c2) _
  have hdψ_zero {z : ι → ℂ} (hz : z ∈ D) (hle : η z ≤ M₀ + 1) (j : ι) : dψ j z = 0 := by
    have hfd_ψ : HasFDerivAt ψ (deriv (zeroRampSum b (M₀ + 1)) (η z) • fderiv ℝ η z) z :=
      ((contDiff_zeroRampSum b (M₀ + 1)).differentiable
        (by norm_num) (η z)).hasDerivAt.comp_hasFDerivAt
        z ((hη_c2.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hfdC : fderiv ℝ (fun y ↦ (ψ y : ℂ)) z = 0 := by
      change fderiv ℝ (ofRealCLM ∘ ψ) z = 0
      rw [(ofRealCLM.hasFDerivAt.comp z hfd_ψ).fderiv,
        deriv_zeroRampSum_eq_zero_of_le b hle, zero_smul, comp_zero]
    simp [dψ, wirtingerDeriv_apply, hfdC]
  let c_ρ₁ (z : ι → ℂ) : ℝ := (1 + δ⁻¹) * ∑ j : ι, ‖dψ j z‖ ^ 2
  have hc_ρ₁_cont : ContinuousOn c_ρ₁ D :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦ (hdψ_cont j).norm.pow 2)
  have hc_ρ₁_nn (z : ι → ℂ) : 0 ≤ c_ρ₁ z :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_ex (k : ℕ) : ∃ A : ℝ, ∀ z ∈ {z ∈ D | η z ≤ M₀ + 2 + k}, ‖c_ρ₁ z‖ ≤ A :=
    (hη_exh (M₀ + 2 + k)).exists_bound_of_continuousOn (hc_ρ₁_cont.mono fun _ hz ↦ hz.1)
  choose A hA using hA_ex
  let a (k : ℕ) : ℝ := max 0 (A k) / (3 * c_η)
  have ha_nn (k : ℕ) : 0 ≤ a k := by positivity
  let ρ₁ : (ι → ℂ) → ℝ := fun z ↦ zeroRampSum a M₀ (η z)
  have hρ₁_c2 : ContDiffOn ℝ 2 ρ₁ D := (contDiff_zeroRampSum a M₀).comp_contDiffOn hη_c2
  have hρ₁_nn (z : ι → ℂ) : 0 ≤ ρ₁ z := zeroRampSum_nonneg ha_nn _ _
  have hρ₁_zero (z : ι → ℂ) (hle : η z ≤ M₀) : ρ₁ z = 0 := zeroRampSum_eq_zero_of_le a hle
  have hρ₁_levi (z : ι → ℂ) (hz : z ∈ D) (v : ι → ℂ) :
      c_ρ₁ z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm ρ₁ z v v).re := by
    have hcomp := TauCeti.le_re_leviForm_scalar_comp_apply_self
      (contDiff_zeroRampSum a M₀).contDiffAt (hη_c2.contDiffAt (hD.mem_nhds hz))
      (iteratedDeriv_two_zeroRampSum_nonneg ha_nn M₀ (η z)) v
    have hcoeff : c_ρ₁ z ≤ deriv (zeroRampSum a M₀) (η z) * c_η := by
      by_cases hle : η z ≤ M₀ + 1
      · have h0 : c_ρ₁ z = 0 := by simp [c_ρ₁, hdψ_zero hz hle]
        rw [h0]
        exact mul_nonneg (deriv_zeroRampSum_nonneg ha_nn _ _) hc_η.le
      · have hgt : M₀ + 1 < η z := not_le.1 hle
        set k : ℕ := ⌊η z - (M₀ + 1)⌋₊
        have hk_le : (k : ℝ) ≤ η z - (M₀ + 1) := Nat.floor_le (by linarith)
        have hlt_k1 : η z - (M₀ + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3a : 3 * a k ≤ deriv (zeroRampSum a M₀) (η z) :=
          three_mul_le_deriv_zeroRampSum_of_ge ha_nn (by linarith)
        have hAz : c_ρ₁ z ≤ max 0 (A k) := by
          have hb := hA k z ⟨hz, by linarith⟩
          rw [Real.norm_of_nonneg (hc_ρ₁_nn z)] at hb
          exact hb.trans (le_max_right _ _)
        calc c_ρ₁ z ≤ max 0 (A k) := hAz
          _ = (3 * a k) * c_η := by dsimp only [a]; field_simp [hc_η.ne']
          _ ≤ deriv (zeroRampSum a M₀) (η z) * c_η := mul_le_mul_of_nonneg_right h3a hc_η.le
    calc c_ρ₁ z * ∑ j : ι, ‖v j‖ ^ 2
        ≤ (deriv (zeroRampSum a M₀) (η z) * c_η) * ∑ j : ι, ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = deriv (zeroRampSum a M₀) (η z) * (c_η * ∑ j : ι, ‖v j‖ ^ 2) := by ring
      _ ≤ deriv (zeroRampSum a M₀) (η z) * (leviForm η z v v).re :=
          mul_le_mul_of_nonneg_left (hη_levi z hz v) (deriv_zeroRampSum_nonneg ha_nn _ _)
      _ ≤ (leviForm ρ₁ z v v).re := hcomp
  -- Step 3: Three weights `φ₁ = φ + ρ₁`, `φ₂ = φ + ρ₁ + ψ`, `φ₃ = φ + ρ₁ + 2 ψ`, `c₃ = c + c_ρ₁`.
  let φ₁ : (ι → ℂ) → ℝ := φ + ρ₁
  let φ₂ : (ι → ℂ) → ℝ := φ + ρ₁ + ψ
  let φ₃ : (ι → ℂ) → ℝ := fun z ↦ φ z + ρ₁ z + 2 * ψ z
  let c₃ : (ι → ℂ) → ℝ := fun z ↦ c z + c_ρ₁ z
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ D := hφ.add hρ₁_c2
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ D := hφ₁_c2.add hψ_c2
  have hφ₃_c2 : ContDiffOn ℝ 2 φ₃ D := hφ₁_c2.add (contDiffOn_const.mul hψ_c2)
  have hc₃_cont : ContinuousOn c₃ D := hc.add hc_ρ₁_cont
  have hc₃_pos (z : ι → ℂ) (hz : z ∈ D) : 0 < c₃ z :=
    add_pos_of_pos_of_nonneg (hc_pos z hz) (hc_ρ₁_nn z)
  have hφ₃_levi (z : ι → ℂ) (hz : z ∈ D) (v : ι → ℂ) :
      c₃ z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ₃ z v v).re := by
    have hsplit : φ₃ = (φ + ρ₁) + (2 : ℝ) • ψ := by ext y; simp [φ₃]
    have h1 := hφ.contDiffAt (hD.mem_nhds hz)
    have h2 := hρ₁_c2.contDiffAt (hD.mem_nhds hz)
    have h3 := hψ_c2.contDiffAt (hD.mem_nhds hz)
    have h12 : ContDiffAt ℝ 2 (φ + ρ₁) z := h1.add h2
    have h23 : ContDiffAt ℝ 2 ((2 : ℝ) • ψ) z := h3.const_smul (2 : ℝ)
    rw [hsplit, TauCeti.leviForm_add h12 h23,
      TauCeti.leviForm_add h1 h2, TauCeti.leviForm_smul (2 : ℝ) ψ z]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_re, re_ofReal_mul,
      c₃, add_mul]
    linarith [hlevi z hz v, hρ₁_levi z hz v, hψ_levi z hz v]
  -- Step 4: Construct 1D exhaustion cutoffs `χ_n` on `D` with `‖fderiv χ_n‖² e^{-ψ} ≤ (C / R_n)²`.
  obtain ⟨C_cut, hC_cut_nn, hcut1D⟩ := TauCeti.exists_cutoff_fderiv_bound (E := ℝ)
  let Rn (n : ℕ) : ℝ := M₀ + 2 + (n : ℝ)
  have hRn_pos (n : ℕ) : 0 < Rn n := by positivity
  choose β β' hβ_sm hβ_01 hβ_one hβ_zero hβ_fd hβ_norm _ _ using
    fun n ↦ hcut1D 0 (Rn n) (hRn_pos n)
  let χ (n : ℕ) : (ι → ℂ) → ℝ := D.indicator fun z ↦ β n (η z)
  have hχ_supp_sub (n : ℕ) : tsupport (χ n) ⊆ {z ∈ D | η z ≤ 2 * Rn n} :=
    closure_minimal (fun z hz ↦ by_contra fun hnot ↦ hz (by
      by_cases hzD : z ∈ D
      · have hgt : 2 * Rn n < η z := not_le.1 fun hle ↦ hnot ⟨hzD, hle⟩
        have hdist : 2 * Rn n < dist (η z) 0 := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn z hzD)]; exact hgt
        simp [χ, indicator_of_mem hzD, hβ_zero n (η z) hdist]
      · simp [χ, indicator_of_notMem hzD])) (hη_exh (2 * Rn n)).isClosed
  have hχ_cpt (n : ℕ) : HasCompactSupport (χ n) :=
    HasCompactSupport.of_support_subset_isCompact (hη_exh (2 * Rn n))
      ((subset_tsupport _).trans (hχ_supp_sub n))
  have hχ_sub (n : ℕ) : tsupport (χ n) ⊆ D := (hχ_supp_sub n).trans fun _ hz ↦ hz.1
  have hχ_sm (n : ℕ) : ContDiff ℝ ∞ (χ n) := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ D
    · have hev : χ n =ᶠ[𝓝 z] fun y ↦ β n (η y) :=
        Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
      exact ((hβ_sm n (⊤ : ℕ∞)).contDiffAt.comp z
        (hη_sm.contDiffAt (hD.mem_nhds hz))).congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hχ_sub n hm))
  have hχ_01 (n : ℕ) (z : ι → ℂ) : 0 ≤ χ n z ∧ χ n z ≤ 1 := by
    dsimp only [χ]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact hβ_01 n (η z)
    · rw [indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
  have hχ_one (n : ℕ) {z : ι → ℂ} (hz : z ∈ D) (hle : η z ≤ Rn n) : χ n z = 1 := by
    rw [show χ n z = β n (η z) from indicator_of_mem hz _]
    exact hβ_one n (η z)
      (by rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (hη_nn z hz)]; exact hle)
  have hχ_grad_bound (n : ℕ) {z : ι → ℂ} (hz : z ∈ D) :
      ‖fderiv ℝ (χ n) z‖ ^ 2 * Real.exp (-ψ z) ≤ (C_cut * (Rn n)⁻¹) ^ 2 := by
    by_cases hlt : η z < Rn n
    · have hU : IsOpen {y ∈ D | η y < Rn n} :=
        hη_sm.continuousOn.isOpen_inter_preimage hD isOpen_Iio
      have hev : χ n =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (hU.mem_nhds ⟨hz, hlt⟩) fun y hy ↦ hχ_one n hy.1 hy.2.le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero, zero_mul]
      positivity
    · by_cases hgt : 2 * Rn n < η z
      · have hU : IsOpen {y ∈ D | 2 * Rn n < η y} :=
          hη_sm.continuousOn.isOpen_inter_preimage hD isOpen_Ioi
        have hev : χ n =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
          Filter.mem_of_superset (hU.mem_nhds ⟨hz, hgt⟩) fun y hy ↦ by
            change χ n y = 0
            rw [show χ n y = β n (η y) from indicator_of_mem hy.1 _]
            exact hβ_zero n (η y) (by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn y hy.1)]; exact hy.2)
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero, zero_mul]
        positivity
      · have hge : M₀ + 2 ≤ η z := by have := not_lt.1 hlt; dsimp [Rn] at this; linarith
        have hev : χ n =ᶠ[𝓝 z] fun y ↦ β n (η y) :=
          Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
        have hfd : HasFDerivAt (fun y ↦ β n (η y)) ((β' n (η z)).comp (fderiv ℝ η z)) z :=
          (hβ_fd n (η z)).comp z
            ((hη_c2.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
        have hnorm_fd : ‖fderiv ℝ (χ n) z‖ ≤ (C_cut * (Rn n)⁻¹) * ‖fderiv ℝ η z‖ := by
          rw [hev.fderiv_eq, hfd.fderiv]
          exact (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hβ_norm n (η z)) (norm_nonneg _))
        have hsq_fd : ‖fderiv ℝ (χ n) z‖ ^ 2 ≤ (C_cut * (Rn n)⁻¹) ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_fd 2
        have hexp_le : ‖fderiv ℝ η z‖ ^ 2 * Real.exp (-ψ z) ≤ 1 := by
          calc ‖fderiv ℝ η z‖ ^ 2 * Real.exp (-ψ z)
              ≤ Real.exp (ψ z) * Real.exp (-ψ z) :=
                mul_le_mul_of_nonneg_right (hfderiv_η_le_exp_ψ hz hge) (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc ‖fderiv ℝ (χ n) z‖ ^ 2 * Real.exp (-ψ z)
            ≤ (C_cut * (Rn n)⁻¹) ^ 2 * (‖fderiv ℝ η z‖ ^ 2 * Real.exp (-ψ z)) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hsq_fd (Real.exp_nonneg _)
          _ ≤ (C_cut * (Rn n)⁻¹) ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
          _ = (C_cut * (Rn n)⁻¹) ^ 2 := mul_one _
  -- Step 5: Membership of `f` in `L²(D, φ₂)` and coercivity for every `ψ_form ∈ C²_c(D)`.
  have hf_meas (j : ι) : AEStronglyMeasurable (f j) (μ.restrict D) :=
    (hf_closed.locallyIntegrableOn j).aestronglyMeasurable
  have hf_mem₂ (j : ι) : MemLp (f j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₂)) :=
    (memLp_two_expWeightMeasure_restrict_iff hD hφ₂_c2.continuousOn).2 ⟨hf_meas j,
      (hf_l2 j).mono' (((hf_meas j).norm.pow 2).mul
        ((Real.continuous_exp.comp_continuousOn hφ₂_c2.continuousOn.neg).aestronglyMeasurable
          hD.measurableSet)) (by
          filter_upwards [ae_restrict_mem hD.measurableSet] with z _
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by dsimp [φ₂]; linarith [hρ₁_nn z, hψ_nn z])) (sq_nonneg _))⟩
  let I_D : ℝ := ∫ z in D, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ
  have hI_D_nn : 0 ≤ I_D := setIntegral_nonneg hD.measurableSet fun z hz ↦
    mul_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (hc_pos z hz).le) (Real.exp_nonneg _)
  have hcoercive (ψ_form : c2CompactOneFormsOn ι D) :
      ‖∑ j : ι, ∫ z in D, conj (f j z) * ψ_form.val j z * Real.exp (-φ₂ z) ∂μ‖ ≤
        √((1 + ε) * I_D) *
          √(∫ z in D, ‖weightedDelBarAdjOne φ₂ ψ_form.val z‖ ^ 2 * Real.exp (-φ₃ z) ∂μ) := by
    let θ₂ := weightedDelBarAdjOne φ₂ ψ_form.val
    obtain ⟨hθ₂_cont, hθ₂_cpt, hθ₂_sub⟩ :=
      continuousOn_hasCompactSupport_weightedDelBarAdjOne_on hD hφ₂_c2 ψ_form.property
    obtain ⟨g, hg_mem₂, hg_pair, hg_closed, hg_div₂⟩ :=
      exists_memLp_isWeakDelBarClosedOn_div_eq_on hD hφ₂_c2 hf_mem₂ hf_closed ψ_form.property
    have hg_pair₂ (j : ι) :=
      (memLp_two_expWeightMeasure_restrict_iff hD hφ₂_c2.continuousOn).1 (hg_mem₂ j)
    have hg_loc (j : ι) : LocallyIntegrableOn (g j) D μ :=
      locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hD hφ₂_c2.continuousOn
        (hg_pair₂ j).1 (hg_pair₂ j).2
    have hg_mem₃ (j : ι) : MemLp (g j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₃)) :=
      (memLp_two_expWeightMeasure_restrict_iff hD hφ₃_c2.continuousOn).2 ⟨(hg_pair₂ j).1,
        (hg_pair₂ j).2.mono' (((hg_pair₂ j).1.norm.pow 2).mul
          ((Real.continuous_exp.comp_continuousOn hφ₃_c2.continuousOn.neg).aestronglyMeasurable
            hD.measurableSet)) (by
            filter_upwards [ae_restrict_mem hD.measurableSet] with z _
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (by dsimp [φ₂, φ₃]; linarith [hψ_nn z])) (sq_nonneg _))⟩
    let θ₃ (z : ι → ℂ) : ℂ := θ₂ z + ∑ j : ι, dψ j z * g j z
    have hθ₂_loc : LocallyIntegrableOn θ₂ D μ := hθ₂_cont.locallyIntegrableOn hD.measurableSet
    have hg_div₃ : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
        ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
            Real.exp (-φ₃ z) ∂μ =
          ∫ z in D, conj (w z) * θ₃ z * Real.exp (-φ₃ z) ∂μ := by
      have hshift := weak_div_shift_weight hD hφ₂_c2 hψ_c2 hg_loc hθ₂_loc hg_div₂
      intro w hw hwc hwD
      have hφ₃_eq (z : ι → ℂ) : φ₂ z + ψ z = φ₃ z := by dsimp [φ₂, φ₃]; ring
      simpa only [hφ₃_eq, θ₃, dψ] using hshift w hw hwc hwD
    have hχθ₃_mem (n : ℕ) : MemLp (fun z ↦ (χ n z : ℂ) * θ₃ z) 2 μ := by
      have h1 : MemLp (fun z ↦ (χ n z : ℂ) * θ₂ z) 2 μ := by
        have hcont : Continuous (fun z ↦ (χ n z : ℂ) * θ₂ z) := by
          refine continuous_iff_continuousAt.2 fun z ↦ ?_
          by_cases hz : z ∈ D
          · exact ((ofRealCLM.continuous.comp (hχ_sm n).continuous).continuousAt).mul
              (hθ₂_cont.continuousAt (hD.mem_nhds hz))
          · have hnot : z ∉ tsupport (χ n) := fun hm ↦ hz (hχ_sub n hm)
            have hev : (fun y ↦ (χ n y : ℂ) * θ₂ y) =ᶠ[𝓝 z] 0 :=
              Filter.mem_of_superset (notMem_tsupport_iff_eventuallyEq.1 hnot) fun y hy ↦ by
                have hy0 : χ n y = 0 := hy; simp [hy0]
            exact continuousAt_const.congr hev.symm
        exact hcont.memLp_of_hasCompactSupport ((hχ_cpt n).comp_left ofReal_zero).mul_right
      have h2 (j : ι) : MemLp (fun z ↦ ((χ n z : ℂ) * dψ j z) * g j z) 2 μ :=
        memLp_mul_of_memLp_restrict_of_zero_outside_compact hD hφ₂_c2.continuousOn
          (hχ_cpt n) (hχ_sub n) (hg_mem₂ j)
          ((ofRealCLM.continuous.comp (hχ_sm n).continuous).continuousOn.mul (hdψ_cont j))
          fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
      have hsum : MemLp (fun z ↦ ∑ j : ι, ((χ n z : ℂ) * dψ j z) * g j z) 2 μ :=
        memLp_finsetSum Finset.univ fun j _ ↦ h2 j
      exact (h1.add hsum).ae_eq
        (.of_forall fun z ↦ by simp only [Pi.add_apply, θ₃, mul_add, mul_sum, mul_assoc])
    have hθ₂_l2 : IntegrableOn (fun z ↦ ‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z)) D μ :=
      ((memLp_two_expWeightMeasure_restrict_iff hD hφ₃_c2.continuousOn).1
        (memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hD hφ₃_c2.continuousOn
          hθ₂_cont hθ₂_cpt hθ₂_sub)).2
    have hsum_g_int : IntegrableOn (fun z ↦ (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z)) D μ :=
      (integrable_finsetSum Finset.univ fun j _ ↦ (hg_pair₂ j).2).congr
        (.of_forall fun _ ↦ by simp [sum_mul])
    let G_sum : ℝ := ∑ j : ι, ∫ z in D, ‖g j z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ
    have hG_sum_eq : ∫ z in D, (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z) ∂μ = G_sum := by
      dsimp only [G_sum]
      rw [← integral_finsetSum Finset.univ fun j _ ↦ (hg_pair₂ j).2]
      exact setIntegral_congr_fun hD.measurableSet fun _ _ ↦ by simp [sum_mul]
    let Θ₃ : ℝ := ∫ z in D, ‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z) ∂μ
    have hΘ₃_nn : 0 ≤ Θ₃ := setIntegral_nonneg hD.measurableSet fun _ _ ↦ by positivity
    let C_err : ℝ := (2 + (1 + δ) * (1 + δ⁻¹)) * (Fintype.card ι : ℝ) * G_sum
    let Bn (n : ℕ) : ℝ := (1 + ε) * Θ₃ + C_err * (C_cut * (Rn n)⁻¹) ^ 2
    let Fn (n : ℕ) (z : ι → ℂ) : ℝ := c z * (∑ j : ι, ‖χ n z • g j z‖ ^ 2) * Real.exp (-φ₃ z)
    let F (z : ι → ℂ) : ℝ := c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₃ z)
    have hFn_pr (n : ℕ) : IntegrableOn (Fn n) D μ ∧ ∫ z in D, Fn n z ∂μ ≤ Bn n := by
      obtain ⟨hint_tot, hle_tot⟩ := cutoff_friedrichs_weighted_l2_estimate_on hD hφ₃_c2 hc₃_cont
        hc₃_pos hφ₃_levi hg_mem₃ hg_closed (hχ_sm n) (hχ_cpt n) (hχ_sub n) (hχθ₃_mem n) hg_div₃
      have hFn_meas : AEStronglyMeasurable (Fn n) (μ.restrict D) :=
        ((hc.aestronglyMeasurable hD.measurableSet).mul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((hχ_sm n).continuous.aestronglyMeasurable.smul (hg_pair₂ j).1).norm.pow 2)).mul
          ((Real.continuous_exp.comp_continuousOn hφ₃_c2.continuousOn.neg).aestronglyMeasurable
            hD.measurableSet)
      have hFn_int : IntegrableOn (Fn n) D μ := hint_tot.mono' hFn_meas (by
        filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc_pos z hz).le
          (sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [c₃]; linarith [hc_ρ₁_nn z])
            (sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _))
      let Rn_ρ (z : ι → ℂ) : ℝ := c_ρ₁ z * (∑ j : ι, ‖χ n z • g j z‖ ^ 2) * Real.exp (-φ₃ z)
      have hRn_ρ_meas : AEStronglyMeasurable Rn_ρ (μ.restrict D) :=
        ((hc_ρ₁_cont.aestronglyMeasurable hD.measurableSet).mul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((hχ_sm n).continuous.aestronglyMeasurable.smul (hg_pair₂ j).1).norm.pow 2)).mul
          ((Real.continuous_exp.comp_continuousOn hφ₃_c2.continuousOn.neg).aestronglyMeasurable
            hD.measurableSet)
      have hRn_ρ_int : IntegrableOn Rn_ρ D μ := hint_tot.mono' hRn_ρ_meas (by
        filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc_ρ₁_nn z)
          (sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [c₃]; linarith [hc_pos z hz])
            (sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _))
      have hLHS_split : ∫ z in D, c₃ z * (∑ j : ι, ‖χ n z • g j z‖ ^ 2) * Real.exp (-φ₃ z) ∂μ =
          ∫ z in D, Fn n z ∂μ + ∫ z in D, Rn_ρ z ∂μ := by
        rw [← integral_add hFn_int hRn_ρ_int]
        exact setIntegral_congr_fun hD.measurableSet fun z _ ↦ by dsimp [c₃, Fn, Rn_ρ]; ring
      have hcurl_le (j k : ι) :
          ∫ z in D, ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g k z -
              conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
            Real.exp (-φ₃ z) ∂μ ≤
            2 * (C_cut * (Rn n)⁻¹) ^ 2 *
              (∫ z in D, ‖g k z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ +
                ∫ z in D, ‖g j z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ) := by
        have hdom := ((hg_pair₂ k).2.add (hg_pair₂ j).2).const_mul (2 * (C_cut * (Rn n)⁻¹) ^ 2)
        refine (integral_mono_of_nonneg (by filter_upwards with _; positivity) hdom (by
          filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
          have h1 := norm_sub_sq_le_young zero_lt_one
            (conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g k z)
            (conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single k 1) * g j z)
          norm_num at h1
          have hdb_j := (norm_dbar_and_wderiv_ofReal_le ((hχ_sm n).of_le (by simp)) j z).1
          have hdb_k := (norm_dbar_and_wderiv_ofReal_le ((hχ_sm n).of_le (by simp)) k z).1
          have hexp_split : Real.exp (-φ₃ z) = Real.exp (-ψ z) * Real.exp (-φ₂ z) := by
            rw [← Real.exp_add]; congr 1; dsimp [φ₂, φ₃]; ring
          have hdb_sq (i : ι) :
              ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single i 1)‖ ^ 2 * Real.exp (-ψ z) ≤
                (C_cut * (Rn n)⁻¹) ^ 2 :=
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
              (norm_dbar_and_wderiv_ofReal_le ((hχ_sm n).of_le (by simp)) i z).1 2)
              (Real.exp_nonneg _)).trans (hχ_grad_bound n hz)
          calc ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g k z -
                  conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
                Real.exp (-φ₃ z)
              ≤ (2 * ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g k z‖ ^ 2 +
                  2 * ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2) *
                (Real.exp (-ψ z) * Real.exp (-φ₂ z)) := by
                rw [hexp_split]
                exact mul_le_mul_of_nonneg_right (by simpa only [norm_mul] using h1)
                  (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
            _ = 2 * ((‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1)‖ ^ 2 *
                  Real.exp (-ψ z)) * (‖g k z‖ ^ 2 * Real.exp (-φ₂ z)) +
                (‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single k 1)‖ ^ 2 *
                  Real.exp (-ψ z)) * (‖g j z‖ ^ 2 * Real.exp (-φ₂ z))) := by
                simp only [norm_mul, mul_pow]; ring
            _ ≤ 2 * ((C_cut * (Rn n)⁻¹) ^ 2 * (‖g k z‖ ^ 2 * Real.exp (-φ₂ z)) +
                (C_cut * (Rn n)⁻¹) ^ 2 * (‖g j z‖ ^ 2 * Real.exp (-φ₂ z))) := by
                gcongr
                · exact hdb_sq j
                · exact hdb_sq k
            _ = 2 * (C_cut * (Rn n)⁻¹) ^ 2 *
                (‖g k z‖ ^ 2 * Real.exp (-φ₂ z) +
                  ‖g j z‖ ^ 2 * Real.exp (-φ₂ z)) := by ring)).trans_eq
          (by
            rw [integral_const_mul]
            simp only [Pi.add_apply]
            rw [integral_add (hg_pair₂ k).2 (hg_pair₂ j).2])
      have hcurl_sum :
          (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
              ∫ z in D, ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g k z -
                  conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
                Real.exp (-φ₃ z) ∂μ ≤
            2 * (Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2 * G_sum := by
        calc (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, _
            ≤ (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, 2 * (C_cut * (Rn n)⁻¹) ^ 2 *
                (∫ z in D, ‖g k z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ +
                  ∫ z in D, ‖g j z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcurl_le j k)
                (by positivity)
          _ = 2 * (Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2 * G_sum := by
              simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, G_sum]
              ring
      have hdiv_le :
          ∫ z in D, ‖(χ n z : ℂ) * θ₃ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ₃ z) ∂μ ≤
            (1 + ε) * Θ₃ +
              (1 + δ) * (1 + δ⁻¹) * (Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2 * G_sum +
              ∫ z in D, Rn_ρ z ∂μ := by
        let coeffD : ℝ := (1 + δ) * (1 + δ⁻¹) * (Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2
        have hdom := ((hθ₂_l2.const_mul (1 + ε)).add (hsum_g_int.const_mul coeffD)).add hRn_ρ_int
        refine (integral_mono_of_nonneg (by filter_upwards with _; positivity) hdom (by
          filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
          let uA : ℂ := (χ n z : ℂ) * θ₂ z -
            ∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z
          let uB : ℂ := ∑ j : ι, dψ j z * (χ n z • g j z)
          have hsplit : (χ n z : ℂ) * θ₃ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z =
              uA + uB := by
            dsimp only [θ₃, uA, uB]
            rw [mul_add, mul_sum, add_sub_right_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by simp [real_smul]; ring
          have h1 := norm_add_sq_le_young hδ uA uB
          have h2 := norm_sub_sq_le_young hδ ((χ n z : ℂ) * θ₂ z)
            (∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z)
          have hB_le : (1 + δ⁻¹) * ‖uB‖ ^ 2 ≤ c_ρ₁ z * ∑ j : ι, ‖χ n z • g j z‖ ^ 2 := by
            dsimp only [c_ρ₁, uB]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (norm_sum_mul_sq_le _ _) (by positivity)
          have hχθ_le : ‖(χ n z : ℂ) * θ₂ z‖ ^ 2 ≤ ‖θ₂ z‖ ^ 2 := by
            rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (hχ_01 n z).1]
            have hχ1 : χ n z ^ 2 ≤ 1 := by nlinarith [hχ_01 n z]
            exact mul_le_of_le_one_left (sq_nonneg _) hχ1
          have hgrad_le : ‖∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) *
                g j z‖ ^ 2 * Real.exp (-φ₃ z) ≤
              (Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2 *
                ((∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z)) := by
            have hexp_split : Real.exp (-φ₃ z) = Real.exp (-ψ z) * Real.exp (-φ₂ z) := by
              rw [← Real.exp_add]; congr 1; dsimp [φ₂, φ₃]; ring
            have hwd_sq (j : ι) :
                ‖wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ψ z) ≤
                  (C_cut * (Rn n)⁻¹) ^ 2 :=
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
                (norm_dbar_and_wderiv_ofReal_le ((hχ_sm n).of_le (by simp)) j z).2 2)
                (Real.exp_nonneg _)).trans (hχ_grad_bound n hz)
            calc ‖∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
                  Real.exp (-φ₃ z)
                ≤ ((Fintype.card ι : ℝ) * ∑ j : ι,
                    ‖wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2) *
                  (Real.exp (-ψ z) * Real.exp (-φ₂ z)) := by
                  rw [hexp_split]
                  exact mul_le_mul_of_nonneg_right (norm_sum_sq_le_card _)
                    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
              _ = (Fintype.card ι : ℝ) * (∑ j : ι,
                    (‖wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1)‖ ^ 2 *
                      Real.exp (-ψ z)) * ‖g j z‖ ^ 2) * Real.exp (-φ₂ z) := by
                  have hsum_eq :
                      (∑ j : ι,
                        ‖wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2) *
                        Real.exp (-ψ z) =
                      ∑ j : ι,
                        (‖wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1)‖ ^ 2 *
                          Real.exp (-ψ z)) * ‖g j z‖ ^ 2 := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [norm_mul, mul_pow]; ring
                  linear_combination (Fintype.card ι : ℝ) * Real.exp (-φ₂ z) * hsum_eq
              _ ≤ (Fintype.card ι : ℝ) * (∑ j : ι,
                    (C_cut * (Rn n)⁻¹) ^ 2 * ‖g j z‖ ^ 2) * Real.exp (-φ₂ z) := by
                  gcongr with j
                  exact hwd_sq j
              _ = (Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2 *
                    ((∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z)) := by
                  rw [← mul_sum]; ring
          have h12 : ‖uA + uB‖ ^ 2 * Real.exp (-φ₃ z) ≤
              (1 + ε) * (‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z)) +
                coeffD * ((∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z)) + Rn_ρ z := by
            have hA_comb : (1 + δ) * ‖uA‖ ^ 2 * Real.exp (-φ₃ z) ≤
                (1 + ε) * (‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z)) +
                  coeffD * ((∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z)) := by
              have hA1 : (1 + δ) * ‖uA‖ ^ 2 ≤
                  (1 + δ) ^ 2 * ‖θ₂ z‖ ^ 2 +
                    (1 + δ) * (1 + δ⁻¹) *
                      ‖∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) *
                        g j z‖ ^ 2 := by
                have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + δ)
                have hsq_t : (1 + δ) * ((1 + δ) * ‖(χ n z : ℂ) * θ₂ z‖ ^ 2) ≤
                    (1 + δ) ^ 2 * ‖θ₂ z‖ ^ 2 := by
                  rw [← mul_assoc, ← sq]
                  exact mul_le_mul_of_nonneg_left hχθ_le (sq_nonneg _)
                linarith
              calc (1 + δ) * ‖uA‖ ^ 2 * Real.exp (-φ₃ z)
                  ≤ ((1 + δ) ^ 2 * ‖θ₂ z‖ ^ 2 +
                      (1 + δ) * (1 + δ⁻¹) *
                        ‖∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) *
                          g j z‖ ^ 2) * Real.exp (-φ₃ z) :=
                    mul_le_mul_of_nonneg_right hA1 (Real.exp_nonneg _)
                _ = (1 + δ) ^ 2 * (‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z)) +
                      (1 + δ) * (1 + δ⁻¹) *
                        (‖∑ j : ι, wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1) *
                          g j z‖ ^ 2 * Real.exp (-φ₃ z)) := by ring
                _ ≤ (1 + ε) * (‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z)) +
                      (1 + δ) * (1 + δ⁻¹) * ((Fintype.card ι : ℝ) * (C_cut * (Rn n)⁻¹) ^ 2 *
                        ((∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z))) :=
                    add_le_add (mul_le_mul_of_nonneg_right hδ_sq_le (by positivity))
                      (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
                _ = (1 + ε) * (‖θ₂ z‖ ^ 2 * Real.exp (-φ₃ z)) +
                      coeffD * ((∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ₂ z)) := by
                    dsimp only [coeffD]; ring
            have hB_w : (1 + δ⁻¹) * ‖uB‖ ^ 2 * Real.exp (-φ₃ z) ≤ Rn_ρ z :=
              mul_le_mul_of_nonneg_right hB_le (Real.exp_nonneg _)
            have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-φ₃ z))
            linarith
          rw [hsplit]
          simpa only [Pi.add_apply] using h12)).trans_eq (by
            have h12_int : IntegrableOn (fun a ↦
                (1 + ε) * (‖θ₂ a‖ ^ 2 * Real.exp (-φ₃ a)) +
                  coeffD * ((∑ j : ι, ‖g j a‖ ^ 2) * Real.exp (-φ₂ a))) D μ :=
              (hθ₂_l2.const_mul (1 + ε)).add (hsum_g_int.const_mul coeffD)
            simp only [Pi.add_apply]
            rw [integral_add h12_int hRn_ρ_int,
              integral_add (hθ₂_l2.const_mul _) (hsum_g_int.const_mul _),
              integral_const_mul, integral_const_mul, hG_sum_eq])
      refine ⟨hFn_int, ?_⟩
      rw [hLHS_split] at hle_tot
      dsimp only [Bn, C_err]
      linarith [hcurl_sum, hdiv_le]
    have hRn_inv_lim : Tendsto (fun n ↦ (Rn n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have hBn_lim : Tendsto Bn atTop (𝓝 ((1 + ε) * Θ₃)) := by
      simpa [Bn] using tendsto_const_nhds.add
        ((((hRn_inv_lim.const_mul C_cut).pow 2)).const_mul C_err)
    have hFn_ev {z : ι → ℂ} (hz : z ∈ D) : ∀ᶠ n in atTop, Fn n z = F z :=
      (Filter.eventually_ge_atTop (Nat.ceil (η z))).mono fun n hn ↦ by
        have hle : η z ≤ Rn n :=
          (Nat.le_ceil (η z)).trans ((Nat.cast_le.2 hn).trans (by dsimp [Rn]; linarith))
        simp [Fn, F, hχ_one n hz hle]
    have hF_nn {z : ι → ℂ} (hz : z ∈ D) : 0 ≤ F z :=
      mul_nonneg (mul_nonneg (hc_pos z hz).le (sum_nonneg fun _ _ ↦ sq_nonneg _))
        (Real.exp_nonneg _)
    have hFn_nn (n : ℕ) : 0 ≤ᵐ[μ.restrict D] Fn n := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
      exact mul_nonneg (mul_nonneg (hc_pos z hz).le (sum_nonneg fun _ _ ↦ sq_nonneg _))
        (Real.exp_nonneg _)
    have hlint_le : ∫⁻ z in D, ENNReal.ofReal (F z) ∂μ ≤ ENNReal.ofReal ((1 + ε) * Θ₃) :=
      calc ∫⁻ z in D, ENNReal.ofReal (F z) ∂μ
          = ∫⁻ z in D, liminf (fun n ↦ ENNReal.ofReal (Fn n z)) atTop ∂μ :=
            lintegral_congr_ae (by
              filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
              exact ((tendsto_const_nhds.congr' ((hFn_ev hz).mono fun _ hn ↦
                congrArg ENNReal.ofReal hn.symm))).liminf_eq.symm)
        _ ≤ liminf (fun n ↦ ∫⁻ z in D, ENNReal.ofReal (Fn n z) ∂μ) atTop :=
            lintegral_liminf_le' fun n ↦ (hFn_pr n).1.aemeasurable.ennreal_ofReal
        _ ≤ liminf (fun n ↦ ENNReal.ofReal (Bn n)) atTop := liminf_le_liminf (.of_forall fun n ↦
            (ofReal_integral_eq_lintegral_ofReal (hFn_pr n).1 (hFn_nn n)).symm ▸
              ENNReal.ofReal_le_ofReal (hFn_pr n).2)
        _ = ENNReal.ofReal ((1 + ε) * Θ₃) :=
            (ENNReal.continuous_ofReal.tendsto _ |>.comp hBn_lim).liminf_eq
    have hF_meas : AEStronglyMeasurable F (μ.restrict D) :=
      ((hc.aestronglyMeasurable hD.measurableSet).mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hg_pair₂ j).1.norm.pow 2)).mul
        ((Real.continuous_exp.comp_continuousOn hφ₃_c2.continuousOn.neg).aestronglyMeasurable
          hD.measurableSet)
    have hF_int : IntegrableOn F D μ :=
      ⟨hF_meas, by
        rw [hasFiniteIntegral_iff_eNorm]
        have hcongr : ∫⁻ z in D, ‖F z‖ₑ ∂μ = ∫⁻ z in D, ENNReal.ofReal (F z) ∂μ :=
          lintegral_congr_ae (by
            filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
            exact Real.eNorm_eq_ofReal (hF_nn hz))
        rw [hcongr]
        exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
    have hF_le : ∫ z in D, F z ∂μ ≤ (1 + ε) * Θ₃ := by
      have hF_ae_nn : 0 ≤ᵐ[μ.restrict D] F := by
        filter_upwards [ae_restrict_mem hD.measurableSet] with z hz; exact hF_nn hz
      have h1 := (ofReal_integral_eq_lintegral_ofReal hF_int hF_ae_nn).trans_le hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hΘ₃_nn)).1 h1
    rw [hg_pair]
    calc ‖∑ j : ι, ∫ z in D, conj (f j z) * g j z * Real.exp (-φ₂ z) ∂μ‖
        ≤ √I_D * √(∫ z in D, F z ∂μ) :=
          norm_inner_proj_le_three_weight hD hφ.continuousOn hρ₁_c2.continuousOn hψ_c2.continuousOn
            hc (fun z _ ↦ hρ₁_nn z) hc_pos hf_meas hg_mem₂ hf_var hF_int
      _ ≤ √I_D * √((1 + ε) * Θ₃) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF_le) (Real.sqrt_nonneg _)
      _ = √((1 + ε) * I_D) * √Θ₃ := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + ε),
            Real.sqrt_mul (by positivity : 0 ≤ 1 + ε)]
          ring
  -- Step 6: Riesz representation on `Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₁))`.
  have hT_mem (ψ_form : c2CompactOneFormsOn ι D) :
      MemLp (fun z ↦ (Real.exp (-ψ z) : ℂ) * weightedDelBarAdjOne φ₂ ψ_form.val z) 2
        (expWeightMeasure (μ.restrict D) (D.indicator φ₁)) := by
    obtain ⟨hθ_cont, hθ_cpt, hθ_sub⟩ :=
      continuousOn_hasCompactSupport_weightedDelBarAdjOne_on hD hφ₂_c2 ψ_form.property
    exact memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hD hφ₁_c2.continuousOn
      ((ofRealCLM.continuous.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hψ_c2.continuousOn.neg)).mul hθ_cont)
      hθ_cpt.mul_left (tsupport_mul_subset_right.trans hθ_sub)
  let T : c2CompactOneFormsOn ι D →ₗ[ℂ] Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₁)) :=
    { toFun := fun ψ_form ↦ (hT_mem ψ_form).toLp _
      map_add' := fun ψ₁ ψ₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hT_mem (ψ₁ + ψ₂)).coeFn_toLp,
          Lp.coeFn_add ((hT_mem ψ₁).toLp _) ((hT_mem ψ₂).toLp _),
          (hT_mem ψ₁).coeFn_toLp, (hT_mem ψ₂).coeFn_toLp] with z hz had h1 h2
        rw [hz, had, Pi.add_apply, h1, h2, Submodule.coe_add,
          weightedDelBarAdjOne_add (fun j ↦ (ψ₁.property j).1.differentiable (by norm_num) z)
            (fun j ↦ (ψ₂.property j).1.differentiable (by norm_num) z), mul_add]
      map_smul' := fun s ψ_form ↦ by
        refine Lp.ext ?_
        filter_upwards [(hT_mem (s • ψ_form)).coeFn_toLp,
          Lp.coeFn_smul s ((hT_mem ψ_form).toLp _), (hT_mem ψ_form).coeFn_toLp] with z hs hsm hz
        rw [hs, RingHom.id_apply, hsm, Pi.smul_apply, hz, Submodule.coe_smul,
          weightedDelBarAdjOne_const_smul, smul_eq_mul]
        ring }
  have hψ_mem₂ (ψ_form : c2CompactOneFormsOn ι D) (j : ι) :
      MemLp (ψ_form.val j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₂)) :=
    memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hD hφ₂_c2.continuousOn
      (ψ_form.property j).1.continuous.continuousOn (ψ_form.property j).2.1 (ψ_form.property j).2.2
  let L : c2CompactOneFormsOn ι D →ₗ[ℂ] ℂ :=
    { toFun := fun ψ_form ↦
        ∑ j : ι, ⟪(hf_mem₂ j).toLp (f j), (hψ_mem₂ ψ_form j).toLp (ψ_form.val j)⟫_ℂ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← inner_add_right]
        refine congrArg _ (Lp.ext ?_)
        filter_upwards [(hψ_mem₂ (ψ₁ + ψ₂) j).coeFn_toLp,
          Lp.coeFn_add ((hψ_mem₂ ψ₁ j).toLp _) ((hψ_mem₂ ψ₂ j).toLp _),
          (hψ_mem₂ ψ₁ j).coeFn_toLp, (hψ_mem₂ ψ₂ j).coeFn_toLp] with z h12 had h1 h2
        rw [h12, had, Pi.add_apply, h1, h2]; rfl
      map_smul' := fun s ψ_form ↦ by
        rw [RingHom.id_apply, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        change ⟪(hf_mem₂ j).toLp (f j), (hψ_mem₂ (s • ψ_form) j).toLp ((s • ψ_form).val j)⟫_ℂ =
          s * ⟪(hf_mem₂ j).toLp (f j), (hψ_mem₂ ψ_form j).toLp (ψ_form.val j)⟫_ℂ
        rw [← inner_smul_right]
        refine congrArg _ (Lp.ext ?_)
        filter_upwards [(hψ_mem₂ (s • ψ_form) j).coeFn_toLp,
          Lp.coeFn_smul s ((hψ_mem₂ ψ_form j).toLp _),
          (hψ_mem₂ ψ_form j).coeFn_toLp] with z hs hsm hz
        rw [hs, hsm, Pi.smul_apply, hz]; rfl }
  let V := LinearMap.range T
  let Vbar := V.topologicalClosure
  let e : c2CompactOneFormsOn ι D →ₗ[ℂ] Vbar :=
    T.codRestrict Vbar fun ψ_form ↦ V.le_topologicalClosure (LinearMap.mem_range_self T ψ_form)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun U hU ↦ by
    rw [nhds_induced] at hU
    obtain ⟨W, hW_nhds, hWU⟩ := hU
    obtain ⟨_, hw_W, ψ_form, rfl⟩ := mem_closure_iff_nhds.1 y.property W hW_nhds
    exact ⟨e ψ_form, hWU hw_W, ⟨ψ_form, rfl⟩⟩
  have hL_bound (ψ_form : c2CompactOneFormsOn ι D) :
      ‖L ψ_form‖ ≤ √((1 + ε) * I_D) * ‖e ψ_form‖ := by
    have hL_eq : L ψ_form =
        ∑ j : ι, ∫ z in D, conj (f j z) * ψ_form.val j z * Real.exp (-φ₂ z) ∂μ :=
      sum_congr rfl fun j _ ↦ inner_toLp_expWeightMeasure_restrict hD hφ₂_c2.continuousOn
        (hf_mem₂ j) (hψ_mem₂ ψ_form j)
    have he_norm : ‖e ψ_form‖ =
        √(∫ z in D, ‖weightedDelBarAdjOne φ₂ ψ_form.val z‖ ^ 2 * Real.exp (-φ₃ z) ∂μ) := by
      have hsq : ‖(e ψ_form : Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₁)))‖ ^ 2 =
          ∫ z in D, ‖weightedDelBarAdjOne φ₂ ψ_form.val z‖ ^ 2 * Real.exp (-φ₃ z) ∂μ := by
        change ‖(hT_mem ψ_form).toLp _‖ ^ 2 = _
        rw [norm_toLp_expWeightMeasure_restrict_sq hD hφ₁_c2.continuousOn (hT_mem ψ_form)]
        refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
        rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          ← Real.exp_natCast_mul]
        have hexp : Real.exp (2 * -ψ z) * Real.exp (-φ₁ z) = Real.exp (-φ₃ z) := by
          rw [← Real.exp_add]; congr 1; dsimp [φ₁, φ₃]; ring
        linear_combination ‖weightedDelBarAdjOne φ₂ ψ_form.val z‖ ^ 2 * hexp
      rw [← Real.sqrt_sq (norm_nonneg (e ψ_form)),
        show ‖e ψ_form‖ = ‖(e ψ_form : Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₁)))‖
          from rfl, hsq]
    rw [hL_eq, he_norm]
    exact hcoercive ψ_form
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ √((1 + ε) * I_D) :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg _) hL_bound
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let U_lp : Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₁)) := U_sub.val
  let u : (ι → ℂ) → ℂ := (U_lp : (ι → ℂ) → ℂ)
  have hu_mem : MemLp u 2 (expWeightMeasure (μ.restrict D) (D.indicator φ₁)) := Lp.memLp U_lp
  obtain ⟨hu_meas, hu_int⟩ :=
    (memLp_two_expWeightMeasure_restrict_iff hD hφ₁_c2.continuousOn).1 hu_mem
  have hU_eq_toLp : U_lp = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
  have hU_norm_sq : ∫ z in D, ‖u z‖ ^ 2 * Real.exp (-(φ z + ρ₁ z)) ∂μ ≤ (1 + ε) * I_D := by
    change ∫ z in D, ‖u z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ ≤ (1 + ε) * I_D
    rw [← norm_toLp_expWeightMeasure_restrict_sq hD hφ₁_c2.continuousOn hu_mem, ← hU_eq_toLp]
    have hnorm : ‖U_lp‖ ≤ √((1 + ε) * I_D) :=
      (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
      (Real.sq_sqrt (mul_nonneg (by positivity) hI_D_nn))
  have hpair_id (ψ_form : c2CompactOneFormsOn ι D) :
      ∫ z in D, conj (u z) * weightedDelBarAdjOne φ₂ ψ_form.val z * Real.exp (-φ₂ z) ∂μ =
        ∑ j : ι, ∫ z in D, conj (f j z) * ψ_form.val j z * Real.exp (-φ₂ z) ∂μ := by
    have h1 : ⟪U_sub, e ψ_form⟫_ℂ = L ψ_form :=
      (InnerProductSpace.toDual_symm_apply.trans
        (LinearMap.extendOfNorm_eq he_dense ⟨√((1 + ε) * I_D), hL_bound⟩ ψ_form))
    have hLHS : ⟪U_sub, e ψ_form⟫_ℂ =
        ∫ z in D, conj (u z) * weightedDelBarAdjOne φ₂ ψ_form.val z * Real.exp (-φ₂ z) ∂μ := by
      change ⟪U_lp, (hT_mem ψ_form).toLp _⟫_ℂ = _
      rw [hU_eq_toLp, inner_toLp_expWeightMeasure_restrict hD hφ₁_c2.continuousOn]
      refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
      have hexp : (Real.exp (-ψ z) : ℂ) * (Real.exp (-φ₁ z) : ℂ) = (Real.exp (-φ₂ z) : ℂ) := by
        rw [← ofReal_mul, ← Real.exp_add]; congr 2; dsimp [φ₁, φ₂]; ring
      linear_combination conj (u z) * weightedDelBarAdjOne φ₂ ψ_form.val z * hexp
    have hRHS : L ψ_form =
        ∑ j : ι, ∫ z in D, conj (f j z) * ψ_form.val j z * Real.exp (-φ₂ z) ∂μ :=
      sum_congr rfl fun j _ ↦ inner_toLp_expWeightMeasure_restrict hD hφ₂_c2.continuousOn
        (hf_mem₂ j) (hψ_mem₂ ψ_form j)
    exact hLHS.symm.trans (h1.trans hRHS)
  have hu_weak : HasWeakDelBarOn μ D u f := by
    refine ⟨locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hD hφ₁_c2.continuousOn hu_meas
      hu_int, hf_closed.locallyIntegrableOn, fun η hη hηc hηD j₀ ↦ ?_⟩
    let ψ_fn : ι → (ι → ℂ) → ℂ := fun j y ↦
      if j = j₀ then D.indicator (fun t ↦ (Real.exp (φ₂ t) : ℂ) * conj (η t)) y else 0
    have hψ_mem : ψ_fn ∈ c2CompactOneFormsOn ι D := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [ψ_fn, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := contDiff_indicator_exp_mul hD hφ₂_c2
          ((conjCLE.contDiff.comp hη).of_le (by simp)) (hηc.comp_left (map_zero _))
          ((tsupport_comp_subset (map_zero _) η).trans hηD)
        exact ⟨h1, h2, h3.trans ((tsupport_comp_subset (map_zero _) η).trans hηD)⟩
      · simp only [ψ_fn, hj, ↓reduceIte]; exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    have hid := congrArg conj (hpair_id ⟨ψ_fn, hψ_mem⟩)
    have hL_conj : conj (∫ z in D, conj (u z) * weightedDelBarAdjOne φ₂ ψ_fn z *
          Real.exp (-φ₂ z) ∂μ) = -∫ z, u z * conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ := by
      rw [← integral_conj, ← integral_neg]
      have hset : ∫ z in D, conj (conj (u z) * weightedDelBarAdjOne φ₂ ψ_fn z *
            Real.exp (-φ₂ z)) ∂μ =
          ∫ z in D, -(u z * conjWirtingerDeriv η z (Pi.single j₀ 1)) ∂μ :=
        setIntegral_congr_fun hD.measurableSet fun z hz ↦ by
          have hpt := weightedDelBarAdjOne_single_exp_mul_conj_on hD hφ₂_c2 hη j₀ hz
          simp only [ψ_fn, map_mul, conj_conj, conj_ofReal]
          linear_combination u z * hpt
      rw [hset]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ tsupport η := fun hm ↦ hz (hηD hm)
        rw [(notMem_tsupport_iff_eventuallyEq.1 hnot).conjWirtingerDeriv_eq,
          conjWirtingerDeriv_apply]
        simp
    have hR_conj : conj (∑ j : ι, ∫ z in D, conj (f j z) * ψ_fn j z * Real.exp (-φ₂ z) ∂μ) =
        ∫ z, f j₀ z * η z ∂μ := by
      rw [sum_eq_single j₀ (fun j _ hj ↦ by simp [ψ_fn, hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h), ← integral_conj]
      have hset : ∫ z in D, conj (conj (f j₀ z) * ψ_fn j₀ z * Real.exp (-φ₂ z)) ∂μ =
          ∫ z in D, f j₀ z * η z ∂μ :=
        setIntegral_congr_fun hD.measurableSet fun z hz ↦ by
          simp only [ψ_fn, ↓reduceIte, indicator_of_mem hz, map_mul, conj_conj, conj_ofReal]
          have hexp : (Real.exp (φ₂ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) = 1 := by
            rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
          linear_combination f j₀ z * η z * hexp
      rw [hset]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ tsupport η := fun hm ↦ hz (hηD hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hL_conj, hR_conj] at hid
    exact neg_eq_iff_eq_neg.1 hid
  exact ⟨ρ₁, u, hρ₁_c2, fun z _ ↦ hρ₁_nn z, fun z _ hle ↦ hρ₁_zero z hle, hu_meas, hu_weak,
    hu_int, hU_norm_sq⟩

end ExhaustedDomainHormander

end Complex
