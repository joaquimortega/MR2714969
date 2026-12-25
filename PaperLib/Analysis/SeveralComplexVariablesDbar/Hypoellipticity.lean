/-
From PaperLib (https://github.com/google-deepmind/formal-papers, commit da9b15a), by The Formal
Papers Authors, Apache 2.0 license. Modified in this repository: see VENDORED.md.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity

import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Pompeiu.Lp
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Polydisc
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Interior `C^∞` Hypoellipticity, Kohn Canonical Projection, and Dimension-One `L²` Sharpness

Foundations (under standard Lean axioms) for the `(0, 1)` Cauchy--Riemann operator `∂̄` on arbitrary
open subsets
`Ω ⊆ ι → ℂ`: interior `C^∞` hypoellipticity, Kohn canonical orthogonal projection and uniqueness,
the dimension-one Cauchy--Pompeiu `L²` base case on open discs, and the flat-weight (`φ ≡ 0`) `L²`
sharpness obstruction on `Fin 1 → ℂ`.

## Main declarations

* `Complex.exists_contDiffOn_ae_eq_of_hasWeakDelBarOn`: interior `C^∞` hypoellipticity for
  `(0, 1)`-`∂̄` on arbitrary open sets `Ω ⊆ ι → ℂ`.
* `Complex.exists_hasWeakDelBarOn_orthogonal_of_hasWeakDelBarOn`,
  `Complex.ae_eq_of_hasWeakDelBarOn_orthogonal`,
  `Complex.eqOn_of_contDiffOn_dbar_orthogonal`: Kohn canonical orthogonal projection and
  almost-everywhere / pointwise uniqueness on arbitrary open sets `Ω ⊆ ι → ℂ`.
* `Complex.exists_hasWeakDelBarOn_cauchyPompeiu_ball_fin_one`,
  `Complex.exists_hasWeakDelBarOn_weighted_ball_fin_one`: proved under standard Lean axioms,
  dimension-one unweighted and
  weighted `L²` Cauchy--Pompeiu `∂̄`-solvability on open discs in `Fin 1 → ℂ`.
* `Complex.not_exists_l2_hasWeakDelBarOn_univ_of_integral_ne_zero`,
  `Complex.exists_isWeakDelBarClosedOn_fin_one_not_exists_l2_primitive`: flat-weight `L²`
  sharpness obstruction on `Fin 1 → ℂ` and an explicit smooth compactly supported witness.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

private lemma continuous_conjWirtingerDeriv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ 1 ψ) (j : ι) :
    Continuous fun z ↦ conjWirtingerDeriv ψ z (Pi.single j 1) := by
  have hdf := hψ.continuous_fderiv one_ne_zero
  simp only [conjWirtingerDeriv_apply]
  exact ((hdf.clm_apply continuous_const).add
    ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹

/-! ### Interior `C^∞` Hypoellipticity for `(0, 1)`-`∂̄` on Open Sets -/

section InteriorHypoellipticity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

private lemma exists_local_contDiffOn_ae_eq_of_hasWeakDelBarOn {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω)
    {u : (ι → ℂ) → ℂ} (hu : HasWeakDelBarOn μ Ω u f) (x : Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x.val r ⊆ Ω ∧
      ∃ v : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ v (ball x.val r) ∧
        (∀ z ∈ ball x.val r, ∀ j : ι, conjWirtingerDeriv v z (Pi.single j 1) = f j z) ∧
        v =ᵐ[μ.restrict (ball x.val r)] u := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x.val x.property
  have hpi : ball x.val r = univ.pi fun i ↦ ball (x.val i) r := ball_pi x.val hr
  obtain ⟨w, hw_sm, hw_dbar⟩ := exists_contDiffOn_conjWirtingerDeriv_apply_single_eq_of_polydisc
    (fun j ↦ (hf_sm j).mono (hpi ▸ hsub))
    (fun z hz i j ↦ isDelBarClosedOn_iff.mp hf_cl z (hsub (hpi.symm ▸ hz)) i j)
  rw [← hpi] at hw_sm hw_dbar
  have hw_weak : HasWeakDelBarOn μ (ball x.val r) w f :=
    (hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_ball (hw_sm.of_le (by simp))).congr_ae_deriv
      isOpen_ball fun j ↦ (ae_restrict_iff' measurableSet_ball).mpr
        (ae_of_all _ fun z hz ↦ hw_dbar z hz j)
  have hdiff_weak : HasWeakDelBarOn μ (ball x.val r) (u - w) 0 := by
    simpa only [sub_self] using (hu.mono hsub).sub hw_weak
  obtain ⟨h, hh_diff, hh_ae⟩ := hdiff_weak.exists_differentiableOn_ae_eq isOpen_ball
  refine ⟨r, hr, hsub, w + h,
    hw_sm.add ((hh_diff.contDiffOn_of_finiteDimensional (n := ∞) isOpen_ball).restrict_scalars ℝ),
    fun z hz j ↦ ?_, ?_⟩
  · have hnhds := isOpen_ball.mem_nhds hz
    have hwd : DifferentiableAt ℝ w z := (hw_sm.contDiffAt hnhds).differentiableAt (by simp)
    have hhd : DifferentiableAt ℂ h z := (hh_diff z hz).differentiableAt hnhds
    change conjWirtingerDeriv (w + h) z (Pi.single j 1) = f j z
    rw [conjWirtingerDeriv_add hwd (hhd.restrictScalars ℝ), hhd.conjWirtingerDeriv_eq_zero,
      add_apply, zero_apply, add_zero, hw_dbar z hz j]
  · filter_upwards [hh_ae] with z hz
    dsimp only [Pi.add_apply]; dsimp only [Pi.sub_apply] at hz; linear_combination -hz

/-- **Interior `C^∞` hypoellipticity for `(0, 1)`-`∂̄` on arbitrary open sets `Ω ⊆ ι → ℂ`.**
Every distributional solution `u` of `∂̄u = f` on an open set `Ω ⊆ ι → ℂ` with smooth `∂̄`-closed
right-hand side `f` agrees `μ`-almost everywhere on `Ω` with a `C^∞` classical solution `v` on
`Ω`. -/
theorem exists_contDiffOn_ae_eq_of_hasWeakDelBarOn {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω)
    {u : (ι → ℂ) → ℂ} (hu : HasWeakDelBarOn μ Ω u f) :
    ∃ v : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ z ∈ Ω, ∀ j : ι, conjWirtingerDeriv v z (Pi.single j 1) = f j z) ∧
      v =ᵐ[μ.restrict Ω] u := by
  classical
  choose r hr hsub vloc hv_sm hv_dbar hv_ae using
    exists_local_contDiffOn_ae_eq_of_hasWeakDelBarOn hΩ hf_sm hf_cl hu
  have hoverlap : ∀ x y : Ω, EqOn (vloc x) (vloc y) (ball x.val (r x) ∩ ball y.val (r y)) :=
    fun x y ↦ by
      have hae_x : vloc x =ᵐ[μ.restrict (ball x.val (r x) ∩ ball y.val (r y))] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hv_ae x)
      have hae_y : vloc y =ᵐ[μ.restrict (ball x.val (r x) ∩ ball y.val (r y))] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hv_ae y)
      exact Measure.eqOn_open_of_ae_eq (hae_x.trans hae_y.symm) (isOpen_ball.inter isOpen_ball)
        ((hv_sm x).continuousOn.mono inter_subset_left)
        ((hv_sm y).continuousOn.mono inter_subset_right)
  let v : (ι → ℂ) → ℂ := fun z ↦ if hz : z ∈ Ω then vloc ⟨z, hz⟩ z else 0
  have hv_eqOn : ∀ x : Ω, EqOn v (vloc x) (ball x.val (r x)) := fun x z hz ↦ by
    have hzΩ : z ∈ Ω := hsub x hz
    simp only [v, hzΩ, ↓reduceDIte]
    exact hoverlap ⟨z, hzΩ⟩ x ⟨mem_ball_self (hr ⟨z, hzΩ⟩), hz⟩
  refine ⟨v, contDiffOn_of_locally_contDiffOn fun z hz ↦
    ⟨ball z (r ⟨z, hz⟩), isOpen_ball, mem_ball_self (hr ⟨z, hz⟩),
      ((hv_sm ⟨z, hz⟩).congr (hv_eqOn ⟨z, hz⟩)).mono inter_subset_right⟩,
    fun z hz j ↦ ?_, ?_⟩
  · have hev : v =ᶠ[𝓝 z] vloc ⟨z, hz⟩ :=
      (hv_eqOn ⟨z, hz⟩).eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hr ⟨z, hz⟩)))
    rw [hev.conjWirtingerDeriv_eq, hv_dbar ⟨z, hz⟩ z (mem_ball_self (hr ⟨z, hz⟩)) j]
  · obtain ⟨S, hSc, hSU⟩ :=
      isOpen_iUnion_countable (fun x : Ω ↦ ball x.val (r x)) fun _ ↦ isOpen_ball
    have hΩ_eq : Ω = ⋃ x ∈ S, ball x.val (r x) := hSU.symm ▸ Subset.antisymm
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩) (iUnion_subset hsub)
    rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet, ae_iff, hΩ_eq]
    have hset : {z | ¬(z ∈ ⋃ x ∈ S, ball x.val (r x) → v z = u z)} =
        ⋃ x ∈ S, {z | z ∈ ball x.val (r x) ∧ v z ≠ u z} := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, not_imp, exists_prop]
      exact ⟨fun ⟨⟨x, hxS, hxb⟩, hne⟩ ↦ ⟨x, hxS, hxb, hne⟩,
        fun ⟨x, hxS, hxb, hne⟩ ↦ ⟨⟨x, hxS, hxb⟩, hne⟩⟩
    rw [hset, measure_biUnion_null_iff hSc]
    intro x _
    have h1 : v =ᵐ[μ.restrict (ball x.val (r x))] vloc x :=
      (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun z hz ↦ hv_eqOn x hz)
    have hcongr : v =ᵐ[μ.restrict (ball x.val (r x))] u := h1.trans (hv_ae x)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at hcongr
    simpa [not_imp] using hcongr

end InteriorHypoellipticity

/-! ### Kohn Canonical Orthogonal Projection on Open Sets -/

section IndicatorWeightHelpers

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma measurable_indicator_of_continuousOn {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ Ω) : Measurable (Ω.indicator φ) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have heq : Ω.indicator φ ⁻¹' U = (Ω ∩ φ ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Ωᶜ else ∅) := by
    ext z; by_cases hz : z ∈ Ω <;> simp [hz]
  rw [heq]
  refine (hφ.isOpen_inter_preimage hΩ hU).measurableSet.union ?_
  split_ifs
  · exact hΩ.measurableSet.compl
  · exact MeasurableSet.empty

private lemma integrableOn_exp_neg_iff_indicator {μ : Measure E} {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} {g : E → ℂ} :
    IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) Ω μ ↔
      Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-Ω.indicator φ z)) (μ.restrict Ω) :=
  integrable_congr ((ae_restrict_iff' hΩ.measurableSet).mpr
    (ae_of_all _ fun z hz ↦ by simp [indicator_of_mem hz]))

private lemma locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {Ω : Set E} (hΩ : IsOpen Ω) {φ : E → ℝ} (hφ : ContinuousOn φ Ω)
    {g : E → ℂ} (hg_meas : AEStronglyMeasurable g (μ.restrict Ω))
    (hg_int : IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    LocallyIntegrableOn g Ω μ := fun x hx ↦ by
  obtain ⟨U, ⟨hxU, hUo⟩, hU_lt⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_opens x)
  obtain ⟨V, hVo, hxV, hVb⟩ := mem_nhdsWithin.mp <|
    (hφ x hx).eventually (gt_mem_nhds (lt_add_one (φ x)))
  let W := U ∩ V ∩ Ω
  have hWo : IsOpen W := (hUo.inter hVo).inter hΩ
  have hW_lt : μ W < ⊤ := (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hU_lt
  refine ⟨W, mem_nhdsWithin.mpr ⟨W, hWo, ⟨⟨hxU, hxV⟩, hx⟩, inter_subset_left⟩, ?_⟩
  refine ((integrableOn_const (C := (1 : ℝ)) hW_lt.ne (by simp)).add
    ((hg_int.mono_set inter_subset_right).const_mul (Real.exp (φ x + 1)))).mono'
    (hg_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
  filter_upwards [ae_restrict_mem hWo.measurableSet] with z hz
  have hzφ : φ z < φ x + 1 := hVb ⟨hz.1.2, hz.2⟩
  have hexp : 1 ≤ Real.exp (φ x + 1) * Real.exp (-φ z) :=
    Real.exp_add (φ x + 1) (-φ z) ▸ Real.one_le_exp (by linarith)
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g z‖ - 1), sq_nonneg ‖g z‖]

end IndicatorWeightHelpers

section KohnCanonicalProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

private lemma memLp_weighted_test_deriv {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ : (ι → ℂ) → ℝ}
    (hφ : ContinuousOn φ Ω) {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (j : ι) :
    MemLp (fun z ↦ (Real.exp (Ω.indicator φ z) : ℂ) *
      conj (conjWirtingerDeriv ψ z (Pi.single j 1))) 2
      (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)) := by
  have hφ_meas : Measurable (Ω.indicator φ) := measurable_indicator_of_continuousOn hΩ hφ
  let dψ : (ι → ℂ) → ℂ := fun z ↦ conjWirtingerDeriv ψ z (Pi.single j 1)
  have hdψ_cont : Continuous dψ := continuous_conjWirtingerDeriv_single (hψ.of_le (by simp)) j
  have hdψ_supp : tsupport dψ ⊆ tsupport ψ :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz <| by
      change conjWirtingerDeriv ψ z (Pi.single j 1) = 0
      rw [(notMem_tsupport_iff_eventuallyEq.mp h).conjWirtingerDeriv_eq,
        conjWirtingerDeriv_apply]; simp) (isClosed_tsupport ψ)
  have hdψ_cpt : HasCompactSupport dψ := hψc.of_isClosed_subset (isClosed_tsupport _) hdψ_supp
  rw [memLp_two_expWeightMeasure_iff hφ_meas]
  refine ⟨((ofRealCLM.continuous.measurable.comp
      (Real.continuous_exp.measurable.comp hφ_meas)).aestronglyMeasurable.mul
      (conjCLE.continuous.comp hdψ_cont).aestronglyMeasurable), ?_⟩
  have hK_sub : tsupport dψ ⊆ Ω := hdψ_supp.trans hψΩ
  have hint_all : Integrable (fun z ↦ ‖dψ z‖ ^ 2 * Real.exp (Ω.indicator φ z)) (μ.restrict Ω) := by
    have heq : (fun z ↦ ‖dψ z‖ ^ 2 * Real.exp (Ω.indicator φ z)) =
        (tsupport dψ).indicator (fun z ↦ ‖dψ z‖ ^ 2 * Real.exp (φ z)) := by
      ext z; by_cases hz : z ∈ tsupport dψ
      · simp [indicator_of_mem hz, indicator_of_mem (hK_sub hz)]
      · simp [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    rw [heq, integrable_indicator_iff (isClosed_tsupport dψ).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport dψ).measurableSet,
      inter_eq_self_of_subset_left hK_sub]
    exact ((hdψ_cont.norm.pow 2).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hφ.mono hK_sub))).integrableOn_compact
      hdψ_cpt.isCompact
  refine hint_all.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_conj, mul_pow]
  have hexp : Real.exp (Ω.indicator φ z) * Real.exp (-Ω.indicator φ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -‖dψ z‖ ^ 2 * Real.exp (Ω.indicator φ z) * hexp

private lemma inner_weighted_test_deriv {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ : (ι → ℂ) → ℝ}
    (hφ : ContinuousOn φ Ω) {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (j : ι)
    (x : Lp ℂ 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ))) :
    ⟪(memLp_weighted_test_deriv (μ := μ) hΩ hφ hψ hψc hψΩ j).toLp _, x⟫_ℂ =
      ∫ z, x z * conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ := by
  have hφ_meas : Measurable (Ω.indicator φ) := measurable_indicator_of_continuousOn hΩ hφ
  have hx_eq : x = (Lp.memLp x).toLp (x : (ι → ℂ) → ℂ) := Lp.ext (Lp.memLp x).coeFn_toLp.symm
  conv_lhs => rw [hx_eq]
  rw [inner_toLp_expWeightMeasure hφ_meas]
  have hpt : ∀ z, conj ((Real.exp (Ω.indicator φ z) : ℂ) *
      conj (conjWirtingerDeriv ψ z (Pi.single j 1))) * x z * Real.exp (-Ω.indicator φ z) =
      x z * conjWirtingerDeriv ψ z (Pi.single j 1) := fun z ↦ by
    simp only [map_mul, conj_ofReal, conj_conj]
    have hexp : (Real.exp (Ω.indicator φ z) : ℂ) * (Real.exp (-Ω.indicator φ z) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination x z * conjWirtingerDeriv ψ z (Pi.single j 1) * hexp
  simp_rw [hpt]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  rw [(notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hψΩ hm)).conjWirtingerDeriv_eq,
    conjWirtingerDeriv_apply]; simp

/-- **Kohn canonical orthogonal projection on arbitrary open sets `Ω ⊆ ι → ℂ`.**
Given an open set `Ω ⊆ ι → ℂ`, a weight `φ` continuous on `Ω`, and a distributional `∂̄`-solution
`u₀` on `Ω` with finite weighted `L²` norm `∫ z in Ω, ‖u₀ z‖² e^{-φ(z)} dμ < ∞`, orthogonal
projection modulo the closed Bergman subspace of holomorphic `L²(Ω, e^{-φ} dμ)` functions produces
a distributional `∂̄`-solution `u` on `Ω` that is orthogonal to every holomorphic function in
`L²(Ω, e^{-φ} dμ)` and has weighted `L²` norm no greater than `u₀`. -/
theorem exists_hasWeakDelBarOn_orthogonal_of_hasWeakDelBarOn {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ Ω) {f : ι → (ι → ℂ) → ℂ} {u₀ : (ι → ℂ) → ℂ}
    (hu₀ : HasWeakDelBarOn μ Ω u₀ f)
    (hu₀_int : IntegrableOn (fun z ↦ ‖u₀ z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      (∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
        ∫ z in Ω, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z in Ω, ‖u₀ z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  let φ_ext : (ι → ℂ) → ℝ := Ω.indicator φ
  have hφ_meas : Measurable φ_ext := measurable_indicator_of_continuousOn hΩ hφ
  let ν : Measure (ι → ℂ) := expWeightMeasure (μ.restrict Ω) φ_ext
  have hA_loc : ∀ x : Lp ℂ 2 ν, LocallyIntegrableOn (x : (ι → ℂ) → ℂ) Ω μ := fun x ↦ by
    obtain ⟨hm, hint⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).mp (Lp.memLp x)
    exact locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hΩ hφ hm
      ((integrableOn_exp_neg_iff_indicator hΩ).mpr hint)
  let A : Submodule ℂ (Lp ℂ 2 ν) :=
    { carrier := {x | HasWeakDelBarOn μ Ω (x : (ι → ℂ) → ℂ) 0}
      zero_mem' := (hasWeakDelBarOn_zero μ Ω).congr_ae hΩ
        (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp (Lp.coeFn_zero ℂ 2 ν)))
      add_mem' := fun {x y} hx hy ↦ by
        have hsum : HasWeakDelBarOn μ Ω ((x : (ι → ℂ) → ℂ) + (y : (ι → ℂ) → ℂ)) 0 := by
          simpa only [add_zero] using hx.add hy
        exact hsum.congr_ae hΩ
          (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp (Lp.coeFn_add x y)))
      smul_mem' := fun c {x} hx ↦ by
        have hsm : HasWeakDelBarOn μ Ω (c • (x : (ι → ℂ) → ℂ)) 0 := by
          simpa only [smul_zero] using hx.const_smul c
        exact hsm.congr_ae hΩ
          (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp (Lp.coeFn_smul c x))) }
  have hA_closed : IsClosed (A : Set (Lp ℂ 2 ν)) := by
    rw [show (A : Set (Lp ℂ 2 ν)) =
        ⋂ (ψ : (ι → ℂ) → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
          (hψΩ : tsupport ψ ⊆ Ω) (j : ι),
          (innerSL ℂ ((memLp_weighted_test_deriv (μ := μ) hΩ hφ hψ hψc hψΩ j).toLp _)).ker by
      ext x
      simp only [SetLike.mem_coe, mem_iInter, LinearMap.mem_ker, coe_coe, innerSL_apply_apply]
      refine ⟨fun hx ψ hψ hψc hψΩ j ↦ ?_, fun hx ↦ ⟨hA_loc x, fun _ ↦ locallyIntegrableOn_zero,
        fun ψ hψ hψc hψΩ j ↦ ?_⟩⟩
      · rw [inner_weighted_test_deriv hΩ hφ hψ hψc hψΩ j x]
        simpa using hx.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψΩ j
      · rw [← inner_weighted_test_deriv hΩ hφ hψ hψc hψΩ j x, hx ψ hψ hψc hψΩ j]; simp]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ContinuousLinearMap.isClosed_ker _
  have : CompleteSpace A := hA_closed.completeSpace_coe
  have hu₀_mem : MemLp u₀ 2 ν := (memLp_two_expWeightMeasure_iff hφ_meas).mpr
    ⟨hu₀.locallyIntegrableOn.aestronglyMeasurable,
      (integrableOn_exp_neg_iff_indicator hΩ).mp hu₀_int⟩
  let u₀_lp : Lp ℂ 2 ν := hu₀_mem.toLp u₀
  let h_lp : Lp ℂ 2 ν := A.starProjection u₀_lp
  let u_lp : Lp ℂ 2 ν := u₀_lp - h_lp
  let u : (ι → ℂ) → ℂ := (u_lp : (ι → ℂ) → ℂ)
  have hu_mem : MemLp u 2 ν := Lp.memLp u_lp
  have hu_eq_toLp : u_lp = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
  have hcongr_sq : ∀ {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 ν),
      ∫ z in Ω, ‖g z‖ ^ 2 * Real.exp (-φ z) ∂μ = ‖hg.toLp g‖ ^ 2 := fun {g} hg ↦ by
    rw [norm_toLp_expWeightMeasure_sq hφ_meas hg]
    exact setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ by simp [φ_ext, indicator_of_mem hz]
  refine ⟨u, ?_, (integrableOn_exp_neg_iff_indicator hΩ).mpr
    ((memLp_two_expWeightMeasure_iff hφ_meas).mp hu_mem).2, fun h hh hh_int ↦ ?_, ?_⟩
  · have hdiff : HasWeakDelBarOn μ Ω (u₀ - (h_lp : (ι → ℂ) → ℂ)) f := by
      simpa only [sub_zero] using hu₀.sub (A.starProjection_apply_mem u₀_lp)
    refine hdiff.congr_ae hΩ ((ae_expWeightMeasure_iff hφ_meas).mp ?_)
    filter_upwards [Lp.coeFn_sub u₀_lp h_lp, hu₀_mem.coeFn_toLp] with z hzsub hzu₀
    change u₀ z - h_lp z = u_lp z; rw [hzsub, Pi.sub_apply, hzu₀]
  · have hh_mem : MemLp h 2 ν := (memLp_two_expWeightMeasure_iff hφ_meas).mpr
      ⟨hh.continuousOn.aestronglyMeasurable hΩ.measurableSet,
        (integrableOn_exp_neg_iff_indicator hΩ).mp hh_int⟩
    have hh_in_A : hh_mem.toLp h ∈ A :=
      (hh.hasWeakDelBarOn_zero (μ := μ) hΩ).congr_ae hΩ
        (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp hh_mem.coeFn_toLp))
    have h0 : ⟪u_lp, hh_mem.toLp h⟫_ℂ = 0 := A.starProjection_inner_eq_zero u₀_lp _ hh_in_A
    rw [hu_eq_toLp, inner_toLp_expWeightMeasure hφ_meas hu_mem hh_mem] at h0
    rw [← h0]
    exact setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ by simp [φ_ext, indicator_of_mem hz]
  · rw [hcongr_sq hu_mem, hcongr_sq hu₀_mem, ← hu_eq_toLp]
    have hpyth : ‖u_lp + h_lp‖ ^ 2 = ‖u_lp‖ ^ 2 + ‖h_lp‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u_lp h_lp
        (A.starProjection_inner_eq_zero u₀_lp h_lp (A.starProjection_apply_mem u₀_lp))
    rw [sub_add_cancel u₀_lp h_lp] at hpyth
    linarith [sq_nonneg ‖h_lp‖]

/-- **Almost-everywhere uniqueness of Kohn canonical `L²` `∂̄`-solutions on open sets.**
Any two weighted-`L²` distributional solutions `u₁, u₂` of `∂̄u = f` on open `Ω ⊆ ι → ℂ` that are
orthogonal in `L²(Ω, e^{-φ} dμ)` to all holomorphic `L²(Ω, e^{-φ} dμ)` functions agree `μ`-a.e. on
`Ω`. -/
theorem ae_eq_of_hasWeakDelBarOn_orthogonal {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ Ω) {f : ι → (ι → ℂ) → ℂ} {u₁ u₂ : (ι → ℂ) → ℂ}
    (hu₁ : HasWeakDelBarOn μ Ω u₁ f)
    (hu₁_int : IntegrableOn (fun z ↦ ‖u₁ z‖ ^ 2 * Real.exp (-φ z)) Ω μ)
    (hu₁_orth : ∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
      ∫ z in Ω, conj (u₁ z) * h z * Real.exp (-φ z) ∂μ = 0)
    (hu₂ : HasWeakDelBarOn μ Ω u₂ f)
    (hu₂_int : IntegrableOn (fun z ↦ ‖u₂ z‖ ^ 2 * Real.exp (-φ z)) Ω μ)
    (hu₂_orth : ∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
      ∫ z in Ω, conj (u₂ z) * h z * Real.exp (-φ z) ∂μ = 0) :
    u₁ =ᵐ[μ.restrict Ω] u₂ := by
  let φ_ext : (ι → ℂ) → ℝ := Ω.indicator φ
  have hφ_meas : Measurable φ_ext := measurable_indicator_of_continuousOn hΩ hφ
  let ν : Measure (ι → ℂ) := expWeightMeasure (μ.restrict Ω) φ_ext
  have hdiff_weak : HasWeakDelBarOn μ Ω (u₁ - u₂) 0 := by
    simpa only [sub_self] using hu₁.sub hu₂
  obtain ⟨h, hh_diff, hh_ae⟩ := hdiff_weak.exists_differentiableOn_ae_eq hΩ
  have hm₁ : MemLp u₁ 2 ν := (memLp_two_expWeightMeasure_iff hφ_meas).mpr
    ⟨hu₁.locallyIntegrableOn.aestronglyMeasurable,
      (integrableOn_exp_neg_iff_indicator hΩ).mp hu₁_int⟩
  have hm₂ : MemLp u₂ 2 ν := (memLp_two_expWeightMeasure_iff hφ_meas).mpr
    ⟨hu₂.locallyIntegrableOn.aestronglyMeasurable,
      (integrableOn_exp_neg_iff_indicator hΩ).mp hu₂_int⟩
  have hmh : MemLp h 2 ν := (hm₁.sub hm₂).ae_eq ((ae_expWeightMeasure_iff hφ_meas).mpr hh_ae)
  have hh_int : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ :=
    (integrableOn_exp_neg_iff_indicator hΩ).mpr ((memLp_two_expWeightMeasure_iff hφ_meas).mp hmh).2
  have heq_lp : hmh.toLp h = hm₁.toLp u₁ - hm₂.toLp u₂ := Lp.ext <| by
    filter_upwards [hmh.coeFn_toLp, Lp.coeFn_sub (hm₁.toLp u₁) (hm₂.toLp u₂), hm₁.coeFn_toLp,
      hm₂.coeFn_toLp, (ae_expWeightMeasure_iff hφ_meas).mpr hh_ae] with z hzh hzsub hz1 hz2 hdiff
    rw [hzh, hzsub, Pi.sub_apply, hz1, hz2, ← hdiff, Pi.sub_apply]
  have hcongr : ∀ g : (ι → ℂ) → ℂ,
      ∫ z in Ω, conj (g z) * h z * Real.exp (-φ_ext z) ∂μ =
        ∫ z in Ω, conj (g z) * h z * Real.exp (-φ z) ∂μ := fun g ↦
    setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ by simp [φ_ext, indicator_of_mem hz]
  have hlp0 : hmh.toLp h = 0 := inner_self_eq_zero.mp <| by
    rw [show ⟪hmh.toLp h, hmh.toLp h⟫_ℂ = ⟪hm₁.toLp u₁ - hm₂.toLp u₂, hmh.toLp h⟫_ℂ by rw [heq_lp],
      inner_sub_left, inner_toLp_expWeightMeasure hφ_meas hm₁ hmh,
      inner_toLp_expWeightMeasure hφ_meas hm₂ hmh, hcongr u₁, hcongr u₂,
      hu₁_orth h hh_diff hh_int, hu₂_orth h hh_diff hh_int, sub_zero]
  have hh0 : h =ᵐ[μ.restrict Ω] 0 := (ae_expWeightMeasure_iff hφ_meas).mp <| by
    filter_upwards [hmh.coeFn_toLp, Lp.coeFn_zero ℂ 2 ν] with z hz hz0; rw [← hz, hlp0, hz0]
  filter_upwards [hh_ae, hh0] with z hz hz0; exact sub_eq_zero.mp (hz.trans hz0)

/-- **Pointwise uniqueness of `C¹` Kohn canonical `L²` `∂̄`-solutions on open sets.**
Any two `C¹` solutions `u₁, u₂` of `∂u / ∂(conj z_j) = f j` on open `Ω ⊆ ι → ℂ` with finite
weighted `L²` norm that are orthogonal in `L²(Ω, e^{-φ} dμ)` to all holomorphic `L²(Ω, e^{-φ} dμ)`
functions coincide pointwise on `Ω`. -/
theorem eqOn_of_contDiffOn_dbar_orthogonal {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ Ω) {f : ι → (ι → ℂ) → ℂ} {u₁ u₂ : (ι → ℂ) → ℂ}
    (hu₁_c1 : ContDiffOn ℝ 1 u₁ Ω)
    (hu₁_dbar : ∀ z ∈ Ω, ∀ j : ι, conjWirtingerDeriv u₁ z (Pi.single j 1) = f j z)
    (hu₁_int : IntegrableOn (fun z ↦ ‖u₁ z‖ ^ 2 * Real.exp (-φ z)) Ω μ)
    (hu₁_orth : ∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
      ∫ z in Ω, conj (u₁ z) * h z * Real.exp (-φ z) ∂μ = 0)
    (hu₂_c1 : ContDiffOn ℝ 1 u₂ Ω)
    (hu₂_dbar : ∀ z ∈ Ω, ∀ j : ι, conjWirtingerDeriv u₂ z (Pi.single j 1) = f j z)
    (hu₂_int : IntegrableOn (fun z ↦ ‖u₂ z‖ ^ 2 * Real.exp (-φ z)) Ω μ)
    (hu₂_orth : ∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
      ∫ z in Ω, conj (u₂ z) * h z * Real.exp (-φ z) ∂μ = 0) :
    EqOn u₁ u₂ Ω :=
  Measure.eqOn_open_of_ae_eq
    (ae_eq_of_hasWeakDelBarOn_orthogonal hΩ hφ
      ((hasWeakDelBarOn_of_contDiffOn (μ := μ) hΩ hu₁_c1).congr_ae_deriv hΩ fun j ↦
        (ae_restrict_iff' hΩ.measurableSet).mpr (ae_of_all _ fun z hz ↦ hu₁_dbar z hz j))
      hu₁_int hu₁_orth
      ((hasWeakDelBarOn_of_contDiffOn (μ := μ) hΩ hu₂_c1).congr_ae_deriv hΩ fun j ↦
        (ae_restrict_iff' hΩ.measurableSet).mpr (ae_of_all _ fun z hz ↦ hu₂_dbar z hz j))
      hu₂_int hu₂_orth)
    hΩ hu₁_c1.continuousOn hu₂_c1.continuousOn

end KohnCanonicalProjection

/-! ### Dimension-One Cauchy--Pompeiu `L²` Base Case on Open Discs -/

section DimOneCauchyPompeiu

private lemma preimage_ball_funUnique (c : Fin 1 → ℂ) {R : ℝ} (hR : 0 < R) :
    MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' ball (c 0) R = ball c R := by
  ext z
  simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_ball, dist_eq_norm,
    pi_norm_lt_iff hR, Unique.forall_iff, Fin.default_eq_zero, Pi.sub_apply]

private lemma preimage_closedBall_funUnique (R : ℝ) (hR : 0 ≤ R) :
    MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' closedBall (0 : ℂ) R =
      closedBall (0 : Fin 1 → ℂ) R := by
  ext z
  simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg hR, Unique.forall_iff, Fin.default_eq_zero]

private lemma conjWirtingerDeriv_comp_funUnique_symm {ψ : (Fin 1 → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (w : ℂ) :
    conjWirtingerDeriv (fun t : ℂ ↦ ψ ((MeasurableEquiv.funUnique (Fin 1) ℂ).symm t)) w 1 =
      conjWirtingerDeriv ψ ((MeasurableEquiv.funUnique (Fin 1) ℂ).symm w) (Pi.single 0 1) := by
  let e : ℂ ≃L[ℝ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  have h1 : DifferentiableAt ℝ (ψ ∘ e) w := (hψ.comp e.contDiff).differentiable (by simp) w
  have h2 : DifferentiableAt ℝ ψ (e w) := hψ.differentiable (by simp) (e w)
  have hline : (fun t : ℂ ↦ (ψ ∘ e) (w + t • (1 : ℂ))) =
      fun t : ℂ ↦ ψ (e w + t • Pi.single 0 1) := by
    ext t; simp only [Function.comp_apply, smul_eq_mul, mul_one]
    congr 1; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [e]
  change conjWirtingerDeriv (ψ ∘ e) w 1 = conjWirtingerDeriv ψ (e w) (Pi.single 0 1)
  rw [conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line h1, hline,
    ← conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line h2]

/-- **Under standard Lean axioms, dimension-one Cauchy--Pompeiu `L²` `∂̄`-solvability on open
discs.**
For any center `c : Fin 1 → ℂ`, radius `R > 0`, and `L²(ball c R)` `(0, 1)`-family `f`, there
exists a distributional `∂̄`-primitive `u` on `ball c R` with
`∫ z in ball c R, ‖u z‖² ≤ (4 * R)² * ∫ z in ball c R, ‖f 0 z‖²`. -/
theorem exists_hasWeakDelBarOn_cauchyPompeiu_ball_fin_one (c : Fin 1 → ℂ) {R : ℝ} (hR : 0 < R)
    {f : Fin 1 → (Fin 1 → ℂ) → ℂ}
    (hf_meas : AEStronglyMeasurable (f 0) (volume.restrict (ball c R)))
    (hf_int : IntegrableOn (fun z ↦ ‖f 0 z‖ ^ 2) (ball c R) volume) :
    ∃ u : (Fin 1 → ℂ) → ℂ,
      HasWeakDelBarOn volume (ball c R) u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (ball c R) volume ∧
      ∫ z in ball c R, ‖u z‖ ^ 2 ≤ (4 * R) ^ 2 * ∫ z in ball c R, ‖f 0 z‖ ^ 2 := by
  let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  have hball_pre : e ⁻¹' ball (c 0) R = ball c R := preimage_ball_funUnique c hR
  have hball_symm : e.symm ⁻¹' ball c R = ball (c 0) R := by
    rw [← hball_pre, preimage_preimage]; simp
  have hmp_res : MeasurePreserving e (volume.restrict (ball c R))
      (volume.restrict (ball (c 0) R)) :=
    hball_pre ▸ hmp.restrict_preimage measurableSet_ball
  have hmp_symm_res : MeasurePreserving e.symm (volume.restrict (ball (c 0) R))
      (volume.restrict (ball c R)) :=
    hball_symm ▸ (hmp.symm e).restrict_preimage measurableSet_ball
  let f₁ : ℂ → ℂ := f 0 ∘ e.symm
  let g : ℂ → ℂ := (ball (c 0) R).indicator f₁
  have hf₁_mem : MemLp f₁ 2 (volume.restrict (ball (c 0) R)) :=
    ((memLp_two_iff_integrable_sq_norm hf_meas).mpr hf_int).comp_measurePreserving hmp_symm_res
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hr_coe : (r : ℝ) = R := rfl
  have hbc : ball (c 0) R ⊆ closedBall (c 0) (r : ℝ) := ball_subset_closedBall
  have hg_supp : support g ⊆ closedBall (c 0) (r : ℝ) :=
    Set.support_indicator_subset.trans hbc
  have hg_mem_cb : MemLp g 2 (volume.restrict (closedBall (c 0) (r : ℝ))) := by
    refine (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ?_
    rwa [hr_coe, Measure.restrict_restrict measurableSet_ball,
      inter_eq_self_of_subset_left ball_subset_closedBall]
  have hg_eLp_eq : eLpNorm g 2 (volume.restrict (closedBall (c 0) (r : ℝ))) =
      eLpNorm f₁ 2 (volume.restrict (ball (c 0) R)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet, hr_coe,
      Measure.restrict_restrict measurableSet_ball,
      inter_eq_self_of_subset_left ball_subset_closedBall]
  have hTg_mem_b : MemLp (cauchyTransform g) 2 (volume.restrict (ball (c 0) R)) :=
    (memLp_cauchyTransform (R := r) one_le_two hg_mem_cb hg_supp).mono_measure
      (Measure.restrict_mono hbc le_rfl)
  have hTg_sq_le : ∫ w in ball (c 0) R, ‖cauchyTransform g w‖ ^ 2 ≤
      (4 * R) ^ 2 * ∫ w in ball (c 0) R, ‖f₁ w‖ ^ 2 := by
    have hTg_eLp : eLpNorm (cauchyTransform g) 2 (volume.restrict (ball (c 0) R)) ≤
        (4 * r : ℝ≥0) * eLpNorm f₁ 2 (volume.restrict (ball (c 0) R)) := by
      have h2 := eLpNorm_cauchyTransform_le (f := g) (c := c 0) (r := r) (R := r) (p := 2)
        one_le_two hg_mem_cb.aestronglyMeasurable hg_supp
      rw [show (2 * (r + r) : ℝ≥0) = 4 * r by ring, hg_eLp_eq] at h2
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hbc le_rfl)).trans h2
    rw [← hTg_mem_b.norm_toLp_sq, Lp.norm_toLp, ← hf₁_mem.norm_toLp_sq, Lp.norm_toLp, ← mul_pow]
    have hle := (ENNReal.toReal_le_toReal hTg_mem_b.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hf₁_mem.eLpNorm_ne_top)).mpr hTg_eLp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat, hr_coe] at hle
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  let u : (Fin 1 → ℂ) → ℂ := cauchyTransform g ∘ e
  have hu_mem : MemLp u 2 (volume.restrict (ball c R)) := hTg_mem_b.comp_measurePreserving hmp_res
  have hg_int : Integrable g volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (c 0) (r : ℝ))) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have h1 := (integrable_indicator_iff measurableSet_closedBall).mpr
      (hg_mem_cb.integrable one_le_two)
    rwa [indicator_eq_self.mpr hg_supp] at h1
  refine ⟨u, ?_, (memLp_two_iff_integrable_sq_norm hu_mem.aestronglyMeasurable).mp hu_mem, ?_⟩
  · have : IsFiniteMeasure (volume.restrict (ball c R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    refine ⟨IntegrableOn.locallyIntegrableOn (hu_mem.integrable one_le_two), fun j ↦ ?_,
      fun ψ hψ hψc hψΩ j ↦ ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      exact IntegrableOn.locallyIntegrableOn
        (((memLp_two_iff_integrable_sq_norm hf_meas).mpr hf_int).integrable one_le_two)
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      let eC : ℂ ≃L[ℝ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
      let ψ₁ : ℂ → ℂ := fun w ↦ ψ (e.symm w)
      have hLHS : ∫ z, u z * conjWirtingerDeriv ψ z (Pi.single 0 1) =
          ∫ w, conjWirtingerDeriv ψ₁ w 1 • cauchyTransform g w := by
        rw [← hmp.integral_comp e.measurableEmbedding
          (fun w ↦ conjWirtingerDeriv ψ₁ w 1 • cauchyTransform g w)]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have hdw := conjWirtingerDeriv_comp_funUnique_symm hψ (e z)
        rw [show (MeasurableEquiv.funUnique (Fin 1) ℂ).symm (e z) = z from
          e.symm_apply_apply z] at hdw
        change u z * conjWirtingerDeriv ψ z (Pi.single 0 1) =
          conjWirtingerDeriv ψ₁ (e z) 1 • cauchyTransform g (e z)
        rw [hdw, smul_eq_mul, mul_comm]; rfl
      have hRHS : ∫ z, f 0 z * ψ z = ∫ w, ψ₁ w • g w := by
        rw [← hmp.integral_comp e.measurableEmbedding (fun w ↦ ψ₁ w • g w)]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        by_cases hz : z ∈ ball c R
        · simp [ψ₁, g, f₁, indicator_of_mem (mem_preimage.mp (hball_pre.symm ▸ hz)), mul_comm]
        · simp [ψ₁, image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hψΩ hm)]
      rw [hLHS, hRHS]
      exact integral_conjWirtingerDeriv_smul_cauchyTransform hg_int
        (hψc.comp_homeomorph eC.toHomeomorph) ((hψ.of_le (by simp)).comp eC.contDiff)
  · have hu_sq : ∫ z in ball c R, ‖u z‖ ^ 2 = ∫ w in ball (c 0) R, ‖cauchyTransform g w‖ ^ 2 := by
      simpa [u] using hmp_res.integral_comp e.measurableEmbedding
        (fun w ↦ ‖cauchyTransform g w‖ ^ 2)
    have hf_sq : ∫ z in ball c R, ‖f 0 z‖ ^ 2 = ∫ w in ball (c 0) R, ‖f₁ w‖ ^ 2 := by
      simpa [f₁] using hmp_res.integral_comp e.measurableEmbedding (fun w ↦ ‖f₁ w‖ ^ 2)
    rw [hu_sq, hf_sq]; exact hTg_sq_le

/-- **Weighted dimension-one Cauchy--Pompeiu `L²` `∂̄`-solvability on open discs.**
For any center `c : Fin 1 → ℂ`, radius `R > 0`, and measurable weight `φ` bounded between `m` and
`M` on `ball c R`, every weighted-`L²` `(0, 1)`-family `f` admits a distributional `∂̄`-primitive
`u` on `ball c R` with weighted `L²` bound
`∫ z in ball c R, ‖u z‖² e^{-φ z} ≤ e^{M - m} * (4 * R)² * ∫ z in ball c R, ‖f 0 z‖² e^{-φ z}`. -/
theorem exists_hasWeakDelBarOn_weighted_ball_fin_one (c : Fin 1 → ℂ) {R m M : ℝ} (hR : 0 < R)
    {φ : (Fin 1 → ℂ) → ℝ} (hφ_meas : AEMeasurable φ (volume.restrict (ball c R)))
    (hφ_bounds : ∀ z ∈ ball c R, m ≤ φ z ∧ φ z ≤ M)
    {f : Fin 1 → (Fin 1 → ℂ) → ℂ}
    (hf_meas : AEStronglyMeasurable (f 0) (volume.restrict (ball c R)))
    (hf_int : IntegrableOn (fun z ↦ ‖f 0 z‖ ^ 2 * Real.exp (-φ z)) (ball c R) volume) :
    ∃ u : (Fin 1 → ℂ) → ℂ,
      HasWeakDelBarOn volume (ball c R) u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) (ball c R) volume ∧
      ∫ z in ball c R, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤
        Real.exp (M - m) * (4 * R) ^ 2 * ∫ z in ball c R, ‖f 0 z‖ ^ 2 * Real.exp (-φ z) := by
  have hf_pt : ∀ᵐ z ∂volume.restrict (ball c R),
      ‖f 0 z‖ ^ 2 ≤ Real.exp M * (‖f 0 z‖ ^ 2 * Real.exp (-φ z)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mul_comm (Real.exp M), mul_assoc, ← Real.exp_add]
    nlinarith [sq_nonneg ‖f 0 z‖, Real.one_le_exp (by linarith [(hφ_bounds z hz).2] : 0 ≤ -φ z + M)]
  have hf_unw : IntegrableOn (fun z ↦ ‖f 0 z‖ ^ 2) (ball c R) volume :=
    (hf_int.const_mul (Real.exp M)).mono' (hf_meas.norm.pow 2)
      (hf_pt.mono fun z hz ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  obtain ⟨u, hu_weak, hu_unw, hu_est⟩ :=
    exists_hasWeakDelBarOn_cauchyPompeiu_ball_fin_one c hR hf_meas hf_unw
  have hu_pt : ∀ᵐ z ∂volume.restrict (ball c R),
      ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ Real.exp (-m) * ‖u z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mul_comm (Real.exp (-m))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hφ_bounds z hz).1))
      (sq_nonneg _)
  have hu_w : IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) (ball c R) volume :=
    (hu_unw.const_mul (Real.exp (-m))).mono'
      ((hu_weak.locallyIntegrableOn.aestronglyMeasurable.norm.pow 2).mul
        (Real.continuous_exp.measurable.comp_aemeasurable hφ_meas.neg).aestronglyMeasurable)
      (hu_pt.mono fun z hz ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)])
  refine ⟨u, hu_weak, hu_w, ?_⟩
  calc ∫ z in ball c R, ‖u z‖ ^ 2 * Real.exp (-φ z)
      ≤ Real.exp (-m) * ∫ z in ball c R, ‖u z‖ ^ 2 := by
        rw [← integral_const_mul]; exact integral_mono_ae hu_w (hu_unw.const_mul _) hu_pt
    _ ≤ Real.exp (-m) * ((4 * R) ^ 2 * ∫ z in ball c R, ‖f 0 z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu_est (Real.exp_pos _).le
    _ ≤ Real.exp (-m) * ((4 * R) ^ 2 *
          (Real.exp M * ∫ z in ball c R, ‖f 0 z‖ ^ 2 * Real.exp (-φ z))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (Real.exp_pos _).le
        rw [← integral_const_mul]; exact integral_mono_ae hf_unw (hf_int.const_mul _) hf_pt
    _ = Real.exp (M - m) * (4 * R) ^ 2 * ∫ z in ball c R, ‖f 0 z‖ ^ 2 * Real.exp (-φ z) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

end DimOneCauchyPompeiu

/-! ### Flat-Weight `L²` Sharpness Counterexample on `Fin 1 → ℂ` -/

section FlatWeightObstruction

private lemma volume_closedBall_fin_one (R : ℝ) (hR : 0 ≤ R) :
    (volume (closedBall (0 : Fin 1 → ℂ) R)).toReal = Real.pi * R ^ 2 := by
  have hvol : volume (closedBall (0 : Fin 1 → ℂ) R) = volume (closedBall (0 : ℂ) R) := by
    rw [← preimage_closedBall_funUnique R hR]
    exact (volume_preserving_funUnique (Fin 1) ℂ).measure_preimage
      measurableSet_closedBall.nullMeasurableSet
  rw [hvol, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma conjWirtingerDeriv_scale_real {ψ : (Fin 1 → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {r : ℝ} (z v : Fin 1 → ℂ) :
    conjWirtingerDeriv (fun y ↦ ψ (r • y)) z v = r • conjWirtingerDeriv ψ (r • z) v := by
  let S : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := r • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)
  have hfd : fderiv ℝ (fun y ↦ ψ (r • y)) z = (fderiv ℝ ψ (r • z)).comp S :=
    ((hψ.differentiable (by simp) (r • z)).hasFDerivAt.comp z S.hasFDerivAt).fderiv
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hfd]
  have hS : ∀ w : Fin 1 → ℂ, S w = r • w := fun _ ↦ rfl
  simp only [ContinuousLinearMap.comp_apply, hS, map_smul, smul_add, smul_comm (2 : ℂ)⁻¹ r,
    smul_comm I r]

private lemma norm_integral_le_of_scaled_bump {f : Fin 1 → (Fin 1 → ℂ) → ℂ} {u : (Fin 1 → ℂ) → ℂ}
    (hu_weak : HasWeakDelBarOn volume univ u f) (hu_l2 : Integrable (fun z ↦ ‖u z‖ ^ 2) volume)
    (χ : ContDiffBump (0 : Fin 1 → ℂ)) (hχ_in : χ.rIn = 1) (hχ_out : χ.rOut = 2)
    {C : ℝ} (hC : ∀ z ∈ closedBall (0 : Fin 1 → ℂ) 2,
      ‖conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z (Pi.single 0 1)‖ ≤ C)
    {R₀ R δ : ℝ} (hR₀ : tsupport (f 0) ⊆ closedBall 0 R₀) (hR_pos : 0 < R) (hR₀_le : R₀ ≤ R)
    (hδ : 0 < δ) :
    ‖∫ z, f 0 z‖ ≤ (2 * δ)⁻¹ * (∫ z, ({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator
      (fun w ↦ ‖u w‖ ^ 2) z) + 2 * Real.pi * C ^ 2 * δ := by
  let ψ₁ : (Fin 1 → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  have hψ₁_sm : ContDiff ℝ ∞ ψ₁ := ofRealCLM.contDiff.comp χ.contDiff
  let ψR : (Fin 1 → ℂ) → ℂ := fun z ↦ ψ₁ (R⁻¹ • z)
  have hψR_sm : ContDiff ℝ ∞ ψR := hψ₁_sm.comp (contDiff_id.const_smul R⁻¹)
  have hψR_cpt : HasCompactSupport ψR :=
    (χ.hasCompactSupport.comp_left ofReal_zero).comp_homeomorph
      (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR_pos.ne')))
  have hf_eq : (fun z ↦ f 0 z * ψR z) = f 0 := by
    ext z; by_cases hz : z ∈ tsupport (f 0)
    · have hmem : R⁻¹ • z ∈ closedBall (0 : Fin 1 → ℂ) χ.rIn := by
        rw [hχ_in, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        exact (mul_le_mul_of_nonneg_left ((by simpa using hR₀ hz : ‖z‖ ≤ R₀).trans hR₀_le)
          (inv_nonneg.mpr hR_pos.le)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
      simp [ψR, ψ₁, χ.one_of_mem_closedBall hmem]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hid : ∫ z, u z * conjWirtingerDeriv ψR z (Pi.single 0 1) = -∫ z, f 0 z := by
    simpa only [hf_eq] using
      hu_weak.integral_mul_conjWirtingerDeriv_eq_neg hψR_sm hψR_cpt (subset_univ _) 0
  let A : Set (Fin 1 → ℂ) := {w | R ≤ ‖w‖} ∩ closedBall 0 (2 * R)
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter measurableSet_closedBall
  have hpt : ∀ z, ‖u z * conjWirtingerDeriv ψR z (Pi.single 0 1)‖ ≤
      (2 * δ)⁻¹ * ({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2) z +
        (δ / 2) * (C / R) ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    have hd_eq : conjWirtingerDeriv ψR z (Pi.single 0 1) =
        R⁻¹ • conjWirtingerDeriv ψ₁ (R⁻¹ • z) (Pi.single 0 1) :=
      conjWirtingerDeriv_scale_real hψ₁_sm z (Pi.single 0 1)
    by_cases hzA : z ∈ A
    · have hd_le : ‖conjWirtingerDeriv ψR z (Pi.single 0 1)‖ ≤ C / R := by
        rw [hd_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left (hC _ ?_) (inv_nonneg.mpr hR_pos.le)
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        exact (mul_le_mul_of_nonneg_left (by simpa using hzA.2 : ‖z‖ ≤ 2 * R)
          (inv_nonneg.mpr hR_pos.le)).trans_eq (by field_simp)
      rw [norm_mul, indicator_of_mem hzA.1, indicator_of_mem hzA, mul_one]
      have h1 := mul_le_mul_of_nonneg_left hd_le (norm_nonneg (u z))
      have h2 : ‖u z‖ * (C / R) ≤ (2 * δ)⁻¹ * ‖u z‖ ^ 2 + (δ / 2) * (C / R) ^ 2 := by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * δ)]
        have hcancel : (2 * δ)⁻¹ * ‖u z‖ ^ 2 * (2 * δ) = ‖u z‖ ^ 2 := by field_simp
        nlinarith [sq_nonneg (‖u z‖ - δ * (C / R)), hcancel]
      exact h1.trans h2
    · have hd0 : conjWirtingerDeriv ψR z (Pi.single 0 1) = 0 := by
        rw [hd_eq]; by_cases hlt : ‖z‖ < R
        · have hev : ψ₁ =ᶠ[𝓝 (R⁻¹ • z)] fun _ ↦ (1 : ℂ) := by
            refine Filter.Eventually.mono
              ((isOpen_ball (x := (0 : Fin 1 → ℂ)) (ε := χ.rIn)).mem_nhds ?_)
              fun y hy ↦ by simp [ψ₁, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
            rw [hχ_in, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
            exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hR_pos)).trans_eq
              (inv_mul_cancel₀ hR_pos.ne')
          rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
        · have hgt : 2 * R < ‖z‖ := by
            by_contra hle; exact hzA ⟨not_lt.mp hlt, mem_closedBall_zero_iff.mpr (not_lt.mp hle)⟩
          have hev : ψ₁ =ᶠ[𝓝 (R⁻¹ • z)] 0 := by
            refine Filter.Eventually.mono
              ((isClosed_closedBall (x := (0 : Fin 1 → ℂ)) (ε := χ.rOut)).isOpen_compl.mem_nhds ?_)
              fun y hy ↦ by
                simp [ψ₁, χ.zero_of_le_dist (le_of_not_ge fun h ↦ hy (mem_closedBall.mpr h))]
            rw [hχ_out, mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
            rw [show (2 : ℝ) = R⁻¹ * (2 * R) by field_simp]
            exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr hR_pos)
          rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
      rw [hd0, mul_zero, norm_zero]
      exact add_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) z))
        (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) z))
  have hint_A : Integrable (A.indicator fun _ : Fin 1 → ℂ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff hA_meas).mpr (integrableOn_const
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne (by simp))
  have hint_tail : Integrable (({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2)) volume :=
    hu_l2.indicator (isClosed_le continuous_const continuous_norm).measurableSet
  have hint_lhs : Integrable (fun z ↦ ‖u z * conjWirtingerDeriv ψR z (Pi.single 0 1)‖) volume :=
    ((hint_tail.const_mul (2 * δ)⁻¹).add (hint_A.const_mul ((δ / 2) * (C / R) ^ 2))).mono'
      (((locallyIntegrableOn_univ.mp hu_weak.locallyIntegrableOn).aestronglyMeasurable.mul
        (continuous_conjWirtingerDeriv_single
          (hψR_sm.of_le (by simp)) 0).aestronglyMeasurable).norm)
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt z)
  have hvol_A : (volume A).toReal ≤ 4 * Real.pi * R ^ 2 := by
    calc (volume A).toReal
        ≤ (volume (closedBall (0 : Fin 1 → ℂ) (2 * R))).toReal :=
          ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
      _ = Real.pi * (2 * R) ^ 2 := volume_closedBall_fin_one (2 * R) (by positivity)
      _ = 4 * Real.pi * R ^ 2 := by ring
  calc ‖∫ z, f 0 z‖
      = ‖∫ z, u z * conjWirtingerDeriv ψR z (Pi.single 0 1)‖ := by rw [hid, norm_neg]
    _ ≤ ∫ z, ‖u z * conjWirtingerDeriv ψR z (Pi.single 0 1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ((2 * δ)⁻¹ * ({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2) z +
          (δ / 2) * (C / R) ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) z) :=
        integral_mono hint_lhs ((hint_tail.const_mul _).add (hint_A.const_mul _)) hpt
    _ = (2 * δ)⁻¹ * (∫ z, ({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2) z) +
          (δ / 2) * (C / R) ^ 2 * (volume A).toReal := by
        rw [integral_add (hint_tail.const_mul _) (hint_A.const_mul _),
          integral_const_mul, integral_const_mul, integral_indicator_const _ hA_meas, smul_eq_mul,
          mul_one, Measure.real]
    _ ≤ (2 * δ)⁻¹ * (∫ z, ({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2) z) +
          (δ / 2) * (C / R) ^ 2 * (4 * Real.pi * R ^ 2) := by gcongr
    _ = (2 * δ)⁻¹ * (∫ z, ({w : Fin 1 → ℂ | R ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2) z) +
          2 * Real.pi * C ^ 2 * δ := by field_simp; ring

/-- **Flat-weight (`φ ≡ 0`) `L²` sharpness obstruction on `Fin 1 → ℂ`.**
If a `(0, 1)`-family `f : Fin 1 → (Fin 1 → ℂ) → ℂ` has compact support `HasCompactSupport (f 0)`
and nonzero planar integral `∫ z, f 0 z ≠ 0`, then there exists no distributional `∂̄`-primitive
`u : (Fin 1 → ℂ) → ℂ` on `Set.univ` lying in `L²(volume)`. -/
theorem not_exists_l2_hasWeakDelBarOn_univ_of_integral_ne_zero
    {f : Fin 1 → (Fin 1 → ℂ) → ℂ} (hf_cpt : HasCompactSupport (f 0)) (hf_int : ∫ z, f 0 z ≠ 0) :
    ¬ ∃ u : (Fin 1 → ℂ) → ℂ,
      HasWeakDelBarOn volume univ u f ∧ Integrable (fun z ↦ ‖u z‖ ^ 2) volume := by
  rintro ⟨u, hu_weak, hu_l2⟩
  obtain ⟨R₀, hR₀⟩ := hf_cpt.isCompact.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : Fin 1 → ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 1 → ℂ) 2).exists_bound_of_continuousOn
    (continuous_conjWirtingerDeriv_single
      (ofRealCLM.contDiff.comp (χ.contDiff (n := 1))) 0).continuousOn
  have htail_lim : Tendsto (fun n : ℕ ↦ ∫ z, ({w : Fin 1 → ℂ | (n : ℝ) ≤ ‖w‖}).indicator
      (fun w ↦ ‖u w‖ ^ 2) z) atTop (𝓝 0) := by
    rw [← integral_zero (Fin 1 → ℂ) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖u z‖ ^ 2)
      (fun n ↦ hu_l2.aestronglyMeasurable.indicator
        (isClosed_le continuous_const continuous_norm).measurableSet)
      hu_l2 (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · by_cases hz : z ∈ {w : Fin 1 → ℂ | (n : ℝ) ≤ ‖w‖}
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hz, norm_zero]; exact sq_nonneg _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖z‖)] with n hn
      rw [indicator_of_notMem (by simpa [not_le] using hn : z ∉ {w : Fin 1 → ℂ | (n : ℝ) ≤ ‖w‖})]
  have hlim_le : ∀ δ : ℝ, 0 < δ → ‖∫ z, f 0 z‖ ≤ 2 * Real.pi * C ^ 2 * δ := fun δ hδ ↦ by
    have hRHS : Tendsto (fun n : ℕ ↦ (2 * δ)⁻¹ *
        (∫ z, ({w : Fin 1 → ℂ | (n : ℝ) ≤ ‖w‖}).indicator (fun w ↦ ‖u w‖ ^ 2) z) +
        2 * Real.pi * C ^ 2 * δ) atTop (𝓝 (2 * Real.pi * C ^ 2 * δ)) := by
      simpa using (htail_lim.const_mul (2 * δ)⁻¹).add_const (2 * Real.pi * C ^ 2 * δ)
    refine ge_of_tendsto hRHS ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max R₀ 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hge : max R₀ 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact norm_integral_le_of_scaled_bump hu_weak hu_l2 χ rfl rfl hC hR₀
      (lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hge))
      ((le_max_left R₀ 1).trans hge) hδ
  have hnorm_pos : 0 < ‖∫ z, f 0 z‖ := norm_pos_iff.mpr hf_int
  let δ : ℝ := ‖∫ z, f 0 z‖ / (2 * (2 * Real.pi * C ^ 2 + 1))
  have hle := hlim_le δ (by positivity)
  have hlt : 2 * Real.pi * C ^ 2 * δ < ‖∫ z, f 0 z‖ := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * C ^ 2) hnorm_pos.le]
  linarith

/-- **Explicit smooth compactly supported flat-weight `L²` sharpness counterexample on
`Fin 1 → ℂ`.** There exists a smooth compactly supported distributionally `∂̄`-closed
`(0, 1)`-family `f` on `Set.univ ⊆ Fin 1 → ℂ` with `f j ∈ L²(volume)` that admits no
distributional `L²(volume)` `∂̄`-primitive on `Set.univ`. -/
theorem exists_isWeakDelBarClosedOn_fin_one_not_exists_l2_primitive :
    ∃ f : Fin 1 → (Fin 1 → ℂ) → ℂ,
      (∀ j, ContDiff ℝ ∞ (f j)) ∧
      (∀ j, HasCompactSupport (f j)) ∧
      IsWeakDelBarClosedOn volume univ f ∧
      (∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2) volume) ∧
      ¬ ∃ u : (Fin 1 → ℂ) → ℂ,
        HasWeakDelBarOn volume univ u f ∧ Integrable (fun z ↦ ‖u z‖ ^ 2) volume := by
  let χ : ContDiffBump (0 : Fin 1 → ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : Fin 1 → (Fin 1 → ℂ) → ℂ := fun _ z ↦ (χ z : ℂ)
  have hf_sm : ∀ j, ContDiff ℝ ∞ (f j) := fun _ ↦ ofRealCLM.contDiff.comp χ.contDiff
  have hf_cpt : ∀ j, HasCompactSupport (f j) := fun _ ↦ χ.hasCompactSupport.comp_left ofReal_zero
  have hf_int : ∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2) volume := fun j ↦
    ((hf_sm j).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hf_cpt j).norm.comp_left (zero_pow two_ne_zero))
  have hχ_pos : 0 < ∫ z : Fin 1 → ℂ, χ z :=
    χ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero χ.hasCompactSupport
      (fun _ ↦ χ.nonneg) ((χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)).trans_ne
        one_ne_zero)
  have hf_ne : ∫ z, f 0 z ≠ 0 :=
    (ofRealCLM.integral_comp_comm (χ.continuous.integrable_of_hasCompactSupport
      χ.hasCompactSupport)).trans_ne (ofReal_ne_zero.mpr hχ_pos.ne')
  exact ⟨f, hf_sm, hf_cpt, isWeakDelBarClosedOn_of_subsingleton fun j ↦
    (hf_sm j).continuous.continuousOn.locallyIntegrableOn MeasurableSet.univ, hf_int,
    not_exists_l2_hasWeakDelBarOn_univ_of_integral_ne_zero (hf_cpt 0) hf_ne⟩

end FlatWeightObstruction

end Complex
