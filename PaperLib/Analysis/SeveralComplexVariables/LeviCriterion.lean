module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import TauCeti.Analysis.Complex.Pseudoconvex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# The `C²` Levi Form Criterion for Plurisubharmonic Functions

This module establishes the second-order differential characterization of plurisubharmonicity on
open subsets of an arbitrary complex normed space `V` in terms of `TauCeti.leviForm`:

1. **Infinitesimal circle-average expansion**: for `f : V → ℝ` of class `C²` on an open set `U`,
   `z ∈ U`, and `v ∈ V`, `(Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 r - f z) / r ^ 2` converges
   to `(TauCeti.leviForm f z v v).re` as `r → 0⁺`.
2. **`C²` Levi criterion**: `z ↦ (f z : EReal)` is plurisubharmonic on `U` if and only if
   `0 ≤ (TauCeti.leviForm f z v v).re` for every `z ∈ U` and `v ∈ V`, proved in infinite dimensions
   by lifting quadratic perturbations `ζ ↦ f (z + ζ • v) + ε * ‖ζ‖ ^ 2` against their planar
   Poisson harmonic extensions (`TauCeti.planarPoissonIntegral`) on the unit disc and applying the
   second-derivative local-maximum test (`TauCeti.re_leviForm_nonpos_of_isLocalMax`).
3. **Strict plurisubharmonicity bridge and negative squared-norm witness**: pointwise strict
   plurisubharmonicity (`TauCeti.IsStrictlyPlurisubharmonicAt`) implies plurisubharmonicity on open
   sets, whereas on any nontrivial complex inner product space `E` the smooth function
   `z ↦ -‖z‖ ^ 2` has Levi diagonal `-‖v‖ ^ 2` and fails to be plurisubharmonic on every nonempty
   open subset of `E`.

## Main declarations

* `Complex.tendsto_circleAverage_sub_div_sq_nhdsGT_zero`: `r → 0⁺` limit of normalized
  circle-average deficits to `(TauCeti.leviForm f z v v).re`.
* `Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg`: `C²` equivalence between
  `Complex.IsPlurisubharmonicOn` and nonnegativity of the Levi diagonal on `U × V`.
* `Complex.isPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt`: implication from
  `TauCeti.IsStrictlyPlurisubharmonicAt` to `Complex.IsPlurisubharmonicOn` for `C²` functions on
  open sets.
* `Complex.leviForm_neg_norm_sq`, `Complex.re_leviForm_neg_norm_sq`,
  `Complex.not_isPlurisubharmonicOn_neg_norm_sq`: Levi diagonal
  evaluation and non-plurisubharmonicity of `-‖z‖ ^ 2` on nonempty open subsets of nontrivial
  complex inner product spaces.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Complex

/-! ### `C²` Levi form characterization and strict/negative witnesses -/

section LeviCriterion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma taylor_second_order_plane {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    (fun ζ : ℂ ↦ g ζ - g 0 - fderiv ℝ g 0 ζ - (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) 0 ζ ζ) =o[𝓝 0]
      fun ζ : ℂ ↦ ‖ζ‖ ^ 2 := by
  let P : ℂ → ℝ := fun ζ ↦ g ζ - g 0 - fderiv ℝ g 0 ζ - (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) 0 ζ ζ
  have hhd2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    hg.hasFDerivAt_fderiv le_rfl
  obtain ⟨r, hr, hgd⟩ := Metric.eventually_nhds_iff.1
    ((hg.eventually (by simp)).mono fun ζ hζ ↦ hζ.differentiableAt two_ne_zero)
  let B := ball (0 : ℂ) r
  have hP_deriv : ∀ ζ ∈ B, HasFDerivWithinAt P
      (fderiv ℝ g ζ - fderiv ℝ g 0 - (2 : ℝ)⁻¹ •
        ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ)) B ζ := fun ζ hζ ↦ by
    have hdζ : HasFDerivAt g (fderiv ℝ g ζ) ζ := (hgd hζ).hasFDerivAt
    have hquad : HasFDerivAt (fun w : ℂ ↦ fderiv ℝ (fderiv ℝ g) 0 w w)
        ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ) ζ := by
      simpa using ((fderiv ℝ (fderiv ℝ g) 0).hasFDerivAt.comp ζ (hasFDerivAt_id ζ)).clm_apply
        (hasFDerivAt_id ζ)
    exact ((((hdζ.sub_const (g 0)).sub (fderiv ℝ g 0).hasFDerivAt).sub
      (hquad.const_smul (2 : ℝ)⁻¹))).hasFDerivWithinAt
  have hsymm : ∀ ζ : ℂ,
      (2 : ℝ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ) =
        fderiv ℝ (fderiv ℝ g) 0 ζ := fun ζ ↦ by
    ext w
    have hs := hg.isSymmSndFDerivAt (by simp) ζ w
    simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    linarith
  have hP'_o : (fun ζ : ℂ ↦ fderiv ℝ g ζ - fderiv ℝ g 0 - (2 : ℝ)⁻¹ •
      ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ)) =o[𝓝[B] 0]
      fun ζ : ℂ ↦ ‖ζ - 0‖ ^ 1 := by
    simp_rw [hsymm, pow_one]
    exact (hhd2.isLittleO.norm_right.mono nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun ζ ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)
  have hPo := (convex_ball (0 : ℂ) r).isLittleO_pow_succ (mem_ball_self hr) hP_deriv hP'_o
  rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds 0 hr)] at hPo
  simpa [P] using hPo

private lemma taylor_second_order_slice {f : V → ℝ} {z : V} (hf : ContDiffAt ℝ 2 f z) (v : V) :
    (fun ζ : ℂ ↦ f (z + ζ • v) - f z - fderiv ℝ f z (ζ • v) -
        (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) z (ζ • v) (ζ • v)) =o[𝓝 0]
      fun ζ : ℂ ↦ ‖ζ‖ ^ 2 := by
  let L : ℂ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  let φ : ℂ → V := fun w ↦ z + L w
  have hφ0 : φ 0 = z := by simp [φ, L]
  have hφ : ContDiff ℝ 2 φ := contDiff_const.add L.contDiff
  have hφd : ∀ w : ℂ, HasFDerivAt φ L w := fun w ↦ by
    have hadd := (hasFDerivAt_const z w).add L.hasFDerivAt
    rw [zero_add] at hadd
    exact hadd
  have hφ1 : fderiv ℝ φ 0 = L := (hφd 0).fderiv
  have hφ2 : fderiv ℝ (fderiv ℝ φ) 0 = 0 := by
    have hconst : fderiv ℝ φ = Function.const ℂ L := funext fun w ↦ (hφd w).fderiv
    rw [hconst, fderiv_const]; rfl
  let g : ℂ → ℝ := f ∘ φ
  have hg : ContDiffAt ℝ 2 g 0 := (hφ0 ▸ hf).comp 0 hφ.contDiffAt
  refine (taylor_second_order_plane hg).congr' (Eventually.of_forall fun ζ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  have hg0 : g 0 = f z := by simp [g, hφ0]
  have hg1 : fderiv ℝ g 0 ζ = fderiv ℝ f z (ζ • v) := by
    have hf0 : HasFDerivAt f (fderiv ℝ f (φ 0)) (φ 0) :=
      ((hφ0 ▸ hf).differentiableAt two_ne_zero).hasFDerivAt
    have hd : HasFDerivAt g ((fderiv ℝ f (φ 0)).comp L) 0 := hf0.comp 0 (hφd 0)
    have hval := congr($(hd.fderiv) ζ)
    rw [hφ0] at hval
    simpa [L] using hval
  have hg2 : fderiv ℝ (fderiv ℝ g) 0 ζ ζ = fderiv ℝ (fderiv ℝ f) z (ζ • v) (ζ • v) := by
    have hcomp := TauCeti.fderiv_fderiv_comp_apply (hφ0 ▸ hf) hφ.contDiffAt ζ ζ
    rw [hφ0, hφ1, hφ2] at hcomp
    simpa [g, L] using hcomp
  dsimp only [g, φ, L, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply] at hg0 hg1 hg2 ⊢
  rw [hg0, hg1, hg2]

private lemma circleMap_smul_eq (v : V) (r θ : ℝ) :
    circleMap 0 r θ • v = (r * Real.cos θ) • v + (r * Real.sin θ) • (I • v) := by
  have hc : circleMap 0 r θ = ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * I := by
    simp [circleMap, exp_mul_I, mul_add, mul_assoc]
  have h1 : (((r * Real.cos θ : ℝ) : ℂ)) • v = (r * Real.cos θ) • v := coe_smul _ v
  have h2 : ((((r * Real.sin θ : ℝ) : ℂ) * I)) • v = (r * Real.sin θ) • (I • v) := by
    rw [mul_smul, coe_smul]
  rw [hc, add_smul, h1, h2]

private lemma circleAverage_linear_zero (ℓ : V →L[ℝ] ℝ) (v : V) (r : ℝ) :
    Real.circleAverage (fun ζ : ℂ ↦ ℓ (ζ • v)) 0 r = 0 := by
  have hfun : (fun θ : ℝ ↦ ℓ (circleMap 0 r θ • v)) =
      fun θ ↦ (r * ℓ v) * Real.cos θ + (r * ℓ (I • v)) * Real.sin θ := funext fun θ ↦ by
    rw [circleMap_smul_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [Real.circleAverage_def, smul_eq_mul]
  simp_rw [hfun]
  rw [intervalIntegral.integral_add ((Real.continuous_cos.const_mul _).intervalIntegrable _ _)
      ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  simp

private lemma circleAverage_quadratic_eq_levi (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) (r : ℝ) :
    Real.circleAverage (fun ζ : ℂ ↦ (2 : ℝ)⁻¹ * B (ζ • v) (ζ • v)) 0 r =
      r ^ 2 * (B.toBilinForm.leviForm v v).re := by
  have hfun : (fun θ : ℝ ↦ (2 : ℝ)⁻¹ * B (circleMap 0 r θ • v) (circleMap 0 r θ • v)) =
      fun θ ↦ ((2 : ℝ)⁻¹ * r ^ 2 * B v v) * Real.cos θ ^ 2 +
        ((2 : ℝ)⁻¹ * r ^ 2 * (B v (I • v) + B (I • v) v)) * (Real.sin θ * Real.cos θ) +
        ((2 : ℝ)⁻¹ * r ^ 2 * B (I • v) (I • v)) * Real.sin θ ^ 2 := funext fun θ ↦ by
    rw [circleMap_smul_eq]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  rw [Real.circleAverage_def, smul_eq_mul]
  simp_rw [hfun]
  have hi1 : IntervalIntegrable
      (fun θ ↦ ((2 : ℝ)⁻¹ * r ^ 2 * B v v) * Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ ↦ ((2 : ℝ)⁻¹ * r ^ 2 * (B v (I • v) + B (I • v) v)) *
        (Real.sin θ * Real.cos θ)) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.mul Real.continuous_cos).const_mul _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ ↦ ((2 : ℝ)⁻¹ * r ^ 2 * B (I • v) (I • v)) * Real.sin θ ^ 2)
        volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_mul_cos₁, integral_sin_sq]
  simp only [LinearMap.BilinForm.re_leviForm_apply, ContinuousLinearMap.toBilinForm_apply,
    Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Infinitesimal circle-average limit for the Levi form.** If `U ⊆ V` is open and `f : V → ℝ` is
`C²` on `U`, then for every `z ∈ U` and `v ∈ V`,
`(Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 r - f z) / r ^ 2` converges to
`(TauCeti.leviForm f z v v).re` as `r → 0⁺`. -/
theorem tendsto_circleAverage_sub_div_sq_nhdsGT_zero {f : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : V} (hz : z ∈ U) (v : V) :
    Tendsto (fun r : ℝ ↦ (Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 r - f z) / r ^ 2)
      (𝓝[>] 0) (𝓝 (TauCeti.leviForm f z v v).re) := by
  have hfz : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
  let R_rem : ℂ → ℝ := fun ζ ↦ f (z + ζ • v) - f z - fderiv ℝ f z (ζ • v) -
    (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) z (ζ • v) (ζ • v)
  have hRo : R_rem =o[𝓝 0] fun ζ : ℂ ↦ ‖ζ‖ ^ 2 := taylor_second_order_slice hfz v
  obtain ⟨ρ, hρ, hball_U⟩ := Metric.isOpen_iff.1
    (hU.preimage (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • v)) 0 (by simpa using hz)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff.1 (hRo.bound (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hδ)] with r ⟨hr_pos, hr_lt⟩
  have hr_ρ : r < ρ := hr_lt.trans_le (min_le_left _ _)
  have hr_δ : r < δ := hr_lt.trans_le (min_le_right _ _)
  have hf_int : CircleIntegrable (fun ζ ↦ f (z + ζ • v)) 0 r := by
    refine (hf.continuousOn.comp (by fun_prop) fun ζ hζ ↦ hball_U ?_).circleIntegrable'
    rw [mem_ball_zero_iff]
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hζ
    exact hζ.trans_lt hr_ρ
  let fc : ℂ → ℝ := fun _ ↦ f z
  let fl : ℂ → ℝ := fun ζ ↦ fderiv ℝ f z (ζ • v)
  let fq : ℂ → ℝ := fun ζ ↦ (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) z (ζ • v) (ζ • v)
  have hc_int : CircleIntegrable fc 0 r := continuousOn_const.circleIntegrable'
  have hl_int : CircleIntegrable fl 0 r :=
    (by fun_prop : Continuous fl).continuousOn.circleIntegrable'
  have hq_int : CircleIntegrable fq 0 r :=
    (by fun_prop : Continuous fq).continuousOn.circleIntegrable'
  have hR_int : CircleIntegrable R_rem 0 r := ((hf_int.sub hc_int).sub hl_int).sub hq_int
  have hdecomp : Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 r =
      f z + r ^ 2 * (TauCeti.leviForm f z v v).re + Real.circleAverage R_rem 0 r := by
    have heq : (fun ζ : ℂ ↦ f (z + ζ • v)) = ((fc + fl) + fq) + R_rem := by
      funext ζ; dsimp [fc, fl, fq, R_rem]; ring
    rw [heq, Real.circleAverage_add ((hc_int.add hl_int).add hq_int) hR_int,
      Real.circleAverage_add (hc_int.add hl_int) hq_int, Real.circleAverage_add hc_int hl_int]
    dsimp only [fc, fl, fq]
    rw [Real.circleAverage_const, circleAverage_linear_zero, circleAverage_quadratic_eq_levi,
      TauCeti.leviForm_def, add_zero]
  have hquot : (Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 r - f z) / r ^ 2 -
      (TauCeti.leviForm f z v v).re = Real.circleAverage R_rem 0 r / r ^ 2 := by
    rw [hdecomp]; field_simp [hr_pos.ne']; ring
  rw [Real.dist_eq, hquot, abs_div, abs_of_pos (pow_pos hr_pos 2)]
  have hR_bound : |Real.circleAverage R_rem 0 r| ≤ ε / 2 * r ^ 2 :=
    Real.abs_circleAverage_le_circleAverage_abs.trans
      (Real.circleAverage_mono_on_of_le_circle hR_int.fun_abs fun ζ hζ ↦ by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hζ
        have hdist : dist ζ 0 < δ := by simpa [dist_zero_right, hζ] using hr_δ
        simpa [Real.norm_eq_abs, hζ] using hδ_le hdist)
  linarith [(div_le_iff₀ (pow_pos hr_pos 2)).2 hR_bound]

private lemma leviForm_planarPoissonIntegral_eq_zero {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    TauCeti.leviForm (TauCeti.planarPoissonIntegral g 0 1) w = 0 := by
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 := by
    have hgi : CircleIntegrable g 0 1 := hg_abs.circleIntegrable'
    simp only [CircleIntegrable, intervalIntegrable_iff] at hgi ⊢
    exact ofRealCLM.integrable_comp hgi
  let F : ℂ → ℂ := fun z ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g ζ : ℂ)) 0 1
  have hF : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc
  have hw_compl : w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
    exact (mem_ball_zero_iff.1 hw).ne
  have heq : TauCeti.planarPoissonIntegral g 0 1 =ᶠ[𝓝 w] fun z ↦ (F z).re := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hw_compl] with z hz
    rw [TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
    exact (re_circleAverage_herglotzRieszKernel_smul hg_abs.circleIntegrable' hz).symm
  rw [TauCeti.leviForm_congr_of_eventuallyEq heq]
  exact TauCeti.leviForm_re_eq_zero (hF w hw_compl).contDiffAt

private lemma exists_planarPoissonExtension {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 P w ∧ TauCeti.leviForm P w = 0) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ) ∧
      P 0 = Real.circleAverage g 0 1 := by
  classical
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral g 0 1 ζ :=
    fun ζ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ := fun ζ hζ ↦ by
    refine piecewise_eq_of_notMem _ _ _ ?_
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  refine ⟨P, ?_, ?_, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · have hζc : ζ ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
        simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
        exact (mem_ball_zero_iff.1 hζb).ne
      have heq : P =ᶠ[𝓝 ζ] TauCeti.planarPoissonIntegral g 0 1 := by
        filter_upwards [isOpen_ball.mem_nhds hζb] with w hw using hPb w hw
      exact ((hhar ζ hζc).1.continuousAt.congr heq.symm).continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · intro w hw
    have hwc : w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
      exact (mem_ball_zero_iff.1 hw).ne
    have heq : P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hPb y hy
    exact ⟨(hhar w hwc).1.congr_of_eventuallyEq heq,
      (TauCeti.leviForm_congr_of_eventuallyEq heq).trans
        (leviForm_planarPoissonIntegral_eq_zero hg hw)⟩
  · rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
    simp [poissonKernel_def, hζ1]

/-- **`C²` Levi form characterization of plurisubharmonicity.** For an open set `U ⊆ V` and a
function `f : V → ℝ` of class `C²` on `U`, the extended function `z ↦ (f z : EReal)` is
plurisubharmonic on `U` if and only if `0 ≤ (TauCeti.leviForm f z v v).re` for every `z ∈ U` and
every `v ∈ V`. -/
theorem isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg {f : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) U ↔
      ∀ z ∈ U, ∀ v : V, 0 ≤ (TauCeti.leviForm f z v v).re := by
  constructor
  · intro hpsh z hz v
    have hlim := tendsto_circleAverage_sub_div_sq_nhdsGT_zero hU hf hz v
    obtain ⟨ρ, hρ, hball_U⟩ := Metric.isOpen_iff.1
      (hU.preimage (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • v)) 0 (by simpa using hz)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with r ⟨hr_pos, hr_ρ⟩
    have hD_r : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) r ⊆ U := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hball_U (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hζ).trans_lt hr_ρ))
    exact div_nonneg (sub_nonneg.2 (hpsh.le_circleAverage_of_pos hf.continuousOn hz hr_pos hD_r))
      (sq_nonneg r)
  · intro hlevi
    refine (isPlurisubharmonicOn_coe_iff hf.continuousOn).2 fun z _ v hD ↦ ?_
    suffices ∀ ε : ℝ, 0 < ε → f z ≤ Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 1 + ε by
      by_contra! hlt
      linarith [this ((f z - Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 1) / 2)
        (half_pos (sub_pos.2 hlt))]
    intro ε hε
    let h_aff : ℂ → V := fun ζ ↦ z + ζ • v
    have hh_aff_c2 : ContDiff ℂ 2 h_aff := contDiff_const.add (contDiff_id.smul contDiff_const)
    let g_eps : ℂ → ℝ := fun ζ ↦ f (h_aff ζ) + ε * ‖ζ‖ ^ 2
    have hg_cont_cb : ContinuousOn g_eps (closedBall 0 1) :=
      (hf.continuousOn.comp hh_aff_c2.continuous.continuousOn
        fun ζ hζ ↦ hD (mem_image_of_mem h_aff hζ)).add (by fun_prop)
    obtain ⟨P, hP_cont, hP_int, hP_sph, hP0⟩ :=
      exists_planarPoissonExtension (hg_cont_cb.mono sphere_subset_closedBall)
    let diff : ℂ → ℝ := g_eps - P
    obtain ⟨ζ₀, hζ₀_cb, hζ₀_max⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one)
        (hg_cont_cb.sub hP_cont)
    have hζ₀_not_ball : ζ₀ ∉ ball (0 : ℂ) 1 := fun hζ₀_b ↦ by
      have hf_c2 : ContDiffAt ℝ 2 (f ∘ h_aff) ζ₀ :=
        (hf.contDiffAt (hU.mem_nhds (hD (mem_image_of_mem h_aff hζ₀_cb)))).comp ζ₀
          (hh_aff_c2.contDiffAt.restrict_scalars ℝ)
      have hsq_c2 : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2) ζ₀ :=
        ((contDiff_norm_sq ℂ).const_smul ε).contDiffAt
      have hg_c2 : ContDiffAt ℝ 2 g_eps ζ₀ := hf_c2.add hsq_c2
      obtain ⟨hP_c2, hP_levi⟩ := hP_int ζ₀ hζ₀_b
      have hloc_max : IsLocalMax diff ζ₀ :=
        hζ₀_max.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hζ₀_b) ball_subset_closedBall)
      have hnonpos := TauCeti.re_leviForm_nonpos_of_isLocalMax (hg_c2.sub hP_c2) hloc_max 1
      have hlevi_fh : TauCeti.leviForm (f ∘ h_aff) ζ₀ 1 1 =
          TauCeti.leviForm f (z + ζ₀ • v) v v := by
        have hcomp := TauCeti.leviForm_comp_apply
          (hf.contDiffAt (hU.mem_nhds (hD (mem_image_of_mem h_aff hζ₀_cb))))
          hh_aff_c2.contDiffAt (1 : ℂ) (1 : ℂ)
        have hd : HasFDerivAt h_aff ((ContinuousLinearMap.id ℂ ℂ).smulRight v) ζ₀ := by
          have hadd := (hasFDerivAt_const z ζ₀).add
            ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt
          rw [zero_add] at hadd; exact hadd
        have hderiv : fderiv ℂ h_aff ζ₀ 1 = v := by simpa using congr($(hd.fderiv) 1)
        rw [hderiv] at hcomp
        exact hcomp
      have hlevi_sq : (TauCeti.leviForm (fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2) ζ₀ 1 1).re = ε := by
        have h1 := congr($(TauCeti.leviForm_smul ε (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) ζ₀) 1 1)
        simpa [Pi.smul_def, TauCeti.leviForm_norm_sq] using congrArg Complex.re h1
      have hlevi_diff : (TauCeti.leviForm (g_eps - P) ζ₀ 1 1).re =
          (TauCeti.leviForm f (z + ζ₀ • v) v v).re + ε := by
        have hsub : g_eps - P = g_eps + -P := sub_eq_add_neg g_eps P
        have hadd1 := TauCeti.leviForm_add (f := g_eps) (g := -P) hg_c2 hP_c2.neg
        have hadd2 := TauCeti.leviForm_add (f := f ∘ h_aff) (g := fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2)
          hf_c2 hsq_c2
        have heq_g : g_eps = (f ∘ h_aff) + fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2 := rfl
        rw [hsub, hadd1, TauCeti.leviForm_neg P ζ₀, hP_levi, neg_zero, add_zero, heq_g, hadd2]
        simp [hlevi_fh, hlevi_sq]
      have hge0 := hlevi (z + ζ₀ • v) (hD (mem_image_of_mem h_aff hζ₀_cb)) v
      change (TauCeti.leviForm (g_eps - P) ζ₀ 1 1).re ≤ 0 at hnonpos
      linarith
    have hζ₀_sph : ζ₀ ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ₀_cb) (by simpa using hζ₀_not_ball))
    have hdiff_0 : diff 0 ≤ 0 :=
      (isMaxOn_iff.1 hζ₀_max 0 (mem_closedBall_self zero_le_one)).trans_eq
        (by simp [hP_sph ζ₀ hζ₀_sph])
    have havg_g : Real.circleAverage g_eps 0 1 =
        Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 1 + ε := by
      have heq_sph : EqOn g_eps (fun ζ ↦ f (z + ζ • v) + ε) (sphere (0 : ℂ) |(1 : ℝ)|) :=
        fun ζ hζ ↦ by simp [g_eps, h_aff, show ‖ζ‖ = 1 by simpa using hζ]
      have hf_ci : CircleIntegrable (fun ζ ↦ f (z + ζ • v)) 0 1 :=
        (hf.continuousOn.comp hh_aff_c2.continuous.continuousOn
          fun ζ hζ ↦ hD (mem_image_of_mem h_aff (sphere_subset_closedBall (by simpa using hζ))))
          |>.circleIntegrable'
      rw [Real.circleAverage_congr_sphere heq_sph,
        Real.circleAverage_fun_add hf_ci continuousOn_const.circleIntegrable',
        Real.circleAverage_const]
    have hle : g_eps 0 ≤ P 0 := sub_nonpos.1 hdiff_0
    simpa [g_eps, h_aff, hP0, havg_g] using hle

/-- If `f : V → ℝ` is `C²` on an open set `U` and strictly plurisubharmonic at every point of `U`
(`TauCeti.IsStrictlyPlurisubharmonicAt`), then `z ↦ (f z : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt {f : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hstrict : ∀ z ∈ U, TauCeti.IsStrictlyPlurisubharmonicAt f z) :
    IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hf).2 fun z hz v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact ((TauCeti.isStrictlyPlurisubharmonicAt_iff.1 (hstrict z hz)) v hv).le

end LeviCriterion

/-! ### Negative squared norm on complex inner product spaces -/

section NegativeNormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a complex inner product space `E`, the Levi form of `z ↦ -‖z‖ ^ 2` is `-innerₛₗ ℂ`. -/
@[simp]
theorem leviForm_neg_norm_sq (z : E) :
    TauCeti.leviForm (fun w : E ↦ -‖w‖ ^ 2) z = -innerₛₗ ℂ := by
  change TauCeti.leviForm (-(fun w : E ↦ ‖w‖ ^ 2)) z = -innerₛₗ ℂ
  rw [TauCeti.leviForm_neg, TauCeti.leviForm_norm_sq]

/-- On a complex inner product space `E`, the real diagonal of the Levi form of `z ↦ -‖z‖ ^ 2` is
`-‖v‖ ^ 2`. -/
theorem re_leviForm_neg_norm_sq (z v : E) :
    (TauCeti.leviForm (fun w : E ↦ -‖w‖ ^ 2) z v v).re = -‖v‖ ^ 2 := by
  rw [leviForm_neg_norm_sq]
  simp [← ofReal_pow]

/-- On a nontrivial complex inner product space `E`, `z ↦ -‖z‖ ^ 2` is not plurisubharmonic on any
nonempty open subset `U ⊆ E`. -/
theorem not_isPlurisubharmonicOn_neg_norm_sq [Nontrivial E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsPlurisubharmonicOn (fun z : E ↦ ((-‖z‖ ^ 2 : ℝ) : EReal)) U := by
  intro hpsh
  obtain ⟨z, hz⟩ := hne
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hc2 : ContDiffOn ℝ 2 (fun w : E ↦ -‖w‖ ^ 2) U := (contDiff_norm_sq ℂ).neg.contDiffOn
  have hge := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hc2).1 hpsh z hz v
  rw [re_leviForm_neg_norm_sq] at hge
  linarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

end NegativeNormSq

end Complex
