/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Basic

/-!
# Laplacian calculus on `E`, Green's symmetric identity, Taylor's formula (M01)

See `blueprint/M01_Fundamental.md` §1.

Mathlib's Laplacian `Δ` (`InnerProductSpace.Laplacian`) comes with linearity and the formula in an
orthonormal basis.  Here:

* support: `Δf = 0` off `tsupport f`, `Δ` preserves compact support, `Δ` of a `C^{k+2}` function
  is `C^k`, `Δ` of a `C²` function on an open set is continuous there;
* composition with the affine maps `y ↦ x − y`, `y ↦ y − x` and with `y ↦ c • y`;
* the radial formula `Δ (g ∘ ‖·‖²) = 4 ‖x‖² g'' + 2 n g'` (`n = finrank ℝ E`);
* the product rule `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`;
* **Green's symmetric identity** `∫ f ΔΦ = ∫ Δf Φ` for `f ∈ C²(U)` and `Φ ∈ C²_c` with
  `tsupport Φ ⊆ U`;
* **Taylor's formula** of order two with a bound on the third derivative along a segment.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian ContDiff

@[expose] public noncomputable section

namespace BrOC

section Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second derivative on the diagonal: `D²g(x)(v, v) = ∂_v(∂_v g)(x)` for `g` `C²` at `x`. -/
theorem iteratedFDeriv_two_apply_same {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v : E) :
    iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

private theorem differentiableAt_fderiv_apply {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x)
    (v : E) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hd.clm_apply (differentiableAt_const v)

private theorem contDiffAt_two_eventually {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  (hg.eventually (by simp)).mono fun _ hs => hs.differentiableAt (by norm_num)

private theorem contDiffOn_dirDeriv {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    {m n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) (v : E) :
    ContDiffOn ℝ m (fun y ↦ fderiv ℝ f y v) U :=
  (hf.fderiv_of_isOpen hU hmn).clm_apply contDiffOn_const

end Aux


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Support and regularity of `Δ f` -/

theorem laplacian_eq_zero_of_notMem_tsupport {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) :
    Δ f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(laplacian_congr_nhds h).self_of_nhds]
  simp

theorem tsupport_laplacian_subset (f : E → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra h
  exact hx (laplacian_eq_zero_of_notMem_tsupport h)

theorem hasCompactSupport_laplacian {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f)

/-- `Δ` maps `C^{k+2}` to `C^k`. -/
theorem contDiff_laplacian {f : E → ℝ} {k : ℕ∞} (hf : ContDiff ℝ ((k : WithTop ℕ∞) + 2) f) :
    ContDiff ℝ k (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f]
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).contDiff.comp
    (hf.iteratedFDeriv_right (i := 2) (m := k) le_rfl)

/-- The Laplacian of a function that is `C²` on an open set is continuous there. -/
theorem continuousOn_laplacian {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (Δ f) U := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h := hf.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hU.uniqueDiffOn
  have h2 : ContinuousOn (fun x => iteratedFDeriv ℝ 2 f x) U :=
    h.congr fun x hx => (iteratedFDerivWithin_of_isOpen 2 hU hx).symm
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).continuous.comp_continuousOn h2

/-! ## Composition with affine maps -/

/-- `Δ [f(c • ·)](y) = c² (Δf)(c • y)` (no regularity needed). -/
theorem laplacian_comp_smul (f : E → ℝ) (c : ℝ) (y : E) :
    Δ (fun y ↦ f (c • y)) y = c ^ 2 * Δ f (c • y) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  by_cases hc : c = 0
  · subst hc
    simp [iteratedFDeriv_const_of_ne two_ne_zero]
  · let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
    have hA : ∀ z, A z = c • z := fun z => rfl
    have h := A.iteratedFDerivWithin_comp_right f (s := univ) uniqueDiffOn_univ (x := y)
      (mem_univ _) 2
    simp only [preimage_univ, iteratedFDerivWithin_univ, Function.comp_def, hA] at h
    simp only [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, hA]
    rw [show (fun i_1 => c • ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i] i_1) =
      fun i_1 => (fun _ : Fin 2 => c) i_1 • ![(stdOrthonormalBasis ℝ E) i,
        (stdOrthonormalBasis ℝ E) i] i_1 from rfl, ContinuousMultilinearMap.map_smul_univ]
    simp [sq]

/-- `Δ_y [f(x − y)] = (Δf)(x − y)` (no regularity needed). -/
theorem laplacian_comp_sub_left (f : E → ℝ) (x y : E) :
    Δ (fun y ↦ f (x - y)) y = Δ f (x - y) := by
  have h1 := laplacian_comp_smul (fun z => f (x + z)) (-1) y
  have h2 : Δ (fun z => f (x + z)) (-y) = Δ f (x + -y) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_comp_add_left]
  simpa [sub_eq_add_neg, h2] using h1

/-- `Δ_y [f(y − x)] = (Δf)(y − x)` (no regularity needed). -/
theorem laplacian_comp_sub_right (f : E → ℝ) (x y : E) :
    Δ (fun y ↦ f (y - x)) y = Δ f (y - x) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_sub]

/-! ## Radial functions and products -/

/-- `Δg(x) = ∑ᵢ ∂_{bᵢ}(∂_{bᵢ} g)(x)` for any orthonormal basis `b` and `g` `C²` at `x`. -/
theorem laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  exact Finset.sum_congr rfl fun i _ => iteratedFDeriv_two_apply_same hg _

/-- **Radial Laplacian** in the variable `t = ‖x‖²`:
`Δ [g(‖·‖²)](x) = 4 ‖x‖² g''(‖x‖²) + 2 n g'(‖x‖²)`. -/
theorem laplacian_comp_normSq {g : ℝ → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2)) :
    Δ (fun y : E ↦ g (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv g) (‖x‖ ^ 2) + 2 * finrank ℝ E * deriv g (‖x‖ ^ 2) := by
  set b := stdOrthonormalBasis ℝ E
  have hF : ContDiffAt ℝ 2 (fun y : E ↦ g (‖y‖ ^ 2)) x :=
    hg.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hD : DifferentiableAt ℝ (deriv g) (‖x‖ ^ 2) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) (‖x‖ ^ 2) :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd.clm_apply (differentiableAt_const 1)
  have key : ∀ v : E, fderiv ℝ (fun y ↦ fderiv ℝ (fun y : E ↦ g (‖y‖ ^ 2)) y v) x v =
      4 * deriv (deriv g) (‖x‖ ^ 2) * (inner ℝ x v * inner ℝ x v) +
        2 * deriv g (‖x‖ ^ 2) * ‖v‖ ^ 2 := by
    intro v
    have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (‖y‖ ^ 2) :=
      ((contDiffAt_two_eventually hg).filter_mono
        ((contDiff_norm_sq ℝ (n := 0)).continuous.continuousAt.tendsto)) 
    have e : (fun y ↦ fderiv ℝ (fun y : E ↦ g (‖y‖ ^ 2)) y v) =ᶠ[𝓝 x]
        fun y ↦ 2 * deriv g (‖y‖ ^ 2) * innerSL ℝ v y := by
      filter_upwards [hev] with y hy
      have h1 := (hy.hasDerivAt).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      have h1' : HasFDerivAt (fun y : E ↦ g (‖y‖ ^ 2)) _ y := h1
      rw [h1'.fderiv]
      simp [real_inner_comm]
      ring
    have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := (hD.hasDerivAt).comp_hasFDerivAt x hs
    have h3 := ((h2.const_mul 2).mul (innerSL ℝ v).hasFDerivAt)
    have h3' : HasFDerivAt (fun y ↦ 2 * deriv g (‖y‖ ^ 2) * innerSL ℝ v y) _ x := h3
    rw [e.fderiv_eq, h3'.fderiv]
    simp [real_inner_comm]
    ring
  rw [laplacian_eq_sum_fderiv_fderiv b hF]
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, inner ℝ x (b i) * inner ℝ x (b i) = ‖x‖ ^ 2 := by
    have := b.sum_inner_mul_inner x x
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have h2 : ∑ i, ‖b i‖ ^ 2 = finrank ℝ E := by simp [b]
  rw [h1, h2]
  ring

/-- **Product rule** `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`. -/
theorem laplacian_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x =
      f x * Δ g x + 2 * inner ℝ (gradient f x) (gradient g x) + g x * Δ f x := by
  set b := stdOrthonormalBasis ℝ E
  have hfg : ContDiffAt ℝ 2 (fun y ↦ f y * g y) x := hf.mul hg
  have key : ∀ v : E, fderiv ℝ (fun y ↦ fderiv ℝ (fun y ↦ f y * g y) y v) x v =
      f x * fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v + 2 * (fderiv ℝ f x v * fderiv ℝ g x v) +
        g x * fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
    intro v
    have e : (fun y ↦ fderiv ℝ (fun y ↦ f y * g y) y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := by
      filter_upwards [contDiffAt_two_eventually hf, contDiffAt_two_eventually hg] with y h1 h2
      rw [fderiv_fun_mul h1 h2]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have h1 := differentiableAt_fderiv_apply hf v
    have h2 := differentiableAt_fderiv_apply hg v
    have hd := (h1.hasFDerivAt.mul (hg.differentiableAt (by norm_num)).hasFDerivAt).add
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.mul h2.hasFDerivAt)
    have hd' : HasFDerivAt (fun y ↦ fderiv ℝ f y v * g y + f y * fderiv ℝ g y v) _ x := hd
    rw [e.fderiv_eq, hd'.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hinner : inner ℝ (gradient f x) (gradient g x) =
      ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) := by
    rw [← b.sum_inner_mul_inner (gradient f x) (gradient g x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (gradient g x) (b i), gradient, gradient,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  rw [laplacian_eq_sum_fderiv_fderiv b hfg, laplacian_eq_sum_fderiv_fderiv b hf,
    laplacian_eq_sum_fderiv_fderiv b hg]
  calc _ = ∑ i, (f x * fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) +
      2 * (fderiv ℝ f x (b i) * fderiv ℝ g x (b i)) +
        g x * fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) :=
        Finset.sum_congr rfl fun i _ => key _
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hinner]

/-! ## Green's symmetric identity -/

section Integrable

variable [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- `u Φ` is integrable for `u ∈ L¹_loc(Ω)` and a continuous `Φ` with compact support in `Ω`
(M02's statement, here so that M01's Green identity can use it). -/
theorem integrable_mul_of_locallyIntegrableOn {u φ : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Integrable fun x ↦ u x * φ x := by
  have hK : IsCompact (tsupport φ) := hφc
  have h1 : IntegrableOn u (tsupport φ) :=
    hu.integrableOn_compact_subset hφΩ hK
  have h2 : IntegrableOn (fun x ↦ u x * φ x) (tsupport φ) :=
    h1.mul_continuousOn hφ.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro x hx
  exact subset_tsupport φ (right_ne_zero_of_mul hx)

end Integrable

/-- Integrability companion of Green's identity: a function continuous on an open set `U` times
a continuous function with compact support in `U` is integrable. -/
theorem integrable_mul_of_continuousOn [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hU : IsOpen U) {f φ : E → ℝ} (hf : ContinuousOn f U) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) : Integrable fun x ↦ f x * φ x :=
  integrable_mul_of_locallyIntegrableOn (hf.locallyIntegrableOn hU.measurableSet) hφ hφc hφU

/-- Green's identity in one direction `v`: `∫ f ∂_v∂_vΦ = ∫ ∂_v∂_v f Φ` (two integrations by
parts), for `f ∈ C²(U)`, `Φ ∈ C²_c` with `tsupport Φ ⊆ U`. -/
theorem integral_mul_fderiv_fderiv_eq [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hU : IsOpen U) {f Φ : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (hΦU : tsupport Φ ⊆ U) (v : E) :
    ∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) x v =
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v * Φ x := by
  have hfv : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y v) U := contDiffOn_dirDeriv hU hf (by norm_num) v
  have hΦv : ContDiff ℝ 1 (fun y ↦ fderiv ℝ Φ y v) :=
    contDiffOn_univ.mp (contDiffOn_dirDeriv isOpen_univ hΦ.contDiffOn (by norm_num) v)
  have hf0 : ContinuousOn f U := hf.continuousOn
  have hfv0 : ContinuousOn (fun y ↦ fderiv ℝ f y v) U := hfv.continuousOn
  have hfvv0 : ContinuousOn (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y v) y v) U :=
    (contDiffOn_dirDeriv hU (m := 0) hfv (by norm_num) v).continuousOn
  have hΦv0 : Continuous (fun y ↦ fderiv ℝ Φ y v) := hΦv.continuous
  have hΦvv0 : Continuous (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) y v) := by
    exact (contDiffOn_univ.mp (contDiffOn_dirDeriv isOpen_univ (m := 0) hΦv.contDiffOn
      (by norm_num) v)).continuous
  have hsv : tsupport (fun y ↦ fderiv ℝ Φ y v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hΦU
  have hsvv : tsupport (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) y v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hsv
  have hcv : HasCompactSupport (fun y ↦ fderiv ℝ Φ y v) := hΦc.fderiv_apply ℝ v
  have hcvv : HasCompactSupport (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) y v) :=
    hcv.fderiv_apply ℝ v
  -- step 1
  have s1 : ∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) x v =
      - ∫ x, fderiv ℝ f x v * fderiv ℝ Φ x v := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
      (g := fun y ↦ fderiv ℝ Φ y v) (v := v) ?_ ?_ ?_ ?_ ?_
    · exact integrable_mul_of_continuousOn hU hfv0 hΦv0 hcv hsv
    · exact integrable_mul_of_continuousOn hU hf0 hΦvv0 hcvv hsvv
    · exact integrable_mul_of_continuousOn hU hf0 hΦv0 hcv hsv
    · intro x hx
      exact (hf.contDiffAt (hU.mem_nhds (hsv hx))).differentiableAt (by norm_num)
    · intro x _
      exact (hΦv.differentiable (by norm_num)) x
  have s2 : ∫ x, fderiv ℝ f x v * fderiv ℝ Φ x v =
      - ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v * Φ x := by
    have hΦ0 : Continuous Φ := hΦ.continuous
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y ↦ fderiv ℝ f y v) (g := Φ) (v := v) ?_ ?_ ?_ ?_ ?_
    · exact integrable_mul_of_continuousOn hU hfvv0 hΦ0 hΦc hΦU
    · exact integrable_mul_of_continuousOn hU hfv0 hΦv0 hcv hsv
    · exact integrable_mul_of_continuousOn hU hfv0 hΦ0 hΦc hΦU
    · intro x hx
      exact (hfv.contDiffAt (hU.mem_nhds (hΦU hx))).differentiableAt (by norm_num)
    · intro x _
      exact (hΦ.differentiable (by norm_num)) x
  rw [s1, s2, neg_neg]

/-- **Green's symmetric identity.** If `f` is `C²` on an open set `U` and `Φ` is `C²` with compact
support inside `U`, then `∫ f ΔΦ = ∫ Δf Φ` (both integrands are integrable). -/
theorem integral_mul_laplacian_eq [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U)
    {f Φ : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ)
    (hΦU : tsupport Φ ⊆ U) :
    ∫ x, f x * Δ Φ x = ∫ x, Δ f x * Φ x := by
  set b := stdOrthonormalBasis ℝ E
  have hΦ' : ∀ x, ContDiffAt ℝ 2 Φ x := fun x => hΦ.contDiffAt
  have hfv : ∀ v : E, ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y v) U :=
    fun v => contDiffOn_dirDeriv hU hf (by norm_num) v
  have hΦv : ∀ v : E, ContDiff ℝ 1 (fun y ↦ fderiv ℝ Φ y v) := fun v =>
    contDiffOn_univ.mp (contDiffOn_dirDeriv isOpen_univ hΦ.contDiffOn (by norm_num) v)
  have hΦvv0 : ∀ v : E, Continuous (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) y v) := fun v =>
    (contDiffOn_univ.mp (contDiffOn_dirDeriv isOpen_univ (m := 0) (hΦv v).contDiffOn
      (by norm_num) v)).continuous
  have hfvv0 : ∀ v : E, ContinuousOn (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y v) y v) U :=
    fun v => (contDiffOn_dirDeriv hU (m := 0) (hfv v) (by norm_num) v).continuousOn
  have hsvv : ∀ v : E, tsupport (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) y v) ⊆ U :=
    fun v => ((tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)).trans hΦU
  have hcvv : ∀ v : E, HasCompactSupport (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) y v) :=
    fun v => (hΦc.fderiv_apply ℝ v).fderiv_apply ℝ v
  have I1 : ∀ i, Integrable (fun x ↦ f x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y (b i)) x (b i)) :=
    fun i => integrable_mul_of_continuousOn hU hf.continuousOn (hΦvv0 _) (hcvv _) (hsvv _)
  have I2 : ∀ i, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * Φ x) :=
    fun i => integrable_mul_of_continuousOn hU (hfvv0 _) hΦ.continuous hΦc hΦU
  have e1 : ∀ x, f x * Δ Φ x = ∑ i, f x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y (b i)) x (b i) := by
    intro x
    rw [laplacian_eq_sum_fderiv_fderiv b (hΦ' x), Finset.mul_sum]
  have e2 : ∀ x, Δ f x * Φ x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * Φ x := by
    intro x
    by_cases hx : x ∈ U
    · rw [laplacian_eq_sum_fderiv_fderiv b (hf.contDiffAt (hU.mem_nhds hx)), Finset.sum_mul]
    · have : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hΦU h)
      simp [this]
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun i _ => I1 i, integral_finsetSum _ fun i _ => I2 i]
  exact Finset.sum_congr rfl fun i _ =>
    integral_mul_fderiv_fderiv_eq hU hf hΦ hΦc hΦU (b i)

end BrOC

/-! ## Second directional derivatives; Taylor's formula of order two -/

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Taylor's formula** with a bound `M` on `‖D³f‖` along the segment `[a, b]`:
`|f(b) − f(a) − Df(a)(b − a) − ½ D²f(a)(b − a, b − a)| ≤ (M / 6) ‖b − a‖³`. -/
theorem abs_sub_taylor_two_le {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U)
    {a b : E} (hab : segment ℝ a b ⊆ U) {M : ℝ}
    (hM : ∀ w ∈ segment ℝ a b, ‖iteratedFDeriv ℝ 3 f w‖ ≤ M) :
    |f b - f a - fderiv ℝ f a (b - a) - 2⁻¹ * iteratedFDeriv ℝ 2 f a (fun _ ↦ b - a)| ≤
      M / 6 * ‖b - a‖ ^ 3 := by
  set y := b - a with hy
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, a + t • y ∈ segment ℝ a b := by
    intro t ht
    have : a + t • y = (1 - t) • a + t • b := by
      rw [hy, smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := a) (y := y)
    (fun t ht => (hf.contDiffAt (hU.mem_nhds (hab (hseg t ht)))).of_le (by norm_num))
  have hab' : a + y = b := by rw [hy]; abel
  rw [hab'] at hT
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply] at hT
  norm_num [Nat.factorial] at hT
  rw [hT]
  set R := ∫ t in (0:ℝ)..1, (1 - t) ^ 2 * (iteratedFDeriv ℝ (2 + 1) f (a + t • y)) fun _ => y
  have hRle : ‖R‖ ≤ M * ‖y‖ ^ 3 * (1 / 3) := by
    have hb : ∫ t in (0:ℝ)..1, (1 - t) ^ 2 * (M * ‖y‖ ^ 3) = M * ‖y‖ ^ 3 * (1 / 3) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => t ^ 2) 1]
      simp; ring
    rw [← hb]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (by
      apply Continuous.intervalIntegrable; fun_prop)
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by nlinarith [ht.2] : (0:ℝ) ≤ (1 - t) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [ht.2])
    calc _ ≤ ‖iteratedFDeriv ℝ 3 f (a + t • y)‖ * ∏ _i : Fin 3, ‖y‖ :=
          (iteratedFDeriv ℝ 3 f (a + t • y)).le_opNorm _
      _ ≤ M * ‖y‖ ^ 3 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right (hM _ (hseg t ht')) (by positivity)
  have e : ((f a + (fderiv ℝ f a) y + 1 / 2 * (iteratedFDeriv ℝ 2 f a) fun _ => y) + 1 / 2 * R) -
      f a - (fderiv ℝ f a) y - 2⁻¹ * (iteratedFDeriv ℝ 2 f a) (fun _ => y) = 1 / 2 * R := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have := Real.norm_eq_abs R ▸ hRle
  linarith

end BrOC
