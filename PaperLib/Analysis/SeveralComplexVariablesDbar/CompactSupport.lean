module

public import TauCeti.Analysis.Complex.Pompeiu.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Pompeiu.Parameter

/-!
# Compactly Supported Cauchy--Riemann Equations and Hartogs--Bochner Extension

In complex dimension one, a compactly supported source `f : ℂ → ℂ` admits a compactly supported
`C¹` primitive for the inhomogeneous Cauchy--Riemann equation `∂u / ∂(conj z) = f` only when all of
its holomorphic moments vanish. In complex dimension `2 ≤ Fintype.card ι`, Ehrenpreis observed that
the overdetermined coordinate compatibility system `∂f_j / ∂(conj z_i) = ∂f_i / ∂(conj z_j)`
automatically eliminates every moment obstruction: the slice Cauchy primitive
`Complex.sliceCauchyPrimitive i₀ (f i₀)` along any coordinate `i₀ : ι` is globally as smooth as `f`,
has compact support, solves `∂u / ∂(conj z_j) = f_j` for every `j : ι`, is independent of `i₀`, and
vanishes on every unbounded connected open component of `(⋃ j, tsupport (f j))ᶜ`. Combining
Ehrenpreis's theorem with a smooth cutoff around `frontier Ω` yields the Hartogs--Bochner boundary
extension theorem for bounded domains `Ω ⊆ ι → ℂ` with connected exterior `(closure Ω)ᶜ`.

## Main declarations

* `Complex.IsDelBarClosedOn`: coordinate `∂̄`-closedness of an indexed `(0, 1)`-family
  `f : ι → (ι → ℂ) → F` on a subset `U ⊆ ι → ℂ`, together with algebraic closure rules, automatic
  satisfaction on subsingleton index types (`Complex.isDelBarClosedOn_of_subsingleton`), exactness
  of `C²` coordinate conjugate Wirtinger gradients (`Complex.isDelBarClosedOn_conjWirtingerDeriv`),
  and `[Nontrivial F]` positive and negative witnesses on `Fin 2 → ℂ`
  (`Complex.exists_isDelBarClosedOn_fin_two`, `Complex.exists_not_isDelBarClosedOn_fin_two`).
* `Complex.sliceCauchyPrimitive`: the slice Cauchy primitive
  `z ↦ TauCeti.cauchyTransform (fun ζ ↦ g (Function.update z i₀ ζ)) (z i₀)` along coordinate `i₀`,
  with linearity, support-vanishing, and `ContDiff ℝ k` regularity APIs.
* `Complex.integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport`,
  `Complex.integral_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport`,
  `Complex.integral_monomial_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport`:
  vanishing of Haar integrals of directional conjugate Wirtinger derivatives of compactly supported
  `C¹` maps and orthogonality against functions complex differentiable near `tsupport u` (in
  particular all monomials `∏ k, z k ^ α k`) with respect to any additive Haar measure.
* `Complex.not_exists_hasCompactSupport_conjWirtingerDeriv_eq_of_integral_ne_zero`,
  `Complex.exists_isDelBarClosedOn_fin_one_not_exists_hasCompactSupport_primitive`:
  the dimension-one moment obstruction on `ℂ` and an explicit smooth compactly supported
  `∂̄`-closed family on `Fin 1 → ℂ` admitting no compactly supported `C¹` `∂̄`-primitive.
* `Complex.differentiableAt_of_conjWirtingerDeriv_single_eq_zero`:
  coordinate-wise Cauchy--Riemann holomorphicity criterion on `ι → ℂ`.
* `Complex.contDiff_sliceCauchyPrimitive`,
  `Complex.conjWirtingerDeriv_sliceCauchyPrimitive_eq`,
  `Complex.hasCompactSupport_sliceCauchyPrimitive_of_card_ge_two`,
  `Complex.sliceCauchyPrimitive_eq_sliceCauchyPrimitive`,
  `Complex.sliceCauchyPrimitive_eq_zero_on_unbounded_connected`,
  `Complex.tsupport_sliceCauchyPrimitive_subset_of_isConnected_compl`,
  `Complex.existsUnique_hasCompactSupport_conjWirtingerDeriv_eq`:
  Ehrenpreis's compactly supported `∂̄`-theorem in complex dimension `2 ≤ Fintype.card ι`.
* `Complex.frontier_subset_closure_compl_closure_of_interior_closure_subset`,
  `Complex.hartogs_bochner_extension`,
  `Complex.hartogs_bochner_extension_eqOn_of_isConnected`,
  `Complex.hartogs_bochner_extension_unique_on_domain`:
  the Hartogs--Bochner boundary extension theorem (`2 ≤ Fintype.card ι`) and analytic uniqueness on
  connected domains.

## References

* Duong Thi Thuy Van, Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
  exponents in compact convex sets in $\mathbb R^n$*, arXiv:2610.21181 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Bornology ComplexConjugate Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Complex

/-! ### Coordinate `∂̄`-closed `(0, 1)`-families and slice Cauchy primitives -/

section IsDelBarClosedOn

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A coordinate `(0, 1)`-family `f : ι → (ι → ℂ) → F` is **`∂̄`-closed on `U ⊆ ι → ℂ`** if
`∂(f j)/∂(conj z_i) = ∂(f i)/∂(conj z_j)` at every point `z ∈ U` and for all `i, j : ι`. -/
def IsDelBarClosedOn (f : ι → (ι → ℂ) → F) (U : Set (ι → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ i j : ι,
    TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
      TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1)

/-- Explicit defining formula for `Complex.IsDelBarClosedOn`. -/
theorem isDelBarClosedOn_def (f : ι → (ι → ℂ) → F) (U : Set (ι → ℂ)) :
    IsDelBarClosedOn f U =
      ∀ z ∈ U, ∀ i j : ι,
        TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
          TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1) :=
  rfl

/-- Characterization of `Complex.IsDelBarClosedOn` via coordinate `∂̄`-symmetry. -/
@[simp, grind =]
theorem isDelBarClosedOn_iff {f : ι → (ι → ℂ) → F} {U : Set (ι → ℂ)} :
    IsDelBarClosedOn f U ↔
      ∀ z ∈ U, ∀ i j : ι,
        TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
          TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1) :=
  Iff.rfl

/-- Every `(0, 1)`-family is vacuously `∂̄`-closed on `∅`. -/
theorem isDelBarClosedOn_empty (f : ι → (ι → ℂ) → F) : IsDelBarClosedOn f ∅ :=
  isDelBarClosedOn_iff.mpr fun _ hz ↦ False.elim hz

/-- The identically zero `(0, 1)`-family is `∂̄`-closed on every subset `U`. -/
theorem isDelBarClosedOn_zero (U : Set (ι → ℂ)) :
    IsDelBarClosedOn (0 : ι → (ι → ℂ) → F) U := by
  refine isDelBarClosedOn_iff.mpr fun z _ i j ↦ ?_
  change TauCeti.conjWirtingerDeriv (fun _ : ι → ℂ ↦ (0 : F)) z (Pi.single i 1) =
    TauCeti.conjWirtingerDeriv (fun _ : ι → ℂ ↦ (0 : F)) z (Pi.single j 1)
  rw [(differentiableAt_const (0 : F)).conjWirtingerDeriv_eq_zero, zero_apply, zero_apply]

/-- Monotonicity of `Complex.IsDelBarClosedOn` with respect to domain inclusion. -/
theorem IsDelBarClosedOn.mono {f : ι → (ι → ℂ) → F} {U V : Set (ι → ℂ)}
    (hf : IsDelBarClosedOn f V) (hUV : U ⊆ V) : IsDelBarClosedOn f U :=
  isDelBarClosedOn_iff.mpr fun z hz ↦ isDelBarClosedOn_iff.mp hf z (hUV hz)

/-- Sums of real-differentiable `∂̄`-closed `(0, 1)`-families on `U` are `∂̄`-closed on `U`. -/
theorem IsDelBarClosedOn.add {f g : ι → (ι → ℂ) → F} {U : Set (ι → ℂ)}
    (hf : IsDelBarClosedOn f U) (hg : IsDelBarClosedOn g U)
    (hfd : ∀ z ∈ U, ∀ j, DifferentiableAt ℝ (f j) z)
    (hgd : ∀ z ∈ U, ∀ j, DifferentiableAt ℝ (g j) z) :
    IsDelBarClosedOn (f + g) U := by
  refine isDelBarClosedOn_iff.mpr fun z hz i j ↦ ?_
  simp only [Pi.add_apply]
  rw [TauCeti.conjWirtingerDeriv_add (hfd z hz j) (hgd z hz j),
    TauCeti.conjWirtingerDeriv_add (hfd z hz i) (hgd z hz i), add_apply, add_apply,
    isDelBarClosedOn_iff.mp hf z hz i j, isDelBarClosedOn_iff.mp hg z hz i j]

/-- Differences of real-differentiable `∂̄`-closed `(0, 1)`-families on `U` are `∂̄`-closed on
`U`. -/
theorem IsDelBarClosedOn.sub {f g : ι → (ι → ℂ) → F} {U : Set (ι → ℂ)}
    (hf : IsDelBarClosedOn f U) (hg : IsDelBarClosedOn g U)
    (hfd : ∀ z ∈ U, ∀ j, DifferentiableAt ℝ (f j) z)
    (hgd : ∀ z ∈ U, ∀ j, DifferentiableAt ℝ (g j) z) :
    IsDelBarClosedOn (f - g) U := by
  refine isDelBarClosedOn_iff.mpr fun z hz i j ↦ ?_
  simp only [Pi.sub_apply]
  rw [TauCeti.conjWirtingerDeriv_sub (hfd z hz j) (hgd z hz j),
    TauCeti.conjWirtingerDeriv_sub (hfd z hz i) (hgd z hz i), sub_apply, sub_apply,
    isDelBarClosedOn_iff.mp hf z hz i j, isDelBarClosedOn_iff.mp hg z hz i j]

/-- Complex scalar multiples of a `∂̄`-closed `(0, 1)`-family on `U` are `∂̄`-closed on `U`. -/
theorem IsDelBarClosedOn.const_smul {f : ι → (ι → ℂ) → F} {U : Set (ι → ℂ)}
    (hf : IsDelBarClosedOn f U) (c : ℂ) : IsDelBarClosedOn (c • f) U := by
  refine isDelBarClosedOn_iff.mpr fun z hz i j ↦ ?_
  change TauCeti.conjWirtingerDeriv (c • f j) z (Pi.single i 1) =
    TauCeti.conjWirtingerDeriv (c • f i) z (Pi.single j 1)
  rw [TauCeti.conjWirtingerDeriv_const_smul, TauCeti.conjWirtingerDeriv_const_smul,
    smul_apply, smul_apply, isDelBarClosedOn_iff.mp hf z hz i j]

/-- Negation preserves `Complex.IsDelBarClosedOn`. -/
theorem IsDelBarClosedOn.neg {f : ι → (ι → ℂ) → F} {U : Set (ι → ℂ)}
    (hf : IsDelBarClosedOn f U) : IsDelBarClosedOn (-f) U := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℂ)

/-- On any subsingleton index type `ι` (such as `Fin 1`), every family `f : ι → (ι → ℂ) → F` is
automatically `∂̄`-closed on every subset `U`. -/
theorem isDelBarClosedOn_of_subsingleton [Subsingleton ι] (f : ι → (ι → ℂ) → F)
    (U : Set (ι → ℂ)) : IsDelBarClosedOn f U :=
  isDelBarClosedOn_iff.mpr fun _ _ i j ↦ Subsingleton.elim i j ▸ rfl

/-- For any map `u : (ι → ℂ) → F` that is `C²` at every point of `U`, its coordinate conjugate
Wirtinger gradient `fun j z ↦ ∂u / ∂(conj z_j)` is `∂̄`-closed on `U`. -/
theorem isDelBarClosedOn_conjWirtingerDeriv {u : (ι → ℂ) → F} {U : Set (ι → ℂ)}
    (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z) :
    IsDelBarClosedOn (fun j z ↦ TauCeti.conjWirtingerDeriv u z (Pi.single j 1)) U :=
  isDelBarClosedOn_iff.mpr fun z hz i j ↦
    TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm (hu z hz) (Pi.single j 1) (Pi.single i 1)

end IsDelBarClosedOn

section Witnesses

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma conjWirtingerDeriv_conj_apply_self {n : ℕ} (v₀ : F) (k : Fin n) (z : Fin n → ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : Fin n → ℂ ↦ conj (w k) • v₀) z (Pi.single k 1) = v₀ := by
  have hd : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w k) • v₀) z :=
    (Complex.conjCLE.differentiableAt.comp z (differentiableAt_apply k z)).smul_const v₀
  rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hd]
  let ek : Fin n → ℂ := Pi.single k 1
  have hline : (fun t : ℂ ↦ conj ((z + t • ek) k) • v₀) =
      fun t : ℂ ↦ conj (z k) • v₀ + conj t • v₀ := by ext t; simp [ek, map_add, add_smul]
  change TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ conj ((z + t • ek) k) • v₀) 0 1 = v₀
  rw [hline]
  have hcoe : (Complex.conjCLE : ℂ → ℂ) = conj := funext Complex.conjCLE_apply
  have h1 : HasFDerivAt (fun t : ℂ ↦ conj (z k) • v₀ + conj t • v₀)
      (Complex.conjCLE.toContinuousLinearMap.smulRight v₀) 0 :=
    ((hcoe ▸ Complex.conjCLE.hasFDerivAt (x := (0 : ℂ))).smul_const v₀).const_add (conj (z k) • v₀)
  rw [TauCeti.conjWirtingerDeriv_apply, h1.fderiv]
  have hc1 : (Complex.conjCLE.toContinuousLinearMap.smulRight v₀) 1 = v₀ := by
    simp [ContinuousLinearMap.smulRight_apply]
  have hcI : (Complex.conjCLE.toContinuousLinearMap.smulRight v₀) (I • (1 : ℂ)) = (-I) • v₀ := by
    simp [ContinuousLinearMap.smulRight_apply]
  rw [hc1, hcI, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  module

/-- **Positive witness on `Fin 2 → ℂ`**: when `F` is nontrivial, there exists a nonzero globally
smooth `(0, 1)`-family `f : Fin 2 → (Fin 2 → ℂ) → F` that is `∂̄`-closed on `Set.univ`. -/
theorem exists_isDelBarClosedOn_fin_two [Nontrivial F] :
    ∃ f : Fin 2 → (Fin 2 → ℂ) → F, f ≠ 0 ∧ (∀ j, ContDiff ℝ ∞ (f j)) ∧
      IsDelBarClosedOn f univ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let u : (Fin 2 → ℂ) → F := fun z ↦ conj (z 0) • v₀
  have hcoe : (Complex.conjCLE : ℂ → ℂ) = conj := funext Complex.conjCLE_apply
  have hu : ContDiff ℝ ∞ u := by
    have hconj : ContDiff ℝ ∞ (fun z : Fin 2 → ℂ ↦ conj (z 0)) := by
      simpa only [Function.comp_def, hcoe] using
        Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 0)
    exact hconj.smul contDiff_const
  refine ⟨fun j z ↦ TauCeti.conjWirtingerDeriv u z (Pi.single j 1), ?_, ?_,
    isDelBarClosedOn_conjWirtingerDeriv (U := univ) fun z _ ↦ hu.contDiffAt.of_le (by simp)⟩
  · intro h0
    have hval := congr_fun (congr_fun h0 0) 0
    simp only [Pi.zero_apply] at hval
    rw [conjWirtingerDeriv_conj_apply_self v₀ 0 0] at hval
    exact hv₀ hval
  · exact fun j ↦ contDiff_iff_contDiffAt.2 fun _ ↦
      hu.contDiffAt.conjWirtingerDeriv_apply (by simp) _

/-- **Negative witness on `Fin 2 → ℂ`**: when `F` is nontrivial, the smooth `(0, 1)`-family
`f 0 z = conj (z 1) • v₀`, `f 1 z = 0` (`v₀ ≠ 0`) fails to be `∂̄`-closed on `Set.univ`. -/
theorem exists_not_isDelBarClosedOn_fin_two [Nontrivial F] :
    ∃ f : Fin 2 → (Fin 2 → ℂ) → F, (∀ j, ContDiff ℝ ∞ (f j)) ∧
      ¬ IsDelBarClosedOn f univ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let f : Fin 2 → (Fin 2 → ℂ) → F := fun j z ↦ if j = 0 then conj (z 1) • v₀ else 0
  have hcoe : (Complex.conjCLE : ℂ → ℂ) = conj := funext Complex.conjCLE_apply
  refine ⟨f, fun j ↦ ?_, fun hclosed ↦ hv₀ ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0
      have hconj : ContDiff ℝ ∞ (fun z : Fin 2 → ℂ ↦ conj (z 1)) := by
        simpa only [Function.comp_def, hcoe] using
          Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 1)
      have hf0_eq : f 0 = fun z : Fin 2 → ℂ ↦ conj (z 1) • v₀ := by ext z; simp [f]
      exact hf0_eq ▸ hconj.smul contDiff_const
    · have hf_eq : f j = fun _ : Fin 2 → ℂ ↦ (0 : F) := by ext z; simp [f, hj0]
      exact hf_eq ▸ contDiff_const
  · have h := isDelBarClosedOn_iff.mp hclosed 0 (mem_univ 0) 1 0
    have hf0 : f 0 = fun z : Fin 2 → ℂ ↦ conj (z 1) • v₀ := by ext z; simp [f]
    have hf1 : f 1 = fun _ : Fin 2 → ℂ ↦ (0 : F) := by ext z; simp [f]
    rw [hf0, hf1, conjWirtingerDeriv_conj_apply_self v₀ 1 0,
      (differentiableAt_const (0 : F)).conjWirtingerDeriv_eq_zero, zero_apply] at h
    exact h

end Witnesses

section SliceCauchyPrimitive

variable {ι F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **slice Cauchy primitive** `T_{i₀}(g) : (ι → ℂ) → F` of `g : (ι → ℂ) → F` along coordinate
`i₀ : ι`, obtained by applying the normalized planar Cauchy transform `TauCeti.cauchyTransform` to
the one-variable slice `ζ ↦ g (Function.update z i₀ ζ)` and evaluating at `z i₀`. -/
noncomputable def sliceCauchyPrimitive (i₀ : ι) (g : (ι → ℂ) → F) (z : ι → ℂ) : F :=
  TauCeti.cauchyTransform (fun ζ ↦ g (update z i₀ ζ)) (z i₀)

/-- Explicit defining formula for `Complex.sliceCauchyPrimitive`. -/
theorem sliceCauchyPrimitive_def (i₀ : ι) (g : (ι → ℂ) → F) (z : ι → ℂ) :
    sliceCauchyPrimitive i₀ g z =
      TauCeti.cauchyTransform (fun ζ ↦ g (update z i₀ ζ)) (z i₀) :=
  rfl

/-- `Complex.sliceCauchyPrimitive` vanishes on the identically zero function. -/
@[simp, grind =]
theorem sliceCauchyPrimitive_zero (i₀ : ι) :
    sliceCauchyPrimitive i₀ (0 : (ι → ℂ) → F) = 0 := by
  ext z
  change TauCeti.cauchyTransform (0 : ℂ → F) (z i₀) = 0
  simp

/-- `Complex.sliceCauchyPrimitive` commutes with complex and real scalar multiplications. -/
theorem sliceCauchyPrimitive_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℂ 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (i₀ : ι) (c : 𝕜) (g : (ι → ℂ) → F) :
    sliceCauchyPrimitive i₀ (c • g) = c • sliceCauchyPrimitive i₀ g := by
  ext z
  rw [sliceCauchyPrimitive_def, Pi.smul_apply, sliceCauchyPrimitive_def]
  exact congr_fun (TauCeti.cauchyTransform_smul c (fun ζ ↦ g (update z i₀ ζ))) (z i₀)

/-- If the `i₀`-slice `ζ ↦ g (Function.update z i₀ ζ)` vanishes identically on `ℂ`, then
`sliceCauchyPrimitive i₀ g z = 0`. -/
theorem sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero {i₀ : ι} {g : (ι → ℂ) → F}
    {z : ι → ℂ} (hz : ∀ ζ : ℂ, g (update z i₀ ζ) = 0) :
    sliceCauchyPrimitive i₀ g z = 0 := by
  have hfun : (fun ζ : ℂ ↦ g (update z i₀ ζ)) = 0 := funext hz
  simp [sliceCauchyPrimitive_def, hfun]

end SliceCauchyPrimitive

/-! ### Holomorphic orthogonality of `∂̄` and the dimension-one moment obstruction -/

section IntegrationByPartsAndDimOne

/-- The Haar integral of a directional conjugate Wirtinger derivative `∂w/∂(conj v)` of a
compactly supported `C¹` map `w : E → F` vanishes on any finite-dimensional complex normed space
`E`. -/
theorem integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w : E → F} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (v : E) :
    ∫ z, TauCeti.conjWirtingerDeriv w z v ∂μ = 0 := by
  simp_rw [TauCeti.conjWirtingerDeriv_apply]
  have hi1 : Integrable (fun z ↦ fderiv ℝ w z v) μ :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hw hwc v
  have hi2 : Integrable (fun z ↦ I • fderiv ℝ w z (I • v)) μ :=
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hw hwc (I • v)).smul I
  rw [integral_smul, integral_add hi1 hi2, integral_smul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hwc,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hwc]
  simp

/-- **Holomorphic orthogonality of `∂̄`**: for a compactly supported `C¹` map `u : (ι → ℂ) → F`
into a complex normed space `F` and a scalar function `h : (ι → ℂ) → ℂ` complex differentiable on an
open neighborhood `V` of `tsupport u`, the integral of `h(z) • ∂u/∂(conj z_j)` against any additive
Haar measure `μ` on `ι → ℂ` vanishes for every coordinate `j : ι`. -/
theorem integral_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport
    {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {u : (ι → ℂ) → F} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    {V : Set (ι → ℂ)} (hVo : IsOpen V) (huV : tsupport u ⊆ V)
    {h : (ι → ℂ) → ℂ} (hh : DifferentiableOn ℂ h V) (j : ι) :
    ∫ z, h z • TauCeti.conjWirtingerDeriv u z (Pi.single j 1) ∂μ = 0 := by
  classical
  let w : (ι → ℂ) → F := fun z ↦ if z ∈ V then h z • u z else 0
  have hw_eq_V : EqOn w (fun z ↦ h z • u z) V := fun z hz ↦ by simp [w, hz]
  have hh_smooth : ContDiffOn ℝ 1 h V :=
    (hh.contDiffOn_of_finiteDimensional (n := 1) hVo).restrict_scalars ℝ
  have hw_smooth : ContDiff ℝ 1 w := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ V
    · exact ((hh_smooth.contDiffAt (hVo.mem_nhds hz)).smul hu.contDiffAt).congr_of_eventuallyEq
        (hw_eq_V.eventuallyEq_of_mem (hVo.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (huV hm)] with y hy
      by_cases hyV : y ∈ V <;> simp [w, hyV, hy]
  have hwc : HasCompactSupport w := huc.mono fun z hz hu0 ↦
    hz (by simp only [w, mem_support] at hz; split_ifs at hz <;> simp_all)
  have hpoint : ∀ z, TauCeti.conjWirtingerDeriv w z (Pi.single j 1) =
      h z • TauCeti.conjWirtingerDeriv u z (Pi.single j 1) := fun z ↦ by
    by_cases hz : z ∈ tsupport u
    · have hzV : z ∈ V := huV hz
      have hev : w =ᶠ[𝓝 z] fun y ↦ h y • u y := hw_eq_V.eventuallyEq_of_mem (hVo.mem_nhds hzV)
      have hhz : DifferentiableAt ℂ h z := (hh z hzV).differentiableAt (hVo.mem_nhds hzV)
      rw [hev.conjWirtingerDeriv_eq,
        TauCeti.conjWirtingerDeriv_smul_apply (hhz.restrictScalars ℝ)
          (hu.differentiable one_ne_zero z),
        hhz.conjWirtingerDeriv_eq_zero, zero_apply, zero_smul, add_zero]
    · have hu0 : u =ᶠ[𝓝 z] fun _ ↦ (0 : F) := notMem_tsupport_iff_eventuallyEq.1 hz
      have hw0 : w =ᶠ[𝓝 z] fun _ ↦ (0 : F) :=
        hu0.mono fun y hy ↦ by by_cases hyV : y ∈ V <;> simp [w, hyV, hy]
      rw [hw0.conjWirtingerDeriv_eq, hu0.conjWirtingerDeriv_eq,
        (differentiableAt_const (0 : F)).conjWirtingerDeriv_eq_zero, zero_apply, smul_zero]
  simp_rw [← hpoint]
  exact integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport hw_smooth hwc (Pi.single j 1)

/-- **Monomial moment vanishing for compactly supported `C¹` maps**: for every multi-index
`α : ι → ℕ` and coordinate `j : ι`, the monomial moment
`∫ z, (∏ k, z k ^ α k) • ∂u/∂(conj z_j) ∂μ` vanishes. -/
theorem integral_monomial_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport
    {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {u : (ι → ℂ) → F} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (α : ι → ℕ) (j : ι) :
    ∫ z, (∏ k : ι, z k ^ α k) • TauCeti.conjWirtingerDeriv u z (Pi.single j 1) ∂μ = 0 := by
  have hmon : ∀ s : Finset ι, Differentiable ℂ (fun z : ι → ℂ ↦ ∏ k ∈ s, z k ^ α k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((differentiable_apply a).pow (α a)).mul ih
  exact integral_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport
    hu huc isOpen_univ (subset_univ _) (hmon Finset.univ).differentiableOn j

/-- **Dimension-one moment obstruction**: if `f : ℂ → ℂ` satisfies `∫ z, f z ≠ 0` (in particular for
any continuous compactly supported function with nonzero planar integral), then there exists no
compactly supported `C¹` map `u : ℂ → ℂ` solving `∂u / ∂(conj z) = f` everywhere on `ℂ`. -/
theorem not_exists_hasCompactSupport_conjWirtingerDeriv_eq_of_integral_ne_zero
    {f : ℂ → ℂ} (hint : ∫ z, f z ≠ 0) :
    ¬ ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      ∀ z, TauCeti.conjWirtingerDeriv u z 1 = f z := by
  rintro ⟨u, hu, huc, huf⟩
  apply hint
  simp_rw [← huf]
  exact integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport hu huc 1

/-- **Failure of Ehrenpreis's theorem in dimension one**: on `Fin 1 → ℂ`, there exists a smooth
compactly supported `(0, 1)`-family `f : Fin 1 → (Fin 1 → ℂ) → ℂ` that is `∂̄`-closed on `Set.univ`
yet admits no compactly supported `C¹` `∂̄`-primitive on `Fin 1 → ℂ`. -/
theorem exists_isDelBarClosedOn_fin_one_not_exists_hasCompactSupport_primitive :
    ∃ f : Fin 1 → (Fin 1 → ℂ) → ℂ,
      (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ i, HasCompactSupport (f i)) ∧
      IsDelBarClosedOn f univ ∧
      ¬ ∃ u : (Fin 1 → ℂ) → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
        ∀ z j, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun _ z ↦ (χ (z 0) : ℂ), fun _ ↦ ?_, fun _ ↦ ?_,
    isDelBarClosedOn_of_subsingleton _ univ, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp
      (χ.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℂ) 0))
  · let e : (Fin 1 → ℂ) ≃ₜ ℂ := Homeomorph.funUnique (Fin 1) ℂ
    change HasCompactSupport ((fun w : ℂ ↦ (χ w : ℂ)) ∘ e)
    exact (χ.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph e
  · rintro ⟨u, hu, huc, huf⟩
    let e : ℂ ≃L[ℝ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
    let u₁ : ℂ → ℂ := u ∘ e
    have hu₁ : ContDiff ℝ 1 u₁ := hu.comp e.contDiff
    have huc₁ : HasCompactSupport u₁ := huc.comp_homeomorph e.toHomeomorph
    have hderiv : ∀ w : ℂ, TauCeti.conjWirtingerDeriv u₁ w 1 = (χ w : ℂ) := fun w ↦ by
      have hd : DifferentiableAt ℝ u₁ w := hu₁.differentiable one_ne_zero w
      have hdu : DifferentiableAt ℝ u (e w) := hu.differentiable one_ne_zero (e w)
      rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hd]
      have hline : (fun t : ℂ ↦ u₁ (w + t • (1 : ℂ))) =
          fun t : ℂ ↦ u (e w + t • Pi.single 0 1) := by
        ext t; simp only [u₁, Function.comp_apply, smul_eq_mul, mul_one]
        congr 1; ext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp [e]
      rw [hline, ← TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hdu, huf]
      simp [e]
    have hχ_0 : χ (0 : ℂ) ≠ 0 :=
      (χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)).trans_ne one_ne_zero
    have hpos : 0 < ∫ w : ℂ, χ w :=
      χ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero χ.hasCompactSupport
        (fun _ ↦ χ.nonneg) hχ_0
    have hint_χ : Integrable (χ : ℂ → ℝ) :=
      χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    have hint_ne : ∫ w : ℂ, (χ w : ℂ) ≠ 0 :=
      (Complex.ofRealCLM.integral_comp_comm hint_χ).trans_ne (Complex.ofReal_ne_zero.mpr hpos.ne')
    exact not_exists_hasCompactSupport_conjWirtingerDeriv_eq_of_integral_ne_zero hint_ne
      ⟨u₁, hu₁, huc₁, hderiv⟩

end IntegrationByPartsAndDimOne

/-! ### Ehrenpreis's compactly supported `∂̄`-theorem (`2 ≤ Fintype.card ι`) -/

section EhrenpreisCompactSupport

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma contDiff_update_pair {k : WithTop ℕ∞} (i₀ : ι) :
    ContDiff ℝ k (fun q : (ι → ℂ) × ℂ ↦ update q.1 i₀ q.2) := by
  refine contDiff_pi' fun j ↦ ?_
  by_cases hj : j = i₀
  · subst hj; simpa using contDiff_snd
  · simp only [update_of_ne hj]; fun_prop

/-- **Coordinate Cauchy--Riemann criterion**: a real-differentiable map `g : (ι → ℂ) → F` whose
coordinate conjugate Wirtinger derivatives `∂g/∂(conj z_j)` all vanish at `z` is complex
differentiable at `z`. -/
theorem differentiableAt_of_conjWirtingerDeriv_single_eq_zero
    {g : (ι → ℂ) → F} {z : ι → ℂ} (hg : DifferentiableAt ℝ g z)
    (h0 : ∀ j : ι, TauCeti.conjWirtingerDeriv g z (Pi.single j 1) = 0) :
    DifferentiableAt ℂ g z := by
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hg]
  ext v
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [ContinuousLinearMap.map_smulₛₗ, h0 j, smul_zero]

omit [NormedSpace ℂ F] in
private lemma slice_eq_zero_of_notMem_closedBall {i₀ : ι} {g : (ι → ℂ) → F} {R : ℝ}
    (hR : tsupport g ⊆ closedBall 0 R) (p : ι → ℂ) {x : ℂ} (hx : x ∉ closedBall (0 : ℂ) R) :
    g (update p i₀ x) = 0 := by
  refine notMem_support.mp fun hmem ↦ hx ?_
  have hnorm : ‖update p i₀ x‖ ≤ R := by simpa using hR (subset_tsupport g hmem)
  simpa using (norm_le_pi_norm (update p i₀ x) i₀).trans hnorm

private lemma sliceCauchyPrimitive_eq_zero_of_other_coord_gt {i₀ m : ι} (hm : m ≠ i₀)
    {g : (ι → ℂ) → F} {R : ℝ} (hR : tsupport g ⊆ closedBall 0 R) {z : ι → ℂ} (hz : R < ‖z m‖) :
    sliceCauchyPrimitive i₀ g z = 0 := by
  refine sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦ ?_
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hle : ‖update z i₀ ζ‖ ≤ R := by simpa using hR hmem
  have hm_le : ‖z m‖ ≤ R := by simpa [hm] using (norm_le_pi_norm (update z i₀ ζ) m).trans hle
  linarith

private lemma exists_mem_norm_gt_of_not_isBounded {E : Type*} [NormedAddCommGroup E]
    {W : Set E} (hW : ¬ IsBounded W) (M : ℝ) : ∃ w ∈ W, M < ‖w‖ := by
  by_contra hle
  push Not at hle
  exact hW (isBounded_iff_forall_norm_le.2 ⟨M, hle⟩)

private lemma not_isBounded_compl_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {S : Set E} (hS : IsBounded S) : ¬ IsBounded Sᶜ := fun hSc ↦
  NormedSpace.unbounded_univ ℝ E (union_compl_self S ▸ hS.union hSc)

/-- **Smoothness of the slice Cauchy primitive**: if `g : (ι → ℂ) → F` is `C^k` with compact
support, then `sliceCauchyPrimitive i₀ g` is globally `C^k` on `ι → ℂ`. -/
theorem contDiff_sliceCauchyPrimitive {k : ℕ∞} (i₀ : ι) {g : (ι → ℂ) → F}
    (hg : ContDiff ℝ k g) (hgc : HasCompactSupport g) :
    ContDiff ℝ k (sliceCauchyPrimitive i₀ g) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  let G : (ι → ℂ) → ℂ → F := fun p ζ ↦ g (update p i₀ ζ)
  have hG_smooth : ContDiff ℝ k ↿G := hg.comp (contDiff_update_pair i₀)
  have hint := TauCeti.contDiffOn_integral_sub_inv_smul_with_param isOpen_univ
    (isCompact_closedBall (0 : ℂ) R) (fun p _ _ hx ↦ slice_eq_zero_of_notMem_closedBall hR p hx)
    hG_smooth.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at hint
  have hsplit : ContDiff ℝ k (fun z : ι → ℂ ↦ (z, z i₀)) := by fun_prop
  have heq : sliceCauchyPrimitive i₀ g =
      fun y ↦ (Real.pi : ℂ)⁻¹ • ((fun q : (ι → ℂ) × ℂ ↦ ∫ z, (q.2 - z)⁻¹ • G q.1 z) ∘
        fun z : ι → ℂ ↦ (z, z i₀)) y := by
    ext z; simp [sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply, G]
  exact heq ▸ (hint.comp hsplit).const_smul (Real.pi : ℂ)⁻¹

section CompleteSpace

variable [CompleteSpace F]

/-- **Slice Cauchy solution of the `∂̄`-system**: for any globally `∂̄`-closed family
`f : ι → (ι → ℂ) → F` of compactly supported `C^k` maps (`1 ≤ k`) into a complex Banach space `F`
and any coordinate `i₀ : ι`, the slice Cauchy primitive `sliceCauchyPrimitive i₀ (f i₀)` satisfies
`∂(sliceCauchyPrimitive i₀ (f i₀))/∂(conj z_j) = f j` everywhere on `ι → ℂ` for every `j : ι`. -/
theorem conjWirtingerDeriv_sliceCauchyPrimitive_eq {k : ℕ∞} (hk : 1 ≤ k) (i₀ : ι)
    {f : ι → (ι → ℂ) → F} (hf : ∀ j, ContDiff ℝ k (f j)) (hfc : ∀ j, HasCompactSupport (f j))
    (hclosed : IsDelBarClosedOn f univ) (z : ι → ℂ) (j : ι) :
    TauCeti.conjWirtingerDeriv (sliceCauchyPrimitive i₀ (f i₀)) z (Pi.single j 1) = f j z := by
  have hf1 : ∀ m, ContDiff ℝ 1 (f m) := fun m ↦ (hf m).of_le (by exact_mod_cast hk)
  obtain ⟨R, hR⟩ := (hfc i₀).isCompact.isBounded.subset_closedBall 0
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  let G : (ι → ℂ) → ℂ → F := fun p ζ ↦ f i₀ (update p i₀ ζ)
  have hGs : ∀ p x, p ∈ (univ : Set (ι → ℂ)) → x ∉ closedBall (0 : ℂ) R → G p x = 0 :=
    fun p _ _ hx ↦ slice_eq_zero_of_notMem_closedBall hR p hx
  have hG_smooth : ContDiff ℝ 1 ↿G := (hf1 i₀).comp (contDiff_update_pair i₀)
  have hu_diff : DifferentiableAt ℝ (sliceCauchyPrimitive i₀ (f i₀)) z :=
    (contDiff_sliceCauchyPrimitive i₀ (hf1 i₀) (hfc i₀)).differentiable one_ne_zero z
  rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hu_diff]
  by_cases hj : j = i₀
  · subst hj
    have hline : (fun t : ℂ ↦ sliceCauchyPrimitive j (f j) (z + t • Pi.single j 1)) =
        fun t : ℂ ↦ TauCeti.cauchyTransform (fun ζ ↦ f j (update z j ζ)) (z j + t • (1 : ℂ)) := by
      ext t; simp only [sliceCauchyPrimitive_def, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      congr 2; funext ζ; congr 1; ext m; by_cases hm : m = j <;> simp [hm]
    rw [hline]
    have hslice_c : HasCompactSupport (fun ζ ↦ f j (update z j ζ)) :=
      HasCompactSupport.intro hK fun x hx ↦ hGs z x (mem_univ z) hx
    have hslice_s : ContDiff ℝ 1 (fun ζ ↦ f j (update z j ζ)) :=
      hG_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hT_diff : DifferentiableAt ℝ (TauCeti.cauchyTransform (fun ζ ↦ f j (update z j ζ)))
        (z j) :=
      (hslice_c.contDiff_cauchyTransform hslice_s).differentiable one_ne_zero (z j)
    rw [← TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hT_diff 1,
      hslice_c.conjWirtingerDeriv_cauchyTransform hslice_s (z j), update_eq_self]
  · have hline : (fun t : ℂ ↦ sliceCauchyPrimitive i₀ (f i₀) (z + t • Pi.single j 1)) =
        (Real.pi : ℂ)⁻¹ • fun t : ℂ ↦
          ∫ ζ, (z i₀ - ζ)⁻¹ • G (z + t • Pi.single j 1) ζ := by
      ext t; simp only [sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), smul_zero, add_zero, G]
    rw [hline, TauCeti.conjWirtingerDeriv_const_smul, smul_apply]
    have hparam_diff : DifferentiableAt ℝ (fun q : ι → ℂ ↦ ∫ ζ, (z i₀ - ζ)⁻¹ • G q ζ) z :=
      (TauCeti.hasFDerivAt_integral_sub_inv_smul_with_param isOpen_univ hK hGs
        hG_smooth.contDiffOn (mem_univ z) (z i₀)).differentiableAt
    rw [← TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hparam_diff (Pi.single j 1),
      TauCeti.conjWirtingerDeriv_integral_sub_inv_smul_with_param isOpen_univ hK hGs
        hG_smooth.contDiffOn (mem_univ z) (z i₀) (Pi.single j 1)]
    have hG_deriv : ∀ ζ : ℂ, TauCeti.conjWirtingerDeriv (fun q ↦ G q ζ) z (Pi.single j 1) =
        TauCeti.conjWirtingerDeriv (fun ζ' ↦ f j (update z i₀ ζ')) ζ 1 := fun ζ ↦ by
      have hq_diff : DifferentiableAt ℝ (fun q ↦ G q ζ) z :=
        (hG_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero z
      have hupd_line : ∀ t : ℂ, update (z + t • Pi.single j 1) i₀ ζ =
          update z i₀ ζ + t • Pi.single j 1 := fun t ↦ by
        ext m; by_cases hm : m = i₀ <;> simp [hm, Ne.symm hj]
      rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hq_diff]
      simp only [G, hupd_line]
      rw [← TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
        ((hf1 i₀).differentiable one_ne_zero (update z i₀ ζ)) (Pi.single j 1),
        isDelBarClosedOn_iff.mp hclosed (update z i₀ ζ) (mem_univ _) j i₀]
      have hfj_slice_diff : DifferentiableAt ℝ (fun ζ' ↦ f j (update z i₀ ζ')) ζ :=
        ((hf1 j).comp ((contDiff_update_pair i₀).comp
          (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero ζ
      rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
        ((hf1 j).differentiable one_ne_zero (update z i₀ ζ)) (Pi.single i₀ 1),
        TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hfj_slice_diff 1]
      congr 2; funext t; congr 1; ext m; by_cases hm : m = i₀ <;> simp [hm]
    simp_rw [hG_deriv]
    rw [← TauCeti.cauchyTransform_apply]
    obtain ⟨Rj, hRj⟩ := (hfc j).isCompact.isBounded.subset_closedBall 0
    have hfj_c : HasCompactSupport (fun ζ' ↦ f j (update z i₀ ζ')) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) Rj) fun x hx ↦
        slice_eq_zero_of_notMem_closedBall hRj z hx
    have hfj_s : ContDiff ℝ 1 (fun ζ' ↦ f j (update z i₀ ζ')) :=
      (hf1 j).comp ((contDiff_update_pair i₀).comp (contDiff_const.prodMk contDiff_id))
    simpa only [update_eq_self] using hfj_c.cauchyTransform_conjWirtingerDeriv hfj_s (z i₀)

/-- **Coordinate-independence of the slice Cauchy primitive**: for any globally `∂̄`-closed family
`f : ι → (ι → ℂ) → F` of compactly supported `C^k` maps (`1 ≤ k`), the slice Cauchy primitives
along any two coordinates `i₀, i₁ : ι` coincide everywhere on `ι → ℂ`. -/
theorem sliceCauchyPrimitive_eq_sliceCauchyPrimitive {k : ℕ∞} (hk : 1 ≤ k) (i₀ i₁ : ι)
    {f : ι → (ι → ℂ) → F} (hf : ∀ j, ContDiff ℝ k (f j)) (hfc : ∀ j, HasCompactSupport (f j))
    (hclosed : IsDelBarClosedOn f univ) :
    sliceCauchyPrimitive i₀ (f i₀) = sliceCauchyPrimitive i₁ (f i₁) := by
  rcases eq_or_ne i₀ i₁ with rfl | hne
  · rfl
  · have hf1 : ∀ m, ContDiff ℝ 1 (f m) := fun m ↦ (hf m).of_le (by exact_mod_cast hk)
    obtain ⟨R₀, hR₀⟩ := (hfc i₀).isCompact.isBounded.subset_closedBall 0
    obtain ⟨R₁, hR₁⟩ := (hfc i₁).isCompact.isBounded.subset_closedBall 0
    set R := max 0 (max R₀ R₁)
    have hR_nonneg : 0 ≤ R := le_max_left _ _
    have hR₀_le : R₀ ≤ R := (le_max_left R₀ R₁).trans (le_max_right _ _)
    have hR₁_le : R₁ ≤ R := (le_max_right R₀ R₁).trans (le_max_right _ _)
    set u₀ := sliceCauchyPrimitive i₀ (f i₀)
    set u₁ := sliceCauchyPrimitive i₁ (f i₁)
    have hu₀_diff : Differentiable ℝ u₀ :=
      (contDiff_sliceCauchyPrimitive i₀ (hf1 i₀) (hfc i₀)).differentiable one_ne_zero
    have hu₁_diff : Differentiable ℝ u₁ :=
      (contDiff_sliceCauchyPrimitive i₁ (hf1 i₁) (hfc i₁)).differentiable one_ne_zero
    have hdiff_holo : Differentiable ℂ (u₀ - u₁) := fun z ↦ by
      refine differentiableAt_of_conjWirtingerDeriv_single_eq_zero
        ((hu₀_diff z).sub (hu₁_diff z)) fun j ↦ ?_
      rw [TauCeti.conjWirtingerDeriv_sub (hu₀_diff z) (hu₁_diff z), sub_apply,
        conjWirtingerDeriv_sliceCauchyPrimitive_eq hk i₀ hf hfc hclosed z j,
        conjWirtingerDeriv_sliceCauchyPrimitive_eq hk i₁ hf hfc hclosed z j, sub_self]
    have hdiff_an : AnalyticOnNhd ℂ (u₀ - u₁) univ :=
      hdiff_holo.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
    let p₀ : ι → ℂ := fun _ ↦ ((R + 1 : ℝ) : ℂ)
    have hp₀_norm : ∀ m : ι, R < ‖p₀ m‖ := fun m ↦ by
      simp only [p₀, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
      linarith
    let U_far : Set (ι → ℂ) := {z | R < ‖z i₁‖} ∩ {z | R < ‖z i₀‖}
    have hU_open : IsOpen U_far :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i₁))).inter
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i₀)))
    have heq_zero : EqOn (u₀ - u₁) 0 univ := by
      refine hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ p₀) ?_
      filter_upwards [hU_open.mem_nhds ⟨hp₀_norm i₁, hp₀_norm i₀⟩] with z ⟨hz₁, hz₀⟩
      have h0 : u₀ z = 0 := sliceCauchyPrimitive_eq_zero_of_other_coord_gt hne.symm
        (hR₀.trans (closedBall_subset_closedBall hR₀_le)) hz₁
      have h1 : u₁ z = 0 := sliceCauchyPrimitive_eq_zero_of_other_coord_gt hne
        (hR₁.trans (closedBall_subset_closedBall hR₁_le)) hz₀
      simp [Pi.sub_apply, h0, h1]
    ext z
    exact sub_eq_zero.mp (heq_zero (mem_univ z))

/-- **Compact support of the slice Cauchy primitive in dimension `2 ≤ Fintype.card ι`**: for any
globally `∂̄`-closed family `f : ι → (ι → ℂ) → F` of compactly supported `C^k` maps (`1 ≤ k`) on
`ι → ℂ` with `2 ≤ Fintype.card ι`, `sliceCauchyPrimitive i₀ (f i₀)` has compact support. -/
theorem hasCompactSupport_sliceCauchyPrimitive_of_card_ge_two {k : ℕ∞}
    (hcard : 2 ≤ Fintype.card ι) (hk : 1 ≤ k) (i₀ : ι)
    {f : ι → (ι → ℂ) → F} (hf : ∀ j, ContDiff ℝ k (f j)) (hfc : ∀ j, HasCompactSupport (f j))
    (hclosed : IsDelBarClosedOn f univ) :
    HasCompactSupport (sliceCauchyPrimitive i₀ (f i₀)) := by
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : ι, i₁ ≠ i₀ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
  have hKcpt : IsCompact (⋃ j : ι, tsupport (f j)) :=
    isCompact_iUnion fun j ↦ (hfc j).isCompact
  obtain ⟨R, hR⟩ := hKcpt.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℂ) (max R 0)) fun z hz ↦ ?_
  have hnorm_gt : max R 0 < ‖z‖ := by simpa using hz
  obtain ⟨m, -, hm_gt⟩ : ∃ m ∈ Finset.univ, max R 0 < ‖z m‖ := by
    by_contra hle; push Not at hle
    exact hnorm_gt.not_ge ((pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
      fun m ↦ hle m (Finset.mem_univ m))
  have hmR : R < ‖z m‖ := (le_max_left R 0).trans_lt hm_gt
  by_cases hmi₀ : m = i₀
  · subst hmi₀
    rw [sliceCauchyPrimitive_eq_sliceCauchyPrimitive hk m i₁ hf hfc hclosed]
    exact sliceCauchyPrimitive_eq_zero_of_other_coord_gt hi₁.symm
      ((subset_iUnion (fun j ↦ tsupport (f j)) i₁).trans hR) hmR
  · exact sliceCauchyPrimitive_eq_zero_of_other_coord_gt hmi₀
      ((subset_iUnion (fun j ↦ tsupport (f j)) i₀).trans hR) hmR

/-- **Exterior vanishing on unbounded connected components**: in complex dimension
`2 ≤ Fintype.card ι`, `sliceCauchyPrimitive i₀ (f i₀)` vanishes identically on every unbounded
connected open subset `W ⊆ (⋃ j, tsupport (f j))ᶜ`. -/
theorem sliceCauchyPrimitive_eq_zero_on_unbounded_connected {k : ℕ∞}
    (hcard : 2 ≤ Fintype.card ι) (hk : 1 ≤ k) (i₀ : ι)
    {f : ι → (ι → ℂ) → F} (hf : ∀ j, ContDiff ℝ k (f j)) (hfc : ∀ j, HasCompactSupport (f j))
    (hclosed : IsDelBarClosedOn f univ)
    {W : Set (ι → ℂ)} (hWo : IsOpen W) (hWc : IsConnected W)
    (hW_sub : W ⊆ (⋃ j, tsupport (f j))ᶜ) (hW_unb : ¬ IsBounded W) :
    EqOn (sliceCauchyPrimitive i₀ (f i₀)) 0 W := by
  set u := sliceCauchyPrimitive i₀ (f i₀)
  have hf1 : ∀ m, ContDiff ℝ 1 (f m) := fun m ↦ (hf m).of_le (by exact_mod_cast hk)
  have hu_diff : Differentiable ℝ u :=
    (contDiff_sliceCauchyPrimitive i₀ (hf1 i₀) (hfc i₀)).differentiable one_ne_zero
  have hu_cpt : HasCompactSupport u :=
    hasCompactSupport_sliceCauchyPrimitive_of_card_ge_two hcard hk i₀ hf hfc hclosed
  obtain ⟨M, hM⟩ := hu_cpt.isCompact.isBounded.subset_closedBall 0
  have hu_holo : DifferentiableOn ℂ u W := fun z hz ↦ by
    refine (differentiableAt_of_conjWirtingerDeriv_single_eq_zero (hu_diff z) fun j ↦ ?_
      ).differentiableWithinAt
    rw [conjWirtingerDeriv_sliceCauchyPrimitive_eq hk i₀ hf hfc hclosed z j]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hW_sub hz (mem_iUnion.mpr ⟨j, hmem⟩)
  have hu_an : AnalyticOnNhd ℂ u W := hu_holo.analyticOnNhd_of_finiteDimensional hWo
  obtain ⟨w₀, hw₀W, hw₀M⟩ := exists_mem_norm_gt_of_not_isBounded hW_unb M
  have h_far_open : IsOpen {z : ι → ℂ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
  refine hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc.isPreconnected hw₀W ?_
  filter_upwards [(hWo.inter h_far_open).mem_nhds ⟨hw₀W, hw₀M⟩] with z ⟨_, hzM⟩
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦
    (lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hM hmem)) hzM).false

/-- **Support containment in compact sets with connected complement**: in complex dimension
`2 ≤ Fintype.card ι`, if `L ⊆ ι → ℂ` is a compact set containing `⋃ j, tsupport (f j)` whose
complement `Lᶜ` is connected, then `tsupport (sliceCauchyPrimitive i₀ (f i₀)) ⊆ L`. -/
theorem tsupport_sliceCauchyPrimitive_subset_of_isConnected_compl {k : ℕ∞}
    (hcard : 2 ≤ Fintype.card ι) (hk : 1 ≤ k) (i₀ : ι)
    {f : ι → (ι → ℂ) → F} (hf : ∀ j, ContDiff ℝ k (f j)) (hfc : ∀ j, HasCompactSupport (f j))
    (hclosed : IsDelBarClosedOn f univ)
    {L : Set (ι → ℂ)} (hL : IsCompact L) (hKL : (⋃ j, tsupport (f j)) ⊆ L)
    (hLc : IsConnected Lᶜ) :
    tsupport (sliceCauchyPrimitive i₀ (f i₀)) ⊆ L := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h_nontriv : Nontrivial (ι → ℂ) := inferInstance
  have hzero := sliceCauchyPrimitive_eq_zero_on_unbounded_connected hcard hk i₀ hf hfc hclosed
    hL.isClosed.isOpen_compl hLc (compl_subset_compl.mpr hKL)
    (not_isBounded_compl_of_isBounded hL.isBounded)
  exact closure_minimal (fun z hz ↦ by_contra fun hzL ↦ hz (hzero hzL)) hL.isClosed

/-- **Ehrenpreis's compactly supported `∂̄`-theorem** (`2 ≤ Fintype.card ι`): for every globally
`∂̄`-closed family `f : ι → (ι → ℂ) → F` of compactly supported `C^k` maps (`1 ≤ k`) into a complex
Banach space `F`, there exists a unique compactly supported `C¹` map `u : (ι → ℂ) → F` satisfying
`∂u / ∂(conj z_j) = f j` everywhere on `ι → ℂ` for every `j : ι`; moreover `u` is of class `C^k`
and coincides with `sliceCauchyPrimitive i₀ (f i₀)` for every `i₀ : ι`. -/
theorem existsUnique_hasCompactSupport_conjWirtingerDeriv_eq {k : ℕ∞}
    (hcard : 2 ≤ Fintype.card ι) (hk : 1 ≤ k)
    {f : ι → (ι → ℂ) → F} (hf : ∀ j, ContDiff ℝ k (f j)) (hfc : ∀ j, HasCompactSupport (f j))
    (hclosed : IsDelBarClosedOn f univ) :
    ∃! u : (ι → ℂ) → F, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      ∀ z j, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h_nontriv : Nontrivial (ι → ℂ) := inferInstance
  obtain ⟨i₀⟩ := hne
  set u₀ := sliceCauchyPrimitive i₀ (f i₀)
  have hu₀_c1 : ContDiff ℝ 1 u₀ :=
    (contDiff_sliceCauchyPrimitive i₀ (hf i₀) (hfc i₀)).of_le (by exact_mod_cast hk)
  have hu₀_cpt : HasCompactSupport u₀ :=
    hasCompactSupport_sliceCauchyPrimitive_of_card_ge_two hcard hk i₀ hf hfc hclosed
  have hu₀_sol : ∀ z j, TauCeti.conjWirtingerDeriv u₀ z (Pi.single j 1) = f j z :=
    conjWirtingerDeriv_sliceCauchyPrimitive_eq hk i₀ hf hfc hclosed
  refine ⟨u₀, ⟨hu₀_c1, hu₀_cpt, hu₀_sol⟩, fun v ⟨hv_c1, hv_cpt, hv_sol⟩ ↦ ?_⟩
  have hdiff_c1 : ContDiff ℝ 1 (v - u₀) := hv_c1.sub hu₀_c1
  have hdiff_cpt : HasCompactSupport (v - u₀) := hv_cpt.sub hu₀_cpt
  have hdiff_holo : Differentiable ℂ (v - u₀) := fun z ↦ by
    refine differentiableAt_of_conjWirtingerDeriv_single_eq_zero
      (hdiff_c1.differentiable one_ne_zero z) fun j ↦ ?_
    rw [TauCeti.conjWirtingerDeriv_sub (hv_c1.differentiable one_ne_zero z)
        (hu₀_c1.differentiable one_ne_zero z), sub_apply, hv_sol z j, hu₀_sol z j, sub_self]
  have hdiff_an : AnalyticOnNhd ℂ (v - u₀) univ :=
    hdiff_holo.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  obtain ⟨M, hM⟩ := hdiff_cpt.isCompact.isBounded.subset_closedBall 0
  obtain ⟨w₀, -, hw₀M⟩ :=
    exists_mem_norm_gt_of_not_isBounded (NormedSpace.unbounded_univ ℝ (ι → ℂ)) M
  have h_far_open : IsOpen {z : ι → ℂ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have heq_zero : EqOn (v - u₀) 0 univ := by
    refine hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ w₀) ?_
    filter_upwards [h_far_open.mem_nhds hw₀M] with z hzM
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦
      (lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hM hmem)) hzM).false
  ext z
  exact sub_eq_zero.mp (heq_zero (mem_univ z))

end CompleteSpace

end EhrenpreisCompactSupport

/-! ### Hartogs--Bochner boundary extension theorem (`2 ≤ Fintype.card ι`) -/

section HartogsBochner

/-- Whenever a subset `Ω` of a topological space satisfies `interior (closure Ω) ⊆ Ω` (in particular
for any regular open domain `interior (closure Ω) = Ω`), every boundary point in `frontier Ω` lies
in the closure of the exterior `(closure Ω)ᶜ`. -/
theorem frontier_subset_closure_compl_closure_of_interior_closure_subset
    {X : Type*} [TopologicalSpace X] {Ω : Set X} (h : interior (closure Ω) ⊆ Ω) :
    frontier Ω ⊆ closure (closure Ω)ᶜ := by
  rw [closure_compl]
  exact fun _ hx hx_int ↦ hx.2 (interior_maximal (h.trans subset_rfl) isOpen_interior hx_int)

section Existence

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- **Hartogs--Bochner boundary extension theorem** (`2 ≤ Fintype.card ι`): let `Ω ⊆ ι → ℂ` be a
bounded open set whose exterior `(closure Ω)ᶜ` is connected and satisfies
`frontier Ω ⊆ closure (closure Ω)ᶜ`, let `U ⊆ ι → ℂ` be an open neighborhood of `frontier Ω`, and
let `f : (ι → ℂ) → F` be complex differentiable on `U` into a complex Banach space `F`. Then there
exist an open neighborhood `W ⊆ U` of `frontier Ω` and a map `F_ext : (ι → ℂ) → F` complex
differentiable on `Ω ∪ W` (in particular on `Ω`) such that `Set.EqOn F_ext f W`. -/
theorem hartogs_bochner_extension (hcard : 2 ≤ Fintype.card ι)
    {Ω U : Set (ι → ℂ)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    (hΩc : IsConnected (closure Ω)ᶜ) (hΩf : frontier Ω ⊆ closure (closure Ω)ᶜ)
    (hUo : IsOpen U) (hfrU : frontier Ω ⊆ U)
    {f : (ι → ℂ) → F} (hf : DifferentiableOn ℂ f U) :
    ∃ W ⊆ U, IsOpen W ∧ frontier Ω ⊆ W ∧
      ∃ F_ext : (ι → ℂ) → F, DifferentiableOn ℂ F_ext (Ω ∪ W) ∧ EqOn F_ext f W := by
  classical
  have hcl_cpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hfr_cpt : IsCompact (frontier Ω) :=
    hcl_cpt.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ψ, hψ, -, hψ_one, -, hψU⟩ := hfr_cpt.exists_contDiff_cutoff hUo hfrU
  set V : Set (ι → ℂ) := interior (ψ ⁻¹' {1}) ∩ U
  have hVo : IsOpen V := isOpen_interior.inter hUo
  have hVU : V ⊆ U := inter_subset_right
  have hfrV : frontier Ω ⊆ V := subset_inter hψ_one hfrU
  let f_tilde : (ι → ℂ) → F := fun z ↦ ψ z • f z
  have hft_smooth : ContDiff ℝ ∞ f_tilde :=
    ((hf.contDiffOn_of_finiteDimensional hUo).restrict_scalars ℝ
      ).contDiff_smul_of_tsupport_subset hUo hψ.contDiffOn hψU
  have hft_eq_V : EqOn f_tilde f V := fun z hz ↦ by
    have h1 : ψ z = 1 := interior_subset hz.1
    simp [f_tilde, h1]
  have hft_dbar_V : ∀ z ∈ V, ∀ j : ι, TauCeti.conjWirtingerDeriv f_tilde z (Pi.single j 1) = 0 := by
    intro z hz j
    have hev : f_tilde =ᶠ[𝓝 z] f := hft_eq_V.eventuallyEq_of_mem (hVo.mem_nhds hz)
    have hfz : DifferentiableAt ℂ f z := (hf z (hVU hz)).differentiableAt (hUo.mem_nhds (hVU hz))
    rw [hev.conjWirtingerDeriv_eq, hfz.conjWirtingerDeriv_eq_zero, zero_apply]
  let g : ι → (ι → ℂ) → F := fun j z ↦
    if z ∈ Ω then TauCeti.conjWirtingerDeriv f_tilde z (Pi.single j 1) else 0
  have hg_zero_nhds : ∀ {z : ι → ℂ}, z ∉ Ω → ∀ j, g j =ᶠ[𝓝 z] fun _ ↦ (0 : F) := fun {z} hzΩ j ↦ by
    have hzOpen : z ∈ V ∪ (closure Ω)ᶜ := by
      by_cases hzCl : z ∈ closure Ω
      · exact Or.inl (hfrV ⟨hzCl, by rwa [hΩo.interior_eq]⟩)
      · exact Or.inr hzCl
    filter_upwards [(hVo.union isClosed_closure.isOpen_compl).mem_nhds hzOpen] with y hy
    rcases hy with hyV | hyCl
    · by_cases hyΩ : y ∈ Ω <;> simp [g, hyΩ, hft_dbar_V y hyV j]
    · have hyΩ : y ∉ Ω := fun h ↦ hyCl (subset_closure h)
      simp [g, hyΩ]
  have hg_smooth : ∀ j, ContDiff ℝ ∞ (g j) := fun j ↦ contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hzΩ : z ∈ Ω
    · refine (hft_smooth.contDiffAt.conjWirtingerDeriv_apply (by simp)
        (Pi.single j 1)).congr_of_eventuallyEq ?_
      filter_upwards [hΩo.mem_nhds hzΩ] with y hy; simp [g, hy]
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (hg_zero_nhds hzΩ j)
  have hg_tsupp_sub : ∀ j, tsupport (g j) ⊆ closure Ω \ V := fun j ↦
    closure_minimal (fun z hz ↦ by
      have hzΩ : z ∈ Ω := by_contra fun h ↦ hz (by simp [g, h])
      exact ⟨subset_closure hzΩ, fun hzV ↦ hz (by simp [g, hzΩ, hft_dbar_V z hzV j])⟩)
      (isClosed_closure.sdiff hVo)
  have hg_cpt : ∀ j, HasCompactSupport (g j) := fun j ↦
    hcl_cpt.of_isClosed_subset (isClosed_tsupport _) ((hg_tsupp_sub j).trans sdiff_subset)
  have hg_closed : IsDelBarClosedOn g univ := isDelBarClosedOn_iff.mpr fun z _ i j ↦ by
    by_cases hzΩ : z ∈ Ω
    · have hev : ∀ m, g m =ᶠ[𝓝 z] fun y ↦ TauCeti.conjWirtingerDeriv f_tilde y (Pi.single m 1) :=
        fun m ↦ Filter.eventually_of_mem (hΩo.mem_nhds hzΩ) fun y hy ↦ by simp [g, hy]
      rw [(hev j).conjWirtingerDeriv_eq, (hev i).conjWirtingerDeriv_eq]
      exact TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm
        (hft_smooth.contDiffAt.of_le (by simp)) (Pi.single j 1) (Pi.single i 1)
    · rw [(hg_zero_nhds hzΩ j).conjWirtingerDeriv_eq, (hg_zero_nhds hzΩ i).conjWirtingerDeriv_eq,
        (differentiableAt_const (0 : F)).conjWirtingerDeriv_eq_zero, zero_apply, zero_apply]
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h_nontriv : Nontrivial (ι → ℂ) := inferInstance
  obtain ⟨i₀⟩ := hne
  set u := sliceCauchyPrimitive i₀ (g i₀)
  have hu_smooth : ContDiff ℝ ∞ u := contDiff_sliceCauchyPrimitive i₀ (hg_smooth i₀) (hg_cpt i₀)
  have hu_dbar : ∀ z j, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = g j z :=
    conjWirtingerDeriv_sliceCauchyPrimitive_eq (by simp) i₀ hg_smooth hg_cpt hg_closed
  have h_disj_ext : (closure Ω)ᶜ ⊆ (⋃ j, tsupport (g j))ᶜ := fun z hz hmem ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact hz (hg_tsupp_sub j hj).1
  have hu_zero_ext : EqOn u 0 (closure Ω)ᶜ :=
    sliceCauchyPrimitive_eq_zero_on_unbounded_connected hcard (by simp) i₀
      hg_smooth hg_cpt hg_closed isClosed_closure.isOpen_compl hΩc h_disj_ext
      (not_isBounded_compl_of_isBounded hΩb.closure)
  choose r hr_pos hr_sub using fun p : frontier Ω ↦
    Metric.mem_nhds_iff.mp (hVo.mem_nhds (hfrV p.property))
  set W : Set (ι → ℂ) := ⋃ p : frontier Ω, ball p.val (r p)
  have hWo : IsOpen W := isOpen_iUnion fun _ ↦ isOpen_ball
  have hWV : W ⊆ V := iUnion_subset fun p ↦ hr_sub p
  have hfrW : frontier Ω ⊆ W := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  have hu_zero_W : EqOn u 0 W := fun z hz ↦ by
    obtain ⟨p, hpz⟩ := mem_iUnion.mp hz
    have hu_holo_ball : DifferentiableOn ℂ u (ball p.val (r p)) := fun y hy ↦ by
      refine (differentiableAt_of_conjWirtingerDeriv_single_eq_zero
        (hu_smooth.differentiable (by simp) y) fun j ↦ ?_).differentiableWithinAt
      rw [hu_dbar y j]
      by_cases hyΩ : y ∈ Ω <;> simp [g, hyΩ, hft_dbar_V y (hr_sub p hy) j]
    obtain ⟨q, hq_ball, hq_ext⟩ :=
      mem_closure_iff.mp (hΩf p.property) (ball p.val (r p)) isOpen_ball (mem_ball_self (hr_pos p))
    exact (hu_holo_ball.analyticOnNhd_of_finiteDimensional isOpen_ball
      ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball p.val (r p)).isPreconnected hq_ball
      (hu_zero_ext.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hq_ext)) hpz
  refine ⟨W, hWV.trans hVU, hWo, hfrW, f_tilde - u, ?_, fun z hz ↦ ?_⟩
  · intro z hz
    refine (differentiableAt_of_conjWirtingerDeriv_single_eq_zero
      ((hft_smooth.sub hu_smooth).differentiable (by simp) z) fun j ↦ ?_).differentiableWithinAt
    change TauCeti.conjWirtingerDeriv (f_tilde - u) z (Pi.single j 1) = 0
    rw [TauCeti.conjWirtingerDeriv_sub (hft_smooth.differentiable (by simp) z)
        (hu_smooth.differentiable (by simp) z), sub_apply, hu_dbar z j]
    rcases hz with hzΩ | hzW
    · simp [g, hzΩ]
    · by_cases hyΩ : z ∈ Ω <;> simp [g, hyΩ, hft_dbar_V z (hWV hzW) j]
  · simp [Pi.sub_apply, hft_eq_V (hWV hz), hu_zero_W hz]

end Existence

section Uniqueness

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma exists_mem_inter_of_nonempty_of_isBounded (hcard : 1 ≤ Fintype.card ι)
    {Ω W : Set (ι → ℂ)} (hΩne : Ω.Nonempty) (hΩb : IsBounded Ω)
    (hWo : IsOpen W) (hfrW : frontier Ω ⊆ W) : ∃ q, q ∈ Ω ∧ q ∈ W := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp hcard
  have h_nontriv : Nontrivial (ι → ℂ) := inferInstance
  have hΩ_ne_univ : Ω ≠ univ := fun heq ↦ NormedSpace.unbounded_univ ℝ (ι → ℂ) (heq ▸ hΩb)
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨hΩne, hΩ_ne_univ⟩
  obtain ⟨q, hqW, hqΩ⟩ := mem_closure_iff.mp hp.1 W hWo (hfrW hp)
  exact ⟨q, hqΩ, hqW⟩

/-- **Hartogs--Bochner agreement on connected `Ω ∩ U`**: if `F_ext` is complex differentiable on
`Ω ∪ W`, agrees with a map `f` complex differentiable on `U` along an open neighborhood `W ⊆ U` of
`frontier Ω`, and `Ω ∩ U` is connected, then `Set.EqOn F_ext f (Ω ∩ U)` (so `F_ext` extends `f`
from all of `Ω ∩ U` to `Ω`). -/
theorem hartogs_bochner_extension_eqOn_of_isConnected (hcard : 1 ≤ Fintype.card ι)
    {Ω U W : Set (ι → ℂ)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    (hUo : IsOpen U) (hWo : IsOpen W) (hWU : W ⊆ U) (hfrW : frontier Ω ⊆ W)
    (hconn : IsConnected (Ω ∩ U))
    {f F_ext : (ι → ℂ) → F} (hf : DifferentiableOn ℂ f U)
    (hFd : DifferentiableOn ℂ F_ext (Ω ∪ W)) (hFW : EqOn F_ext f W) :
    EqOn F_ext f (Ω ∩ U) := by
  obtain ⟨q, hqΩ, hqW⟩ := exists_mem_inter_of_nonempty_of_isBounded hcard
    (hconn.nonempty.mono inter_subset_left) hΩb hWo hfrW
  have hopen : IsOpen (Ω ∩ U) := hΩo.inter hUo
  have hFa : AnalyticOnNhd ℂ F_ext (Ω ∩ U) :=
    (hFd.mono (inter_subset_left.trans subset_union_left)).analyticOnNhd_of_finiteDimensional hopen
  have hfa : AnalyticOnNhd ℂ f (Ω ∩ U) :=
    (hf.mono inter_subset_right).analyticOnNhd_of_finiteDimensional hopen
  refine hFa.eqOn_of_preconnected_of_eventuallyEq hfa hconn.isPreconnected ⟨hqΩ, hWU hqW⟩ ?_
  filter_upwards [hWo.mem_nhds hqW] with z hz
  exact hFW hz

/-- **Uniqueness of Hartogs--Bochner extensions on connected domains**: if `Ω ⊆ ι → ℂ` (`1 ≤ |ι|`)
is a nonempty bounded connected open set and `W` is an open neighborhood of `frontier Ω`, then any
two maps `F₁, F₂ : (ι → ℂ) → F` complex differentiable on `Ω` that agree on `Ω ∩ W` agree
everywhere on `Ω`. -/
theorem hartogs_bochner_extension_unique_on_domain (hcard : 1 ≤ Fintype.card ι)
    {Ω W : Set (ι → ℂ)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) (hΩc : IsConnected Ω)
    (hWo : IsOpen W) (hfrW : frontier Ω ⊆ W)
    {F₁ F₂ : (ι → ℂ) → F} (hF₁ : DifferentiableOn ℂ F₁ Ω) (hF₂ : DifferentiableOn ℂ F₂ Ω)
    (hEq : EqOn F₁ F₂ (Ω ∩ W)) :
    EqOn F₁ F₂ Ω := by
  obtain ⟨q, hqΩ, hqW⟩ := exists_mem_inter_of_nonempty_of_isBounded hcard
    hΩc.nonempty hΩb hWo hfrW
  have hF₁a : AnalyticOnNhd ℂ F₁ Ω := hF₁.analyticOnNhd_of_finiteDimensional hΩo
  have hF₂a : AnalyticOnNhd ℂ F₂ Ω := hF₂.analyticOnNhd_of_finiteDimensional hΩo
  refine hF₁a.eqOn_of_preconnected_of_eventuallyEq hF₂a hΩc.isPreconnected hqΩ ?_
  filter_upwards [(hΩo.inter hWo).mem_nhds ⟨hqΩ, hqW⟩] with z hz
  exact hEq hz

end Uniqueness

end HartogsBochner

end Complex
