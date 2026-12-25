module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Complex.Wirtinger.Forms
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Data.Finset.Basic

/-!
# Twisted Wirtinger Operators, Weighted Formal Adjoints, and Integration by Parts

Twisted `(1, 0)` Wirtinger operators (`Complex.twistedWirtingerDeriv`), weighted formal adjoints
(`Complex.weightedDelBarAdjOne`, `Complex.weightedDelBarAdj`), signed contraction slices
(`Complex.signedFormSlice`), the Levi commutator identity, and weighted integration by parts on
`ι → ℂ` with respect to `e^{-φ(z)} dμ(z)`.

## Main declarations

* `Complex.twistedWirtingerDeriv`, `Complex.weightedDelBarAdjOne`, `Complex.weightedDelBarAdj`,
  `Complex.signedFormSlice`: twisted Wirtinger operators, weighted formal adjoints, and slices.
* `Complex.contDiffOn_twistedWirtingerDeriv_of_isOpen`,
  `Complex.exp_mul_wirtingerDeriv_exp_neg_mul`,
  `Complex.twistedWirtingerDeriv_conjWirtingerDeriv_sub_comm`: regularity, conjugation, and Levi
  commutator laws.
* `Complex.integral_conj_conjWirtingerDeriv_mul_exp_neg`,
  `Complex.sum_integral_conj_conjWirtingerDeriv_eq_weightedDelBarAdjOne`,
  `Complex.sum_integral_conj_delBarCoeff_eq_weightedDelBarAdj`: weighted integration by parts.
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace Complex

/-! ### Twisted Wirtinger operators and weighted formal adjoints -/

section TwistedWirtinger
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `φ`-twisted `(1, 0)` Wirtinger derivative `(∂w / ∂z_j)(z) - (∂φ / ∂z_j)(z) w(z)`. -/
noncomputable def twistedWirtingerDeriv (φ : (ι → ℂ) → ℝ) (j : ι)
    (w : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  wirtingerDeriv w z (Pi.single j 1) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Pi.single j 1) * w z

/-- Defining formula for `Complex.twistedWirtingerDeriv`. -/
theorem twistedWirtingerDeriv_def (φ : (ι → ℂ) → ℝ) (j : ι) (w : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    twistedWirtingerDeriv φ j w z = wirtingerDeriv w z (Pi.single j 1) -
      wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Pi.single j 1) * w z := rfl

/-- `Complex.twistedWirtingerDeriv` vanishes on the identically zero function. -/
@[simp, grind =] theorem twistedWirtingerDeriv_zero_right (φ : (ι → ℂ) → ℝ) (j : ι) (z : ι → ℂ) :
    twistedWirtingerDeriv φ j 0 z = 0 := by simp [twistedWirtingerDeriv, wirtingerDeriv_apply]

/-- For the zero weight `φ = 0`, `Complex.twistedWirtingerDeriv` reduces to `wirtingerDeriv`. -/
@[simp, grind =] theorem twistedWirtingerDeriv_zero_weight (j : ι) (w : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    twistedWirtingerDeriv 0 j w z = wirtingerDeriv w z (Pi.single j 1) := by
  simp [twistedWirtingerDeriv, wirtingerDeriv_apply]

/-- Additivity of `Complex.twistedWirtingerDeriv` on real-differentiable functions. -/
theorem twistedWirtingerDeriv_add {φ : (ι → ℂ) → ℝ} {w₁ w₂ : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hw₁ : DifferentiableAt ℝ w₁ z) (hw₂ : DifferentiableAt ℝ w₂ z) (j : ι) :
    twistedWirtingerDeriv φ j (w₁ + w₂) z =
      twistedWirtingerDeriv φ j w₁ z + twistedWirtingerDeriv φ j w₂ z := by
  simp only [twistedWirtingerDeriv, wirtingerDeriv_add hw₁ hw₂, add_apply, Pi.add_apply]; ring

/-- Subtraction rule for `Complex.twistedWirtingerDeriv` on real-differentiable functions. -/
theorem twistedWirtingerDeriv_sub {φ : (ι → ℂ) → ℝ} {w₁ w₂ : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hw₁ : DifferentiableAt ℝ w₁ z) (hw₂ : DifferentiableAt ℝ w₂ z) (j : ι) :
    twistedWirtingerDeriv φ j (w₁ - w₂) z =
      twistedWirtingerDeriv φ j w₁ z - twistedWirtingerDeriv φ j w₂ z := by
  simp only [twistedWirtingerDeriv, wirtingerDeriv_sub hw₁ hw₂, sub_apply, Pi.sub_apply]; ring

/-- Complex scalar homogeneity of `Complex.twistedWirtingerDeriv`. -/
theorem twistedWirtingerDeriv_const_mul (φ : (ι → ℂ) → ℝ) (j : ι) (c : ℂ)
    (w : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    twistedWirtingerDeriv φ j (fun y ↦ c * w y) z = c * twistedWirtingerDeriv φ j w z := by
  have hcw : wirtingerDeriv (c • w) z (Pi.single j 1) = c * wirtingerDeriv w z (Pi.single j 1) := by
    simp only [wirtingerDeriv_apply, fderiv_const_smul_field c, Pi.smul_apply, smul_apply,
      smul_eq_mul]; ring
  rw [twistedWirtingerDeriv, twistedWirtingerDeriv, show (fun y ↦ c * w y) = c • w from rfl, hcw]
  ring

/-- Locality of `Complex.twistedWirtingerDeriv` with respect to germs at `z`. -/
theorem twistedWirtingerDeriv_congr_of_eventuallyEq {φ₁ φ₂ : (ι → ℂ) → ℝ}
    {w₁ w₂ : (ι → ℂ) → ℂ} {z : ι → ℂ} (hφ : φ₁ =ᶠ[𝓝 z] φ₂) (hw : w₁ =ᶠ[𝓝 z] w₂) (j : ι) :
    twistedWirtingerDeriv φ₁ j w₁ z = twistedWirtingerDeriv φ₂ j w₂ z := by
  have hφC : (fun y ↦ (φ₁ y : ℂ)) =ᶠ[𝓝 z] (fun y ↦ (φ₂ y : ℂ)) := hφ.mono fun _ ↦ congrArg ofReal
  simp only [twistedWirtingerDeriv, hw.wirtingerDeriv_eq, hφC.wirtingerDeriv_eq, hw.eq_of_nhds]

/-- Weighted formal adjoint `ϑ_φ^{(1)}(f)(z) = -∑ j, (δ_j^φ f_j)(z)` on `(0, 1)`-forms. -/
noncomputable def weightedDelBarAdjOne (φ : (ι → ℂ) → ℝ) (f : ι → (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  -∑ j : ι, twistedWirtingerDeriv φ j (f j) z

/-- Defining formula for `Complex.weightedDelBarAdjOne`. -/
theorem weightedDelBarAdjOne_def (φ : (ι → ℂ) → ℝ) (f : ι → (ι → ℂ) → ℂ) (z : ι → ℂ) :
    weightedDelBarAdjOne φ f z = -∑ j : ι, twistedWirtingerDeriv φ j (f j) z := rfl

/-- `Complex.weightedDelBarAdjOne` vanishes on the identically zero `(0, 1)`-form. -/
@[simp, grind =] theorem weightedDelBarAdjOne_zero (φ : (ι → ℂ) → ℝ) (z : ι → ℂ) :
    weightedDelBarAdjOne φ 0 z = 0 := by simp [weightedDelBarAdjOne]

/-- Additivity of `Complex.weightedDelBarAdjOne` on real-differentiable `(0, 1)`-forms. -/
theorem weightedDelBarAdjOne_add {φ : (ι → ℂ) → ℝ} {f g : ι → (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hf : ∀ j, DifferentiableAt ℝ (f j) z) (hg : ∀ j, DifferentiableAt ℝ (g j) z) :
    weightedDelBarAdjOne φ (f + g) z = weightedDelBarAdjOne φ f z + weightedDelBarAdjOne φ g z := by
  simp only [weightedDelBarAdjOne, Pi.add_apply]
  rw [sum_congr rfl fun j _ ↦ twistedWirtingerDeriv_add (hf j) (hg j) j, sum_add_distrib]; ring

/-- Subtraction rule for `Complex.weightedDelBarAdjOne` on real-differentiable `(0, 1)`-forms. -/
theorem weightedDelBarAdjOne_sub {φ : (ι → ℂ) → ℝ} {f g : ι → (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hf : ∀ j, DifferentiableAt ℝ (f j) z) (hg : ∀ j, DifferentiableAt ℝ (g j) z) :
    weightedDelBarAdjOne φ (f - g) z = weightedDelBarAdjOne φ f z - weightedDelBarAdjOne φ g z := by
  simp only [weightedDelBarAdjOne, Pi.sub_apply]
  rw [sum_congr rfl fun j _ ↦ twistedWirtingerDeriv_sub (hf j) (hg j) j, sum_sub_distrib]; ring

/-- Complex homogeneity of `Complex.weightedDelBarAdjOne`. -/
theorem weightedDelBarAdjOne_const_smul (φ : (ι → ℂ) → ℝ) (c : ℂ)
    (f : ι → (ι → ℂ) → ℂ) (z : ι → ℂ) :
    weightedDelBarAdjOne φ (c • f) z = c • weightedDelBarAdjOne φ f z := by
  simp only [weightedDelBarAdjOne, Pi.smul_apply, smul_eq_mul, mul_neg, mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun j _ ↦ twistedWirtingerDeriv_const_mul φ j c (f j) z)
end TwistedWirtinger

section GeneralDegree
variable {ι : Type*} [LinearOrder ι]

/-- Signed contraction slice `(v_{f, K}(z))_j`, equal to `(-1)^#{i ∈ K | i < j} * f (insert j K) z`
for `j ∉ K` and `0` for `j ∈ K`. -/
def signedFormSlice (f : Finset ι → (ι → ℂ) → ℂ) (K : Finset ι) (z : ι → ℂ) (j : ι) : ℂ :=
  if j ∈ K then 0 else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K) z

/-- Defining formula for `Complex.signedFormSlice`. -/
theorem signedFormSlice_def (f : Finset ι → (ι → ℂ) → ℂ) (K : Finset ι) (z : ι → ℂ) (j : ι) :
    signedFormSlice f K z j =
      if j ∈ K then 0 else (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K) z := rfl

/-- `Complex.signedFormSlice` vanishes at indices `j ∈ K`. -/
@[simp, grind =] theorem signedFormSlice_of_mem (f : Finset ι → (ι → ℂ) → ℂ) {K : Finset ι}
    (z : ι → ℂ) {j : ι} (hj : j ∈ K) : signedFormSlice f K z j = 0 := by simp [signedFormSlice, hj]

/-- Evaluation of `Complex.signedFormSlice` at indices `j ∉ K`. -/
@[simp, grind =] theorem signedFormSlice_of_notMem (f : Finset ι → (ι → ℂ) → ℂ) {K : Finset ι}
    (z : ι → ℂ) {j : ι} (hj : j ∉ K) :
    signedFormSlice f K z j = (-1 : ℂ) ^ #{i ∈ K | i < j} * f (insert j K) z := by
  simp [signedFormSlice, hj]

/-- `Complex.signedFormSlice` vanishes on the identically zero form. -/
@[simp, grind =] theorem signedFormSlice_zero (K : Finset ι) (z : ι → ℂ) (j : ι) :
    signedFormSlice 0 K z j = 0 := by simp [signedFormSlice]

variable [Fintype ι]

/-- General-degree weighted formal adjoint
`(ϑ_φ f)_K(z) = -∑_{j ∈ univ \ K} (-1)^#{i ∈ K | i < j} δ_j^φ(f_{insert j K})(z)`. -/
noncomputable def weightedDelBarAdj (φ : (ι → ℂ) → ℝ)
    (f : Finset ι → (ι → ℂ) → ℂ) (K : Finset ι) (z : ι → ℂ) : ℂ :=
  -∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} * twistedWirtingerDeriv φ j (f (insert j K)) z

/-- Defining formula for `Complex.weightedDelBarAdj`. -/
theorem weightedDelBarAdj_def (φ : (ι → ℂ) → ℝ)
    (f : Finset ι → (ι → ℂ) → ℂ) (K : Finset ι) (z : ι → ℂ) :
    weightedDelBarAdj φ f K z = -∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
      twistedWirtingerDeriv φ j (f (insert j K)) z := rfl

/-- `Complex.weightedDelBarAdj` vanishes on the identically zero form. -/
@[simp, grind =] theorem weightedDelBarAdj_zero (φ : (ι → ℂ) → ℝ) (K : Finset ι) (z : ι → ℂ) :
    weightedDelBarAdj φ 0 K z = 0 := by simp [weightedDelBarAdj]

/-- At `K = ∅`, `Complex.weightedDelBarAdj` agrees with `Complex.weightedDelBarAdjOne` on
`j ↦ f {j}`. -/
theorem weightedDelBarAdj_empty_eq_weightedDelBarAdjOne (φ : (ι → ℂ) → ℝ)
    (f : Finset ι → (ι → ℂ) → ℂ) (z : ι → ℂ) :
    weightedDelBarAdj φ f ∅ z = weightedDelBarAdjOne φ (fun j ↦ f {j}) z := by
  simp [weightedDelBarAdj, weightedDelBarAdjOne]
end GeneralDegree

/-! ### Levi commutator law and weighted integration by parts -/

section Helpers

private lemma hasFDerivAt_wirtingerDeriv_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : V → W} {x : V} (hg : ContDiffAt ℝ 2 g x) (u : V) :
    HasFDerivAt (fun y ↦ wirtingerDeriv g y u) ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) x).flip u -
      I • (fderiv ℝ (fderiv ℝ g) x).flip (I • u))) x := by
  have hD := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact (((hD.clm_apply (hasFDerivAt_const u x)).sub
    ((hD.clm_apply (hasFDerivAt_const (I • u) x)).const_smul I)).const_smul (2 : ℂ)⁻¹)
    |>.congr_of_eventuallyEq (.of_forall fun y ↦ wirtingerDeriv_apply _ y u)
    |>.congr_fderiv (by ext; simp)

private lemma contDiffOn_wirtingerDeriv_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set V} (hU : IsOpen U) {m n : WithTop ℕ∞} {g : V → W} (hg : ContDiffOn ℝ n g U)
    (hmn : m + 1 ≤ n) (v : V) : ContDiffOn ℝ m (fun z ↦ wirtingerDeriv g z v) U := by
  have hdf := hg.fderiv_of_isOpen hU hmn; simp only [wirtingerDeriv_apply]
  exact ((hdf.clm_apply contDiffOn_const).sub
    ((hdf.clm_apply contDiffOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma contDiffOn_conjWirtingerDeriv_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set V} (hU : IsOpen U) {m n : WithTop ℕ∞} {g : V → W} (hg : ContDiffOn ℝ n g U)
    (hmn : m + 1 ≤ n) (v : V) : ContDiffOn ℝ m (fun z ↦ conjWirtingerDeriv g z v) U := by
  have hdf := hg.fderiv_of_isOpen hU hmn; simp only [conjWirtingerDeriv_apply]
  exact ((hdf.clm_apply contDiffOn_const).add
    ((hdf.clm_apply contDiffOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma integrable_of_continuousOn_of_zero_outside {E R : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup R]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → R} (hF : ContinuousOn F U) (hzero : ∀ z, z ∉ K → F z = 0) : Integrable F μ := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun z ↦ by
    by_cases hz : z ∈ U; · exact hF.continuousAt (hU.mem_nhds hz)
    · exact (continuousAt_const (y := (0 : R))).congr (Eventually.mono
        (hK.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hKU hm)) fun y hy ↦ (hzero y hy).symm)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
    fun z hz ↦ by_contra fun hzK ↦ hz (hzero z hzK))
end Helpers

section PointwiseAndScalarIBP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smoothness of `Complex.twistedWirtingerDeriv` on an open set `U`: if `φ` and `w` are `C^n` on
`U` with `m + 1 ≤ n`, then `twistedWirtingerDeriv φ j w` is `C^m` on `U`. -/
theorem contDiffOn_twistedWirtingerDeriv_of_isOpen {U : Set (ι → ℂ)} (hU : IsOpen U)
    {m n : WithTop ℕ∞} {φ : (ι → ℂ) → ℝ} {w : (ι → ℂ) → ℂ} (hφ : ContDiffOn ℝ n φ U)
    (hw : ContDiffOn ℝ n w U) (hmn : m + 1 ≤ n) (j : ι) :
    ContDiffOn ℝ m (twistedWirtingerDeriv φ j w) U :=
  (contDiffOn_wirtingerDeriv_apply hU hw hmn _).sub
    ((contDiffOn_wirtingerDeriv_apply hU (ofRealCLM.contDiff.comp_contDiffOn hφ) hmn _).mul
      (hw.of_le (le_trans le_self_add hmn)))

private lemma wirtingerDeriv_exp_neg_mul {φ : (ι → ℂ) → ℝ} {w : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hw : DifferentiableAt ℝ w z) (j : ι) :
    wirtingerDeriv (fun y ↦ Real.exp (-φ y) * w y) z (Pi.single j 1) =
      Real.exp (-φ z) * twistedWirtingerDeriv φ j w z := by
  have hexp : HasFDerivAt (fun y : ι → ℂ ↦ (Real.exp (-φ y) : ℂ))
      (-(Real.exp (-φ z) : ℂ) • fderiv ℝ (fun y ↦ (φ y : ℂ)) z) z := by
    have h2 : HasFDerivAt (fun y ↦ Real.exp (-φ y)) (Real.exp (-φ z) • -fderiv ℝ φ z) z := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-φ z)).comp_hasFDerivAt z hφ.hasFDerivAt.neg
    exact (ofRealCLM.hasFDerivAt.comp z h2).congr_fderiv (by ext; simp [fderiv_ofReal_comp_apply])
  have hprod := wirtingerDeriv_smul_apply hexp.differentiableAt hw (Pi.single j 1)
  simp only [smul_eq_mul] at hprod
  rw [hprod, wirtingerDeriv_apply (fun y : ι → ℂ ↦ (Real.exp (-φ y) : ℂ)), hexp.fderiv,
    twistedWirtingerDeriv, wirtingerDeriv_apply (fun y ↦ (φ y : ℂ))]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Exponential conjugation law `e^{φ(z)} (∂ / ∂z_j)(e^{-φ} w)(z) = (δ_j^φ w)(z)`. -/
theorem exp_mul_wirtingerDeriv_exp_neg_mul {φ : (ι → ℂ) → ℝ} {w : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hw : DifferentiableAt ℝ w z) (j : ι) :
    Real.exp (φ z) * wirtingerDeriv (fun y ↦ Real.exp (-φ y) * w y) z (Pi.single j 1) =
      twistedWirtingerDeriv φ j w z := by
  rw [wirtingerDeriv_exp_neg_mul hφ hw j, ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]

/-- **Levi commutator identity.** For `C²` `φ` and `w` at `z`, `[δ_j^φ, ∂ / ∂(conj z_k)] w` equals
`TauCeti.leviForm φ z (Pi.single k 1) (Pi.single j 1) * w z`. -/
theorem twistedWirtingerDeriv_conjWirtingerDeriv_sub_comm
    {φ : (ι → ℂ) → ℝ} {w : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hw : ContDiffAt ℝ 2 w z) (j k : ι) :
    twistedWirtingerDeriv φ j (fun y ↦ conjWirtingerDeriv w y (Pi.single k 1)) z -
      conjWirtingerDeriv (twistedWirtingerDeriv φ j w) z (Pi.single k 1) =
      leviForm φ z (Pi.single k 1) (Pi.single j 1) * w z := by
  let ej : ι → ℂ := Pi.single j 1
  let ek : ι → ℂ := Pi.single k 1
  have hsymm := hw.isSymmSndFDerivAt (by simp)
  have hcomm_w : wirtingerDeriv (fun y ↦ conjWirtingerDeriv w y ek) z ej =
      conjWirtingerDeriv (fun y ↦ wirtingerDeriv w y ej) z ek := by
    rw [wirtingerDeriv_apply, conjWirtingerDeriv_apply,
      (hw.hasFDerivAt_conjWirtingerDeriv_apply ek).fderiv,
      (hasFDerivAt_wirtingerDeriv_apply hw ej).fderiv]
    simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply,
      hsymm ej ek, hsymm (I • ej) ek, hsymm ej (I • ek), hsymm (I • ej) (I • ek)]; module
  have hd_wj := (hasFDerivAt_wirtingerDeriv_apply hw ej).differentiableAt
  have hφC : ContDiffAt ℝ 2 (fun x ↦ (φ x : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hφ
  have hd_φj := (hasFDerivAt_wirtingerDeriv_apply hφC ej).differentiableAt
  have hd_w : DifferentiableAt ℝ w z := hw.differentiableAt (by norm_num)
  rw [show twistedWirtingerDeriv φ j w = (fun y ↦ wirtingerDeriv w y ej) -
      ((fun y ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) y ej) * w) from rfl,
    conjWirtingerDeriv_sub hd_wj (hd_φj.mul hd_w), sub_apply,
    show ((fun y ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) y ej) * w) =
      fun y ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) y ej * w y from rfl,
    conjWirtingerDeriv_fun_mul hd_φj hd_w]
  simp only [add_apply, smul_apply, smul_eq_mul, twistedWirtingerDeriv, ej, ek, hcomm_w,
    conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hφ (Pi.single k 1) (Pi.single j 1)]; ring

private lemma integrable_ibp_pair
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} {u w : (ι → ℂ) → ℂ}
    (hφ : ContDiffOn ℝ 1 φ U) (hu : ContDiffOn ℝ 1 u U) (hw : ContDiffOn ℝ 1 w U)
    (hsupp : (HasCompactSupport u ∧ tsupport u ⊆ U) ∨ (HasCompactSupport w ∧ tsupport w ⊆ U))
    (j : ι) : Integrable (fun z ↦
      conj (conjWirtingerDeriv u z (Pi.single j 1)) * w z * Real.exp (-φ z)) μ ∧
    Integrable (fun z ↦ conj (u z) * twistedWirtingerDeriv φ j w z * Real.exp (-φ z)) μ := by
  have hexp := continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
  have hdu := contDiffOn_conjWirtingerDeriv_apply hU hu (m := 0) (by norm_num) (Pi.single j 1)
  have htw := contDiffOn_twistedWirtingerDeriv_of_isOpen hU hφ hw (m := 0) (by norm_num) j
  have hcL := ((continuous_conj.comp_continuousOn hdu.continuousOn).mul hw.continuousOn).mul hexp
  have hcR := ((continuous_conj.comp_continuousOn hu.continuousOn).mul htw.continuousOn).mul hexp
  rcases hsupp with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · exact ⟨integrable_of_continuousOn_of_zero_outside hU hc hs hcL fun _ hz ↦ by
        simp [(notMem_tsupport_iff_eventuallyEq.1 hz).conjWirtingerDeriv_eq],
      integrable_of_continuousOn_of_zero_outside hU hc hs hcR fun _ hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport hz]⟩
  · refine ⟨integrable_of_continuousOn_of_zero_outside hU hc hs hcL fun _ hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport hz],
      integrable_of_continuousOn_of_zero_outside hU hc hs hcR fun _ hz ↦ ?_⟩
    have hw0 := notMem_tsupport_iff_eventuallyEq.1 hz
    simp [twistedWirtingerDeriv, hw0.wirtingerDeriv_eq, hw0.self_of_nhds]

/-- **Weighted coordinate integration by parts.** If `φ, u, w` are `C¹` on an open set `U` and
either `u` or `w` has compact support in `U`, then `-δ_j^φ` is the `L²(e^{-φ} dμ)`-adjoint of
`∂ / ∂(conj z_j)`. -/
theorem integral_conj_conjWirtingerDeriv_mul_exp_neg
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} {u w : (ι → ℂ) → ℂ}
    (hφ : ContDiffOn ℝ 1 φ U) (hu : ContDiffOn ℝ 1 u U) (hw : ContDiffOn ℝ 1 w U)
    (hsupp : (HasCompactSupport u ∧ tsupport u ⊆ U) ∨ (HasCompactSupport w ∧ tsupport w ⊆ U))
    (j : ι) : ∫ z, conj (conjWirtingerDeriv u z (Pi.single j 1)) * w z * Real.exp (-φ z) ∂μ =
      -∫ z, conj (u z) * twistedWirtingerDeriv φ j w z * Real.exp (-φ z) ∂μ := by
  obtain ⟨K, hK, hKU, hzero_out⟩ :
      ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z, z ∉ K → u =ᶠ[𝓝 z] 0 ∨ w =ᶠ[𝓝 z] 0 := hsupp.elim
    (fun h ↦ ⟨tsupport u, h.1, h.2, fun _ hz ↦ Or.inl (notMem_tsupport_iff_eventuallyEq.1 hz)⟩)
    (fun h ↦ ⟨tsupport w, h.1, h.2, fun _ hz ↦ Or.inr (notMem_tsupport_iff_eventuallyEq.1 hz)⟩)
  obtain ⟨χ, hχ, -, hχ1, _, hχs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hχ1' : ContDiffOn ℝ 1 χ U := (hχ.of_le (by simp)).contDiffOn
  let U_fn : (ι → ℂ) → ℂ := fun z ↦ χ z • u z
  let W_fn : (ι → ℂ) → ℂ := fun z ↦ χ z • w z
  let Φ_fn : (ι → ℂ) → ℝ := fun z ↦ χ z • φ z
  have hU_c1 : ContDiff ℝ 1 U_fn := hu.contDiff_smul_of_tsupport_subset hU hχ1' hχs
  have hW_c1 : ContDiff ℝ 1 W_fn := hw.contDiff_smul_of_tsupport_subset hU hχ1' hχs
  have hΦ_c1 : ContDiff ℝ 1 Φ_fn := hφ.contDiff_smul_of_tsupport_subset hU hχ1' hχs
  let G : (ι → ℂ) → ℂ := fun z ↦ conj (U_fn z) * (Real.exp (-Φ_fn z) * W_fn z)
  have hG_c1 : ContDiff ℝ 1 G := (conjCLE.toContinuousLinearMap.contDiff.comp hU_c1).mul
    ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hΦ_c1.neg)).mul hW_c1)
  have hG_supp : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact hK
    fun z hz ↦ by_contra fun hzK ↦ (hzero_out z hzK).elim
      (fun h0 ↦ hz (by simp [G, U_fn, h0.self_of_nhds]))
      (fun h0 ↦ hz (by simp [G, W_fn, h0.self_of_nhds]))
  have hpw (z : ι → ℂ) : wirtingerDeriv G z (Pi.single j 1) =
      conj (conjWirtingerDeriv u z (Pi.single j 1)) * w z * Real.exp (-φ z) +
        conj (u z) * twistedWirtingerDeriv φ j w z * Real.exp (-φ z) := by
    have hdU_raw : DifferentiableAt ℝ U_fn z := hU_c1.differentiable one_ne_zero z
    have hdW : DifferentiableAt ℝ W_fn z := hW_c1.differentiable one_ne_zero z
    have hdΦ : DifferentiableAt ℝ Φ_fn z := hΦ_c1.differentiable one_ne_zero z
    have hc : HasFDerivAt (fun y ↦ conj (U_fn y)) _ z :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hdU_raw.hasFDerivAt
    have hd_expW : DifferentiableAt ℝ (fun y ↦ (Real.exp (-Φ_fn y) : ℂ) * W_fn y) z :=
      (ofRealCLM.differentiableAt.comp z
        (Real.differentiable_exp.differentiableAt.comp z hdΦ.neg)).mul hdW
    have hw_conj : wirtingerDeriv (fun y ↦ conj (U_fn y)) z (Pi.single j 1) =
        conj (conjWirtingerDeriv U_fn z (Pi.single j 1)) := by
      apply Complex.ext <;>
        simp [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hc.fderiv] <;> ring
    have hprod := wirtingerDeriv_smul_apply hc.differentiableAt hd_expW (Pi.single j 1)
    simp only [G, smul_eq_mul] at hprod ⊢
    rw [hprod, hw_conj, wirtingerDeriv_exp_neg_mul hdΦ hdW j]
    by_cases hz : z ∈ K
    · have hu_eq : U_fn =ᶠ[𝓝 z] u := (hχ1 z hz).mono fun _ hy ↦ by simp [U_fn, hy]
      have hw_eq : W_fn =ᶠ[𝓝 z] w := (hχ1 z hz).mono fun _ hy ↦ by simp [W_fn, hy]
      have hφ_eq : Φ_fn =ᶠ[𝓝 z] φ := (hχ1 z hz).mono fun _ hy ↦ by simp [Φ_fn, hy]
      rw [hu_eq.conjWirtingerDeriv_eq, twistedWirtingerDeriv_congr_of_eventuallyEq hφ_eq hw_eq]
      simp only [U_fn, W_fn, Φ_fn, (hχ1 z hz).self_of_nhds, one_smul]; ring
    · rcases hzero_out z hz with hu0 | hw0
      · have hU0 : U_fn =ᶠ[𝓝 z] 0 := hu0.mono fun _ hy ↦ by simp [U_fn, hy]
        rw [hu0.conjWirtingerDeriv_eq, hU0.conjWirtingerDeriv_eq]; simp [hu0.self_of_nhds, U_fn]
      · have hW0 : W_fn =ᶠ[𝓝 z] 0 := hw0.mono fun _ hy ↦ by simp [W_fn, hy]
        simp only [twistedWirtingerDeriv]; rw [hw0.wirtingerDeriv_eq, hW0.wirtingerDeriv_eq]
        simp [hw0.self_of_nhds, W_fn]
  have hi := integrable_fderiv_apply_of_hasCompactSupport (μ := μ) hG_c1 hG_supp
  have hzero : ∫ z, wirtingerDeriv G z (Pi.single j 1) ∂μ = 0 := by
    simp only [wirtingerDeriv_apply, smul_eq_mul]
    rw [integral_const_mul, integral_sub (hi _) ((hi _).const_mul I), integral_const_mul,
      integral_fderiv_apply_eq_zero_of_hasCompactSupport hG_c1 hG_supp _,
      integral_fderiv_apply_eq_zero_of_hasCompactSupport hG_c1 hG_supp _]; simp
  simp_rw [hpw] at hzero
  have hint := integrable_ibp_pair (μ := μ) hU hφ hu hw hsupp j
  rw [integral_add hint.1 hint.2] at hzero; exact eq_neg_of_add_eq_zero_left hzero

/-- **Weighted formal adjoint identity in degree `(0, 1)`.** For `C¹` `φ`, `u`, and `f_j` on `U`,
at least one of `u` or `f` having compact supports in `U`, `ϑ_φ^{(1)}` is the formal
`L²(e^{-φ} dμ)`-adjoint of `u ↦ (∂u / ∂(conj z_j))_j`. -/
theorem sum_integral_conj_conjWirtingerDeriv_eq_weightedDelBarAdjOne
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} {u : (ι → ℂ) → ℂ}
    {f : ι → (ι → ℂ) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) (hu : ContDiffOn ℝ 1 u U)
    (hf : ∀ j, ContDiffOn ℝ 1 (f j) U)
    (hsupp : (HasCompactSupport u ∧ tsupport u ⊆ U) ∨
      (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ U)) :
    ∑ j : ι, ∫ z, conj (conjWirtingerDeriv u z (Pi.single j 1)) * f j z * Real.exp (-φ z) ∂μ =
      ∫ z, conj (u z) * weightedDelBarAdjOne φ f z * Real.exp (-φ z) ∂μ := by
  have hsupp_j (j : ι) := hsupp.imp id fun h ↦ h j
  simp_rw [fun j ↦ integral_conj_conjWirtingerDeriv_mul_exp_neg (μ := μ)
    hU hφ hu (hf j) (hsupp_j j) j, ← integral_neg]
  rw [← integral_finsetSum Finset.univ (f := fun j z ↦
    -(conj (u z) * twistedWirtingerDeriv φ j (f j) z * Real.exp (-φ z)))
    fun j _ ↦ (integrable_ibp_pair (μ := μ) hU hφ hu (hf j) (hsupp_j j) j).2.neg]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [weightedDelBarAdjOne, mul_neg, neg_mul, mul_sum, sum_mul, sum_neg_distrib])
end PointwiseAndScalarIBP

section GeneralDegreeIBP
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private lemma sum_powersetCard_succ_sum_mem {M : Type*} [AddCommMonoid M]
    (q : ℕ) (g : Finset ι → ι → M) :
    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ∑ j ∈ I, g I j =
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι), ∑ j ∈ Finset.univ \ K, g (insert j K) j := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, j⟩ hp; simp only [mem_sigma, mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    exact ⟨by rw [card_erase_of_mem hp.2, hp.1]; rfl, notMem_erase j I⟩
  · rintro ⟨K, j⟩ hp; simp only [mem_sigma, mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    exact ⟨by rw [card_insert_of_notMem hp.2, hp.1], mem_insert_self j K⟩
  · rintro ⟨I, j⟩ hp; simp only [mem_sigma] at hp; dsimp only; rw [insert_erase hp.2]
  · rintro ⟨K, j⟩ hp; simp only [mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    dsimp only; rw [erase_insert hp.2]
  · rintro ⟨I, j⟩ hp; simp only [mem_sigma] at hp; rw [insert_erase hp.2]

/-- **Weighted formal adjoint identity in general degree `(0, q + 1)`.** On a linearly ordered
finite index type `ι`, `Complex.weightedDelBarAdj φ` is the formal adjoint of `TauCeti.delBarCoeff`
with respect to `e^{-φ(z)} dμ(z)`. -/
theorem sum_integral_conj_delBarCoeff_eq_weightedDelBarAdj
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} (q : ℕ)
    {u f : Finset ι → (ι → ℂ) → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hu : ∀ K ∈ powersetCard q (Finset.univ : Finset ι), ContDiffOn ℝ 1 (u K) U)
    (hf : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ContDiffOn ℝ 1 (f I) U)
    (hsupp : (∀ K ∈ powersetCard q (Finset.univ : Finset ι),
        HasCompactSupport (u K) ∧ tsupport (u K) ⊆ U) ∨
      (∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
        HasCompactSupport (f I) ∧ tsupport (f I) ⊆ U)) :
    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
        ∫ z, conj (delBarCoeff u I z) * f I z * Real.exp (-φ z) ∂μ =
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
        ∫ z, conj (u K z) * weightedDelBarAdj φ f K z * Real.exp (-φ z) ∂μ := by
  have hLHS : ∀ I ∈ powersetCard (q + 1) Finset.univ, ∫ z, conj (delBarCoeff u I z) * f I z *
        Real.exp (-φ z) ∂μ = ∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} * ∫ z,
          conj (conjWirtingerDeriv (u (I.erase j)) z (Pi.single j 1)) *
            f I z * Real.exp (-φ z) ∂μ := fun I hI ↦ by
    have hpt (z : ι → ℂ) : conj (delBarCoeff u I z) * f I z * Real.exp (-φ z) = ∑ j ∈ I,
        (-1 : ℂ) ^ #{i ∈ I | i < j} * (conj (conjWirtingerDeriv (u (I.erase j)) z
          (Pi.single j 1)) * f I z * Real.exp (-φ z)) := by
      rw [delBarCoeff_def, map_sum, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ ↦ by
        simp only [smul_eq_mul, map_mul, map_pow, map_neg, map_one]; ring
    simp_rw [hpt]; rw [integral_finsetSum _ fun j hj ↦ by
      have hKm : I.erase j ∈ powersetCard q Finset.univ := by
        simp [mem_powersetCard, card_erase_of_mem hj, (mem_powersetCard.1 hI).2]
      exact ((integrable_ibp_pair (μ := μ) hU hφ (hu _ hKm) (hf _ hI)
        (hsupp.imp (fun h ↦ h _ hKm) (fun h ↦ h _ hI)) j).1).const_mul _]
    exact sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  rw [sum_congr rfl hLHS, sum_powersetCard_succ_sum_mem]; refine sum_congr rfl fun K hK ↦ ?_
  have hIm {j : ι} (hj : j ∈ Finset.univ \ K) : insert j K ∈ powersetCard (q + 1) Finset.univ := by
    simp [mem_powersetCard, card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
      (mem_powersetCard.1 hK).2]
  have hpt (z : ι → ℂ) : conj (u K z) * weightedDelBarAdj φ f K z * Real.exp (-φ z) =
      ∑ j ∈ Finset.univ \ K, -((-1 : ℂ) ^ #{i ∈ K | i < j} *
        (conj (u K z) * twistedWirtingerDeriv φ j (f (insert j K)) z * Real.exp (-φ z))) := by
    rw [weightedDelBarAdj_def]; simp only [mul_neg, neg_mul, mul_sum, sum_mul, sum_neg_distrib]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hpt]; rw [integral_finsetSum _ fun j hj ↦ ?_]; swap
  · exact (((integrable_ibp_pair (μ := μ) hU hφ (hu _ hK) (hf _ (hIm hj))
      (hsupp.imp (fun h ↦ h _ hK) (fun h ↦ h _ (hIm hj))) j).2).const_mul _).neg
  refine sum_congr rfl fun j hj ↦ ?_
  rw [integral_neg, integral_const_mul,
    show #{i ∈ insert j K | i < j} = #{i ∈ K | i < j} by simp [filter_insert],
    erase_insert (Finset.mem_sdiff.1 hj).2,
    integral_conj_conjWirtingerDeriv_mul_exp_neg (μ := μ) hU hφ (hu _ hK) (hf _ (hIm hj))
      (hsupp.imp (fun h ↦ h _ hK) (fun h ↦ h _ (hIm hj))) j, mul_neg]
end GeneralDegreeIBP

end Complex
