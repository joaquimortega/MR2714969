module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import TauCeti.Analysis.Complex.Pseudoconvex

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth Strictly Plurisubharmonic Exhausting Subdomains and Shifted Convex Ramps

Local radial-mollification construction of smoothly exhausted strictly plurisubharmonic subdomains
`D_m ⋐ Ω` inside any pseudoconvex open set `Ω ⊆ ι → ℂ`, together with shifted `C²` convex ramps
`Complex.zeroRampSum` that vanish identically below a prescribed threshold `t₀` and grow arbitrarily
fast above it.

## Main declarations

* `Complex.zeroRampSum`: shifted `C²` convex ramp `∑' k, a k * cubicRamp (t - t₀ - k)` vanishing on
  `(-∞, t₀]`, together with its smoothness, derivative, convexity, and growth bounds.
* `Complex.exists_smooth_strictlyPsh_exhausting_subdomain`: for any continuous plurisubharmonic
  exhaustion `ψ` on an open set `Ω ⊆ ι → ℂ` (`Nonempty ι`) and any `m : ℕ`, constructs an open
  relatively compact subdomain `D ⋐ Ω` containing `{z ∈ Ω | ψ z ≤ m + 1}` and carrying a
  nonnegative `C^∞` strictly plurisubharmonic exhaustion `η` with a uniform positive Levi lower
  bound `c_η > 0`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

/-! ### Shifted `C²` Convex Ramp Vanishing Below a Threshold -/

section ZeroRampSum

/-- One-dimensional `C²` cubic ramp `t ↦ max(0, t) ^ 3`. -/
noncomputable def zeroCubicRamp (t : ℝ) : ℝ := if t ≤ 0 then 0 else t ^ 3

private noncomputable def zeroCubicRampDeriv (t : ℝ) : ℝ := if t ≤ 0 then 0 else 3 * t ^ 2

private noncomputable def zeroCubicRampDeriv2 (t : ℝ) : ℝ := if t ≤ 0 then 0 else 6 * t

private lemma zeroCubicRamp_nonneg (t : ℝ) : 0 ≤ zeroCubicRamp t := by
  dsimp only [zeroCubicRamp]
  split_ifs with h
  · exact le_rfl
  · exact pow_nonneg (le_of_not_ge h) 3

private lemma hasDerivAt_zeroCubicRamp (t : ℝ) :
    HasDerivAt zeroCubicRamp (zeroCubicRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : zeroCubicRamp =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [zeroCubicRamp, hx.le]
    simpa [zeroCubicRampDeriv, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [zeroCubicRampDeriv, le_rfl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ x ^ 2) (fun x ↦ ?_)
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, zeroCubicRamp, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    split_ifs with hx
    · simp [sq_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), show x⁻¹ * x ^ 3 = x ^ 2 by field_simp [hxpos.ne']]
  · have hev : zeroCubicRamp =ᶠ[𝓝 t] fun x ↦ x ^ 3 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [zeroCubicRamp, not_le.mpr hx]
    simpa [zeroCubicRampDeriv, not_le.mpr ht, mul_comm] using
      (hasDerivAt_pow 3 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_zeroCubicRampDeriv (t : ℝ) :
    HasDerivAt zeroCubicRampDeriv (zeroCubicRampDeriv2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : zeroCubicRampDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [zeroCubicRampDeriv, hx.le]
    simpa [zeroCubicRampDeriv2, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [zeroCubicRampDeriv2, le_rfl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ 3 * |x|) (fun x ↦ ?_) (by
      simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 3 * |x|).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    simp only [zero_add, zeroCubicRampDeriv, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    split_ifs with hx
    · simp [abs_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), abs_of_pos hxpos,
        show x⁻¹ * (3 * x ^ 2) = 3 * x by field_simp [hxpos.ne']]
  · have hev : zeroCubicRampDeriv =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [zeroCubicRampDeriv, not_le.mpr hx]
    have h : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1
      ring
    simpa [zeroCubicRampDeriv2, not_le.mpr ht] using h.congr_of_eventuallyEq hev

private lemma contDiff_zeroCubicRamp : ContDiff ℝ 2 zeroCubicRamp := by
  have hcont2 : Continuous zeroCubicRampDeriv2 := by
    rw [show zeroCubicRampDeriv2 = fun t : ℝ ↦ 6 * max 0 t by
      ext t
      dsimp only [zeroCubicRampDeriv2]
      split_ifs with h
      · simp [max_eq_left h]
      · simp [max_eq_right (le_of_not_ge h)]]
    fun_prop
  have h1 : ContDiff ℝ 1 zeroCubicRampDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_zeroCubicRampDeriv t).differentiableAt,
      by
        rw [show deriv zeroCubicRampDeriv = zeroCubicRampDeriv2 from
          funext fun t ↦ (hasDerivAt_zeroCubicRampDeriv t).deriv]
        exact hcont2⟩
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_zeroCubicRamp t).differentiableAt, by simp, ?_⟩
  rwa [show deriv zeroCubicRamp = zeroCubicRampDeriv from
    funext fun t ↦ (hasDerivAt_zeroCubicRamp t).deriv]

/-- Shifted `C²` convex ramp `∑' k, a k * max(0, t - t₀ - k) ^ 3`, vanishing identically for
`t ≤ t₀` and growing arbitrarily fast above `t₀`. -/
noncomputable def zeroRampSum (a : ℕ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∑' k : ℕ, a k * zeroCubicRamp (t - t₀ - k)

private lemma zeroRampSum_eq_finset_sum (a : ℕ → ℝ) (t₀ : ℝ) {N : ℕ} {t : ℝ}
    (ht : t < t₀ + N) :
    zeroRampSum a t₀ t = ∑ k ∈ Finset.range N, a k * zeroCubicRamp (t - t₀ - k) := by
  dsimp only [zeroRampSum]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
  simp [zeroCubicRamp, show t - t₀ - k ≤ 0 by linarith]

/-- `Complex.zeroRampSum a t₀` vanishes identically for `t ≤ t₀`. -/
theorem zeroRampSum_eq_zero_of_le (a : ℕ → ℝ) {t₀ t : ℝ} (ht : t ≤ t₀) :
    zeroRampSum a t₀ t = 0 := by
  rw [zeroRampSum_eq_finset_sum a t₀ (N := 1) (by push_cast; linarith)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp [zeroCubicRamp, show t - t₀ - k ≤ 0 by linarith]

/-- `Complex.zeroRampSum a t₀` is nonnegative everywhere when `a k ≥ 0` for all `k`. -/
theorem zeroRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t₀ t : ℝ) :
    0 ≤ zeroRampSum a t₀ t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
  rw [zeroRampSum_eq_finset_sum a t₀ (by linarith : t < t₀ + N)]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (zeroCubicRamp_nonneg _)

/-- `Complex.zeroRampSum a t₀` is globally of class `C²`. -/
theorem contDiff_zeroRampSum (a : ℕ → ℝ) (t₀ : ℝ) : ContDiff ℝ 2 (zeroRampSum a t₀) := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
  have hev : zeroRampSum a t₀ =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * zeroCubicRamp (x - t₀ - k) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds (by linarith : t < t₀ + N))
      fun x hx ↦ zeroRampSum_eq_finset_sum a t₀ hx
  exact (ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_zeroCubicRamp.comp
      ((contDiff_id.sub contDiff_const).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev

private lemma hasDerivAt_zeroRampSum_of_lt (a : ℕ → ℝ) (t₀ : ℝ) {N : ℕ} {t : ℝ}
    (ht : t < t₀ + N) :
    HasDerivAt (zeroRampSum a t₀)
      (∑ k ∈ Finset.range N, a k * zeroCubicRampDeriv (t - t₀ - k)) t := by
  have hev : zeroRampSum a t₀ =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * zeroCubicRamp (x - t₀ - k) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x hx ↦ zeroRampSum_eq_finset_sum a t₀ hx
  refine (HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
  simpa using ((hasDerivAt_zeroCubicRamp (t - t₀ - k)).comp t
    (((hasDerivAt_id t).sub_const t₀).sub_const (k : ℝ))).const_mul (a k)

/-- The first derivative of `Complex.zeroRampSum a t₀` vanishes for all `t ≤ t₀`. -/
theorem deriv_zeroRampSum_eq_zero_of_le (a : ℕ → ℝ) {t₀ t : ℝ} (ht : t ≤ t₀) :
    deriv (zeroRampSum a t₀) t = 0 := by
  have hlt : t < t₀ + ((1 : ℕ) : ℝ) := by push_cast; linarith
  rw [(hasDerivAt_zeroRampSum_of_lt a t₀ hlt).deriv]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp [zeroCubicRampDeriv, show t - t₀ - k ≤ 0 by linarith]

/-- The first derivative of `Complex.zeroRampSum a t₀` is nonnegative when `a k ≥ 0`. -/
theorem deriv_zeroRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t₀ t : ℝ) :
    0 ≤ deriv (zeroRampSum a t₀) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
  rw [(hasDerivAt_zeroRampSum_of_lt a t₀ (by linarith : t < t₀ + N)).deriv]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (ha k) (by dsimp only [zeroCubicRampDeriv]; split_ifs <;> positivity)

/-- The second derivative of `Complex.zeroRampSum a t₀` is nonnegative when `a k ≥ 0`. -/
theorem iteratedDeriv_two_zeroRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t₀ t : ℝ) :
    0 ≤ iteratedDeriv 2 (zeroRampSum a t₀) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
  have hlt : t < t₀ + N := by linarith
  have hev_d : deriv (zeroRampSum a t₀) =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * zeroCubicRampDeriv (x - t₀ - k) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) fun x hx ↦
      (hasDerivAt_zeroRampSum_of_lt a t₀ hx).deriv
  have hd2 : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range N, a k * zeroCubicRampDeriv (x - t₀ - k))
      (∑ k ∈ Finset.range N, a k * zeroCubicRampDeriv2 (t - t₀ - k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      simpa using ((hasDerivAt_zeroCubicRampDeriv (t - t₀ - k)).comp t
        (((hasDerivAt_id t).sub_const t₀).sub_const (k : ℝ))).const_mul (a k)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq, hd2.deriv]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (ha k) (by dsimp only [zeroCubicRampDeriv2]; split_ifs with h <;> linarith)

/-- Value lower bound `a k ≤ zeroRampSum a t₀ t` for `t₀ + k + 1 ≤ t`. -/
theorem le_zeroRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {t₀ : ℝ} {k : ℕ} {t : ℝ}
    (ht : t₀ + k + 1 ≤ t) : a k ≤ zeroRampSum a t₀ t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
  have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.cast_lt.mp (by linarith : (k : ℝ) < N))
  rw [zeroRampSum_eq_finset_sum a t₀ (by linarith : t < t₀ + N)]
  have h1 : 1 ≤ zeroCubicRamp (t - t₀ - k) := by
    have hpos : ¬ t - t₀ - k ≤ 0 := by linarith
    simp only [zeroCubicRamp, hpos, ↓reduceIte]
    nlinarith [sq_nonneg (t - t₀ - k)]
  have hsingle : a k ≤ a k * zeroCubicRamp (t - t₀ - k) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (ha k)
  exact hsingle.trans (Finset.single_le_sum (f := fun j ↦ a j * zeroCubicRamp (t - t₀ - j))
    (fun j _ ↦ mul_nonneg (ha j) (zeroCubicRamp_nonneg _)) hkN)

/-- Slope lower bound `3 * a k ≤ deriv (zeroRampSum a t₀) t` for `t₀ + k + 1 ≤ t`. -/
theorem three_mul_le_deriv_zeroRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {t₀ : ℝ} {k : ℕ}
    {t : ℝ} (ht : t₀ + k + 1 ≤ t) : 3 * a k ≤ deriv (zeroRampSum a t₀) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
  have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.cast_lt.mp (by linarith : (k : ℝ) < N))
  rw [(hasDerivAt_zeroRampSum_of_lt a t₀ (by linarith : t < t₀ + N)).deriv]
  have h3 : 3 ≤ zeroCubicRampDeriv (t - t₀ - k) := by
    have hpos : ¬ t - t₀ - k ≤ 0 := by linarith
    simp only [zeroCubicRampDeriv, hpos, ↓reduceIte]
    nlinarith
  have hsingle : 3 * a k ≤ a k * zeroCubicRampDeriv (t - t₀ - k) := by
    nlinarith [ha k]
  exact hsingle.trans (Finset.single_le_sum (f := fun j ↦ a j * zeroCubicRampDeriv (t - t₀ - j))
    (fun j _ ↦ mul_nonneg (ha j)
      (by dsimp only [zeroCubicRampDeriv]; split_ifs <;> positivity)) hkN)

end ZeroRampSum

/-! ### Circle-Invariant Smooth Radial Kernel and Plurisubharmonic Mollification -/

section RadialMollification

variable {ι : Type*} [Fintype ι]

private noncomputable def unitBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def radBump (δ : ℝ) (y : ι → ℂ) : ℝ :=
  unitBump1D ((∑ j : ι, ‖y j‖ ^ 2) / δ ^ 2)

private lemma contDiff_radBump (δ : ℝ) : ContDiff ℝ ∞ (radBump (ι := ι) δ) :=
  unitBump1D.contDiff.comp
    ((ContDiff.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j)).div_const _)

private lemma radBump_nonneg (δ : ℝ) (y : ι → ℂ) : 0 ≤ radBump δ y :=
  unitBump1D.nonneg

private lemma radBump_zero (δ : ℝ) : radBump (ι := ι) δ 0 = 1 := by
  simp only [radBump, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, zero_div]
  exact unitBump1D.one_of_mem_closedBall (mem_closedBall_self unitBump1D.rIn_pos.le)

private lemma radBump_smul_unit (δ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ι → ℂ) :
    radBump δ (ζ • y) = radBump δ y := by
  simp only [radBump, Pi.smul_apply, smul_eq_mul, norm_mul, hζ, one_mul]

private lemma radBump_eq_zero_of_le_norm {δ : ℝ} (hδ : 0 < δ) {y : ι → ℂ} (hy : δ ≤ ‖y‖) :
    radBump δ y = 0 := by
  have hex : ∃ j₀ : ι, δ ≤ ‖y j₀‖ := by
    by_contra hall
    push Not at hall
    have hlt : ‖y‖ < δ := (pi_norm_lt_iff hδ).2 hall
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hsum : δ ^ 2 ≤ ∑ j : ι, ‖y j‖ ^ 2 :=
    (pow_le_pow_left₀ hδ.le hj₀ 2).trans
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ j₀))
  refine unitBump1D.zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_nonneg δ))]
  change 1 ≤ (∑ j : ι, ‖y j‖ ^ 2) / δ ^ 2
  exact (one_le_div (pow_pos hδ 2)).2 hsum

private lemma tsupport_radBump_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (radBump (ι := ι) δ) ⊆ closedBall 0 δ :=
  closure_minimal (fun y hy ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hy (radBump_eq_zero_of_le_norm hδ (le_of_not_ge hlt))) isClosed_closedBall

private lemma hasCompactSupport_radBump {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (radBump (ι := ι) δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    ((subset_tsupport _).trans (tsupport_radBump_subset hδ))

private lemma integral_radBump_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ y : ι → ℂ, radBump δ y ∂volume :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (contDiff_radBump δ).continuous
    ((contDiff_radBump δ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_radBump hδ))
    (radBump_nonneg δ) (by rw [radBump_zero]; exact one_ne_zero)

private noncomputable def radKern (δ : ℝ) (y : ι → ℂ) : ℝ :=
  radBump δ y / ∫ t : ι → ℂ, radBump δ t ∂volume

private lemma contDiff_radKern (δ : ℝ) : ContDiff ℝ ∞ (radKern (ι := ι) δ) :=
  (contDiff_radBump δ).div_const _

private lemma radKern_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ι → ℂ) : 0 ≤ radKern δ y :=
  div_nonneg (radBump_nonneg δ y) (integral_radBump_pos hδ).le

private lemma radKern_smul_unit (δ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ι → ℂ) :
    radKern δ (ζ • y) = radKern δ y := by
  simp only [radKern, radBump_smul_unit δ hζ]

private lemma tsupport_radKern_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (radKern (ι := ι) δ) ⊆ closedBall 0 δ :=
  (closure_minimal (fun y hy ↦ subset_tsupport (radBump δ) (by
    intro h0; exact hy (by simp [radKern, h0]))) (isClosed_tsupport _)).trans
      (tsupport_radBump_subset hδ)

private lemma hasCompactSupport_radKern {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (radKern (ι := ι) δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    ((subset_tsupport _).trans (tsupport_radKern_subset hδ))

private lemma radKern_eq_zero_of_notMem {δ : ℝ} (hδ : 0 < δ) {y : ι → ℂ}
    (hy : y ∉ closedBall 0 δ) : radKern δ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hy (tsupport_radKern_subset hδ hm)

private lemma integral_radKern {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : ι → ℂ, radKern δ y ∂volume = 1 := by
  simp only [radKern, integral_div]
  exact div_self (integral_radBump_pos hδ).ne'

private lemma volume_preserving_unit_smul {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    MeasurePreserving (fun y : ι → ℂ ↦ ζ • y) volume volume := by
  have hζ_ne : ζ ≠ 0 := by intro h; simp [h] at hζ
  let eC : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w ↦ ζ * w
      invFun := fun w ↦ ζ⁻¹ * w
      left_inv := fun w ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
      right_inv := fun w ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
      map_add' := fun w₁ w₂ ↦ mul_add ζ w₁ w₂
      map_smul' := fun r w ↦ by simp only [real_smul, RingHom.id_apply]; ring
      norm_map' := fun w ↦ by change ‖ζ * w‖ = ‖w‖; rw [norm_mul, hζ, one_mul] }
  have heC : MeasurePreserving (fun w : ℂ ↦ ζ * w) volume volume := eC.measurePreserving
  exact MeasureTheory.volume_preserving_pi (fun _ : ι ↦ heC)

private lemma exists_smooth_strictlyPsh_approx {Ω K : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ψ : (ι → ℂ) → ℝ} (hψ_cont : ContinuousOn ψ Ω)
    (hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set (ι → ℂ)) (ψ_sm : (ι → ℂ) → ℝ) (γ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ContDiff ℝ ∞ ψ_sm ∧ 0 < γ ∧
      (∀ z ∈ W, ψ z ≤ ψ_sm z) ∧
      (∀ z ∈ K, ψ_sm z ≤ ψ z + ε) ∧
      (∀ z ∈ W, ∀ v : ι → ℂ, γ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm ψ_sm z v v).re) := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let L : Set (ι → ℂ) := cthickening (r / 2) K
  have hL_cpt : IsCompact L :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hLΩ : L ⊆ Ω := (cthickening_mono (by linarith : r / 2 ≤ r) K).trans hrΩ
  let W : Set (ι → ℂ) := thickening (r / 4) K
  have hW_open : IsOpen W := isOpen_thickening
  have hKW : K ⊆ W := self_subset_thickening (by positivity) K
  have hWL : W ⊆ L :=
    (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith : r / 4 ≤ r / 2) K)
  have hWΩ : W ⊆ Ω := hWL.trans hLΩ
  obtain ⟨χ, hχ_sm, -, hχ_one, hχ_cpt, hχ_ts⟩ := hL_cpt.exists_contDiff_cutoff hΩ hLΩ
  let g : (ι → ℂ) → ℝ := Ω.indicator fun z ↦ χ z * ψ z
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · have hev : g =ᶠ[𝓝 z] fun y ↦ χ y * ψ y :=
        Filter.mem_of_superset (hΩ.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
      exact ((hχ_sm.continuous.continuousAt).mul
        (hψ_cont.continuousAt (hΩ.mem_nhds hz))).congr hev.symm
    · have hnot : z ∉ tsupport χ := fun hm ↦ hz (hχ_ts hm)
      have hev : g =ᶠ[𝓝 z] 0 := Filter.mem_of_superset (notMem_tsupport_iff_eventuallyEq.1 hnot)
        fun y hy ↦ by
          change Ω.indicator (fun t ↦ χ t * ψ t) y = 0
          by_cases hyΩ : y ∈ Ω
          · have hy0 : χ y = 0 := hy
            rw [indicator_of_mem hyΩ, hy0, zero_mul]
          · exact indicator_of_notMem hyΩ _
      exact continuousAt_const.congr hev.symm
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hχ_cpt fun z hz ↦ by
      by_contra hnot
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by
        by_cases hzΩ : z ∈ Ω
        · simp [g, indicator_of_mem hzΩ, hχ0]
        · simp [g, indicator_of_notMem hzΩ])
  have hg_eq_on_L : ∀ z ∈ L, g z = ψ z := fun z hz ↦ by
    have h1 : χ z = 1 := interior_subset (hχ_one hz)
    simp [g, indicator_of_mem (hLΩ hz), h1]
  have hg_uc : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.1 hg_uc (ε / 2) (by positivity)
  let δ : ℝ := min (r / 4) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_r4 : δ ≤ r / 4 := min_le_left _ _
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  have hmem_L {z y : ι → ℂ} (hz : z ∈ W) (hy : ‖y‖ ≤ δ) : z - y ∈ L := by
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
    refine mem_cthickening_of_dist_le _ w _ _ hw ?_
    calc dist (z - y) w ≤ dist (z - y) z + dist z w := dist_triangle _ _ _
      _ = ‖y‖ + dist z w := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      _ ≤ δ + r / 4 := add_le_add hy hzw.le
      _ ≤ r / 2 := by linarith
  let ψ₀ : (ι → ℂ) → ℝ := radKern δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hψ₀_sm : ContDiff ℝ ∞ ψ₀ :=
    (hasCompactSupport_radKern hδ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_radKern δ) hg_cont.locallyIntegrable
  have hψ₀_eq (z : ι → ℂ) : ψ₀ z = ∫ y : ι → ℂ, radKern δ y * g (z - y) ∂volume := by
    simp [ψ₀, convolution_def]
  have hprod_int (F : ℝ → (ι → ℂ) → ℝ) (hF_cont : Continuous (Function.uncurry F)) :
      Integrable (Function.uncurry fun θ y ↦ radKern δ y * F θ y)
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
    have hcont_p : Continuous (Function.uncurry fun θ y ↦ radKern δ y * F θ y) :=
      ((contDiff_radKern δ).continuous.comp continuous_snd).mul hF_cont
    let S : Set (ℝ × (ι → ℂ)) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ι → ℂ) δ
    have hS_cpt : IsCompact S := (isCompact_Icc).prod (isCompact_closedBall 0 δ)
    obtain ⟨M, hM⟩ := hS_cpt.exists_bound_of_continuousOn hcont_p.continuousOn
    refine Integrable.mono' (g := S.indicator (fun _ ↦ M)) ?_ hcont_p.aestronglyMeasurable ?_
    · refine (integrable_indicator_iff hS_cpt.measurableSet).2 (integrableOn_const (C := M) ?_ ?_)
      · dsimp only [S]
        rw [Measure.prod_prod]
        refine ENNReal.mul_ne_top ?_ (isCompact_closedBall 0 δ).measure_lt_top.ne
        exact (Measure.restrict_apply_le _ _).trans_lt isCompact_Icc.measure_lt_top |>.ne
      · exact eNorm_ne_top
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      by_cases hy : p.2 ∈ closedBall (0 : ι → ℂ) δ
      · have hpS : p ∈ S := ⟨Ioc_subset_Icc_self hp, hy⟩
        rw [indicator_of_mem hpS]
        exact hM p hpS
      · change ‖radKern δ p.2 * F p.1 p.2‖ ≤ S.indicator (fun _ ↦ M) p
        rw [radKern_eq_zero_of_notMem hδ hy, zero_mul, norm_zero]
        by_cases hpS : p ∈ S
        · rw [indicator_of_mem hpS]
          exact (norm_nonneg _).trans (hM p hpS)
        · rw [indicator_of_notMem hpS]
  have hψ_le_ψ₀ : ∀ z ∈ W, ψ z ≤ ψ₀ z := fun z hz ↦ by
    have hrot (θ : ℝ) : ψ₀ z =
        ∫ y : ι → ℂ, radKern δ y * g (z - circleMap 0 1 θ • y) ∂volume := by
      have hnorm1 : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      have hne : circleMap 0 1 θ ≠ 0 := by intro h0; simp [h0] at hnorm1
      let eθ : (ι → ℂ) ≃ₜ (ι → ℂ) :=
        { toFun := fun y ↦ circleMap 0 1 θ • y
          invFun := fun y ↦ (circleMap 0 1 θ)⁻¹ • y
          left_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          right_inv := fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
          continuous_toFun := continuous_const_smul _
          continuous_invFun := continuous_const_smul _ }
      have hmp := volume_preserving_unit_smul (ι := ι) hnorm1
      rw [hψ₀_eq, ← hmp.integral_comp eθ.measurableEmbedding (fun y ↦ radKern δ y * g (z - y))]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [radKern_smul_unit δ hnorm1])
    have havg : ψ₀ z = (2 * Real.pi)⁻¹ *
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ y : ι → ℂ, radKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) ∂volume := by
      simp_rw [← hrot]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
        ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    have hswap : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ y : ι → ℂ, radKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) ∂volume =
        ∫ y : ι → ℂ,
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            radKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) ∂volume :=
      MeasureTheory.integral_integral_swap (hprod_int (fun θ y ↦ g (z - circleMap 0 1 θ • y))
        (hg_cont.comp (continuous_const.sub
          (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd))))
    rw [havg, hswap, ← integral_const_mul]
    have hrew : (fun y : ι → ℂ ↦ (2 * Real.pi)⁻¹ *
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), radKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) =
        fun y : ι → ℂ ↦ radKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1 := by
      ext y
      rw [integral_const_mul, Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [smul_neg, sub_eq_add_neg]
      ring
    rw [hrew]
    have hint_lhs : Integrable (fun y : ι → ℂ ↦ radKern δ y * ψ z) volume :=
      ((contDiff_radKern δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radKern hδ)).mul_const (ψ z)
    have hint_rhs : Integrable (fun y : ι → ℂ ↦
        radKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1) volume := by
      have hcont_avg : Continuous (fun y : ι → ℂ ↦
          Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1) := by
        simp_rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine continuous_const.mul ?_
        obtain ⟨Mg, hMg⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_cpt.norm
        refine MeasureTheory.continuous_of_dominated
          (bound := fun _ : ℝ ↦ max 0 Mg)
          (fun y ↦ (hg_cont.comp (continuous_const.add
            ((continuous_circleMap 0 1).smul continuous_const))).aestronglyMeasurable)
          (fun y ↦ .of_forall fun θ ↦ (hMg ⟨_, rfl⟩).trans (le_max_right _ _))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp))
          (.of_forall fun θ ↦ hg_cont.comp (continuous_const.add
            ((continuous_const_smul _).comp continuous_neg)))
      exact ((contDiff_radKern δ).continuous.mul hcont_avg).integrable_of_hasCompactSupport
        (hasCompactSupport_radKern hδ).mul_right
    calc ψ z = ∫ y : ι → ℂ, radKern δ y * ψ z ∂volume := by
          rw [integral_mul_const, integral_radKern hδ, one_mul]
      _ ≤ ∫ y : ι → ℂ, radKern δ y *
            Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1 ∂volume := by
          refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
          by_cases hy : y ∈ closedBall (0 : ι → ℂ) δ
          · refine mul_le_mul_of_nonneg_left ?_ (radKern_nonneg hδ y)
            have hdiscL : (fun ζ : ℂ ↦ z + ζ • (-y)) '' closedBall (0 : ℂ) 1 ⊆ L := by
              rintro _ ⟨ζ, hζ, rfl⟩
              dsimp only
              rw [smul_neg, ← sub_eq_add_neg]
              refine hmem_L hz ?_
              rw [norm_smul]
              exact (mul_le_of_le_one_left (norm_nonneg y) (mem_closedBall_zero_iff.1 hζ)).trans
                (mem_closedBall_zero_iff.1 hy)
            have hca_eq : Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1 =
                Real.circleAverage (fun ζ : ℂ ↦ ψ (z + ζ • (-y))) 0 1 := by
              rw [Real.circleAverage_def, Real.circleAverage_def]
              congr 1
              refine intervalIntegral.integral_congr fun θ _ ↦ hg_eq_on_L _ (hdiscL ⟨_, ?_, rfl⟩)
              rw [mem_closedBall_zero_iff]
              simp [circleMap]
            rw [hca_eq]
            exact hψ_psh.le_circleAverage hψ_cont (hWΩ hz) (hdiscL.trans hLΩ)
          · simp [radKern_eq_zero_of_notMem hδ hy]
  have hψ₀_psh : IsPlurisubharmonicOn (fun z ↦ (ψ₀ z : EReal)) W := by
    rw [isPlurisubharmonicOn_coe_iff hψ₀_sm.continuous.continuousOn]
    intro z hz v hdiscW
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [hψ₀_eq]
    have hswap : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ y : ι → ℂ, radKern δ y * g ((z + circleMap 0 1 θ • v) - y) ∂volume) ∂volume =
        ∫ y : ι → ℂ,
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            radKern δ y * g ((z + circleMap 0 1 θ • v) - y) ∂volume) ∂volume :=
      MeasureTheory.integral_integral_swap (hprod_int
        (fun θ y ↦ g ((z + circleMap 0 1 θ • v) - y))
        (hg_cont.comp (((continuous_const.add
          (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_const))).sub
          continuous_snd)))
    rw [hswap, ← integral_const_mul]
    have hrew : (fun y : ι → ℂ ↦ (2 * Real.pi)⁻¹ *
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            radKern δ y * g ((z + circleMap 0 1 θ • v) - y) ∂volume) =
        fun y : ι → ℂ ↦ radKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1 := by
      ext y
      rw [integral_const_mul, Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [add_sub_right_comm]
      ring
    rw [hrew]
    have hint_lhs : Integrable (fun y : ι → ℂ ↦ radKern δ y * g (z - y)) volume :=
      ((contDiff_radKern δ).continuous.mul (hg_cont.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport (hasCompactSupport_radKern hδ).mul_right
    have hint_rhs : Integrable (fun y : ι → ℂ ↦
        radKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1) volume := by
      obtain ⟨Mg, hMg⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_cpt.norm
      have hcont_avg : Continuous (fun y : ι → ℂ ↦
          Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1) := by
        simp_rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine continuous_const.mul (MeasureTheory.continuous_of_dominated
          (bound := fun _ : ℝ ↦ max 0 Mg)
          (fun y ↦ (hg_cont.comp (continuous_const.add
            ((continuous_circleMap 0 1).smul continuous_const))).aestronglyMeasurable)
          (fun y ↦ .of_forall fun θ ↦ (hMg ⟨_, rfl⟩).trans (le_max_right _ _))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp))
          (.of_forall fun θ ↦ hg_cont.comp ((continuous_const.sub continuous_id).add
            continuous_const)))
      exact ((contDiff_radKern δ).continuous.mul hcont_avg).integrable_of_hasCompactSupport
        (hasCompactSupport_radKern hδ).mul_right
    refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : ι → ℂ) δ
    · refine mul_le_mul_of_nonneg_left ?_ (radKern_nonneg hδ y)
      have hdiscL : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ L := by
        rintro _ ⟨ζ, hζ, rfl⟩
        dsimp only
        rw [← add_sub_right_comm]
        exact hmem_L (hdiscW ⟨ζ, hζ, rfl⟩) (mem_closedBall_zero_iff.1 hy)
      have hca_eq : Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1 =
          Real.circleAverage (fun ζ : ℂ ↦ ψ ((z - y) + ζ • v)) 0 1 := by
        rw [Real.circleAverage_def, Real.circleAverage_def]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ hg_eq_on_L _ (hdiscL ⟨_, ?_, rfl⟩)
        rw [mem_closedBall_zero_iff]
        simp [circleMap]
      rw [hca_eq, hg_eq_on_L (z - y) (hmem_L hz (mem_closedBall_zero_iff.1 hy))]
      exact hψ_psh.le_circleAverage hψ_cont (hLΩ (hmem_L hz (mem_closedBall_zero_iff.1 hy)))
        (hdiscL.trans hLΩ)
    · simp [radKern_eq_zero_of_notMem hδ hy]
  have hψ₀_levi : ∀ z ∈ W, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm ψ₀ z v v).re :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hW_open
      (hψ₀_sm.of_le (by simp)).contDiffOn).1 hψ₀_psh
  have hψ₀_upper : ∀ z ∈ K, ψ₀ z ≤ ψ z + ε / 2 := fun z hz ↦ by
    have hdiff : ψ₀ z - ψ z = ∫ y : ι → ℂ, radKern δ y * (g (z - y) - g z) ∂volume := by
      rw [hψ₀_eq, ← hg_eq_on_L z (hWL (hKW hz))]
      have h1 : Integrable (fun y : ι → ℂ ↦ radKern δ y * g (z - y)) volume :=
        ((contDiff_radKern δ).continuous.mul (hg_cont.comp (continuous_const.sub continuous_id)))
          |>.integrable_of_hasCompactSupport (hasCompactSupport_radKern hδ).mul_right
      have h2 : Integrable (fun y : ι → ℂ ↦ radKern δ y * g z) volume :=
        ((contDiff_radKern δ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radKern hδ)).mul_const (g z)
      calc ∫ y, radKern δ y * g (z - y) ∂volume - g z
          = ∫ y, radKern δ y * g (z - y) ∂volume - ∫ y, radKern δ y * g z ∂volume := by
            rw [integral_mul_const, integral_radKern hδ, one_mul]
        _ = ∫ y, (radKern δ y * g (z - y) - radKern δ y * g z) ∂volume :=
            (integral_sub h1 h2).symm
        _ = ∫ y, radKern δ y * (g (z - y) - g z) ∂volume :=
            integral_congr_ae (.of_forall fun y ↦ by ring)
    have hle : ψ₀ z - ψ z ≤ ε / 2 := by
      rw [hdiff]
      calc ∫ y, radKern δ y * (g (z - y) - g z) ∂volume
          ≤ ∫ y, radKern δ y * (ε / 2) ∂volume := by
            refine integral_mono
              (((contDiff_radKern δ).continuous.mul
                ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const))
                |>.integrable_of_hasCompactSupport (hasCompactSupport_radKern hδ).mul_right)
              (((contDiff_radKern δ).continuous.integrable_of_hasCompactSupport
                (hasCompactSupport_radKern hδ)).mul_const (ε / 2)) fun y ↦ ?_
            by_cases hy : y ∈ closedBall (0 : ι → ℂ) δ
            · refine mul_le_mul_of_nonneg_left ?_ (radKern_nonneg hδ y)
              have hdist : dist (z - y) z < δ₁ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact (mem_closedBall_zero_iff.1 hy).trans_lt hδ_lt_δ₁
              have hgd := huc hdist
              rw [Real.dist_eq] at hgd
              exact (le_abs_self _).trans hgd.le
            · simp [radKern_eq_zero_of_notMem hδ hy]
        _ = ε / 2 := by rw [integral_mul_const, integral_radKern hδ, one_mul]
    linarith
  obtain ⟨MK, hMK⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_bargmannFockWeight (ι := ι) 1 : ContDiff ℝ 0 _).continuous.continuousOn)
  let γ : ℝ := (ε / 2) / (|MK| + 1)
  have hγ_pos : 0 < γ := div_pos (half_pos hε) (by positivity)
  let ψ_sm : (ι → ℂ) → ℝ := fun z ↦ ψ₀ z + bargmannFockWeight γ z
  refine ⟨W, ψ_sm, γ, hW_open, hKW, hWΩ,
    hψ₀_sm.add (contDiff_bargmannFockWeight γ), hγ_pos, ?_, ?_, ?_⟩
  · intro z hz
    have hbf_nn : 0 ≤ bargmannFockWeight γ z := by
      rw [bargmannFockWeight_def]
      exact mul_nonneg hγ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hψ_le_ψ₀ z hz]
  · intro z hz
    have hbf_le : bargmannFockWeight γ z ≤ ε / 2 := by
      have h1 : ∑ j : ι, ‖z j‖ ^ 2 ≤ |MK| := by
        have hb := hMK z hz
        rw [bargmannFockWeight_def, one_mul, Real.norm_eq_abs] at hb
        exact (le_abs_self _).trans (hb.trans (le_abs_self _))
      rw [bargmannFockWeight_def]
      calc γ * ∑ j : ι, ‖z j‖ ^ 2 ≤ γ * (|MK| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hγ_pos.le
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    linarith [hψ₀_upper z hz]
  · intro z hz v
    have hadd : TauCeti.leviForm ψ_sm z v v =
        TauCeti.leviForm ψ₀ z v v + TauCeti.leviForm (bargmannFockWeight γ) z v v := by
      change TauCeti.leviForm (ψ₀ + bargmannFockWeight γ) z v v = _
      rw [TauCeti.leviForm_add ((hψ₀_sm.of_le (by simp)).contDiffAt (x := z))
        ((contDiff_bargmannFockWeight γ : ContDiff ℝ 2 _).contDiffAt (x := z))]
      simp
    rw [hadd, Complex.add_re, re_leviForm_bargmannFockWeight_self]
    linarith [hψ₀_levi z hz v]

/-- **Smoothly exhausted strictly plurisubharmonic subdomains.** Given a continuous
plurisubharmonic exhaustion `ψ` on an open set `Ω ⊆ ι → ℂ` and any `m : ℕ`, there exists a
relatively compact open subdomain `D ⋐ Ω` containing `{z ∈ Ω | ψ z ≤ m + 1}` and carrying a
nonnegative `C^∞` exhaustion `η` with uniform positive Levi lower bound `c_η > 0`. -/
theorem exists_smooth_strictlyPsh_exhausting_subdomain {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {ψ : (ι → ℂ) → ℝ} (hψ_cont : ContinuousOn ψ Ω)
    (hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω)
    (hψ_exh : ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}) (m : ℕ) :
    ∃ (D : Set (ι → ℂ)) (η : (ι → ℂ) → ℝ) (c_η : ℝ),
      IsOpen D ∧
      {z ∈ Ω | ψ z ≤ (m : ℝ) + 1} ⊆ D ∧
      closure D ⊆ Ω ∧
      IsCompact (closure D) ∧
      ContDiffOn ℝ ∞ η D ∧
      (∀ z ∈ D, 0 ≤ η z) ∧
      0 < c_η ∧
      (∀ z ∈ D, ∀ v : ι → ℂ, c_η * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm η z v v).re) ∧
      ∀ r : ℝ, IsCompact {z ∈ D | η z ≤ r} := by
  let K : Set (ι → ℂ) := {z ∈ Ω | ψ z ≤ (m : ℝ) + 2}
  have hK_cpt : IsCompact K := hψ_exh ((m : ℝ) + 2)
  have hKΩ : K ⊆ Ω := fun _ hz ↦ hz.1
  obtain ⟨W, ψ_sm, γ, -, hKW, -, hψ_sm, hγ, hψ_le, hψ_up, hψ_levi⟩ :=
    exists_smooth_strictlyPsh_approx hΩ hK_cpt hKΩ hψ_cont hψ_psh (by norm_num : (0 : ℝ) < 1 / 4)
  let D : Set (ι → ℂ) := {z ∈ Ω | ψ z < (m : ℝ) + 2 ∧ ψ_sm z < (m : ℝ) + 3 / 2}
  have hD_open : IsOpen D := by
    have h1 : IsOpen {z ∈ Ω | ψ z < (m : ℝ) + 2} :=
      hψ_cont.isOpen_inter_preimage hΩ isOpen_Iio
    have h2 : IsOpen {z : ι → ℂ | ψ_sm z < (m : ℝ) + 3 / 2} :=
      isOpen_lt hψ_sm.continuous continuous_const
    have hDeq : D = {z ∈ Ω | ψ z < (m : ℝ) + 2} ∩ {z : ι → ℂ | ψ_sm z < (m : ℝ) + 3 / 2} := by
      ext z; simp only [D, mem_inter_iff, mem_ofPred_eq, and_assoc]
    rw [hDeq]
    exact h1.inter h2
  have hKm_sub_D : {z ∈ Ω | ψ z ≤ (m : ℝ) + 1} ⊆ D := fun z ⟨hzΩ, hzle⟩ ↦ by
    have hzK : z ∈ K := ⟨hzΩ, by linarith⟩
    exact ⟨hzΩ, by linarith, by linarith [hψ_up z hzK]⟩
  have hD_sub_sublevel : D ⊆ {z ∈ Ω | ψ z ≤ (m : ℝ) + 3 / 2} := fun z ⟨hzΩ, hz2, hzsm⟩ ↦ by
    have hzK : z ∈ K := ⟨hzΩ, hz2.le⟩
    exact ⟨hzΩ, (hψ_le z (hKW hzK)).trans hzsm.le⟩
  have hsublevel_cpt : IsCompact {z ∈ Ω | ψ z ≤ (m : ℝ) + 3 / 2} := hψ_exh ((m : ℝ) + 3 / 2)
  have hclD_sub_sublevel : closure D ⊆ {z ∈ Ω | ψ z ≤ (m : ℝ) + 3 / 2} :=
    closure_minimal hD_sub_sublevel hsublevel_cpt.isClosed
  have hclD_sub_Ω : closure D ⊆ Ω := fun z hz ↦ (hclD_sub_sublevel hz).1
  have hclD_cpt : IsCompact (closure D) :=
    hsublevel_cpt.of_isClosed_subset isClosed_closure hclD_sub_sublevel
  obtain ⟨B, hB⟩ := hclD_cpt.exists_bound_of_continuousOn hψ_sm.continuous.continuousOn
  let M_gap : ℝ := (m : ℝ) + 3 / 2 + |B| + 1
  have hM_gap_pos : 0 < M_gap := by positivity
  let η : (ι → ℂ) → ℝ := fun z ↦ -Real.log ((m : ℝ) + 3 / 2 - ψ_sm z) + Real.log M_gap
  have hgap_pos : ∀ z ∈ D, 0 < (m : ℝ) + 3 / 2 - ψ_sm z := fun z hz ↦ sub_pos.2 hz.2.2
  have hgap_le : ∀ z ∈ D, (m : ℝ) + 3 / 2 - ψ_sm z ≤ M_gap := fun z hz ↦ by
    have hbz := hB z (subset_closure hz)
    rw [Real.norm_eq_abs] at hbz
    have hneg : -ψ_sm z ≤ |B| := (neg_le_abs _).trans (hbz.trans (le_abs_self _))
    dsimp only [M_gap]
    linarith
  have hη_sm : ContDiffOn ℝ ∞ η D :=
    (((contDiffOn_const.sub hψ_sm.contDiffOn).log fun z hz ↦ (hgap_pos z hz).ne').neg).add
      contDiffOn_const
  have hη_nn : ∀ z ∈ D, 0 ≤ η z := fun z hz ↦ by
    have hlog := Real.log_le_log (hgap_pos z hz) (hgap_le z hz)
    dsimp only [η]
    linarith
  let c_η : ℝ := γ / M_gap
  have hc_η_pos : 0 < c_η := div_pos hγ hM_gap_pos
  have hη_levi : ∀ z ∈ D, ∀ v : ι → ℂ,
      c_η * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm η z v v).re := fun z hz v ↦ by
    let g_sc : ℝ → ℝ := fun t ↦ -Real.log ((m : ℝ) + 3 / 2 - t) + Real.log M_gap
    have hη_comp : η = g_sc ∘ ψ_sm := rfl
    have ht_pos : 0 < (m : ℝ) + 3 / 2 - ψ_sm z := hgap_pos z hz
    have hg_c2 : ContDiffAt ℝ 2 g_sc (ψ_sm z) := by
      have hsub : ContDiffAt ℝ 2 (fun t : ℝ ↦ (m : ℝ) + 3 / 2 - t) (ψ_sm z) :=
        contDiffAt_const.sub contDiffAt_id
      exact ((hsub.log ht_pos.ne').neg).add contDiffAt_const
    have hderiv_g : ∀ t < (m : ℝ) + 3 / 2,
        HasDerivAt g_sc (((m : ℝ) + 3 / 2 - t)⁻¹) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) + 3 / 2 - x) (-1) t :=
        (hasDerivAt_id t).const_sub ((m : ℝ) + 3 / 2)
      have h2 := h1.log (sub_pos.2 ht).ne'
      have h3 := (h2.neg).add_const (Real.log M_gap)
      convert h3 using 1
      field_simp [(sub_pos.2 ht).ne']
    have hd1 : deriv g_sc (ψ_sm z) = ((m : ℝ) + 3 / 2 - ψ_sm z)⁻¹ :=
      (hderiv_g (ψ_sm z) hz.2.2).deriv
    have hd2 : 0 ≤ iteratedDeriv 2 g_sc (ψ_sm z) := by
      have hev : deriv g_sc =ᶠ[𝓝 (ψ_sm z)] fun t : ℝ ↦ ((m : ℝ) + 3 / 2 - t)⁻¹ :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hz.2.2) fun t ht ↦ (hderiv_g t ht).deriv
      have hinv : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) + 3 / 2 - t)⁻¹)
          (((m : ℝ) + 3 / 2 - ψ_sm z) ^ 2)⁻¹ (ψ_sm z) := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) + 3 / 2 - x) (-1) (ψ_sm z) :=
          (hasDerivAt_id (ψ_sm z)).const_sub ((m : ℝ) + 3 / 2)
        convert h1.inv ht_pos.ne' using 1
        ring
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hinv.deriv]
      positivity
    have hcomp := TauCeti.le_re_leviForm_scalar_comp_apply_self hg_c2
      ((hψ_sm.of_le (by simp)).contDiffAt (x := z)) hd2 v
    rw [← hη_comp, hd1] at hcomp
    have hinv_le : M_gap⁻¹ ≤ ((m : ℝ) + 3 / 2 - ψ_sm z)⁻¹ :=
      inv_anti₀ ht_pos (hgap_le z hz)
    have hzW : z ∈ W := hKW ⟨hz.1, hz.2.1.le⟩
    have hlevi_z := hψ_levi z hzW v
    have hsum_nn : 0 ≤ ∑ j : ι, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc c_η * ∑ j : ι, ‖v j‖ ^ 2
        = M_gap⁻¹ * (γ * ∑ j : ι, ‖v j‖ ^ 2) := by dsimp [c_η]; ring
      _ ≤ ((m : ℝ) + 3 / 2 - ψ_sm z)⁻¹ * (γ * ∑ j : ι, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hγ.le hsum_nn)
      _ ≤ ((m : ℝ) + 3 / 2 - ψ_sm z)⁻¹ * (TauCeti.leviForm ψ_sm z v v).re :=
          mul_le_mul_of_nonneg_left hlevi_z (inv_nonneg.2 ht_pos.le)
      _ ≤ (TauCeti.leviForm η z v v).re := hcomp
  have hη_exh : ∀ r : ℝ, IsCompact {z ∈ D | η z ≤ r} := fun r ↦ by
    have hset : {z ∈ D | η z ≤ r} =
        {z ∈ closure D | ψ_sm z ≤ (m : ℝ) + 3 / 2 - M_gap * Real.exp (-r)} := by
      ext z
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hzD, hηr⟩
        refine ⟨subset_closure hzD, ?_⟩
        have h1 : Real.log M_gap - r ≤ Real.log ((m : ℝ) + 3 / 2 - ψ_sm z) := by
          dsimp only [η] at hηr; linarith
        have h2 : M_gap * Real.exp (-r) ≤ (m : ℝ) + 3 / 2 - ψ_sm z := by
          have hexp := Real.exp_le_exp.2 h1
          rw [Real.exp_sub, Real.exp_log hM_gap_pos, Real.exp_log (hgap_pos z hzD),
            div_eq_mul_inv, ← Real.exp_neg] at hexp
          exact hexp
        linarith
      · rintro ⟨hzcl, hzle⟩
        have hsub := hclD_sub_sublevel hzcl
        have hpos_m : 0 < M_gap * Real.exp (-r) := mul_pos hM_gap_pos (Real.exp_pos _)
        have hzD : z ∈ D := ⟨hsub.1, by linarith [hsub.2], by linarith⟩
        refine ⟨hzD, ?_⟩
        have h1 : M_gap * Real.exp (-r) ≤ (m : ℝ) + 3 / 2 - ψ_sm z := by linarith
        have h2 := Real.log_le_log hpos_m h1
        rw [Real.log_mul hM_gap_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
        dsimp only [η]
        linarith
    rw [hset]
    exact hclD_cpt.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le hψ_sm.continuous continuous_const)) fun _ h ↦ h.1
  exact ⟨D, η, c_η, hD_open, hKm_sub_D, hclD_sub_Ω, hclD_cpt, hη_sm, hη_nn, hc_η_pos, hη_levi,
    hη_exh⟩

end RadialMollification

end Complex
