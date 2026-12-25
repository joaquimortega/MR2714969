/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

/-!
# Necessity in Theorem 3.5 (M10)

See `blueprint/M10_Theorem35.md` §4–§5.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

Let `Δu = μ` weakly with `|u| ≤ M` a.e.

**Condition (2)**, on any `Ω` (`exists_cond2_of_bounded`; no openness needed, the left side
vanishes where `δ = 0`): M02's mean-value inequality with `R = √λ δ(x)` gives
`c ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt ≤ u * η_R(x) − u(x) ≤ 2M` for a.e. `x` with `δ(x) > 0`; the
left side is lower semicontinuous in `x` and `{δ > 0}` is open, so the bound holds at every
`x ∈ Ω`.

**Carleson** on the unit ball (`isCarlesonOn_of_bounded`): test functions
`Φ_ε = ε · convexRamp(w_ζ/ε)` built from the superharmonic function
`w_ζ(y) = (1 − ‖y‖²) ‖y − ζ‖^{−n}`, `ζ = (1 + r)ξ` (`Δw_ζ = −2n(‖ζ‖² − 1)‖y − ζ‖^{−n−2}`).
Since `convexRamp` is convex, `ΔΦ_ε ≥ −1_B |Δw_ζ|`; with `∫ ΔΦ_ε = 0` this gives
`∫ |ΔΦ_ε| ≤ 2 ∫_B |Δw_ζ| ≲ 1/r`, hence `∫ Φ_ε dμ = ∫ u ΔΦ_ε ≲ M/r`.  As `ε → 0`,
`Φ_ε ↑ w_ζ ≥ δ(y)(2r)^{−n}` on `B(ξ, r) ∩ B`, so `∫_{B(ξ,r)∩B} δ dμ ≲ M rⁿ⁻¹`.

## Implementation notes

* Calculus lemmas whose section instances `[MeasurableSpace E] [BorelSpace E]` (and
  `[FiniteDimensional ℝ E]`) are unused carry `omit … in` (rv9 F2).
* `laplacian_norm_sub_rpow_neg` is obtained from the private general-exponent formula
  `Δ ‖· − ζ‖^p = p (p + n − 2) ‖· − ζ‖^{p−2}`; the gradient lemmas go through the private
  `hasGradientAt_norm_sub_rpow` (writing `‖z‖^p = (‖z‖²)^{p/2}`).
* `exists_cond2_of_bounded`: the hypothesis `x ∈ Ω` of the conclusion is not used (the bound holds
  at every `x`, since the left side vanishes where `δ(x) = 0` and `{δ > 0} ⊆ Ω`); the binder is
  written `fun x _ ↦`.
* Other new private helpers: `norm_zeta`, `integral_ball_norm_sub_rpow_le`,
  `nonneg_of_ae_abs_le_ball`, `carleson_real_bound`, and the scaled ramp lemmas
  (`hasDerivAt_scaledRamp`, `deriv_scaledRamp`, `deriv_deriv_scaledRamp_nonneg`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## A convex smooth ramp -/

/-- `convexRamp t = ∫₀ᵗ smoothTransition(s − 1) ds`: smooth, convex, `0` on `(−∞, 1]`, with
slope in `[0, 1]` and slope `1` on `[2, ∞)`. -/
def convexRamp (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s - 1)

theorem hasDerivAt_convexRamp (t : ℝ) :
    HasDerivAt convexRamp (Real.smoothTransition (t - 1)) t := by
  have hc : Continuous fun s : ℝ ↦ Real.smoothTransition (s - 1) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem contDiff_convexRamp : ContDiff ℝ (⊤ : ℕ∞) convexRamp := by
  rw [contDiff_infty_iff_deriv]
  have h : deriv convexRamp = fun t ↦ Real.smoothTransition (t - 1) :=
    funext fun t ↦ (hasDerivAt_convexRamp t).deriv
  refine ⟨fun t ↦ (hasDerivAt_convexRamp t).differentiableAt, ?_⟩
  rw [h]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem convexRamp_of_le_one {t : ℝ} (ht : t ≤ 1) : convexRamp t = 0 := by
  unfold convexRamp
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro s hs
    have : s ≤ 1 := by
      rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem convexRamp_nonneg (t : ℝ) : 0 ≤ convexRamp t := by
  rcases le_total t 1 with ht | ht
  · exact (convexRamp_of_le_one ht).ge
  · exact intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
      Real.smoothTransition.nonneg _

theorem sub_two_le_convexRamp (t : ℝ) : t - 2 ≤ convexRamp t := by
  rcases le_total t 2 with ht | ht
  · linarith [convexRamp_nonneg t]
  · have hc : Continuous fun s : ℝ ↦ Real.smoothTransition (s - 1) :=
      Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    have h1 : convexRamp t = convexRamp 2 + ∫ s in (2 : ℝ)..t, Real.smoothTransition (s - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    have h2 : ∫ s in (2 : ℝ)..t, Real.smoothTransition (s - 1) = t - 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
      · simp
      · intro s hs
        have : 2 ≤ s := by
          rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]
        exact Real.smoothTransition.one_of_one_le (by linarith)
    linarith [convexRamp_nonneg 2]

/-- Convexity: `convexRamp'' ≥ 0` (`smoothTransition` is monotone). -/
theorem deriv_deriv_convexRamp_nonneg (t : ℝ) : 0 ≤ deriv (deriv convexRamp) t := by
  have h : deriv convexRamp = fun t ↦ Real.smoothTransition (t - 1) :=
    funext fun t ↦ (hasDerivAt_convexRamp t).deriv
  rw [h]
  exact Monotone.deriv_nonneg (g := fun t : ℝ ↦ Real.smoothTransition (t - 1))
    (Real.smoothTransition.monotone.comp fun _ _ h ↦ sub_le_sub_right h 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Calculus -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Chain rule for the Laplacian**: `Δ(φ ∘ w) = φ''(w) |∇w|² + φ'(w) Δw`. -/
theorem laplacian_real_comp {φ : ℝ → ℝ} {w : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ (w x))
    (hw : ContDiffAt ℝ 2 w x) :
    Δ (fun y ↦ φ (w y)) x =
      deriv (deriv φ) (w x) * ‖gradient w x‖ ^ 2 + deriv φ (w x) * Δ w x := by
  set b := stdOrthonormalBasis ℝ E
  have hF : ContDiffAt ℝ 2 (fun y ↦ φ (w y)) x := hφ.comp x hw
  have hD : DifferentiableAt ℝ (deriv φ) (w x) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) (w x) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd.clm_apply (differentiableAt_const 1)
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
  have hwv : ∀ v : E, DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y v) x := fun v ↦ by
    have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
      (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd.clm_apply (differentiableAt_const v)
  have key : ∀ v : E, fderiv ℝ (fun y ↦ fderiv ℝ (fun y ↦ φ (w y)) y v) x v =
      deriv (deriv φ) (w x) * (fderiv ℝ w x v) ^ 2 +
        deriv φ (w x) * fderiv ℝ (fun y ↦ fderiv ℝ w y v) x v := by
    intro v
    have hev1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ (w y) :=
      ((hφ.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)).filter_mono
        hwd.continuousAt.tendsto
    have hev2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
      (hw.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)
    have e : (fun y ↦ fderiv ℝ (fun y ↦ φ (w y)) y v) =ᶠ[𝓝 x]
        fun y ↦ deriv φ (w y) * fderiv ℝ w y v := by
      filter_upwards [hev1, hev2] with y h1 h2
      have h := h1.hasDerivAt.comp_hasFDerivAt y h2.hasFDerivAt
      have h' : HasFDerivAt (fun y ↦ φ (w y)) _ y := h
      rw [h'.fderiv]
      simp
    have h2 := hD.hasDerivAt.comp_hasFDerivAt x hwd.hasFDerivAt
    have h3 := h2.mul (hwv v).hasFDerivAt
    have h3' : HasFDerivAt (fun y ↦ deriv φ (w y) * fderiv ℝ w y v) _ x := h3
    rw [e.fderiv_eq, h3'.fderiv]
    simp
    ring
  rw [laplacian_eq_sum_fderiv_fderiv b hF, laplacian_eq_sum_fderiv_fderiv b hw]
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  have h1 : ∑ i, fderiv ℝ w x (b i) ^ 2 = ‖gradient w x‖ ^ 2 := by
    have := b.sum_inner_mul_inner (gradient w x) (gradient w x)
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (gradient w x) (b i), gradient, InnerProductSpace.toDual_symm_apply]
    ring
  exact h1

/-- `∫ ΔΦ = 0` for `Φ ∈ C²_c(E)` (Green's identity with `f = 1`). -/
theorem integral_laplacian_eq_zero {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x, Δ Φ x = 0 := by
  have h := integral_mul_laplacian_eq isOpen_univ contDiffOn_const hΦ hΦc (subset_univ _)
    (f := fun _ ↦ (1 : ℝ))
  simpa using h

/-- If `∫ f = 0` and `f ≥ −g` with `g ≥ 0` integrable, then `∫ |f| ≤ 2 ∫ g`. -/
theorem integral_abs_le_two_mul_of_integral_eq_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : ∫ x, f x ∂ν = 0) (hg0 : ∀ x, 0 ≤ g x) (hfg : ∀ x, -g x ≤ f x) :
    ∫ x, |f x| ∂ν ≤ 2 * ∫ x, g x ∂ν := by
  have h1 : ∀ x, |f x| ≤ f x + 2 * g x := fun x ↦ by
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h]; linarith [hg0 x]
    · rw [abs_of_nonpos h]; linarith [hfg x]
  calc ∫ x, |f x| ∂ν ≤ ∫ x, (f x + 2 * g x) ∂ν :=
        integral_mono hf.abs (hf.add (hg.const_mul 2)) h1
    _ = 2 * ∫ x, g x ∂ν := by
        rw [integral_add hf (hg.const_mul 2), integral_const_mul, hf0, zero_add]

/-! ## The superharmonic function `w_ζ` -/

/-- `w_ζ(y) = (1 − ‖y‖²) ‖y − ζ‖^{−n}` (for `ζ` on the unit sphere, the Poisson kernel times
`σ_n`; for `‖ζ‖ > 1`, superharmonic). -/
def ballPoissonLike (ζ y : E) : ℝ :=
  (1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiffOn_ballPoissonLike (ζ : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ballPoissonLike ζ) {ζ}ᶜ := by
  intro y hy
  have hy' : y - ζ ≠ 0 := sub_ne_zero.2 hy
  refine ContDiffAt.contDiffWithinAt ?_
  refine (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.mul ?_
  exact ((contDiffAt_norm ℝ hy').comp y (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne
    (norm_ne_zero_iff.2 hy')

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_rpow_eq_normSq_rpow (z : E) (p : ℝ) :
    ‖z‖ ^ p = (‖z‖ ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiffAt_rpow_half {p t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (p / 2)) t :=
  Real.contDiffAt_rpow_const_of_ne ht

private theorem deriv_rpow_half (p t : ℝ) :
    deriv (fun s : ℝ ↦ s ^ (p / 2)) t = p / 2 * t ^ (p / 2 - 1) :=
  Real.deriv_rpow_const _ _

private theorem deriv_deriv_rpow_half {p t : ℝ} :
    deriv (deriv fun s : ℝ ↦ s ^ (p / 2)) t = p / 2 * (p / 2 - 1) * t ^ (p / 2 - 1 - 1) := by
  have : deriv (fun s : ℝ ↦ s ^ (p / 2)) = fun s ↦ p / 2 * s ^ (p / 2 - 1) :=
    funext (deriv_rpow_half p)
  rw [this, deriv_const_mul_field']
  change p / 2 * deriv (fun s : ℝ ↦ s ^ (p / 2 - 1)) t = _
  rw [Real.deriv_rpow_const]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ ‖y − ζ‖^p = p (p + n − 2) ‖y − ζ‖^{p−2}` for `y ≠ ζ`. -/
private theorem laplacian_norm_sub_rpow {ζ y : E} (hy : y ≠ ζ) (p : ℝ) :
    Δ (fun y ↦ ‖y - ζ‖ ^ p) y = p * (p + finrank ℝ E - 2) * ‖y - ζ‖ ^ (p - 2) := by
  have hz : y - ζ ≠ 0 := sub_ne_zero.2 hy
  have hn : 0 < ‖y - ζ‖ := norm_pos_iff.2 hz
  have h1 : (fun y : E ↦ ‖y - ζ‖ ^ p) = fun y ↦ (fun z : E ↦ (‖z‖ ^ 2) ^ (p / 2)) (y - ζ) :=
    funext fun y ↦ norm_rpow_eq_normSq_rpow _ _
  rw [h1, laplacian_comp_sub_right (fun z : E ↦ (‖z‖ ^ 2) ^ (p / 2)) ζ y,
    laplacian_comp_normSq (g := fun s : ℝ ↦ s ^ (p / 2)) (contDiffAt_rpow_half (by positivity)),
    deriv_rpow_half, deriv_deriv_rpow_half]
  have e1 : (‖y - ζ‖ ^ 2) ^ (p / 2 - 1) = ‖y - ζ‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
  have e2 : (‖y - ζ‖ ^ 2) ^ (p / 2 - 1 - 1) * ‖y - ζ‖ ^ 2 = ‖y - ζ‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    congr 1; push_cast; ring
  rw [e1]
  have : 4 * ‖y - ζ‖ ^ 2 * (p / 2 * (p / 2 - 1) * (‖y - ζ‖ ^ 2) ^ (p / 2 - 1 - 1)) =
      4 * (p / 2 * (p / 2 - 1)) * ((‖y - ζ‖ ^ 2) ^ (p / 2 - 1 - 1) * ‖y - ζ‖ ^ 2) := by ring
  rw [this, e2]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ ‖y − ζ‖^{−n} = 2n ‖y − ζ‖^{−n−2}` for `y ≠ ζ` (radial formula with `t ↦ t^{−n/2}`). -/
theorem laplacian_norm_sub_rpow_neg {ζ y : E} (hy : y ≠ ζ) :
    Δ (fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y =
      2 * finrank ℝ E * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) := by
  rw [laplacian_norm_sub_rpow hy]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasGradientAt_one_sub_normSq (y : E) :
    HasGradientAt (fun y : E ↦ 1 - ‖y‖ ^ 2) ((-2 : ℝ) • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub (1 : ℝ)
  convert h using 1
  ext v
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasGradientAt_norm_sub_rpow {ζ y : E} (hy : y ≠ ζ) (p : ℝ) :
    HasGradientAt (fun y : E ↦ ‖y - ζ‖ ^ p) ((p * ‖y - ζ‖ ^ (p - 2)) • (y - ζ)) y := by
  have hz : y - ζ ≠ 0 := sub_ne_zero.2 hy
  have hn : 0 < ‖y - ζ‖ := norm_pos_iff.2 hz
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : (fun y : E ↦ ‖y - ζ‖ ^ p) = fun y ↦ (fun s : ℝ ↦ s ^ (p / 2)) (‖y - ζ‖ ^ 2) :=
    funext fun y ↦ norm_rpow_eq_normSq_rpow _ _
  rw [h1]
  have h2 : HasFDerivAt (fun y : E ↦ ‖y - ζ‖ ^ 2) (2 • innerSL ℝ (y - ζ)) y := by
    have := (hasStrictFDerivAt_norm_sq (y - ζ)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const ζ)
    refine HasFDerivAt.congr_fderiv this ?_
    ext v
    simp
  have h3 := (Real.hasDerivAt_rpow_const (p := p / 2) (x := ‖y - ζ‖ ^ 2)
    (Or.inl (by positivity))).comp_hasFDerivAt y h2
  have e1 : (‖y - ζ‖ ^ 2) ^ (p / 2 - 1) = ‖y - ζ‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
  rw [e1] at h3
  have h4 : InnerProductSpace.toDual ℝ E ((p * ‖y - ζ‖ ^ (p - 2)) • (y - ζ)) =
      (p / 2 * ‖y - ζ‖ ^ (p - 2)) • (2 • innerSL ℝ (y - ζ)) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  rw [h4]
  exact h3

omit [MeasurableSpace E] [BorelSpace E] in
/-- `⟪∇(1 − ‖·‖²), ∇‖· − ζ‖^{−n}⟫(y) = 2n ‖y − ζ‖^{−n−2} ⟪y, y − ζ⟫` for `y ≠ ζ`. -/
theorem inner_gradient_ballPoissonLike_factors {ζ y : E} (hy : y ≠ ζ) :
    inner ℝ (gradient (fun y : E ↦ 1 - ‖y‖ ^ 2) y)
        (gradient (fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y) =
      2 * finrank ℝ E * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) * inner ℝ y (y - ζ) := by
  rw [(hasGradientAt_one_sub_normSq y).gradient, (hasGradientAt_norm_sub_rpow hy _).gradient,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δw_ζ(y) = −2n(‖ζ‖² − 1)‖y − ζ‖^{−n−2}` for `y ≠ ζ`. -/
theorem laplacian_ballPoissonLike {ζ y : E} (hy : y ≠ ζ) :
    Δ (ballPoissonLike ζ) y =
      -(2 * finrank ℝ E) * (‖ζ‖ ^ 2 - 1) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) := by
  have hz : y - ζ ≠ 0 := sub_ne_zero.2 hy
  have hn : 0 < ‖y - ζ‖ := norm_pos_iff.2 hz
  have hf : ContDiffAt ℝ 2 (fun y : E ↦ 1 - ‖y‖ ^ 2) y :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun y : E ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y :=
    ((contDiffAt_norm ℝ hz).comp y (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne
      hn.ne'
  have hΔf : Δ (fun y : E ↦ (1 : ℝ) - ‖y‖ ^ 2) y = -(2 * (finrank ℝ E : ℝ)) := by
    have := laplacian_comp_normSq (g := fun t : ℝ ↦ 1 - t) (x := y)
      (contDiff_const.sub contDiff_id).contDiffAt
    beta_reduce at this
    rw [this]
    simp
  have h := laplacian_mul hf hg
  have hw : ballPoissonLike ζ =
      fun y ↦ (1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ)) := rfl
  rw [hw, h, hΔf, laplacian_norm_sub_rpow_neg hy, inner_gradient_ballPoissonLike_factors hy]
  have e : ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ)) =
      ‖y - ζ‖ ^ 2 * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn]
    congr 1; push_cast; ring
  rw [e]
  have h1 : ‖y - ζ‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y ζ + ‖ζ‖ ^ 2 := norm_sub_sq_real y ζ
  have h2 : inner ℝ y (y - ζ) = ‖y‖ ^ 2 - inner ℝ y ζ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [h2, h1]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_zeta {ξ : E} (hξ : ‖ξ‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖(1 + r) • ξ‖ = 1 + r := by
  rw [norm_smul, hξ, Real.norm_of_nonneg (by linarith), mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where `w_ζ > ε` (`ζ = (1 + r)ξ`, `‖ξ‖ = 1`), `‖y‖² ≤ 1 − ε rⁿ`. -/
theorem norm_sq_le_of_lt_ballPoissonLike {ξ : E} (hξ : ‖ξ‖ = 1) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) {y : E} (hy : ε < ballPoissonLike ((1 + r) • ξ) y) :
    ‖y‖ ^ 2 ≤ 1 - ε * r ^ finrank ℝ E := by
  unfold ballPoissonLike at hy
  have hy1 : ‖y‖ < 1 := by
    by_contra h
    push Not at h
    have h1 : 1 - ‖y‖ ^ 2 ≤ 0 := by nlinarith
    have := mul_nonpos_of_nonpos_of_nonneg h1
      (Real.rpow_nonneg (norm_nonneg (y - (1 + r) • ξ)) (-(finrank ℝ E : ℝ)))
    linarith
  have hyζ : r ≤ ‖y - (1 + r) • ξ‖ := by
    have := norm_sub_norm_le ((1 + r) • ξ) y
    rw [norm_zeta hξ hr, ← norm_neg (y - (1 + r) • ξ), neg_sub] at *
    linarith
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h2 : (1 - ‖y‖ ^ 2) * ‖y - (1 + r) • ξ‖ ^ (-(finrank ℝ E : ℝ)) ≤
      (1 - ‖y‖ ^ 2) * r ^ (-(finrank ℝ E : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hyζ (by simp)) hpos.le
  have h3 : r ^ (-(finrank ℝ E : ℝ)) = (r ^ finrank ℝ E)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [h3, ← div_eq_mul_inv] at h2
  have h4 : ε < (1 - ‖y‖ ^ 2) / r ^ finrank ℝ E := lt_of_lt_of_le hy h2
  rw [lt_div_iff₀ (pow_pos hr _)] at h4
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lower bound on `B(ξ, r) ∩ B`: `δ(y) (2r)^{−n} ≤ w_ζ(y)`, `ζ = (1 + r)ξ`. -/
theorem bdist_mul_le_ballPoissonLike [Nontrivial E] {ξ : E} (hξ : ‖ξ‖ = 1) {r : ℝ}
    (hr : 0 < r) {y : E} (hy : y ∈ ball ξ r ∩ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) y * (2 * r) ^ (-(finrank ℝ E : ℝ)) ≤
      ballPoissonLike ((1 + r) • ξ) y := by
  obtain ⟨h1, h2⟩ := hy
  rw [mem_ball_zero_iff] at h2
  rw [mem_ball, dist_eq_norm] at h1
  rw [bdist_ball_zero_one (by simpa using h2)]
  have hξr : ‖ξ - (1 + r) • ξ‖ = r := by
    have : ξ - (1 + r) • ξ = (-r) • ξ := by module
    rw [this, norm_smul, hξ, Real.norm_of_nonpos (by linarith)]; ring
  have hyζ : ‖y - (1 + r) • ξ‖ ≤ 2 * r := by
    have := norm_sub_le_norm_sub_add_norm_sub y ξ ((1 + r) • ξ)
    linarith
  have hyζ' : r ≤ ‖y - (1 + r) • ξ‖ := by
    have := norm_sub_norm_le ((1 + r) • ξ) y
    rw [norm_zeta hξ hr, ← norm_neg (y - (1 + r) • ξ), neg_sub] at *
    linarith
  unfold ballPoissonLike
  have hy0 := norm_nonneg y
  refine mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_nonpos (by linarith) hyζ (by simp))
    (Real.rpow_nonneg (by positivity) _) (by nlinarith)

/-! ## The test functions -/

/-- `Φ_{ε,r,ξ}(y) = ε · convexRamp(w_ζ(y)/ε)`, `ζ = (1 + r)ξ`. -/
def ballCarlesonTest (ε r : ℝ) (ξ y : E) : ℝ :=
  ε * convexRamp (ballPoissonLike ((1 + r) • ξ) y / ε)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ballPoissonLike_nonpos (ζ : E) {y : E} (hy : 1 ≤ ‖y‖) :
    ballPoissonLike ζ y ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y])
    (Real.rpow_nonneg (norm_nonneg _) _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ballCarlesonTest_eq_zero_of_le {ε r : ℝ} {ξ y : E}
    (h : ballPoissonLike ((1 + r) • ξ) y ≤ ε) (hε : 0 < ε) : ballCarlesonTest ε r ξ y = 0 := by
  unfold ballCarlesonTest
  rw [convexRamp_of_le_one ((div_le_one hε).2 h), mul_zero]

/-- The scaled ramp `s ↦ ε convexRamp(s/ε)`. -/
private theorem hasDerivAt_scaledRamp {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ε * convexRamp (s / ε)) (Real.smoothTransition (s / ε - 1)) s := by
  have h := ((hasDerivAt_convexRamp (s / ε)).comp s ((hasDerivAt_id s).div_const ε)).const_mul ε
  refine HasDerivAt.congr_deriv h ?_
  field_simp

private theorem deriv_scaledRamp {ε : ℝ} (hε : 0 < ε) :
    deriv (fun s : ℝ ↦ ε * convexRamp (s / ε)) = fun s ↦ Real.smoothTransition (s / ε - 1) :=
  funext fun s ↦ (hasDerivAt_scaledRamp hε s).deriv

private theorem deriv_deriv_scaledRamp_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ deriv (deriv fun s : ℝ ↦ ε * convexRamp (s / ε)) s := by
  rw [deriv_scaledRamp hε]
  exact Monotone.deriv_nonneg (g := fun s : ℝ ↦ Real.smoothTransition (s / ε - 1))
    (Real.smoothTransition.monotone.comp fun _ _ h ↦
      sub_le_sub_right (div_le_div_of_nonneg_right h hε.le) 1)

private theorem contDiff_scaledRamp {ε : ℝ} (n : ℕ) :
    ContDiff ℝ n fun s : ℝ ↦ ε * convexRamp (s / ε) :=
  contDiff_const.mul ((contDiff_convexRamp.of_le (by exact_mod_cast le_top)).comp
    (contDiff_id.div_const ε))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ballCarlesonTest_eventuallyEq_zero {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) :
    ballCarlesonTest ε r ξ =ᶠ[𝓝 ((1 + r) • ξ)] fun _ ↦ (0 : ℝ) := by
  have : IsOpen {z : E | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [this.mem_nhds (by rw [norm_zeta hξ hr]; linarith : 1 < ‖(1 + r) • ξ‖)] with z hz
  exact ballCarlesonTest_eq_zero_of_le
    ((ballPoissonLike_nonpos _ (le_of_lt hz)).trans hε.le) hε

omit [MeasurableSpace E] [BorelSpace E] in
theorem isTestFunction_ballCarlesonTest {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) : IsTestFunction (ball (0 : E) 1) (ballCarlesonTest ε r ξ) := by
  set ζ : E := (1 + r) • ξ
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (ballCarlesonTest ε r ξ) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = ζ
    · rw [hy]
      exact contDiffAt_const.congr_of_eventuallyEq (ballCarlesonTest_eventuallyEq_zero hε hr hξ)
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (ballPoissonLike ζ) y :=
        (contDiffOn_ballPoissonLike ζ).contDiffAt (isOpen_compl_singleton.mem_nhds hy)
      exact contDiffAt_const.mul
        (contDiff_convexRamp.contDiffAt.comp y (h1.div_const ε))
  have hsub : tsupport (ballCarlesonTest ε r ξ) ⊆
      {y : E | ‖y‖ ^ 2 ≤ 1 - ε * r ^ finrank ℝ E} := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
    have hne : ballCarlesonTest ε r ξ y ≠ 0 := hy
    have : ε < ballPoissonLike ζ y := by
      by_contra h
      exact hne (ballCarlesonTest_eq_zero_of_le (not_lt.1 h) hε)
    exact norm_sq_le_of_lt_ballPoissonLike hξ hr hε this
  have hpos : 0 < ε * r ^ finrank ℝ E := by positivity
  refine ⟨hcd, ?_, ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) 1) isClosed_closure
      (fun y hy ↦ ?_)
    have : ‖y‖ ^ 2 ≤ 1 - ε * r ^ finrank ℝ E := hsub hy
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg y]
  · intro y hy
    have : ‖y‖ ^ 2 ≤ 1 - ε * r ^ finrank ℝ E := hsub hy
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg y]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `ΔΦ ≥ φ'(w)Δw ≥ −1_B |Δw|` (convexity of `convexRamp`, `0 ≤ convexRamp' ≤ 1`, and
`convexRamp' (w/ε) = 0` where `w ≤ ε`, in particular off `B`). -/
theorem neg_le_laplacian_ballCarlesonTest {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) (y : E) :
    -(ball (0 : E) 1).indicator (fun y ↦ 2 * finrank ℝ E * (2 * r + r ^ 2) *
        ‖y - (1 + r) • ξ‖ ^ (-(finrank ℝ E : ℝ) - 2)) y ≤
      Δ (ballCarlesonTest ε r ξ) y := by
  set ζ : E := (1 + r) • ξ
  have hζn : ‖ζ‖ = 1 + r := norm_zeta hξ hr
  by_cases hy : y = ζ
  · rw [hy, (laplacian_congr_nhds (ballCarlesonTest_eventuallyEq_zero hε hr hξ)).self_of_nhds]
    have : ζ ∉ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, hζn]; linarith
    simp [Set.indicator_of_notMem this]
  · have hw : ContDiffAt ℝ 2 (ballPoissonLike ζ) y :=
      ((contDiffOn_ballPoissonLike ζ).contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    have hΦ : ballCarlesonTest ε r ξ = fun y ↦
        (fun s : ℝ ↦ ε * convexRamp (s / ε)) (ballPoissonLike ζ y) := rfl
    rw [hΦ, laplacian_real_comp ((contDiff_scaledRamp 2).contDiffAt) hw, deriv_scaledRamp hε,
      laplacian_ballPoissonLike hy]
    beta_reduce
    have h2 := deriv_deriv_scaledRamp_nonneg hε (ballPoissonLike ζ y)
    have h3 : 0 ≤ deriv (deriv fun s : ℝ ↦ ε * convexRamp (s / ε)) (ballPoissonLike ζ y) *
        ‖gradient (ballPoissonLike ζ) y‖ ^ 2 := mul_nonneg h2 (by positivity)
    rw [deriv_scaledRamp hε] at h3
    have hK : 0 ≤ 2 * (finrank ℝ E : ℝ) * (2 * r + r ^ 2) *
        ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) := by positivity
    have hn2 : ‖ζ‖ ^ 2 - 1 = 2 * r + r ^ 2 := by rw [hζn]; ring
    rw [hn2]
    by_cases hwε : ballPoissonLike ζ y ≤ ε
    · have : Real.smoothTransition (ballPoissonLike ζ y / ε - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos]; exact (div_le_one hε).2 hwε)
      rw [this, zero_mul, add_zero]
      refine le_trans ?_ h3
      have := Set.indicator_nonneg (s := ball (0 : E) 1)
        (f := fun y ↦ 2 * (finrank ℝ E : ℝ) * (2 * r + r ^ 2) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2))
        (fun y _ ↦ by positivity) y
      linarith
    · push Not at hwε
      have hyB : y ∈ ball (0 : E) 1 := by
        have := norm_sq_le_of_lt_ballPoissonLike hξ hr hε hwε
        rw [mem_ball_zero_iff]
        have hpos : 0 < ε * r ^ finrank ℝ E := by positivity
        nlinarith [norm_nonneg y]
      rw [Set.indicator_of_mem hyB]
      have h4 := Real.smoothTransition.le_one (ballPoissonLike ζ y / ε - 1)
      nlinarith [mul_nonneg (sub_nonneg.2 h4) hK]

/-- `∫_B ‖y − ζ‖^{−n−2} dy ≤ σ_n r^{−2}/2` for `ζ = (1 + r)ξ`. -/
private theorem integral_ball_norm_sub_rpow_le [Nontrivial E] {r : ℝ} (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) :
    ∫ y in ball (0 : E) 1, ‖y - (1 + r) • ξ‖ ^ (-(finrank ℝ E : ℝ) - 2) ≤
      sphereArea E / 2 * (r ^ 2)⁻¹ := by
  set ζ : E := (1 + r) • ξ
  set s : ℝ := (finrank ℝ E : ℝ) + 2
  have hs : (finrank ℝ E : ℝ) < s := by simp [s]
  have hsub : ball (0 : E) 1 ⊆ (ball ζ r)ᶜ := by
    intro y hy hy'
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm] at hy'
    have h1 := norm_sub_norm_le ζ y
    rw [norm_zeta hξ hr] at h1
    rw [← norm_neg (y - ζ), neg_sub] at hy'
    linarith [norm_sub_norm_le ζ y, norm_nonneg y]
  have hpt : ∀ y ∈ ball (0 : E) 1, ENNReal.ofReal (‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2)) =
      edist ζ y ^ (-s) := by
    intro y hy
    have hy2 : ζ ≠ y := fun h ↦ hsub hy (by rw [← h]; exact mem_ball_self hr)
    have hpos : 0 < ‖y - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hy2.symm)
    rw [edist_dist, dist_eq_norm, ← norm_neg (ζ - y), neg_sub,
      ← ENNReal.ofReal_rpow_of_pos hpos]
    congr 2
    simp [s]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : E) 1)]
      fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) :=
    Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hm : AEStronglyMeasurable (fun y : E ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2))
      (volume.restrict (ball (0 : E) 1)) :=
    ((measurable_norm.comp (measurable_id.sub_const ζ)).pow_const _).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  have hle : ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2)) ≤
      ENNReal.ofReal (sphereArea E / (s - finrank ℝ E) * r ^ ((finrank ℝ E : ℝ) - s)) := by
    rw [← lintegral_compl_ball_edist_rpow ζ hr hs]
    calc _ = ∫⁻ y in ball (0 : E) 1, edist ζ y ^ (-s) :=
          setLIntegral_congr_fun measurableSet_ball hpt
      _ ≤ _ := lintegral_mono_set hsub
  refine ENNReal.toReal_le_of_le_ofReal (by
    have := sphereArea_pos (E := E); positivity) (hle.trans (le_of_eq ?_))
  congr 1
  have e1 : s - finrank ℝ E = 2 := by simp [s]
  have e2 : (finrank ℝ E : ℝ) - s = -2 := by simp [s]
  rw [e1, e2, Real.rpow_neg hr.le, Real.rpow_two]

/-- `∫ |ΔΦ_{ε,r,ξ}| ≤ 2nσ_n(2 + r)/r`. -/
theorem integral_abs_laplacian_ballCarlesonTest_le [Nontrivial E] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) {ξ : E} (hξ : ‖ξ‖ = 1) :
    ∫ y, |Δ (ballCarlesonTest ε r ξ) y| ≤ 2 * finrank ℝ E * sphereArea E * (2 + r) / r := by
  set ζ : E := (1 + r) • ξ
  have hT := isTestFunction_ballCarlesonTest hε hr hξ
  have hf : Integrable (Δ (ballCarlesonTest ε r ξ)) :=
    (hT.laplacian.contDiff (k := 0)).continuous.integrable_of_hasCompactSupport hT.laplacian.2.1
  set K : ℝ := 2 * (finrank ℝ E : ℝ) * (2 * r + r ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set g : E → ℝ := (ball (0 : E) 1).indicator (fun y ↦ K * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2))
    with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ Set.indicator_nonneg (fun y _ ↦ by positivity) y
  have hgi : Integrable g := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    refine Measure.integrableOn_of_bounded (M := K * r ^ (-(finrank ℝ E : ℝ) - 2))
      measure_ball_lt_top.ne ?_ ?_
    · exact ((measurable_const.mul ((measurable_norm.comp
        (measurable_id.sub_const ζ)).pow_const _))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy ↦ ?_)
      have hyζ : r ≤ ‖y - ζ‖ := by
        have := norm_sub_norm_le ζ y
        rw [norm_zeta hξ hr, ← norm_neg (y - ζ), neg_sub] at *
        rw [mem_ball_zero_iff] at hy
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hyζ (by
        have : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
        linarith)) hK0
  have h0 : ∫ y, Δ (ballCarlesonTest ε r ξ) y = 0 :=
    integral_laplacian_eq_zero (hT.contDiff (k := 2)) hT.2.1
  have h1 := integral_abs_le_two_mul_of_integral_eq_zero hf hgi h0 hg0
    (fun y ↦ by simpa [hg, hK, ζ] using neg_le_laplacian_ballCarlesonTest hε hr hξ y)
  have h2 : ∫ y, g y = K * ∫ y in ball (0 : E) 1, ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) := by
    rw [hg, integral_indicator measurableSet_ball, integral_const_mul]
  have h3 := integral_ball_norm_sub_rpow_le hr hξ
  calc _ ≤ 2 * ∫ y, g y := h1
    _ = 2 * (K * ∫ y in ball (0 : E) 1, ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2)) := by rw [h2]
    _ ≤ 2 * (K * (sphereArea E / 2 * (r ^ 2) ⁻¹)) := by gcongr
    _ = _ := by
      rw [hK]
      field_simp

/-! ## Carleson necessity -/

/-- `∫ Φ dμ ≤ M ∫ |ΔΦ|` for a test function `Φ` on `Ω`, when `Δu = μ` weakly on `Ω` and
`|u| ≤ M` a.e. on `Ω`. -/
theorem IsWeakLaplacian.integral_le_mul_integral_abs_laplacian {Ω : Set E} {u : E → ℝ}
    {μ : Measure E} (hΔ : IsWeakLaplacian Ω u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) :
    ∫ x, Φ x ∂μ ≤ M * ∫ x, |Δ Φ x| := by
  have hL : IsTestFunction Ω (Δ Φ) := hΦ.laplacian
  have hc : Continuous (Δ Φ) := (hL.contDiff (k := 0)).continuous
  have hi1 : Integrable fun x ↦ u x * Δ Φ x :=
    integrable_mul_of_locallyIntegrableOn hΔ.1 hc hL.2.1 hL.2.2
  have hi2 : Integrable fun x ↦ |Δ Φ x| := (hc.integrable_of_hasCompactSupport hL.2.1).abs
  have hM' : ∀ᵐ x, x ∈ tsupport Φ → |u x| ≤ M :=
    (ae_restrict_iff' (isClosed_tsupport Φ).measurableSet).1
      (ae_restrict_of_ae_restrict_of_subset hΦ.2.2 hM)
  rw [← hΔ.2 Φ hΦ, ← integral_const_mul]
  refine integral_mono_ae hi1 (hi2.const_mul M) ?_
  filter_upwards [hM'] with x hx
  by_cases hxT : x ∈ tsupport Φ
  · calc u x * Δ Φ x ≤ |u x * Δ Φ x| := le_abs_self _
      _ = |u x| * |Δ Φ x| := abs_mul _ _
      _ ≤ M * |Δ Φ x| := mul_le_mul_of_nonneg_right (hx hxT) (abs_nonneg _)
  · simp [laplacian_eq_zero_of_notMem_tsupport hxT]

private theorem nonneg_of_ae_abs_le_ball {u : E → ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) : 0 ≤ M := by
  have : NeBot (ae (volume.restrict (ball (0 : E) 1))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos volume (0 : E) one_pos).ne'
  obtain ⟨x, hx⟩ := hM.exists
  exact (abs_nonneg _).trans hx

/-- `∫_B w_ζ dμ ≤ 2Mnσ_n(2 + r)/r` (Fatou along `ε_k = 1/(k + 1)`). -/
theorem lintegral_ballPoissonLike_le [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {u : E → ℝ}
    (hΔ : IsWeakLaplacian (ball (0 : E) 1) u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) {r : ℝ} (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y) ∂μ ≤
      ENNReal.ofReal (2 * M * finrank ℝ E * sphereArea E * (2 + r) / r) := by
  have hM0 := nonneg_of_ae_abs_le_ball hM
  set ζ : E := (1 + r) • ξ
  set Φ : ℕ → E → ℝ := fun k ↦ ballCarlesonTest (1 / ((k : ℝ) + 1)) r ξ 
  have hε : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have hT : ∀ k, IsTestFunction (ball (0 : E) 1) (Φ k) := fun k ↦
    isTestFunction_ballCarlesonTest (hε k) hr hξ
  have hΦ0 : ∀ k y, 0 ≤ Φ k y := fun k y ↦
    mul_nonneg (hε k).le (convexRamp_nonneg _)
  have hmeas : ∀ k, Measurable fun y ↦ ENNReal.ofReal (Φ k y) := fun k ↦
    ENNReal.measurable_ofReal.comp ((hT k).contDiff (k := 0)).continuous.measurable
  have hbd : ∀ k, ∫⁻ y, ENNReal.ofReal (Φ k y) ∂μ ≤
      ENNReal.ofReal (2 * M * finrank ℝ E * sphereArea E * (2 + r) / r) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal ((hT k).integrable hμ)
      (Eventually.of_forall (hΦ0 k))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ y, Φ k y ∂μ ≤ M * ∫ y, |Δ (Φ k) y| :=
          hΔ.integral_le_mul_integral_abs_laplacian hM (hT k)
      _ ≤ M * (2 * finrank ℝ E * sphereArea E * (2 + r) / r) :=
          mul_le_mul_of_nonneg_left (integral_abs_laplacian_ballCarlesonTest_le (hε k) hr hξ) hM0
      _ = _ := by ring
  have hpt : ∀ y, ENNReal.ofReal (ballPoissonLike ζ y) ≤
      liminf (fun k ↦ ENNReal.ofReal (Φ k y)) atTop := by
    intro y
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (ballPoissonLike ζ y - 2 * (1 / ((k : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (ballPoissonLike ζ y))) := by
      have h1 : Tendsto (fun k : ℕ ↦ ballPoissonLike ζ y - 2 * (1 / ((k : ℝ) + 1))) atTop
          (𝓝 (ballPoissonLike ζ y - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
      rw [mul_zero, sub_zero] at h1
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [← hlim.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal ?_)
    have h2 := sub_two_le_convexRamp (ballPoissonLike ζ y / (1 / ((k : ℝ) + 1)))
    have h3 := mul_le_mul_of_nonneg_left h2 (hε k).le
    have h4 : (1 / ((k : ℝ) + 1)) * (ballPoissonLike ζ y / (1 / ((k : ℝ) + 1)) - 2) =
        ballPoissonLike ζ y - 2 * (1 / ((k : ℝ) + 1)) := by field_simp
    rw [h4] at h3
    exact h3
  calc ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (ballPoissonLike ζ y) ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal (ballPoissonLike ζ y) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ y, liminf (fun k ↦ ENNReal.ofReal (Φ k y)) atTop ∂μ := lintegral_mono hpt
    _ ≤ liminf (fun k ↦ ∫⁻ y, ENNReal.ofReal (Φ k y) ∂μ) atTop := lintegral_liminf_le hmeas
    _ ≤ _ := Filter.liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hbd))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem carleson_real_bound {M r σ : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hr2 : r ≤ 2)
    (hσ : 0 ≤ σ) :
    (2 * r) ^ finrank ℝ E * (2 * M * finrank ℝ E * σ * (2 + r) / r) ≤
      2 ^ (finrank ℝ E + 3) * M * finrank ℝ E * σ * r ^ ((finrank ℝ E : ℝ) - 1) := by
  have e : r ^ ((finrank ℝ E : ℝ) - 1) * r = r ^ finrank ℝ E := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel, Real.rpow_natCast]
  have h : (2 * r) ^ finrank ℝ E * (2 * M * finrank ℝ E * σ * (2 + r) / r) =
      2 ^ finrank ℝ E * r ^ ((finrank ℝ E : ℝ) - 1) * (2 * M * finrank ℝ E * σ * (2 + r)) := by
    rw [mul_pow, ← e]
    field_simp
  rw [h, pow_add]
  have hX : 0 ≤ 2 ^ finrank ℝ E * r ^ ((finrank ℝ E : ℝ) - 1) * (M * finrank ℝ E * σ) := by
    positivity
  nlinarith

/-- **Carleson necessity**: if `Δu = μ` weakly on the unit ball with `|u| ≤ M` a.e., then
`δ dμ` is a Carleson measure (constant `2^{n+3} M n σ_n`). -/
theorem isCarlesonOn_of_bounded [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {u : E → ℝ}
    (hΔ : IsWeakLaplacian (ball (0 : E) 1) u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) :
    IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) := by
  have hM0 := nonneg_of_ae_abs_le_ball hM
  set C : ℝ := 2 ^ (finrank ℝ E + 3) * M * finrank ℝ E * sphereArea E
  have hC0 : 0 ≤ C := by
    have := sphereArea_pos (E := E)
    positivity
  refine ⟨C, fun ξ hξ r hr ↦ ?_⟩
  have hξ1 : ‖ξ‖ = 1 := by
    rw [frontier_ball (0 : E) one_ne_zero] at hξ
    simpa using hξ
  have key : ∀ r : ℝ, 0 < r → r ≤ 2 →
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))
        (ball ξ r ∩ ball (0 : E) 1) ≤
      ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - 1)) := by
    intro r hr hr2
    have hS : MeasurableSet (ball ξ r ∩ ball (0 : E) 1) :=
      measurableSet_ball.inter measurableSet_ball
    have hpt : ∀ y ∈ ball ξ r ∩ ball (0 : E) 1,
        ENNReal.ofReal (bdist (ball (0 : E) 1) y) ≤
          ENNReal.ofReal ((2 * r) ^ finrank ℝ E) *
            ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := bdist_mul_le_ballPoissonLike hξ1 hr hy
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)] at h
      linarith
    rw [withDensity_apply _ hS]
    calc ∫⁻ y in ball ξ r ∩ ball (0 : E) 1, ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ
        ≤ ∫⁻ y in ball ξ r ∩ ball (0 : E) 1, ENNReal.ofReal ((2 * r) ^ finrank ℝ E) *
            ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y) ∂μ := setLIntegral_mono' hS hpt
      _ = ENNReal.ofReal ((2 * r) ^ finrank ℝ E) *
          ∫⁻ y in ball ξ r ∩ ball (0 : E) 1, ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y)
            ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 * r) ^ finrank ℝ E) *
          ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y) ∂μ :=
        mul_le_mul_right (lintegral_mono_set inter_subset_right) _
      _ ≤ ENNReal.ofReal ((2 * r) ^ finrank ℝ E) *
          ENNReal.ofReal (2 * M * finrank ℝ E * sphereArea E * (2 + r) / r) :=
        mul_le_mul_right (lintegral_ballPoissonLike_le hμ hΔ hM hr hξ1) _
      _ = ENNReal.ofReal ((2 * r) ^ finrank ℝ E *
          (2 * M * finrank ℝ E * sphereArea E * (2 + r) / r)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (carleson_real_bound hM0 hr hr2 (sphereArea_pos (E := E)).le)
  by_cases hr2 : r ≤ 2
  · exact key r hr hr2
  · push Not at hr2
    have hB : ball (0 : E) 1 ⊆ ball ξ 2 := by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      rw [mem_ball, dist_eq_norm]
      linarith [norm_sub_le y ξ]
    have hset : ball ξ r ∩ ball (0 : E) 1 = ball ξ 2 ∩ ball (0 : E) 1 := by
      rw [inter_eq_right.2 (hB.trans (ball_subset_ball hr2.le)), inter_eq_right.2 hB]
    rw [hset]
    refine (key 2 two_pos le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow two_pos.le hr2.le (by
      have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
      linarith)) hC0

/-! ## Necessity of condition (2) (any set `Ω`) -/

omit [FiniteDimensional ℝ E] in
/-- `x ↦ ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt` is lower semicontinuous (any `Ω`, `λ`, `μ`). -/
theorem lowerSemicontinuous_lintegral_measure_ball (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous fun x ↦
      ∫⁻ t in Ioo 0 (lam * bdist Ω x),
        μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) := by
  have hρ : Continuous fun x : E ↦ lam * bdist Ω x := continuous_const.mul (continuous_bdist Ω)
  have e : (fun x ↦ ∫⁻ t in Ioo 0 (lam * bdist Ω x),
        μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ))) = fun x ↦
      ∫⁻ t, (Ioo 0 (lam * bdist Ω x)).indicator
        (fun t ↦ μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ))) t := by
    ext x
    rw [lintegral_indicator measurableSet_Ioo]
  rw [e]
  refine lowerSemicontinuous_lintegral volume (fun t ↦ ?_) (fun x ↦ ?_)
  · intro x₀ a ha
    beta_reduce at ha
    by_cases ht : t ∈ Ioo 0 (lam * bdist Ω x₀)
    · have hc : ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 ht.1).ne' ENNReal.ofReal_ne_top
      have ha' : a < μ (ball x₀ t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) := by
        rwa [Set.indicator_of_mem ht] at ha
      have h1 := lowerSemicontinuous_measure_ball_mul μ t hc x₀ a ha'
      have h2 : ∀ᶠ x in 𝓝 x₀, t < lam * bdist Ω x :=
        hρ.continuousAt.eventually (lt_mem_nhds ht.2)
      filter_upwards [h1, h2] with x hx hx2
      rwa [Set.indicator_of_mem (show t ∈ Ioo 0 (lam * bdist Ω x) from ⟨ht.1, hx2⟩)]
    · rw [Set.indicator_of_notMem ht] at ha
      exact absurd ha (not_lt.2 (zero_le (a := a)))
  · have hmono : Monotone fun t : ℝ ↦ μ (ball x t) := fun a b h ↦ measure_mono (ball_subset_ball h)
    exact (hmono.measurable.mul (ENNReal.measurable_ofReal.pow_const _)).indicator
      measurableSet_Ioo

/-- A lower semicontinuous function bounded a.e. on an open set is bounded everywhere there. -/
theorem forall_le_of_ae_le_of_lowerSemicontinuous {f : E → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0∞} (h : ∀ᵐ x, x ∈ U → f x ≤ c) : ∀ x ∈ U, f x ≤ c := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hS : IsOpen (U ∩ f ⁻¹' Ioi c) := hU.inter (hf.isOpen_preimage c)
  have h0 : volume (U ∩ f ⁻¹' Ioi c) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 h)
    exact fun hh ↦ absurd (hh hy.1) (not_le.2 hy.2)
  exact (hS.measure_pos volume ⟨x, hx, hlt⟩).ne' h0

/-- `u * η_R(x) ≤ M` if `u ≤ M` a.e. on `B̄(x, R)` (`η_R ≥ 0`, `∫ η_R = 1`). -/
theorem mollify_le_of_ae_le {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : IntegrableOn u (closedBall x R)) {M : ℝ}
    (hM : ∀ᵐ y ∂(volume.restrict (closedBall x R)), u y ≤ M) : mollify R u x ≤ M := by
  have hM' : ∀ᵐ y, y ∈ closedBall x R → u y ≤ M :=
    (ae_restrict_iff' measurableSet_closedBall).1 hM
  have hc : IntegrableOn (fun _ : E ↦ M) (closedBall x R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  unfold mollify
  calc ∫ y, mollifier R (x - y) * u y ≤ ∫ y, mollifier R (x - y) * M := by
        refine integral_mono_ae (integrable_mollifier_mul hR hu)
          (integrable_mollifier_mul hR hc) ?_
        filter_upwards [hM'] with y hy
        by_cases hyB : y ∈ closedBall x R
        · exact mul_le_mul_of_nonneg_left (hy hyB) (mollifier_nonneg hR.le _)
        · have : mollifier R (x - y) = 0 := by
            refine mollifier_eq_zero hR ?_
            rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hyB
            exact hyB.le
          simp [this]
    _ = M := by rw [integral_mul_const, integral_mollifier_sub hR, one_mul]

/-- **Necessity of (2)** (any `Ω`, open or not): if `Δu = μ` weakly on `Ω` with `|u| ≤ M` a.e.,
then `∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt ≤ C` for every `x ∈ Ω` (`C = 2M/c(√λ)`). -/
theorem exists_cond2_of_bounded [Nontrivial E] {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {u : E → ℝ} (hΔ : IsWeakLaplacian Ω u μ)
    {M : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ Ω,
      ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
        ENNReal.ofReal C := by
  set τ : ℝ := Real.sqrt lam with hτ
  have hτ0 : 0 < τ := Real.sqrt_pos.2 hlam.1
  have hτ1 : τ < 1 := by
    rw [hτ, Real.sqrt_lt' one_pos]
    simpa using hlam.2
  have hττ : τ * τ = lam := Real.mul_self_sqrt hlam.1.le
  obtain ⟨c, hc, hmain⟩ := exists_ae_lintegral_measure_ball_le (E := E) hτ1
  have hae := hmain Ω u μ hΔ hμ
  set F : E → ℝ≥0∞ := fun x ↦
    ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ))
  have hUo : IsOpen {x : E | 0 < bdist Ω x} := isOpen_lt continuous_const (continuous_bdist Ω)
  have hUΩ : {x : E | 0 < bdist Ω x} ⊆ Ω := fun x hx ↦ by
    by_contra h
    exact absurd (bdist_eq_zero_of_notMem h) hx.ne'
  have hM' : ∀ᵐ x, x ∈ {x : E | 0 < bdist Ω x} → |u x| ≤ M :=
    (ae_restrict_iff' hUo.measurableSet).1 (ae_restrict_of_ae_restrict_of_subset hUΩ hM)
  have hbound : ∀ᵐ x, x ∈ {x : E | 0 < bdist Ω x} → F x ≤ ENNReal.ofReal (2 * M / c) := by
    filter_upwards [hae, hM'] with x hx hxM hxU
    have hxU : 0 < bdist Ω x := hxU
    have hxM := hxM hxU
    have hR : 0 < τ * bdist Ω x := mul_pos hτ0 hxU
    have hball : closedBall x (τ * bdist Ω x) ⊆ Ω :=
      closedBall_subset_of_lt_bdist (by nlinarith)
    have h1 := hx (τ * bdist Ω x) hR hball
    have hu : IntegrableOn u (closedBall x (τ * bdist Ω x)) :=
      hΔ.1.integrableOn_compact_subset hball (isCompact_closedBall _ _)
    have hu' : ∀ᵐ y ∂(volume.restrict (closedBall x (τ * bdist Ω x))), u y ≤ M := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball hM] with y hy
      exact (le_abs_self _).trans hy
    have h2 := mollify_le_of_ae_le hR hu hu'
    have h3 : τ * (τ * bdist Ω x) = lam * bdist Ω x := by rw [← hττ]; ring
    rw [h3] at h1
    have h4 : mollify (τ * bdist Ω x) u x - u x ≤ 2 * M := by
      linarith [neg_le_abs (u x)]
    have h5 : ENNReal.ofReal c * F x ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * M / c) := by
      rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
      exact h1.trans (ENNReal.ofReal_le_ofReal h4)
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h5
  refine ⟨2 * M / c, fun x _ ↦ ?_⟩
  by_cases hxU : 0 < bdist Ω x
  · exact forall_le_of_ae_le_of_lowerSemicontinuous
      (lowerSemicontinuous_lintegral_measure_ball Ω lam μ) hUo hbound x hxU
  · have : bdist Ω x = 0 := le_antisymm (not_lt.1 hxU) (bdist_nonneg Ω x)
    simp [this]

end BrOC
