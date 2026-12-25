/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Decomposition
import BrunaOrtegaCerda.Zeros.Stability
import BrunaOrtegaCerda.Zeros.LogModulus
import BrunaOrtegaCerda.Zeros.Theorem51

/-!
# §5.3: subsequences and hyperbolic stability (`𝒜_p`), Theorem 5.3 (`ℬ_p`) (M17, p. 589)

See `blueprint/M17_Theorem53.md`, §§1.5, 4.5 and 5–8.

* `BrOC.zeroSeq_A_subtype`, `BrOC.zeroSeq_A_hyperbolic`: subsequences of zero sequences of
  `𝒜_p(𝔻)`, and pseudo-hyperbolic perturbations `|(a_n − b_n)/(1 − ā_n b_n)| < δ < 1` of them, are
  zero sequences of `𝒜_p(𝔻)` (Theorem 5.1, `theorem5_1_A`, and the dyadic lemmas of
  `Zeros/Stability.lean`).
* `qOp u z = π⁻¹ ∫_𝔻 ((1 − |z|²)/|1 − ζ̄z|²)² u(ζ) dA(ζ)` is the paper's `Q[u]`, and
  `psiKernel z ζ = (4π)⁻¹ |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²` the last term of `K(z, ζ)`.
* `harmonicProj_add_integral_psiKernel`: **`Q[u](z) = ℙ[u](z) + ∫_𝔻 psiKernel z dμ` for every
  `z ∈ 𝔻`** (corrected constant `1/4π`, missing in print, NOTEBOOK E-01/E-18), proved with the
  extended Green identity for the flat function `psiKernel z`, whose Laplacian is
  `π⁻¹ (Q-kernel − ℙ-kernel)` (`laplacian_psiKernel`).  No automorphism and no pointwise value
  `v(0)` is used (NOTEBOOK S-entry).
* `exists_isWeakLaplacian_posPart_memLp`: if `u ∈ L¹(𝔻)`, `Δu = μ ≥ 0`, `u⁺ ∈ L^p`, `1 < p`, and
  `ν ≤ μ`, then `v = 𝕂[ν] + ℙ[u]` solves `Δv = ν` with `v⁺ ≤ Q[u⁺] ≲ T(u⁺)` (`T` the operator
  of Lemma 4.1), so `v⁺ ∈ L^p` (p. 589).
* `BrOC.theorem5_3`; `Δv = 2π Σ δ_{b_i}` gives `v = log |g|` a.e. by M15's
  `exists_isZeroSeqOf_log_norm_ae_eq`; the case `p = 1` (where the Schur argument fails, NOTEBOOK
  E-08) goes through `ℬ_1 = 𝒜_1` and `zeroSeq_A_subtype`.

## Implementation notes

The blueprint route is followed.  New helpers (all in `BrOC.Stab`):
`eventually_differentiableAt_mobius'`, `contDiffAt_mobius'`
(the Möbius map is `C²` wherever `1 − z̄ζ ≠ 0`, also off `𝔻`),
`contDiff_one_{sub,add}_conj_mul_{left,right}`, `integrableOn_qKernel_mul`,
`memLp_iff_lintegral_ofReal_rpow_lt_top`.  Shared facts come from elsewhere:
`OC.mk_norm_one_sub_conj_mul_comm`, `Disc.re_div_one_add` (M12) and
`Disc.integrableOn_mul_harmonicBergmanKernel` (M12, `Disc/RegKernel.lean`).  `MemLp` is
`inhmgELpNorm < ∞` in this Mathlib, which includes a.e. strong measurability.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Stab

/-! ## The kernels -/

/-- The kernel of `Q`: `((1 − |z|²)/|1 − ζ̄z|²)²`. -/
def qKernel (z ζ : ℂ) : ℝ :=
  ((1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ^ 2

/-- The operator `Q[u](z) = π⁻¹ ∫_𝔻 ((1 − |z|²)/|1 − ζ̄z|²)² u(ζ) dA(ζ)` of p. 589. -/
def qOp (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ ζ in disc, qKernel z ζ * u ζ

/-- The last term of `K(z, ζ)` (with the normalisation `1/4π` of `discKernel`):
`(4π)⁻¹ |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²`. -/
def psiKernel (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2)

theorem psiKernel_nonneg (z ζ : ℂ) : 0 ≤ psiKernel z ζ := by
  unfold psiKernel
  positivity

theorem qKernel_nonneg (z ζ : ℂ) : 0 ≤ qKernel z ζ := by
  unfold qKernel
  positivity

theorem measurable_qKernel : Measurable (Function.uncurry qKernel) := by
  unfold qKernel Function.uncurry
  fun_prop

/-- `K(z, ζ) = (4π)⁻¹ {log ρ² + (1 − ρ²)} + psiKernel z ζ` (the definition of `discKernel`). -/
theorem discKernel_eq_add_psiKernel (z ζ : ℂ) :
    discKernel z ζ = (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) + psiKernel z ζ := by
  unfold discKernel psiKernel
  ring

/-- **`K(z, ζ) ≤ psiKernel z ζ` for `ζ ≠ z`** ("because `log s + 1 − s ≤ 0` for `s ≤ 1`",
p. 587, used on p. 589).  At `ζ = z` it fails in Lean (`log 0 = 0`). -/
theorem discKernel_le_psiKernel {z ζ : ℂ} (hne : ζ ≠ z) : discKernel z ζ ≤ psiKernel z ζ := by
  rw [discKernel_eq_add_psiKernel]
  have key : Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
      (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 ≤ 0 := by
    by_cases hD : ‖1 - conj ζ * z‖ = 0
    · simp [hD]
    · have hpos : 0 < ‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2 := by
        have : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        positivity
      have h1 := OC.norm_one_sub_conj_mul_sq_sub ζ z
      have h3 : (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 =
          1 - ‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2 := by
        rw [← h1]; field_simp
      have := Real.log_le_sub_one_of_pos hpos
      linarith
  have : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  nlinarith [mul_nonneg this (neg_nonneg.2 key)]

/-- `Q`-kernel `≤ 4 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻` (since `|1 − ζ̄z| ≥ 1 − |z|`): `Q` is dominated by the
operator of Lemma 4.1. -/
theorem qKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    qKernel z ζ ≤ 4 * ‖1 - z * conj ζ‖⁻¹ ^ 2 := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hD := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
  have hD' : ‖1 - z * conj ζ‖ = ‖1 - conj ζ * z‖ := by rw [mul_comm]
  have hD0 : 0 < ‖1 - conj ζ * z‖ := by
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have h1 : 1 - ‖z‖ ≤ ‖1 - conj ζ * z‖ := by nlinarith [norm_nonneg ζ, norm_nonneg z]
  have h2 : (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ≤ 2 := by
    rw [div_le_iff₀ hD0]; nlinarith [norm_nonneg z]
  have h3 : 0 ≤ (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ :=
    div_nonneg (by nlinarith [norm_nonneg z]) hD0.le
  unfold qKernel
  rw [hD']
  have e : ((1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ^ 2 =
      ((1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 * ‖1 - conj ζ * z‖⁻¹ ^ 2 := by
    field_simp
  rw [e]
  have : ((1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 ≤ 4 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- For `z ∈ 𝔻` the `Q`-kernel is bounded in `ζ ∈ 𝔻`. -/
theorem qKernel_le_of_mem {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    qKernel z ζ ≤ 4 / (1 - ‖z‖) ^ 2 := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hD := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
  have hpos : 0 < 1 - ‖z‖ := by linarith
  have h1 : 1 - ‖z‖ ≤ ‖1 - conj ζ * z‖ := by nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hD0 : 0 < ‖1 - conj ζ * z‖ := by linarith
  have h2 : (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 ≤ 2 / (1 - ‖z‖) := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    have : (1 - ‖z‖) ^ 2 ≤ ‖1 - conj ζ * z‖ ^ 2 := by
      exact pow_le_pow_left₀ hpos.le h1 2
    nlinarith [norm_nonneg z, mul_nonneg hpos.le (sq_nonneg ‖z‖)]
  have h3 : 0 ≤ (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 :=
    div_nonneg (by nlinarith [norm_nonneg z]) (by positivity)
  unfold qKernel
  calc _ ≤ (2 / (1 - ‖z‖)) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = 4 / (1 - ‖z‖) ^ 2 := by rw [div_pow]; norm_num

/-! ## The Laplacian of `psiKernel z` -/

theorem contDiff_one_sub_conj_mul_left (z : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : ℂ ↦ 1 - conj z * w) :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

theorem contDiff_one_add_conj_mul_left (z : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : ℂ ↦ 1 + conj z * w) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem contDiff_one_sub_conj_mul_right (z : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : ℂ ↦ 1 - conj w * z) :=
  contDiff_const.sub ((Complex.conjCLE.contDiff).mul contDiff_const)

/-- `OC.mobius z` is `C²` (indeed holomorphic) at every point where `1 − z̄ζ ≠ 0`. -/
theorem eventually_differentiableAt_mobius' {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    ∀ᶠ w in 𝓝 ζ, DifferentiableAt ℂ (OC.mobius z) w := by
  have hO : IsOpen {w : ℂ | 1 - conj z * w ≠ 0} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact Filter.eventually_of_mem (hO.mem_nhds h) fun w hw ↦
    (OC.hasDerivAt_mobius hw).differentiableAt

theorem contDiffAt_mobius' {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    ContDiffAt ℝ 2 (OC.mobius z) ζ :=
  ((Complex.analyticAt_iff_eventually_differentiableAt.2
    (eventually_differentiableAt_mobius' h)).contDiffAt).restrict_scalars ℝ

/-- Off the pole, `4π psiKernel z = (1 − |ζ|²) Re((1 + z̄ζ)/(1 − z̄ζ)) − (1 − |φ_z(ζ)|²)`. -/
theorem psiKernel_eq {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    psiKernel z ζ = (4 * Real.pi)⁻¹ *
      ((1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re - (1 - ‖OC.mobius z ζ‖ ^ 2)) := by
  have e1 := Disc.re_div_one_add (conj z * ζ) h
  have e2 := OC.norm_one_sub_conj_mul_sq_sub z ζ
  have e3 : ‖OC.mobius z ζ‖ ^ 2 = ‖z - ζ‖ ^ 2 / ‖1 - conj z * ζ‖ ^ 2 := by
    rw [OC.mobius, norm_div, div_pow]
  unfold psiKernel
  rw [e1, e3, OC.mk_norm_one_sub_conj_mul_comm, norm_mul, Complex.norm_conj]
  congr 1
  have : ‖z - ζ‖ ^ 2 = ‖1 - conj z * ζ‖ ^ 2 - (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by linarith
  rw [this, div_pow]
  field_simp
  ring

/-- `Δ_ζ |φ_z(ζ)|² = 4 |φ_z′(ζ)|² = 4 ((1 − |z|²)/|1 − z̄ζ|²)²`. -/
theorem laplacian_normSq_mobius {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w ↦ ‖OC.mobius z w‖ ^ 2) ζ = 4 * qKernel z ζ := by
  have hU := eventually_differentiableAt_mobius' h
  have hF2 := contDiffAt_mobius' h
  have hu : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) (OC.mobius z ζ) :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hf : (fun w ↦ ‖OC.mobius z w‖ ^ 2) = (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ OC.mobius z := rfl
  have hlu : OC.lap (fun w : ℂ ↦ ‖w‖ ^ 2) (OC.mobius z ζ) = 1 := by
    have := OC.lap_comp_normSq (F := fun t ↦ t) (z := OC.mobius z ζ) contDiffAt_id
    simpa using this
  rw [hf, OC.laplacian_eq_four_mul_lap, OC.lap_comp_holomorphic hU hu hF2, hlu,
    (OC.hasDerivAt_mobius h).deriv, one_mul]
  congr 1
  have : ‖1 - conj z * z‖ = |1 - ‖z‖ ^ 2| := by
    rw [OC.one_sub_conj_mul_self, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_div, norm_neg, norm_pow, this, div_pow, sq_abs, qKernel,
    OC.mk_norm_one_sub_conj_mul_comm]
  field_simp

/-- **`Δ_ζ psiKernel z ζ = π⁻¹ (Q-kernel(z, ζ) − P(z, ζ))`** (checked with sympy). -/
theorem laplacian_psiKernel {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (psiKernel z) ζ = Real.pi⁻¹ * (qKernel z ζ - harmonicBergmanKernel z ζ) := by
  have hF2 := contDiffAt_mobius' h
  have hO : IsOpen {w : ℂ | 1 - conj z * w ≠ 0} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hM : ContDiffAt ℝ 2 (fun w ↦ ‖OC.mobius z w‖ ^ 2) ζ :=
    ((contDiff_norm_sq ℝ).contDiffAt (x := OC.mobius z ζ)).comp ζ hF2
  have hG : ContDiffAt ℝ 2
      (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) ζ := by
    have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ (1 + conj z * w) / (1 - conj z * w)) ζ :=
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) h).contDiffAt
        (𝕜 := ℂ)).restrict_scalars ℝ
    exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).mul
      (Complex.reCLM.contDiff.contDiffAt.comp ζ h1)
  let F : ℂ → ℝ := ((4 * Real.pi)⁻¹ : ℝ) •
      ((fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) -
        (fun _ ↦ (1 : ℝ)) + fun w ↦ ‖OC.mobius z w‖ ^ 2)
  have hev : psiKernel z =ᶠ[𝓝 ζ] F := by
    filter_upwards [hO.mem_nhds h] with w hw
    rw [psiKernel_eq hw]
    simp only [F, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hc1 : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (1 : ℝ)) ζ := contDiffAt_const
  have hA : ContDiffAt ℝ 2
      ((fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) -
        (fun _ ↦ (1 : ℝ))) ζ := hG.sub hc1
  have hL : Δ (psiKernel z) ζ = Δ F ζ :=
    (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
  have hAM : ContDiffAt ℝ 2
      (((fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) -
        (fun _ ↦ (1 : ℝ))) + fun w ↦ ‖OC.mobius z w‖ ^ 2) ζ := hA.add hM
  rw [hL, show F = ((4 * Real.pi)⁻¹ : ℝ) • _ from rfl,
    InnerProductSpace.laplacian_smul ((4 * Real.pi)⁻¹ : ℝ) hAM,
    hA.laplacian_add hM, hG.laplacian_sub hc1, Disc.laplacian_one_sub_normSq_mul_re h,
    InnerProductSpace.laplacian_const, laplacian_normSq_mobius h]
  simp only [Pi.zero_apply, sub_zero, smul_eq_mul]
  field_simp
  ring

/-- `psiKernel z` is flat for `z ∈ 𝔻`. -/
theorem isFlat_psiKernel {z : ℂ} (hz : z ∈ disc) : Disc.IsFlat (psiKernel z) := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hO : IsOpen {w : ℂ | 1 - conj z * w ≠ 0} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  refine ⟨{w : ℂ | 1 - conj z * w ≠ 0}, hO, ?_, ?_, (Real.pi * (1 - ‖z‖) ^ 2)⁻¹, ?_⟩
  · intro w hw
    apply OC.one_sub_conj_mul_ne_zero
    have := mem_closedBall_zero_iff.1 hw
    nlinarith [norm_nonneg z, norm_nonneg w]
  · intro w hw
    have hw' : 1 - conj z * w ≠ 0 := hw
    have hne : 1 - conj w * z ≠ 0 := by
      intro h0
      apply hw'
      have := congrArg conj h0
      simpa [mul_comm] using this
    have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℂ ↦ ‖1 - conj y * z‖) w :=
      ContDiffAt.norm ℝ (contDiff_one_sub_conj_mul_right z).contDiffAt hne
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (psiKernel z) w := by
      unfold psiKernel
      refine contDiffAt_const.mul (contDiffAt_const.mul ?_)
      refine ContDiffAt.pow (ContDiffAt.div ?_ hn (norm_ne_zero_iff.2 hne)) 2
      exact contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
    exact hp.contDiffWithinAt
  · intro ζ hζ
    have hζ1 := mem_ball_zero_iff.1 hζ
    have hpos : 0 < 1 - ‖z‖ := by linarith
    have hD := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
    have h1 : 1 - ‖z‖ ≤ ‖1 - conj ζ * z‖ := by nlinarith [norm_nonneg ζ, norm_nonneg z]
    have hD0 : 0 < ‖1 - conj ζ * z‖ := by linarith
    rw [abs_of_nonneg (psiKernel_nonneg z ζ)]
    unfold psiKernel
    have hA : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖ζ‖) ^ 2 := by
      have e : (1 - ‖ζ‖ ^ 2) ^ 2 = (1 - ‖ζ‖) ^ 2 * (1 + ‖ζ‖) ^ 2 := by ring
      rw [e]
      nlinarith [norm_nonneg ζ, sq_nonneg (1 - ‖ζ‖), mul_nonneg (sq_nonneg (1 - ‖ζ‖))
        (sub_nonneg.2 (show (1 + ‖ζ‖) ^ 2 ≤ 4 by nlinarith [norm_nonneg ζ]))]
    have hB : (1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2 ≤ 4 * (1 - ‖ζ‖) ^ 2 / (1 - ‖z‖) ^ 2 := by
      calc _ ≤ (1 - ‖ζ‖ ^ 2) ^ 2 / (1 - ‖z‖) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (pow_le_pow_left₀ hpos.le h1 2)
        _ ≤ _ := div_le_div_of_nonneg_right hA (by positivity)
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [div_pow]
    have : ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ≤
        4 * (1 - ‖ζ‖) ^ 2 / (1 - ‖z‖) ^ 2 := by
      calc _ ≤ 1 * ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hz2 (by positivity)
        _ ≤ _ := by rw [one_mul]; exact hB
    calc _ ≤ (4 * Real.pi)⁻¹ * (4 * (1 - ‖ζ‖) ^ 2 / (1 - ‖z‖) ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp

/-! ## The identity for `Q[u]` -/

theorem integrableOn_qKernel_mul {u : ℂ → ℝ} (hu : IntegrableOn u disc) {z : ℂ}
    (hz : z ∈ disc) : IntegrableOn (fun ζ ↦ qKernel z ζ * u ζ) disc := by
  have hm : Measurable (qKernel z) := measurable_qKernel.of_uncurry_left
  refine (hu.norm.const_mul (4 / (1 - ‖z‖) ^ 2)).mono'
    (hm.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  rw [norm_mul, Real.norm_of_nonneg (qKernel_nonneg z ζ)]
  exact mul_le_mul_of_nonneg_right (qKernel_le_of_mem hz hζ) (norm_nonneg _)

/-- **`Q[u](z) = ℙ[u](z) + (4π)⁻¹ ∫_𝔻 |z|² ((1 − |ζ|²)/|1 − ζ̄z|)² dμ(ζ)` for every `z ∈ 𝔻`**
(p. 589; the constant `(4π)⁻¹` is missing in print). -/
theorem harmonicProj_add_integral_psiKernel {u : ℂ → ℝ} {μ : Measure ℂ}
    (hu : IntegrableOn u disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc u μ) {z : ℂ} (hz : z ∈ disc) :
    harmonicProj u z + ∫ ζ in disc, psiKernel z ζ ∂μ = qOp u z := by
  obtain ⟨-, heq⟩ := Disc.integral_eq_integral_mul_laplacian_of_isFlat hu hμ hΔ
    (isFlat_psiKernel hz)
  have h1 : ∫ ζ in disc, u ζ * Δ (psiKernel z) ζ =
      ∫ ζ in disc, (Real.pi⁻¹ * (qKernel z ζ * u ζ) -
        Real.pi⁻¹ * (u ζ * harmonicBergmanKernel z ζ)) := by
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    rw [laplacian_psiKernel (OC.one_sub_conj_mul_ne_zero_of_mem hz hζ)]
    ring
  rw [heq, h1, integral_sub ((integrableOn_qKernel_mul hu hz).const_mul _)
    ((Disc.integrableOn_mul_harmonicBergmanKernel hu hz).const_mul _), integral_const_mul,
    integral_const_mul]
  unfold harmonicProj qOp
  ring

/-- **The invariant decomposition** (p. 589, with the constant `1/4π` instead of the printed
`1/2π`): for a.e. `z ∈ 𝔻`,
`u(z) = Q[u](z) + (4π)⁻¹ ∫_𝔻 {log |(ζ − z)/(1 − ζ̄z)|² + (1 − |ζ|²)(1 − |z|²)/|1 − ζ̄z|²} dμ`. -/
theorem ae_eq_qOp_add_integral {u : ℂ → ℝ} {μ : Measure ℂ} (hu : IntegrableOn u disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc u μ) :
    ∀ᵐ z ∂(volume.restrict disc), u z = qOp u z + ∫ ζ in disc, (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ∂μ := by
  obtain ⟨hfin, hK, hdec⟩ := disc_decomposition hu hμ hΔ
  filter_upwards [hK, hdec, ae_restrict_mem measurableSet_ball] with z hKz hz hzd
  have hψ := Disc.IsFlat.integrable (isFlat_psiKernel hzd) hfin
  have hL : Integrable (fun ζ ↦ (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2)) (μ.restrict disc) :=
    (hKz.sub hψ).congr (Filter.Eventually.of_forall fun ζ ↦ by
      simp only [Pi.sub_apply]; rw [discKernel_eq_add_psiKernel]; ring)
  have hS : discSolution μ z = (∫ ζ in disc, (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ∂μ) +
        ∫ ζ in disc, psiKernel z ζ ∂μ := by
    rw [← integral_add hL hψ]
    unfold discSolution
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦
      discKernel_eq_add_psiKernel z ζ)
  have h61 := harmonicProj_add_integral_psiKernel hu hμ hΔ hzd
  linarith

/-! ## The solution `v = 𝕂[ν] + ℙ[u]` -/

/-- **`v = 𝕂[ν] + ℙ[u] ≤ Q[u]` a.e.** when `ν ≤ μ = Δu`. -/
theorem ae_discSolution_add_harmonicProj_le_qOp {u : ℂ → ℝ} {μ ν : Measure ℂ}
    (hu : IntegrableOn u disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc u μ) (hνμ : ν ≤ μ) :
    ∀ᵐ z ∂(volume.restrict disc), discSolution ν z + harmonicProj u z ≤ qOp u z := by
  obtain ⟨hfinμ, -, -⟩ := disc_decomposition hu hμ hΔ
  have hfinν : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂ν < ∞ :=
    lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono subset_rfl hνμ) le_rfl) hfinμ
  have hν := Disc.measure_lt_top_of_lintegral hfinν
  filter_upwards [ae_restrict_mem measurableSet_ball, Disc.ae_integrable_discKernel hfinν,
    Disc.ae_measure_singleton_eq_zero hν] with z hz hKz hsing
  have hψν := Disc.IsFlat.integrable (isFlat_psiKernel hz) hfinν
  have hψμ := Disc.IsFlat.integrable (isFlat_psiKernel hz) hfinμ
  have h1 : discSolution ν z ≤ ∫ ζ in disc, psiKernel z ζ ∂ν := by
    unfold discSolution
    refine integral_mono_ae hKz hψν ?_
    have hne : ∀ᵐ ζ ∂ν, ζ ≠ z := by
      rw [ae_iff]; simpa using hsing
    exact (ae_restrict_of_ae hne).mono fun ζ hζ ↦ discKernel_le_psiKernel hζ
  have h2 : ∫ ζ in disc, psiKernel z ζ ∂ν ≤ ∫ ζ in disc, psiKernel z ζ ∂μ :=
    integral_mono_measure (Measure.restrict_mono subset_rfl hνμ)
      (Filter.Eventually.of_forall (psiKernel_nonneg z)) hψμ
  have h3 := harmonicProj_add_integral_psiKernel hu hμ hΔ hz
  linarith

/-- **`Q[u] ≤ (4/π) T(u⁺)`** with `T F(z) = ∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ)` (Lemma 4.1). -/
theorem ofReal_qOp_le (u : ℂ → ℝ) {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (qOp u z) ≤ ENNReal.ofReal (4 / Real.pi) *
      ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal (max (u ζ) 0) := by
  by_cases hI : Integrable (fun ζ ↦ qKernel z ζ * u ζ) (volume.restrict disc)
  swap
  · simp [qOp, integral_undef hI]
  have hq := qKernel_nonneg z
  have hI' : Integrable (fun ζ ↦ qKernel z ζ * max (u ζ) 0) (volume.restrict disc) :=
    hI.pos_part.congr (Filter.Eventually.of_forall fun ζ ↦ by
      simp only [mul_max_of_nonneg _ _ (hq ζ), mul_zero])
  have hmono : ∫ ζ in disc, qKernel z ζ * u ζ ≤ ∫ ζ in disc, qKernel z ζ * max (u ζ) 0 :=
    integral_mono hI hI' fun ζ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hq ζ)
  have h1 : ENNReal.ofReal (qOp u z) ≤
      ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (∫ ζ in disc, qKernel z ζ * max (u ζ) 0) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmono (by positivity))
  rw [ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall fun ζ ↦
    mul_nonneg (hq ζ) (le_max_right _ _))] at h1
  have h2 : ∫⁻ ζ in disc, ENNReal.ofReal (qKernel z ζ * max (u ζ) 0) ≤
      ENNReal.ofReal 4 * ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) *
        ENNReal.ofReal (max (u ζ) 0) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
    rw [ENNReal.ofReal_mul (hq ζ)]
    calc _ ≤ ENNReal.ofReal (4 * ‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal (max (u ζ) 0) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (qKernel_le hz hζ)) _
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal 4 * ∫⁻ ζ in disc,
        ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal (max (u ζ) 0)) :=
      mul_le_mul_right h2 _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

theorem memLp_iff_lintegral_ofReal_rpow_lt_top {p : ℝ} (hp : 0 < p) {g : ℂ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict disc)) (h0 : ∀ z, 0 ≤ g z) :
    MemLp g (ENNReal.ofReal p) (volume.restrict disc) ↔
      ∫⁻ ζ in disc, ENNReal.ofReal (g ζ) ^ p < ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne',
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by simpa using hp) ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.eNorm_eq_ofReal (h0 _)]

/-- **Core of Theorem 5.3, `1 < p < ∞`** (p. 589): if `u ∈ L¹(𝔻)`, `Δu = μ ≥ 0`, `u⁺ ∈ L^p(𝔻)` and
`0 ≤ ν ≤ μ`, then there is `v` with `Δv = ν` and `v⁺ ∈ L^p(𝔻)`. -/
theorem exists_isWeakLaplacian_posPart_memLp {p : ℝ} (hp : 1 < p) {u : ℂ → ℝ}
    {μ ν : Measure ℂ} (hu : IntegrableOn u disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc u μ)
    (hup : MemLp (fun z ↦ max (u z) 0) (ENNReal.ofReal p) (volume.restrict disc)) (hνμ : ν ≤ μ) :
    ∃ v : ℂ → ℝ, IsWeakLaplacian disc v ν ∧
      MemLp (fun z ↦ max (v z) 0) (ENNReal.ofReal p) (volume.restrict disc) := by
  obtain ⟨hfinμ, -, -⟩ := disc_decomposition hu hμ hΔ
  have hfinν : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂ν < ∞ :=
    lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono subset_rfl hνμ) le_rfl) hfinμ
  have hν := Disc.measure_lt_top_of_lintegral hfinν
  have hp0 : 0 < p := by linarith
  have hweak : IsWeakLaplacian disc (fun z ↦ discSolution ν z + harmonicProj u z) ν :=
    (Disc.isWeakLaplacian_discSolution hfinν).add_zero (Disc.isWeakLaplacian_harmonicProj hu)
  refine ⟨_, hweak, ?_⟩
  have hsm : AEStronglyMeasurable (fun z ↦ max (discSolution ν z + harmonicProj u z) 0)
      (volume.restrict disc) :=
    (((Disc.stronglyMeasurable_discSolution hν).add
      (Disc.stronglyMeasurable_harmonicProj hu.aestronglyMeasurable)).aestronglyMeasurable).sup
      aestronglyMeasurable_const
  rw [memLp_iff_lintegral_ofReal_rpow_lt_top hp0 hsm (fun z ↦ le_max_right _ _)]
  set F : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (max (u ζ) 0)
  have hFm : AEMeasurable F (volume.restrict disc) :=
    hup.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hFp : ∫⁻ ζ in disc, F ζ ^ p < ∞ := by
    exact (memLp_iff_lintegral_ofReal_rpow_lt_top hp0 hup.aestronglyMeasurable
      (fun z ↦ le_max_right _ _)).1 hup
  obtain ⟨C, -, hC⟩ := lemma4_1 hp
  have hle : ∀ᵐ z ∂(volume.restrict disc), ENNReal.ofReal
      (max (discSolution ν z + harmonicProj u z) 0) ≤ ENNReal.ofReal (4 / Real.pi) *
        ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ := by
    filter_upwards [ae_discSolution_add_harmonicProj_le_qOp hu hμ hΔ hνμ,
      ae_restrict_mem measurableSet_ball] with z hz hzd
    refine le_trans ?_ (ofReal_qOp_le u hzd)
    rcases le_total (discSolution ν z + harmonicProj u z) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; exact ENNReal.ofReal_le_ofReal hz
  calc ∫⁻ z in disc, ENNReal.ofReal (max (discSolution ν z + harmonicProj u z) 0) ^ p
      ≤ ∫⁻ z in disc, (ENNReal.ofReal (4 / Real.pi) *
        ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ) ^ p :=
        lintegral_mono_ae (hle.mono fun z hz ↦ ENNReal.rpow_le_rpow hz hp0.le)
    _ = ENNReal.ofReal (4 / Real.pi) ^ p * ∫⁻ z in disc,
        (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ) ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le
          ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (4 / Real.pi) ^ p * (ENNReal.ofReal C * ∫⁻ z in disc, F z ^ p) :=
        mul_le_mul_right (hC F hFm) _
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le
          ENNReal.ofReal_ne_top) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFp)

/-! ## The measure `2π Σ δ` of a subsequence -/

/-- Passing to a subsequence decreases `2π Σ δ_{a_i}` (M15's `zeroMeasure`). -/
theorem zeroMeasure_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) :
    zeroMeasure (fun i : s ↦ a i) ≤ zeroMeasure a := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [Zeros.zeroMeasure_apply _ hE, Zeros.zeroMeasure_apply _ hE]
  refine mul_le_mul_right (ENat.toENNReal_le.2 ?_) _
  calc {i : s | a i ∈ E}.encard = (Subtype.val '' {i : s | a i ∈ E}).encard :=
        (Subtype.val_injective.injOn.encard_image).symm
    _ ≤ _ := Set.encard_le_encard (by rintro _ ⟨i, hi, rfl⟩; exact hi)

/-! ## From `v` to a function of `ℬ_p` -/

/-- `ℬ_p ⊆ ℬ_1` (`L^p(𝔻) ⊆ L¹(𝔻)`). -/
theorem memB_one_of_memB {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemB p f) : MemB 1 f := by
  have : IsFiniteMeasure (volume.restrict disc) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ⟨hf.1, hf.2.1, hf.2.2.mono_exponent (ENNReal.ofReal_le_ofReal hp)⟩

/-- `log⁺ |f| ∈ L^p` written with `max · 0`. -/
theorem memLp_max_log_norm_of_memB {p : ℝ} {f : ℂ → ℂ} (hf : MemB p f) :
    MemLp (fun z ↦ max (Real.log ‖f z‖) 0) (ENNReal.ofReal p) (volume.restrict disc) := by
  have : (fun z ↦ max (Real.log ‖f z‖) 0) = fun z ↦ Real.posLog ‖f z‖ :=
    funext fun z ↦ by rw [Real.posLog_apply, max_comm]
  rw [this]
  exact hf.2.2

/-- If `log |g| = v` a.e. on `𝔻` and `v⁺ ∈ L^p(𝔻)`, then `g ∈ ℬ_p(𝔻)`. -/
theorem memB_of_ae_log_norm_eq {p : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disc)
    (hg0 : ∃ z ∈ disc, g z ≠ 0) {v : ℂ → ℝ}
    (hv : ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z)
    (hvp : MemLp (fun z ↦ max (v z) 0) (ENNReal.ofReal p) (volume.restrict disc)) :
    MemB p g := by
  refine ⟨hg, hg0, hvp.ae_eq ?_⟩
  filter_upwards [hv] with z hz
  rw [Real.posLog_apply, max_comm, hz]

end Stab

/-- **Subsequences of zero sequences of `𝒜_p`** (p. 589, "it is also clear that a subsequence of a
zero sequence of `𝒜_p(𝔻)` is also a zero sequence of `𝒜_p(𝔻)`"). -/
theorem zeroSeq_A_subtype {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) := by
  rintro ⟨f, hfA, hf⟩
  have ha := hf.2.2.1
  have hfin := hf.finite_norm_le
  have hD := (theorem5_1_A hp a ha hfin).1 ⟨f, hfA, hf⟩
  exact (theorem5_1_A hp (fun i : s ↦ a i) (fun i ↦ ha i) fun r hr ↦
    (hfin r hr).preimage Subtype.val_injective.injOn).2 (hD.subtype (by linarith) s)

/-- **Hyperbolic stability of the zero sequences of `𝒜_p`** (p. 589): if `(a_n)` is a zero
sequence of `𝒜_p(𝔻)`, `b_n ∈ 𝔻` and `|(a_n − b_n)/(1 − ā_n b_n)| < δ < 1` for all `n`, then
`(b_n)` is a zero sequence of `𝒜_p(𝔻)`. (`b_n ∈ 𝔻` is needed: with `b_n = 1/ā_n` the Lean
quotient is `0`.) -/
theorem zeroSeq_A_hyperbolic {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1)
    (a b : ι → ℂ) (hb : ∀ i, b i ∈ disc) (hab : ∀ i, ‖(a i - b i) / (1 - conj (a i) * b i)‖ < δ) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) → ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g b := by
  rintro ⟨f, hfA, hf⟩
  have ha := hf.2.2.1
  have hfin := hf.finite_norm_le
  have hab' : ∀ i, OC.pseudoHyp (a i) (b i) < δ := fun i ↦ by
    rw [OC.pseudoHyp_eq_norm_mobius]; exact hab i
  have hbfin := Stab.finite_norm_le_of_pseudoHyp_lt hδ ha hb hab' hfin
  have hD := (theorem5_1_A hp a ha hfin).1 ⟨f, hfA, hf⟩
  exact (theorem5_1_A hp b hb hbfin).2 (hD.of_pseudoHyp_lt hp hδ ha hbfin hab')

/-- **Theorem 5.3** (p. 589). Every subsequence of a zero sequence of `ℬ_p(𝔻)` is a zero sequence
of `ℬ_p(𝔻)`. (For `p = 1` the paper's Schur argument fails; the proof uses `ℬ_1 = 𝒜_1` and
Theorem 5.1, NOTEBOOK E-08.) -/
theorem theorem5_3 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemB p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) := by
  rintro ⟨f, hfB, hf⟩
  have ha := hf.2.2.1
  have hfin := hf.finite_norm_le
  have hb : ∀ i : s, a i ∈ disc := fun i ↦ ha i
  have hbfin : ∀ r < 1, {i : s | ‖a i‖ ≤ r}.Finite := fun r hr ↦
    (hfin r hr).preimage Subtype.val_injective.injOn
  have hfA1 : MemA 1 f := MemW.memA_one (MemB.memW le_rfl (Stab.memB_one_of_memB hp hfB))
  rcases hp.eq_or_lt with rfl | hp1
  · obtain ⟨g, hgA, hg⟩ := zeroSeq_A_subtype le_rfl a s ⟨f, hfA1, hf⟩
    exact ⟨g, hgA.memB, hg⟩
  · have hu : IntegrableOn (fun z ↦ Real.log ‖f z‖) disc := by
      have := hfA1.2.2
      rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at this
    obtain ⟨v, hvΔ, hvp⟩ := Stab.exists_isWeakLaplacian_posPart_memLp hp1 hu
      (Zeros.zeroMeasure_lt_top hfin) hf.isWeakLaplacian_log_norm
      (Stab.memLp_max_log_norm_of_memB hfB) (Stab.zeroMeasure_subtype_le a s)
    obtain ⟨g, hg, hgv⟩ := exists_isZeroSeqOf_log_norm_ae_eq hb hbfin hvΔ
    exact ⟨g, Stab.memB_of_ae_log_norm_eq hg.1 hg.2.1 hgv hvp, hg⟩

end BrOC
