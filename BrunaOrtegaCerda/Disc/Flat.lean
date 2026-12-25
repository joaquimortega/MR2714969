/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Calculus
import OrtegaCerdaMultipliers.Potential.Weyl

/-!
# Flat functions and the extended Green identity (M12, §4.1)

See `blueprint/M12_DiscKernels.md`, §3.  A function `Ψ` is **flat** (`IsFlat`) if it is smooth on a
neighbourhood of the closed disc and `O((1 − |ζ|)²)` on `𝔻`.  For `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0`
weakly (`μ` finite on compact subsets of `𝔻`), the Green identity `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ` extends
from test functions to flat `Ψ` (`integral_eq_integral_mul_laplacian_of_isFlat`), by the radial
cutoffs `cutoff k` with transition annulus of width `≍ 2^{−k}`; with `Ψ = (1 − |ζ|²)²` this gives
the Blaschke-type condition `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (`lintegral_one_sub_normSq_sq_lt_top`).

## Implementation notes

* `IsFlat.exists_norm_fderiv_le`: instead of the second derivative on an annulus, uses
  `ContDiffOn.exists_lipschitzOnWith` for `fderiv Ψ` on the convex compact `closedBall 0 1` and
  the segment from `ζ` to `ζ/‖ζ‖` (no case split on `‖ζ‖ < 1/2`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## Radial cutoffs -/

/-- The radial profile of the `k`-th cutoff: `1` on `t ≤ 1 − 2^{1−k}`, `0` on `t ≥ 1 − 2^{−k}`. -/
def cutProf (k : ℕ) : ℝ → ℝ :=
  OC.cutProfile (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k)

/-- The `k`-th cutoff `χ_k(ζ) = c_k(|ζ|²)`: smooth, `1` on `|ζ|² ≤ 1 − 2^{1−k}`, `0` on
`|ζ|² ≥ 1 − 2^{−k}`. -/
def cutoff (k : ℕ) (ζ : ℂ) : ℝ :=
  cutProf k (‖ζ‖ ^ 2)

private theorem cutProf_lt (k : ℕ) :
    1 - 2 * (2 : ℝ)⁻¹ ^ k < 1 - (2 : ℝ)⁻¹ ^ k := by
  have : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  linarith

theorem contDiff_cutProf (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutProf k) := by
  exact OC.contDiff_cutProfile _ _

theorem contDiff_cutoff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff k) := by
  exact (contDiff_cutProf k).comp (contDiff_norm_sq ℝ)

theorem cutoff_mem_Icc (k : ℕ) (ζ : ℂ) : cutoff k ζ ∈ Icc (0 : ℝ) 1 := by
  exact OC.cutProfile_mem_Icc _ _ _

theorem cutoff_eq_one {k : ℕ} {ζ : ℂ} (h : ‖ζ‖ ^ 2 ≤ 1 - 2 * (2 : ℝ)⁻¹ ^ k) :
    cutoff k ζ = 1 := by
  exact OC.cutProfile_of_le (cutProf_lt k) h

theorem cutoff_eq_zero {k : ℕ} {ζ : ℂ} (h : 1 - (2 : ℝ)⁻¹ ^ k ≤ ‖ζ‖ ^ 2) : cutoff k ζ = 0 := by
  exact OC.cutProfile_of_ge (cutProf_lt k) h

theorem tsupport_cutoff_subset (k : ℕ) : tsupport (cutoff k) ⊆ disc := by
  have h1 : Function.support (cutoff k) ⊆ {ζ : ℂ | ‖ζ‖ ^ 2 ≤ 1 - (2 : ℝ)⁻¹ ^ k} := by
    intro ζ hζ
    by_contra hc
    exact hζ (cutoff_eq_zero (not_le.1 hc).le)
  have h2 : tsupport (cutoff k) ⊆ {ζ : ℂ | ‖ζ‖ ^ 2 ≤ 1 - (2 : ℝ)⁻¹ ^ k} :=
    closure_minimal h1 (isClosed_le (by fun_prop) continuous_const)
  intro ζ hζ
  have h3 := h2 hζ
  have : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  rw [mem_ball_zero_iff]
  by_contra hc
  have : 1 ≤ ‖ζ‖ ^ 2 := one_le_pow₀ (not_lt.1 hc)
  simp only [mem_ofPred_eq] at h3
  linarith

theorem hasCompactSupport_cutoff (k : ℕ) : HasCompactSupport (cutoff k) := by
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1) (isClosed_tsupport _)
    ((tsupport_cutoff_subset k).trans ball_subset_closedBall)

/-- Every `ζ ∈ 𝔻` has a neighbourhood on which `χ_k = 1` for all large `k`. -/
theorem eventually_cutoff_eq_one {ζ : ℂ} (hζ : ζ ∈ disc) :
    ∀ᶠ k in atTop, cutoff k =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
  set τ : ℝ := (1 + ‖ζ‖ ^ 2) / 2 with hτ
  have hζ1 : ‖ζ‖ ^ 2 < 1 := by
    rw [mem_ball_zero_iff] at hζ
    exact pow_lt_one₀ (norm_nonneg _) hζ two_ne_zero
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ 1 - 2 * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 (1 - 2 * 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  have hev : ∀ᶠ k : ℕ in atTop, τ < 1 - 2 * (2 : ℝ)⁻¹ ^ k :=
    hlim.eventually (lt_mem_nhds (by simpa using hτ1))
  filter_upwards [hev] with k hk
  have hopen : IsOpen {w : ℂ | ‖w‖ ^ 2 < τ} := isOpen_lt (by fun_prop) continuous_const
  have hmem : ζ ∈ {w : ℂ | ‖w‖ ^ 2 < τ} := by
    change ‖ζ‖ ^ 2 < τ
    rw [hτ]; linarith
  filter_upwards [hopen.mem_nhds hmem] with w hw
  exact cutoff_eq_one (by have : ‖w‖ ^ 2 < τ := hw; linarith)

/-- The derivatives of `smoothTransition` are bounded. -/
private theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  rcases not_and_or.1 hx with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

private theorem deriv_deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv (deriv Real.smoothTransition) x = 0 := by
  have : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact deriv_smoothTransition_eq_zero hy
  rw [this.deriv_eq]; simp

theorem exists_abs_deriv_smoothTransition_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ x : ℝ,
      |deriv Real.smoothTransition x| ≤ M₁ ∧ |deriv (deriv Real.smoothTransition) x| ≤ M₂ := by
  have hσ : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := hσ.iterate_deriv 1 
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv Real.smoothTransition)) := hσ.iterate_deriv 2
  have c1 : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc
      fun x hx ↦ deriv_smoothTransition_eq_zero hx
  have c2 : HasCompactSupport (deriv (deriv Real.smoothTransition)) :=
    HasCompactSupport.intro isCompact_Icc
      fun x hx ↦ deriv_deriv_smoothTransition_eq_zero hx
  obtain ⟨B1, hB1⟩ := h1.continuous.bounded_above_of_compact_support c1
  obtain ⟨B2, hB2⟩ := h2.continuous.bounded_above_of_compact_support c2
  refine ⟨max B1 0, max B2 0, le_max_right _ _, le_max_right _ _, fun x => ⟨?_, ?_⟩⟩
  · exact (hB1 x).trans (le_max_left _ _)
  · exact (hB2 x).trans (le_max_left _ _)

private theorem qc (k : ℕ) : (2 : ℝ)⁻¹ ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

private theorem cutProf_eq (k : ℕ) : cutProf k = fun t ↦
    1 - Real.smoothTransition ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k) := by
  funext t
  unfold cutProf OC.cutProfile
  congr 2
  have : (1 - (2 : ℝ)⁻¹ ^ k) - (1 - 2 * (2 : ℝ)⁻¹ ^ k) = (2 : ℝ)⁻¹ ^ k := by ring
  rw [this, div_eq_iff (by positivity)]
  rw [mul_assoc, mul_comm (2 ^ k : ℝ), qc k, mul_one]

private theorem hasDerivAt_cutProf (k : ℕ) (t : ℝ) :
    HasDerivAt (cutProf k)
      (-(2 ^ k * deriv Real.smoothTransition ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k))) t := by
  rw [cutProf_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k) (1 * 2 ^ k) t :=
    ((hasDerivAt_id t).sub_const _).mul_const _
  have h2 := (Real.smoothTransition.contDiff (n := (1 : ℕ∞)) |>.differentiable (by simp)
    ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k)).hasDerivAt.comp t h1
  exact (h2.const_sub 1).congr_deriv (by ring)

private theorem deriv_cutProf (k : ℕ) : deriv (cutProf k) = fun t ↦
    -(2 ^ k * deriv Real.smoothTransition ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k)) := by
  funext t; exact (hasDerivAt_cutProf k t).deriv

private theorem hasDerivAt_deriv_cutProf (k : ℕ) (t : ℝ) :
    HasDerivAt (deriv (cutProf k))
      (-(2 ^ k * (deriv (deriv Real.smoothTransition)
        ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k) * 2 ^ k))) t := by
  rw [deriv_cutProf]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k) (1 * 2 ^ k) t :=
    ((hasDerivAt_id t).sub_const _).mul_const _
  have hσ : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1' : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := hσ.iterate_deriv 1
  have h2 := (h1'.differentiable (by simp)
    ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k)).hasDerivAt.comp t h1
  exact (h2.const_mul (2 ^ k : ℝ)).neg.congr_deriv (by ring)

/-- Derivative bounds of the profiles: `|c_k′| ≤ M₁ 2^k`, `|c_k″| ≤ M₂ 4^k`, and both vanish
outside the transition interval `[1 − 2^{1−k}, 1 − 2^{−k}]`. -/
theorem exists_deriv_cutProf_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ (k : ℕ) (t : ℝ),
      |deriv (cutProf k) t| ≤ M₁ * 2 ^ k ∧ |deriv (deriv (cutProf k)) t| ≤ M₂ * 4 ^ k ∧
        (t ∉ Icc (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k) →
          deriv (cutProf k) t = 0 ∧ deriv (deriv (cutProf k)) t = 0) := by
  obtain ⟨M₁, M₂, h1, h2, hM⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M₁, M₂, h1, h2, fun k t => ⟨?_, ?_, ?_⟩⟩
  · rw [deriv_cutProf, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _).1 (by positivity)
  · rw [(hasDerivAt_deriv_cutProf k t).deriv, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
    have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [h4]
    have := (hM ((t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k)).2
    calc 2 ^ k * (|deriv (deriv Real.smoothTransition) _| * 2 ^ k)
        ≤ 2 ^ k * (M₂ * 2 ^ k) := by gcongr
      _ = M₂ * (2 ^ k * 2 ^ k) := by ring
  · intro ht
    have hx : (t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k ∉ Icc (0:ℝ) 1 := by
      intro ⟨hx0, hx1⟩
      apply ht
      have hp : (0:ℝ) < 2 ^ k := by positivity
      have hq := qc k
      constructor
      · by_contra hc
        have : (t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k < 0 :=
          mul_neg_of_neg_of_pos (by linarith [not_le.1 hc]) hp
        linarith
      · by_contra hc
        have : 1 < (t - (1 - 2 * (2 : ℝ)⁻¹ ^ k)) * 2 ^ k := by
          have h' : (2 : ℝ)⁻¹ ^ k < t - (1 - 2 * (2 : ℝ)⁻¹ ^ k) := by
            linarith [not_le.1 hc]
          calc (1:ℝ) = (2 : ℝ)⁻¹ ^ k * 2 ^ k := hq.symm
            _ < _ := mul_lt_mul_of_pos_right h' hp
        linarith
    refine ⟨?_, ?_⟩
    · rw [deriv_cutProf]; dsimp only; rw [deriv_smoothTransition_eq_zero hx]; simp
    · rw [(hasDerivAt_deriv_cutProf k t).deriv, deriv_deriv_smoothTransition_eq_zero hx]; simp

/-! ## Flat functions -/

/-- `Ψ` is **flat** at `∂𝔻`: smooth on an open neighbourhood of the closed disc and
`|Ψ(ζ)| ≤ C (1 − |ζ|)²` on `𝔻`. -/
def IsFlat (Ψ : ℂ → ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ U ∧
    ∃ C : ℝ, ∀ ζ ∈ disc, |Ψ ζ| ≤ C * (1 - ‖ζ‖) ^ 2

/-- `(1 − |ζ|²)²` is flat. -/
theorem isFlat_one_sub_normSq_sq : IsFlat fun ζ ↦ (1 - ‖ζ‖ ^ 2) ^ 2 := by
  refine ⟨univ, isOpen_univ, subset_univ _, ?_, 4, fun ζ hζ ↦ ?_⟩
  · exact ((contDiff_const.sub (contDiff_norm_sq ℝ)).pow 2).contDiffOn
  · beta_reduce
    rw [mem_ball_zero_iff] at hζ
    have h0 := norm_nonneg ζ
    have h1 : (1 - ‖ζ‖ ^ 2) ^ 2 = (1 - ‖ζ‖) ^ 2 * (1 + ‖ζ‖) ^ 2 := by ring
    rw [abs_of_nonneg (by positivity), h1]
    have : (1 + ‖ζ‖) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (1 - ‖ζ‖)]

/-- A flat function vanishes on the unit circle. -/
theorem IsFlat.eq_zero_of_norm_eq_one {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ} (hω : ‖ω‖ = 1) :
    Ψ ω = 0 := by
  obtain ⟨U, hU, hsub, hsm, C, hC⟩ := hΨ
  have hcont : ContinuousAt Ψ ω :=
    (hsm.continuousOn.continuousAt (hU.mem_nhds (hsub (by simpa using hω.le))))
  have h1 : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ω)) (𝓝[<] 1) (𝓝 ω) := by
    have hc : Continuous fun r : ℝ ↦ ((r : ℂ) * ω) :=
      Complex.continuous_ofReal.mul continuous_const
    have := hc.tendsto (1 : ℝ)
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ Ψ ((r : ℂ) * ω)) (𝓝[<] 1) (𝓝 (Ψ ω)) :=
    hcont.tendsto.comp h1
  have h3 : Tendsto (fun r : ℝ ↦ Ψ ((r : ℂ) * ω)) (𝓝[<] 1) (𝓝 0) := by
    have hz : Tendsto (fun r : ℝ ↦ C * (1 - r) ^ 2) (𝓝[<] 1) (𝓝 (C * (1 - 1) ^ 2)) :=
      (((continuous_const.sub continuous_id).pow 2).const_mul C).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [sub_self, zero_pow two_ne_zero, mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hn : ‖(r : ℂ) * ω‖ = r := by
      rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    have := hC ((r : ℂ) * ω) (by rw [mem_ball_zero_iff, hn]; exact hr.2)
    rw [hn] at this
    simpa using this
  exact tendsto_nhds_unique h2 h3

private theorem IsFlat.differentiableAt {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {x : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) : DifferentiableAt ℝ Ψ x := by
  obtain ⟨U, hU, hsub, hsm, -⟩ := hΨ
  exact (hsm.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by simp)

private theorem IsFlat.fderiv_apply_self_eq_zero {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ}
    (hω : ‖ω‖ = 1) : fderiv ℝ Ψ ω ω = 0 := by
  obtain ⟨-, -, -, -, C, hC⟩ := id hΨ
  have hd := hΨ.differentiableAt (x := ω) (by simp [hω])
  have hp : HasDerivAt (fun r : ℝ ↦ ((r : ℂ) * ω)) ω 1 := by
    have := (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const ω
    simpa using this
  have hF : HasFDerivAt Ψ (fderiv ℝ Ψ ω) (((1 : ℝ) : ℂ) * ω) := by
    simpa using hd.hasFDerivAt
  have hg := hF.comp_hasDerivAt (1 : ℝ) hp
  have hs := hasDerivAt_iff_tendsto_slope.1 hg
  have hs' := hs.mono_left (nhdsWithin_mono (1 : ℝ) (fun r (hr : r ∈ Iio (1 : ℝ)) ↦
    ne_of_lt hr))
  have h0 : Ψ ω = 0 := hΨ.eq_zero_of_norm_eq_one hω
  have hz : Tendsto (fun r : ℝ ↦ |C| * (1 - r)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun r : ℝ ↦ |C| * (1 - r)) (𝓝 1) (𝓝 (|C| * (1 - 1))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hs' ?_
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hn : ‖(r : ℂ) * ω‖ = r := by
    rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  have hb := hC ((r : ℂ) * ω) (by rw [mem_ball_zero_iff, hn]; exact hr.2)
  rw [hn] at hb
  have hr1 : 0 < 1 - r := sub_pos.2 hr.2
  simp only [slope_def_field, Function.comp_apply, Complex.ofReal_one, one_mul, h0, sub_zero]
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith : r - 1 < 0),
    div_le_iff₀ (by linarith)]
  calc |Ψ (↑r * ω)| ≤ C * (1 - r) ^ 2 := hb
    _ ≤ |C| * (1 - r) ^ 2 := by gcongr; exact le_abs_self C
    _ = |C| * (1 - r) * (-(r - 1)) := by ring

private theorem IsFlat.fderiv_apply_tangent_eq_zero {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ}
    (hω : ‖ω‖ = 1) : fderiv ℝ Ψ ω (Complex.I * ω) = 0 := by
  have hd := hΨ.differentiableAt (x := ω) (by simp [hω])
  have hγ : HasDerivAt (fun θ : ℝ ↦ ω * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * ω) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    have h2 := (h1.cexp).const_mul ω
    simpa [mul_comm] using h2
  have hF : HasFDerivAt Ψ (fderiv ℝ Ψ ω) (ω * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    simpa using hd.hasFDerivAt
  have hg := hF.comp_hasDerivAt (0 : ℝ) hγ
  have hz : (Ψ ∘ fun θ : ℝ ↦ ω * Complex.exp ((θ : ℂ) * Complex.I)) = fun _ ↦ 0 := by
    funext θ
    apply hΨ.eq_zero_of_norm_eq_one
    rw [norm_mul, hω, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hz] at hg
  exact hg.unique (hasDerivAt_const _ _)

/-- The derivative of a flat function vanishes on the unit circle (radial direction by the
`O((1 − r)²)` bound, tangential direction because `Ψ = 0` on the circle). -/
theorem IsFlat.fderiv_eq_zero_of_norm_eq_one {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ}
    (hω : ‖ω‖ = 1) : fderiv ℝ Ψ ω = 0 := by
  ext v
  have hA := hΨ.fderiv_apply_self_eq_zero hω
  have hB := hΨ.fderiv_apply_tangent_eq_zero hω
  set w : ℂ := v * conj ω with hw
  have hv : v = w.re • ω + w.im • (Complex.I * ω) := by
    have h1 : v = w * ω := by
      rw [hw, mul_assoc, mul_comm (conj ω) ω, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]
      simp
    conv_lhs => rw [h1, ← Complex.re_add_im w]
    simp only [Complex.real_smul]
    ring
  rw [hv, map_add, map_smul, map_smul, hA, hB]
  simp

/-- The gradient of a flat function is `O(1 − |ζ|)` on `𝔻` (mean value inequality along radii). -/
theorem IsFlat.exists_norm_fderiv_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc, ‖fderiv ℝ Ψ ζ‖ ≤ C * (1 - ‖ζ‖) := by
  obtain ⟨U, hU, hsub, hsm, -⟩ := id hΨ
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) U :=
    hsm.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)
  have h1' : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ Ψ) (closedBall (0 : ℂ) 1) :=
    (h1.of_le (by exact_mod_cast le_top)).mono hsub
  obtain ⟨M, hMl⟩ := h1'.exists_lipschitzOnWith one_ne_zero (convex_closedBall (0 : ℂ) 1)
    (isCompact_closedBall (0 : ℂ) 1)
  refine ⟨M, M.2, fun ζ hζ ↦ ?_⟩
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  obtain ⟨ω, hω, hζω⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ζ = (‖ζ‖ : ℝ) • ω := by
    by_cases h : ζ = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨((‖ζ‖ : ℝ) : ℂ)⁻¹ * ζ, ?_, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)
      · rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ (by simpa using h), one_mul]
  have hωmem : ω ∈ closedBall (0 : ℂ) 1 := by simp [hω]
  have hζmem : ζ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hζ
  have hseg := hMl.norm_sub_le hζmem hωmem
  rw [hΨ.fderiv_eq_zero_of_norm_eq_one hω, sub_zero] at hseg
  have hd : ‖ζ - ω‖ = 1 - ‖ζ‖ := by
    have : ζ - ω = -((1 - ‖ζ‖ : ℝ) • ω) := by
      conv_lhs => rw [hζω]
      rw [sub_smul, one_smul]; abel
    rw [this, norm_neg, norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hd] at hseg
  simpa using hseg

/-- The Laplacian of a flat function is bounded on the closed disc. -/
theorem IsFlat.exists_abs_laplacian_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, ∀ ζ ∈ closedBall (0 : ℂ) 1, |Δ Ψ ζ| ≤ C := by
  obtain ⟨U, hU, hsub, hsm, -⟩ := id hΨ
  have hc := continuousOn_laplacian hU (hsm.of_le (by simp))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hc.mono hsub)
  exact ⟨C, fun ζ hζ ↦ by simpa using hC ζ hζ⟩

/-- `χ_k Ψ` is a test function on `𝔻`. -/
theorem IsFlat.isTestFunction_cutoff_mul {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) (k : ℕ) :
    IsTestFunction disc fun ζ ↦ cutoff k ζ * Ψ ζ := by
  obtain ⟨U, hU, hsub, hsm, -⟩ := id hΨ
  refine ⟨?_, (hasCompactSupport_cutoff k).mul_right,
    tsupport_mul_subset_left.trans (tsupport_cutoff_subset k)⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (contDiff_cutoff k).contDiffAt.mul (hsm.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport (cutoff k) := fun h ↦
      hx (hsub (ball_subset_closedBall (tsupport_cutoff_subset k h)))
    have : (fun ζ ↦ cutoff k ζ * Ψ ζ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The scale-free estimate in the transition annulus. -/
private theorem abs_laplacian_cutoff_aux {M₁ M₂ Cp C' CΔ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hCp : 0 ≤ Cp) {q P : ℝ} (hq1 : q ≤ 1) (hP : 0 < P)
    (hqP : q * P = 1) {c c' c'' t Ψ ΔΨ DΨ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : |c'| ≤ M₁ * P)
    (hc'' : |c''| ≤ M₂ * P ^ 2) (ht : t ∈ Icc (0 : ℝ) 1) (hΨ : |Ψ| ≤ Cp * (2 * q) ^ 2)
    (hD : |DΨ| ≤ C' * (2 * q)) (hΔ : |ΔΨ| ≤ CΔ) :
    |c * ΔΨ + 4 * (c' + t * c'') * Ψ + 4 * c' * DΨ| ≤
      CΔ + 16 * Cp * (M₁ + M₂) + 8 * M₁ * C' := by
  have h1 : |c * ΔΨ| ≤ CΔ := by
    rw [abs_mul, abs_of_nonneg hc.1]
    calc c * |ΔΨ| ≤ 1 * |ΔΨ| := by gcongr; exact hc.2
      _ ≤ CΔ := by linarith
  have h2 : |4 * (c' + t * c'') * Ψ| ≤ 16 * Cp * (M₁ + M₂) := by
    have hcc : |c' + t * c''| ≤ M₁ * P + M₂ * P ^ 2 := by
      calc |c' + t * c''| ≤ |c'| + |t * c''| := abs_add_le _ _
        _ ≤ M₁ * P + 1 * (M₂ * P ^ 2) := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact add_le_add hc' (mul_le_mul ht.2 hc'' (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have hΨ' : |Ψ| ≤ 4 * Cp * q ^ 2 := by nlinarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |c' + t * c''| * |Ψ| ≤ (M₁ * P + M₂ * P ^ 2) * (4 * Cp * q ^ 2) :=
      mul_le_mul hcc hΨ' (abs_nonneg _) (by positivity)
    have h4 : (M₁ * P + M₂ * P ^ 2) * (4 * Cp * q ^ 2) = 4 * Cp * (M₁ * q + M₂) := by
      have : (M₁ * P + M₂ * P ^ 2) * (4 * Cp * q ^ 2) =
        4 * Cp * (M₁ * q * (q * P) + M₂ * (q * P) ^ 2) := by ring
      rw [this, hqP]; ring
    have h5 : M₁ * q ≤ M₁ := by nlinarith
    nlinarith [mul_nonneg hCp hM₁, mul_nonneg hCp hM₂]
  have h6 : |4 * c' * DΨ| ≤ 8 * M₁ * C' := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : |c'| * |DΨ| ≤ M₁ * P * (C' * (2 * q)) :=
      mul_le_mul hc' hD (abs_nonneg _) (by positivity)
    have h7 : M₁ * P * (C' * (2 * q)) = 2 * M₁ * C' * (q * P) := by ring
    rw [h7, hqP] at this
    nlinarith
  calc |c * ΔΨ + 4 * (c' + t * c'') * Ψ + 4 * c' * DΨ|
      ≤ |c * ΔΨ + 4 * (c' + t * c'') * Ψ| + |4 * c' * DΨ| := abs_add_le _ _
    _ ≤ |c * ΔΨ| + |4 * (c' + t * c'') * Ψ| + |4 * c' * DΨ| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- `Δ(χ_k Ψ)` is bounded on `𝔻` uniformly in `k`. -/
theorem IsFlat.exists_abs_laplacian_cutoff_mul_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ B : ℝ, ∀ (k : ℕ), ∀ ζ ∈ disc, |Δ (fun w ↦ cutoff k w * Ψ w) ζ| ≤ B := by
  obtain ⟨U, hU, hsub, hsm, C, hC⟩ := id hΨ
  obtain ⟨C', hC'0, hC'⟩ := hΨ.exists_norm_fderiv_le
  obtain ⟨CΔ, hCΔ⟩ := hΨ.exists_abs_laplacian_le
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ := exists_deriv_cutProf_le
  refine ⟨max CΔ 0 + 16 * max C 0 * (M₁ + M₂) + 8 * M₁ * C', fun k ζ hζ ↦ ?_⟩
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  have hζU : ζ ∈ U := hsub (ball_subset_closedBall hζ)
  have hΨ2 : ContDiffAt ℝ 2 Ψ ζ := (hsm.contDiffAt (hU.mem_nhds hζU)).of_le
    (by norm_cast)
  have hc2 : ContDiff ℝ 2 (cutProf k) := (contDiff_cutProf k).of_le
    (by norm_cast)
  have hform := laplacian_comp_normSq_mul hc2 hΨ2
  have hfun : (fun w ↦ cutoff k w * Ψ w) = fun w ↦ cutProf k (‖w‖ ^ 2) * Ψ w := rfl
  rw [hfun, hform]
  obtain ⟨hd1, hd2, hd3⟩ := hM k (‖ζ‖ ^ 2)
  have hq1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqP : (2 : ℝ)⁻¹ ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  have ht : ‖ζ‖ ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (pow_le_one₀ (norm_nonneg _) hζ1.le)⟩
  have hcm : cutProf k (‖ζ‖ ^ 2) ∈ Icc (0 : ℝ) 1 := cutoff_mem_Icc k ζ
  have hΔ := hCΔ ζ (ball_subset_closedBall hζ)
  by_cases hmem : ‖ζ‖ ^ 2 ∈ Icc (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k)
  · have hr0 := norm_nonneg ζ
    have hr : 1 - ‖ζ‖ ≤ 2 * (2 : ℝ)⁻¹ ^ k := by nlinarith [hmem.1]
    have hΨb : |Ψ ζ| ≤ max C 0 * (2 * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
      calc |Ψ ζ| ≤ C * (1 - ‖ζ‖) ^ 2 := hC ζ hζ
        _ ≤ max C 0 * (1 - ‖ζ‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max C 0 * (2 * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
          gcongr
    have hDb : |fderiv ℝ Ψ ζ ζ| ≤ C' * (2 * (2 : ℝ)⁻¹ ^ k) := by
      calc |fderiv ℝ Ψ ζ ζ| ≤ ‖fderiv ℝ Ψ ζ‖ * ‖ζ‖ := by
            simpa using (fderiv ℝ Ψ ζ).le_opNorm ζ
        _ ≤ (C' * (1 - ‖ζ‖)) * 1 :=
          mul_le_mul (hC' ζ hζ) hζ1.le (norm_nonneg _) (mul_nonneg hC'0 (by linarith))
        _ ≤ C' * (2 * (2 : ℝ)⁻¹ ^ k) := by rw [mul_one]; gcongr
    have hc'' : |deriv (deriv (cutProf k)) (‖ζ‖ ^ 2)| ≤ M₂ * (2 ^ k) ^ 2 := by
      have : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [← this]; exact hd2
    have := abs_laplacian_cutoff_aux (CΔ := max CΔ 0) hM₁ hM₂ (le_max_right C 0) hq1
      (by positivity) hqP hcm hd1 hc'' ht hΨb hDb (hΔ.trans (le_max_left _ _))
    exact this
  · obtain ⟨h1, h2⟩ := hd3 hmem
    rw [h1, h2]
    have e : cutProf k (‖ζ‖ ^ 2) * Δ Ψ ζ + 4 * (0 + ‖ζ‖ ^ 2 * 0) * Ψ ζ +
        4 * 0 * fderiv ℝ Ψ ζ ζ = cutProf k (‖ζ‖ ^ 2) * Δ Ψ ζ := by ring
    rw [e, abs_mul, abs_of_nonneg hcm.1]
    have hΔ' : |Δ Ψ ζ| ≤ max CΔ 0 := hΔ.trans (le_max_left _ _)
    have h3 : cutProf k (‖ζ‖ ^ 2) * |Δ Ψ ζ| ≤ 1 * max CΔ 0 :=
      mul_le_mul hcm.2 hΔ' (abs_nonneg _) zero_le_one
    have h4 : 0 ≤ max C 0 * (M₁ + M₂) := by positivity
    have h5 : 0 ≤ M₁ * C' := by positivity
    nlinarith

/-! ## Measures on the disc -/

/-- The condition `∫_𝔻 (1 − |ζ|²)² dμ < ∞` gives local finiteness on `𝔻`. -/
theorem measure_lt_top_of_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := by
  intro K hK hKd
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hr : ‖x‖ < 1 := mem_ball_zero_iff.1 (hKd hxK)
  set c : ℝ := (1 - ‖x‖ ^ 2) ^ 2 with hc
  have hr2 : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hr two_ne_zero
  have hcpos : 0 < c := by positivity
  have hle : ∀ ζ ∈ K, ENNReal.ofReal c ≤ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) := by
    intro ζ hζ
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖ζ‖ ≤ ‖x‖ := hx hζ
    have h2 : ‖ζ‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
    rw [hc]; gcongr
  have h1 : ENNReal.ofReal c * μ K ≤ ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ := by
    calc ENNReal.ofReal c * μ K = ∫⁻ _ in K, ENNReal.ofReal c ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ζ in K, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ :=
          setLIntegral_mono' hK.measurableSet hle
      _ ≤ _ := lintegral_mono_set hKd
  have h2 := lt_of_le_of_lt h1 hfin
  rcases ENNReal.mul_lt_top_iff.1 h2 with h | h | h
  · exact h.2
  · exact absurd h (by simpa using hcpos)
  · simp [h]

/-- Local finiteness on `𝔻` makes `μ|𝔻` `σ`-finite. -/
theorem sigmaFinite_restrict_disc {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) : SigmaFinite (μ.restrict disc) :=
  sigmaFinite_restrict isOpen_ball hμ

private theorem integrable_one_sub_normSq_sq {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    Integrable (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ 2) (μ.restrict disc) := by
  refine ⟨(by fun_prop : Continuous fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr fun ζ ↦ ?_
  rw [Real.eNorm_eq_ofReal (by positivity)]

/-- Flat functions are `μ`-integrable on `𝔻` when `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem IsFlat.integrable {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    Integrable Ψ (μ.restrict disc) := by
  obtain ⟨U, -, hsub, hsm, C, hC⟩ := id hΨ
  have hcont : ContinuousOn Ψ disc :=
    (hsm.continuousOn).mono (ball_subset_closedBall.trans hsub)
  refine ((integrable_one_sub_normSq_sq hfin).const_mul (max C 0)).mono'
    (hcont.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  have h0 := norm_nonneg ζ
  rw [Real.norm_eq_abs]
  calc |Ψ ζ| ≤ C * (1 - ‖ζ‖) ^ 2 := hC ζ hζ
    _ ≤ max C 0 * (1 - ‖ζ‖) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * (1 - ‖ζ‖ ^ 2) ^ 2 := by
      gcongr
      nlinarith


/-! ## The extended Green identity -/

/-- For a test function `Φ` on `𝔻`, `∫ v ΔΦ = ∫_𝔻 v ΔΦ` and `∫ Φ dμ = ∫_𝔻 Φ dμ`. -/
theorem integral_eq_setIntegral_of_isTestFunction {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    (v : ℂ → ℝ) (μ : Measure ℂ) :
    ∫ ζ, v ζ * Δ Φ ζ = ∫ ζ in disc, v ζ * Δ Φ ζ ∧ ∫ ζ, Φ ζ ∂μ = ∫ ζ in disc, Φ ζ ∂μ := by
  have hz : ∀ x, x ∉ disc → x ∉ tsupport Φ := fun x hx h ↦ hx (hΦ.2.2 h)
  refine ⟨?_, ?_⟩
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [laplacian_eq_zero_of_notMem_tsupport (hz x hx), mul_zero]
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    exact image_eq_zero_of_notMem_tsupport (hz x hx)

/-- **Blaschke-type condition.** If `v ∈ L¹(𝔻)` and `Δv = μ` (`μ` locally finite on `𝔻`), then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fatou with `χ_k (1 − |ζ|²)²`). -/
theorem lintegral_one_sub_normSq_sq_lt_top {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  set Ψ₀ : ℂ → ℝ := fun ζ ↦ (1 - ‖ζ‖ ^ 2) ^ 2
  have hflat : IsFlat Ψ₀ := isFlat_one_sub_normSq_sq
  obtain ⟨B, hB⟩ := hflat.exists_abs_laplacian_cutoff_mul_le
  set Φ : ℕ → ℂ → ℝ := fun k ζ ↦ cutoff k ζ * Ψ₀ ζ with hΦ
  have hnn : ∀ k ζ, 0 ≤ Φ k ζ := fun k ζ ↦
    mul_nonneg (cutoff_mem_Icc k ζ).1 (by positivity)
  have hcont : ∀ k, Continuous (Φ k) := fun k ↦
    (hflat.isTestFunction_cutoff_mul k).1.continuous
  have hint : ∀ k, Integrable (Φ k) (μ.restrict disc) := by
    intro k
    have hT := hflat.isTestFunction_cutoff_mul k
    have hfin : μ (tsupport (Φ k)) < ∞ := hμ _ hT.2.1 hT.2.2
    have := OC.integrable_of_measure_tsupport_lt_top (ν := μ) (hcont k) hT.2.1 hfin
    exact this.restrict
  have hbound : ∀ k, ∫⁻ ζ in disc, ENNReal.ofReal (Φ k ζ) ∂μ ≤
      ENNReal.ofReal (max B 0 * ∫ ζ in disc, ‖v ζ‖) := by
    intro k
    have hT := hflat.isTestFunction_cutoff_mul k
    have h1 : ∫ ζ in disc, Φ k ζ ∂μ = ∫ ζ, v ζ * Δ (Φ k) ζ := by
      rw [← (integral_eq_setIntegral_of_isTestFunction hT v μ).2]
      exact (hΔ.2 _ hT).symm
    have h2 : ∫ ζ, v ζ * Δ (Φ k) ζ = ∫ ζ in disc, v ζ * Δ (Φ k) ζ :=
      (integral_eq_setIntegral_of_isTestFunction hT v μ).1
    have h3 : ‖∫ ζ in disc, v ζ * Δ (Φ k) ζ‖ ≤ ∫ ζ in disc, max B 0 * ‖v ζ‖ := by
      refine norm_integral_le_of_norm_le (hv.norm.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB k ζ hζ).trans (le_max_left _ _)) (norm_nonneg (v ζ))
    rw [integral_const_mul] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal (hint k) (Eventually.of_forall (hnn k)), h1, h2]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using h3))
  have hfat := lintegral_liminf_le (μ := μ.restrict disc)
    (f := fun k ζ ↦ ENNReal.ofReal (Φ k ζ)) (u := atTop)
    (fun k ↦ (ENNReal.measurable_ofReal.comp (hcont k).measurable))
  have hlim : ∀ᵐ ζ ∂(μ.restrict disc),
      ENNReal.ofReal (Ψ₀ ζ) ≤ liminf (fun k ↦ ENNReal.ofReal (Φ k ζ)) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have hev := (eventually_cutoff_eq_one hζ).mono fun k hk ↦ hk.self_of_nhds
    have : Tendsto (fun k ↦ ENNReal.ofReal (Φ k ζ)) atTop (𝓝 (ENNReal.ofReal (Ψ₀ ζ))) := by
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      simp [hΦ, hk]
    rw [this.liminf_eq]
  calc ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ
      ≤ ∫⁻ ζ in disc, liminf (fun k ↦ ENNReal.ofReal (Φ k ζ)) atTop ∂μ :=
        lintegral_mono_ae hlim
    _ ≤ liminf (fun k ↦ ∫⁻ ζ in disc, ENNReal.ofReal (Φ k ζ) ∂μ) atTop := hfat
    _ ≤ ENNReal.ofReal (max B 0 * ∫ ζ in disc, ‖v ζ‖) :=
        liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Left side of the extended Green identity: `∫_𝔻 v Δ(χ_k Ψ) → ∫_𝔻 v ΔΨ`. -/
theorem tendsto_setIntegral_mul_laplacian_cutoff_mul {v : ℂ → ℝ} (hv : IntegrableOn v disc)
    {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Tendsto (fun k ↦ ∫ ζ in disc, v ζ * Δ (fun w ↦ cutoff k w * Ψ w) ζ) atTop
      (𝓝 (∫ ζ in disc, v ζ * Δ Ψ ζ)) := by
  obtain ⟨B, hB⟩ := hΨ.exists_abs_laplacian_cutoff_mul_le
  have hT := hΨ.isTestFunction_cutoff_mul
  have hcont : ∀ k, Continuous (Δ (fun w ↦ cutoff k w * Ψ w)) := fun k ↦
    (contDiff_laplacian (k := 0) ((hT k).1.of_le (by norm_cast))).continuous
  refine tendsto_integral_of_dominated_convergence (fun ζ ↦ max B 0 * ‖v ζ‖) ?_
    (hv.norm.const_mul _) ?_ ?_
  · intro k
    exact hv.1.mul (hcont k).aestronglyMeasurable
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB k ζ hζ).trans (le_max_left _ _)) (norm_nonneg (v ζ))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have hev := (eventually_cutoff_eq_one hζ).mono fun k hk ↦ by
      have h1 : (fun w ↦ cutoff k w * Ψ w) =ᶠ[𝓝 ζ] Ψ := by
        filter_upwards [hk] with w hw
        simp [hw]
      exact (InnerProductSpace.laplacian_congr_nhds h1).self_of_nhds
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp only [hk])

/-- Right side of the extended Green identity: `∫_𝔻 χ_k Ψ dμ → ∫_𝔻 Ψ dμ`. -/
theorem tendsto_setIntegral_cutoff_mul {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {Ψ : ℂ → ℝ}
    (hΨ : IsFlat Ψ) :
    Tendsto (fun k ↦ ∫ ζ in disc, cutoff k ζ * Ψ ζ ∂μ) atTop (𝓝 (∫ ζ in disc, Ψ ζ ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ζ ↦ |Ψ ζ|) ?_ (hΨ.integrable hfin).abs ?_ ?_
  · intro k
    have := ((contDiff_cutoff k).continuous.aestronglyMeasurable (μ := μ.restrict disc))
    exact this.mul (hΨ.integrable hfin).1
  · intro k
    refine Eventually.of_forall fun ζ ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := cutoff_mem_Icc k ζ
    rw [abs_of_nonneg h.1]
    calc cutoff k ζ * |Ψ ζ| ≤ 1 * |Ψ ζ| := mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
      _ = |Ψ ζ| := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have hev := (eventually_cutoff_eq_one hζ).mono fun k hk ↦ hk.self_of_nhds
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])

/-- **Extended Green identity.** If `v ∈ L¹(𝔻)`, `Δv = μ` weakly (`μ` locally finite on `𝔻`),
and `Ψ` is flat, then `Ψ ∈ L¹(μ|𝔻)` and `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ`. -/
theorem integral_eq_integral_mul_laplacian_of_isFlat {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Integrable Ψ (μ.restrict disc) ∧ ∫ ζ in disc, Ψ ζ ∂μ = ∫ ζ in disc, v ζ * Δ Ψ ζ := by
  have hfin := lintegral_one_sub_normSq_sq_lt_top hv hμ hΔ
  refine ⟨hΨ.integrable hfin, ?_⟩
  have h1 := tendsto_setIntegral_mul_laplacian_cutoff_mul hv hΨ
  have h2 := tendsto_setIntegral_cutoff_mul hfin hΨ
  have heq : ∀ k, ∫ ζ in disc, cutoff k ζ * Ψ ζ ∂μ =
      ∫ ζ in disc, v ζ * Δ (fun w ↦ cutoff k w * Ψ w) ζ := by
    intro k
    have hT := hΨ.isTestFunction_cutoff_mul k
    rw [← (integral_eq_setIntegral_of_isTestFunction hT v μ).2,
      ← (integral_eq_setIntegral_of_isTestFunction hT v μ).1]
    exact (hΔ.2 _ hT).symm
  exact tendsto_nhds_unique h2 (h1.congr fun k ↦ (heq k).symm)

end Disc

end BrOC
