/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Random
import BrunaOrtegaCerda.Zeros.Theorem53
import BrunaOrtegaCerda.Disc.Energy
import BrunaOrtegaCerda.Disc.Biharmonic
import BrunaOrtegaCerda.Disc.Dyadic
import BrunaOrtegaCerda.Section2Maximal
import BrunaOrtegaCerda.Theorem31
import BrunaOrtegaCerda.Theorem34
import OrtegaCerdaMultipliers.Foundations.DiscGeometry
import ZeroSetsBidisk.Operators

/-!
# Chapter 1 of the thesis: zeros of holomorphic functions in the disc

Restatements, with the numbers of the thesis, of the results of chapter 1 that are proved in the
library `BrunaOrtegaCerda` (formalization of Bruna – Ortega-Cerdà).  Theorem 4.1 is in
`Chapter1/Toeplitz`, and Theorem 9.4 and Propositions 9.5, 9.6 are in `Chapter1/Quoted`.

`Δu = μ` is `BrOC.IsWeakLaplacian` (the distributional equation, with `u` locally integrable);
since `μ ≥ 0`, such a `u` agrees a.e. with a subharmonic function.  The measure `μ` is always
assumed to be finite on compact subsets of the domain.  `dm` is Lebesgue measure.

## Implementation notes

* CORRECTION (Lemma 1.3): the second hypothesis of Schur's lemma is integrated in `x`, not in `y`.
* CORRECTION (Proposition 2.2): the kernel of the thesis has `1/2π` instead of `1/4π`; here `m` is
  `BrOC.discKernel`, with `1/4π`.
* CORRECTION (Theorems 6.1, 7.1, Corollary 7.2): only finitely many points (radii) may be `0`.
* CORRECTION (Proposition 8.1): for subharmonic `u ∈ L^p(ℝⁿ)` one has `u = -cₙ T₂μ`, with
  `cₙ = 1/((n - 2) n |B(0,1)|)`, not `u = T₂μ`.
* CORRECTION (Theorem 8.2): the exponent satisfies `1 < p`, and `0 < α < n`.
-/

open MeasureTheory Metric Set Filter Complex Module
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace Tesi.Chapter1

open BrOC BrOC.Disc

/-! ## §1. The pseudo-hyperbolic discs `D_w(ε)` -/

/-- The disc `D_w(ε) = {ζ ∈ 𝔻 : |(ζ - w)/(1 - ζ w̄)| < ε}` of the thesis (p. 17). -/
def pseudoDisc (w : ℂ) (ε : ℝ) : Set ℂ := {ζ | ζ ∈ disc ∧ OC.pseudoHyp w ζ < ε}

theorem pseudoDisc_symm {w z : ℂ} {ε : ℝ} (hw : w ∈ disc) (h : z ∈ pseudoDisc w ε) :
    w ∈ pseudoDisc z ε :=
  ⟨hw, OC.pseudoHyp_comm w z ▸ h.2⟩

/-- A Euclidean disc of radius `r (1 - |w|)` is contained in `D_w(r)`. -/
theorem ball_subset_pseudoDisc {w : ℂ} (hw : w ∈ disc) {r : ℝ} (hr : r ≤ 1) :
    ball w (r * (1 - ‖w‖)) ⊆ pseudoDisc w r := by
  intro ζ hζ
  have hw1 := mem_ball_zero_iff.1 hw
  rw [mem_ball, dist_eq_norm] at hζ
  have h1 : ‖ζ‖ < 1 := by
    have := norm_le_norm_add_norm_sub' ζ w
    nlinarith
  have hζd : ζ ∈ disc := by simpa using h1
  have hr0 : 0 < r := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hζ) (by linarith)
  have hD : 1 - ‖w‖ ≤ ‖1 - conj w * ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj w * ζ)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg w]
  refine ⟨hζd, ?_⟩
  rw [OC.pseudoHyp, div_lt_iff₀ (lt_of_lt_of_le (by linarith) hD), norm_sub_rev]
  exact hζ.trans_le (mul_le_mul_of_nonneg_left hD hr0.le)

/-- `D_w(ε)` is contained in the Euclidean disc of radius `2ε/(1-ε) (1 - |w|)`. -/
theorem pseudoDisc_subset_ball {w : ℂ} (hw : w ∈ disc) {ε : ℝ} (hε : ε < 1) :
    pseudoDisc w ε ⊆ ball w (2 * ε / (1 - ε) * (1 - ‖w‖)) := by
  intro ζ ⟨hζ, h⟩
  have hw1 := mem_ball_zero_iff.1 hw
  have hD0 := OC.norm_one_sub_conj_mul_pos hw hζ
  have hε0 : 0 < ε := (OC.pseudoHyp_nonneg _ _).trans_lt h
  rw [OC.pseudoHyp, div_lt_iff₀ hD0, norm_sub_rev] at h
  have hD : ‖1 - conj w * ζ‖ ≤ (1 - ‖w‖ ^ 2) + ‖w‖ * ‖ζ - w‖ := by
    have e : 1 - conj w * ζ = (1 - conj w * w) - conj w * (ζ - w) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [OC.norm_one_sub_conj_mul_self hw, norm_mul, Complex.norm_conj]
  rw [mem_ball, dist_eq_norm, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  have h2 := h.trans_le (mul_le_mul_of_nonneg_left hD hε0.le)
  have h3 : ε * (‖w‖ * ‖ζ - w‖) ≤ ε * ‖ζ - w‖ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hw1.le) hε0.le
  have h4 : ε * (1 - ‖w‖ ^ 2) ≤ 2 * ε * (1 - ‖w‖) := by
    nlinarith [mul_nonneg hε0.le (sq_nonneg (1 - ‖w‖))]
  nlinarith

/-- Points of `D_w(ε)` have comparable distance to the circle. -/
theorem le_one_sub_norm_of_mem {w ζ : ℂ} (hw : w ∈ disc) {ε : ℝ} (hε : ε < 1)
    (h : ζ ∈ pseudoDisc w ε) : (1 - ε ^ 2) / 4 * (1 - ‖w‖) ≤ 1 - ‖ζ‖ := by
  obtain ⟨hζ, h⟩ := h
  have hw1 := mem_ball_zero_iff.1 hw
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hD0 := OC.norm_one_sub_conj_mul_pos hw hζ
  have hε0 : 0 < ε := (OC.pseudoHyp_nonneg _ _).trans_lt h
  have hρ := OC.pseudoHyp_nonneg w ζ
  have hid := OC.one_sub_normSq_mobius hw hζ
  rw [← OC.pseudoHyp_eq_norm_mobius, eq_div_iff (by positivity)] at hid
  have hD : 1 - ‖w‖ ≤ ‖1 - conj w * ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj w * ζ)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg w]
  have h1 : (1 - ε ^ 2) * (1 - ‖w‖) ^ 2 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
    rw [← hid]
    exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by linarith) hD 2) (sq_nonneg _)
      (by nlinarith)
  have h2 : (1 - ‖w‖ ^ 2) * (1 - ‖ζ‖ ^ 2) ≤ (1 - ‖w‖) * (4 * (1 - ‖ζ‖)) := by
    have a : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [sq_nonneg (1 - ‖w‖)]
    have b : 1 - ‖ζ‖ ^ 2 ≤ 2 * (1 - ‖ζ‖) := by nlinarith [sq_nonneg (1 - ‖ζ‖)]
    have := mul_le_mul a b (by nlinarith [norm_nonneg ζ]) (by linarith)
    nlinarith
  have h3 : (1 - ε ^ 2) * (1 - ‖w‖) ≤ 4 * (1 - ‖ζ‖) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 - ‖w‖ by linarith)
    nlinarith
  linarith

theorem measurableSet_pseudoGraph (ε : ℝ) :
    MeasurableSet {q : ℂ × ℂ | q.2 ∈ pseudoDisc q.1 ε} := by
  refine ((measurableSet_ball (x := (0 : ℂ)) (ε := 1)).preimage measurable_snd).inter
    (measurableSet_lt (f := fun q : ℂ × ℂ ↦ OC.pseudoHyp q.1 q.2) (g := fun _ ↦ ε)
      ?_ measurable_const)
  unfold OC.pseudoHyp
  fun_prop

theorem measurableSet_pseudoDisc (w : ℂ) (ε : ℝ) : MeasurableSet (pseudoDisc w ε) :=
  (measurableSet_pseudoGraph ε).preimage measurable_prodMk_left

theorem sigmaFinite_restrict_disc {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) : SigmaFinite (μ.restrict disc) := by
  refine ⟨⟨⟨fun n ↦ closedBall 0 (1 - 1 / (n + 1)) ∪ discᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : closedBall (0 : ℂ) (1 - 1 / (n + 1)) ⊆ disc :=
      closedBall_subset_ball (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                 linarith)
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact (Measure.restrict_apply_le _ _).trans_lt (hμ _ (isCompact_closedBall _ _) hsub)
    · simp [Measure.restrict_apply measurableSet_ball.compl]
  · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
    by_cases hz : z ∈ disc
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (show 0 < 1 - ‖z‖ by linarith [mem_ball_zero_iff.1 hz])
      refine ⟨n, Or.inl ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith
    · exact ⟨0, Or.inr hz⟩

/-- The mass of `D_w(r)` does not see the part of `μ` outside the disc. -/
theorem measure_pseudoDisc_restrict (μ : Measure ℂ) (w : ℂ) (r : ℝ) :
    μ.restrict disc (pseudoDisc w r) = μ (pseudoDisc w r) :=
  Measure.restrict_eq_self μ fun _ h ↦ h.1

/-- The mass of `D_w(r)` is a measurable function of the centre `w`. -/
theorem measurable_measure_pseudoDisc (μ : Measure ℂ) [SigmaFinite (μ.restrict disc)] (r : ℝ) :
    Measurable fun w ↦ μ (pseudoDisc w r) := by
  simp_rw [← measure_pseudoDisc_restrict μ _ r]
  exact measurable_measure_prodMk_left (measurableSet_pseudoGraph r)

/-- The area of `D_w(ε)` is at most a multiple of `(1 - |w|)²`. -/
private lemma volume_pseudoDisc_le {w : ℂ} (hw : w ∈ disc) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    volume (pseudoDisc w ε) ≤
      ENNReal.ofReal (Real.pi * (2 * ε / (1 - ε)) ^ 2 * (1 - ‖w‖) ^ 2) := by
  have hw1 := mem_ball_zero_iff.1 hw
  have hK0 : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) (by linarith)
  refine (measure_mono (pseudoDisc_subset_ball hw hε1)).trans_eq ?_
  rw [OC.volume_ball_complex _ (mul_nonneg hK0 (by linarith))]
  ring_nf

/-- The mass of `D_w(ε)` is controlled by the average of `z ↦ μ(D_z(δ))` over a larger disc. -/
private lemma mul_measure_pseudoDisc_le {δ ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hc0 : 0 < c)
    (hcδ : c ≤ δ) (hcε : c ≤ (1 - ε) / 2) {μ : Measure ℂ} [SigmaFinite (μ.restrict disc)]
    {w : ℂ} (hw : w ∈ disc) :
    ENNReal.ofReal (Real.pi * (c * ((1 - ε ^ 2) / 4)) ^ 2 * (1 - ‖w‖) ^ 2) *
        μ (pseudoDisc w ε) ≤ ∫⁻ z in pseudoDisc w ((1 + ε) / 2), μ (pseudoDisc z δ) := by
  have hw1 := mem_ball_zero_iff.1 hw
  set k := (1 - ε ^ 2) / 4 with hk
  have hk0 : 0 < k := by rw [hk]; nlinarith
  set ε' := (1 + ε) / 2 with hε'
  set A := ENNReal.ofReal (Real.pi * (c * k) ^ 2 * (1 - ‖w‖) ^ 2) with hA
  have hpt : ∀ ζ ∈ pseudoDisc w ε,
      A ≤ ∫⁻ z in pseudoDisc w ε', (pseudoDisc z δ).indicator 1 ζ := by
    intro ζ hζ
    have hζd := hζ.1
    have hr : c * (k * (1 - ‖w‖)) ≤ c * (1 - ‖ζ‖) :=
      mul_le_mul_of_nonneg_left (le_one_sub_norm_of_mem hw hε1 hζ) hc0.le
    set E := ball ζ (c * (1 - ‖ζ‖)) with hE
    have hsub : E ⊆ pseudoDisc w ε' := by
      intro z hz
      have h1 := ball_subset_pseudoDisc hζd (show c ≤ 1 by linarith) hz
      refine ⟨h1.1, (OC.pseudoHyp_triangle hw hζd h1.1).trans_lt ?_⟩
      have h2 := h1.2
      have h3 := hζ.2
      linarith
    have hmem : ∀ z ∈ E, (pseudoDisc z δ).indicator (1 : ℂ → ℝ≥0∞) ζ = 1 := by
      intro z hz
      have h1 := ball_subset_pseudoDisc hζd (show c ≤ 1 by linarith) hz
      have h2 : z ∈ pseudoDisc ζ δ := ⟨h1.1, h1.2.trans_le hcδ⟩
      exact indicator_of_mem (pseudoDisc_symm hζd h2) _
    calc A = ENNReal.ofReal (Real.pi * (c * (k * (1 - ‖w‖))) ^ 2) := by rw [hA]; ring_nf
      _ ≤ volume E := by
          have h0 : 0 ≤ c * (k * (1 - ‖w‖)) := mul_nonneg hc0.le
            (mul_nonneg hk0.le (by linarith))
          rw [hE, OC.volume_ball_complex _ (h0.trans hr)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
      _ = ∫⁻ z in E, (pseudoDisc z δ).indicator 1 ζ := by
          rw [setLIntegral_congr_fun measurableSet_ball hmem, setLIntegral_const, one_mul]
      _ ≤ _ := lintegral_mono_set hsub
  calc A * μ (pseudoDisc w ε)
      = ∫⁻ _ in pseudoDisc w ε, A ∂(μ.restrict disc) := by
        rw [setLIntegral_const, measure_pseudoDisc_restrict]
    _ ≤ ∫⁻ ζ in pseudoDisc w ε, (∫⁻ z in pseudoDisc w ε', (pseudoDisc z δ).indicator 1 ζ)
          ∂(μ.restrict disc) := setLIntegral_mono' (measurableSet_pseudoDisc _ _) hpt
    _ ≤ ∫⁻ ζ, (∫⁻ z in pseudoDisc w ε', (pseudoDisc z δ).indicator 1 ζ)
          ∂(μ.restrict disc) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in pseudoDisc w ε', ∫⁻ ζ, (pseudoDisc z δ).indicator 1 ζ ∂(μ.restrict disc) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have e : (Function.uncurry fun ζ z : ℂ ↦ (pseudoDisc z δ).indicator (1 : ℂ → ℝ≥0∞) ζ)
            = (Prod.swap ⁻¹' {q : ℂ × ℂ | q.2 ∈ pseudoDisc q.1 δ}).indicator 1 := rfl
        rw [e]
        exact measurable_const.indicator
          ((measurableSet_pseudoGraph δ).preimage measurable_swap)
    _ = ∫⁻ z in pseudoDisc w ε', μ (pseudoDisc z δ) := by
        refine lintegral_congr fun z ↦ ?_
        rw [lintegral_indicator_one (measurableSet_pseudoDisc _ _), measure_pseudoDisc_restrict]

/-- Jensen's inequality for a quantity controlled by an integral over a set of small volume. -/
private lemma rpow_le_mul_setLIntegral {p a b d : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (hb0 : 0 < b)
    (hd0 : 0 < d) {S : Set ℂ} {Φ : ℂ → ℝ≥0∞} (hΦ : Measurable Φ) {m : ℝ≥0∞}
    (hm : ENNReal.ofReal (a * d) * m ≤ ∫⁻ z in S, Φ z)
    (hS : volume S ≤ ENNReal.ofReal (b * d)) :
    m ^ p ≤ ENNReal.ofReal (a⁻¹ ^ p * b ^ (p - 1)) * ∫⁻ z in S, ENNReal.ofReal d⁻¹ * Φ z ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hJ := lintegral_rpow_le_measure_mul volume S (f := Φ) hΦ.aemeasurable hp
  have h1 : (ENNReal.ofReal (a * d) * m) ^ p ≤
      ENNReal.ofReal ((b * d) ^ (p - 1)) * ∫⁻ z in S, Φ z ^ p := by
    refine (ENNReal.rpow_le_rpow hm hp0).trans (hJ.trans (mul_le_mul' ?_ le_rfl))
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact ENNReal.rpow_le_rpow hS (by linarith)
  have had : 0 < a * d := mul_pos ha0 hd0
  have e1 : ENNReal.ofReal ((a * d)⁻¹ ^ p) * ENNReal.ofReal (a * d) ^ p = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos had, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) had.le, inv_mul_cancel₀ had.ne', Real.one_rpow,
      ENNReal.ofReal_one]
  have e2 : (a * d)⁻¹ ^ p * (b * d) ^ (p - 1) = a⁻¹ ^ p * b ^ (p - 1) * d⁻¹ := by
    rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hb0.le hd0.le, Real.inv_rpow hd0.le, Real.rpow_sub_one hd0.ne']
    field_simp
  calc m ^ p = ENNReal.ofReal ((a * d)⁻¹ ^ p) * (ENNReal.ofReal (a * d) * m) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← mul_assoc, e1, one_mul]
    _ ≤ ENNReal.ofReal ((a * d)⁻¹ ^ p) *
          (ENNReal.ofReal ((b * d) ^ (p - 1)) * ∫⁻ z in S, Φ z ^ p) := mul_le_mul' le_rfl h1
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e2,
          ENNReal.ofReal_mul (by positivity), mul_assoc,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The integral in `w` of the kernel `(1 - |w|)⁻²` over those `w` with `z ∈ D_w(ε)` is
bounded. -/
private lemma lintegral_indicator_pseudoDisc_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ}
    (hz : z ∈ disc) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in disc,
        (pseudoDisc w ε).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖w‖) ^ 2)⁻¹ * g z) z ≤
      ENNReal.ofReal (Real.pi * (2 * ε / (1 - ε)) ^ 2 * ((1 - ε ^ 2) / 4)⁻¹ ^ 2) * g z := by
  have hz0 : 0 < 1 - ‖z‖ := by linarith [mem_ball_zero_iff.1 hz]
  set k := (1 - ε ^ 2) / 4 with hk
  have hk0 : 0 < k := by rw [hk]; nlinarith
  set b := Real.pi * (2 * ε / (1 - ε)) ^ 2 
  have : 0 ≤ b := by positivity
  have hkz : 0 < k * (1 - ‖z‖) := mul_pos hk0 hz0
  set C := ENNReal.ofReal ((k * (1 - ‖z‖)) ^ 2)⁻¹ * g z with hC
  have h1 : ∀ w ∈ disc,
      (pseudoDisc w ε).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖w‖) ^ 2)⁻¹ * g z) z ≤
        (pseudoDisc z ε).indicator (fun _ ↦ C) w := by
    intro w hw
    by_cases h : z ∈ pseudoDisc w ε
    · have h' := pseudoDisc_symm hw h
      simp only [indicator_of_mem h, indicator_of_mem h', hC]
      gcongr ?_ * _
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hkz 2)
        (pow_le_pow_left₀ hkz.le (le_one_sub_norm_of_mem hz hε1 h') 2))
    · simp [indicator_of_notMem h]
  calc _ ≤ ∫⁻ w in disc, (pseudoDisc z ε).indicator (fun _ ↦ C) w :=
        setLIntegral_mono' measurableSet_ball h1
    _ ≤ ∫⁻ w, (pseudoDisc z ε).indicator (fun _ ↦ C) w := setLIntegral_le_lintegral _ _
    _ = C * volume (pseudoDisc z ε) :=
        lintegral_indicator_const (measurableSet_pseudoDisc _ _) _
    _ ≤ C * ENNReal.ofReal (b * (1 - ‖z‖) ^ 2) :=
        mul_le_mul' le_rfl (volume_pseudoDisc_le hz hε0 hε1)
    _ = ENNReal.ofReal (b * k⁻¹ ^ 2) * g z := by
        have e : ((k * (1 - ‖z‖)) ^ 2)⁻¹ * (b * (1 - ‖z‖) ^ 2) = b * k⁻¹ ^ 2 := by
          field_simp
        rw [hC, ← e, ENNReal.ofReal_mul (by positivity : 0 ≤ ((k * (1 - ‖z‖)) ^ 2)⁻¹)]
        ring

/-- The key estimate of Luecking's proposition: `∫ μ(D_w(ε))^p ≤ C ∫ μ(D_z(δ))^p`. -/
private theorem lintegral_pseudoDisc_le {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∫⁻ w in disc, μ (pseudoDisc w ε) ^ p ≤
      C * ∫⁻ z in disc, μ (pseudoDisc z δ) ^ p := by
  have := sigmaFinite_restrict_disc hμ
  have hmeas : Measurable fun w ↦ μ (pseudoDisc w δ) := measurable_measure_pseudoDisc μ δ
  set c := min δ ((1 - ε) / 2)
  set ε' := (1 + ε) / 2 with hε'
  have hc0 : 0 < c := lt_min hδ0 (by linarith)
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have hε'1 : ε' < 1 := by rw [hε']; linarith
  set a := Real.pi * (c * ((1 - ε ^ 2) / 4)) ^ 2
  set b := Real.pi * (2 * ε' / (1 - ε')) ^ 2
  have ha0 : 0 < a := by
    have : 0 < (1 - ε ^ 2) / 4 := by nlinarith
    positivity
  have hb0 : 0 < b := by
    have : 0 < 2 * ε' / (1 - ε') := div_pos (by linarith) (by linarith)
    positivity
  set Φ : ℂ → ℝ≥0∞ := fun z ↦ μ (pseudoDisc z δ)
  -- Jensen
  set C₀ := ENNReal.ofReal (a⁻¹ ^ p * b ^ (p - 1))
  set F : ℂ → ℂ → ℝ≥0∞ := fun w z ↦
    (pseudoDisc w ε').indicator (fun z ↦ ENNReal.ofReal ((1 - ‖w‖) ^ 2)⁻¹ * Φ z ^ p) z with hF
  have hpt : ∀ w ∈ disc, μ (pseudoDisc w ε) ^ p ≤ C₀ * ∫⁻ z in disc, F w z := by
    intro w hw
    have hd : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.1 hw]
    have e : ∫⁻ z in disc, F w z =
        ∫⁻ z in pseudoDisc w ε', ENNReal.ofReal ((1 - ‖w‖) ^ 2)⁻¹ * Φ z ^ p := by
      rw [hF, setLIntegral_indicator (measurableSet_pseudoDisc _ _),
        inter_eq_left.2 (fun z (hz : z ∈ pseudoDisc w ε') ↦ hz.1)]
    rw [e]
    exact rpow_le_mul_setLIntegral hp ha0 hb0 (pow_pos hd 2) hmeas
      (mul_measure_pseudoDisc_le hε0 hε1 hc0 (min_le_left _ _) (min_le_right _ _) hw)
      (volume_pseudoDisc_le hw hε'0.le hε'1)
  -- Fubini
  set D := ENNReal.ofReal (b * ((1 - ε' ^ 2) / 4)⁻¹ ^ 2)
  refine ⟨C₀ * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hFm : Measurable (Function.uncurry F) := by
    have e : Function.uncurry F = {q : ℂ × ℂ | q.2 ∈ pseudoDisc q.1 ε'}.indicator
        (fun q ↦ ENNReal.ofReal ((1 - ‖q.1‖) ^ 2)⁻¹ * Φ q.2 ^ p) := rfl
    rw [e]
    refine Measurable.indicator (Measurable.mul (by fun_prop) ?_) (measurableSet_pseudoGraph ε')
    exact (hmeas.comp measurable_snd).pow_const p
  calc ∫⁻ w in disc, μ (pseudoDisc w ε) ^ p
      ≤ ∫⁻ w in disc, C₀ * ∫⁻ z in disc, F w z := setLIntegral_mono' measurableSet_ball hpt
    _ = C₀ * ∫⁻ z in disc, ∫⁻ w in disc, F w z := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hFm.aemeasurable]
    _ ≤ C₀ * ∫⁻ z in disc, D * Φ z ^ p :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun z hz ↦
          lintegral_indicator_pseudoDisc_le hε'0.le hε'1 hz fun z ↦ Φ z ^ p)
    _ = C₀ * D * ∫⁻ z in disc, Φ z ^ p := by
        rw [mul_assoc, ← lintegral_const_mul' D _ ENNReal.ofReal_ne_top]

/-- **Proposition 1.2.** (Luecking) For `1 ≤ p < ∞` and `0 < δ, ε < 1`, the function
`κ_δ(w) = μ(D_w(δ))` is in `L^p(𝔻)` iff `κ_ε` is. -/
theorem proposition1_2 {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ w in disc, μ (pseudoDisc w δ) ^ p < ∞ ↔ ∫⁻ w in disc, μ (pseudoDisc w ε) ^ p < ∞ := by
  have key : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫⁻ w in disc, μ (pseudoDisc w a) ^ p < ∞ → ∫⁻ w in disc, μ (pseudoDisc w b) ^ p < ∞ := by
    intro a ha b hb h
    obtain ⟨C, hC, hle⟩ := lintegral_pseudoDisc_le hp ha.1 hb.1 hb.2 hμ
    exact hle.trans_lt (ENNReal.mul_lt_top hC.lt_top h)
  exact ⟨key δ hδ ε hε, key ε hε δ hδ⟩

/-- The condition `μ(D_w(ε)) ∈ L^p` is the condition with the Euclidean discs
`B(w, λ(1 - |w|))`, for any `λ`. -/
private theorem pseudoDisc_iff_ball {p : ℝ} (hp : 1 ≤ p) {ε lam : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ w in disc, μ (pseudoDisc w ε) ^ p < ∞ ↔
      ∫⁻ w in disc, localMaximal disc lam μ w ^ p < ∞ := by
  have h5 : (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hT := theorem3_1 (E := ℂ) (by simp) isC2Domain_disc hμ hp
  have hall : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫⁻ w in disc, localMaximal disc a μ w ^ p < ∞ →
        ∫⁻ w in disc, localMaximal disc b μ w ^ p < ∞ :=
    fun a ha b hb h ↦ by
      have e : (∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in disc, localMaximal disc lam μ x ^ p < ∞) ↔
          ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in disc, localMaximal disc lam μ x ^ p < ∞ := hT.out 3 5
      exact e.1 ⟨a, ha, h⟩ b hb
  have hmono : ∀ f g : ℂ → ℝ≥0∞, (∀ w ∈ disc, f w ≤ g w) →
      ∫⁻ w in disc, g w ^ p < ∞ → ∫⁻ w in disc, f w ^ p < ∞ := fun f g h hg ↦
    (setLIntegral_mono' measurableSet_ball fun w hw ↦
      ENNReal.rpow_le_rpow (h w hw) (by linarith)).trans_lt hg
  have hsub : ∀ w ∈ disc, pseudoDisc w (1 / 5) ⊆ ball w (1 / 2 * (1 - ‖w‖)) := by
    intro w hw
    have h := pseudoDisc_subset_ball hw h5.2
    rwa [show (2 * (1 / 5 : ℝ) / (1 - 1 / 5)) = 1 / 2 by norm_num] at h
  rw [proposition1_2 hp hε h5 hμ]
  constructor
  · intro h
    refine hall _ h5 _ hlam (hmono _ _ (fun w hw ↦ ?_) h)
    rw [Disc.localMaximal_disc_eq h5.1 μ hw]
    exact measure_mono (ball_subset_pseudoDisc hw h5.2.le)
  · intro h
    refine hmono _ _ (fun w hw ↦ ?_) (hall _ hlam _ h2 h)
    rw [Disc.localMaximal_disc_eq h2.1 μ hw]
    exact measure_mono (hsub w hw)

/-- **Theorem 1.1.** For `1 ≤ p < ∞` (the thesis assumes `1 < p`) and `0 < ε < 1`, the equation
`Δu = μ` has a solution `u ∈ L^p(𝔻)` iff `w ↦ μ(D_w(ε))` is in `L^p(𝔻)`. -/
theorem theorem1_1 {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      ∫⁻ w in disc, μ (pseudoDisc w ε) ^ p < ∞ := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hT := theorem3_1 (E := ℂ) (by simp) isC2Domain_disc hμ hp
  have e1 : (∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
        IsWeakLaplacian disc u μ) ↔
      ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in disc, localMaximal disc lam μ x ^ p < ∞ := hT.out 1 5
  have e2 : (∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
        IsWeakLaplacian disc u μ) ↔
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in disc, localMaximal disc lam μ x ^ p < ∞ := hT.out 1 3
  rw [pseudoDisc_iff_ball hp hε h2 hμ]
  exact ⟨fun h ↦ e1.1 h _ h2, fun h ↦ e2.2 ⟨_, h2, h⟩⟩

/-- **Lemma 1.3.** (Schur's test) Let `K ≥ 0` on `X × X`, `1/p + 1/q = 1`, `h > 0` measurable, with
`∫ K(x, y) h(y)^q dμ(y) ≤ C h(x)^q` a.e. and `∫ K(x, y) h(x)^p dμ(x) ≤ C h(y)^p` a.e.  Then
`Tf(x) = ∫ K(x, y) f(y) dμ(y)` satisfies `‖Tf‖_p ≤ C ‖f‖_p`.  The measure is assumed s-finite. -/
theorem lemma1_3 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hK : Measurable (Function.uncurry K)) (hK0 : ∀ x y, 0 ≤ K x y) {p q : ℝ}
    (hpq : p.HolderConjugate q) {C : ℝ} {h : X → ℝ} (hh : Measurable h) (hh0 : ∀ x, 0 < h x)
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (K x y * h y ^ q) ∂μ ≤ ENNReal.ofReal (C * h x ^ q))
    (h₂ : ∀ᵐ y ∂μ, ∫⁻ x, ENNReal.ofReal (K x y * h x ^ p) ∂μ ≤ ENNReal.ofReal (C * h y ^ p))
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖∫ y, (K x y : ℂ) * f y ∂μ‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal C ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 := hpq.pos
  have e : ∀ (r : ℝ) (x : X), 0 < r →
      ENNReal.ofReal (h x) ^ r = ENNReal.ofReal (h x ^ r) := fun r x _ ↦
    ENNReal.ofReal_rpow_of_pos (hh0 x)
  have hKm : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (K x y)) :=
    ENNReal.measurable_ofReal.comp hK
  have key := ZB.lemma26 (μ := μ) (K := fun x y ↦ ENNReal.ofReal (K x y)) hKm hpq
    (C := ENNReal.ofReal C) (h := fun x ↦ ENNReal.ofReal (h x)) hh.ennreal_ofReal
    (fun x ↦ (ENNReal.ofReal_pos.2 (hh0 x)).ne') (fun _ ↦ ENNReal.ofReal_ne_top) ?_ ?_
    (f := fun x ↦ ‖f x‖ₑ) hf.eNorm
  · refine le_trans (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le) key
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [eNorm_mul, ← ofReal_norm (K x y : ℂ), Complex.norm_real, Real.norm_of_nonneg
      (hK0 x y)]
  · filter_upwards [h₁] with x hx
    have hq := hpq.symm.pos
    simp_rw [e q _ hq, ← ENNReal.ofReal_mul (hK0 x _)]
    rwa [← ENNReal.ofReal_mul' (Real.rpow_nonneg (hh0 x).le _)]
  · filter_upwards [h₂] with y hy
    simp_rw [e p _ hp0, ← ENNReal.ofReal_mul (hK0 _ y)]
    rwa [← ENNReal.ofReal_mul' (Real.rpow_nonneg (hh0 y).le _)]

/-! ## §2. The case `p = 2`: energy -/

/-- **Theorem 2.1.** `Δu = μ` has a solution `u ∈ L²(𝔻)` iff
`∬ (1 - |ζ|²)² (1 - |η|²)² / |1 - ζ̄η|² dμ(ζ) dμ(η) < ∞`. -/
theorem theorem2_1 {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      ∫⁻ ζ in disc, ∫⁻ η in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ <
        ∞ :=
  Disc.l2_criterion hμ

/-- The normal derivative of the biharmonic Green function vanishes on the circle. -/
private theorem hasDerivAt_biharmonicGreen_radial {ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : η ∈ disc) :
    HasDerivAt (fun r : ℝ ↦ biharmonicGreen ((r : ℂ) * ζ) η) 0 1 := by
  have hη1 := mem_ball_zero_iff.1 hη
  have hsq : ∀ (c d : ℂ) (r : ℝ), HasDerivAt (fun r : ℝ ↦ ‖c + (r : ℂ) * d‖ ^ 2)
      (2 * inner ℝ (c + (r : ℂ) * d) d) r := by
    intro c d r
    have h : HasDerivAt (fun r : ℝ ↦ c + (r : ℂ) * d) d r := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const d).const_add c
    exact h.norm_sq
  set A : ℝ → ℝ := fun r ↦ ‖-η + (r : ℂ) * ζ‖ ^ 2 with hA
  set B : ℝ → ℝ := fun r ↦ ‖1 + (r : ℂ) * (-(conj η * ζ))‖ ^ 2 with hB
  have hAB : A 1 = B 1 := by
    have e : ‖1 - conj η * ζ‖ = ‖ζ - η‖ := by
      have h1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj']; simp [hζ]
      have h2 : 1 - conj η * ζ = ζ * conj (ζ - η) := by rw [map_sub, mul_sub, h1]; ring
      rw [h2, norm_mul, Complex.norm_conj, hζ, one_mul]
    simp only [hA, hB, ofReal_one, one_mul, ← sub_eq_add_neg, neg_add_eq_sub, e]
  have hB0 : B 1 ≠ 0 := by
    have h : ‖conj η * ζ‖ < 1 := by rwa [norm_mul, Complex.norm_conj, hζ, mul_one]
    have : (1 : ℂ) + ((1 : ℝ) : ℂ) * -(conj η * ζ) ≠ 0 := by
      rw [ofReal_one, one_mul, ← sub_eq_add_neg, sub_ne_zero]
      exact fun h' ↦ by rw [← h', norm_one] at h; exact lt_irrefl _ h
    exact pow_ne_zero _ (norm_ne_zero_iff.2 this)
  have hA' := hsq (-η) ζ 1
  have hB' := hsq 1 (-(conj η * ζ)) 1
  have hC : HasDerivAt (fun r : ℝ ↦ (1 - r ^ 2) * (1 - ‖η‖ ^ 2)) (-2 * (1 - ‖η‖ ^ 2)) 1 := by
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).mul_const (1 - ‖η‖ ^ 2)
  have key : (-2 : ℝ) * (1 - ‖η‖ ^ 2) =
      2 * inner ℝ (1 + ((1 : ℝ) : ℂ) * -(conj η * ζ)) (-(conj η * ζ)) -
        2 * inner ℝ (-η + ((1 : ℝ) : ℂ) * ζ) ζ := by
    have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.inner, ofReal_one, one_mul, map_add, map_neg, map_mul, map_one,
      Complex.conj_conj, mul_re, mul_im, add_re, add_im, neg_re, neg_im, one_re, one_im,
      conj_re, conj_im]
    linear_combination (2 - 2 * (η.re * η.re + η.im * η.im)) * h1
  have hlog : HasDerivAt (fun r ↦ A r * Real.log (A r / B r))
      (2 * inner ℝ (-η + ((1 : ℝ) : ℂ) * ζ) ζ -
        2 * inner ℝ (1 + ((1 : ℝ) : ℂ) * -(conj η * ζ)) (-(conj η * ζ))) 1 := by
    have h := hA'.mul ((hA'.div hB' hB0).log
      (div_ne_zero (by change A 1 ≠ 0; rw [hAB]; exact hB0) hB0))
    refine h.congr_deriv ?_
    change _ * Real.log (A 1 / B 1) + A 1 * ((_ * B 1 - A 1 * _) / B 1 ^ 2 / (A 1 / B 1)) = _
    rw [hAB, div_self hB0, Real.log_one]
    field_simp
    ring
  have h := (hlog.add hC).const_mul (16 * Real.pi)⁻¹
  have e : (fun r : ℝ ↦ biharmonicGreen ((r : ℂ) * ζ) η) =
      fun r ↦ (16 * Real.pi)⁻¹ * (A r * Real.log (A r / B r) + (1 - r ^ 2) * (1 - ‖η‖ ^ 2)) := by
    funext r
    have h1 : ‖(r : ℂ) * ζ - η‖ ^ 2 = A r := by rw [hA, sub_eq_neg_add]
    have h2 : ‖1 - conj η * ((r : ℂ) * ζ)‖ ^ 2 = B r := by
      simp only [hB]; congr 2; ring
    have h3 : ‖(r : ℂ) * ζ‖ ^ 2 = r ^ 2 := by
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [biharmonicGreen, h1, h2, h3]
  rw [e]
  refine h.congr_deriv ?_
  linear_combination (16 * Real.pi)⁻¹ * key

/-- **Proposition 2.2.** `H(ζ, η) = ∫_𝔻 m(ζ, z) m(η, z) dm(z)` is the Green function of the
bilaplacian of the disc with `u = ∂u/∂n = 0` on the circle.  Here `m(ζ, z) = discKernel z ζ` and
`G = biharmonicGreen`, `16π G(z, η) = |z - η|² log |(z - η)/(1 - η̄z)|² + (1 - |z|²)(1 - |η|²)`.
The four assertions: `H = G`; `Δ²G(·, η) = δ_η`; `G(·, η) = 0` on the circle; and the radial
derivative of `G(·, η)` is `0` on the circle. -/
theorem proposition2_2 :
    (∀ ζ ∈ disc, ∀ η ∈ disc,
      ∫ z in disc, discKernel z ζ * discKernel z η = biharmonicGreen ζ η) ∧
    (∀ η ∈ disc, ∀ Φ : ℂ → ℝ, IsTestFunction disc Φ →
      ∫ z, biharmonicGreen z η * Δ (Δ Φ) z = Φ η) ∧
    (∀ ζ η : ℂ, ‖ζ‖ = 1 → η ∈ disc → biharmonicGreen ζ η = 0) ∧
    (∀ ζ η : ℂ, ‖ζ‖ = 1 → η ∈ disc →
      HasDerivAt (fun r : ℝ ↦ biharmonicGreen ((r : ℂ) * ζ) η) 0 1) := by
  refine ⟨fun ζ hζ η hη ↦ by
      rw [lemma4_3 hζ hη, biharmonicGreen, OC.mk_norm_one_sub_conj_mul_comm η ζ],
    fun η hη Φ hΦ ↦ integral_biharmonicGreen_mul_bilaplacian hη hΦ, fun ζ η hζ hη ↦ ?_,
    fun ζ η hζ hη ↦ hasDerivAt_biharmonicGreen_radial hζ hη⟩
  have h1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj']; simp [hζ]
  have e : ‖1 - conj η * ζ‖ = ‖ζ - η‖ := by
    have h2 : 1 - conj η * ζ = ζ * conj (ζ - η) := by rw [map_sub, mul_sub, h1]; ring
    rw [h2, norm_mul, Complex.norm_conj, hζ, one_mul]
  have h0 : ‖ζ - η‖ ≠ 0 := by
    refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
    rw [← h] at hη
    exact absurd (mem_ball_zero_iff.1 hη) (by rw [hζ]; exact lt_irrefl _)
  rw [biharmonicGreen, e, div_self (pow_ne_zero _ h0), Real.log_one, hζ]
  ring

/-! ## §3. The dyadic form -/

/-- **§3, dyadic form.** `μ(D_z(ε)) ∈ L^p(𝔻)` iff `∑_k (2^{-k})² ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞`,
where `T_{kj} = BrOC.dyadicRegion k j`. -/
theorem dyadic_form {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in disc, μ (pseudoDisc z ε) ^ p < ∞ ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p < ∞ := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [pseudoDisc_iff_ball hp hε h2 hμ]
  exact dyadic_iff h2 hp hμ

/-! ## §5. Zeros of holomorphic functions with `log |f| ∈ L^p` -/

/-- `n_j`, the number of points `a_k` in the disc of centre `a_j` and radius `(1 - |a_j|)/2`. -/
def nearCount {ι : Type*} (a : ι → ℂ) (j : ι) : ℝ≥0∞ :=
  ({k | a k ∈ ball (a j) (1 / 2 * (1 - ‖a j‖))}.encard : ℝ≥0∞)

/-- The weights `(1 - |a_j|)²` and `(1 - |a_j|²)²` give equivalent summability conditions. -/
private lemma tsum_mul_one_sub_sq_norm_lt_top_iff {ι : Type*} (a : ι → ℂ)
    (ha : ∀ i, a i ∈ disc) (w : ι → ℝ≥0∞) :
    ∑' j, w j * ENNReal.ofReal ((1 - ‖a j‖ ^ 2) ^ 2) < ∞ ↔
      ∑' j, w j * ENNReal.ofReal ((1 - ‖a j‖) ^ 2) < ∞ := by
  have hb : ∀ j, (1 - ‖a j‖) ^ 2 ≤ (1 - ‖a j‖ ^ 2) ^ 2 ∧
      (1 - ‖a j‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖a j‖) ^ 2 := by
    intro j
    have h1 := mem_ball_zero_iff.1 (ha j)
    have h0 := norm_nonneg (a j)
    constructor
    · exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    · have := pow_le_pow_left₀ (show 0 ≤ 1 - ‖a j‖ ^ 2 by nlinarith)
        (show 1 - ‖a j‖ ^ 2 ≤ 2 * (1 - ‖a j‖) by nlinarith [sq_nonneg (1 - ‖a j‖)]) 2
      linarith
  constructor
  · intro h
    refine lt_of_le_of_lt (tsum_le_tsum fun j ↦ ?_) h
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hb j).1)
  · intro h
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun j ↦
      4 * (w j * ENNReal.ofReal ((1 - ‖a j‖) ^ 2))) fun j ↦ ?_) ?_
    · dsimp only
      rw [mul_left_comm, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hb j).2)
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (by norm_num) h

/-- A sequence with `∑ (1 - |a_j|)² < ∞`, weighted by weights at least `1`, has finitely many
points in each disc of radius `r < 1`. -/
private lemma finite_norm_le_of_tsum_ne_top {ι : Type*} (a : ι → ℂ) (w : ι → ℝ≥0∞)
    (hw : ∀ i, 1 ≤ w i) (h : ∑' j, w j * ENNReal.ofReal ((1 - ‖a j‖) ^ 2) ≠ ∞) :
    ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite := by
  intro r hr
  have hc : ENNReal.ofReal ((1 - r) ^ 2) ≠ 0 := by
    have : 0 < 1 - r := by linarith
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (ENNReal.finite_const_le_of_tsum_ne_top h hc).subset fun i hi ↦ ?_
  have h0r : (0 : ℝ) ≤ 1 - r := by linarith
  have h1r : 1 - r ≤ 1 - ‖a i‖ := by
    have : ‖a i‖ ≤ r := hi
    linarith
  calc ENNReal.ofReal ((1 - r) ^ 2) ≤ 1 * ENNReal.ofReal ((1 - ‖a i‖) ^ 2) := by
        rw [one_mul]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0r h1r 2)
    _ ≤ _ := mul_le_mul' (hw i) le_rfl

/-- `n_j ≥ 1`, since `a_j` is one of the points counted. -/
private lemma one_le_nearCount {ι : Type*} {a : ι → ℂ} {j : ι} (ha : a j ∈ disc) :
    1 ≤ nearCount a j := by
  have hmem : j ∈ {k | a k ∈ ball (a j) (1 / 2 * (1 - ‖a j‖))} :=
    show a j ∈ ball (a j) (1 / 2 * (1 - ‖a j‖)) from
      mem_ball_self (by linarith [mem_ball_zero_iff.1 ha])
  have : (1 : ℕ∞) ≤ {k | a k ∈ ball (a j) (1 / 2 * (1 - ‖a j‖))}.encard :=
    Set.one_le_encard_iff_nonempty.2 ⟨j, hmem⟩
  unfold nearCount
  exact_mod_cast this

/-- **Corollary 5.1.** For `1 ≤ p < ∞`, a sequence `(a_j)` in `𝔻` is the zero sequence of a
holomorphic `f` with `log |f| ∈ L^p(𝔻)` iff `∑_j n_j^{p-1} (1 - |a_j|²)² < ∞`. -/
theorem corollary5_1 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔
      ∑' j, nearCount a j ^ (p - 1) * ENNReal.ofReal ((1 - ‖a j‖ ^ 2) ^ 2) < ∞ := by
  set S' := ∑' j, nearCount a j ^ (p - 1) * ENNReal.ofReal ((1 - ‖a j‖) ^ 2) with hS'
  have hcomp : ∑' j, nearCount a j ^ (p - 1) * ENNReal.ofReal ((1 - ‖a j‖ ^ 2) ^ 2) < ∞ ↔
      S' < ∞ := tsum_mul_one_sub_sq_norm_lt_top_iff a ha _
  have hfin : S' < ∞ → ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite := fun h ↦
    finite_norm_le_of_tsum_ne_top a _ (fun i ↦ by
      simpa using ENNReal.rpow_le_rpow (one_le_nearCount (ha i)) (show 0 ≤ p - 1 by linarith))
      h.ne
  have main : (∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) →
      ((∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔ S' < ∞) := by
    intro hf
    have hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → zeroMeasure a K < ∞ :=
      Zeros.zeroMeasure_lt_top hf
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hT := theorem3_1 (E := ℂ) (by simp) isC2Domain_disc hμ hp
    rw [theorem5_1_A hp a ha hf, Zeros.dyadicCondition_iff_zeroMeasure (by linarith),
      ← dyadic_iff h2 hp hμ]
    have h3 : ∫⁻ x in disc, localMaximal disc (1 / 2) (zeroMeasure a) x ^ p < ∞ ↔
        ∫⁻ x in disc, localPotential disc (1 / 2) (zeroMeasure a) x ^ p < ∞ :=
      by
        have e1 : (∃ lam ∈ Ioo (0 : ℝ) 1,
              ∫⁻ x in disc, localMaximal disc lam (zeroMeasure a) x ^ p < ∞) ↔
            ∀ lam ∈ Ioo (0 : ℝ) 1,
              ∫⁻ x in disc, localPotential disc lam (zeroMeasure a) x ^ p < ∞ := hT.out 3 4
        have e2 : (∃ lam ∈ Ioo (0 : ℝ) 1,
              ∫⁻ x in disc, localPotential disc lam (zeroMeasure a) x ^ p < ∞) ↔
            ∀ lam ∈ Ioo (0 : ℝ) 1,
              ∫⁻ x in disc, localMaximal disc lam (zeroMeasure a) x ^ p < ∞ := hT.out 2 5
        exact ⟨fun h ↦ e1.1 ⟨_, h2, h⟩ _ h2, fun h ↦ e2.1 ⟨_, h2, h⟩ _ h2⟩
    rw [h3, remark3_4 (E := ℂ) (by simp) isC2Domain_disc hμ hp h2]
    have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have e : ∫⁻ x in disc, zeroMeasure a (ball x (1 / 2 * bdist disc x)) ^ (p - 1) *
          ENNReal.ofReal (bdist disc x ^ 2) ∂(zeroMeasure a) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi) ^ (p - 1) * S' := by
      rw [Measure.restrict_eq_self_of_ae_mem
        (show ∀ᵐ x ∂(zeroMeasure a), x ∈ disc from Zeros.zeroMeasure_compl_disc ha),
        Zeros.lintegral_zeroMeasure, mul_assoc, hS', ← ENNReal.tsum_mul_left
          (a := ENNReal.ofReal (2 * Real.pi) ^ (p - 1))]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [bdist_disc (ha j), Zeros.zeroMeasure_apply a measurableSet_ball,
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
      rfl
    rw [e]
    have hc0 : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi) ^ (p - 1) ≠ 0 :=
      mul_ne_zero hpi (ENNReal.rpow_pos (pos_iff_ne_zero.2 hpi) ENNReal.ofReal_ne_top).ne'
    have hct : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi) ^ (p - 1) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun htop ↦ ?_,
      fun h ↦ ENNReal.mul_lt_top hct.lt_top h⟩
    rw [htop, ENNReal.mul_top hc0] at h
    exact lt_irrefl _ h
  rw [hcomp]
  constructor
  · rintro ⟨f, hfA, hf⟩
    exact (main hf.finite_norm_le).1 ⟨f, hfA, hf⟩
  · intro h
    exact (main (hfin h)).2 h

/-- **Theorem 5.2.** (hyperbolic stability) If `(a_n)` is the zero sequence of `f` with
`log |f| ∈ L^p` and `(b_n) ⊆ 𝔻` satisfies `|(a_n - b_n)/(1 - a_n b̄_n)| < δ < 1`, then `(b_n)` is
the zero sequence of some `g` with `log |g| ∈ L^p`. -/
theorem theorem5_2 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1) (a b : ι → ℂ)
    (hb : ∀ i, b i ∈ disc) (hab : ∀ i, ‖(a i - b i) / (1 - a i * conj (b i))‖ < δ)
    (h : ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) :
    ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g b := by
  refine zeroSeq_A_hyperbolic hp hδ a b hb (fun i ↦ ?_) h
  have e : ‖1 - conj (a i) * b i‖ = ‖1 - a i * conj (b i)‖ := by
    rw [← Complex.norm_conj (1 - a i * conj (b i))]
    simp
  have := hab i
  rwa [norm_div, ← e, ← norm_div] at this

/-- **§5, subsequences.** A subsequence of a zero sequence of a function with `log |f| ∈ L^p` is a
zero sequence of such a function. -/
theorem zeros_subsequence {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι)
    (h : ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) :
    ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) :=
  zeroSeq_A_subtype hp a s h

/-! ## §§6–7. Random zeros and the Beller classes

`N_k = BrOC.annulusCount a k`, and `∑_k 2^{-(p+1)k} N_k^p < ∞` is `BrOC.RadialCondition p a`. -/

/-- If `∑ 2^{-(p+1)k} N_k^p < ∞` and only finitely many points are `0`, then the points do not
accumulate in `𝔻`. -/
private theorem finite_norm_le_of_radialCondition {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {a : ι → ℂ} (ha : ∀ i, a i ∈ disc) (h0 : {i | a i = 0}.Finite) (h : RadialCondition p a) :
    ∀ s < 1, {i | ‖a i‖ ≤ s}.Finite := by
  intro s hs
  have hk : ∀ k, {i | a i ∈ dyadicAnnulus k}.Finite := by
    intro k
    by_contra hinf
    have htop : annulusCount a k = ∞ := by
      rw [annulusCount, Set.encard_eq_top hinf]
      rfl
    have h1 := (le_tsum _ k).trans_lt h
    rw [htop, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top] at h1
    · exact lt_irrefl _ h1
    · exact (ENNReal.rpow_pos (ENNReal.pow_pos (by norm_num) _)
        (ENNReal.pow_ne_top (by norm_num))).ne'
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - s by linarith)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine (h0.union ((finite_lt_nat K).biUnion fun k _ ↦ hk k)).subset fun i hi ↦ ?_
  by_cases hz : a i = 0
  · exact Or.inl hz
  obtain ⟨k, hk'⟩ := BrOC.Disc.exists_mem_dyadicAnnulus (ha i) hz
  refine Or.inr (mem_biUnion (x := k) ?_ hk')
  by_contra hkK
  have h1 : 1 - (2 : ℝ)⁻¹ ^ k < ‖a i‖ := hk'.1
  have h2 : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 hkK)
  have : ‖a i‖ ≤ s := hi
  linarith

/-- **Theorem 6.1, necessity.** The radii `r_n = |z_n|` of the zeros of a function with
`log |f| ∈ L^p` satisfy `∑ 2^{-(p+1)k} N_k^p < ∞`. -/
theorem theorem6_1_necessity {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {z : ι → ℂ}
    (hf : MemA p f) (hz : IsZeroSeqOf f z) :
    RadialCondition p (fun i ↦ ((‖z i‖ : ℝ) : ℂ)) :=
  Zeros.radialCondition_radii_of_memB hp hf.memB hz

/-- **Theorem 6.1, sufficiency.** Let `0 ≤ r_n < 1`, only finitely many of them `0` (tacit in the
thesis), with `∑ 2^{-(p+1)k} N_k^p < ∞`, and let `θ_n` be independent, uniformly distributed in
`[0, 2π]`.  Then, with probability 1, `(r_n e^{iθ_n})` is the zero sequence of a function with
`log |f| ∈ L^p`. -/
theorem theorem6_1_sufficiency {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') {p : ℝ}
    (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (h0 : {n | r n = 0}.Finite) (h : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemA p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I)) := by
  have hn : ∀ n, ‖(r n : ℂ)‖ = r n := fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 n)]
  have hfin := finite_norm_le_of_radialCondition hp (a := fun n ↦ (r n : ℂ))
    (fun n ↦ by rw [mem_ball_zero_iff, hn]; exact hr1 n) (by simpa using h0) h
  exact BrOC.theorem5_2 P hp r hr0 hr1 (by simpa only [hn] using hfin) h θ hind hunif

/-- **Theorem 7.1.** A sequence `(a_n)` in `𝔻`, with finitely many terms equal to `0` (tacit in
the thesis), is the zero sequence of a function `f ∈ AB_p`, that is,
`∫₀¹ (∫₀^{2π} log⁺ |f(re^{it})| dt)^p dr < ∞` (`BrOC.MemW`), iff `∑ 2^{-(p+1)k} N_k^p < ∞`. -/
theorem theorem7_1 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (h0 : {i | a i = 0}.Finite) :
    (∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) ↔ RadialCondition p a := by
  refine ⟨fun ⟨f, hfW, hf⟩ ↦ (theorem5_1_W hp a ha hf.finite_norm_le).1 ⟨f, hfW, hf⟩,
    fun h ↦ ?_⟩
  exact (theorem5_1_W hp a ha (finite_norm_le_of_radialCondition hp ha h0 h)).2 h

/-- **Corollary 7.2, necessity.** The radii of the zeros of a function of the Beller class `B_p`
(`log⁺ |f| ∈ L^p`) satisfy `∑ 2^{-(p+1)k} N_k^p < ∞`. -/
theorem corollary7_2_necessity {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {z : ι → ℂ}
    (hf : MemB p f) (hz : IsZeroSeqOf f z) :
    RadialCondition p (fun i ↦ ((‖z i‖ : ℝ) : ℂ)) :=
  Zeros.radialCondition_radii_of_memB hp hf hz

/-- **Corollary 7.2, sufficiency.** Under the hypotheses of Theorem 6.1, with probability 1,
`(r_n e^{iθ_n})` is the zero sequence of a function of `B_p`. -/
theorem corollary7_2_sufficiency {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') {p : ℝ}
    (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (h0 : {n | r n = 0}.Finite) (h : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemB p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I)) :=
  (theorem6_1_sufficiency P hp r hr0 hr1 h0 h θ hind hunif).mono
    fun _ ⟨f, hf, hz⟩ ↦ ⟨f, hf.memB, hz⟩

/-- **Theorem 7.3.** A subsequence of a zero sequence of a function of `B_p` is a zero sequence of
a function of `B_p`. -/
theorem theorem7_3 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι)
    (h : ∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a) :
    ∃ g : ℂ → ℂ, MemB p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) :=
  theorem5_3 hp a s h

/-! ## §8. Subharmonic functions in `L^p(ℝⁿ)`

`E` is a Euclidean space of dimension `n = finrank ℝ E`, and
`T_α μ = BrOC.rieszPotential α μ`. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 8.1** (corrected). Let `n ≥ 3`, `1 ≤ p < ∞` (the thesis assumes `1 < p`), and
`u ∈ L^p` with `Δu = μ ≥ 0`.  Then `T₂μ ∈ L^p` and, a.e., `u = -cₙ T₂μ` with
`cₙ = 1/((n - 2) n |B(0,1)|)`.  The thesis states `u = T₂μ`. -/
theorem proposition8_1 (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ ∧
      ∀ᵐ x, rieszPotential 2 μ x < ∞ ∧ u x =
        -((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ *
          (rieszPotential 2 μ x).toReal) := by
  obtain ⟨h1, h2, -⟩ := subharmonic_Lp_newtonian hn hp hμ hu h
  refine ⟨h2, ?_⟩
  filter_upwards [h1, ae_rieszPotential_lt_top (by linarith) h2] with x hx hfin
  refine ⟨hfin, ?_⟩
  have hc : 0 ≤ (((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ := by
    rw [← newtonConst_eq]; exact (newtonConst_pos hn).le
  have := congrArg ENNReal.toReal hx.2
  rw [ENNReal.toReal_ofReal (neg_nonneg.2 hx.1), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc] at this
  linarith

/-- **§8, reduction stated before Proposition 8.1.** For `n ≥ 3` and `1 ≤ p < ∞`, there is a
subharmonic `u ∈ L^p` with `Δu = μ` iff `T₂μ ∈ L^p`. -/
theorem proposition8_1_iff (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ :=
  exists_subharmonic_Lp_iff hn hp hμ

/-- **Theorem 8.2.** For `0 < α < n` and `1 < p < ∞`, `T_α μ ∈ L^p` iff
`μ^#(x) = sup_{t>0} μ(B(x,t)) / |B(x,t)|^{1-α/n}` is in `L^p`.  (The thesis assumes `n > 2`, which
is not needed.) -/
theorem theorem8_2 {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E) (hp : 1 < p)
    (μ : Measure E) :
    ∫⁻ x, rieszPotential α μ x ^ p < ∞ ↔
      ∫⁻ x, (⨆ (t : ℝ) (_ : 0 < t),
        μ (ball x t) / volume (ball x t) ^ (1 - α / finrank ℝ E)) ^ p < ∞ := by
  have hn : (0 : ℝ) < finrank ℝ E := hα₀.trans hαn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by exact_mod_cast hn)
  set V := volume (ball (0 : E) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set s := 1 - α / finrank ℝ E with hs
  have hs0 : 0 < s := by rw [hs, sub_pos, div_lt_one hn]; exact hαn
  set c := (V ^ s)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hs0.le hVt)
  have hct : c ≠ ∞ := ENNReal.inv_ne_top.2
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have key : ∀ x : E, (⨆ (t : ℝ) (_ : 0 < t), μ (ball x t) / volume (ball x t) ^ s) =
      c * fracMaximal α μ x := by
    intro x
    rw [fracMaximal, ENNReal.mul_iSup]
    refine iSup_congr fun t ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ht ↦ ?_
    have h1 : volume (ball x t) ^ s =
        ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α) * V ^ s := by
      rw [Measure.addHaar_ball_of_pos _ _ ht, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← hV,
        ENNReal.ofReal_pow ht.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (finrank ℝ E : ℝ) * s = finrank ℝ E - α by rw [hs]; field_simp]
    have h2 : ENNReal.ofReal t ^ (α - finrank ℝ E) =
        (ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α))⁻¹ := by
      rw [← ENNReal.rpow_neg, neg_sub]
    rw [h1, h2, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg hs0.le hVt)) (Or.inr
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'), hc]
    ring
  have hcp0 : c ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
  have hcpt : c ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hct
  rw [BrOC.theorem2_1 hα₀ hαn hp μ]
  simp_rw [key, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ p by linarith)]
  rw [lintegral_const_mul' _ _ hcpt]
  refine ⟨fun h ↦ ENNReal.mul_lt_top hcpt.lt_top h, fun h ↦ lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
  rw [htop, ENNReal.mul_top hcp0] at h
  exact lt_irrefl _ h

/-- The fractional maximal function of order `2` of Lebesgue measure on the unit ball decays
like `|x|^{2 - n}`. -/
private lemma fracMaximal_two_restrict_ball_le (hn : 3 ≤ finrank ℝ E) (x : E) :
    fracMaximal 2 (volume.restrict (ball (0 : E) 1)) x ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (3 ^ ((finrank ℝ E : ℝ) - 2)) *
        ENNReal.ofReal ((1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) - 2))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h3 : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set n := finrank ℝ E with hnd
  set V := volume (ball (0 : E) 1)
  set μ : Measure E := volume.restrict (ball (0 : E) 1) with hμd
  set m : ℝ := (n : ℝ) - 2 with hm
  have : 1 ≤ m := by rw [hm]; linarith
  refine iSup₂_le fun t ht ↦ ?_
  have hexp : (2 : ℝ) - (n : ℝ) = -m := by rw [hm]; ring
  have h1x : 0 < 1 + ‖x‖ := by positivity
  rw [← hnd, hexp, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h3m : (3 : ℝ) ^ m * (1 + ‖x‖) ^ (-m) = ((1 + ‖x‖) / 3) ^ (-m) := by
    rw [Real.div_rpow h1x.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_inv_eq_mul, mul_comm]
  rw [h3m]
  by_cases hx : ‖x‖ < 2
  · have hone : 1 ≤ ((1 + ‖x‖) / 3) ^ (-m) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by linarith)
    refine le_trans ?_ (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 hone))
    rcases le_or_gt 1 t with h1t | h1t
    · have : ENNReal.ofReal t ^ (-m) ≤ 1 :=
        ENNReal.rpow_le_one_of_one_le_of_neg (ENNReal.one_le_ofReal.2 h1t) (by linarith)
      have hμV : μ (ball x t) ≤ V := by
        rw [hμd, Measure.restrict_apply measurableSet_ball]
        exact measure_mono inter_subset_right
      exact (mul_le_mul' hμV this).trans_eq (mul_one V)
    · have hμt : μ (ball x t) ≤ ENNReal.ofReal t ^ (n : ℝ) * V := by
        refine (Measure.restrict_apply_le _ _).trans_eq ?_
        rw [Measure.addHaar_ball_of_pos _ _ ht, ENNReal.ofReal_pow ht.le,
          ENNReal.rpow_natCast]
      refine (mul_le_mul' hμt le_rfl).trans ?_
      have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
      rw [mul_right_comm, ← ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top,
        show (n : ℝ) + -m = 2 by rw [hm]; ring]
      exact mul_le_of_le_one_left' (ENNReal.rpow_le_one
        (ENNReal.ofReal_le_one.2 h1t.le) (by norm_num))
  · rw [not_lt] at hx
    by_cases hxt : ‖x‖ / 2 < t
    · have hμV : μ (ball x t) ≤ V := by
        rw [hμd, Measure.restrict_apply measurableSet_ball]
        exact measure_mono inter_subset_right
      refine mul_le_mul' hμV ?_
      rw [ENNReal.ofReal_rpow_of_pos ht]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (by linarith))
    · have h0 : μ (ball x t) = 0 := by
        rw [hμd, Measure.restrict_apply measurableSet_ball]
        refine measure_mono_null (t := ∅) (fun y hy ↦ ?_) measure_empty
        have h1 : dist y x < t := hy.1
        have h2 : ‖y‖ < 1 := by simpa using hy.2
        rw [dist_eq_norm] at h1
        have := norm_le_norm_add_norm_sub y x
        exact absurd this (by push Not at hxt ⊢; linarith)
      rw [h0, zero_mul]
      exact bot_le

/-- **Corollary 8.3.** For `n ≥ 3` and `1 ≤ p < ∞`, there is a subharmonic `u ∈ L^p(ℝⁿ)`,
`u ≠ 0`, iff `p > n/(n - 2)`. -/
theorem corollary8_3 (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) :
    (∃ (u : E → ℝ) (μ : Measure E), (∀ K : Set E, IsCompact K → μ K < ∞) ∧
        MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ ∧ ¬u =ᵐ[volume] 0) ↔
      (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h3 : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  constructor
  · rintro ⟨u, μ, hμ, hu, h, hu0⟩
    refine subharmonic_Lp_exponent hn hp hμ hu h fun hμ0 ↦ hu0 ?_
    filter_upwards [(proposition8_1 hn hp hμ hu h).2] with x hx
    simp [hx.2, hμ0, rieszPotential]
  intro hlt
  have hp1 : 1 < p := lt_of_le_of_lt (by rw [le_div_iff₀ (by linarith)]; linarith) hlt
  set n := finrank ℝ E with hnd
  set V := volume (ball (0 : E) 1)
  set μ : Measure E := volume.restrict (ball (0 : E) 1) with hμd
  have hμ : ∀ K : Set E, IsCompact K → μ K < ∞ := fun K hK ↦
    (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hμ0 : μ ≠ 0 := by
    intro h0
    have h1 : μ univ = 0 := by rw [h0]; rfl
    rw [hμd, Measure.restrict_apply_univ] at h1
    exact (measure_ball_pos volume (0 : E) one_pos).ne' h1
  set m : ℝ := (n : ℝ) - 2 with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith
  have hbound : ∀ x : E, fracMaximal 2 μ x ≤
      V * ENNReal.ofReal (3 ^ m) * ENNReal.ofReal ((1 + ‖x‖) ^ (-m)) :=
    fracMaximal_two_restrict_ball_le hn
  have hfm : ∫⁻ x, fracMaximal 2 μ x ^ p < ∞ := by
    set C := V * ENNReal.ofReal (3 ^ m) with hC
    have hCt : C ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.mul_ne_top hVt ENNReal.ofReal_ne_top)
    have hmp : (n : ℝ) < m * p := by
      rw [div_lt_iff₀ (by linarith)] at hlt
      linarith
    have hint := integrable_one_add_norm (E := E) (μ := volume) (r := m * p)
      (by rw [← hnd]; exact hmp)
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hbound x)
      (show (0 : ℝ) ≤ p by linarith)) ?_
    have e : ∀ x : E, (C * ENNReal.ofReal ((1 + ‖x‖) ^ (-m))) ^ p =
        C ^ p * ENNReal.ofReal ((1 + ‖x‖) ^ (-(m * p))) := by
      intro x
      have h1x : 0 < 1 + ‖x‖ := by positivity
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos h1x _), ← Real.rpow_mul h1x.le, neg_mul]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ hCt]
    exact ENNReal.mul_lt_top hCt.lt_top hint.lintegral_lt_top
  have hT := (BrOC.theorem2_1 (E := E) two_pos (by rw [← hnd]; linarith) hp1 μ).2 hfm
  obtain ⟨u, hu, h⟩ := (exists_subharmonic_Lp_iff hn hp hμ).2 hT
  refine ⟨u, μ, hμ, hu, h, fun hu0 ↦ ?_⟩
  obtain ⟨x, hx, hx0⟩ := ((proposition8_1 hn hp hμ hu h).2.and hu0).exists
  have hc : 0 < (((n : ℝ) - 2) * (n * volume.real (ball (0 : E) 1)))⁻¹ := by
    rw [hnd, ← newtonConst_eq]; exact newtonConst_pos hn
  have hT0 : rieszPotential 2 μ x = 0 := by
    have h1 := hx.2
    rw [hx0, Pi.zero_apply, zero_eq_neg, mul_eq_zero] at h1
    exact (ENNReal.toReal_eq_zero_iff _).1 (h1.resolve_left hc.ne') |>.resolve_right hx.1.ne
  rw [rieszPotential, lintegral_eq_zero_iff (by fun_prop)] at hT0
  refine hμ0 (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun y _ ↦ ?_)
    (ae_iff.1 hT0)))
  change ¬edist x y ^ ((2 : ℝ) - n) = 0
  rw [ENNReal.rpow_eq_zero_iff]
  rintro (⟨-, h2⟩ | ⟨h1, -⟩)
  · linarith
  · exact edist_ne_top x y h1

/-! ## §9. Laplacians of subharmonic functions in `L^p(Ω)`

`Ω` is a bounded domain with `C²` boundary (the thesis assumes `C^∞`), `n ≥ 2`,
`δ = BrOC.bdist Ω`, and `μ^#(x) = sup_{r ≤ δ(x)/2} μ(B(x,r))/r^{n-2}` is
`BrOC.localMaximal Ω (1/2) μ x`. -/

variable {Ω : Set E}

/-- **Theorem 9.1.** For `1 ≤ p < ∞` (the thesis assumes `1 < p`), `Δu = μ` has a solution
`u ∈ L^p(Ω)` iff `μ^# ∈ L^p(Ω)`. -/
theorem theorem9_1 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x in Ω, localMaximal Ω (1 / 2) μ x ^ p < ∞ := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hT := theorem3_1 hn hΩ hμ hp
  have e1 : (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
        IsWeakLaplacian Ω u μ) ↔
      ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞ := hT.out 1 5
  have e2 : (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
        IsWeakLaplacian Ω u μ) ↔
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞ := hT.out 1 3
  exact ⟨fun h ↦ e1.1 h _ h2, fun h ↦ e2.2 ⟨_, h2, h⟩⟩

/-- **Lemma 9.2.** If `μ^# ∈ L^p(Ω)`, then
`x ↦ ∫_{B(x, δ(x)/4)} |x - y|^{2-n} dμ(y)` is in `L^p(Ω)`. -/
theorem lemma9_2 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    (h : ∫⁻ x in Ω, localMaximal Ω (1 / 2) μ x ^ p < ∞) :
    ∫⁻ x in Ω, (∫⁻ y in ball x (bdist Ω x / 4),
      edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ) ^ p < ∞ := by
  have hT := theorem3_1 hn hΩ hμ hp
  have e : (∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞) ↔
      ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ := hT.out 3 4
  have := e.1 ⟨1 / 2, by norm_num, h⟩ (1 / 4) (by norm_num)
  simpa only [localPotential, one_div_mul_eq_div] using this

/-- **Lemma 9.3.** For `1 < q < ∞` there is `C` with `∫_Ω |φ/δ²|^q ≤ C ∫_Ω |Δφ|^q` for every test
function `φ` in `Ω`. -/
theorem lemma9_3 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, ∀ φ : E → ℝ, IsTestFunction Ω φ →
      ∫⁻ x in Ω, ENNReal.ofReal (|φ x / bdist Ω x ^ 2| ^ q) ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, ENNReal.ofReal (|Δ φ x| ^ q) := by
  obtain ⟨M, hM⟩ := theorem3_4 hn hΩ hq
  refine ⟨M, fun φ hφ ↦ le_of_eq_of_le (lintegral_congr fun x ↦ ?_) (hM φ hφ)⟩
  have hd : 0 ≤ bdist Ω x := infDist_nonneg
  rw [abs_div, abs_of_nonneg (sq_nonneg (bdist Ω x)),
    Real.div_rpow (abs_nonneg _) (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul hd,
    neg_mul, Real.rpow_neg hd, div_eq_mul_inv]

/-- **Theorem 9.7.** `Δu = μ` has a solution `u ∈ L¹(Ω)` iff `∫_Ω δ² dμ < ∞`. -/
theorem theorem9_7 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ := by
  rw [theorem3_1_one hn hΩ hμ, setLIntegral_eq_of_support_subset (s := Ω)]
  intro x hx
  by_contra h
  exact hx (by simp [bdist, infDist_zero_of_mem (mem_compl h)])

/-- **Lemma 9.8.** There is `C` with `|φ(x)| ≤ C δ(x)² ‖Δφ‖_∞` for every test function `φ` in `Ω`
and `x ∈ Ω` (here `M` is any bound of `|Δφ|`). -/
theorem lemma9_8 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ φ : E → ℝ, IsTestFunction Ω φ → ∀ M : ℝ, (∀ y, |Δ φ y| ≤ M) →
      ∀ x ∈ Ω, |φ x| / bdist Ω x ^ 2 ≤ C * M := by
  obtain ⟨C, hC⟩ := theorem3_3 hn hΩ
  refine ⟨max C 0, fun φ hφ M hM x hx ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  refine div_le_of_le_mul₀ (sq_nonneg _) (mul_nonneg (le_max_right _ _) hM0) ?_
  refine (hC φ hφ M hM x hx).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
    (sq_nonneg _)

end Tesi.Chapter1
