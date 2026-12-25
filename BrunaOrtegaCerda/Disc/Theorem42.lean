/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Decomposition
import BrunaOrtegaCerda.Basic
import OrtegaCerdaMultipliers.Foundations.LocalEstimates

/-!
# Theorem 4.2 (M13, p. 583)

See `blueprint/M13_Section42.md`, §§1–3.  For `1 < p < ∞`, `λ > 0` and a positive Borel measure `μ`
with `μ*_λ ∈ L^p(𝔻)`, the integral defining `𝕂[μ]` converges absolutely a.e., `𝕂[μ] ∈ L^p(𝔻)`
(even `∫_𝔻 |K(z, ·)| dμ ∈ L^p`), and `Δ 𝕂[μ] = μ` on `𝔻`.

The proof is the paper's, done directly in the disc: by (5),
`∫ |K(z, ζ)| dμ(ζ) ≲ u₁(z) + u₂(z)` with
`u₁(z) = ∫_{D(z, ε(1−|z|))} (1 + log (ε(1−|z|)/|ζ − z|)) dμ(ζ)` (Hölder–Fubini as in §3.5, p. 579)
and `u₂(z) = ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ(ζ)` (sub-mean value of `|1 − w̄ z|⁻²`, the sets `E_w`,
Lemma 4.1), with `ε = λ/8` after reducing to `λ ≤ 1/2`.

## Implementation notes

* `rpow_setLIntegral_le` was moved to the top of the file (used by §1); statement unchanged.  It is
  M07's `lintegral_rpow_le_measure_mul` (`Basic.lean`) for `ℂ`.
* `setLIntegral_one_add_log_rpow_le`: the integral `∫_0^R s (R/s)^{1/2} ds` is bounded by `R²`
  (instead of computed exactly), via the helper `mul_one_add_log_rpow_le`; same stated constant.
* `lintegral_inner_u1_le`: the frozen hypothesis `ζ ∈ 𝔻` was not needed; dropped and `ζ` made
  explicit (approved change, NOTEBOOK I-03).
* `theorem4_2_abs`: the sum `u₁^p + u₂^p` is integrated using measurability of `u₂` only.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- **Hölder in `ζ`** (§3.5 of the paper): `(∫_B g dμ)^p ≤ μ(B)^{p−1} ∫_B g^p dμ`, `p ≥ 1`. -/
theorem rpow_setLIntegral_le {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) (B : Set ℂ) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict B)) :
    (∫⁻ x in B, g x ∂μ) ^ p ≤ μ B ^ (p - 1) * ∫⁻ x in B, g x ^ p ∂μ :=
  lintegral_rpow_le_measure_mul μ B hg hp

/-! ## §1 `μ*_λ` in the disc -/

/-- In the plane, `μ*_λ(z) = μ(D(z, λ(1 − |z|)))` (§4, p. 582). -/
theorem localMaximal_disc_eq {lam : ℝ} (hlam : 0 < lam) (μ : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : localMaximal disc lam μ z = μ (ball z (lam * (1 - ‖z‖))) := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hpos : 0 < lam * (1 - ‖z‖) := mul_pos hlam (by linarith)
  unfold localMaximal
  rw [bdist_disc hz]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat, sub_self, ENNReal.rpow_zero, mul_one]
  refine le_antisymm (iSup₂_le fun r hr ↦ measure_mono (ball_subset_ball hr.2)) ?_
  exact le_iSup₂_of_le (lam * (1 - ‖z‖)) ⟨hpos, le_rfl⟩ le_rfl

/-- Measure of a small ball around a point of a compact `K ⊆ closedBall 0 R`, given `μ*_λ < ∞`
a.e. -/
theorem measure_ball_lt_top_of_ae_localMaximal_lt_top {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℂ}
    (h : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞) {R : ℝ} (hR : R < 1)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ R) :
    μ (ball w₀ (min lam 1 * (1 - R) / 4)) < ∞ := by
  set c := min lam 1
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcl : c ≤ lam := min_le_left _ _
  set η := c * (1 - R) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; have : 0 < 1 - R := by linarith
                         positivity
  have hη1 : η ≤ (1 - R) / 4 := by rw [hη]; nlinarith
  have hsub : ball w₀ η ⊆ disc := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' x w₀
    linarith
  have hne : (volume.restrict (ball w₀ η)) ≠ 0 := by
    intro h0
    have h' := congrArg (fun m : Measure ℂ ↦ m univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h'
    exact (measure_ball_pos volume w₀ hη0).ne' h'
  have : (ae (volume.restrict (ball w₀ η))).NeBot := ae_neBot.2 hne
  obtain ⟨w, hwb, hw⟩ := ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae_restrict_of_subset hsub h)).exists
  have hwd : w ∈ disc := hsub hwb
  have hwn : ‖w‖ ≤ R + η := by
    have := norm_le_norm_add_norm_sub' w w₀
    rw [mem_ball_iff_norm] at hwb
    linarith
  calc μ (ball w₀ η) ≤ μ (ball w (lam * (1 - ‖w‖))) := by
        refine measure_mono fun x hx ↦ ?_
        rw [mem_ball_iff_norm] at hx hwb ⊢
        have h1 : ‖x - w‖ ≤ ‖x - w₀‖ + ‖w₀ - w‖ := norm_sub_le_norm_sub_add_norm_sub x w₀ w
        rw [norm_sub_rev w₀ w] at h1
        have h2 : (1 - R) / 2 ≤ 1 - ‖w‖ := by linarith
        have h3 : 2 * η ≤ lam * (1 - ‖w‖) := by
          calc 2 * η = c * ((1 - R) / 2) := by rw [hη]; ring
            _ ≤ lam * (1 - ‖w‖) := by
              apply mul_le_mul hcl h2 (by linarith) hlam.le
        linarith
    _ = localMaximal disc lam μ w := (localMaximal_disc_eq hlam μ hwd).symm
    _ < ∞ := hw

/-- If `μ*_λ < ∞` a.e. on `𝔻`, then `μ` is finite on compact subsets of `𝔻`. -/
theorem measure_lt_top_of_ae_localMaximal_lt_top {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℂ}
    (h : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := by
  intro K hK hKd
  obtain ⟨R, hR, hKR⟩ := exists_subset_closedBall_of_subset_disc hK.isClosed hKd
  have hη0 : 0 < min lam 1 * (1 - R) / 4 := by
    have : 0 < 1 - R := by linarith
    have : 0 < min lam 1 := lt_min hlam one_pos
    positivity
  obtain ⟨t, htK, htfin, hcov⟩ := finite_cover_balls_of_compact hK hη0
  refine (measure_mono hcov).trans_lt (measure_biUnion_lt_top htfin fun x hx ↦ ?_)
  exact measure_ball_lt_top_of_ae_localMaximal_lt_top hlam h hR
    (mem_closedBall_zero_iff.1 (hKR (htK hx)))

/-- If `μ*_λ^p` is integrable on `𝔻` (`p > 0`), then `μ*_λ < ∞` a.e. on `𝔻`. -/
theorem ae_localMaximal_lt_top {p lam : ℝ} (hp : 0 < p) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞ := by
  have h1 : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z ^ p < ∞ :=
    ae_lt_top ((measurable_localMaximal disc lam μ).pow_const p) hμ.ne
  filter_upwards [h1] with z hz
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 hz

/-- `μ*_λ ∈ L^p(𝔻)` (`p ≥ 1`) implies `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem lintegral_one_sub_sq_lt_top_of_localMaximal {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {μ : Measure ℂ} (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  have hp0 : 0 < p := by linarith
  have hμloc := measure_lt_top_of_ae_localMaximal_lt_top hlam (ae_localMaximal_lt_top hp0 hμ)
  have := sigmaFinite_restrict_disc hμloc
  set L := localMaximal disc lam μ
  have hL1 : ∫⁻ z in disc, L z < ∞ := by
    have h := rpow_setLIntegral_le hp (volume : Measure ℂ) disc
      (g := L) (measurable_localMaximal disc lam μ).aemeasurable.restrict
    have h2 : (∫⁻ z in disc, L z) ^ p < ∞ :=
      h.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith)
        measure_ball_lt_top.ne) hμ)
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).1 h2
  set l' : ℝ := min lam (1 / 2)
  have hl'0 : 0 < l' := lt_min hlam (by norm_num)
  have hl'1 : l' ≤ 1 / 2 := min_le_right _ _
  have hl'l : l' ≤ lam := min_le_left _ _
  set κ : ℝ := l' / (1 + l') with hκ
  have hκ0 : 0 < κ := by positivity
  set T : Set (ℂ × ℂ) := {q | ‖q.2 - q.1‖ < l' * (1 - ‖q.1‖)} with hT
  have hTm : MeasurableSet T := measurableSet_lt (by fun_prop) (by fun_prop)
  have hν : ∀ z ∈ disc, μ.restrict disc {ζ | (z, ζ) ∈ T} ≤ L z := by
    intro z hz
    have hsubset : {ζ | (z, ζ) ∈ T} = ball z (l' * (1 - ‖z‖)) := by
      ext ζ; simp [hT, dist_eq_norm]
    rw [hsubset]
    calc _ ≤ μ (ball z (l' * (1 - ‖z‖))) := Measure.restrict_le_self _
      _ = localMaximal disc l' μ z := (localMaximal_disc_eq hl'0 μ hz).symm
      _ ≤ L z := localMaximal_mono disc μ z hl'l
  have hlow : ∀ ζ ∈ disc, ENNReal.ofReal (Real.pi * (κ * (1 - ‖ζ‖)) ^ 2) ≤
      (volume.restrict disc) {z | (z, ζ) ∈ T} := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by linarith)]; linarith
    have hms : MeasurableSet {z | (z, ζ) ∈ T} := measurable_prodMk_right hTm
    rw [Measure.restrict_apply hms, ← OC.volume_ball_complex ζ
      (by have : 0 < 1 - ‖ζ‖ := by linarith
          positivity)]
    refine measure_mono fun z hz ↦ ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm] at hz
      change ‖ζ - z‖ < l' * (1 - ‖z‖)
      have h1 : ‖z‖ ≤ ‖ζ‖ + ‖z - ζ‖ := by have := norm_le_norm_add_norm_sub' z ζ; linarith
      have h2 : l' * (1 - κ) = κ := by rw [hκ]; field_simp; ring
      rw [norm_sub_rev]
      have h3 : l' * (1 - ‖z‖) > l' * ((1 - κ) * (1 - ‖ζ‖)) := by
        apply mul_lt_mul_of_pos_left _ hl'0
        nlinarith
      have h4 : l' * ((1 - κ) * (1 - ‖ζ‖)) = κ * (1 - ‖ζ‖) := by rw [← mul_assoc, h2]
      linarith
    · rw [mem_ball_iff_norm] at hz
      rw [mem_ball_zero_iff]
      have h1 : ‖z‖ ≤ ‖ζ‖ + ‖z - ζ‖ := by have := norm_le_norm_add_norm_sub' z ζ; linarith
      have : κ * (1 - ‖ζ‖) < 1 - ‖ζ‖ := by nlinarith
      linarith
  have hswap := Measure.prod_apply (μ := volume.restrict disc) (ν := μ.restrict disc) hTm
  have hswap' := Measure.prod_apply_symm (μ := volume.restrict disc) (ν := μ.restrict disc) hTm
  have hsw : ∫⁻ ζ in disc, (volume.restrict disc) {z | (z, ζ) ∈ T} ∂μ =
      ∫⁻ z in disc, (μ.restrict disc) {ζ | (z, ζ) ∈ T} := hswap'.symm.trans hswap
  have hpt : ∀ ζ ∈ disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal (4 / (Real.pi * κ ^ 2)) * (volume.restrict disc) {z | (z, ζ) ∈ T} := by
    intro ζ hζ
    refine le_trans ?_ (mul_le_mul_right (hlow ζ hζ) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    have : 4 / (Real.pi * κ ^ 2) * (Real.pi * (κ * (1 - ‖ζ‖)) ^ 2) = 4 * (1 - ‖ζ‖) ^ 2 := by
      field_simp
    rw [this]
    have h2 : (1 - ‖ζ‖ ^ 2) ^ 2 = (1 - ‖ζ‖) ^ 2 * (1 + ‖ζ‖) ^ 2 := by ring
    rw [h2]
    have : (1 + ‖ζ‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg ζ]
    nlinarith [sq_nonneg (1 - ‖ζ‖)]
  calc ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ
      ≤ ∫⁻ ζ in disc, ENNReal.ofReal (4 / (Real.pi * κ ^ 2)) *
          (volume.restrict disc) {z | (z, ζ) ∈ T} ∂μ :=
        setLIntegral_mono' measurableSet_ball hpt
    _ = ENNReal.ofReal (4 / (Real.pi * κ ^ 2)) *
          ∫⁻ ζ in disc, (volume.restrict disc) {z | (z, ζ) ∈ T} ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 / (Real.pi * κ ^ 2)) * ∫⁻ z in disc, L z := by
        rw [hsw]
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball hν)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL1

/-! ## §2 Geometry and the pointwise splitting of `K` -/

/-- If `|w − ζ| < ε (1 − |ζ|)`, `0 ≤ ε < 1`, then `|w − ζ| < ε/(1 − ε) · (1 − |w|)`
(this is `E_w ⊂ D(w, λ(1 − |w|))`, p. 583). -/
theorem norm_sub_lt_of_norm_sub_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {w ζ : ℂ}
    (h : ‖w - ζ‖ < ε * (1 - ‖ζ‖)) : ‖w - ζ‖ < ε / (1 - ε) * (1 - ‖w‖) := by
  have h1 : 1 - ‖ζ‖ ≤ 1 - ‖w‖ + ‖w - ζ‖ := by
    have := norm_sub_norm_le w ζ
    linarith
  have h2 : (0 : ℝ) < 1 - ε := by linarith
  rw [mul_comm, ← mul_div_assoc, lt_div_iff₀ h2]
  nlinarith

/-- If `|ζ − z| < ε (1 − |z|)`, `0 ≤ ε < 1`, then
`D(z, ε(1 − |z|)) ⊂ D(ζ, 2ε/(1 − ε) · (1 − |ζ|))`. -/
theorem ball_subset_ball_of_norm_sub_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z ζ : ℂ}
    (h : ‖ζ - z‖ < ε * (1 - ‖z‖)) :
    ball z (ε * (1 - ‖z‖)) ⊆ ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖)) := by
  intro ξ hξ
  rw [mem_ball_iff_norm] at hξ ⊢
  have h2 : (0 : ℝ) < 1 - ε := by linarith
  have h1 : 1 - ‖z‖ ≤ 1 - ‖ζ‖ + ‖ζ - z‖ := by
    have := norm_sub_norm_le ζ z
    linarith
  have h3 : (1 - ε) * (1 - ‖z‖) < 1 - ‖ζ‖ := by nlinarith
  have h4 : ‖ξ - ζ‖ < 2 * ε * (1 - ‖z‖) := by
    have : ‖ξ - ζ‖ ≤ ‖ξ - z‖ + ‖ζ - z‖ := by
      rw [← norm_neg (ζ - z), neg_sub]; exact norm_sub_le_norm_sub_add_norm_sub ξ z ζ
    linarith
  rw [mul_comm, ← mul_div_assoc, lt_div_iff₀ h2]
  nlinarith [h3, h4, hε0]

/-- **Sub-mean value property** of `w ↦ |1 − w̄ z|⁻² = |(1 − z̄ w)⁻¹|²` on a disc inside `𝔻`
(from `OC.norm_sq_le_lintegral_ball`). -/
theorem inv_normSq_le_setLIntegral {z ζ : ℂ} (hz : z ∈ disc) {R : ℝ} (hR : 0 < R)
    (hball : ball ζ R ⊆ disc) :
    ENNReal.ofReal (Real.pi * R ^ 2 * ‖1 - conj ζ * z‖⁻¹ ^ 2) ≤
      ∫⁻ w in ball ζ R, ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ (1 - conj z * w)⁻¹) (ball ζ R) := by
    refine DifferentiableOn.inv (by fun_prop) fun w hw ↦ ?_
    exact OC.one_sub_conj_mul_ne_zero_of_mem hz (hball hw)
  have := OC.norm_sq_le_lintegral_ball hR hdiff
  simp only [norm_inv, OC.mk_norm_one_sub_conj_mul_comm z] at this
  simpa [inv_pow] using this

/-- `|1 − ζ̄ z| ≤ 2 (1 − |z|) + |ζ − z|` for `|z| < 1`. -/
theorem norm_one_sub_conj_mul_le_aux {z : ℂ} (hz : ‖z‖ < 1) (ζ : ℂ) :
    ‖1 - conj ζ * z‖ ≤ 2 * (1 - ‖z‖) + ‖ζ - z‖ := by
  have h : 1 - conj ζ * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + conj (z - ζ) * z := by
    have : conj z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
    simp only [map_sub]
    push_cast
    linear_combination (-1 : ℂ) * this
  rw [h]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * (1 - ‖z‖) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg z])]
    nlinarith [norm_nonneg z]
  have h2 : ‖conj (z - ζ) * z‖ ≤ ‖ζ - z‖ := by
    rw [norm_mul, Complex.norm_conj, norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) hz.le
  linarith

/-- **The splitting of (5)** (p. 583): for `0 < ε ≤ 1/2` there is `C` with
`|K(z, ζ)| ≤ C (1_{D(z, ε(1−|z|))}(ζ) (1 + log (ε(1−|z|)/|ζ − z|)) + (1 − |ζ|²)²/|1 − ζ̄ z|²)`
on `𝔻 × 𝔻`. -/
theorem enorm_discKernel_le_split {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc, ∀ ζ ∈ disc,
      ‖discKernel z ζ‖ₑ ≤ ENNReal.ofReal C *
        ((ball z (ε * (1 - ‖z‖))).indicator
            (fun ζ ↦ ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖))) ζ +
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2)) := by
  set M : ℝ := 1 + 2 / ε with hM
  have h3ε : 1 ≤ 3 / ε := by rw [le_div_iff₀ hε0]; linarith
  set C : ℝ := max (16 / Real.pi * (1 + Real.log (3 / ε))) (4 / Real.pi * (1 + Real.log M))
    with hC
  have hlog3 : 0 ≤ Real.log (3 / ε) := Real.log_nonneg h3ε
  have hC1 : 16 / Real.pi * (1 + Real.log (3 / ε)) ≤ C := le_max_left _ _
  have hC2 : 4 / Real.pi * (1 + Real.log M) ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 16 / Real.pi * (1 + Real.log (3 / ε))).trans hC1
  refine ⟨C, hC0, fun z hz ζ hζ ↦ ?_⟩
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  set δ : ℝ := 1 - ‖z‖ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set D : ℝ := ‖1 - conj ζ * z‖
  have hD : 0 < D := OC.norm_one_sub_conj_mul_pos hζ hz
  set r : ℝ := ‖ζ - z‖
  have hDle : D ≤ 2 * δ + r := norm_one_sub_conj_mul_le_aux hz' ζ
  have hQ : (1 - ‖ζ‖ ^ 2) / D ≤ 2 := by
    rw [div_le_iff₀ hD]
    have h1 := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
    nlinarith [norm_nonneg z, norm_nonneg ζ]
  have hQ0 : 0 ≤ (1 - ‖ζ‖ ^ 2) / D := div_nonneg (by nlinarith [norm_nonneg ζ]) hD.le
  have hK : |discKernel z ζ| ≤ 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log (D / r)) :=
    abs_discKernel_le hz hζ
  rw [Real.eNorm_eq_ofReal_abs]
  by_cases hmem : ζ ∈ ball z (ε * δ)
  · rw [Set.indicator_of_mem hmem]
    refine le_trans ?_ (mul_le_mul_right le_self_add _)
    rw [← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal (hK.trans ?_)
    have hrε : r < ε * δ := by
      have := hmem
      rwa [mem_ball, dist_eq_norm] at this
    change _ ≤ C * (1 + Real.log (ε * δ / r))
    rcases eq_or_lt_of_le (show 0 ≤ r from norm_nonneg _) with h0 | hr0
    · rw [← h0, div_zero, Real.log_zero, add_zero, mul_one] at hK ⊢
      have : (4 / Real.pi) * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 ≤ 4 / Real.pi * 2 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQ 2) (by positivity)
      have h16 : 16 / Real.pi ≤ C := by
        refine le_trans ?_ hC1
        have : 16 / Real.pi * 1 ≤ 16 / Real.pi * (1 + Real.log (3 / ε)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h4 : 4 / Real.pi * 2 ^ 2 = 16 / Real.pi := by ring
      simp only [div_zero, Real.log_zero, add_zero, mul_one]
      linarith
    · have hD3 : D ≤ 3 * δ := by nlinarith
      have hεδ : 0 < ε * δ := mul_pos hε0 hδ0
      have hb0 : 0 ≤ Real.log (ε * δ / r) :=
        Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
      have hDr : D / r ≤ 3 / ε * (ε * δ / r) := by
        have : 3 / ε * (ε * δ / r) = 3 * δ / r := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_right hD3 hr0.le
      have hlog : Real.log (D / r) ≤ Real.log (3 / ε) + Real.log (ε * δ / r) := by
        rw [← Real.log_mul (by positivity) (div_pos hεδ hr0).ne']
        exact Real.log_le_log (div_pos hD hr0) hDr
      set a := Real.log (3 / ε)
      set b := Real.log (ε * δ / r)
      have hX : 1 + Real.log (D / r) ≤ (1 + a) * (1 + b) := by nlinarith
      have hQ2 : ((1 - ‖ζ‖ ^ 2) / D) ^ 2 ≤ 4 := by nlinarith
      have hfin : ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log (D / r)) ≤ 4 * ((1 + a) * (1 + b)) := by
        rcases le_total 0 (1 + Real.log (D / r)) with hX0 | hX0
        · exact mul_le_mul hQ2 hX hX0 (by norm_num)
        · nlinarith [sq_nonneg ((1 - ‖ζ‖ ^ 2) / D), mul_nonneg (by linarith : 0 ≤ 1 + a)
            (by linarith : 0 ≤ 1 + b)]
      calc 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log (D / r))
          = 4 / Real.pi * (((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log (D / r))) := by ring
        _ ≤ 4 / Real.pi * (4 * ((1 + a) * (1 + b))) := by gcongr
        _ = 16 / Real.pi * (1 + a) * (1 + b) := by ring
        _ ≤ C * (1 + b) := by gcongr
  · rw [Set.indicator_of_notMem hmem, zero_add, ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal (hK.trans ?_)
    have hrε : ε * δ ≤ r := by
      have := hmem
      rwa [mem_ball, dist_eq_norm, not_lt] at this
    have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hε0 hδ0) hrε
    have hDr : D / r ≤ M := by
      rw [div_le_iff₀ hr0, hM]
      have : 2 * δ ≤ 2 / ε * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε0]; nlinarith
      nlinarith
    have hlog : Real.log (D / r) ≤ Real.log M := Real.log_le_log (div_pos hD hr0) hDr
    rw [← div_pow]
    calc 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log (D / r))
        ≤ 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log M) := by gcongr
      _ = 4 / Real.pi * (1 + Real.log M) * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 := by ring
      _ ≤ C * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 := by gcongr

/-- Real-variable bound for the logarithmic singularity: for `0 < s < R`,
`s (1 + log (R/s))^p ≤ (1 + 2p)^p R`. -/
theorem mul_one_add_log_rpow_le {p : ℝ} (hp : 0 < p) {s R : ℝ} (hs : 0 < s) (hsR : s < R) :
    s * (1 + Real.log (R / s)) ^ p ≤ (1 + 2 * p) ^ p * R := by
  set t := R / s with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hs]; linarith
  have ht0 : 0 < t := by linarith
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have h1 : Real.log t ≤ t ^ (1 / (2 * p)) / (1 / (2 * p)) :=
    Real.log_le_rpow_div ht0.le (by positivity)
  have h2 : 1 ≤ t ^ (1 / (2 * p)) := Real.one_le_rpow ht1 (by positivity)
  have h3 : 1 + Real.log t ≤ (1 + 2 * p) * t ^ (1 / (2 * p)) := by
    rw [div_div_eq_mul_div, div_one] at h1
    nlinarith
  have h4 : (1 + Real.log t) ^ p ≤ (1 + 2 * p) ^ p * t ^ (1 / 2 : ℝ) := by
    calc (1 + Real.log t) ^ p ≤ ((1 + 2 * p) * t ^ (1 / (2 * p))) ^ p :=
          Real.rpow_le_rpow (by linarith) h3 hp.le
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht0.le]
          congr 2
          field_simp
  have h5 : t ^ (1 / 2 : ℝ) ≤ t := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨ht0.le, by nlinarith⟩
  calc s * (1 + Real.log t) ^ p ≤ s * ((1 + 2 * p) ^ p * t) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = (1 + 2 * p) ^ p * R := by rw [ht]; field_simp

/-- `∫_{D(a, R)} (1 + log (R/|z − a|))^p dA(z) ≤ 2π (1 + 2p)^p R²` (polar coordinates; for
`R ≤ 0` the disc is empty). -/
theorem setLIntegral_one_add_log_rpow_le {p : ℝ} (hp : 0 < p) (a : ℂ) (R : ℝ) :
    ∫⁻ z in ball a R, ENNReal.ofReal (1 + Real.log (R / ‖z - a‖)) ^ p ≤
      ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * R ^ 2) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have hF : Measurable fun s : ℝ ↦ ENNReal.ofReal (1 + Real.log (R / s)) ^ p := by
    fun_prop
  rw [OC.lintegral_ball_comp_norm_sub a R hF]
  have hbound : ∀ s ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal s * ENNReal.ofReal (1 + Real.log (R / s)) ^ p ≤
        ENNReal.ofReal ((1 + 2 * p) ^ p * R) := by
    intro s hs
    have hlog : 0 ≤ Real.log (R / s) :=
      Real.log_nonneg (by rw [le_div_iff₀ hs.1]; linarith [hs.2])
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) hp.le, ← ENNReal.ofReal_mul hs.1.le]
    exact ENNReal.ofReal_le_ofReal (mul_one_add_log_rpow_le hp hs.1 hs.2)
  calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioo (0 : ℝ) R,
        ENNReal.ofReal s * ENNReal.ofReal (1 + Real.log (R / s)) ^ p
      ≤ ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal ((1 + 2 * p) ^ p * R) :=
        mul_le_mul' le_rfl (setLIntegral_mono measurable_const hbound)
    _ = ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * R ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ## §3 The two terms -/

/-- **`u₂`, pointwise step**: for `z, ζ ∈ 𝔻` and `0 < ε < 1`,
`(1 − |ζ|²)²/|1 − ζ̄ z|² ≤ 4/(π ε²) ∫_{D(ζ, ε(1 − |ζ|))} |1 − w̄ z|⁻² dA(w)`. -/
theorem ofReal_div_le_setLIntegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z ζ : ℂ}
    (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ≤
      ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
        ∫⁻ w in ball ζ (ε * (1 - ‖ζ‖)), ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := by
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  have hR : 0 < ε * (1 - ‖ζ‖) := mul_pos hε0 (by linarith)
  have hball : ball ζ (ε * (1 - ‖ζ‖)) ⊆ disc := by
    intro w hw
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w ζ
    nlinarith [norm_sub_rev w ζ, norm_nonneg ζ]
  refine le_trans ?_ (mul_le_mul_right (inv_normSq_le_setLIntegral hz hR hball) _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD : 0 < ‖1 - conj ζ * z‖ := OC.norm_one_sub_conj_mul_pos hζ hz
  have h1 : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖ζ‖) ^ 2 := by
    have : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    have h2 : (1 - ‖ζ‖ ^ 2) ^ 2 = (1 - ‖ζ‖) ^ 2 * (1 + ‖ζ‖) ^ 2 := by ring
    rw [h2]
    have : (1 + ‖ζ‖) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (1 - ‖ζ‖)]
  have : 4 / (Real.pi * ε ^ 2) * (Real.pi * (ε * (1 - ‖ζ‖)) ^ 2 * ‖1 - conj ζ * z‖⁻¹ ^ 2) =
      4 * (1 - ‖ζ‖) ^ 2 / ‖1 - conj ζ * z‖ ^ 2 := by
    field_simp
  rw [this]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- **`μ(E_w) ≤ μ*_λ(w)`** (p. 583): for `w ∈ 𝔻`, `0 < ε < 1`, `ε/(1 − ε) ≤ λ`,
`μ{ζ ∈ 𝔻 : |w − ζ| < ε(1 − |ζ|)} ≤ μ*_λ(w)`. -/
theorem measure_Ew_le_localMaximal {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : ε / (1 - ε) ≤ lam) (μ : Measure ℂ) {w : ℂ} (hw : w ∈ disc) :
    μ.restrict disc {ζ | ‖w - ζ‖ < ε * (1 - ‖ζ‖)} ≤ localMaximal disc lam μ w := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have h1 : (0 : ℝ) < 1 - ε := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le (div_pos hε0 h1) hlam
  rw [localMaximal_disc_eq hlam0 μ hw]
  refine (Measure.restrict_le_self _).trans (measure_mono fun ζ hζ ↦ ?_)
  have h2 := norm_sub_lt_of_norm_sub_lt hε0.le hε1 (ζ := ζ) (w := w) hζ
  rw [mem_ball_iff_norm, norm_sub_rev]
  exact h2.trans_le (mul_le_mul_of_nonneg_right hlam (by linarith))

/-- **`u₁`, inner integral** (step 3 of `lintegral_u1_le`): for any `ζ`, `0 < ε ≤ 1/16`,
`∫_{z ∈ 𝔻, |ζ − z| < ε(1 − |z|)} μ(D(z, ε(1 − |z|)))^{p−1} (1 + log(ε(1 − |z|)/|ζ − z|))^p dA(z)
  ≤ μ(D(ζ, ε₂(1 − |ζ|)))^{p−1} · 2π(1 + 2p)^p ε′² (1 − |ζ|)²`,
with `ε′ = ε/(1 − ε)`, `ε₂ = 2ε/(1 − ε)`. -/
theorem lintegral_inner_u1_le {p ε : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (μ : Measure ℂ) (ζ : ℂ) :
    ∫⁻ z in disc, {z | ‖ζ - z‖ < ε * (1 - ‖z‖)}.indicator
        (fun z ↦ μ (ball z (ε * (1 - ‖z‖))) ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p) z ≤
      μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ^ (p - 1) *
        ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * (ε / (1 - ε)) ^ 2 * (1 - ‖ζ‖) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hε1' : ε < 1 := by linarith
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  set R' : ℝ := ε / (1 - ε) * (1 - ‖ζ‖) with hR'
  set N₂ : ℝ≥0∞ := μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖)))
  have hpt : ∀ z, {z | ‖ζ - z‖ < ε * (1 - ‖z‖)}.indicator
        (fun z ↦ μ (ball z (ε * (1 - ‖z‖))) ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p) z ≤
      (ball ζ R').indicator (fun z ↦ N₂ ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (R' / ‖z - ζ‖)) ^ p) z := by
    intro z
    by_cases hz : z ∈ {z | ‖ζ - z‖ < ε * (1 - ‖z‖)}
    · have hz' : ‖ζ - z‖ < ε * (1 - ‖z‖) := hz
      have hzl : (1 - ε) * (1 - ‖z‖) < 1 - ‖ζ‖ := by
        have := norm_sub_norm_le ζ z
        nlinarith
      have hRz : ε * (1 - ‖z‖) ≤ R' := by
        rw [hR', div_mul_eq_mul_div, le_div_iff₀ h1ε]
        nlinarith [hzl]
      have hzb : z ∈ ball ζ R' := by
        rw [mem_ball_iff_norm, norm_sub_rev]
        exact hz'.trans_le hRz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzb]
      refine mul_le_mul' ?_ ?_
      · refine ENNReal.rpow_le_rpow (measure_mono ?_) (by linarith)
        exact ball_subset_ball_of_norm_sub_lt hε0.le hε1' hz'
      · refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp0.le
        rw [norm_sub_rev z ζ]
        rcases eq_or_lt_of_le (norm_nonneg (ζ - z)) with h0 | h0
        · rw [← h0]; simp
        · exact add_le_add le_rfl (Real.log_le_log (div_pos (by nlinarith) h0)
            (div_le_div_of_nonneg_right hRz h0.le))
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  calc ∫⁻ z in disc, {z | ‖ζ - z‖ < ε * (1 - ‖z‖)}.indicator
        (fun z ↦ μ (ball z (ε * (1 - ‖z‖))) ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p) z
      ≤ ∫⁻ z, (ball ζ R').indicator (fun z ↦ N₂ ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (R' / ‖z - ζ‖)) ^ p) z :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono hpt)
    _ = N₂ ^ (p - 1) * ∫⁻ z in ball ζ R', ENNReal.ofReal (1 + Real.log (R' / ‖z - ζ‖)) ^ p := by
        rw [lintegral_indicator measurableSet_ball, lintegral_const_mul]
        fun_prop
    _ ≤ N₂ ^ (p - 1) * ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * R' ^ 2) :=
        mul_le_mul' le_rfl (setLIntegral_one_add_log_rpow_le hp0 ζ R')
    _ = _ := by
        congr 2
        rw [hR']
        ring

/-- **`u₁`, second Tonelli step** (steps 4–5 of `lintegral_u1_le`, "repeat the same argument",
p. 580): for `0 < ε₂ < 1` with `2ε₂/(1 − ε₂) ≤ λ`,
`∫_𝔻 μ(D(ζ, ε₂(1 − |ζ|)))^{p−1} |D(ζ, ε₂(1 − |ζ|))| dμ(ζ) ≤ ∫_𝔻 (μ*_λ)^p dA`. -/
theorem lintegral_measure_ball_rpow_mul_volume_le {p ε₂ lam : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε₂)
    (hε1 : ε₂ < 1) (hlam : 2 * ε₂ / (1 - ε₂) ≤ lam) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ ζ in disc, μ (ball ζ (ε₂ * (1 - ‖ζ‖))) ^ (p - 1) * volume (ball ζ (ε₂ * (1 - ‖ζ‖))) ∂μ ≤
      ∫⁻ w in disc, localMaximal disc lam μ w ^ p := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have := sigmaFinite_restrict_disc hμ
  set g : ℂ → ℝ≥0∞ := fun ζ ↦ localMaximal disc ε₂ μ ζ ^ (p - 1) with hg
  have hgm : Measurable g := (measurable_localMaximal disc ε₂ μ).pow_const _
  set U : Set (ℂ × ℂ) := {q | ‖q.1 - q.2‖ < ε₂ * (1 - ‖q.2‖)} with hU
  have hUm : MeasurableSet U := measurableSet_lt (by fun_prop) (by fun_prop)
  have hε2lam : ε₂ / (1 - ε₂) ≤ lam := by
    have h1 : (0 : ℝ) < 1 - ε₂ := by linarith
    refine le_trans ?_ hlam
    exact div_le_div_of_nonneg_right (by linarith) h1.le
  have hF : Measurable fun q : ℂ × ℂ ↦ U.indicator (fun q ↦ g q.2) (q.2, q.1) :=
    ((hgm.comp measurable_snd).indicator hUm).comp measurable_swap
  have hstep1 : ∀ ζ ∈ disc, μ (ball ζ (ε₂ * (1 - ‖ζ‖))) ^ (p - 1) *
      volume (ball ζ (ε₂ * (1 - ‖ζ‖))) = ∫⁻ w in disc, U.indicator (fun q ↦ g q.2) (w, ζ) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    have hset : {w | (w, ζ) ∈ U} = ball ζ (ε₂ * (1 - ‖ζ‖)) := by
      ext w; simp [hU, dist_eq_norm]
    have hsub : ball ζ (ε₂ * (1 - ‖ζ‖)) ⊆ disc := by
      intro w hw
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' w ζ
      nlinarith [norm_nonneg ζ]
    have hind : ∀ w, U.indicator (fun q ↦ g q.2) (w, ζ) =
        (ball ζ (ε₂ * (1 - ‖ζ‖))).indicator (fun _ ↦ g ζ) w := by
      intro w
      by_cases hw : w ∈ ball ζ (ε₂ * (1 - ‖ζ‖))
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem]
        rw [← hset] at hw; exact hw
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem]
        rw [← hset] at hw; exact hw
    simp only [hind]
    rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.2 hsub]
    simp only [hg]
    rw [localMaximal_disc_eq hε0 μ hζ]
  calc ∫⁻ ζ in disc, μ (ball ζ (ε₂ * (1 - ‖ζ‖))) ^ (p - 1) *
          volume (ball ζ (ε₂ * (1 - ‖ζ‖))) ∂μ
      = ∫⁻ ζ in disc, (∫⁻ w in disc, U.indicator (fun q ↦ g q.2) (w, ζ)) ∂μ :=
        setLIntegral_congr_fun measurableSet_ball hstep1
    _ = ∫⁻ w in disc, (∫⁻ ζ in disc, U.indicator (fun q ↦ g q.2) (w, ζ) ∂μ) :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ w in disc, localMaximal disc lam μ w ^ p := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        have hfib : MeasurableSet {ζ | (w, ζ) ∈ U} := measurable_prodMk_left hUm
        calc ∫⁻ ζ in disc, U.indicator (fun q ↦ g q.2) (w, ζ) ∂μ
            ≤ ∫⁻ ζ in disc, {ζ | (w, ζ) ∈ U}.indicator
                (fun _ ↦ localMaximal disc lam μ w ^ (p - 1)) ζ ∂μ := by
              refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
              by_cases hmem : (w, ζ) ∈ U
              · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show ζ ∈ {ζ | (w, ζ) ∈ U}
                  from hmem)]
                refine ENNReal.rpow_le_rpow ?_ hp0
                have hh : ‖w - ζ‖ < ε₂ * (1 - ‖ζ‖) := hmem
                have hsub := ball_subset_ball_of_norm_sub_lt hε0.le hε1 hh
                calc localMaximal disc ε₂ μ ζ = μ (ball ζ (ε₂ * (1 - ‖ζ‖))) :=
                      localMaximal_disc_eq hε0 μ hζ
                  _ ≤ μ (ball w (lam * (1 - ‖w‖))) := by
                      refine measure_mono (hsub.trans (ball_subset_ball ?_))
                      refine mul_le_mul_of_nonneg_right hlam ?_
                      have : ‖w‖ < 1 := by simpa using hw
                      linarith
                  _ = localMaximal disc lam μ w := (localMaximal_disc_eq (by
                      have : 0 < 2 * ε₂ / (1 - ε₂) := div_pos (by linarith) (by linarith)
                      linarith) μ hw).symm
              · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show ζ ∉ {ζ | (w, ζ) ∈ U}
                  from hmem)]
        _ = localMaximal disc lam μ w ^ (p - 1) * (μ.restrict disc) {ζ | (w, ζ) ∈ U} := by
              rw [lintegral_indicator_const hfib]
        _ ≤ localMaximal disc lam μ w ^ (p - 1) * localMaximal disc lam μ w :=
              mul_le_mul' le_rfl (measure_Ew_le_localMaximal hε0 hε1 hε2lam μ hw)
        _ = localMaximal disc lam μ w ^ p := by
              conv_rhs => rw [show p = (p - 1) + 1 by ring]
              rw [ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one, ENNReal.rpow_one]

/-- **`u₂`, pointwise in `z`** (steps 1–3 of `lintegral_u2_le`). -/
theorem lintegral_u2_pointwise {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : ε / (1 - ε) ≤ lam) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {z : ℂ} (hz : z ∈ disc) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
        ∫⁻ w in disc, ENNReal.ofReal (‖1 - z * conj w‖⁻¹ ^ 2) * localMaximal disc lam μ w := by
  have := sigmaFinite_restrict_disc hμ
  set U : Set (ℂ × ℂ) := {q | ‖q.1 - q.2‖ < ε * (1 - ‖q.2‖)} with hU
  have hUm : MeasurableSet U := measurableSet_lt (by fun_prop) (by fun_prop)
  have hkm : Measurable fun w : ℂ ↦ ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := by fun_prop
  have hF : Measurable fun q : ℂ × ℂ ↦
      U.indicator (fun q ↦ ENNReal.ofReal (‖1 - conj q.1 * z‖⁻¹ ^ 2)) (q.2, q.1) :=
    ((hkm.comp measurable_fst).indicator hUm).comp measurable_swap
  have hstep1 : ∀ ζ ∈ disc,
      ∫⁻ w in ball ζ (ε * (1 - ‖ζ‖)), ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) =
      ∫⁻ w in disc, U.indicator (fun q ↦ ENNReal.ofReal (‖1 - conj q.1 * z‖⁻¹ ^ 2)) (w, ζ) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    have hset : {w | (w, ζ) ∈ U} = ball ζ (ε * (1 - ‖ζ‖)) := by
      ext w; simp [hU, dist_eq_norm]
    have hsub : ball ζ (ε * (1 - ‖ζ‖)) ⊆ disc := by
      intro w hw
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' w ζ
      nlinarith [norm_nonneg ζ]
    have hind : ∀ w, U.indicator (fun q ↦ ENNReal.ofReal (‖1 - conj q.1 * z‖⁻¹ ^ 2)) (w, ζ) =
        (ball ζ (ε * (1 - ‖ζ‖))).indicator (fun w ↦ ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2)) w := by
      intro w
      by_cases hw : w ∈ ball ζ (ε * (1 - ‖ζ‖))
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem]
        rw [← hset] at hw; exact hw
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem]
        rw [← hset] at hw; exact hw
    simp only [hind]
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 hsub]
  have hμm : ∀ w ∈ disc, μ.restrict disc {ζ | (w, ζ) ∈ U} ≤ localMaximal disc lam μ w :=
    fun w hw ↦ measure_Ew_le_localMaximal hε0 hε1 hlam μ hw
  calc ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ
      ≤ ∫⁻ ζ in disc, ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
          (∫⁻ w in ball ζ (ε * (1 - ‖ζ‖)), ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2)) ∂μ :=
        setLIntegral_mono' measurableSet_ball fun ζ hζ ↦
          ofReal_div_le_setLIntegral hε0 hε1 hz hζ
    _ = ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
          ∫⁻ ζ in disc, (∫⁻ w in disc,
            U.indicator (fun q ↦ ENNReal.ofReal (‖1 - conj q.1 * z‖⁻¹ ^ 2)) (w, ζ)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact setLIntegral_congr_fun measurableSet_ball hstep1
    _ = ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
          ∫⁻ w in disc, (∫⁻ ζ in disc,
            U.indicator (fun q ↦ ENNReal.ofReal (‖1 - conj q.1 * z‖⁻¹ ^ 2)) (w, ζ) ∂μ) := by
        rw [lintegral_lintegral_swap hF.aemeasurable]
    _ ≤ ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
          ∫⁻ w in disc, ENNReal.ofReal (‖1 - z * conj w‖⁻¹ ^ 2) * localMaximal disc lam μ w := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_)
        have hfib : MeasurableSet {ζ | (w, ζ) ∈ U} := measurable_prodMk_left hUm
        have hind : ∀ ζ, U.indicator (fun q ↦ ENNReal.ofReal (‖1 - conj q.1 * z‖⁻¹ ^ 2)) (w, ζ) =
            {ζ | (w, ζ) ∈ U}.indicator (fun _ ↦ ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2)) ζ := by
          intro ζ
          by_cases h : (w, ζ) ∈ U
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ζ ∈ {ζ | (w, ζ) ∈ U} from h)]
          · rw [Set.indicator_of_notMem h,
              Set.indicator_of_notMem (show ζ ∉ {ζ | (w, ζ) ∈ U} from h)]
        simp only [hind]
        rw [lintegral_indicator_const hfib, mul_comm z (conj w)]
        exact mul_le_mul' le_rfl (hμm w hw)

/-- **The term `u₂`** (p. 583): sub-mean value, `E_w ⊂ D(w, λ(1 − |w|))`, Lemma 4.1. -/
theorem lintegral_u2_le {p lam : ℝ} (hp : 1 < p) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in disc,
          (∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  obtain ⟨C₁, hC₁, hL⟩ := lemma4_1 hp
  have hp0 : 0 < p := by linarith
  set ε : ℝ := lam / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε < 1 := by rw [hε]; linarith
  have hεl : ε / (1 - ε) ≤ lam := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨(4 / (Real.pi * ε ^ 2)) ^ p * C₁, by positivity, fun μ hμ ↦ ?_⟩
  have hLm : AEMeasurable (localMaximal disc lam μ) (volume.restrict disc) :=
    (measurable_localMaximal disc lam μ).aemeasurable
  calc ∫⁻ z in disc, (∫⁻ ζ in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) ^ p
      ≤ ∫⁻ z in disc, (ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
          ∫⁻ w in disc, ENNReal.ofReal (‖1 - z * conj w‖⁻¹ ^ 2) *
            localMaximal disc lam μ w) ^ p := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        exact ENNReal.rpow_le_rpow (lintegral_u2_pointwise hε0 hε1 hεl hμ hz) hp0.le
    _ = ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) ^ p * ∫⁻ z in disc,
          (∫⁻ w in disc, ENNReal.ofReal (‖1 - z * conj w‖⁻¹ ^ 2) *
            localMaximal disc lam μ w) ^ p := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le
          ENNReal.ofReal_ne_top)]
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    _ ≤ ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) ^ p *
          (ENNReal.ofReal C₁ * ∫⁻ z in disc, localMaximal disc lam μ z ^ p) :=
        mul_le_mul' le_rfl (hL _ hLm)
    _ = ENNReal.ofReal ((4 / (Real.pi * ε ^ 2)) ^ p * C₁) *
          ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
          hp0.le, mul_assoc]

/-- The disc `ball z (ε (1 − |z|))` lies in `𝔻` for `z ∈ 𝔻`, `0 ≤ ε ≤ 1`. -/
theorem ball_subset_disc {ε : ℝ} (hε1 : ε ≤ 1) {z : ℂ} (hz : z ∈ disc) :
    ball z (ε * (1 - ‖z‖)) ⊆ disc := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  intro w hw
  rw [mem_ball_iff_norm] at hw
  rw [mem_ball_zero_iff]
  have := norm_le_norm_add_norm_sub' w z
  nlinarith [norm_nonneg z]

/-- **The term `u₁`, with a general `ε`.** -/
theorem lintegral_u1_aux {p ε lam : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hlam : 2 * (2 * ε / (1 - ε)) / (1 - 2 * ε / (1 - ε)) ≤ lam) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in disc, (∫⁻ ζ in ball z (ε * (1 - ‖z‖)),
        ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p ≤
      ENNReal.ofReal ((1 + 2 * p) ^ p / 2) * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  have := sigmaFinite_restrict_disc hμ
  have hε1' : ε < 1 := by linarith
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  set Nm : ℂ → ℝ≥0∞ := localMaximal disc ε μ with hNm
  set V : Set (ℂ × ℂ) := {q | ‖q.2 - q.1‖ < ε * (1 - ‖q.1‖)} with hV
  have hVm : MeasurableSet V := measurableSet_lt (by fun_prop) (by fun_prop)
  set Gq : ℂ × ℂ → ℝ≥0∞ := fun q ↦ Nm q.1 ^ (p - 1) *
    ENNReal.ofReal (1 + Real.log (ε * (1 - ‖q.1‖) / ‖q.2 - q.1‖)) ^ p with hGq
  have hGm : Measurable Gq := by
    refine (((measurable_localMaximal disc ε μ).comp measurable_fst).pow_const _).mul ?_
    fun_prop
  have hfib : ∀ z, {ζ | (z, ζ) ∈ V} = ball z (ε * (1 - ‖z‖)) := by
    intro z; ext ζ; simp [hV, dist_eq_norm]
  have hstep : ∀ z ∈ disc, (μ (ball z (ε * (1 - ‖z‖)))) ^ (p - 1) *
      ∫⁻ ζ in ball z (ε * (1 - ‖z‖)),
        ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p ∂μ =
      ∫⁻ ζ in disc, V.indicator Gq (z, ζ) ∂μ := by
    intro z hz
    have hsub := ball_subset_disc hε1'.le hz
    have hind : ∀ ζ, V.indicator Gq (z, ζ) = (ball z (ε * (1 - ‖z‖))).indicator
        (fun ζ ↦ Nm z ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p) ζ := by
      intro ζ
      by_cases h : ζ ∈ ball z (ε * (1 - ‖z‖))
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (z, ζ) ∈ V by
          rw [← hfib z] at h; exact h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (z, ζ) ∉ V by
          rw [← hfib z] at h; exact h)]
    simp only [hind]
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 hsub, lintegral_const_mul _ (by fun_prop), hNm,
      localMaximal_disc_eq hε0 μ hz]
  have hinner : ∀ ζ ∈ disc, ∫⁻ z in disc, V.indicator Gq (z, ζ) ≤
      μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ^ (p - 1) *
        ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * (ε / (1 - ε)) ^ 2 * (1 - ‖ζ‖) ^ 2) := by
    intro ζ _
    refine le_trans (le_of_eq ?_) (lintegral_inner_u1_le hp hε0 hε1 μ ζ)
    refine lintegral_congr fun z ↦ ?_
    by_cases h : ‖ζ - z‖ < ε * (1 - ‖z‖)
    · have hzd : z ∈ disc := by
        rw [mem_ball_zero_iff]
        have := norm_nonneg (ζ - z)
        nlinarith
      rw [Set.indicator_of_mem (show (z, ζ) ∈ V from h),
        Set.indicator_of_mem (show z ∈ {z | ‖ζ - z‖ < ε * (1 - ‖z‖)} from h)]
      simp only [hGq, hNm]
      rw [localMaximal_disc_eq hε0 μ hzd, norm_sub_rev ζ z]
    · rw [Set.indicator_of_notMem (show (z, ζ) ∉ V from h),
        Set.indicator_of_notMem (show z ∉ {z | ‖ζ - z‖ < ε * (1 - ‖z‖)} from h)]
  have hε₂ : 2 * ε / (1 - ε) < 1 := by
    rw [div_lt_one h1ε]; linarith
  have hε₂0 : 0 < 2 * ε / (1 - ε) := by positivity
  calc ∫⁻ z in disc, (∫⁻ ζ in ball z (ε * (1 - ‖z‖)),
        ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p
      ≤ ∫⁻ z in disc, (μ (ball z (ε * (1 - ‖z‖)))) ^ (p - 1) *
          ∫⁻ ζ in ball z (ε * (1 - ‖z‖)),
            ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p ∂μ :=
        setLIntegral_mono' measurableSet_ball fun z _ ↦
          rpow_setLIntegral_le hp μ _ (by fun_prop)
    _ = ∫⁻ z in disc, ∫⁻ ζ in disc, V.indicator Gq (z, ζ) ∂μ :=
        setLIntegral_congr_fun measurableSet_ball hstep
    _ = ∫⁻ ζ in disc, (∫⁻ z in disc, V.indicator Gq (z, ζ)) ∂μ :=
        lintegral_lintegral_swap (hGm.indicator hVm).aemeasurable
    _ ≤ ∫⁻ ζ in disc, ENNReal.ofReal ((1 + 2 * p) ^ p / 2) *
          (μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ^ (p - 1) *
            volume (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖)))) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ (hinner ζ hζ).trans (le_of_eq ?_)
        have hζ' : ‖ζ‖ < 1 := by simpa using hζ
        rw [OC.volume_ball_complex ζ (by have : 0 < 1 - ‖ζ‖ := by linarith
                                         positivity),
          mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ = ENNReal.ofReal ((1 + 2 * p) ^ p / 2) * ∫⁻ ζ in disc,
          μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ^ (p - 1) *
            volume (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl
        (lintegral_measure_ball_rpow_mul_volume_le hp hε₂0 hε₂ hlam hμ)

/-- **The term `u₁`** (p. 583, "estimated as `Ψ` was in Section 3.5"): Hölder, Fubini and
`setLIntegral_one_add_log_rpow_le`, with `ε = λ/8`. -/
theorem lintegral_u1_le {p lam : ℝ} (hp : 1 ≤ p) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in disc,
          (∫⁻ ζ in ball z (lam / 8 * (1 - ‖z‖)),
              ENNReal.ofReal (1 + Real.log (lam / 8 * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  refine ⟨(1 + 2 * p) ^ p / 2, by positivity, fun μ hμ ↦ ?_⟩
  refine lintegral_u1_aux hp (by positivity) ?_ ?_ hμ
  · linarith
  · set ε : ℝ := lam / 8 with hε
    have h1 : 2 * ε / (1 - ε) ≤ 4 * lam / 15 := by
      rw [div_le_iff₀ (by linarith)]; rw [hε]; nlinarith
    have h2 : (0 : ℝ) < 1 - 2 * ε / (1 - ε) := by linarith
    rw [div_le_iff₀ h2]
    nlinarith

/-- **Theorem 4.2, absolute form**: `∫_𝔻 |K(z, ζ)| dμ(ζ) ∈ L^p(𝔻)`. -/
theorem theorem4_2_abs {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∫⁻ z in disc, (∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ) ^ p < ∞ := by
  have hp0 : 0 < p := by linarith
  have hμloc := measure_lt_top_of_ae_localMaximal_lt_top hlam (ae_localMaximal_lt_top hp0 hμ)
  have := sigmaFinite_restrict_disc hμloc
  obtain ⟨l, hl⟩ : ∃ l, l = min lam (1 / 2) := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ lt_min hlam (by norm_num)
  have hl1 : l ≤ 1 / 2 := hl ▸ min_le_right _ _
  have hll : l ≤ lam := hl ▸ min_le_left _ _
  obtain ⟨C₀, -, hsplit⟩ := enorm_discKernel_le_split (ε := l / 8) (by positivity)
    (by linarith)
  obtain ⟨C₁, -, h1⟩ := lintegral_u1_le hp.le hl0 hl1
  obtain ⟨C₂, -, h2⟩ := lintegral_u2_le hp hl0 hl1
  have hmono : ∫⁻ z in disc, localMaximal disc l μ z ^ p ≤
      ∫⁻ z in disc, localMaximal disc lam μ z ^ p :=
    setLIntegral_mono' measurableSet_ball fun z _ ↦
      ENNReal.rpow_le_rpow (localMaximal_mono disc μ z hll) hp0.le
  have hu2m : Measurable fun z : ℂ ↦
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ := by
    have : Measurable fun q : ℂ × ℂ ↦
        ENNReal.ofReal ((1 - ‖q.2‖ ^ 2) ^ 2 / ‖1 - conj q.2 * q.1‖ ^ 2) := by fun_prop
    exact this.lintegral_prod_right' (ν := μ.restrict disc)
  have hpt : ∀ z ∈ disc, ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ ≤ ENNReal.ofReal C₀ *
      ((∫⁻ ζ in ball z (l / 8 * (1 - ‖z‖)),
          ENNReal.ofReal (1 + Real.log (l / 8 * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) +
        ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) := by
    intro z hz
    have hmeas : Measurable ((ball z (l / 8 * (1 - ‖z‖))).indicator (fun ζ ↦
        ENNReal.ofReal (1 + Real.log (l / 8 * (1 - ‖z‖) / ‖ζ - z‖)))) :=
      Measurable.indicator (by fun_prop) measurableSet_ball
    calc ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ
        ≤ ∫⁻ ζ in disc, ENNReal.ofReal C₀ * ((ball z (l / 8 * (1 - ‖z‖))).indicator (fun ζ ↦
              ENNReal.ofReal (1 + Real.log (l / 8 * (1 - ‖z‖) / ‖ζ - z‖))) ζ +
            ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2)) ∂μ :=
          setLIntegral_mono' measurableSet_ball (hsplit z hz)
      _ = ENNReal.ofReal C₀ * ((∫⁻ ζ in disc, (ball z (l / 8 * (1 - ‖z‖))).indicator (fun ζ ↦
              ENNReal.ofReal (1 + Real.log (l / 8 * (1 - ‖z‖) / ‖ζ - z‖))) ζ ∂μ) +
            ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas]
      _ = _ := by
          rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
            inter_eq_left.2 (ball_subset_disc (by linarith) hz)]
  have hu1 := h1 μ hμloc
  have hu2 := h2 μ hμloc
  have hfin : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞ := hμ
  calc ∫⁻ z in disc, (∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ) ^ p
      ≤ ∫⁻ z in disc, (ENNReal.ofReal C₀ ^ p * 2 ^ (p - 1)) *
          ((∫⁻ ζ in ball z (l / 8 * (1 - ‖z‖)),
              ENNReal.ofReal (1 + Real.log (l / 8 * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p +
            (∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) ^ p) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        refine (ENNReal.rpow_le_rpow (hpt z hz) hp0.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
        exact mul_le_mul' le_rfl (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le)
    _ = (ENNReal.ofReal C₀ ^ p * 2 ^ (p - 1)) *
          ((∫⁻ z in disc, (∫⁻ ζ in ball z (l / 8 * (1 - ‖z‖)),
              ENNReal.ofReal (1 + Real.log (l / 8 * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p) +
            ∫⁻ z in disc, (∫⁻ ζ in disc,
              ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
          ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top)),
          lintegral_add_right' _ (hu2m.pow_const p).aemeasurable]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le
          ENNReal.ofReal_ne_top) (ENNReal.rpow_lt_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top)) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · exact hu1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmono.trans_lt hfin))
        · exact hu2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmono.trans_lt hfin))

end Disc

/-- **Theorem 4.2** (p. 583). Let `1 < p < ∞`, `λ > 0`, and `μ` a positive Borel measure with
`μ*_λ ∈ L^p(𝔻)`.  Then the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
`𝕂[μ] ∈ L^p(𝔻)`, and `Δ 𝕂[μ] = μ` on `𝔻`. -/
theorem theorem4_2 {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
      MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) ∧
        IsWeakLaplacian disc (discSolution μ) μ := by
  have hp0 : 0 < p := by linarith
  have hfin := Disc.lintegral_one_sub_sq_lt_top_of_localMaximal hp.le hlam hμ
  have hμloc := Disc.measure_lt_top_of_lintegral hfin
  have hsm := Disc.stronglyMeasurable_discSolution hμloc
  have habs := Disc.theorem4_2_abs hp hlam hμ
  have hlt : eLpNorm (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
      ENNReal.ofReal_ne_top hsm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_of_le_of_lt ?_ habs).ne
    refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    exact eNorm_integral_le_lintegral_eNorm _
  exact ⟨Disc.ae_integrable_discKernel hfin,
    (memLp_iff_eLpNorm_of_ne_zero (by simpa using hp0)).2 hlt,
    Disc.isWeakLaplacian_discSolution hfin⟩

end BrOC
