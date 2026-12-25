/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter1.Toeplitz.Kernel
import TesiOrtegaCerda.Chapter1.Toeplitz.Carleson

/-!
# Theorem 4.1 of chapter 1

With `A(z) = ν(D(z, (1 - |z|)/2)) (1 - |z|)⁻²`, where `D` is a Euclidean disc, and
`dλ = (1 - |z|²)⁻² dm`, the following are proved:

* `A ∈ L^p(dm)` ⟺ weak solution of `(1 - |z|²)² Δu = ν` in `L^p` ⟺ `L^q` Carleson measure
  (`theorem4_1`), and for `p > 1` ⟺ `ν̃ ∈ L^p(dm)` (`theorem4_1_berezin`; the implication from
  `ν̃` holds also for `p = 1`, `theorem4_1_five_one`);
* `A ∈ L^p(dλ)` ⟺ `T_ν ∈ S_p` ⟺ `ν̃ ∈ L^p(dλ)` (`theorem4_1_schatten`).

`PseudoDisc.lean`: `A ∈ L^p(dm)` is equivalent to the condition of the thesis,
`ν(D_z)/|D_z| ∈ L^p(dm)` with the pseudo-hyperbolic discs `D_z = D_z(ε)`.

## Implementation notes

* CORRECTION. Item (4) of the thesis is equivalent to (1) and (5) with the invariant area `dλ`,
  not with `dm`: for `ν = dm` one has `T_ν = π · Id` (`theorem4_1_one_four_false`). The
  implications (4) ⇒ (1), (5) hold as printed.
* CORRECTION. (1) ⇒ (5) needs `p > 1` with `dm` (see `BrOC.theorem4_4_e_one_counterexample`).
* SIMPLIFICATION. `T_ν = π J* J`, with `J : A² → L²(ν)` the inclusion, so that `T_ν ∈ S_p` if
  and only if `J ∈ S_{2p}`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace Tesi.Toeplitz

open BrOC

/-! ### The invariant area -/

private theorem restrict_le_invArea : volume.restrict disc ≤ invArea := by
  conv_lhs => rw [← withDensity_one (μ := volume.restrict disc)]
  refine withDensity_mono (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  refine ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 ?_)
  exact pow_le_one₀ (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z])

private theorem ae_invArea_mem : ∀ᵐ z ∂invArea, z ∈ disc :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

private theorem lintegral_invArea (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂invArea =
      ∫⁻ z in disc, (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹ * g z := by
  rw [invArea, lintegral_withDensity_eq_lintegral_mul_non_measurable]
  · rfl
  · exact (by fun_prop : Measurable fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2).ennreal_ofReal.inv
  · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (pow_pos this 2))

/-! ### (1) ⇒ (4) -/

/-- Jensen's inequality for a probability measure. -/
private theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ p ≤ ∫⁻ x, g x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq := Real.HolderConjugate.conjExponent hp1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg (aemeasurable_const (b := 1))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, measure_univ] at h
  have h' := ENNReal.rpow_le_rpow h (zero_le_one.trans hp)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one] at h'

private theorem eNorm_value_sq_le {f : BergmanDisc} (hf : ‖f‖ ≤ 1) {z : ℂ} (hz : z ∈ disc) :
    ‖value f z‖ₑ ^ 2 ≤
      ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹ := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : ‖value f z‖ ≤ ‖kz z‖ := by
    rw [← inner_kz f hz]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_kz_sq hz, mul_inv] at h2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_inv_of_pos (pow_pos h0 2),
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal h2

private theorem lintegral_sq_le_ratio {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) (f : BergmanDisc) :
    ∫⁻ w in disc, ‖value f w‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (16 / Real.pi) *
      ∫⁻ z in disc, ‖value f z‖ₑ ^ 2 * Disc.bergmanRatio ν (1 / 2) z := by
  have h := Disc.lintegral_enorm_le_bergmanRatio (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ hν
    ((differentiableOn_value f).fun_pow 2)
  simp only [eNorm_pow] at h
  convert h using 3
  field_simp
  ring

/-- The basic estimate: `(∫ |f|² dν)^p ≤ C ∫ |f|² A^p dm` for `‖f‖ = 1`. -/
private theorem rpow_lintegral_sq_le {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {f : BergmanDisc} (hf : ‖f‖ = 1) :
    (∫⁻ w in disc, ‖value f w‖ₑ ^ 2 ∂ν) ^ p ≤ ENNReal.ofReal (16 / Real.pi) ^ p *
      ∫⁻ z in disc, ‖value f z‖ₑ ^ 2 * Disc.bergmanRatio ν (1 / 2) z ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hm : AEMeasurable (fun z ↦ ‖value f z‖ₑ ^ 2) (volume.restrict disc) :=
    ((memLp_value f).aestronglyMeasurable.eNorm).pow_const 2
  have hA := Disc.aemeasurable_bergmanRatio (lam := 1 / 2) (by norm_num) ν
  set μ := (volume.restrict disc).withDensity fun z ↦ ‖value f z‖ₑ ^ 2 with hμ
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_enorm_value_sq, hf]
    simp⟩
  have hac : μ ≪ volume.restrict disc := withDensity_absolutelyContinuous _ _
  have key (g : ℂ → ℝ≥0∞) (hg : AEMeasurable g (volume.restrict disc)) :
      ∫⁻ z, g z ∂μ = ∫⁻ z in disc, ‖value f z‖ₑ ^ 2 * g z := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hm hg]
    rfl
  have h := rpow_lintegral_le hp (hA.mono_ac hac)
  rw [key _ hA, key _ (hA.pow_const p)] at h
  refine (ENNReal.rpow_le_rpow (lintegral_sq_le_ratio hν f) hp0).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
  exact mul_le_mul_right h _

/-- The sum of the basic estimate over an orthonormal family. -/
private theorem sum_lintegral_sq_rpow_le {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {p : ℝ} (hp : 1 ≤ p) {ι : Type*}
    {b : ι → BergmanDisc} (hb : Orthonormal ℂ b) (s : Finset ι) :
    ∑ i ∈ s, (∫⁻ w in disc, ‖value (b i) w‖ₑ ^ 2 ∂ν) ^ p ≤
      ENNReal.ofReal (16 / Real.pi) ^ p * (ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ z, Disc.bergmanRatio ν (1 / 2) z ^ p ∂invArea) := by
  have hA := Disc.aemeasurable_bergmanRatio (lam := 1 / 2) (by norm_num) ν
  have hm (i : ι) : AEMeasurable (fun z ↦ ‖value (b i) z‖ₑ ^ 2 *
      Disc.bergmanRatio ν (1 / 2) z ^ p) (volume.restrict disc) :=
    (((memLp_value (b i)).aestronglyMeasurable.eNorm).pow_const 2).mul (hA.pow_const p)
  refine (Finset.sum_le_sum fun i _ ↦ rpow_lintegral_sq_le hν hp (hb.1 i)).trans ?_
  rw [← Finset.mul_sum, ← lintegral_finsetSum' _ fun i _ ↦ hm i, lintegral_invArea,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_) _
  rw [← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 := hb.sum_inner_products_le (kz z) (s := s)
  have h2 (i : ι) : ‖⟪b i, kz z⟫_ℂ‖ = ‖value (b i) z‖ := by
    rw [← inner_conj_symm, Complex.norm_conj, inner_kz _ hz]
  simp only [h2, norm_kz_sq hz, mul_inv] at h1
  have h3 (i : ι) : ‖value (b i) z‖ₑ ^ 2 = ENNReal.ofReal (‖value (b i) z‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [h3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _,
    ← ENNReal.ofReal_inv_of_pos (pow_pos h0 2),
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal h1

/-- If `A ∈ L^p(dλ)`, then `A²(𝔻) ⊆ L²(ν)`. -/
private theorem memLp_value_of_ratio {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {p : ℝ} (hp : 1 ≤ p)
    (h : ∫⁻ z, Disc.bergmanRatio ν (1 / 2) z ^ p ∂invArea < ∞) (f : BergmanDisc) :
    MemLp (value f) 2 (ν.restrict disc) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsm (g : BergmanDisc) : AEStronglyMeasurable (value g) (ν.restrict disc) :=
    (differentiableOn_value g).continuousOn.aestronglyMeasurable measurableSet_ball
  have hunit (g : BergmanDisc) (hg : ‖g‖ = 1) : MemLp (value g) 2 (ν.restrict disc) := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hsm g)]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    have h1 := sum_lintegral_sq_rpow_le hν hp (ι := Unit) (b := fun _ ↦ g)
      ⟨fun _ ↦ hg, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩ Finset.univ
    rw [Fintype.sum_unique] at h1
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp0, top_le_iff] at h1
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne) h1
  rcases eq_or_ne f 0 with rfl | hf
  · refine MemLp.zero.ae_eq (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
    exact (value_zero hz).symm
  have h1 : ‖((‖f‖ : ℂ)⁻¹) • f‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hf)]
  refine ((hunit _ h1).const_mul (‖f‖ : ℂ)).ae_eq
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
  change (‖f‖ : ℂ) * value (((‖f‖ : ℂ)⁻¹) • f) z = value f z
  rw [value_smul _ _ hz, mul_inv_cancel_left₀]
  exact_mod_cast norm_ne_zero_iff.2 hf

private theorem memSchatten_smul_iff {p : ℝ} (hp : 0 < p) (S : BergmanDisc →L[ℂ] BergmanDisc) :
    MemSchatten p ((Real.pi : ℂ) • S) ↔ MemSchatten p S := by
  have h (x : BergmanDisc) : ‖((Real.pi : ℂ) • S) x‖ = Real.pi * ‖S x‖ := by
    rw [_root_.smul_apply, norm_smul, Complex.norm_of_nonneg Real.pi_pos.le]
  refine ⟨fun hS ↦ hS.of_norm_apply_le hp (C := Real.pi⁻¹) fun x ↦ le_of_eq ?_,
    fun hS ↦ hS.of_norm_apply_le hp (C := Real.pi) fun x ↦ (h x).le⟩
  rw [h, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- `T_ν ∈ S_p` if and only if `J ∈ S_{2p}`. -/
private theorem memSchatten_toeplitz_iff {ν : Measure ℂ} {p : ℝ} (hp : 0 < p)
    (h : ∀ f : BergmanDisc, MemLp (value f) 2 (ν.restrict disc)) :
    MemSchatten p ((Real.pi : ℂ) • ((incl h).adjoint ∘L incl h)) ↔
      MemSchatten (2 * p) (incl h) := by
  rw [memSchatten_smul_iff hp, ← memSchatten_adjoint_comp_self_iff (by positivity : 0 < 2 * p),
    mul_div_cancel_left₀ p two_ne_zero]

/-- **(1) ⇒ (4)** with the invariant area. -/
private theorem exists_memSchatten_of_ratio {ν : Measure ℂ} {p : ℝ} (hp : 1 ≤ p)
    (h : ∫⁻ z, Disc.bergmanRatio ν (1 / 2) z ^ p ∂invArea < ∞) :
    ∃ T, IsToeplitz ν T ∧ MemSchatten p T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞ :=
    Disc.measure_lt_top_of_bergmanRatio (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ hp0
      ((lintegral_mono' restrict_le_invArea le_rfl).trans_lt h)
  have hL := memLp_value_of_ratio hν hp h
  refine ⟨_, isToeplitz_iff.2 ⟨hL, rfl⟩, ?_⟩
  rw [memSchatten_toeplitz_iff hp0,
    memSchatten_iff_forall_hilbertBasis (by linarith : 2 ≤ 2 * p)]
  intro ι b
  set M : ℝ≥0∞ := ENNReal.ofReal (16 / Real.pi) ^ p * (ENNReal.ofReal Real.pi⁻¹ *
    ∫⁻ z, Disc.bergmanRatio ν (1 / 2) z ^ p ∂invArea)
  have hM : M ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne)
  refine summable_of_sum_le (c := M.toReal) (fun i ↦ by positivity) fun s ↦ ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hM,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    (sum_lintegral_sq_rpow_le hν hp b.orthonormal s)
  rw [← eNorm_incl_sq hL, ← ofReal_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  norm_num

/-! ### (4) ⇒ (5) -/

/-- The normalized kernel `k_z / ‖k_z‖`. -/
private def khat (z : ℂ) : BergmanDisc := ((‖kz z‖ : ℂ)⁻¹) • kz z

private theorem norm_khat {z : ℂ} (hz : z ∈ disc) : ‖khat z‖ = 1 := by
  rw [khat, norm_smul, norm_inv, Complex.norm_real, norm_norm,
    inv_mul_cancel₀ (norm_kz_pos hz).ne']

/-- `ν̃(z) = π ‖J k̂_z‖²`. -/
private theorem berezin_eq {ν : Measure ℂ}
    (h : ∀ f : BergmanDisc, MemLp (value f) 2 (ν.restrict disc)) {z : ℂ} (hz : z ∈ disc) :
    berezin ν z = ENNReal.ofReal Real.pi * ‖incl h (khat z)‖ₑ ^ 2 := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [eNorm_incl_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, berezin]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have h1 : ‖1 - w * conj z‖ = ‖1 - z * conj w‖ := by
    rw [← Complex.norm_conj]; simp [mul_comm]
  have h2 : ‖value (khat z) w‖ ^ 2 =
      (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) * (Real.pi⁻¹ * (‖1 - z * conj w‖ ^ 2)⁻¹) ^ 2 := by
    rw [khat, value_smul _ _ hw, value_kz hz hw, norm_mul, mul_pow, norm_inv, inv_pow,
      Complex.norm_real, norm_norm, norm_kz_sq hz, inv_inv, kerFn, norm_mul, norm_inv,
      norm_inv, norm_pow, Complex.norm_of_nonneg Real.pi_pos.le, h1]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul Real.pi_pos.le, h2]
  congr 1
  have := Real.pi_ne_zero
  field_simp

private theorem eNorm_inner_khat_sq (f : BergmanDisc) {z : ℂ} (hz : z ∈ disc) :
    ‖⟪f, khat z⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) * ‖value f z‖ₑ ^ 2 := by
  have h2 : ⟪f, khat z⟫_ℂ = (‖kz z‖ : ℂ)⁻¹ * ⟪f, kz z⟫_ℂ := by
    simpa only [innerSL_apply_apply, smul_eq_mul, khat] using
      (innerSL ℂ f).map_smul ((‖kz z‖ : ℂ)⁻¹) (kz z)
  have h1 : ‖⟪f, khat z⟫_ℂ‖ = ‖kz z‖⁻¹ * ‖value f z‖ := by
    rw [h2, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      ← inner_conj_symm, Complex.norm_conj, inner_kz _ hz]
  rw [← ofReal_norm, ← ofReal_norm, h1, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_pow,
    inv_pow, norm_kz_sq hz, inv_inv]

/-- `∫ |⟪f, k̂_z⟫|² dλ(z) = π ‖f‖²`. -/
private theorem lintegral_inner_khat_sq (f : BergmanDisc) :
    ∫⁻ z, ‖⟪f, khat z⟫_ℂ‖ₑ ^ 2 ∂invArea = ENNReal.ofReal Real.pi * ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← lintegral_enorm_value_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_invArea]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [eNorm_inner_khat_sq f hz, ENNReal.ofReal_mul Real.pi_pos.le,
    mul_comm (ENNReal.ofReal Real.pi), mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos h0 2)).ne' ENNReal.ofReal_ne_top,
    one_mul]

private theorem aemeasurable_inner_khat (f : BergmanDisc) :
    AEMeasurable (fun z ↦ ‖⟪f, khat z⟫_ℂ‖ₑ ^ 2) invArea := by
  have h : AEMeasurable (fun z ↦ ENNReal.ofReal (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) *
      ‖value f z‖ₑ ^ 2) (volume.restrict disc) :=
    (by fun_prop : Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)).aemeasurable.mul
      (((memLp_value f).aestronglyMeasurable.eNorm).pow_const 2)
  refine (h.mono_ac (withDensity_absolutelyContinuous _ _)).congr ?_
  filter_upwards [ae_invArea_mem] with z hz
  exact (eNorm_inner_khat_sq f hz).symm

/-- **(4) ⇒ (5)** with the invariant area. -/
private theorem lintegral_berezin_lt_top_of_memSchatten {ν : Measure ℂ} {p : ℝ} (hp : 1 ≤ p)
    {T : BergmanDisc →L[ℂ] BergmanDisc} (hT : IsToeplitz ν T) (hS : MemSchatten p T) :
    ∫⁻ z, berezin ν z ^ p ∂invArea < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 0 < 2 * p := by positivity
  obtain ⟨hL, rfl⟩ := isToeplitz_iff.1 hT
  rw [memSchatten_toeplitz_iff hp0] at hS
  obtain ⟨ι, b, s, hb⟩ := exists_isSingularBasis (hS.isCompactOperator h2p)
  set c : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (s i) ^ (2 * p) with hc
  have hsum : ∑' i, c i ≠ ∞ := by
    rw [hc, ← tsum_singularValue_rpow_eq hb h2p]
    exact ((memSchatten_iff_tsum_lt_top h2p).1 hS).ne
  have : Countable c.support := (Summable.countable_support_ennreal hsum).to_subtype
  have hrestr (g : ι → ℝ≥0∞) : ∑' i : c.support, c i * g i = ∑' i, c i * g i :=
    tsum_subtype_eq_of_support_subset (f := fun i ↦ c i * g i)
      (Function.support_mul_subset_left _ _)
  have hpt : ∀ᵐ z ∂invArea, berezin ν z ^ p ≤
      ENNReal.ofReal Real.pi ^ p * ∑' i : c.support, c i * ‖⟪b i, khat z⟫_ℂ‖ₑ ^ 2 := by
    filter_upwards [ae_invArea_mem] with z hz
    rw [berezin_eq hL hz, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      hrestr fun i ↦ ‖⟪b i, khat z⟫_ℂ‖ₑ ^ 2]
    refine mul_le_mul_right (le_of_eq_of_le ?_
      (ofReal_norm_apply_rpow_le hb (by linarith : 2 ≤ 2 * p) (norm_khat hz).le)) _
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2p.le,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hm (i : c.support) : AEMeasurable (fun z ↦ c i * ‖⟪b i, khat z⟫_ℂ‖ₑ ^ 2) invArea :=
    (aemeasurable_inner_khat (b i)).const_mul _
  refine (lintegral_mono_ae hpt).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
    lintegral_tsum hm]
  have h1 (i : c.support) : ∫⁻ z, c i * ‖⟪b i, khat z⟫_ℂ‖ₑ ^ 2 ∂invArea =
      c i * ENNReal.ofReal Real.pi := by
    rw [lintegral_const_mul'' _ (aemeasurable_inner_khat (b i)), lintegral_inner_khat_sq,
      b.orthonormal.1]
    simp
  rw [tsum_congr h1, hrestr fun _ ↦ ENNReal.ofReal Real.pi, ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    (ENNReal.mul_lt_top hsum.lt_top ENNReal.ofReal_lt_top)

/-! ### The theorem -/

/-- **Theorem 4.1 of chapter 1**, (1) ⟺ (4) ⟺ (5) with the invariant area, `1 ≤ p < ∞`. -/
theorem theorem4_1_schatten {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ} :
    List.TFAE
      [∫⁻ z, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p ∂invArea < ∞,
       ∃ T, IsToeplitz ν T ∧ MemSchatten p T,
       ∫⁻ z, BrOC.berezin ν z ^ p ∂invArea < ∞] := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  tfae_have 1 → 2 := exists_memSchatten_of_ratio hp
  tfae_have 2 → 3 := fun ⟨_, hT, hS⟩ ↦ lintegral_berezin_lt_top_of_memSchatten hp hT hS
  tfae_have 3 → 1 := fun h ↦ by
    have h81 : (81 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 (by simp)
    have h1 : ∀ᵐ z ∂invArea,
        Disc.bergmanRatio ν (1 / 2) z ^ p ≤ 81 ^ p * berezin ν z ^ p := by
      filter_upwards [ae_invArea_mem] with z hz
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
      exact ENNReal.rpow_le_rpow (Disc.bergmanRatio_le_berezin (by norm_num) ν hz) hp0
    refine (lintegral_mono_ae h1).trans_lt ?_
    rw [lintegral_const_mul' _ _ h81]
    exact ENNReal.mul_lt_top h81.lt_top h
  tfae_finish

/-- **Theorem 4.1 of chapter 1**, (4) ⇒ (1) as printed, with the area measure. -/
theorem theorem4_1_four_one {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    {T : BergmanDisc →L[ℂ] BergmanDisc} (hT : IsToeplitz ν T) (h : MemSchatten p T) :
    ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ := by
  have h21 := (theorem4_1_schatten hp (ν := ν)).out 2 1
  exact (lintegral_mono' restrict_le_invArea le_rfl).trans_lt (h21.1 ⟨T, hT, h⟩)

/-- **Theorem 4.1 of chapter 1**, (4) ⇒ (5) as printed, with the area measure. -/
theorem theorem4_1_four_five {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    {T : BergmanDisc →L[ℂ] BergmanDisc} (hT : IsToeplitz ν T) (h : MemSchatten p T) :
    ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞ :=
  (lintegral_mono' restrict_le_invArea le_rfl).trans_lt
    (lintegral_berezin_lt_top_of_memSchatten hp hT h)

/-- **Theorem 4.1 of chapter 1**, (1) ⟺ (5), for `1 < p < ∞`. -/
theorem theorem4_1_berezin {p : ℝ} (hp : 1 < p) {ν : Measure ℂ} :
    ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ ↔
      ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞ := by
  have hlam : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun h ↦ (Disc.theorem4_4_ae hp).1 ?_, fun h ↦ (Disc.theorem4_4_ae hp).2 h _ hlam⟩
  have hν := Disc.measure_lt_top_of_bergmanRatio hlam (zero_lt_one.trans hp) h
  have h12 := (Disc.theorem4_4_ab hp.le hν).out 1 2
  exact h12.1 ⟨_, hlam, h⟩

/-- **Theorem 4.1 of chapter 1**, (5) ⇒ (1), also for `p = 1`; (2) and (3) follow from
`theorem4_1`. -/
theorem theorem4_1_five_one {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (h : ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞) :
    ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ :=
  BrOC.Disc.theorem4_4_ea (zero_le_one.trans hp) h _ ⟨by norm_num, by norm_num⟩

/-- **Theorem 4.1 of chapter 1**, (1) ⟺ (2) ⟺ (3), `1 ≤ p < ∞`. The thesis assumes
that `ν` is finite; it is enough that it is finite on the compact subsets of the disc. -/
theorem theorem4_1 {p : ℝ} {q : ℝ≥0∞} (hpq : (ENNReal.ofReal p).HolderConjugate q)
    {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ BrOC.disc → ν K < ∞) :
    List.TFAE
      [∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞,
       ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict BrOC.disc) ∧
         BrOC.IsWeakLaplacian BrOC.disc u (BrOC.Disc.weightedMeasure ν),
       IsCarlesonFor ν q] := by
  have hlam : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : 1 ≤ p :=
    ENNReal.one_le_ofReal.1 (ENNReal.HolderConjugate.one_le (ENNReal.ofReal p) q)
  have hab := Disc.theorem4_4_ab hp hν
  have h13 := hab.out 1 3
  have h32 := hab.out 3 2
  tfae_have 1 ↔ 2 := ⟨fun h ↦ h13.1 ⟨_, hlam, h⟩, fun h ↦ h32.1 h _ hlam⟩
  tfae_have 1 → 3 := Disc.theorem4_4_ac hpq hlam
  tfae_have 3 → 1 := fun ⟨C, hC⟩ ↦ by
    have : IsFiniteMeasure (volume.restrict disc) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hfin : ν disc < ∞ := by
      have h1 := hC (fun _ ↦ 1) (differentiableOn_const 1)
      simp only [eNorm_one, lintegral_one, Measure.restrict_apply_univ] at h1
      exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (memLp_const (1 : ℂ)).eLpNorm_lt_top)
    rcases hp.eq_or_lt with rfl | hp1
    · simp only [ENNReal.rpow_one]
      exact (Disc.lintegral_bergmanRatio_le hlam ν).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    have hr := Real.HolderConjugate.conjExponent hp1
    have hq : q = ENNReal.ofReal p.conjExponent :=
      ENNReal.HolderConjugate.unique (ENNReal.ofReal p) _ _ (hq' := hr.ennrealOfReal)
    subst hq
    exact lintegral_bergmanRatio_lt_top_of_carleson hr hν hfin hC
  tfae_finish

/-! ### The counterexample for the area measure -/

private theorem not_finiteDimensional_bergmanDisc : ¬ FiniteDimensional ℂ BergmanDisc := by
  intro hfd
  have : IsFiniteMeasure (volume.restrict disc) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hm (P : Polynomial ℂ) :
      MemLp (fun z ↦ P.eval z) 2 (volume.restrict disc) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      P.continuousOn
    refine MemLp.of_bound P.continuous.aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
      hC z (ball_subset_closedBall hz)
  set F : Polynomial ℂ → BergmanDisc := fun P ↦
    ofFun (fun z ↦ P.eval z) P.differentiable.differentiableOn (hm P)
  have hF (P : Polynomial ℂ) (z : ℂ) (hz : z ∈ disc) : value (F P) z = P.eval z :=
    value_of _ _ hz
  let L : Polynomial ℂ →ₗ[ℂ] BergmanDisc :=
    { toFun := F
      map_add' := fun P Q ↦ eq_of_value_eq fun z hz ↦ by
        rw [value_add _ _ hz, hF _ _ hz, hF _ _ hz, hF _ _ hz, Polynomial.eval_add]
      map_smul' := fun c P ↦ eq_of_value_eq fun z hz ↦ by
        rw [RingHom.id_apply, value_smul _ _ hz, hF _ _ hz, hF _ _ hz, Polynomial.eval_smul,
          smul_eq_mul] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun P hP ↦ ?_
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    have hinf : disc.Infinite :=
      infinite_of_mem_nhds (0 : ℂ) (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    refine hinf.mono fun z hz ↦ ?_
    change P.eval z = 0
    rw [← hF P z hz, show F P = 0 from hP]
    exact value_zero hz
  exact Polynomial.not_finite (R := ℂ) (Module.Finite.of_injective L hinj)

/-- The implications (1) ⇒ (4) and (5) ⇒ (4) of Theorem 4.1 are false with the area measure: for the
Lebesgue measure of the disc, (1) and (5) hold for every `p` and `T_ν` is not compact. -/
theorem theorem4_1_one_four_false :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧
      (∀ p : ℝ, ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞) ∧
      (∀ p : ℝ, ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞) ∧
      ∃ T, IsToeplitz ν T ∧ ¬ IsCompactOperator T := by
  set ν := volume.restrict disc with hνdef
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hνν : ν.restrict disc = ν := by
    rw [hνdef, Measure.restrict_restrict measurableSet_ball, inter_self]
  have hL (f : BergmanDisc) : MemLp (value f) 2 (ν.restrict disc) := by
    rw [hνν]; exact memLp_value f
  have hconst (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc : c ≠ ∞) (g : ℂ → ℝ≥0∞) (hg : ∀ z ∈ disc, g z = c)
      (p : ℝ) : ∫⁻ z in disc, g z ^ p < ∞ := by
    rw [setLIntegral_congr_fun measurableSet_ball (g := fun _ ↦ c ^ p)
      fun z hz ↦ by simp only [hg z hz], setLIntegral_const]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 fun h ↦ ?_) measure_ball_lt_top
    rcases ENNReal.rpow_eq_top_iff.1 h with h | h
    exacts [hc0 h.1, hc h.1]
  have hratio : ∀ z ∈ disc,
      Disc.bergmanRatio ν (1 / 2) z = ENNReal.ofReal (Real.pi / 4) := by
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h1 : 0 < 1 - ‖z‖ := by linarith
    have hsub : ball z (1 / 2 * (1 - ‖z‖)) ⊆ disc :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have : ENNReal.ofReal ((1 - ‖z‖) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos h1 2)).ne'
    rw [Disc.bergmanRatio, hνdef, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.2 hsub, Complex.volume_ball, ← NNReal.coe_real_pi,
      ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (pow_pos h1 2),
      NNReal.coe_real_pi]
    congr 1
    field_simp
    ring
  have hber : ∀ z ∈ disc, berezin ν z = ENNReal.ofReal Real.pi := by
    intro z hz
    rw [berezin_eq hL hz, eNorm_incl_sq, hνν, hνdef, lintegral_enorm_value_sq, norm_khat hz]
    simp
  have hπ4 : 0 < Real.pi / 4 := by positivity
  refine ⟨ν, hfin, fun p ↦ hconst _ (ENNReal.ofReal_pos.2 hπ4).ne' ENNReal.ofReal_ne_top _
    hratio p, fun p ↦ hconst _ (ENNReal.ofReal_pos.2 Real.pi_pos).ne' ENNReal.ofReal_ne_top _
    hber p, (Real.pi : ℂ) • ContinuousLinearMap.id ℂ BergmanDisc, fun f ↦ ⟨hL f, ?_⟩, ?_⟩
  · intro z hz
    rw [hνν, hνdef, setIntegral_div_one_sub_mul_conj_sq (differentiableOn_value f)
      (have : IsFiniteMeasure (volume.restrict disc) := hfin
       (memLp_value f).integrable one_le_two) hz, _root_.smul_apply, value_smul _ _ hz,
      ContinuousLinearMap.id_apply]
  · intro hc
    have h1 : IsCompactOperator (ContinuousLinearMap.id ℂ BergmanDisc) := by
      convert hc.clm_comp ((Real.pi : ℂ)⁻¹ • ContinuousLinearMap.id ℂ BergmanDisc) using 1
      funext x
      simp [smul_smul, Real.pi_ne_zero]
    refine not_finiteDimensional_bergmanDisc (FiniteDimensional.of_isCompact_closedBall₀ ℂ
      one_pos ?_)
    have h2 := h1.isCompact_closure_image_closedBall 1
    simpa [isClosed_closedBall.closure_eq] using h2

end Tesi.Toeplitz
