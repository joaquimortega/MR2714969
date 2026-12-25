/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter1.Toeplitz.Defs
import BrunaOrtegaCerda.Disc.Dyadic
import BrunaOrtegaCerda.Disc.Projection

/-!
# The Carleson condition implies the local condition

(3) ⇒ (1) of Theorem 4.1 of chapter 1: if `∫_𝔻 |f| dν ≤ C ‖f‖_q` for every holomorphic `f`,
then `ν(Δ(z,ε)) (1 - |z|)⁻²` is in `L^p(dm)`.

The test functions are random sums of `(1 - z̄_{kj} w)⁻²`, `z_{kj}` in the dyadic region `T_{kj}`.
Their norms in `L^q` are controlled by the Bergman projection (`BrOC.BrOC.lemma4_1`), and averaging
over the signs isolates each term on its region.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Tesi.Toeplitz

open BrOC

/-! ### Averages over signs -/

/-- The sign of `i` in the choice `t`: `-1` if `i ∈ t`. -/
private def sgn {α : Type*} [DecidableEq α] (t : Finset α) (i : α) : ℝ := if i ∈ t then -1 else 1

private theorem sum_sgn_mul_sgn {α : Type*} [DecidableEq α] {S : Finset α} {i j : α}
    (hi : i ∈ S) (hij : i ≠ j) : ∑ t ∈ S.powerset, sgn t j * sgn t i = 0 := by
  refine Finset.sum_involution (fun t _ ↦ symmDiff t {i}) (fun t _ ↦ ?_) (fun t _ _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun t _ ↦ symmDiff_symmDiff_cancel_right _ _)
  · have h1 : j ∈ symmDiff t {i} ↔ j ∈ t := by
      simp [Finset.mem_symmDiff, hij.symm]
    have h2 : i ∈ symmDiff t {i} ↔ i ∉ t := by simp [Finset.mem_symmDiff]
    simp only [sgn, h1, h2]
    by_cases hi' : i ∈ t <;> by_cases hj' : j ∈ t <;> simp [hi', hj']
  · have h2 : i ∈ symmDiff t {i} ↔ i ∉ t := by simp [Finset.mem_symmDiff]
    rw [h] at h2
    exact iff_not_self h2
  · rw [Finset.mem_powerset] at ht ⊢
    intro x hx
    rcases Finset.mem_symmDiff.1 hx with h | h
    · exact ht h.1
    · rw [Finset.mem_singleton.1 h.1]; exact hi

/-- `2ⁿ |y_j| ≤ ∑_σ |∑_i σ_i y_i|`. -/
private theorem two_pow_mul_norm_le_sum {α : Type*} [DecidableEq α] (S : Finset α) (y : α → ℂ)
    {j : α} (hj : j ∈ S) :
    2 ^ S.card * ‖y j‖ ≤ ∑ t ∈ S.powerset, ‖∑ i ∈ S, (sgn t i : ℂ) * y i‖ := by
  have key : ∑ t ∈ S.powerset, (sgn t j : ℂ) * ∑ i ∈ S, (sgn t i : ℂ) * y i =
      2 ^ S.card * y j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j hj]
    · have h1 (t : Finset α) : (sgn t j : ℂ) * ((sgn t j : ℂ) * y j) = y j := by
        unfold sgn; split <;> simp
      simp [h1, Finset.card_powerset]
    · intro i hi hij
      have h := congrArg (fun r : ℝ ↦ (r : ℂ) * y i) (sum_sgn_mul_sgn hi hij)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.ofReal_zero,
        zero_mul] at h
      simpa only [mul_assoc] using h
  have h := congrArg norm key
  rw [norm_mul, norm_pow, RCLike.norm_ofNat] at h
  rw [← h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  have : ‖(sgn t j : ℂ)‖ = 1 := by unfold sgn; split <;> simp
  rw [norm_mul, this, one_mul]

/-! ### The dyadic test functions -/

/-- A point of the dyadic region `T_{kj}` (`0` if the region is empty). -/
private def pt (i : ℕ × ℕ) : ℂ := open Classical in
  if h : (dyadicRegion i.1 i.2).Nonempty then h.some else 0

/-- `1 - |z_{kj}|²`. -/
private def wt (i : ℕ × ℕ) : ℝ := 1 - ‖pt i‖ ^ 2

/-- The test function `(1 - |z_{kj}|²)^{2 - 2/q} (1 - z̄_{kj} w)⁻²`. -/
private def test (q : ℝ) (i : ℕ × ℕ) (w : ℂ) : ℂ :=
  ((wt i ^ (2 - 2 / q) : ℝ) : ℂ) * ((1 - conj (pt i) * w) ^ 2)⁻¹

private theorem pt_mem {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) :
    pt i ∈ dyadicRegion i.1 i.2 := by
  have h : (dyadicRegion i.1 i.2).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) (ne_of_gt ?_)
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 ?_) (Disc.volume_dyadicRegion_ge hi)
    have := Real.pi_pos
    positivity
  rw [pt, dite_eq_left h]
  exact h.some_mem

/-- The estimates on a point `z` of `T_{kj}`, with `u = 2^{-k}`. -/
private structure Bounds (i : ℕ × ℕ) : Prop where
  norm_lt : ‖pt i‖ < 1
  le_wt : (2 : ℝ)⁻¹ ^ i.1 / 2 ≤ wt i
  wt_le : wt i ≤ 2 * (2 : ℝ)⁻¹ ^ i.1
  le_one_sub : (2 : ℝ)⁻¹ ^ i.1 / 2 ≤ 1 - ‖pt i‖

private theorem bounds {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) : Bounds i := by
  have h := Disc.one_sub_norm_mem_of_mem_dyadicRegion (pt_mem hi)
  have : 0 < (2 : ℝ)⁻¹ ^ i.1 := by positivity
  have h0 := norm_nonneg (pt i)
  have h1 : ‖pt i‖ < 1 := by linarith [h.1]
  refine ⟨h1, ?_, ?_, h.1⟩
  · unfold wt; nlinarith [h.1]
  · unfold wt; nlinarith [h.2]

private theorem wt_pos {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) : 0 < wt i :=
  lt_of_lt_of_le (by positivity) (bounds hi).le_wt

private theorem le_norm_one_sub {a w : ℂ} (hw : ‖w‖ < 1) :
    1 - ‖a‖ ≤ ‖1 - conj a * w‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one, norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg a]

private theorem differentiableOn_test (q : ℝ) {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) :
    DifferentiableOn ℂ (test q i) disc := by
  intro w hw
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - conj (pt i) * w) w :=
    (differentiableAt_id.const_mul (conj (pt i))).const_sub 1
  have h2 : 1 - conj (pt i) * w ≠ 0 := by
    refine norm_pos_iff.1 (lt_of_lt_of_le ?_ (le_norm_one_sub (mem_ball_zero_iff.1 hw)))
    linarith [(bounds hi).norm_lt]
  exact (((h1.fun_pow 2).fun_inv (pow_ne_zero 2 h2)).const_mul _).differentiableWithinAt

private theorem norm_test (q : ℝ) {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) (w : ℂ) :
    ‖test q i w‖ = wt i ^ (2 - 2 / q) * (‖1 - conj (pt i) * w‖ ^ 2)⁻¹ := by
  rw [test, norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg
    (Real.rpow_nonneg (wt_pos hi).le _)]

private theorem rpow_two_sub (q : ℝ) {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) :
    wt i ^ (2 - 2 / q) = wt i ^ 2 * wt i ^ (-(2 / q)) := by
  rw [sub_eq_add_neg, Real.rpow_add (wt_pos hi), Real.rpow_two]

/-- On `T_{kj}` the test function is large. -/
private theorem le_norm_test (q : ℝ) {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) {w : ℂ}
    (hw : w ∈ dyadicRegion i.1 i.2) :
    wt i ^ (-(2 / q)) / 324 ≤ ‖test q i w‖ := by
  have B := bounds hi
  have hwd : w ∈ disc :=
    Disc.dyadicAnnulus_subset_disc _ (Disc.dyadicRegion_subset_dyadicAnnulus _ _ hw)
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hwd
  have ha := wt_pos hi
  have hup : ‖1 - conj (pt i) * w‖ ≤ 18 * wt i := by
    have h1 : 1 - conj (pt i) * w = (wt i : ℂ) + conj (pt i) * (pt i - w) := by
      rw [wt, mul_sub, mul_comm (conj (pt i)) (pt i), Complex.mul_conj']
      push_cast; ring
    have h2 := Disc.norm_sub_le_of_mem_dyadicRegion (pt_mem hi) hw
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg ha.le]
    have h3 := mul_le_mul B.norm_lt.le h2 (norm_nonneg _) zero_le_one
    linarith [B.le_wt]
  have hpos : 0 < ‖1 - conj (pt i) * w‖ :=
    lt_of_lt_of_le (by linarith [B.norm_lt]) (le_norm_one_sub hw1)
  rw [norm_test q hi, rpow_two_sub q hi]
  have h4 : ‖1 - conj (pt i) * w‖ ^ 2 ≤ 324 * wt i ^ 2 := by
    have := pow_le_pow_left₀ hpos.le hup 2
    linarith [mul_pow (18 : ℝ) (wt i) 2]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (pow_pos hpos 2)]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg ha.le (-(2 / q)))
  linarith

/-- The test function at `w` is bounded by an average over `T_{kj}`. -/
private theorem enorm_test_le (q : ℝ) {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) {w : ℂ}
    (hw : w ∈ disc) :
    ‖test q i w‖ₑ ≤ ENNReal.ofReal (3600 * wt i ^ (-(2 / q))) *
      ∫⁻ z in dyadicRegion i.1 i.2, ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) := by
  have B := bounds hi
  have ha := wt_pos hi
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set u : ℝ := (2 : ℝ)⁻¹ ^ i.1 with hu
  have hu0 : 0 < u := by positivity
  set D : ℝ := ‖1 - conj (pt i) * w‖ with hD
  have hDu : u / 2 ≤ D := B.le_one_sub.trans (le_norm_one_sub hw1)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDu
  have hpt : ∀ z ∈ dyadicRegion i.1 i.2, (15 * D)⁻¹ ^ 2 ≤ ‖1 - w * conj z‖⁻¹ ^ 2 := by
    intro z hz
    have hzd : z ∈ disc :=
      Disc.dyadicAnnulus_subset_disc _ (Disc.dyadicRegion_subset_dyadicAnnulus _ _ hz)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hzd
    have h0 : 0 < ‖1 - w * conj z‖ := by
      have := le_norm_one_sub (a := z) hw1
      rw [mul_comm] at this
      linarith
    have h2 := Disc.norm_sub_le_of_mem_dyadicRegion (pt_mem hi) hz
    have h3 : ‖1 - w * conj z‖ ≤ 15 * D := by
      have h4 : 1 - w * conj z = (1 - conj (pt i) * w) + w * conj (pt i - z) := by
        rw [map_sub]; ring
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_conj, ← hD]
      have h5 := mul_le_mul hw1.le h2 (norm_nonneg _) zero_le_one
      linarith
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h0 h3) 2
  have hint : ENNReal.ofReal ((15 * D)⁻¹ ^ 2) * ENNReal.ofReal (Real.pi / 4 * u ^ 2) ≤
      ∫⁻ z in dyadicRegion i.1 i.2, ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) := by
    have hv : ENNReal.ofReal (Real.pi / 4 * u ^ 2) ≤ volume (dyadicRegion i.1 i.2) := by
      have := Disc.volume_dyadicRegion_ge hi
      rwa [mul_comm 2, pow_mul] at this
    refine (mul_le_mul_right hv _).trans ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (Disc.measurableSet_dyadicRegion _ _) fun z hz ↦
      ENNReal.ofReal_le_ofReal (hpt z hz)
  refine le_trans ?_ (mul_le_mul_right hint _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
    (mul_nonneg (by norm_num) (Real.rpow_nonneg ha.le _)), ← ofReal_norm, norm_test q hi,
    rpow_two_sub q hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : wt i ^ 2 ≤ 4 * u ^ 2 := by
    have := pow_le_pow_left₀ ha.le B.wt_le 2
    rw [← hu] at this
    linarith [mul_pow (2 : ℝ) u 2]
  have h7 : (3600 : ℝ) * ((15 * D)⁻¹ ^ 2 * (Real.pi / 4 * u ^ 2)) =
      4 * u ^ 2 * (D ^ 2)⁻¹ * Real.pi := by
    field_simp; ring
  rw [← hD, mul_right_comm 3600, mul_right_comm (wt i ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha.le _)
  rw [h7]
  refine le_trans (mul_le_mul_of_nonneg_right h6 (by positivity)) ?_
  exact le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])

/-! ### The two estimates of a random sum -/

/-- The random sum `∑ σ_i x_i g_i`. -/
private def rsum (q : ℝ) (S : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) (t : Finset (ℕ × ℕ)) (w : ℂ) : ℂ :=
  ∑ i ∈ S, (sgn t i : ℂ) * ((x i : ℂ) * test q i w)

/-- The dyadic regions have the indices of `S`. -/
private def Good (S : Finset (ℕ × ℕ)) : Prop := ∀ i ∈ S, i.2 ∈ Finset.Icc 1 (2 ^ i.1)

private theorem differentiableOn_rsum (q : ℝ) {S : Finset (ℕ × ℕ)} (hS : Good S)
    (x : ℕ × ℕ → ℝ) (t : Finset (ℕ × ℕ)) : DifferentiableOn ℂ (rsum q S x t) disc := by
  unfold rsum
  exact DifferentiableOn.fun_sum fun i hi ↦
    ((differentiableOn_test q (hS i hi)).const_mul _).const_mul _

/-- The step function whose Bergman projection dominates the random sums. -/
private def step (q : ℝ) (S : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∑ i ∈ S, (dyadicRegion i.1 i.2).indicator
    (fun _ ↦ ENNReal.ofReal (x i * wt i ^ (-(2 / q)))) z

private theorem measurable_step (q : ℝ) (S : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) :
    Measurable (step q S x) :=
  Finset.measurable_fun_sum _ fun _ _ ↦
    measurable_const.indicator (Disc.measurableSet_dyadicRegion _ _)

private theorem step_rpow {q : ℝ} (hq : 0 < q) (S : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) (z : ℂ) :
    step q S x z ^ q = ∑ i ∈ S, (dyadicRegion i.1 i.2).indicator
      (fun _ ↦ ENNReal.ofReal (x i * wt i ^ (-(2 / q))) ^ q) z := by
  by_cases h : ∃ i ∈ S, z ∈ dyadicRegion i.1 i.2
  · obtain ⟨i, hi, hz⟩ := h
    have h0 (j : ℕ × ℕ) (hj : j ≠ i) : z ∉ dyadicRegion j.1 j.2 := fun hzj ↦
      (Disc.disjoint_dyadicRegion (k := j.1) (j := j.2) (k' := i.1) (j' := i.2) hj).le_bot
        ⟨hzj, hz⟩
    rw [step, Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ indicator_of_notMem (h0 j hj) _,
      Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ indicator_of_notMem (h0 j hj) _,
      indicator_of_mem hz, indicator_of_mem hz]
  · push Not at h
    rw [step, Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (h i hi) _,
      Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (h i hi) _,
      ENNReal.zero_rpow_of_pos hq]

private theorem lintegral_step_rpow_le {q : ℝ} (hq : 0 < q) {S : Finset (ℕ × ℕ)} (hS : Good S)
    {x : ℕ × ℕ → ℝ} (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∫⁻ z in disc, step q S x z ^ q ≤
      ENNReal.ofReal (4 * Real.pi) * ∑ i ∈ S, ENNReal.ofReal (x i ^ q) := by
  simp_rw [step_rpow hq]
  rw [lintegral_finsetSum _ fun _ _ ↦
    measurable_const.indicator (Disc.measurableSet_dyadicRegion _ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have B := bounds (hS i hi)
  have ha := wt_pos (hS i hi)
  set u : ℝ := (2 : ℝ)⁻¹ ^ i.1 with hu
  have hu0 : 0 < u := by positivity
  have hvol : volume (dyadicRegion i.1 i.2) ≤ ENNReal.ofReal (Real.pi * u ^ 2) := by
    rw [Disc.volume_dyadicRegion (hS i hi), pow_succ (2 : ℝ)⁻¹ i.1, ← hu]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 - u * 2⁻¹) ^ 2 - (1 - u) ^ 2 ≤ u := by nlinarith
    have h := mul_le_mul_of_nonneg_left this (mul_nonneg Real.pi_pos.le hu0.le)
    linarith [show Real.pi * u * u = Real.pi * u ^ 2 by ring]
  have hc : (x i * wt i ^ (-(2 / q))) ^ q = x i ^ q * (wt i ^ 2)⁻¹ := by
    rw [Real.mul_rpow (hx i hi) (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
      show -(2 / q) * q = -2 by field_simp, Real.rpow_neg ha.le, Real.rpow_two]
  rw [lintegral_indicator_const (Disc.measurableSet_dyadicRegion _ _),
    Measure.restrict_apply (Disc.measurableSet_dyadicRegion _ _),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hx i hi) (Real.rpow_nonneg ha.le _)) hq.le, hc]
  refine (mul_le_mul_right ((measure_mono inter_subset_left).trans hvol) _).trans ?_
  have hxq : 0 ≤ x i ^ q := Real.rpow_nonneg (hx i hi) _
  rw [← ENNReal.ofReal_mul (mul_nonneg hxq (by positivity)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (wt i ^ 2)⁻¹ * u ^ 2 ≤ 4 := by
    rw [inv_mul_le_iff₀ (pow_pos ha 2)]
    have := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2) B.le_wt 2
    linarith [div_pow u 2 2]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hxq Real.pi_pos.le)
  linarith

private theorem enorm_rsum_le (q : ℝ) {S : Finset (ℕ × ℕ)} (hS : Good S) {x : ℕ × ℕ → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) (t : Finset (ℕ × ℕ)) {w : ℂ} (hw : w ∈ disc) :
    ‖rsum q S x t w‖ₑ ≤ 3600 *
      ∫⁻ z in disc, ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) * step q S x z := by
  have hK : Measurable fun z : ℂ ↦ ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) := by fun_prop
  have h1 : ‖rsum q S x t w‖ₑ ≤ ∑ i ∈ S, ENNReal.ofReal (x i) * ‖test q i w‖ₑ := by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ le_of_eq ?_)
    have : ‖(sgn t i : ℂ)‖ₑ = 1 := by unfold sgn; split <;> simp
    rw [eNorm_mul, eNorm_mul, this, one_mul, ← ofReal_norm (x i : ℂ),
      Complex.norm_of_nonneg (hx i hi)]
  have h2 : ∫⁻ z in disc, ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) * step q S x z =
      ∑ i ∈ S, ENNReal.ofReal (x i * wt i ^ (-(2 / q))) *
        ∫⁻ z in dyadicRegion i.1 i.2, ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) := by
    simp_rw [step, Finset.mul_sum]
    refine (lintegral_finsetSum _ fun _ _ ↦ by
      exact hK.mul (measurable_const.indicator (Disc.measurableSet_dyadicRegion _ _))).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : dyadicRegion i.1 i.2 ⊆ disc :=
      (Disc.dyadicRegion_subset_dyadicAnnulus _ _).trans (Disc.dyadicAnnulus_subset_disc _)
    have : (fun z ↦ ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) *
        (dyadicRegion i.1 i.2).indicator
          (fun _ ↦ ENNReal.ofReal (x i * wt i ^ (-(2 / q)))) z) =
        (dyadicRegion i.1 i.2).indicator fun z ↦
          ENNReal.ofReal (x i * wt i ^ (-(2 / q))) *
            ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) := by
      funext z
      by_cases hz : z ∈ dyadicRegion i.1 i.2
      · simp only [indicator_of_mem hz, mul_comm]
      · simp only [indicator_of_notMem hz, mul_zero]
    rw [this, lintegral_indicator (Disc.measurableSet_dyadicRegion _ _),
      Measure.restrict_restrict (Disc.measurableSet_dyadicRegion _ _),
      inter_eq_left.2 hsub, lintegral_const_mul _ hK]
  rw [h2, Finset.mul_sum]
  refine h1.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  refine (mul_le_mul_right (enorm_test_le q (hS i hi) hw) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (hx i hi),
    ENNReal.ofReal_ofNat]
  ring

/-- The upper bound of the norms of the random sums in `L^q`. -/
private theorem exists_eLpNorm_rsum_le {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ S : Finset (ℕ × ℕ), Good S → ∀ x : ℕ × ℕ → ℝ, (∀ i ∈ S, 0 ≤ x i) →
      ∀ t, eLpNorm (rsum q S x t) (ENNReal.ofReal q) (volume.restrict disc) ≤
        ENNReal.ofReal (M * (∑ i ∈ S, x i ^ q) ^ q⁻¹) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC0, hC⟩ := BrOC.lemma4_1 hq
  refine ⟨3600 * (C * (4 * Real.pi)) ^ q⁻¹, by positivity, fun S hS x hx t ↦ ?_⟩
  have hsum : 0 ≤ ∑ i ∈ S, x i ^ q := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi) _
  have hsm : AEStronglyMeasurable (rsum q S x t) (volume.restrict disc) :=
    (differentiableOn_rsum q hS x t).continuousOn.aestronglyMeasurable measurableSet_ball
  have h1 : ∫⁻ w in disc, ‖rsum q S x t w‖ₑ ^ q ≤
      3600 ^ q * ENNReal.ofReal (C * (4 * Real.pi) * ∑ i ∈ S, x i ^ q) := by
    calc ∫⁻ w in disc, ‖rsum q S x t w‖ₑ ^ q
        ≤ ∫⁻ w in disc, 3600 ^ q * (∫⁻ z in disc,
            ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) * step q S x z) ^ q := by
          refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          exact ENNReal.rpow_le_rpow (enorm_rsum_le q hS hx t hw) hq0.le
      _ = 3600 ^ q * ∫⁻ w in disc, (∫⁻ z in disc,
            ENNReal.ofReal (‖1 - w * conj z‖⁻¹ ^ 2) * step q S x z) ^ q :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp))
      _ ≤ 3600 ^ q * (ENNReal.ofReal C *
            (ENNReal.ofReal (4 * Real.pi) * ∑ i ∈ S, ENNReal.ofReal (x i ^ q))) := by
          refine mul_le_mul_right ((hC _ (measurable_step q S x).aemeasurable).trans ?_) _
          exact mul_le_mul_right (lintegral_step_rpow_le hq0 hS hx) _
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi) _,
            ← mul_assoc (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC0,
            ← ENNReal.ofReal_mul (by positivity)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hq0.le, one_div]
  refine (ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hq0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hq0.le),
    Real.mul_rpow (by positivity) hsum,
    show (3600 : ℝ≥0∞) = ENNReal.ofReal 3600 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]

/-- The lower bound of the average over the signs of the integrals of the random sums. -/
private theorem sum_le_lintegral_rsum (q : ℝ) {S : Finset (ℕ × ℕ)} (hS : Good S)
    {x : ℕ × ℕ → ℝ} (hx : ∀ i ∈ S, 0 ≤ x i) (ν : Measure ℂ) {B : ℝ≥0∞}
    (hB : ∀ t ∈ S.powerset, ∫⁻ w in disc, ‖rsum q S x t w‖ₑ ∂ν ≤ B) :
    ∑ j ∈ S, ENNReal.ofReal (x j * wt j ^ (-(2 / q)) / 324) * ν (dyadicRegion j.1 j.2) ≤ B := by
  set g : ℂ → ℝ≥0∞ := fun w ↦ ∑ t ∈ S.powerset, ‖rsum q S x t w‖ₑ with hg
  have hsub (j : ℕ × ℕ) : dyadicRegion j.1 j.2 ⊆ disc :=
    (Disc.dyadicRegion_subset_dyadicAnnulus _ _).trans (Disc.dyadicAnnulus_subset_disc _)
  have hpt (j : ℕ × ℕ) (hj : j ∈ S) (w : ℂ) (hw : w ∈ dyadicRegion j.1 j.2) :
      2 ^ S.card * ENNReal.ofReal (x j * wt j ^ (-(2 / q)) / 324) ≤ g w := by
    have h1 := two_pow_mul_norm_le_sum S (fun i ↦ (x i : ℂ) * test q i w) hj
    rw [norm_mul, Complex.norm_of_nonneg (hx j hj)] at h1
    have h2 : x j * wt j ^ (-(2 / q)) / 324 ≤ x j * ‖test q j w‖ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_norm_test q (hS j hj) hw) (hx j hj)
    have h3 := (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ S.card)).trans h1
    have h4 := ENNReal.ofReal_le_ofReal h3
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _] at h4
    simpa only [ofReal_norm, hg, rsum] using h4
  have h5 : 2 ^ S.card * ∑ j ∈ S, ENNReal.ofReal (x j * wt j ^ (-(2 / q)) / 324) *
      ν (dyadicRegion j.1 j.2) ≤ 2 ^ S.card * B := by
    have hdisj : (S : Set (ℕ × ℕ)).PairwiseDisjoint fun j ↦ dyadicRegion j.1 j.2 :=
      fun i _ j _ hij ↦ Disc.disjoint_dyadicRegion hij
    calc 2 ^ S.card * ∑ j ∈ S, ENNReal.ofReal (x j * wt j ^ (-(2 / q)) / 324) *
          ν (dyadicRegion j.1 j.2)
        = ∑ j ∈ S, ∫⁻ _ in dyadicRegion j.1 j.2,
            2 ^ S.card * ENNReal.ofReal (x j * wt j ^ (-(2 / q)) / 324) ∂ν := by
          rw [Finset.mul_sum]
          simp_rw [setLIntegral_const, mul_assoc]
      _ ≤ ∑ j ∈ S, ∫⁻ w in dyadicRegion j.1 j.2, g w ∂ν :=
          Finset.sum_le_sum fun j hj ↦
            setLIntegral_mono' (Disc.measurableSet_dyadicRegion _ _) (hpt j hj)
      _ = ∫⁻ w in ⋃ j ∈ S, dyadicRegion j.1 j.2, g w ∂ν :=
          (lintegral_biUnion_finset hdisj
            (fun _ _ ↦ Disc.measurableSet_dyadicRegion _ _) _).symm
      _ ≤ ∫⁻ w in disc, g w ∂ν := lintegral_mono_set (iUnion₂_subset fun j _ ↦ hsub j)
      _ = ∑ t ∈ S.powerset, ∫⁻ w in disc, ‖rsum q S x t w‖ₑ ∂ν :=
          lintegral_finsetSum' _ fun t _ ↦
            ((differentiableOn_rsum q hS x t).continuousOn.aestronglyMeasurable
              measurableSet_ball).eNorm
      _ ≤ 2 ^ S.card * B := by
          refine (Finset.sum_le_sum hB).trans_eq ?_
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          push_cast; rfl
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top (by simp))).1 h5

/-! ### The conclusion -/

/-- `b_{kj} = (1 - |z_{kj}|²)^{-2/q} ν(T_{kj})`. -/
private def coef (ν : Measure ℂ) (q : ℝ) (i : ℕ × ℕ) : ℝ :=
  (ν (dyadicRegion i.1 i.2)).toReal * wt i ^ (-(2 / q))

private theorem coef_nonneg (ν : Measure ℂ) (q : ℝ) {i : ℕ × ℕ}
    (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) : 0 ≤ coef ν q i :=
  mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (wt_pos hi).le _)

private theorem measure_region_ne_top {ν : Measure ℂ} (hfin : ν disc < ∞) (i : ℕ × ℕ) :
    ν (dyadicRegion i.1 i.2) ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono ((Disc.dyadicRegion_subset_dyadicAnnulus _ _).trans
    (Disc.dyadicAnnulus_subset_disc _))) hfin).ne

/-- The `ℓ^p` bound of the coefficients, by duality. -/
private theorem exists_sum_coef_rpow_le {p q : ℝ} (hpq : p.HolderConjugate q) {ν : Measure ℂ}
    (hfin : ν disc < ∞) {C : ℝ}
    (hC : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc → ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict disc)) :
    ∃ K : ℝ, ∀ S : Finset (ℕ × ℕ), Good S → ∑ i ∈ S, coef ν q i ^ p ≤ K := by
  obtain ⟨M, hM0, hM⟩ := exists_eLpNorm_rsum_le hpq.symm.lt
  set L : ℝ := max C 0 * M * 324 with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨L ^ p, fun S hS ↦ ?_⟩
  set x : ℕ × ℕ → ℝ := fun i ↦ coef ν q i ^ (p - 1) with hxdef
  have hx : ∀ i ∈ S, 0 ≤ x i := fun i hi ↦ Real.rpow_nonneg (coef_nonneg ν q (hS i hi)) _
  set s : ℝ := ∑ i ∈ S, coef ν q i ^ p with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i hi ↦
    Real.rpow_nonneg (coef_nonneg ν q (hS i hi)) _
  have hxq : ∑ i ∈ S, x i ^ q = s := Finset.sum_congr rfl fun i hi ↦ by
    rw [hxdef, ← Real.rpow_mul (coef_nonneg ν q (hS i hi)), hpq.sub_one_mul_conj]
  have hxb (i : ℕ × ℕ) (hi : i ∈ S) : x i * coef ν q i = coef ν q i ^ p := by
    rcases (coef_nonneg ν q (hS i hi)).eq_or_lt with h | h
    · rw [hxdef]; simp only [← h]
      rw [mul_zero, Real.zero_rpow hpq.ne_zero]
    · rw [hxdef]; simp only
      rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have h1 := sum_le_lintegral_rsum q hS hx ν
    (B := ENNReal.ofReal (max C 0 * (M * s ^ q⁻¹))) fun t _ ↦ by
      refine (hC _ (differentiableOn_rsum q hS x t)).trans ?_
      rw [ENNReal.ofReal_mul (le_max_right _ _), ← hxq]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (hM S hS x hx t)
  have h2 : ∑ j ∈ S, ENNReal.ofReal (x j * wt j ^ (-(2 / q)) / 324) *
      ν (dyadicRegion j.1 j.2) = ENNReal.ofReal (s / 324) := by
    rw [hs, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i hi ↦
      div_nonneg (Real.rpow_nonneg (coef_nonneg ν q (hS i hi)) _) (by norm_num)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hw := Real.rpow_nonneg (wt_pos (hS j hj)).le (-(2 / q))
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_region_ne_top hfin j)]
    rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (hx j hj) hw) (by norm_num)), ← hxb j hj,
      coef]
    congr 1; ring
  rw [h2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h3 : s ≤ L * s ^ q⁻¹ := by
    rw [hL]; linarith
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; exact Real.rpow_nonneg hL0 _
  have h4 : s ^ p⁻¹ ≤ L := by
    have h5 : s ^ p⁻¹ * s ^ q⁻¹ = s := by
      rw [← Real.rpow_add h, hpq.inv_add_inv_eq_one, Real.rpow_one]
    exact le_of_mul_le_mul_right (h5.trans_le h3) (Real.rpow_pos_of_pos h _)
  have h6 := Real.rpow_le_rpow (Real.rpow_nonneg hs0 _) h4 hpq.nonneg
  rwa [← Real.rpow_mul hs0, inv_mul_cancel₀ hpq.ne_zero, Real.rpow_one] at h6

/-- The terms of the dyadic condition are dominated by the coefficients. -/
private theorem term_le {p q : ℝ} (hpq : p.HolderConjugate q) {ν : Measure ℂ}
    (hfin : ν disc < ∞) {i : ℕ × ℕ} (hi : i.2 ∈ Finset.Icc 1 (2 ^ i.1)) :
    (2 : ℝ≥0∞)⁻¹ ^ (2 * i.1) * Disc.weightedMeasure ν (dyadicRegion i.1 i.2) ^ p ≤
      ENNReal.ofReal (4 ^ p * 2 ^ (2 * p - 2) * coef ν q i ^ p) := by
  have B := bounds hi
  have ha := wt_pos hi
  have hp0 : 0 ≤ p := hpq.nonneg
  set u : ℝ := (2 : ℝ)⁻¹ ^ i.1 with hu
  have hu0 : 0 < u := by positivity
  set m : ℝ := (ν (dyadicRegion i.1 i.2)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hsub : dyadicRegion i.1 i.2 ⊆ disc :=
    (Disc.dyadicRegion_subset_dyadicAnnulus _ _).trans (Disc.dyadicAnnulus_subset_disc _)
  have h1 : Disc.weightedMeasure ν (dyadicRegion i.1 i.2) ≤ ENNReal.ofReal (4 / u ^ 2 * m) := by
    rw [Disc.weightedMeasure_apply (Disc.measurableSet_dyadicRegion _ _) hsub,
      ENNReal.ofReal_mul (by positivity), hm,
      ENNReal.ofReal_toReal (measure_region_ne_top hfin i), ← setLIntegral_const]
    refine setLIntegral_mono' (Disc.measurableSet_dyadicRegion _ _) fun w hw ↦ ?_
    have h2 := Disc.one_sub_norm_mem_of_mem_dyadicRegion hw
    have : ‖w‖ < 1 := mem_ball_zero_iff.1 (hsub hw)
    have h3 : u / 2 ≤ 1 - ‖w‖ ^ 2 := by
      have := h2.1
      rw [← hu] at this
      nlinarith [norm_nonneg w]
    have h4 : u ^ 2 / 4 ≤ (1 - ‖w‖ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2) h3 2
      linarith [div_pow u 2 2]
    rw [← ENNReal.ofReal_inv_of_pos (lt_of_lt_of_le (by positivity) h4)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h4
  have h5 : (2 : ℝ≥0∞)⁻¹ ^ (2 * i.1) = ENNReal.ofReal (u ^ 2) := by
    rw [← Disc.ofReal_inv_two_pow, hu, ← pow_mul, mul_comm]
  have h6 : coef ν q i ^ p = m ^ p * wt i ^ (2 - 2 * p) := by
    rw [coef, ← hm, Real.mul_rpow hm0 (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]
    congr 2
    have h7 : p / q = p - 1 := hpq.div_conj_eq_sub_one
    rw [show -(2 / q) * p = -2 * (p / q) by ring, h7]; ring
  have h8 : u ^ 2 * (4 / u ^ 2 * m) ^ p = 4 ^ p * m ^ p * u ^ (2 - 2 * p) := by
    rw [Real.mul_rpow (by positivity) hm0, Real.div_rpow (by norm_num) (by positivity),
      Real.rpow_sub hu0, Real.rpow_two, Real.rpow_mul hu0.le, Real.rpow_two]
    ring
  have h9 : u ^ (2 - 2 * p) ≤ 2 ^ (2 * p - 2) * wt i ^ (2 - 2 * p) := by
    have h10 := Real.rpow_le_rpow_of_nonpos ha B.wt_le
      (by linarith [hpq.lt] : 2 - 2 * p ≤ 0)
    rw [← hu, Real.mul_rpow (by norm_num) hu0.le] at h10
    have h11 := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg zero_le_two (2 * p - 2))
    rwa [← mul_assoc, ← Real.rpow_add two_pos,
      show 2 * p - 2 + (2 - 2 * p) = 0 by ring, Real.rpow_zero, one_mul] at h11
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow h1 hp0) _).trans ?_
  rw [h5, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
    ← ENNReal.ofReal_mul (by positivity), h8, h6]
  refine ENNReal.ofReal_le_ofReal ?_
  have h12 := mul_le_mul_of_nonneg_left h9
    (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) p) (Real.rpow_nonneg hm0 p))
  linarith

/-- **(3) ⇒ (1)** of Theorem 4.1 for `1 < p < ∞`. -/
theorem lintegral_bergmanRatio_lt_top_of_carleson {p q : ℝ} (hpq : p.HolderConjugate q)
    {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞)
    (hfin : ν disc < ∞) {C : ℝ}
    (hC : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc → ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict disc)) :
    ∫⁻ z in disc, Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ := by
  have hlam : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← Disc.lintegral_localMaximal_weightedMeasure_lt_top_iff hlam hpq.nonneg,
    BrOC.dyadic_iff hlam hpq.lt.le (Disc.weightedMeasure_lt_top hν)]
  obtain ⟨K, hK⟩ := exists_sum_coef_rpow_le hpq hfin hC
  set A : ℝ := 4 ^ p * 2 ^ (2 * p - 2)
  have hA0 : 0 ≤ A := by positivity
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := A * K))
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  set S := Disc.sigmaPairs n (fun _ _ ↦ True) with hSdef
  have hS : Good S := fun i hi ↦ (Disc.mem_sigmaPairs.1 hi).2.1
  have h1 : ∑ k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
      ∑ j ∈ Finset.Icc 1 (2 ^ k), Disc.weightedMeasure ν (dyadicRegion k j) ^ p =
      ∑ i ∈ S, (2 : ℝ≥0∞)⁻¹ ^ (2 * i.1) *
        Disc.weightedMeasure ν (dyadicRegion i.1 i.2) ^ p := by
    rw [hSdef, Disc.sum_sigmaPairs n (fun _ _ ↦ True) fun k j ↦
      (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * Disc.weightedMeasure ν (dyadicRegion k j) ^ p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.filter_true, Finset.mul_sum]
  rw [h1]
  refine (Finset.sum_le_sum fun i hi ↦ term_le hpq hfin (hS i hi)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
    mul_nonneg hA0 (Real.rpow_nonneg (coef_nonneg ν q (hS i hi)) _), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK S hS) hA0)

end Tesi.Toeplitz
