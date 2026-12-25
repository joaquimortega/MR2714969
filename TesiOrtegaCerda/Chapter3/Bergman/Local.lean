/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter3.Bergman.Defs
public import AnalysisToolkit.Disc.Area
public import AnalysisToolkit.Complex.LocalEstimates

/-!
# Local estimates and Möbius invariance in `B^p_α`

The local estimates of the normalized values `S f(z) = (1 - |z|²)^{(α+2)/p} f(z)` over the
pseudohyperbolic discs, Lemma 6.2, and the isometries of `B^p_α` given by the automorphisms of
the disc.

## Implementation notes

### Part A

* NOTEBOOK: the local estimate (sub-mean value of `|f|^p` over `ρ(z,w) < r`, and its Lipschitz
  version for `ρ(z,w) ≤ r / 2`) is not in the thesis; it is needed for Lemma 6.4. Lemma 6.2 is
  deduced from it.
* SIMPLIFICATION: the Euclidean discs used here have radius proportional to `1 - |z|²` (not to
  `1 - |z|`), and the norm is written as an integral against the hyperbolic area,
  `‖f‖^p = ∫ |S f|^p dA / (1 - |z|²)²`, so that invariance is the Möbius invariance of the area.
* `exists_normalized_rpow_le`, `exists_transform` and `InterpolatesWith.image_mobius` hold for every
  real `α`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Bergman

open AnalysisToolkit
open TauCeti (pseudoHyperbolicExpr)

variable {p α : ℝ} {z w : ℂ} {f : ℂ → ℂ}

private theorem rho_eq (z w : ℂ) : rho z w = pseudoHyperbolicExpr w z := by
  rw [TauCeti.pseudoHyperbolicExpr_def, rho, norm_div, norm_sub_rev]

private theorem norm_lt_of_mem (hz : z ∈ disc) : ‖z‖ < 1 := mem_ball_zero_iff.1 hz

private theorem one_sub_sq_pos (hz : z ∈ disc) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (norm_lt_of_mem hz)

/-- `rho` is the pseudohyperbolic distance of Tau Ceti. -/
theorem rho_eq_pseudoHyperbolicExpr (z w : ℂ) : rho z w = pseudoHyperbolicExpr z w := by
  rw [TauCeti.pseudoHyperbolicExpr_comm, rho_eq]

/-- The triangle inequality for `rho` in the disc. -/
theorem rho_le_add {z w u : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) (hu : u ∈ disc) :
    rho z w ≤ rho z u + rho u w := by
  simp only [rho_eq_pseudoHyperbolicExpr]
  exact TauCeti.pseudoHyperbolicExpr_triangle (norm_lt_of_mem hz) (norm_lt_of_mem hw)
    (norm_lt_of_mem hu)

private theorem rho_self (z : ℂ) : rho z z = 0 := by simp [rho]

private theorem rho_nonneg (z w : ℂ) : 0 ≤ rho z w := div_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem setLIntegral_weight {S : Set ℂ} (hS : MeasurableSet S) (hSd : S ⊆ disc)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in S, g w ∂weight α = ∫⁻ w in S, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α) * g w := by
  rw [weight, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ (by fun_prop) _ hS
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), Measure.restrict_restrict hS,
    inter_eq_left.2 hSd]
  rfl

private theorem exponent_pos (hp : 1 ≤ p) (hα : -1 < α) : 0 < (α + 2) / p :=
  div_pos (by linarith) (by linarith)

private theorem norm_normalized (hz : z ∈ disc) :
    ‖normalized p α f z‖ = (1 - ‖z‖ ^ 2) ^ ((α + 2) / p) * ‖f z‖ := by
  rw [normalized, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (one_sub_sq_pos hz).le _)]

private theorem norm_normalized_rpow (hp : 1 ≤ p) (hz : z ∈ disc) :
    ‖normalized p α f z‖ ^ p = (1 - ‖z‖ ^ 2) ^ (α + 2) * ‖f z‖ ^ p := by
  have hA := (one_sub_sq_pos hz).le
  rw [norm_normalized hz, Real.mul_rpow (Real.rpow_nonneg hA _) (norm_nonneg _),
    ← Real.rpow_mul hA, div_mul_cancel₀ _ (by linarith : p ≠ 0)]

/-- The local estimate: `|S f(z)|^p ≤ C ∫_{ρ(z,w) < r} |f|^p (1 - |w|²)^α dm(w)`. -/
theorem exists_normalized_rpow_le (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ f, DifferentiableOn ℂ f disc → ∀ z ∈ disc,
      ‖normalized p α f z‖ₑ ^ p ≤ C * ∫⁻ w in {w ∈ disc | rho z w < r}, ‖f w‖ₑ ^ p ∂weight α := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := (1 - r) / (1 + r) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  set m : ℝ := min (q ^ α) (q⁻¹ ^ α)
  have hm0 : 0 < m :=
    lt_min (Real.rpow_pos_of_pos hq0 _) (Real.rpow_pos_of_pos (inv_pos.2 hq0) _)
  refine ⟨Real.toNNReal (4 / (Real.pi * r ^ 2 * m)), fun f hf z hz ↦ ?_⟩
  set A := 1 - ‖z‖ ^ 2 with hA
  have hA0 : 0 < A := one_sub_sq_pos hz
  set t := r * A / 2 with ht
  have ht0 : 0 < t := by positivity
  have hsub : ball z t ⊆ {w | w ∈ disc ∧ rho z w < r} := by
    simp only [rho_eq]
    exact ball_subset_setOf_pseudoHyperbolicExpr_lt (norm_lt_of_mem hz) hr1.le
  have hd : ball z t ⊆ disc := fun w hw ↦ (hsub hw).1
  have hweight : ∀ w ∈ ball z t, m * A ^ α ≤ (1 - ‖w‖ ^ 2) ^ α := by
    intro w hw
    have hρ : pseudoHyperbolicExpr w z ≤ r := rho_eq z w ▸ (hsub hw).2.le
    have h1 : q * A ≤ 1 - ‖w‖ ^ 2 :=
      mul_one_sub_norm_sq_le_of_pseudoHyperbolicExpr_le (norm_lt_of_mem hz)
        (norm_lt_of_mem (hd hw)) hρ
    have h2 : 1 - ‖w‖ ^ 2 ≤ q⁻¹ * A := by
      rw [hq, inv_div]
      exact one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le (norm_lt_of_mem hz)
        (norm_lt_of_mem (hd hw)) hr1 hρ
    rcases le_or_gt 0 α with h | h
    · calc m * A ^ α ≤ q ^ α * A ^ α := by
            gcongr
            exact min_le_left _ _
        _ = (q * A) ^ α := (Real.mul_rpow hq0.le hA0.le).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 h
    · calc m * A ^ α ≤ q⁻¹ ^ α * A ^ α := by
            gcongr
            exact min_le_right _ _
        _ = (q⁻¹ * A) ^ α := (Real.mul_rpow (inv_nonneg.2 hq0.le) hA0.le).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (one_sub_sq_pos (hd hw)) h2 h.le
  have hsubmean := ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball ht0 (hf.mono hd) hp0.le
  have hint : ENNReal.ofReal (m * A ^ α) * ∫⁻ w in ball z t, ENNReal.ofReal (‖f w‖ ^ p) ≤
      ∫⁻ w in {w | w ∈ disc ∧ rho z w < r}, ‖f w‖ₑ ^ p ∂weight α := by
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [setLIntegral_weight measurableSet_ball hd,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    gcongr
    exact hweight w hw
  have key : ‖normalized p α f z‖ ^ p =
      4 / (Real.pi * r ^ 2 * m) * (m * A ^ α) * (Real.pi * t ^ 2 * ‖f z‖ ^ p) := by
    rw [norm_normalized_rpow hp hz, ← hA, Real.rpow_add hA0, Real.rpow_two, ht]
    field_simp
    ring
  have hK : 0 ≤ 4 / (Real.pi * r ^ 2 * m) := by positivity
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, key,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK, mul_assoc]
  exact mul_le_mul_right ((mul_le_mul_right hsubmean _).trans hint) _

/-- Two points of the disc at pseudohyperbolic distance zero are equal. -/
private theorem eq_of_rho_eq_zero (hz : z ∈ disc) (hw : w ∈ disc) (h : rho z w = 0) : z = w := by
  have hD : 1 - conj z * w ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (norm_lt_of_mem hw).le (norm_lt_of_mem hz)
  rcases div_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 (norm_eq_zero.1 h)
  · exact absurd (norm_eq_zero.1 h) hD

/-- A pseudohyperbolically small distance is a small Euclidean distance. -/
private theorem norm_sub_le_of_rho_le (hz : z ∈ disc) (hw : w ∈ disc) (h : rho z w ≤ 1 / 16) :
    ‖w - z‖ ≤ 16 / 15 * rho z w * (1 - ‖z‖ ^ 2) := by
  have hA0 := one_sub_sq_pos hz
  have h' := norm_sub_le_of_pseudoHyperbolicExpr_le (norm_lt_of_mem hz) (norm_lt_of_mem hw)
    (by linarith : rho z w < 1) (rho_eq z w).ge
  refine h'.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (rho_nonneg z w) hA0.le)
    (by linarith : (0 : ℝ) ≤ 1 / 16 - rho z w)]

/-- The Cauchy estimate for `f z - f w`, when `|f| ≤ M` on the disc `ρ(z, ·) ≤ r / 2`. -/
private theorem norm_sub_le_of_bound_rho (hf : DifferentiableOn ℂ f disc) (hz : z ∈ disc)
    (hw : w ∈ disc) {r M : ℝ} (hr : 0 < r) (hr1 : r < 1) (hsmall : rho z w ≤ r / 16)
    (hsup : ∀ ζ ∈ disc, rho z ζ ≤ r / 2 → ‖f ζ‖ ≤ M) :
    ‖f z - f w‖ ≤ 32 / r * rho z w * M := by
  have hA0 : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
  have hρ0 := rho_nonneg z w
  have hM : 0 ≤ M := (norm_nonneg _).trans (hsup z hz (by rw [rho_self]; positivity))
  have hdist := norm_sub_le_of_rho_le hz hw (by linarith)
  set A := 1 - ‖z‖ ^ 2 with hA
  set ρ := rho z w
  have hnear : ball z (r * A / 4) ⊆ {v | v ∈ disc ∧ rho z v < r / 2} := by
    have h := ball_subset_setOf_pseudoHyperbolicExpr_lt (norm_lt_of_mem hz)
      (by linarith : r / 2 ≤ 1)
    rw [← hA, show r / 2 * A / 2 = r * A / 4 by ring] at h
    simpa only [rho_eq] using h
  have hrA : 0 < r * A := mul_pos hr hA0
  have hR : closedBall z (3 * (r * A) / 16) ⊆ ball z (r * A / 4) :=
    closedBall_subset_ball (by linarith)
  have hRd : closedBall z (3 * (r * A) / 16) ⊆ disc := fun v hv ↦ (hnear (hR hv)).1
  have hdc : DiffContOnCl ℂ f (ball z (3 * (r * A) / 16)) :=
    (hf.mono (closure_ball_subset_closedBall.trans hRd)).diffContOnCl
  have hwmem : w ∈ closedBall z (r * A / 8) := by
    rw [mem_closedBall, dist_eq_norm]
    refine hdist.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hsmall hA0.le]
  have h := norm_sub_le_of_norm_le_closedBall (by linarith : r * A / 8 < 3 * (r * A) / 16) hdc
    (fun v hv ↦ hsup v (hRd hv) (hnear (hR hv)).2.le)
    (mem_closedBall_self (by positivity)) hwmem
  refine h.trans ?_
  rw [norm_sub_rev, show 3 * (r * A) / 16 - r * A / 8 = r * A / 16 by ring]
  calc M / (r * A / 16) * ‖w - z‖ ≤ M / (r * A / 16) * (16 / 15 * ρ * A) := by gcongr
    _ = 16 * 16 / 15 / r * ρ * M := by field_simp
    _ ≤ 32 / r * ρ * M := by gcongr; norm_num

/-- The mean value theorem for `x ↦ x ^ s` near `1`, in homogeneous form. -/
private theorem abs_rpow_sub_rpow_le {s A B ρ : ℝ} (hs0 : 0 < s) (hA0 : 0 < A)
    (hρ : ρ ≤ 1 / 16) (hAB : |B - A| ≤ 3 * ρ * A) :
    |A ^ s - B ^ s| ≤ 3 * (s * max ((1 / 2) ^ (s - 1)) ((3 / 2) ^ (s - 1))) * ρ * A ^ s := by
  set L : ℝ := s * max ((1 / 2) ^ (s - 1)) ((3 / 2) ^ (s - 1))
  have hL0 : 0 ≤ L := mul_nonneg hs0.le (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))
  have hAs : 0 < A ^ s := Real.rpow_pos_of_pos hA0 _
  set x := B / A with hx
  have hx1 : |x - 1| ≤ 3 * ρ := by
    rw [hx, div_sub_one hA0.ne', abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    exact hAB
  have hxmem : x ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have := abs_le.1 hx1
    constructor <;> linarith [this.1, this.2]
  have hmvt : ‖x ^ s - 1 ^ s‖ ≤ L * ‖x - 1‖ := by
    refine (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ ↦ y ^ s) (f' := fun y ↦ s * y ^ (s - 1)) (fun y hy ↦ ?_)
      (fun y hy ↦ ?_) (by norm_num) hxmem
    · have hy0 : (0 : ℝ) < y := by linarith [hy.1]
      exact (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).hasDerivWithinAt
    · have hy0 : (0 : ℝ) < y := by linarith [hy.1]
      rw [Real.norm_of_nonneg (mul_nonneg hs0.le (Real.rpow_nonneg hy0.le _))]
      refine mul_le_mul_of_nonneg_left ?_ hs0.le
      rcases le_or_gt 0 (s - 1) with h | h
      · exact le_max_of_le_right (Real.rpow_le_rpow hy0.le hy.2 h)
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1 h.le)
  rw [Real.one_rpow, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxmem.1
  have hBs : B ^ s = x ^ s * A ^ s := by
    rw [← Real.mul_rpow hx0 hA0.le, hx, div_mul_cancel₀ _ hA0.ne']
  rw [hBs, show A ^ s - x ^ s * A ^ s = (1 - x ^ s) * A ^ s by ring, abs_mul,
    abs_of_pos hAs, abs_sub_comm]
  refine mul_le_mul_of_nonneg_right (hmvt.trans ?_) hAs.le
  exact (mul_le_mul_of_nonneg_left hx1 hL0).trans_eq (by ring)

/-- The variation of `1 - |z|²` between two pseudohyperbolically close points. -/
private theorem abs_one_sub_sq_sub_le (hz : z ∈ disc) (hw : w ∈ disc) (h : rho z w ≤ 1 / 16) :
    |(1 - ‖w‖ ^ 2) - (1 - ‖z‖ ^ 2)| ≤ 3 * rho z w * (1 - ‖z‖ ^ 2) := by
  have hA0 := one_sub_sq_pos hz
  have hρ0 := rho_nonneg z w
  have h1 : |(1 - ‖w‖ ^ 2) - (1 - ‖z‖ ^ 2)| = |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by
    rw [show (1 - ‖w‖ ^ 2) - (1 - ‖z‖ ^ 2) = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖w‖)]
  have h2 : |‖z‖ - ‖w‖| ≤ 16 / 15 * rho z w * (1 - ‖z‖ ^ 2) :=
    (abs_norm_sub_norm_le z w).trans (norm_sub_rev z w ▸ norm_sub_le_of_rho_le hz hw h)
  have h3 : ‖z‖ + ‖w‖ ≤ 2 := by linarith [norm_lt_of_mem hz, norm_lt_of_mem hw]
  rw [h1]
  refine (mul_le_mul h2 h3 (by positivity) (by positivity)).trans ?_
  nlinarith [mul_nonneg hρ0 hA0.le]

/-- The Lipschitz estimate of `S f` at short distance, in terms of a bound `Q` of `|S f|`. -/
private theorem exists_norm_normalized_sub_le_of_small (hs0 : 0 < (α + 2) / p) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) : ∃ K : ℝ, 0 < K ∧ ∀ f, DifferentiableOn ℂ f disc →
      ∀ z ∈ disc, ∀ w ∈ disc, rho z w ≤ r / 16 → ∀ Q : ℝ,
        (∀ ζ ∈ disc, rho z ζ ≤ r / 2 → ‖normalized p α f ζ‖ ≤ Q) →
          ‖normalized p α f z - normalized p α f w‖ ≤ K * rho z w * Q := by
  set s := (α + 2) / p with hs
  set q : ℝ := (1 - r) / (1 + r)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  set L : ℝ := s * max ((1 / 2) ^ (s - 1)) ((3 / 2) ^ (s - 1))
  have hL0 : 0 ≤ L := mul_nonneg hs0.le (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))
  have hqs : 0 < q ^ s := Real.rpow_pos_of_pos hq0 _
  refine ⟨(q ^ s)⁻¹ * (32 / r + 3 * L), by positivity, fun f hf z hz w hw hsmall Q hbound ↦ ?_⟩
  have hρ0 := rho_nonneg z w
  have hρ16 : rho z w ≤ 1 / 16 := by linarith
  have hA0 : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
  have hAs : 0 < (1 - ‖z‖ ^ 2) ^ s := Real.rpow_pos_of_pos hA0 _
  -- the sup of `|f|` near `z`
  set M := (q ^ s)⁻¹ * ((1 - ‖z‖ ^ 2) ^ s)⁻¹ * Q with hM
  have hsup : ∀ ζ ∈ disc, rho z ζ ≤ r / 2 → ‖f ζ‖ ≤ M := by
    intro ζ hζ hzζ
    have h1 := hbound ζ hζ hzζ
    rw [norm_normalized hζ, ← hs] at h1
    have h2 : q * (1 - ‖z‖ ^ 2) ≤ 1 - ‖ζ‖ ^ 2 :=
      mul_one_sub_norm_sq_le_of_pseudoHyperbolicExpr_le (norm_lt_of_mem hz)
        (norm_lt_of_mem hζ) (by rw [← rho_eq]; linarith)
    have h3 : q ^ s * (1 - ‖z‖ ^ 2) ^ s ≤ (1 - ‖ζ‖ ^ 2) ^ s := by
      rw [← Real.mul_rpow hq0.le hA0.le]
      exact Real.rpow_le_rpow (by positivity) h2 hs0.le
    have h4 := (mul_le_mul_of_nonneg_right h3 (norm_nonneg (f ζ))).trans h1
    rw [hM, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (mul_pos hqs hAs), mul_comm]
    exact h4
  have hfw : ‖f w‖ ≤ M := hsup w hw (by linarith)
  have hder := norm_sub_le_of_bound_rho hf hz hw hr hr1 hsmall hsup
  have hpow : |(1 - ‖z‖ ^ 2) ^ s - (1 - ‖w‖ ^ 2) ^ s| ≤
      3 * L * rho z w * (1 - ‖z‖ ^ 2) ^ s :=
    abs_rpow_sub_rpow_le hs0 hA0 hρ16 (abs_one_sub_sq_sub_le hz hw hρ16)
  have hsplit : normalized p α f z - normalized p α f w =
      (((1 - ‖z‖ ^ 2) ^ s : ℝ) : ℂ) * (f z - f w) +
        (((1 - ‖z‖ ^ 2) ^ s - (1 - ‖w‖ ^ 2) ^ s : ℝ) : ℂ) * f w := by
    rw [normalized, normalized, ← hs]
    push_cast
    ring
  calc ‖normalized p α f z - normalized p α f w‖
      ≤ (1 - ‖z‖ ^ 2) ^ s * ‖f z - f w‖ +
          |(1 - ‖z‖ ^ 2) ^ s - (1 - ‖w‖ ^ 2) ^ s| * ‖f w‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hAs.le, Real.norm_eq_abs]
    _ ≤ (1 - ‖z‖ ^ 2) ^ s * (32 / r * rho z w * M) +
          3 * L * rho z w * (1 - ‖z‖ ^ 2) ^ s * M := by gcongr
    _ = (q ^ s)⁻¹ * (32 / r + 3 * L) * rho z w * Q := by
        rw [hM]
        field_simp

/-- The Lipschitz estimate of `S f` for `ρ(z,w) ≤ r / 2`, in terms of a bound `Q` of `|S f|`. -/
private theorem exists_norm_normalized_sub_le (hs0 : 0 < (α + 2) / p) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) : ∃ K : ℝ, 0 < K ∧ ∀ f, DifferentiableOn ℂ f disc →
      ∀ z ∈ disc, ∀ w ∈ disc, rho z w ≤ r / 2 → ∀ Q : ℝ,
        (∀ ζ ∈ disc, rho z ζ ≤ r / 2 → ‖normalized p α f ζ‖ ≤ Q) →
          ‖normalized p α f z - normalized p α f w‖ ≤ K * rho z w * Q := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_normalized_sub_le_of_small hs0 hr hr1
  refine ⟨K + 32 / r, by positivity, fun f hf z hz w hw hρ Q hbound ↦ ?_⟩
  have hρ0 := rho_nonneg z w
  have h1 := hbound z hz (by rw [rho_self]; positivity)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans h1
  rcases le_or_gt (rho z w) (r / 16) with hsmall | hbig
  · refine (hK f hf z hz w hw hsmall Q hbound).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h2 := hbound w hw hρ
  have h32 : 2 ≤ 32 / r * rho z w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  calc ‖normalized p α f z - normalized p α f w‖ ≤ Q + Q := (norm_sub_le _ _).trans
        (add_le_add h1 h2)
    _ = 2 * Q := (two_mul Q).symm
    _ ≤ (32 / r * rho z w) * Q := by gcongr
    _ ≤ (K + 32 / r) * rho z w * Q := by
      gcongr
      exact le_add_of_nonneg_left hK0.le

/-- The local Lipschitz estimate, for `ρ(z,w) ≤ r / 2`. -/
theorem exists_normalized_sub_rpow_le (hp : 1 ≤ p) (hα : -1 < α) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) : ∃ C : ℝ≥0, ∀ f, DifferentiableOn ℂ f disc → ∀ z ∈ disc, ∀ w ∈ disc,
      rho z w ≤ r / 2 → ‖normalized p α f z - normalized p α f w‖ₑ ^ p ≤
        C * ENNReal.ofReal (rho z w) ^ p *
          ∫⁻ ζ in {ζ ∈ disc | rho z ζ < r}, ‖f ζ‖ₑ ^ p ∂weight α := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, hC₁⟩ := exists_normalized_rpow_le hp (half_pos hr) (by linarith : r / 2 < 1)
  obtain ⟨K, hK0, hK⟩ := exists_norm_normalized_sub_le (exponent_pos hp hα) hr hr1
  -- the constant is `K ^ p * (C₁ + 1)`, which is not zero
  refine ⟨Real.toNNReal (K ^ p * (C₁ + 1)), fun f hf z hz w hw hρ ↦ ?_⟩
  set I := ∫⁻ ζ in {ζ ∈ disc | rho z ζ < r}, ‖f ζ‖ₑ ^ p ∂weight α with hI
  have hρ0 : 0 ≤ rho z w := rho_nonneg z w
  rcases hρ0.eq_or_lt with h0 | hρpos
  · simp [eq_of_rho_eq_zero hz hw h0.symm, rho_self, ENNReal.zero_rpow_of_pos hp0]
  have hC0 : (Real.toNNReal (K ^ p * (C₁ + 1)) : ℝ≥0∞) ≠ 0 := by
    have : 0 < K ^ p * (C₁ + 1) := mul_pos (Real.rpow_pos_of_pos hK0 _) (by positivity)
    exact ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 this).ne'
  rcases eq_or_ne I ∞ with htop | htop
  · have h1 : ENNReal.ofReal (rho z w) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρpos) ENNReal.ofReal_ne_top).ne'
    rw [htop, ENNReal.mul_top (mul_ne_zero hC0 h1)]
    exact le_top
  set Q := (C₁ * I.toReal) ^ p⁻¹
  have hQ0 : 0 ≤ Q := by positivity
  -- the values near `z` are controlled by the integral over `ρ(z, ·) < r`
  have hbound : ∀ ζ ∈ disc, rho z ζ ≤ r / 2 → ‖normalized p α f ζ‖ ≤ Q := by
    intro ζ hζ hzζ
    have hsub : {v | v ∈ disc ∧ rho ζ v < r / 2} ⊆ {v | v ∈ disc ∧ rho z v < r} := by
      rintro v ⟨hv, h⟩
      exact ⟨hv, (rho_le_add hz hv hζ).trans_lt (by linarith)⟩
    have h := (hC₁ f hf ζ hζ).trans (mul_le_mul_right (lintegral_mono_set hsub) _)
    rw [← hI, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp0).2 h
  have hmain := hK f hf z hz w hw hρ Q hbound
  set ρ := rho z w
  have hQp : Q ^ p = C₁ * I.toReal := Real.rpow_inv_rpow (by positivity) hp0.ne'
  have hfin : ‖normalized p α f z - normalized p α f w‖ ^ p ≤
      K ^ p * (C₁ + 1) * ρ ^ p * I.toReal := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hmain hp0.le).trans ?_
    rw [Real.mul_rpow (mul_nonneg hK0.le hρ0) hQ0, Real.mul_rpow hK0.le hρ0, hQp]
    have : 0 ≤ K ^ p * ρ ^ p * I.toReal := by positivity
    calc K ^ p * ρ ^ p * (C₁ * I.toReal) = C₁ * (K ^ p * ρ ^ p * I.toReal) := by ring
      _ ≤ (C₁ + 1) * (K ^ p * ρ ^ p * I.toReal) := by gcongr; linarith
      _ = K ^ p * (C₁ + 1) * ρ ^ p * I.toReal := by ring
  have hc : 0 ≤ K ^ p * (C₁ + 1) := by positivity
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  refine (ENNReal.ofReal_le_ofReal hfin).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg hρ0 _)), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_toReal htop, ENNReal.ofReal_rpow_of_nonneg hρ0 hp0.le]
  rfl

/-- A holomorphic function on the disc is a.e. strongly measurable for the weight. -/
theorem aestronglyMeasurable_weight {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) (α : ℝ) :
    AEStronglyMeasurable f (weight α) :=
  (hf.continuousOn.aestronglyMeasurable measurableSet_ball).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The integral of `|f|^p` against the weight is the `p`-th power of the norm. -/
theorem lintegral_enorm_rpow_eq (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂weight α = bergmanNorm p α f ^ p := by
  have hp0 : 0 < p := by linarith
  rw [bergmanNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top (aestronglyMeasurable_weight hf α),
    ENNReal.toReal_ofReal hp0.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- **Lemma 6.2.** -/
theorem lemma6_2 (hp : 1 ≤ p) (hα : -1 < α) : ∃ K : ℝ, ∀ f, MemBergman p α f →
    ∀ z ∈ disc, ∀ w ∈ disc, ‖normalized p α f z - normalized p α f w‖ ≤
      K * rho z w * (bergmanNorm p α f).toReal := by
  have hp0 : 0 < p := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12' : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C₀, hC₀⟩ := exists_normalized_rpow_le hp h12 h12'
  obtain ⟨C₁, hC₁⟩ := exists_normalized_sub_rpow_le hp hα h12 h12'
  set a : ℝ := (C₀ : ℝ) ^ p⁻¹
  set b : ℝ := (C₁ : ℝ) ^ p⁻¹ with hb
  have : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨8 * a + b, fun f hf z hz w hw ↦ ?_⟩
  set N := (bergmanNorm p α f).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hρ0 : 0 ≤ rho z w := by
    rw [rho]
    positivity
  have hle : ∀ S : Set ℂ, ∫⁻ ζ in S, ‖f ζ‖ₑ ^ p ∂weight α ≤ ENNReal.ofReal (N ^ p) := by
    intro S
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_enorm_rpow_eq hp hf.1, ← ENNReal.ofReal_rpow_of_nonneg hN0 hp0.le,
      ENNReal.ofReal_toReal hf.2.ne]
  have hroot : ∀ (x y : ℝ) (c : ℝ≥0), 0 ≤ x → 0 ≤ y → x ^ p ≤ c * y ^ p →
      x ≤ (c : ℝ) ^ p⁻¹ * y := by
    intro x y c hx hy h
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (inv_nonneg.2 hp0.le)
    rwa [Real.rpow_rpow_inv hx hp0.ne', Real.mul_rpow c.coe_nonneg (Real.rpow_nonneg hy _),
      Real.rpow_rpow_inv hy hp0.ne'] at h'
  have hpt : ∀ v ∈ disc, ‖normalized p α f v‖ ≤ a * N := by
    intro v hv
    refine hroot _ _ _ (norm_nonneg _) hN0 ?_
    have h := (hC₀ f hf.1 v hv).trans (mul_le_mul_right (hle _) _)
    rwa [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₀.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rcases le_or_gt (rho z w) (1 / 4) with hsmall | hbig
  · have h := (hC₁ f hf.1 z hz w hw (hsmall.trans_eq (by norm_num))).trans
      (mul_le_mul_right (hle _) _)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg hρ0 hp0.le,
      ← ENNReal.ofReal_mul C₁.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg C₁.coe_nonneg (Real.rpow_nonneg hρ0 _)),
      ENNReal.ofReal_le_ofReal_iff (by positivity), mul_assoc,
      ← Real.mul_rpow hρ0 hN0] at h
    refine (hroot _ _ _ (norm_nonneg _) (mul_nonneg hρ0 hN0) h).trans ?_
    rw [← hb, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (mul_nonneg hρ0 hN0)
  · calc ‖normalized p α f z - normalized p α f w‖ ≤ a * N + a * N :=
          (norm_sub_le _ _).trans (add_le_add (hpt z hz) (hpt w hw))
      _ = 8 * a * (1 / 4) * N := by ring
      _ ≤ (8 * a + b) * rho z w * N := by
          gcongr
          exact le_add_of_nonneg_right hb0

/-! ### Invariance -/

/-- The factor `(1 - |z|²)^{(α+2)/p} (1 - z̄ w)^{-2(α+2)/p}` of the isometry given by `φ_z`. -/
private noncomputable def factor (p α : ℝ) (z w : ℂ) : ℂ :=
  (((1 - ‖z‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
    (1 - conj z * w) ^ ((-(2 * ((α + 2) / p)) : ℝ) : ℂ)

private noncomputable def transform (p α : ℝ) (z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  factor p α z w * f (mobius z w)

/-- `mobius z` is the involution `discInvolution z` of `AnalysisToolkit`. -/
theorem mobius_eq_discInvolution (z : ℂ) : mobius z = discInvolution z := rfl

/-- The automorphism `mobius z` maps the disc to itself. -/
theorem mapsTo_mobius {z : ℂ} (hz : z ∈ disc) : MapsTo (mobius z) disc disc :=
  mapsTo_discInvolution (norm_lt_of_mem hz)

/-- The automorphism `mobius z` is an involution of the disc. -/
theorem mobius_mobius_disc (hz : z ∈ disc) (hw : w ∈ disc) : mobius z (mobius z w) = w :=
  discInvolution_discInvolution (norm_lt_of_mem hz) (norm_lt_of_mem hw).le

private theorem den_ne_zero (hz : z ∈ disc) (hw : w ∈ disc) : 1 - conj z * w ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (norm_lt_of_mem hw).le (norm_lt_of_mem hz)

private theorem mem_slitPlane (hz : z ∈ disc) (hw : w ∈ disc) :
    1 - conj z * w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1 : ‖conj z * w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg w, norm_lt_of_mem hz, norm_lt_of_mem hw]
  have h2 := (Complex.re_le_norm (conj z * w)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]
  linarith

private theorem factor_ne_zero (hz : z ∈ disc) (hw : w ∈ disc) : factor p α z w ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2
    (Real.rpow_pos_of_pos (one_sub_sq_pos hz) _).ne') ?_
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (den_ne_zero hz hw)

/-- `|factor(w)| (1 - |w|²)^s = (1 - |φ_z w|²)^s`. -/
private theorem norm_factor_mul (hz : z ∈ disc) (hw : w ∈ disc) :
    ‖factor p α z w‖ * (1 - ‖w‖ ^ 2) ^ ((α + 2) / p) =
      (1 - ‖mobius z w‖ ^ 2) ^ ((α + 2) / p) := by
  set s := (α + 2) / p with hs
  have hA := one_sub_sq_pos hz
  have hB := one_sub_sq_pos hw
  have hD : 0 < ‖1 - conj z * w‖ := norm_pos_iff.2 (den_ne_zero hz hw)
  have h : 1 - ‖mobius z w‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj z * w‖ ^ 2 :=
    one_sub_norm_sq_discInvolution (den_ne_zero hz hw)
  rw [h, factor, norm_mul, Complex.norm_cpow_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hA.le _), ← hs,
    Real.div_rpow (mul_nonneg hA.le hB.le) (sq_nonneg _), Real.mul_rpow hA.le hB.le,
    Real.rpow_neg hD.le, Real.rpow_mul hD.le, Real.rpow_two]
  ring

private theorem norm_normalized_transform (hz : z ∈ disc) (hw : w ∈ disc) :
    ‖normalized p α (transform p α z f) w‖ = ‖normalized p α f (mobius z w)‖ := by
  rw [norm_normalized hw, norm_normalized (mapsTo_mobius hz hw), transform, norm_mul,
    ← norm_factor_mul hz hw]
  ring

private theorem differentiableOn_transform (hz : z ∈ disc) (hf : DifferentiableOn ℂ f disc) :
    DifferentiableOn ℂ (transform p α z f) disc := by
  refine DifferentiableOn.mul (DifferentiableOn.const_mul ?_ _)
    (hf.comp (differentiableOn_discInvolution (norm_lt_of_mem hz)) fun w hw ↦ mapsTo_mobius hz hw)
  exact DifferentiableOn.cpow (by fun_prop) (differentiableOn_const _)
    fun w hw ↦ mem_slitPlane hz hw

private theorem lintegral_weight_eq_hyperbolicArea (hp : 1 ≤ p) (f : ℂ → ℂ) :
    ∫⁻ w, ‖f w‖ₑ ^ p ∂weight α = ∫⁻ w, ‖normalized p α f w‖ₑ ^ p ∂hyperbolicArea := by
  have hp0 : 0 < p := by linarith
  rw [lintegral_hyperbolicArea, ← setLIntegral_univ,
    show (weight α).restrict univ = (weight α).restrict disc by
      rw [Measure.restrict_univ, weight, restrict_withDensity measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_self],
    setLIntegral_weight measurableSet_ball subset_rfl]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have hB := one_sub_sq_pos hw
  have h : (1 - ‖w‖ ^ 2) ^ α * ‖f w‖ ^ p =
      (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * ‖normalized p α f w‖ ^ p := by
    rw [norm_normalized_rpow hp hw, Real.rpow_add hB, Real.rpow_two]
    field_simp
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _), ← ENNReal.ofReal_mul (sq_nonneg _), h]

private theorem bergmanNorm_transform (hp : 1 ≤ p) (hz : z ∈ disc)
    (hf : DifferentiableOn ℂ f disc) :
    bergmanNorm p α (transform p α z f) = bergmanNorm p α f := by
  have hp0 : 0 < p := by linarith
  refine ENNReal.rpow_left_injective hp0.ne' (?_ : _ ^ p = _ ^ p)
  rw [← lintegral_enorm_rpow_eq hp (differentiableOn_transform hz hf),
    ← lintegral_enorm_rpow_eq hp hf,
    lintegral_weight_eq_hyperbolicArea hp, lintegral_weight_eq_hyperbolicArea hp f,
    ← lintegral_hyperbolicArea_comp_discInvolution (norm_lt_of_mem hz)
      fun w ↦ ‖normalized p α f w‖ₑ ^ p]
  refine lintegral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun w hw ↦ ?_)
  simp only [← ofReal_norm, norm_normalized_transform hz hw, mobius_eq_discInvolution]

private theorem memBergman_transform (hp : 1 ≤ p) (hz : z ∈ disc) (hf : MemBergman p α f) :
    MemBergman p α (transform p α z f) :=
  ⟨differentiableOn_transform hz hf.1, (bergmanNorm_transform hp hz hf.1).trans_lt hf.2⟩

/-- Invariance: `T f (w) = ((1 - |z|²) / (1 - z̄ w)²)^{(α+2)/p} f(φ_z(w))` has the norm of `f`, and
its normalized modulus at `w` is the one of `f` at `φ_z(w) = (z - w) / (1 - z̄ w)`. -/
theorem exists_transform (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ disc) {f : ℂ → ℂ}
    (hf : MemBergman p α f) : ∃ g, MemBergman p α g ∧ bergmanNorm p α g = bergmanNorm p α f ∧
      ∀ w ∈ disc, ‖normalized p α g w‖ = ‖normalized p α f (mobius z w)‖ :=
  ⟨transform p α z f, memBergman_transform hp hz hf, bergmanNorm_transform hp hz hf.1,
    fun _ hw ↦ norm_normalized_transform hz hw⟩

/-- The constant of interpolation is invariant under the automorphisms of the disc. -/
theorem InterpolatesWith.image_mobius (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ disc)
    {Γ : Set ℂ} (hΓ : Γ ⊆ disc) {M : ℝ≥0} (h : InterpolatesWith p α Γ M) :
    InterpolatesWith p α (mobius z '' Γ) M := by
  intro c hc
  set d : ℂ → ℂ := fun a ↦ c (mobius z a) / factor p α z (mobius z a) with hd
  have hinj : InjOn (mobius z) Γ := fun a ha b hb hab ↦ by
    rw [← mobius_mobius_disc hz (hΓ ha), hab, mobius_mobius_disc hz (hΓ hb)]
  have hseq : seqNorm p α Γ d = seqNorm p α (mobius z '' Γ) c := by
    rw [seqNorm, seqNorm, tsum_image
      (fun b ↦ ENNReal.ofReal (‖c b‖ ^ p * (1 - ‖b‖ ^ 2) ^ (α + 2))) hinj]
    congr 1
    refine tsum_congr fun a ↦ congrArg ENNReal.ofReal ?_
    have ha := hΓ a.property
    have hw := mapsTo_mobius hz ha
    have key : ‖normalized p α d a‖ = ‖normalized p α c (mobius z a)‖ := by
      rw [norm_normalized ha, norm_normalized hw]
      have h1 := norm_factor_mul (p := p) (α := α) hz hw
      rw [mobius_mobius_disc hz ha] at h1
      have h2 : ‖factor p α z (mobius z a)‖ ≠ 0 := norm_ne_zero_iff.2 (factor_ne_zero hz hw)
      rw [← h1, hd]
      simp only [norm_div]
      field_simp
    have hk := congrArg (· ^ p) key
    simp only [norm_normalized_rpow hp ha, norm_normalized_rpow hp hw] at hk
    rw [mul_comm, hk, mul_comm]
  obtain ⟨F, hF, hFd, hFn⟩ := h d (hseq ▸ hc)
  refine ⟨transform p α z F, memBergman_transform hp hz hF, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have hw := mapsTo_mobius hz (hΓ ha)
    rw [transform, mobius_mobius_disc hz (hΓ ha), hFd a ha, hd]
    exact mul_div_cancel₀ _ (factor_ne_zero hz hw)
  · rwa [bergmanNorm_transform hp hz hF.1, ← hseq]

end Tesi.Bergman
