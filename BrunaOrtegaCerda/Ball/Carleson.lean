/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Basic
public import BrunaOrtegaCerda.Domain.Boundary

/-!
# Carleson measures on the unit ball and condition (3) (M10)

See `blueprint/M10_Theorem35.md` §2.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

`ν = δ dμ` is Carleson on `B = B(0, 1)` (`IsCarlesonOn`) iff condition (3) holds:
`∫_{|x−y| ≥ λδ(x)} δ(x)δ(y)/|x − y|ⁿ dμ(y) ≤ C` for `x ∈ B` (the "simple doubling argument" of
p. 581, here with explicit constants and for every `0 < λ < 1`).

* `lintegral_compl_ball_edist_rpow_le`: tail integral `∫_{|x−y| ≥ ρ} |x − y|^{−s} dν ≲ ρ^{a−s}`
  from `ν(B(x, t)) ≤ K t^a` (`t ≥ ρ`, `a < s`), by dyadic annuli (any measure `ν`).
* `IsCarlesonOn.exists_measure_ball_inter_le`: Carleson bounds for balls centred at interior
  points of radius `≥ κδ(x)`.
* `cond3_of_isCarlesonOn`, `isCarlesonOn_of_cond3`, `isCarlesonOn_iff_cond3`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Tail integral** (dyadic annuli): if `ν(B(x, t)) ≤ K t^a` for all `t ≥ ρ`, with `ρ > 0`,
`a < s`, `0 ≤ s`, `K ≥ 0`, then
`∫_{|x−y| ≥ ρ} |x − y|^{−s} dν(y) ≤ 2^a/(1 − 2^{a−s}) · K ρ^{a−s}`. -/
theorem lintegral_compl_ball_edist_rpow_le {ν : Measure E} {x : E} {ρ K a s : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (has : a < s) (hK : 0 ≤ K)
    (h : ∀ t, ρ ≤ t → ν (ball x t) ≤ ENNReal.ofReal (K * t ^ a)) :
    ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) ∂ν ≤
      ENNReal.ofReal ((2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (a - s)) * K * ρ ^ (a - s)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hind : ∀ r : ℝ, (Iio r).indicator (1 : ℝ → ℝ≥0∞) ∘ (fun y ↦ dist x y) =
      (ball x r).indicator 1 := by
    intro r
    ext y
    simp [indicator, mem_ball, dist_comm]
  have hmeas : ∀ r : ℝ, Measurable fun y : E ↦ (Iio r).indicator (1 : ℝ → ℝ≥0∞) (dist x y) := by
    intro r
    have h1 : Measurable ((Iio r).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator measurableSet_Iio
    have h2 : Measurable fun y : E ↦ dist x y := (continuous_const.dist continuous_id).measurable
    exact h1.comp h2
  have key : ∀ k : ℕ, ((2 : ℝ) ^ k * ρ) ^ (-s) * (K * ((2 : ℝ) ^ (k + 1) * ρ) ^ a) =
      K * 2 ^ a * ρ ^ (a - s) * ((2 : ℝ) ^ (a - s)) ^ k := by
    intro k
    have e1 : ((2 : ℝ) ^ k * ρ) ^ (-s) = (2 : ℝ) ^ (-s * k) * ρ ^ (-s) := by
      rw [Real.mul_rpow (by positivity) hρ.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
      ring_nf
    have e2 : ((2 : ℝ) ^ (k + 1) * ρ) ^ a = (2 : ℝ) ^ (a * (k + 1)) * ρ ^ a := by
      rw [Real.mul_rpow (by positivity) hρ.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
      push_cast
      ring_nf
    have e3 : ((2 : ℝ) ^ (a - s)) ^ k = (2 : ℝ) ^ ((a - s) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    have e4 : ρ ^ (a - s) = ρ ^ a * ρ ^ (-s) := by
      rw [sub_eq_add_neg, Real.rpow_add hρ]
    have e5 : (2 : ℝ) ^ (-s * k) * 2 ^ (a * (k + 1)) = 2 ^ a * 2 ^ ((a - s) * k) := by
      rw [← Real.rpow_add h2, ← Real.rpow_add h2]
      congr 1
      ring
    rw [e1, e2, e3, e4]
    calc (2 : ℝ) ^ (-s * k) * ρ ^ (-s) * (K * ((2 : ℝ) ^ (a * (k + 1)) * ρ ^ a))
        = K * ((2 : ℝ) ^ (-s * k) * 2 ^ (a * (k + 1))) * ρ ^ (-s) * ρ ^ a := by ring
      _ = _ := by rw [e5]; ring
  have hq1 : (2 : ℝ) ^ (a - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 ≤ (2 : ℝ) ^ (a - s) := Real.rpow_nonneg h2.le _
  have hA : 0 ≤ K * 2 ^ a * ρ ^ (a - s) :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg h2.le _)) (Real.rpow_nonneg hρ.le _)
  calc ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) ∂ν
      ≤ ∫⁻ y in (ball x ρ)ᶜ, ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) *
        (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
        have hρd : ρ ≤ dist x y := by
          simpa [mem_ball, dist_comm, not_lt] using hy
        rw [edist_dist]
        exact ofReal_rpow_neg_le_tsum_Iio hs hρ hρd
    _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) *
        ∫⁻ y in (ball x ρ)ᶜ, (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞)
          (dist x y) ∂ν := by
        rw [lintegral_tsum fun k ↦ ((hmeas _).const_mul _).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_const_mul _ (hmeas _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (K * 2 ^ a * ρ ^ (a - s) * ((2 : ℝ) ^ (a - s)) ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hk : ρ ≤ (2 : ℝ) ^ (k + 1) * ρ :=
          le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
        have h1 : ∫⁻ y in (ball x ρ)ᶜ, (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator
            (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν ≤ ν (ball x ((2 : ℝ) ^ (k + 1) * ρ)) := by
          calc _ ≤ ∫⁻ y, (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator
                (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν := setLIntegral_le_lintegral _ _
            _ = ν (ball x ((2 : ℝ) ^ (k + 1) * ρ)) := by
                have := congrFun (hind ((2 : ℝ) ^ (k + 1) * ρ))
                simp only [Function.comp_apply] at this
                simp_rw [this]
                exact lintegral_indicator_one measurableSet_ball
        calc ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) * ∫⁻ y in (ball x ρ)ᶜ,
              (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν
            ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) *
              ENNReal.ofReal (K * ((2 : ℝ) ^ (k + 1) * ρ) ^ a) :=
              mul_le_mul' le_rfl (h1.trans (h _ hk))
          _ = _ := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), key]
    _ = ENNReal.ofReal (2 ^ a / (1 - 2 ^ (a - s)) * K * ρ ^ (a - s)) := by
        rw [tsum_ofReal_mul_geometric hA hq0 hq1]
        congr 1
        ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ball_ne_univ [Nontrivial E] : ball (0 : E) 1 ≠ univ := by
  obtain ⟨z, hz⟩ := exists_norm_eq E (zero_le_two : (0 : ℝ) ≤ 2)
  intro h
  have : z ∈ ball (0 : E) 1 := h ▸ mem_univ z
  rw [mem_ball_zero_iff, hz] at this
  linarith

omit [BorelSpace E] in
/-- Carleson bounds for balls centred at interior points: if `ν` is Carleson on `B` and
`κ > 0`, then `ν(B(x, t) ∩ B) ≤ C tⁿ⁻¹` for `x ∈ B` and `t ≥ κδ(x)`
(`B(x, t) ⊆ B(ξ, (1 + κ⁻¹) t)` for a nearest boundary point `ξ`). -/
theorem IsCarlesonOn.exists_measure_ball_inter_le [Nontrivial E] {ν : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1) ν) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E) 1, ∀ t : ℝ, κ * bdist (ball (0 : E) 1) x ≤ t →
      ν (ball x t ∩ ball (0 : E) 1) ≤ ENNReal.ofReal (C * t ^ ((finrank ℝ E : ℝ) - 1)) := by
  obtain ⟨C₀, hC₀⟩ := h
  have hne := ball_ne_univ (E := E)
  refine ⟨max C₀ 0 * (1 + κ⁻¹) ^ ((finrank ℝ E : ℝ) - 1), by positivity, ?_⟩
  intro x hx t ht
  have hd : 0 < bdist (ball (0 : E) 1) x := bdist_pos isOpen_ball hne hx
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hκ hd) ht
  obtain ⟨ξ, hξ, hdist⟩ := exists_mem_frontier_dist_eq_bdist hne hx
  have h1 : bdist (ball (0 : E) 1) x ≤ κ⁻¹ * t := by
    calc bdist (ball (0 : E) 1) x = κ⁻¹ * (κ * bdist (ball (0 : E) 1) x) := by field_simp
      _ ≤ κ⁻¹ * t := mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hκ.le)
  have hsub : ball x t ⊆ ball ξ ((1 + κ⁻¹) * t) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y ξ ≤ dist y x + dist x ξ := dist_triangle _ _ _
      _ < t + bdist (ball (0 : E) 1) x := by rw [hdist]; linarith
      _ ≤ t + κ⁻¹ * t := by linarith
      _ = (1 + κ⁻¹) * t := by ring
  calc ν (ball x t ∩ ball (0 : E) 1) ≤ ν (ball ξ ((1 + κ⁻¹) * t) ∩ ball (0 : E) 1) :=
        measure_mono (inter_subset_inter_left _ hsub)
    _ ≤ ENNReal.ofReal (C₀ * ((1 + κ⁻¹) * t) ^ ((finrank ℝ E : ℝ) - 1)) :=
        hC₀ ξ hξ _ (by positivity)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) ht0.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg ht0.le _)

omit [FiniteDimensional ℝ E] in
/-- If `δ dμ` is Carleson on `B`, then `∫_B δ dμ < ∞` (`B ⊆ B(ξ, 2)` for any `ξ ∈ ∂B`). -/
theorem lintegral_bdist_lt_top_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ < ∞ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨ξ₀, hξ₀⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hξ : ξ₀ ∈ frontier (ball (0 : E) 1) := by
    rw [frontier_ball 0 one_ne_zero]
    simpa using hξ₀
  have hsub : ball (0 : E) 1 ⊆ ball ξ₀ 2 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - ξ₀‖ ≤ ‖y‖ + ‖ξ₀‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have := hC ξ₀ hξ 2 two_pos
  rw [inter_eq_right.2 hsub, withDensity_apply _ measurableSet_ball] at this
  exact lt_of_le_of_lt this ENNReal.ofReal_lt_top

/-- **Carleson ⇒ (3)**: if `δ dμ` is Carleson on `B` and `0 < λ < 1`, then
`∫_{B ∖ B(x, λδ(x))} δ(x) δ(y) |x − y|^{−n} dμ(y) ≤ C` for all `x ∈ B`. -/
theorem cond3_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨hl0, hl1⟩ := hlam
  obtain ⟨Cg, hCg0, hCg⟩ := hcarl.exists_measure_ball_inter_le hl0
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  refine ⟨2 ^ finrank ℝ E * Cg / lam, fun x hx ↦ ?_⟩
  set ν := μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y) with hν
  set d := bdist (ball (0 : E) 1) x
  have hd0 : 0 < d := bdist_pos isOpen_ball ball_ne_univ hx
  have hmδ : Measurable fun y : E ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y) :=
    ENNReal.measurable_ofReal.comp (measurable_bdist _)
  have hmk : Measurable fun y : E ↦ edist x y ^ (-(finrank ℝ E : ℝ)) :=
    (measurable_const.edist measurable_id).pow_const _
  have hstep1 : ∫⁻ y in ball (0 : E) 1 \ ball x (lam * d),
      ENNReal.ofReal d * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
        edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ =
      ENNReal.ofReal d * ∫⁻ y in (ball x (lam * d))ᶜ, edist x y ^ (-(finrank ℝ E : ℝ))
        ∂(ν.restrict (ball (0 : E) 1)) := by
    have e1 : ∫⁻ y in (ball x (lam * d))ᶜ, edist x y ^ (-(finrank ℝ E : ℝ))
        ∂(ν.restrict (ball (0 : E) 1)) = ∫⁻ y in ball (0 : E) 1 \ ball x (lam * d),
          ENNReal.ofReal (bdist (ball (0 : E) 1) y) * edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ := by
      rw [Measure.restrict_restrict measurableSet_ball.compl, hν,
        setLIntegral_withDensity_eq_setLIntegral_mul μ hmδ hmk
          (measurableSet_ball.compl.inter measurableSet_ball)]
      rw [sdiff_eq, inter_comm]
      rfl
    rw [e1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [mul_assoc]
  have hstep2 : ∫⁻ y in (ball x (lam * d))ᶜ, edist x y ^ (-(finrank ℝ E : ℝ))
      ∂(ν.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) - 1) /
        (1 - (2 : ℝ) ^ ((finrank ℝ E : ℝ) - 1 - finrank ℝ E)) * Cg *
          (lam * d) ^ ((finrank ℝ E : ℝ) - 1 - finrank ℝ E)) := by
    refine lintegral_compl_ball_edist_rpow_le (mul_pos hl0 hd0) (by linarith) (by linarith) hCg0
      fun t ht ↦ ?_
    rw [Measure.restrict_apply measurableSet_ball]
    exact hCg x hx t ht
  have hexp : (finrank ℝ E : ℝ) - 1 - finrank ℝ E = -1 := by ring
  rw [hstep1]
  refine (mul_le_mul' le_rfl hstep2).trans ?_
  rw [← ENNReal.ofReal_mul hd0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hexp, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_sub_one (by norm_num),
    Real.rpow_natCast]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- Basic consequence of (3): the `ν`-mass of a subset `S` of `(B ∖ B(p, λδ(p))) ∩ B(p, R)` is
at most `C / (δ(p) R^{−n})`. -/
private theorem withDensity_le_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ} {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {p : E} (hp : p ∈ ball (0 : E) 1) {R : ℝ} (hR : 0 < R) {S : Set E}
    (hS : S ⊆ (ball (0 : E) 1 \ ball p (lam * bdist (ball (0 : E) 1) p)) ∩ ball p R) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) S ≤
      ENNReal.ofReal (C / (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ)))) := by
  set T := (ball (0 : E) 1 \ ball p (lam * bdist (ball (0 : E) 1) p)) ∩ ball p R
  have hT : MeasurableSet T :=
    (measurableSet_ball.diff measurableSet_ball).inter measurableSet_ball
  have hd : 0 < bdist (ball (0 : E) 1) p := bdist_pos isOpen_ball ball_ne_univ hp
  have hpos : 0 < bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ)) :=
    mul_pos hd (Real.rpow_pos_of_pos hR _)
  have h1 : ENNReal.ofReal (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ))) *
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) T ≤ ENNReal.ofReal C := by
    rw [withDensity_apply _ hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y in T, ENNReal.ofReal (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ))) *
            ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ
        ≤ ∫⁻ y in T, ENNReal.ofReal (bdist (ball (0 : E) 1) p) *
            ENNReal.ofReal (bdist (ball (0 : E) 1) y) * edist p y ^ (-(finrank ℝ E : ℝ)) ∂μ := by
          refine setLIntegral_mono' hT fun y hy ↦ ?_
          have hedist : edist p y ≤ ENNReal.ofReal R := by
            have : dist y p < R := mem_ball.1 hy.2
            rw [edist_dist, dist_comm]
            exact ENNReal.ofReal_le_ofReal this.le
          have hle := ennreal_rpow_le_rpow_of_nonpos hedist
            (neg_nonpos.2 (Nat.cast_nonneg (finrank ℝ E)))
          rw [ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_rpow_of_pos hR, mul_right_comm]
          exact mul_le_mul' le_rfl hle
      _ ≤ ∫⁻ y in ball (0 : E) 1 \ ball p (lam * bdist (ball (0 : E) 1) p),
            ENNReal.ofReal (bdist (ball (0 : E) 1) p) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
              edist p y ^ (-(finrank ℝ E : ℝ)) ∂μ := lintegral_mono_set inter_subset_left
      _ ≤ ENNReal.ofReal C := hC p hp
  have hne0 : ENNReal.ofReal (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hpos).ne'
  calc (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) S
      ≤ (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) T := measure_mono hS
    _ = (ENNReal.ofReal (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ))))⁻¹ *
        (ENNReal.ofReal (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ))) *
          (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) T) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ))))⁻¹ *
        ENNReal.ofReal C := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (C / (bdist (ball (0 : E) 1) p * R ^ (-(finrank ℝ E : ℝ)))) := by
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le),
          inv_mul_eq_div, mul_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The geometry of the second piece in `measure_ball_inter_le_of_cond3`: if `‖x‖ = 1 − r`,
`|x' − x| = (1 − κ) r`, `δ(x') = κ r` and `1 − κ − λ = λκ`, then
`B(x, λr) ⊆ (B ∖ B(x', λ δ(x'))) ∩ B(x', 2r)`. -/
private theorem ball_subset_cond3_region {lam κ r : ℝ} (hl1 : lam < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκid : 1 - κ - lam = lam * κ) (hr0 : 0 < r) {x x' : E} (hxn : ‖x‖ = 1 - r)
    (hδx' : bdist (ball (0 : E) 1) x' = κ * r) (hxx' : dist x' x = (1 - κ) * r) :
    ball x (lam * r) ⊆
      (ball (0 : E) 1 \ ball x' (lam * bdist (ball (0 : E) 1) x')) ∩ ball x' (2 * r) := by
  intro y hy
  rw [mem_ball] at hy
  have hyB : y ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff]
    have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      calc ‖y‖ = ‖x + (y - x)‖ := by simp
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
    rw [← dist_eq_norm] at this
    nlinarith
  refine ⟨⟨hyB, ?_⟩, ?_⟩
  · rw [mem_ball, not_lt, hδx']
    calc lam * (κ * r) = (1 - κ) * r - lam * r := by nlinarith
      _ ≤ dist x' x - dist y x := by rw [hxx']; linarith
      _ ≤ dist y x' := by
        have := dist_triangle x' y x
        rw [dist_comm y x']
        linarith
  · rw [mem_ball]
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
      _ < lam * r + (1 - κ) * r := by rw [dist_comm x x', hxx']; linarith
      _ ≤ 2 * r := by nlinarith

omit [FiniteDimensional ℝ E] in
/-- (3) ⇒ Carleson for radii `r < 1`: if (3) holds with the constant `C`, then for `ξ ∈ ∂B`,
`ν(B(ξ, r) ∩ B) ≤ 2ⁿ (1 + κ⁻¹) C rⁿ⁻¹`, `κ = (1 − λ)/(1 + λ)` ((3) at `x = (1 − r)ξ` and at
`x' = (1 − κr)ξ`). -/
theorem measure_ball_inter_le_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {ξ : E} (hξ : ξ ∈ frontier (ball (0 : E) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball ξ r ∩ ball (0 : E) 1) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * (1 + ((1 - lam) / (1 + lam))⁻¹) * C *
        r ^ ((finrank ℝ E : ℝ) - 1)) := by
  obtain ⟨hl0, hl1⟩ := hlam
  set κ := (1 - lam) / (1 + lam) with hκdef
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ < 1 := by rw [hκdef, div_lt_one (by linarith)]; linarith
  have hκid : 1 - κ - lam = lam * κ := by rw [hκdef]; field_simp; ring
  have hξ1 : ‖ξ‖ = 1 := by
    rw [frontier_ball 0 one_ne_zero] at hξ
    simpa using hξ
  set x : E := (1 - r) • ξ with hxdef
  set x' : E := (1 - κ * r) • ξ with hx'def
  have hxn : ‖x‖ = 1 - r := by
    rw [hxdef, norm_smul, hξ1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hx'n : ‖x'‖ = 1 - κ * r := by
    rw [hx'def, norm_smul, hξ1, mul_one, Real.norm_eq_abs,
      abs_of_pos (by nlinarith [mul_pos hκ0 hr0])]
  have hxB : x ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff, hxn]; linarith
  have hx'B : x' ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, hx'n]; nlinarith [mul_pos hκ0 hr0]
  have hδx : bdist (ball (0 : E) 1) x = r := by rw [bdist_ball_zero_one hxB, hxn]; ring
  have hδx' : bdist (ball (0 : E) 1) x' = κ * r := by
    rw [bdist_ball_zero_one hx'B, hx'n]; ring
  have hxξ : dist x ξ = r := by
    have : x - ξ = (-r) • ξ := by rw [hxdef]; module
    rw [dist_eq_norm, this, norm_smul, hξ1, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
  have hxx' : dist x' x = (1 - κ) * r := by
    have : x' - x = ((1 - κ) * r) • ξ := by rw [hxdef, hx'def]; module
    rw [dist_eq_norm, this, norm_smul, hξ1, mul_one, Real.norm_eq_abs,
      abs_of_pos (by nlinarith [mul_pos (sub_pos.2 hκ1) hr0])]
  set ν := μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)
  -- the two pieces
  have hS₁ := withDensity_le_of_cond3 hC hxB (R := 2 * r) (by linarith)
    (S := (ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x)) ∩ ball ξ r) (by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have h2 : y ∈ ball ξ r := hy.2
      rw [mem_ball] at h2 ⊢
      calc dist y x ≤ dist y ξ + dist ξ x := dist_triangle _ _ _
        _ < r + r := by rw [dist_comm ξ x, hxξ]; linarith
        _ = 2 * r := by ring)
  have hS₂ := withDensity_le_of_cond3 hC hx'B (R := 2 * r) (by linarith)
    (S := ball x (lam * r)) (ball_subset_cond3_region hl1 hκ0 hκ1 hκid hr0 hxn hδx' hxx')
  have hsub : ball ξ r ∩ ball (0 : E) 1 ⊆
      ((ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x)) ∩ ball ξ r) ∪
        ball x (lam * r) := by
    intro y hy
    by_cases h : y ∈ ball x (lam * r)
    · exact Or.inr h
    · exact Or.inl ⟨⟨hy.2, by rwa [hδx]⟩, hy.1⟩
  have e1 : C / (bdist (ball (0 : E) 1) x * (2 * r) ^ (-(finrank ℝ E : ℝ))) =
      2 ^ finrank ℝ E * C * r ^ ((finrank ℝ E : ℝ) - 1) := by
    rw [hδx, Real.mul_rpow (by norm_num) hr0.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hr0.le, Real.rpow_sub_one hr0.ne', Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  have e2 : C / (bdist (ball (0 : E) 1) x' * (2 * r) ^ (-(finrank ℝ E : ℝ))) =
      2 ^ finrank ℝ E * κ⁻¹ * C * r ^ ((finrank ℝ E : ℝ) - 1) := by
    rw [hδx', Real.mul_rpow (by norm_num) hr0.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hr0.le, Real.rpow_sub_one hr0.ne', Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  rw [e1] at hS₁
  rw [e2] at hS₂
  calc ν (ball ξ r ∩ ball (0 : E) 1)
      ≤ ν (((ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x)) ∩ ball ξ r) ∪
          ball x (lam * r)) := measure_mono hsub
    _ ≤ ν ((ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x)) ∩ ball ξ r) +
        ν (ball x (lam * r)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 ^ finrank ℝ E * C * r ^ ((finrank ℝ E : ℝ) - 1)) +
        ENNReal.ofReal (2 ^ finrank ℝ E * κ⁻¹ * C * r ^ ((finrank ℝ E : ℝ) - 1)) :=
        add_le_add hS₁ hS₂
    _ ≤ _ := by
        rcases le_total 0 C with hC0 | hC0
        · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          ring
        · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos, zero_add]
          · exact bot_le
          · have : 0 ≤ 2 ^ finrank ℝ E * κ⁻¹ * r ^ ((finrank ℝ E : ℝ) - 1) := by positivity
            nlinarith
          · have : 0 ≤ 2 ^ finrank ℝ E * r ^ ((finrank ℝ E : ℝ) - 1) := by positivity
            nlinarith

omit [FiniteDimensional ℝ E] in
/-- (3) alone gives `ν(B) < ∞` (no local finiteness of `μ`): at the centre it bounds
`ν(B ∖ B(0, λ))`, and at a point `x₁` with `δ(x₁) = κ/2`, `κ = (1 − λ)/(1 + λ)`, it bounds
`ν(B(0, λ))`, since `B(0, λ) ⊆ B ∖ B(x₁, λδ(x₁))`. -/
theorem withDensity_ball_lt_top_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball (0 : E) 1) < ∞ := by
  obtain ⟨hl0, hl1⟩ := hlam
  set κ := (1 - lam) / (1 + lam) with hκdef
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ < 1 := by rw [hκdef, div_lt_one (by linarith)]; linarith
  have h0B : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hδ0 : bdist (ball (0 : E) 1) 0 = 1 := by rw [bdist_ball_zero_one h0B]; simp
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  set x₁ : E := (1 - κ / 2) • e with hx₁def
  have hx₁n : ‖x₁‖ = 1 - κ / 2 := by
    rw [hx₁def, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hx₁B : x₁ ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff, hx₁n]; linarith
  have hδ₁ : bdist (ball (0 : E) 1) x₁ = κ / 2 := by
    rw [bdist_ball_zero_one hx₁B, hx₁n]; ring
  have hS₁ := withDensity_le_of_cond3 hC h0B (R := 1) one_pos
    (S := ball (0 : E) 1 \ ball 0 (lam * bdist (ball (0 : E) 1) 0)) (by
      intro y hy
      refine ⟨hy, ?_⟩
      have := hy.1
      rw [mem_ball_zero_iff] at this
      rw [mem_ball, dist_zero_right]
      exact this)
  have hS₂ := withDensity_le_of_cond3 hC hx₁B (R := 2) two_pos
    (S := ball (0 : E) lam) (by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      have hyB : y ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff]; linarith
      refine ⟨⟨hyB, ?_⟩, ?_⟩
      · rw [mem_ball, not_lt, hδ₁, dist_comm, dist_eq_norm]
        have h1 : ‖x₁‖ - ‖y‖ ≤ ‖x₁ - y‖ := norm_sub_norm_le _ _
        have h2 : lam * (κ / 2) ≤ 1 - κ / 2 - lam := by
          rw [hκdef]; field_simp; nlinarith
        linarith
      · rw [mem_ball, dist_comm, dist_eq_norm]
        have h1 : ‖x₁ - y‖ ≤ ‖x₁‖ + ‖y‖ := norm_sub_le _ _
        linarith)
  have hsub : ball (0 : E) 1 ⊆ (ball (0 : E) 1 \ ball 0 (lam * bdist (ball (0 : E) 1) 0)) ∪
      ball (0 : E) lam := by
    intro y hy
    by_cases h : y ∈ ball (0 : E) lam
    · exact Or.inr h
    · refine Or.inl ⟨hy, ?_⟩
      rwa [hδ0, mul_one]
  calc (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball (0 : E) 1)
      ≤ (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))
          ((ball (0 : E) 1 \ ball 0 (lam * bdist (ball (0 : E) 1) 0)) ∪ ball (0 : E) lam) :=
        measure_mono hsub
    _ ≤ (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))
          (ball (0 : E) 1 \ ball 0 (lam * bdist (ball (0 : E) 1) 0)) +
        (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball (0 : E) lam) :=
        measure_union_le _ _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hS₁ ENNReal.ofReal_lt_top,
        lt_of_le_of_lt hS₂ ENNReal.ofReal_lt_top⟩

/-- **(3) ⇒ Carleson** (the "simple doubling argument" of p. 581): for `ξ ∈ ∂B` and `r < 1`,
condition (3) at `x = (1 − r)ξ` controls `ν(B(ξ, r) ∖ B(x, λr))`, and at
`x' = (1 − κr)ξ`, `κ = (1 − λ)/(1 + λ)`, it controls `ν(B(x, λr))`. -/
theorem isCarlesonOn_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h3 : ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) := by
  obtain ⟨hl0, hl1⟩ := hlam
  obtain ⟨C₃, hC₃⟩ := h3
  have hC' : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal (max C₃ 0) :=
    fun x hx ↦ (hC₃ x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfin := withDensity_ball_lt_top_of_cond3 ⟨hl0, hl1⟩ hC'
  set ν := μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)
  set κ := (1 - lam) / (1 + lam)
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  set N := (ν (ball (0 : E) 1)).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  refine ⟨max (2 ^ finrank ℝ E * (1 + κ⁻¹) * max C₃ 0) N, fun ξ hξ r hr ↦ ?_⟩
  have hCpos : 0 ≤ max (2 ^ finrank ℝ E * (1 + κ⁻¹) * max C₃ 0) N := (le_max_right _ _).trans' hN0
  by_cases hr1 : r < 1
  · refine (measure_ball_inter_le_of_cond3 ⟨hl0, hl1⟩ hC' hξ hr hr1).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Real.rpow_nonneg hr.le _
  · rw [not_lt] at hr1
    calc ν (ball ξ r ∩ ball (0 : E) 1) ≤ ν (ball (0 : E) 1) := measure_mono inter_subset_right
      _ = ENNReal.ofReal N := (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ ENNReal.ofReal (max (2 ^ finrank ℝ E * (1 + κ⁻¹) * max C₃ 0) N *
          r ^ ((finrank ℝ E : ℝ) - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ r ^ ((finrank ℝ E : ℝ) - 1) := Real.one_le_rpow hr1 (by linarith)
        calc N ≤ max (2 ^ finrank ℝ E * (1 + κ⁻¹) * max C₃ 0) N := le_max_right _ _
          _ = max (2 ^ finrank ℝ E * (1 + κ⁻¹) * max C₃ 0) N * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hCpos

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure** (unit ball, any `0 < λ < 1`, any
measure `μ`). -/
theorem isCarlesonOn_iff_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn (ball (0 : E) 1)
        (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ↔
      ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal (bdist (ball (0 : E) 1) x) *
              ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  ⟨fun h ↦ cond3_of_isCarlesonOn h hlam, isCarlesonOn_of_cond3 hlam⟩

end BrOC
