/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Tent

/-!
# M04 (part 2): Lemma 3.2

Blueprint: `blueprint/M04_Theorem21.md`, §§4–6.  Paper: p. 575.

**Lemma 3.2.** For `1 < p < ∞` there is `C_p` such that, for every positive measure `μ` and every
ball `B(a, ε)`,
`∫_{B(a,ε)} (∫_{|x−y|≤ε} |x − y|^{2−n} dμ(y))^p dx`
`≤ C_p ∫_{B(a,3ε)} (sup_{0<r≤5ε} μ(B(x,r))/r^{n−2})^p dx`.

The paper states it for `a = 0` and `μ` supported in `B(0, 8ε)`; the support condition is not needed
(the left side only sees `μ` on `B(a, 2ε)` and the right side is monotone in `μ`), nor is `ε > 0`
or any condition on `n` (NOTEBOOK S-entry).  The proof is the paper's: the truncated lift
`μ̃ = 1_{B(a,2ε)} μ ⊗ 1_{(0,ε)}(t) t dt` lives on the tent over `B(a, 3ε)`, the inner integral is
`≤ (n − 2) A(μ̃)(x) + ε^{2−n} μ(B̄(x, ε))` (E-16), and `C(μ̃) ≲ sup_{r ≤ 5ε} μ(B(x,r)) r^{2−n}` on
`B(a, 3ε)`.  The localized `A`–`C` estimate of M03 replaces the paper's tail estimate for
`|x| > 3ε`.

## Implementation notes

* `ofReal_rpow_two_sub_le`: the frozen statement was false as written (the binder of `∫⁻`
  extended over `+ ENNReal.ofReal ε ^ (2 - m)`; `m = 3`, `d = ε = 1` gives `1 ≤ 0`).  The
  integral is now parenthesised (approved change, NOTEBOOK I-01); it is used in
  `lintegral_closedBall_le_coneIntegral`.
* New helpers: `aux_real`, `ofReal_five`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The truncated fractional maximal function `sup_{0 < r ≤ R} μ(B(x, r)) r^{2−n}` (the right-hand
side of Lemma 3.2 with `R = 5ε`; `localMaximal Ω λ μ x` is the case `R = λ δ(x)`). -/
def truncMaximal (μ : Measure E) (R : ℝ) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : r ∈ Ioc 0 R), μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem localMaximal_eq_truncMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) :
    localMaximal Ω lam μ x = truncMaximal μ (lam * bdist Ω x) x :=
  rfl

/-- The weight `1_{(0,ε)}(t) t dt`. -/
def localWeight (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 ε)).withDensity fun t ↦ ENNReal.ofReal t

instance (ε : ℝ) : SFinite (localWeight ε) := by
  unfold localWeight; infer_instance

/-- The truncated lift `μ̃ = 1_{B(a,2ε)} μ ⊗ 1_{(0,ε)}(t) t dt` of the proof of Lemma 3.2. -/
def localLift (a : E) (ε : ℝ) (μ : Measure E) : Measure (E × ℝ) :=
  (μ.restrict (ball a (2 * ε))).prod (localWeight ε)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ̃` is s-finite as soon as `μ(B(a, 2ε)) < ∞` (then `1_{B(a,2ε)} μ` is finite). -/
theorem sFinite_localLift {a : E} {ε : ℝ} {μ : Measure E} (h : μ (ball a (2 * ε)) < ∞) :
    SFinite (localLift a ε μ) := by
  have : IsFiniteMeasure (μ.restrict (ball a (2 * ε))) := isFiniteMeasure_restrict.2 h.ne
  unfold localLift
  infer_instance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `μ̃` lives on the tent over `B(a, 3ε)`: `B(y, t) ⊆ B(a, 3ε)` for `|y − a| < 2ε`, `t < ε`. -/
theorem localLift_tent_compl (a : E) (ε : ℝ) (μ : Measure E) :
    localLift a ε μ (tent (ball a (3 * ε)))ᶜ = 0 := by
  have h1 : ball a (2 * ε) ×ˢ Ioo 0 ε ⊆ tent (ball a (3 * ε)) := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    refine ⟨ht.1, Metric.ball_subset_ball' ?_⟩
    have := mem_ball.1 hy
    linarith [ht.2]
  have h2 : (tent (ball a (3 * ε)))ᶜ ⊆
      (ball a (2 * ε))ᶜ ×ˢ (univ : Set ℝ) ∪ (univ : Set E) ×ˢ (Ioo 0 ε)ᶜ := by
    rw [← Set.compl_prod_eq_union]
    exact Set.compl_subset_compl.2 h1
  refine measure_mono_null h2 (measure_union_null ?_ ?_)
  · rw [localLift, Measure.prod_prod, Measure.restrict_apply measurableSet_ball.compl]
    simp
  · rw [localLift, Measure.prod_prod, localWeight, withDensity_apply _ measurableSet_Ioo.compl,
      Measure.restrict_restrict measurableSet_Ioo.compl]
    simp

/-- `∫_{(0, r] ∩ (0, ε)} t dt ≤ r² / 2`. -/
theorem localWeight_Ioc_le (ε r : ℝ) :
    localWeight ε (Ioc 0 r) ≤ ENNReal.ofReal (r ^ 2 / 2) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [Ioc_eq_empty (not_lt.2 hr.le)]
  rw [localWeight, withDensity_apply _ measurableSet_Ioc]
  calc ∫⁻ t in Ioc 0 r, ENNReal.ofReal t ∂(volume.restrict (Ioo 0 ε))
      ≤ ∫⁻ t in Ioc 0 r, ENNReal.ofReal t :=
        lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
    _ = ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t ^ (1 : ℝ)) := by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
        simp only [Real.rpow_one]
    _ = ENNReal.ofReal (r ^ 2 / 2) := by
        rw [Harmonic.lintegral_Ioo_rpow hr (by norm_num)]
        norm_num

/-- `∫_0^ε t dt ≤ ε² / 2` (equality for `ε ≥ 0`). -/
theorem localWeight_univ_le (ε : ℝ) : localWeight ε univ ≤ ENNReal.ofReal (ε ^ 2 / 2) := by
  rw [localWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rcases le_or_gt ε 0 with hε | hε
  · simp [Ioo_eq_empty (not_lt.2 hε)]
  rw [show (∫⁻ t in Ioo 0 ε, ENNReal.ofReal t) =
      ∫⁻ t in Ioo 0 ε, ENNReal.ofReal (t ^ (1 : ℝ)) by simp only [Real.rpow_one],
    Harmonic.lintegral_Ioo_rpow hε.le (by norm_num)]
  norm_num

/-- The one-dimensional inequality behind the first display of the proof (corrected, E-16):
for `0 ≤ d ≤ ε`, `d^{2−m} ≤ (m − 2)⁺ ∫_d^ε t^{1−m} dt + ε^{2−m}` (equality for `m > 2`, `d > 0`).
(The frozen statement lacked the parentheses around the integral; approved change,
NOTEBOOK I-01.) -/
theorem ofReal_rpow_two_sub_le {m d ε : ℝ} (hd : 0 ≤ d) (hdε : d ≤ ε) :
    ENNReal.ofReal d ^ (2 - m) ≤
      ENNReal.ofReal (m - 2) * (∫⁻ t in Ioo d ε, ENNReal.ofReal (t ^ (1 - m))) +
        ENNReal.ofReal ε ^ (2 - m) := by
  rcases hdε.eq_or_lt with h | h
  · subst h; exact le_add_self
  have hε : 0 < ε := lt_of_le_of_lt hd h
  rcases le_or_gt m 2 with hm | hm
  · exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdε) (by linarith)).trans
      le_add_self
  have hm0 : 0 < m - 2 := by linarith
  rcases hd.eq_or_lt with h0 | hd0
  · subst h0
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      Harmonic.lintegral_Ioo_rpow_eq_top hε (by linarith : 1 - m ≤ -1), ENNReal.mul_top
      (ENNReal.ofReal_pos.2 hm0).ne']
    simp
  · have hint : IntegrableOn (fun t : ℝ => t ^ (1 - m)) (Ioo d ε) := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (1 - m)) volume d ε :=
        intervalIntegral.intervalIntegrable_rpow (Or.inr (by
          rw [uIcc_of_le hdε]
          exact fun h0 => absurd h0.1 (not_le.2 hd0)))
      replace h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hdε).1 h1
      exact h1.mono_set Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo d ε)] fun t : ℝ => t ^ (1 - m) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        Real.rpow_nonneg (hd0.le.trans ht.1.le) _
    have hI : ∫ t in Ioo d ε, t ^ (1 - m) = (d ^ (2 - m) - ε ^ (2 - m)) / (m - 2) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdε,
        integral_rpow (Or.inr ⟨by linarith, by
          rw [uIcc_of_le hdε]
          exact fun h0 => absurd h0.1 (not_le.2 hd0)⟩)]
      rw [show 1 - m + 1 = -(m - 2) by ring, div_neg, ← neg_div, neg_sub]
      ring_nf
    have hle : ε ^ (2 - m) ≤ d ^ (2 - m) := Real.rpow_le_rpow_of_nonpos hd0 hdε (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hI, ← ENNReal.ofReal_mul hm0.le,
      mul_div_cancel₀ _ hm0.ne', ENNReal.ofReal_rpow_of_pos hε,
      ← ENNReal.ofReal_add (by linarith) (Real.rpow_nonneg hε.le _),
      sub_add_cancel, ENNReal.ofReal_rpow_of_pos hd0]

omit [FiniteDimensional ℝ E] in
/-- The inner integral of Lemma 3.2 is bounded by the cone integral of the truncated lift plus a
boundary term: for `x ∈ B(a, ε)`,
`∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y) ≤ (n−2)⁺ A(μ̃)(x) + ε^{2−n} μ(B̄(x, ε))`. -/
theorem lintegral_closedBall_le_coneIntegral (a : E) (ε : ℝ) (μ : Measure E) {x : E}
    (hx : x ∈ ball a ε) :
    ∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ ≤
      ENNReal.ofReal (finrank ℝ E - 2) * coneIntegral (localLift a ε μ) x +
        ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) * μ (closedBall x ε) := by
  set μ' := μ.restrict (ball a (2 * ε)) with hμ'
  have hsub : closedBall x ε ⊆ ball a (2 * ε) := by
    intro y hy
    have h1 := mem_closedBall.1 hy
    have h2 := mem_ball.1 hx
    rw [mem_ball]
    linarith [dist_triangle y x a, dist_comm x y]
  have hres : μ.restrict (closedBall x ε) = μ'.restrict (closedBall x ε) := by
    rw [hμ', Measure.restrict_restrict measurableSet_closedBall, Set.inter_eq_left.2 hsub]
  set J : E → ℝ≥0∞ := fun y =>
    ∫⁻ t in Ioo (dist x y) ε, ENNReal.ofReal (t ^ (1 - (finrank ℝ E : ℝ)))
  have hA : coneIntegral (localLift a ε μ) x = ∫⁻ y, J y ∂μ' := by
    unfold localLift localWeight
    rw [coneIntegral_prod_withDensity μ' (Ioo 0 ε) ENNReal.measurable_ofReal x]
    refine lintegral_congr fun y => ?_
    rw [Set.Ioi_inter_Ioo, max_eq_left dist_nonneg]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := lt_of_le_of_lt dist_nonneg ht.1
    have h0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht0).ne'
    have : ENNReal.ofReal t * ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ)) =
        ENNReal.ofReal (t ^ (1 - (finrank ℝ E : ℝ))) := by
      rw [show ENNReal.ofReal t * ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ)) =
        ENNReal.ofReal t ^ (1 : ℝ) * ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ)) by
          rw [ENNReal.rpow_one], ← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top,
        ENNReal.ofReal_rpow_of_pos ht0]
      congr 2
    exact this
  rw [hres]
  calc ∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ'
      ≤ ∫⁻ y in closedBall x ε, (ENNReal.ofReal (finrank ℝ E - 2) * J y +
          ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ))) ∂μ' := by
        refine setLIntegral_mono' measurableSet_closedBall fun _ hy => ?_
        have hy' := mem_closedBall.1 hy
        rw [edist_dist]
        exact ofReal_rpow_two_sub_le dist_nonneg (by rwa [dist_comm])
    _ = ∫⁻ y in closedBall x ε, ENNReal.ofReal (finrank ℝ E - 2) * J y ∂μ' +
          ∫⁻ _ in closedBall x ε, ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) ∂μ' :=
        lintegral_add_right _ measurable_const
    _ ≤ ENNReal.ofReal (finrank ℝ E - 2) * ∫⁻ y, J y ∂μ' +
          ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) * μ (closedBall x ε) := by
        refine add_le_add ?_ ?_
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
        · rw [setLIntegral_const]
          exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
    _ = _ := by rw [hA]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Each admissible radius gives a bound: `μ(B(x, ρ)) ≤ S(x) ρ^{n−2}` for `0 < ρ ≤ R`, where
`S = truncMaximal μ R`. -/
theorem measure_ball_le_truncMaximal (μ : Measure E) (x : E) {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    μ (ball x ρ) ≤ truncMaximal μ R x * ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) - 2) := by
  have h1 : μ (ball x ρ) * ENNReal.ofReal ρ ^ (2 - (finrank ℝ E : ℝ)) ≤ truncMaximal μ R x :=
    le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ioc 0 R) =>
      μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) ρ ⟨hρ, hρR⟩
  have h0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  have h2 : ENNReal.ofReal ρ ^ (2 - (finrank ℝ E : ℝ)) * ENNReal.ofReal ρ ^
      ((finrank ℝ E : ℝ) - 2) = 1 := by
    rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]
    simp
  calc μ (ball x ρ) = μ (ball x ρ) * (ENNReal.ofReal ρ ^ (2 - (finrank ℝ E : ℝ)) *
        ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) - 2)) := by rw [h2, mul_one]
    _ = μ (ball x ρ) * ENNReal.ofReal ρ ^ (2 - (finrank ℝ E : ℝ)) *
        ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) - 2) := by rw [mul_assoc]
    _ ≤ _ := by gcongr

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The boundary term is controlled by the truncated maximal function (radius `2ε ≤ 5ε`). -/
theorem boundary_le_truncMaximal {ε : ℝ} (hε : 0 < ε) (μ : Measure E) (x : E) :
    ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) * μ (closedBall x ε) ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - 2)) * truncMaximal μ (5 * ε) x := by
  have h1 : μ (closedBall x ε) ≤ μ (ball x (2 * ε)) :=
    measure_mono (Metric.closedBall_subset_ball (by linarith))
  have h2 : μ (ball x (2 * ε)) * ENNReal.ofReal (2 * ε) ^ (2 - (finrank ℝ E : ℝ)) ≤
      truncMaximal μ (5 * ε) x :=
    le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ioc 0 (5 * ε)) =>
      μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) (2 * ε)
      ⟨by linarith, by linarith⟩
  have h3 : ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) =
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - 2)) *
        ENNReal.ofReal (2 * ε) ^ (2 - (finrank ℝ E : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hε, ENNReal.ofReal_rpow_of_pos (by linarith),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hε.le,
      ← mul_assoc, ← Real.rpow_add two_pos]
    simp
  rw [h3, mul_assoc]
  calc _ ≤ ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - 2)) *
        (ENNReal.ofReal (2 * ε) ^ (2 - (finrank ℝ E : ℝ)) * μ (ball x (2 * ε))) := by gcongr
    _ = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - 2)) *
        (μ (ball x (2 * ε)) * ENNReal.ofReal (2 * ε) ^ (2 - (finrank ℝ E : ℝ))) := by
        rw [mul_comm (ENNReal.ofReal (2 * ε) ^ _)]
    _ ≤ _ := by gcongr

/-- Real-variable estimate used in `carlesonFn_localLift_le`. -/
theorem aux_real (n : ℕ) {k u r : ℝ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hu : 0 < u) (hur : u ≤ r) :
    (k * u) ^ ((n : ℝ) - 2) * (u ^ 2 / 2) ≤ 5 ^ n * r ^ n := by
  have h1 : (k * u) ^ ((n : ℝ) - 2) = k ^ ((n : ℝ) - 2) * u ^ ((n : ℝ) - 2) :=
    Real.mul_rpow (by linarith) hu.le
  have h2 : u ^ ((n : ℝ) - 2) * u ^ 2 = u ^ n := by
    have : u ^ ((n : ℝ) - 2) * u ^ (2 : ℝ) = u ^ (n : ℝ) := by
      rw [← Real.rpow_add hu]; simp
    rw [Real.rpow_natCast] at this
    rw [← this]
    norm_cast
  have h3 : k ^ ((n : ℝ) - 2) ≤ 5 ^ n := by
    calc k ^ ((n : ℝ) - 2) ≤ k ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      _ = k ^ n := Real.rpow_natCast _ _
      _ ≤ 5 ^ n := pow_le_pow_left₀ (by linarith) hk5 n
  have h4 : u ^ n ≤ r ^ n := pow_le_pow_left₀ hu.le hur n
  have h6 : (k * u) ^ ((n : ℝ) - 2) * (u ^ 2 / 2) = k ^ ((n : ℝ) - 2) * u ^ n / 2 := by
    rw [h1, ← h2]; ring
  rw [h6]
  have : k ^ ((n : ℝ) - 2) * u ^ n ≤ 5 ^ n * r ^ n :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  have : 0 ≤ k ^ ((n : ℝ) - 2) * u ^ n := by positivity
  linarith

/-- `5 ^ n` in `ℝ≥0∞` as `ofReal`. -/
theorem ofReal_five (n : ℕ) : ENNReal.ofReal ((5 : ℝ) ^ n) = (5 : ℝ≥0∞) ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  simp

/-- `C(μ̃) ≲ sup_{r ≤ 5ε} μ(B(x,r)) r^{2−n}` on `B(a, 3ε)` (the paper: "for `|x| ≤ 3ε`,
`C(μ̃)(x) ≃ …`"; only `≲` holds and is needed). -/
theorem carlesonFn_localLift_le [Nontrivial E] {ε : ℝ} (a : E) (μ : Measure E) {x : E}
    (hx : x ∈ ball a (3 * ε)) :
    carlesonFn (localLift a ε μ) x ≤
      5 ^ finrank ℝ E / volume (ball (0 : E) 1) * truncMaximal μ (5 * ε) x := by
  have hε : 0 < ε := by
    have := dist_nonneg (x := x) (y := a)
    have := mem_ball.1 hx
    linarith
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  unfold carlesonFn ballMaximal
  refine iSup_le fun c => iSup_le fun r => iSup_le fun hx' => ?_
  have hr : 0 < r := by
    have := dist_nonneg (x := x) (y := c)
    have := mem_ball.1 hx'
    linarith
  have hball : volume (ball c r) = ENNReal.ofReal (r ^ finrank ℝ E) * ω := by
    rw [Measure.addHaar_ball_of_pos _ _ hr]
  refine ENNReal.div_le_of_le_mul ?_
  have key : localLift a ε μ (tent (ball c r)) ≤
      5 ^ finrank ℝ E * truncMaximal μ (5 * ε) x * ENNReal.ofReal (r ^ finrank ℝ E) := by
    rcases le_or_gt r ε with hrε | hrε
    · calc localLift a ε μ (tent (ball c r))
          ≤ localLift a ε μ (ball c r ×ˢ Ioc 0 r) := measure_mono (tent_ball_subset c r)
        _ = μ.restrict (ball a (2 * ε)) (ball c r) * localWeight ε (Ioc 0 r) := by
          rw [localLift, Measure.prod_prod]
        _ ≤ μ (ball x (2 * r)) * ENNReal.ofReal (r ^ 2 / 2) := by
          refine mul_le_mul' ((Measure.restrict_apply_le _ _).trans ?_)
            (localWeight_Ioc_le ε r)
          refine measure_mono (Metric.ball_subset_ball' ?_)
          have := mem_ball.1 hx'
          linarith [dist_comm c x]
        _ ≤ truncMaximal μ (5 * ε) x * ENNReal.ofReal (2 * r) ^ ((finrank ℝ E : ℝ) - 2) *
            ENNReal.ofReal (r ^ 2 / 2) := by
          gcongr
          exact measure_ball_le_truncMaximal μ x (by linarith) (by linarith)
        _ = truncMaximal μ (5 * ε) x * ENNReal.ofReal
            ((2 * r) ^ ((finrank ℝ E : ℝ) - 2) * (r ^ 2 / 2)) := by
          rw [mul_assoc, ENNReal.ofReal_rpow_of_pos (by linarith : (0 : ℝ) < 2 * r),
            ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ truncMaximal μ (5 * ε) x * ENNReal.ofReal (5 ^ finrank ℝ E * r ^ finrank ℝ E) := by
          exact mul_le_mul' le_rfl
            (ENNReal.ofReal_le_ofReal
              (aux_real (finrank ℝ E) (k := 2) (by norm_num) (by norm_num) hr le_rfl))
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_five]
          ring
    · calc localLift a ε μ (tent (ball c r)) ≤ localLift a ε μ univ := measure_mono (subset_univ _)
        _ = μ (ball a (2 * ε)) * localWeight ε univ := by
          rw [localLift, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
        _ ≤ μ (ball x (5 * ε)) * ENNReal.ofReal (ε ^ 2 / 2) := by
          refine mul_le_mul' (measure_mono (Metric.ball_subset_ball' ?_))
            (localWeight_univ_le ε)
          have := mem_ball.1 hx
          rw [dist_comm] at this
          linarith
        _ ≤ truncMaximal μ (5 * ε) x * ENNReal.ofReal (5 * ε) ^ ((finrank ℝ E : ℝ) - 2) *
            ENNReal.ofReal (ε ^ 2 / 2) := by
          gcongr
          exact measure_ball_le_truncMaximal μ x (by linarith) le_rfl
        _ = truncMaximal μ (5 * ε) x * ENNReal.ofReal
            ((5 * ε) ^ ((finrank ℝ E : ℝ) - 2) * (ε ^ 2 / 2)) := by
          rw [mul_assoc, ENNReal.ofReal_rpow_of_pos (by linarith : (0 : ℝ) < 5 * ε),
            ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ truncMaximal μ (5 * ε) x * ENNReal.ofReal (5 ^ finrank ℝ E * r ^ finrank ℝ E) := by
          exact mul_le_mul' le_rfl
            (ENNReal.ofReal_le_ofReal
              (aux_real (finrank ℝ E) (k := 5) (by norm_num) le_rfl hε hrε.le))
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_five]
          ring
  have hK : (5 : ℝ≥0∞) ^ finrank ℝ E / ω * ω = 5 ^ finrank ℝ E :=
    ENNReal.div_mul_cancel hω0 hωt
  rw [hball]
  calc _ ≤ _ := key
    _ = (5 ^ finrank ℝ E / ω * ω) *
      truncMaximal μ (5 * ε) x * ENNReal.ofReal (r ^ finrank ℝ E) := by
      rw [hK]
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `μ(B(a, 2ε)) = ∞`, the right-hand side of Lemma 3.2 is infinite at every point of
`B(a, 3ε)` (since `B(a, 2ε) ⊆ B(x, 5ε)`). -/
theorem truncMaximal_eq_top {ε : ℝ} {μ : Measure E} {a x : E} (hx : x ∈ ball a (3 * ε))
    (h : μ (ball a (2 * ε)) = ∞) : truncMaximal μ (5 * ε) x = ∞ := by
  have hε : 0 < ε := by
    have := dist_nonneg (x := x) (y := a)
    have := mem_ball.1 hx
    linarith
  have h1 : μ (ball x (5 * ε)) = ∞ :=
    top_unique (h ▸ measure_mono (Metric.ball_subset_ball' (by
      have := mem_ball.1 hx
      rw [dist_comm] at this
      linarith)))
  have h2 : ENNReal.ofReal (5 * ε) ^ (2 - (finrank ℝ E : ℝ)) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by linarith)) ENNReal.ofReal_ne_top).ne'
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = μ (ball x (5 * ε)) * ENNReal.ofReal (5 * ε) ^ (2 - (finrank ℝ E : ℝ)) := by
        rw [h1, ENNReal.top_mul h2]
    _ ≤ _ := le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ioc 0 (5 * ε)) =>
      μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) (5 * ε)
      ⟨by linarith, le_rfl⟩

/-- If `μ(B(a, 2ε)) = ∞` (and `ε, p > 0`), the right-hand side of Lemma 3.2 is `∞`. -/
theorem setLIntegral_truncMaximal_rpow_eq_top {p ε : ℝ} (hp0 : 0 < p) (hε : 0 < ε)
    {μ : Measure E} {a : E} (hμ : μ (ball a (2 * ε)) = ∞) :
    ∫⁻ x in ball a (3 * ε), truncMaximal μ (5 * ε) x ^ p = ∞ := by
  have hvol : volume (ball a (3 * ε)) ≠ 0 := (Metric.measure_ball_pos volume _ (by linarith)).ne'
  rw [setLIntegral_congr_fun measurableSet_ball (g := fun _ => (∞ : ℝ≥0∞))]
  · rw [setLIntegral_const, ENNReal.top_mul hvol]
  · intro x hx
    dsimp only
    rw [truncMaximal_eq_top hx hμ, ENNReal.top_rpow_of_pos hp0]

/-- Lemma 3.2 when `μ(B(a, 2ε)) < ∞`, with the explicit constant
`2^{p−1} (m₀^p C₀ K^p + (2^{n−2})^p)`, `m₀ = (n − 2)⁺`, `K = 5ⁿ / |B(0, 1)|`, where `C₀` is the
constant of the cone-integral estimate `hCMS` (M03): the pointwise bound
`lintegral_closedBall_le_coneIntegral`, then `hCMS` and `carlesonFn_localLift_le`. -/
theorem lemma3_2_of_lt_top [Nontrivial E] {p : ℝ} (hp : 1 < p) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hCMS : ∀ (ν : Measure (E × ℝ)) [SFinite ν] (U : Set E), ν (tent U)ᶜ = 0 →
      ∫⁻ x, coneIntegral ν x ^ p ≤ ENNReal.ofReal C₀ * ∫⁻ x in U, carlesonFn ν x ^ p)
    {a : E} {ε : ℝ} (hε : 0 < ε) {μ : Measure E} (hfin : μ (ball a (2 * ε)) < ∞) :
    ∫⁻ x in ball a ε, (∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ) ^ p ≤
      ENNReal.ofReal (2 ^ (p - 1) * (max ((finrank ℝ E : ℝ) - 2) 0 ^ p * C₀ *
          (5 ^ finrank ℝ E / (volume (ball (0 : E) 1)).toReal) ^ p +
        (2 ^ ((finrank ℝ E : ℝ) - 2)) ^ p)) *
        ∫⁻ x in ball a (3 * ε), truncMaximal μ (5 * ε) x ^ p := by
  have hω0 : volume (ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hωt : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hωr : 0 < (volume (ball (0 : E) 1)).toReal := ENNReal.toReal_pos hω0 hωt
  have hp0 : 0 < p := by linarith
  set n : ℝ := (finrank ℝ E : ℝ)
  set m₀ : ℝ := max (n - 2) 0 with hm₀
  set K : ℝ := 5 ^ finrank ℝ E / (volume (ball (0 : E) 1)).toReal with hK
  have hKpos : 0 < K := by positivity
  have hm₀nn : 0 ≤ m₀ := le_max_right _ _
  have h2nn : (0 : ℝ) ≤ 2 ^ (n - 2) := by positivity
  have hKe : (5 : ℝ≥0∞) ^ finrank ℝ E / volume (ball (0 : E) 1) = ENNReal.ofReal K := by
    rw [hK, ENNReal.ofReal_div_of_pos hωr, ofReal_five, ENNReal.ofReal_toReal hωt]
  have hm₀e : ENNReal.ofReal (n - 2) = ENNReal.ofReal m₀ := by
    rcases le_total (n - 2) 0 with h | h
    · rw [hm₀, max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [hm₀, max_eq_left h]
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  have := sFinite_localLift hfin
  set A : E → ℝ≥0∞ := coneIntegral (localLift a ε μ)
  set I : ℝ≥0∞ := ∫⁻ x in ball a (3 * ε), truncMaximal μ (5 * ε) x ^ p
  have hAm : Measurable A := measurable_coneIntegral _
  -- (i) pointwise bound
  have hpt : ∀ x ∈ ball a ε, ∫⁻ y in closedBall x ε, edist x y ^ (2 - n) ∂μ ≤
      ENNReal.ofReal m₀ * A x + ENNReal.ofReal (2 ^ (n - 2)) * truncMaximal μ (5 * ε) x := by
    intro x hx
    refine (lintegral_closedBall_le_coneIntegral a ε μ hx).trans (add_le_add ?_ ?_)
    · rw [← hm₀e]
    · exact boundary_le_truncMaximal hε μ x
  -- (iii)
  have hIII : ∫⁻ x in ball a ε, A x ^ p ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (K ^ p) * I) := by
    calc ∫⁻ x in ball a ε, A x ^ p ≤ ∫⁻ x, A x ^ p := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal C₀ * ∫⁻ x in ball a (3 * ε), carlesonFn (localLift a ε μ) x ^ p :=
          hCMS _ _ (localLift_tent_compl a ε μ)
      _ ≤ ENNReal.ofReal C₀ * ∫⁻ x in ball a (3 * ε),
            ENNReal.ofReal (K ^ p) * truncMaximal μ (5 * ε) x ^ p := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun x hx => ?_)
          rw [← ENNReal.ofReal_rpow_of_nonneg hKpos.le hp0.le,
            ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          refine ENNReal.rpow_le_rpow ?_ hp0.le
          rw [← hKe]
          exact carlesonFn_localLift_le a μ hx
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hIV : ∫⁻ x in ball a ε, truncMaximal μ (5 * ε) x ^ p ≤ I :=
    lintegral_mono_set (Metric.ball_subset_ball (by linarith))
  calc ∫⁻ x in ball a ε, (∫⁻ y in closedBall x ε, edist x y ^ (2 - n) ∂μ) ^ p
      ≤ ∫⁻ x in ball a ε, (ENNReal.ofReal m₀ * A x +
          ENNReal.ofReal (2 ^ (n - 2)) * truncMaximal μ (5 * ε) x) ^ p := by
        refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
        exact ENNReal.rpow_le_rpow (hpt x hx) hp0.le
    _ ≤ ∫⁻ x in ball a ε, ENNReal.ofReal (2 ^ (p - 1)) *
          ((ENNReal.ofReal m₀ * A x) ^ p +
            (ENNReal.ofReal (2 ^ (n - 2)) * truncMaximal μ (5 * ε) x) ^ p) := by
        refine lintegral_mono fun x => ?_
        rw [← h2p]
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
    _ = ENNReal.ofReal (2 ^ (p - 1)) *
          (ENNReal.ofReal (m₀ ^ p) * (∫⁻ x in ball a ε, A x ^ p) +
            ENNReal.ofReal ((2 ^ (n - 2)) ^ p) *
              ∫⁻ x in ball a ε, truncMaximal μ (5 * ε) x ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [lintegral_add_left (((hAm.const_mul _).pow_const _)), ]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hm₀nn hp0.le,
          ENNReal.ofReal_rpow_of_nonneg h2nn hp0.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 ^ (p - 1)) *
          (ENNReal.ofReal (m₀ ^ p) * (ENNReal.ofReal C₀ * (ENNReal.ofReal (K ^ p) * I)) +
            ENNReal.ofReal ((2 ^ (n - 2)) ^ p) * I) := by
        gcongr
    _ = _ := by
        have h1 : 0 ≤ m₀ ^ p := Real.rpow_nonneg (le_max_right _ _) _
        have h3 : 0 ≤ ((2 : ℝ) ^ (n - 2)) ^ p := by positivity
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) h3,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1]
        ring

/-- **Lemma 3.2** (p. 575), for an arbitrary centre `a` (the paper: `a = 0`), without the
hypothesis that `μ` lives on `B(a, 8ε)`:
`∫_{B(a,ε)} (∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y))^p dx`
`≤ C_p ∫_{B(a,3ε)} (sup_{0<r≤5ε} μ(B(x,r)) r^{2−n})^p dx`. -/
theorem lemma3_2 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ (a : E) (ε : ℝ) (μ : Measure E),
      ∫⁻ x in ball a ε,
          (∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in ball a (3 * ε),
          (⨆ (r : ℝ) (_ : r ∈ Ioc 0 (5 * ε)),
            μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) ^ p := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, fun a ε μ => ?_⟩
    have h0 : ∀ x y : E, edist x y ^ (2 - (finrank ℝ E : ℝ)) = 0 := by
      intro x y
      rw [Subsingleton.elim y x, edist_self, Module.finrank_zero_of_subsingleton]
      simp
    simp [h0, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  obtain ⟨C₀, hC₀, hCMS⟩ := Harmonic.lintegral_coneIntegral_rpow_le (E := E) hp
  have hωr : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hp0 : 0 < p := by linarith
  set n : ℝ := (finrank ℝ E : ℝ)
  set m₀ : ℝ := max (n - 2) 0
  set K : ℝ := 5 ^ finrank ℝ E / (volume (ball (0 : E) 1)).toReal
  have : 0 < K := by positivity
  have hC : 0 < 2 ^ (p - 1) * (m₀ ^ p * C₀ * K ^ p + (2 ^ (n - 2)) ^ p) := by
    have : 0 < (2 : ℝ) ^ (n - 2) := by positivity
    have : 0 ≤ m₀ ^ p := Real.rpow_nonneg (le_max_right _ _) _
    positivity
  refine ⟨2 ^ (p - 1) * (m₀ ^ p * C₀ * K ^ p + (2 ^ (n - 2)) ^ p), fun a ε μ => ?_⟩
  change ∫⁻ x in ball a ε,
      (∫⁻ y in closedBall x ε, edist x y ^ (2 - n) ∂μ) ^ p ≤
    ENNReal.ofReal _ * ∫⁻ x in ball a (3 * ε), truncMaximal μ (5 * ε) x ^ p
  rcases le_or_gt ε 0 with hε | hε
  · rw [Metric.ball_eq_empty.2 hε]
    simp
  by_cases hμ : μ (ball a (2 * ε)) = ∞
  · rw [setLIntegral_truncMaximal_rpow_eq_top hp0 hε hμ,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  exact lemma3_2_of_lt_top hp hC₀.le hCMS hε (lt_top_iff_ne_top.2 hμ)

end BrOC
