/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Theorem42
import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# The dyadic form of `μ*_λ ∈ L^p(𝔻)` (M14, §4.4, p. 585)

See `blueprint/M14_Theorem44.md`, §§1–5.  For `0 < λ < 1`, `1 ≤ p` and `μ` locally finite on `𝔻`,
`∫_𝔻 (μ*_λ)^p < ∞` iff `∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞` (`BrOC.dyadic_iff`).

The proof is direct, for each fixed `λ` (the paper's "using the independence in `λ`" is not
needed):
* the dyadic regions `T_{kj}` partition `𝔻 ∖ {0}`; in polar coordinates
  (`OC.lintegral_ball_eq_lintegral_circle`, whose angular range `(0, 2π]` is the range of
  `arg02pi`) `|T_{kj}| = π 2^{−k}((1 − 2^{−k−1})² − (1 − 2^{−k})²) ≥ (π/4) 2^{−2k}`, and
  `diam T_{kj} ≤ 7 · 2^{−k}` (chord ≤ arc);
* packing: at most `3364/(1 − λ)²` regions meet a disc `D(z, λ(1 − |z|))`;
* `(⇐)`: `μ*_λ(z)^p ≤ M^{p−1} ∑ μ(T_{kj})^p 1_{U_{kj}}(z)` with `|U_{kj}| ≲ 2^{−2k}`;
* `(⇒)`: Tonelli gives `μ(T_{kj}) ≲ 2^{2k} ∫_{U_{kj}} μ*_λ`, then Hölder and the bounded overlap
  of the neighbourhoods `U_{kj}`.

## Implementation notes
* New helpers: `one_sub_norm_mem_of_mem_dyadicRegion`, `sigmaPairs`
  (`mem_sigmaPairs`, `sum_sigmaPairs`, `sum_sigmaPairs_le_tsum`, `sum_le_tsum_of_mem_Icc`: finite
  index sets `{(k, j) : k < K, 1 ≤ j ≤ 2^k, p k j}` and their sums), `ofReal_inv_two_pow`,
  `lintegral_swap_aux`, `dist_lt_of_norm_sub_lt`, `inv_two_pow_mul_rpow_cancel`.
* `dyadic_le_lintegral_localMaximal`: the constant is `C₁ M + 1` (instead of `C₁ M`), so that
  `ofReal C > 0` and the case `∫ (μ*_λ)^p = ∞` is trivial (`ofReal C * ⊤ = ⊤`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 The argument in `(0, 2π]` and polar coordinates -/

/-- `arg02pi z ∈ (0, 2π]`. -/
theorem arg02pi_mem_Ioc (z : ℂ) : arg02pi z ∈ Ioc 0 (2 * Real.pi) := by
  simpa [arg02pi] using toIocMod_mem_Ioc Real.two_pi_pos 0 (arg z)

/-- `z = |z| e^{i arg02pi z}`. -/
theorem norm_mul_exp_arg02pi_mul_I (z : ℂ) : (‖z‖ : ℂ) * exp (arg02pi z * I) = z := by
  have h := self_sub_toIocDiv_zsmul Real.two_pi_pos 0 (arg z)
  have h2 : arg02pi z = arg z - (toIocDiv Real.two_pi_pos 0 (arg z) : ℝ) * (2 * Real.pi) := by
    rw [arg02pi, ← h, zsmul_eq_mul]
  have h3 : exp (arg02pi z * I) = exp (arg z * I) := by
    have : (arg02pi z : ℂ) * I = arg z * I -
        (toIocDiv Real.two_pi_pos 0 (arg z) : ℤ) * (2 * Real.pi * I) := by
      rw [h2]; push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  rw [h3, Complex.norm_mul_exp_arg_mul_I]

/-- On the circle of radius `s > 0`, `arg02pi (s e^{iθ}) = θ` for `θ ∈ (0, 2π]`. -/
theorem arg02pi_circleMap {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc 0 (2 * Real.pi)) :
    arg02pi (circleMap 0 s θ) = θ := by
  have h1 : circleMap 0 s θ = (s : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
    rw [circleMap, zero_add, Complex.exp_mul_I]
  rw [arg02pi, h1, Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod hs, toIocMod_toIocMod,
    (toIocMod_eq_self _).2 (by simpa using hθ)]

theorem measurable_arg02pi : Measurable arg02pi := by
  have h : ∀ z, arg02pi z = if 0 < arg z then arg z else arg z + 2 * Real.pi := by
    intro z
    split_ifs with h
    · exact (toIocMod_eq_self _).2 ⟨by simpa using h, by
        simpa using (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · rw [arg02pi, toIocMod_eq_iff]
      refine ⟨⟨?_, ?_⟩, -1, by simp⟩
      · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · simpa using not_lt.1 h
  have : arg02pi = fun z ↦ if 0 < arg z then arg z else arg z + 2 * Real.pi := funext h
  rw [this]
  exact Measurable.ite (measurableSet_lt measurable_const Complex.measurable_arg)
    Complex.measurable_arg (Complex.measurable_arg.add_const _)

theorem measurableSet_dyadicRegion (k j : ℕ) : MeasurableSet (dyadicRegion k j) := by
  have h := measurable_arg02pi
  simp only [dyadicRegion, ofPred_and]
  refine (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)))

theorem measurableSet_dyadicAnnulus (k : ℕ) : MeasurableSet (dyadicAnnulus k) := by
  simp only [dyadicAnnulus, ofPred_and]
  exact (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-! ## §2 The partition of `𝔻 ∖ {0}` -/

theorem dyadicRegion_subset_dyadicAnnulus (k j : ℕ) : dyadicRegion k j ⊆ dyadicAnnulus k := by
  intro z hz
  exact ⟨hz.1, hz.2.1⟩

theorem dyadicAnnulus_subset_disc (k : ℕ) : dyadicAnnulus k ⊆ disc := by
  intro z hz
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  simp only [mem_ball, dist_zero_right]
  linarith [hz.2]

/-- On the annulus of index `k`, `2^{−k−1} ≤ 1 − |z| < 2^{−k}`. -/
theorem one_sub_norm_mem_of_mem_dyadicAnnulus {k : ℕ} {z : ℂ} (hz : z ∈ dyadicAnnulus k) :
    (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ < (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨h1, h2⟩ := hz
  constructor <;> linarith

/-- The origin lies in no dyadic annulus (hence in no dyadic region). -/
theorem zero_notMem_dyadicAnnulus (k : ℕ) : (0 : ℂ) ∉ dyadicAnnulus k := by
  intro h
  have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have := h.1
  rw [norm_zero] at this
  linarith

/-- Every `z ∈ 𝔻 ∖ {0}` lies in some dyadic annulus. -/
theorem exists_mem_dyadicAnnulus {z : ℂ} (hz : z ∈ disc) (hz0 : z ≠ 0) :
    ∃ k, z ∈ dyadicAnnulus k := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hz1 : ‖z‖ < 1 := by simpa using hz
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hz1) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z‖ := ⟨n, by
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]⟩
  classical
  have hspec := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - ‖z‖ := fun m hm ↦ Nat.find_min hex hm
  generalize Nat.find hex = k at hspec hmin
  refine ⟨k, ?_, by linarith⟩
  cases k with
  | zero => simp only [pow_zero]; linarith
  | succ k' =>
    have := hmin k' (Nat.lt_succ_self _)
    linarith [not_le.1 this]

/-- `T_{kj} = ∅` unless `1 ≤ j ≤ 2^k`. -/
theorem dyadicRegion_eq_empty {k j : ℕ} (hj : j ∉ Finset.Icc 1 (2 ^ k)) :
    dyadicRegion k j = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨-, -, h1, h2⟩ := hz
  have hθ := arg02pi_mem_Ioc z
  have hu : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  simp only [Finset.mem_Icc, not_and_or, not_le] at hj
  rcases hj with hj | hj
  · have : j = 0 := by omega
    subst this
    simp only [Nat.cast_zero, zero_mul] at h2
    linarith [hθ.1]
  · have hj' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hj
    have h3 : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
    push_cast at hj'
    have : (2 : ℝ) ^ k * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi ≤
        ((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi := by
      gcongr
      linarith
    nlinarith [hθ.2, Real.pi_pos]

/-- The annulus of index `k` is the union of the `2^k` regions `T_{kj}`. -/
theorem dyadicAnnulus_eq_biUnion (k : ℕ) :
    dyadicAnnulus k = ⋃ j ∈ Finset.Icc 1 (2 ^ k), dyadicRegion k j := by
  apply Set.Subset.antisymm
  · intro z hz
    have hθ := arg02pi_mem_Ioc z
    set u : ℝ := (2 : ℝ)⁻¹ ^ k with hu
    have hu0 : 0 < u := by positivity
    have hpi := Real.pi_pos
    have hτ : 0 < 2 * u * Real.pi := by positivity
    have h3 : (2 : ℝ) ^ k * u = 1 := by rw [hu, ← mul_pow]; norm_num
    set t : ℝ := arg02pi z / (2 * u * Real.pi) with ht
    have ht0 : 0 < t := div_pos hθ.1 hτ
    have ht1 : t ≤ (2 ^ k : ℕ) := by
      rw [ht, div_le_iff₀ hτ]
      push_cast
      nlinarith [hθ.2]
    refine Set.mem_iUnion₂.2 ⟨⌈t⌉₊, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 ht0))
    · exact Nat.ceil_le.2 ht1
    · refine ⟨hz.1, hz.2, ?_, ?_⟩
      · have := Nat.ceil_lt_add_one ht0.le
        have h4 : ((⌈t⌉₊ : ℝ) - 1) < t := by linarith
        have e : t * (2 * u * Real.pi) = arg02pi z := by rw [ht]; field_simp
        rw [← hu]
        nlinarith [mul_lt_mul_of_pos_right h4 hτ]
      · have h4 := Nat.le_ceil t
        have e : t * (2 * u * Real.pi) = arg02pi z := by rw [ht]; field_simp
        rw [← hu]
        nlinarith [mul_le_mul_of_nonneg_right h4 hτ.le]
  · exact Set.iUnion₂_subset fun j _ ↦ dyadicRegion_subset_dyadicAnnulus k j

theorem disjoint_dyadicAnnulus {k k' : ℕ} (h : k ≠ k') :
    Disjoint (dyadicAnnulus k) (dyadicAnnulus k') := by
  wlog hlt : k < k' generalizing k k'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  rw [Set.disjoint_left]
  intro z h1 h2
  have : (2 : ℝ)⁻¹ ^ k' ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  linarith [h1.2, h2.1]

theorem disjoint_dyadicRegion {k j k' j' : ℕ} (h : (k, j) ≠ (k', j')) :
    Disjoint (dyadicRegion k j) (dyadicRegion k' j') := by
  by_cases hk : k = k'
  · subst hk
    have hj : j ≠ j' := fun e ↦ h (by rw [e])
    wlog hlt : j < j' generalizing j j'
    · exact (this h.symm hj.symm (lt_of_le_of_ne (not_lt.1 hlt) hj.symm)).symm
    rw [Set.disjoint_left]
    intro z h1 h2
    have hj' : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
    have : (j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi ≤
        ((j' : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi := by
      gcongr
      linarith
    linarith [h1.2.2.2, h2.2.2.1]
  · exact (disjoint_dyadicAnnulus hk).mono (dyadicRegion_subset_dyadicAnnulus k j)
      (dyadicRegion_subset_dyadicAnnulus k' j')

/-! ## §3 Size of the regions and their neighbourhoods -/

/-- `diam T_{kj} ≤ 7 · 2^{−k}` (chord ≤ arc). -/
theorem norm_sub_le_of_mem_dyadicRegion {k j : ℕ} {w w' : ℂ} (hw : w ∈ dyadicRegion k j)
    (hw' : w' ∈ dyadicRegion k j) : ‖w - w'‖ ≤ 7 * (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨hl, hu, hθl, hθu⟩ := hw
  obtain ⟨hl', hu', hθl', hθu'⟩ := hw'
  have hu0 : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k / 2 := by rw [pow_succ]; ring
  have hpi2 := Real.pi_lt_d2
  set θ := arg02pi w
  set θ' := arg02pi w'
  have e1 := norm_mul_exp_arg02pi_mul_I w
  have e2 := norm_mul_exp_arg02pi_mul_I w'
  have e3 : exp (θ' * I) * exp (I * ((θ - θ' : ℝ) : ℂ)) = exp (θ * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have key : w - w' = ((‖w‖ : ℂ) - ‖w'‖) * exp (θ * I) +
      ‖w'‖ * exp (θ' * I) * (exp (I * ((θ - θ' : ℝ) : ℂ)) - 1) := by
    linear_combination (-1 : ℂ) * e1 + e2 - (‖w'‖ : ℂ) * e3
  have hnorm : ‖(‖w‖ : ℂ) - ‖w'‖‖ ≤ (2 : ℝ)⁻¹ ^ k / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hθd : |θ - θ'| ≤ 2 * (2 : ℝ)⁻¹ ^ k * Real.pi := by
    rw [abs_le]; constructor <;> nlinarith
  have hF : ‖exp (I * ((θ - θ' : ℝ) : ℂ)) - 1‖ ≤ 2 * (2 : ℝ)⁻¹ ^ k * Real.pi := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rwa [Real.norm_eq_abs]
  have hw'1 : ‖w'‖ ≤ 1 := by linarith
  have h1 : ‖((‖w‖ : ℂ) - ‖w'‖) * exp (θ * I)‖ ≤ (2 : ℝ)⁻¹ ^ k / 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hnorm
  have h2 : ‖(‖w'‖ : ℂ) * exp (θ' * I) * (exp (I * ((θ - θ' : ℝ) : ℂ)) - 1)‖ ≤
      2 * (2 : ℝ)⁻¹ ^ k * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_norm]
    calc ‖w'‖ * ‖exp (I * ((θ - θ' : ℝ) : ℂ)) - 1‖ ≤ 1 * (2 * (2 : ℝ)⁻¹ ^ k * Real.pi) :=
          mul_le_mul hw'1 hF (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [key]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ ^ k / 2 + 2 * (2 : ℝ)⁻¹ ^ k * Real.pi := add_le_add h1 h2
    _ ≤ 7 * (2 : ℝ)⁻¹ ^ k := by nlinarith

/-- On the circle of radius `s > 0`, membership in `T_{kj}` is a product condition on `(s, θ)`. -/
theorem circleMap_mem_dyadicRegion_iff {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc 0 (2 * Real.pi))
    (k j : ℕ) :
    circleMap 0 s θ ∈ dyadicRegion k j ↔
      s ∈ Ioc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ∧
        θ ∈ Ioc (((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)
          ((j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi) := by
  have h1 : ‖circleMap 0 s θ‖ = s := by simp [abs_of_pos hs]
  simp only [dyadicRegion, mem_ofPred_eq, h1, arg02pi_circleMap hs hθ, mem_Ioc]
  tauto

/-- On `T_{kj}`: `2^{−k−1} ≤ 1 − |w| < 2^{−k}`. -/
theorem one_sub_norm_mem_of_mem_dyadicRegion {k j : ℕ} {w : ℂ} (hw : w ∈ dyadicRegion k j) :
    (2 : ℝ)⁻¹ ^ k / 2 ≤ 1 - ‖w‖ ∧ 1 - ‖w‖ < (2 : ℝ)⁻¹ ^ k := by
  have := one_sub_norm_mem_of_mem_dyadicAnnulus (dyadicRegion_subset_dyadicAnnulus k j hw)
  rw [pow_succ] at this
  constructor <;> linarith [this.1, this.2]

/-- The area of a dyadic region (polar coordinates). -/
theorem volume_dyadicRegion {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
    volume (dyadicRegion k j) = ENNReal.ofReal (Real.pi * (2 : ℝ)⁻¹ ^ k *
      ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 - (1 - (2 : ℝ)⁻¹ ^ k) ^ 2)) := by
  set u : ℝ := (2 : ℝ)⁻¹ ^ k with hu
  have hu0 : 0 < u := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = u / 2 := by rw [hu, pow_succ]; ring
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ k * u = 1 := by rw [hu, ← mul_pow]; norm_num
  have hpi := Real.pi_pos
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  have hjk : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast hj2
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  set a : ℝ := ((j : ℝ) - 1) * (2 * u) * Real.pi with ha
  set b : ℝ := (j : ℝ) * (2 * u) * Real.pi with hb
  have ha0 : 0 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ (j : ℝ) - 1 := by linarith
                         positivity
  have hju : (j : ℝ) * u ≤ 1 := by
    calc (j : ℝ) * u ≤ 2 ^ k * u := mul_le_mul_of_nonneg_right hjk hu0.le
      _ = 1 := h3
  have hb2 : b ≤ 2 * Real.pi := by
    rw [hb]; nlinarith [mul_le_mul_of_nonneg_right hju hpi.le]
  have hba : b - a = 2 * u * Real.pi := by rw [ha, hb]; ring
  have hT := measurableSet_dyadicRegion k j
  have hsub : dyadicRegion k j ⊆ disc :=
    (dyadicRegion_subset_dyadicAnnulus k j).trans (dyadicAnnulus_subset_disc k)
  have h0 : volume (dyadicRegion k j) =
      ∫⁻ z in ball (0 : ℂ) 1, (dyadicRegion k j).indicator 1 z := by
    rw [← lintegral_indicator measurableSet_ball, Set.indicator_indicator,
      Set.inter_eq_right.2 hsub, lintegral_indicator_one hT]
  rw [h0, OC.lintegral_ball_eq_lintegral_circle 0 1 (measurable_one.indicator hT)]
  have hI : Ioc (1 - u) (1 - u / 2) ⊆ Ioo (0 : ℝ) 1 := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have inner : ∀ s ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi), (dyadicRegion k j).indicator 1
        (circleMap 0 s θ) =
      (Ioc (1 - u) (1 - u / 2)).indicator
        (fun s ↦ ENNReal.ofReal s * ENNReal.ofReal (b - a)) s := by
    intro s hs
    by_cases hsI : s ∈ Ioc (1 - u) (1 - u / 2)
    · rw [Set.indicator_of_mem hsI]
      congr 1
      have : ∫⁻ θ in Ioc 0 (2 * Real.pi), (dyadicRegion k j).indicator 1 (circleMap 0 s θ) =
          ∫⁻ θ in Ioc 0 (2 * Real.pi), (Ioc a b).indicator 1 θ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
        have hmem := circleMap_mem_dyadicRegion_iff hs.1 hθ k j
        rw [hpow, ← hu, ← ha, ← hb] at hmem
        by_cases hm : circleMap 0 s θ ∈ dyadicRegion k j
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.1 hm).2]; rfl
        · have h2 : θ ∉ Ioc a b := fun h' ↦ hm (hmem.2 ⟨hsI, h'⟩)
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h2]
      rw [this, lintegral_indicator_one measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.2 (Ioc_subset_Ioc ha0 hb2), Real.volume_Ioc]
    · rw [Set.indicator_of_notMem hsI]
      have : ∫⁻ θ in Ioc 0 (2 * Real.pi), (dyadicRegion k j).indicator 1 (circleMap 0 s θ) =
          ∫⁻ _ in Ioc 0 (2 * Real.pi), (0 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
        have hmem := circleMap_mem_dyadicRegion_iff hs.1 hθ k j
        rw [hpow, ← hu] at hmem
        simp [hmem, hsI]
      rw [this]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioo inner,
    lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 hI]
  have hle : 1 - u ≤ 1 - u / 2 := by linarith
  have hint : ∫⁻ s in Ioc (1 - u) (1 - u / 2), ENNReal.ofReal s =
      ENNReal.ofReal (((1 - u / 2) ^ 2 - (1 - u) ^ 2) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hle, integral_id]
    · exact (continuous_id.integrableOn_Icc (a := 1 - u) (b := 1 - u / 2)).mono_set
        Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change (0 : ℝ) ≤ s
      linarith [hs.1]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal, hint, ← ENNReal.ofReal_mul (by
    have : (0 : ℝ) ≤ (1 - u / 2) ^ 2 - (1 - u) ^ 2 := by nlinarith
    positivity), hpow, hba]
  congr 1
  ring

/-- `|T_{kj}| ≥ (π/4) 2^{−2k}`. -/
theorem volume_dyadicRegion_ge {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
    ENNReal.ofReal (Real.pi / 4 * (2 : ℝ)⁻¹ ^ (2 * k)) ≤ volume (dyadicRegion k j) := by
  rw [volume_dyadicRegion hj]
  apply ENNReal.ofReal_le_ofReal
  have hu0 : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  have hu1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ)⁻¹ ^ (2 * k) = ((2 : ℝ)⁻¹ ^ k) ^ 2 := by rw [pow_mul']
  rw [h2, pow_succ (2 : ℝ)⁻¹ k]
  set u := (2 : ℝ)⁻¹ ^ k
  have : 0 ≤ Real.pi * u ^ 2 * (1 - u) := by
    have : 0 ≤ 1 - u := by linarith
    positivity
  nlinarith

/-- The `c 2^{−k}`-neighbourhood `⋃_{w ∈ T_{kj}} D(w, c 2^{−k})` of a dyadic region. -/
def dyadicNbhd (c : ℝ) (k j : ℕ) : Set ℂ :=
  ⋃ w ∈ dyadicRegion k j, ball w (c * (2 : ℝ)⁻¹ ^ k)

theorem isOpen_dyadicNbhd (c : ℝ) (k j : ℕ) : IsOpen (dyadicNbhd c k j) := by
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- `|U| ≤ π (7 + c)² 2^{−2k}` for the `c 2^{−k}`-neighbourhood `U` of `T_{kj}`. -/
theorem volume_dyadicNbhd_le (c : ℝ) (k j : ℕ) :
    volume (dyadicNbhd c k j) ≤ ENNReal.ofReal (Real.pi * (7 + c) ^ 2 * (2 : ℝ)⁻¹ ^ (2 * k)) := by
  by_cases hne : (dyadicRegion k j).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dyadicNbhd, hne]
  obtain ⟨w₀, hw₀⟩ := hne
  have hsub : dyadicNbhd c k j ⊆ ball w₀ ((7 + c) * (2 : ℝ)⁻¹ ^ k) := by
    intro z hz
    simp only [dyadicNbhd, mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_of_mem_dyadicRegion hw hw₀
    calc ‖z - w₀‖ ≤ ‖z - w‖ + ‖w - w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < _ := by linarith
  refine (measure_mono hsub).trans ?_
  rcases le_or_gt 0 ((7 + c) * (2 : ℝ)⁻¹ ^ k) with hr | hr
  · rw [OC.volume_ball_complex _ hr]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_mul']
    apply le_of_eq
    ring
  · rw [ball_eq_empty.2 hr.le]; simp

/-- For `c < 1/2` the neighbourhood stays inside `𝔻`. -/
theorem dyadicNbhd_subset_disc {c : ℝ} (hc : c < 1 / 2) (k j : ℕ) : dyadicNbhd c k j ⊆ disc := by
  intro z hz
  simp only [dyadicNbhd, mem_iUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [mem_ball, dist_eq_norm] at hz
  obtain ⟨h1, h2⟩ := one_sub_norm_mem_of_mem_dyadicRegion hw
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (z - w)]
  have : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  simp only [mem_ball, dist_zero_right]
  nlinarith [mul_nonneg hc0.le (show 0 ≤ (1 - ‖w‖) - (2 : ℝ)⁻¹ ^ k / 2 by linarith),
    mul_pos (sub_pos.2 hc) (show 0 < 1 - ‖w‖ by linarith)]

/-- `D(w, c(1 − |w|)) ⊆ U` for `w ∈ T_{kj}`. -/
theorem ball_subset_dyadicNbhd (c : ℝ) {k j : ℕ} {w : ℂ} (hw : w ∈ dyadicRegion k j) :
    ball w (c * (1 - ‖w‖)) ⊆ dyadicNbhd c k j := by
  obtain ⟨h1, h2⟩ := one_sub_norm_mem_of_mem_dyadicRegion hw
  have hu0 : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  rcases le_or_gt c 0 with hc | hc
  · rw [ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hc (by linarith [h1, hu0]))]
    exact empty_subset _
  · exact (ball_subset_ball (mul_le_mul_of_nonneg_left h2.le hc.le)).trans
      (Set.subset_biUnion_of_mem (u := fun w ↦ ball w (c * (2 : ℝ)⁻¹ ^ k)) hw)

/-- A point of the `c 2^{−k}`-neighbourhood of `T_{kj}`, `c ≤ 1`, has `(1 − |z|)/2 < 2^{−k}`. -/
theorem half_one_sub_norm_lt_of_mem_dyadicNbhd {c : ℝ} (hc : c ≤ 1) {k j : ℕ} {z : ℂ}
    (hz : z ∈ dyadicNbhd c k j) : (1 - ‖z‖) / 2 < (2 : ℝ)⁻¹ ^ k := by
  simp only [dyadicNbhd, mem_iUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [mem_ball, dist_eq_norm] at hz
  obtain ⟨-, h2⟩ := one_sub_norm_mem_of_mem_dyadicRegion hw
  have hu0 : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  have := norm_sub_norm_le w z
  rw [norm_sub_rev] at this
  nlinarith [mul_le_mul_of_nonneg_right hc hu0.le]

/-- If `T_{kj}` meets `D(z, λ(1 − |z|))`, then `z` lies in the `(1 − λ)⁻¹ 2^{−k}`-neighbourhood
of `T_{kj}`. -/
theorem mem_dyadicNbhd_of_nonempty {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {k j : ℕ} {z : ℂ}
    (h : (dyadicRegion k j ∩ ball z (lam * (1 - ‖z‖))).Nonempty) :
    z ∈ dyadicNbhd (1 - lam)⁻¹ k j := by
  obtain ⟨w, hw, hwz⟩ := h
  obtain ⟨hl0, hl1⟩ := hlam
  rw [mem_ball, dist_eq_norm] at hwz
  obtain ⟨-, h2⟩ := one_sub_norm_mem_of_mem_dyadicRegion hw
  have hdz : 0 < 1 - ‖z‖ := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (w - z)]
  have hL : (1 - lam)⁻¹ * (1 - lam) = 1 := inv_mul_cancel₀ (by linarith)
  have hL0 : 0 < (1 - lam)⁻¹ := inv_pos.2 (by linarith)
  have h3 := norm_sub_norm_le w z
  have h4 : (1 - lam) * (1 - ‖z‖) < (2 : ℝ)⁻¹ ^ k := by nlinarith
  have h5 : 1 - ‖z‖ < (1 - lam)⁻¹ * (2 : ℝ)⁻¹ ^ k := by
    calc 1 - ‖z‖ = (1 - lam)⁻¹ * ((1 - lam) * (1 - ‖z‖)) := by rw [← mul_assoc, hL, one_mul]
      _ < _ := mul_lt_mul_of_pos_left h4 hL0
  simp only [dyadicNbhd, mem_iUnion]
  refine ⟨w, hw, ?_⟩
  rw [mem_ball, dist_eq_norm, norm_sub_rev]
  nlinarith

/-- If `z` lies in the `λ/(2(1 + λ)) 2^{−k}`-neighbourhood of `T_{kj}`, then `T_{kj}` meets
`D(z, λ(1 − |z|))`. -/
theorem nonempty_of_mem_dyadicNbhd {lam : ℝ} (hlam : 0 < lam) {k j : ℕ} {z : ℂ}
    (hz : z ∈ dyadicNbhd (lam / (2 * (1 + lam))) k j) :
    (dyadicRegion k j ∩ ball z (lam * (1 - ‖z‖))).Nonempty := by
  simp only [dyadicNbhd, mem_iUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [mem_ball, dist_eq_norm] at hz
  obtain ⟨h1, -⟩ := one_sub_norm_mem_of_mem_dyadicRegion hw
  have hK : 0 < 1 + lam := by linarith
  have h3 := norm_sub_norm_le z w
  have hc : lam / (2 * (1 + lam)) * (2 : ℝ)⁻¹ ^ k ≤ lam / (1 + lam) * (1 - ‖w‖) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK]
    nlinarith [mul_pos hlam hK]
  have h4 : ‖z - w‖ * (1 + lam) < lam * (1 - ‖w‖) := by
    have := hz.trans_le hc
    rw [div_mul_eq_mul_div, lt_div_iff₀ hK] at this
    exact this
  refine ⟨w, hw, ?_⟩
  rw [mem_ball, dist_eq_norm, norm_sub_rev]
  nlinarith [mul_nonneg hlam.le (show 0 ≤ (1 - ‖z‖) - (1 - ‖w‖) + ‖z - w‖ by
    linarith)]

/-! ## Finite families of indices -/

open scoped Classical in
/-- The finite set of `(k, j)` with `k < K`, `1 ≤ j ≤ 2^k` and `p k j`. -/
def sigmaPairs (K : ℕ) (p : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((Finset.range K).sigma fun k ↦ (Finset.Icc 1 (2 ^ k)).filter (p k)).map
    (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding

theorem mem_sigmaPairs {K : ℕ} {p : ℕ → ℕ → Prop} {kj : ℕ × ℕ} :
    kj ∈ sigmaPairs K p ↔ kj.1 < K ∧ kj.2 ∈ Finset.Icc 1 (2 ^ kj.1) ∧ p kj.1 kj.2 := by
  classical
  obtain ⟨k, j⟩ := kj
  simp only [sigmaPairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨k', j'⟩, ⟨h1, h2, h3⟩, h4⟩
    simp only [Equiv.sigmaEquivProd_apply, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨k, j⟩, ⟨h1, h2, h3⟩, rfl⟩

open scoped Classical in
theorem sum_sigmaPairs {M : Type*} [AddCommMonoid M] (K : ℕ) (p : ℕ → ℕ → Prop) (g : ℕ → ℕ → M) :
    ∑ kj ∈ sigmaPairs K p, g kj.1 kj.2 =
      ∑ k ∈ Finset.range K, ∑ j ∈ (Finset.Icc 1 (2 ^ k)).filter (p k), g k j := by
  classical
  rw [sigmaPairs, Finset.sum_map, Finset.sum_sigma]
  rfl

open scoped Classical in
/-- The sum over `sigmaPairs` is bounded by the double `tsum`. -/
theorem sum_sigmaPairs_le_tsum (K : ℕ) (p : ℕ → ℕ → Prop) (g : ℕ → ℕ → ℝ≥0∞) :
    ∑ kj ∈ sigmaPairs K p, g kj.1 kj.2 ≤ ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k), g k j := by
  classical
  rw [sum_sigmaPairs]
  refine le_trans (Finset.sum_le_sum fun k _ ↦
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
  exact sum_le_tsum _

/-- A finite family of indices `(k, j)` with `1 ≤ j ≤ 2^k`: its sum is bounded by the double
`tsum`. -/
theorem sum_le_tsum_of_mem_Icc (S : Finset (ℕ × ℕ))
    (hS : ∀ kj ∈ S, kj.2 ∈ Finset.Icc 1 (2 ^ kj.1)) (g : ℕ → ℕ → ℝ≥0∞) :
    ∑ kj ∈ S, g kj.1 kj.2 ≤ ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k), g k j := by
  have h : S ⊆ sigmaPairs (S.sup Prod.fst + 1) (fun _ _ ↦ True) := fun kj hkj ↦
    mem_sigmaPairs.2 ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hkj), hS kj hkj, trivial⟩
  exact (Finset.sum_le_sum_of_subset h).trans (sum_sigmaPairs_le_tsum _ _ _)

/-! ## §4 Bounded overlap -/

/-- **Packing.** At most `3364/(1 − λ)²` dyadic regions meet a disc `D(z, λ(1 − |z|))`. -/
theorem card_le_of_nonempty_inter_ball {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (s : Finset (ℕ × ℕ))
    (hs : ∀ kj ∈ s, (dyadicRegion kj.1 kj.2 ∩ ball z (lam * (1 - ‖z‖))).Nonempty) :
    (s.card : ℝ) ≤ 3364 / (1 - lam) ^ 2 := by
  classical
  obtain ⟨hl0, hl1⟩ := hlam
  have hl2 : 0 < (1 - lam) ^ 2 := by nlinarith
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨kj₀, hkj₀⟩ := hne
  obtain ⟨w₀, -, hw₀⟩ := hs kj₀ hkj₀
  have hδ : 0 < 1 - ‖z‖ := by
    rw [mem_ball, dist_eq_norm] at hw₀
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (w₀ - z)]
  set δ : ℝ := 1 - ‖z‖
  -- the facts for each element of `s`
  have key : ∀ kj ∈ s, (1 - lam) * δ < (2 : ℝ)⁻¹ ^ kj.1 ∧ (2 : ℝ)⁻¹ ^ kj.1 < 4 * δ ∧
      dyadicRegion kj.1 kj.2 ⊆ ball z (29 * δ) ∧ kj.2 ∈ Finset.Icc 1 (2 ^ kj.1) := by
    intro kj hkj
    obtain ⟨w, hwT, hw⟩ := hs kj hkj
    rw [mem_ball, dist_eq_norm] at hw
    obtain ⟨h1, h2⟩ := one_sub_norm_mem_of_mem_dyadicRegion hwT
    have h3 := norm_sub_norm_le w z
    have h3' := norm_sub_norm_le z w
    rw [norm_sub_rev] at h3'
    have hu0 : 0 < (2 : ℝ)⁻¹ ^ kj.1 := by positivity
    have hlz : lam * δ < δ := by nlinarith
    refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
    · intro w' hw'
      have := norm_sub_le_of_mem_dyadicRegion hw' hwT
      rw [mem_ball, dist_eq_norm]
      calc ‖w' - z‖ ≤ ‖w' - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 29 * δ := by nlinarith
    · by_contra hj
      have := dyadicRegion_eq_empty hj
      rw [this] at hwT
      exact hwT
  have hvol : ∀ kj ∈ s, ENNReal.ofReal (Real.pi / 4 * ((1 - lam) ^ 2 * δ ^ 2)) ≤
      volume (dyadicRegion kj.1 kj.2) := by
    intro kj hkj
    obtain ⟨h1, -, -, h4⟩ := key kj hkj
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (volume_dyadicRegion_ge h4)
    have h5 : (2 : ℝ)⁻¹ ^ (2 * kj.1) = ((2 : ℝ)⁻¹ ^ kj.1) ^ 2 := by rw [pow_mul']
    rw [h5]
    have h7 : ((1 - lam) * δ) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ kj.1) ^ 2 := by gcongr
    have := Real.pi_pos
    nlinarith
  have hsum : ∑ kj ∈ s, volume (dyadicRegion kj.1 kj.2) ≤ volume (ball z (29 * δ)) := by
    rw [← measure_biUnion_finset (s := s) (f := fun kj ↦ dyadicRegion kj.1 kj.2)
      (fun a _ b _ hab ↦ disjoint_dyadicRegion (by simpa using hab))
      (fun kj _ ↦ measurableSet_dyadicRegion kj.1 kj.2)]
    exact measure_mono (Set.iUnion₂_subset fun kj hkj ↦ (key kj hkj).2.2.1)
  have hlow : (s.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 4 * ((1 - lam) ^ 2 * δ ^ 2)) ≤
      ∑ kj ∈ s, volume (dyadicRegion kj.1 kj.2) := by
    calc (s.card : ℝ≥0∞) * _ = ∑ _kj ∈ s,
          ENNReal.ofReal (Real.pi / 4 * ((1 - lam) ^ 2 * δ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hvol
  have hP : 0 < Real.pi * δ ^ 2 := by positivity
  have hsum' : (s.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 4 * ((1 - lam) ^ 2 * δ ^ 2)) ≤
      ENNReal.ofReal (Real.pi * (29 * δ) ^ 2) :=
    hlow.trans (hsum.trans_eq (OC.volume_ball_complex z (by positivity)))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum'
  rw [le_div_iff₀ hl2]
  have : ((s.card : ℝ) * (1 - lam) ^ 2) * (Real.pi * δ ^ 2) ≤ 3364 * (Real.pi * δ ^ 2) := by
    nlinarith [hsum']
  exact le_of_mul_le_mul_right this hP

/-- **Bounded overlap** of the neighbourhoods `U_{kj} = dyadicNbhd (λ/(2(1 + λ))) k j`. -/
theorem tsum_indicator_dyadicNbhd_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        (dyadicNbhd (lam / (2 * (1 + lam))) k j).indicator (1 : ℂ → ℝ≥0∞) z ≤
      ENNReal.ofReal (3364 / (1 - lam) ^ 2) := by
  classical
  obtain ⟨hl0, hl1⟩ := hlam
  have hc : lam / (2 * (1 + lam)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  by_cases hz : z ∈ disc
  swap
  · have : ∀ k j, (dyadicNbhd (lam / (2 * (1 + lam))) k j).indicator (1 : ℂ → ℝ≥0∞) z = 0 :=
      fun k j ↦ Set.indicator_of_notMem (fun h ↦ hz (dyadicNbhd_subset_disc hc k j h)) _
    simp [this]
  have hδ : 0 < 1 - ‖z‖ := by simpa using hz
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hk : ∀ k j, z ∈ dyadicNbhd (lam / (2 * (1 + lam))) k j → k < K := by
    intro k j h
    have := half_one_sub_norm_lt_of_mem_dyadicNbhd (by linarith) h
    by_contra hKk
    have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 hKk)
    linarith
  set p : ℕ → ℕ → Prop := fun k j ↦ z ∈ dyadicNbhd (lam / (2 * (1 + lam))) k j with hp
  have hterm : ∀ k ∉ Finset.range K, ∑ j ∈ Finset.Icc 1 (2 ^ k),
      (dyadicNbhd (lam / (2 * (1 + lam))) k j).indicator (1 : ℂ → ℝ≥0∞) z = 0 := by
    intro k hkK
    refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun h ↦ hkK ?_) _
    exact Finset.mem_range.2 (hk k j h)
  rw [tsum_eq_sum hterm]
  have hind : ∀ k j, (dyadicNbhd (lam / (2 * (1 + lam))) k j).indicator (1 : ℂ → ℝ≥0∞) z =
      if p k j then 1 else 0 := fun k j ↦ by
    simp only [Set.indicator_apply, hp, Pi.one_apply]
  simp_rw [hind]
  have : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 (2 ^ k), (if p k j then (1 : ℝ≥0∞) else 0) =
      (sigmaPairs K p).card := by
    have h1 : ((sigmaPairs K p).card : ℝ≥0∞) = ∑ _ ∈ sigmaPairs K p, (1 : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Eq.trans ?_ (sum_sigmaPairs K p (fun _ _ ↦ (1 : ℝ≥0∞))).symm
    simp_rw [Finset.sum_filter]
  rw [this, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine card_le_of_nonempty_inter_ball (z := z) ⟨hl0, hl1⟩ (sigmaPairs K p) fun kj hkj ↦ ?_
  exact nonempty_of_mem_dyadicNbhd hl0 (mem_sigmaPairs.1 hkj).2.2

/-! ## §5 The two inequalities -/

theorem ofReal_inv_two_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- **Finite covering.** For `1/2 ≤ |z| < 1`, the disc `D(z, λ(1 − |z|))` is covered by the
finitely many dyadic regions that meet it. -/
theorem exists_finset_dyadicRegion_cover {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ disc) (hz2 : 1 / 2 ≤ ‖z‖) :
    ∃ S : Finset (ℕ × ℕ), (∀ kj ∈ S, kj.2 ∈ Finset.Icc 1 (2 ^ kj.1) ∧
        (dyadicRegion kj.1 kj.2 ∩ ball z (lam * (1 - ‖z‖))).Nonempty) ∧
      ball z (lam * (1 - ‖z‖)) ⊆ ⋃ kj ∈ S, dyadicRegion kj.1 kj.2 := by
  classical
  obtain ⟨-, hl1⟩ := hlam
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hδ : 0 < 1 - ‖z‖ := by linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (mul_pos (sub_pos.2 hl1) hδ)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  set B := ball z (lam * (1 - ‖z‖)) with hB
  set p : ℕ → ℕ → Prop := fun k j ↦ (dyadicRegion k j ∩ B).Nonempty
  refine ⟨sigmaPairs K p, fun kj hkj ↦ ?_, fun w hw ↦ ?_⟩
  · have := mem_sigmaPairs.1 hkj
    exact ⟨this.2.1, this.2.2⟩
  · have hw' := hw
    rw [hB, mem_ball, dist_eq_norm] at hw'
    have h1 := norm_sub_norm_le w z
    have h2 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h2
    have hlz : lam * (1 - ‖z‖) < 1 - ‖z‖ := by nlinarith
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h2
      simp only [zero_sub, norm_neg] at hw'
      linarith
    have hwd : w ∈ disc := by
      simp only [mem_ball, dist_zero_right]
      linarith
    obtain ⟨k, hk⟩ := exists_mem_dyadicAnnulus hwd hw0
    have hk' := hk
    rw [dyadicAnnulus_eq_biUnion] at hk'
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.1 hk'
    obtain ⟨-, h3⟩ := one_sub_norm_mem_of_mem_dyadicAnnulus hk
    have hkK : k < K := by
      by_contra hKk
      have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 hKk)
      nlinarith
    exact Set.mem_iUnion₂.2 ⟨(k, j), mem_sigmaPairs.2 ⟨hkK, hj, w, hwj, hw⟩, hwj⟩

/-- **`(⇐)`, pointwise.** For `1/2 ≤ |z| < 1`,
`μ*_λ(z)^p ≤ M^{p−1} ∑_{k,j} μ(T_{kj})^p 1_{U'_{kj}}(z)`, `M = 3364/(1 − λ)²`,
`U'_{kj} = dyadicNbhd ((1 − λ)⁻¹) k j`. -/
theorem localMaximal_rpow_le_tsum {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p)
    (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) (hz2 : 1 / 2 ≤ ‖z‖) :
    localMaximal disc lam μ z ^ p ≤ ENNReal.ofReal ((3364 / (1 - lam) ^ 2) ^ (p - 1)) *
      ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        μ (dyadicRegion k j) ^ p * (dyadicNbhd (1 - lam)⁻¹ k j).indicator (1 : ℂ → ℝ≥0∞) z := by
  classical
  obtain ⟨S, hS, hcov⟩ := exists_finset_dyadicRegion_cover hlam hz hz2
  have hp0 : 0 ≤ p := by linarith
  set g : ℕ → ℕ → ℝ≥0∞ := fun k j ↦
    μ (dyadicRegion k j) ^ p * (dyadicNbhd (1 - lam)⁻¹ k j).indicator (1 : ℂ → ℝ≥0∞) z with hg
  rw [localMaximal_disc_eq hlam.1 μ hz]
  have h1 : μ (ball z (lam * (1 - ‖z‖))) ≤ ∑ kj ∈ S, μ (dyadicRegion kj.1 kj.2) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le S _)
  have h2 := ENNReal.rpow_sum_le_const_mul_sum_rpow S (fun kj ↦ μ (dyadicRegion kj.1 kj.2)) hp
  have h3 : (S.card : ℝ≥0∞) ^ (p - 1) ≤ ENNReal.ofReal ((3364 / (1 - lam) ^ 2) ^ (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by have := hlam.2; positivity) (by linarith)]
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal
      (card_le_of_nonempty_inter_ball hlam S fun kj hkj ↦ (hS kj hkj).2)
  have h4 : ∑ kj ∈ S, μ (dyadicRegion kj.1 kj.2) ^ p = ∑ kj ∈ S, g kj.1 kj.2 := by
    refine Finset.sum_congr rfl fun kj hkj ↦ ?_
    have hz' : z ∈ dyadicNbhd (1 - lam)⁻¹ kj.1 kj.2 := mem_dyadicNbhd_of_nonempty hlam (hS kj hkj).2
    simp [hg, Set.indicator_of_mem hz']
  calc μ (ball z (lam * (1 - ‖z‖))) ^ p ≤ (∑ kj ∈ S, μ (dyadicRegion kj.1 kj.2)) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0
    _ ≤ _ := h2
    _ ≤ ENNReal.ofReal ((3364 / (1 - lam) ^ 2) ^ (p - 1)) *
          ∑ kj ∈ S, μ (dyadicRegion kj.1 kj.2) ^ p := mul_le_mul_left h3 _
    _ ≤ _ := by
        rw [h4]
        exact mul_le_mul_right (sum_le_tsum_of_mem_Icc S (fun kj hkj ↦ (hS kj hkj).1) g) _

/-- **`(⇐)`, the compact part.** `∫_{|z| < 1/2} (μ*_λ)^p < ∞` for `μ` locally finite on `𝔻`. -/
theorem lintegral_localMaximal_rpow_ball_half_lt_top {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p < ∞ := by
  obtain ⟨hl0, hl1⟩ := hlam
  have hρ : (1 + lam) / 2 < 1 := by linarith
  have hm : μ (closedBall (0 : ℂ) ((1 + lam) / 2)) < ∞ :=
    hμ _ (isCompact_closedBall _ _) (closedBall_subset_ball hρ)
  calc ∫⁻ z in ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p
      ≤ ∫⁻ _ in ball (0 : ℂ) (1 / 2), μ (closedBall (0 : ℂ) ((1 + lam) / 2)) ^ p := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        have hzd : z ∈ disc := ball_subset_ball (by norm_num) hz
        rw [localMaximal_disc_eq hl0 μ hzd]
        refine ENNReal.rpow_le_rpow (measure_mono ?_) hp
        intro w hw
        rw [mem_ball, dist_eq_norm] at hw
        have hz' : ‖z‖ < 1 / 2 := by simpa using hz
        have := norm_sub_norm_le w z
        simp only [mem_closedBall, dist_zero_right]
        nlinarith
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp hm.ne) measure_ball_lt_top

/-- **`(⇐)`, the boundary part.**
`∫_{1/2 ≤ |z| < 1} (μ*_λ)^p ≤ C ∑_k 2^{−2k} ∑_j μ(T_{kj})^p`. -/
theorem lintegral_localMaximal_rpow_le_dyadic {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ,
      ∫⁻ z in disc \ ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
          ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p := by
  classical
  have hl2 : 0 < (1 - lam) := by linarith [hlam.2]
  set L : ℝ := (1 - lam)⁻¹
  set M : ℝ := 3364 / (1 - lam) ^ 2
  have hM0 : 0 ≤ M ^ (p - 1) := by positivity
  refine ⟨M ^ (p - 1) * (Real.pi * (7 + L) ^ 2), by positivity, fun μ ↦ ?_⟩
  set D : Set ℂ := disc \ ball (0 : ℂ) (1 / 2)
  have hDm : MeasurableSet D := measurableSet_ball.diff measurableSet_ball
  have hUm : ∀ k j, MeasurableSet (dyadicNbhd L k j) := fun k j ↦
    (isOpen_dyadicNbhd L k j).measurableSet
  have hmeas : ∀ k, AEMeasurable (fun z ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      μ (dyadicRegion k j) ^ p * (dyadicNbhd L k j).indicator (1 : ℂ → ℝ≥0∞) z)
      (volume.restrict D) := fun k ↦
    (Finset.measurable_sum _ fun j _ ↦
      (measurable_one.indicator (hUm k j)).const_mul _).aemeasurable
  have hk : ∀ k, ∫⁻ z in D, ∑ j ∈ Finset.Icc 1 (2 ^ k),
      μ (dyadicRegion k j) ^ p * (dyadicNbhd L k j).indicator (1 : ℂ → ℝ≥0∞) z ≤
      ENNReal.ofReal (Real.pi * (7 + L) ^ 2) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p) := by
    intro k
    rw [lintegral_finsetSum _ fun j _ ↦ (measurable_one.indicator (hUm k j)).const_mul _,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hUm k j)),
      lintegral_indicator_one (hUm k j)]
    calc μ (dyadicRegion k j) ^ p * (volume.restrict D) (dyadicNbhd L k j)
        ≤ μ (dyadicRegion k j) ^ p * ENNReal.ofReal (Real.pi * (7 + L) ^ 2 * (2 : ℝ)⁻¹ ^ (2 * k)) :=
          mul_le_mul_right ((Measure.restrict_le_self _).trans (volume_dyadicNbhd_le L k j)) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_inv_two_pow]
          ring
  calc ∫⁻ z in D, localMaximal disc lam μ z ^ p
      ≤ ∫⁻ z in D, ENNReal.ofReal (M ^ (p - 1)) * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          μ (dyadicRegion k j) ^ p * (dyadicNbhd L k j).indicator (1 : ℂ → ℝ≥0∞) z := by
        refine setLIntegral_mono' hDm fun z hz ↦ ?_
        refine localMaximal_rpow_le_tsum hlam hp μ hz.1 ?_
        have := hz.2
        rw [mem_ball, dist_zero_right, not_lt] at this
        exact this
    _ = ENNReal.ofReal (M ^ (p - 1)) * ∑' k : ℕ, ∫⁻ z in D, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          μ (dyadicRegion k j) ^ p * (dyadicNbhd L k j).indicator (1 : ℂ → ℝ≥0∞) z := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hmeas]
    _ ≤ ENNReal.ofReal (M ^ (p - 1)) * ∑' k : ℕ, ENNReal.ofReal (Real.pi * (7 + L) ^ 2) *
          ((2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p) :=
        mul_le_mul_right (tsum_le_tsum hk) _
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hM0]

/-- Tonelli for two `σ`-finite measures on `ℂ`. -/
theorem lintegral_swap_aux (f : ℂ → ℂ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (ν μ' : Measure ℂ) [SFinite ν] [SFinite μ'] :
    ∫⁻ w, (∫⁻ z, f z w ∂ν) ∂μ' = ∫⁻ z, (∫⁻ w, f z w ∂μ') ∂ν :=
  lintegral_lintegral_swap (f := fun w z ↦ f z w) (hf.comp measurable_swap).aemeasurable

/-- A point `z` with `|z − w| < c (1 − |w|)`, `c = λ/(2(1 + λ))`, has `w ∈ D(z, λ(1 − |z|))`. -/
theorem dist_lt_of_norm_sub_lt {lam : ℝ} (hlam : 0 < lam) {w z : ℂ}
    (h : ‖z - w‖ < lam / (2 * (1 + lam)) * (1 - ‖w‖)) : dist w z < lam * (1 - ‖z‖) := by
  have hK : 0 < 1 + lam := by linarith
  have h3 := norm_sub_norm_le z w
  have hδw : 0 < 1 - ‖w‖ := by
    by_contra hh
    push Not at hh
    have : lam / (2 * (1 + lam)) * (1 - ‖w‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
    linarith [norm_nonneg (z - w)]
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h
  rw [dist_comm, dist_eq_norm]
  nlinarith [mul_pos hlam hδw, mul_nonneg hlam.le (show 0 ≤ (1 - ‖z‖) - (1 - ‖w‖) + ‖z - w‖ by
    linarith)]

/-- **`(⇒)`, one region (Tonelli).**
`μ(T_{kj}) ≤ 16(1 + λ)²/(πλ²) · 2^{2k} ∫_{U_{kj}} μ*_λ`. -/
theorem measure_dyadicRegion_le_lintegral {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (k j : ℕ) :
    μ (dyadicRegion k j) ≤ ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) *
      (2 : ℝ≥0∞) ^ (2 * k) *
        ∫⁻ z in dyadicNbhd (lam / (2 * (1 + lam))) k j, localMaximal disc lam μ z := by
  classical
  obtain ⟨hl0, hl1⟩ := hlam
  set c : ℝ := lam / (2 * (1 + lam)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 / 2 := by
    rw [hc, div_lt_iff₀ (by positivity)]; linarith
  set T := dyadicRegion k j
  set U := dyadicNbhd c k j
  have hT : MeasurableSet T := measurableSet_dyadicRegion k j
  have hU : MeasurableSet U := (isOpen_dyadicNbhd c k j).measurableSet
  have hμT : μ T < ∞ := by
    have hsub : T ⊆ closedBall (0 : ℂ) (1 - (2 : ℝ)⁻¹ ^ (k + 1)) := fun w hw ↦ by
      simp only [mem_closedBall, dist_zero_right]; exact hw.2.1
    have : 0 < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    exact lt_of_le_of_lt (measure_mono hsub)
      (hμ _ (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith)))
  have : IsFiniteMeasure (μ.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hμT⟩
  set S : Set (ℂ × ℂ) := {p | dist p.2 p.1 < lam * (1 - ‖p.1‖)}
  have hSm : MeasurableSet S := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  set f : ℂ → ℂ → ℝ≥0∞ := fun z w ↦ S.indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, w) with hf
  have hfm : Measurable (Function.uncurry f) := measurable_one.indicator hSm
  have hfball : ∀ z w,
      f z w = (ball z (lam * (1 - ‖z‖))).indicator (1 : ℂ → ℝ≥0∞) w := fun z w ↦ rfl
  -- pointwise bound
  have hpt : ∀ z ∈ U, ∫⁻ w, f z w ∂(μ.restrict T) ≤ localMaximal disc lam μ z := by
    intro z hz
    have hzd : z ∈ disc := dyadicNbhd_subset_disc hc1 k j hz
    simp_rw [hfball]
    rw [lintegral_indicator_one measurableSet_ball, localMaximal_disc_eq hl0 μ hzd]
    exact Measure.restrict_le_self _
  -- lower bound for the inner integral
  have hin : ∀ w ∈ T, ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2) ≤
      ∫⁻ z in U, f z w := by
    intro w hw
    obtain ⟨h1, -⟩ := one_sub_norm_mem_of_mem_dyadicRegion hw
    have hb : ball w (c * (2 : ℝ)⁻¹ ^ k / 2) ⊆ U :=
      (ball_subset_ball (by nlinarith)).trans (ball_subset_dyadicNbhd c hw)
    calc ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2)
        = volume (ball w (c * (2 : ℝ)⁻¹ ^ k / 2)) :=
          (OC.volume_ball_complex _ (by positivity)).symm
      _ = ∫⁻ _ in ball w (c * (2 : ℝ)⁻¹ ^ k / 2), 1 := by simp
      _ = ∫⁻ z in ball w (c * (2 : ℝ)⁻¹ ^ k / 2), f z w := by
          refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
          have hz' : z ∈ ball w (c * (1 - ‖w‖)) :=
            ball_subset_ball (by nlinarith) hz
          rw [mem_ball, dist_eq_norm] at hz'
          have hzS : (z, w) ∈ S := dist_lt_of_norm_sub_lt hl0 hz'
          simp only [hf, Set.indicator_of_mem hzS, Pi.one_apply]
      _ ≤ ∫⁻ z in U, f z w := lintegral_mono_set hb
  -- Tonelli
  have hmain : ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2) * μ T ≤
      ∫⁻ z in U, localMaximal disc lam μ z := by
    calc ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2) * μ T
        = ∫⁻ _ in T, ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ w in T, (∫⁻ z in U, f z w) ∂μ := setLIntegral_mono' hT hin
      _ = ∫⁻ z in U, (∫⁻ w in T, f z w ∂μ) :=
          lintegral_swap_aux f hfm (volume.restrict U) (μ.restrict T)
      _ ≤ ∫⁻ z in U, localMaximal disc lam μ z := setLIntegral_mono' hU hpt
  have hAB : (ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) * (2 : ℝ≥0∞) ^ (2 * k)) *
      (ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2)) = 1 := by
    have h1 : 16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2) * (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2) =
        ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
      rw [hc]
      field_simp
      ring
    calc (ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) * (2 : ℝ≥0∞) ^ (2 * k)) *
          ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2)
        = (ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) *
          ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2)) * (2 : ℝ≥0∞) ^ (2 * k) := by
          ring
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ 2) * (2 : ℝ≥0∞) ^ (2 * k) := by
          rw [← ENNReal.ofReal_mul (by positivity), h1]
      _ = 1 := by
          rw [← pow_mul', ofReal_inv_two_pow, ← mul_pow,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc μ T = ((ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) *
          (2 : ℝ≥0∞) ^ (2 * k)) *
          ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2)) * μ T := by
        rw [hAB, one_mul]
    _ = (ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) * (2 : ℝ≥0∞) ^ (2 * k)) *
          (ENNReal.ofReal (Real.pi * (c * (2 : ℝ)⁻¹ ^ k / 2) ^ 2) * μ T) := by ring
    _ ≤ _ := mul_le_mul_right hmain _

/-- The power bookkeeping `2^{−n} (a 2^n)^p (b 2^{−n})^{p−1} = a^p b^{p−1}` in `ℝ≥0∞`. -/
theorem inv_two_pow_mul_rpow_cancel (a b J : ℝ≥0∞) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (2 : ℝ≥0∞)⁻¹ ^ n * ((a * (2 : ℝ≥0∞) ^ n) ^ p * ((b * (2 : ℝ≥0∞)⁻¹ ^ n) ^ (p - 1) * J)) =
      a ^ p * b ^ (p - 1) * J := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hQ0 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hQt : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hR0 : ((2 : ℝ≥0∞) ^ n) ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQt).ne'
  have hRt : ((2 : ℝ≥0∞) ^ n) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp1 hQt
  have h1 : ((2 : ℝ≥0∞) ^ n) ^ p = ((2 : ℝ≥0∞) ^ n) ^ (p - 1) * (2 : ℝ≥0∞) ^ n := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ hQ0 hQt, ENNReal.rpow_one]
  have h2 : ((2 : ℝ≥0∞)⁻¹ ^ n) ^ (p - 1) = (((2 : ℝ≥0∞) ^ n) ^ (p - 1))⁻¹ := by
    rw [← ENNReal.inv_pow, ENNReal.inv_rpow]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp1, h1, h2,
    ← ENNReal.inv_pow]
  calc ((2 : ℝ≥0∞) ^ n)⁻¹ * (a ^ p * (((2 : ℝ≥0∞) ^ n) ^ (p - 1) * (2 : ℝ≥0∞) ^ n) *
        (b ^ (p - 1) * (((2 : ℝ≥0∞) ^ n) ^ (p - 1))⁻¹ * J))
      = a ^ p * b ^ (p - 1) * J * (((2 : ℝ≥0∞) ^ n)⁻¹ * (2 : ℝ≥0∞) ^ n) *
          (((2 : ℝ≥0∞) ^ n) ^ (p - 1) * (((2 : ℝ≥0∞) ^ n) ^ (p - 1))⁻¹) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hQ0 hQt, ENNReal.mul_inv_cancel hR0 hRt]; ring

/-- **`(⇒)`, one region with the power `p` (Hölder).**
`2^{−2k} μ(T_{kj})^p ≤ C ∫_{U_{kj}} (μ*_λ)^p`. -/
theorem rpow_measure_dyadicRegion_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∀ k j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * μ (dyadicRegion k j) ^ p ≤
        ENNReal.ofReal C *
          ∫⁻ z in dyadicNbhd (lam / (2 * (1 + lam))) k j, localMaximal disc lam μ z ^ p := by
  have hl0 := hlam.1
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  set A : ℝ := 16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)
  set B : ℝ := Real.pi * (7 + lam / (2 * (1 + lam))) ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A ^ p * B ^ (p - 1), by positivity, fun μ hμ k j ↦ ?_⟩
  set U := dyadicNbhd (lam / (2 * (1 + lam))) k j
  have h5 := measure_dyadicRegion_le_lintegral hlam hμ k j
  have hI : (∫⁻ z in U, localMaximal disc lam μ z) ^ p ≤
      volume U ^ (p - 1) * ∫⁻ z in U, localMaximal disc lam μ z ^ p :=
    rpow_setLIntegral_le hp volume U (measurable_localMaximal disc lam μ).aemeasurable
  have hvol : volume U ^ (p - 1) ≤ (ENNReal.ofReal B * (2 : ℝ≥0∞)⁻¹ ^ (2 * k)) ^ (p - 1) := by
    refine ENNReal.rpow_le_rpow ?_ hp1
    refine (volume_dyadicNbhd_le _ k j).trans (le_of_eq ?_)
    rw [← ofReal_inv_two_pow, ← ENNReal.ofReal_mul hB0, hB]
  calc (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * μ (dyadicRegion k j) ^ p
      ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ((ENNReal.ofReal A * (2 : ℝ≥0∞) ^ (2 * k)) ^ p *
          ((ENNReal.ofReal B * (2 : ℝ≥0∞)⁻¹ ^ (2 * k)) ^ (p - 1) *
            ∫⁻ z in U, localMaximal disc lam μ z ^ p)) := by
        refine mul_le_mul_right ?_ _
        calc μ (dyadicRegion k j) ^ p
            ≤ (ENNReal.ofReal A * (2 : ℝ≥0∞) ^ (2 * k) *
                ∫⁻ z in U, localMaximal disc lam μ z) ^ p :=
              ENNReal.rpow_le_rpow h5 hp0
          _ = (ENNReal.ofReal A * (2 : ℝ≥0∞) ^ (2 * k)) ^ p *
                (∫⁻ z in U, localMaximal disc lam μ z) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp0
          _ ≤ _ := mul_le_mul_right (hI.trans (mul_le_mul_left hvol _)) _
    _ = ENNReal.ofReal (A ^ p * B ^ (p - 1)) * ∫⁻ z in U, localMaximal disc lam μ z ^ p := by
        have e : ENNReal.ofReal (A ^ p * B ^ (p - 1)) =
            ENNReal.ofReal A ^ p * ENNReal.ofReal B ^ (p - 1) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hA0 hp0,
            ENNReal.ofReal_rpow_of_nonneg hB0 hp1]
        rw [inv_two_pow_mul_rpow_cancel _ _ _ _ hp, e]

/-- **`(⇒)`.** `∑_k 2^{−2k} ∑_j μ(T_{kj})^p ≤ C ∫_𝔻 (μ*_λ)^p`. -/
theorem dyadic_le_lintegral_localMaximal {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ,
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  classical
  obtain ⟨C₁, hC₁, hC₁'⟩ := rpow_measure_dyadicRegion_le hlam hp
  have hp0 : 0 < p := by linarith
  set M : ℝ := 3364 / (1 - lam) ^ 2
  refine ⟨C₁ * M + 1, by positivity, fun μ ↦ ?_⟩
  set g : ℂ → ℝ≥0∞ := fun z ↦ localMaximal disc lam μ z ^ p with hg
  have hgm : Measurable g := (measurable_localMaximal disc lam μ).pow_const p
  by_cases hJ : ∫⁻ z in disc, g z = ⊤
  · rw [hJ, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hae : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞ := by
    filter_upwards [ae_lt_top' hgm.aemeasurable hJ] with z hz
    by_contra h
    rw [not_lt, top_le_iff] at h
    simp only [hg, h, ENNReal.top_rpow_of_pos hp0] at hz
    exact lt_irrefl _ hz
  have hμ := measure_lt_top_of_ae_localMaximal_lt_top hlam.1 hae
  set U : ℕ → ℕ → Set ℂ := fun k j ↦ dyadicNbhd (lam / (2 * (1 + lam))) k j
  have hc : lam / (2 * (1 + lam)) < 1 / 2 := by
    rw [div_lt_iff₀ (by have := hlam.1; positivity)]; linarith [hlam.1]
  have hUm : ∀ k j, MeasurableSet (U k j) := fun k j ↦ (isOpen_dyadicNbhd _ k j).measurableSet
  have hUd : ∀ k j, U k j ⊆ disc := fun k j ↦ dyadicNbhd_subset_disc hc k j
  -- step B
  have hB : ∀ k j, ∫⁻ z in U k j, g z =
      ∫⁻ z in disc, (U k j).indicator (1 : ℂ → ℝ≥0∞) z * g z := by
    intro k j
    have : ∀ z, (U k j).indicator (1 : ℂ → ℝ≥0∞) z * g z = (U k j).indicator g z := by
      intro z
      by_cases hz : z ∈ U k j <;> simp [hz]
    simp_rw [this]
    rw [lintegral_indicator (hUm k j), Measure.restrict_restrict (hUm k j),
      Set.inter_eq_left.2 (hUd k j)]
  have hmeas : ∀ k, AEMeasurable (fun z ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      (U k j).indicator (1 : ℂ → ℝ≥0∞) z * g z) (volume.restrict disc) := fun k ↦
    (Finset.measurable_sum _ fun j _ ↦ (measurable_one.indicator (hUm k j)).mul hgm).aemeasurable
  calc ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p
      ≤ ∑' k : ℕ, ENNReal.ofReal C₁ * ∑ j ∈ Finset.Icc 1 (2 ^ k), ∫⁻ z in U k j, g z := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hC₁' μ hμ k j
    _ = ENNReal.ofReal C₁ * ∫⁻ z in disc, ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          (U k j).indicator (1 : ℂ → ℝ≥0∞) z * g z := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum hmeas]
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_finsetSum (f := fun j z ↦ (U k j).indicator (1 : ℂ → ℝ≥0∞) z * g z) _
          fun j _ ↦ (measurable_one.indicator (hUm k j)).mul hgm]
        exact Finset.sum_congr rfl fun j _ ↦ hB k j
    _ ≤ ENNReal.ofReal C₁ * ∫⁻ z in disc, ENNReal.ofReal M * g z := by
        refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
        calc ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k), (U k j).indicator (1 : ℂ → ℝ≥0∞) z * g z
            = (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k), (U k j).indicator (1 : ℂ → ℝ≥0∞) z) *
                g z := by
              rw [← ENNReal.tsum_mul_right]
              exact tsum_congr fun k ↦ (Finset.sum_mul _ _ _).symm
          _ ≤ ENNReal.ofReal M * g z :=
              mul_le_mul_left (tsum_indicator_dyadicNbhd_le hlam z) _
    _ ≤ ENNReal.ofReal (C₁ * M + 1) * ∫⁻ z in disc, g z := by
        rw [lintegral_const_mul _ hgm, ← mul_assoc, ← ENNReal.ofReal_mul hC₁]
        have h : ENNReal.ofReal (C₁ * M) ≤ ENNReal.ofReal (C₁ * M + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        exact mul_le_mul_left h _

end Disc

/-- **§4.4** (p. 585). For `0 < λ < 1`, `1 ≤ p` and a positive measure `μ` on `𝔻` (finite on
compact subsets of `𝔻`), `μ*_λ ∈ L^p(𝔻)` iff `∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞`. -/
theorem dyadic_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞ ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p < ∞ := by
  constructor
  · intro h
    obtain ⟨C, -, hC⟩ := Disc.dyadic_le_lintegral_localMaximal hlam hp
    exact lt_of_le_of_lt (hC μ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  · intro h
    obtain ⟨C, -, hC⟩ := Disc.lintegral_localMaximal_rpow_le_dyadic hlam hp
    have h1 := Disc.lintegral_localMaximal_rpow_ball_half_lt_top hlam (by linarith) hμ
    have h2 : ∫⁻ z in disc \ ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p < ∞ :=
      lt_of_le_of_lt (hC μ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
    have hsub : disc ⊆ ball (0 : ℂ) (1 / 2) ∪ (disc \ ball (0 : ℂ) (1 / 2)) := fun z hz ↦ by
      by_cases hz' : z ∈ ball (0 : ℂ) (1 / 2)
      · exact Or.inl hz'
      · exact Or.inr ⟨hz, hz'⟩
    exact lt_of_le_of_lt ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _))
      (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

end BrOC
