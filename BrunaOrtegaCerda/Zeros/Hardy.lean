/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Dyadic

/-!
# Discrete Hardy inequalities and the dyadic discretization (M15, §5.1, p. 587)

See `blueprint/M15_Theorem51.md`, §4.  The paper ends the sufficiency proof of (7) with
"the result follows using Hardy's and Hölder's inequalities" applied to
`∫₀^r N + N(r)(1 − r) + (1 − r)^{−1} ∫_r^1 N(t)(1 − t) dt`.  We discretize at the dyadic radii
`r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})` and prove the two **discrete Hardy inequalities** needed
(with `x_k = 2^{−k} N_k`, condition (7) reads `∑ 2^{−k} x_k^p < ∞`):

* `hardy_left` (`p ≥ 1`): `∑_m 2^{−m} (∑_{k<m} x_k)^p ≲ ∑_k 2^{−k} x_k^p`;
* `hardy_right` (`p > 1`): `∑_m 2^{−m} (∑_{k'} 2^{−k'} x_{m+k'})^p ≲ ∑_k 2^{−k} x_k^p`
  (false for `p = 1`, see the blueprint).

`tsum_kernel_le_dyadic` is the discretization of `∫ (1 − |ζ|²)²/(1 − r²|ζ|²) dμ(ζ)` for
`μ = 2π ∑ δ_{a_i}`.

**Implementation notes.** All proofs use the helper `E e = 2^e` (`ℝ≥0∞`, real exponent) so that
exponent bookkeeping is done in `ℝ`; `hardy_left` uses the weights `b_k = 2^{−ε(m−1−k)}`
(`ε = 1/(2p)`), `hardy_right` the weights `b_k = 2^{−k/2}`; the double-sum swaps are the private
lemmas `tsum_sum_range_comm`, `tsum_tsum_add_comm`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Zeros

/-! ## §1 A weighted power-mean inequality -/

/-- **Weighted power mean** (Hölder): for `p ≥ 1`, weights `b_i ∈ (0, ∞)` with `∑ b_i ≤ B`,
`(∑ y_i)^p ≤ B^{p−1} ∑ b_i^{1−p} y_i^p`. -/
theorem rpow_sum_le_mul_sum {κ : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset κ) (b y : κ → ℝ≥0∞)
    (hb0 : ∀ i ∈ s, b i ≠ 0) (hbtop : ∀ i ∈ s, b i ≠ ⊤) {B : ℝ≥0∞} (hB : ∑ i ∈ s, b i ≤ B) :
    (∑ i ∈ s, y i) ^ p ≤ B ^ (p - 1) * ∑ i ∈ s, b i ^ (1 - p) * y i ^ p := by
  have hp0 : 0 < p := by linarith
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hp0]
  set B' := ∑ i ∈ s, b i with hB'
  have hB'0 : B' ≠ 0 := by
    rw [hB', Ne, Finset.sum_eq_zero_iff]
    intro h
    obtain ⟨i, hi⟩ := hne
    exact hb0 i hi (h i hi)
  have hB'top : B' ≠ ⊤ := ENNReal.sum_ne_top.2 hbtop
  have hw : ∑ i ∈ s, b i / B' = 1 := by
    rw [← ENNReal.sum_div, ENNReal.div_self hB'0 hB'top]
  have key := ENNReal.rpow_arith_mean_le_arith_mean_rpow s (fun i ↦ b i / B')
    (fun i ↦ y i * (B' / b i)) hw hp
  have e1 : ∀ i ∈ s, b i / B' * (y i * (B' / b i)) = y i := by
    intro i hi
    have h1 := ENNReal.mul_inv_cancel (hb0 i hi) (hbtop i hi)
    have h2 := ENNReal.mul_inv_cancel hB'0 hB'top
    simp only [div_eq_mul_inv]
    calc b i * B'⁻¹ * (y i * (B' * (b i)⁻¹)) = y i * ((b i * (b i)⁻¹) * (B' * B'⁻¹)) := by ring
      _ = y i := by rw [h1, h2]; simp
  have e2 : ∀ i ∈ s, b i / B' * (y i * (B' / b i)) ^ p
      = B' ^ (p - 1) * (b i ^ (1 - p) * y i ^ p) := by
    intro i hi
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.div_rpow_of_nonneg _ _ hp0.le,
      ENNReal.rpow_sub _ _ hB'0 hB'top, ENNReal.rpow_sub _ _ (hb0 i hi) (hbtop i hi),
      ENNReal.rpow_one, ENNReal.rpow_one]
    simp only [div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum] at key
  exact key.trans (mul_le_mul' (ENNReal.rpow_le_rpow hB (by linarith)) le_rfl)

/-- The same for series over `ℕ`. -/
theorem rpow_tsum_le_mul_tsum {p : ℝ} (hp : 1 ≤ p) (b y : ℕ → ℝ≥0∞) (hb0 : ∀ i, b i ≠ 0)
    (hbtop : ∀ i, b i ≠ ⊤) {B : ℝ≥0∞} (hB : ∑' i, b i ≤ B) :
    (∑' i, y i) ^ p ≤ B ^ (p - 1) * ∑' i, b i ^ (1 - p) * y i ^ p := by
  have hp0 : 0 < p := by linarith
  set c := B ^ (p - 1) * ∑' i, b i ^ (1 - p) * y i ^ p
  have hN : ∀ N, ∑ i ∈ Finset.range N, y i ≤ c ^ (1 / p) := by
    intro N
    rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
    refine (rpow_sum_le_mul_sum hp _ b y (fun i _ ↦ hb0 i) (fun i _ ↦ hbtop i)
      ((sum_le_tsum _).trans hB)).trans ?_
    exact mul_le_mul' le_rfl (sum_le_tsum _)
  have : ∑' i, y i ≤ c ^ (1 / p) := by
    rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le hN
  calc (∑' i, y i) ^ p ≤ (c ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow this hp0.le
    _ = c := by rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

/-! ## Powers of two with real exponents (helpers) -/

/-- `E e = 2 ^ e` in `ℝ≥0∞`, for a real exponent `e`. -/
private def E (e : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ e)

private theorem E_add (e e' : ℝ) : E e * E e' = E (e + e') := by
  simp only [E]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_add (by norm_num)]

private theorem E_rpow (e s : ℝ) : E e ^ s = E (e * s) := by
  simp only [E]
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
    ← Real.rpow_mul (by norm_num)]

private theorem E_pow (e : ℝ) (n : ℕ) : E e ^ n = E (n * e) := by
  rw [← ENNReal.rpow_natCast, E_rpow, mul_comm]

private theorem E_zero : E 0 = 1 := by simp [E]

private theorem E_neg_one : E (-1) = 2⁻¹ := by
  simp only [E]
  rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

private theorem E_ne_zero (e : ℝ) : E e ≠ 0 := by
  simp only [E, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos (by norm_num) _

private theorem E_ne_top (e : ℝ) : E e ≠ ⊤ := by simp [E]

private theorem E_lt_one {e : ℝ} (he : e < 0) : E e < 1 := by
  simp only [E]
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) he)

private theorem inv_two_pow (m : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ m = E (-m) := by
  rw [← E_neg_one, E_pow]; congr 1; ring

private theorem tsum_E_pow (e : ℝ) : ∑' d : ℕ, E e ^ d = (1 - E e)⁻¹ :=
  ENNReal.tsum_geometric _

private theorem tsum_E_pow_ne_top {e : ℝ} (he : e < 0) : ∑' d : ℕ, E e ^ d ≠ ⊤ := by
  rw [tsum_E_pow]
  exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 (E_lt_one he)).ne'

/-- Swapping a double sum `∑_m ∑_{k < m}`. -/
private theorem tsum_sum_range_comm (g : ℕ → ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑ k ∈ Finset.range m, g m k = ∑' k : ℕ, ∑' d : ℕ, g (k + 1 + d) k := by
  have h1 : ∀ m, ∑ k ∈ Finset.range m, g m k = ∑' k, if k < m then g m k else 0 := by
    intro m
    rw [tsum_eq_sum (s := Finset.range m)]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]
    · intro k hk; simp [Finset.mem_range.not.1 hk]
  simp_rw [h1]
  rw [tsum_comm]
  congr 1; ext k
  have := (Summable.sum_add_tsum_nat_add' (f := fun m ↦ if k < m then g m k else 0)
    (k := k + 1) CompleteLattice.summable)
  rw [Finset.sum_eq_zero (fun m hm ↦ by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)])] at this
  rw [zero_add] at this
  rw [← this]
  congr 1; ext d
  simp [add_comm d, add_assoc]

private theorem exists_real_of_ne_top {K : ℝ≥0∞} (hK : K ≠ ⊤) : ∃ C : ℝ, 0 ≤ C ∧
    ENNReal.ofReal C = K := ⟨K.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK⟩

/-! ## §2 Discrete Hardy inequalities -/

/-- **Discrete Hardy inequality, first form** (`p ≥ 1`). -/
theorem hardy_left {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ≥0∞,
      ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑ k ∈ Finset.range m, x k) ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p := by
  set ε : ℝ := 1 / (2 * p) with hε
  have hε0 : 0 < ε := by positivity
  set c : ℝ := ε * (p - 1) with hc
  have hc1 : c < 1 := by
    have : ε * p = 1 / 2 := by rw [hε]; field_simp
    nlinarith
  set B : ℝ≥0∞ := ∑' d : ℕ, E (-ε) ^ d
  have hBtop : B ≠ ⊤ := tsum_E_pow_ne_top (by linarith)
  set A : ℝ≥0∞ := 2⁻¹ * ∑' d : ℕ, E (c - 1) ^ d with hA
  have hAtop : A ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (tsum_E_pow_ne_top (by linarith))
  obtain ⟨C, hC0, hC⟩ := exists_real_of_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (y := p - 1) (by linarith) hBtop) hAtop)
  refine ⟨C, hC0, fun x ↦ ?_⟩
  have step1 : ∀ m : ℕ, (∑ k ∈ Finset.range m, x k) ^ p ≤
      B ^ (p - 1) * ∑ k ∈ Finset.range m, E (c * ((m - 1 - k : ℕ) : ℝ)) * x k ^ p := by
    intro m
    have h := rpow_sum_le_mul_sum hp (Finset.range m) (fun k ↦ E (-ε) ^ (m - 1 - k)) x
      (fun k _ ↦ pow_ne_zero _ (E_ne_zero _)) (fun k _ ↦ ENNReal.pow_ne_top (E_ne_top _))
      (B := B) (by
        rw [Finset.sum_range_reflect (fun j ↦ E (-ε) ^ j) m]
        exact sum_le_tsum _)
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [E_pow, E_rpow]
    congr 2
    rw [hc]; ring
  have step2 : ∀ k d : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1 + d) *
      (E (c * ((k + 1 + d - 1 - k : ℕ) : ℝ)) * x k ^ p) =
        (2⁻¹ ^ k * x k ^ p) * (2⁻¹ * E (c - 1) ^ d) := by
    intro k d
    have : k + 1 + d - 1 - k = d := by omega
    rw [this, inv_two_pow, inv_two_pow, E_pow, ← E_neg_one]
    have e : E (-((k + 1 + d : ℕ) : ℝ)) * E (c * (d : ℝ)) =
        E (-(k : ℝ)) * (E (-1) * E ((d : ℝ) * (c - 1))) := by
      simp only [E_add]; congr 1; push_cast; ring
    calc _ = (E (-((k + 1 + d : ℕ) : ℝ)) * E (c * (d : ℝ))) * x k ^ p := by ring
      _ = _ := by rw [e]; ring
  calc ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑ k ∈ Finset.range m, x k) ^ p
      ≤ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (B ^ (p - 1) *
        ∑ k ∈ Finset.range m, E (c * ((m - 1 - k : ℕ) : ℝ)) * x k ^ p) :=
        tsum_le_tsum fun m ↦ mul_le_mul' le_rfl (step1 m)
    _ = B ^ (p - 1) * ∑' m : ℕ, ∑ k ∈ Finset.range m,
        (2 : ℝ≥0∞)⁻¹ ^ m * (E (c * ((m - 1 - k : ℕ) : ℝ)) * x k ^ p) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext m
        rw [← Finset.mul_sum]; ring
    _ = B ^ (p - 1) * ∑' k : ℕ, (2⁻¹ ^ k * x k ^ p) * A := by
        rw [tsum_sum_range_comm (fun m k ↦ (2 : ℝ≥0∞)⁻¹ ^ m *
          (E (c * ((m - 1 - k : ℕ) : ℝ)) * x k ^ p))]
        congr 2; ext k
        simp_rw [step2 k]
        rw [ENNReal.tsum_mul_left, hA, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p := by
        rw [hC, ENNReal.tsum_mul_right]; ring

private theorem tsum_shift_ite (m : ℕ) (h : ℕ → ℝ≥0∞) :
    ∑' d : ℕ, h (m + d) = ∑' n : ℕ, if m ≤ n then h n else 0 := by
  have := (Summable.sum_add_tsum_nat_add' (f := fun n ↦ if m ≤ n then h n else 0)
    (k := m) CompleteLattice.summable)
  rw [Finset.sum_eq_zero (fun n hn ↦ by simp [Finset.mem_range.1 hn]), zero_add] at this
  rw [← this]
  congr 1; ext d
  simp [add_comm d]

/-- Swapping a double sum `∑_m ∑_d g m (m + d) = ∑_n ∑_{m ≤ n} g m n`. -/
private theorem tsum_tsum_add_comm (g : ℕ → ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑' d : ℕ, g m (m + d) = ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1), g m n := by
  simp_rw [tsum_shift_ite]
  rw [tsum_comm]
  congr 1; ext n
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · exact Finset.sum_congr rfl fun m hm ↦ by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]
  · intro m hm
    simp [Nat.lt_succ_iff.not.1 (Finset.mem_range.not.1 hm)]

/-- **Discrete Hardy inequality, second form** (`p > 1`; the dyadic averaging operator). -/
theorem hardy_right {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ≥0∞,
      ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p := by
  have hp0 : 0 < p := by linarith
  set r : ℝ := -(p + 1) / 2 with hr
  set s : ℝ := (p - 1) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set B : ℝ≥0∞ := ∑' d : ℕ, E (-(1 / 2 : ℝ)) ^ d
  have hBtop : B ≠ ⊤ := tsum_E_pow_ne_top (by norm_num)
  set D : ℝ≥0∞ := ∑' d : ℕ, E (-s) ^ d
  have hDtop : D ≠ ⊤ := tsum_E_pow_ne_top (by linarith)
  obtain ⟨C, hC0, hC⟩ := exists_real_of_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (y := p - 1) (by linarith) hBtop) hDtop)
  refine ⟨C, hC0, fun x ↦ ?_⟩
  have step1 : ∀ m : ℕ, (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p ≤
      B ^ (p - 1) * ∑' k : ℕ, E (r * (k : ℝ)) * x (m + k) ^ p := by
    intro m
    have h := rpow_tsum_le_mul_tsum hp.le (fun k ↦ E (-(1 / 2 : ℝ)) ^ k)
      (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) (fun k ↦ pow_ne_zero _ (E_ne_zero _))
      (fun k ↦ ENNReal.pow_ne_top (E_ne_top _)) (le_refl B)
    refine h.trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [E_pow, E_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, inv_two_pow, E_rpow, ← mul_assoc,
      E_add]
    congr 3
    rw [hr]; ring
  have step2 : ∀ n m : ℕ, m ∈ Finset.range (n + 1) →
      (2 : ℝ≥0∞)⁻¹ ^ m * (E (r * ((n - m : ℕ) : ℝ)) * x n ^ p) =
        (2⁻¹ ^ n * x n ^ p) * E (-s) ^ (n - m) := by
    intro n m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [inv_two_pow, inv_two_pow, E_pow]
    have e : E (-(m : ℝ)) * E (r * ((n - m : ℕ) : ℝ)) =
        E (-(n : ℝ)) * E (((n - m : ℕ) : ℝ) * -s) := by
      simp only [E_add]; congr 1; rw [Nat.cast_sub hmn, hr, hs]; ring
    calc _ = (E (-(m : ℝ)) * E (r * ((n - m : ℕ) : ℝ))) * x n ^ p := by ring
      _ = _ := by rw [e]; ring
  calc ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p
      ≤ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (B ^ (p - 1) *
        ∑' k : ℕ, E (r * (k : ℝ)) * x (m + k) ^ p) :=
        tsum_le_tsum fun m ↦ mul_le_mul' le_rfl (step1 m)
    _ = B ^ (p - 1) * ∑' m : ℕ, ∑' k : ℕ,
        (2 : ℝ≥0∞)⁻¹ ^ m * (E (r * (((m + k) - m : ℕ) : ℝ)) * x (m + k) ^ p) := by
        have key : ∀ m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (B ^ (p - 1) *
            ∑' k : ℕ, E (r * (k : ℝ)) * x (m + k) ^ p) = B ^ (p - 1) * ∑' k : ℕ,
            (2 : ℝ≥0∞)⁻¹ ^ m * (E (r * (((m + k) - m : ℕ) : ℝ)) * x (m + k) ^ p) := by
          intro m
          simp only [Nat.add_sub_cancel_left]
          rw [ENNReal.tsum_mul_left]
          ring
        rw [tsum_congr key, ENNReal.tsum_mul_left]
    _ = B ^ (p - 1) * ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1),
        (2 : ℝ≥0∞)⁻¹ ^ m * (E (r * ((n - m : ℕ) : ℝ)) * x n ^ p) := by
        rw [tsum_tsum_add_comm (fun m n ↦ (2 : ℝ≥0∞)⁻¹ ^ m *
          (E (r * ((n - m : ℕ) : ℝ)) * x n ^ p))]
    _ ≤ B ^ (p - 1) * ∑' n : ℕ, (2⁻¹ ^ n * x n ^ p) * D := by
        refine mul_le_mul' le_rfl (tsum_le_tsum fun n ↦ ?_)
        rw [Finset.sum_congr rfl (step2 n), ← Finset.mul_sum]
        refine mul_le_mul' le_rfl ?_
        have := Finset.sum_range_reflect (fun j ↦ E (-s) ^ j) (n + 1)
        simp only [Nat.add_sub_cancel] at this
        rw [this]
        exact sum_le_tsum _
    _ = ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p := by
        rw [hC, ENNReal.tsum_mul_right]; ring

/-! ## §3 Regrouping by dyadic annuli -/

private theorem indicator_le_indicator_of {A : Set ℂ} {f g : ℂ → ℝ≥0∞}
    (h : ∀ ζ ∈ A, f ζ ≤ g ζ) (ζ : ℂ) : A.indicator f ζ ≤ A.indicator g ζ := by
  by_cases hζ : ζ ∈ A
  · simpa [Set.indicator_of_mem hζ] using h ζ hζ
  · simp [Set.indicator_of_notMem hζ]

private theorem tsum_indicator_const_comp {ι : Type*} (a : ι → ℂ) (A : Set ℂ) (c : ℝ≥0∞) :
    ∑' i, A.indicator (fun _ ↦ c) (a i) = ({i | a i ∈ A}.encard : ℝ≥0∞) * c := by
  have : (fun i ↦ A.indicator (fun _ ↦ c) (a i)) = {i | a i ∈ A}.indicator (fun _ ↦ c) := by
    ext i; simp [Set.indicator]
  rw [this, ← tsum_subtype, ENNReal.tsum_set_const]

/-- **Regrouping** a sum over a sequence by the dyadic annuli (for `h` vanishing off `𝔻`):
`∑_i h(a_i) = #{i : a_i = 0} h(0) + ∑_k ∑_i 1_{A_k}(a_i) h(a_i)`. -/
theorem tsum_eq_add_tsum_dyadicAnnulus {ι : Type*} (a : ι → ℂ) {h : ℂ → ℝ≥0∞}
    (hout : ∀ ζ ∉ disc, h ζ = 0) :
    ∑' i, h (a i) = ({i | a i = 0}.encard : ℝ≥0∞) * h 0 +
      ∑' k : ℕ, ∑' i, (dyadicAnnulus k).indicator h (a i) := by
  have pt : ∀ ζ, h ζ = ({(0 : ℂ)} : Set ℂ).indicator (fun _ ↦ h 0) ζ +
      ∑' k : ℕ, (dyadicAnnulus k).indicator h ζ := by
    intro ζ
    by_cases h0 : ζ = 0
    · subst h0
      simp [Disc.zero_notMem_dyadicAnnulus]
    · by_cases hz : ζ ∈ disc
      · obtain ⟨k, hk⟩ := Disc.exists_mem_dyadicAnnulus hz h0
        rw [tsum_eq_single k, Set.indicator_of_mem hk]
        · simp [h0]
        · intro k' hk'
          exact Set.indicator_of_notMem
            (Set.disjoint_left.1 (Disc.disjoint_dyadicAnnulus hk'.symm) hk) _
      · rw [hout ζ hz]
        simp only [h0, Set.mem_singleton_iff, not_false_eq_true, Set.indicator_of_notMem,
          zero_add]
        symm
        refine tsum_eq_zero_iff.2 fun k ↦ Set.indicator_of_notMem
          (fun hk ↦ hz (Disc.dyadicAnnulus_subset_disc k hk)) _
  calc ∑' i, h (a i)
      = ∑' i, (({(0 : ℂ)} : Set ℂ).indicator (fun _ ↦ h 0) (a i) +
          ∑' k : ℕ, (dyadicAnnulus k).indicator h (a i)) := tsum_congr fun i ↦ pt (a i)
    _ = _ := by
        rw [tsum_add, tsum_indicator_const_comp, tsum_comm]
        simp

/-- Upper bound of the regrouped sum over one annulus. -/
theorem tsum_indicator_dyadicAnnulus_le {ι : Type*} (a : ι → ℂ) (k : ℕ) {h : ℂ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ ζ ∈ dyadicAnnulus k, h ζ ≤ c) :
    ∑' i, (dyadicAnnulus k).indicator h (a i) ≤ c * annulusCount a k := by
  calc ∑' i, (dyadicAnnulus k).indicator h (a i)
      ≤ ∑' i, (dyadicAnnulus k).indicator (fun _ ↦ c) (a i) :=
        tsum_le_tsum fun i ↦ indicator_le_indicator_of (f := h) (g := fun _ ↦ c) hc (a i)
    _ = c * annulusCount a k := by
        rw [tsum_indicator_const_comp, mul_comm]; rfl

/-- Lower bound of the regrouped sum over one annulus. -/
theorem le_tsum_indicator_dyadicAnnulus {ι : Type*} (a : ι → ℂ) (k : ℕ) {h : ℂ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ ζ ∈ dyadicAnnulus k, c ≤ h ζ) :
    c * annulusCount a k ≤ ∑' i, (dyadicAnnulus k).indicator h (a i) := by
  calc c * annulusCount a k = ∑' i, (dyadicAnnulus k).indicator (fun _ ↦ c) (a i) := by
        rw [tsum_indicator_const_comp, mul_comm]; rfl
    _ ≤ ∑' i, (dyadicAnnulus k).indicator h (a i) :=
        tsum_le_tsum fun i ↦ indicator_le_indicator_of (f := fun _ ↦ c) (g := h) hc (a i)

/-! ## §4 Dyadic discretization -/

private theorem sq_one_sub_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t ^ 2) ^ 2 ≤ 4 * (1 - t) ^ 2 := by
  have e : (1 - t ^ 2) ^ 2 = (1 - t) ^ 2 * (1 + t) ^ 2 := by ring
  rw [e, mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

private theorem kernel_le_one {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - t ^ 2) ^ 2 / (1 - r ^ 2 * t ^ 2) ≤ 4 * (1 - t) := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hD : 1 - t ≤ 1 - r ^ 2 * t ^ 2 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg t) hr2]
  rw [div_le_iff₀ (by linarith)]
  have : (1 - t ^ 2) ^ 2 ≤ 4 * (1 - t) ^ 2 := sq_one_sub_sq_le ht0 ht1
  nlinarith

private theorem kernel_le_two {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - t ^ 2) ^ 2 / (1 - r ^ 2 * t ^ 2) ≤ 4 * (1 - t) ^ 2 / (1 - r) := by
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hD : 1 - r ≤ 1 - r ^ 2 * t ^ 2 := by
    nlinarith [mul_le_of_le_one_right (sq_nonneg r) ht2]
  have h1 : 0 < 1 - r := by linarith
  have : (1 - t ^ 2) ^ 2 ≤ 4 * (1 - t) ^ 2 := sq_one_sub_sq_le ht0 ht1
  calc (1 - t ^ 2) ^ 2 / (1 - r ^ 2 * t ^ 2) ≤ (1 - t ^ 2) ^ 2 / (1 - r) :=
        div_le_div_of_nonneg_left (by positivity) h1 hD
    _ ≤ _ := div_le_div_of_nonneg_right this h1.le

private theorem ofReal_four_mul_inv_pow (k : ℕ) :
    ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ k) = 4 * (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

private theorem ofReal_eight_mul_inv_pow (j k : ℕ) :
    ENNReal.ofReal (8 * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ k) =
      8 * ((2 : ℝ≥0∞)⁻¹ ^ j * (2 : ℝ≥0∞)⁻¹ ^ k) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp [mul_assoc]

/-- **Dyadic discretization.** For `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`,
`∑_{a_i ∈ 𝔻} (1 − |a_i|²)²/(1 − r²|a_i|²) ≤ #{i : a_i = 0} + 4 ∑_{k<m} 2^{−k} N_k
  + 8 ∑_{k'} 2^{−k'} (2^{−(m+k')} N_{m+k'})`. -/
theorem tsum_kernel_le_dyadic {ι : Type*} (a : ι → ℂ) {m : ℕ} {r : ℝ}
    (hr : r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1))) :
    ∑' i, disc.indicator (fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)))
        (a i) ≤
      ({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k)) := by
  set h : ℂ → ℝ≥0∞ := disc.indicator
    (fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2))) with hh
  have hq1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hr1 : r < 1 := by linarith [hr.2, pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) (m + 1)]
  have hout : ∀ ζ ∉ disc, h ζ = 0 := fun ζ hζ ↦ Set.indicator_of_notMem hζ _
  have h0 : h 0 = 1 := by
    simp [hh]
  set c : ℕ → ℝ≥0∞ := fun k ↦
    if k < m then 4 * (2 : ℝ≥0∞)⁻¹ ^ k else 8 * ((2 : ℝ≥0∞)⁻¹ ^ (k - m) * (2 : ℝ≥0∞)⁻¹ ^ k)
    with hc
  have hbound : ∀ k, ∀ ζ ∈ dyadicAnnulus k, h ζ ≤ c k := by
    intro k ζ hζ
    have hζd : ζ ∈ disc := Disc.dyadicAnnulus_subset_disc k hζ
    have ht1 : ‖ζ‖ < 1 := by simpa using hζd
    have hδ := Disc.one_sub_norm_mem_of_mem_dyadicAnnulus hζ
    rw [hh, Set.indicator_of_mem hζd]
    simp only [hc]
    split_ifs with hk
    · rw [← ofReal_four_mul_inv_pow]
      refine ENNReal.ofReal_le_ofReal ((kernel_le_one (norm_nonneg _) ht1 hr0 hr1).trans ?_)
      linarith [hδ.2]
    · rw [← ofReal_eight_mul_inv_pow]
      refine ENNReal.ofReal_le_ofReal ((kernel_le_two (norm_nonneg _) ht1 hr0 hr1).trans ?_)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [Nat.add_sub_cancel_left]
      set q : ℝ := (2 : ℝ)⁻¹ with hq
      have hqpos : 0 < q := by rw [hq]; norm_num
      have hδ0 : 0 ≤ 1 - ‖ζ‖ := by linarith
      have h1r : q ^ (m + 1) ≤ 1 - r := by linarith [hr.2]
      have hpos : 0 < q ^ (m + 1) := pow_pos hqpos _
      have hδ2 : (1 - ‖ζ‖) ^ 2 ≤ (q ^ (m + j)) ^ 2 :=
        pow_le_pow_left₀ hδ0 hδ.2.le 2
      calc 4 * (1 - ‖ζ‖) ^ 2 / (1 - r) ≤ 4 * (q ^ (m + j)) ^ 2 / q ^ (m + 1) :=
            div_le_div₀ (by positivity) (by linarith) hpos h1r
        _ = 8 * q ^ j * q ^ (m + j) := by
            rw [div_eq_iff hpos.ne', pow_add, pow_add, pow_succ, hq]
            ring
  have h1 := tsum_eq_add_tsum_dyadicAnnulus a hout
  rw [h1, h0, mul_one]
  rw [add_assoc]
  gcongr
  calc ∑' k : ℕ, ∑' i, (dyadicAnnulus k).indicator h (a i)
      ≤ ∑' k : ℕ, c k * annulusCount a k :=
        tsum_le_tsum fun k ↦ tsum_indicator_dyadicAnnulus_le a k (hbound k)
    _ = ∑ k ∈ Finset.range m, c k * annulusCount a k +
          ∑' k : ℕ, c (k + m) * annulusCount a (k + m) :=
        (Summable.sum_add_tsum_nat_add' (f := fun k ↦ c k * annulusCount a k)
          (k := m) CompleteLattice.summable).symm
    _ = _ := by
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [hc, Finset.mem_range.1 hk, mul_assoc]
        · rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          have e1 : ¬ (k + m < m) := by omega
          have e2 : k + m - m = k := by omega
          simp only [hc, e1, e2, ↓reduceIte]
          rw [add_comm k m]
          ring
end Zeros

end BrOC
