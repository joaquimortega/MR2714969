/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Results
public import TesiOrtegaCerda.Chapter2.Complements.CircleSum
public import AnalysisToolkit.Complex.Polar

/-!
# Amar's function: a function of `L²(𝔻) ∩ H(𝔻)` whose zeros violate Blaschke's condition

`f(z) = ∏_{k ≥ 0} (1 + (3/2) z^{4^k})`.  It is holomorphic in the disc, `f 0 ≠ 0`, it is square
integrable for the area measure, and it has an injective sequence of zeros `a_i` in the disc with
`∑ (1 - |a_i|) = ∞`.  This removes the hypothesis on the existence of `f` in Amar's example
(`example_amar_not_zeroSet`, `example_amar_bounded`).

## Implementation notes

* SIMPLIFICATION: the thesis only quotes the existence of `f` ("classical").  Here `c = 3/2`; the
  `L²` norm is bounded through the partial products and Fatou's lemma.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Real

@[expose] public noncomputable section

namespace Tesi.Chapter2

/-- Amar's function `∏_{k ≥ 0} (1 + (3/2) z^{4^k})`. -/
def amarFun (z : ℂ) : ℂ := ∏' k : ℕ, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k))

/-- The exponent `∑_{k ∈ S} 4^k`. -/
def amarExp (S : Finset ℕ) : ℕ := ∑ k ∈ S, 4 ^ k

theorem amarExp_injective : Function.Injective amarExp :=
  (Finset.geomSum_injective (n := 4) (by norm_num))

private theorem prod_range_eq_sum (N : ℕ) (z : ℂ) :
    ∏ k ∈ Finset.range N, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k)) =
      ∑ S ∈ (Finset.range N).powerset, (3 / 2 : ℂ) ^ S.card * z ^ amarExp S := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, amarExp]

/-- The bound `∑_S (9/4)^{|S|} / (amarExp S + 1)` for the partial products. -/
private def amarTerm (S : Finset ℕ) : ℝ := (9 / 4 : ℝ) ^ S.card / (amarExp S + 1)

private theorem amarTerm_insert_le {N : ℕ} {S : Finset ℕ} (hS : S ∈ (Finset.range N).powerset) :
    amarTerm (insert N S) ≤ (9 / 4) / 4 ^ N * (9 / 4 : ℝ) ^ S.card := by
  have hN : N ∉ S := fun h ↦ by simpa using Finset.mem_powerset.1 hS h
  have h4 : (4 : ℝ) ^ N ≤ amarExp (insert N S) + 1 := by
    have : 4 ^ N ≤ amarExp (insert N S) :=
      Finset.single_le_sum (f := fun k ↦ 4 ^ k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_insert_self N S)
    have h : (4 : ℝ) ^ N ≤ amarExp (insert N S) := by exact_mod_cast this
    linarith
  rw [amarTerm, Finset.card_insert_of_notMem hN, pow_succ']
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h4).trans_eq ?_
  ring

private theorem sum_amarTerm_le (N : ℕ) :
    ∑ S ∈ (Finset.range N).powerset, amarTerm S ≤
      1 + (9 / 4) * ∑ n ∈ Finset.range N, (13 / 16 : ℝ) ^ n := by
  induction N with
  | zero => simp [amarTerm, amarExp]
  | succ N ih =>
    have hN : N ∉ Finset.range N := by simp
    rw [Finset.sum_range_succ (n := N), mul_add, ← add_assoc, Finset.range_add_one (n := N),
      Finset.sum_powerset_insert hN]
    refine add_le_add ih ((Finset.sum_le_sum fun S hS ↦ amarTerm_insert_le hS).trans_eq ?_)
    have h : ∑ S ∈ (Finset.range N).powerset, (9 / 4 : ℝ) ^ S.card = (13 / 4) ^ N := by
      have := Finset.sum_pow_mul_eq_add_pow (9 / 4 : ℝ) 1 (Finset.range N)
      simp only [one_pow, mul_one, Finset.card_range] at this
      rw [this]
      norm_num
    have e : (13 / 16 : ℝ) ^ N = (13 / 4) ^ N / 4 ^ N := by
      rw [← div_pow]
      norm_num
    rw [← Finset.mul_sum, h, e]
    ring

/-- A uniform bound for the squares of the `L²` norms of the partial products. -/
def amarBound : ℝ := π * (1 + (9 / 4) * (16 / 3))

private theorem sum_amarTerm_le_const (N : ℕ) :
    π * ∑ S ∈ (Finset.range N).powerset, amarTerm S ≤ amarBound := by
  refine mul_le_mul_of_nonneg_left ((sum_amarTerm_le N).trans ?_) Real.pi_pos.le
  have h := sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity)
    (hasSum_geometric_of_lt_one (r := (13 / 16 : ℝ)) (by norm_num) (by norm_num))
  norm_num at h ⊢
  linarith

private theorem integral_norm_sq_partial (N : ℕ) :
    ∫ z in ball (0 : ℂ) 1, ‖∏ k ∈ Finset.range N, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k))‖ ^ 2 =
      π * ∑ S ∈ (Finset.range N).powerset, amarTerm S := by
  have hint : IntegrableOn
      (fun z : ℂ ↦ ‖∏ k ∈ Finset.range N, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k))‖ ^ 2) (ball 0 1) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hint,
    Finset.mul_sum]
  have h : ∀ s : ℝ, (2 * π * s) • Real.circleAverage
      (fun z : ℂ ↦ ‖∏ k ∈ Finset.range N, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k))‖ ^ 2) 0 s =
      ∑ S ∈ (Finset.range N).powerset, 2 * π * (9 / 4) ^ S.card * s ^ (2 * amarExp S + 1) := by
    intro s
    simp_rw [prod_range_eq_sum]
    rw [circleAverage_norm_sq_sum _ _ amarExp_injective.injOn, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [norm_pow, ← pow_mul, mul_comm S.card 2, pow_mul,
      show ‖(3 / 2 : ℂ)‖ ^ 2 = 9 / 4 by norm_num]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun S _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, amarTerm]
  have : (amarExp S : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_pow, zero_pow (by omega), sub_zero]
  field_simp
  ring

private theorem summable_amar_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun k : ℕ ↦ (3 / 2 : ℝ) * r ^ (4 ^ k) := by
  refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hr0 _) (fun k ↦ ?_)
    (summable_geometric_of_lt_one hr0 hr))
  exact pow_le_pow_of_le_one hr0 hr.le (Nat.lt_pow_self (by norm_num)).le

/-- The partial products converge to `amarFun` locally uniformly in the disc. -/
theorem hasProdLocallyUniformlyOn_amarFun :
    HasProdLocallyUniformlyOn (fun (k : ℕ) (z : ℂ) ↦ 1 + (3 / 2 : ℂ) * z ^ (4 ^ k)) amarFun
      (ball 0 1) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball fun K hK hKc ↦ ?_
  obtain ⟨r, hr0, hr1, hKr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, zero_lt_one, by simp⟩
    obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖x‖, norm_nonneg _, by simpa using hK hx, fun z hz ↦ hmax hz⟩
  refine (summable_amar_majorant hr0 hr1).hasProdUniformlyOn_nat_one_add hKc
    (.of_forall fun k z hz ↦ ?_) fun k ↦ by fun_prop
  rw [norm_mul, norm_pow]
  norm_num
  exact pow_le_pow_left₀ (norm_nonneg _) (hKr z hz) _

/-- Amar's function is holomorphic in the disc. -/
theorem differentiableOn_amarFun : DifferentiableOn ℂ amarFun (ball 0 1) := by
  refine hasProdLocallyUniformlyOn_amarFun.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
    (.of_forall fun N ↦ ?_) isOpen_ball
  exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦
    ∏ k ∈ Finset.range N, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k))).differentiableOn

theorem amarFun_zero : amarFun 0 = 1 := by
  exact (tprod_congr fun k ↦ by simp).trans tprod_one

/-- Amar's function is square integrable in the disc. -/
theorem lintegral_norm_sq_amarFun_le :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖amarFun z‖ ^ 2) ≤ ENNReal.ofReal amarBound := by
  set F : ℕ → ℂ → ℝ≥0∞ := fun N z ↦
    ENNReal.ofReal (‖∏ k ∈ Finset.range N, (1 + (3 / 2 : ℂ) * z ^ (4 ^ k))‖ ^ 2)
  have hlim : ∀ z ∈ ball (0 : ℂ) 1,
      liminf (fun N ↦ F N z) atTop = ENNReal.ofReal (‖amarFun z‖ ^ 2) := fun z hz ↦ by
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal (Tendsto.pow (Tendsto.norm ?_) 2))
    exact hasProdLocallyUniformlyOn_amarFun.tendstoLocallyUniformlyOn_finsetRange.tendsto_at hz
  have hle : ∀ N, ∫⁻ z in ball (0 : ℂ) 1, F N z ≤ ENNReal.ofReal amarBound := fun N ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ ↦ sq_nonneg _),
      integral_norm_sq_partial]
    · exact ENNReal.ofReal_le_ofReal (sum_amarTerm_le_const N)
    · exact ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  rw [← setLIntegral_congr_fun measurableSet_ball hlim]
  refine (lintegral_liminf_le fun N ↦ by fun_prop).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall hle)

/-! ### The zeros -/

/-- The zero `(2/3)^{4^{-k}} e^{iπ(2j+1)/4^k}` of the factor of index `k`. -/
def amarZero (p : Σ k : ℕ, Fin (4 ^ k)) : ℂ :=
  ((2 / 3 : ℝ) ^ (((4 ^ p.1 : ℕ) : ℝ)⁻¹) : ℝ) *
    Complex.exp (((π * (2 * (p.2 : ℕ) + 1) / (4 ^ p.1 : ℕ) : ℝ) : ℂ) * I)

theorem norm_amarZero (p : Σ k : ℕ, Fin (4 ^ k)) :
    ‖amarZero p‖ = (2 / 3 : ℝ) ^ (((4 ^ p.1 : ℕ) : ℝ)⁻¹) := by
  rw [amarZero, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem norm_amarZero_lt_one (p : Σ k : ℕ, Fin (4 ^ k)) : ‖amarZero p‖ < 1 := by
  rw [norm_amarZero]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem amarZero_pow (p : Σ k : ℕ, Fin (4 ^ k)) : amarZero p ^ (4 ^ p.1) = -(2 / 3) := by
  have hn : ((4 ^ p.1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (((2 / 3 : ℝ) ^ (((4 ^ p.1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) ^ (4 ^ p.1) = 2 / 3 := by
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by norm_num) (by positivity)]
    norm_num
  have h2 : Complex.exp (((π * (2 * (p.2 : ℕ) + 1) / (4 ^ p.1 : ℕ) : ℝ) : ℂ) * I) ^ (4 ^ p.1) =
      -1 := by
    rw [← Complex.exp_natCast_mul]
    have h4 : ((4 ^ p.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [show ((4 ^ p.1 : ℕ) : ℂ) *
        (((π * (2 * (p.2 : ℕ) + 1) / (4 ^ p.1 : ℕ) : ℝ) : ℂ) * I) =
        (p.2 : ℕ) * (2 * π * I) + π * I by
      rw [Complex.ofReal_div, Complex.ofReal_natCast (4 ^ p.1)]
      field_simp
      push_cast
      ring]
    rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  rw [amarZero, mul_pow, h1, h2, mul_neg_one]

theorem amarFun_amarZero (p : Σ k : ℕ, Fin (4 ^ k)) : amarFun (amarZero p) = 0 :=
  tprod_of_exists_eq_zero ⟨p.1, by rw [amarZero_pow]; norm_num⟩

theorem amarZero_injective : Function.Injective amarZero := by
  rintro ⟨k, j⟩ ⟨k', j'⟩ h
  have hk : k = k' := by
    have hn := congrArg (‖·‖) h
    simp only [norm_amarZero] at hn
    have := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)).1 hn
    rw [inv_inj, Nat.cast_inj] at this
    exact Nat.pow_right_injective (by norm_num) this
  subst hk
  have hr : (((2 / 3 : ℝ) ^ (((4 ^ k : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have he := mul_left_cancel₀ hr h
  have hmem : ∀ i : Fin (4 ^ k), π * (2 * (i : ℕ) + 1) / (4 ^ k : ℕ) ∈ Ico 0 (0 + 2 * π) := by
    intro i
    have hn : (0 : ℝ) < (4 ^ k : ℕ) := by positivity
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (4 ^ k : ℕ) := by exact_mod_cast i.isLt
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]
  have harg : π * (2 * (j : ℕ) + 1) / (4 ^ k : ℕ) = π * (2 * (j' : ℕ) + 1) / (4 ^ k : ℕ) := by
    have := injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) (a := 0) (b := 0 + 2 * π)
      one_ne_zero (by linarith) (hmem j) (hmem j')
    exact this (by simpa [circleMap] using he)
  rw [div_left_inj₀ (by positivity), mul_right_inj' Real.pi_ne_zero] at harg
  have : ((j : ℕ) : ℝ) = (j' : ℕ) := by linarith
  have : j = j' := Fin.ext (by exact_mod_cast this)
  subst this
  rfl

/-- `1 - (2/3)^x ≥ x/3` for `0 ≤ x ≤ 1`. -/
private theorem third_mul_le_one_sub_rpow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 3 ≤ 1 - (2 / 3 : ℝ) ^ x := by
  have h := rpow_one_add_le_one_add_mul_self (s := -(1 / 3)) (by norm_num) hx0 hx1
  norm_num at h ⊢
  linarith

theorem not_summable_one_sub_norm_amarZero :
    ¬ Summable fun p : Σ k : ℕ, Fin (4 ^ k) ↦ 1 - ‖amarZero p‖ := by
  intro h
  have hsum := (h.sigma' fun k ↦ .of_finite).tendsto_atTop_zero
  have hle : ∀ k : ℕ, (1 / 3 : ℝ) ≤ ∑' j : Fin (4 ^ k), (1 - ‖amarZero ⟨k, j⟩‖) := fun k ↦ by
    simp only [norm_amarZero, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : (1 : ℝ) ≤ (4 ^ k : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    have := third_mul_le_one_sub_rpow (x := (((4 ^ k : ℕ) : ℝ))⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ hn)
    calc (1 / 3 : ℝ) = (4 ^ k : ℕ) * ((((4 ^ k : ℕ) : ℝ))⁻¹ / 3) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have := ge_of_tendsto' hsum hle
  norm_num at this

/-- **§2, Amar's example, the function.** There is `f ∈ L²(𝔻) ∩ H(𝔻)`, `f ≢ 0`, with a sequence of
distinct zeros `a_i ∈ 𝔻` such that `∑ (1 - |a_i|) = ∞`. -/
theorem exists_amar_function :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (L : ℝ), DifferentiableOn ℂ f (ball 0 1) ∧
      (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧ 0 ≤ L ∧
      (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2)) ≤ ENNReal.ofReal (L ^ 2) ∧
      Function.Injective a ∧ (∀ i, a i ∈ ball (0 : ℂ) 1) ∧ (∀ i, f (a i) = 0) ∧
      ¬ Summable (fun i ↦ 1 - ‖a i‖) := by
  have : Infinite (Σ k : ℕ, Fin (4 ^ k)) :=
    Infinite.of_injective (fun k ↦ ⟨k, ⟨0, by positivity⟩⟩) fun _ _ h ↦ (Sigma.mk.inj h).1
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Σ k : ℕ, Fin (4 ^ k))
  have hB : 0 ≤ amarBound := by unfold amarBound; positivity
  refine ⟨amarFun, amarZero ∘ e, √amarBound, differentiableOn_amarFun,
    ⟨0, mem_ball_self zero_lt_one, by simp [amarFun_zero]⟩, Real.sqrt_nonneg _, ?_,
    amarZero_injective.comp e.injective, fun i ↦ by simpa using norm_amarZero_lt_one (e i),
    fun i ↦ amarFun_amarZero (e i), fun h ↦ ?_⟩
  · rw [Real.sq_sqrt hB]
    exact lintegral_norm_sq_amarFun_le
  · exact not_summable_one_sub_norm_amarZero
      ((e.summable_iff (f := fun p ↦ 1 - ‖amarZero p‖)).1 h)

/-- **§2, Amar's example**, without hypotheses: there is a divisor `X = Z(g)` of the bidisc,
`g(z) = f((z₁ + z₂²)/2)` with `f ∈ L²(𝔻)`, which is not the zero set of any bounded holomorphic
function, while `k = g (z₂² - z₁)²` is bounded; `X ≤ Z(k)`, and `X`, `Z(k)` agree off
`{z₂² = z₁}`, in particular on `{0 < |z₁| = |z₂|}`. -/
theorem exists_amar_example :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧
      (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2)) < ∞ ∧
      (¬ ∃ h : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn h (ball 0 1) ∧
        {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} =
          {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0}) ∧
      COC.IsBoundedHolomorphicOn
        (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1) ∧
      COC.DivisorLEOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2))
        (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1) ∧
      COC.SameDivisorOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
        (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} := by
  obtain ⟨f, a, L, hf, hf0, hL0, hL, hinj, haD, ha0, hdiv⟩ := exists_amar_function
  have h := example_amar_bounded hf hL0 hL (r := 0) le_rfl
  exact ⟨f, hf, hf0, hL.trans_lt ENNReal.ofReal_lt_top,
    example_amar_not_zeroSet hf0 hinj haD ha0 hdiv, h.1, h.2.2.1, h.2.2.2.1⟩

end Tesi.Chapter2
