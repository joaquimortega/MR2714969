/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Orthogonality of the monomials on a circle

The mean of `|∑ b_i z^{e i}|²` on the circle of radius `r` centred at `0`, distinct exponents `e i`.
-/

open MeasureTheory Set Complex
open scoped Real ComplexConjugate

@[expose] public section

namespace Tesi.Chapter2

/-- `∫₀^{2π} e^{ikθ} dθ = 2π δ_{k0}`. -/
theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp ((k : ℂ) * I * θ) = if k = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  have hk' : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) I_ne_zero
  have h1 : Complex.exp ((k : ℂ) * I * (2 * π : ℝ)) = 1 := by
    rw [show (k : ℂ) * I * (2 * π : ℝ) = k * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [integral_exp_mul_complex hk', h1]
  simp

private theorem monomial_mul_conj (a b : ℂ) (m n : ℕ) (r θ : ℝ) :
    (a * circleMap 0 r θ ^ m) * conj (b * circleMap 0 r θ ^ n) =
      (a * conj b * (r : ℂ) ^ (m + n)) * Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * I * θ) := by
  have h1 : conj (circleMap 0 r θ) = r * Complex.exp (-(θ * I)) := by
    rw [circleMap_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have h2 : Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * I * θ) =
      Complex.exp (θ * I) ^ m * Complex.exp (-(θ * I)) ^ n := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h2, map_mul, map_pow, h1, circleMap_zero, pow_add, mul_pow, mul_pow]
  ring

/-- **Orthogonality**: the mean of `‖∑ b_i z^{e i}‖²` on the circle of radius `r` is
`∑ ‖b_i‖² r^{2 e i}` when the exponents are distinct. -/
theorem circleAverage_norm_sq_sum {ι : Type*} (s : Finset ι) (e : ι → ℕ) (he : Set.InjOn e s)
    (b : ι → ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖∑ i ∈ s, b i * z ^ e i‖ ^ 2) 0 r =
      ∑ i ∈ s, ‖b i‖ ^ 2 * r ^ (2 * e i) := by
  have key : ∫ θ in (0 : ℝ)..2 * π, ((‖∑ i ∈ s, b i * circleMap 0 r θ ^ e i‖ ^ 2 : ℝ) : ℂ) =
      ((2 * π * ∑ i ∈ s, ‖b i‖ ^ 2 * r ^ (2 * e i) : ℝ) : ℂ) := by
    have hexp : ∀ θ : ℝ, ((‖∑ i ∈ s, b i * circleMap 0 r θ ^ e i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, (b i * conj (b j) * (r : ℂ) ^ (e i + e j)) *
          Complex.exp ((((e i : ℤ) - e j : ℤ) : ℂ) * I * θ) := fun θ ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        monomial_mul_conj _ _ _ _ _ _
    simp_rw [hexp]
    have hint : ∀ (c : ℂ) (k : ℤ), IntervalIntegrable
        (fun θ : ℝ ↦ c * Complex.exp ((k : ℂ) * I * θ)) volume 0 (2 * π) := fun c k ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ ?_]
    swap
    · exact (continuous_finsetSum _ fun j _ ↦ by fun_prop).intervalIntegrable _ _
    push_cast [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ by exact_mod_cast hint _ _,
      Finset.sum_eq_single_of_mem i hi]
    · have h := integral_exp_int_mul_I 0
      rw [intervalIntegral.integral_const_mul]
      push_cast at h
      rw [sub_self, h, Complex.mul_conj', two_mul (e i)]
      ring
    · intro j hj hji
      have h := integral_exp_int_mul_I ((e i : ℤ) - e j)
      rw [ite_eq_right] at h
      · rw [intervalIntegral.integral_const_mul]
        push_cast at h ⊢
        rw [h, mul_zero]
      · rw [sub_eq_zero, Nat.cast_inj]
        exact fun h' ↦ hji (he hj hi h'.symm)
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_inj] at key
  rw [Real.circleAverage, key, smul_eq_mul]
  field_simp

end Tesi.Chapter2
