/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import CharpentierOrtegaCerda.Defs

/-!
# Theorem 2.3 of chapter 2: statements (scaffold)
-/

open Set Metric Filter Complex
open scoped Topology

public section

namespace Tesi.Alexander

/-- Two holomorphic functions of the bidisc, not identically zero, can be written without common
factors: `F B = h A`, where the common zeros of `A` and `B` are isolated. -/
theorem exists_coprime_factorization {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hF0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0)
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ A B : ℂ × ℂ → ℂ, DifferentiableOn ℂ A (ball 0 1) ∧ DifferentiableOn ℂ B (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, A z ≠ 0) ∧ (∃ z ∈ ball (0 : ℂ × ℂ) 1, B z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, F z * B z = h z * A z) ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0 := by
  sorry

/-- **Theorem 2.3 of chapter 2**: let `h ≢ 0` be bounded and holomorphic in the bidisc, and suppose
that the divisor of `F` coincides with the one of `h` near each point of
`Δ_r = {r < |z₁| = |z₂| < 1}`. Then the divisor of `F` is contained in the divisor of a bounded
holomorphic function `f ≢ 0`. The hypothesis is the equality of the divisors, with multiplicities,
along `Δ_r`. -/
theorem theorem2_3 {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : COC.IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0)
    {r : ℝ} (hr : r < 1)
    (hFh : ∀ p : ℂ × ℂ, r < ‖p.1‖ → ‖p.1‖ = ‖p.2‖ → ‖p.1‖ < 1 →
      ∃ V ∈ 𝓝 p, COC.SameDivisorOn F h V) :
    ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ COC.DivisorLEOn F f (ball 0 1) := by
  sorry

end Tesi.Alexander
