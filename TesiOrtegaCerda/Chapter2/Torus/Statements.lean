/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
Scaffold: the statements of module M22 (chapter 2, Proposition 2.2, in the polydisc of `ℂⁿ`). A
divisor is given by a holomorphic function `H` on the polydisc; that each divisor has such a
function is the second Cousin problem (chapter 0, proved there for the bidisc).
-/

@[expose] public section

open Metric Set

namespace Tesi.Torus

variable {n : ℕ}

/-- The set `{z ∈ Dⁿ : r < |z_j| for all j}`, a neighbourhood of the torus `Tⁿ` in the polydisc. -/
def corner (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) := {z | ∀ j, r < ‖z j‖ ∧ ‖z j‖ < 1}

/-- **Proposition 2.2**: if the divisor of `H` agrees near `Tⁿ` with the divisor of a bounded
function `h`, then it is the divisor of a bounded function. -/
theorem proposition2_2 {H h q : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hb : ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖h z‖ ≤ C) {r : ℝ}
    (hr : r < 1) (hq : DifferentiableOn ℂ q (corner n r))
    (hq0 : ∀ z ∈ corner n r, q z ≠ 0 ∧ H z = h z * q z) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C := by sorry

/-- **Proposition 2.2**, for an arbitrary neighbourhood `U` of `Tⁿ`. -/
theorem proposition2_2_nhds {H h q : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hb : ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖h z‖ ≤ C)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U)
    (hq : DifferentiableOn ℂ q (U ∩ ball 0 1))
    (hq0 : ∀ z ∈ U ∩ ball 0 1, q z ≠ 0 ∧ H z = h z * q z) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C := by sorry

/-- **Rudin's theorem in the polydisc**: if `H` has no zeros near `Tⁿ`, its divisor is the divisor
of a bounded function, which is also bounded below near `Tⁿ`. -/
theorem rudin_polydisc {H : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr : r < 1) (h0 : ∀ z ∈ corner n r, H z ≠ 0) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ (∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C) ∧
        ∃ r' : ℝ, r' < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ corner n r', c ≤ ‖f z‖ := by sorry

/-- **Rudin's theorem in the polydisc**, for an arbitrary neighbourhood `U` of `Tⁿ`. -/
theorem rudin_polydisc_nhds {H : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U)
    (h0 : ∀ z ∈ U ∩ ball 0 1, H z ≠ 0) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ (∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C) ∧
        ∃ r' : ℝ, r' < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ corner n r', c ≤ ‖f z‖ := by sorry

end Tesi.Torus
