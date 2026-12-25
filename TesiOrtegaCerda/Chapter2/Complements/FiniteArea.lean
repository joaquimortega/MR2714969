/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Results
public import Mathlib.Analysis.PSeries

/-!
# Chapter 2, §2 of the thesis: the example of a divisor of finite area

`E = ⋃_i {z₁ + z₂ = 2 a_i}` with `∑ (1 - |a_i|) = ∞` and `∑ (1 - |a_i|)^{3/2} < ∞` has finite area
and no bounded holomorphic function has exactly the zero set `E`.  The area of the line
`z₁ + z₂ = 2a` in `𝔻²` is twice the area of the lens `𝔻 ∩ D(2a, 1)`, which is the measure used
here (see `Tesi.Chapter2.example_finiteArea_area`).

## Implementation notes

* CORRECTION: as in `Tesi.Chapter2.example_finiteArea`, the conclusion is about functions with zero
  set exactly `E`; a bounded function may vanish on `E`
  (`Tesi.Chapter2.example_finiteArea_vanishing`).
-/

open MeasureTheory Metric Set

public section

namespace Tesi.Chapter2

/-- **§2, example of finite area**: `∑ 2 |𝔻 ∩ D(2 a_i, 1)| < ∞` iff `∑ (1 - |a_i|)^{3/2} < ∞`.
The left side is the sum of the areas of the lines `z₁ + z₂ = 2 a_i` in the bidisc; the
identification of `2 |𝔻 ∩ D(2 a, 1)|` with the surface area of the line is not formalized. -/
theorem example_finiteArea_summable_iff {ι : Type*} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1) :
    Summable (fun i ↦ 2 * volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a i) 1)) ↔
      Summable (fun i ↦ (1 - ‖a i‖) ^ (3 / 2 : ℝ)) := by
  have h0 : ∀ i, 0 ≤ (1 - ‖a i‖) ^ (3 / 2 : ℝ) := fun i ↦
    Real.rpow_nonneg (sub_nonneg.2 (ha i).le) _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Summable.of_nonneg_of_le h0 (fun i ↦ ?_) h
    have h1 := (example_finiteArea_area (ha i)).1
    have h2 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (h0 i)
    have h4 : 0 ≤ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a i) 1) := measureReal_nonneg
    linarith
  · refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg zero_le_two measureReal_nonneg)
      (fun i ↦ ?_) (h.mul_left 16)
    have h1 := (example_finiteArea_area (ha i)).2
    linarith

/-- **§2, example of finite area**: there are distinct points `a_i ∈ 𝔻` with
`∑ (1 - |a_i|) = ∞`, `∑ (1 - |a_i|)^{3/2} < ∞` and `∑ 2 |𝔻 ∩ D(2 a_i, 1)| < ∞`, and no bounded
holomorphic function on `𝔻²` has zero set `E = ⋃_i {z₁ + z₂ = 2 a_i}`.  The last sum is the area
of `E`; the identification of `2 |𝔻 ∩ D(2 a, 1)|` with the surface area of the line is not
formalized. -/
theorem example_finiteArea_exists :
    ∃ a : ℕ → ℂ, (∀ i, ‖a i‖ < 1) ∧ Function.Injective a ∧
      ¬ Summable (fun i ↦ 1 - ‖a i‖) ∧
      Summable (fun i ↦ (1 - ‖a i‖) ^ (3 / 2 : ℝ)) ∧
      Summable (fun i ↦ 2 * volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a i) 1)) ∧
      ¬ ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
        {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} =
          ⋃ i, {z ∈ ball (0 : ℂ × ℂ) 1 | z.1 + z.2 = 2 * a i} := by
  set a : ℕ → ℂ := fun i ↦ ((1 - ((i : ℝ) + 2)⁻¹ : ℝ) : ℂ) with haa
  have hd0 : ∀ i : ℕ, 0 < ((i : ℝ) + 2)⁻¹ := fun i ↦ by positivity
  have hd1 : ∀ i : ℕ, ((i : ℝ) + 2)⁻¹ ≤ 1 := fun i ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hn : ∀ i, 1 - ‖a i‖ = ((i : ℝ) + 2)⁻¹ := fun i ↦ by
    rw [haa]
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hd1 i])]
    ring
  have ha : ∀ i, ‖a i‖ < 1 := fun i ↦ by linarith [hn i, hd0 i]
  have hinj : Function.Injective a := fun i j h ↦ by
    have h1 := hn i
    rw [h, hn j, inv_inj, add_left_inj, Nat.cast_inj] at h1
    exact h1.symm
  have hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖) := by
    rw [funext hn]
    intro h
    refine Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1 ?_)
    simpa using h
  have h32 : Summable (fun i ↦ (1 - ‖a i‖) ^ (3 / 2 : ℝ)) := by
    have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.2 (by norm_num)
    refine ((summable_nat_add_iff 2).2 h).congr fun i ↦ ?_
    rw [hn, Real.inv_rpow (by positivity)]
    push_cast
    rfl
  exact ⟨a, ha, hinj, hdiv, h32, (example_finiteArea_summable_iff ha).2 h32,
    example_finiteArea ha hinj hdiv⟩

end Tesi.Chapter2
