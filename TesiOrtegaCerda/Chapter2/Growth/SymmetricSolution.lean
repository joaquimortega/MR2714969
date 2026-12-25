/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Averages

/-!
# The symmetric solution of `i ∂∂̄u = Θ` in the bidisc and its averages

`Tesi.Growth.exists_solution_average_le`: if the integrals of `θ₁₁` and `θ₂₂` in Proposition 3.2
are finite at the origin for a natural exponent `n`, there is a solution of `i ∂∂̄u = Θ` whose
averages over `D_{z₁} × D_{z₂}` are controlled by the three integrals at `z`.

The solution is `u = Re v`, with `v(z) = ∑ ∫ K_jk(ζ, z) H_jk(ζ) dσ(ζ)`; the kernels are products of
the one-variable kernels of the weight `((n+1)/π)(1-|ζ|²)ⁿ`.

* `Growth.Kernels`, `Growth.KernelBounds`: the one-variable kernels and their bounds.
* `Growth.DualIdentities`: the identities of the operators on test functions.
* `Growth.Decay`: decay at the boundary and extended closedness.
* `Growth.Verification`: Fubini and the four components of the equation.
* `Growth.Averages`: the averages over `D_{z₁} × D_{z₂}`.

## Implementation notes, Part C

* SIMPLIFICATION. The thesis quotes Andersson for the solution. Here it is constructed, and only
  integer exponents are needed.
* CORRECTION (blueprint M23 §1). With `t = -(1/π)ρ^(n+1)(u^(n+2)-1)/ζ̄` (the sign of `ZB.tKer`) the
  operator `T` of the blueprint has the kernel `-t`. So the kernel of `θ₁₂` is
  `-(S̄₁T̄₂ + T₁S₂ + T₁T̄₂)`, with `S`, `T` the operators of the kernels `s`, `t`.
* SIMPLIFICATION. The singular kernel is `s = 1/(π(w-ζ)) + D`, with `D` smooth and holomorphic
  in `w`. So `S F = D F - L ∂F` with the logarithmic kernel `L` of `ZeroSetsBidisk`, and
  `S ∂̄F = -F` is the Cauchy–Pompeiu formula.
* SIMPLIFICATION. The means over `D_z` of all the kernels follow from the single estimate
  `∫_{D_z} |ζ-w|⁻¹ dm(w) ≤ 36 |D_z| / |1-ζ̄z|`; the logarithm in the bound of `m` is absorbed by
  `log x ≤ x`. No mean of a logarithm is computed.
* NOTEBOOK. The hypothesis `1 ≤ n` of the frozen statement is not used: the construction works
  for `n = 0` too.
* NOTEBOOK. The integrability of `u` on compact sets comes from the bound of the averages at every
  point, not from the average at the origin.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

open Tesi.Growth.Sym

namespace Tesi.Growth

/-- The symmetric solution: if the integrals of `θ₁₁` and `θ₂₂` in Proposition 3.2 are finite at the
origin for a natural exponent `n`, there is a solution whose averages over `D_{z₁} × D_{z₂}`
are controlled by the integrals at `z`, for every `z`. The constant depends only on `n`. -/
theorem exists_solution_average_le (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (Θ : ZB.ClosedPositiveCurrent) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ),
      ZB.IsDensity Θ σ H → leftIntegral n σ H 0 < ∞ → rightIntegral n σ H 0 < ∞ →
        ∃ u, ZB.IsSolution Θ u ∧ ∀ z ∈ ZB.bidisc,
          ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖u w‖ₑ ≤
            C * volume (halfDisc z.1 ×ˢ halfDisc z.2) *
              (mixedIntegral n σ H z + leftIntegral n σ H z.1 + rightIntegral n σ H z.2) := by
  obtain ⟨C, hC⟩ := lintegral_vsol_le n
  refine ⟨2 * C, fun Θ σ H h hl hr ↦ ?_⟩
  have e2 : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  have e1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hl' : ∀ z : ℂ, leftIntegral n σ H z =
      ∫⁻ ζ, wgtK n 0 0 ζ (z, z) * ‖H 0 0 ζ‖ₑ ∂σ := fun z ↦ by
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_mem] with ζ hζ
    have r1 := ZB.rho_pos hζ.1
    simp only [wgtK, wgt, ite_true, e2, Real.rpow_natCast, pow_zero, div_one]
    rw [ENNReal.ofReal_mul (by positivity)]
  have hr' : ∀ z : ℂ, rightIntegral n σ H z =
      ∫⁻ ζ, wgtK n 1 1 ζ (z, z) * ‖H 1 1 ζ‖ₑ ∂σ := fun z ↦ by
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_mem] with ζ hζ
    have r2 := ZB.rho_pos hζ.2
    simp only [wgtK, wgt, ite_true, ite_eq_right (one_ne_zero (α := Fin 2)), e2, Real.rpow_natCast,
      pow_zero, div_one]
    rw [ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (ZB.rho ζ.1 ^ n))]
  have hmix : ∀ z : ℂ × ℂ, mixedIntegral n σ H z =
      ∫⁻ ζ, wgtK n 0 1 ζ z * ‖H 0 1 ζ‖ₑ ∂σ := fun z ↦ by
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_mem] with ζ hζ
    have r1 := ZB.rho_pos hζ.1
    simp only [wgtK, wgt, ite_eq_right (zero_ne_one (α := Fin 2)), e1, e2, Real.rpow_natCast]
    rw [ENNReal.ofReal_mul (by positivity)]
  have h10 : ∀ z : ℂ × ℂ, ∫⁻ ζ, wgtK n 1 0 ζ z * ‖H 1 0 ζ‖ₑ ∂σ = mixedIntegral n σ H z :=
    fun z ↦ by
      rw [hmix]
      refine lintegral_congr fun ζ ↦ ?_
      have : ‖H 1 0 ζ‖ₑ = ‖H 0 1 ζ‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, h.norm_symm]
      rw [this]
      simp only [wgtK, ite_eq_right (zero_ne_one (α := Fin 2)),
        ite_eq_right (one_ne_zero (α := Fin 2))]
  have hmass : HasMassN n σ H := by
    refine hasMassN_of_diag h (lt_of_eq_of_lt ?_ hl) (lt_of_eq_of_lt ?_ hr)
    all_goals
      refine lintegral_congr_ae ?_
      filter_upwards [h.ae_mem] with ζ _
      simp only [mul_zero, sub_zero, norm_one, e2, Real.rpow_natCast, one_pow, div_one]
    rw [mul_comm (ZB.rho ζ.1 ^ n)]
  refine ⟨_, isSolution_re_vsol h hmass (locallyIntegrableOn_vsol h hmass), fun z hz ↦ ?_⟩
  have hle : ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖(vsol n σ H w).re‖ₑ ≤
      ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖vsol n σ H w‖ₑ := by
    refine lintegral_mono fun w ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  refine hle.trans ((hC Θ σ H h z hz).trans ?_)
  have hsum : ∑ j, ∑ k, ∫⁻ ζ, wgtK n j k ζ z * ‖H j k ζ‖ₑ ∂σ ≤
      2 * (mixedIntegral n σ H z + leftIntegral n σ H z.1 + rightIntegral n σ H z.2) := by
    have a : ∫⁻ ζ, wgtK n 0 0 ζ z * ‖H 0 0 ζ‖ₑ ∂σ = leftIntegral n σ H z.1 := by
      rw [hl']
      refine lintegral_congr fun ζ ↦ ?_
      simp only [wgtK, wgt, ite_true, pow_zero]
    have b : ∫⁻ ζ, wgtK n 1 1 ζ z * ‖H 1 1 ζ‖ₑ ∂σ = rightIntegral n σ H z.2 := by
      rw [hr']
      refine lintegral_congr fun ζ ↦ ?_
      simp only [wgtK, wgt, ite_true, ite_eq_right (one_ne_zero (α := Fin 2)), pow_zero]
    simp only [Fin.sum_univ_two]
    rw [a, b, h10, ← hmix, two_mul]
    calc _ = (mixedIntegral n σ H z + leftIntegral n σ H z.1 + rightIntegral n σ H z.2) +
          mixedIntegral n σ H z := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_right (le_add_right le_rfl)
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  push_cast; ring

end Tesi.Growth
