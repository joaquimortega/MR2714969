/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.LogModulus
public import ZeroSetsBidisk.ZeroVarieties.Weyl
public import ZeroSetsBidisk.Slices
public import ZeroSetsBidisk.MainTheorem

/-!
# Zero varieties of holomorphic functions with `log |f| ∈ Lᵖ(D²)`

Corollary 2.3 of the paper (`ZB.corollary23`): there is a holomorphic `f` with the same zeros as `h`
and `log |f| ∈ Lᵖ(D²)` if and only if `n_V ∈ Lᵖ(D²)`, where `n_V(z)` is the number of points of the
zero variety `V` of `h` in the cross `C_z`.

Both directions are Theorem 2.1 for the current `i∂∂̄ log |h|`.  For the converse, a solution `u` of
`i∂∂̄u = i∂∂̄ log |h|` satisfies `u = log |h| + Re G` almost everywhere with `G` holomorphic
(`ZB.IsPluriharmonic.exists_re_ae_eq`), so `u = log |h e^G|`.
-/

public noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate Distributions Real

namespace ZB

/-- The difference of two solutions of `i∂∂̄u = Θ` is pluriharmonic. -/
theorem IsSolution.sub {Θ : ClosedPositiveCurrent} {u v : ℂ × ℂ → ℝ} (hu : IsSolution Θ u)
    (hv : IsSolution Θ v) : IsPluriharmonic fun z ↦ u z - v z where
  locallyIntegrableOn := hu.locallyIntegrableOn.sub hv.locallyIntegrableOn
  integral_eq_zero j k φ := by
    have h1 := (integrable_mul_test hu.locallyIntegrableOn (testDz j (testDzbar k φ))).integrableOn
      (s := bidisc)
    have h2 := (integrable_mul_test hv.locallyIntegrableOn (testDz j (testDzbar k φ))).integrableOn
      (s := bidisc)
    have h3 := integral_sub h1 h2
    simp only [testDz_apply, coe_testDzbar] at h3
    rw [← hu.coeff_eq, ← hv.coeff_eq, sub_self] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    push_cast
    ring

/-- A solution of `i∂∂̄u = i∂∂̄ log |h|` is `log |f|` almost everywhere, with `f = h e^G`. -/
theorem exists_sameZeros_of_isSolution {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {u : ℂ × ℂ → ℝ} (hu : IsSolution (logCurrent h hh h0) u) :
    ∃ f : ℂ × ℂ → ℂ, SameZeros f h ∧
      (fun z ↦ Real.log ‖f z‖) =ᵐ[volume.restrict (bidisc : Set (ℂ × ℂ))] u := by
  obtain ⟨G, hG, hGu⟩ := (hu.sub (isSolution_logCurrent hh h0)).exists_re_ae_eq
  refine ⟨fun z ↦ Complex.exp (G z) * h z, ⟨hG.cexp.mul hh, hh, fun z ↦ Complex.exp (G z),
    hG.cexp, fun z _ ↦ ⟨Complex.exp_ne_zero _, rfl⟩⟩, ?_⟩
  filter_upwards [hGu, ae_ne_zero hh h0] with z hz hz0
  rw [norm_mul, Complex.norm_exp, Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hz0),
    Real.log_exp, ← hz]
  ring

/-- The condition of Theorem 2.1 for `i∂∂̄ log |h|` is the condition of Corollary 2.3. -/
theorem lintegral_sliceMass_logCurrent_lt_top_iff {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : IsSlicing (logCurrent h hh h0) κ₁ κ₂) {p : ℝ} (hp : 0 ≤ p) (ε : ℝ) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞ ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), crossCount h ε z ^ p < ∞ := by
  have hc0 : ENNReal.ofReal (π / 2) ^ p ≠ 0 := by
    have : ENNReal.ofReal (π / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    simp [ENNReal.rpow_eq_zero_iff, this]
  have hc1 : ENNReal.ofReal (π / 2) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  have h1 : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p =
      ENNReal.ofReal (π / 2) ^ p * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), crossCount h ε z ^ p := by
    rw [← lintegral_const_mul' _ _ hc1]
    refine lintegral_congr_ae ?_
    filter_upwards [sliceMass_ae_eq hh h0 (isSolution_logCurrent hh h0) hκ ε] with z hz
    rw [hz, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top hc1.lt_top h⟩
  by_contra htop
  rw [not_lt_top_iff.1 htop, ENNReal.mul_top hc0] at h
  exact lt_irrefl _ h

/-- **Corollary 2.3.** The zero variety `V` is given by a holomorphic `h ≢ 0` on `D²` and counted
with multiplicities (`SameZeros`, `crossCount`); that every variety in `D²` has such a defining
function (Cousin II) is not formalized. -/
theorem corollary23 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) (h0 : ∃ z ∈ bidisc, h z ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ f : ℂ × ℂ → ℂ, SameZeros f h ∧
      MemLp (fun z ↦ Real.log ‖f z‖) (ENNReal.ofReal p) (volume.restrict bidisc)) ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), crossCount h ε z ^ p < ∞ := by
  obtain ⟨κ₁, κ₂, hκ⟩ := exists_isSlicing (logCurrent h hh h0)
  rw [← lintegral_sliceMass_logCurrent_lt_top_iff hh h0 hκ (by linarith) ε,
    ← theorem21 hκ hp hε0 hε1]
  constructor
  · rintro ⟨f, hf, hLp⟩
    exact ⟨_, isSolution_log_norm_of_sameZeros hf h0, hLp⟩
  · rintro ⟨u, hu, hLp⟩
    obtain ⟨f, hf, hfu⟩ := exists_sameZeros_of_isSolution hh h0 hu
    exact ⟨f, hf, (memLp_congr_ae hfu).2 hLp⟩

end ZB
