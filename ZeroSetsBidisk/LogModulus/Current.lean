/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.LogModulus.Levi

/-!
# The closed positive current `i∂∂̄ log |h|`

* `ZB.currentOf`: the closed positive current `i∂∂̄u` of a locally integrable function `u` with
  `∫ u ∑ ξ_j ξ̄_k ∂_j ∂̄_k φ ≥ 0` for `φ ≥ 0` and `ξ = (1, c)`, `c ∈ ℂ`;
* `ZB.logCurrent`: the current `i∂∂̄ log |h|`;
* `ZB.isSolution_logCurrent`, `ZB.isSolution_log_norm_of_sameZeros`: `log |f|` solves
  `i∂∂̄u = i∂∂̄ log |h|` whenever `f` and `h` have the same zeros.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal Topology ComplexConjugate ComplexOrder Distributions Real

namespace ZB

/-! ## The distribution `∂_j ∂̄_k u` -/

/-- `φ ↦ ∂_j ∂̄_k φ` is additive. -/
theorem testDz_testDzbar_add (j k : Fin 2) (φ ψ : 𝓓(bidisc, ℂ)) :
    testDz j (testDzbar k (φ + ψ)) = testDz j (testDzbar k φ) + testDz j (testDzbar k ψ) := by
  have h1 : ∀ (j : Fin 2) (φ ψ : 𝓓(bidisc, ℂ)),
      testDz j (φ + ψ) = testDz j φ + testDz j ψ := fun j φ ψ ↦ by
    ext z
    have h := fderiv_add (((contDiff_two φ).differentiable (by norm_num)) z)
      (((contDiff_two ψ).differentiable (by norm_num)) z)
    have h' : (⇑(φ + ψ) : ℂ × ℂ → ℂ) = ⇑φ + ⇑ψ := by ext; simp
    simp only [testDz_apply, dz, h', h, add_apply]
    ring
  have h2 : ∀ (j : Fin 2) (φ ψ : 𝓓(bidisc, ℂ)),
      testDzbar j (φ + ψ) = testDzbar j φ + testDzbar j ψ := fun j φ ψ ↦ by
    ext z
    have h := fderiv_add (((contDiff_two φ).differentiable (by norm_num)) z)
      (((contDiff_two ψ).differentiable (by norm_num)) z)
    have h' : (⇑(φ + ψ) : ℂ × ℂ → ℂ) = ⇑φ + ⇑ψ := by ext; simp
    simp only [testDzbar_apply, dzbar, h', h, add_apply]
    ring
  rw [h2, h1]

/-- `φ ↦ ∂_j ∂̄_k φ` is homogeneous. -/
theorem testDz_testDzbar_smul (j k : Fin 2) (a : ℂ) (φ : 𝓓(bidisc, ℂ)) :
    testDz j (testDzbar k (a • φ)) = a • testDz j (testDzbar k φ) := by
  have h0 : ∀ (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ),
      fderiv ℝ (⇑(a • φ) : ℂ × ℂ → ℂ) z = a • fderiv ℝ φ z := fun φ z ↦ by
    have h' : (⇑(a • φ) : ℂ × ℂ → ℂ) = a • ⇑φ := by ext; simp
    rw [h']
    exact fderiv_const_smul (((contDiff_two φ).differentiable (by norm_num)) z) a
  have h1 : ∀ (j : Fin 2) (φ : 𝓓(bidisc, ℂ)), testDz j (a • φ) = a • testDz j φ := fun j φ ↦ by
    ext z
    simp only [testDz_apply, dz, h0, smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ (j : Fin 2) (φ : 𝓓(bidisc, ℂ)), testDzbar j (a • φ) = a • testDzbar j φ :=
    fun j φ ↦ by
    ext z
    simp only [testDzbar_apply, dzbar, h0, smul_apply, smul_eq_mul]
    ring
  rw [h2, h1]

/-- The distribution `∂_j ∂̄_k u`, for `u` locally integrable. -/
def ddbarFunctional {u : ℂ × ℂ → ℝ} (hu : LocallyIntegrableOn u bidisc) (j k : Fin 2) :
    𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∫ z in (bidisc : Set (ℂ × ℂ)), (u z : ℂ) * testDz j (testDzbar k φ) z
  map_add' φ ψ := by
    rw [testDz_testDzbar_add, ← integral_add (integrable_mul_test hu _).integrableOn
      (integrable_mul_test hu _).integrableOn]
    simp [mul_add]
  map_smul' a φ := by
    rw [testDz_testDzbar_smul, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [smul_apply, smul_eq_mul]
    ring

theorem ddbarFunctional_apply {u : ℂ × ℂ → ℝ} (hu : LocallyIntegrableOn u bidisc) (j k : Fin 2)
    (φ : 𝓓(bidisc, ℂ)) : ddbarFunctional hu j k φ =
      ∫ z in (bidisc : Set (ℂ × ℂ)), (u z : ℂ) * dz j (dzbar k φ) z := rfl

/-- `∫ u ∑ ξ_j ξ̄_k ∂_j ∂̄_k φ` in terms of the four coefficients. -/
theorem integral_mul_levi_eq {u : ℂ × ℂ → ℝ} (hu : LocallyIntegrableOn u bidisc) (c : ℂ)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), (u z : ℂ) * levi c φ z =
      ddbarFunctional hu 0 0 φ + conj c * ddbarFunctional hu 0 1 φ +
        c * ddbarFunctional hu 1 0 φ + c * conj c * ddbarFunctional hu 1 1 φ := by
  have hi (j k : Fin 2) : IntegrableOn (fun z ↦ (u z : ℂ) * dz j (dzbar k φ) z)
      (bidisc : Set (ℂ × ℂ)) := (integrable_mul_test hu (testDz j (testDzbar k φ))).integrableOn
  have h1 : IntegrableOn (fun z ↦ (u z : ℂ) * dz 0 (dzbar 0 φ) z +
      conj c * ((u z : ℂ) * dz 0 (dzbar 1 φ) z)) (bidisc : Set (ℂ × ℂ)) :=
    (hi 0 0).add ((hi 0 1).const_mul _)
  have h2 : IntegrableOn (fun z ↦ (u z : ℂ) * dz 0 (dzbar 0 φ) z +
      conj c * ((u z : ℂ) * dz 0 (dzbar 1 φ) z) + c * ((u z : ℂ) * dz 1 (dzbar 0 φ) z))
      (bidisc : Set (ℂ × ℂ)) := h1.add ((hi 1 0).const_mul _)
  simp only [ddbarFunctional_apply]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi 0 0) ((hi 0 1).const_mul _), ← integral_add h1 ((hi 1 0).const_mul _),
    ← integral_add h2 ((hi 1 1).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [levi]
  ring

/-! ## Hermitian forms are determined by the directions `(1, c)` -/

/-- A form that is nonnegative in the directions `(1, c)` is nonnegative. -/
theorem nonneg_of_forall_line {a : Fin 2 → Fin 2 → ℂ}
    (h : ∀ c : ℂ, 0 ≤ a 0 0 + conj c * a 0 1 + c * a 1 0 + c * conj c * a 1 1) (ξ : Fin 2 → ℂ) :
    0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * a j k := by
  have h1 : ∀ x y : ℂ, x ≠ 0 → 0 ≤ x * conj x * a 0 0 + x * conj y * a 0 1 +
      (y * conj x * a 1 0 + y * conj y * a 1 1) := by
    intro x y hx
    have hx' : conj x ≠ 0 := (map_ne_zero _).2 hx
    have h2 := mul_nonneg (by
      rw [Complex.mul_conj]; exact Complex.zero_le_real.2 (Complex.normSq_nonneg x) :
        0 ≤ x * conj x) (h (y / x))
    convert h2 using 1
    rw [map_div₀]
    field_simp
    ring
  simp only [Fin.sum_univ_two]
  rcases ne_or_eq (ξ 0) 0 with h0 | h0
  · exact h1 _ _ h0
  · have hc : Continuous fun x : ℂ ↦ x * conj x * a 0 0 + x * conj (ξ 1) * a 0 1 +
        (ξ 1 * conj x * a 1 0 + ξ 1 * conj (ξ 1) * a 1 1) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [h0]
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx ↦ h1 x _ hx)

/-- A sesquilinear form is determined by its values in the directions `(1, c)`. -/
theorem eq_of_forall_line {a b : Fin 2 → Fin 2 → ℂ}
    (h : ∀ c : ℂ, a 0 0 + conj c * a 0 1 + c * a 1 0 + c * conj c * a 1 1 =
      b 0 0 + conj c * b 0 1 + c * b 1 0 + c * conj c * b 1 1) (j k : Fin 2) :
    a j k = b j k := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h Complex.I
  simp only [map_zero, map_one, map_neg, Complex.conj_I, zero_mul, add_zero, one_mul] at h0 h1 h2 h3
  have e11 : a 1 1 = b 1 1 := by linear_combination (h1 + h2) / 2 - h0
  have e10 : a 1 0 = b 1 0 := by
    linear_combination (h1 - h2) / 4 - Complex.I / 2 * h3 + Complex.I / 2 * h0 +
      Complex.I / 2 * e11 + ((a 1 0 - b 1 0) / 2 - (a 0 1 - b 0 1) / 2 -
        Complex.I / 2 * (a 1 1 - b 1 1)) * Complex.I_sq
  have e01 : a 0 1 = b 0 1 := by linear_combination (h1 - h2) / 2 - e10
  fin_cases j <;> fin_cases k <;> assumption

/-! ## The currents -/

/-- The closed positive current `i∂∂̄u`. -/
def currentOf {u : ℂ × ℂ → ℝ} (hu : LocallyIntegrableOn u bidisc)
    (hpos : ∀ (c : ℂ) (φ : 𝓓(bidisc, ℂ)), (∀ z, 0 ≤ φ z) →
      0 ≤ ∫ z in (bidisc : Set (ℂ × ℂ)), (u z : ℂ) * levi c φ z) : ClosedPositiveCurrent where
  coeff := ddbarFunctional hu
  nonneg φ hφ ξ := nonneg_of_forall_line (a := fun j k ↦ ddbarFunctional hu j k φ)
    (fun c ↦ (integral_mul_levi_eq hu c φ).symm ▸ hpos c φ hφ) ξ
  closed_dz j k l φ := by
    simp only [ddbarFunctional_apply, coe_testDz]
    have h2 : ContDiff ℝ 2 (dzbar k φ) := contDiff_two (testDzbar k φ)
    have h := funext fun z ↦ dz_dzbar_comm (contDiff_two φ).contDiffAt (z := z) l k
    have h' := funext fun z ↦ dz_dzbar_comm (contDiff_two φ).contDiffAt (z := z) j k
    rw [← h, ← h']
    have h3 : dz j (dz l (dzbar k φ)) = dz l (dz j (dzbar k φ)) :=
      funext fun z ↦ dz_dz_comm h2.contDiffAt j l
    rw [h3]
  closed_dzbar j k l φ := by
    simp only [ddbarFunctional_apply, coe_testDzbar]
    have h : dzbar k (dzbar l φ) = dzbar l (dzbar k φ) :=
      funext fun z ↦ dzbar_dzbar_comm (contDiff_two φ).contDiffAt k l
    rw [h]

theorem isSolution_currentOf {u : ℂ × ℂ → ℝ} (hu : LocallyIntegrableOn u bidisc)
    (hpos : ∀ (c : ℂ) (φ : 𝓓(bidisc, ℂ)), (∀ z, 0 ≤ φ z) →
      0 ≤ ∫ z in (bidisc : Set (ℂ × ℂ)), (u z : ℂ) * levi c φ z) :
    IsSolution (currentOf hu hpos) u where
  locallyIntegrableOn := hu
  coeff_eq _ _ _ := rfl

/-- The current `i∂∂̄ log |h|`. -/
def logCurrent (h : ℂ × ℂ → ℂ) (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) : ClosedPositiveCurrent :=
  currentOf (locallyIntegrableOn_log_norm_bidisc hh h0) fun c _ hφ ↦
    integral_log_norm_mul_levi_nonneg hh h0 c hφ

/-- `log |h|` solves `i∂∂̄u = i∂∂̄ log |h|`. -/
theorem isSolution_logCurrent {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) :
    IsSolution (logCurrent h hh h0) fun z ↦ Real.log ‖h z‖ :=
  isSolution_currentOf _ _

/-- `log |f|` solves `i∂∂̄u = i∂∂̄ log |h|` if `f` and `h` have the same zeros. -/
theorem isSolution_log_norm_of_sameZeros {f h : ℂ × ℂ → ℂ} (hf : SameZeros f h)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) :
    IsSolution (logCurrent h hf.2.1 h0) fun z ↦ Real.log ‖f z‖ := by
  have hf0 : ∃ z ∈ bidisc, f z ≠ 0 := by
    obtain ⟨-, -, g, -, hg⟩ := hf
    obtain ⟨q, hq, hq0⟩ := h0
    exact ⟨q, hq, by rw [(hg q hq).2]; exact mul_ne_zero (hg q hq).1 hq0⟩
  have hu := locallyIntegrableOn_log_norm_bidisc hf.1 hf0
  have hv := locallyIntegrableOn_log_norm_bidisc hf.2.1 h0
  refine ⟨hu, fun j k φ ↦ ?_⟩
  refine eq_of_forall_line (a := fun j k ↦ ddbarFunctional hv j k φ)
    (b := fun j k ↦ ddbarFunctional hu j k φ) (fun c ↦ ?_) j k
  rw [← integral_mul_levi_eq, ← integral_mul_levi_eq]
  exact (integral_log_norm_mul_levi_congr hf h0 c φ).symm

end ZB
