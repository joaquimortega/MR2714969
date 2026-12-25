/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Disc

/-!
# The kernels: algebra, derivatives and bounds

Facts (K1)-(K3) of the blueprint about the kernels `mKer`, `qKer`, `hKer`, `tKer` of
`ZeroSetsBidisk.KernelDefs`. Everything is written in terms of `u = (1 - ζ̄ w)⁻¹` and
`ρ = 1 - |ζ|²`, and all derivatives are given pointwise, in the form of `ZB.HasWirtAt`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate ContDiff

namespace ZB

/-! ## A pointwise Wirtinger calculus in one variable -/

/-- The derivative `∂f = (∂f/∂x - i ∂f/∂y) / 2` of a function of one variable. -/
def dz₁ (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- The derivative `∂̄f = (∂f/∂x + i ∂f/∂y) / 2` of a function of one variable. -/
def dzbar₁ (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- The real linear map `v ↦ a v + b v̄` of `ℂ`. -/
def wirtCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem wirtCLM_apply (a b v : ℂ) : wirtCLM a b v = a * v + b * conj v := by
  simp [wirtCLM]

/-- `f` is real differentiable at `z`, with `∂f(z) = a` and `∂̄f(z) = b`. -/
def HasWirtAt (f : ℂ → ℂ) (a b z : ℂ) : Prop := HasFDerivAt f (wirtCLM a b) z

namespace HasWirtAt

variable {f g : ℂ → ℂ} {a b a' b' z : ℂ}

/-- Change of the values of the derivatives. -/
theorem congr' (h : HasWirtAt f a b z) (ha : a = a') (hb : b = b') : HasWirtAt f a' b' z :=
  ha ▸ hb ▸ h

/-- Every real differentiable function has Wirtinger derivatives. -/
theorem of_differentiableAt (h : DifferentiableAt ℝ f z) :
    HasWirtAt f (dz₁ f z) (dzbar₁ f z) z := by
  refine h.hasFDerivAt.congr_fderiv ?_
  ext v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by apply Complex.ext <;> simp
  have h1 : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  rw [h1, wirtCLM_apply, dz₁, dzbar₁]
  have h2 : conj v = v.re - v.im * I := by apply Complex.ext <;> simp
  have h3 : v = v.re + v.im * I := (re_add_im v).symm
  rw [h2]
  conv_rhs => rw [h3]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  linear_combination (v.im * fderiv ℝ f z I : ℂ) * I_sq

theorem fderiv_apply (h : HasWirtAt f a b z) (v : ℂ) : fderiv ℝ f z v = a * v + b * conj v := by
  rw [HasFDerivAt.fderiv h, wirtCLM_apply]

theorem dz_eq (h : HasWirtAt f a b z) : dz₁ f z = a := by
  simp only [dz₁, h.fderiv_apply, map_one, conj_I]
  linear_combination (b - a) / 2 * I_sq

theorem dzbar_eq (h : HasWirtAt f a b z) : dzbar₁ f z = b := by
  simp only [dzbar₁, h.fderiv_apply, map_one, conj_I]
  linear_combination (a - b) / 2 * I_sq

theorem self_left (h : HasWirtAt f a b z) : HasWirtAt f (dz₁ f z) b z := h.congr' h.dz_eq.symm rfl

theorem self_right (h : HasWirtAt f a b z) : HasWirtAt f a (dzbar₁ f z) z :=
  h.congr' rfl h.dzbar_eq.symm

theorem const (c z : ℂ) : HasWirtAt (fun _ ↦ c) 0 0 z :=
  (hasFDerivAt_const c z).congr_fderiv (by ext v; simp)

theorem of_hasDerivAt (h : HasDerivAt f a z) : HasWirtAt f a 0 z :=
  (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])

theorem star (h : HasWirtAt f a b z) : HasWirtAt (fun w ↦ conj (f w)) (conj b) (conj a) z :=
  ((conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv (by ext v; simp [add_comm])

theorem conj_id (z : ℂ) : HasWirtAt (fun w ↦ conj w) 0 1 z :=
  (of_hasDerivAt (hasDerivAt_id z)).star.congr' (by simp) (by simp)

theorem add (h : HasWirtAt f a b z) (h' : HasWirtAt g a' b' z) :
    HasWirtAt (fun w ↦ f w + g w) (a + a') (b + b') z :=
  (HasFDerivAt.add h h').congr_fderiv (by ext v; simp; ring)

theorem mul (h : HasWirtAt f a b z) (h' : HasWirtAt g a' b' z) :
    HasWirtAt (fun w ↦ f w * g w) (a * g z + f z * a') (b * g z + f z * b') z :=
  (HasFDerivAt.mul h h').congr_fderiv (by ext v; simp; ring)

theorem const_mul (c : ℂ) (h : HasWirtAt f a b z) :
    HasWirtAt (fun w ↦ c * f w) (c * a) (c * b) z :=
  ((const c z).mul h).congr' (by ring) (by ring)

theorem sub (h : HasWirtAt f a b z) (h' : HasWirtAt g a' b' z) :
    HasWirtAt (fun w ↦ f w - g w) (a - a') (b - b') z :=
  (HasFDerivAt.sub h h').congr_fderiv (by ext v; simp; ring)

/-- Composition with a holomorphic function. -/
theorem comp {φ : ℂ → ℂ} {c : ℂ} (hφ : HasDerivAt φ c (f z)) (h : HasWirtAt f a b z) :
    HasWirtAt (fun w ↦ φ (f w)) (c * a) (c * b) z :=
  ((hφ.hasFDerivAt.restrictScalars ℝ).comp z h).congr_fderiv (by ext v; simp; ring)

theorem pow (n : ℕ) (h : HasWirtAt f a b z) :
    HasWirtAt (fun w ↦ f w ^ n) (n * f z ^ (n - 1) * a) (n * f z ^ (n - 1) * b) z :=
  comp (φ := fun w ↦ w ^ n) (hasDerivAt_pow n (f z)) h

theorem inv (h : HasWirtAt f a b z) (h0 : f z ≠ 0) :
    HasWirtAt (fun w ↦ (f w)⁻¹) (-(f z ^ 2)⁻¹ * a) (-(f z ^ 2)⁻¹ * b) z :=
  comp (φ := fun w ↦ w⁻¹) (hasDerivAt_inv h0) h

/-- The logarithm of the square of the modulus. -/
theorem log_normSq (h : HasWirtAt f a b z) (h0 : f z ≠ 0) :
    HasWirtAt (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) ((f z)⁻¹ * a + conj ((f z)⁻¹ * b))
      ((f z)⁻¹ * b + conj ((f z)⁻¹ * a)) z := by
  have h1 : HasFDerivAt (fun w ↦ ‖f w‖ ^ 2) _ z := HasFDerivAt.norm_sq h
  have h2 := ofRealCLM.hasFDerivAt.comp z (h1.log (by positivity))
  refine h2.congr_fderiv ?_
  ext v
  have h3 : (‖f z‖ ^ 2 : ℂ) = f z * conj (f z) := (mul_conj' _).symm
  have h4 : conj (f z) ≠ 0 := by simpa using h0
  have h5 (x y : ℂ) : ((inner ℝ x y : ℝ) : ℂ) = (conj x * y + x * conj y) / 2 := by
    apply Complex.ext <;> simp <;> ring
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, ofRealCLM_apply,
    smul_eq_mul, ofReal_mul, ofReal_inv, ofReal_pow, innerSL_apply_apply, two_smul, ofReal_add,
    FunLike.coe_add, Pi.add_apply, wirtCLM_apply, h5, h3, map_add, map_mul, map_inv₀, conj_conj]
  field_simp
  ring

theorem congr_of_eventuallyEq (h : HasWirtAt f a b z) (hg : g =ᶠ[nhds z] f) :
    HasWirtAt g a b z := HasFDerivAt.congr_of_eventuallyEq h hg

end HasWirtAt

/-! ## Elementary facts on `ρ` and `u` -/

theorem ofReal_rho (ζ : ℂ) : (rho ζ : ℂ) = 1 - ζ * conj ζ := by
  rw [mul_conj']; simp [rho]

/-- The function `u(ζ, w) = 1 / (1 - ζ̄ w)`. -/
def uKer (ζ w : ℂ) : ℂ := (1 - conj ζ * w)⁻¹

theorem one_sub_mul_conj_ne_zero {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    1 - ζ * conj w ≠ 0 := by
  have h := (map_ne_zero (starRingEnd ℂ)).2 (one_sub_conj_mul_ne_zero hζ hw)
  simpa using h

/-- `ζ̄ w u = u - 1`. -/
theorem conj_mul_uKer {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    conj ζ * w * uKer ζ w = uKer ζ w - 1 := by
  have := one_sub_conj_mul_ne_zero hζ hw
  unfold uKer; field_simp; ring

theorem norm_one_sub_le_two {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ‖1 - conj ζ * w‖ ≤ 2 := by
  have h1 := norm_sub_le (1 : ℂ) (conj ζ * w)
  rw [norm_one, norm_mul, RCLike.norm_conj] at h1
  nlinarith [mem_disc.1 hζ, mem_disc.1 hw, norm_nonneg ζ, norm_nonneg w]

theorem norm_uKer (ζ w : ℂ) : ‖uKer ζ w‖ = ‖1 - conj ζ * w‖⁻¹ := norm_inv _

theorem half_le_norm_uKer {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) : 1 / 2 ≤ ‖uKer ζ w‖ := by
  rw [norm_uKer, one_div]
  exact inv_anti₀ (norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hw)) (norm_one_sub_le_two hζ hw)

/-- On a compact subset of the disc in the second variable, `|u|` is bounded. -/
theorem exists_norm_uKer_le {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ disc) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ζ ∈ disc, ∀ w ∈ K, ‖uKer ζ w‖ ≤ B := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, norm_nonneg x, mem_disc.1 (hKd hx), fun w hw ↦ hmax hw⟩
  refine ⟨(1 - r)⁻¹, (one_le_inv₀ (by linarith)).2 (by linarith), fun ζ hζ w hw ↦ ?_⟩
  rw [norm_uKer]
  have h1 := norm_sub_norm_le (1 : ℂ) (conj ζ * w)
  rw [norm_one, norm_mul, RCLike.norm_conj] at h1
  refine inv_anti₀ (by linarith) ?_
  nlinarith [mem_disc.1 hζ, hr w hw, norm_nonneg ζ, norm_nonneg w]

/-! ## The kernels in terms of `u` -/

/-- `m(ζ, w)` as a complex number. -/
def kerM (ζ w : ℂ) : ℂ := mKer ζ w

/-- `h(ζ, w)` as a complex number. -/
def kerH (ζ w : ℂ) : ℂ := hKer ζ w

/-- `conj t(ζ, w)`. -/
def kerTbar (ζ w : ℂ) : ℂ := conj (tKer ζ w)

/-- The logarithmic part `(1/π) log |ζ - w|²` of `m`. -/
def kerL (ζ w : ℂ) : ℂ := (Real.log (‖ζ - w‖ ^ 2) / Real.pi : ℝ)

/-- The part of `m` that is smooth on `D × D`. -/
def kerS (ζ w : ℂ) : ℂ :=
  (-(Real.log (‖1 - conj ζ * w‖ ^ 2) : ℂ) + rho ζ * (uKer ζ w + conj (uKer ζ w) - 1) +
    rho ζ ^ 2 / 2 * (uKer ζ w ^ 2 + conj (uKer ζ w) ^ 2 - 1)) / Real.pi

/-- `∂_ζ kerS`. -/
def dzS (ζ w : ℂ) : ℂ :=
  (rho ζ ^ 2 * (conj w * (conj (uKer ζ w) + conj (uKer ζ w) ^ 2 + conj (uKer ζ w) ^ 3)) -
    conj ζ * uKer ζ w - rho ζ * conj ζ * uKer ζ w ^ 2) / Real.pi

/-- `∂_w kerS`. -/
def dwS (ζ w : ℂ) : ℂ :=
  conj ζ * (uKer ζ w + rho ζ * uKer ζ w ^ 2 + rho ζ ^ 2 * uKer ζ w ^ 3) / Real.pi

/-- `m = (1/π) log |ζ - w|² + S` off the diagonal. -/
theorem kerM_eq_add {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (hne : ζ ≠ w) :
    kerM ζ w = kerL ζ w + kerS ζ w := by
  have h1 : ‖ζ - w‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hne
  have h2 : ‖1 - conj ζ * w‖ ^ 2 ≠ 0 := by simpa using one_sub_conj_mul_ne_zero hζ hw
  have h3 (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := re_eq_add_conj z
  unfold kerM kerL kerS mKer uKer
  rw [Real.log_div h1 h2]
  push_cast
  rw [h3, h3, map_inv₀, map_inv₀, map_pow, ← inv_pow, ← inv_pow]
  ring

theorem tKer_eq {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    tKer ζ w = -(rho ζ ^ 2 / Real.pi) * w * (uKer ζ w + uKer ζ w ^ 2 + uKer ζ w ^ 3) := by
  have := one_sub_conj_mul_ne_zero hζ hw
  unfold tKer uKer; field_simp; ring

theorem qKer_eq (ζ w : ℂ) : qKer ζ w = 2 * rho ζ / Real.pi * (uKer ζ w ^ 3 - 1) := by
  simp [qKer, uKer]

/-- (K2) `h = q + q̄ + 2ρ/π`. -/
theorem kerH_eq (ζ w : ℂ) :
    kerH ζ w = qKer ζ w + conj (qKer ζ w) + 2 * rho ζ / Real.pi := by
  unfold kerH hKer qKer
  push_cast
  rw [re_eq_add_conj]
  simp only [map_mul, map_div₀, map_sub, map_inv₀, map_pow, map_one, conj_ofReal, map_ofNat]
  ring

/-! ## Derivatives in the first variable -/

theorem hasWirtAt_rho (ζ : ℂ) : HasWirtAt (fun ζ ↦ (rho ζ : ℂ)) (-conj ζ) (-ζ) ζ := by
  simp only [ofReal_rho]
  exact ((HasWirtAt.const 1 ζ).sub ((HasWirtAt.of_hasDerivAt (hasDerivAt_id ζ)).mul
    (HasWirtAt.conj_id ζ))).congr' (by simp) (by simp)

theorem hasWirtAt_uKer_fst {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun ζ ↦ uKer ζ w) 0 (w * uKer ζ w ^ 2) ζ := by
  have h := (((HasWirtAt.const 1 ζ).sub ((HasWirtAt.conj_id ζ).mul (HasWirtAt.const w ζ)))).inv
    (one_sub_conj_mul_ne_zero hζ hw)
  exact h.congr' (by simp) (by simp [uKer]; ring)

/-- `∂_ζ S` and `∂̄_ζ S`. -/
theorem hasWirtAt_kerS_fst {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun ζ ↦ kerS ζ w) (dzS ζ w) (conj (dzS ζ w)) ζ := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have h2 := one_sub_mul_conj_ne_zero hζ hw
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have hd := (HasWirtAt.const 1 ζ).sub ((HasWirtAt.conj_id ζ).mul (HasWirtAt.const w ζ))
  have h := ((((HasWirtAt.log_normSq hd h1).const_mul (-1)).add
    (hr.mul ((hu.add hu.star).sub (HasWirtAt.const 1 ζ)))).add
    (((hr.pow 2).const_mul (1 / 2)).mul
      (((hu.pow 2).add (hu.star.pow 2)).sub (HasWirtAt.const 1 ζ)))).const_mul (Real.pi : ℂ)⁻¹
  refine (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' ?_ ?_
  · simp only [kerS]; ring
  all_goals
    simp only [dzS, uKer, map_mul, map_add, map_div₀, map_pow, map_inv₀, map_sub, map_one,
      conj_conj, conj_ofReal, map_zero, ofReal_rho, Nat.cast_ofNat, pow_one, Nat.reduceSub]
    field_simp
    ring

/-- (K1) `∂̄_ζ ∂_ζ S = -h`. -/
theorem hasWirtAt_dzS {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ∃ a, HasWirtAt (fun ζ ↦ dzS ζ w) a (-kerH ζ w) ζ := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have h2 := one_sub_mul_conj_ne_zero hζ hw
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have hc := HasWirtAt.conj_id ζ
  have h := ((((hr.pow 2).mul (((hu.star.add (hu.star.pow 2)).add
    (hu.star.pow 3)).const_mul (conj w))).sub (hc.mul hu)).sub
    ((hr.mul hc).mul (hu.pow 2))).const_mul (Real.pi : ℂ)⁻¹
  refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' rfl ?_⟩
  · simp only [dzS]; ring
  · simp only [kerH_eq, qKer, uKer, map_mul, map_div₀, map_pow, map_inv₀, map_sub, map_one,
      conj_conj, conj_ofReal, map_zero, map_ofNat, ofReal_rho, Nat.cast_ofNat, pow_one,
      Nat.reduceSub]
    field_simp
    ring

/-- `∂̄_ζ ∂_w S = -∂_w t = 3 ρ² u⁴ / π`. -/
theorem hasWirtAt_dwS_fst {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ∃ a, HasWirtAt (fun ζ ↦ dwS ζ w) a (3 * rho ζ ^ 2 * uKer ζ w ^ 4 / Real.pi) ζ := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have h := ((HasWirtAt.conj_id ζ).mul ((hu.add (hr.mul (hu.pow 2))).add
    ((hr.pow 2).mul (hu.pow 3)))).const_mul (Real.pi : ℂ)⁻¹
  refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' rfl ?_⟩
  · simp only [dwS]; ring
  · simp only [uKer, ofReal_rho, Nat.cast_ofNat, pow_one, Nat.reduceSub]
    field_simp
    ring

/-- (K2) `∂_ζ t = q`. -/
theorem hasWirtAt_tKer_fst {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun ζ ↦ tKer ζ w) (qKer ζ w)
      (2 * rho ζ * ζ / Real.pi * w * (uKer ζ w + uKer ζ w ^ 2 + uKer ζ w ^ 3) -
        rho ζ ^ 2 / Real.pi * w ^ 2 * (uKer ζ w ^ 2 + 2 * uKer ζ w ^ 3 + 3 * uKer ζ w ^ 4)) ζ := by
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have h := ((hr.pow 2).const_mul (-w / Real.pi)).mul ((hu.add (hu.pow 2)).add (hu.pow 3))
  refine (h.congr_of_eventuallyEq ?_).congr' ?_ ?_
  · filter_upwards [isOpen_disc.mem_nhds hζ] with x hx
    rw [tKer_eq hx hw]; ring
  · rw [qKer_eq]
    linear_combination (2 * rho ζ / Real.pi * (1 + uKer ζ w + uKer ζ w ^ 2) : ℂ) *
      conj_mul_uKer hζ hw
  · ring

/-- `∂_ζ m = ρ² (u² / (ζ - w)) / π - t̄`: the factor `ρ²` gives the decay at the boundary. -/
theorem dzS_add_inv {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (hne : ζ ≠ w) :
    dzS ζ w + (Real.pi : ℂ)⁻¹ * (ζ - w)⁻¹ =
      rho ζ ^ 2 / Real.pi * uKer ζ w ^ 2 * (ζ - w)⁻¹ - kerTbar ζ w := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have h2 := one_sub_mul_conj_ne_zero hζ hw
  have h3 := sub_ne_zero.2 hne
  simp only [dzS, kerTbar, tKer_eq hζ hw, uKer, map_mul, map_add, map_div₀, map_pow, map_inv₀,
    map_sub, map_one, conj_conj, conj_ofReal, map_neg, ofReal_rho]
  field_simp
  ring

/-! ## Derivatives in the second variable -/

theorem hasWirtAt_uKer_snd {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun w ↦ uKer ζ w) (conj ζ * uKer ζ w ^ 2) 0 w := by
  have h := ((HasWirtAt.const 1 w).sub ((HasWirtAt.of_hasDerivAt (hasDerivAt_id w)).const_mul
    (conj ζ))).inv (one_sub_conj_mul_ne_zero hζ hw)
  exact h.congr' (by simp [uKer]; ring) (by simp)

/-- `∂_w S` and `∂̄_w S`. -/
theorem hasWirtAt_kerS_snd {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun w ↦ kerS ζ w) (dwS ζ w) (conj (dwS ζ w)) w := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have h2 := one_sub_mul_conj_ne_zero hζ hw
  have hu := hasWirtAt_uKer_snd hζ hw
  have hd := (HasWirtAt.const 1 w).sub
    ((HasWirtAt.of_hasDerivAt (hasDerivAt_id w)).const_mul (conj ζ))
  have h := ((((HasWirtAt.log_normSq hd h1).const_mul (-1)).add
    (((hu.add hu.star).sub (HasWirtAt.const 1 w)).const_mul (rho ζ : ℂ))).add
    ((((hu.pow 2).add (hu.star.pow 2)).sub (HasWirtAt.const 1 w)).const_mul
      ((rho ζ : ℂ) ^ 2 / 2))).const_mul (Real.pi : ℂ)⁻¹
  refine (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' ?_ ?_
  · simp only [kerS, id]; ring
  all_goals
    simp only [dwS, uKer, map_mul, map_add, map_div₀, map_pow, map_inv₀, map_sub, map_one,
      conj_conj, conj_ofReal, map_zero, Nat.cast_ofNat, pow_one, Nat.reduceSub, id]
    field_simp
    ring

/-- `S(ζ, ·)` is harmonic. -/
theorem hasWirtAt_dwS_snd {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ∃ a, HasWirtAt (fun w ↦ dwS ζ w) a 0 w := by
  have hu := hasWirtAt_uKer_snd hζ hw
  have h := ((hu.add ((hu.pow 2).const_mul (rho ζ : ℂ))).add
    ((hu.pow 3).const_mul ((rho ζ : ℂ) ^ 2))).const_mul (conj ζ / Real.pi)
  refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' rfl (by simp)⟩
  simp only [dwS]; ring

/-- `t(ζ, ·)` is holomorphic, with `∂_w t = -3 ρ² u⁴ / π`. -/
theorem hasWirtAt_tKer_snd {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun w ↦ tKer ζ w) (-(3 * rho ζ ^ 2 * uKer ζ w ^ 4 / Real.pi)) 0 w := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have hu := hasWirtAt_uKer_snd hζ hw
  have h := ((HasWirtAt.of_hasDerivAt (hasDerivAt_id w)).const_mul
    (-(rho ζ ^ 2 / Real.pi) : ℂ)).mul ((hu.add (hu.pow 2)).add (hu.pow 3))
  refine (h.congr_of_eventuallyEq ?_).congr' ?_ (by simp)
  · filter_upwards [isOpen_disc.mem_nhds hw] with x hx
    rw [tKer_eq hζ hx, id]
  · simp only [uKer, Nat.cast_ofNat, pow_one, Nat.reduceSub, id]
    field_simp
    ring

/-- `q(ζ, ·)` is holomorphic. -/
theorem hasWirtAt_qKer_snd {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ∃ a, HasWirtAt (fun w ↦ qKer ζ w) a 0 w := by
  have h := (((hasWirtAt_uKer_snd hζ hw).pow 3).sub (HasWirtAt.const 1 w)).const_mul
    (2 * rho ζ / Real.pi : ℂ)
  exact ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ qKer_eq ζ x)).congr' rfl (by simp)⟩

/-! ## Smoothness and measurability -/

theorem contDiff_conj_fst : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ conj p.1) :=
  (conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp contDiff_fst

theorem _root_.ContDiffOn.star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    {s : Set E} {n : ℕ∞ω} (h : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (fun x ↦ conj (f x)) s :=
  (conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn h

theorem contDiff_one_sub : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ 1 - conj p.1 * p.2) :=
  contDiff_const.sub (contDiff_conj_fst.mul contDiff_snd)

theorem contDiffOn_uKer : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ uKer p.1 p.2) (disc ×ˢ disc) :=
  contDiff_one_sub.contDiffOn.inv fun _ hp ↦ one_sub_conj_mul_ne_zero hp.1 hp.2

theorem contDiff_rho : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ (rho p.1 : ℂ)) := by
  simp only [ofReal_rho]
  exact contDiff_const.sub (contDiff_fst.mul contDiff_conj_fst)

theorem contDiffOn_kerS : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerS p.1 p.2) (disc ×ˢ disc) := by
  have hu := contDiffOn_uKer
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  have hl : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ (Real.log (‖1 - conj p.1 * p.2‖ ^ 2) : ℂ))
      (disc ×ˢ disc) := ofRealCLM.contDiff.comp_contDiffOn
    ((contDiff_one_sub.norm_sq ℝ).contDiffOn.log fun p hp ↦ by
      simpa using one_sub_conj_mul_ne_zero hp.1 hp.2)
  exact ((hl.neg.add (hr.mul ((hu.add hu.star).sub contDiffOn_const))).add
    (((hr.pow 2).div_const 2).mul (((hu.pow 2).add (hu.star.pow 2)).sub
      contDiffOn_const))).div_const _

theorem contDiffOn_dzS : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ dzS p.1 p.2) (disc ×ˢ disc) := by
  have hu := contDiffOn_uKer
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  have hc := contDiff_conj_fst.contDiffOn (s := disc ×ˢ disc)
  have hw := (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℂ) (F := ℂ)).contDiffOn
    (s := disc ×ˢ disc)
  exact ((((hr.pow 2).mul (hw.star.mul ((hu.star.add (hu.star.pow 2)).add (hu.star.pow 3)))).sub
    (hc.mul hu)).sub ((hr.mul hc).mul (hu.pow 2))).div_const _

theorem contDiffOn_dwS : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ dwS p.1 p.2) (disc ×ˢ disc) := by
  have hu := contDiffOn_uKer
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  have hc := contDiff_conj_fst.contDiffOn (s := disc ×ˢ disc)
  exact (hc.mul ((hu.add (hr.mul (hu.pow 2))).add ((hr.pow 2).mul (hu.pow 3)))).div_const _

theorem contDiffOn_qKer : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ qKer p.1 p.2) (disc ×ˢ disc) := by
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  simp only [qKer_eq]
  exact ((contDiffOn_const.mul hr).div_const _).mul
    ((contDiffOn_uKer.pow 3).sub contDiffOn_const)

theorem contDiffOn_kerH : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerH p.1 p.2) (disc ×ˢ disc) := by
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  simp only [kerH_eq]
  exact (contDiffOn_qKer.add contDiffOn_qKer.star).add
    ((contDiffOn_const.mul hr).div_const _)

theorem contDiffOn_tKer : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ tKer p.1 p.2) (disc ×ˢ disc) := by
  have hu := contDiffOn_uKer
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  have h : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ -((rho p.1 : ℂ) ^ 2 / Real.pi) * p.2 *
      (uKer p.1 p.2 + uKer p.1 p.2 ^ 2 + uKer p.1 p.2 ^ 3)) (disc ×ˢ disc) :=
    (((hr.pow 2).div_const _).neg.mul contDiffOn_snd).mul ((hu.add (hu.pow 2)).add (hu.pow 3))
  exact h.congr fun p hp ↦ tKer_eq hp.1 hp.2

theorem contDiffOn_kerTbar :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerTbar p.1 p.2) (disc ×ˢ disc) :=
  contDiffOn_tKer.star

theorem measurable_mKer : Measurable (Function.uncurry mKer) := by
  have : Measurable rho := by unfold rho; fun_prop
  unfold Function.uncurry mKer; fun_prop

theorem measurable_hKer : Measurable (Function.uncurry hKer) := by
  have : Measurable rho := by unfold rho; fun_prop
  unfold Function.uncurry hKer; fun_prop

theorem measurable_tKer : Measurable (Function.uncurry tKer) := by
  have : Measurable rho := by unfold rho; fun_prop
  unfold Function.uncurry tKer; fun_prop

/-! ## Bounds (K3) -/

/-- The algebra behind `mKer_eq`, with `s = |ζ|²`, `t = |z|²`, `ζ̄ z = x + i y`. -/
theorem mKer_aux {L s t x y : ℝ} (hA : (1 - x) ^ 2 + y ^ 2 ≠ 0) (hp : s * t = x ^ 2 + y ^ 2) :
    L + (1 - s) * (2 * ((1 - x) / ((1 - x) ^ 2 + y ^ 2)) - 1) +
      (1 - s) ^ 2 / 2 * (2 * ((1 - x) / ((1 - x) ^ 2 + y ^ 2) * ((1 - x) / ((1 - x) ^ 2 + y ^ 2)) -
        - -y / ((1 - x) ^ 2 + y ^ 2) * (- -y / ((1 - x) ^ 2 + y ^ 2))) - 1) =
    L + (1 - s) * (1 - t) / ((1 - x) ^ 2 + y ^ 2) +
        ((1 - s) * (1 - t) / ((1 - x) ^ 2 + y ^ 2)) ^ 2 / 2 +
      (1 - s) ^ 3 * t * (2 * ((1 - x) ^ 2 + y ^ 2) + 2 * (1 - t) + t * (1 - s)) /
        (2 * ((1 - x) ^ 2 + y ^ 2) ^ 2) := by
  obtain ⟨A, hAd⟩ : ∃ A, A = (1 - x) ^ 2 + y ^ 2 := ⟨_, rfl⟩
  have hx : 2 * (1 - x) = A + 1 - s * t := by rw [hAd, hp]; ring
  have hy : y ^ 2 = A - (1 - x) ^ 2 := by rw [hAd]; ring
  rw [← hAd] at hA ⊢
  obtain rfl : x = 1 - (A + 1 - s * t) / 2 := by linarith
  have h1 : - -y / A * (- -y / A) = (A - ((A + 1 - s * t) / 2) ^ 2) / A ^ 2 := by
    rw [neg_neg, div_mul_div_comm, ← pow_two, ← pow_two, hy]; ring
  rw [h1]
  field_simp
  ring

/-- The exact form of `m`, with `x = ρ(ζ) ρ(z) / |1 - ζ̄ z|² = 1 - |φ|²`: the factor `ρ(ζ)³` is
explicit. -/
theorem mKer_eq {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    Real.pi * mKer ζ z =
      (Real.log (1 - rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2) +
        rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 +
        (rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2) ^ 2 / 2) +
      rho ζ ^ 3 * ‖z‖ ^ 2 *
        (2 * ‖1 - conj ζ * z‖ ^ 2 + 2 * rho z + ‖z‖ ^ 2 * rho ζ) /
        (2 * ‖1 - conj ζ * z‖ ^ 4) := by
  have h1 : 0 < ‖1 - conj ζ * z‖ ^ 2 := by
    have := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz); positivity
  have h2 : 1 - rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 = ‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2 := by
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne', ← sq_norm_sub_sq_norm]; ring
  have h3 : (‖1 - conj ζ * z‖ ^ 4 : ℝ) = (‖1 - conj ζ * z‖ ^ 2) ^ 2 := by ring
  rw [h2, h3, mKer, mul_div_cancel₀ _ Real.pi_ne_zero, ← inv_pow]
  simp only [pow_two ((1 - conj ζ * z)⁻¹), mul_re, inv_re, inv_im]
  simp only [rho, Complex.sq_norm] at h1 ⊢
  have hA : normSq (1 - conj ζ * z) = (1 - (ζ.re * z.re + ζ.im * z.im)) ^ 2 +
      (ζ.re * z.im - ζ.im * z.re) ^ 2 := by
    simp [normSq_apply]; ring
  have hre : (1 - conj ζ * z).re = 1 - (ζ.re * z.re + ζ.im * z.im) := by simp
  have him : (1 - conj ζ * z).im = -(ζ.re * z.im - ζ.im * z.re) := by simp; ring
  rw [hre, him]
  rw [hA] at h1 ⊢
  have hp : normSq ζ * normSq z = (ζ.re * z.re + ζ.im * z.im) ^ 2 +
      (ζ.re * z.im - ζ.im * z.re) ^ 2 := by simp only [normSq_apply]; ring
  exact mKer_aux h1.ne' hp

/-- `|log (1 - x) + x + x² / 2| ≤ x³ (1 - log (1 - x))` for `0 ≤ x < 1`. -/
theorem abs_log_one_sub_add_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ x ^ 3 * (1 - Real.log (1 - x)) := by
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩))
  have h3 := (hasSum_nat_add_iff' 2).2 hs
  have h2 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else x ^ n / n) (1 - Real.log (1 - x)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa using hs
  have h4 := hasSum_le (fun n ↦ ?_) h3 (h2.mul_left (x ^ 3))
  · have h5 : 0 ≤ -Real.log (1 - x) - ∑ i ∈ Finset.range 2, x ^ (i + 1) / ((i : ℝ) + 1) :=
      h3.nonneg fun n ↦ by positivity
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4 h5
    norm_num at h4 h5
    rw [abs_le]
    constructor <;> linarith
  · rcases n with _ | n
    · norm_num
      nlinarith [pow_nonneg h0 3]
    · rw [ite_eq_right n.succ_ne_zero, mul_div_assoc', ← pow_add]
      push_cast
      rw [show 3 + (n + 1) = n + 1 + 2 + 1 by ring]
      gcongr
      linarith

/-- The logarithm in `abs_mKer_le` is nonnegative. -/
theorem log_div_nonneg {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    0 ≤ Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2) := by
  rcases eq_or_ne ζ z with rfl | hne
  · simp
  have h0 : 0 < ‖ζ - z‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  refine Real.log_nonneg ((one_le_div h0).2 ?_)
  nlinarith [sq_norm_sub_sq_norm ζ z, mul_pos (rho_pos hζ) (rho_pos hz)]

/-- (K3) The bound of `m`. On the diagonal the logarithm is `Real.log 0 = 0`. -/
theorem abs_mKer_le {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    |mKer ζ z| ≤ 5 * (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) *
      (1 + Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) := by
  have hr := rho_pos hζ
  have hs := rho_pos hz
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  have hl := log_div_nonneg hζ hz
  have h1 : rho ζ ≤ 2 * ‖1 - conj ζ * z‖ := rho_le_two_mul hζ hz
  have h2 : rho z ≤ 2 * ‖1 - conj ζ * z‖ :=
    Complex.norm_one_sub_conj_mul_comm z ζ ▸ rho_le_two_mul hz hζ
  have h3 := norm_one_sub_le_two hζ hz
  have ht : ‖z‖ ^ 2 ≤ 1 := by have := mem_disc.1 hz; nlinarith [norm_nonneg z]
  have hsq := sq_norm_sub_sq_norm ζ z
  have hm := mKer_eq hζ hz
  set d := ‖1 - conj ζ * z‖
  set l := Real.log (d ^ 2 / ‖ζ - z‖ ^ 2)
  set R := rho ζ ^ 3 / d ^ 3 with hR
  have hR0 : 0 < R := by positivity
  have hsec : |rho ζ ^ 3 * ‖z‖ ^ 2 * (2 * d ^ 2 + 2 * rho z + ‖z‖ ^ 2 * rho ζ) / (2 * d ^ 4)| ≤
      5 * R := by
    rw [abs_of_nonneg (by positivity), hR, mul_div_assoc', div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h4 : ‖z‖ ^ 2 * (2 * d ^ 2 + 2 * rho z + ‖z‖ ^ 2 * rho ζ) ≤ 10 * d := by
      have h5 : 2 * d ^ 2 + 2 * rho z + ‖z‖ ^ 2 * rho ζ ≤ 10 * d := by nlinarith
      nlinarith [sq_nonneg ‖z‖]
    have h6 : 0 ≤ rho ζ ^ 3 * d ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h6]
  have hfst : |Real.log (1 - rho ζ * rho z / d ^ 2) + rho ζ * rho z / d ^ 2 +
      (rho ζ * rho z / d ^ 2) ^ 2 / 2| ≤ 8 * R * (1 + l) := by
    rcases eq_or_ne ζ z with rfl | hne
    · have h5 : rho ζ * rho ζ = d ^ 2 := by rw [← hsq]; simp
      have h6 : rho ζ = d := by nlinarith
      have h7 : R = 1 := by rw [hR, h6, div_self (by positivity)]
      rw [h5, div_self (by positivity), h7]
      norm_num
      linarith
    · have h0 : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h5 : 1 - rho ζ * rho z / d ^ 2 = (d ^ 2 / ‖ζ - z‖ ^ 2)⁻¹ := by
        rw [← hsq]; field_simp; ring
      refine (abs_log_one_sub_add_le (by positivity) ?_).trans ?_
      · have : 0 < (d ^ 2 / ‖ζ - z‖ ^ 2)⁻¹ := by positivity
        linarith
      · rw [h5, Real.log_inv, sub_neg_eq_add]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have h6 : (rho ζ * rho z / d ^ 2) ^ 3 = R * (rho z / d) ^ 3 := by rw [hR]; field_simp
        have h7 : (rho z / d) ^ 3 ≤ 2 ^ 3 :=
          pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hd).2 h2) 3
        rw [h6]; nlinarith
  have h8 : Real.pi * |mKer ζ z| ≤ 13 * R * (1 + l) := by
    have h7 : Real.pi * |mKer ζ z| = |Real.pi * mKer ζ z| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [h7, hm]
    refine (abs_add_le _ _).trans ((add_le_add hfst hsec).trans ?_)
    nlinarith [mul_nonneg hR0.le hl]
  have h9 := mul_nonneg (abs_nonneg (mKer ζ z)) (sub_nonneg.2 Real.pi_gt_three.le)
  have h10 : 0 ≤ R * (1 + l) := by positivity
  nlinarith

/-- (K3) The bound of `h`. -/
theorem abs_hKer_le {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    |hKer ζ z| ≤ 7 * (rho ζ / ‖1 - conj ζ * z‖ ^ 3) := by
  have hr := rho_pos hζ
  have hU := half_le_norm_uKer hζ hz
  have hpi := Real.pi_gt_three
  have h2 : |2 * (((1 - conj ζ * z) ^ 3)⁻¹).re - 1| ≤ 10 * ‖uKer ζ z‖ ^ 3 := by
    have h3 := pow_le_pow_left₀ (by norm_num) hU 3
    have h5 : ‖((1 - conj ζ * z) ^ 3)⁻¹‖ = ‖uKer ζ z‖ ^ 3 := by simp [uKer]
    have h6 := h5 ▸ abs_re_le_norm ((1 - conj ζ * z) ^ 3)⁻¹
    rw [abs_le] at h6 ⊢
    constructor <;> linarith [h6.1, h6.2]
  have h4 : 2 * rho ζ / Real.pi ≤ 7 / 10 * rho ζ := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d2]
  rw [hKer, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 7 / 10 * rho ζ * (10 * ‖uKer ζ z‖ ^ 3) := by gcongr
    _ = _ := by rw [norm_uKer]; ring

/-- (K3) The bound of `t`. -/
theorem norm_tKer_le {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ‖tKer ζ z‖ ≤ 3 * (rho ζ ^ 2 / ‖1 - conj ζ * z‖ ^ 3) := by
  have hr := rho_pos hζ
  have hU := half_le_norm_uKer hζ hz
  have hpi := Real.pi_gt_three
  rw [tKer_eq hζ hz, norm_mul, norm_mul, div_eq_mul_inv (rho ζ ^ 2), ← inv_pow, ← norm_uKer]
  have h1 : ‖(-(rho ζ ^ 2 / Real.pi) : ℂ)‖ = rho ζ ^ 2 / Real.pi := by
    rw [norm_neg, norm_div, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg Real.pi_pos.le]
  have h2 : ‖uKer ζ z + uKer ζ z ^ 2 + uKer ζ z ^ 3‖ ≤ 7 * ‖uKer ζ z‖ ^ 3 := by
    refine (norm_add₃_le).trans ?_
    rw [norm_pow, norm_pow]
    nlinarith [mul_nonneg (norm_nonneg (uKer ζ z)) (sub_nonneg.2 hU),
      mul_nonneg (sq_nonneg ‖uKer ζ z‖) (sub_nonneg.2 hU)]
  have h4 : rho ζ ^ 2 / Real.pi ≤ 1 / 3 * rho ζ ^ 2 := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [sq_nonneg (rho ζ)]
  rw [h1]
  calc _ ≤ 1 / 3 * rho ζ ^ 2 * 1 * (7 * ‖uKer ζ z‖ ^ 3) := by
        gcongr; exact (mem_disc.1 hz).le
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (rho ζ)) (pow_nonneg (norm_nonneg (uKer ζ z)) 3)]



end ZB
