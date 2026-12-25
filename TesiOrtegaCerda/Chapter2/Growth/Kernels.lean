/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Defs
public import ZeroSetsBidisk.Kernels

/-!
# The kernels for the weight `(1 - |ζ|²)ⁿ`

One-variable kernels of the symmetric solution: `e`, `b` (mean and Bergman projection), `t`, `m`
and `s`, with `u = (1 - ζ̄ w)⁻¹` and `ρ = 1 - |ζ|²`. For `n = 1` they are the kernels `ZB.tKer`,
`ZB.mKer` of the vendored library; the derivations generalize those of `ZeroSetsBidisk.Kernels`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Finset
open scoped ENNReal ComplexConjugate ContDiff

namespace Tesi.Growth.Sym

open ZB

/-- `e(ζ) = (n + 1) ρⁿ / π`: the kernel of the mean for the weight. -/
def kerE (n : ℕ) (ζ _w : ℂ) : ℂ := (n + 1) / Real.pi * rho ζ ^ n

/-- `b(ζ, w) = (n + 1) ρⁿ u^(n+2) / π`: the kernel of the weighted Bergman projection. -/
def kerB (n : ℕ) (ζ w : ℂ) : ℂ := (n + 1) / Real.pi * rho ζ ^ n * uKer ζ w ^ (n + 2)

/-- `t(ζ, w) = -ρ^(n+1) (u^(n+2) - 1) / (π ζ̄)`, written without the division by `ζ̄`. -/
def kerT (n : ℕ) (ζ w : ℂ) : ℂ :=
  -(rho ζ ^ (n + 1) / Real.pi) * w * ∑ k ∈ range (n + 2), uKer ζ w ^ (k + 1)

/-- `D_N(ζ, w) = ζ̄ ∑_{k < N} ρ^k u^(k+1) / π`, that is `(1 - (ρu)^N) / (π (ζ - w))`. -/
def kerD (N : ℕ) (ζ w : ℂ) : ℂ :=
  conj ζ * (∑ k ∈ range N, (rho ζ : ℂ) ^ k * uKer ζ w ^ (k + 1)) / Real.pi

/-- `s(ζ, w) = (ρ u)^(n+1) / (π (w - ζ))`. -/
def kerSing (n : ℕ) (ζ w : ℂ) : ℂ := (rho ζ * uKer ζ w) ^ (n + 1) / (Real.pi * (w - ζ))

/-- The fundamental kernel `m(ζ, w)`. -/
def mR (n : ℕ) (ζ w : ℂ) : ℝ :=
  (Real.log (‖ζ - w‖ ^ 2 / ‖1 - conj ζ * w‖ ^ 2) +
    ∑ k ∈ range (n + 1), rho ζ ^ (k + 1) / (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1)) / Real.pi

/-- `m(ζ, w)` as a complex number. -/
def kerM (n : ℕ) (ζ w : ℂ) : ℂ := mR n ζ w

/-- The part of `m` that is smooth on `D × D`. -/
def kerS (n : ℕ) (ζ w : ℂ) : ℂ :=
  (-(Real.log (‖1 - conj ζ * w‖ ^ 2) : ℂ) + ∑ k ∈ range (n + 1),
    (rho ζ : ℂ) ^ (k + 1) / (k + 1) *
      (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1)) / Real.pi

/-- `∂_ζ kerS`. -/
def dzS (n : ℕ) (ζ w : ℂ) : ℂ := -conj (kerT n ζ w) - kerD (n + 1) ζ w

/-! ## Algebraic relations -/

/-- With `p = ρ u`: `1 - p = ζ̄ (ζ - w) u`. -/
theorem one_sub_rho_mul_uKer {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    1 - rho ζ * uKer ζ w = conj ζ * (ζ - w) * uKer ζ w := by
  have := one_sub_conj_mul_ne_zero hζ hw
  rw [ofReal_rho]; unfold uKer; field_simp; ring

theorem kerD_eq {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (hne : ζ ≠ w) (N : ℕ) :
    kerD N ζ w = (1 - (rho ζ * uKer ζ w) ^ N) / (Real.pi * (ζ - w)) := by
  have h := geom_sum_mul_neg ((rho ζ : ℂ) * uKer ζ w) N
  rw [one_sub_rho_mul_uKer hζ hw] at h
  have h1 : conj ζ * ∑ k ∈ range N, (rho ζ : ℂ) ^ k * uKer ζ w ^ (k + 1) =
      conj ζ * uKer ζ w * ∑ k ∈ range N, ((rho ζ : ℂ) * uKer ζ w) ^ k := by
    rw [mul_assoc, mul_sum (a := uKer ζ w)]
    exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [mul_pow, pow_succ']; ring)
  have h2 := sub_ne_zero.2 hne
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [kerD, h1, ← h]
  field_simp

/-- `s = 1 / (π (w - ζ)) + D_(n+1)`: the singularity is the Cauchy kernel. -/
theorem kerSing_eq {n : ℕ} {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (hne : ζ ≠ w) :
    kerSing n ζ w = (Real.pi : ℂ)⁻¹ * (w - ζ)⁻¹ + kerD (n + 1) ζ w := by
  have h2 := sub_ne_zero.2 hne
  have h3 := sub_ne_zero.2 hne.symm
  have h4 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [kerD_eq hζ hw hne, kerSing]
  field_simp
  ring

/-- `m = (1/π) log |ζ - w|² + S` off the diagonal. -/
theorem kerM_eq_add {n : ℕ} {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (hne : ζ ≠ w) :
    kerM n ζ w = kerL ζ w + kerS n ζ w := by
  have h1 : ‖ζ - w‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hne
  have h2 : ‖1 - conj ζ * w‖ ^ 2 ≠ 0 := by simpa using one_sub_conj_mul_ne_zero hζ hw
  unfold kerM kerL kerS mR
  rw [Real.log_div h1 h2]
  push_cast
  have h3 : ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) / (k + 1) *
        (2 * ((uKer ζ w ^ (k + 1)).re : ℂ) - 1) =
      ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) / (k + 1) *
        (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [re_eq_add_conj, map_pow]; ring
  rw [h3]; ring

/-- The telescoping identity behind `∂_ζ S`. -/
theorem sum_dzS_aux {ρ z c : ℂ} (hρ : ρ = 1 - z * c) {a x : ℂ} (hx : z * a * x = x - 1) (N : ℕ) :
    a * (∑ k ∈ range (N + 1), ρ ^ k * x ^ (k + 1)) - c * ∑ k ∈ range N, ρ ^ k * (x ^ (k + 1) - 1) =
      ρ ^ N * a * ∑ k ∈ range (N + 1), x ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hg (M : ℕ) : z * a * ∑ k ∈ range M, x ^ (k + 1) = x ^ M - 1 := by
      induction M with
      | zero => simp
      | succ M ihM => rw [sum_range_succ, mul_add, ihM]; linear_combination x ^ M * hx
    rw [sum_range_succ _ (N + 1), sum_range_succ (fun k ↦ ρ ^ k * (x ^ (k + 1) - 1)) N,
      sum_range_succ (fun k ↦ x ^ (k + 1)) (N + 1)]
    have h := hg (N + 1)
    subst hρ
    linear_combination ih + c * (1 - z * c) ^ N * h

/-! ## Derivatives in the first variable -/

theorem hasWirtAt_kerD_fst {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (N : ℕ) :
    ∃ a, HasWirtAt (fun ζ ↦ kerD N ζ w) a
      (N * (rho ζ : ℂ) ^ (N - 1) * uKer ζ w ^ (N + 1) / Real.pi) ζ := by
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have hc := HasWirtAt.conj_id ζ
  induction N with
  | zero =>
    exact ⟨0, ((HasWirtAt.const 0 ζ).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [kerD])).congr' rfl (by simp)⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    have h := ha.add (((hc.mul ((hr.pow N).mul (hu.pow (N + 1))))).const_mul (Real.pi : ℂ)⁻¹)
    refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' rfl ?_⟩
    · simp only [kerD, sum_range_succ]; ring
    · have hcu := conj_mul_uKer hζ hw
      have hρ := ofReal_rho ζ
      rcases N with _ | N
      · simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, pow_zero, mul_one, one_mul,
          Nat.cast_one, Nat.sub_self, pow_one]
        linear_combination (uKer ζ w / Real.pi : ℂ) * hcu
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linear_combination ((N + 2) * (rho ζ : ℂ) ^ (N + 1) * uKer ζ w ^ (N + 2) / Real.pi) * hcu
          - (((N : ℂ) + 1) * (rho ζ : ℂ) ^ N * uKer ζ w ^ (N + 2) / Real.pi) * hρ

/-- `∂_ζ S` and `∂̄_ζ S`. -/
theorem hasWirtAt_kerS_fst {n : ℕ} {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun ζ ↦ kerS n ζ w) (dzS n ζ w) (conj (dzS n ζ w)) ζ := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have h2 := one_sub_mul_conj_ne_zero hζ hw
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have hd := (HasWirtAt.const 1 ζ).sub ((HasWirtAt.conj_id ζ).mul (HasWirtAt.const w ζ))
  have hlog := (HasWirtAt.log_normSq hd h1).const_mul (-1)
  have hcub : conj (uKer ζ w) = (1 - ζ * conj w)⁻¹ := by
    simp [uKer, map_inv₀]
  -- the sum
  have hsum : ∀ N : ℕ, HasWirtAt (fun ζ ↦ ∑ k ∈ range N, (rho ζ : ℂ) ^ (k + 1) / (k + 1) *
        (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1))
      (∑ k ∈ range N, ((rho ζ : ℂ) ^ (k + 1) * (conj w * conj (uKer ζ w) ^ (k + 2)) -
        (rho ζ : ℂ) ^ k * conj ζ * (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1)))
      (∑ k ∈ range N, ((rho ζ : ℂ) ^ (k + 1) * (w * uKer ζ w ^ (k + 2)) -
        (rho ζ : ℂ) ^ k * ζ * (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1))) ζ := by
    intro N
    induction N with
    | zero => simpa using HasWirtAt.const 0 ζ
    | succ N ih =>
      have hk : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
      have h := ((hr.pow (N + 1)).const_mul ((N : ℂ) + 1)⁻¹).mul
        (((hu.pow (N + 1)).add (hu.star.pow (N + 1))).sub (HasWirtAt.const 1 ζ))
      simp only [sum_range_succ _ N]
      refine ih.add ((h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' ?_ ?_)
      · simp only [div_eq_inv_mul]
      all_goals
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_pow, map_zero]
        field_simp
        ring
  have h := (hlog.add (hsum (n + 1))).const_mul (Real.pi : ℂ)⁻¹
  have key : (-1 : ℂ) * ((1 - conj ζ * w)⁻¹ * (0 - (0 * w + conj ζ * 0)) +
        conj ((1 - conj ζ * w)⁻¹ * (0 - (1 * w + conj ζ * 0)))) +
      ∑ k ∈ range (n + 1), ((rho ζ : ℂ) ^ (k + 1) * (conj w * conj (uKer ζ w) ^ (k + 2)) -
        (rho ζ : ℂ) ^ k * conj ζ * (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1)) =
      (Real.pi : ℂ) * dzS n ζ w := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hx : ζ * conj w * conj (uKer ζ w) = conj (uKer ζ w) - 1 := by
      rw [hcub]; field_simp; ring
    have haux := sum_dzS_aux (ρ := rho ζ) (z := ζ) (c := conj ζ) (ofReal_rho ζ) hx (n + 1)
    have hT : -conj (kerT n ζ w) = (rho ζ : ℂ) ^ (n + 1) * conj w *
        (∑ k ∈ range (n + 2), conj (uKer ζ w) ^ (k + 1)) / Real.pi := by
      simp only [kerT, map_mul, map_neg, map_div₀, map_pow, map_sum, conj_ofReal]
      ring
    have e0 : (-1 : ℂ) * ((1 - conj ζ * w)⁻¹ * (0 - (0 * w + conj ζ * 0)) +
        conj ((1 - conj ζ * w)⁻¹ * (0 - (1 * w + conj ζ * 0)))) = conj w * conj (uKer ζ w) := by
      simp only [uKer, map_mul, map_sub, map_zero, mul_zero, add_zero, zero_mul, sub_zero,
        one_mul]
      ring
    rw [dzS, hT, kerD, e0, mul_sub, mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi, ← haux,
      sum_range_succ' (fun k ↦ (rho ζ : ℂ) ^ k * conj (uKer ζ w) ^ (k + 1)) (n + 1),
      sum_sub_distrib, pow_zero, one_mul, zero_add, pow_one]
    have e1 : ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) * (conj w * conj (uKer ζ w) ^ (k + 2)) =
        conj w * ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) * conj (uKer ζ w) ^ (k + 1 + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    have e2 : ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ k * conj ζ *
          (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1) =
        conj ζ * ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ k * (conj (uKer ζ w) ^ (k + 1) - 1) +
          conj ζ * ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ k * uKer ζ w ^ (k + 1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [e1, e2]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key' : (Real.pi : ℂ)⁻¹ * ((-1 : ℂ) * ((1 - conj ζ * w)⁻¹ * (0 - (0 * w + conj ζ * 0)) +
        conj ((1 - conj ζ * w)⁻¹ * (0 - (1 * w + conj ζ * 0)))) +
      ∑ k ∈ range (n + 1), ((rho ζ : ℂ) ^ (k + 1) * (conj w * conj (uKer ζ w) ^ (k + 2)) -
        (rho ζ : ℂ) ^ k * conj ζ * (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1))) =
      dzS n ζ w := by
    rw [key, inv_mul_cancel_left₀ hpi]
  have hreal : ∀ x : ℂ, conj (kerS n x w) = kerS n x w := by
    intro x
    simp only [kerS, map_div₀, map_add, map_neg, conj_ofReal, map_sum]
    congr 2
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_div₀, map_pow, map_sub, map_add, conj_ofReal, map_natCast, map_one,
      conj_conj]
    ring
  have h' : HasWirtAt (fun ζ ↦ kerS n ζ w) (dzS n ζ w) _ ζ :=
    (h.congr_of_eventuallyEq (.of_forall fun x ↦ by simp only [kerS]; ring)).congr' key' rfl
  refine h'.congr' rfl ?_
  have h'' := h'.star
  simp only [hreal] at h''
  exact h'.dzbar_eq.symm.trans h''.dzbar_eq

/-- `∂_ζ t = b - e`. -/
theorem hasWirtAt_kerT_fst {n : ℕ} {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ∃ b, HasWirtAt (fun ζ ↦ kerT n ζ w) (kerB n ζ w - kerE n ζ w) b ζ := by
  have hu := hasWirtAt_uKer_fst hζ hw
  have hr := hasWirtAt_rho ζ
  have hsum : ∀ N : ℕ, ∃ b, HasWirtAt (fun ζ ↦ ∑ k ∈ range N, uKer ζ w ^ (k + 1)) 0 b ζ := by
    intro N
    induction N with
    | zero => exact ⟨0, by simpa using HasWirtAt.const 0 ζ⟩
    | succ N ih =>
      obtain ⟨b, hb⟩ := ih
      simp only [sum_range_succ _ N]
      exact ⟨_, (hb.add (hu.pow (N + 1))).congr' (by simp) rfl⟩
  obtain ⟨b, hb⟩ := hsum (n + 2)
  have h := ((hr.pow (n + 1)).const_mul (-w / Real.pi)).mul hb
  refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' ?_ rfl⟩
  · simp only [kerT]; ring
  · have hg : conj ζ * w * ∑ k ∈ range (n + 2), uKer ζ w ^ (k + 1) = uKer ζ w ^ (n + 2) - 1 := by
      have : ∀ M : ℕ, conj ζ * w * ∑ k ∈ range M, uKer ζ w ^ (k + 1) = uKer ζ w ^ M - 1 := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [sum_range_succ, mul_add, ih]
          linear_combination uKer ζ w ^ M * conj_mul_uKer hζ hw
      exact this _
    simp only [kerB, kerE, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination (((n : ℂ) + 1) * (rho ζ : ℂ) ^ n / Real.pi) * hg

/-! ## Derivatives in the second variable -/

theorem hasWirtAt_kerD_snd {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) (N : ℕ) :
    ∃ a, HasWirtAt (fun w ↦ kerD N ζ w) a 0 w := by
  have hu := hasWirtAt_uKer_snd hζ hw
  induction N with
  | zero => exact ⟨0, (HasWirtAt.const 0 w).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [kerD])⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    have h := ha.add ((hu.pow (N + 1)).const_mul (conj ζ * (rho ζ : ℂ) ^ N / Real.pi))
    refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' rfl (by simp)⟩
    simp only [kerD, sum_range_succ]; ring

theorem hasWirtAt_kerT_snd {n : ℕ} {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ∃ a, HasWirtAt (fun w ↦ kerT n ζ w) a 0 w := by
  have hu := hasWirtAt_uKer_snd hζ hw
  have hsum : ∀ N : ℕ, ∃ a, HasWirtAt (fun w ↦ ∑ k ∈ range N, uKer ζ w ^ (k + 1)) a 0 w := by
    intro N
    induction N with
    | zero => exact ⟨0, by simpa using HasWirtAt.const 0 w⟩
    | succ N ih =>
      obtain ⟨a, ha⟩ := ih
      simp only [sum_range_succ _ N]
      exact ⟨_, (ha.add (hu.pow (N + 1))).congr' rfl (by simp)⟩
  obtain ⟨a, ha⟩ := hsum (n + 2)
  have h := ((HasWirtAt.of_hasDerivAt (hasDerivAt_id w)).const_mul
    (-((rho ζ : ℂ) ^ (n + 1) / Real.pi))).mul ha
  refine ⟨_, (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr' rfl (by simp)⟩
  simp only [kerT, id]

/-- `∂_w S` and `∂̄_w S`. -/
theorem hasWirtAt_kerS_snd {n : ℕ} {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    HasWirtAt (fun w ↦ kerS n ζ w) (kerD (n + 2) ζ w) (conj (kerD (n + 2) ζ w)) w := by
  have h1 := one_sub_conj_mul_ne_zero hζ hw
  have hu := hasWirtAt_uKer_snd hζ hw
  have hd := (HasWirtAt.const 1 w).sub
    ((HasWirtAt.of_hasDerivAt (hasDerivAt_id w)).const_mul (conj ζ))
  have hlog := (HasWirtAt.log_normSq hd h1).const_mul (-1)
  have hsum : ∀ N : ℕ, HasWirtAt (fun w ↦ ∑ k ∈ range N, (rho ζ : ℂ) ^ (k + 1) / (k + 1) *
        (uKer ζ w ^ (k + 1) + conj (uKer ζ w) ^ (k + 1) - 1))
      (∑ k ∈ range N, (rho ζ : ℂ) ^ (k + 1) * (conj ζ * uKer ζ w ^ (k + 2)))
      (∑ k ∈ range N, (rho ζ : ℂ) ^ (k + 1) * (ζ * conj (uKer ζ w) ^ (k + 2))) w := by
    intro N
    induction N with
    | zero => simpa using HasWirtAt.const 0 w
    | succ N ih =>
      have hk : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
      have h := (((hu.pow (N + 1)).add (hu.star.pow (N + 1))).sub
        (HasWirtAt.const 1 w)).const_mul ((rho ζ : ℂ) ^ (N + 1) / (N + 1))
      simp only [sum_range_succ _ N]
      refine ih.add (h.congr' ?_ ?_)
      all_goals
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_pow, map_zero,
          conj_conj]
        field_simp
        ring
  have h := (hlog.add (hsum (n + 1))).const_mul (Real.pi : ℂ)⁻¹
  have key : (Real.pi : ℂ)⁻¹ * ((-1 : ℂ) * ((1 - conj ζ * w)⁻¹ * (0 - conj ζ * 1) +
        conj ((1 - conj ζ * w)⁻¹ * (0 - conj ζ * 0))) +
      ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) * (conj ζ * uKer ζ w ^ (k + 2))) =
      kerD (n + 2) ζ w := by
    have e1 : ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) * (conj ζ * uKer ζ w ^ (k + 2)) =
        conj ζ * ∑ k ∈ range (n + 1), (rho ζ : ℂ) ^ (k + 1) * uKer ζ w ^ (k + 1 + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [kerD, sum_range_succ' _ (n + 1), e1]
    simp only [uKer, mul_zero, sub_zero, map_zero, add_zero, pow_zero, one_mul, zero_add, pow_one,
      mul_one]
    ring
  have hreal : ∀ x : ℂ, conj (kerS n ζ x) = kerS n ζ x := by
    intro x
    simp only [kerS, map_div₀, map_add, map_neg, conj_ofReal, map_sum]
    congr 2
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_div₀, map_pow, map_sub, map_add, conj_ofReal, map_natCast, map_one,
      conj_conj]
    ring
  have h' : HasWirtAt (fun w ↦ kerS n ζ w) (kerD (n + 2) ζ w) _ w :=
    (h.congr_of_eventuallyEq (.of_forall fun x ↦ by simp only [kerS, id]; ring)).congr' key rfl
  refine h'.congr' rfl ?_
  have h'' := h'.star
  simp only [hreal] at h''
  exact h'.dzbar_eq.symm.trans h''.dzbar_eq

/-! ## Smoothness and measurability -/

theorem contDiffOn_kerE (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerE n p.1 p.2) (disc ×ˢ disc) :=
  contDiffOn_const.mul ((contDiff_rho.contDiffOn).pow n)

theorem contDiffOn_kerB (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerB n p.1 p.2) (disc ×ˢ disc) :=
  (contDiffOn_const.mul ((contDiff_rho.contDiffOn).pow n)).mul (contDiffOn_uKer.pow (n + 2))

theorem contDiffOn_kerT (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerT n p.1 p.2) (disc ×ˢ disc) :=
  ((((contDiff_rho.contDiffOn).pow (n + 1)).div_const _).neg.mul contDiffOn_snd).mul
    (ContDiffOn.sum fun k _ ↦ contDiffOn_uKer.pow (k + 1))

theorem contDiffOn_kerD (N : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerD N p.1 p.2) (disc ×ˢ disc) :=
  ((contDiff_conj_fst.contDiffOn).mul (ContDiffOn.sum fun k _ ↦
    ((contDiff_rho.contDiffOn).pow k).mul (contDiffOn_uKer.pow (k + 1)))).div_const _

theorem contDiffOn_dzS (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ dzS n p.1 p.2) (disc ×ˢ disc) :=
  (contDiffOn_kerT n).star.neg.sub (contDiffOn_kerD (n + 1))

theorem contDiffOn_kerS (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerS n p.1 p.2) (disc ×ˢ disc) := by
  have hu := contDiffOn_uKer
  have hr := contDiff_rho.contDiffOn (s := disc ×ˢ disc)
  have hl : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ (Real.log (‖1 - conj p.1 * p.2‖ ^ 2) : ℂ))
      (disc ×ˢ disc) := ofRealCLM.contDiff.comp_contDiffOn
    ((contDiff_one_sub.norm_sq ℝ).contDiffOn.log fun p hp ↦ by
      simpa using one_sub_conj_mul_ne_zero hp.1 hp.2)
  exact (hl.neg.add (ContDiffOn.sum fun k _ ↦ ((hr.pow (k + 1)).div_const _).mul
    (((hu.pow (k + 1)).add (hu.star.pow (k + 1))).sub contDiffOn_const))).div_const _

theorem measurable_rhoC : Measurable fun ζ : ℂ ↦ (rho ζ : ℂ) :=
  (continuous_ofReal.comp continuous_rho).measurable

theorem measurable_uKer : Measurable fun p : ℂ × ℂ ↦ uKer p.1 p.2 :=
  ((continuous_const.sub ((continuous_conj.comp continuous_fst).mul
    continuous_snd)).measurable).inv

theorem measurable_kerE (n : ℕ) : Measurable (Function.uncurry (kerE n)) :=
  ((measurable_rhoC.comp measurable_fst).pow_const n).const_mul _

theorem measurable_kerB (n : ℕ) : Measurable (Function.uncurry (kerB n)) :=
  (((measurable_rhoC.comp measurable_fst).pow_const n).const_mul _).mul
    (measurable_uKer.pow_const _)

theorem measurable_kerT (n : ℕ) : Measurable (Function.uncurry (kerT n)) :=
  ((((measurable_rhoC.comp measurable_fst).pow_const _).div_const _).neg.mul measurable_snd).mul
    (Finset.measurable_sum _ fun _ _ ↦ measurable_uKer.pow_const _)

theorem measurable_kerSing (n : ℕ) : Measurable (Function.uncurry (kerSing n)) :=
  (((measurable_rhoC.comp measurable_fst).mul measurable_uKer).pow_const _).div
    ((measurable_snd.sub measurable_fst).const_mul _)

theorem measurable_kerM (n : ℕ) : Measurable (Function.uncurry (kerM n)) := by
  have hr : Measurable rho := continuous_rho.measurable
  have hu : Measurable fun p : ℂ × ℂ ↦ uKer p.1 p.2 := measurable_uKer
  refine continuous_ofReal.measurable.comp ?_
  unfold mR
  refine Measurable.div_const (Measurable.add (Real.measurable_log.comp (by fun_prop)) ?_) _
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (((hr.comp measurable_fst).pow_const _).div_const _).mul
    (((Complex.measurable_re.comp (hu.pow_const _)).const_mul _).sub_const _)

end Tesi.Growth.Sym
