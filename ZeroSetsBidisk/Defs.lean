/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Ortega-Cerdà, *Zero sets of holomorphic functions in the bidisk*, Ark. Mat. **36** (1998),
103–117 (MR1611181).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems. It is copied verbatim into `ZBChallenge.lean`, so it must stay free of project
imports.

## Conventions

* `ℂ²` is `ℂ × ℂ`, with Lebesgue measure `volume`; the coordinate `z₁` has index `0 : Fin 2` and
  `z₂` has index `1 : Fin 2`.
* A `(1,1)`-current `Θ = i ∑ θ_jk dz_j ∧ dz̄_k` is given by its coefficients `θ_jk`, linear
  functionals on the complex test functions of the bidisc. No continuity is required: it follows
  from positivity.
* `i ∂∂̄u = Θ` means `θ_jk = ∂_j ∂̄_k u` in the sense of distributions, with
  `∂ = (∂ₓ - i ∂ᵧ) / 2` and `∂̄ = (∂ₓ + i ∂ᵧ) / 2`.
* The positive measure `θ₁₁(·, z₂)` of the paper exists for almost every `z₂` only. It is a kernel
  `κ₁` that disintegrates `θ₁₁` with respect to Lebesgue measure in `z₂` (`ZB.IsSlicing`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set TopologicalSpace ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate ComplexOrder Distributions

namespace ZB

/-! ## The bidisc and the pseudohyperbolic discs -/

/-- The unit disc `D` of `ℂ`. -/
def disc : Set ℂ := ball 0 1

/-- The bidisc `D² = {z ∈ ℂ² : |z₁| < 1, |z₂| < 1}`, as an open set. -/
def bidisc : Opens (ℂ × ℂ) := ⟨disc ×ˢ disc, isOpen_ball.prod isOpen_ball⟩

/-- The small disc `D_z = {ζ ∈ D : |ζ - z| / |1 - ζ̄ z| < ε}` of the paper (p. 104). -/
def pdisc (ε : ℝ) (z : ℂ) : Set ℂ := {ζ ∈ disc | ‖ζ - z‖ / ‖1 - conj ζ * z‖ < ε}

/-- `ρ(ζ) = 1 - |ζ|²`. -/
def rho (ζ : ℂ) : ℝ := 1 - ‖ζ‖ ^ 2

/-! ## Wirtinger derivatives -/

/-- The direction of the coordinate `z_j` in `ℂ²`. -/
def dir (j : Fin 2) : ℂ × ℂ := if j = 0 then (1, 0) else (0, 1)

/-- The derivative `∂_j φ = (∂φ/∂x_j - i ∂φ/∂y_j) / 2`. -/
def dz (j : Fin 2) (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (fderiv ℝ φ z (dir j) - Complex.I * fderiv ℝ φ z (Complex.I • dir j)) / 2

/-- The derivative `∂̄_j φ = (∂φ/∂x_j + i ∂φ/∂y_j) / 2`. -/
def dzbar (j : Fin 2) (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (fderiv ℝ φ z (dir j) + Complex.I * fderiv ℝ φ z (Complex.I • dir j)) / 2

/-- `∂_j φ` as a test function of the bidisc. -/
def testDz (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) : 𝓓(bidisc, ℂ) where
  toFun := dz j φ
  contDiff' := by
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ φ) := φ.contDiff.fderiv_right (by simp)
    exact ((h.clm_apply contDiff_const).sub
      (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2
  hasCompactSupport' := (φ.hasCompactSupport.fderiv ℝ).mono fun z hz h ↦ hz (by simp [dz, h])
  tsupport_subset' := by
    have h : Function.support (dz j φ) ⊆ Function.support (fderiv ℝ φ) :=
      fun z hz h ↦ hz (by simp [dz, h])
    exact (closure_mono h).trans ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset)

/-- `∂̄_j φ` as a test function of the bidisc. -/
def testDzbar (j : Fin 2) (φ : 𝓓(bidisc, ℂ)) : 𝓓(bidisc, ℂ) where
  toFun := dzbar j φ
  contDiff' := by
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ φ) := φ.contDiff.fderiv_right (by simp)
    exact ((h.clm_apply contDiff_const).add
      (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2
  hasCompactSupport' := (φ.hasCompactSupport.fderiv ℝ).mono fun z hz h ↦ hz (by simp [dzbar, h])
  tsupport_subset' := by
    have h : Function.support (dzbar j φ) ⊆ Function.support (fderiv ℝ φ) :=
      fun z hz h ↦ hz (by simp [dzbar, h])
    exact (closure_mono h).trans ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset)

/-! ## Closed positive currents of bidegree `(1,1)` -/

/-- A closed positive `(1,1)`-current `Θ = i ∑ θ_jk dz_j ∧ dz̄_k` on the bidisc. -/
structure ClosedPositiveCurrent where
  /-- The coefficients `θ_jk`, as linear functionals on test functions. -/
  coeff : Fin 2 → Fin 2 → 𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ
  /-- Positivity: `∑ ξ_j ξ̄_k θ_jk` is a positive distribution for every `ξ ∈ ℂ²`. -/
  nonneg : ∀ φ : 𝓓(bidisc, ℂ), (∀ z, 0 ≤ φ z) → ∀ ξ : Fin 2 → ℂ,
    0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * coeff j k φ
  /-- `∂Θ = 0`: `∂_l θ_jk = ∂_j θ_lk`. -/
  closed_dz : ∀ (j k l : Fin 2) (φ : 𝓓(bidisc, ℂ)),
    coeff j k (testDz l φ) = coeff l k (testDz j φ)
  /-- `∂̄Θ = 0`: `∂̄_l θ_jk = ∂̄_k θ_jl`. -/
  closed_dzbar : ∀ (j k l : Fin 2) (φ : 𝓓(bidisc, ℂ)),
    coeff j k (testDzbar l φ) = coeff j l (testDzbar k φ)

/-- `Θ = i ∑ H_jk dz_j ∧ dz̄_k σ`, with `H` positive semidefinite and bounded by `1`, and `σ` a
locally finite measure on the bidisc. -/
structure IsDensity (Θ : ClosedPositiveCurrent) (σ : Measure (ℂ × ℂ))
    (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) : Prop where
  /-- `σ` lives on the bidisc. -/
  measure_compl : σ (bidisc : Set (ℂ × ℂ))ᶜ = 0
  /-- `σ` is locally finite on the bidisc. -/
  lt_top : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ⊤
  /-- The entries are measurable. -/
  measurable : ∀ j k, Measurable (H j k)
  /-- `H` is Hermitian. -/
  conj_symm : ∀ j k z, conj (H j k z) = H k j z
  /-- The diagonal entries are nonnegative. -/
  diag_nonneg : ∀ j z, 0 ≤ H j j z
  /-- The entries are bounded by `1`. -/
  norm_le_one : ∀ j k z, ‖H j k z‖ ≤ 1
  /-- `|H₀₁|² ≤ H₀₀ H₁₁`. -/
  norm_sq_le : ∀ z, ‖H 0 1 z‖ ^ 2 ≤ ‖H 0 0 z‖ * ‖H 1 1 z‖
  /-- `θ_jk = H_jk σ`. -/
  coeff_eq : ∀ j k (φ : 𝓓(bidisc, ℂ)), Θ.coeff j k φ = ∫ z, φ z * H j k z ∂σ

/-- `u` is a solution of the equation `i ∂∂̄u = Θ` on the bidisc, in the sense of distributions. -/
structure IsSolution (Θ : ClosedPositiveCurrent) (u : ℂ × ℂ → ℝ) : Prop where
  /-- `u` is locally integrable on the bidisc. -/
  locallyIntegrableOn : LocallyIntegrableOn u bidisc
  /-- `θ_jk = ∂_j ∂̄_k u` as distributions. -/
  coeff_eq : ∀ (j k : Fin 2) (φ : 𝓓(bidisc, ℂ)),
    Θ.coeff j k φ = ∫ z in (bidisc : Set (ℂ × ℂ)), (u z : ℂ) * dz j (dzbar k φ) z

/-- A measurable family `w ↦ κ w` of measures on the disc, finite on compact subsets of the disc,
such that `∫_K κ w (K) dm(w) < ∞` for every compact `K ⊆ D`. -/
structure IsSliceKernel (κ : Kernel ℂ ℂ) : Prop where
  /-- The measures live on the disc. -/
  measure_compl : ∀ w, κ w discᶜ = 0
  /-- The measures are locally finite on the disc. -/
  lt_top : ∀ w, ∀ K ⊆ disc, IsCompact K → κ w K < ∞
  /-- Local integrability in the parameter. -/
  lintegral_lt_top : ∀ K ⊆ disc, IsCompact K → ∫⁻ w in K, κ w K < ∞

/-- The slices of `θ₁₁` and `θ₂₂`: `κ₁ z₂` is the measure `θ₁₁(·, z₂)` and `κ₂ z₁` is the measure
`θ₂₂(z₁, ·)`. -/
structure IsSlicing (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ) : Prop where
  /-- `κ₁` is a slice kernel. -/
  left : IsSliceKernel κ₁
  /-- `κ₂` is a slice kernel. -/
  right : IsSliceKernel κ₂
  /-- `θ₁₁ = ∫ θ₁₁(·, z₂) dm(z₂)`. -/
  coeff_left : ∀ φ : 𝓓(bidisc, ℂ),
    Θ.coeff 0 0 φ = ∫ z₂ in disc, ∫ ζ, φ (ζ, z₂) ∂(κ₁ z₂)
  /-- `θ₂₂ = ∫ θ₂₂(z₁, ·) dm(z₁)`. -/
  coeff_right : ∀ φ : 𝓓(bidisc, ℂ),
    Θ.coeff 1 1 φ = ∫ z₁ in disc, ∫ ζ, φ (z₁, ζ) ∂(κ₂ z₁)

/-- The function (1) of the paper, `f(z₁, z₂) = θ₁₁(D_{z₁}, z₂) + θ₂₂(z₁, D_{z₂})`. -/
def sliceMass (κ₁ κ₂ : Kernel ℂ ℂ) (ε : ℝ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  κ₁ z.2 (pdisc ε z.1) + κ₂ z.1 (pdisc ε z.2)

/-! ## Zero varieties -/

/-- The number of zeros of `g` in `S`, counted with multiplicity. -/
def zeroCount (g : ℂ → ℂ) (S : Set ℂ) : ℝ≥0∞ := ∑' a : S, (analyticOrderAt g a : ℝ≥0∞)

/-- The number `n_V(z)` of points in which the zero variety `V` of `h` meets the cross
`C_z = {ζ₁ = z₁, ζ₂ ∈ D_{z₂}} ∪ {ζ₂ = z₂, ζ₁ ∈ D_{z₁}}`, counted with multiplicity (p. 105). The
centre `z` is counted on both arms, as in the function (1); this matters only for `z ∈ V`, a null
set. -/
def crossCount (h : ℂ × ℂ → ℂ) (ε : ℝ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  zeroCount (fun ζ ↦ h (z.1, ζ)) (pdisc ε z.2) + zeroCount (fun ζ ↦ h (ζ, z.2)) (pdisc ε z.1)

/-- `f` and `h` are holomorphic in the bidisc and have the same zero variety, with multiplicities:
`f = g h` with `g` holomorphic without zeros. -/
def SameZeros (f h : ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f bidisc ∧ DifferentiableOn ℂ h bidisc ∧
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g bidisc ∧ ∀ z ∈ bidisc, g z ≠ 0 ∧ f z = g z * h z

end ZB
