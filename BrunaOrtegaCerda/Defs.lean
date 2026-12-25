/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Bruna and J. Ortega-Cerdà, *On `L^p`-solutions of the Laplace equation and zeros of holomorphic
functions*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), 571–591.

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `BrOCChallenge.lean` (the self-contained file checked
by `comparator`), so it must stay free of project imports.

Conventions (see `blueprint/README.md` §2 and `blueprint/M00_Defs.md`):

* §§2–3 of the paper live in `ℝⁿ`; here `E` is any finite-dimensional real inner product space,
  `n = finrank ℝ E`, with its Lebesgue measure `volume`.  §§4–5 live in `ℂ` (`finrank ℝ ℂ = 2`).
* `Δ` is the *standard* Laplacian `∑ ∂²/∂xᵢ²` of Mathlib (`Δ log ‖z‖ = 2π δ₀` in the plane).
* `Δu = μ` is meant in the sense of distributions (`IsWeakLaplacian`).  Since `μ ≥ 0`, such a `u`
  agrees a.e. with a subharmonic function; `L^p` only sees `u` up to null sets.
* Nonnegative quantities (maximal functions, potentials, counts) are `ℝ≥0∞`-valued; for such an
  `f`, "`f ∈ L^p(Ω)`" is written `∫⁻ x in Ω, f x ^ p < ∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Complex
open scoped ENNReal NNReal Topology Laplacian

namespace BrOC

/-! ## §§2–3: general dimension -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A test function on `Ω`: smooth, compactly supported, with support inside `Ω`. -/
def IsTestFunction (Ω : Set E) (Φ : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Ω

/-- `Δu = μ` on `Ω` in the sense of distributions: `u` is locally integrable on `Ω` and
`∫ u ΔΦ = ∫ Φ dμ` for every test function `Φ` on `Ω`.

The pairing `∫ Φ dμ` is a Bochner integral (`0` when `Φ` is not `μ`-integrable), so the notion is
meaningful only for `μ` finite on the compact subsets of `Ω`: statements pair it with the
hypothesis `∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (see `blueprint/README.md` §2.4). -/
def IsWeakLaplacian (Ω : Set E) (u : E → ℝ) (μ : Measure E) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∫ x, u x * Δ Φ x = ∫ x, Φ x ∂μ

/-- The distance `δ(x)` from `x` to the boundary of `Ω` (for `x ∈ Ω`): `dist(x, Ωᶜ)`. -/
def bdist (Ω : Set E) (x : E) : ℝ :=
  infDist x Ωᶜ

/-- A bounded domain with `C²` boundary, given by a `C²` defining function `ρ`:
`Ω = {ρ < 0}` and `∇ρ ≠ 0` on `{ρ = 0}`.  Every bounded `C^∞` domain is of this form. -/
def IsC2Domain (Ω : Set E) : Prop :=
  Bornology.IsBounded Ω ∧
    ∃ ρ : E → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- The Riesz potential of order `α` of `μ` (§2): `T_α μ(x) = ∫ |x − y|^{α−n} dμ(y)`. -/
def rieszPotential (α : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, edist x y ^ (α - finrank ℝ E) ∂μ

/-- The fractional maximal function of order `α` of `μ` (§2), without the dimensional constant:
`μ*_α(x) = sup_{t > 0} t^{α−n} μ(B(x, t))`. -/
def fracMaximal (α : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E)

/-- The local fractional maximal function of §3.1:
`μ*_λ(x) = sup_{0 < r ≤ λ δ(x)} μ(B(x, r)) / r^{n−2}`. -/
def localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : r ∈ Ioc 0 (lam * bdist Ω x)),
    μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))

/-- The local Newtonian potential of §3.1:
`T_λ μ(x) = ∫_{B(x, λδ(x))} |x − y|^{2−n} dμ(y)` (for `n = 2` this is `μ(B(x, λδ(x)))`). -/
def localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in ball x (lam * bdist Ω x), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ

/-- `ν` is a Carleson measure on `Ω` (§3.6): `ν(B(ξ, r) ∩ Ω) ≤ C r^{n−1}` for `ξ ∈ ∂Ω`, `r > 0`. -/
def IsCarlesonOn (Ω : Set E) (ν : Measure E) : Prop :=
  ∃ C : ℝ, ∀ ξ ∈ frontier Ω, ∀ r : ℝ, 0 < r →
    ν (ball ξ r ∩ Ω) ≤ ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - 1))

end General

/-! ## §§4–5: the unit disc -/

/-- The unit disc `𝔻 = {|z| < 1}` of `ℂ`. -/
abbrev disc : Set ℂ := ball (0 : ℂ) 1

/-- The kernel `K(z, ζ)` of (4), with the normalisation that matches the standard Laplacian:
`K(z, ζ) = (1/4π) {log |(ζ − z)/(1 − ζ̄z)|² + (1 − |ζ|²)(1 − |z|²)/|1 − ζ̄z|²
  + |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²}`.
(The paper prints `1/2π`; with the standard Laplacian that is twice the solution operator, see
`NOTEBOOK.md`.)  It is `Δ_z` of the biharmonic Green function of Lemma 4.3. -/
def discKernel (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (Real.log (‖ζ - z‖ ^ 2 / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2) +
      (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 +
      ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖) ^ 2)

/-- The solution operator `𝕂[μ](z) = ∫_𝔻 K(z, ζ) dμ(ζ)` of §4.1. -/
def discSolution (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ ζ in disc, discKernel z ζ ∂μ

/-- The kernel of the harmonic Bergman projection `ℙ` of §4.1:
`1/(1 − ζ̄z)² + 1/(1 − ζz̄)² − 1 = 2 Re (1 − ζ̄z)⁻² − 1`. -/
def harmonicBergmanKernel (z ζ : ℂ) : ℝ :=
  2 * ((1 - (starRingEnd ℂ) ζ * z)⁻¹ ^ 2).re - 1

/-- The harmonic Bergman projection `ℙ v(z) = (1/π) ∫_𝔻 v(ζ) (…) dA(ζ)` of §4.1. -/
def harmonicProj (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ ζ in disc, v ζ * harmonicBergmanKernel z ζ

/-- The Berezin symbol of the Toeplitz operator `T_ν` (§4.3), with the typo `ζ` of the paper read
as `z`: `ν̃(z) = ∫_𝔻 (1 − |z|²)² / |1 − z w̄|⁴ dν(w)`. -/
def berezin (ν : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w in disc, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (starRingEnd ℂ) w‖ ^ 4) ∂ν

/-- The argument of `z` taken in `(0, 2π]`. -/
def arg02pi (z : ℂ) : ℝ :=
  toIocMod Real.two_pi_pos 0 (arg z)

/-- The dyadic region `T_{kj}` of §4.4 (`k ≥ 0`, `1 ≤ j ≤ 2^k`):
`{re^{iθ} : 1 − 2^{−k} < r ≤ 1 − 2^{−k−1}, (j − 1) 2^{1−k} π < θ ≤ j 2^{1−k} π}`. -/
def dyadicRegion (k j : ℕ) : Set ℂ :=
  {z | 1 - (2 : ℝ)⁻¹ ^ k < ‖z‖ ∧ ‖z‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1) ∧
    ((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi < arg02pi z ∧
    arg02pi z ≤ (j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi}

/-- The dyadic annulus `{1 − 2^{−k} < |z| ≤ 1 − 2^{−k−1}}` of §5.1. -/
def dyadicAnnulus (k : ℕ) : Set ℂ :=
  {z | 1 - (2 : ℝ)⁻¹ ^ k < ‖z‖ ∧ ‖z‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1)}

/-- `𝒜_p(𝔻)`: holomorphic `f` on `𝔻`, not identically zero, with `log |f| ∈ L^p(𝔻)`. -/
def MemA (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
    MemLp (fun z ↦ Real.log ‖f z‖) (ENNReal.ofReal p) (volume.restrict disc)

/-- The Beller class `ℬ_p(𝔻)`: holomorphic `f` on `𝔻`, not identically zero, with
`log⁺ |f| ∈ L^p(𝔻)`. -/
def MemB (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
    MemLp (fun z ↦ Real.posLog ‖f z‖) (ENNReal.ofReal p) (volume.restrict disc)

/-- The class `𝒲_p(𝔻)`: holomorphic `f` on `𝔻`, not identically zero, with
`∫₀¹ (∫₀^{2π} log⁺ |f(re^{it})| dt)^p dr < ∞`. -/
def MemW (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
    ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p < ∞

/-- `a = (a_i)_{i ∈ ι}` is the zero sequence of `f` in `𝔻`, counting multiplicities: `f` is
holomorphic on `𝔻` and not identically zero, every `a_i ∈ 𝔻`, and the order of vanishing of `f`
at each `z ∈ 𝔻` is the number of indices `i` with `a_i = z`. -/
def IsZeroSeqOf {ι : Type*} (f : ℂ → ℂ) (a : ι → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧ (∀ i, a i ∈ disc) ∧
    ∀ z ∈ disc, analyticOrderAt f z = {i | a i = z}.encard

/-- `n_{kj}`: the number of points of the sequence `a` in the dyadic region `T_{kj}`. -/
def dyadicCount {ι : Type*} (a : ι → ℂ) (k j : ℕ) : ℝ≥0∞ :=
  ({i | a i ∈ dyadicRegion k j}.encard : ℝ≥0∞)

/-- `N_k`: the number of points of the sequence `a` in the dyadic annulus of index `k`. -/
def annulusCount {ι : Type*} (a : ι → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ({i | a i ∈ dyadicAnnulus k}.encard : ℝ≥0∞)

/-- Condition (6): `∑_k 2^{−2k} ∑_{j=1}^{2^k} n_{kj}^p < ∞`. -/
def DyadicCondition {ι : Type*} (p : ℝ) (a : ι → ℂ) : Prop :=
  ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
    ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p < ∞

/-- Condition (7): `∑_k 2^{−(p+1)k} N_k^p < ∞`. -/
def RadialCondition {ι : Type*} (p : ℝ) (a : ι → ℂ) : Prop :=
  ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * annulusCount a k ^ p < ∞

end BrOC
