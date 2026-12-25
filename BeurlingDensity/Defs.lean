/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for weighted `L^p` spaces of entire
functions*, J. Analyse Math. **75** (1998), 247–266 (MR1655834).

This file imports only `Mathlib` and contains every definition appearing in the statements of the
main theorems. It is copied verbatim into `BDChallenge.lean` (the self-contained file checked by
`lake comparator`), so it must remain free of project imports.

## Conventions

* `paperLap φ = (1 / 4) * Δ_std φ = ∂²φ / ∂z∂z̄`, matching §2 of the paper. With this
  normalisation `paperLap (α ‖z‖²) = α` and the critical density is `2 / π`.
* Mathlib has no Riesz-measure theory for subharmonic functions. A weight is therefore a pair
  `(φ, μ)` where `φ : ℂ → ℝ` is continuous and `μ : Measure ℂ` is a locally finite measure with
  `paperLap φ = μ` in the sense of distributions (`IsSubharmonicWeight`). The standing hypothesis
  (2.1) is `0 < m ≤ μ / vol ≤ M` (`IsBoundedLapWeight`).
* Sequences are modelled as subsets `Γ : Set ℂ` (the paper considers sequences of distinct points).
* Weighted norms, sums, counts and densities are `ℝ≥0∞`-valued so that divergent quantities take
  the value `∞` rather than a junk real value.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace BD

/-! ## Calculus and weak `∂̄` -/

/-- The Cauchy–Riemann operator `∂̄f = ½(∂f/∂x + i ∂f/∂y)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- The paper's Laplacian `Δ = ∂²/∂z∂z̄ = ¼(∂²/∂x² + ∂²/∂y²)` (§2, p. 248). -/
def paperLap (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / 4 : ℝ) * Laplacian.laplacian φ z

/-- `u` solves `∂̄u = g` on the open set `Ω` in the sense of distributions: `u, g` are locally
integrable on `Ω` and `∫ u ∂̄α = -∫ g α` for every smooth compactly supported `α` in `Ω`. -/
def IsWeakDbarSol (Ω : Set ℂ) (u g : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = -∫ z, g z * α z

/-! ## Subharmonic weights (§2, pp. 248–250) -/

/-- `φ` is a continuous subharmonic weight on `ℂ` whose distributional paper-Laplacian
`Δφ = ∂²φ/∂z∂z̄` equals the locally finite Borel measure `μ`. -/
structure IsSubharmonicWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  continuous : Continuous φ
  locallyFinite : IsLocallyFiniteMeasure μ
  laplacian_eq : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∫ z, φ z * paperLap χ z = ∫ z, χ z ∂μ

/-- Standing hypothesis (2.1) of the paper (p. 248): `φ` is subharmonic with distributional
paper-Laplacian `μ` satisfying `0 < m ≤ Δφ ≤ M`, i.e. `m · vol ≤ μ ≤ M · vol`. -/
structure IsBoundedLapWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (m M : ℝ) : Prop where
  subharmonic : IsSubharmonicWeight φ μ
  hm : 0 < m
  hmM : m ≤ M
  measure_ge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ μ E
  measure_le : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E

/-- More general weight class discussed in §2 (pp. 249–250): positive disc mass at some radius
`R > 0` and uniformly bounded local logarithmic potential. The pointwise `if ζ = z then ∞` avoids
the junk value `Real.log 0 = 0` and enforces `μ {z} = 0`. -/
structure IsGenSubharmonicWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  subharmonic : IsSubharmonicWeight φ μ
  pos_ball : ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ z : ℂ, ENNReal.ofReal c ≤ μ (ball z R)
  bdd_logPot : ∃ C : ℝ, ∀ z : ℂ,
    ∫⁻ ζ in ball z 1, (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ ≤
      ENNReal.ofReal C

/-! ## Weighted Fock spaces `𝓕^p_φ` and sequence spaces `ℓ^p_φ(Γ)` (§2, pp. 248–249) -/

/-- The norm `‖f‖_{φ,p}` of `𝓕^p_φ` (§2, p. 248), `1 ≤ p ≤ ∞`:
`‖f‖_{φ,p} = (∫_ℂ |f|^p e^{-pφ} dσ)^{1/p}` for `p < ∞` and `sup_z |f(z)| e^{-φ(z)}` for `p = ∞`. -/
def fockNorm (φ : ℂ → ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
  else eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume

/-- Membership in `𝓕^p_φ`: `f` is entire and `‖f‖_{φ,p} < ∞`. -/
def MemFock (φ : ℂ → ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ fockNorm φ p f < ∞

/-- The closed subspace `𝓕^{∞,0}_φ ⊆ 𝓕^∞_φ` of entire functions with `|f(z)| e^{-φ(z)} → 0`
as `|z| → ∞` (§3, p. 252). -/
def MemFockZero (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  MemFock φ ∞ f ∧ Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (cocompact ℂ) (𝓝 0)

/-- The sequence norm `‖a|Γ‖_{φ,p}` of `ℓ^p_φ(Γ)` (§2, pp. 248–249), `1 ≤ p ≤ ∞`. -/
def seqNorm (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) (a : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ γ ∈ Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))
  else (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal) ^ (1 / p.toReal)

/-- `Γ` is *sampling* for `𝓕^p_φ` (§2, p. 249): `‖f|Γ‖_{φ,p} ≃ ‖f‖_{φ,p}` for `f ∈ 𝓕^p_φ`.
For `p = ∞` the upper bound `‖f|Γ‖_{φ,∞} ≤ ‖f‖_{φ,∞}` is automatic. -/
def IsSampling (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, MemFock φ p f →
    (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f) ∧
      fockNorm φ p f ≤ C * seqNorm φ p Γ f

/-- `Γ` is *sampling* for `𝓕^{∞,0}_φ` (§4, p. 256). -/
def IsSamplingZero (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, MemFockZero φ f →
    fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f

/-- `Γ` is *interpolating* for `𝓕^p_φ` (§2, p. 249): every datum with `‖a|Γ‖_{φ,p} < ∞` is
the restriction to `Γ` of some `f ∈ 𝓕^p_φ`. -/
def IsInterpolating (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : Prop :=
  ∀ a : ℂ → ℂ, seqNorm φ p Γ a < ∞ → ∃ f : ℂ → ℂ, MemFock φ p f ∧ ∀ γ ∈ Γ, f γ = a γ

/-- The interpolation constant `M_Γ` of `Γ` in `𝓕^p_φ` (§3, p. 254). -/
def interpConst (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : ℝ≥0∞ :=
  sInf {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ p Γ a < ∞ →
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧
      fockNorm φ p f ≤ M * seqNorm φ p Γ a}

/-- `Γ` is a *linear interpolating sequence* for `𝓕^p_φ` with constant at most `C` (§6, p. 260):
there is a bounded linear operator `L : ℓ^p_φ(Γ) → 𝓕^p_φ` solving the interpolation problem. -/
def IsLinearInterpolatingWith (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∃ L : (ℂ → ℂ) → (ℂ → ℂ),
    (∀ a b, (∀ γ ∈ Γ, a γ = b γ) → L a = L b) ∧
    (∀ a b, seqNorm φ p Γ a < ∞ → seqNorm φ p Γ b < ∞ →
      ∀ z, L (a + b) z = L a z + L b z) ∧
    (∀ (c : ℂ) a, seqNorm φ p Γ a < ∞ → ∀ z, L (c • a) z = c * L a z) ∧
    (∀ a, seqNorm φ p Γ a < ∞ →
      MemFock φ p (L a) ∧ (∀ γ ∈ Γ, L a γ = a γ) ∧
        fockNorm φ p (L a) ≤ C * seqNorm φ p Γ a)

/-- `Γ` is a *set of uniqueness* for `𝓕^p_φ` (§4, p. 256). -/
def IsUniquenessSet (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ p f → (∀ γ ∈ Γ, f γ = 0) → f = 0

/-! ## Separation and Beurling-type densities (§2, p. 249) -/

/-- `Γ` is *uniformly separated*: `inf_{a ≠ b ∈ Γ} |a - b| > 0` (§2, p. 249). -/
def IsSeparated (Γ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b

/-- `Γ` is a finite union of uniformly separated sequences (§2, Theorem 1). -/
def IsFiniteUnionSeparated (Γ : Set ℂ) : Prop :=
  ∃ (n : ℕ) (Γs : Fin n → Set ℂ), (∀ i, IsSeparated (Γs i)) ∧ Γ = ⋃ i, Γs i

/-- The density quotient `n(z, r) / ∫_{D(z, r)} Δφ` (§2, p. 249). -/
def densityQuot (μ : Measure ℂ) (Γ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Γ ∩ ball z r).encard : ℝ≥0∞) / μ (ball z r)

/-- The *lower uniform density* `D⁻_φ(Γ) = liminf_{r → ∞} inf_{z ∈ ℂ} n(z, r) / μ(D(z, r))`
(§2, p. 249). -/
def lowerDensity (μ : Measure ℂ) (Γ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuot μ Γ r z) atTop

/-- The *upper uniform density* `D⁺_φ(Γ) = limsup_{r → ∞} sup_{z ∈ ℂ} n(z, r) / μ(D(z, r))`
(§2, p. 249). -/
def upperDensity (μ : Measure ℂ) (Γ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ Γ r z) atTop

/-- The critical density `2 / π` of Theorems 1 and 2 (p. 249). -/
def criticalDensity : ℝ≥0∞ :=
  ENNReal.ofReal (2 / Real.pi)

/-! ## Bergman kernel (§3, Theorem B, p. 251) -/

/-- `K : ℂ → ℂ → ℂ` is the Bergman (reproducing) kernel of `𝓕^2_φ` (§3, Theorem B). -/
def IsBergmanKernel (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) : Prop :=
  (∀ ζ : ℂ, MemFock φ 2 (fun z ↦ K z ζ)) ∧
  (∀ z ζ : ℂ, K z ζ = conj (K ζ z)) ∧
  (∀ f : ℂ → ℂ, MemFock φ 2 f → ∀ z : ℂ,
    f z = ∫ ζ, K z ζ * f ζ * (Real.exp (-2 * φ ζ) : ℂ))

/-! ## Translated weights and Beurling compactwise limits (§4, pp. 254–255) -/

/-- The kernel `log |1 - z/w| + Re(z/w + ½(z/w)²) · 1_{|w| ≥ 1}` of §§3–4 (pp. 251, 254). -/
def phiKernel (z w : ℂ) : ℝ :=
  Real.log ‖1 - z / w‖ + if 1 ≤ ‖w‖ then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0

/-- The translated Laplacian measure `μ_ζ = (w ↦ w - ζ)_* μ`, whose density (when `μ = Δφ dσ`)
is `w ↦ Δφ(w + ζ)` (correcting the sign slip on p. 254 so that `Γ - ζ` pairs with `φ_ζ`). -/
def translateMeasure (μ : Measure ℂ) (ζ : ℂ) : Measure ℂ :=
  Measure.map (fun w : ℂ ↦ w - ζ) μ

/-- The growth-normalized translated weight `φ_ζ` of §4 (p. 254, corrected sign):
`Δ φ_ζ(z) = Δφ(z + ζ)` and `|φ_ζ(z)| ≲ 1 + |z|² log⁺ |z|` uniformly in `ζ`. -/
def phiTrans (μ : Measure ℂ) (ζ : ℂ) (z : ℂ) : ℝ :=
  (2 / Real.pi) * ∫ w, phiKernel z w ∂(translateMeasure μ ζ)

/-- The Fréchet (Hausdorff) distance `[Q, R]` between two subsets of `ℂ` (§4, p. 255). -/
def frechetDist (Q R : Set ℂ) : ℝ≥0∞ :=
  max (⨆ z ∈ Q, infEDist z R) (⨆ z ∈ R, infEDist z Q)

/-- Beurling compactwise convergence `Q_j ⇀ Q` (§4, p. 255): for every compact `D ⊆ ℂ`,
`[(Q_j ∩ D) ∪ ∂D, (Q ∩ D) ∪ ∂D] → 0`. -/
def TendstoCompactwise (Qs : ℕ → Set ℂ) (Q : Set ℂ) : Prop :=
  ∀ D : Set ℂ, IsCompact D →
    Tendsto (fun j ↦ frechetDist ((Qs j ∩ D) ∪ frontier D) ((Q ∩ D) ∪ frontier D)) atTop (𝓝 0)

/-- The hull `W(Γ, φ)` of compactwise limits `(Λ, ψ)` of `(Γ - a_j, φ_{a_j})` (§4, p. 255).
The limit set `Λ` is required to be closed so that it is uniquely determined by compactwise
convergence. -/
def WeakLimitSet (μ : Measure ℂ) (Γ : Set ℂ) : Set (Set ℂ × (ℂ → ℝ)) :=
  {p | IsClosed p.1 ∧ ∃ a : ℕ → ℂ,
    TendstoCompactwise (fun j ↦ (· - a j) '' Γ) p.1 ∧
    TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) p.2 atTop}

end BD
