/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.ZeroVarieties
public import ZeroSetsBidisk.PaperLemmas
public import ZeroSetsBidisk.PaperLemmas.Lemma28
public import CharpentierOrtegaCerda.Theorem1
public import CharpentierOrtegaCerda.SectionIII
public import CharpentierOrtegaCerda.Examples

/-!
# Chapter 2 of the thesis: zeros of holomorphic functions in the bidisc

Restatements, with the numbers of the thesis, of the results of chapter 2 that are proved in the
libraries `ZeroSetsBidisk` (§1: zeros with `log |f| ∈ L^p(𝔻²)`) and `CharpentierOrtegaCerda`
(§2: zeros of `H^∞(𝔻²)`).

A closed positive `(1,1)`-current `Θ` of the bidisc is `ZB.ClosedPositiveCurrent`, `i∂∂̄u = Θ`
is `ZB.IsSolution` (in the sense of distributions), and the slices `θ₁₁(·, z₂)`, `θ₂₂(z₁, ·)` are
kernels `κ₁`, `κ₂` with `ZB.IsSlicing Θ κ₁ κ₂` (they exist, `theorem1_1_slices`).  A divisor of
the bidisc is given by a holomorphic function `h`.

## Implementation notes

* CORRECTION (Lemma 1.7): it needs `p > 1`.  The exponent `|D_z²|` in the hypothesis is a misprint
  for `|D_z|`.
* CORRECTION (finite-area example, §2): the function `f(z, z)` of the thesis may vanish
  identically, and there are bounded `f ≢ 0` vanishing on such a set `E`.  True statement: no
  bounded holomorphic function has zero set exactly `E`.
* Theorem 2.8 is here only for `u = log |g|` with `g` zero-free in the annulus (`theorem2_8_log`);
  the statement of the thesis, for every subharmonic `u`, is `theorem2_8` in
  `Complements/Gauss.lean`.
* The example of a variety of infinite area (§2) is in `Complements/InfiniteArea.lean`.
-/

open MeasureTheory Metric Set Filter Complex ProbabilityTheory
open scoped ENNReal NNReal Topology ComplexConjugate

@[expose] public noncomputable section

namespace Tesi.Chapter2

/-! ## §1. Zeros of functions with `log |f| ∈ L^p(𝔻²)` -/

/-- **Theorem 1.1**, the slices: every closed positive `(1,1)`-current of the bidisc has slices
`θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)`, so that the condition of Theorem 1.1 makes sense. -/
theorem theorem1_1_slices (Θ : ZB.ClosedPositiveCurrent) :
    ∃ κ₁ κ₂ : Kernel ℂ ℂ, ZB.IsSlicing Θ κ₁ κ₂ :=
  ZB.exists_isSlicing Θ

/-- **Theorem 1.1.** For `1 ≤ p < ∞`, the equation `i∂∂̄u = Θ` has a solution `u ∈ L^p(𝔻²)` iff
`θ₁₁(D_{z₁}, z₂) + θ₂₂(z₁, D_{z₂})` (`ZB.sliceMass`) is in `L^p(𝔻²)`; here `0 < ε < 1` is the
radius of the discs. -/
theorem theorem1_1 {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ u : ℂ × ℂ → ℝ, ZB.IsSolution Θ u ∧
        MemLp u (ENNReal.ofReal p) (volume.restrict ZB.bidisc)) ↔
      ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ZB.sliceMass κ₁ κ₂ ε z ^ p < ∞ :=
  ZB.theorem21 hκ hp hε0 hε1

/-- **Corollary 1.2.** The variety `V` of `h` is the variety of some `f` with `log |f| ∈ L^p(𝔻²)`
iff `n(z) ∈ L^p(𝔻²)`, where `n(z)` (`ZB.crossCount h ε z`) counts, with multiplicity, the points
of `V` on the cross `C_z`.  (The centre `z` is counted on both arms; this matters only for
`z ∈ V`, a null set.) -/
theorem corollary1_2 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h ZB.bidisc)
    (h0 : ∃ z ∈ ZB.bidisc, h z ≠ 0) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ f : ℂ × ℂ → ℂ, ZB.SameZeros f h ∧
        MemLp (fun z ↦ Real.log ‖f z‖) (ENNReal.ofReal p) (volume.restrict ZB.bidisc)) ↔
      ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ZB.crossCount h ε z ^ p < ∞ :=
  ZB.corollary23 hh h0 hp hε0 hε1

/-- **Theorem 1.3.** (Charpentier) `i∂∂̄u = Θ` has a solution `u ∈ L¹(𝔻²)` iff
`∫ (1 - |z₁|²)² θ₁₁ + (1 - |z₂|²)² θ₂₂ < ∞`. -/
theorem theorem1_3 {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    (∃ u : ℂ × ℂ → ℝ, ZB.IsSolution Θ u ∧ IntegrableOn u ZB.bidisc) ↔
      (∫⁻ z₂ in ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₁ z₂)) +
        ∫⁻ z₁ in ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₂ z₁) < ∞ :=
  ZB.theorem24 hκ

/-- **Theorem 1.3**, remark: for `p = 1` the condition of Theorem 1.1 is equivalent to the
weighted Blaschke condition. -/
theorem theorem1_3_remark {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ZB.sliceMass κ₁ κ₂ ε z < ∞ ↔
      (∫⁻ z₂ in ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₁ z₂)) +
        ∫⁻ z₁ in ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₂ z₁) < ∞ :=
  ZB.blaschke_iff_condition_one hκ hε0 hε1

/-- **Proposition 1.5.** Let `κ_ε(z) = θ₁₁(D_{z₁}(ε), z₂)`.  For `1 ≤ p < ∞` and `0 < δ < ε < 1`,
`κ_δ ∈ L^p(𝔻²)` iff `κ_ε ∈ L^p(𝔻²)`.  Stated for any family of slices `κ`; apply it to `κ₁`. -/
theorem proposition1_5 {κ : Kernel ℂ ℂ} (hκ : ZB.IsSliceKernel κ) {p : ℝ} (hp : 1 ≤ p)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1) :
    ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), κ z.2 (ZB.pdisc δ z.1) ^ p < ∞ ↔
      ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), κ z.2 (ZB.pdisc ε z.1) ^ p < ∞ :=
  ZB.proposition22 hκ hp hδ hδε hε

/-- **Proposition 1.6.** The condition of Theorem 1.1 implies that
`[(1 - |ζ₁|²)² θ₁₁ + (1 - |ζ₂|²)² θ₂₂](D_z) / |D_z|` and
`[(1 - |ζ₁|²)(1 - |ζ₂|²) |θ₁₂|](D_z) / |D_z|` are in `L^p(𝔻²)`, `D_z = D_{z₁} × D_{z₂}`.  Here
`θ_jk = H_jk σ`. -/
theorem proposition1_6 {Θ : ZB.ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
    {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : ZB.IsSlicing Θ κ₁ κ₂)
    (hH : ZB.IsDensity Θ σ H) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ZB.sliceMass κ₁ κ₂ ε z ^ p < ∞) :
    ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in ZB.pdisc ε z.1 ×ˢ ZB.pdisc ε z.2,
        (ENNReal.ofReal (ZB.rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ +
          ENNReal.ofReal (ZB.rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ) ∂σ) /
        volume (ZB.pdisc ε z.1 ×ˢ ZB.pdisc ε z.2)) ^ p < ∞ ∧
      ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in ZB.pdisc ε z.1 ×ˢ ZB.pdisc ε z.2,
        ENNReal.ofReal (ZB.rho ζ.1 * ZB.rho ζ.2) * ‖H 0 1 ζ‖ₑ ∂σ) /
          volume (ZB.pdisc ε z.1 ×ˢ ZB.pdisc ε z.2)) ^ p < ∞ :=
  ZB.lemma27 hκ hH hp hε0 hε1 hf

/-- **Lemma 1.7.** Let `1 < p < ∞` and `μ ≥ 0` on the bidisc with `μ(D_z)/|D_z| ∈ L^p(𝔻²)`.  Then
`∫ (1 + log |(1 - ζ̄₂z₂)/(ζ₂ - z₂)|²) / (|1 - ζ̄₁z₁|² |1 - ζ̄₂z₂|²) dμ(ζ)` is in `L^p(𝔻²)`. -/
theorem lemma1_7 {μ : Measure (ℂ × ℂ)} {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ : ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), (μ (ZB.pdisc ε z.1 ×ˢ ZB.pdisc ε z.2) /
      volume (ZB.pdisc ε z.1 ×ˢ ZB.pdisc ε z.2)) ^ p < ∞) :
    ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), (∫⁻ ζ in (ZB.bidisc : Set (ℂ × ℂ)),
      ENNReal.ofReal ((1 + Real.log (‖1 - conj ζ.2 * z.2‖ ^ 2 / ‖ζ.2 - z.2‖ ^ 2)) /
        (‖1 - conj ζ.1 * z.1‖ ^ 2 * ‖1 - conj ζ.2 * z.2‖ ^ 2)) ∂μ) ^ p < ∞ :=
  ZB.lemma28 hp hε0 hε1 hμ

/-! ## §2. Zeros of `H^∞(𝔻²)` -/

/-- **Theorem 2.1.** Let `η₁, η₂ : [0,1) → [0,1)` be continuous with `η_i(t) → 1`, and suppose the
divisor of `h` does not meet the tori `|z₁| = η₁(t)`, `|z₂| = η₂(t)`.  Then it is the divisor of a
bounded holomorphic function on `𝔻²`. -/
theorem theorem2_1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
      COC.SameDivisorOn f h (ball 0 1) :=
  COC.theorem1 hh hη hE

/-- **Theorem 2.1**, remark: Rudin varieties (no zeros near the torus) satisfy the hypothesis; the
divisor is defined by a bounded function which is moreover bounded below near the torus. -/
theorem theorem2_1_rudin {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : r < 1) (hne : ∀ z ∈ COC.corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
      COC.SameDivisorOn f h (ball 0 1) ∧ ∃ r' < 1, ∃ c > 0, ∀ z ∈ COC.corner r', c ≤ ‖f z‖ :=
  COC.rudin hh hr hne

/-- **Theorem 2.1**, remark: the varieties of Zarantonello and Chee, `|z₂| ≤ η(|z₁|)` in
`{|z₁| ≥ r, |z₂| ≥ r}`, satisfy the hypothesis. -/
theorem theorem2_1_chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1))
    (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
      COC.SameDivisorOn f h (ball 0 1) :=
  COC.chee hh hr0 hr hηc hηm hE

/-- **§2, example of finite area** (corrected). Let `a_i ∈ 𝔻` be distinct with
`∑ (1 - |a_i|) = ∞`.  No bounded holomorphic function on `𝔻²` has zero set
`E = ⋃_i {z₁ + z₂ = 2a_i}`.  (The thesis says that no bounded function vanishes on `E`; see
`example_finiteArea_vanishing`.) -/
theorem example_finiteArea {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} =
        ⋃ i, {z ∈ ball (0 : ℂ × ℂ) 1 | z.1 + z.2 = 2 * a i} :=
  COC.finiteArea_example ha hinj hdiv

/-- **§2, example of finite area**, the area: the line `z₁ + z₂ = 2a` meets `𝔻²` in a set whose
area is twice the area of the lens `𝔻 ∩ D(2a, 1)`, which is comparable to `(1 - |a|)^{3/2}`. -/
theorem example_finiteArea_area {a : ℂ} (ha : ‖a‖ < 1) :
    Real.sqrt 3 * (1 - ‖a‖) ^ (3 / 2 : ℝ) ≤ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) ∧
      volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) ≤ 8 * (1 - ‖a‖) ^ (3 / 2 : ℝ) :=
  ⟨COC.le_volume_ball_inter_ball ha, COC.volume_ball_inter_ball_le ha⟩

/-- **§2, example of finite area**, why the statement of the thesis must be corrected: for
`f ∈ L²(𝔻) ∩ H(𝔻)`, the function `F = f((z₁ + z₂)/2) (z₁ - z₂)²` is bounded on `𝔻²` and vanishes
on the line `z₁ + z₂ = 2a` for every zero `a` of `f`. -/
theorem example_finiteArea_vanishing {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2)) :
    (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2‖ ≤ 16 * L) ∧
      ∀ a : ℂ, f a = 0 → ∀ z : ℂ × ℂ, z.1 + z.2 = 2 * a →
        f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2 = 0 :=
  COC.finiteArea_vanishing hf hL0 hL

/-- **§2, Amar's example**, the divisor `X = Z(g)`, `g = f((z₁ + z₂²)/2)`: if `f ≢ 0` vanishes at
distinct points `a_i ∈ 𝔻` with `∑ (1 - |a_i|) = ∞`, no bounded holomorphic `h` on `𝔻²` has
`Z(h) = Z(g)`.  (The existence of such an `f` in `L²(𝔻)` is classical and is a hypothesis, as in
the thesis.) -/
theorem example_amar_not_zeroSet {f : ℂ → ℂ} (hf0 : ∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) {a : ℕ → ℂ}
    (hinj : Function.Injective a) (haD : ∀ i, a i ∈ ball (0 : ℂ) 1) (ha0 : ∀ i, f (a i) = 0)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ h : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn h (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} =
        {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0} :=
  COC.amar_not_zeroSet hf0 hinj haD ha0 hdiv

/-- **§2, Amar's example**, the function `k = g (z₂² - z₁)²`: for `f ∈ L²(𝔻) ∩ H(𝔻)`, `k` is a
bounded holomorphic function on `𝔻²` with `|k| ≤ 16 ‖f‖₂`, its divisor contains that of `g`, and
both agree off `{z₂² = z₁}`, which does not meet `Δ_r = {r < |z₁| = |z₂| < 1}`. -/
theorem example_amar_bounded {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {r : ℝ} (hr : 0 ≤ r) :
    let g : ℂ × ℂ → ℂ := fun z ↦ f ((z.1 + z.2 ^ 2) / 2)
    let k : ℂ × ℂ → ℂ := fun z ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2
    COC.IsBoundedHolomorphicOn k (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖k z‖ ≤ 16 * L) ∧
      COC.DivisorLEOn g k (ball 0 1) ∧
      COC.SameDivisorOn k g {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | r < ‖z.1‖ ∧ ‖z.1‖ = ‖z.2‖} ⊆
        {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} :=
  ⟨COC.amar_isBoundedHolomorphicOn hf (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL),
    fun _ hz ↦ COC.amar_norm_le hf hL0 hL hz, COC.amar_divisorLE f, COC.amar_sameDivisorOn f,
    COC.amar_Delta_subset hr⟩

/-- **Theorem 2.8** (Gauss), the case `u = log |g|` with `g` holomorphic near `|w| ≤ r`
without zeros in `r₀ ≤ |w| ≤ r`, `0 < r₀ ≤ r`:
`∫₀^{2π} u(re^{it}) dt - ∫₀^{2π} u(r₀e^{it}) dt = log (r/r₀) ∫_{D_{r₀}} Δu`, where
`∫_{D_{r₀}} Δu = 2π · #(zeros of g in D_{r₀})`.  The thesis states it for every subharmonic `u`:
see `Tesi.Chapter2.theorem2_8`. -/
theorem theorem2_8_log {g : ℂ → ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) {U : Set ℂ}
    (hU : IsOpen U) (hrU : closedBall (0 : ℂ) r ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, r₀ ≤ ‖w‖ → ‖w‖ ≤ r → g w ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖g (circleMap 0 r t)‖) -
        (∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖g (circleMap 0 r₀ t)‖) =
      Real.log (r / r₀) * (2 * Real.pi * COC.zeroCount g r₀) := by
  have h := COC.circleAverage_log_norm_sub hr₀ hr hU hrU hg hne
  simp only [Real.circleAverage, smul_eq_mul] at h
  field_simp at h
  linear_combination h

end Tesi.Chapter2
