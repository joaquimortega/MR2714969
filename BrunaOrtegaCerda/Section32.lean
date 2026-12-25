/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Foundations.Radial
import BrunaOrtegaCerda.Lemma32
import BrunaOrtegaCerda.Domain.Covering

/-!
# M06: §3.2 of the paper (the parts of Theorem 3.1 proved there)

Blueprint: `blueprint/M06_Section32.md`.  Paper: pp. 575–576 (TeX l. 226–309).

Notation: `n = finrank ℝ E ≥ 2`, `δ = bdist Ω`, `μ*_λ = localMaximal Ω λ μ`,
`T_λ μ = localPotential Ω λ μ`, `ω = |B(0, 1)|`.

* **(b) ⇒ (c)**: `μ*_λ ≤ T_λ μ` pointwise (`localMaximal_le_localPotential`), hence
  `lintegral_localMaximal_rpow_lt_top`.  Both functions are monotone in `λ`
  (`localMaximal_mono`, `localPotential_mono` and the integrated forms, in M00's `Basic.lean`).
* **`p = 1`** (`section32_one`): for every `λ ∈ (0, 1)`, `T_λ μ ∈ L¹(Ω) ⟺ μ*_λ ∈ L¹(Ω) ⟺
  ∫ δ² dμ < ∞`.  By Tonelli on `{(x, y) : |x − y| < λδ(x)}` (`lintegral_lintegral_ball_swap`),
  `B(y, λ/(1+λ) δ(y)) ⊆ {x : |x − y| < λδ(x)} ⊆ B(y, λ/(1−λ) δ(y))`, and
  `∫_{B(y,R)} |x − y|^{2−n} dx = (σ_n/2) R²` (`lintegral_ball_edist_rpow_two_sub`, from M01).
  The measure only matters on `Ω`: the qualitative statements assume local finiteness on `Ω`
  (README §2.4) and pass to `μ|_Ω`, which is σ-finite (`sigmaFinite_restrict`, M00, `Basic.lean`).
* **(c) ⇒ (b) for `p > 1`** (`lintegral_localPotential_rpow_le`):
  `∫_Ω (T_{λ/16} μ)^p ≤ C ∫_Ω (μ*_λ)^p` for `0 < λ ≤ 1`, by Lemma 3.2 on the balls `B(x, σδ(x))`,
  `σ = λ/8`, of Besicovitch families, and the bounded overlap of `B(x, 3σδ(x))` (M05).  The radii
  of the paper are adjusted (`SOURCE_DIFFERENCES` E-21): Lemma 3.2 is applied with `ε = σδ(x₀)`, the
  potential has parameter `σ/2`, and `5σ ≤ λ(1 − 3σ)` makes `sup_{r ≤ 5ε}` at points of
  `B(x₀, 3ε)` smaller than `μ*_λ` there.

This file is a plain (non-`module`) file because it imports the plain file
`BrunaOrtegaCerda.Lemma32`.

## Implementation notes

* New helper `lintegral_localPotential_eq` (the identity (T) of the blueprint, §5: Tonelli applied
  to `K₀ x y = |x − y|^{2−n}`), shared by the three `p = 1` lemmas.
* Everything else follows the blueprint.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Restriction of `μ` to `Ω` -/

omit [FiniteDimensional ℝ E] in
/-- `T_λ μ = T_λ (μ|_Ω)` for `λ ≤ 1` (`B(x, λδ(x)) ⊆ Ω`). -/
theorem localPotential_restrict (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1) (μ : Measure E) (x : E) :
    localPotential Ω lam (μ.restrict Ω) x = localPotential Ω lam μ x := by
  unfold localPotential
  have hB : ball x (lam * bdist Ω x) ⊆ Ω := ball_subset_of_le_one hlam x
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hB]

omit [FiniteDimensional ℝ E] in
/-- `μ*_λ = (μ|_Ω)*_λ` for `λ ≤ 1` (`B(x, r) ⊆ Ω` for `r ≤ λδ(x)`). -/
theorem localMaximal_restrict (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1) (μ : Measure E) (x : E) :
    localMaximal Ω lam (μ.restrict Ω) x = localMaximal Ω lam μ x := by
  unfold localMaximal
  refine iSup_congr fun r => iSup_congr fun hr => ?_
  have hsub : ball x r ⊆ Ω := (ball_subset_ball hr.2).trans (ball_subset_of_le_one hlam x)
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hsub]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `∫ δ² d(μ|_Ω) = ∫ δ² dμ` (`δ = 0` off `Ω`). -/
theorem lintegral_bdist_sq_restrict {Ω : Set E} (hΩ : MeasurableSet Ω) (μ : Measure E) :
    ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂(μ.restrict Ω) =
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  rw [← lintegral_indicator hΩ]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, bdist_eq_zero_of_notMem hx]
    simp

/-! ### Monotonicity in `λ` and the pointwise inequality `μ*_λ ≤ T_λ μ` -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `truncMaximal μ R x` is monotone in `R`. -/
theorem truncMaximal_mono (μ : Measure E) {R R' : ℝ} (h : R ≤ R') (x : E) :
    truncMaximal μ R x ≤ truncMaximal μ R' x := by
  unfold truncMaximal
  exact biSup_mono fun r hr => ⟨hr.1, hr.2.trans h⟩

omit [FiniteDimensional ℝ E] in
/-- **(b) ⇒ (c), pointwise** (p. 575: "`μ*_λ ≤ T_λ μ`"), for `n ≥ 2`. -/
theorem localMaximal_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E) (lam : ℝ)
    (μ : Measure E) (x : E) : localMaximal Ω lam μ x ≤ localPotential Ω lam μ x := by
  have hn' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have he : (2 : ℝ) - finrank ℝ E ≤ 0 := by linarith
  unfold localMaximal localPotential
  refine iSup₂_le fun r hr => ?_
  calc μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))
      = ∫⁻ _ in ball x r, ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ)) ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in ball x r, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        refine ennreal_rpow_le_rpow_of_nonpos ?_ he
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_ball'.1 hy).le
    _ ≤ _ := lintegral_mono_set (ball_subset_ball hr.2)

/-- Integrated form of `μ*_λ ≤ T_λ μ`. -/
theorem lintegral_localMaximal_rpow_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E)
    (lam : ℝ) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam μ x ^ p := by
  exact lintegral_mono fun x =>
    ENNReal.rpow_le_rpow (localMaximal_le_localPotential hn Ω lam μ x) hp

/-- **(b) ⇒ (c)** of Theorem 3.1, with the same `λ` (p. 575). -/
theorem lintegral_localMaximal_rpow_lt_top (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {lam : ℝ}
    {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (h : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞ := by
  exact (lintegral_localMaximal_rpow_le_localPotential hn Ω lam μ hp).trans_lt h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The term `r = λδ(x)` of the supremum defining `μ*_λ(x)` (p. 575: "obviously
`μ*_λ(x) ≳ μ(B(x, λδ(x))) δ(x)^{2−n}`").  No hypothesis: if `λδ(x) ≤ 0` the ball is empty. -/
theorem measure_ball_mul_le_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) :
    μ (ball x (lam * bdist Ω x)) * ENNReal.ofReal (lam * bdist Ω x) ^ (2 - (finrank ℝ E : ℝ)) ≤
      localMaximal Ω lam μ x := by
  by_cases h : 0 < lam * bdist Ω x
  · exact le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ioc 0 (lam * bdist Ω x)) =>
      μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) (lam * bdist Ω x) ⟨h, le_rfl⟩
  · rw [Metric.ball_eq_empty.2 (not_lt.1 h)]
    simp

/-! ### The Newtonian kernel on balls -/

/-- `∫_{B(y, R)} |x − y|^{2−n} dx = (σ_n/2) R²`, for every `n ≥ 1` (M01's
`lintegral_ball_edist_rpow` with `s = n − 2`). -/
theorem lintegral_ball_edist_rpow_two_sub_gen [Nontrivial E] (y : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in ball y R, edist x y ^ (2 - (finrank ℝ E : ℝ)) =
      ENNReal.ofReal (sphereArea E / 2 * R ^ 2) := by
  have h := lintegral_ball_edist_rpow y (r := R) (s := (finrank ℝ E : ℝ) - 2) hR (by linarith)
  have e1 : (-((finrank ℝ E : ℝ) - 2)) = 2 - (finrank ℝ E : ℝ) := by ring
  have e2 : (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - 2) = 2 := by ring
  rw [e1, e2, Real.rpow_two] at h
  simpa [edist_comm] using h

/-- `∫_{B(y,R)} |x − y|^{2−n} dx = (σ_n / 2) R²` for `n ≥ 2`, `R ≥ 0` (for `n = 2` the kernel
is `1` and this is `|B(y,R)|`). -/
theorem lintegral_ball_edist_rpow_two_sub (hn : 2 ≤ finrank ℝ E) (y : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in ball y R, edist x y ^ (2 - (finrank ℝ E : ℝ)) =
      ENNReal.ofReal (sphereArea E / 2 * R ^ 2) :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  lintegral_ball_edist_rpow_two_sub_gen y hR

/-! ### Tonelli on the region `{(x, y) : |x − y| < λδ(x)}` -/

/-- The region `{(x, y) : |x − y| < λδ(x)}` is measurable (it is open). -/
theorem measurableSet_dist_lt_bdist (Ω : Set E) (lam : ℝ) :
    MeasurableSet {q : E × E | dist q.2 q.1 < lam * bdist Ω q.1} := by
  exact measurableSet_lt (measurable_snd.dist measurable_fst)
    (((measurable_bdist Ω).comp measurable_fst).const_mul lam)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The section `{x : |x − y| < λδ(x)}` lies in `Ω` (off `Ω`, `δ = 0`). -/
theorem setOf_dist_lt_subset (Ω : Set E) (lam : ℝ) (y : E) :
    {x | dist x y < lam * bdist Ω x} ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  have h0 := bdist_eq_zero_of_notMem hxΩ
  simp only [mem_ofPred_eq] at hx
  rw [h0, mul_zero] at hx
  exact absurd hx (not_lt.2 dist_nonneg)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `B(y, λ/(1+λ) · δ(y)) ⊆ {x : |x − y| < λδ(x)}` for `λ > 0` (p. 575: "`δ(x) ≃ δ(y)`"). -/
theorem ball_subset_setOf_dist_lt {lam : ℝ} (hlam : 0 < lam) (Ω : Set E) (y : E) :
    ball y (lam / (1 + lam) * bdist Ω y) ⊆ {x | dist x y < lam * bdist Ω x} := by
  intro x hx
  rw [mem_ball] at hx
  change dist x y < lam * bdist Ω x
  have h1 := bdist_le_bdist_add_dist Ω x y
  have h1' : 0 < 1 + lam := by linarith
  have e : (1 + lam) * (lam / (1 + lam) * bdist Ω y) = lam * bdist Ω y := by field_simp
  have h2 := mul_lt_mul_of_pos_left hx h1'
  rw [e] at h2
  nlinarith [mul_le_mul_of_nonneg_left h1 hlam.le]

/-- **Tonelli** for the region `{(x, y) : |x − y| < λδ(x)}` (p. 575, "an application of Fubini's
theorem"): `∫_Ω ∫_{B(x, λδ(x))} K(x, y) dμ(y) dx = ∫ ∫_{|x − y| < λδ(x)} K(x, y) dx dμ(y)`. -/
theorem lintegral_lintegral_ball_swap (Ω : Set E) (lam : ℝ) (μ : Measure E) [SFinite μ]
    {K : E → E → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) :
    ∫⁻ x in Ω, ∫⁻ y in ball x (lam * bdist Ω x), K x y ∂μ =
      ∫⁻ y, (∫⁻ x in {x | dist x y < lam * bdist Ω x}, K x y) ∂μ := by
  set S : Set (E × E) := {q | dist q.2 q.1 < lam * bdist Ω q.1}
  have hS : MeasurableSet S := measurableSet_dist_lt_bdist Ω lam
  have hmeas : Measurable (S.indicator (Function.uncurry K)) := hK.indicator hS
  set f : E → E → ℝ≥0∞ := fun x y => S.indicator (Function.uncurry K) (x, y) with hf
  have step1 : ∀ x, ∫⁻ y in ball x (lam * bdist Ω x), K x y ∂μ = ∫⁻ y, f x y ∂μ := by
    intro x
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball x (lam * bdist Ω x)
    · have : (x, y) ∈ S := hy
      rw [indicator_of_mem hy, hf]
      simp only [indicator_of_mem this]
      rfl
    · have : (x, y) ∉ S := hy
      rw [indicator_of_notMem hy, hf]
      simp only [indicator_of_notMem this]
  have hAE : AEMeasurable (Function.uncurry f) ((volume.restrict Ω).prod μ) := by
    have : Function.uncurry f = S.indicator (Function.uncurry K) := by
      ext ⟨x, y⟩; rfl
    rw [this]
    exact hmeas.aemeasurable
  have hsw := lintegral_lintegral_swap hAE
  calc ∫⁻ x in Ω, ∫⁻ y in ball x (lam * bdist Ω x), K x y ∂μ
      = ∫⁻ x in Ω, ∫⁻ y, f x y ∂μ := lintegral_congr step1
    _ = ∫⁻ y, (∫⁻ x in Ω, f x y) ∂μ := hsw
    _ = _ := by
        refine lintegral_congr fun y => ?_
        have hRy : MeasurableSet {x | dist x y < lam * bdist Ω x} :=
          measurableSet_lt (measurable_id.dist measurable_const)
            ((measurable_bdist Ω).const_mul lam)
        have e : ∀ x, f x y = {x | dist x y < lam * bdist Ω x}.indicator (fun x => K x y) x := by
          intro x
          by_cases hx : x ∈ {x | dist x y < lam * bdist Ω x}
          · have : (x, y) ∈ S := by
              change dist y x < _
              rw [dist_comm]; exact hx
            rw [indicator_of_mem hx, hf]
            simp only [indicator_of_mem this]
            rfl
          · have : (x, y) ∉ S := by
              change ¬ dist y x < _
              rw [dist_comm]; exact hx
            rw [indicator_of_notMem hx, hf]
            simp only [indicator_of_notMem this]
        simp_rw [e]
        rw [lintegral_indicator hRy, Measure.restrict_restrict hRy,
          inter_eq_left.2 (setOf_dist_lt_subset Ω lam y)]

/-! ### `p = 1`: (b) ⟺ (c) ⟺ (d) -/

/-- **(T)** `∫_Ω T_λ μ = ∫ (∫_{R_y} |x − y|^{2−n} dx) dμ(y)` (Tonelli). -/
theorem lintegral_localPotential_eq (Ω : Set E) (lam : ℝ) (μ : Measure E) [SFinite μ] :
    ∫⁻ x in Ω, localPotential Ω lam μ x =
      ∫⁻ y, (∫⁻ x in {x | dist x y < lam * bdist Ω x},
        edist x y ^ (2 - (finrank ℝ E : ℝ))) ∂μ :=
  lintegral_lintegral_ball_swap Ω lam μ
    (K := fun x y => edist x y ^ (2 - (finrank ℝ E : ℝ))) (measurable_edist.pow_const _)

/-- **`‖T_λ μ‖_{L¹(Ω)} ≲ ∫ δ² dμ`** for `λ < 1` (p. 575). -/
theorem lintegral_localPotential_le (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : lam < 1) :
    ∃ C : ℝ, ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ∫⁻ x in Ω, localPotential Ω lam μ x ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  by_cases hl : lam ≤ 0
  · refine ⟨0, fun Ω μ _ => ?_⟩
    have h0 : ∀ x, localPotential Ω lam μ x = 0 := fun x => by
      unfold localPotential
      rw [Metric.ball_eq_empty.2 (by nlinarith [bdist_nonneg Ω x])]
      simp
    simp [h0]
  replace hl := not_le.1 hl
  have hσ := sphereArea_pos (E := E)
  have hC : 0 ≤ sphereArea E / 2 * (lam / (1 - lam)) ^ 2 := by positivity
  refine ⟨sphereArea E / 2 * (lam / (1 - lam)) ^ 2, fun Ω μ _ => ?_⟩
  rw [lintegral_localPotential_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hb : 0 ≤ lam / (1 - lam) * bdist Ω y := by have := bdist_nonneg Ω y; positivity
  calc ∫⁻ x in {x | dist x y < lam * bdist Ω x}, edist x y ^ (2 - (finrank ℝ E : ℝ))
      ≤ ∫⁻ x in ball y (lam / (1 - lam) * bdist Ω y), edist x y ^ (2 - (finrank ℝ E : ℝ)) :=
        lintegral_mono_set (setOf_dist_lt_subset_ball hlam y)
    _ = ENNReal.ofReal (sphereArea E / 2 * (lam / (1 - lam) * bdist Ω y) ^ 2) :=
        lintegral_ball_edist_rpow_two_sub hn y hb
    _ = _ := by
        rw [← ENNReal.ofReal_mul hC]
        congr 1
        ring

/-- **`∫ δ² dμ ≲ ‖T_λ μ‖_{L¹(Ω)}`** for `λ > 0` (p. 575). -/
theorem le_lintegral_localPotential (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ ≤
        ∫⁻ x in Ω, localPotential Ω lam μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have ha : 0 < lam / (1 + lam) := by positivity
  have hσ := sphereArea_pos (E := E)
  have hc : 0 < sphereArea E / 2 * (lam / (1 + lam)) ^ 2 := by positivity
  refine ⟨_, hc, fun Ω μ _ => ?_⟩
  rw [lintegral_localPotential_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hb : 0 ≤ lam / (1 + lam) * bdist Ω y := mul_nonneg ha.le (bdist_nonneg Ω y)
  calc ENNReal.ofReal (sphereArea E / 2 * (lam / (1 + lam)) ^ 2) *
        ENNReal.ofReal (bdist Ω y ^ 2)
      = ENNReal.ofReal (sphereArea E / 2 * (lam / (1 + lam) * bdist Ω y) ^ 2) := by
        rw [← ENNReal.ofReal_mul hc.le]
        congr 1
        ring
    _ = ∫⁻ x in ball y (lam / (1 + lam) * bdist Ω y), edist x y ^ (2 - (finrank ℝ E : ℝ)) :=
        (lintegral_ball_edist_rpow_two_sub hn y hb).symm
    _ ≤ _ := lintegral_mono_set (ball_subset_setOf_dist_lt hlam Ω y)

/-- **`∫ δ² dμ ≲ ‖μ*_λ‖_{L¹(Ω)}`** for `λ > 0` (p. 575: "`μ*_λ ∈ L¹(Ω)` implies again by Fubini's
theorem that (d) holds"). -/
theorem le_lintegral_localMaximal (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ ≤
        ∫⁻ x in Ω, localMaximal Ω lam μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hn' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have he : (2 : ℝ) - finrank ℝ E ≤ 0 := by linarith
  set a : ℝ := lam / (1 + lam)
  have ha : 0 < a := by positivity
  set β : ℝ := lam * (1 + a) with hβ_def
  have hβ : 0 < β := by positivity
  set ωr : ℝ := (volume (ball (0 : E) 1)).toReal with hωr_def
  have hωr : 0 < ωr :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hc : 0 < β ^ ((2 : ℝ) - finrank ℝ E) * a ^ finrank ℝ E * ωr := by positivity
  refine ⟨_, hc, fun Ω μ _ => ?_⟩
  set K₁ : E → E → ℝ≥0∞ := fun x _ => ENNReal.ofReal (lam * bdist Ω x) ^ (2 - (finrank ℝ E : ℝ))
    with hK₁def
  have hK₁ : Measurable (Function.uncurry K₁) :=
    (((measurable_bdist Ω).comp measurable_fst).const_mul lam).ennreal_ofReal.pow_const _
  have hpt : ∀ y, ENNReal.ofReal (β ^ ((2 : ℝ) - finrank ℝ E) * a ^ finrank ℝ E * ωr) *
      ENNReal.ofReal (bdist Ω y ^ 2) ≤
        ∫⁻ x in {x | dist x y < lam * bdist Ω x}, K₁ x y := by
    intro y
    by_cases hd0 : bdist Ω y = 0
    · simp [hd0]
    have hd : 0 < bdist Ω y := lt_of_le_of_ne (bdist_nonneg Ω y) (Ne.symm hd0)
    have had : 0 < a * bdist Ω y := mul_pos ha hd
    calc ENNReal.ofReal (β ^ ((2 : ℝ) - finrank ℝ E) * a ^ finrank ℝ E * ωr) *
          ENNReal.ofReal (bdist Ω y ^ 2)
        = ENNReal.ofReal ((β * bdist Ω y) ^ ((2 : ℝ) - finrank ℝ E)) *
            (ENNReal.ofReal ((a * bdist Ω y) ^ finrank ℝ E) * volume (ball (0 : E) 1)) := by
          rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne,
            ← hωr_def, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hd2 : bdist Ω y ^ ((2 : ℝ) - finrank ℝ E) * bdist Ω y ^ (finrank ℝ E) =
              bdist Ω y ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hd]
            have h2 : (2 : ℝ) - finrank ℝ E + finrank ℝ E = 2 := by ring
            rw [h2, Real.rpow_two]
          rw [Real.mul_rpow hβ.le hd.le, mul_pow]
          rw [← hd2]
          ring
      _ = ∫⁻ _ in ball y (a * bdist Ω y), ENNReal.ofReal (β * bdist Ω y) ^ (2 - (finrank ℝ E : ℝ))
            := by
          rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume y had,
            ENNReal.ofReal_rpow_of_pos (mul_pos hβ hd), mul_comm]
      _ ≤ ∫⁻ x in ball y (a * bdist Ω y), K₁ x y := by
          refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
          refine ennreal_rpow_le_rpow_of_nonpos ?_ he
          apply ENNReal.ofReal_le_ofReal
          have h1 : dist y x ≤ a * bdist Ω y := by rw [dist_comm]; exact (mem_ball.1 hx).le
          have h2 := (bdist_comparable (Ω := Ω) h1).2
          calc lam * bdist Ω x ≤ lam * ((1 + a) * bdist Ω y) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = β * bdist Ω y := by rw [hβ_def, mul_assoc]
      _ ≤ _ := lintegral_mono_set (ball_subset_setOf_dist_lt (by positivity) Ω y)
  calc ENNReal.ofReal (β ^ ((2 : ℝ) - finrank ℝ E) * a ^ finrank ℝ E * ωr) *
        ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ
      = ∫⁻ y, ENNReal.ofReal (β ^ ((2 : ℝ) - finrank ℝ E) * a ^ finrank ℝ E * ωr) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ y, (∫⁻ x in {x | dist x y < lam * bdist Ω x}, K₁ x y) ∂μ := lintegral_mono hpt
    _ = ∫⁻ x in Ω, ∫⁻ y in ball x (lam * bdist Ω x), K₁ x y ∂μ :=
        (lintegral_lintegral_ball_swap Ω lam μ hK₁).symm
    _ = ∫⁻ x in Ω, μ (ball x (lam * bdist Ω x)) *
          ENNReal.ofReal (lam * bdist Ω x) ^ (2 - (finrank ℝ E : ℝ)) := by
        refine lintegral_congr fun x => ?_
        rw [hK₁def]
        simp only
        rw [setLIntegral_const, mul_comm]
    _ ≤ _ := lintegral_mono fun x => measure_ball_mul_le_localMaximal Ω lam μ x

/-- **Theorem 3.1 for `p = 1`, the part proved in §3.2** (p. 575): for every `λ ∈ (0, 1)`,
`T_λ μ ∈ L¹(Ω) ⟺ ∫ δ² dμ < ∞` and `μ*_λ ∈ L¹(Ω) ⟺ ∫ δ² dμ < ∞` (`μ` finite on compact subsets of
the open set `Ω`). -/
theorem section32_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩo : IsOpen Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x in Ω, localPotential Ω lam μ x < ∞ ↔ ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) ∧
      (∫⁻ x in Ω, localMaximal Ω lam μ x < ∞ ↔
        ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hσf := sigmaFinite_restrict hΩo hμ
  have e1 : ∫⁻ x in Ω, localPotential Ω lam μ x =
      ∫⁻ x in Ω, localPotential Ω lam (μ.restrict Ω) x :=
    lintegral_congr fun x => (localPotential_restrict Ω hlam.2.le μ x).symm
  have e2 : ∫⁻ x in Ω, localMaximal Ω lam μ x =
      ∫⁻ x in Ω, localMaximal Ω lam (μ.restrict Ω) x :=
    lintegral_congr fun x => (localMaximal_restrict Ω hlam.2.le μ x).symm
  have e3 := lintegral_bdist_sq_restrict hΩo.measurableSet μ
  rw [e1, e2, ← e3]
  obtain ⟨C, hC⟩ := lintegral_localPotential_le hn hlam.2
  obtain ⟨c, hc, hc'⟩ := le_lintegral_localPotential hn hlam.1
  obtain ⟨c', hc'0, hc''⟩ := le_lintegral_localMaximal hn hlam.1
  set μ' := μ.restrict Ω
  have hD1 : ∫⁻ x in Ω, localPotential Ω lam μ' x < ∞ →
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ' < ∞ := fun h =>
    ENNReal.lt_top_of_mul_ne_top_right ((hc' Ω μ').trans_lt h).ne
      (ENNReal.ofReal_pos.2 hc).ne'
  have hD2 : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ' < ∞ →
      ∫⁻ x in Ω, localPotential Ω lam μ' x < ∞ := fun h =>
    (hC Ω μ').trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  refine ⟨⟨hD1, hD2⟩, ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right
    ((hc'' Ω μ').trans_lt h).ne (ENNReal.ofReal_pos.2 hc'0).ne', fun h => ?_⟩⟩
  exact (lintegral_mono fun x => localMaximal_le_localPotential hn Ω lam μ' x).trans_lt (hD2 h)

/-! ### `p > 1`: (c) ⇒ (b) via Lemma 3.2 and Besicovitch -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On `B(x₀, σδ(x₀))`, the potential `T_τ μ` (with `τ(1 + σ) ≤ σ`) is bounded by the inner
integral of Lemma 3.2 with `ε = σδ(x₀)`: `B(x, τδ(x)) ⊆ B̄(x, σδ(x₀))` as `δ(x) ≤ (1 + σ)δ(x₀)`. -/
theorem localPotential_le_lintegral_closedBall (Ω : Set E) (μ : Measure E) {σ τ : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ * (1 + σ) ≤ σ) {x₀ x : E} (hx : x ∈ ball x₀ (σ * bdist Ω x₀)) :
    localPotential Ω τ μ x ≤
      ∫⁻ y in closedBall x (σ * bdist Ω x₀), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ := by
  unfold localPotential
  have h1 : dist x₀ x < σ * bdist Ω x₀ := by rw [dist_comm]; exact mem_ball.1 hx
  have h2 := bdist_le_bdist_add_dist Ω x₀ x
  have h3 : τ * bdist Ω x ≤ σ * bdist Ω x₀ := by
    calc τ * bdist Ω x ≤ τ * ((1 + σ) * bdist Ω x₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ
      _ = τ * (1 + σ) * bdist Ω x₀ := by ring
      _ ≤ σ * bdist Ω x₀ := mul_le_mul_of_nonneg_right hτσ (bdist_nonneg Ω x₀)
  exact lintegral_mono_set ((ball_subset_ball h3).trans ball_subset_closedBall)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On `B(x₀, 3σδ(x₀))`, the right-hand side integrand of Lemma 3.2 with `ε = σδ(x₀)` is bounded
by `μ*_λ` as soon as `5σ ≤ λ(1 − 3σ)`: there `δ(x) ≥ (1 − 3σ)δ(x₀)`, so `5ε ≤ λδ(x)`. -/
theorem truncMaximal_le_localMaximal (Ω : Set E) (μ : Measure E) {σ lam : ℝ} (hlam : 0 ≤ lam)
    (h5 : 5 * σ ≤ lam * (1 - 3 * σ)) {x₀ x : E} (hx : x ∈ ball x₀ (3 * (σ * bdist Ω x₀))) :
    truncMaximal μ (5 * (σ * bdist Ω x₀)) x ≤ localMaximal Ω lam μ x := by
  have h1 : dist x₀ x ≤ 3 * σ * bdist Ω x₀ := by
    rw [dist_comm, mul_assoc]; exact (mem_ball.1 hx).le
  have h2 := (bdist_comparable (Ω := Ω) h1).1
  have h3 : 5 * (σ * bdist Ω x₀) ≤ lam * bdist Ω x := by
    calc 5 * (σ * bdist Ω x₀) = (5 * σ) * bdist Ω x₀ := by ring
      _ ≤ lam * (1 - 3 * σ) * bdist Ω x₀ := mul_le_mul_of_nonneg_right h5 (bdist_nonneg Ω x₀)
      _ = lam * ((1 - 3 * σ) * bdist Ω x₀) := by ring
      _ ≤ lam * bdist Ω x := mul_le_mul_of_nonneg_left h2 hlam
  rw [localMaximal_eq_truncMaximal]
  exact truncMaximal_mono μ h3 x

/-- **Lemma 3.2 on the ball `B(x₀, σδ(x₀))`** (p. 576, "which by Lemma 3.2 is dominated by"),
with the radii corrected (E-21): for `0 ≤ τ`, `τ(1 + σ) ≤ σ`, `0 ≤ λ`, `5σ ≤ λ(1 − 3σ)`,
`∫_{B(x₀, σδ(x₀))} (T_τ μ)^p ≤ C_p ∫_{B(x₀, 3σδ(x₀))} (μ*_λ)^p`. -/
theorem lintegral_ball_localPotential_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ (Ω : Set E) (μ : Measure E) (σ τ lam : ℝ), 0 ≤ τ → τ * (1 + σ) ≤ σ → 0 ≤ lam →
      5 * σ ≤ lam * (1 - 3 * σ) → ∀ x₀ : E,
        ∫⁻ x in ball x₀ (σ * bdist Ω x₀), localPotential Ω τ μ x ^ p ≤
          ENNReal.ofReal C * ∫⁻ x in ball x₀ (3 * σ * bdist Ω x₀), localMaximal Ω lam μ x ^ p := by
  obtain ⟨C, hC⟩ := lemma3_2 (E := E) hp
  refine ⟨C, fun Ω μ σ τ lam hτ hτσ hlam h5 x₀ => ?_⟩
  have hp0 : 0 ≤ p := by linarith
  rw [mul_assoc 3 σ]
  calc ∫⁻ x in ball x₀ (σ * bdist Ω x₀), localPotential Ω τ μ x ^ p
      ≤ ∫⁻ x in ball x₀ (σ * bdist Ω x₀),
          (∫⁻ y in closedBall x (σ * bdist Ω x₀), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ) ^ p :=
        setLIntegral_mono' measurableSet_ball fun x hx =>
          ENNReal.rpow_le_rpow (localPotential_le_lintegral_closedBall Ω μ hτ hτσ hx) hp0
    _ ≤ ENNReal.ofReal C * ∫⁻ x in ball x₀ (3 * (σ * bdist Ω x₀)),
          truncMaximal μ (5 * (σ * bdist Ω x₀)) x ^ p := hC x₀ (σ * bdist Ω x₀) μ
    _ ≤ _ := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun x hx =>
          ENNReal.rpow_le_rpow (truncMaximal_le_localMaximal Ω μ hlam h5 hx) hp0)

/-- **(c) ⇒ (b) for `1 < p`, quantitative** (p. 576): for `0 < λ ≤ 1`,
`∫_Ω (T_{λ/16} μ)^p ≤ C ∫_Ω (μ*_λ)^p`, with `C` depending on `Ω`, `p`, `λ` only. -/
theorem lintegral_localPotential_rpow_le (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    ∃ C : ℝ, ∀ μ : Measure E,
      ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hσ : 0 < lam / 8 := by positivity
  have h3σ : 3 * (lam / 8) < 1 := by linarith
  obtain ⟨B⟩ := exists_besicovitchFamilies (E := E) hΩo hΩb hσ
  obtain ⟨C₁, hC₁⟩ := lintegral_ball_localPotential_rpow_le (E := E) hp
  have hN₃ : 0 ≤ ((3 + 1) * (1 + 3 * (lam / 8)) / (1 - 3 * (lam / 8))) ^ finrank ℝ E := by
    positivity
  refine ⟨(B.N : ℝ) * C₁ * ((3 + 1) * (1 + 3 * (lam / 8)) / (1 - 3 * (lam / 8))) ^ finrank ℝ E,
    fun μ => ?_⟩
  have h := B.lintegral_le_of_forall_ball (κ := 3) (C := ENNReal.ofReal C₁)
    (F := fun x => localPotential Ω (lam / 16) μ x ^ p)
    (G := fun x => localMaximal Ω lam μ x ^ p) hσ h3σ fun x _ =>
    hC₁ Ω μ (lam / 8) (lam / 16) lam (by positivity) (by nlinarith) hlam0.le (by nlinarith) x
  rw [ENNReal.ofReal_mul' hN₃, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact h

/-- **(c) ⇒ (b)** of Theorem 3.1 for every `1 ≤ p` (p. 576 for `p > 1`, `section32_one` for
`p = 1`): if `μ*_λ ∈ L^p(Ω)` for some `λ ∈ (0, 1)`, then `T_{λ/16} μ ∈ L^p(Ω)` (`μ` finite on
compact subsets of `Ω`; only used for `p = 1`). -/
theorem lintegral_localPotential_rpow_lt_top_of_localMaximal (hn : 2 ≤ finrank ℝ E)
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h : ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞) :
    ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p < ∞ := by
  rcases hp.lt_or_eq with hp1 | hp1
  · obtain ⟨C, hC⟩ := lintegral_localPotential_rpow_le hn hΩo hΩb hp1 hlam.1 hlam.2.le
    exact (hC μ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  · subst hp1
    simp only [ENNReal.rpow_one] at h ⊢
    have hD := ((section32_one hn hΩo hμ hlam).2).1 h
    exact ((section32_one hn hΩo hμ (lam := lam / 16)
      ⟨by linarith [hlam.1], by linarith [hlam.2]⟩).1).2 hD

end BrOC
