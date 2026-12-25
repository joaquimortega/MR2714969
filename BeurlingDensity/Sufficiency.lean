/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.NonstrictDensity
import BeurlingDensity.InterpStability
import BeurlingDensity.InterpNecessity
import BeurlingDensity.SamplingNecessity
import BeurlingDensity.Sufficiency.GaussianFactorAux
import BeurlingDensity.Sufficiency.SamplingAux
import BeurlingDensity.Sufficiency.SamplingBounds

/-!
# M12 — Sufficiency for all `1 ≤ p ≤ ∞` and full Theorems 1 and 2

Extends the `p = 2` sufficiency results of Berndtsson–Ortega-Cerdà [1] (from M08) to all
`1 ≤ p ≤ ∞`:
- Interpolation sufficiency via Lemma 5 applied to `φ - ε|z|²`;
- Sampling sufficiency via the Gaussian-factor trick `f(w) e^{2ε w z̄ - ε|z|²}` on `φ + ε|z|²`
  (plus Plancherel–Pólya for the upper bound when `p < ∞`).
Combines necessity (M10–M11) and sufficiency to assemble the full iff statements **Theorem 1**
(`theorem1`, `theorem1_top`) and **Theorem 2** (`theorem2`).

See `blueprint/M12_Sufficiency.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Common setup for sampling sufficiency (Steps 1–3 of the proof, p. 249): from a separated
`Γ' ⊆ Γ` with `D⁻_φ(Γ') > 2/π` we get `ε ∈ (0, 1/2]`, `K, S₀ > 0` with the pointwise inequality
`(⋆)` for every `1 ≤ p ≤ ∞` and the Gaussian sum bound `(12.3)` over `Γ'`. -/
theorem sampling_setup {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ}
    (hsub : ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ') :
    ∃ (Γ' : Set ℂ) (_ : Countable Γ') (ε K S₀ : ℝ), Γ' ⊆ Γ ∧ 0 < ε ∧ 0 < K ∧ 0 < S₀ ∧
      (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, MemFock φ p f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal K * (∑' γ : Γ',
          (ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) *
            ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ∧
      (∀ z : ℂ, ∑' γ : Γ', ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) ≤
        ENNReal.ofReal S₀) := by
  obtain ⟨Γ', hΓ'Γ, hsep, hd⟩ := hsub
  obtain ⟨η, hη, hη'⟩ := hsep
  obtain ⟨t, ht1, ht2⟩ := exists_between hd
  have htop : t ≠ ⊤ := (ht2.trans_le le_top).ne
  set α : ℝ := t.toReal
  have hα : 2 / Real.pi < α := by
    have := ENNReal.toReal_strict_mono htop ht1
    rwa [criticalDensity, ENNReal.toReal_ofReal (by positivity)] at this
  have hm := hφ.hm
  have hpi := Real.pi_pos
  have hα0 : 0 < α := (show (0 : ℝ) < 2 / Real.pi by positivity).trans hα
  set X : ℝ := Real.pi * α / 2 - 1
  have hX : 0 < X := by
    have h1 : Real.pi * (2 / Real.pi) < Real.pi * α := mul_lt_mul_of_pos_left hα hpi
    rw [mul_div_cancel₀ _ hpi.ne'] at h1
    simp only [X]; linarith
  set ε : ℝ := min (m / 2 * X) (1 / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεX : ε ≤ m / 2 * X := min_le_left _ _
  have hψ := isBoundedLapWeight_add_quadratic hφ hε0.le
  have hlow := lowerDensity_le_mul_add_quadratic hφ hε0.le Γ'
  have hdens : criticalDensity < lowerDensity (μ + ENNReal.ofReal ε • volume) Γ' := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : ENNReal.ofReal (1 + ε / m) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ' ≤
        ENNReal.ofReal (1 + ε / m) * criticalDensity := by gcongr
    have h2 : ENNReal.ofReal (1 + ε / m) * criticalDensity < t := by
      rw [criticalDensity, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal htop]
      refine (ENNReal.ofReal_lt_ofReal_iff hα0).2 ?_
      have h3 : ε / m ≤ X / 2 := by
        rw [div_le_iff₀ hm]; linarith
      have h4 : (1 + ε / m) * (2 / Real.pi) ≤ (1 + X / 2) * (2 / Real.pi) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : (1 + X / 2) * (2 / Real.pi) = α / 2 + 1 / Real.pi := by
        simp only [X]; field_simp; ring
      have h6 : 2 / Real.pi = 2 * (1 / Real.pi) := by ring
      linarith
    exact absurd (h2.trans ht2) (not_lt.2 (hlow.trans h1))
  have hS2 := isSampling_two_of_lowerDensity_gt hψ ⟨η, hη, hη'⟩ hdens
  obtain ⟨K, hK, hstar⟩ := gaussShift_pointwise hφ hε0 hS2
  refine ⟨Γ', (BOC.IsSeparated.countable ⟨η, hη, hη'⟩).to_subtype, ε, K,
    8 * Real.exp (η ^ 2 / 4) / (η ^ 2 * (ε * 2)), hΓ'Γ, hε0, hK, by positivity, hstar,
    fun z ↦ gaussian_tsum_le hη hη' (α := ε * 2) (by positivity) (by linarith) z⟩

/-- **Theorem 2, sufficiency (p. 249):** A uniformly separated sequence `Γ` with
`D^+_φ(Γ) < 2/π` is interpolating for `𝓕^p_φ` for every `1 ≤ p ≤ ∞`. -/
theorem theorem2_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ p Γ := by
  set d : ℝ := (upperDensity μ Γ).toReal
  have hcrit : criticalDensity < ⊤ := ENNReal.ofReal_lt_top
  have hdtop : upperDensity μ Γ ≠ ⊤ := (hd.trans hcrit).ne
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdlt : d < 2 / Real.pi := by
    have := ENNReal.toReal_strict_mono hcrit.ne hd
    rwa [criticalDensity, ENNReal.toReal_ofReal (by positivity)] at this
  have hm := hφ.hm
  have hpi := Real.pi_pos
  have hκ : 0 < 1 - Real.pi / 2 * d := by
    have : Real.pi / 2 * d < Real.pi / 2 * (2 / Real.pi) :=
      mul_lt_mul_of_pos_left hdlt (by positivity)
    have h1 : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    linarith
  set ε : ℝ := min 1 (m / 2 * (1 - Real.pi / 2 * d))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεκ : ε ≤ m / 2 * (1 - Real.pi / 2 * d) := min_le_right _ _
  have hεm : ε < m := by nlinarith [mul_pos hm hκ, mul_nonneg hm.le (mul_nonneg hpi.le hd0)]
  obtain ⟨ν, hν, hμν⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
  have hνd := upperDensity_sub_quadratic_le hφ hε0.le hεm hμν Γ
  have hlt : upperDensity ν Γ < criticalDensity := by
    refine hνd.trans_lt ?_
    rw [← ENNReal.ofReal_toReal hdtop, ← ENNReal.ofReal_mul (by have := sub_pos.2 hεm; positivity),
      criticalDensity]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hmε : 0 < m - ε := sub_pos.2 hεm
    rw [div_mul_eq_mul_div, div_lt_iff₀ hmε]
    have h2 : 2 / Real.pi * (m - ε) = (m - ε) * 2 / Real.pi := by ring
    rw [h2, lt_div_iff₀ hpi]
    nlinarith [mul_pos hm hκ, mul_nonneg hm.le (mul_nonneg hpi.le hd0)]
  have h2 := isInterpolating_two_of_upperDensity_lt hν hsep hlt
  obtain ⟨K, -, hK⟩ := lemma5 hν (by norm_num) h2
  obtain ⟨L, -, -, -, hL⟩ := hK p hp ε hε0 hε1
  have hfun : (fun z : ℂ ↦ φ z - ε * ‖z‖ ^ 2 + ε * ‖z‖ ^ 2) = φ := funext fun z ↦ by ring
  rw [hfun] at hL
  intro a ha
  obtain ⟨hmem, hint, -⟩ := hL a ha
  exact ⟨L a, hmem, hint⟩

/-- **Theorem 1, sufficiency for `p = ∞` (p. 249):** If `Γ` contains a uniformly separated
subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`, then `Γ` is sampling for `𝓕^∞_φ`. -/
theorem theorem1_top_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ}
    (hsub : ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ') :
    IsSampling φ ∞ Γ := by
  obtain ⟨Γ', _, ε, K, S₀, hΓ', _, hK, hS, hstar, hsum⟩ := sampling_setup hφ hsub
  obtain ⟨C, hC, hlow⟩ := lower_bound_top hΓ' hK hS (fun f hf z ↦ hstar ∞ le_top f hf z) hsum
  exact ⟨C, hC, fun f hf ↦ ⟨fun h ↦ absurd rfl h, hlow f hf⟩⟩

/-- **Theorem 1, sufficiency for `1 ≤ p < ∞` (p. 249):** If `Γ` is a finite union of uniformly
separated sequences and contains a uniformly separated `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`, then `Γ`
is sampling for `𝓕^p_φ`. -/
theorem theorem1_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ)
    (hsub : ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ') :
    IsSampling φ p Γ := by
  obtain ⟨Γ', hc, ε, K, S₀, hΓ', hε, _, _, hstar, hsum⟩ := sampling_setup hφ hsub
  obtain ⟨Cl, hl⟩ := lower_bound_fin hφ.subharmonic.continuous hΓ' hε hp hp'
    (fun f hf z ↦ hstar p hp f hf z) hsum
  obtain ⟨Cu, hu⟩ := plancherel_polya hφ hfin hp hp'
  have hC1 : (1 : ℝ≥0) ≤ max (max Cu 1) Cl := (le_max_right _ _).trans (le_max_left _ _)
  have hC0 : ((max (max Cu 1) Cl : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hC1).ne'
  refine ⟨max (max Cu 1) Cl, zero_lt_one.trans_le hC1, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · calc ((max (max Cu 1) Cl : ℝ≥0) : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f
        ≤ ((max (max Cu 1) Cl : ℝ≥0) : ℝ≥0∞)⁻¹ *
          (((max (max Cu 1) Cl : ℝ≥0) : ℝ≥0∞) * fockNorm φ p f) := by
          gcongr
          refine (hu f hf).trans ?_
          gcongr
          exact (le_max_left _ _).trans (le_max_left _ _)
      _ = fockNorm φ p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.coe_ne_top, one_mul]
  · refine (hl f hf).trans ?_
    gcongr
    exact le_max_right _ _

/-- **Theorem 1 (`1 ≤ p < ∞`, p. 249):** A sequence `Γ` is sampling for `𝓕^p_φ` if and only if it
is a finite union of uniformly separated sequences and contains a uniformly separated subsequence
`Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    IsSampling φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' :=
  ⟨theorem1_necessity hφ hp hp', fun ⟨hfin, hsub⟩ ↦ theorem1_sufficiency hφ hp hp' hfin hsub⟩

/-- **Theorem 1 (`p = ∞`, p. 249):** A sequence `Γ` is sampling for `𝓕^∞_φ` if and only if it
contains a uniformly separated subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' :=
  ⟨theorem1_top_necessity hφ, theorem1_top_sufficiency hφ⟩

/-- **Theorem 2 (`1 ≤ p ≤ ∞`, p. 249):** A sequence `Γ` is interpolating for `𝓕^p_φ` if and only
if it is uniformly separated and satisfies `D^+_φ(Γ) < 2/π`. -/
theorem theorem2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsInterpolating φ p Γ ↔ IsSeparated Γ ∧ upperDensity μ Γ < criticalDensity :=
  ⟨theorem2_necessity hφ hp, fun ⟨hsep, hd⟩ ↦ theorem2_sufficiency hφ hp hsep hd⟩

end BD
