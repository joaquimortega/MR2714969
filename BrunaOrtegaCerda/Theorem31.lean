/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Section35
import BrunaOrtegaCerda.Section32
import BrunaOrtegaCerda.Section33

/-!
# Theorem 3.1 and the remark after Theorem 3.4 (M09)

See `blueprint/M09_Section35.md` §8–§9 (paper pp. 574–581).

Plain file.  Assembled from M06 (`Section32.lean`: (b) ⇒ (c), (c) ⇒ (b) via Lemma 3.2, `p = 1`,
the transfer lemmas `localPotential_restrict`, `localMaximal_restrict`,
`lintegral_bdist_sq_restrict`), M07 (`Section33.lean`: (a) ⇒ (b) for every `λ ∈ (0, 1)`) and
`Section35.lean` ((b) ⇒ (a), `section34`); see the blueprint, §10.

* `theorem3_1`: for a bounded `C²` domain, `n ≥ 2`, `1 ≤ p < ∞` and `μ` finite on the compact
  subsets of `Ω`, the conditions (a), (b) for some `λ`, (c) for some `λ`, (b) for all `λ`, (c) for
  all `λ` are equivalent.
* `theorem3_1_one`: for `p = 1`, (a) ⟺ (d) `∫ δ² dμ < ∞`.
* `remark3_4`: for `n = 2`, `T_λ μ ∈ L^p(Ω)` ⟺ `∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞`, for
  every `λ ∈ (0, 1)`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Theorem 3.1 -/

/-- **Theorem 3.1** (p. 574). For a bounded `C²` domain `Ω ⊆ E`, `n = dim E ≥ 2`, a positive
measure `μ` on `Ω` (finite on the compact subsets of `Ω`) and `1 ≤ p < ∞`, the following are
equivalent: (a) there is a (subharmonic) `u ∈ L^p(Ω)` with `Δu = μ`; (b) `T_λ μ ∈ L^p(Ω)` for some
`0 < λ < 1`; (c) `μ*_λ ∈ L^p(Ω)` for some `0 < λ < 1`; and (b), (c) do not depend on `λ`. -/
theorem theorem3_1 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) :
    List.TFAE
      [∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞] := by
  tfae_have 1 → 4 := fun ⟨u, hu, hΔ⟩ lam hlam ↦ section33 hn hμ hp hu hΔ hlam
  tfae_have 4 → 5 := fun h lam hlam ↦
    (lintegral_localMaximal_rpow_le_localPotential hn Ω lam μ (by linarith)).trans_lt
      (h lam hlam)
  tfae_have 5 → 3 := fun h ↦
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  tfae_have 3 → 2 := fun ⟨lam, hlam, h⟩ ↦
    ⟨lam / 16, ⟨by linarith [hlam.1], by linarith [hlam.2]⟩,
      lintegral_localPotential_rpow_lt_top_of_localMaximal hn hΩ.isOpen hΩ.isBounded hμ hp hlam h⟩
  tfae_have 2 → 1 := fun ⟨lam, hlam, hb⟩ ↦ section35 hn hΩ hμ hp hlam hb
  tfae_finish

/-- **Theorem 3.1, `p = 1`** (p. 574): (a) ⟺ (d) `∫_Ω δ(x)² dμ(x) < ∞`. -/
theorem theorem3_1_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ := by
  refine ⟨fun ⟨u, hu, hΔ⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hu' : MemLp u (ENNReal.ofReal 1) (volume.restrict Ω) := by simpa using hu
    have h1 := section33 hn hμ le_rfl hu' hΔ (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [ENNReal.rpow_one] at h1
    exact (section32_one hn hΩ.isOpen hμ (lam := 1 / 2) ⟨by norm_num, by norm_num⟩).1.1 h1
  · obtain ⟨C, hC⟩ := section34 hn hΩ
    obtain ⟨u, hu, hΔ, -⟩ := hC μ h
    exact ⟨u, hu, hΔ⟩

/-! ## The remark after Theorem 3.4 -/

/-- **Remark after Theorem 3.4** (p. 581): for `n = 2`, an equivalent condition to (b) is
`∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞`; this holds for every fixed `λ ∈ (0, 1)`. -/
theorem remark3_4 (h2 : finrank ℝ E = 2) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ ↔
      ∫⁻ x in Ω, μ (ball x (lam * bdist Ω x)) ^ (p - 1) * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ :=
  by
  have hn : 2 ≤ finrank ℝ E := h2.ge
  have hiff : (∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) ↔
      ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ :=
    (theorem3_1 hn hΩ hμ hp).out 2 4
  have hΩo : IsOpen Ω := hΩ.isOpen
  constructor
  · intro h
    have hall := hiff.1 ⟨lam, hlam, h⟩
    obtain ⟨hl0, hl1⟩ := hlam
    have hη0 : 0 < (1 - lam) / 4 := by linarith
    have hη1 : (1 - lam) / 4 < 1 := by linarith
    have hl' : ((1 - lam) / 4 + lam) / (1 - (1 - lam) / 4) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · apply div_pos <;> linarith
      · rw [div_lt_one (by linarith)]; linarith
    have := lintegral_measure_ball_rpow_mul_sq_le h2 hΩo hμ hp hl0.le hη0 hη1
    exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hall _ hl'))
  · intro h
    obtain ⟨hl0, hl1⟩ := hlam
    have hl4 : lam / 4 < 1 := by linarith
    have h8 := lintegral_localPotential_rpow_le_of_two h2 hΩo hμ hp hl4
    have hmono := lintegral_measure_ball_rpow_mul_sq_mono (Ω := Ω) μ hp
      (lam := 2 * (lam / 4) / (1 - lam / 4)) (lam' := lam) (by
        rw [div_le_iff₀ (by linarith)]; nlinarith)
    have hfin : ∫⁻ x in Ω, localPotential Ω (lam / 4) μ x ^ p < ∞ :=
      h8.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmono.trans_lt h))
    exact hiff.1 ⟨lam / 4, ⟨by linarith, hl4⟩, hfin⟩ lam ⟨hl0, hl1⟩

end BrOC
