/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.NonstrictDensity
import BeurlingDensity.InterpNecessity
import BeurlingDensity.SamplingNecessity.Lemma8Aux
import BeurlingDensity.SamplingNecessity.ReductionAux
import BeurlingDensity.SamplingNecessity.PointRemovalAux

/-!
# M11 — Strict necessary conditions for sampling (Section 7, Lemma 8, Theorem 1 necessity)

Formalization of §7 (p. 264):
- **Lemma 8** (`𝓕^∞_φ` sampling stability under `+ ε |z|²`, with the missing quadratic Fock shift
  factor restored, NOTEBOOK N-22), yielding Theorem 1 necessity for `p = ∞`;
- Point removal from a sampling sequence for `1 ≤ p < ∞` (using the nonexistence of a sequence that
  is both sampling and interpolating, via M08 + M10, NOTEBOOK N-23);
- Reduction of `1 ≤ p < ∞` sampling to `p = ∞` sampling via Lemma 3, division by
  `(z - λ₁)(z - λ₂)(z - λ₃)`, and Theorem 3, yielding Theorem 1 necessity for `1 ≤ p < ∞`.

See `blueprint/M11_SamplingNecessity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Lemma 8 (p. 264, NOTEBOOK N-22):** If `Γ` is a closed sampling sequence for `𝓕^∞_φ`, then
there exists `ε₀ > 0` such that `Γ` is sampling for `𝓕^∞_{φ + ε|z|²}` for all `0 < ε < ε₀`. -/
theorem lemma8 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsClosed Γ) (hS : IsSampling φ ∞ Γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsSampling (fun z ↦ φ z + ε * ‖z‖ ^ 2) ∞ Γ := by
  by_contra hcon
  push Not at hcon
  choose ε hε0 hεlt hεnot using fun j : ℕ ↦ hcon (1 / ((j : ℝ) + 1)) (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hε0 j).le) (fun j ↦ (hεlt j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  choose fs hfs_mem hfs_one hfs_Γ using fun j ↦
    exists_normalized_of_not_isSampling_top (hεnot j) j
  choose a ha_pos using fun j ↦ exists_point_of_fockNorm_one (hfs_one j)
  choose q hq_diff hq_re using fun j ↦ exists_translation_holo hφ (a j)
  let gs : ℕ → ℂ → ℂ := fun j z ↦ Complex.exp (q j z - fockShift (ε j) (a j) z) * fs j (z + a j)
  let ps : ℕ → ℂ → ℝ := fun j z ↦ phiTrans μ (a j) z + ε j * ‖z‖ ^ 2
  have hid : ∀ j z, ‖gs j z‖ * Real.exp (-ps j z) =
      ‖fs j (z + a j)‖ * Real.exp (-(φ (z + a j) + ε j * ‖z + a j‖ ^ 2)) := fun j z ↦
    shifted_weight_identity (a j) (ε j) (hq_re j) (fs j) z
  have hgs_diff : ∀ j, Differentiable ℂ (gs j) := fun j ↦
    ((hq_diff j).sub (differentiable_fockShift _ _)).cexp.mul
      ((hfs_mem j).1.comp (differentiable_id.add_const (a j)))
  have hgs_bd : ∀ j z, ‖gs j z‖ ≤ 1 * Real.exp (ps j z) := fun j z ↦ by
    have h1 := norm_mul_exp_le_one_of_fockNorm_one (hfs_one j) (z + a j)
    have h2 : ‖gs j z‖ * Real.exp (-ps j z) ≤ 1 := by rw [hid j z]; exact h1
    calc ‖gs j z‖ = (‖gs j z‖ * Real.exp (-ps j z)) * Real.exp (ps j z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (ps j z) := by gcongr
  have hgs_0 : ∀ j, 1 / 2 < ‖gs j 0‖ * Real.exp (-ps j 0) := fun j ↦ by
    rw [hid j 0]; simpa using ha_pos j
  have hgs_Γ : ∀ j, ∀ w ∈ (· - a j) '' Γ, ‖gs j w‖ * Real.exp (-ps j w) ≤ 1 / (j + 1 : ℝ) := by
    rintro j _ ⟨γ, hγ, rfl⟩
    rw [hid j, sub_add_cancel]
    exact hfs_Γ j γ hγ
  obtain ⟨σ₁, ψ, ν, hσ₁, hφ_loc₁, hψ⟩ := exists_subseq_phiTrans_tendsto hφ a
  obtain ⟨τ₂, Λ, hτ₂, hΛ_closed, hΓ_conv₂⟩ :=
    exists_subseq_tendstoCompactwise (fun j ↦ (· - a (σ₁ j)) '' Γ)
  have hσ₂ : StrictMono (σ₁ ∘ τ₂) := hσ₁.comp hτ₂
  have hps₂ : TendstoLocallyUniformly (fun j ↦ ps ((σ₁ ∘ τ₂) j)) ψ atTop :=
    tendstoLocallyUniformly_add_eps_sq (ε := fun j ↦ ε ((σ₁ ∘ τ₂) j))
      (tendstoLocallyUniformly_comp_strictMono hφ_loc₁ hτ₂)
      (hεlim.comp hσ₂.tendsto_atTop)
  obtain ⟨τ₃, g, hτ₃, hg_diff, hg_loc, hg_bd⟩ := exists_subseq_tendstoLocallyUniformly_fock
    hps₂ hψ.subharmonic.continuous (fun j ↦ hgs_diff ((σ₁ ∘ τ₂) j))
    (fun j z ↦ hgs_bd ((σ₁ ∘ τ₂) j) z)
  have hσ : StrictMono (σ₁ ∘ τ₂ ∘ τ₃) := hσ₁.comp (hτ₂.comp hτ₃)
  have hps : TendstoLocallyUniformly (fun j ↦ ps ((σ₁ ∘ τ₂ ∘ τ₃) j)) ψ atTop :=
    tendstoLocallyUniformly_comp_strictMono hps₂ hτ₃
  have hφ_loc : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a ((σ₁ ∘ τ₂ ∘ τ₃) j))) ψ atTop :=
    tendstoLocallyUniformly_comp_strictMono hφ_loc₁ (hτ₂.comp hτ₃)
  have hΓ_conv : TendstoCompactwise (fun j ↦ (· - a ((σ₁ ∘ τ₂ ∘ τ₃) j)) '' Γ) Λ :=
    tendstoCompactwise_comp hΓ_conv₂ hτ₃
  have hW : (Λ, ψ) ∈ WeakLimitSet μ Γ :=
    ⟨hΛ_closed, fun j ↦ a ((σ₁ ∘ τ₂ ∘ τ₃) j), hΓ_conv, hφ_loc⟩
  have hg_mem : MemFock ψ ∞ g := by
    refine ⟨hg_diff, ?_⟩
    simp only [fockNorm, ↓reduceIte]
    refine (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt (ENNReal.ofReal_lt_top (r := 1))
    calc ‖g z‖ * Real.exp (-ψ z)
        ≤ (1 * Real.exp (ψ z)) * Real.exp (-ψ z) := by gcongr; exact hg_bd z
      _ = 1 := by rw [one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hg_0 : 1 / 2 ≤ ‖g 0‖ * Real.exp (-ψ 0) := by
    have hg_lim0 : Tendsto (fun j ↦ ‖gs ((σ₁ ∘ τ₂ ∘ τ₃) j) 0‖) atTop (𝓝 ‖g 0‖) :=
      (hg_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0)).norm
    have hφ_lim0 : Tendsto (fun j ↦ Real.exp (-ps ((σ₁ ∘ τ₂ ∘ τ₃) j) 0)) atTop
        (𝓝 (Real.exp (-ψ 0))) :=
      ((hps.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0)).neg).rexp
    exact ge_of_tendsto (hg_lim0.mul hφ_lim0)
      (Eventually.of_forall fun j ↦ (hgs_0 ((σ₁ ∘ τ₂ ∘ τ₃) j)).le)
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Pi.zero_apply, norm_zero, zero_mul] at hg_0
    linarith
  have hδ : Tendsto (fun j ↦ 1 / (((σ₁ ∘ τ₂ ∘ τ₃) j : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have hg_vanish : ∀ l ∈ Λ, g l = 0 :=
    vanish_of_tendstoCompactwise_limit hΛ_closed hΓ_conv hg_diff hψ.subharmonic.continuous
      hg_loc hps hδ (fun j w hw ↦ hgs_Γ ((σ₁ ∘ τ₂ ∘ τ₃) j) w hw)
  exact hg_ne (((theorem3 hφ hΓ).mp hS) (Λ, ψ) hW g hg_mem hg_vanish)

/-- **Theorem 1, necessity for `p = ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^∞_φ`, then `Γ`
contains a uniformly separated subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_top_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hS : IsSampling φ ∞ Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := by
  obtain ⟨Γ', hsub, hsep, hS'⟩ := prop2 hφ le_top hS
  obtain ⟨ε₀, hε₀, h⟩ := lemma8 hφ (BOC.IsSeparated.isClosed hsep) hS'
  have hε : 0 < ε₀ / 2 := half_pos hε₀
  have hS_ε := h (ε₀ / 2) hε (half_lt_self hε₀)
  have hφε := isBoundedLapWeight_add_quadratic hφ hε.le
  have hcor := corollary2 hφε le_top hsep hS_ε
  have hmul := mul_lowerDensity_add_quadratic_le hφ hε.le Γ'
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  refine ⟨Γ', hsub, hsep, ?_⟩
  have hc0 : criticalDensity ≠ 0 := by
    simp [criticalDensity, Real.pi_pos]
  have hct : criticalDensity ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ε₀ / 2 / M) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : 0 < ε₀ / 2 / M := by positivity
    linarith
  calc criticalDensity = 1 * criticalDensity := (one_mul _).symm
    _ < ENNReal.ofReal (1 + ε₀ / 2 / M) * criticalDensity :=
        (ENNReal.mul_lt_mul_iff_left hc0 hct).mpr h1
    _ ≤ ENNReal.ofReal (1 + ε₀ / 2 / M) *
          lowerDensity (μ + ENNReal.ofReal (ε₀ / 2) • volume) Γ' := by gcongr
    _ ≤ lowerDensity μ Γ' := hmul

/-- No sequence is simultaneously sampling and interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`)
(consequence of Corollary 2 and Theorem 2 necessity, p. 264). -/
theorem not_isSampling_and_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (Γ : Set ℂ) :
    ¬ (IsSampling φ p Γ ∧ IsInterpolating φ p Γ) := by
  rintro ⟨hS, hI⟩
  obtain ⟨hsep, hup⟩ := theorem2_necessity hφ hp hI
  exact absurd (corollary2 hφ hp hsep hS |>.trans (lowerDensity_le_upperDensity μ Γ))
    (not_le.mpr hup)

/-- Point removal (p. 264, NOTEBOOK N-23): removing a single point from a sampling sequence for
`𝓕^p_φ` (`1 ≤ p < ∞`) yields another sampling sequence. -/
theorem isSampling_diff_singleton {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) (γ₀ : ℂ) :
    IsSampling φ p (Γ \ {γ₀}) :=
  isSampling_diff_singleton_of_not_interpolating hφ hp hp' hS
    (fun hI ↦ not_isSampling_and_isInterpolating hφ hp Γ ⟨hS, hI⟩) γ₀

/-- **Theorem 1, necessity for `1 ≤ p < ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^p_φ`, then
`Γ` is a finite union of uniformly separated sequences and contains a uniformly separated
subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) :
    IsFiniteUnionSeparated Γ ∧ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := by
  obtain ⟨Γ', hΓ'sub, hsep', hS'⟩ := prop2 hφ hp hS
  have hfin : IsFiniteUnionSeparated Γ := by
    refine (prop1 hφ hp hp' Γ).1 ?_
    obtain ⟨C, hC, hbd⟩ := hS
    refine ⟨C, fun f hf ↦ ?_⟩
    have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
    exact (ENNReal.inv_mul_le_iff hC0 ENNReal.coe_ne_top).1 ((hbd f hf).1 hp')
  have htop : IsSampling φ ∞ Γ' := by
    refine (theorem3 hφ (BOC.IsSeparated.isClosed hsep')).2 fun q hW ↦ ?_
    obtain ⟨Λ, ψ⟩ := q
    obtain ⟨hΛc, a, hconv, hψconv⟩ := hW
    obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hψconv
    obtain ⟨δ, hδ, hδsep⟩ := hsep'
    have hsepΛ : IsSeparated Λ := ⟨δ, hδ, isSeparated_of_tendstoCompactwise hΛc hconv
      (fun j x hx y hy hxy ↦ by
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        have hne : x' ≠ y' := fun h ↦ hxy (by rw [h])
        simpa [dist_sub_right] using hδsep x' hx' y' hy' hne)⟩
    have hSΛ := lemma3 hφ hp ⟨δ, hδ, hδsep⟩ hS' ⟨hΛc, a, hconv, hψconv⟩
    exact isUniquenessSet_top_of_isSampling hψ hp hp' hsepΛ hSΛ
      (fun Γ₁ hΓ₁ γ₀ ↦ isSampling_diff_singleton hψ hp hp' hΓ₁ γ₀)
  obtain ⟨Γ'', h1, h2, h3⟩ := theorem1_top_necessity hφ htop
  exact ⟨hfin, Γ'', h1.trans hΓ'sub, h2, h3⟩

end BD
