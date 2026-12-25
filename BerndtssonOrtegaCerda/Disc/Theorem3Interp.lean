/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Ohsawa
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Disc.Theorem3InterpAux

/-!
# M18(a) — Theorem 3(a): thin ⇒ interpolating in `F²_φ(𝔻)`

See `blueprint/M18_Theorem3.md`, part (a).
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- **Theorem 3(a).** -/
theorem theorem3a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThin φ Γ) : IsDiskInterpolating φ Γ := by
  intro c hc
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  obtain ⟨t₁, t₂, t₃, t₄, δ, h₁, h₁₂, h₂₃, h₃₄, h₄, hδ, hker⟩ := disc_thin_kernel hΓ hM ht
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  obtain ⟨hΓD, εs, hεs, hsepε⟩ := id hΓ
  set ε₀ : ℝ := min (εs / 2) (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀1 : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w := fun v hv w hw hne ↦
    le_trans (by linarith [min_le_left (εs / 2) (1 / 2)]) (hsepε v hv w hw hne)
  obtain ⟨hψs, hψlap, hψle, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ :=
    t3a_weight_spec hφ.contDiffOn hΓ hp h₄ hε₀ hε₀1 hsep
  set ψ := t3aWeight φ Γ (discProfile t₁ t₂ t₃ t₄) t₄
  obtain ⟨C, hC⟩ := t3a_exists_smooth_interpolant hφ hΓ hε₀ hε₀1 hsep
  obtain ⟨f, hfs, hfc, hfd, hfdbar, hfnorm, hfdbarnorm⟩ := hC c
  have hΩ : IsOpen (𝔻 \ Γ) := hΓ.isOpen_diff
  have hφc : ContinuousOn φ 𝔻 := hφ.contDiffOn.continuousOn
  have hf1 : ContDiffOn ℝ 1 f 𝔻 := hfs.of_le (by norm_num)
  have hf1Ω : ContDiffOn ℝ 1 f (𝔻 \ Γ) := hf1.mono sdiff_subset
  -- Step 5 of the blueprint: Ohsawa on `Ω = 𝔻 ∖ Γ` with `invLap ψ ≥ δ`.
  have hI : ∫⁻ z in 𝔻 \ Γ,
      ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞ := by
    refine (t3a_lintegral_dbar_le hΓD hsep hC₂ hfdbar).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hfdbarnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc))
  obtain ⟨U, hU, hUsol⟩ := ohsawa_on hΩ sdiff_subset hδ hψs
    (fun z hz ↦ by rw [hψlap z hz]; linarith [hker z hz.1])
    ((continuousOn_dbar hΩ hf1Ω).aestronglyMeasurable hΩ.measurableSet) hI
  have hUfin : ∫⁻ z in 𝔻 \ Γ,
      ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) < ∞ :=
    hU.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
  -- Step 6: Weyl's lemma on `Ω`, then removability at the points of `Γ`.
  have hfsol : IsWeakDbarSol (𝔻 \ Γ) f (dbar f) := isWeakDbarSol_of_contDiffOn hΩ hf1Ω
  have h0 : IsWeakDbarSol (𝔻 \ Γ) (f - U) 0 :=
    (hfsol.sub hUsol).congr hΩ (fun z _ ↦ by simp)
  obtain ⟨H, hH, hHae⟩ := h0.exists_holomorphic hΩ
  have hHae' : ∀ᵐ z ∂(volume.restrict (𝔻 \ Γ)), f z - U z = H z := hHae
  obtain ⟨h, hhd, hhc, hhH⟩ := t3a_exists_holo_of_removable hΓD hΩ hε₀ hε₀1 hsep hφc hC₁ hfd
    hH hHae' hUfin c hfc
  refine ⟨h, ⟨hhd, ?_⟩, hhc⟩
  -- Step 7: the norm.
  refine (t3a_bergmanNormSq_le_of_ae_eq hΓ.volume_eq_zero hφc hψle hfs.continuousOn hHae'
    hhH).trans_lt ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ?_, ENNReal.mul_lt_top (by simp) hUfin⟩
  exact hfnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc)

end BOC
