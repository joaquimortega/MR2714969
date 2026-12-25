/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M18 (shared part) — local tools in the disc, transported by Möbius maps

See `blueprint/M18_Theorem3.md`, "Preliminaries common to (a) and (b)".
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Local holomorphic approximation of the weight on pseudo-hyperbolic discs (M07 transported by
`mobius w`): the constant depends only on `M` and `s`, not on the centre `w`. -/
theorem disc_local_holo_approx {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ w ∈ 𝔻, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < s} ∧ G w = 0 ∧
      ∀ z ∈ 𝔻, pseudoHyp w z < s → |φ z - φ w - 2 * (G z).re| ≤ C := by
  set R' : ℝ := (1 + s) / 2 with hR'_def
  have hsR' : s < R' := by rw [hR'_def]; linarith
  have hR'1 : R' < 1 := by rw [hR'_def]; linarith
  have hR'2 : 0 < 1 - R' ^ 2 := by nlinarith
  set M' : ℝ := M / (1 - R' ^ 2) ^ 2 with hM'_def
  refine ⟨16 * M' * s * R', fun w hw ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM w hw)
  have hball : ball (0 : ℂ) R' ⊆ 𝔻 := ball_subset_ball hR'1.le
  have hmobC : ContDiffOn ℝ 2 (mobius w) (ball (0 : ℂ) R') := fun z hz ↦
    (contDiffAt_mobius hw (hball hz)).contDiffWithinAt
  have hu : ContDiffOn ℝ 2 (φ ∘ mobius w) (ball (0 : ℂ) R') :=
    hφ.comp hmobC fun z hz ↦ mobius_mem_disc hw (hball hz)
  have hMu : ∀ z ∈ ball (0 : ℂ) R', |lap (φ ∘ mobius w) z| ≤ M' := by
    intro z hz
    have hzD := hball hz
    have hmz := mobius_mem_disc hw hzD
    have hinv := invLap_comp_mobius hw hzD (hφ.contDiffAt (isOpen_ball.mem_nhds hmz))
    unfold invLap at hinv
    have hz1 : ‖z‖ < R' := by simpa using hz
    have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_normSq_pos hzD
    have hle : 1 - R' ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have heq : lap (φ ∘ mobius w) z = invLap φ (mobius w z) / (1 - ‖z‖ ^ 2) ^ 2 := by
      rw [invLap, ← hinv]; field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 - ‖z‖ ^ 2) ^ 2), hM'_def]
    calc |invLap φ (mobius w z)| / (1 - ‖z‖ ^ 2) ^ 2 ≤ M / (1 - ‖z‖ ^ 2) ^ 2 := by
          gcongr; exact hM _ hmz
      _ ≤ M / (1 - R' ^ 2) ^ 2 := by gcongr
  obtain ⟨G, hGd, hG0, hGb⟩ := exists_local_holo_approx (a := 0) hs hsR' hu hMu
  refine ⟨G ∘ mobius w, ?_, ?_, ?_⟩
  · refine hGd.comp ((differentiableOn_mobius hw).mono (sep_subset _ _)) ?_
    rintro z ⟨-, hz⟩
    simpa [pseudoHyp] using hz
  · simp [mobius_self, hG0]
  · intro z hz hzs
    have h := hGb (mobius w z) (by simpa [pseudoHyp] using hzs)
    simpa [Function.comp, mobius_mobius hw hz, mobius_zero] using h

/-- Local weighted Bergman inequality in the disc:
`|h(w)|² e^{-φ(w)} (1 - |w|²) ≲ ∫_{ρ(w,z) < s} |h|² e^{-φ} / (1 - |z|²)`. -/
theorem disc_local_bergman {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 → ∀ w ∈ 𝔻,
      ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2)) ≤
        ENNReal.ofReal C * ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < s},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨K, hK⟩ := disc_local_holo_approx hφ hM hs hs1
  set A : ℝ := (1 + s) / (1 - s)
  have hA : 0 < A := by positivity
  set C : ℝ := 4 * (Real.exp K * A) / (Real.pi * s ^ 2) with hC_def
  refine ⟨C, by positivity, fun h hh w hw ↦ ?_⟩
  obtain ⟨G, hGd, hG0, hGb⟩ := hK w hw
  have hw2 := one_sub_normSq_pos hw
  set r : ℝ := s * (1 - ‖w‖ ^ 2) / 2 with hr_def
  have hr : 0 < r := by positivity
  set P : Set ℂ := {z ∈ 𝔻 | pseudoHyp w z < s}
  have hsub : ball w r ⊆ P := ball_subset_pseudoBall hw hs hs1
  set g : ℂ → ℂ := fun z ↦ h z * Complex.exp (-G z) with hg_def
  have hgd : DifferentiableOn ℂ g (ball w r) :=
    ((hh.mono (hsub.trans (sep_subset _ _))).mul (hGd.mono hsub).neg.cexp)
  have hB := norm_sq_le_lintegral_ball hr hgd
  have hgw : g w = h w := by simp [hg_def, hG0]
  rw [hgw] at hB
  set F : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2) with hF_def
  have hpt : ∀ z ∈ ball w r, ENNReal.ofReal (Real.exp (-φ w)) * ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp K * A * (1 - ‖w‖ ^ 2)) * ENNReal.ofReal (F z) := by
    intro z hz
    obtain ⟨hzD, hzs⟩ := hsub hz
    have hz2 := one_sub_normSq_pos hzD
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hb : φ z - φ w - 2 * (G z).re ≤ K := (abs_le.mp (hGb z hzD hzs)).2
    have hgz : ‖g z‖ ^ 2 = ‖h z‖ ^ 2 * Real.exp (-2 * (G z).re) := by
      rw [hg_def, norm_mul, Complex.norm_exp, mul_pow, sq (Real.exp _), ← Real.exp_add,
        neg_re]
      ring_nf
    have hexp : Real.exp (-φ w) * Real.exp (-2 * (G z).re) ≤ Real.exp K * Real.exp (-φ z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hcmp : 1 ≤ A * (1 - ‖w‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
      rw [le_div_iff₀ hz2, one_mul]
      exact (one_sub_normSq_comparable hw hzD hs1 hzs).2
    rw [hgz, hF_def]
    calc Real.exp (-φ w) * (‖h z‖ ^ 2 * Real.exp (-2 * (G z).re))
        = ‖h z‖ ^ 2 * (Real.exp (-φ w) * Real.exp (-2 * (G z).re)) * 1 := by ring
      _ ≤ ‖h z‖ ^ 2 * (Real.exp K * Real.exp (-φ z)) * (A * (1 - ‖w‖ ^ 2) / (1 - ‖z‖ ^ 2)) := by
          gcongr
      _ = Real.exp K * A * (1 - ‖w‖ ^ 2) * (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
          ring
  have hr2 : Real.pi * r ^ 2 = Real.pi * s ^ 2 / 4 * (1 - ‖w‖ ^ 2) ^ 2 := by
    rw [hr_def]; ring
  calc ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2))
      = ENNReal.ofReal (4 / (Real.pi * s ^ 2 * (1 - ‖w‖ ^ 2))) *
          (ENNReal.ofReal (Real.exp (-φ w)) * ENNReal.ofReal (Real.pi * r ^ 2 * ‖h w‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), hr2]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (4 / (Real.pi * s ^ 2 * (1 - ‖w‖ ^ 2))) *
          (ENNReal.ofReal (Real.exp (-φ w)) * ∫⁻ z in ball w r, ENNReal.ofReal (‖g z‖ ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (4 / (Real.pi * s ^ 2 * (1 - ‖w‖ ^ 2))) *
          ∫⁻ z in ball w r, ENNReal.ofReal (Real.exp (-φ w)) * ENNReal.ofReal (‖g z‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (4 / (Real.pi * s ^ 2 * (1 - ‖w‖ ^ 2))) *
          ∫⁻ z in ball w r, ENNReal.ofReal (Real.exp K * A * (1 - ‖w‖ ^ 2)) *
            ENNReal.ofReal (F z) := by
        gcongr 1
        exact setLIntegral_mono' measurableSet_ball hpt
    _ = ENNReal.ofReal C * ∫⁻ z in ball w r, ENNReal.ofReal (F z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), hC_def]
        congr 2
        field_simp
    _ ≤ ENNReal.ofReal C * ∫⁻ z in P, ENNReal.ofReal (F z) := by
        gcongr

end BOC
