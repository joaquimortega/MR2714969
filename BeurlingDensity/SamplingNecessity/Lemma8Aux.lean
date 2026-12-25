/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits


/-!
# M11 auxiliary lemmas for Lemma 8

Helpers for `BD.lemma8` (p. 264): locally uniform convergence after adding `ε_j |z|²`, and the
exact Fock-shift weight identity (NOTEBOOK N-22). The normalization / uniform-convergence lemmas
used there live in `BD.CompactwiseLimits`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Adding `ε_j |z|²` with `ε_j → 0` preserves locally uniform convergence. -/
lemma tendstoLocallyUniformly_add_eps_sq {ps : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ} {ε : ℕ → ℝ}
    (hp : TendstoLocallyUniformly ps ψ atTop) (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun j z ↦ ps j z + ε j * ‖z‖ ^ 2) ψ atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hp ⊢
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hp := hp K hK
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro δ hδ
  have hpos : 0 < δ / 2 / (R ^ 2 + 1) := by positivity
  filter_upwards [hp (δ / 2) (by positivity), (Metric.tendsto_nhds.mp hε) _ hpos] with j hj hεj z hz
  have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR z hz) 2
  have h1 := hj z hz
  rw [Real.dist_eq] at h1 hεj ⊢
  rw [sub_zero] at hεj
  have h2 : |ε j * ‖z‖ ^ 2| < δ / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2)]
    calc |ε j| * ‖z‖ ^ 2 ≤ |ε j| * (R ^ 2 + 1) := by gcongr; linarith
      _ < δ / 2 / (R ^ 2 + 1) * (R ^ 2 + 1) := by gcongr
      _ = δ / 2 := by field_simp
  have : ψ z - (ps j z + ε j * ‖z‖ ^ 2) = (ψ z - ps j z) - ε j * ‖z‖ ^ 2 := by ring
  rw [this]
  calc _ ≤ |ψ z - ps j z| + |ε j * ‖z‖ ^ 2| := abs_sub _ _
    _ < δ := by linarith
/-- The entire correction factor `exp(-ε (2 ζ̄ z + |ζ|²))` of NOTEBOOK N-22. -/
def fockShift (ε : ℝ) (ζ : ℂ) (z : ℂ) : ℂ :=
  (ε : ℂ) * (2 * (starRingEnd ℂ ζ) * z + ((‖ζ‖ ^ 2 : ℝ) : ℂ))

lemma differentiable_fockShift (ε : ℝ) (ζ : ℂ) : Differentiable ℂ (fockShift ε ζ) := by
  unfold fockShift; fun_prop

/-- Exact pointwise weight identity (8.3) for the translated function with Fock shift factor. -/
lemma shifted_weight_identity {φ : ℂ → ℝ} {μ : Measure ℂ} (ζ : ℂ) (ε : ℝ) {q : ℂ → ℂ}
    (hq : ∀ z, (q z).re = phiTrans μ ζ z - φ (z + ζ)) (f : ℂ → ℂ) (z : ℂ) :
    ‖Complex.exp (q z - fockShift ε ζ z) * f (z + ζ)‖ * Real.exp (-(phiTrans μ ζ z + ε * ‖z‖ ^ 2))
      = ‖f (z + ζ)‖ * Real.exp (-(φ (z + ζ) + ε * ‖z + ζ‖ ^ 2)) := by
  have hre : (fockShift ε ζ z).re = ε * (2 * (z * starRingEnd ℂ ζ).re + ‖ζ‖ ^ 2) := by
    simp only [fockShift, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hn : ‖z + ζ‖ ^ 2 = ‖z‖ ^ 2 + ‖ζ‖ ^ 2 + 2 * (z * starRingEnd ℂ ζ).re := by
    simp only [Complex.sq_norm, Complex.normSq_add]
  rw [norm_mul, Complex.norm_exp, Complex.sub_re, hq z, hre, hn]
  rw [mul_right_comm _ ‖f (z + ζ)‖, ← Real.exp_add, mul_comm _ ‖f (z + ζ)‖]
  congr 1
  rw [Real.exp_eq_exp]
  ring

end BD
