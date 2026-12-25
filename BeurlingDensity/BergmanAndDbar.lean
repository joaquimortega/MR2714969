/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BeurlingDensity.BergmanAndDbar.TheoremAAux
import BeurlingDensity.BergmanAndDbar.TheoremBAux
import BeurlingDensity.BergmanAndDbar.TheoremBDiagAux
import BeurlingDensity.BergmanAndDbar.ProjectionAux
import BeurlingDensity.BergmanAndDbar.DualityAux

/-!
# M03 — Unified Delin–Berndtsson `∂̄`-engine, Theorems A & B, Bergman projection, and duality

From `BOC.hormander`, we prove the Delin–Berndtsson exponential-decay estimate for `L²`-minimal
solutions of `∂̄u = g` with compactly supported `g`, and derive:
1. **Theorem B** (Christ [4], p. 251): existence and off-diagonal exponential decay of the Bergman
   kernel `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ) - ε|z - ζ|}`, uniform in `m, M`, plus the diagonal lower
   bound `K(z, z) ≥ c e^{2φ(z)}` and uniform peak functions in `𝓕^p_φ` for all `1 ≤ p ≤ ∞`.
2. **Theorem A** (Christ [4], p. 251): weighted `L^p` `∂̄`-estimate `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ}‖_p`
   for all `1 ≤ p ≤ ∞`, uniform in `m, M` (via unit-square partition + local Cauchy transform +
   Delin–Berndtsson).
3. **Corollaries of Theorem B** (pp. 251–252): boundedness and reproducing property of the Bergman
   projection `P_φ : L^p_φ → 𝓕^p_φ` (`1 ≤ p ≤ ∞`), the Hahn–Banach `ℓ¹` reproducing formula, and
   the equivalence `IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ`.

See `blueprint/M03_BergmanAndDbar.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

noncomputable section

namespace BD

/-- Weighted `L²(e^{-2φ})` exponential decay for the minimal solution of `∂̄u = g` when `g` is
supported in `ball ζ₀ r₀` (Delin–Berndtsson trick via `BOC.hormander`). -/
theorem delin_berndtsson_decay (m M r₀ : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hr₀ : 0 < r₀) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume →
        (∀ z ∉ ball ζ₀ r₀, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
            ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) :=
  delin_berndtsson_decay_aux m M r₀ hm hmM hr₀

/-! ### Theorem B: Bergman kernel existence, decay, and uniform peak functions -/

/-- **Theorem B (Christ [4], p. 251):** Every bounded-Laplacian weight `(φ, μ)` has a Bergman
kernel `K` for `𝓕^2_φ` satisfying `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ) - ε |z - ζ|}`, with `C, ε > 0`
depending only on `m` and `M`. -/
theorem theoremB (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) :=
  theoremB_aux m M hm hmM

/-- Diagonal lower bound for the Bergman kernel: `K(z, z) ∈ ℝ` and `c e^{2φ(z)} ≤ Re K(z, z)`
uniformly in `z`, with `c > 0` depending only on `m, M`. -/
theorem bergmanKernel_diag_lower (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z : ℂ, c * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0 :=
  bergmanKernel_diag_lower_aux m M hm hmM

/-- Uniform peak functions in `𝓕^p_φ` (`1 ≤ p ≤ ∞`): there is `C > 0` (independent of `z`) such
that for every `z ∈ ℂ` there exists `f ∈ 𝓕^p_φ` with `f z = e^{φ(z)}` and `‖f‖_{φ,p} ≤ C`. -/
theorem exists_uniform_peak {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ z : ℂ, ∃ f : ℂ → ℂ,
      MemFock φ p f ∧ f z = (Real.exp (φ z) : ℂ) ∧ fockNorm φ p f ≤ C :=
  exists_uniform_peak_aux hφ hp

/-! ### Theorem A: Weighted `L^p` estimates for `∂̄` (Christ [4], p. 251) -/

/-- **Theorem A (Christ [4], p. 251):** For `0 < m ≤ Δφ ≤ M` and any `1 ≤ p ≤ ∞`, the equation
`∂̄u = f` has a weak solution on `ℂ` with `‖u e^{-φ}‖_{L^p} ≤ C ‖f e^{-φ}‖_{L^p}`, where `C`
depends only on `m` and `M`. -/
theorem theoremA (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume :=
  theoremA_aux m M hm hmM

/-! ### Bergman projection `P_φ` and `𝓕^∞` / `𝓕^{∞,0}` equivalence (pp. 251–252, 256, 259) -/

/-- **Corollary (1) of Theorem B (p. 251):** `P_φ` projects `L^p_φ` boundedly onto `𝓕^p_φ` for
every `1 ≤ p ≤ ∞`, and satisfies `P_φ f = f` for all `f ∈ 𝓕^p_φ`. -/
theorem bergmanProj_projects {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) :
    ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞), 1 ≤ p →
      (∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        MemFock φ p (bergmanProj φ K f) ∧
          fockNorm φ p (bergmanProj φ K f) ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume) ∧
      (∀ f : ℂ → ℂ, MemFock φ p f → bergmanProj φ K f = f) := by
  obtain ⟨C_B, ε, hC_B, hε, hbd⟩ := bergmanKernel_decay_of_isBergmanKernel m M hφ.hm hφ.hmM
  have hK_bd := hbd φ μ hφ K hK
  refine ⟨(C_B * (2 * Real.pi / ε ^ 2)).toNNReal, fun p hp ↦ ⟨fun f hf hfp ↦ ?_, fun f hf ↦ ?_⟩⟩
  · have hdiff := bergmanProj_differentiable hφ.subharmonic.continuous hK hC_B hε hK_bd hp hf hfp
    have hnorm := bergmanProj_fockNorm_le hφ.subharmonic.continuous hC_B hε hK_bd hp hf hdiff
    exact ⟨⟨hdiff, hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfp)⟩, hnorm⟩
  · ext z₀
    exact bergmanProj_eq_self_of_memFock_top hφ hK hC_B hε hK_bd
      (memFock_top_of_memFock hφ hp hf) z₀

/-- Pointwise exponential decay of the Bergman projection of the truncation of a function in
`𝓕^∞_φ` to a ball. -/
private lemma bergmanProj_ball_indicator_bound {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} {C_B ε B R : ℝ}
    (hC_B : 0 < C_B) (hε : 0 < ε) (hB : 0 ≤ B) (hR : 0 < R)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ)) {f : ℂ → ℂ}
    (hf_bd : ∀ w : ℂ, ‖f w‖ * Real.exp (-φ w) ≤ B) (z : ℂ) :
    ‖bergmanProj φ K ((ball 0 R).indicator f) z‖ * Real.exp (-φ z) ≤
      (C_B * B * (Real.pi * R ^ 2) * Real.exp (ε * R)) * Real.exp (-ε * ‖z‖) := by
  have he_le : ‖bergmanProj φ K ((ball 0 R).indicator f) z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal ((C_B * B * (Real.pi * R ^ 2) * Real.exp (ε * R)) * Real.exp (-ε * ‖z‖)) := by
    calc ‖bergmanProj φ K ((ball 0 R).indicator f) z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))
        ≤ (∫⁻ ζ, ‖((ball 0 R).indicator f) ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ₑ) *
            ENNReal.ofReal (Real.exp (-φ z)) := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ ζ, ‖((ball 0 R).indicator f) ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ₑ *
            ENNReal.ofReal (Real.exp (-φ z)) :=
          (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ ζ in ball (0 : ℂ) R, ‖f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ₑ *
            ENNReal.ofReal (Real.exp (-φ z)) := by
          rw [← lintegral_indicator measurableSet_ball]
          exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ ball (0 : ℂ) R <;> simp [hζ]
      _ ≤ ∫⁻ _ζ in ball (0 : ℂ) R,
            ENNReal.ofReal (C_B * B * Real.exp (-ε * (‖z‖ - R))) := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hζR : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
          have hdist : ‖z‖ - R ≤ dist z ζ := by
            have := dist_triangle z ζ 0; simp only [dist_zero_right] at this; linarith
          have h1 := mul_le_mul_of_nonneg_right (norm_mul_bergmanKernel_exp_le hK_bd f z ζ)
            (Real.exp_pos (-φ z)).le
          refine h1.trans ?_
          have he1 : Real.exp (φ z) * Real.exp (-φ z) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have he2 : Real.exp (-ε * dist ζ z) ≤ Real.exp (-ε * (‖z‖ - R)) :=
            Real.exp_le_exp.mpr (by rw [dist_comm]; nlinarith [hε.le])
          calc C_B * Real.exp (φ z) * (‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (-ε * dist ζ z)) *
                Real.exp (-φ z)
              = C_B * (Real.exp (φ z) * Real.exp (-φ z)) * (‖f ζ‖ * Real.exp (-φ ζ)) *
                  Real.exp (-ε * dist ζ z) := by ring
            _ ≤ C_B * 1 * B * Real.exp (-ε * (‖z‖ - R)) := by
                rw [he1]; gcongr; exact hf_bd ζ
            _ = _ := by ring
      _ = ENNReal.ofReal (C_B * B * Real.exp (-ε * (‖z‖ - R))) * volume (ball (0 : ℂ) R) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal ((C_B * B * (Real.pi * R ^ 2) * Real.exp (ε * R)) *
            Real.exp (-ε * ‖z‖)) := by
          rw [BOC.volume_ball_complex 0 hR.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show Real.exp (-ε * (‖z‖ - R)) = Real.exp (ε * R) * Real.exp (-ε * ‖z‖)
            by rw [← Real.exp_add]; congr 1; ring]; ring
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)] at he_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he_le

/-- Truncated Bergman projections approximate `f ∈ 𝓕^∞_φ` pointwise by functions in `𝓕^{∞,0}_φ`
with uniformly bounded `𝓕^∞_φ` norm. -/
theorem bergmanProj_indicator_approx {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {f : ℂ → ℂ} (hf : MemFock φ ∞ f) :
    ∃ C : ℝ≥0, (∀ R : ℝ, 0 < R →
      MemFockZero φ (bergmanProj φ K ((ball 0 R).indicator f)) ∧
      fockNorm φ ∞ (bergmanProj φ K ((ball 0 R).indicator f)) ≤ C * fockNorm φ ∞ f) ∧
      ∀ z : ℂ, Tendsto (fun R : ℝ ↦ bergmanProj φ K ((ball 0 R).indicator f) z)
        atTop (𝓝 (f z)) := by
  obtain ⟨C, hproj⟩ := bergmanProj_projects hφ hK
  obtain ⟨hproj_bd, hproj_rep⟩ := hproj ∞ le_top
  obtain ⟨C_B, ε, hC_B, hε, hbd⟩ := bergmanKernel_decay_of_isBergmanKernel m M hφ.hm hφ.hmM
  have hK_bd := hbd φ μ hφ K hK; have hφc := hφ.subharmonic.continuous
  set B_f : ℝ := (fockNorm φ ∞ f).toReal
  have hf_bd : ∀ w : ℂ, ‖f w‖ * Real.exp (-φ w) ≤ B_f := memFock_infty_pointwise_le hf
  refine ⟨C, fun R hR ↦ ?_, fun z ↦ ?_⟩
  · let fR_in : ℂ → ℂ := (ball 0 R).indicator f
    have hfR_meas : AEStronglyMeasurable fR_in volume :=
      hf.1.continuous.aestronglyMeasurable.indicator measurableSet_ball
    have hfR_lp : eLpNorm (fun w ↦ fR_in w * (Real.exp (-φ w) : ℂ)) ∞ volume ≤
        fockNorm φ ∞ f := by
      have hmeas : AEStronglyMeasurable (fun w ↦ fR_in w * (Real.exp (-φ w) : ℂ)) volume :=
        hfR_meas.mul (Complex.continuous_ofReal.comp hφc.neg.rexp).aestronglyMeasurable
      rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (ae_of_all _ fun w ↦ ?_)
      by_cases hw : w ∈ ball (0 : ℂ) R
      · simp only [fR_in, indicator_of_mem hw]
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_iSup (fun u ↦ ENNReal.ofReal (‖f u‖ * Real.exp (-φ u))) w
      · simp [fR_in, hw]
    obtain ⟨hmem, hnorm⟩ := hproj_bd fR_in hfR_meas (hfR_lp.trans_lt hf.2)
    refine ⟨⟨hmem, ?_⟩, hnorm.trans (mul_le_mul_of_nonneg_left hfR_lp zero_le)⟩
    let A_R : ℝ := C_B * B_f * (Real.pi * R ^ 2) * Real.exp (ε * R)
    have hbd_z : ∀ z : ℂ,
        ‖bergmanProj φ K fR_in z‖ * Real.exp (-φ z) ≤ A_R * Real.exp (-ε * ‖z‖) := fun z ↦
      bergmanProj_ball_indicator_bound hC_B hε (by positivity) hR hK_bd hf_bd z
    have hlim : Tendsto (fun z : ℂ ↦ A_R * Real.exp (-ε * ‖z‖)) (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ -ε * ‖z‖) (cocompact ℂ) atBot := by
        simp only [neg_mul]
        exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_norm_cocompact_atTop.const_mul_atTop hε)
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A_R
    exact squeeze_zero (fun z ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hbd_z hlim
  · rw [show f z = bergmanProj φ K f z by rw [hproj_rep f hf]]
    let bound : ℂ → ℝ := fun ζ ↦ (C_B * Real.exp (φ z) * B_f) * Real.exp (-ε * dist ζ z)
    have hKc : Continuous (fun ζ ↦ K z ζ) := by
      rw [show (fun ζ ↦ K z ζ) = fun ζ ↦ conj (K ζ z) from funext fun ζ ↦ hK.2.1 z ζ]
      exact Complex.continuous_conj.comp (hK.1 z).1.continuous
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun R ↦
        ((hf.1.continuous.aestronglyMeasurable.indicator measurableSet_ball).mul
          hKc.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp (hφc.const_mul (-2)).rexp).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun ζ ↦ ?_)
      (integrable_const_mul_exp_neg_dist _ z hε)
      (ae_of_all _ fun ζ ↦ ?_)
    · by_cases hζ : ζ ∈ ball (0 : ℂ) R
      · refine (norm_mul_bergmanKernel_exp_le hK_bd ((ball 0 R).indicator f) z ζ).trans ?_
        simp only [indicator_of_mem hζ]
        calc C_B * Real.exp (φ z) * (‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (-ε * dist ζ z))
            ≤ C_B * Real.exp (φ z) * (B_f * Real.exp (-ε * dist ζ z)) := by
              gcongr; exact hf_bd ζ
          _ = bound ζ := by dsimp only [bound]; ring
      · simp only [indicator_of_notMem hζ, zero_mul, norm_zero]; positivity
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨‖ζ‖ + 1, fun R hR ↦ ?_⟩)
      have hmem : ζ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
      simp [hmem]


private lemma exists_l1_reproducing_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f)
    (z : ℂ) :
    ∃ g : Γ → ℂ, (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ C ∧
      ∀ f : ℂ → ℂ, MemFock φ ∞ f →
        f z * (Real.exp (-φ z) : ℂ) = ∑' γ : Γ, g γ * f γ * (Real.exp (-φ γ) : ℂ) := by
  obtain ⟨g, hg_sum, hg_summ_norm, hrep_zero⟩ := exists_l1_reproducing_zero hfin hS z
  obtain ⟨K, hK⟩ := exists_isBergmanKernel hφ
  refine ⟨g, hg_sum, fun f hf ↦ ?_⟩
  obtain ⟨C₀, hC₀_approx, hpt_lim⟩ := bergmanProj_indicator_approx hφ hK hf
  let fn : ℕ → ℂ → ℂ := fun n ↦ bergmanProj φ K ((ball 0 ((n : ℝ) + 1)).indicator f)
  have hfn_rep : ∀ n : ℕ, fn n z * (Real.exp (-φ z) : ℂ) =
      ∑' γ : Γ, g γ * fn n γ * (Real.exp (-φ γ) : ℂ) := fun n ↦
    hrep_zero (fn n) (hC₀_approx ((n : ℝ) + 1) (by positivity)).1
  have hlhs_lim : Tendsto (fun n : ℕ ↦ fn n z * (Real.exp (-φ z) : ℂ)) atTop
      (𝓝 (f z * (Real.exp (-φ z) : ℂ))) :=
    ((hpt_lim z).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _
  have hfn_bd : ∀ n : ℕ, ∀ γ : Γ,
      ‖g γ * fn n γ * (Real.exp (-φ γ) : ℂ)‖ ≤
        ((C₀ : ℝ) * (fockNorm φ ∞ f).toReal) * ‖g γ‖ := fun n γ ↦ by
    have hnorm := (hC₀_approx ((n : ℝ) + 1) (by positivity)).2
    have h1 := (le_iSup (fun w ↦ ENNReal.ofReal (‖fn n w‖ * Real.exp (-φ w))) γ).trans hnorm
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hf.2.ne,
      ← ENNReal.ofReal_mul C₀.coe_nonneg] at h1
    have h1' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    rw [mul_assoc, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖g γ‖]
    exact mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
  have hrhs_lim : Tendsto (fun n : ℕ ↦ ∑' γ : Γ, g γ * fn n γ * (Real.exp (-φ γ) : ℂ)) atTop
      (𝓝 (∑' γ : Γ, g γ * f γ * (Real.exp (-φ γ) : ℂ))) :=
    tendsto_tsum_of_dominated_convergence (f := fun n γ ↦ g γ * fn n γ * (Real.exp (-φ γ) : ℂ))
      (hg_summ_norm.mul_left _) (fun γ ↦
        (((hpt_lim γ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul
          (g γ)).mul_const _) (Eventually.of_forall hfn_bd)
  exact tendsto_nhds_unique (hlhs_lim.congr fun n ↦ hfn_rep n) hrhs_lim

/-- Hahn–Banach `ℓ¹` reproducing formula (p. 259, extended to all `f ∈ 𝓕^∞_φ` via
`bergmanProj_indicator_approx`): if `Γ` is locally finite and sampling for `𝓕^{∞,0}_φ` with
constant `C`, then for each `z ∈ ℂ` there exist `g : Γ → ℂ` with `∑' γ, ‖g γ‖ ≤ C` such that
`f z e^{-φ z} = ∑' γ, g γ · f γ e^{-φ γ}` for every `f ∈ 𝓕^∞_φ`. -/
theorem exists_l1_reproducing_of_isSamplingZero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f) :
    ∀ z : ℂ, ∃ g : Γ → ℂ,
      (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ C ∧
      ∀ f : ℂ → ℂ, MemFock φ ∞ f →
        f z * (Real.exp (-φ z) : ℂ) = ∑' γ : Γ, g γ * f γ * (Real.exp (-φ γ) : ℂ) := fun z ↦ by
  let _ : TopologicalSpace Γ := ⊥
  have _ : DiscreteTopology Γ := ⟨rfl⟩
  exact exists_l1_reproducing_aux hφ hfin hS z

private lemma exists_maximal_separated_bd (Γ : Set ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Γ' ⊆ Γ, (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → δ ≤ dist a b) ∧
      ∀ γ ∈ Γ, ∃ γ' ∈ Γ', dist γ γ' < δ := by
  let S : Set (Set ℂ) := {A | A ⊆ Γ ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b}
  have hS_ne : (∅ : Set ℂ) ∈ S := ⟨empty_subset _, fun _ h ↦ h.elim⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hcS hs).1, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro a ⟨A, hAc, ha⟩ b ⟨B, hBc, hb⟩ hab
    rcases hc.total hAc hBc with hAB | hBA
    · exact (hcS hBc).2 a (hAB ha) b hb hab
    · exact (hcS hAc).2 a ha b (hBA hb) hab
  obtain ⟨Γ', _, hΓ'_max⟩ := zorn_subset_nonempty S hchain ∅ hS_ne
  refine ⟨Γ', hΓ'_max.prop.1, hΓ'_max.prop.2, fun γ hγ ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hmem : insert γ Γ' ∈ S := by
    refine ⟨Set.insert_subset_iff.mpr ⟨hγ, hΓ'_max.prop.1⟩, ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact hno b hb'
    · exact dist_comm b a ▸ hno a ha'
    · exact hΓ'_max.prop.2 a ha' b hb' hab
  have hγ_mem : γ ∈ Γ' := by
    have heq : insert γ Γ' = Γ' := (hΓ'_max.eq_of_subset hmem (Set.subset_insert _ _)).symm
    exact heq ▸ Set.mem_insert _ _
  have := hno γ hγ_mem
  rw [dist_self] at this
  linarith

/-- Equivalence of sampling for `𝓕^∞_φ` and `𝓕^{∞,0}_φ` (p. 256, simplified via
`exists_l1_reproducing_of_isSamplingZero`, NOTEBOOK N-11). -/
theorem isSampling_top_iff_zero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ := by
  constructor
  · rintro ⟨C, hC, hS⟩; exact ⟨C, hC, fun f hf ↦ (hS f hf.1).2⟩
  · rintro ⟨C, hC, hS⟩
    obtain ⟨C₁, hC₁, hLip⟩ := lemma1_lipschitz M 1 (lt_of_lt_of_le hφ.hm hφ.hmM) le_rfl
    set δ := min 1 (1 / (2 * (C : ℝ) * C₁))
    have hδ : 0 < δ := by positivity
    obtain ⟨Γ', hΓ'_sub, hΓ'_sep, hΓ'_near⟩ := exists_maximal_separated_bd Γ hδ
    have hS' : ∀ f : ℂ → ℂ, MemFockZero φ f →
        fockNorm φ ∞ f ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ' f := by
      intro f hf
      rcases eq_or_ne (seqNorm φ ∞ Γ' f) ∞ with htop | hfin
      · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (by positivity))]; exact le_top
      have hF_fin : fockNorm φ ∞ f < ∞ := hf.1.2
      have hseq_bound : seqNorm φ ∞ Γ f ≤ seqNorm φ ∞ Γ' f +
          ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := by
        simp only [seqNorm, ↓reduceIte]
        refine iSup₂_le fun γ hγ ↦ ?_
        obtain ⟨γ', hγ', hdist⟩ := hΓ'_near γ hγ
        have hosc := hLip φ μ m hφ ∞ le_top f hf.1 γ γ'
          (le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _)))
        simp only [Real.rpow_one, neg_one_mul] at hosc
        have hδ_bound : C₁ * (fockNorm φ ∞ f).toReal * dist γ γ' ≤
            (fockNorm φ ∞ f).toReal / (2 * (C : ℝ)) := by
          have h1 : δ ≤ 1 / (2 * (C : ℝ) * C₁) := min_le_right _ _
          calc C₁ * (fockNorm φ ∞ f).toReal * dist γ γ'
              ≤ C₁ * (fockNorm φ ∞ f).toReal * δ := by gcongr
            _ ≤ C₁ * (fockNorm φ ∞ f).toReal * (1 / (2 * (C : ℝ) * C₁)) := by gcongr
            _ = (fockNorm φ ∞ f).toReal / (2 * (C : ℝ)) := by field_simp
        have hle : ‖f γ‖ * Real.exp (-φ γ) ≤
            ‖f γ'‖ * Real.exp (-φ γ') + (fockNorm φ ∞ f).toReal / (2 * (C : ℝ)) := by
          linarith [(abs_le.mp hosc).2]
        calc ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))
            ≤ ENNReal.ofReal (‖f γ'‖ * Real.exp (-φ γ') +
                (fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := ENNReal.ofReal_le_ofReal hle
          _ ≤ ENNReal.ofReal (‖f γ'‖ * Real.exp (-φ γ')) +
                ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := ENNReal.ofReal_add_le
          _ ≤ (⨆ γ ∈ Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) +
                ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := by
              gcongr
              exact le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) γ' hγ'
      have hmain := (hS f hf).trans (mul_le_mul_of_nonneg_left hseq_bound zero_le)
      have hcancel : (C : ℝ≥0∞) * ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) =
          ENNReal.ofReal ((fockNorm φ ∞ f).toReal / 2) := by
        have hC0 : (C : ℝ) ≠ 0 := ne_of_gt hC
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
        congr 1; field_simp
      rw [mul_add, hcancel] at hmain
      have hmainR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin, ENNReal.ofReal_ne_top⟩)
        hmain
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at hmainR
      have hF_real : (fockNorm φ ∞ f).toReal ≤ 2 * (C : ℝ) * (seqNorm φ ∞ Γ' f).toReal := by
        linarith
      calc fockNorm φ ∞ f
          = ENNReal.ofReal (fockNorm φ ∞ f).toReal := (ENNReal.ofReal_toReal hF_fin.ne).symm
        _ ≤ ENNReal.ofReal (2 * (C : ℝ) * (seqNorm φ ∞ Γ' f).toReal) :=
            ENNReal.ofReal_le_ofReal hF_real
        _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ' f := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin,
              ← NNReal.coe_two, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    have hrep := exists_l1_reproducing_of_isSamplingZero hφ
      (fun R ↦ BOC.IsSeparated.finite_inter_ball ⟨δ, hδ, hΓ'_sep⟩ 0 R) hS'
    refine ⟨2 * C, by positivity, fun f hf ↦ ⟨fun h ↦ (h rfl).elim, ?_⟩⟩
    have hseq_mono : seqNorm φ ∞ Γ' f ≤ seqNorm φ ∞ Γ f := by
      simp only [seqNorm, ↓reduceIte]
      exact iSup₂_le fun γ hγ ↦
        le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) γ (hΓ'_sub hγ)
    simp only [fockNorm, ↓reduceIte]
    refine iSup_le fun z ↦ ?_
    obtain ⟨g, hg_sum, hg_rep⟩ := hrep z
    have hfz_eq := hg_rep f hf
    have hsumm : Summable fun γ' : Γ' ↦ ‖g γ' * f γ' * (Real.exp (-φ γ') : ℂ)‖ := by
      have hg_s := (ENNReal.summable_toReal (hg_sum.trans_lt ENNReal.coe_lt_top).ne).congr
        fun γ' ↦ ENNReal.toReal_ofReal (norm_nonneg _)
      refine Summable.of_norm_bounded (hg_s.mul_left (fockNorm φ ∞ f).toReal) fun γ' ↦ ?_
      rw [norm_norm, mul_assoc, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖g γ'‖]
      exact mul_le_mul_of_nonneg_right (memFock_infty_pointwise_le hf (γ' : ℂ)) (norm_nonneg _)
    have hpt_z : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
        (∑' γ' : Γ', ENNReal.ofReal ‖g γ'‖) * seqNorm φ ∞ Γ' f := by
      calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
          = ENNReal.ofReal ‖f z * (Real.exp (-φ z) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ = ENNReal.ofReal ‖∑' γ' : Γ', g γ' * f γ' * (Real.exp (-φ γ') : ℂ)‖ := by rw [hfz_eq]
        _ ≤ ENNReal.ofReal (∑' γ' : Γ', ‖g γ' * f γ' * (Real.exp (-φ γ') : ℂ)‖) :=
            ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsumm)
        _ = ∑' γ' : Γ', ENNReal.ofReal ‖g γ' * f γ' * (Real.exp (-φ γ') : ℂ)‖ :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm
        _ ≤ ∑' γ' : Γ', ENNReal.ofReal ‖g γ'‖ * seqNorm φ ∞ Γ' f := by
            refine tsum_le_tsum fun γ' ↦ ?_
            rw [mul_assoc, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) γ'.1 γ'.2
        _ = (∑' γ' : Γ', ENNReal.ofReal ‖g γ'‖) * seqNorm φ ∞ Γ' f := ENNReal.tsum_mul_right
    exact hpt_z.trans (mul_le_mul hg_sum hseq_mono zero_le zero_le)

end BD
