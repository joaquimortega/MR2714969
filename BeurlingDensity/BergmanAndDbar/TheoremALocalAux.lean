/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BeurlingDensity.BergmanAndDbar.TheoremABSharedAux
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# Local building blocks for Theorem A (`BeurlingDensity.BergmanAndDbar.TheoremALocalAux`)

Self-contained lemmas used by `TheoremAAux` to build, on each unit square, the local
`∂̄`-solution made of a cut-off Cauchy transform (`build_local_v`) and a Delin–Berndtsson
correction (`build_local_w`): cut-off functions, weighted comparison of `e^{-h}` with `e^{-φ}`,
Cauchy transform estimates, and the far/near field bounds for holomorphic functions.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Weighted comparison of `e^{-h}` with `e^{-φ}` -/

/-- If `φ - φ(c) - Re h` is bounded by `K` at `ζ`, then `|f e^{-h}| ≤ e^{K+φ(c)} |f e^{-φ}|`. -/
lemma norm_mul_cexp_neg_le {φ : ℂ → ℝ} {c : ℂ} {K : ℝ} {h : ℂ → ℂ} {ζ : ℂ} (f : ℂ → ℂ)
    (hζ : |φ ζ - φ c - (h ζ).re| ≤ K) :
    ‖f ζ * Complex.exp (-h ζ)‖ ≤ Real.exp (K + φ c) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ := by
  have hbd := (abs_le.mp hζ).2
  rw [norm_mul, Complex.norm_exp, neg_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-(h ζ).re) ≤ Real.exp (K + φ c) * Real.exp (-φ ζ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (by ring)

/-- If `φ - φ(c) - Re h` is bounded by `K` at `z`, then `|e^h| e^{-φ(z)} ≤ e^{K-φ(c)}`. -/
lemma norm_cexp_mul_exp_neg_le {φ : ℂ → ℝ} {c z : ℂ} {K : ℝ} {h : ℂ → ℂ}
    (hz : |φ z - φ c - (h z).re| ≤ K) :
    ‖Complex.exp (h z)‖ * Real.exp (-φ z) ≤ Real.exp (K - φ c) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).1])

/-- `L¹` version of `norm_mul_cexp_neg_le` for the datum `f e^{-h}` localised to `U`. -/
lemma lintegral_norm_indicator_mul_cexp_neg_le {φ : ℂ → ℝ} {c : ℂ} {K : ℝ} {U : Set ℂ}
    (hU : MeasurableSet U) {h : ℂ → ℂ} (f : ℂ → ℂ)
    (hhb : ∀ z ∈ U, |φ z - φ c - (h z).re| ≤ K) :
    ∫⁻ ζ, ‖U.indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ)) ζ‖ₑ ≤
      ENNReal.ofReal (Real.exp (K + φ c)) * ∫⁻ ζ in U, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
  calc ∫⁻ ζ, ‖U.indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ)) ζ‖ₑ
      = ∫⁻ ζ in U, ‖f ζ * Complex.exp (-h ζ)‖ₑ := by
        rw [← lintegral_indicator hU]
        exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ U <;> simp [hζ]
    _ ≤ ∫⁻ ζ in U, ENNReal.ofReal (Real.exp (K + φ c)) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
        refine setLIntegral_mono_ae' hU (ae_of_all _ fun ζ hζ ↦ ?_)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (norm_mul_cexp_neg_le f (hhb ζ hζ))
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### Cauchy transform estimates -/

/-- Away from the support `U ⊆ B(c, 3/4)` of `F`, the Cauchy transform is bounded by the `L¹`
norm of `F`, which here is assumed to be at most `D * A`. -/
lemma norm_cauchyTransform_le_of_far {F : ℂ → ℂ} {c z : ℂ} {U : Set ℂ} {D : ℝ} {A : ℝ≥0∞}
    (hU : U ⊆ ball c (3 / 4)) (hF : ∀ ζ ∉ U, F ζ = 0) (hFi : Integrable F) (hD : 0 ≤ D)
    (hL1 : ∫⁻ ζ, ‖F ζ‖ₑ ≤ ENNReal.ofReal D * A) (hA : A ≠ ∞) (hz : 1 ≤ dist z c) :
    ‖BOC.cauchyTransform F z‖ ≤ 4 / Real.pi * D * A.toReal := by
  have hpt : ∀ ζ, ‖F ζ / (z - ζ)‖ₑ ≤ 4 * ‖F ζ‖ₑ := fun ζ ↦ by
    by_cases hζ : ζ ∈ U
    · have hζc : dist ζ c < 3 / 4 := hU hζ
      have htri := dist_triangle z ζ c
      have hdzζ : (1 / 4 : ℝ) ≤ ‖z - ζ‖ := by rw [← dist_eq_norm]; linarith
      rw [div_eq_mul_inv, eNorm_mul, mul_comm, ← ofReal_norm, norm_inv,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by norm_num) (by linarith))) zero_le
    · simp [hF ζ hζ]
  have hnorm_int : ‖∫ ζ, F ζ / (z - ζ)‖ ≤ 4 * (∫⁻ ζ, ‖F ζ‖ₑ).toReal := by
    have h1 : ‖∫ ζ, F ζ / (z - ζ)‖ₑ ≤ ∫⁻ ζ, 4 * ‖F ζ‖ₑ :=
      (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
    rw [lintegral_const_mul' _ _ (by norm_num), ← ofReal_norm] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hFi.2.ne) h1
    rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      show (4 : ℝ≥0∞).toReal = 4 by norm_num] at h2
  have hF_toReal : (∫⁻ ζ, ‖F ζ‖ₑ).toReal ≤ D * A.toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hL1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] at hle
  rw [BOC.cauchyTransform, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (hnorm_int.trans (mul_le_mul_of_nonneg_left hF_toReal
    (by norm_num))) (by positivity)).trans_eq (by ring)

/-- The Cauchy transform at `z` is dominated, in `ℝ≥0∞`, by the `L¹` norm of `F/(z - ·)`. -/
lemma eNorm_cauchyTransform_le (F : ℂ → ℂ) (z : ℂ) :
    ‖BOC.cauchyTransform F z‖ₑ ≤ ENNReal.ofReal (1 / Real.pi) * ∫⁻ ζ, ‖F ζ / (z - ζ)‖ₑ := by
  rw [BOC.cauchyTransform, eNorm_mul, ← ofReal_norm, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le

/-- Domination of `∫ |F/(z - ·)|` for `F = 1_U f e^{-h}` by the truncated Cauchy kernel
`1_{B(0,3)}(w) / |w|` convolved with `|f| e^{-φ}`. -/
lemma lintegral_norm_div_le_kernel {φ : ℂ → ℝ} {c z : ℂ} {K : ℝ} {U : Set ℂ}
    (hU : MeasurableSet U) (hUb : U ⊆ ball c (3 / 4)) (hz : dist z c < 2) {h : ℂ → ℂ}
    (f : ℂ → ℂ) (hhb : ∀ ζ ∈ U, |φ ζ - φ c - (h ζ).re| ≤ K) :
    ∫⁻ ζ, ‖U.indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ)) ζ / (z - ζ)‖ₑ ≤
      ENNReal.ofReal (Real.exp (K + φ c)) * ∫⁻ ζ in U,
        (ball (0 : ℂ) 3).indicator (fun w ↦ ENNReal.ofReal ‖w‖⁻¹) (z - ζ) *
          ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
  calc ∫⁻ ζ, ‖U.indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ)) ζ / (z - ζ)‖ₑ
      = ∫⁻ ζ in U, ‖f ζ * Complex.exp (-h ζ) / (z - ζ)‖ₑ := by
        rw [← lintegral_indicator hU]
        exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ U <;> simp [hζ]
    _ ≤ ∫⁻ ζ in U, ENNReal.ofReal (Real.exp (K + φ c)) *
          ((ball (0 : ℂ) 3).indicator (fun w ↦ ENNReal.ofReal ‖w‖⁻¹) (z - ζ) *
            ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) := by
        refine setLIntegral_mono_ae' hU (ae_of_all _ fun ζ hζ ↦ ?_)
        have hdzζ : z - ζ ∈ ball (0 : ℂ) 3 := by
          rw [mem_ball, dist_zero_right, ← dist_eq_norm]
          have h2 : dist ζ c < 3 / 4 := hUb hζ
          linarith [dist_triangle_right z ζ c]
        have hreal : ‖f ζ * Complex.exp (-h ζ) / (z - ζ)‖ ≤
            Real.exp (K + φ c) * (‖z - ζ‖⁻¹ * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖) := by
          rw [norm_div, div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_right (norm_mul_cexp_neg_le f (hhb ζ hζ))
            (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by ring)
        simp only [indicator_of_mem hdzζ, ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The function `z ↦ -(∂̄η · C F)` is continuous when `F` is supported in `B̄(c, 3/4)` and
`∂̄η` vanishes on `B(c, 1)`. -/
lemma continuous_dbar_mul_cauchyTransform {F η : ℂ → ℂ} {c : ℂ} (hF : Integrable F)
    (hFs : tsupport F ⊆ closedBall c (3 / 4)) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη0 : ∀ z ∈ ball c 1, dbar η z = 0) :
    Continuous fun z ↦ -(dbar η z * BOC.cauchyTransform F z) := by
  have hCF_diff : DifferentiableOn ℂ (BOC.cauchyTransform F) (closedBall c (3 / 4))ᶜ :=
    BOC.differentiableOn_cauchyTransform hF (disjoint_compl_right.mono_left hFs)
  have hdbar_η_tsupp : tsupport (BOC.dbar η) ⊆ (closedBall c (3 / 4))ᶜ :=
    (show tsupport (BOC.dbar η) ⊆ (ball c 1)ᶜ from closure_minimal (fun z hz hmem ↦
      (Function.mem_support.mp hz) (by rw [← dbar_eq_boc_dbar]; exact hη0 z hmem))
      isOpen_ball.isClosed_compl).trans
      (compl_subset_compl.mpr (closedBall_subset_ball (by norm_num)))
  have h1 := BOC.continuous_mul_of_tsupport_subset
    (isClosed_closedBall (x := c) (ε := (3 / 4 : ℝ))).isOpen_compl hCF_diff.continuousOn
    (BOC.continuous_dbar (BOC.contDiff_one_of_top hη)) hdbar_η_tsupp
  rw [show (fun z ↦ -(dbar η z * BOC.cauchyTransform F z)) =
    fun z ↦ -(BOC.cauchyTransform F z * BOC.dbar η z) from by
      ext z; simp [dbar_eq_boc_dbar, mul_comm]]
  exact h1.neg

/-- For a smooth `η` with `F η = fk` and `C F` the Cauchy transform of `F`, the function `η · C F`
solves `∂̄ v = fk - g` with `g = -(∂̄η · C F)`. -/
lemma isWeakDbarSol_cutoff_mul_cauchyTransform {F fk η : ℂ → ℂ}
    (hCF_sol : IsWeakDbarSol univ (BOC.cauchyTransform F) F)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hFη : ∀ z, F z * η z = fk z) (hfk : Integrable fk)
    (hg : Continuous fun z ↦ -(dbar η z * BOC.cauchyTransform F z))
    (hg_cs : HasCompactSupport fun z ↦ -(dbar η z * BOC.cauchyTransform F z)) :
    IsWeakDbarSol univ (fun z ↦ η z * BOC.cauchyTransform F z)
      (fk - fun z ↦ -(dbar η z * BOC.cauchyTransform F z)) := by
  set CF := BOC.cauchyTransform F
  set g : ℂ → ℂ := fun z ↦ -(dbar η z * CF z)
  set v : ℂ → ℂ := fun z ↦ η z * CF z
  have hv_loc : LocallyIntegrableOn v univ := by
    rw [show v = fun z ↦ CF z * η z from by ext z; simp [v, mul_comm]]
    exact hCF_sol.1.mul_continuousOn hη.continuous.continuousOn isClosed_univ.isLocallyClosed
  have hfg_loc : LocallyIntegrableOn (fk - g) univ :=
    (hfk.sub (hg.integrable_of_hasCompactSupport hg_cs)).locallyIntegrable.locallyIntegrableOn _
  refine ⟨hv_loc, hfg_loc, fun α hα hαc _ ↦ ?_⟩
  let αt : ℂ → ℂ := fun z ↦ η z * α z
  have hweak := hCF_sol.2.2 αt (hη.mul hα) hαc.mul_left (subset_univ _)
  have hα1 := BOC.contDiff_one_of_top hα
  have hi_g : Integrable fun z ↦ (dbar η z * CF z) * α z := by
    rw [show (fun z ↦ (dbar η z * CF z) * α z) = fun z ↦ (-g z) * α z from by ext z; simp [g]]
    exact (hg.neg.mul hα1.continuous).integrable_of_hasCompactSupport hαc.mul_left
  have hi_v : Integrable fun z ↦ v z * dbar α z :=
    BOC.integrable_mul_dbar_of_locallyIntegrableOn hv_loc hα1 hαc (subset_univ _)
  have hi_fk : Integrable fun z ↦ fk z * α z := by
    obtain ⟨B_α, hB_α⟩ := hαc.isCompact.exists_bound_of_continuousOn hα1.continuous.continuousOn
    refine (hfk.norm.mul_const (max B_α 0)).mono'
      (hfk.aestronglyMeasurable.mul hα1.continuous.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hz : z ∈ tsupport α
    · exact (hB_α z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  have hd_αt : ∀ z, dbar αt z = dbar η z * α z + η z * dbar α z := fun z ↦ by
    rw [dbar_eq_boc_dbar, BOC.dbar_mul (hη.differentiable (by simp) z)
      (hα.differentiable (by simp) z), ← dbar_eq_boc_dbar, ← dbar_eq_boc_dbar]
  have heq1 : (fun z ↦ CF z * dbar αt z) =
      fun z ↦ (dbar η z * CF z) * α z + v z * dbar α z := by
    ext z; rw [hd_αt z]; simp only [v]; ring
  have heq2 : (fun z ↦ F z * αt z) = fun z ↦ fk z * α z := by
    ext z; rw [← hFη z]; simp only [αt]; ring
  rw [heq1, heq2, integral_add hi_g hi_v] at hweak
  rw [show (fun z ↦ (fk - g) z * α z) = fun z ↦ fk z * α z + (dbar η z * CF z) * α z from by
    ext z; simp only [g, Pi.sub_apply]; ring, integral_add hi_fk hi_g]
  linear_combination hweak

/-! ### Pointwise bounds for the local pieces -/

/-- Pointwise bound for `g = -(∂̄η · C F)` with `∂̄η = ∂̄χ · e^h`. -/
lemma norm_dbar_cutoff_mul_exp_neg_le {φ : ℂ → ℝ} {z : ℂ} {K₀ B A E : ℝ} {a e C : ℂ}
    (ha : ‖a‖ ≤ B) (he : ‖e‖ * Real.exp (-φ z) ≤ Real.exp (K₀ - E))
    (hC : ‖C‖ ≤ 4 / Real.pi * Real.exp (K₀ + E) * A) :
    ‖-(a * e * C)‖ * Real.exp (-φ z) ≤ 4 / Real.pi * B * Real.exp (2 * K₀) * A := by
  have hexp_cancel : Real.exp (K₀ - E) * Real.exp (K₀ + E) = Real.exp (2 * K₀) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖-(a * e * C)‖ * Real.exp (-φ z)
      = ‖a‖ * (‖e‖ * Real.exp (-φ z)) * ‖C‖ := by simp only [norm_neg, norm_mul]; ring
    _ ≤ B * Real.exp (K₀ - E) * (4 / Real.pi * Real.exp (K₀ + E) * A) := by
        have hB : 0 ≤ B := (norm_nonneg _).trans ha
        gcongr
    _ = _ := by rw [← hexp_cancel]; ring

/-- Pointwise bound for `v = χ e^h · C F` in `ℝ≥0∞`. -/
lemma eNorm_cutoff_mul_exp_mul_le {φ : ℂ → ℝ} {z : ℂ} {K₀ E : ℝ} {χ e C : ℂ} {I : ℝ≥0∞}
    (hχ : ‖χ‖ ≤ 1)
    (he : ‖e‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤ ENNReal.ofReal (Real.exp (K₀ - E)))
    (hC : ‖C‖ₑ ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (Real.exp (K₀ + E)) * I)) :
    ‖χ * e * C‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) * I := by
  have hc_eq : ENNReal.ofReal (Real.exp (K₀ - E)) *
      (ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (Real.exp (K₀ + E))) =
      ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; rw [mul_left_comm, ← Real.exp_add]
    simp only [show (K₀ - E) + (K₀ + E) = 2 * K₀ by ring]; ring
  calc ‖χ * e * C‖ₑ * ENNReal.ofReal (Real.exp (-φ z))
      = ‖χ‖ₑ * (‖e‖ₑ * ENNReal.ofReal (Real.exp (-φ z))) * ‖C‖ₑ := by
        simp only [eNorm_mul]; ring
    _ ≤ 1 * ENNReal.ofReal (Real.exp (K₀ - E)) *
          (ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (Real.exp (K₀ + E)) * I)) := by
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hχ
    _ = _ := by rw [← hc_eq]; ring

/-! ### The Delin–Berndtsson correction: bounds and gluing -/

/-- `L²` bound for a function vanishing off `B(c, 3)` with `|g| e^{-φ} ≤ D`. -/
lemma lintegral_sq_mul_exp_le_of_bound {φ : ℂ → ℝ} {c : ℂ} {D : ℝ} {g : ℂ → ℂ}
    (hg_supp : ∀ z ∉ ball c 3, g z = 0) (hg_bd : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ D) :
    ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
      ENNReal.ofReal (Real.pi * 9 * D ^ 2) := by
  have h := lintegral_sq_mul_exp_le_of_ball (φ := φ) (c := c) (r := 3) (D := D ^ 2)
    (by norm_num) hg_supp fun z _ ↦ by
      rw [show ‖g z‖ ^ 2 * Real.exp (-2 * φ z) = (‖g z‖ * Real.exp (-φ z)) ^ 2 by
        rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf]
      exact pow_le_pow_left₀ (by positivity) (hg_bd z) 2
  convert h using 3; ring

/-- The localised datum `e^{-h} g` is continuous with compact support in `B̄(c, 2)`. -/
lemma cexp_neg_mul_props {c : ℂ} {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball c 5))
    (hg_cont : Continuous g) (hg_supp : ∀ z ∉ closedBall c 2, g z = 0) :
    Continuous (fun ζ ↦ Complex.exp (-h ζ) * g ζ) ∧
      HasCompactSupport (fun ζ ↦ Complex.exp (-h ζ) * g ζ) ∧
      tsupport (fun ζ ↦ Complex.exp (-h ζ) * g ζ) ⊆ closedBall c 2 := by
  have hg_tsupp : tsupport g ⊆ closedBall c 2 :=
    closure_minimal (fun ζ hζ ↦ by by_contra hm'; exact hζ (hg_supp ζ hm')) isClosed_closedBall
  have hts : tsupport (fun ζ ↦ Complex.exp (-h ζ) * g ζ) ⊆ closedBall c 2 :=
    tsupport_mul_subset_right.trans hg_tsupp
  have hcont : Continuous (fun ζ ↦ Complex.exp (-h ζ) * g ζ) :=
    BOC.continuous_mul_of_tsupport_subset isOpen_ball hh.neg.cexp.continuousOn hg_cont
      (hg_tsupp.trans (closedBall_subset_ball (by norm_num)))
  have hcs : HasCompactSupport (fun ζ ↦ Complex.exp (-h ζ) * g ζ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c 2) fun ζ hζ ↦ by
      by_contra hm'; exact hζ (by simp [hg_supp ζ hm'])
  exact ⟨hcont, hcs, hts⟩

/-- Pointwise sup bound for the localised datum `e^{-h} g`. -/
lemma norm_cexp_neg_mul_le {φ : ℂ → ℝ} {c : ℂ} {K₀ D : ℝ} {h g : ℂ → ℂ}
    (hhb : ∀ z ∈ ball c 5, |φ z - φ c - (h z).re| ≤ K₀)
    (hg_supp : ∀ z ∉ closedBall c 2, g z = 0) (hg_bd : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ D)
    (ζ : ℂ) : ‖Complex.exp (-h ζ) * g ζ‖ ≤ Real.exp (K₀ + φ c) * D := by
  by_cases hζ : ζ ∈ closedBall c 2
  · have hexp : Real.exp (-(h ζ).re) ≤ Real.exp (K₀ + φ c - φ ζ) :=
      Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (hhb ζ (closedBall_subset_ball (by norm_num) hζ))).2])
    rw [norm_mul, Complex.norm_exp, neg_re]
    calc Real.exp (-(h ζ).re) * ‖g ζ‖
        ≤ Real.exp (K₀ + φ c) * (‖g ζ‖ * Real.exp (-φ ζ)) :=
          (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq
            (by rw [sub_eq_add_neg, Real.exp_add]; ring)
      _ ≤ Real.exp (K₀ + φ c) * D :=
          mul_le_mul_of_nonneg_left (hg_bd ζ) (Real.exp_pos _).le
  · have hD : 0 ≤ D := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hg_bd ζ)
    rw [hg_supp ζ hζ, mul_zero, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le hD

/-- Near-field bound: if `H = w₀ - w̃` a.e. on `B(c, 5)`, with `H` holomorphic, `w̃` continuous with
`|w̃| e^{-φ} ≤ T` and `w₀` bounded in `L²` on unit balls by `X₀`, then
`|w̃ + H| e^{-φ} ≤ C_pt (X₀ + √π T) + T` on `B(c, 4)`. -/
lemma norm_add_mul_exp_neg_le_of_near_field {φ : ℂ → ℝ} {c z : ℂ} {C_pt X₀ T : ℝ} {w₀ wt H : ℂ → ℂ}
    (hpt : LocalL2PointBound φ C_pt) (hC : 0 ≤ C_pt) (hX₀ : 0 ≤ X₀) (hT : 0 ≤ T)
    (hφ : Continuous φ) (hz : dist z c < 4) (hH : DifferentiableOn ℂ H (ball c 5))
    (hwt_cont : ContinuousOn wt (ball c 5))
    (hwt_bd : ∀ y ∈ ball c 5, ‖wt y‖ * Real.exp (-φ y) ≤ T)
    (hw₀_L2 : ∀ y : ℂ, eLpNorm (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) 2
      (volume.restrict (ball y 1)) ≤ ENNReal.ofReal X₀)
    (hae : ∀ᵐ w ∂(volume.restrict (ball c 5)), H w = w₀ w - wt w) :
    ‖wt z + H z‖ * Real.exp (-φ z) ≤ C_pt * (X₀ + Real.sqrt Real.pi * T) + T := by
  have hz5 : z ∈ ball c 5 := mem_ball.mpr (by linarith)
  have hsub : ball z 1 ⊆ ball c 5 := fun w hw ↦ by
    rw [mem_ball] at hw ⊢; linarith [dist_triangle w z c]
  have hae_z : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
      (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) - (fun w ↦ wt w * (Real.exp (-φ w) : ℂ)) :=
    (ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun w hw ↦ by
      dsimp only [Pi.sub_apply]; rw [hw, sub_mul]
  have hexp_c : ContinuousOn (fun w ↦ (Real.exp (-φ w) : ℂ)) (ball z 1) :=
    (Complex.continuous_ofReal.comp hφ.neg.rexp).continuousOn
  have hm_wt : AEStronglyMeasurable (fun w ↦ wt w * (Real.exp (-φ w) : ℂ))
      (volume.restrict (ball z 1)) :=
    ((hwt_cont.mono hsub).mul hexp_c).aestronglyMeasurable measurableSet_ball
  have hwt_L2 : eLpNorm (fun w ↦ wt w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball z 1)) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * T ^ 2)) := by
    refine eLpNorm_two_le_ofReal_sqrt_of_lintegral_le hm_wt (by positivity) ?_
    calc ∫⁻ w in ball z 1, ‖wt w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _w in ball z 1, ENNReal.ofReal (T ^ 2) := by
          refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun w hw ↦ ?_)
          rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hwt_bd w (hsub hw)
      _ = ENNReal.ofReal (T ^ 2) * volume (ball z 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.pi * T ^ 2) := by
          rw [BOC.volume_ball_complex z zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htri : eLpNorm ((fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) -
      (fun w ↦ wt w * (Real.exp (-φ w) : ℂ))) 2 (volume.restrict (ball z 1)) ≤
      ENNReal.ofReal (X₀ + Real.sqrt (Real.pi * T ^ 2)) := by
    rw [ENNReal.ofReal_add hX₀ (Real.sqrt_nonneg _)]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hw₀_L2 z) hwt_L2)
  have hH_le := norm_mul_exp_le_of_eLpNorm_le hpt hC (by positivity) (hH.mono hsub) hae_z htri
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT] at hH_le
  calc ‖wt z + H z‖ * Real.exp (-φ z)
      ≤ ‖H z‖ * Real.exp (-φ z) + ‖wt z‖ * Real.exp (-φ z) :=
        (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le).trans_eq (by ring)
    _ ≤ _ := by linarith [hH_le, hwt_bd z hz5]

/-- `e^h · C(e^{-h} g)` is a weak `∂̄`-solution of `∂̄ w = g` on `B(c, 5)`. -/
lemma isWeakDbarSol_cexp_mul_cauchyTransform {c : ℂ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball c 5)) (hg_cont : Continuous g)
    (hg_supp : ∀ z ∉ closedBall c 2, g z = 0) :
    BOC.IsWeakDbarSol (ball c 5)
      (fun z ↦ Complex.exp (h z) * BOC.cauchyTransform (fun ζ ↦ Complex.exp (-h ζ) * g ζ) z) g := by
  obtain ⟨hG_cont, hG_cs, hG_ts⟩ := cexp_neg_mul_props hh hg_cont hg_supp
  set G : ℂ → ℂ := fun ζ ↦ Complex.exp (-h ζ) * g ζ
  have hw_cont : ContinuousOn
      (fun z ↦ Complex.exp (h z) * BOC.cauchyTransform G z) (ball c 5) :=
    hh.cexp.continuousOn.mul (BOC.continuous_cauchyTransform hG_cont hG_cs).continuousOn
  refine ⟨hw_cont.locallyIntegrableOn measurableSet_ball,
    hg_cont.continuousOn.locallyIntegrableOn measurableSet_ball, fun α hα hαc hs ↦ ?_⟩
  let αt : ℂ → ℂ := fun z ↦ Complex.exp (h z) * α z
  have hαt_cd : ContDiff ℝ (⊤ : ℕ∞) αt :=
    BOC.contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
      (((hh.cexp.contDiffOn isOpen_ball).restrict_scalars ℝ).mul hα.contDiffOn)
      (tsupport_mul_subset_right.trans hs)
  have hweak := (BOC.isWeakDbarSol_cauchyTransform hG_cont hG_cs).2.2
    αt hαt_cd hαc.mul_left (subset_univ _)
  have hd_αt : ∀ z, BOC.dbar αt z = Complex.exp (h z) * BOC.dbar α z := fun z ↦ by
    by_cases hz : z ∈ ball c 5
    · have he_d : DifferentiableAt ℂ (fun w ↦ Complex.exp (h w)) z :=
        hh.cexp.differentiableAt (isOpen_ball.mem_nhds hz)
      rw [BOC.dbar_mul (he_d.restrictScalars ℝ) (hα.differentiable (by simp) z),
        BOC.dbar_eq_zero_of_differentiableAt he_d, zero_mul, zero_add]
    · rw [BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun hm' ↦
        hz (hs (tsupport_mul_subset_right hm'))),
        BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun hm' ↦ hz (hs hm'))]
      simp [BOC.dbar]
  have heq1 : (fun z ↦ BOC.cauchyTransform G z * BOC.dbar αt z) =
      fun z ↦ Complex.exp (h z) * BOC.cauchyTransform G z * BOC.dbar α z := by
    ext z; rw [hd_αt z]; ring
  have heq2 : (fun z ↦ G z * αt z) = fun z ↦ g z * α z := by
    ext z
    calc Complex.exp (-h z) * g z * (Complex.exp (h z) * α z)
        = (Complex.exp (-h z) * Complex.exp (h z)) * (g z * α z) := by ring
      _ = g z * α z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rwa [heq1, heq2] at hweak

/-- Sup bound for the near-field corrector `e^h · C(e^{-h} g)` on `B(c, 5)`. -/
lemma norm_cexp_mul_cauchyTransform_le {φ : ℂ → ℝ} {c z : ℂ} {K₀ D : ℝ} {h G : ℂ → ℂ}
    (hhz : |φ z - φ c - (h z).re| ≤ K₀) (hz : z ∈ ball c 5)
    (hG_bd : ∀ ζ, ‖G ζ‖ ≤ Real.exp (K₀ + φ c) * D)
    (hG_ts : tsupport G ⊆ closedBall c 2) :
    ‖Complex.exp (h z) * BOC.cauchyTransform G z‖ * Real.exp (-φ z) ≤
      20 * Real.exp (2 * K₀) * D := by
  have hCF := BOC.norm_cauchyTransform_le hG_bd
    (hG_ts.trans (closedBall_subset_closedBall (by norm_num))) (ball_subset_closedBall hz)
  have hexp_z : Real.exp ((h z).re - φ z) ≤ Real.exp (K₀ - φ c) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hhz).1])
  have hexp_c : Real.exp (K₀ - φ c) * Real.exp (K₀ + φ c) = Real.exp (2 * K₀) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [norm_mul, Complex.norm_exp, mul_assoc, mul_comm (‖BOC.cauchyTransform G z‖),
    ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  exact (mul_le_mul hexp_z hCF (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [← hexp_c]; ring)

/-- Gluing: if `N = w₀` a.e. on `B(c, 5)` and `Fa = w₀` a.e. off `B̄(c, 3)`, then the function equal
to `N` on `B(c, 4)` and to `Fa` elsewhere agrees with `w₀` almost everywhere. -/
lemma ae_eq_ite_ball_of_ae_eq {c : ℂ} {w₀ N Fa : ℂ → ℂ}
    (hN : N =ᵐ[volume.restrict (ball c 5)] w₀)
    (hF : Fa =ᵐ[volume.restrict (closedBall c 3)ᶜ] w₀) :
    (fun z ↦ if dist z c < 4 then N z else Fa z) =ᵐ[volume] w₀ := by
  have h1 : ∀ᵐ z ∂(volume.restrict (ball c 4)), (if dist z c < 4 then N z else Fa z) = w₀ z := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (4 : ℝ) ≤ 5))
        hN] with z hz hHn
    simp only [mem_ball.mp hz, ↓reduceIte, hHn]
  have h2 : ∀ᵐ z ∂(volume.restrict (ball c 4)ᶜ), (if dist z c < 4 then N z else Fa z) = w₀ z := by
    have hsub : (ball c 4)ᶜ ⊆ (closedBall c 3)ᶜ := fun z hz ↦ by
      rw [mem_compl_iff, mem_ball, not_lt] at hz
      rw [mem_compl_iff, mem_closedBall, not_le]; linarith
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,
      ae_restrict_of_ae_restrict_of_subset hsub hF] with z hz hHf
    simp only [show ¬ dist z c < 4 from by simpa [mem_ball] using hz, ↓reduceIte, hHf]
  rw [Filter.EventuallyEq, ae_iff,
    (Set.inter_union_compl {z | (if dist z c < 4 then N z else Fa z) ≠ w₀ z} (ball c 4)).symm,
    measure_union_null]
  · rwa [← Measure.restrict_apply' measurableSet_ball, ← ae_iff]
  · rwa [← Measure.restrict_apply' measurableSet_ball.compl, ← ae_iff]

/-! ### Auxiliary facts for the local construction -/

/-- A holomorphic `h` on `B(c, 5)` with `|φ - φ(c) - Re h| ≤ 480 M` there, for `C²` weights with
`|Δφ| ≤ M`. -/
lemma exists_holo_approx_radius_five {M : ℝ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbounds : ∀ z, |paperLap φ z| ≤ M) (c : ℂ) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c 5) ∧
      ∀ z ∈ ball c 5, |φ z - φ c - (h z).re| ≤ 480 * M := by
  obtain ⟨h, hh, -, hb⟩ := exists_holo_approx (R := 5) (R' := 6) (by norm_num) (by norm_num)
    hφ hbounds c
  refine ⟨h, hh, fun z hz ↦ ?_⟩
  simpa only [show (16 : ℝ) * M * 5 * 6 = 480 * M by ring] using hb z hz

/-- Measurability of the localised datum `1_U f e^{-h}`. -/
lemma aestronglyMeasurable_indicator_mul_cexp_neg {c : ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hUb : U ⊆ ball c 5) {h f : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball c 5))
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (U.indicator fun ζ ↦ f ζ * Complex.exp (-h ζ)) volume :=
  (aestronglyMeasurable_indicator_iff hU).mpr
    ((hf.mono_measure Measure.restrict_le_self).mul
      ((hh.neg.cexp.continuousOn.mono hUb).aestronglyMeasurable hU))

/-- On `U`, where the cut-off is `1`, the localised datum times the cut-off weight `χ e^h` is
`1_U f`. -/
lemma indicator_mul_cexp_neg_mul_cutoff {U : Set ℂ} {χ f h : ℂ → ℂ} (hχ : ∀ z ∈ U, χ z = 1)
    (z : ℂ) :
    U.indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ)) z * (χ z * Complex.exp (h z)) =
      U.indicator f z := by
  by_cases hz : z ∈ U
  · simp only [indicator_of_mem hz, hχ z hz, one_mul]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · simp [hz]

/-- The topological support of an indicator function lies in the closed ball containing the set. -/
lemma tsupport_indicator_subset_closedBall {c : ℂ} {r : ℝ} {U : Set ℂ} (hU : U ⊆ ball c r)
    (F : ℂ → ℂ) : tsupport (U.indicator F) ⊆ closedBall c r :=
  closure_minimal (fun z hz ↦ by
    by_contra hz'; apply hz
    exact indicator_of_notMem (fun h ↦ hz' (ball_subset_closedBall (hU h))) F) isClosed_closedBall

/-- Far-field part of the Delin–Berndtsson correction: away from `B̄(c, 3)` the solution `w₀` of
`∂̄ w₀ = g` is holomorphic, and the holomorphic representative `H` satisfies the pointwise bound
`C_pt e^{ε - ε|z - c|} √R` (times `e^{φ}`). -/
lemma exists_far_field {φ : ℂ → ℝ} {c : ℂ} {ε C_pt R : ℝ} {g w₀ : ℂ → ℂ}
    (hpt : LocalL2PointBound φ C_pt) (hC : 0 ≤ C_pt) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hφ : Continuous φ) (hw₀_sol : IsWeakDbarSol univ w₀ g)
    (hg_supp3 : ∀ z ∉ ball c 3, g z = 0)
    (hdecay : ∫⁻ w, ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) ≤
      ENNReal.ofReal R) :
    ∃ H : ℂ → ℂ, (∀ᵐ z ∂(volume.restrict (closedBall c 3)ᶜ), w₀ z = H z) ∧
      ∀ z, 4 ≤ dist z c → ‖H z‖ * Real.exp (-φ z) ≤
        C_pt * (Real.exp (ε - ε * dist z c) * Real.sqrt R) := by
  have hw₀_meas : AEStronglyMeasurable w₀ volume := by
    have := hw₀_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hw₀_far : BOC.IsWeakDbarSol (closedBall c 3)ᶜ w₀ 0 :=
    (((isWeakDbarSol_iff_boc _ _ _).mp hw₀_sol).mono (subset_univ _)).congr
      isClosed_closedBall.isOpen_compl
      fun z hz ↦ hg_supp3 z fun hm' ↦ hz (ball_subset_closedBall hm')
  obtain ⟨H, hH_diff, hH_ae⟩ := hw₀_far.exists_holomorphic isClosed_closedBall.isOpen_compl
  refine ⟨H, hH_ae, fun z hz ↦ ?_⟩
  have hsub : ball z 1 ⊆ (closedBall c 3)ᶜ := fun w hw ↦ by
    rw [mem_compl_iff, mem_closedBall, not_le]
    have htri := dist_triangle z w c
    rw [dist_comm z w] at htri; linarith [mem_ball.mp hw]
  have hae_z : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
      fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ) :=
    (ae_restrict_of_ae_restrict_of_subset hsub hH_ae).mono fun _ hw ↦ by simp only [hw]
  exact norm_mul_exp_neg_le_of_far_decay hpt hC hε hR hφ hw₀_meas hdecay (hH_diff.mono hsub) hae_z

/-- Combination of the near-field bound (on `dist < 4`) and the far-field bound (on `dist ≥ 4`). -/
lemma le_max_mul_exp_neg_mul_of_near_far {Y d ε A Cf Cn : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hCn : 0 ≤ Cn)
    (hnear : d < 4 → Y ≤ Cn * A) (hfar : 4 ≤ d → Y ≤ Cf * Real.exp (-ε * d) * A) :
    Y ≤ max Cf (Cn * Real.exp (4 * ε)) * Real.exp (-ε * d) * A := by
  by_cases hz : d < 4
  · have hexp1 : (1 : ℝ) ≤ Real.exp (4 * ε) * Real.exp (-ε * d) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc Y ≤ Cn * A := hnear hz
      _ = Cn * 1 * A := by rw [mul_one]
      _ ≤ Cn * (Real.exp (4 * ε) * Real.exp (-ε * d)) * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hCn) hA
      _ = Cn * Real.exp (4 * ε) * Real.exp (-ε * d) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.exp_pos _).le) hA
  · exact (hfar (not_lt.mp hz)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hA)

/-- `ℝ≥0∞` version of `norm_cexp_mul_exp_neg_le`. -/
lemma eNorm_cexp_mul_exp_neg_le {φ : ℂ → ℝ} {c z : ℂ} {K : ℝ} {h : ℂ → ℂ}
    (hz : |φ z - φ c - (h z).re| ≤ K) :
    ‖Complex.exp (h z)‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal (Real.exp (K - φ c)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_cexp_mul_exp_neg_le hz)

/-- Pointwise bound for the correction `g = -(∂̄η · C F)` in all three regimes
(`z ∈ B(c, 1)`, `z ∈ B̄(c, 2) \ B(c, 1)`, `z ∉ B̄(c, 2)`). -/
lemma norm_cutoff_correction_le {φ : ℂ → ℝ} {c z : ℂ} {K₀ B A : ℝ} {χ h η CF : ℂ → ℂ}
    (hη : dbar η z = dbar χ z * Complex.exp (h z)) (h1 : z ∈ ball c 1 → dbar η z = 0)
    (hout : z ∉ closedBall c 2 → dbar η z = 0) (hB : 0 ≤ B) (hχB : ‖dbar χ z‖ ≤ B)
    (hhz : z ∈ closedBall c 2 → |φ z - φ c - (h z).re| ≤ K₀) (hA : 0 ≤ A)
    (hCF : 1 ≤ dist z c → ‖CF z‖ ≤ 4 / Real.pi * Real.exp (K₀ + φ c) * A) :
    ‖-(dbar η z * CF z)‖ * Real.exp (-φ z) ≤ 4 / Real.pi * B * Real.exp (2 * K₀) * A := by
  by_cases hz1 : z ∈ ball c 1
  · rw [h1 hz1, zero_mul, neg_zero, norm_zero, zero_mul]; positivity
  by_cases hz2 : z ∈ closedBall c 2
  · rw [hη]
    exact norm_dbar_cutoff_mul_exp_neg_le hχB (norm_cexp_mul_exp_neg_le (hhz hz2))
      (hCF (not_lt.mp fun h ↦ hz1 (mem_ball.mpr h)))
  · rw [hout hz2, zero_mul, neg_zero, norm_zero, zero_mul]; positivity

/-- Near-field part of the Delin–Berndtsson correction: the solution `w₀` of `∂̄ w₀ = g` coincides
a.e. on `B(c, 5)` with a function `N` (of the form `w̃ + H`, `H` holomorphic) satisfying a
pointwise bound on `B(c, 4)`. -/
lemma exists_near_field {φ : ℂ → ℝ} {c : ℂ} {K₀ D C_pt X₀ : ℝ} {g h w₀ : ℂ → ℂ}
    (hpt : LocalL2PointBound φ C_pt) (hC : 0 ≤ C_pt) (hX₀ : 0 ≤ X₀) (hD : 0 ≤ D)
    (hφ : Continuous φ) (hh : DifferentiableOn ℂ h (ball c 5))
    (hhb : ∀ z ∈ ball c 5, |φ z - φ c - (h z).re| ≤ K₀)
    (hg_cont : Continuous g) (hg_supp : ∀ z ∉ closedBall c 2, g z = 0)
    (hg_bd : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ D) (hw₀_sol : IsWeakDbarSol univ w₀ g)
    (hw₀_L2 : ∀ y : ℂ, eLpNorm (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) 2
      (volume.restrict (ball y 1)) ≤ ENNReal.ofReal X₀) :
    ∃ N : ℂ → ℂ, (∀ᵐ z ∂(volume.restrict (ball c 5)), N z = w₀ z) ∧
      ∀ z ∈ ball c 4, ‖N z‖ * Real.exp (-φ z) ≤
        C_pt * (X₀ + Real.sqrt Real.pi * (20 * Real.exp (2 * K₀) * D)) +
          20 * Real.exp (2 * K₀) * D := by
  obtain ⟨hGn_cont, hGn_cs, hGn_ts⟩ := cexp_neg_mul_props hh hg_cont hg_supp
  set G_near : ℂ → ℂ := fun ζ ↦ Complex.exp (-h ζ) * g ζ
  have hG_near_bd : ∀ ζ, ‖G_near ζ‖ ≤ Real.exp (K₀ + φ c) * D :=
    norm_cexp_neg_mul_le hhb hg_supp hg_bd
  set w_tilde : ℂ → ℂ := fun z ↦ Complex.exp (h z) * BOC.cauchyTransform G_near z
  have hw_tilde_bd : ∀ z ∈ ball c 5, ‖w_tilde z‖ * Real.exp (-φ z) ≤ 20 * Real.exp (2 * K₀) * D :=
    fun z hz ↦ norm_cexp_mul_cauchyTransform_le (hhb z hz) hz hG_near_bd hGn_ts
  have hw_tilde_sol : BOC.IsWeakDbarSol (ball c 5) w_tilde g :=
    isWeakDbarSol_cexp_mul_cauchyTransform hh hg_cont hg_supp
  have hdiff_sol : BOC.IsWeakDbarSol (ball c 5) (w₀ - w_tilde) 0 := by
    simpa only [sub_self] using
      BOC.IsWeakDbarSol.sub (((isWeakDbarSol_iff_boc _ _ _).mp hw₀_sol).mono (subset_univ _))
        hw_tilde_sol
  obtain ⟨H, hH_diff, hH_ae⟩ := hdiff_sol.exists_holomorphic isOpen_ball
  refine ⟨fun z ↦ w_tilde z + H z, hH_ae.mono fun z hz ↦ by
    simp only [Pi.sub_apply] at hz; change w_tilde z + H z = w₀ z; rw [← hz]; ring, fun z hz ↦ ?_⟩
  exact norm_add_mul_exp_neg_le_of_near_field hpt hC hX₀ (by positivity) hφ (mem_ball.mp hz) hH_diff
    (hh.cexp.continuousOn.mul (BOC.continuous_cauchyTransform hGn_cont hGn_cs).continuousOn)
    hw_tilde_bd hw₀_L2 (hH_ae.mono fun w hw ↦ hw.symm)

end BD
