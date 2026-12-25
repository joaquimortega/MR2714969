/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Theorem34
import BrunaOrtegaCerda.Section35Kernel
import BrunaOrtegaCerda.Section32
import BrunaOrtegaCerda.Section33

/-!
# §3.4 (d) ⇒ (a) for `p = 1` and §3.5 (b) ⇒ (a) (M09)

See `blueprint/M09_Section35.md` (paper pp. 577–580).

Plain file (it imports `Theorem34.lean` and M06's `Section32.lean`, which are plain).  Uses M00's
`sigmaFinite_restrict` (`Basic.lean`) and M07's Hölder lemma `lintegral_rpow_le_measure_mul`.

* `section34`: if `∫ δ² dμ < ∞` there is `u ∈ L¹(Ω)` with `Δu = μ` and `‖u‖₁ ≤ C ∫ δ² dμ`
  (`u = S μ`, the solution operator of M08; no duality).
* §3.5, **approximate solution** with the cut-off at the scale `τδ(y)` of the integration variable:
  `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`, where `ψ = unitCut` and
  `Γ_s = Γ − [n = 2] log s / 2π` (for `n = 2`, `Γ_s(w) = log(|w|/s)/2π`; this replaces the
  correction `H(x, y)` of p. 579).  No derivative of `δ` is needed.  Weakly,
  `ΔK(μ) = μ + R(μ)` with `R(μ)(x) = ∫_Ω r(x, y) dμ(y)` (`remKernel`).
* Pointwise bounds: `|K(μ)| ≲ T_λ μ` (`n ≥ 3`), `|K(μ)| ≤ Ψ/2π` (`n = 2`, `Ψ = logPotential`),
  `δ² |R(μ)| ≲ T_λ μ`; and the Hölder–Fubini argument of pp. 579–580 for `Ψ ∈ L^p` (`n = 2`).
* `section35`: (b) ⇒ (a) of Theorem 3.1 for `1 ≤ p < ∞`: `u = K(μ) − S(R(μ))`.
* The integrals `∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x)` of the remark after Theorem 3.4 (p. 581),
  compared with `∫_Ω (T_λ μ)^p` (`n = 2`).

## Implementation notes

* The file was split to respect the 1500-line limit: the cut-off, the kernels, the localization,
  the Fubini integrability and the weak identity (`integral_approxSol_mul_laplacian`) are in
  `Section35Kernel.lean` (imported here).  The statements are unchanged; `abs_approxKernel_le_of_*`,
  `exists_abs_remKernel_le` and `lintegral_logKernel_rpow` were moved up in the file (they are used
  by the integrability lemmas).
* `integrable_approxKernel_mul_laplacian` has no hypothesis `2 ≤ n`, so the `L¹` bound
  `lintegral_enorm_approxKernel_le` is proved for every `n ≥ 1` (`n = 2` through `logKernel` and
  the polar integral; `n ≠ 2` through `|Γ| = (|n − 2|σ)⁻¹ |w|^{2−n}`), with the constant
  `C s²`, `s = τδ(y)`, uniform in `y` (no lower bound of `s` is needed, unlike the blueprint,
  §5 step 2).  Likewise `lintegral_enorm_remKernel_le` gives a bound independent of `s`.
* The Fubini steps use the general lemma `integrable_prod_of_local_bound`.
* In this Mathlib `MemLp` does not contain measurability, so `memLp_*` carry it separately.
-/
open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

/-! ## §3.4: (d) ⇒ (a) for `p = 1` -/

section Section34

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **§3.4** (p. 577): if `∫_Ω δ² dμ = M < ∞` there is `u ∈ L¹(Ω)` with `Δu = μ` and
`‖u‖₁ ≤ C M`, `C` depending only on `Ω`. -/
theorem section34 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ μ : Measure E, ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ →
      ∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ ∧
        ∫⁻ y in Ω, ‖u y‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨R₁, z, hz⟩ := hΩ.exists_isReflection
  obtain ⟨C, hC⟩ := hz.integrable_solMeasure hn hΩ
  refine ⟨C, fun μ hμ ↦ ⟨solMeasure Ω R₁ z μ, ?_, hz.isWeakLaplacian_solMeasure hn hΩ hμ,
    (hC μ hμ).2⟩⟩
  exact memLp_one_iff_integrable.2 (hC μ hμ).1

end Section34

/-! ## §3.5: pointwise bounds, the Hölder–Fubini argument and (b) ⇒ (a) -/

section Approx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-! ### Pointwise bounds of `K(μ)` and `δ² R(μ)` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Domination by the local potential: if `f ≤ c |x − y|^{2−n}` on `Ω ∩ B` and `f = 0` on `Ω \ B`,
then `∫_Ω f dμ ≤ c ∫_B |x − y|^{2−n} dμ(y)`. -/
theorem setLIntegral_le_mul_lintegral_ball (hΩm : MeasurableSet Ω) (μ : Measure E) (x : E)
    (r : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) {f : E → ℝ≥0∞} {e : ℝ}
    (h : ∀ y ∈ Ω, y ∈ ball x r → f y ≤ c * edist x y ^ e)
    (h0 : ∀ y ∈ Ω, y ∉ ball x r → f y = 0) :
    ∫⁻ y in Ω, f y ∂μ ≤ c * ∫⁻ y in ball x r, edist x y ^ e ∂μ := by
  calc ∫⁻ y in Ω, f y ∂μ
      ≤ ∫⁻ y in Ω, (ball x r).indicator (fun y ↦ c * edist x y ^ e) y ∂μ := by
        refine setLIntegral_mono' hΩm fun y hy => ?_
        by_cases hyb : y ∈ ball x r
        · rw [indicator_of_mem hyb]; exact h y hy hyb
        · rw [indicator_of_notMem hyb, h0 y hy hyb]
    _ = ∫⁻ y in ball x r, c * edist x y ^ e ∂(μ.restrict Ω) :=
        lintegral_indicator measurableSet_ball _
    _ ≤ ∫⁻ y in ball x r, c * edist x y ^ e ∂μ := by
        refine lintegral_mono' ?_ le_rfl
        rw [Measure.restrict_restrict measurableSet_ball]
        exact Measure.restrict_mono inter_subset_left le_rfl
    _ = c * ∫⁻ y in ball x r, edist x y ^ e ∂μ := lintegral_const_mul' _ _ hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outside `B(x, λδ(x))` the cut-off kernels vanish (support step). -/
theorem dist_gt_of_notMem_ball [Nontrivial E] (hΩ : IsC2Domain Ω) {τ lam : ℝ} (hτ1 : τ < 1)
    (hτlam : τ / (1 - τ) < lam) {x y : E} (hy : y ∈ Ω) (hyb : y ∉ ball x (lam * bdist Ω x)) :
    τ * bdist Ω y < dist x y := by
  by_contra h
  exact hyb (mem_ball_of_dist_le_mul_bdist hτ1 hτlam
    (bdist_pos hΩ.isOpen hΩ.ne_univ hy) (not_lt.1 h)).1

/-- `n ≥ 3`: `|K(μ)(x)| ≤ ((n − 2)σ_n)⁻¹ T_λ μ(x)` if `τ/(1 − τ) < λ` (p. 579: "pointwise estimated
by `T_λ μ`"). -/
theorem enorm_approxSol_le_of_three_le (hn : 3 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (μ : Measure E) {τ lam : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτlam : τ / (1 - τ) < lam)
    (x : E) :
    ‖approxSol Ω τ μ x‖ₑ ≤
      ENNReal.ofReal (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * localPotential Ω lam μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := sphereArea_pos (E := E)
  have hn3 : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  have hc0 : 0 ≤ (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ := by positivity
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  unfold localPotential
  refine setLIntegral_le_mul_lintegral_ball hΩ.isOpen.measurableSet μ x _
    ENNReal.ofReal_ne_top (fun y hy _ => ?_) (fun y hy hyb => ?_)
  · by_cases hxy : x = y
    · subst hxy
      have := abs_approxKernel_le_of_three_le (Ω := Ω) hn τ x x
      have h0 : (2 - (finrank ℝ E : ℝ)) ≠ 0 := by intro h; linarith
      simp only [dist_self, Real.zero_rpow h0, mul_zero] at this
      rw [Real.eNorm_eq_ofReal_abs, abs_nonpos_iff.1 this]
      simp
    · exact enorm_le_ofReal_mul_edist_rpow hc0 (dist_pos.2 hxy)
        (abs_approxKernel_le_of_three_le hn τ x y)
  · have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩ.isOpen hΩ.ne_univ hy)
    rw [approxKernel_eq_zero hs (dist_gt_of_notMem_ball hΩ hτ1 hτlam hy hyb).le]
    simp

/-- `n = 2`: `|K(μ)(x)| ≤ Ψ(x)/2π`. -/
theorem enorm_approxSol_le_of_two (h2 : finrank ℝ E = 2) (hΩ : IsC2Domain Ω) (μ : Measure E)
    {τ : ℝ} (hτ0 : 0 < τ) (x : E) :
    ‖approxSol Ω τ μ x‖ₑ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * logPotential Ω τ μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  unfold logPotential
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy => ?_
  have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩ.isOpen hΩ.ne_univ hy)
  rw [Real.eNorm_eq_ofReal_abs]
  exact abs_approxKernel_le_of_two h2 hs

/-- `δ(x)² |R(μ)(x)| ≤ C T_λ μ(x)` if `τ/(1 − τ) < λ` (all `n ≥ 2`; for `n = 2`,
`T_λ μ(x) = μ(B(x, λδ(x)))`). -/
theorem exists_enorm_bdist_sq_mul_approxRem_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    {τ lam : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτlam : τ / (1 - τ) < lam) :
    ∃ C : ℝ, ∀ (μ : Measure E) (x : E),
      ‖bdist Ω x ^ 2 * approxRem Ω τ μ x‖ₑ ≤ ENNReal.ofReal C * localPotential Ω lam μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨Cr, hCr⟩ := exists_abs_remKernel_le (E := E) hn
  refine ⟨max Cr 0 * ((1 + τ) / τ) ^ 2, fun μ x => ?_⟩
  have hc0 : 0 ≤ max Cr 0 * ((1 + τ) / τ) ^ 2 := by positivity
  calc ‖bdist Ω x ^ 2 * approxRem Ω τ μ x‖ₑ
      = ENNReal.ofReal (bdist Ω x ^ 2) * ‖approxRem Ω τ μ x‖ₑ := by
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal (bdist Ω x ^ 2) * ∫⁻ y in Ω, ‖remKernel Ω τ x y‖ₑ ∂μ := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖remKernel Ω τ x y‖ₑ ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal (max Cr 0 * ((1 + τ) / τ) ^ 2) *
          ∫⁻ y in ball x (lam * bdist Ω x), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ := by
        refine setLIntegral_le_mul_lintegral_ball hΩ.isOpen.measurableSet μ x _
          ENNReal.ofReal_ne_top (fun y hy _ => ?_) (fun y hy hyb => ?_)
        · have hδy := bdist_pos hΩ.isOpen hΩ.ne_univ hy
          have hs : 0 < τ * bdist Ω y := mul_pos hτ0 hδy
          by_cases hz : dist x y < τ * bdist Ω y / 2 ∨ τ * bdist Ω y < dist x y
          · rw [remKernel_eq_zero hs hz]
            simp
          · push Not at hz
            have hρ : 0 < dist x y := lt_of_lt_of_le (by positivity) hz.1
            have hδx : bdist Ω x ≤ (1 + τ) * bdist Ω y :=
              (mem_ball_of_dist_le_mul_bdist hτ1 hτlam hδy hz.2).2
            have hδx0 := bdist_nonneg Ω x
            have e : ENNReal.ofReal (bdist Ω x ^ 2) * ‖remKernel Ω τ x y‖ₑ =
                ‖bdist Ω x ^ 2 * remKernel Ω τ x y‖ₑ := by
              rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (bdist Ω x ^ 2),
                abs_of_nonneg (by positivity)]
            rw [e]
            refine enorm_le_ofReal_mul_edist_rpow hc0 hρ ?_
            have h1 : bdist Ω x * (τ * bdist Ω y)⁻¹ ≤ (1 + τ) / τ := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ hs hτ0]
              nlinarith
            have h2 : bdist Ω x ^ 2 * (τ * bdist Ω y)⁻¹ ^ 2 ≤ ((1 + τ) / τ) ^ 2 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) h1 2
            have h3 := hCr Ω τ x y hs hz.1
            have h4 : |remKernel Ω τ x y| ≤
                max Cr 0 * (τ * bdist Ω y)⁻¹ ^ 2 * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=
              h3.trans (by
                have : 0 ≤ (τ * bdist Ω y)⁻¹ ^ 2 * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
                  positivity
                nlinarith [le_max_left Cr 0])
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ bdist Ω x ^ 2)]
            calc bdist Ω x ^ 2 * |remKernel Ω τ x y|
                ≤ bdist Ω x ^ 2 * (max Cr 0 * (τ * bdist Ω y)⁻¹ ^ 2 *
                    dist x y ^ (2 - (finrank ℝ E : ℝ))) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = (bdist Ω x ^ 2 * (τ * bdist Ω y)⁻¹ ^ 2) *
                    (max Cr 0 * dist x y ^ (2 - (finrank ℝ E : ℝ))) := by ring
              _ ≤ ((1 + τ) / τ) ^ 2 * (max Cr 0 * dist x y ^ (2 - (finrank ℝ E : ℝ))) :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = _ := by ring
        · have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩ.isOpen hΩ.ne_univ hy)
          rw [remKernel_eq_zero hs (Or.inr (dist_gt_of_notMem_ball hΩ hτ1 hτlam hy hyb))]
          simp

/-! ### The Hölder–Fubini argument (`n = 2`, pp. 579–580) -/

/-- The area of a disc (`n = 2`): `vol(B(y, r)) = π r²`. -/
theorem volume_ball_eq_of_finrank_two (h2 : finrank ℝ E = 2) (y : E) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball y r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [← ofReal_measureReal measure_ball_lt_top.ne, volume_real_ball_eq y hr, h2,
    sphereArea_of_finrank_eq_two h2]
  congr 1
  push_cast
  ring

/-- **First step** (p. 579–580): `∫_Ω Ψ^p ≤ C_p τ² ∫_Ω μ(B(y, εδ(y)))^{p−1} δ(y)² dμ(y)`,
`ε = 2τ/(1 − τ)`, `C_p = 2π Γ(p + 1) 2^{−p−1}` (Hölder in `y`, Fubini, and the polar integral
`∫_{B(y, s)} log(s/|x − y|)^p dx = C_p s²`). -/
theorem lintegral_logPotential_rpow_le (h2 : finrank ℝ E = 2) (hΩ : IsC2Domain Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫⁻ x in Ω, logPotential Ω τ μ x ^ p ≤
      ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * τ ^ 2) *
        ∫⁻ y in Ω, μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΩo := hΩ.isOpen
  have hν : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩo hμ
  have hp0 : 0 ≤ p - 1 := by linarith
  have hpp : 0 < p := by linarith
  have hAm : MeasurableSet {q : E × E | dist q.1 q.2 < τ * bdist Ω q.2} :=
    (isOpen_lt continuous_dist
      (continuous_const.mul ((continuous_bdist Ω).comp continuous_snd))).measurableSet
  have hm : Measurable fun x : E ↦ (μ.restrict Ω) {y | dist x y < τ * bdist Ω y} :=
    measurable_measure_prodMk_left (ν := μ.restrict Ω) hAm
  have hf : ∀ x : E, Measurable fun y ↦ logKernel Ω τ x y :=
    fun x ↦ (measurable_logKernel (Ω := Ω) τ).comp measurable_prodMk_left
  let H : E → E → ℝ≥0∞ := fun x y ↦ if dist x y < τ * bdist Ω y then
    (μ.restrict Ω) {y | dist x y < τ * bdist Ω y} ^ (p - 1) * logKernel Ω τ x y ^ p else 0
  have hH : Measurable (Function.uncurry H) :=
    Measurable.ite hAm ((hm.comp measurable_fst).pow_const _ |>.mul
      (((measurable_logKernel (Ω := Ω) τ).pow_const p))) measurable_const
  have hAx : ∀ x : E, MeasurableSet {y : E | dist x y < τ * bdist Ω y} := fun x ↦
    (isOpen_lt (continuous_const.dist continuous_id)
      (continuous_const.mul (continuous_bdist Ω))).measurableSet
  -- Step A: pointwise Hölder
  have hA : ∀ x : E, logPotential Ω τ μ x ^ p ≤ ∫⁻ y, H x y ∂(μ.restrict Ω) := by
    intro x
    have h1 : logPotential Ω τ μ x =
        ∫⁻ y in {y : E | dist x y < τ * bdist Ω y}, logKernel Ω τ x y ∂(μ.restrict Ω) := by
      unfold logPotential
      rw [← lintegral_indicator (hAx x)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩo.measurableSet] with y hy
      by_cases hxy : dist x y < τ * bdist Ω y
      · rw [indicator_of_mem (show y ∈ {y : E | dist x y < τ * bdist Ω y} from hxy)]
      · rw [indicator_of_notMem (show y ∉ {y : E | dist x y < τ * bdist Ω y} from hxy)]
        have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩo hΩ.ne_univ hy)
        have hne : x ≠ y := fun h ↦ hxy (by rw [h, dist_self]; exact hs)
        have hd : τ * bdist Ω y ≤ dist x y := not_lt.1 hxy
        have : Real.log (τ * bdist Ω y / dist x y) ≤ 0 :=
          Real.log_nonpos (by positivity) ((div_le_one (dist_pos.2 hne)).2 hd)
        simp [logKernel, hne, ENNReal.ofReal_of_nonpos this]
    have h2' := lintegral_rpow_le_measure_mul (μ.restrict Ω)
      {y : E | dist x y < τ * bdist Ω y} (f := fun y ↦ logKernel Ω τ x y)
      (hf x).aemeasurable hp
    rw [h1]
    refine h2'.trans (le_of_eq ?_)
    have : (fun y ↦ H x y) = {y : E | dist x y < τ * bdist Ω y}.indicator
        (fun y ↦ (μ.restrict Ω) {y | dist x y < τ * bdist Ω y} ^ (p - 1) *
          logKernel Ω τ x y ^ p) := by
      funext y
      simp only [H, indicator, Set.mem_ofPred_eq]
    rw [this, lintegral_indicator (hAx x), lintegral_const_mul _ ((hf x).pow_const p)]
  -- Step C: the `x`-integral
  have hC : ∀ y : E, ∫⁻ x, H x y ≤ μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) *
      ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * (τ * bdist Ω y) ^ 2) := by
    intro y
    have hmx : Measurable fun x : E ↦ logKernel Ω τ x y ^ p :=
      ((measurable_logKernel (Ω := Ω) τ).comp measurable_prodMk_right).pow_const p
    calc ∫⁻ x, H x y
        ≤ ∫⁻ x, μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) * logKernel Ω τ x y ^ p := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxy : dist x y < τ * bdist Ω y
          · have hHx : H x y = (μ.restrict Ω) {y' | dist x y' < τ * bdist Ω y'} ^ (p - 1) *
                logKernel Ω τ x y ^ p := by
              simp only [H, hxy, ↓reduceIte]
            rw [hHx]
            refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp0) le_rfl
            exact (measure_mono (setOf_dist_lt_subset_ball_of_dist_lt hτ1 hxy)).trans
              (Measure.restrict_apply_le _ _)
          · have : H x y = 0 := by simp only [H, hxy, ↓reduceIte]
            rw [this]
            exact zero_le
      _ = μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) * ∫⁻ x, logKernel Ω τ x y ^ p :=
          lintegral_const_mul _ hmx
      _ = _ := by rw [lintegral_logKernel_rpow h2 hτ0.le y hpp]
  calc ∫⁻ x in Ω, logPotential Ω τ μ x ^ p
      ≤ ∫⁻ x in Ω, ∫⁻ y, H x y ∂(μ.restrict Ω) := lintegral_mono hA
    _ ≤ ∫⁻ x, ∫⁻ y, H x y ∂(μ.restrict Ω) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ x, H x y ∂volume ∂(μ.restrict Ω) :=
        lintegral_lintegral_swap (μ := volume) (ν := μ.restrict Ω) hH.aemeasurable
    _ ≤ ∫⁻ y in Ω, ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * τ ^ 2) *
          (μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) *
            ENNReal.ofReal (bdist Ω y ^ 2)) ∂μ := by
        refine lintegral_mono fun y ↦ (hC y).trans (le_of_eq ?_)
        have : 2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * (τ * bdist Ω y) ^ 2 =
            2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * τ ^ 2 * bdist Ω y ^ 2 := by ring
        rw [this, ENNReal.ofReal_mul (by positivity)]
        ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Second step** (p. 580, "repeat the same argument"): for `λ ≥ 0`, `0 < η < 1`,
`∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y) ≤ (πη²)⁻¹ ∫_Ω (T_{λ'} μ)^p`, `λ' = (η + λ)/(1 − η)`
(`n = 2`; the paper takes `η = λ = ε`, `λ' = 2ε/(1 − ε)`). -/
theorem lintegral_measure_ball_rpow_mul_sq_le (h2 : finrank ℝ E = 2) (hΩo : IsOpen Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη0 : 0 < η) (hη1 : η < 1) :
    ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ ≤
      ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ *
        ∫⁻ x in Ω, localPotential Ω ((η + lam) / (1 - η)) μ x ^ p := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hν : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩo hμ
  have hp0 : 0 ≤ p - 1 := by linarith
  have hη1' : η ≤ 1 := hη1.le
  have hv : ∀ (y : E) (r : ℝ), 0 ≤ r → volume (ball y r) = ENNReal.ofReal (Real.pi * r ^ 2) :=
    fun y r hr ↦ volume_ball_eq_of_finrank_two h2 y hr
  have hvol : ∀ y : E, ENNReal.ofReal (bdist Ω y ^ 2) =
      ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ * volume (ball y (η * bdist Ω y)) := by
    intro y
    rw [hv y _ (mul_nonneg hη0.le (bdist_nonneg Ω y)), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hTm : Measurable fun y : E ↦ μ (ball y (lam * bdist Ω y)) := by
    have : (fun y : E ↦ μ (ball y (lam * bdist Ω y))) = localPotential Ω lam μ :=
      funext fun y ↦ (localPotential_eq_measure_ball h2 Ω lam μ y).symm
    rw [this]
    exact measurable_localPotential Ω lam μ
  have hS : MeasurableSet {q : E × E | dist q.1 q.2 < η * bdist Ω q.2} :=
    (isOpen_lt continuous_dist
      (continuous_const.mul ((continuous_bdist Ω).comp continuous_snd))).measurableSet
  let G : E → E → ℝ≥0∞ := fun x y ↦
    if dist x y < η * bdist Ω y then μ (ball y (lam * bdist Ω y)) ^ (p - 1) else 0
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite hS ((hTm.pow_const _).comp measurable_snd) measurable_const
  have hGint : ∀ y : E, ∫⁻ x, G x y = μ (ball y (lam * bdist Ω y)) ^ (p - 1) *
      volume (ball y (η * bdist Ω y)) := by
    intro y
    have : (fun x ↦ G x y) = (ball y (η * bdist Ω y)).indicator
        (fun _ ↦ μ (ball y (lam * bdist Ω y)) ^ (p - 1)) := by
      funext x
      simp only [G, indicator, mem_ball]
    rw [this, lintegral_indicator_const measurableSet_ball]
  calc ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ
      = ∫⁻ y in Ω, ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ * ∫⁻ x, G x y ∂volume ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        rw [hGint y, hvol y]
        ring
    _ = ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ * ∫⁻ y in Ω, ∫⁻ x, G x y ∂volume ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ * ∫⁻ x, ∫⁻ y in Ω, G x y ∂μ := by
        rw [lintegral_lintegral_swap (μ := volume) (ν := μ.restrict Ω) hG.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ * ∫⁻ x in Ω,
          localPotential Ω ((η + lam) / (1 - η)) μ x ^ p := by
        refine mul_le_mul' le_rfl ?_
        rw [← lintegral_indicator hΩo.measurableSet]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx, localPotential_eq_measure_ball h2]
          set B := ball x ((η + lam) / (1 - η) * bdist Ω x)
          calc ∫⁻ y in Ω, G x y ∂μ ≤ ∫⁻ y in Ω, B.indicator
                (fun _ ↦ μ B ^ (p - 1)) y ∂μ := by
                refine lintegral_mono fun y ↦ ?_
                by_cases hy : dist x y < η * bdist Ω y
                · have hGy : G x y = μ (ball y (lam * bdist Ω y)) ^ (p - 1) := by
                    simp only [G, hy, ↓reduceIte]
                  have hy' : dist y x < η * bdist Ω y := by rwa [dist_comm]
                  have hsub : ball y (lam * bdist Ω y) ⊆ B :=
                    ball_subset_ball_of_dist_lt hη1 hy'
                  have hmem : y ∈ B := by
                    have h1 : y ∈ ball x (η / (1 - η) * bdist Ω x) :=
                      setOf_dist_lt_subset_ball hη1 x hy'
                    refine ball_subset_ball ?_ h1
                    have : 0 ≤ bdist Ω x := bdist_nonneg Ω x
                    have h3 : η / (1 - η) ≤ (η + lam) / (1 - η) :=
                      div_le_div_of_nonneg_right (by linarith) (by linarith)
                    nlinarith
                  rw [hGy, indicator_of_mem hmem]
                  exact ENNReal.rpow_le_rpow (measure_mono hsub) hp0
                · have : G x y = 0 := by simp only [G, hy, ↓reduceIte]
                  rw [this]; exact zero_le
            _ = μ B ^ (p - 1) * (μ.restrict Ω) B := by
                rw [lintegral_indicator_const measurableSet_ball]
            _ ≤ μ B ^ (p - 1) * μ B := by
                exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
            _ = μ B ^ p := by
                calc μ B ^ (p - 1) * μ B = μ B ^ (p - 1) * μ B ^ (1 : ℝ) := by
                      rw [ENNReal.rpow_one]
                  _ = μ B ^ (p - 1 + 1) := (ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one).symm
                  _ = μ B ^ p := by rw [sub_add_cancel]
        · rw [indicator_of_notMem hx]
          have : ∀ y ∈ Ω, G x y = 0 := by
            intro y _
            have hn : ¬ dist x y < η * bdist Ω y := fun hlt ↦ hx
              (ball_subset_of_le_one hη1' y (by rwa [mem_ball]))
            simp only [G, hn, ↓reduceIte]
          rw [setLIntegral_congr_fun hΩo.measurableSet this]
          simp

/-- **Converse** (`n = 2`, needed for the remark after Theorem 3.4):
`∫_Ω (T_λ μ)^p ≤ π (λ/(1 − λ))² ∫_Ω μ(B(y, 2λ/(1 − λ) · δ(y)))^{p−1} δ(y)² dμ(y)`, `λ < 1` (for
`λ ≤ 0` the left side is `0`). -/
theorem lintegral_localPotential_rpow_le_of_two (h2 : finrank ℝ E = 2) (hΩo : IsOpen Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : lam < 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤
      ENNReal.ofReal (Real.pi * (lam / (1 - lam)) ^ 2) *
        ∫⁻ y in Ω, μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hp0 : 0 ≤ p - 1 := by linarith
  by_cases hl0 : lam ≤ 0
  · have h0 : ∀ x : E, localPotential Ω lam μ x ^ p = 0 := by
      intro x
      rw [localPotential_eq_measure_ball h2,
        ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hl0 (bdist_nonneg Ω x)),
        measure_empty, ENNReal.zero_rpow_of_pos (by linarith)]
    simp [h0]
  · have hl0' : 0 < lam := not_le.1 hl0
    have hν : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩo hμ
    have hT : ∀ x : E, localPotential Ω lam μ x = (μ.restrict Ω) (ball x (lam * bdist Ω x)) := by
      intro x
      rw [localPotential_eq_measure_ball h2, Measure.restrict_apply measurableSet_ball,
        inter_eq_left.2 (ball_subset_of_le_one hlam1.le x)]
    have hK : Measurable (Function.uncurry fun (x _ : E) ↦
        localPotential Ω lam μ x ^ (p - 1)) :=
      ((measurable_localPotential Ω lam μ).pow_const _).comp measurable_fst
    calc ∫⁻ x in Ω, localPotential Ω lam μ x ^ p
        = ∫⁻ x in Ω, ∫⁻ _y in ball x (lam * bdist Ω x), localPotential Ω lam μ x ^ (p - 1)
            ∂(μ.restrict Ω) := by
          refine lintegral_congr fun x ↦ ?_
          rw [setLIntegral_const, ← hT x]
          calc localPotential Ω lam μ x ^ p = localPotential Ω lam μ x ^ (p - 1) *
                localPotential Ω lam μ x ^ (1 : ℝ) := by
                rw [← ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one, sub_add_cancel]
            _ = _ := by rw [ENNReal.rpow_one]
      _ = ∫⁻ y, (∫⁻ x in {x | dist x y < lam * bdist Ω x},
            localPotential Ω lam μ x ^ (p - 1)) ∂(μ.restrict Ω) :=
          lintegral_lintegral_ball_swap Ω lam (μ.restrict Ω) hK
      _ ≤ ∫⁻ y in Ω, ENNReal.ofReal (Real.pi * (lam / (1 - lam)) ^ 2) *
            (μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) *
              ENNReal.ofReal (bdist Ω y ^ 2)) ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          have hmeas : MeasurableSet {x : E | dist x y < lam * bdist Ω x} :=
            (isOpen_lt (continuous_id.dist continuous_const)
              (continuous_const.mul (continuous_bdist Ω))).measurableSet
          have hsub : {x : E | dist x y < lam * bdist Ω x} ⊆
              ball y (lam / (1 - lam) * bdist Ω y) := setOf_dist_lt_subset_ball hlam1 y
          calc ∫⁻ x in {x : E | dist x y < lam * bdist Ω x}, localPotential Ω lam μ x ^ (p - 1)
              ≤ ∫⁻ _x in {x : E | dist x y < lam * bdist Ω x},
                  μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) := by
                refine setLIntegral_mono' hmeas fun x hx ↦ ?_
                have hx' : dist x y < lam * bdist Ω x := hx
                have hb := ball_subset_ball_of_dist_lt (b := lam) hlam1 hx'
                rw [localPotential_eq_measure_ball h2]
                refine ENNReal.rpow_le_rpow (measure_mono ?_) hp0
                have : (lam + lam) / (1 - lam) = 2 * lam / (1 - lam) := by ring
                rwa [this] at hb
            _ = μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) *
                  volume {x : E | dist x y < lam * bdist Ω x} := by
                rw [setLIntegral_const]
            _ ≤ μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) *
                  ENNReal.ofReal (Real.pi * (lam / (1 - lam) * bdist Ω y) ^ 2) := by
                rw [← volume_ball_eq_of_finrank_two h2 y (by
                  have := bdist_nonneg Ω y
                  positivity)]
                exact mul_le_mul' le_rfl (measure_mono hsub)
            _ = _ := by
                have : Real.pi * (lam / (1 - lam) * bdist Ω y) ^ 2 =
                    Real.pi * (lam / (1 - lam)) ^ 2 * bdist Ω y ^ 2 := by ring
                rw [this, ENNReal.ofReal_mul (by positivity)]
                ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The integral `∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y)` is monotone in `λ`. -/
theorem lintegral_measure_ball_rpow_mul_sq_mono (μ : Measure E) {p : ℝ} (hp : 1 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ ≤
      ∫⁻ y in Ω, μ (ball y (lam' * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ := by
  refine lintegral_mono fun y ↦ ?_
  gcongr
  exact bdist_nonneg Ω y

/-! ### (b) ⇒ (a) -/

/-- The cut-off scale used for a given `λ ∈ (0, 1)`: `τ = ε/(2 + ε)`, `ε = λ/(2 + λ)`, i.e. the
paper's relations `ε = 2τ/(1 − τ)` and `2ε/(1 − ε) = λ` (p. 580). -/
def approxScale (lam : ℝ) : ℝ :=
  lam / (2 + lam) / (2 + lam / (2 + lam))

theorem approxScale_spec {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    0 < approxScale lam ∧ approxScale lam < 1 ∧ approxScale lam / (1 - approxScale lam) < lam ∧
      2 * approxScale lam / (1 - approxScale lam) = lam / (2 + lam) ∧
      0 < lam / (2 + lam) ∧ lam / (2 + lam) < 1 ∧
      (lam / (2 + lam) + lam / (2 + lam)) / (1 - lam / (2 + lam)) = lam := by
  obtain ⟨h0, h1⟩ := hlam
  have e0 : 0 < 2 + lam := by linarith
  have ε0 : 0 < lam / (2 + lam) := div_pos h0 e0
  have ε1 : lam / (2 + lam) < 1 := by rw [div_lt_one e0]; linarith
  have t0 : 0 < 2 + lam / (2 + lam) := by linarith
  have τ0 : 0 < approxScale lam := div_pos ε0 t0
  have τ1 : approxScale lam < 1 := by
    unfold approxScale; rw [div_lt_one t0]; linarith
  have e2 : 1 - approxScale lam = 2 / (2 + lam / (2 + lam)) := by
    unfold approxScale; field_simp; ring
  refine ⟨τ0, τ1, ?_, ?_, ε0, ε1, ?_⟩
  · have : approxScale lam / (1 - approxScale lam) = lam / (2 + lam) / 2 := by
      rw [e2]; unfold approxScale; field_simp
    rw [this, div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [e2]; unfold approxScale; field_simp
  · rw [div_eq_iff (by linarith)]; field_simp; ring

/-- `L^p` membership from finiteness of `∫⁻ ‖f‖ₑ^p` (for `1 ≤ p`). -/
theorem memLp_of_lintegral_enorm_rpow_lt_top {f : E → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) (h : ∫⁻ x in Ω, ‖f x‖ₑ ^ p < ∞) :
    MemLp f (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top hf).2
      (by rwa [ENNReal.toReal_ofReal (by linarith)]))

/-- A pointwise bound `‖f‖ₑ ≤ c g` gives `∫⁻ ‖f‖ₑ^p ≤ c^p ∫⁻ g^p`. -/
theorem lintegral_enorm_rpow_le_mul {f : E → ℝ} {g : E → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ x, ‖f x‖ₑ ≤ c * g x) :
    ∫⁻ x in Ω, ‖f x‖ₑ ^ p ≤ c ^ p * ∫⁻ x in Ω, g x ^ p := by
  calc ∫⁻ x in Ω, ‖f x‖ₑ ^ p ≤ ∫⁻ x in Ω, (c * g x) ^ p :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (h x) hp
    _ = ∫⁻ x in Ω, c ^ p * g x ^ p := by simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
    _ = c ^ p * ∫⁻ x in Ω, g x ^ p :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp hc)

/-- Under (b), `K(μ) ∈ L^p(Ω)` (`n ≥ 3`: `|K(μ)| ≲ T_λ μ`; `n = 2`: `|K(μ)| ≤ Ψ/2π` and the two
steps of the Hölder–Fubini argument). -/
theorem memLp_approxSol (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    MemLp (approxSol Ω (approxScale lam) μ) (ENNReal.ofReal p) (volume.restrict Ω) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hτ0, hτ1, hτlam, hε2, hε0, hε1, hlam'⟩ := approxScale_spec hlam
  have hp0 : 0 ≤ p := by linarith
  have hsm : AEStronglyMeasurable (approxSol Ω (approxScale lam) μ) (volume.restrict Ω) := by
    have : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩ.isOpen hμ
    exact (StronglyMeasurable.integral_prod_right
      (measurable_approxKernel (Ω := Ω) (approxScale lam)).stronglyMeasurable).aestronglyMeasurable
  refine memLp_of_lintegral_enorm_rpow_lt_top hp hsm ?_
  rcases hn.eq_or_lt with h2 | h3
  · have h2' : finrank ℝ E = 2 := h2.symm
    have hJ : ∫⁻ y in Ω, μ (ball y (2 * approxScale lam / (1 - approxScale lam) * bdist Ω y)) ^
        (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ < ∞ := by
      rw [hε2]
      have := lintegral_measure_ball_rpow_mul_sq_le h2' hΩ.isOpen hμ hp hε0.le hε0 hε1
      rw [hlam'] at this
      exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)
    calc ∫⁻ x in Ω, ‖approxSol Ω (approxScale lam) μ x‖ₑ ^ p
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ ^ p *
            ∫⁻ x in Ω, logPotential Ω (approxScale lam) μ x ^ p :=
          lintegral_enorm_rpow_le_mul ENNReal.ofReal_ne_top hp0
            (fun x ↦ enorm_approxSol_le_of_two h2' hΩ μ hτ0 x)
      _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ ^ p * (ENNReal.ofReal (2 * Real.pi *
            Real.Gamma (p + 1) / 2 ^ (p + 1) * approxScale lam ^ 2) *
          ∫⁻ y in Ω, μ (ball y (2 * approxScale lam / (1 - approxScale lam) * bdist Ω y)) ^
            (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ) := by
          gcongr
          exact lintegral_logPotential_rpow_le h2' hΩ hμ hp hτ0 hτ1
      _ < ∞ := by
          refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top) ?_
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ
  · have h3' : 3 ≤ finrank ℝ E := h3
    calc ∫⁻ x in Ω, ‖approxSol Ω (approxScale lam) μ x‖ₑ ^ p
        ≤ ENNReal.ofReal (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ ^ p *
            ∫⁻ x in Ω, localPotential Ω lam μ x ^ p :=
          lintegral_enorm_rpow_le_mul ENNReal.ofReal_ne_top hp0
            (fun x ↦ enorm_approxSol_le_of_three_le h3' hΩ μ hτ0 hτ1 hτlam x)
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top) hb

/-- Under (b), `δ² R(μ) ∈ L^p(Ω)`. -/
theorem memLp_bdist_sq_mul_approxRem (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    MemLp (fun x ↦ bdist Ω x ^ 2 * approxRem Ω (approxScale lam) μ x) (ENNReal.ofReal p)
      (volume.restrict Ω) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hτ0, hτ1, hτlam, -⟩ := approxScale_spec hlam
  have hp0 : 0 ≤ p := by linarith
  have hsm : AEStronglyMeasurable (fun x ↦ bdist Ω x ^ 2 * approxRem Ω (approxScale lam) μ x)
      (volume.restrict Ω) := by
    have : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩ.isOpen hμ
    exact (((measurable_bdist Ω).pow_const 2).stronglyMeasurable.mul
      (StronglyMeasurable.integral_prod_right
        (measurable_remKernel (Ω := Ω) (approxScale lam)).stronglyMeasurable)).aestronglyMeasurable
  refine memLp_of_lintegral_enorm_rpow_lt_top hp hsm ?_
  obtain ⟨C, hC⟩ := exists_enorm_bdist_sq_mul_approxRem_le hn hΩ hτ0 hτ1 hτlam
  calc ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * approxRem Ω (approxScale lam) μ x‖ₑ ^ p
      ≤ ENNReal.ofReal C ^ p * ∫⁻ x in Ω, localPotential Ω lam μ x ^ p :=
        lintegral_enorm_rpow_le_mul ENNReal.ofReal_ne_top hp0 (fun x ↦ hC μ x)
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top) hb

/-- **§3.5, (b) ⇒ (a)** of Theorem 3.1 (p. 579), for `1 ≤ p < ∞`: if `T_λ μ ∈ L^p(Ω)` for some
`λ ∈ (0, 1)`, there is `u ∈ L^p(Ω)` with `Δu = μ` (`u = K(μ) − S(R(μ))`). -/
theorem section35 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    ∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hτ0, -⟩ := approxScale_spec hlam
  have h1 := memLp_approxSol hn hΩ hμ hp hlam hb
  have h2 := memLp_bdist_sq_mul_approxRem hn hΩ hμ hp hlam hb
  obtain ⟨M, hM⟩ := exists_solution_of_memLp hn hΩ hp
  obtain ⟨w, hw, hwΦ, -⟩ := hM (approxRem Ω (approxScale lam) μ) h2
  have hint : ∀ v : E → ℝ, MemLp v (ENNReal.ofReal p) (volume.restrict Ω) →
      LocallyIntegrableOn v Ω := fun v hv ↦ by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
    have hi : IntegrableOn v Ω := hv.integrable (ENNReal.one_le_ofReal.2 hp)
    exact hi.locallyIntegrableOn
  refine ⟨fun x ↦ approxSol Ω (approxScale lam) μ x - w x, h1.sub hw, ⟨?_, ?_⟩⟩
  · exact (hint _ h1).sub (hint _ hw)
  · intro Φ hΦ
    have i1 := integrable_mul_laplacian_of_locallyIntegrableOn (hint _ h1) hΦ
    have i2 := integrable_mul_laplacian_of_locallyIntegrableOn (hint _ hw) hΦ
    have e : ∀ x, (approxSol Ω (approxScale lam) μ x - w x) * Δ Φ x =
        approxSol Ω (approxScale lam) μ x * Δ Φ x - w x * Δ Φ x := fun x ↦ sub_mul _ _ _
    simp_rw [e]
    rw [integral_sub i1 i2, integral_approxSol_mul_laplacian hn hΩ hμ hτ0 hΦ, hwΦ Φ hΦ]
    ring

end Approx

end BrOC
