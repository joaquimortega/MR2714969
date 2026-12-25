/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

/-!
# §3.3: (a) ⇒ (b) of Theorem 3.1 (M07)

See `blueprint/M07_Section33.md`.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), pp. 576–577.

If `Δu = μ` weakly on `Ω` and `u ∈ L^p(Ω)`, `1 ≤ p < ∞`, then the local Newtonian potential
`T_λ μ(x) = ∫_{B(x, λδ(x))} |x − y|^{2−n} dμ(y)` is in `L^p(Ω)` for every `0 < λ < 1`.

Route (README §2.7, NOTEBOOK N7-1): the paper's averaged Green formula is replaced by M02's a.e.
mean-value inequality `c T_λ μ(x) ≤ u * η_R(x) − u(x)` with `R = √λ δ(x)`; then
`|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|`, the power-mean inequality, and Tonelli with
`δ(x) ≃ δ(y)` on `{|x − y| < √λ δ(x)}`.  No hypothesis on `Ω` is needed (not even openness):
`T_λ μ(x) = 0` when `δ(x) = 0`.

* `lintegral_rpow_le_measure_mul` (`Basic.lean`, shared): `(∫_S f)^p ≤ ν(S)^{p−1} ∫_S f^p`
  (`p ≥ 1`).
* `enorm_mollify_rpow_le`: `|u * η_R(x)|^p ≤ c_E^p |B₁|^{p−1} R^{−n} ∫_{B(x,R)} |u|^p`.
* `lintegral_indicator_bdist_rpow_le`, `lintegral_bdist_rpow_mul_lintegral_ball_le`: the Tonelli
  step.
* `exists_ae_localPotential_le`: the pointwise a.e. bound.
* `exists_lintegral_localPotential_rpow_le`: `‖T_λ μ‖_p^p ≤ C ‖u‖_p^p`; `section33`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mollifier bound in `L^p` form: for `R > 0` and `p ≥ 1`,
`|u * η_R(x)|^p ≤ c_E^p |B₁|^{p−1} R^{−n} ∫_{B(x,R)} |u|^p`, `c_E = (mollifierMass E)⁻¹`. -/
theorem enorm_mollify_rpow_le {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : AEStronglyMeasurable u (volume.restrict (ball x R))) {p : ℝ} (hp : 1 ≤ p) :
    ‖mollify R u x‖ₑ ^ p ≤
      ENNReal.ofReal (mollifierMass E)⁻¹ ^ p * volume (ball (0 : E) 1) ^ (p - 1) *
        (ENNReal.ofReal R ^ (-(finrank ℝ E : ℝ)) * ∫⁻ y in ball x R, ‖u y‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hρ0 : ENNReal.ofReal R ≠ 0 := by simpa using hR
  have hρt : ENNReal.ofReal R ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := enorm_mollify_le hR u x
  have h2 := ENNReal.rpow_le_rpow h1 hp0
  have h3 := lintegral_rpow_le_measure_mul volume (ball x R) (f := fun y => ‖u y‖ₑ)
    hu.eNorm hp
  have hvol : volume (ball x R) =
      ENNReal.ofReal R ^ (finrank ℝ E : ℝ) * volume (ball (0 : E) 1) := by
    rw [Measure.addHaar_ball_of_pos volume x hR, ENNReal.ofReal_pow hR.le,
      ENNReal.rpow_natCast]
  have hc : ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) =
      ENNReal.ofReal (mollifierMass E)⁻¹ * ENNReal.ofReal R ^ (-(finrank ℝ E : ℝ)) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 mollifierMass_pos.le),
      ENNReal.ofReal_inv_of_pos (pow_pos hR _), ENNReal.ofReal_pow hR.le, ENNReal.rpow_neg,
      ENNReal.rpow_natCast]
  rw [hc] at h2
  rw [hvol] at h3
  set c' := ENNReal.ofReal (mollifierMass E)⁻¹
  set ρ := ENNReal.ofReal R
  set I := ∫⁻ y in ball x R, ‖u y‖ₑ
  set J := ∫⁻ y in ball x R, ‖u y‖ₑ ^ p
  set V := volume (ball (0 : E) 1)
  set n : ℝ := (finrank ℝ E : ℝ)
  calc ‖mollify R u x‖ₑ ^ p ≤ (c' * ρ ^ (-n)) ^ p * I ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]; exact h2
    _ ≤ (c' * ρ ^ (-n)) ^ p * ((ρ ^ n * V) ^ (p - 1) * J) := by gcongr
    _ = c' ^ p * V ^ (p - 1) * (ρ ^ (-n) * J) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0,
          ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 1),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have : ρ ^ (-n * p) * ρ ^ (n * (p - 1)) = ρ ^ (-n) := by
          rw [← ENNReal.rpow_add _ _ hρ0 hρt]; congr 1; ring
        calc c' ^ p * ρ ^ (-n * p) * (ρ ^ (n * (p - 1)) * V ^ (p - 1) * J)
            = c' ^ p * V ^ (p - 1) * (ρ ^ (-n * p) * ρ ^ (n * (p - 1))) * J := by ring
          _ = _ := by rw [this]; ring

/-- **The Tonelli kernel.** For `0 < τ < 1` and every `y`:
`∫ 1[|x − y| < τδ(x)] (τδ(x))^{−n} dx ≤ |B₁| ((1 + τ)/(1 − τ))^n`
(on the set, `δ(x) ≥ δ(y)/(1 + τ)` and `x ∈ B(y, τδ(y)/(1 − τ))`). -/
theorem lintegral_indicator_bdist_rpow_le (Ω : Set E) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (y : E) :
    ∫⁻ x, {x | dist x y < τ * bdist Ω x}.indicator
        (fun x ↦ ENNReal.ofReal (τ * bdist Ω x) ^ (-(finrank ℝ E : ℝ))) x ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) := by
  have hpos : ∀ x ∈ {x | dist x y < τ * bdist Ω x}, 0 < bdist Ω x := fun x hx => by
    have : 0 < τ * bdist Ω x := lt_of_le_of_lt dist_nonneg hx
    exact pos_of_mul_pos_right this hτ0.le
  by_cases hy : bdist Ω y = 0
  · have hS : {x | dist x y < τ * bdist Ω x} = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have h1 := (bdist_comparable (Ω := Ω) (le_of_lt hx)).1
      have := hpos x hx
      nlinarith
    rw [hS]; simp
  have hyp : 0 < bdist Ω y := lt_of_le_of_ne (bdist_nonneg Ω y) (Ne.symm hy)
  set a := τ * bdist Ω y / (1 + τ) with ha
  set ρ := τ / (1 - τ) * bdist Ω y with hρ
  have ha0 : 0 < a := by positivity
  have hρ0 : 0 < ρ := by
    have : 0 < 1 - τ := by linarith
    positivity
  have hn : -(finrank ℝ E : ℝ) ≤ 0 := by simp
  calc _ ≤ ∫⁻ x, (ball y ρ).indicator (fun _ => ENNReal.ofReal a ^ (-(finrank ℝ E : ℝ))) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ {x | dist x y < τ * bdist Ω x}
        · rw [indicator_of_mem hx]
          have hxb : x ∈ ball y ρ := setOf_dist_lt_subset_ball hτ1 y hx
          rw [indicator_of_mem hxb]
          apply ennreal_rpow_le_rpow_of_nonpos _ hn
          apply ENNReal.ofReal_le_ofReal
          have h2 := (bdist_comparable (Ω := Ω) (le_of_lt hx)).2
          rw [ha, div_le_iff₀ (by linarith)]
          nlinarith
        · rw [indicator_of_notMem hx]; exact bot_le
    _ = ENNReal.ofReal a ^ (-(finrank ℝ E : ℝ)) * volume (ball y ρ) := by
        rw [lintegral_indicator_const measurableSet_ball]
    _ = _ := by
        have key : ENNReal.ofReal a ^ (-(finrank ℝ E : ℝ)) * ENNReal.ofReal (ρ ^ finrank ℝ E) =
            ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ha0.le,
            ← ENNReal.ofReal_inv_of_pos (pow_pos ha0 _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : (1 - τ) ≠ 0 := by linarith
          have : (1 + τ) ≠ 0 := by linarith
          rw [← inv_pow, ← mul_pow]
          congr 1
          rw [hρ, ha]
          field_simp
        rw [Measure.addHaar_ball_of_pos volume y hρ0, ← mul_assoc,
          mul_comm _ (volume (ball (0:E) 1)),
          key]

/-- **The Tonelli step**: for `0 < τ < 1` and `g ≥ 0` a.e.-measurable on `Ω`,
`∫_Ω (τδ(x))^{−n} ∫_{B(x,τδ(x))} g(y) dy dx ≤ |B₁| ((1 + τ)/(1 − τ))^n ∫_Ω g`.
(For `δ(x) = 0` the integrand is `∞ · 0 = 0`.) -/
theorem lintegral_bdist_rpow_mul_lintegral_ball_le {Ω : Set E} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {g : E → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict Ω)) :
    ∫⁻ x in Ω, ENNReal.ofReal (τ * bdist Ω x) ^ (-(finrank ℝ E : ℝ)) *
        ∫⁻ y in ball x (τ * bdist Ω x), g y ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) *
        ∫⁻ y in Ω, g y := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set D : Set (E × E) := {q | dist q.2 q.1 < τ * bdist Ω q.1} with hD
  set f : E × E → ℝ≥0∞ := fun q => ENNReal.ofReal (τ * bdist Ω q.1) ^ (-n)
  have hDo : IsOpen D := isOpen_lt (continuous_dist.comp (continuous_snd.prodMk continuous_fst))
    (continuous_const.mul ((continuous_bdist Ω).comp continuous_fst))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((measurable_bdist Ω).comp measurable_fst))).pow_const _
  have hk : Measurable (D.indicator f) := hf.indicator hDo.measurableSet
  have hky : ∀ y, Measurable (fun x => D.indicator f (x, y)) := fun y =>
    hk.comp (measurable_id.prodMk measurable_const)
  have step1 : ∀ x, ENNReal.ofReal (τ * bdist Ω x) ^ (-n) * ∫⁻ y in ball x (τ * bdist Ω x), g y ≤
      ∫⁻ y in Ω, D.indicator f (x, y) * g y := by
    intro x
    by_cases h0 : bdist Ω x = 0
    · simp [h0]
    have hpos : 0 < bdist Ω x := lt_of_le_of_ne (bdist_nonneg Ω x) (Ne.symm h0)
    have hsub := ball_subset_of_le_one (Ω := Ω) hτ1.le x
    have hfin : ENNReal.ofReal (τ * bdist Ω x) ^ (-n) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero
        (by simpa using (by positivity : 0 < τ * bdist Ω x)) ENNReal.ofReal_ne_top
    have e : ∫⁻ y in ball x (τ * bdist Ω x), g y =
        ∫⁻ y in Ω, (ball x (τ * bdist Ω x)).indicator g y := by
      rw [setLIntegral_indicator measurableSet_ball, inter_eq_left.2 hsub]
    rw [e, ← lintegral_const_mul' _ _ hfin]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ ball x (τ * bdist Ω x)
    · have : (x, y) ∈ D := by simpa [hD] using hy
      rw [indicator_of_mem hy, indicator_of_mem this]
    · have : (x, y) ∉ D := by simpa [hD] using hy
      rw [indicator_of_notMem hy, indicator_of_notMem this]; simp
  have hK : volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ball_lt_top).ne ENNReal.ofReal_ne_top
  calc _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, D.indicator f (x, y) * g y := lintegral_mono step1
    _ = ∫⁻ y in Ω, ∫⁻ x in Ω, D.indicator f (x, y) * g y := by
        refine lintegral_lintegral_swap ?_
        exact (hk.aemeasurable.mul (hg.comp_snd))
    _ ≤ ∫⁻ y in Ω, volume (ball (0 : E) 1) *
          ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) * g y := by
        refine lintegral_mono fun y => ?_
        rw [lintegral_mul_const _ (hky y)]
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans ?_
        refine le_trans (lintegral_mono fun x => ?_)
          (lintegral_indicator_bdist_rpow_le Ω hτ0 hτ1 y)
        by_cases hx : x ∈ {x | dist x y < τ * bdist Ω x}
        · have : (x, y) ∈ D := by simpa [hD, dist_comm] using hx
          rw [indicator_of_mem hx, indicator_of_mem this]
        · have : (x, y) ∉ D := by simpa [hD, dist_comm] using hx
          rw [indicator_of_notMem hx, indicator_of_notMem this]
    _ = _ := lintegral_const_mul' _ _ hK

/-- **Pointwise bound** (M02's mean-value inequality with `τ = √λ`, `R = √λ δ(x)`, so that
`τR = λδ(x)`): there is `c > 0` such that whenever `Δu = μ` weakly on `Ω`, for a.e. `x` with
`δ(x) > 0`, `c T_λ μ(x) ≤ |u * η_R(x)| + |u(x)|`. -/
theorem exists_ae_localPotential_le [Nontrivial E] {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, 0 < bdist Ω x →
        ENNReal.ofReal c * localPotential Ω lam μ x ≤
          ‖mollify (√lam * bdist Ω x) u x‖ₑ + ‖u x‖ₑ := by
  have hτ0 : 0 < √lam := Real.sqrt_pos.2 hlam.1
  have hτ1 : √lam < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hlam.2)
  obtain ⟨c, hc0, hc⟩ := exists_ae_lintegral_edist_rpow_le (E := E) hτ0 hτ1
  refine ⟨c, hc0, fun Ω u μ h hμ => ?_⟩
  filter_upwards [hc Ω u μ h hμ] with x hx hδ
  have hR : 0 < √lam * bdist Ω x := mul_pos hτ0 hδ
  have hlt : √lam * bdist Ω x < bdist Ω x := mul_lt_of_lt_one_left hδ hτ1
  have h1 := hx _ hR (closedBall_subset_of_lt_bdist hlt)
  have hr : √lam * (√lam * bdist Ω x) = lam * bdist Ω x := by
    rw [← mul_assoc, Real.mul_self_sqrt hlam.1.le]
  rw [hr] at h1
  refine h1.trans ?_
  set a := mollify (√lam * bdist Ω x) u x
  set b := u x
  calc ENNReal.ofReal (a - b) ≤ ENNReal.ofReal (|a| + |b|) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self a, neg_abs_le b])
    _ = _ := by rw [ENNReal.ofReal_add (abs_nonneg a) (abs_nonneg b), Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs]

/-- **(a) ⇒ (b), quantitative**: for `1 ≤ p` and `0 < λ < 1` there is `C` (depending on `n`,
`p`, `λ`) with `∫_Ω (T_λ μ)^p ≤ C ∫_Ω |u|^p` whenever `Δu = μ` weakly on `Ω` and `μ` is finite on
the compact subsets of `Ω` (`u` is a.e.-strongly measurable on `Ω`, being locally integrable). -/
theorem exists_lintegral_localPotential_rpow_le [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ENNReal.ofReal C * ∫⁻ x in Ω, ‖u x‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hτ0 : 0 < √lam := Real.sqrt_pos.2 hlam.1
  have hτ1 : √lam < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hlam.2)
  obtain ⟨c, hc0, hc⟩ := exists_ae_localPotential_le (E := E) hlam
  have hcne : ENNReal.ofReal c ≠ 0 := by simpa using hc0
  set V := volume (ball (0 : E) 1)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set K₁ : ℝ≥0∞ := ENNReal.ofReal (mollifierMass E)⁻¹ ^ p * V ^ (p - 1) with hK₁
  set Kτ : ℝ≥0∞ := V * ENNReal.ofReal (((1 + √lam) / (1 - √lam)) ^ finrank ℝ E)
  set A : ℝ≥0∞ := ENNReal.ofReal c ^ (-p) * 2 ^ (p - 1)
  have hAt : A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hcne ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
  have hK₁t : K₁ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hVt)
  have hKτt : Kτ ≠ ⊤ := ENNReal.mul_ne_top hVt ENNReal.ofReal_ne_top
  have hK : A * (K₁ * Kτ + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top hAt (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK₁t hKτt, by simp⟩)
  refine ⟨(A * (K₁ * Kτ + 1)).toReal, fun Ω u μ h hμ => ?_⟩
  rw [ENNReal.ofReal_toReal hK]
  have hu : AEStronglyMeasurable u (volume.restrict Ω) := h.1.aestronglyMeasurable
  set g : E → ℝ≥0∞ := fun y => ‖u y‖ₑ ^ p with hg
  have hgm : AEMeasurable g (volume.restrict Ω) := hu.eNorm.pow_const p
  set F : E → ℝ≥0∞ := fun x => ENNReal.ofReal (√lam * bdist Ω x) ^ (-(finrank ℝ E : ℝ)) *
    ∫⁻ y in ball x (√lam * bdist Ω x), g y with hF
  have hpt : ∀ᵐ x ∂(volume.restrict Ω),
      localPotential Ω lam μ x ^ p ≤ A * (K₁ * F x + g x) := by
    filter_upwards [ae_restrict_of_ae (hc Ω u μ h hμ)] with x hx
    by_cases h0 : bdist Ω x = 0
    · have : localPotential Ω lam μ x = 0 := by simp [localPotential, h0]
      rw [this, ENNReal.zero_rpow_of_pos (by linarith)]
      exact bot_le
    have hδ : 0 < bdist Ω x := lt_of_le_of_ne (bdist_nonneg Ω x) (Ne.symm h0)
    have hx := hx hδ
    set T := localPotential Ω lam μ x
    set m := mollify (√lam * bdist Ω x) u x
    have hR : 0 < √lam * bdist Ω x := mul_pos hτ0 hδ
    have h1 : T ≤ (ENNReal.ofReal c)⁻¹ * (‖m‖ₑ + ‖u x‖ₑ) :=
      (ENNReal.mul_le_iff_le_inv hcne ENNReal.ofReal_ne_top).1 hx
    have h2 : T ^ p ≤ ENNReal.ofReal c ^ (-p) * (‖m‖ₑ + ‖u x‖ₑ) ^ p := by
      calc T ^ p ≤ ((ENNReal.ofReal c)⁻¹ * (‖m‖ₑ + ‖u x‖ₑ)) ^ p := ENNReal.rpow_le_rpow h1 hp0
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.inv_rpow, ENNReal.rpow_neg]
    have h3 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖m‖ₑ ‖u x‖ₑ hp
    have h4 : ‖m‖ₑ ^ p ≤ K₁ * F x := by
      have := enorm_mollify_rpow_le hR (hu.mono_measure
        (Measure.restrict_mono (ball_subset_of_le_one hτ1.le x) le_rfl)) hp
      simpa only [hK₁, hF, hg, mul_assoc] using this
    calc T ^ p ≤ ENNReal.ofReal c ^ (-p) * (‖m‖ₑ + ‖u x‖ₑ) ^ p := h2
      _ ≤ ENNReal.ofReal c ^ (-p) * (2 ^ (p - 1) * (‖m‖ₑ ^ p + ‖u x‖ₑ ^ p)) := by gcongr
      _ ≤ ENNReal.ofReal c ^ (-p) * (2 ^ (p - 1) * (K₁ * F x + g x)) := by gcongr
      _ = A * (K₁ * F x + g x) := (mul_assoc _ _ _).symm
  have hF3 : ∫⁻ x in Ω, F x ≤ Kτ * ∫⁻ y in Ω, g y :=
    lintegral_bdist_rpow_mul_lintegral_ball_le hτ0 hτ1 hgm
  calc ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, A * (K₁ * F x + g x) :=
        lintegral_mono_ae hpt
    _ = A * (K₁ * (∫⁻ x in Ω, F x) + ∫⁻ x in Ω, g x) := by
        rw [lintegral_const_mul' _ _ hAt, lintegral_add_right' _ hgm,
          lintegral_const_mul' _ _ hK₁t]
    _ ≤ A * (K₁ * (Kτ * ∫⁻ y in Ω, g y) + ∫⁻ x in Ω, g x) := by gcongr
    _ = A * (K₁ * Kτ + 1) * ∫⁻ x in Ω, ‖u x‖ₑ ^ p := by
        simp only [hg]; ring

/-- **§3.3: (a) ⇒ (b) of Theorem 3.1.**  If `Δu = μ` weakly on `Ω` with `u ∈ L^p(Ω)`,
`1 ≤ p`, then `T_λ μ ∈ L^p(Ω)` for every `0 < λ < 1`.  (No regularity of `Ω` is needed; the
hypothesis `IsOpen Ω` of the planned statement is dropped, see `blueprint/M07_Section33.md`.) -/
theorem section33 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω)) (hΔ : IsWeakLaplacian Ω u μ)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨C, hC⟩ := exists_lintegral_localPotential_rpow_le (E := E) hp hlam
  have hp0 : 0 < p := by linarith
  have h3 : ∫⁻ x in Ω, ‖u x‖ₑ ^ p < ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal p)
      (by simpa using hp0) ENNReal.ofReal_ne_top hu.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  exact lt_of_le_of_lt (hC Ω u μ hΔ hμ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3)

end BrOC
