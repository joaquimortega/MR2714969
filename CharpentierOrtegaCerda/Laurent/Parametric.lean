/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Osgood

/-!
# M04 (part 1) — Circle averages depending on a parameter

Continuity and holomorphy of `x ↦ ∮ f(x, ξ) dσ(ξ)` (a `Real.circleAverage`) when the integrand is
jointly continuous and holomorphic in the parameter.  These are the only "holomorphy under the
integral sign" facts used by the Laurent projections of `Laurent/Projection.lean` and
`Laurent/TwoVar.lean` (blueprint `M04_Laurent.md`, §3.1).

* `continuousOn_circleAverage`: joint continuity on `U × {|ξ| = ρ}` gives continuity on `U`
  (any topological parameter space).
* `differentiableOn_circleAverage`: one complex parameter.
* `differentiableOn_circleAverage_prod`: a parameter in `ℂ × ℂ` (Osgood's lemma).
* `differentiableOn_circleAverage_circleAverage`: iterated circle averages (torus integrals) with a
  parameter in `ℂ × ℂ`.
-/

@[expose] public section

open Metric Set Filter Topology Complex MeasureTheory
open scoped Real Interval

namespace COC

/-- **Continuity of a parametric circle average.**  If `(x, ξ) ↦ f x ξ` is continuous on
`U × {|ξ| = ρ}`, then `x ↦ ∮ f x dσ` is continuous on `U`. -/
theorem continuousOn_circleAverage {X : Type*} [TopologicalSpace X] {f : X → ℂ → ℂ}
    {U : Set X} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn (fun p : X × ℂ ↦ f p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun x ↦ Real.circleAverage (f x) 0 ρ) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun p : U × ℝ ↦ f p.1 (circleMap 0 ρ p.2)) := by
    have : Continuous (fun p : U × ℝ ↦ ((p.1 : X), circleMap 0 ρ p.2)) := by fun_prop
    refine hf.comp_continuous this fun p ↦ ⟨p.1.2, ?_⟩
    simpa using circleMap_mem_sphere 0 hρ p.2
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun (x : U) (t : ℝ) ↦ f x (circleMap 0 ρ t)) hc 0
    (2 * π)).const_smul ((2 * π)⁻¹ : ℝ)

/-- **Holomorphy of a parametric circle average** (one complex parameter).  If `f` is jointly
continuous on `U × {|ξ| = ρ}` and holomorphic in the parameter on the open set `U` for every `ξ`
on the circle, then `z ↦ ∮ f z dσ` is holomorphic on `U`. -/
theorem differentiableOn_circleAverage {f : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hc : ContinuousOn (fun p : ℂ × ℂ ↦ f p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ))
    (hd : ∀ ξ ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z ↦ f z ξ) U) :
    DifferentiableOn ℂ (fun z ↦ Real.circleAverage (f z) 0 ρ) U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r := ε / 3 with hrdef
  have hr : 0 < r := by positivity
  have hsub : closedBall z₀ (2 * r) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ closedBall z₀ (2 * r) ×ˢ sphere (0 : ℂ) ρ, ‖f p.1 p.2‖ ≤ C :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
      (hc.mono (prod_mono hsub subset_rfl))
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ
  set F : ℂ → ℝ → ℂ := fun z θ ↦ f z (circleMap 0 ρ θ)
  set F' : ℂ → ℝ → ℂ := fun z θ ↦ deriv (fun w ↦ f w (circleMap 0 ρ θ)) z
  have hFcont : ∀ z ∈ U, Continuous (F z) := fun z hz ↦
    hc.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 ρ))
      (fun θ ↦ ⟨hz, hmem θ⟩)
  have hballU : ∀ z ∈ ball z₀ r, closedBall z r ⊆ U := by
    intro z hz
    refine (closedBall_subset_closedBall' ?_).trans hsub
    rw [mem_ball] at hz; linarith
  have hderiv : ∀ θ, ∀ z ∈ ball z₀ r, HasDerivAt (fun w ↦ F w θ) (F' z θ) z := fun θ z hz ↦
    ((hd _ (hmem θ)).differentiableAt
      (hU.mem_nhds (hballU z hz (mem_closedBall_self hr.le)))).hasDerivAt
  have hbound : ∀ θ, ∀ z ∈ ball z₀ r, ‖F' z θ‖ ≤ C / r := by
    intro θ z hz
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hd _ (hmem θ)).diffContOnCl_ball (hballU z hz)) fun w hw ↦ ?_
    refine hC (w, _) ⟨?_, hmem θ⟩
    have : dist w z = r := hw
    rw [mem_ball] at hz
    change dist w z₀ ≤ 2 * r
    linarith [dist_triangle w z z₀]
  -- measurability of the derivative, as a limit of slopes
  set u : ℕ → ℂ := fun n ↦ z₀ + ((r / (n + 2) : ℝ) : ℂ) with hu
  have hu_ball : ∀ n, u n ∈ ball z₀ r := by
    intro n
    have h2 : (0 : ℝ) < n + 2 := by positivity
    simp only [hu, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos hr h2)]
    exact div_lt_self hr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hu_lim : Tendsto u atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa [hu] using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0 |>.comp this)
    · refine Eventually.of_forall fun n ↦ ?_
      have h2 : (0 : ℝ) < n + 2 := by positivity
      simp only [hu, mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact (div_pos hr h2).ne'
  have hF'meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 (2 * π))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n θ ↦ slope (fun w ↦ F w θ) z₀ (u n)) (fun n ↦ ?_) (ae_of_all _ fun θ ↦ ?_)
    · simp only [slope_def_module]
      exact (((hFcont _ (hsub (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)) (hu_ball n)))).sub
        (hFcont _ hz₀)).const_smul ((u n - z₀)⁻¹ : ℂ)).aestronglyMeasurable
    · exact (hasDerivAt_iff_tendsto_slope.mp
        (hderiv θ z₀ (mem_ball_self hr))).comp hu_lim
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (bound := fun _ ↦ C / r) (F := F) (F' := F')
    (ball_mem_nhds z₀ hr)
    (eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ (hFcont z hz).aestronglyMeasurable)
    ((hFcont z₀ hz₀).intervalIntegrable _ _) hF'meas
    (ae_of_all _ fun θ _ z hz ↦ hbound θ z hz) intervalIntegrable_const
    (ae_of_all _ fun θ _ z hz ↦ hderiv θ z hz)
  exact (key.2.differentiableAt.const_smul ((2 * π)⁻¹ : ℝ)).differentiableWithinAt

/-- **Holomorphy of a parametric circle average** (parameter in `ℂ × ℂ`), from the one-variable
case and Osgood's lemma `COC.differentiableOn_of_separately`. -/
theorem differentiableOn_circleAverage_prod {f : ℂ × ℂ → ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ ↦ f p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ))
    (hd : ∀ ξ ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z ↦ f z ξ) U) :
    DifferentiableOn ℂ (fun z ↦ Real.circleAverage (f z) 0 ρ) U := by
  refine differentiableOn_of_separately hU (continuousOn_circleAverage hρ hc) ?_ ?_
  · intro z hz
    have hU₁ : IsOpen {w : ℂ | (w, z.2) ∈ U} :=
      hU.preimage (continuous_id.prodMk continuous_const)
    refine (differentiableOn_circleAverage hU₁ hρ (f := fun w ξ ↦ f (w, z.2) ξ) ?_
      (fun ξ hξ ↦ (hd ξ hξ).comp (differentiableOn_id.prodMk (differentiableOn_const _))
        fun w hw ↦ hw)).differentiableAt (hU₁.mem_nhds (by simpa using hz))
    exact hc.comp (Continuous.continuousOn (by fun_prop) (f := fun p : ℂ × ℂ ↦ ((p.1, z.2), p.2)))
      fun p hp ↦ ⟨hp.1, hp.2⟩
  · intro z hz
    have hU₂ : IsOpen {w : ℂ | (z.1, w) ∈ U} :=
      hU.preimage (continuous_const.prodMk continuous_id)
    refine (differentiableOn_circleAverage hU₂ hρ (f := fun w ξ ↦ f (z.1, w) ξ) ?_
      (fun ξ hξ ↦ (hd ξ hξ).comp ((differentiableOn_const _).prodMk differentiableOn_id)
        fun w hw ↦ hw)).differentiableAt (hU₂.mem_nhds (by simpa using hz))
    exact hc.comp (Continuous.continuousOn (by fun_prop) (f := fun p : ℂ × ℂ ↦ ((z.1, p.1), p.2)))
      fun p hp ↦ ⟨hp.1, hp.2⟩

/-- **Holomorphy of a parametric torus average** `z ↦ ∮∮ f z ξ₁ ξ₂ dσ(ξ₂) dσ(ξ₁)` (iterated
circle averages, outer variable `ξ₁` on `|ξ₁| = ρ₁`, inner variable `ξ₂` on `|ξ₂| = ρ₂`), for a
parameter in `ℂ × ℂ`. -/
theorem differentiableOn_circleAverage_circleAverage {f : ℂ × ℂ → ℂ → ℂ → ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2)
      (U ×ˢ (sphere (0 : ℂ) ρ₁ ×ˢ sphere (0 : ℂ) ρ₂)))
    (hd : ∀ ξ₁ ∈ sphere (0 : ℂ) ρ₁, ∀ ξ₂ ∈ sphere (0 : ℂ) ρ₂,
      DifferentiableOn ℂ (fun z ↦ f z ξ₁ ξ₂) U) :
    DifferentiableOn ℂ
      (fun z ↦ Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (f z ξ₁) 0 ρ₂) 0 ρ₁) U := by
  refine differentiableOn_circleAverage_prod hU hρ₁
    (f := fun z ξ₁ ↦ Real.circleAverage (f z ξ₁) 0 ρ₂) ?_ fun ξ₁ hξ₁ ↦ ?_
  · exact continuousOn_circleAverage (X := (ℂ × ℂ) × ℂ) (f := fun p ξ₂ ↦ f p.1 p.2 ξ₂) hρ₂
      (hc.comp (Continuous.continuousOn (by fun_prop)
        (f := fun p : ((ℂ × ℂ) × ℂ) × ℂ ↦ (p.1.1, p.1.2, p.2))) fun p hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩)
  · exact differentiableOn_circleAverage_prod hU hρ₂ (f := fun z ξ₂ ↦ f z ξ₁ ξ₂)
      (hc.comp (Continuous.continuousOn (by fun_prop)
        (f := fun p : (ℂ × ℂ) × ℂ ↦ (p.1, ξ₁, p.2))) fun p hp ↦ ⟨hp.1, hξ₁, hp.2⟩)
      fun ξ₂ hξ₂ ↦ hd ξ₁ hξ₁ ξ₂ hξ₂

end COC
