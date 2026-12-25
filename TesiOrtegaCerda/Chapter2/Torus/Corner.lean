/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Torus.Defs
public import CharpentierOrtegaCerda.Laurent.Log
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# M22: the corner `{r < |z_j| < 1}` and Cauchy integrals in one of the variables

* `eqOn_zero_of_corner`: the identity theorem from a corner to the polydisc.
* `differentiableOn_circleAverage_param`: a circle average of a holomorphic family is holomorphic.
* `extPlus`: the part of the Laurent series with nonnegative exponents, on the whole disc.

Blueprint `M22_RudinDn.md`; the proof is section C of `reviews/rv5_M21_M22.md`.
-/

@[expose] public section

open Metric Set Filter Topology Complex MeasureTheory
open scoped Real

namespace Tesi.Torus

variable {n : ℕ} {r : ℝ}

theorem corner_eq_pi (n : ℕ) (r : ℝ) : corner n r = univ.pi fun _ ↦ COC.annulus r 1 := by
  ext z
  simp [corner, COC.annulus]

theorem isOpen_corner (n : ℕ) (r : ℝ) : IsOpen (corner n r) := by
  rw [corner_eq_pi]
  exact isOpen_set_pi finite_univ fun _ _ ↦ COC.isOpen_annulus r 1

theorem isPreconnected_corner (n : ℕ) (r : ℝ) : IsPreconnected (corner n r) := by
  rw [corner_eq_pi]
  exact isPreconnected_univ_pi fun _ ↦ COC.isPreconnected_annulus r 1

theorem corner_mono {r' : ℝ} (h : r ≤ r') : corner n r' ⊆ corner n r :=
  fun _ hz j ↦ ⟨h.trans_lt (hz j).1, (hz j).2⟩

theorem ball_zero_one_eq_pi (n : ℕ) :
    ball (0 : Fin n → ℂ) 1 = univ.pi fun _ ↦ ball (0 : ℂ) 1 := by
  rw [ball_pi _ one_pos]
  rfl

theorem mem_ball_zero_one_iff {z : Fin n → ℂ} : z ∈ ball (0 : Fin n → ℂ) 1 ↔ ∀ j, ‖z j‖ < 1 := by
  simp [ball_zero_one_eq_pi]

theorem corner_subset_ball (n : ℕ) (r : ℝ) : corner n r ⊆ ball 0 1 :=
  fun _ hz ↦ mem_ball_zero_one_iff.2 fun j ↦ (hz j).2

theorem update_mem_corner {z : Fin n → ℂ} (hz : z ∈ corner n r) (j : Fin n) {ζ : ℂ}
    (hζ : ζ ∈ COC.annulus r 1) : Function.update z j ζ ∈ corner n r := by
  intro i
  rcases eq_or_ne i j with rfl | h
  · rw [Function.update_self]
    exact hζ
  · rw [Function.update_of_ne h]
    exact hz i

theorem update_mem_ball {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) (j : Fin n) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : Function.update z j ζ ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_ball_zero_one_iff] at hz ⊢
  intro i
  rcases eq_or_ne i j with rfl | h
  · simpa using hζ
  · simpa [h] using hz i

theorem differentiable_update_prod (j : Fin n) :
    Differentiable ℂ fun p : (Fin n → ℂ) × ℂ ↦ Function.update p.1 j p.2 := by
  refine differentiable_pi.2 fun i ↦ ?_
  rcases eq_or_ne i j with rfl | h
  · simp only [Function.update_self]
    exact differentiable_snd
  · simp only [Function.update_of_ne h]
    exact differentiable_pi.1 differentiable_fst i

theorem differentiable_update (z : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ fun ζ : ℂ ↦ Function.update z j ζ :=
  (differentiable_update_prod j).comp ((differentiable_const z).prodMk differentiable_id)

theorem nonempty_corner (n : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) : (corner n r).Nonempty := by
  refine ⟨fun _ ↦ (((r + 1) / 2 : ℝ) : ℂ), fun _ ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  constructor <;> linarith

/-- **Identity theorem**: a holomorphic function on the polydisc which vanishes on a corner is
zero. -/
theorem eqOn_zero_of_corner {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hr : 0 ≤ r) (hr1 : r < 1) (h0 : ∀ z ∈ corner n r, F z = 0) : EqOn F 0 (ball 0 1) := by
  obtain ⟨z, hz⟩ := nonempty_corner n hr hr1
  have ha := hF.analyticOnNhd_of_finiteDimensional isOpen_ball
  refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (corner_subset_ball n r hz) ?_
  filter_upwards [(isOpen_corner n r).mem_nhds hz] with w hw using h0 w hw

/-- A circle average of a continuous family of holomorphic functions is holomorphic. -/
theorem differentiableOn_circleAverage_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {K : E → ℂ → ℂ} {U : Set E} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ContinuousOn (fun p : E × ℂ ↦ K p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ))
    (hd : ∀ ζ ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun x ↦ K x ζ) U) :
    DifferentiableOn ℂ (fun x ↦ Real.circleAverage (K x) 0 ρ) U := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ
  have h : AnalyticOnNhd ℂ (fun x ↦ ∫ θ in Ioc 0 (2 * π), K x (circleMap 0 ρ θ)) U := by
    refine TauCeti.analyticOnNhd_integral_of_dominated hU (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (ae_of_all _ fun θ ↦ hd _ (hmem θ))
    · exact (hc.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 ρ))
        fun θ ↦ ⟨hx, hmem θ⟩).aestronglyMeasurable
    · obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x ε).prod (isCompact_sphere (0 : ℂ) ρ))
        |>.exists_bound_of_continuousOn (hc.mono (prod_mono hεU Subset.rfl))
      exact ⟨_, closedBall_mem_nhds x hε, fun _ ↦ C, integrable_const C,
        ae_of_all _ fun θ y hy ↦ hC (y, _) ⟨hy, hmem θ⟩⟩
  refine (h.differentiableOn.const_smul (2 * π)⁻¹).congr fun x _ ↦ ?_
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

/-- The part of the Laurent series of `F` with nonnegative exponents, evaluated at any point of
the unit disc (`F` holomorphic on `r < |ζ| < 1`): the radius of integration depends on `w`. -/
noncomputable def extPlus (r : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ := COC.lplus ((max r ‖w‖ + 1) / 2) F w

theorem extPlus_eq {F : ℂ → ℂ} (hr : 0 ≤ r) (hF : DifferentiableOn ℂ F (COC.annulus r 1)) {w : ℂ}
    {σ : ℝ} (hσ : max r ‖w‖ < σ) (hσ1 : σ < 1) : extPlus r F w = COC.lplus σ F w := by
  have h0 : r ≤ max r ‖w‖ := le_max_left _ _
  have h : DifferentiableOn ℂ (fun ζ ↦ ζ / (ζ - w) * F ζ) (COC.annulus (max r ‖w‖) 1) := by
    refine DifferentiableOn.mul (fun ζ hζ ↦ ?_)
      (hF.mono fun ζ hζ ↦ ⟨h0.trans_lt hζ.1, hζ.2⟩)
    have : ζ - w ≠ 0 := fun h ↦ by
      have h1 := (le_max_right r ‖w‖).trans_lt hζ.1
      rw [sub_eq_zero.1 h] at h1
      exact lt_irrefl _ h1
    exact (differentiableAt_id.div (differentiableAt_id.sub_const w) this).differentiableWithinAt
  unfold extPlus COC.lplus
  exact COC.circleAverage_eq_of_annulus (r₁ := max r ‖w‖) (r₂ := 1) (hr.trans h0)
    (show max r ‖w‖ < (max r ‖w‖ + 1) / 2 by linarith)
    (show (max r ‖w‖ + 1) / 2 < 1 by linarith) hσ hσ1 h

/-- `F = L⁺F + L⁻F` on the annulus. -/
theorem extPlus_add_lminus {F : ℂ → ℂ} (hr : 0 ≤ r) (hF : DifferentiableOn ℂ F (COC.annulus r 1))
    {w : ℂ} {ρ : ℝ} (hρ : r < ρ) (hρw : ρ < ‖w‖) (hw : ‖w‖ < 1) :
    extPlus r F w + COC.lminus ρ F w = F w := by
  have hmax : max r ‖w‖ = ‖w‖ := max_eq_right (hρ.trans hρw).le
  rw [extPlus_eq hr hF (σ := (‖w‖ + 1) / 2) (by rw [hmax]; linarith) (by linarith)]
  exact COC.lplus_add_lminus hr hρ (by linarith) hF hρw (by linarith)

/-- `L⁺` of a holomorphic family, at a point which moves holomorphically, is holomorphic. -/
theorem differentiableOn_extPlus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Φ : E → ℂ → ℂ} {w : E → ℂ} {U : Set E} (hU : IsOpen U) (hr : 0 ≤ r)
    (hr1 : r < 1) (hΦ : DifferentiableOn ℂ (fun p : E × ℂ ↦ Φ p.1 p.2) (U ×ˢ COC.annulus r 1))
    (hw : DifferentiableOn ℂ w U) (hw1 : ∀ x ∈ U, ‖w x‖ < 1) :
    DifferentiableOn ℂ (fun x ↦ extPlus r (Φ x) (w x)) U := by
  intro x₀ hx₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set σ : ℝ := (max r ‖w x₀‖ + 1) / 2 with hσ
  have hm : max r ‖w x₀‖ < 1 := max_lt hr1 (hw1 x₀ hx₀)
  have hσ1 : σ < 1 := by linarith
  have hrσ : r < σ := by linarith [le_max_left r ‖w x₀‖]
  set V : Set E := U ∩ w ⁻¹' ball 0 σ
  have hVo : IsOpen V := hw.continuousOn.isOpen_inter_preimage hU isOpen_ball
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, mem_ball_zero_iff.2 ?_⟩
    linarith [le_max_right r ‖w x₀‖]
  have hsph : sphere (0 : ℂ) σ ⊆ COC.annulus r 1 := COC.sphere_subset_annulus hrσ hσ1
  have hslice : ∀ x ∈ V, DifferentiableOn ℂ (Φ x) (COC.annulus r 1) := fun x hx ↦
    hΦ.comp ((differentiableOn_const x).prodMk differentiableOn_id) fun ζ hζ ↦ ⟨hx.1, hζ⟩
  have hne : ∀ x ∈ V, ∀ ζ ∈ sphere (0 : ℂ) σ, ζ - w x ≠ 0 := by
    intro x hx ζ hζ h
    have h1 := mem_ball_zero_iff.1 hx.2
    rw [← sub_eq_zero.1 h, mem_sphere_zero_iff_norm.1 hζ] at h1
    exact lt_irrefl _ h1
  have hK : DifferentiableOn ℂ (fun x ↦ Real.circleAverage (fun ζ ↦ ζ / (ζ - w x) * Φ x ζ) 0 σ)
      V := by
    refine differentiableOn_circleAverage_param hVo ((le_trans hr hrσ.le)) ?_ fun ζ hζ ↦ ?_
    · refine ContinuousOn.mul (continuousOn_snd.div ?_ fun p hp ↦ hne p.1 hp.1 p.2 hp.2)
        (hΦ.continuousOn.mono (prod_mono inter_subset_left hsph))
      exact continuousOn_snd.sub ((hw.continuousOn.mono inter_subset_left).comp
        continuousOn_fst fun p hp ↦ hp.1)
    · have hdiv : DifferentiableOn ℂ (fun x ↦ ζ / (ζ - w x)) V := fun x hx ↦ by
        have hw' := (hw.differentiableAt (hU.mem_nhds hx.1))
        have hsub : DifferentiableAt ℂ (fun y ↦ ζ - w y) x := hw'.const_sub ζ
        exact ((hsub.fun_inv (hne x hx ζ hζ)).const_mul ζ).differentiableWithinAt
      refine hdiv.mul ?_
      exact hΦ.comp (differentiableOn_id.prodMk (differentiableOn_const (c := ζ)))
        fun x hx ↦ ⟨hx.1, hsph hζ⟩
  refine (hK.differentiableAt (hVo.mem_nhds hx₀V)).congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hx₀V] with x hx
  refine extPlus_eq hr (hslice x hx) (max_lt hrσ ?_) hσ1
  exact mem_ball_zero_iff.1 hx.2

end Tesi.Torus
