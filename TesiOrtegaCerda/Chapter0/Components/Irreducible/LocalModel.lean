/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.SquarefreePart
public import TesiOrtegaCerda.Chapter0.ComponentsDefs
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The local model of a hypersurface

Near a point of a hypersurface `X` there are affine coordinates `(x, w)` in which `X` is the set of
zeros of a monic polynomial `P(x, w)` in `w`, with holomorphic coefficients in a ball, which has
simple roots where a holomorphic function `δ ≢ 0` does not vanish.
-/

open Set Metric Filter Polynomial
open scoped Topology

public section

namespace Tesi.Cousin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coordinates at `p` in which `X` is the zero set of a Weierstrass polynomial; the box of the
coordinates lies in `N`. -/
structure LocalModel (X : Set E) (p : E) (N : Set E) where
  /-- The number of the variables `x`. -/
  n : ℕ
  /-- The linear change of variables. -/
  M : ((Fin n → ℂ) × ℂ) ≃L[ℂ] E
  /-- The radius in `x`. -/
  r : ℝ
  /-- The radius in `w`. -/
  ρ : ℝ
  r_pos : 0 < r
  ρ_pos : 0 < ρ
  /-- The degree. -/
  e : ℕ
  /-- The coefficients. -/
  s : Fin e → (Fin n → ℂ) → ℂ
  /-- A holomorphic function, not locally zero, off whose zeros the roots are simple. -/
  δ : (Fin n → ℂ) → ℂ
  analytic_s : ∀ i, AnalyticOnNhd ℂ (s i) (ball 0 r)
  analytic_δ : AnalyticOnNhd ℂ δ (ball 0 r)
  frequently_δ : ∀ x ∈ ball (0 : Fin n → ℂ) r, ∃ᶠ z in 𝓝 x, δ z ≠ 0
  mem_dom : ∀ x ∈ ball (0 : Fin n → ℂ) r, ∀ w ∈ ball (0 : ℂ) ρ, p + M (x, w) ∈ N
  mem_iff : ∀ x ∈ ball (0 : Fin n → ℂ) r, ∀ w ∈ ball (0 : ℂ) ρ,
    p + M (x, w) ∈ X ↔ (TauCeti.Polynomial.monicOfCoeff fun i ↦ s i x).eval w = 0
  norm_root : ∀ x ∈ ball (0 : Fin n → ℂ) r, ∀ w,
    (TauCeti.Polynomial.monicOfCoeff fun i ↦ s i x).eval w = 0 → ‖w‖ < ρ / 2
  nodup : ∀ x ∈ ball (0 : Fin n → ℂ) r, δ x ≠ 0 →
    (TauCeti.Polynomial.monicOfCoeff fun i ↦ s i x).roots.Nodup

/-- The local model from coordinates in which a local equation has finite order in `w`. -/
private lemma exists_localModel_of_order {X : Set E} {p : E} {N : Set E}
    {n d : ℕ} (M : ((Fin n → ℂ) × ℂ) ≃L[ℂ] E) {f : E → ℂ} (hf : AnalyticAt ℂ f p)
    (hd : analyticOrderAt (fun w ↦ f (p + M (0, w))) 0 = d)
    (hN : ∀ᶠ z in 𝓝 p, z ∈ N ∧ (z ∈ X ↔ f z = 0)) : Nonempty (LocalModel X p N) := by
  have hφ : Continuous fun z ↦ p + M z := by fun_prop
  have hφ0 : p + M 0 = p := by simp
  have hg : AnalyticAt ℂ (fun z ↦ f (p + M z)) (0, 0) :=
    hf.comp_of_eq (analyticAt_const.add (M.analyticAt _)) hφ0
  obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ := hg.exists_weierstrassPreparation hd
  obtain ⟨r, hr, e, m, s, δ, hs, hδa, hδ, hS⟩ := exists_reduced_coeff hc
  have hN' : ∀ᶠ z in 𝓝 (0 : (Fin n → ℂ) × ℂ), p + M z ∈ N ∧ (p + M z ∈ X ↔ f (p + M z) = 0) :=
    (hφ.tendsto' 0 p hφ0).eventually hN
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1
    (hprep.and ((hu.continuousAt.eventually_ne hu0).and hN'))
  have hsmall : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), ∑ i, ‖c i x‖ < min (ρ / 2) 1 ^ d := by
    have h0 : Tendsto (fun x ↦ ∑ i, ‖c i x‖) (𝓝 0) (𝓝 (∑ _i : Fin d, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ ↦ by
        simpa [hc0 i] using (hc i).continuousAt.tendsto.norm
    rw [Finset.sum_const_zero] at h0
    exact h0.eventually_lt_const (pow_pos (lt_min (half_pos hρ) one_pos) _)
  obtain ⟨τ, hτ, hτs⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  set r' := min τ (min r ρ)
  have hr' : 0 < r' := lt_min hτ (lt_min hr hρ)
  have hxr : ∀ x ∈ ball (0 : Fin n → ℂ) r', x ∈ ball (0 : Fin n → ℂ) r := fun x hx ↦
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
  have hbox : ∀ x ∈ ball (0 : Fin n → ℂ) r', ∀ w ∈ ball (0 : ℂ) ρ,
      (x, w) ∈ ball ((0 : Fin n → ℂ), (0 : ℂ)) ρ := fun x hx w hw ↦ by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx, hw⟩
  have hroots : ∀ x ∈ ball (0 : Fin n → ℂ) r', ∀ w,
      (TauCeti.Polynomial.monicOfCoeff fun i ↦ s i x).eval w = 0 ↔
        (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x).eval w = 0 := fun x hx w ↦ by
    obtain ⟨h1, h2, -⟩ := hS x (hxr x hx)
    refine ⟨fun h ↦ eval_eq_zero_of_dvd_of_eval_eq_zero h1 h, fun h ↦ ?_⟩
    have := eval_eq_zero_of_dvd_of_eval_eq_zero h2 h
    rw [eval_pow] at this
    exact eq_zero_of_pow_eq_zero this
  refine ⟨⟨n, M, r', ρ, hr', hρ, e, s, δ, fun i x hx ↦ hs i x (hxr x hx),
    fun x hx ↦ hδa x (hxr x hx), fun x hx ↦ hδ x (hxr x hx),
    fun x hx w hw ↦ (hgood _ (hbox x hx w hw)).2.2.1, fun x hx w hw ↦ ?_, fun x hx w hw ↦ ?_,
    fun x hx hδx ↦ nodup_roots ((hS x (hxr x hx)).2.2 hδx)⟩⟩
  · obtain ⟨h1, h2, -, h3⟩ := hgood _ (hbox x hx w hw)
    dsimp only at h1
    rw [h3, h1, mul_eq_zero, or_iff_left h2, sub_zero, hroots x hx]
  · exact norm_lt_of_isRoot_of_small (half_pos hρ)
      (hτs x (ball_subset_ball (min_le_left _ _) hx)) ((hroots x hx w).1 hw)

/-- **The local model**: at each point of a hypersurface, in every neighbourhood of it. -/
theorem exists_localModel [FiniteDimensional ℂ E] {Ω X : Set E} (hX : IsAnalyticHypersurface Ω X)
    {p : E} (hp : p ∈ X) {N : Set E} (hN : N ∈ 𝓝 p) : Nonempty (LocalModel X p N) := by
  obtain ⟨V, f, hVo, hpV, -, hf, hf0, hXV⟩ := hX.2 p (hX.1 hp)
  have hfa : AnalyticAt ℂ f p := hf.analyticOnNhd_of_finiteDimensional hVo p hpV
  have hmem : ∀ z ∈ V, (z ∈ X ↔ f z = 0) := fun z hz ↦ by
    have := Set.ext_iff.1 hXV z
    simpa only [mem_inter_iff, mem_ofPred_eq, hz, true_and, and_true] using this
  have hfreq : ∃ᶠ z in 𝓝 p, f z ≠ 0 := by
    intro hcon
    obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 (hcon.and (hVo.mem_nhds hpV))
    obtain ⟨z, hz, hz0⟩ := hf0 W (fun z hz ↦ (hW z hz).2) hWo ⟨p, hpW⟩
    exact (hW z hz).1 hz0
  have : Nontrivial E := by
    obtain ⟨z, hz⟩ := hfreq.exists
    exact nontrivial_of_ne z p fun h ↦ hz (h ▸ (hmem p hpV).1 hp)
  set n := Module.finrank ℂ E - 1
  have hn : Module.finrank ℂ ((Fin n → ℂ) × ℂ) = Module.finrank ℂ E := by
    have := Module.finrank_pos (R := ℂ) (M := E)
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  set L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq hn
  have hfL : AnalyticAt ℂ (fun z ↦ f (p + L z)) 0 :=
    hfa.comp_of_eq (analyticAt_const.add (L.analyticAt _)) (by simp)
  have hfL0 : ¬ (fun z ↦ f (p + L z)) =ᶠ[𝓝 0] 0 := fun h ↦ by
    have ht : Tendsto (fun z ↦ L.symm (z - p)) (𝓝 p) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine hfreq ((ht.eventually h).mono fun z hz ↦ not_not.2 ?_)
    simpa using hz
  obtain ⟨L', hL'⟩ := TauCeti.exists_continuousLinearEquiv_forall_analyticOrderAt_ne_top
    (𝕜 := ℂ) (ι := Unit) (f := fun _ z ↦ f (p + L z)) (p := 0) (fun _ ↦ hfL) (fun _ ↦ hfL0)
  set M := L'.trans L
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1
    (show analyticOrderAt (fun t ↦ f (p + M (0, t))) 0 ≠ ⊤ by
      change analyticOrderAt (fun t ↦ f (p + L (L' (0, t)))) 0 ≠ ⊤
      simpa using hL' ())
  refine exists_localModel_of_order M hfa hd.symm ?_
  filter_upwards [hN, hVo.mem_nhds hpV] with z hzN hzV using ⟨hzN, hmem z hzV⟩

end Tesi.Cousin
