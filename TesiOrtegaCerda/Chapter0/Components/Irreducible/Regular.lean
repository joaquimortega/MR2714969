/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.ComponentsDefs
public import TauCeti.Analysis.Complex.Weierstrass

/-!
# Regular points of a hypersurface

Near a regular point a set is a holomorphic graph, so it has connected neighbourhoods of regular
points. Hence the connected components of the regular part are relatively open in the set.
-/

open Set Metric Filter
open scoped Topology

public section

namespace Tesi.Cousin

/-- A holomorphic function with a simple zero in `w` is, near it, `(w - α x) u(x, w)`. -/
theorem exists_eventuallyEq_sub_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {G : F × ℂ → ℂ} {x₁ : F} {a : ℂ} (hG : AnalyticAt ℂ G (x₁, a))
    (h0 : G (x₁, a) = 0) (h1 : deriv (fun w ↦ G (x₁, w)) a ≠ 0) :
    ∃ (α : F → ℂ) (u : F × ℂ → ℂ), AnalyticAt ℂ α x₁ ∧ α x₁ = a ∧ AnalyticAt ℂ u (x₁, a) ∧
      u (x₁, a) ≠ 0 ∧ ∀ᶠ z in 𝓝 (x₁, a), G z = (z.2 - α z.1) * u z := by
  have hslice : AnalyticAt ℂ (fun w ↦ G (x₁, w)) a :=
    hG.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd : analyticOrderAt (fun w ↦ G (x₁, w)) a = (1 : ℕ) := by
    have := hslice.analyticOrderAt_sub_eq_one_of_deriv_ne_zero h1
    simpa [h0] using this
  obtain ⟨c, u, hc, hc0, hu, hu0, heq⟩ := hG.exists_weierstrassPreparation hd
  refine ⟨fun x ↦ a - c 0 x, u, analyticAt_const.fun_sub (hc 0), by simp [hc0], hu, hu0, ?_⟩
  filter_upwards [heq] with z hz
  rw [hz, TauCeti.Polynomial.eval_monicOfCoeff]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, pow_zero, mul_one, pow_one,
    Finset.sum_singleton]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Coordinates at a regular point in which the set is a graph. -/
theorem exists_graph_coordinates {X : Set E} {y : E} {g : E → ℂ}
    (hg : IsRegularEquation X y g) (hyX : y ∈ X) :
    ∃ (K : Submodule ℂ E) (M : (K × ℂ) ≃L[ℂ] E) (α : K → ℂ), AnalyticAt ℂ α 0 ∧ α 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : K × ℂ), y + M z ∈ X ↔ z.2 = α z.1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨hga, hdg, hX⟩ := hg
  set L := fderiv ℂ g y
  obtain ⟨v, hv⟩ : ∃ v, L v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! h
      exact hdg (ContinuousLinearMap.ext h)
    exact ⟨(L v)⁻¹ • v, by simp [hv]⟩
  have hker : ∀ z, z - L z • v ∈ L.ker := fun z ↦ by simp [LinearMap.mem_ker, hv]
  have hk : ∀ k : L.ker, L (k : E) = 0 := fun k ↦ k.property
  set M0 : (L.ker × ℂ) ≃ₗ[ℂ] E := LinearEquiv.ofLinearMap
    (L.ker.subtype.coprod (LinearMap.toSpanSingleton ℂ E v))
    (LinearMap.prod (LinearMap.codRestrict L.ker
      (LinearMap.id - (LinearMap.toSpanSingleton ℂ E v) ∘ₗ L.toLinearMap) hker) L.toLinearMap)
    (LinearMap.ext fun z ↦ by
      change z - L z • v + L z • v = z
      abel)
    (LinearMap.ext fun z ↦ by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (z.1 : E) + z.2 • v - L ((z.1 : E) + z.2 • v) • v = z.1
        simp [hk, hv]
      · simp [hk, hv])
  set M := M0.toContinuousLinearEquiv
  have hM : ∀ z : L.ker × ℂ, M z = (z.1 : E) + z.2 • v := fun _ ↦ rfl
  have hφ : AnalyticAt ℂ (fun z ↦ y + M z) 0 := analyticAt_const.add (M.analyticAt _)
  have hφ0 : y + M 0 = y := by simp
  have hG : AnalyticAt ℂ (fun z ↦ g (y + M z)) 0 := hga.comp_of_eq hφ hφ0
  have h1 : deriv (fun t : ℂ ↦ g (y + M (0, t))) 0 ≠ 0 := by
    have hline : HasDerivAt (fun t : ℂ ↦ y + M (0, t)) v 0 := by
      simpa [hM] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
    have hgd : HasFDerivAt g L (y + M (0, 0)) := by
      rw [show y + M (0, 0) = y from hφ0]
      exact hga.differentiableAt.hasFDerivAt
    have h := hgd.comp_hasDerivAt (0 : ℂ) hline
    rw [show (fun t : ℂ ↦ g (y + M (0, t))) = g ∘ fun t ↦ y + M (0, t) from rfl, h.deriv, hv]
    exact one_ne_zero
  obtain ⟨α, u, hα, hα0, hu, hu0, heq⟩ := exists_eventuallyEq_sub_mul (F := L.ker)
    (x₁ := 0) (a := 0) hG (by
      rw [show ((0 : L.ker), (0 : ℂ)) = 0 from rfl, hφ0]
      exact hX.self_of_nhds.1 hyX) h1
  refine ⟨L.ker, M, α, hα, hα0, ?_⟩
  have ht : Tendsto (fun z ↦ y + M z) (𝓝 0) (𝓝 y) := by
    have := hφ.continuousAt.tendsto
    rwa [hφ0] at this
  filter_upwards [ht.eventually hX, heq, hu.continuousAt.eventually_ne hu0] with z hz hz' hzu
  rw [hz, hz', mul_eq_zero, or_iff_left hzu, sub_eq_zero]

/-- A regular point has arbitrarily small open neighbourhoods `V` such that `X ∩ V` is connected
and consists of regular points. -/
theorem exists_isPreconnected_inter {X : Set E} {y : E} (hy : y ∈ regularPart X) {N : Set E}
    (hN : N ∈ 𝓝 y) : ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ V ⊆ N ∧ IsPreconnected (X ∩ V) ∧
      X ∩ V ⊆ regularPart X := by
  obtain ⟨hyX, g, hg⟩ := hy
  obtain ⟨K, M, α, hα, hα0, hgraph⟩ := exists_graph_coordinates hg hyX
  have hgood : ∀ᶠ w in 𝓝 y, IsRegularEquation X w g ∧ w ∈ N := by
    filter_upwards [hg.1.eventually_analyticAt, hg.2.2.eventually_nhds,
      hg.1.fderiv.continuousAt.eventually_ne hg.2.1, hN] with w h1 h2 h3 h4
    exact ⟨⟨h1, h3, h2⟩, h4⟩
  have hφ : Tendsto (fun z ↦ y + M z) (𝓝 0) (𝓝 y) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨σ, hσ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgraph.and (hφ.eventually hgood))
  have hαsmall : ∀ᶠ k in 𝓝 (0 : K), ‖α k‖ < σ ∧ AnalyticAt ℂ α k := by
    have h0 : Tendsto (fun k ↦ ‖α k‖) (𝓝 0) (𝓝 0) := by
      simpa [hα0] using hα.continuousAt.tendsto.norm
    exact (h0.eventually_lt_const hσ).and hα.eventually_analyticAt
  obtain ⟨τ, hτ, hτα⟩ := Metric.eventually_nhds_iff_ball.1 hαsmall
  set τ' := min τ σ
  have hτ' : 0 < τ' := lt_min hτ hσ
  set B : Set (K × ℂ) := ball 0 τ' ×ˢ ball 0 σ
  have hBσ : B ⊆ ball 0 σ := fun z hz ↦ by
    rw [show (0 : K × ℂ) = (0, 0) from rfl, ← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  set χ : E → K × ℂ := fun w ↦ M.symm (w - y)
  have hχψ : ∀ z, χ (y + M z) = z := fun z ↦ by simp [χ]
  have hψχ : ∀ w, y + M (χ w) = w := fun w ↦ by simp [χ]
  have hχc : Continuous χ := by fun_prop
  refine ⟨χ ⁻¹' B, (isOpen_ball.prod isOpen_ball).preimage hχc, ?_, fun w hw ↦ ?_, ?_, ?_⟩
  · rw [mem_preimage, show χ y = 0 by simp [χ]]
    exact ⟨mem_ball_self hτ', mem_ball_self hσ⟩
  · have := (hball _ (hBσ hw)).2.2
    rwa [hψχ] at this
  · have himg : X ∩ χ ⁻¹' B = (fun k ↦ y + M (k, α k)) '' ball 0 τ' := by
      ext w
      constructor
      · rintro ⟨hwX, hwB⟩
        have h2 := (hball _ (hBσ hwB)).1.1 (by rwa [hψχ])
        refine ⟨(χ w).1, hwB.1, ?_⟩
        change y + M ((χ w).1, α (χ w).1) = w
        rw [← h2]
        exact hψχ w
      · rintro ⟨k, hk, rfl⟩
        have hkB : (k, α k) ∈ B :=
          ⟨hk, mem_ball_zero_iff.2 (hτα k (ball_subset_ball (min_le_left _ _) hk)).1⟩
        exact ⟨(hball _ (hBσ hkB)).1.2 rfl, by rwa [mem_preimage, hχψ]⟩
    rw [himg]
    refine (convex_ball (0 : K) τ').isPreconnected.image _ fun k hk ↦ ?_
    have hαk := (hτα k (ball_subset_ball (min_le_left _ _) hk)).2.continuousAt
    have hc : Continuous fun z ↦ y + M z := by fun_prop
    exact (hc.continuousAt.comp (continuousAt_id.prodMk hαk)).continuousWithinAt
  · rintro w ⟨hwX, hwB⟩
    have h2 := (hball _ (hBσ hwB)).2.1
    rw [hψχ] at h2
    exact ⟨hwX, g, h2⟩

/-- A connected component of the regular part is relatively open in the set. -/
theorem exists_inter_subset_connectedComponentIn {X : Set E} {z y : E}
    (hy : y ∈ connectedComponentIn (regularPart X) z) :
    ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ X ∩ V ⊆ connectedComponentIn (regularPart X) z := by
  have hyR := connectedComponentIn_subset _ _ hy
  obtain ⟨V, hVo, hyV, -, hc, hsub⟩ := exists_isPreconnected_inter hyR univ_mem
  refine ⟨V, hVo, hyV, ?_⟩
  rw [connectedComponentIn_eq hy]
  exact hc.subset_connectedComponentIn ⟨hyR.1, hyV⟩ hsub

/-- A connected component of the regular part is closed in the regular part. -/
theorem mem_connectedComponentIn_of_mem_closure {X : Set E} {z y : E}
    (hy : y ∈ closure (connectedComponentIn (regularPart X) z)) (hyR : y ∈ regularPart X) :
    y ∈ connectedComponentIn (regularPart X) z := by
  obtain ⟨V, hVo, hyV, -, hc, hsub⟩ := exists_isPreconnected_inter hyR univ_mem
  obtain ⟨c, hcV, hcC⟩ := mem_closure_iff.1 hy V hVo hyV
  have hcX : c ∈ X := (connectedComponentIn_subset _ _ hcC).1
  rw [connectedComponentIn_eq hcC]
  exact hc.subset_connectedComponentIn ⟨hcX, hcV⟩ hsub ⟨hyR.1, hyV⟩

end Tesi.Cousin
