/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Closure

/-!
# The irreducible components of a hypersurface

The closures of the connected components of the regular part of a hypersurface are irreducible
hypersurfaces, finitely many near each point, and their union is the hypersurface
(`irreducibleComponents_spec`).

## Implementation notes

SIMPLIFICATION: the equation of a component is the extension, by Riemann's theorem in `(x, w)`, of
the product of the `w - a` over the roots on the component; its coefficients and the number of
sheets are not needed.
-/

open Set Metric Filter Polynomial
open scoped Topology

public section

namespace Tesi.Cousin

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The domain of a hypersurface is open. -/
lemma IsAnalyticHypersurface.isOpen {Ω X : Set E} (hX : IsAnalyticHypersurface Ω X) : IsOpen Ω :=
  isOpen_iff_mem_nhds.2 fun p hp ↦ by
    obtain ⟨V, -, hVo, hpV, hVΩ, -⟩ := hX.2 p hp
    exact mem_of_superset (hVo.mem_nhds hpV) hVΩ

/-- A hypersurface of `Ω` is closed in `Ω`. -/
lemma IsAnalyticHypersurface.mem_of_mem_closure {Ω X : Set E} (hX : IsAnalyticHypersurface Ω X)
    {p : E} (hp : p ∈ Ω) (h : p ∈ closure X) : p ∈ X := by
  obtain ⟨V, f, hVo, hpV, -, hf, -, hXV⟩ := hX.2 p hp
  by_contra hpX
  have hmem : ∀ z ∈ V, (z ∈ X ↔ f z = 0) := fun z hz ↦ by
    have := Set.ext_iff.1 hXV z
    simpa only [mem_inter_iff, mem_ofPred_eq, hz, true_and, and_true] using this
  have hfp : f p ≠ 0 := fun h0 ↦ hpX ((hmem p hpV).2 h0)
  have h1 : ∀ᶠ z in 𝓝 p, z ∉ X := by
    filter_upwards [hVo.mem_nhds hpV,
      (hf.continuousOn.continuousAt (hVo.mem_nhds hpV)).eventually_ne hfp] with z hz hz0 hzX
    exact hz0 ((hmem z hz).1 hzX)
  obtain ⟨z, hz, hzX⟩ := ((mem_closure_iff_frequently.1 h).and_eventually h1).exists
  exact hzX hz

/-- The closure in `Ω` of a connected component of the regular part lies in the hypersurface. -/
lemma IsAnalyticHypersurface.inter_closure_subset {Ω X : Set E} (hX : IsAnalyticHypersurface Ω X)
    (z : E) : Ω ∩ closure (connectedComponentIn (regularPart X) z) ⊆ X := fun _ hy ↦
  hX.mem_of_mem_closure hy.1 <|
    closure_mono ((connectedComponentIn_subset _ _).trans
      fun _ (h : _ ∈ regularPart X) ↦ h.1) hy.2

namespace LocalModel

variable {X : Set E} {p : E} {N : Set E} (L : LocalModel X p N)

/-- The box of a local model. -/
@[expose] noncomputable def box : Set E := L.coord ⁻¹' (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ)

lemma isOpen_box : IsOpen L.box := (isOpen_ball.prod isOpen_ball).preimage L.continuous_coord

lemma coord_self : L.coord p = 0 := by simp [coord]

lemma mem_box : p ∈ L.box := by
  rw [box, mem_preimage, coord_self]
  exact ⟨mem_ball_self L.r_pos, mem_ball_self L.ρ_pos⟩

lemma chart_mem_box {q : (Fin L.n → ℂ) × ℂ} (hq : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) :
    L.chart q ∈ L.box := by
  rwa [box, mem_preimage, L.coord_chart]

lemma box_subset : L.box ⊆ N := fun y hy ↦ by
  have := L.mem_dom _ hy.1 _ hy.2
  change L.chart (L.coord y) ∈ N at this
  rwa [L.chart_coord] at this

lemma eval_coord {y : E} (hy : y ∈ L.box) (hyX : y ∈ X) :
    (L.P (L.coord y).1).eval (L.coord y).2 = 0 :=
  (L.mem_iff _ hy.1 _ hy.2).1 (by change L.chart (L.coord y) ∈ X; rwa [L.chart_coord])

lemma exists_good : ∃ x, x ∈ L.good := by
  obtain ⟨x, hxδ, hx⟩ := ((L.frequently_δ 0 (mem_ball_self L.r_pos)).and_eventually
    (isOpen_ball.eventually_mem (mem_ball_self L.r_pos))).exists
  exact ⟨x, hx, hxδ⟩

/-- A point of `X` in the box is a limit of points of `X` over the good set, in the box. -/
lemma mem_closure_good_points {y : E} (hy : y ∈ L.box) (hyX : y ∈ X) :
    y ∈ closure (L.chart '' {t | t.1 ∈ L.good ∧ (L.P t.1).eval t.2 = 0}) := by
  have h := L.mem_closure_good hy.1 (L.eval_coord hy hyX)
  rw [show ((L.coord y).1, (L.coord y).2) = L.coord y from rfl] at h
  have := image_closure_subset_closure_image L.continuous_chart (mem_image_of_mem L.chart h)
  rwa [L.chart_coord] at this

/-- A component of the regular part which meets the box contains a point above every point of the
good set. -/
lemma exists_root_mem [FiniteDimensional ℂ E] {z y : E}
    (hy : y ∈ connectedComponentIn (regularPart X) z) (hyb : y ∈ L.box) {x₁ : Fin L.n → ℂ}
    (hx₁ : x₁ ∈ L.good) :
    ∃ a, (L.P x₁).eval a = 0 ∧ L.chart (x₁, a) ∈ connectedComponentIn (regularPart X) z := by
  classical
  set C := connectedComponentIn (regularPart X) z
  set χ : (Fin L.n → ℂ) → ℂ :=
    fun x ↦ if ∃ a, (L.P x).eval a = 0 ∧ L.chart (x, a) ∈ C then 1 else 0
  have hχ : ∀ x ∈ L.good, ∀ᶠ t in 𝓝 x, χ t = χ x := fun x hx ↦ by
    obtain ⟨α, J, h⟩ := L.compProd_eventually hx z
    have key : ∀ᶠ t in 𝓝 x, χ t = if J.Nonempty then 1 else 0 := by
      filter_upwards [h] with t ⟨_, _, hr, hJ, _⟩
      refine if_congr ?_ rfl rfl
      have hroot : ∀ a, (L.P t).eval a = 0 ↔ ∃ j, α j t = a := fun a ↦ by
        rw [← L.mem_roots_P, hr]
        simp
      constructor
      · rintro ⟨a, ha, haC⟩
        obtain ⟨j, rfl⟩ := (hroot a).1 ha
        exact ⟨j, (hJ j).1 haC⟩
      · rintro ⟨j, hj⟩
        exact ⟨α j t, (hroot _).2 ⟨j, rfl⟩, (hJ j).2 hj⟩
    filter_upwards [key] with t ht
    rw [ht, key.self_of_nhds]
  have h1 : ∃ x ∈ L.good, χ x = 1 := by
    obtain ⟨V, hVo, hyV, hVC⟩ := exists_inter_subset_connectedComponentIn hy
    have hyX : y ∈ X := (connectedComponentIn_subset _ _ hy).1
    obtain ⟨c, ⟨hcV, hcb⟩, t, ⟨htg, htP⟩, rfl⟩ :=
      mem_closure_iff.1 (L.mem_closure_good_points hyb hyX) _ (hVo.inter L.isOpen_box) ⟨hyV, hyb⟩
    exact ⟨t.1, htg, ite_eq_left ⟨t.2, htP, hVC ⟨L.chart_mem_of_root htg.1 htP, hcV⟩⟩⟩
  obtain ⟨x, hx, hx1⟩ := h1
  have h2 : χ x₁ = 1 := hx1 ▸ L.eq_of_locally_const (χ := χ) (C := 1)
    (fun t ↦ by simp only [χ]; split_ifs <;> simp) hχ hx₁ hx
  by_contra hne
  rw [show χ x₁ = 0 from ite_eq_right hne] at h2
  exact zero_ne_one h2

/-- The components of the regular part which meet the box are those of the points above one point
of the good set. -/
lemma exists_finite_points [FiniteDimensional ℂ E] :
    ∃ F : Set E, F.Finite ∧ F ⊆ regularPart X ∧
      ∀ z, ∀ y ∈ connectedComponentIn (regularPart X) z, y ∈ L.box →
        ∃ c ∈ F, c ∈ connectedComponentIn (regularPart X) z := by
  obtain ⟨x₁, hx₁⟩ := L.exists_good
  refine ⟨(fun a ↦ L.chart (x₁, a)) '' {a | (L.P x₁).eval a = 0},
    (finite_setOfPred_isRoot (L.monic_P x₁).ne_zero).image _, ?_, fun z y hy hyb ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact L.chart_mem_regularPart hx₁ ha
  · obtain ⟨a, ha, haC⟩ := L.exists_root_mem hy hyb hx₁
    exact ⟨_, ⟨a, ha, rfl⟩, haC⟩

end LocalModel

variable {Ω X : Set E}

/-- The closure in `Ω` of a component of the regular part is a hypersurface. -/
private lemma isAnalyticHypersurface_component [FiniteDimensional ℂ E]
    (hX : IsAnalyticHypersurface Ω X) (z : E) :
    IsAnalyticHypersurface Ω (Ω ∩ closure (connectedComponentIn (regularPart X) z)) := by
  refine ⟨inter_subset_left, fun p hp ↦ ?_⟩
  set C := connectedComponentIn (regularPart X) z
  by_cases hpX : p ∈ X
  swap
  · have h1 : ∀ᶠ y in 𝓝 p, y ∈ Ω ∧ y ∉ X := (hX.isOpen.eventually_mem hp).and <| by
      by_contra h
      exact hpX (hX.mem_of_mem_closure hp (mem_closure_iff_frequently.2
        ((not_eventually.1 h).mono fun _ ↦ not_not.1)))
    obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 h1
    refine ⟨V, 1, hVo, hpV, fun y hy ↦ (hV y hy).1, differentiableOn_const _,
      fun W _ _ ⟨y, hy⟩ ↦ ⟨y, hy, one_ne_zero⟩, ?_⟩
    ext y
    refine iff_of_false (fun h ↦ ?_) fun h ↦ one_ne_zero h.2
    exact (hV y h.2).2 (hX.inter_closure_subset z h.1)
  obtain ⟨L⟩ := exists_localModel hX hpX (hX.isOpen.mem_nhds hp)
  obtain ⟨Q, hQ, -, hne, hzero⟩ := L.exists_equation z
  have hQa : ∀ y ∈ L.box, AnalyticAt ℂ (fun y ↦ Q (L.coord y)) y := fun y hy ↦
    (hQ _ ⟨hy.1, mem_univ _⟩).comp (L.analyticAt_coord y)
  refine ⟨L.box, fun y ↦ Q (L.coord y), L.isOpen_box, L.mem_box, L.box_subset,
    fun y hy ↦ (hQa y hy).differentiableAt.differentiableWithinAt, fun W hW hWo ⟨y, hy⟩ ↦ ?_, ?_⟩
  · have ho : IsOpen (L.chart ⁻¹' W) := hWo.preimage L.continuous_chart
    have hyW : L.coord y ∈ L.chart ⁻¹' W := by rwa [mem_preimage, L.chart_coord]
    obtain ⟨t, ⟨-, ht0⟩, htW⟩ := ((hne _ (hW hy).1).and_eventually
      (ho.eventually_mem hyW)).exists
    refine ⟨L.chart t, htW, ?_⟩
    change Q (L.coord (L.chart t)) ≠ 0
    rwa [L.coord_chart]
  · ext y
    have key : y ∈ L.box → (Q (L.coord y) = 0 ↔ y ∈ closure C) := fun hy ↦ by
      rw [hzero _ hy, L.chart_coord]
    exact ⟨fun h ↦ ⟨h.2, (key h.2).2 h.1.2⟩,
      fun h ↦ ⟨⟨L.box_subset h.1, (key h.1).1 h.2⟩, h.1⟩⟩

/-- The regular part of the closure of a component contains it and lies in its closure. -/
private lemma subset_regularPart_component [FiniteDimensional ℂ E]
    (hX : IsAnalyticHypersurface Ω X) (z : E) :
    connectedComponentIn (regularPart X) z ⊆
      regularPart (Ω ∩ closure (connectedComponentIn (regularPart X) z)) := by
  intro y hy
  set C := connectedComponentIn (regularPart X) z
  have hCX : C ⊆ X := (connectedComponentIn_subset _ _).trans
    fun _ (h : _ ∈ regularPart X) ↦ h.1
  have hCY : C ⊆ Ω ∩ closure C := fun c hc ↦ ⟨hX.1 (hCX hc), subset_closure hc⟩
  obtain ⟨V, hVo, hyV, hVC⟩ := exists_inter_subset_connectedComponentIn hy
  obtain ⟨-, g, hg, hdg, heq⟩ := connectedComponentIn_subset _ _ hy
  refine ⟨hCY hy, g, hg, hdg, ?_⟩
  filter_upwards [heq, hVo.mem_nhds hyV] with w hw hwV
  rw [← hw]
  exact ⟨fun h ↦ hX.inter_closure_subset z h, fun h ↦ hCY (hVC ⟨h, hwV⟩)⟩

/-- The closure of a component of the regular part is an irreducible hypersurface. -/
private lemma isIrreducible_component [FiniteDimensional ℂ E]
    (hX : IsAnalyticHypersurface Ω X) {z : E}
    (hz : z ∈ regularPart X) : IsIrreducibleHypersurface Ω
      (Ω ∩ closure (connectedComponentIn (regularPart X) z)) := by
  set C := connectedComponentIn (regularPart X) z
  have h1 := subset_regularPart_component hX z
  have h2 : regularPart (Ω ∩ closure C) ⊆ closure C := fun y hy ↦ hy.1.2
  refine ⟨isAnalyticHypersurface_component hX z, ?_, fun y hy ↦ closure_mono h1 hy.2⟩
  exact (isConnected_connectedComponentIn_iff.2 hz).subset_closure h1 h2

/-- The irreducible components of an analytic set of pure dimension `n - 1` are irreducible
hypersurfaces, finitely many near each point, and their union is the set. -/
theorem irreducibleComponents_spec [FiniteDimensional ℂ E] {Ω X : Set E}
    (hX : IsAnalyticHypersurface Ω X) :
    (∀ Y ∈ irreducibleComponents Ω X, IsIrreducibleHypersurface Ω Y) ∧
      (∀ p ∈ Ω, ∃ V ∈ 𝓝 p, {Y ∈ irreducibleComponents Ω X | (Y ∩ V).Nonempty}.Finite) ∧
      ⋃₀ irreducibleComponents Ω X = X := by
  refine ⟨?_, fun p hp ↦ ?_, Subset.antisymm ?_ fun y hy ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact isIrreducible_component hX hz
  · by_cases hpX : p ∈ X
    swap
    · refine ⟨(closure X)ᶜ, isClosed_closure.isOpen_compl.mem_nhds
        fun h ↦ hpX (hX.mem_of_mem_closure hp h), finite_empty.subset ?_⟩
      rintro _ ⟨⟨z, -, rfl⟩, y, hy, hyc⟩
      exact hyc (subset_closure (hX.inter_closure_subset z hy))
    obtain ⟨L⟩ := exists_localModel hX hpX (hX.isOpen.mem_nhds hp)
    obtain ⟨F, hF, -, hFC⟩ := L.exists_finite_points
    refine ⟨L.box, L.isOpen_box.mem_nhds L.mem_box, (hF.image fun c ↦
      Ω ∩ closure (connectedComponentIn (regularPart X) c)).subset ?_⟩
    rintro _ ⟨⟨z, -, rfl⟩, y, hy, hyb⟩
    obtain ⟨d, hdb, hdC⟩ := mem_closure_iff.1 hy.2 _ L.isOpen_box hyb
    obtain ⟨c, hcF, hcC⟩ := hFC z d hdC hdb
    exact ⟨c, hcF, by dsimp only; rw [connectedComponentIn_eq hcC]⟩
  · rintro y ⟨_, ⟨z, -, rfl⟩, hy⟩
    exact hX.inter_closure_subset z hy
  · obtain ⟨L⟩ := exists_localModel hX hy (hX.isOpen.mem_nhds (hX.1 hy))
    obtain ⟨F, hF, hFR, hFC⟩ := L.exists_finite_points
    have h1 : y ∈ closure (⋃ c ∈ F, connectedComponentIn (regularPart X) c) := by
      refine mem_closure_iff.2 fun O hO hyO ↦ ?_
      obtain ⟨_, ⟨hdO, hdb⟩, t, ⟨htg, htP⟩, rfl⟩ := mem_closure_iff.1
        (L.mem_closure_good_points L.mem_box hy) _ (hO.inter L.isOpen_box) ⟨hyO, L.mem_box⟩
      have hR := L.chart_mem_regularPart htg htP
      obtain ⟨c, hcF, hcC⟩ := hFC (L.chart t) _ (mem_connectedComponentIn hR) hdb
      refine ⟨_, hdO, mem_biUnion hcF ?_⟩
      rw [← connectedComponentIn_eq hcC]
      exact mem_connectedComponentIn hR
    rw [hF.closure_biUnion] at h1
    obtain ⟨c, hcF, hyc⟩ := mem_iUnion₂.1 h1
    exact ⟨_, ⟨c, hFR hcF, rfl⟩, hX.1 hy, hyc⟩

end Tesi.Cousin
