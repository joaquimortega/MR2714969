/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# Harmonic and subharmonic functions on a Riemann surface (blueprint M05, sections 1-3)

Invariance under holomorphic changes of coordinate, the maximum principle at the ideal boundary
and the Poisson modification on a coordinate disc.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti InnerProductSpace
open scoped Manifold

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A harmonic function composed with a holomorphic map is harmonic. -/
theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {φ : ℂ → ℂ} {a : ℂ} (hu : HarmonicAt u (φ a))
    (hφ : AnalyticAt ℂ φ a) : HarmonicAt (u ∘ φ) a := by
  obtain ⟨R, hR, h⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f := u)) _ hu
  obtain ⟨F, hF, hFu⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy ↦ h hy)
  have h1 : AnalyticAt ℂ (F ∘ φ) a := (hF _ (mem_ball_self hR)).comp hφ
  refine (harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)] with w hw
  exact hFu hw

/-- The chart of the atlas at a point belongs to the maximal atlas. -/
theorem chartAt_mem_charts [IsManifold 𝓘(ℂ) 1 X] (x : X) : chartAt ℂ x ∈ charts X :=
  IsManifold.chart_mem_maximalAtlas x

/-- Harmonicity at a point may be checked in any chart. -/
theorem harmonicAt_chart_of {u : X → ℝ} {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) (he' : e' ∈ charts X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : HarmonicAt (u ∘ e.symm) (e x)) : HarmonicAt (u ∘ e'.symm) (e' x) := by
  have hz : e' x ∈ e'.target := e'.map_source hx'
  have hz' : e'.symm (e' x) ∈ e.source := by rwa [e'.left_inv hx']
  have h1 : HarmonicAt ((u ∘ e.symm) ∘ (e ∘ e'.symm)) (e' x) := by
    have ha : AnalyticAt ℂ (e ∘ e'.symm) (e' x) :=
      DifferentiableOn.analyticAt (s := e'.target ∩ e'.symm ⁻¹' e.source)
        (fun w hw ↦ by
          have := differentiableAt_transition he' he (e'.map_target hw.1) hw.2
          rw [e'.right_inv hw.1] at this
          exact this.differentiableWithinAt)
        ((e'.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨hz, hz'⟩)
    refine harmonicAt_comp_analyticAt ?_ ha
    rwa [Function.comp_apply, e'.left_inv hx']
  refine (harmonicAt_congr_nhds ?_).1 h1
  have : e'.target ∩ e'.symm ⁻¹' e.source ∈ 𝓝 (e' x) :=
    (e'.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨hz, hz'⟩
  filter_upwards [this] with w hw
  exact congrArg u (e.left_inv hw.2)

/-- A function is harmonic on `U` if it is harmonic in one chart around each point of `U`. -/
theorem isHarmonicOn_of_exists_chart {u : X → ℝ} {U : Set X}
    (h : ∀ x ∈ U, ∃ e ∈ charts X, x ∈ e.source ∧ HarmonicAt (u ∘ e.symm) (e x)) :
    IsHarmonicOn u U := by
  intro e' he' ζ hζ
  obtain ⟨e, he, hx, hu⟩ := h _ hζ.2
  have := harmonicAt_chart_of he he' hx (e'.map_target hζ.1) hu
  rwa [e'.right_inv hζ.1] at this

/-- A harmonic function on `U` is harmonic in every chart at every point of `U`. -/
theorem IsHarmonicOn.harmonicAt {u : X → ℝ} {U : Set X} (h : IsHarmonicOn u U)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hx : x ∈ e.source)
    (hxU : x ∈ U) : HarmonicAt (u ∘ e.symm) (e x) :=
  h e he _ ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩

omit [ChartedSpace ℂ X] in
/-- A function harmonic in a chart at a point is continuous there. -/
theorem continuousAt_of_harmonicAt_chart {u : X → ℝ} {e : OpenPartialHomeomorph X ℂ} {x : X}
    (hx : x ∈ e.source) (h : HarmonicAt (u ∘ e.symm) (e x)) : ContinuousAt u x := by
  have h1 : ContinuousAt ((u ∘ e.symm) ∘ e) x :=
    ContinuousAt.comp h.1.continuousAt (e.continuousAt hx)
  refine h1.congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg u (e.left_inv hy)

/-- A harmonic function is continuous. -/
theorem IsHarmonicOn.continuousOn [IsManifold 𝓘(ℂ) 1 X] {u : X → ℝ} {U : Set X}
    (h : IsHarmonicOn u U) : ContinuousOn u U := fun x hx ↦
  (continuousAt_of_harmonicAt_chart (mem_chart_source ℂ x)
    (h.harmonicAt (chartAt_mem_charts x) (mem_chart_source ℂ x) hx)).continuousWithinAt

/-- A harmonic function on `U` is harmonic on every subset. -/
theorem IsHarmonicOn.mono {u : X → ℝ} {U V : Set X} (h : IsHarmonicOn u U) (hVU : V ⊆ U) :
    IsHarmonicOn u V := fun e he _ hζ ↦ h e he _ ⟨hζ.1, hVU hζ.2⟩

omit [ChartedSpace ℂ X] in
/-- A function read in a chart is continuous where the function is continuous. -/
theorem continuousOn_comp_chart_symm {Y : Type*} [TopologicalSpace Y] {u : X → Y} {U : Set X}
    (h : ContinuousOn u U)
    (e : OpenPartialHomeomorph X ℂ) : ContinuousOn (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
  h.comp (e.continuousOn_symm.mono inter_subset_left) fun _ h ↦ h.2

omit [ChartedSpace ℂ X] in
/-- Small discs in a chart around a point of an open set lie in the set. -/
theorem eventually_closedBall_chart_subset {U : Set X} (hU : IsOpen U)
    {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ e.source) (hxU : x ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (e x) r ⊆ e.target ∩ e.symm ⁻¹' U := by
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hzO : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hzO)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact (closedBall_subset_closedBall hr.2.le).trans hRO

omit [ChartedSpace ℂ X] in
/-- A function which is continuous on `U` is integrable on small circles in a chart. -/
theorem circleIntegrable_chart {u : X → ℝ} {U : Set X} (h : ContinuousOn u U)
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hb : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' U) : CircleIntegrable (u ∘ e.symm) c r :=
  ((continuousOn_comp_chart_symm h e).mono
    (sphere_subset_closedBall.trans hb)).circleIntegrable hr

/-- A function subharmonic on a set is subharmonic on every subset. -/
theorem IsSubharmonicOn.mono {u : X → ℝ} {U V : Set X} (h : IsSubharmonicOn u U) (hVU : V ⊆ U) :
    IsSubharmonicOn u V :=
  ⟨h.1.mono hVU, fun x hx ↦ h.2 x (hVU hx)⟩

/-- Subharmonicity is a local property. -/
theorem isSubharmonicOn_of_locally {u : X → ℝ} {U : Set X}
    (h : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ IsSubharmonicOn u (U ∩ O)) : IsSubharmonicOn u U := by
  refine ⟨continuousOn_of_locally_continuousOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨O, hO, hxO, hu⟩ := h x hx
    exact ⟨O, hO, hxO, hu.1⟩
  · obtain ⟨O, -, hxO, hu⟩ := h x hx
    exact hu.2 x ⟨hx, hxO⟩

/-- Subharmonicity only depends on the values on the open set. -/
theorem IsSubharmonicOn.congr {u v : X → ℝ} {U : Set X} (hu : IsSubharmonicOn u U) (hU : IsOpen U)
    (h : EqOn v u U) : IsSubharmonicOn v U := by
  refine ⟨hu.1.congr h, fun x hx ↦ ?_⟩
  filter_upwards [hu.2 x hx, eventually_closedBall_chart_subset hU (mem_chart_source ℂ x) hx,
    self_mem_nhdsWithin] with r hr hb (hr0 : 0 < r)
  rw [h hx]
  refine hr.trans_eq (Real.circleAverage_congr_sphere fun y hy ↦ ?_)
  rw [abs_of_pos hr0] at hy
  exact (h (hb (sphere_subset_closedBall hy)).2).symm

/-- A function which is harmonic in a chart around each point of `U` is subharmonic on `U`. -/
theorem IsHarmonicOn.isSubharmonicOn [IsManifold 𝓘(ℂ) 1 X] {u : X → ℝ} {U : Set X}
    (h : IsHarmonicOn u U) : IsSubharmonicOn u U := by
  refine ⟨h.continuousOn, fun x hx ↦ ?_⟩
  have hh := h.harmonicAt (chartAt_mem_charts x) (mem_chart_source ℂ x) hx
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_setOfPred_harmonicAt (f := u ∘ (chartAt ℂ x).symm)).mem_nhds hh)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have h1 : HarmonicOnNhd (u ∘ (chartAt ℂ x).symm) (closedBall (chartAt ℂ x x) |r|) := by
    rw [abs_of_pos hr.1]
    exact fun y hy ↦ hRO (closedBall_subset_closedBall hr.2.le hy)
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq h1, Function.comp_apply,
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

/-- The sum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonicOn.add {u v : X → ℝ} {U : Set X} (hu : IsSubharmonicOn u U)
    (hv : IsSubharmonicOn v U) (hU : IsOpen U) : IsSubharmonicOn (fun x ↦ u x + v x) U := by
  refine ⟨hu.1.add hv.1, fun x hx ↦ ?_⟩
  filter_upwards [hu.2 x hx, hv.2 x hx,
    eventually_closedBall_chart_subset hU (mem_chart_source ℂ x) hx,
    self_mem_nhdsWithin] with r h1 h2 hb (hr0 : 0 < r)
  refine (add_le_add h1 h2).trans_eq (Real.circleAverage_add
    (circleIntegrable_chart hu.1 hr0.le hb) (circleIntegrable_chart hv.1 hr0.le hb)).symm

/-- A nonnegative multiple of a subharmonic function is subharmonic. -/
theorem IsSubharmonicOn.const_mul {u : X → ℝ} {U : Set X} (hu : IsSubharmonicOn u U) {a : ℝ}
    (ha : 0 ≤ a) : IsSubharmonicOn (fun x ↦ a * u x) U := by
  refine ⟨continuousOn_const.mul hu.1, fun x hx ↦ ?_⟩
  filter_upwards [hu.2 x hx] with r h1
  refine (mul_le_mul_of_nonneg_left h1 ha).trans_eq ?_
  rw [← smul_eq_mul, ← Real.circleAverage_smul]
  rfl

/-- The maximum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonicOn.max {u v : X → ℝ} {U : Set X} (hu : IsSubharmonicOn u U)
    (hv : IsSubharmonicOn v U) (hU : IsOpen U) :
    IsSubharmonicOn (fun x ↦ max (u x) (v x)) U := by
  have hc : ContinuousOn (fun x ↦ Max.max (u x) (v x)) U := hu.1.sup hv.1
  refine ⟨hc, fun x hx ↦ ?_⟩
  filter_upwards [hu.2 x hx, hv.2 x hx,
    eventually_closedBall_chart_subset hU (mem_chart_source ℂ x) hx,
    self_mem_nhdsWithin] with r h1 h2 hb (hr0 : 0 < r)
  have hi : CircleIntegrable ((fun x ↦ Max.max (u x) (v x)) ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) r := circleIntegrable_chart hc hr0.le hb
  exact max_le
    (h1.trans (Real.circleAverage_mono (circleIntegrable_chart hu.1 hr0.le hb) hi
      fun _ _ ↦ le_max_left _ _))
    (h2.trans (Real.circleAverage_mono (circleIntegrable_chart hv.1 hr0.le hb) hi
      fun _ _ ↦ le_max_right _ _))

/-- Equality in the mean value inequality on a circle. -/
private theorem eqOn_sphere_of_le_circleAverage {f : ℂ → ℝ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere c r)) (hM : ∀ z ∈ sphere c r, f z ≤ M)
    (h : M ≤ Real.circleAverage f c r) : ∀ z ∈ sphere c r, f z = M := by
  by_contra! hne
  obtain ⟨z, hz, hzM⟩ := hne
  have hlt : f z < M := lt_of_le_of_ne (hM z hz) hzM
  have hc : Continuous fun θ : ℝ ↦ f (circleMap c r θ) :=
    hf.comp_continuous (continuous_circleMap c r) fun θ ↦ circleMap_mem_sphere c hr.le θ
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc 0 (2 * Real.pi), circleMap c r θ = z := by
    have := image_circleMap_Ioc c r
    rw [abs_of_pos hr] at this
    rw [← this] at hz
    exact hz
  have : Real.circleAverage f c r < M := by
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_lt_iff₀ (by positivity)]
    calc ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c r θ)
        < ∫ _ in (0 : ℝ)..2 * Real.pi, M :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
            (by positivity) hc.continuousOn continuousOn_const
            (fun t _ ↦ hM _ (circleMap_mem_sphere c hr.le t)) ⟨θ, Ioc_subset_Icc_self hθ, hlt⟩
      _ = 2 * Real.pi * M := by simp
  linarith

/-- **The maximum principle at the ideal boundary**: a subharmonic function on an open set
`W ≠ X` which is at most `m + ε` off a compact subset of `W`, for every `ε > 0`, is at most
`m`. -/
theorem IsSubharmonicOn.le_of_compact [T2Space X] [PreconnectedSpace X] {W : Set X} {Φ : X → ℝ}
    {m : ℝ} (hW : IsOpen W) (hne : W ≠ univ) (hΦ : IsSubharmonicOn Φ W)
    (h : ∀ m' > m, ∃ K ⊆ W, IsCompact K ∧ ∀ x ∈ W \ K, Φ x ≤ m') {x : X} (hx : x ∈ W) :
    Φ x ≤ m := by
  by_contra! hlt
  obtain ⟨m', hm', hm'x⟩ := exists_between hlt
  obtain ⟨K, hKW, hK, hKm⟩ := h m' hm'
  have hxK : x ∈ K := by_contra fun h ↦ (hKm x ⟨hx, h⟩).not_gt hm'x
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ (hΦ.1.mono hKW)
  have hmax : ∀ z ∈ W, Φ z ≤ Φ y := fun z hz ↦ by
    by_cases hzK : z ∈ K
    · exact hy hzK
    · exact (hKm z ⟨hz, hzK⟩).trans (hm'x.le.trans (hy hxK))
  let A : Set X := {z ∈ K | Φ z = Φ y}
  have hAc : IsClosed A :=
    (hΦ.1.mono hKW).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    have hzW := hKW hz.1
    let e := chartAt ℂ z
    obtain ⟨R, hRO, hR⟩ := ((eventually_closedBall_chart_subset hW (mem_chart_source ℂ z)
      hzW).and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hδh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hΦ.2 z hzW)
    have hδ0 : 0 < δ := hδ
    have hR0 : 0 < R := hR
    have hf := continuousOn_comp_chart_symm hΦ.1 e
    have hball : ∀ w ∈ ball (e z) (min R δ), Φ (e.symm w) = Φ y := by
      intro w hw
      rcases eq_or_ne w (e z) with rfl | hwz
      · rw [e.left_inv (mem_chart_source ℂ z)]; exact hz.2
      have hd : 0 < dist w (e z) := dist_pos.2 hwz
      have hsub : sphere (e z) (dist w (e z)) ⊆ e.target ∩ e.symm ⁻¹' W := fun v hv ↦
        hRO (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall ((mem_ball.1 hw).le.trans (min_le_left _ _))) hv)
      exact eqOn_sphere_of_le_circleAverage hd (hf.mono hsub) (fun v hv ↦ hmax _ (hsub hv).2)
        (hz.2 ▸ hδh ⟨hd, (mem_ball.1 hw).trans_le (min_le_right _ _)⟩) w (mem_sphere.2 rfl)
    have hnhds : e.source ∩ e ⁻¹' ball (e z) (min R δ) ∈ 𝓝 z :=
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ z, mem_preimage.2 (mem_ball_self (lt_min hR0 hδ0))⟩
    filter_upwards [hnhds] with w hw
    have hwM : Φ w = Φ y := by
      have := hball _ hw.2
      rwa [e.left_inv hw.1] at this
    have hwW : w ∈ W := by
      have := (hRO (ball_subset_closedBall
        (ball_subset_ball (min_le_left _ _) hw.2))).2
      rwa [mem_preimage, e.left_inv hw.1] at this
    refine ⟨by_contra fun h ↦ ?_, hwM⟩
    exact (hKm w ⟨hwW, h⟩).not_gt (hwM ▸ hm'x.trans_le (hy hxK))
  have hAu : A = univ :=
    (isClopen_iff.1 ⟨hAc, hAo⟩).resolve_left (Set.Nonempty.ne_empty ⟨y, hyK, rfl⟩)
  exact hne (eq_univ_of_univ_subset (hAu ▸ (sep_subset K _).trans hKW))

section Disc

variable {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}

omit [ChartedSpace ℂ X] in
/-- The image of a closed disc of a chart is compact. -/
theorem isCompact_chart_closedBall (hb : closedBall c r ⊆ e.target) :
    IsCompact (e.symm '' closedBall c r) :=
  (isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hb)

omit [ChartedSpace ℂ X] in
/-- The image of an open disc of a chart is open. -/
theorem isOpen_chart_ball (hb : closedBall c r ⊆ e.target) : IsOpen (e.symm '' ball c r) :=
  e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hb)

omit [ChartedSpace ℂ X] in
/-- Membership in the image of a subset of the target of a chart. -/
theorem mem_chart_symm_image {s : Set ℂ} (hs : s ⊆ e.target) {x : X} :
    x ∈ e.symm '' s ↔ x ∈ e.source ∧ e x ∈ s := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨e.map_target (hs hw), by rwa [e.right_inv (hs hw)]⟩
  · rintro ⟨hx, hxs⟩
    exact ⟨e x, hxs, e.left_inv hx⟩

/-- Comparison on a coordinate disc with a constant bound on the boundary circle. -/
theorem IsSubharmonicOn.le_on_chart_disc [T2Space X] [PreconnectedSpace X] {Φ : X → ℝ} {m : ℝ}
    (hr : 0 < r) (hb : closedBall c r ⊆ e.target)
    (hΦ : IsSubharmonicOn Φ (e.symm '' ball c r))
    (hc : ContinuousOn Φ (e.symm '' closedBall c r)) (hm : ∀ w ∈ sphere c r, Φ (e.symm w) ≤ m)
    {x : X} (hx : x ∈ e.symm '' closedBall c r) : Φ x ≤ m := by
  have hbo : ball c r ⊆ e.target := ball_subset_closedBall.trans hb
  obtain ⟨w, hw, rfl⟩ := hx
  rw [← ball_union_sphere] at hw
  rcases hw with hw | hw
  swap
  · exact hm w hw
  refine hΦ.le_of_compact (isOpen_chart_ball hb) ?_ (fun m' hm' ↦ ?_) (mem_image_of_mem _ hw)
  · intro h
    obtain ⟨s, hs⟩ := NormedSpace.sphere_nonempty (x := c).2 hr.le
    have hs' : e.symm s ∈ e.symm '' ball c r := h ▸ mem_univ _
    rw [mem_chart_symm_image hbo, e.right_inv (hb (sphere_subset_closedBall hs))] at hs'
    exact (mem_ball.1 hs'.2).ne (mem_sphere.1 hs)
  · refine ⟨e.symm '' closedBall c r ∩ Φ ⁻¹' Ici m', ?_, ?_, fun y hy ↦ ?_⟩
    · rintro y ⟨⟨v, hv, rfl⟩, hy⟩
      rw [← ball_union_sphere] at hv
      rcases hv with hv | hv
      · exact mem_image_of_mem _ hv
      · exact absurd (le_trans (mem_Ici.1 hy) (hm v hv)) (not_le.2 hm')
    · refine (isCompact_chart_closedBall hb).of_isClosed_subset ?_ inter_subset_left
      exact hc.preimage_isClosed_of_isClosed (isCompact_chart_closedBall hb).isClosed isClosed_Ici
    · refine (not_le.1 fun h ↦ hy.2 ⟨image_mono ball_subset_closedBall hy.1, h⟩).le

/-- The harmonic function on the disc with the boundary values of `g`. -/
noncomputable def harmonicExt (c : ℂ) (r : ℝ) (g : ℂ → ℝ) : ℂ → ℝ :=
  open Classical in
  if h : ContinuousOn g (sphere c r) then
    (exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere h).choose else g

/-- The defining properties of the harmonic extension of continuous boundary values. -/
theorem harmonicExt_spec {g : ℂ → ℝ} (h : ContinuousOn g (sphere c r)) :
    HarmonicOnNhd (harmonicExt c r g) (ball c r) ∧
      ContinuousOn (harmonicExt c r g) (closedBall c r) ∧
      EqOn (harmonicExt c r g) g (sphere c r) := by
  rw [harmonicExt, dite_eq_left h]
  exact (exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere h).choose_spec

/-- The value at the centre of the harmonic extension is the average of the boundary values. -/
theorem harmonicExt_center {g : ℂ → ℝ} (hr : 0 < r) (h : ContinuousOn g (sphere c r)) :
    harmonicExt c r g c = Real.circleAverage g c r := by
  obtain ⟨h1, h2, h3⟩ := harmonicExt_spec h
  have h4 : HarmonicContOnCl (harmonicExt c r g) (ball c |r|) := by
    rw [abs_of_pos hr]
    exact ⟨h1, by rwa [closure_ball c hr.ne']⟩
  rw [← InnerProductSpace.HarmonicContOnCl.circleAverage_eq h4]
  exact Real.circleAverage_congr_sphere (by rwa [abs_of_pos hr])

/-- The Poisson modification of `v` on the coordinate disc of centre `c` and radius `r`. -/
noncomputable def poissonMod (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r : ℝ) (v : X → ℝ) :
    X → ℝ := fun x ↦
  open Classical in
  if x ∈ e.source ∧ e x ∈ closedBall c r then harmonicExt c r (v ∘ e.symm) (e x) else v x

omit [ChartedSpace ℂ X] in
/-- The Poisson modification does not change anything outside the closed disc. -/
theorem poissonMod_of_notMem (hb : closedBall c r ⊆ e.target) {v : X → ℝ} {x : X}
    (hx : x ∉ e.symm '' closedBall c r) : poissonMod e c r v x = v x :=
  ite_eq_right fun h ↦ hx ((mem_chart_symm_image hb).2 h)

omit [ChartedSpace ℂ X] in
/-- The Poisson modification in the coordinate of the disc. -/
theorem poissonMod_symm (hb : closedBall c r ⊆ e.target) {v : X → ℝ} {w : ℂ}
    (hw : w ∈ closedBall c r) :
    poissonMod e c r v (e.symm w) = harmonicExt c r (v ∘ e.symm) w := by
  rw [poissonMod, ite_eq_left, e.right_inv (hb hw)]
  exact ⟨e.map_target (hb hw), by rwa [e.right_inv (hb hw)]⟩

variable {v : X → ℝ}

omit [ChartedSpace ℂ X] in
/-- The boundary values of a function continuous on the closed coordinate disc are continuous. -/
private theorem continuousOn_sphere_of_disc (hb : closedBall c r ⊆ e.target)
    (hv : ContinuousOn v (e.symm '' closedBall c r)) : ContinuousOn (v ∘ e.symm) (sphere c r) :=
  hv.comp (e.continuousOn_symm.mono (sphere_subset_closedBall.trans hb))
    fun _ h ↦ mem_image_of_mem _ (sphere_subset_closedBall h)

omit [ChartedSpace ℂ X] in
/-- Off the open disc the Poisson modification is the function itself. -/
theorem poissonMod_of_notMem_ball (hb : closedBall c r ⊆ e.target)
    (hv : ContinuousOn v (e.symm '' closedBall c r)) {x : X} (hx : x ∉ e.symm '' ball c r) :
    poissonMod e c r v x = v x := by
  by_cases h : x ∈ e.symm '' closedBall c r
  swap
  · exact poissonMod_of_notMem hb h
  obtain ⟨w, hw, rfl⟩ := h
  have hs : w ∈ sphere c r := by
    rw [← ball_union_sphere] at hw
    exact hw.resolve_left fun h ↦ hx (mem_image_of_mem _ h)
  rw [poissonMod_symm hb hw]
  exact (harmonicExt_spec (continuousOn_sphere_of_disc hb hv)).2.2 hs

omit [ChartedSpace ℂ X] in
/-- The Poisson modification is continuous on the closed coordinate disc. -/
private theorem continuousOn_poissonMod_disc (hb : closedBall c r ⊆ e.target)
    (hv : ContinuousOn v (e.symm '' closedBall c r)) :
    ContinuousOn (poissonMod e c r v) (e.symm '' closedBall c r) := by
  have h2 := (harmonicExt_spec (continuousOn_sphere_of_disc hb hv)).2.1
  refine (h2.comp (s := e.symm '' closedBall c r) (e.continuousOn.mono ?_) ?_).congr ?_
  · exact fun x hx ↦ ((mem_chart_symm_image hb).1 hx).1
  · exact fun x hx ↦ ((mem_chart_symm_image hb).1 hx).2
  · exact fun x hx ↦ ite_eq_left ((mem_chart_symm_image hb).1 hx)

omit [ChartedSpace ℂ X] in
/-- The Poisson modification of a continuous function is continuous. -/
theorem continuousOn_poissonMod [T2Space X] (hb : closedBall c r ⊆ e.target) {U : Set X}
    (hv : ContinuousOn v U) (hB : e.symm '' closedBall c r ⊆ U) :
    ContinuousOn (poissonMod e c r v) U := by
  have hsub : U ⊆ e.symm '' closedBall c r ∪ (U \ e.symm '' ball c r) := fun x hx ↦ by
    by_cases h : x ∈ e.symm '' ball c r
    · exact Or.inl (image_mono ball_subset_closedBall h)
    · exact Or.inr ⟨hx, h⟩
  intro x hx
  have h1 : ContinuousWithinAt (poissonMod e c r v) (e.symm '' closedBall c r) x := by
    by_cases h : x ∈ e.symm '' closedBall c r
    · exact continuousOn_poissonMod_disc hb (hv.mono hB) x h
    · exact continuousWithinAt_of_notMem_closure
        (by rwa [(isCompact_chart_closedBall hb).isClosed.closure_eq])
  have h2 : ContinuousWithinAt (poissonMod e c r v) (U \ e.symm '' ball c r) x := by
    by_cases h : x ∈ e.symm '' ball c r
    · refine continuousWithinAt_of_notMem_closure fun hc ↦ ?_
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hc _ (isOpen_chart_ball hb) h
      exact hy2.2 hy1
    · refine ((hv x hx).mono sdiff_subset).congr
        (fun y hy ↦ poissonMod_of_notMem_ball hb (hv.mono hB) hy.2)
        (poissonMod_of_notMem_ball hb (hv.mono hB) h)
  exact (h1.union h2).mono hsub

/-- The Poisson modification is harmonic on the open coordinate disc. -/
theorem isHarmonicOn_poissonMod (he : e ∈ charts X)
    (hb : closedBall c r ⊆ e.target) (hv : ContinuousOn v (e.symm '' closedBall c r)) :
    IsHarmonicOn (poissonMod e c r v) (e.symm '' ball c r) := by
  have hbo : ball c r ⊆ e.target := ball_subset_closedBall.trans hb
  refine isHarmonicOn_of_exists_chart fun x hx ↦ ?_
  have hx' := (mem_chart_symm_image hbo).1 hx
  refine ⟨e, he, hx'.1, ?_⟩
  have h1 := (harmonicExt_spec (continuousOn_sphere_of_disc hb hv)).1 _ hx'.2
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [isOpen_ball.mem_nhds hx'.2] with w hw
  exact (poissonMod_symm hb (ball_subset_closedBall hw)).symm

/-- The Poisson modification of a subharmonic function lies above it. -/
theorem le_poissonMod [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    (he : e ∈ charts X) (hr : 0 < r) (hb : closedBall c r ⊆ e.target) {U : Set X}
    (hv : IsSubharmonicOn v U) (hB : e.symm '' closedBall c r ⊆ U) (x : X) :
    v x ≤ poissonMod e c r v x := by
  by_cases hx : x ∈ e.symm '' closedBall c r
  swap
  · exact (poissonMod_of_notMem hb hx).ge
  have hvc := hv.1.mono hB
  have hbo : e.symm '' ball c r ⊆ U := (image_mono ball_subset_closedBall).trans hB
  have hh : IsSubharmonicOn (fun y ↦ -1 * 1 * poissonMod e c r v y) (e.symm '' ball c r) := by
    have := (isHarmonicOn_poissonMod he hb hvc)
    have hn : IsHarmonicOn (fun y ↦ -poissonMod e c r v y) (e.symm '' ball c r) :=
      fun e' he' y hy ↦ (this e' he' y hy).neg
    simpa using hn.isSubharmonicOn
  have hsum : IsSubharmonicOn (fun y ↦ v y - poissonMod e c r v y) (e.symm '' ball c r) := by
    have := (hv.mono hbo).add hh (isOpen_chart_ball hb)
    simpa [sub_eq_add_neg] using this
  have := hsum.le_on_chart_disc (m := 0) hr hb (hvc.sub (continuousOn_poissonMod_disc hb hvc))
    (fun w hw ↦ by
      have h := (harmonicExt_spec (continuousOn_sphere_of_disc hb hvc)).2.2 hw
      rw [poissonMod_symm hb (sphere_subset_closedBall hw), h]
      simp) hx
  linarith

/-- The Poisson modification is monotone. -/
theorem poissonMod_mono [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    (he : e ∈ charts X) (hr : 0 < r) (hb : closedBall c r ⊆ e.target) {v' : X → ℝ}
    (hv : ContinuousOn v (e.symm '' closedBall c r))
    (hv' : ContinuousOn v' (e.symm '' closedBall c r)) (h : ∀ x, v x ≤ v' x) (x : X) :
    poissonMod e c r v x ≤ poissonMod e c r v' x := by
  by_cases hx : x ∈ e.symm '' closedBall c r
  swap
  · rw [poissonMod_of_notMem hb hx, poissonMod_of_notMem hb hx]
    exact h x
  have h1 := isHarmonicOn_poissonMod he hb hv
  have h2 := isHarmonicOn_poissonMod he hb hv'
  have hsub : IsHarmonicOn (fun y ↦ poissonMod e c r v y - poissonMod e c r v' y)
      (e.symm '' ball c r) := fun e' he' y hy ↦ (h1 e' he' y hy).sub (h2 e' he' y hy)
  have := hsub.isSubharmonicOn.le_on_chart_disc (m := 0) hr hb
    ((continuousOn_poissonMod_disc hb hv).sub (continuousOn_poissonMod_disc hb hv'))
    (fun w hw ↦ by
      rw [poissonMod_symm hb (sphere_subset_closedBall hw),
        poissonMod_symm hb (sphere_subset_closedBall hw),
        (harmonicExt_spec (continuousOn_sphere_of_disc hb hv)).2.2 hw,
        (harmonicExt_spec (continuousOn_sphere_of_disc hb hv')).2.2 hw]
      exact sub_nonpos.2 (h _)) hx
  linarith

/-- The submean inequality on every closed disc of every chart. -/
theorem IsSubharmonicOn.le_circleAverage [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {u : X → ℝ} {U : Set X} (h : IsSubharmonicOn u U) (he : e ∈ charts X)
    (hr : 0 < r) (hb : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' U) :
    u (e.symm c) ≤ Real.circleAverage (u ∘ e.symm) c r := by
  have hbt : closedBall c r ⊆ e.target := hb.trans inter_subset_left
  have hB : e.symm '' closedBall c r ⊆ U := image_subset_iff.2 (hb.trans inter_subset_right)
  have h1 := le_poissonMod he hr hbt h hB (e.symm c)
  rwa [poissonMod_symm hbt (mem_closedBall_self hr.le),
    harmonicExt_center hr (continuousOn_sphere_of_disc hbt (h.1.mono hB))] at h1

/-- The Poisson modification of a subharmonic function is subharmonic. -/
theorem IsSubharmonicOn.poissonMod [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    (he : e ∈ charts X) (hr : 0 < r) (hb : closedBall c r ⊆ e.target) {U : Set X}
    (hv : IsSubharmonicOn v U) (hU : IsOpen U) (hB : e.symm '' closedBall c r ⊆ U) :
    IsSubharmonicOn (FRS.poissonMod e c r v) U := by
  have hvc := hv.1.mono hB
  have hc := continuousOn_poissonMod hb hv.1 hB
  refine ⟨hc, fun x hx ↦ ?_⟩
  by_cases hxb : x ∈ e.symm '' ball c r
  · exact (isHarmonicOn_poissonMod he hb hvc).isSubharmonicOn.2 x hxb
  filter_upwards [hv.2 x hx, eventually_closedBall_chart_subset hU (mem_chart_source ℂ x) hx,
    self_mem_nhdsWithin] with s hs hsb (hs0 : 0 < s)
  rw [poissonMod_of_notMem_ball hb hvc hxb]
  exact hs.trans (Real.circleAverage_mono (circleIntegrable_chart hv.1 hs0.le hsb)
    (circleIntegrable_chart hc hs0.le hsb) fun _ _ ↦ le_poissonMod he hr hb hv hB _)

end Disc

end FRS
