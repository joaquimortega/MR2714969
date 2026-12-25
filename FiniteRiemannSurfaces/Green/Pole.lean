/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Green.Perron
public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The Green function at its pole (blueprint M05, section 7)

The logarithmic singularity, positivity on connected sets and the explicit formula for
pseudo-hyperbolic discs in a chart.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti InnerProductSpace
open scoped Manifold ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The distances to the pole in two coordinates are comparable near the pole. -/
theorem exists_eventually_log_norm_le {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) (he' : e' ∈ charts X) {z : X} (hz : z ∈ e.source) (hz' : z ∈ e'.source) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] z,
      Real.log ‖e' x - e' z‖ ≤ Real.log ‖e x - e z‖ + C := by
  have ha := differentiableAt_transition he he' hz hz'
  obtain ⟨C, hC, h⟩ := ha.hasDerivAt.isBigO_sub.exists_pos
  refine ⟨Real.log C, ?_⟩
  have h1 := (e.continuousAt hz).eventually h.bound
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (e.open_source.mem_nhds hz),
    nhdsWithin_le_nhds (e'.open_source.mem_nhds hz'), self_mem_nhdsWithin] with x hx hxs hxs' hxz
  simp only [Function.comp_apply, e.left_inv hxs, e.left_inv hz] at hx
  have h2 : 0 < ‖e' x - e' z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxz (e'.injOn hxs' hz' h))
  have h3 : 0 < ‖e x - e z‖ := pos_of_mul_pos_right (h2.trans_le hx) hC.le
  rw [add_comm, ← Real.log_mul hC.ne' h3.ne']
  exact Real.log_le_log h2 hx

/-- The function `max (log (r / ‖e x - e z‖)) 0` belongs to the Perron family. -/
private theorem logCap_mem_perronFamily [T2Space X] {V : Set X} {z : X}
    {τ : OpenPartialHomeomorph X ℂ} (hτ : τ ∈ charts X) (hτz : z ∈ τ.source) {r : ℝ}
    (hr : 0 < r) (hb : closedBall (τ z) r ⊆ τ.target ∩ τ.symm ⁻¹' V) :
    ∃ v ∈ perronFamily V z, ∀ x ∈ τ.source,
      v x = max (Real.log (r / ‖τ x - τ z‖)) 0 := by
  classical
  set a := τ z
  set v : X → ℝ := fun x ↦ if x ∈ τ.source then max (Real.log (r / ‖τ x - a‖)) 0 else 0
  have hbt : closedBall a r ⊆ τ.target := hb.trans inter_subset_left
  set B := τ.symm '' closedBall a r
  have hB : IsCompact B := isCompact_chart_closedBall hbt
  have hBV : B ⊆ V := image_subset_iff.2 (hb.trans inter_subset_right)
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ by
    simp only [v]; split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hout : ∀ x ∈ τ.source, r ≤ ‖τ x - a‖ → v x = 0 := fun x hx h ↦ by
    simp only [v, ite_eq_left hx]
    refine max_eq_right (Real.log_nonpos (by positivity) ?_)
    exact div_le_one_of_le₀ h (norm_nonneg _)
  have hoff : ∀ x ∉ B, v x = 0 := fun x hx ↦ by
    by_cases hxs : x ∈ τ.source
    · refine hout x hxs (not_lt.1 fun h ↦ hx ?_)
      exact (mem_chart_symm_image hbt).2 ⟨hxs, mem_closedBall_iff_norm.2 h.le⟩
    · exact ite_eq_right hxs
  have hform : ∀ x ∈ τ.source, x ≠ z →
      ContinuousAt v x ∧ 0 < ‖τ x - a‖ := fun x hxs hxz ↦ by
    have hd : 0 < ‖τ x - a‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxz (τ.injOn hxs hτz h))
    refine ⟨?_, hd⟩
    have h1 : ContinuousAt (fun y ↦ max (Real.log (r / ‖τ y - a‖)) 0) x := by
      refine Filter.Tendsto.max ?_ tendsto_const_nhds
      refine (continuousAt_const.div ((τ.continuousAt hxs).sub continuousAt_const).norm
        hd.ne').log (div_pos hr hd).ne'
    refine h1.congr ?_
    filter_upwards [τ.open_source.mem_nhds hxs] with y hy
    exact (ite_eq_left hy).symm
  have hcont : ∀ x, x ≠ z → ContinuousAt v x := fun x hxz ↦ by
    by_cases hxB : x ∈ B
    · exact (hform x ((mem_chart_symm_image hbt).1 hxB).1 hxz).1
    refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hxB] with y hy
    exact (hoff y hy).symm
  have hsub : IsSubharmonicOn v (V \ {z}) := by
    refine ⟨continuousOn_of_forall_continuousAt fun x hx ↦ hcont x hx.2, fun x hx ↦ ?_⟩
    by_cases hxB : x ∈ τ.symm '' ball a r
    swap
    · have h0 : v x = 0 := by
        by_cases hxs : x ∈ τ.source
        · refine hout x hxs (not_lt.1 fun h ↦ hxB ?_)
          exact (mem_chart_symm_image (ball_subset_closedBall.trans hbt)).2
            ⟨hxs, mem_ball_iff_norm.2 h⟩
        · exact ite_eq_right hxs
      refine .of_forall fun s ↦ ?_
      rw [h0]
      exact Real.circleAverage_nonneg_of_nonneg fun y _ ↦ hv0 _
    set O := τ.symm '' ball a r ∩ {z}ᶜ
    have hO : IsOpen O := (isOpen_chart_ball hbt).inter isOpen_compl_singleton
    have hxO : x ∈ O := ⟨hxB, hx.2⟩
    have hOs : ∀ y ∈ O, y ∈ τ.source := fun y hy ↦
      ((mem_chart_symm_image (ball_subset_closedBall.trans hbt)).1 hy.1).1
    have hh : IsHarmonicOn (fun y ↦ Real.log (r / ‖τ y - a‖)) O := by
      refine isHarmonicOn_of_exists_chart fun y hy ↦
        ⟨τ, hτ, hOs y hy, ?_⟩
      have hd := (hform y (hOs y hy) hy.2).2
      have h1 : HarmonicAt (fun w ↦ Real.log r - Real.log ‖w - a‖) (τ y) :=
        (harmonicAt_const (Real.log r)).sub
          ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (norm_pos_iff.1 hd))
      refine (harmonicAt_congr_nhds ?_).1 h1
      have h2 : ∀ᶠ w in 𝓝 (τ y), w ∈ τ.target ∧ w ≠ a :=
        (τ.open_target.eventually_mem (τ.map_source (hOs y hy))).and
          (eventually_ne_nhds (sub_ne_zero.1 (norm_pos_iff.1 hd)))
      filter_upwards [h2] with w hw
      rw [Function.comp_apply, τ.right_inv hw.1,
        Real.log_div hr.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.2))]
    have h0 : IsSubharmonicOn (fun _ : X ↦ (0 : ℝ)) O :=
      ⟨continuousOn_const, fun _ _ ↦ .of_forall fun s ↦
        Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ le_rfl⟩
    have h2 := (hh.isSubharmonicOn.max h0 hO).congr hO (v := v) fun y hy ↦ ite_eq_left (hOs y hy)
    exact h2.2 x hxO
  obtain ⟨C, hC⟩ := exists_eventually_log_norm_le hτ (chartAt_mem_charts z) hτz
    (mem_chart_source ℂ z)
  refine ⟨v, ⟨hsub, ⟨B, hBV, hB, hoff⟩, max (Real.log r + C) 0, ?_⟩, fun x hx ↦ ite_eq_left hx⟩
  have h1 : ∀ᶠ x in 𝓝 z, x ∈ τ.source ∧ ‖τ x - a‖ < r := by
    have h2 : ContinuousAt (fun x ↦ ‖τ x - a‖) z :=
      ((τ.continuousAt hτz).sub continuousAt_const).norm
    refine (τ.open_source.eventually_mem hτz).and (h2.eventually_lt continuousAt_const ?_)
    simp [a, hr]
  filter_upwards [hC, nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hxC hx hxz
  have hd := (hform x hx.1 hxz).2
  have h4 : 0 ≤ Real.log (r / ‖τ x - a‖) := Real.log_nonneg ((one_le_div hd).2 hx.2.le)
  have h5 : v x = Real.log (r / ‖τ x - a‖) := by
    simp only [v, ite_eq_left hx.1, max_eq_left h4]
  rw [h5, Real.log_div hr.ne' hd.ne']
  refine le_trans ?_ (le_max_left _ _)
  simp only [a]
  linarith

variable [T2Space X] [PreconnectedSpace X] {V : Set X} {z : X}

/-- The Green function is at least `log (r / ‖e x - e z‖)` on the disc of radius `r` around the
pole, in any chart. -/
theorem log_div_le_green (hV : IsOpen V) (hH : HasFunction V) (hz : z ∈ V)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) (hzs : z ∈ e.source) {r : ℝ}
    (hr : 0 < r) (hb : closedBall (e z) r ⊆ e.target ∩ e.symm ⁻¹' V) {x : X} (hx : x ∈ e.source)
    (hxz : x ≠ z) : Real.log (r / ‖e x - e z‖) ≤ green V z x := by
  obtain ⟨v, hv, hform⟩ := logCap_mem_perronFamily he hzs hr hb
  refine le_trans ?_ (le_green hV hH hz hxz hv)
  rw [hform x hx]
  exact le_max_left _ _

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The function `m + log (R / ‖e x - e z‖)` is harmonic on the chart away from the pole. -/
private theorem isHarmonicOn_add_log_div {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    {z : X} (hzs : z ∈ e.source) {R : ℝ} (hR : 0 < R) (m : ℝ) :
    IsHarmonicOn (fun y ↦ m + Real.log (R / ‖e y - e z‖)) (e.source ∩ {z}ᶜ) := by
  refine isHarmonicOn_of_exists_chart fun y hy ↦ ⟨e, he, hy.1, ?_⟩
  have hd : 0 < ‖e y - e z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hy.2 (e.injOn hy.1 hzs h))
  have h1 : HarmonicAt (fun w ↦ m + Real.log R - Real.log ‖w - e z‖) (e y) :=
    (harmonicAt_const (m + Real.log R)).sub
      ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (norm_pos_iff.1 hd))
  refine (harmonicAt_congr_nhds ?_).1 h1
  have h2 : ∀ᶠ w in 𝓝 (e y), w ∈ e.target ∧ w ≠ e z :=
    (e.open_target.eventually_mem (e.map_source hy.1)).and
      (eventually_ne_nhds (sub_ne_zero.1 (norm_pos_iff.1 hd)))
  filter_upwards [h2] with w hw
  simp only [Function.comp_apply]
  rw [e.right_inv hw.1, Real.log_div hR.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.2)),
    add_sub_assoc]

omit [T2Space X] [PreconnectedSpace X] in
/-- If `v + log ‖k - k z‖`, with `k` the chart at `z`, is bounded above near the pole `z`, then
near `z` the function `v` is below `m + log (R / ‖e x - e z‖)` with a slightly larger multiple of
the singularity. -/
private theorem eventually_sub_add_log_div_nonpos
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {z : X} (hzs : z ∈ e.source) {R : ℝ}
    (hR : 0 < R) {v : X → ℝ} {m C η : ℝ}
    (hC : ∀ᶠ y in 𝓝[≠] z, v y + Real.log ‖chartAt ℂ z y - chartAt ℂ z z‖ ≤ C) (hη : 0 < η) :
    ∀ᶠ y in 𝓝[≠] z, v y - (m + Real.log (R / ‖e y - e z‖)
      + η * (m + Real.log (R / ‖e y - e z‖) - m)) ≤ 0 := by
  obtain ⟨C₁, hC₁⟩ := exists_eventually_log_norm_le (chartAt_mem_charts z) he
    (mem_chart_source ℂ z) hzs
  set C' := C + C₁ - (1 + η) * Real.log R - m
  have htend : Tendsto (fun y ↦ Real.log ‖e y - e z‖) (𝓝[≠] z) atBot := by
    refine tendsto_atBot_mono' _ hC₁ ?_
    exact tendsto_atBot_add_const_right _ C₁ (tendsto_log_norm_chart z)
  filter_upwards [hC, hC₁, nhdsWithin_le_nhds (e.open_source.mem_nhds hzs),
    self_mem_nhdsWithin, htend.eventually (eventually_le_atBot (-C' / η))]
    with y hy1 hy5 hy2 hy3 hy4
  have h3 := mul_le_mul_of_nonneg_left hy4 hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at h3
  have hd : 0 < ‖e y - e z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hy3 (e.injOn hy2 hzs h))
  rw [Real.log_div hR.ne' hd.ne']
  simp only [C'] at h3
  linarith

/-- A member which is at most `m` on the boundary of a coordinate disc containing the pole is at
most `m + log (R / ‖e x - e z‖)` inside. -/
theorem le_add_log_div_of_mem {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : closedBall a r ⊆ e.target ∩ e.symm ⁻¹' V) (hz : z ∈ e.symm '' ball a r)
    {v : X → ℝ} (hv : v ∈ perronFamily V z) {m R : ℝ}
    (hm : ∀ w ∈ sphere a r, v (e.symm w) ≤ m) (hR : r + ‖e z - a‖ ≤ R) {x : X}
    (hx : x ∈ e.symm '' ball a r) (hxz : x ≠ z) :
    v x ≤ m + Real.log (R / ‖e x - e z‖) := by
  have hbt : closedBall a r ⊆ e.target := hb.trans inter_subset_left
  have hbo : ball a r ⊆ e.target := ball_subset_closedBall.trans hbt
  have hzs : z ∈ e.source := ((mem_chart_symm_image hbo).1 hz).1
  set B := e.symm '' closedBall a r
  have hB : IsCompact B := isCompact_chart_closedBall hbt
  have hBV : B ⊆ V := image_subset_iff.2 (hb.trans inter_subset_right)
  have hBs : B ⊆ e.source := fun y hy ↦ ((mem_chart_symm_image hbt).1 hy).1
  have hpos : ∀ y ∈ e.source, y ≠ z → 0 < ‖e y - e z‖ := fun y hy hyz ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hyz (e.injOn hy hzs h))
  have hR0 : 0 < R := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hr (norm_nonneg _)) hR
  have hRw : ∀ w ∈ closedBall a r, ‖w - e z‖ ≤ R := fun w hw ↦ by
    have h1 := norm_sub_le_norm_sub_add_norm_sub w a (e z)
    rw [norm_sub_rev a] at h1
    rw [mem_closedBall_iff_norm] at hw
    linarith
  set W := e.symm '' ball a r ∩ {z}ᶜ
  have hW : IsOpen W := (isOpen_chart_ball hbt).inter isOpen_compl_singleton
  have hWB : W ⊆ B := inter_subset_left.trans (image_mono ball_subset_closedBall)
  set Φ : X → ℝ := fun y ↦ m + Real.log (R / ‖e y - e z‖)
  have hΦs : IsHarmonicOn Φ (e.source ∩ {z}ᶜ) := isHarmonicOn_add_log_div he hzs hR0 m
  have hΦh : IsHarmonicOn Φ W := hΦs.mono fun y hy ↦ ⟨hBs (hWB hy), hy.2⟩
  have hxW : x ∈ W := ⟨hx, hxz⟩
  obtain ⟨h1, -, C, hC⟩ := hv
  have hWV : W ⊆ V \ {z} := fun y hy ↦ ⟨hBV (hWB hy), hy.2⟩
  have hΦ0 : ∀ y ∈ W, m ≤ Φ y := fun y hy ↦ by
    have hys := hBs (hWB hy)
    have hd := hpos y hys hy.2
    have h2 := ((mem_chart_symm_image hbo).1 hy.1).2
    exact le_add_of_nonneg_right
      (Real.log_nonneg ((one_le_div hd).2 (hRw _ (ball_subset_closedBall h2))))
  have key : ∀ η > (0 : ℝ), v x - Φ x - η * (Φ x - m) ≤ 0 := by
    intro η hη
    set Ψ : X → ℝ := fun y ↦ v y + -(Φ y + η * (Φ y - m))
    have hΨ : IsSubharmonicOn Ψ W := by
      refine (h1.mono hWV).add (IsHarmonicOn.isSubharmonicOn fun e' he' ζ hζ ↦ ?_) hW
      have h2 := hΦh e' he' ζ hζ
      exact (h2.add ((h2.sub (harmonicAt_const m)).const_smul (c := η))).neg
    have hnear : ∀ᶠ y in 𝓝[≠] z, Ψ y ≤ 0 := by
      filter_upwards [eventually_sub_add_log_div_nonpos he hzs hR0 (m := m) hC hη] with y hy
      simpa only [Ψ, Φ, ← sub_eq_add_neg] using hy
    obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
    have hBN : ∀ y ∈ B \ N, y ∈ V \ {z} := fun y hy ↦ ⟨hBV hy.1, fun h ↦ hy.2 (h ▸ hzN)⟩
    have hΨc : ContinuousOn Ψ (B \ N) := by
      have h2 : ContinuousOn Φ (B \ N) :=
        hΦs.continuousOn.mono fun y hy ↦ ⟨hBs hy.1, (hBN y hy).2⟩
      exact (h1.1.mono hBN).add
        (h2.add (continuousOn_const.mul (h2.sub continuousOn_const))).neg
    have := hΨ.le_of_compact (m := 0) hW (fun h ↦ (h ▸ mem_univ z : z ∈ W).2 rfl)
      (fun m' hm' ↦ ⟨(B \ N) ∩ Ψ ⁻¹' Ici m', ?_, ?_, fun y hy ↦ ?_⟩) hxW
    · simp only [Ψ] at this
      linarith
    · rintro y ⟨hy, hym⟩
      refine ⟨?_, (hBN y hy).2⟩
      obtain ⟨w, hw, rfl⟩ := hy.1
      rw [← ball_union_sphere] at hw
      rcases hw with hw | hw
      · exact mem_image_of_mem _ hw
      have hwz : e.symm w ≠ z := (hBN _ hy).2
      have hΦw : m ≤ Φ (e.symm w) := by
        have hws := sphere_subset_closedBall hw
        have hd := hpos _ (hBs hy.1) hwz
        rw [e.right_inv (hbt hws)] at hd
        simp only [Φ]
        rw [e.right_inv (hbt hws)]
        exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hd).2 (hRw w hws)))
      have h5 : Ψ (e.symm w) ≤ 0 := by
        have h6 := hm w hw
        have h7 := mul_nonneg hη.le (sub_nonneg.2 hΦw)
        simp only [Ψ]
        linarith
      exact absurd ((mem_Ici.1 hym).trans h5) (not_le.2 hm')
    · exact (hB.diff hNo).of_isClosed_subset
        (hΨc.preimage_isClosed_of_isClosed (hB.diff hNo).isClosed isClosed_Ici)
        inter_subset_left
    · refine (not_le.1 fun h ↦ ?_).le
      by_cases hyN : y ∈ N
      · exact (not_le.2 hm') (h.trans (hN y hyN hy.1.2))
      exact hy.2 ⟨⟨hWB hy.1, hyN⟩, h⟩
  change v x ≤ Φ x
  by_contra! hlt
  have hΦx := hΦ0 x hxW
  set L := Φ x - m
  set d := v x - Φ x
  have : 0 < d := by linarith
  have : 0 ≤ L := by linarith
  have := key (d / (2 * (L + 1))) (by positivity)
  have h2 : d / (2 * (L + 1)) * L ≤ d / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A member which is at most `m ≥ 0` on the boundary of a coordinate disc containing the pole is
at most `m` outside the disc. -/
theorem le_of_mem_of_notMem_disc (hV : IsOpen V) {e : OpenPartialHomeomorph X ℂ} {a : ℂ}
    {r : ℝ} (hb : closedBall a r ⊆ e.target) (hz : z ∈ e.symm '' ball a r) {v : X → ℝ}
    (hv : v ∈ perronFamily V z) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ w ∈ sphere a r, v (e.symm w) ≤ m)
    {x : X} (hx : x ∈ V) (hxb : x ∉ e.symm '' ball a r) : v x ≤ m := by
  have hsphere : ∀ y ∈ e.symm '' closedBall a r, y ∉ e.symm '' ball a r → v y ≤ m := by
    rintro _ ⟨w, hw, rfl⟩ hy
    rw [← ball_union_sphere] at hw
    exact hm w (hw.resolve_left fun h ↦ hy (mem_image_of_mem _ h))
  by_cases hxB : x ∈ e.symm '' closedBall a r
  · exact hsphere x hxB hxb
  have hB := isCompact_chart_closedBall (e := e) hb
  set W := V \ e.symm '' closedBall a r
  have hW : IsOpen W := hV.sdiff hB.isClosed
  have hzW : z ∉ W := fun h ↦ h.2 (image_mono ball_subset_closedBall hz)
  obtain ⟨h1, ⟨K, hKV, hK, hK0⟩, -⟩ := hv
  have hWV : W ⊆ V \ {z} := fun y hy ↦ ⟨hy.1, fun h ↦ hzW (mem_singleton_iff.1 h ▸ hy)⟩
  refine (h1.mono hWV).le_of_compact hW
    (fun h ↦ hzW (h ▸ mem_univ z)) (fun m' hm' ↦
    ⟨(K \ e.symm '' ball a r) ∩ v ⁻¹' Ici m', ?_, ?_, fun y hy ↦ ?_⟩) ⟨hx, hxB⟩
  · refine fun y hy ↦ ⟨hKV hy.1.1, fun h ↦ ?_⟩
    exact absurd ((mem_Ici.1 hy.2).trans (hsphere y h hy.1.2)) (not_le.2 hm')
  · have hKb := hK.diff (isOpen_chart_ball (e := e) hb)
    refine hKb.of_isClosed_subset ?_ inter_subset_left
    refine (h1.1.mono fun y hy ↦ ?_).preimage_isClosed_of_isClosed hKb.isClosed isClosed_Ici
    exact ⟨hKV hy.1, fun h ↦ hy.2 (h ▸ hz)⟩
  · by_cases hyK : y ∈ K
    · refine (not_le.1 fun h ↦ hy.2 ⟨⟨hyK, fun hb' ↦ ?_⟩, h⟩).le
      exact hy.1.2 (image_mono ball_subset_closedBall hb')
    · rw [hK0 y hyK]
      linarith

/-- The Green function is at most `m + log (r / ‖τ x - τ z‖)` on the disc of radius `r` around the
pole, where `m` is a bound on the boundary circle. -/
private theorem green_le_add_log_div (hV : IsOpen V) (hH : HasFunction V)
    (hz : z ∈ V) {r : ℝ} (hr : 0 < r) (hb : closedBall (chartAt ℂ z z) r ⊆
      (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' V) {m : ℝ}
    (hm : ∀ w ∈ sphere (chartAt ℂ z z) r, green V z ((chartAt ℂ z).symm w) ≤ m) {x : X}
    (hx : x ∈ (chartAt ℂ z).symm '' ball (chartAt ℂ z z) r) (hxz : x ≠ z) :
    green V z x ≤ m + Real.log (r / ‖chartAt ℂ z x - chartAt ℂ z z‖) := by
  have hτz : z ∈ (chartAt ℂ z).source := mem_chart_source ℂ z
  refine ciSup_le fun v ↦ le_add_log_div_of_mem (chartAt_mem_charts z) hr hb
    ⟨_, mem_ball_self hr, (chartAt ℂ z).left_inv hτz⟩ v.property (fun w hw ↦ ?_)
    (by simp) hx hxz
  have hwz : (chartAt ℂ z).symm w ≠ z := fun h ↦ hr.ne <| by
    have hwt := (hb (sphere_subset_closedBall hw)).1
    rw [← mem_sphere.1 hw, ← (chartAt ℂ z).right_inv hwt, h, dist_self]
  exact (le_green hV hH hz hwz v.property).trans (hm w hw)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The radius of a closed disc around the pole inside the open set. -/
private theorem exists_closedBall_pole (hV : IsOpen V) (hz : z ∈ V) :
    ∃ r > 0, closedBall (chartAt ℂ z z) r ⊆
      (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' V := by
  obtain ⟨r, hr, hr0⟩ := ((eventually_closedBall_chart_subset hV (mem_chart_source ℂ z) hz).and
    self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

/-- In the chart at the pole, `g + log ‖ζ - τ z‖` extends harmonically across the pole. -/
theorem exists_harmonicOnNhd_green_add_log (hV : IsOpen V) (hH : HasFunction V)
    (hz : z ∈ V) : ∃ r > 0, ∃ U : ℂ → ℝ,
      closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' V ∧
      HarmonicOnNhd U (ball (chartAt ℂ z z) r) ∧
      ∀ ζ ∈ ball (chartAt ℂ z z) r, ζ ≠ chartAt ℂ z z →
        U ζ = green V z ((chartAt ℂ z).symm ζ) + Real.log ‖ζ - chartAt ℂ z z‖ := by
  obtain ⟨r, hr, hb⟩ := exists_closedBall_pole hV hz
  set τ := chartAt ℂ z with hτ
  set a := τ z with ha
  have hbt : closedBall a r ⊆ τ.target := hb.trans inter_subset_left
  have hpt : ∀ ζ ∈ closedBall a r, ζ ≠ a → τ.symm ζ ∈ V \ {z} := fun ζ hζ hζa ↦
    ⟨(hb hζ).2, fun h ↦ hζa (by rw [← τ.right_inv (hbt hζ), mem_singleton_iff.1 h])⟩
  have hg := isHarmonicOn_green hV hH hz
  set u : ℂ → ℝ := fun ζ ↦ green V z (τ.symm ζ) + Real.log ‖ζ - a‖
  have hu : HarmonicOnNhd u (ball a r \ {a}) := fun ζ hζ ↦ by
    have hζc := ball_subset_closedBall hζ.1
    have h1 : HarmonicAt (green V z ∘ τ.symm) ζ :=
      hg τ (chartAt_mem_charts z) ζ ⟨hbt hζc, hpt ζ hζc hζ.2⟩
    exact h1.add ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.2 hζ.2))
  obtain ⟨m, hm⟩ : ∃ m, ∀ w ∈ sphere a r, green V z (τ.symm w) ≤ m := by
    have h1 : ContinuousOn (fun w ↦ green V z (τ.symm w)) (sphere a r) :=
      hg.continuousOn.comp (τ.continuousOn_symm.mono (sphere_subset_closedBall.trans hbt))
        fun w hw ↦ hpt w (sphere_subset_closedBall hw) (ne_of_mem_sphere hw hr.ne')
    obtain ⟨m, hm⟩ := (isCompact_sphere a r).bddAbove_image h1
    exact ⟨m, fun w hw ↦ hm (mem_image_of_mem _ hw)⟩
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) fun ζ ↦ |u ζ| := by
    refine isBoundedUnder_of_eventually_le (a := |Real.log r| + |m + Real.log r|) ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds a hr), self_mem_nhdsWithin] with ζ hζ hζa
    have hζc := ball_subset_closedBall hζ
    have hζt := hbt hζc
    have hs : τ.symm ζ ∈ τ.source := τ.map_target hζt
    have hd : 0 < ‖ζ - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hζa)
    have h1 := log_div_le_green hV hH hz (chartAt_mem_charts z) (mem_chart_source ℂ z) hr hb
      hs (hpt ζ hζc hζa).2
    have h2 := green_le_add_log_div hV hH hz hr hb hm
      (mem_image_of_mem _ hζ) (hpt ζ hζc hζa).2
    simp only [← hτ, ← ha, τ.right_inv hζt, Real.log_div hr.ne' hd.ne'] at h1 h2
    rw [abs_le]
    constructor <;> simp only [u] <;>
      linarith [neg_abs_le (Real.log r), le_abs_self (m + Real.log r),
        abs_nonneg (Real.log r), abs_nonneg (m + Real.log r)]
  have h := harmonicOnNhd_update_limUnder_of_isBoundedUnder (by simp) (ball_mem_nhds a hr) hu hbd
  exact ⟨r, hr, _, hb, h, fun ζ _ hζa ↦ Function.update_of_ne hζa _ _⟩

/-- The singularity of the Green function is that of `-log ‖k‖`, for a local coordinate `k` which
is holomorphic on `V` and vanishes only at the pole. -/
theorem exists_harmonic_green_add_log (hV : IsOpen V) (hH : HasFunction V) (hz : z ∈ V) {k : X → ℂ}
    (hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k V)
    (hkz : k z = 0) (hk' : deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0)
    (hk0 : ∀ w ∈ V, w ≠ z → k w ≠ 0) :
    ∃ u, IsHarmonicOn u V ∧ ∀ w ∈ V, w ≠ z → u w = green V z w + Real.log ‖k w‖ := by
  classical
  obtain ⟨r, hr, U, hb, hU, hUeq⟩ := exists_harmonicOnNhd_green_add_log hV hH hz
  set τ := chartAt ℂ z with hτ
  set a := τ z with ha
  have hτz : z ∈ τ.source := mem_chart_source ℂ z
  have hbt : closedBall a r ⊆ τ.target := hb.trans inter_subset_left
  have hbo : ball a r ⊆ τ.target := ball_subset_closedBall.trans hbt
  set k₁ : ℂ → ℂ := dslope (k ∘ τ.symm) a with hk₁def
  have hkd : DifferentiableOn ℂ (k ∘ τ.symm) (ball a r) := fun ζ hζ ↦
    (differentiableAt_comp_symm (chartAt_mem_charts z) hV hk (hbo hζ)
      (hb (ball_subset_closedBall hζ)).2).differentiableWithinAt
  have hk₁ : AnalyticAt ℂ k₁ a :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds a hr)).2 hkd).analyticAt (ball_mem_nhds a hr)
  have hk₁a : k₁ a ≠ 0 := by rwa [hk₁def, dslope_same]
  set u : X → ℝ := fun x ↦
    if x = z then U a + Real.log ‖k₁ a‖ else green V z x + Real.log ‖k x‖ with hudef
  refine ⟨u, isHarmonicOn_of_exists_chart fun x hx ↦ ?_, fun w _ hw ↦ ite_eq_right hw⟩
  rcases eq_or_ne x z with rfl | hxz
  swap
  · set e := chartAt ℂ x
    refine ⟨e, chartAt_mem_charts x, mem_chart_source ℂ x, ?_⟩
    have hW : IsOpen (V \ {z}) := hV.sdiff isClosed_singleton
    have h1 := (isHarmonicOn_green hV hH hz).harmonicAt (chartAt_mem_charts x)
      (mem_chart_source ℂ x) ⟨hx, hxz⟩
    have h2 := (isHarmonicOn_log_norm hW (hk.mono sdiff_subset)
      fun y hy ↦ hk0 y hy.1 hy.2).harmonicAt (chartAt_mem_charts x) (mem_chart_source ℂ x)
      ⟨hx, hxz⟩
    refine (harmonicAt_congr_nhds ?_).1 (h1.add h2)
    have h3 : ∀ᶠ w in 𝓝 (e x), e.symm w ≠ z := by
      have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (mem_chart_target ℂ x)
      refine hc.eventually_ne ?_
      rwa [e.left_inv (mem_chart_source ℂ x)]
    filter_upwards [h3] with w hw
    exact (ite_eq_right hw).symm
  refine ⟨τ, chartAt_mem_charts x, hτz, ?_⟩
  have h1 : HarmonicAt (fun w ↦ U w + Real.log ‖k₁ w‖) a :=
    (hU a (mem_ball_self hr)).add (hk₁.harmonicAt_log_norm hk₁a)
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [ball_mem_nhds a hr, hk₁.continuousAt.eventually_ne hk₁a] with w hw hw1
  have hwt := hbo hw
  rcases eq_or_ne w a with rfl | hwa
  · have : τ.symm a = x := τ.left_inv hτz
    simp only [Function.comp_apply, this, u, ite_eq_left]
  have hwz : τ.symm w ≠ x := fun h ↦ hwa (by rw [← τ.right_inv hwt, h])
  have hkw : (k ∘ τ.symm) w = (w - a) * k₁ w := by
    have h := sub_smul_dslope (k ∘ τ.symm) a w
    rw [smul_eq_mul] at h
    rw [hk₁def, h, Function.comp_apply (x := a), τ.left_inv hτz, hkz, sub_zero]
  rw [Function.comp_apply] at hkw
  simp only [Function.comp_apply, u, ite_eq_right hwz]
  rw [hUeq w hw hwa, hkw, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hwa)) (norm_ne_zero_iff.2 hw1), add_assoc]

/-- The Green function of a connected open set is positive. -/
theorem green_pos (hV : IsOpen V) (hc : IsPreconnected V) (hH : HasFunction V) (hz : z ∈ V) {w : X}
    (hw : w ∈ V) (hwz : w ≠ z) :
    0 < green V z w := by
  have hg := isHarmonicOn_green hV hH hz
  have hW : IsOpen (V \ {z}) := hV.sdiff isClosed_singleton
  set Z : Set X := {x | x ∈ V \ {z} ∧ green V z x = 0} with hZdef
  have hZ : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    set e := chartAt ℂ x
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨r, hb, hr⟩ := ((eventually_closedBall_chart_subset hW hxs hx.1).and
      self_mem_nhdsWithin).exists
    have hr0 : 0 < r := hr
    have hbo : ball (e x) r ⊆ e.target ∩ e.symm ⁻¹' (V \ {z}) :=
      ball_subset_closedBall.trans hb
    have h1 : HarmonicOnNhd (fun ζ ↦ -green V z (e.symm ζ)) (ball (e x) r) := fun ζ hζ ↦
      (hg e (chartAt_mem_charts x) ζ (hbo hζ)).neg
    have h2 : IsMaxOn (fun ζ ↦ -green V z (e.symm ζ)) (ball (e x) r) (e x) := fun ζ _ ↦ by
      change -green V z (e.symm ζ) ≤ -green V z (e.symm (e x))
      rw [e.left_inv hxs, hx.2, neg_zero, neg_nonpos]
      exact green_nonneg hV hH hz _
    have h3 := eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball (mem_ball_self hr0)
      (convex_ball _ _).isPreconnected h1 h2
    filter_upwards [e.open_source.mem_nhds hxs,
      (e.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds _ hr0)] with y hys hy
    have h4 := h3 hy
    simp only [Function.const_apply, e.left_inv hys, e.left_inv hxs, hx.2, neg_zero,
      neg_eq_zero] at h4
    refine ⟨?_, h4⟩
    have := (hbo hy).2
    rwa [mem_preimage, e.left_inv hys] at this
  -- a disc around the pole on which the Green function is positive away from the pole
  obtain ⟨r, hr, hb⟩ := exists_closedBall_pole hV hz
  set τ := chartAt ℂ z with hτ
  have hτz : z ∈ τ.source := mem_chart_source ℂ z
  set D : Set X := V ∩ (τ.source ∩ τ ⁻¹' ball (τ z) r) with hDdef
  have hD : IsOpen D := hV.inter (τ.isOpen_inter_preimage isOpen_ball)
  have hzD : z ∈ D := ⟨hz, hτz, mem_ball_self hr⟩
  set P : Set X := (V \ {z}) ∩ green V z ⁻¹' Ioi 0 with hPdef
  have hP : IsOpen P := hg.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hDZ : ∀ x ∈ D, x ≠ z → 0 < green V z x := fun x hx hxz ↦ by
    refine lt_of_lt_of_le ?_ (log_div_le_green hV hH hz (chartAt_mem_charts z) hτz hr hb hx.2.1
      hxz)
    have hd : 0 < ‖τ x - τ z‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxz (τ.injOn hx.2.1 hτz h))
    exact Real.log_pos ((one_lt_div hd).2 (mem_ball_iff_norm.1 hx.2.2))
  refine (green_nonneg hV hH hz w).lt_of_ne' fun h0 ↦ ?_
  have hcover : V ⊆ Z ∪ (D ∪ P) := fun x hx ↦ by
    rcases eq_or_ne x z with rfl | hxz
    · exact Or.inr (Or.inl hzD)
    rcases (green_nonneg hV hH hz x).eq_or_lt with h | h
    · exact Or.inl ⟨⟨hx, hxz⟩, h.symm⟩
    · exact Or.inr (Or.inr ⟨⟨hx, hxz⟩, h⟩)
  obtain ⟨x, -, hxZ, hx⟩ := hc Z (D ∪ P) hZ (hD.union hP) hcover
    ⟨w, hw, ⟨hw, hwz⟩, h0⟩ ⟨z, hz, Or.inl hzD⟩
  rcases hx with hx | hx
  · exact (hDZ x hx hxZ.1.2).ne' hxZ.2
  · exact (show 0 < green V z x from hx.2).ne' hxZ.2

/-- The pseudo-hyperbolic expression with a pole in the unit disc is positive away from the
pole, on the closed disc. -/
private theorem pseudoHyperbolicExpr_pos {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (h : w ≠ a) :
    0 < pseudoHyperbolicExpr w a :=
  (pseudoHyperbolicExpr_nonneg w a).lt_of_ne' fun h0 ↦
    h ((pseudoHyperbolicExpr_eq_zero_iff_of_norm_le_one_of_norm_lt_one hw ha).1 h0)

/-- The pseudo-hyperbolic expression with a pole in the unit disc is continuous on the closed
disc. -/
private theorem continuousAt_pseudoHyperbolicExpr {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ContinuousAt (fun w ↦ pseudoHyperbolicExpr w a) w := by
  simp only [pseudoHyperbolicExpr_eq_norm_div_norm]
  exact (continuousAt_id.sub continuousAt_const).norm.div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).norm
    (norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw ha).ne'

/-- A pseudo-hyperbolic disc is open. -/
private theorem isOpen_pseudoDisc {a : ℂ} (ha : ‖a‖ < 1) (T : ℝ) :
    IsOpen {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} :=
  isOpen_iff_mem_nhds.2 fun _ hw ↦ Filter.Eventually.and
    (continuous_norm.continuousAt.eventually_lt continuousAt_const hw.1)
    ((continuousAt_pseudoHyperbolicExpr ha hw.1.le).eventually_lt continuousAt_const hw.2)

/-- `log (T / ρ)` as a combination of logarithms of norms of holomorphic functions. -/
private theorem log_div_pseudoHyperbolicExpr {a w : ℂ} (ha : ‖a‖ < 1) {T : ℝ} (hT : 0 < T)
    (hw : ‖w‖ ≤ 1) (h : w ≠ a) : Real.log (T / pseudoHyperbolicExpr w a)
      = Real.log T + Real.log ‖1 - conj a * w‖ - Real.log ‖w - a‖ := by
  rw [Real.log_div hT.ne' (pseudoHyperbolicExpr_pos ha hw h).ne',
    pseudoHyperbolicExpr_eq_norm_div_norm,
    Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
      (norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw ha).ne']
  ring

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- `log (T / ρ)` is harmonic on a pseudo-hyperbolic disc in a chart, away from the pole. -/
private theorem isHarmonicOn_log_div_pseudoHyperbolicExpr {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) {a : ℂ} (ha : ‖a‖ < 1) {T : ℝ} (hT : 0 < T)
    (hsub : {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} ⊆ e.target) :
    IsHarmonicOn (fun x ↦ Real.log (T / pseudoHyperbolicExpr (e x) a))
      (e.symm '' {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} \ {e.symm a}) := by
  refine isHarmonicOn_of_exists_chart fun x hx ↦ ?_
  have hx' := (mem_chart_symm_image hsub).1 hx.1
  have hwa : e x ≠ a := fun h ↦ hx.2 (by rw [mem_singleton_iff, ← h, e.left_inv hx'.1])
  refine ⟨e, he, hx'.1, ?_⟩
  have h1 : HarmonicAt (fun w ↦ Real.log T + Real.log ‖1 - conj a * w‖ - Real.log ‖w - a‖)
      (e x) := by
    refine ((harmonicAt_const (Real.log T)).add ?_).sub
      ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hwa))
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm
      (norm_pos_iff.1 (norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hx'.2.1.le ha))
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [((isOpen_pseudoDisc ha T).eventually_mem hx'.2).and (eventually_ne_nhds hwa)]
    with w hw
  simp only [Function.comp_apply]
  rw [e.right_inv (hsub hw.1), log_div_pseudoHyperbolicExpr ha hT hw.1.1.le hw.2]

/-- The closed pseudo-hyperbolic disc of radius `T' < T` is a compact subset of the open disc of
radius `T ≤ 1`. -/
private theorem exists_isCompact_pseudoDisc {a : ℂ} (ha : ‖a‖ < 1) {T T' : ℝ} (hT' : T' < T)
    (hT : T ≤ 1) : ∃ S : Set ℂ, IsCompact S ∧ S ⊆ {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} ∧
      ∀ u : ℂ, ‖u‖ < 1 → pseudoHyperbolicExpr u a ≤ T' → u ∈ S := by
  have hden0 : ∀ u : ℂ, ‖u‖ ≤ 1 → 0 < ‖1 - conj a * u‖ := fun u hu ↦
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hu ha
  have hρ : ∀ u : ℂ, ‖u‖ ≤ 1 →
      (pseudoHyperbolicExpr u a ≤ T' ↔ ‖u - a‖ ≤ T' * ‖1 - conj a * u‖) := fun u hu ↦ by
    rw [pseudoHyperbolicExpr_eq_norm_div_norm, div_le_iff₀ (hden0 u hu)]
  refine ⟨closedBall 0 1 ∩ {w | ‖w - a‖ ≤ T' * ‖1 - conj a * w‖},
    (isCompact_closedBall 0 1).inter_right (isClosed_le (by fun_prop) (by fun_prop)),
    fun u hu ↦ ?_, fun u hu h ↦ ⟨mem_closedBall_zero_iff.2 hu.le, (hρ u hu.le).1 h⟩⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu.1
  refine ⟨hu1.lt_of_ne fun h ↦ ?_, ((hρ u hu1).2 hu.2).trans_lt hT'⟩
  have h3 : ‖u - a‖ = ‖1 - conj a * u‖ := by
    have h4 : u * conj u = 1 := by rw [Complex.mul_conj', h]; simp
    have h5 : u - a = u * conj (1 - conj a * u) := by
      rw [map_sub, map_one, map_mul, Complex.conj_conj]
      linear_combination a * h4
    rw [h5, norm_mul, Complex.norm_conj, h, one_mul]
  have h6 : ‖u - a‖ ≤ T' * ‖1 - conj a * u‖ := hu.2
  rw [h3] at h6
  exact absurd h6 (not_le.2 (mul_lt_of_lt_one_left (hden0 u hu1) (hT'.trans_le hT)))

omit [PreconnectedSpace X] in
/-- The function `max (log (T' / ρ)) 0`, for `T' < T`, belongs to the Perron family of the
pseudo-hyperbolic disc of radius `T` in a chart. -/
private theorem logDisc_mem_perronFamily {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    {a : ℂ} (ha : ‖a‖ < 1) {T T' : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    (hsub : {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} ⊆ e.target)
    (hT'0 : 0 < T') (hT'T : T' < T) :
    ∃ v ∈ perronFamily (e.symm '' {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T}) (e.symm a),
      ∀ x ∈ e.symm '' {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T},
        v x = max (Real.log (T' / pseudoHyperbolicExpr (e x) a)) 0 := by
  classical
  set D : Set ℂ := {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T}
  set V := e.symm '' D
  have hρ := fun w : ℂ ↦ pseudoHyperbolicExpr_eq_norm_div_norm w a
  have hden0 : ∀ w : ℂ, ‖w‖ ≤ 1 → 0 < ‖1 - conj a * w‖ := fun w hw ↦
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw ha
  have hVo : IsOpen V := e.isOpen_image_symm_of_subset_target (isOpen_pseudoDisc ha T) hsub
  have haD : a ∈ D := ⟨ha, by rw [pseudoHyperbolicExpr_self]; exact hT.1⟩
  set z := e.symm a with hzdef
  have hzV : z ∈ V := mem_image_of_mem _ haD
  have hzs : z ∈ e.source := e.map_target (hsub haD)
  have hez : e z = a := e.right_inv (hsub haD)
  have hVs : ∀ x ∈ V, x ∈ e.source ∧ e x ∈ D := fun x hx ↦ (mem_chart_symm_image hsub).1 hx
  have hxa : ∀ x ∈ V \ {z}, e x ≠ a := fun x hx h ↦
    hx.2 (by rw [mem_singleton_iff, hzdef, ← h, e.left_inv (hVs x hx.1).1])
  have hρpos : ∀ x ∈ V \ {z}, 0 < pseudoHyperbolicExpr (e x) a := fun x hx ↦
    pseudoHyperbolicExpr_pos ha (hVs x hx.1).2.1.le (hxa x hx)
  set Φ : X → ℝ := fun x ↦ Real.log (T / pseudoHyperbolicExpr (e x) a)
  have hΦh : IsHarmonicOn Φ (V \ {z}) := isHarmonicOn_log_div_pseudoHyperbolicExpr he ha hT.1 hsub
  have hnear : ∀ᶠ x in 𝓝[≠] z, x ∈ V \ {z} := by
    filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hzV), self_mem_nhdsWithin] with x hx hxz
    exact ⟨hx, hxz⟩
  set v : X → ℝ := fun x ↦
    if x ∈ V then max (Real.log (T' / pseudoHyperbolicExpr (e x) a)) 0 else 0
  obtain ⟨S, hS, hSD, hmemS⟩ := exists_isCompact_pseudoDisc ha hT'T hT.2
  set K := e.symm '' S
  have hK : IsCompact K := hS.image_of_continuousOn (e.continuousOn_symm.mono (hSD.trans hsub))
  obtain ⟨C₂, hC₂⟩ := exists_eventually_log_norm_le he (chartAt_mem_charts z) hzs
    (mem_chart_source ℂ z)
  have hW : IsOpen (V \ {z}) := hVo.sdiff isClosed_singleton
  have hh : IsHarmonicOn (fun x ↦ Φ x + (Real.log T' - Real.log T)) (V \ {z}) :=
    fun e' he' y hy ↦ (hΦh e' he' y hy).add (harmonicAt_const _)
  have h0 : IsSubharmonicOn (fun _ : X ↦ (0 : ℝ)) (V \ {z}) :=
    ⟨continuousOn_const, fun _ _ ↦ .of_forall fun s ↦
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ le_rfl⟩
  refine ⟨v, ⟨(hh.isSubharmonicOn.max h0 hW).congr hW fun x hx ↦ ?_,
    ⟨K, image_mono hSD, hK, fun x hx ↦ ?_⟩,
    max (Real.log T' + Real.log 2 + C₂) 0, ?_⟩, fun x hx ↦ ite_eq_left hx⟩
  · have hρx := (hρpos x hx).ne'
    simp only [v, Φ, ite_eq_left hx.1]
    rw [Real.log_div hT'0.ne' hρx, Real.log_div hT.1.ne' hρx]
    ring_nf
  · by_cases hxV : x ∈ V
    swap
    · exact ite_eq_right hxV
    have hx' := (hVs x hxV).2
    simp only [v, ite_eq_left hxV]
    have h1 : T' < pseudoHyperbolicExpr (e x) a := not_le.1 fun h ↦ hx
      ⟨e x, hmemS _ hx'.1 h, e.left_inv (hVs x hxV).1⟩
    have h2 := hT'0.trans h1
    exact max_eq_right (Real.log_nonpos (div_nonneg hT'0.le h2.le) ((div_le_one h2).2 h1.le))
  · filter_upwards [hC₂, hnear,
      (tendsto_log_norm_chart z).eventually (eventually_le_atBot 0)] with x hx hxV hL
    have hw := (hVs x hxV.1).2
    have hxa' := hxa x hxV
    rw [hez] at hx
    simp only [v, ite_eq_left hxV.1]
    rcases le_total (Real.log (T' / pseudoHyperbolicExpr (e x) a)) 0 with h | h
    · rw [max_eq_right h, zero_add]
      exact hL.trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have h1 : ‖e x - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxa')
    have h2 := hden0 (e x) hw.1.le
    have h3 : ‖1 - conj a * e x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_conj]
      linarith [mul_le_of_le_one_right (norm_nonneg a) hw.1.le]
    have h4 := Real.log_le_log h2 h3
    rw [max_eq_left h, hρ, Real.log_div hT'0.ne' (div_ne_zero h1 h2.ne'),
      Real.log_div h1 h2.ne']
    linarith

/-- Hyperbolic discs of the unit disc, in a collar or in any chart. -/
theorem green_chart_disc {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {a : ℂ} {T : ℝ}
    (ha : ‖a‖ < 1) (hT : T ∈ Ioc (0 : ℝ) 1)
    (hsub : {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} ⊆ e.target)
    {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hζT : pseudoHyperbolicExpr ζ a < T) (hζa : ζ ≠ a) :
    green (e.symm '' {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T}) (e.symm a) (e.symm ζ)
      = Real.log (T / pseudoHyperbolicExpr ζ a) := by
  set D : Set ℂ := {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T}
  set V := e.symm '' D
  have hρ : ∀ w : ℂ, pseudoHyperbolicExpr w a = ‖w - a‖ / ‖1 - conj a * w‖ := fun w ↦
    pseudoHyperbolicExpr_eq_norm_div_norm w a
  have hρpos : ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ a → 0 < pseudoHyperbolicExpr w a := fun w hw h ↦
    pseudoHyperbolicExpr_pos ha hw h
  have hVo : IsOpen V := e.isOpen_image_symm_of_subset_target (isOpen_pseudoDisc ha T) hsub
  have haD : a ∈ D := ⟨ha, by rw [hρ, sub_self, norm_zero, zero_div]; exact hT.1⟩
  set z := e.symm a with hzdef
  have hzV : z ∈ V := mem_image_of_mem _ haD
  have hzs : z ∈ e.source := e.map_target (hsub haD)
  have hez : e z = a := e.right_inv (hsub haD)
  have hVs : ∀ x ∈ V, x ∈ e.source ∧ e x ∈ D := fun x hx ↦ (mem_chart_symm_image hsub).1 hx
  have hxa : ∀ x ∈ V \ {z}, e x ≠ a := fun x hx h ↦
    hx.2 (by rw [mem_singleton_iff, hzdef, ← h, e.left_inv (hVs x hx.1).1])
  -- the harmonic function `log (T / ρ)`
  set Φ : X → ℝ := fun x ↦ Real.log (T / pseudoHyperbolicExpr (e x) a)
  have hΦh : IsHarmonicOn Φ (V \ {z}) := isHarmonicOn_log_div_pseudoHyperbolicExpr he ha hT.1 hsub
  have hΦ0 : ∀ x ∈ V \ {z}, 0 ≤ Φ x := fun x hx ↦ by
    have hw := (hVs x hx.1).2
    exact Real.log_nonneg ((one_le_div (hρpos _ hw.1.le (hxa x hx))).2 hw.2.le)
  have hnear : ∀ᶠ x in 𝓝[≠] z, x ∈ V \ {z} := by
    filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hzV), self_mem_nhdsWithin] with x hx hxz
    exact ⟨hx, hxz⟩
  obtain ⟨C₁, hC₁⟩ := exists_eventually_log_norm_le (chartAt_mem_charts z) he
    (mem_chart_source ℂ z) hzs
  have hc : ∀ᶠ x in 𝓝[≠] z, Real.log T + Real.log (1 - ‖a‖) - C₁
      ≤ Φ x + Real.log ‖chartAt ℂ z x - chartAt ℂ z z‖ := by
    filter_upwards [hC₁, hnear] with x hx hxV
    have hw := (hVs x hxV.1).2
    rw [hez] at hx
    have h2 : 1 - ‖a‖ ≤ ‖1 - conj a * e x‖ := by
      have h3 : ‖conj a * e x‖ ≤ ‖a‖ := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg _) hw.1.le
      have h4 := norm_sub_norm_le (1 : ℂ) (conj a * e x)
      rw [norm_one] at h4
      linarith
    have h1 := Real.log_le_log (by linarith) h2
    simp only [Φ, log_div_pseudoHyperbolicExpr ha hT.1 hw.1.le (hxa x hxV)]
    linarith
  set w := e.symm ζ
  have hζD : ζ ∈ D := ⟨hζ, hζT⟩
  have hew : e w = ζ := e.right_inv (hsub hζD)
  have hwz : w ≠ z := fun h ↦ hζa (by rw [← hew, ← hez, h])
  have hwV : w ∈ V \ {z} := ⟨mem_image_of_mem _ hζD, hwz⟩
  have hΦw : Φ w = Real.log (T / pseudoHyperbolicExpr ζ a) := by simp only [Φ, hew]
  refine le_antisymm (hΦw ▸ green_le_of hVo hΦh hΦ0 hc w hwV) ?_
  have hρζ : 0 < pseudoHyperbolicExpr ζ a := hρpos ζ hζ.le hζa
  -- the members `max (log (T' / ρ)) 0`, for `T' < T`
  have hmem : ∀ T' ∈ Ioo (pseudoHyperbolicExpr ζ a) T,
      Real.log (T' / pseudoHyperbolicExpr ζ a) ≤ green V z w := by
    intro T' hT'
    obtain ⟨v, hv, hform⟩ := logDisc_mem_perronFamily he ha hT hsub (hρζ.trans hT'.1) hT'.2
    have h := le_ciSup (f := fun v : perronFamily V z ↦ v.val w)
      ⟨Φ w, forall_mem_range.2 fun v ↦
        le_of_mem_perronFamily hVo hΦh hΦ0 hc v.property hwV⟩ ⟨v, hv⟩
    refine le_trans ?_ h
    change _ ≤ v w
    rw [hform w hwV.1, hew]
    exact le_max_left _ _
  have hlim : Tendsto (fun T' ↦ Real.log (T' / pseudoHyperbolicExpr ζ a)) (𝓝[<] T)
      (𝓝 (Real.log (T / pseudoHyperbolicExpr ζ a))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuousAt_id.div_const _).log (div_pos hT.1 hρζ).ne'
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hζT] with T' hT'
  exact hmem T' hT'

end FRS
