/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric.Basic
public import TauCeti.Topology.Frontier

/-!
# Local behaviour of the Kobayashi distance and density (blueprint M03, 6-9, 13)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Local
variable [IsManifold 𝓘(ℂ) 1 X] {V : Set X} {p : X}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The density is upper semicontinuous. -/
theorem isOpen_hypDensity_lt {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    (c : ℝ≥0∞) : IsOpen {x ∈ e.source | hypDensity V e x < c} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hlt⟩
  simp only [hypDensity, iInf_lt_iff] at hlt
  obtain ⟨f, hf, rfl, hlt⟩ := hlt
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set h := e ∘ f with hh
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 ∧ f w ∈ e.source :=
    Eventually.and (isOpen_ball.mem_nhds h00)
      ((hf.continuousAt h00).eventually_mem (e.open_source.mem_nhds hx))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hd : DifferentiableOn ℂ h (ball 0 r) := fun w hw ↦
    (hf.differentiableAt_chart he (hball w hw).1 (hball w hw).2).differentiableWithinAt
  have han : AnalyticAt ℂ h 0 := hd.analyticAt (isOpen_ball.mem_nhds h0r)
  -- the derivative at the centre is not zero, since the density is finite
  have hne : deriv h 0 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, ENNReal.ofReal_zero, ENNReal.div_zero two_ne_zero] at hlt
    exact not_top_lt hlt
  have hcont : ContinuousAt
      (fun a : ℂ ↦ (2 : ℝ≥0∞) / ENNReal.ofReal (‖deriv h a‖ * (1 - ‖a‖ ^ 2))) 0 := by
    have h1 : ContinuousAt (fun a : ℂ ↦ ENNReal.ofReal (‖deriv h a‖ * (1 - ‖a‖ ^ 2))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp <|
        han.deriv.continuousAt.norm.mul (by fun_prop)
    exact ENNReal.Tendsto.const_div h1 (Or.inr ENNReal.ofNat_ne_top)
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℂ), f a ∈ {x ∈ e.source | hypDensity V e x < c} := by
    have hlt' : ∀ᶠ a in 𝓝 (0 : ℂ),
        (2 : ℝ≥0∞) / ENNReal.ofReal (‖deriv h a‖ * (1 - ‖a‖ ^ 2)) < c :=
      hcont.eventually_lt_const (by simpa using hlt)
    filter_upwards [hlt', isOpen_ball.mem_nhds h0r] with a ha har
    have ha1 := (hball a har).1
    have han1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha1
    refine ⟨(hball a har).2, lt_of_le_of_lt ?_ ha⟩
    set m : ℂ → ℂ := fun w ↦ discInvolution a (-w) with hm
    have hneg : MapsTo (fun w : ℂ ↦ -w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
      simpa using hw
    have hdisc : IsDisc V (f ∘ m) :=
      hf.comp ((differentiableOn_discInvolution han1).comp (by fun_prop) hneg)
        ((mapsTo_discInvolution han1).comp hneg)
    have hm0 : m 0 = a := by simp [hm]
    have hdφ : DifferentiableAt ℂ (discInvolution a) 0 :=
      (differentiableOn_discInvolution han1).differentiableAt (isOpen_ball.mem_nhds h00)
    have hmd : HasDerivAt m (deriv (discInvolution a) 0 * -1) 0 := by
      have h1 := hdφ.hasDerivAt
      rw [← neg_zero] at h1
      have h2 := h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
      rwa [neg_zero] at h2
    have hhd : HasDerivAt h (deriv h a) (m 0) := by
      rw [hm0]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds har)).hasDerivAt
    have hderiv : ‖deriv (e ∘ (f ∘ m)) 0‖ = ‖deriv h a‖ * (1 - ‖a‖ ^ 2) := by
      rw [← Function.comp_assoc, ← hh, (hhd.comp 0 hmd).deriv, norm_mul, norm_mul, norm_neg,
        norm_one, mul_one, norm_deriv_discInvolution han1 (by simp)]
      simp
    rw [← hderiv]
    exact iInf_le_of_le (f ∘ m) <| iInf₂_le_of_le hdisc (by simp [hm0]) le_rfl
  have hmap : map f (𝓝 0) = 𝓝 (f 0) := by
    have heq : e.symm ∘ h =ᶠ[𝓝 0] f := by
      filter_upwards [hev] with w hw
      simp [hh, e.left_inv hw.2]
    rw [← map_congr heq, ← map_map, han.hasStrictDerivAt.map_nhds_eq hne]
    exact e.symm.map_nhds_eq (e.map_source hx) |>.trans (by simp [e.left_inv hx])
  rw [← hmap]
  exact hsmall

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The density is a measurable function in each chart. -/
theorem measurable_hypDensity {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) :
    Measurable (e.target.indicator fun ζ ↦ hypDensity V e (e.symm ζ)) := by
  refine measurable_of_Iio fun c ↦ ?_
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have heq : (e.target.indicator fun ζ ↦ hypDensity V e (e.symm ζ)) ⁻¹' Iio c
      = e.targetᶜ ∪ (e.target ∩ e.symm ⁻¹' {x ∈ e.source | hypDensity V e x < c}) := by
    ext ζ
    by_cases hζ : ζ ∈ e.target
    · simp [hζ, e.map_target hζ]
    · simp [hζ, hc]
  rw [heq]
  exact e.open_target.measurableSet.compl.union
    (e.isOpen_inter_preimage_symm (isOpen_hypDensity_lt he c)).measurableSet

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Discs which start near `p` stay near `p` on a fixed smaller disc. -/
theorem exists_mapsTo_of_isDisc [T2Space X]
    (hH : HasFunction (closure V)) (hp : p ∈ closure V) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, ∃ σ ∈ Ioo (0 : ℝ) 1, ∀ f, IsDisc V f → f 0 ∈ U → MapsTo f (ball 0 σ) N := by
  obtain ⟨H, W, M₀, hWo, hVW, hHd, hHM, hHc⟩ := hH
  set M := max M₀ 1
  have _ : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hHM' : ∀ x ∈ closure V, ‖H x‖ ≤ M := fun x hx ↦ (hHM x hx).trans (le_max_left _ _)
  have hpW : p ∈ W := hVW hp
  have hHcont : ContinuousOn H W := hHd.continuousOn
  have hO : ∀ᶠ y in 𝓝 p, y ∈ N ∧ y ∈ W ∧ (y ≠ p → H y ≠ H p) := by
    refine Eventually.and hN (Eventually.and (hWo.mem_nhds hpW) ?_)
    exact eventually_nhdsWithin_iff.1 (hHc p hpW (H p))
  set e := chartAt ℂ p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨ρ₀, hρ₀, hρ⟩ := exists_ball_chart e hpe hO
  set ρ := ρ₀ / 2
  have hρ0 : 0 < ρ := half_pos hρ₀
  have hcb : ∀ ζ ∈ closedBall (e p) ρ, ζ ∈ e.target ∧
      e.symm ζ ∈ {y | y ∈ N ∧ y ∈ W ∧ (y ≠ p → H y ≠ H p)} := fun ζ hζ ↦
    hρ ζ (closedBall_subset_ball (half_lt_self hρ₀) hζ)
  have hcont : ContinuousOn e.symm (closedBall (e p) ρ) :=
    e.continuousOn_symm.mono fun ζ hζ ↦ (hcb ζ hζ).1
  set B := e.symm '' closedBall (e p) ρ
  set S := e.symm '' sphere (e p) ρ
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image_of_continuousOn hcont).isClosed
  have hSc : IsCompact S :=
    (isCompact_sphere _ _).image_of_continuousOn (hcont.mono sphere_subset_closedBall)
  have hSB : S ⊆ B := image_mono sphere_subset_closedBall
  have hBO : B ⊆ {y | y ∈ N ∧ y ∈ W ∧ (y ≠ p → H y ≠ H p)} := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (hcb ζ hζ).2
  have hHS : ContinuousOn (fun y ↦ ‖H y - H p‖) S :=
    ((hHcont.mono fun y hy ↦ (hBO (hSB hy)).2.1).sub continuousOn_const).norm
  obtain ⟨y₀, hy₀, hmin⟩ := hSc.exists_isMinOn
    ((NormedSpace.sphere_nonempty.2 hρ0.le).image _) hHS
  set c := ‖H y₀ - H p‖
  have hc0 : 0 < c := by
    refine norm_pos_iff.2 (sub_ne_zero.2 ((hBO (hSB hy₀)).2.2 fun h ↦ ?_))
    obtain ⟨ζ, hζ, hζy⟩ := hy₀
    have hζt := (hcb ζ (sphere_subset_closedBall hζ)).1
    have : ζ = e p := by rw [← h, ← hζy, e.right_inv hζt]
    rw [this, mem_sphere, dist_self] at hζ
    exact hρ0.ne hζ
  set O := e.source ∩ e ⁻¹' ball (e p) ρ
  have hOo : IsOpen O := e.isOpen_inter_preimage isOpen_ball
  have hOB : O ⊆ B := fun x hx ↦ ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  set U := O ∩ (fun x ↦ H x - H p) ⁻¹' ball 0 (c / 2)
  have hUo : IsOpen U :=
    ((hHcont.mono fun x hx ↦ (hBO (hOB hx)).2.1).sub continuousOn_const).isOpen_inter_preimage
      hOo isOpen_ball
  have hpU : p ∈ U := ⟨⟨hpe, mem_ball_self hρ0⟩, by simpa using half_pos hc0⟩
  set σ := min (1 / 2) (c / (4 * M))
  have hσ0 : 0 < σ := lt_min one_half_pos (div_pos hc0 (by positivity))
  have hσ1 : σ < 1 := (min_le_left _ _).trans_lt one_half_lt_one
  refine ⟨U, hUo.mem_nhds hpU, σ, ⟨hσ0, hσ1⟩, fun f hf hf0 ↦ ?_⟩
  have hsub : ball (0 : ℂ) σ ⊆ ball 0 1 := ball_subset_ball hσ1.le
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) σ := mem_ball_self hσ0
  have hfW : MapsTo f (ball 0 1) W := fun w hw ↦ hVW (subset_closure (hf.2 hw))
  have hg : DifferentiableOn ℂ (H ∘ f) (ball 0 1) :=
    mdifferentiableOn_iff_differentiableOn.1 (hHd.comp hf.1 hfW)
  have hgM : ∀ w ∈ ball (0 : ℂ) 1, ‖(H ∘ f) w‖ ≤ M := fun w hw ↦
    hHM' _ (subset_closure (hf.2 hw))
  have hnear : ∀ w ∈ ball (0 : ℂ) σ, ‖H (f w) - H p‖ < c := by
    intro w hw
    have hmaps : MapsTo (H ∘ f) (ball 0 1) (closedBall ((H ∘ f) 0) (2 * M)) := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hgM z hz) (hgM 0 (mem_ball_self one_pos)))
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmaps (hsub hw)
    rw [div_one, dist_zero_right, dist_eq_norm] at h1
    have h2 : 2 * M * ‖w‖ < c / 2 := by
      have hw' : ‖w‖ < c / (4 * M) := (mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hw'
      linarith
    have h3 : ‖H (f 0) - H p‖ < c / 2 := mem_ball_zero_iff.1 hf0.2
    have h4 := norm_sub_le_norm_sub_add_norm_sub (H (f w)) (H (f 0)) (H p)
    simp only [Function.comp_apply] at h1
    linarith
  have hTc : IsPreconnected (f '' ball 0 σ) :=
    (convex_ball _ _).isPreconnected.image f (hf.1.continuousOn.mono hsub)
  have hTB : f '' ball 0 σ ⊆ B := by
    by_contra hcon
    obtain ⟨y, hyT, hyB⟩ := not_subset.1 hcon
    obtain ⟨z, hzT, hz⟩ := hTc.inter_frontier_nonempty
      ⟨f 0, mem_image_of_mem f h00, hOB hf0.1⟩ ⟨y, hyT, hyB⟩
    have hzS : z ∈ S := by
      rw [hBc.frontier_eq] at hz
      obtain ⟨⟨ζ, hζ, rfl⟩, hni⟩ := hz
      refine ⟨ζ, ?_, rfl⟩
      rcases (mem_closedBall.1 hζ).lt_or_eq with h | h
      · refine absurd (interior_maximal hOB hOo ⟨?_, ?_⟩) hni
        · exact e.map_target (hcb ζ hζ).1
        · rw [mem_preimage, e.right_inv (hcb ζ hζ).1]
          exact h
      · exact h
    obtain ⟨w, hw, rfl⟩ := hzT
    exact (hmin hzS).not_gt (hnear w hw)
  exact fun w hw ↦ (hBO (hTB (mem_image_of_mem f hw))).1

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- For `0 ≤ t ≤ 1/4` one has `artanh t ≤ 2t`. -/
private theorem artanh_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 4) :
    Real.artanh t ≤ 2 * t := by
  refine (Real.artanh_le_self_div_one_sub_sq h0 (h.trans_lt (by norm_num))).trans ?_
  have h4 : t ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h0 h 2
  rw [div_le_iff₀ (by linarith)]
  nlinarith

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A disc which is affine of ratio `s` in a chart bounds the density at its centre by `2 / s`. -/
private theorem hypDensity_le_two_div {e : OpenPartialHomeomorph X ℂ} {x : X}
    (hx : x ∈ e.source) {s : ℝ} (hs : 0 < s) (hd : IsDisc V fun w ↦ e.symm (e x + s * w)) :
    hypDensity V e x ≤ ENNReal.ofReal (2 / s) := by
  have hf0 : e.symm (e x + s * 0) = x := by simp [e.left_inv hx]
  have hderiv : deriv (e ∘ fun w ↦ e.symm (e x + s * w)) 0 = s := by
    have heq : (e ∘ fun w ↦ e.symm (e x + s * w)) =ᶠ[𝓝 0] fun w ↦ e x + s * w := by
      have hc : ContinuousAt (fun w : ℂ ↦ e x + s * w) 0 := by fun_prop
      have : ∀ᶠ w in 𝓝 (0 : ℂ), e x + s * w ∈ e.target := by
        refine hc.eventually_mem (e.open_target.mem_nhds ?_)
        simpa using e.map_source hx
      filter_upwards [this] with w hw
      exact e.right_inv hw
    rw [heq.deriv_eq, deriv_const_add, deriv_const_mul_id']
  refine iInf_le_of_le _ <| iInf₂_le_of_le hd hf0 ?_
  rw [hderiv, Complex.norm_real, Real.norm_of_nonneg hs.le,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos hs]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Schwarz lemma setting: a disc which maps the disc of radius `σ` into the preimage of a disc
of radius `ρ` of a chart, read in that chart. -/
private theorem differentiableOn_and_mapsTo_chart {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) {a : ℂ} {ρ σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : ℂ → X}
    (hf : IsDisc V f) (hfN : MapsTo f (ball 0 σ) (e.source ∩ e ⁻¹' ball a ρ)) :
    DifferentiableOn ℂ (e ∘ f) (ball 0 σ) ∧
      MapsTo (e ∘ f) (ball 0 σ) (closedBall ((e ∘ f) 0) (2 * ρ)) := by
  have hsub : ball (0 : ℂ) σ ⊆ ball 0 1 := ball_subset_ball hσ1.le
  refine ⟨fun w hw ↦
    (hf.differentiableAt_chart he (hsub hw) (hfN hw).1).differentiableWithinAt, fun w hw ↦ ?_⟩
  have h1 : dist (e (f w)) a < ρ := (hfN hw).2
  have h2 : dist (e (f 0)) a < ρ := (hfN (mem_ball_self hσ0)).2
  rw [mem_closedBall]
  exact (dist_triangle_right _ _ a).trans (by simp only [Function.comp_apply]; linarith)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A point at small distance from a point near the centre `p` of a chart disc is in the chart
disc, and its coordinate is close: this is the Schwarz lemma along a chain of discs. -/
private theorem chart_norm_sub_le_of_hypEDist_lt {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) {ρ σ r : ℝ} (hρ0 : 0 < ρ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hr0 : 0 < r)
    (hrρ : r ≤ ρ / 8) {U₀ : Set X}
    (hmaps : ∀ f, IsDisc V f → f 0 ∈ U₀ → MapsTo f (ball 0 σ) (e.source ∩ e ⁻¹' ball (e p) ρ))
    (hrU : ∀ x ∈ e.source, e x ∈ ball (e p) r → x ∈ U₀)
    (hsmall : ∀ ζ ∈ ball (e p) ρ, ζ ∈ e.target ∧ e.symm ζ ∈ V) {x y : X} (hx : x ∈ e.source)
    (hxr : dist (e x) (e p) < r / 2) {c : ℝ} (hc : hypEDist V x y < ENNReal.ofReal c)
    (hcσ : c ≤ σ) (hcr' : c ≤ σ * r / (2 * ρ)) :
    (y ∈ V ∧ y ∈ e.source) ∧ σ / ρ * ‖e x - e y‖ ≤ c := by
  have ha0 : 0 < σ / ρ := div_pos hσ0 hρ0
  have hschwarz := fun f (hf : IsDisc V f) (hf0 : f 0 ∈ U₀) ↦
    differentiableOn_and_mapsTo_chart he hσ0 hσ1 hf (hmaps f hf hf0)
  obtain ⟨n, z, f, t, h0, hn, hch, hsum⟩ := exists_chain hc
  have hart : ∀ i < n, 0 ≤ 2 * Real.artanh (t i) := fun i hi ↦
    mul_nonneg zero_le_two (Real.artanh_nonneg (hch i hi).2.1.1)
  have hcr : ρ / σ * c ≤ r / 2 := by
    have h1 := hcr'
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ0]
    linarith
  have hind : ∀ i ≤ n, z i ∈ e.source ∧
      ‖e (z i) - e x‖ ≤ ρ / σ * ∑ j ∈ Finset.range i, 2 * Real.artanh (t j) := by
    intro i
    induction i with
    | zero => simp [h0, hx]
    | succ i ih =>
      intro hi
      have hin : i < n := hi
      obtain ⟨hzs, hzd⟩ := ih hin.le
      obtain ⟨hf, ht, hf0, hft⟩ := hch i hin
      have hpart : ∀ k ≤ n, ∑ j ∈ Finset.range k, 2 * Real.artanh (t j) < c := fun k hk ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          fun j hj _ ↦ hart j (Finset.mem_range.1 hj)).trans_lt hsum
      have hzr : ‖e (z i) - e x‖ ≤ r / 2 :=
        hzd.trans ((mul_le_mul_of_nonneg_left (hpart i hin.le).le
          (div_pos hρ0 hσ0).le).trans hcr)
      have hzU : f i 0 ∈ U₀ := by
        refine hf0 ▸ hrU _ hzs (mem_ball.2 ?_)
        rw [← dist_eq_norm] at hzr
        linarith [dist_triangle (e (z i)) (e x) (e p)]
      have htσ : t i < σ := by
        have h1 : 2 * Real.artanh (t i) < c :=
          (Finset.single_le_sum (f := fun j ↦ 2 * Real.artanh (t j))
            (fun j hj ↦ hart j (Finset.mem_range.1 hj))
            (Finset.mem_range.2 hin)).trans_lt hsum
        have h2 := Real.self_le_artanh ht.1 ht.2
        linarith [hart i hin]
      have htB : (t i : ℂ) ∈ ball (0 : ℂ) σ := by
        rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
      obtain ⟨h1, h2⟩ := hschwarz (f i) hf hzU
      have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 h2 htB
      have h4 := (hmaps (f i) hf hzU htB).1
      rw [hft] at h4
      refine ⟨h4, ?_⟩
      simp only [Function.comp_apply, hf0, hft, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg ht.1] at h3
      rw [dist_eq_norm] at h3
      have h5 : 2 * ρ / σ * t i ≤ ρ / σ * (2 * Real.artanh (t i)) := by
        have h6 := mul_le_mul_of_nonneg_left (Real.self_le_artanh ht.1 ht.2)
          (show 0 ≤ 2 * ρ / σ by positivity)
        exact h6.trans_eq (by ring)
      rw [Finset.sum_range_succ, mul_add]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (e (z i)) _).trans (by linarith)
  obtain ⟨hys, hyd⟩ := hind n le_rfl
  rw [hn] at hys hyd
  have hyc : ‖e y - e x‖ ≤ ρ / σ * c :=
    hyd.trans (mul_le_mul_of_nonneg_left hsum.le (div_pos hρ0 hσ0).le)
  refine ⟨⟨?_, hys⟩, ?_⟩
  · have h1 : dist (e y) (e x) ≤ r / 2 := by rw [dist_eq_norm]; exact hyc.trans hcr
    have h2 : e y ∈ ball (e p) ρ := by
      rw [mem_ball]
      linarith [dist_triangle (e y) (e x) (e p)]
    have h3 := (hsmall _ h2).2
    rwa [e.left_inv hys] at h3
  · rw [norm_sub_rev]
    calc σ / ρ * ‖e y - e x‖ ≤ σ / ρ * (ρ / σ * c) := mul_le_mul_of_nonneg_left hyc ha0.le
      _ = c := by field_simp

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Local comparison with a chart, locally uniform. -/
theorem exists_local_comparison [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) (hp : p ∈ V) (hpe : p ∈ e.source) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∩ e.source ∧ ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ x ∈ U, ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A) ∧
      (∀ x ∈ U, ∀ y ∈ U, hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
      ∀ x ∈ U, ∀ y, hypEDist V x y < ENNReal.ofReal δ →
        y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chart e hpe (hV.mem_nhds hp)
  obtain ⟨U₀, hU₀, σ, ⟨hσ0, hσ1⟩, hmaps⟩ := exists_mapsTo_of_isDisc hH (subset_closure hp)
    ((e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpe, mem_ball_self hρ0⟩)
  obtain ⟨ρ', hρ'0, hρ'⟩ := exists_ball_chart e hpe hU₀
  set r := min ρ' (ρ / 8)
  have hr0 : 0 < r := lt_min hρ'0 (by positivity)
  have hrρ : r ≤ ρ / 8 := min_le_right _ _
  have hrU : ∀ x ∈ e.source, e x ∈ ball (e p) r → x ∈ U₀ := fun x hx h ↦ by
    have := (hρ' _ (ball_subset_ball (min_le_left _ _) h)).2
    rwa [e.left_inv hx] at this
  set U := e.source ∩ e ⁻¹' ball (e p) (r / 2)
  have hUp : U ∈ 𝓝 p :=
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpe, mem_ball_self (half_pos hr0)⟩
  have hsmall : ∀ ζ ∈ ball (e p) ρ, ζ ∈ e.target ∧ e.symm ζ ∈ V := hρ
  have hUρ : ∀ x ∈ U, dist (e x) (e p) < ρ / 16 := fun x hx ↦ by
    have : dist (e x) (e p) < r / 2 := hx.2
    linarith
  have hUV : ∀ x ∈ U, x ∈ V := fun x hx ↦ by
    have := (hsmall (e x) (by rw [mem_ball]; linarith [hUρ x hx])).2
    rwa [e.left_inv hx.1] at this
  -- the disc of radius `ρ / 2` around `e x`
  have hdisc : ∀ x ∈ U, IsDisc V fun w ↦ e.symm (e x + (ρ / 2 : ℝ) * w) := by
    intro x hx
    refine isDisc_chart he (half_pos hρ0) fun ζ hζ ↦ hsmall ζ ?_
    rw [mem_ball] at hζ ⊢
    linarith [hUρ x hx, dist_triangle ζ (e x) (e p)]
  have hρc : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hρ0).ne'
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- Schwarz lemma for a disc starting in `U₀`
  have hschwarz := fun f (hf : IsDisc V f) (hf0 : f 0 ∈ U₀) ↦
    differentiableOn_and_mapsTo_chart he hσ0 hσ1 hf (hmaps f hf hf0)
  have ha0 : 0 < σ / ρ := div_pos hσ0 hρ0
  refine ⟨U, hUp, fun x hx ↦ ⟨hUV x hx, hx.1⟩, σ / ρ, ha0, 8 / ρ, by positivity,
    min σ (σ * r / (2 * ρ)), lt_min hσ0 (by positivity), fun x hx ↦ ⟨?_, ?_⟩,
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · -- lower bound of the density
    refine le_iInf fun f ↦ le_iInf₂ fun hf hf0 ↦ ?_
    have hxU₀ : f 0 ∈ U₀ :=
      hf0 ▸ hrU x hx.1 (mem_ball.2 (lt_trans hx.2 (half_lt_self hr0)))
    obtain ⟨h1, h2⟩ := hschwarz f hf hxU₀
    have h3 := Complex.norm_deriv_le_div_of_mapsTo_ball h1 h2 hσ0
    have h4 : ENNReal.ofReal (σ / ρ) = 2 / ENNReal.ofReal (2 * ρ / σ) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
    rw [h4]
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal h3) 2
  · -- upper bound of the density
    refine (hypDensity_le_two_div hx.1 (half_pos hρ0) (hdisc x hx)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_div_eq_mul_div]
    gcongr
    norm_num
  · -- upper bound of the distance
    set s := ‖e x - e y‖ with hs
    have hsr : s < r := by
      have h1 : dist (e x) (e p) < r / 2 := hx.2
      have h2 : dist (e y) (e p) < r / 2 := hy.2
      have h3 := dist_triangle_right (e x) (e y) (e p)
      rw [hs, ← dist_eq_norm]
      linarith
    set b : ℂ := (e y - e x) / (ρ / 2 : ℝ) with hb
    have hbn : ‖b‖ = 2 * s / ρ := by
      rw [hb, norm_div, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ0).le, norm_sub_rev,
        ← hs]
      field_simp
    have hb4 : ‖b‖ ≤ 1 / 4 := by
      rw [hbn, div_le_iff₀ hρ0]
      linarith
    have hbB : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hb4.trans_lt (by norm_num))
    have h1 := hypEDist_le_of_isDisc (hdisc x hx) h00 hbB
    have h2 : e.symm (e x + (ρ / 2 : ℝ) * b) = y := by
      rw [hb, mul_div_cancel₀ _ hρc, add_sub_cancel, e.left_inv hy.1]
    simp only [mul_zero, add_zero, e.left_inv hx.1, h2] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hyperbolicDist_comm, hyperbolicDist_zero_right]
    have h3 := artanh_le_two_mul (norm_nonneg b) hb4
    have h5 : 8 / ρ * s = 4 * ‖b‖ := by rw [hbn]; ring
    linarith
  · -- lower bound of the distance
    have key : ∀ c : ℝ, hypEDist V x y < ENNReal.ofReal c → c ≤ min σ (σ * r / (2 * ρ)) →
        (y ∈ V ∧ y ∈ e.source) ∧ σ / ρ * ‖e x - e y‖ ≤ c := fun c hc hcδ ↦
      chart_norm_sub_le_of_hypEDist_lt he hρ0 hσ0 hσ1 hr0 hrρ hmaps hrU hsmall hx.1 hx.2 hc
        (hcδ.trans (min_le_left _ _)) (hcδ.trans (min_le_right _ _))
    have htop : hypEDist V x y ≠ ∞ := (hy.trans ENNReal.ofReal_lt_top).ne
    have hδ : (hypEDist V x y).toReal < min σ (σ * r / (2 * ρ)) :=
      ENNReal.toReal_lt_of_lt_ofReal hy
    refine ⟨(key _ hy le_rfl).1, ENNReal.ofReal_le_of_le_toReal ?_⟩
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    refine (key (min c (min σ (σ * r / (2 * ρ)))) ?_ (min_le_right _ _)).2.trans (min_le_left _ _)
    exact (ENNReal.lt_ofReal_iff_toReal_lt htop).2 (lt_min hc hδ)

/-- The distance from a point of `V` tends to zero. -/
private theorem tendsto_hypEDist_self [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {x : X} (hx : x ∈ V) : Tendsto (hypEDist V x) (𝓝 x) (𝓝 0) := by
  set e := chartAt ℂ x with he
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨U, hU, _, a, -, A, -, δ, -, -, hA, -⟩ := exists_local_comparison hV hH
    (he ▸ IsManifold.chart_mem_maximalAtlas x) hx hxe
  have h1 : Tendsto (fun y ↦ ENNReal.ofReal (A * ‖e x - e y‖)) (𝓝 x) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := ((tendsto_const_nhds (x := e x)).sub (e.continuousAt hxe)).norm.const_mul A
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hU] with y hy using hA x (mem_of_mem_nhds hU) y hy

/-- The distance is jointly continuous on `V`. -/
theorem continuousOn_hypEDist_prod [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) :
    ContinuousOn (fun x : X × X ↦ hypEDist V x.1 x.2) (V ×ˢ V) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ContinuousAt.continuousWithinAt ?_
  set d := fun q : X × X ↦ hypEDist V x q.1 + hypEDist V y q.2 with hd
  have h0 : Tendsto d (𝓝 (x, y)) (𝓝 0) := by
    rw [← add_zero (0 : ℝ≥0∞)]
    exact ((tendsto_hypEDist_self hV hH hx).comp (continuous_fst.tendsto _)).add
      ((tendsto_hypEDist_self hV hH hy).comp (continuous_snd.tendsto _))
  -- two applications of the triangle inequality
  have htri : ∀ a b a' b' : X, hypEDist V a' b' ≤
      hypEDist V a b + (hypEDist V a a' + hypEDist V b b') := by
    intro a b a' b'
    refine (hypEDist_triangle a' a b').trans ?_
    refine (add_le_add_right (hypEDist_triangle a b b') _).trans_eq ?_
    rw [hypEDist_comm (p := a')]
    ring
  have hlo : Tendsto (fun q ↦ hypEDist V x y - d q) (𝓝 (x, y)) (𝓝 (hypEDist V x y)) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := hypEDist V x y)) h0
      (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at this
  have hhi : Tendsto (fun q ↦ hypEDist V x y + d q) (𝓝 (x, y)) (𝓝 (hypEDist V x y)) := by
    have := (tendsto_const_nhds (x := hypEDist V x y)).add h0
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun q ↦ ?_) fun q ↦ htri _ _ _ _
  refine tsub_le_iff_right.2 ((htri q.1 q.2 x y).trans_eq ?_)
  simp only [hd, hypEDist_comm (p := q.1) (q := x), hypEDist_comm (p := q.2) (q := y)]

/-- The distance from a fixed point is continuous on `V`. -/
theorem continuousOn_hypEDist [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (p : X) :
    ContinuousOn (hypEDist V p) V := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have h0 := tendsto_hypEDist_self hV hH hx
  have hlo : Tendsto (fun y ↦ hypEDist V p x - hypEDist V x y) (𝓝 x) (𝓝 (hypEDist V p x)) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := hypEDist V p x)) h0
      (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at this
  have hhi : Tendsto (fun y ↦ hypEDist V p x + hypEDist V x y) (𝓝 x) (𝓝 (hypEDist V p x)) := by
    have := (tendsto_const_nhds (x := hypEDist V p x)).add h0
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun y ↦ ?_)
    fun y ↦ hypEDist_triangle _ _ _
  refine tsub_le_iff_right.2 ?_
  rw [hypEDist_comm (p := x)]
  exact hypEDist_triangle _ _ _

/-- Hyperbolic discs are open. -/
theorem isOpen_hypDisc [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (z : X) (r : ℝ) :
    IsOpen (hypDisc V z r) :=
  (continuousOn_hypEDist hV hH z).isOpen_inter_preimage hV isOpen_Iio

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Bounds of the density, uniform on a compact set, together with the comparison of the
distance with the chart. -/
private theorem exists_compact_comparison [T2Space X] (hV : IsOpen V)
    (hH : HasFunction (closure V)) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    {L : Set X} (hL : IsCompact L) (hLV : L ⊆ V ∩ e.source) :
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ L,
      (ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A) ∧
      (∀ y ∈ e.source, ‖e x - e y‖ < δ →
        y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
      ∀ y, hypEDist V x y < ENNReal.ofReal δ →
        y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y := by
  set P : Set X → Prop := fun s ↦ ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ s,
    (ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A) ∧
    (∀ y ∈ e.source, ‖e x - e y‖ < δ →
      y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
    ∀ y, hypEDist V x y < ENNReal.ofReal δ →
      y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y
  change P L
  refine hL.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun x hx ↦ hx.elim⟩
  · rintro s t hst ⟨a, ha, A, hA, δ, hδ, h⟩
    exact ⟨a, ha, A, hA, δ, hδ, fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨a, ha, A, hA, δ, hδ, h⟩ ⟨a', ha', A', _, δ', hδ', h'⟩
    -- the worse constants serve both sets
    have hweak : ∀ (x : X) (a₁ A₁ δ₁ : ℝ), min a a' ≤ a₁ → A₁ ≤ max A A' → min δ δ' ≤ δ₁ →
        ((ENNReal.ofReal a₁ ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A₁) ∧
        (∀ y ∈ e.source, ‖e x - e y‖ < δ₁ →
          y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (A₁ * ‖e x - e y‖)) ∧
        ∀ y, hypEDist V x y < ENNReal.ofReal δ₁ →
          y ∈ V ∩ e.source ∧ ENNReal.ofReal (a₁ * ‖e x - e y‖) ≤ hypEDist V x y) →
        (ENNReal.ofReal (min a a') ≤ hypDensity V e x ∧
          hypDensity V e x ≤ ENNReal.ofReal (max A A')) ∧
        (∀ y ∈ e.source, ‖e x - e y‖ < min δ δ' →
          y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (max A A' * ‖e x - e y‖)) ∧
        ∀ y, hypEDist V x y < ENNReal.ofReal (min δ δ') →
          y ∈ V ∩ e.source ∧ ENNReal.ofReal (min a a' * ‖e x - e y‖) ≤ hypEDist V x y := by
      rintro x a₁ A₁ δ₁ h1 h2 h3 ⟨⟨k1, k2⟩, k3, k4⟩
      refine ⟨⟨(ENNReal.ofReal_le_ofReal h1).trans k1, k2.trans (ENNReal.ofReal_le_ofReal h2)⟩,
        fun y hy hd ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨m1, m2⟩ := k3 y hy (hd.trans_le h3)
        exact ⟨m1, m2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))⟩
      · obtain ⟨m1, m2⟩ := k4 y (hy.trans_le (ENNReal.ofReal_le_ofReal h3))
        exact ⟨m1, (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans m2⟩
    refine ⟨min a a', lt_min ha ha', max A A', lt_max_of_lt_left hA, min δ δ', lt_min hδ hδ',
      fun x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact hweak x a A δ (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (h x hx)
    · exact hweak x a' A' δ' (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (h' x hx)
  · intro p hp
    obtain ⟨hpV, hpe⟩ := hLV hp
    obtain ⟨U, hU, hUs, a, ha, A, hA, δ, hδ, hκ, hup, hlow⟩ :=
      exists_local_comparison hV hH he hpV hpe
    obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chart e hpe hU
    set W := e.source ∩ e ⁻¹' ball (e p) (ρ / 2)
    have hWp : W ∈ 𝓝 p :=
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpe, mem_ball_self (half_pos hρ0)⟩
    have hWU : ∀ x ∈ e.source, dist (e x) (e p) < ρ → x ∈ U := fun x hx h ↦ by
      have := (hρ _ h).2
      rwa [e.left_inv hx] at this
    refine ⟨W, mem_nhdsWithin_of_mem_nhds hWp, a, ha, A, hA, min δ (ρ / 2),
      lt_min hδ (half_pos hρ0), fun x hx ↦ ?_⟩
    have hxd : dist (e x) (e p) < ρ / 2 := hx.2
    have hxU : x ∈ U := hWU x hx.1 (by linarith)
    refine ⟨hκ x hxU, fun y hy hd ↦ ?_, fun y hy ↦
      hlow x hxU y (hy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))⟩
    have hyU : y ∈ U := by
      refine hWU y hy ?_
      have h1 := hd.trans_le (min_le_right _ _)
      rw [← dist_eq_norm, dist_comm] at h1
      linarith [dist_triangle (e y) (e x) (e p)]
    exact ⟨(hUs hyU).1, hup x hxU y hyU⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Bounds of the density, uniform on a compact set. -/
theorem exists_hypDensity_bounds [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {L : Set X} (hL : IsCompact L)
    (hLV : L ⊆ V ∩ e.source) : ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ x ∈ L,
      ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A := by
  obtain ⟨a, ha, A, hA, _, _, h⟩ := exists_compact_comparison hV hH he hL hLV
  exact ⟨a, ha, A, hA, fun x hx ↦ (h x hx).1⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Comparison of the distance with a chart, uniform on a compact set. -/
theorem exists_uniform_comparison [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {L : Set X} (hL : IsCompact L)
    (hLV : L ⊆ V ∩ e.source) : ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ L,
      (∀ y ∈ e.source, ‖e x - e y‖ < δ →
        y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
      ∀ y, hypEDist V x y < ENNReal.ofReal δ →
        y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y := by
  obtain ⟨a, ha, A, hA, δ, hδ, h⟩ := exists_compact_comparison hV hH he hL hLV
  exact ⟨a, ha, A, hA, δ, hδ, fun x hx ↦ (h x hx).2⟩

/-- A smooth form has bounded length on compact sets. -/
theorem Form01.IsSmoothOn.exists_length_le [T2Space X] (hV : IsOpen V)
    (hH : HasFunction (closure V)) {ω : Form01 X} (h : ω.IsSmoothOn V) {K : Set X}
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ω.length V x ≤ ENNReal.ofReal M := by
  refine hK.induction_on (p := fun s ↦ ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ω.length V x ≤ ENNReal.ofReal M)
    ⟨0, le_rfl, fun x hx ↦ hx.elim⟩
    (fun s t hst ⟨M, hM, hb⟩ ↦ ⟨M, hM, fun x hx ↦ hb x (hst hx)⟩) ?_ ?_
  · rintro s t ⟨M, hM, hb⟩ ⟨M', -, hb'⟩
    refine ⟨max M M', le_max_of_le_left hM, fun x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact (hb x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (hb' x hx).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  intro p hp
  set e := chartAt ℂ p with he
  have hec : e ∈ charts X := he ▸ IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chart e hpe (hV.mem_nhds (hKV hp))
  have hcb : closedBall (e p) (ρ / 2) ⊆ e.target ∩ e.symm ⁻¹' V := fun ζ hζ ↦
    hρ ζ (closedBall_subset_ball (half_lt_self hρ0) hζ)
  set N := e.symm '' closedBall (e p) (ρ / 2)
  have hNc : IsCompact N := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun ζ hζ ↦ (hcb hζ).1)
  have hNp : N ∈ 𝓝 p := by
    have : e.source ∩ e ⁻¹' ball (e p) (ρ / 2) ∈ 𝓝 p :=
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpe, mem_ball_self (half_pos hρ0)⟩
    exact mem_of_superset this fun x hx ↦
      ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  have hNV : N ⊆ V ∩ e.source := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨(hcb hζ).2, e.map_target (hcb hζ).1⟩
  obtain ⟨a, ha, _, _, hb⟩ := exists_hypDensity_bounds hV hH hec hNc hNV
  obtain ⟨C, hC⟩ := (isCompact_closedBall (e p) (ρ / 2)).exists_bound_of_continuousOn
    ((h e hec).continuousOn.mono hcb)
  refine ⟨N, mem_nhdsWithin_of_mem_nhds hNp, max C 0 / a, div_nonneg (le_max_right _ _) ha.le,
    fun x hx ↦ ?_⟩
  rw [Form01.length_eq hec (hNV hx).2, ENNReal.ofReal_div_of_pos ha]
  refine ENNReal.div_le_div (ENNReal.ofReal_le_ofReal ?_) (hb x hx).1
  obtain ⟨ζ, hζ, rfl⟩ := hx
  exact (hC ζ hζ).trans (le_max_left _ _)

/-- The length of a smooth form is measurable. -/
theorem Form01.IsSmoothOn.measurable_length [MeasurableSpace X] [BorelSpace X] (hV : IsOpen V)
    (hc : IsCompact (closure V)) {ω : Form01 X} (h : ω.IsSmoothOn V) :
    Measurable (V.indicator (ω.length V)) := by
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun p : X ↦ (chartAt ℂ p).source)
    (fun p ↦ (chartAt ℂ p).open_source)
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  -- the length on the part of `V` covered by one chart
  have key : ∀ p : X, ∀ B : Set ℝ≥0∞, MeasurableSet B →
      MeasurableSet ((V ∩ (chartAt ℂ p).source) ∩ ω.length V ⁻¹' B) := by
    intro p B hB
    set e := chartAt ℂ p with he
    have hec : e ∈ charts X := he ▸ IsManifold.chart_mem_maximalAtlas p
    set W := V ∩ e.source
    have hWm : MeasurableSet W := (hV.inter e.open_source).measurableSet
    have hcoeff : ContinuousOn (ω.coeff e) W := by
      have h1 : ContinuousOn ((ω.coeff e ∘ e.symm) ∘ e) W :=
        (h e hec).continuousOn.comp (e.continuousOn.mono inter_subset_right) fun x hx ↦
          ⟨e.map_source hx.2, by rw [mem_preimage, e.left_inv hx.2]; exact hx.1⟩
      exact h1.congr fun x hx ↦ by simp [e.left_inv hx.2]
    have hnum : Measurable fun x : W ↦ ENNReal.ofReal ‖ω.coeff e x‖ :=
      ENNReal.measurable_ofReal.comp hcoeff.domRestrict.norm.measurable
    have hden : Measurable fun x : W ↦ hypDensity V e x := by
      refine measurable_of_Iio fun c ↦ ?_
      have : (fun x : W ↦ hypDensity V e x) ⁻¹' Iio c
          = Subtype.val ⁻¹' {x ∈ e.source | hypDensity V e x < c} := by
        ext x
        simp [x.property.2]
      rw [this]
      exact ((isOpen_hypDensity_lt hec c).preimage continuous_subtypeVal).measurableSet
    have heq : W ∩ ω.length V ⁻¹' B = Subtype.val ''
        ((fun x : W ↦ ENNReal.ofReal ‖ω.coeff e x‖ / hypDensity V e x) ⁻¹' B) := by
      ext x
      constructor
      · rintro ⟨hx, hxB⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        rwa [mem_preimage, Form01.length_eq hec hx.2] at hxB
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.property, ?_⟩
        rwa [mem_preimage, Form01.length_eq hec y.property.2]
    rw [heq]
    exact hWm.subtype_image ((hnum.div hden) hB)
  intro B hB
  have heq : V.indicator (ω.length V) ⁻¹' B
      = (⋃ p ∈ s, (V ∩ (chartAt ℂ p).source) ∩ ω.length V ⁻¹' B) ∪ (Vᶜ ∩ {_x | 0 ∈ B}) := by
    ext x
    by_cases hx : x ∈ V
    · have hcov := hs (subset_closure hx)
      rw [mem_iUnion₂] at hcov
      obtain ⟨p, hp, hxp⟩ := hcov
      simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_iUnion, mem_inter_iff,
        mem_compl_iff, hx, not_true_eq_false, false_and, or_false, true_and]
      exact ⟨fun h ↦ ⟨p, hp, hxp, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
    · simp [hx]
  rw [heq]
  exact (s.measurableSet_biUnion fun p _ ↦ key p B hB).union
    (hV.measurableSet.compl.inter (MeasurableSet.const _))

end Local

end FRS
