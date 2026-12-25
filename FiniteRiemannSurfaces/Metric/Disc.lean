/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric.Basic

/-!
# The unit disc and almost geodesics (blueprint M03, 4, 10, 11)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

section UnitDisc

/-- The identity is a holomorphic disc of the unit disc. -/
private theorem isDisc_id : IsDisc (ball (0 : ℂ) 1) id := ⟨mdifferentiableOn_id, mapsTo_id _⟩

/-- A disc of the unit disc does not decrease the hyperbolic distance of its parameters. -/
private theorem le_discDist_ball (u v : ℂ) :
    ENNReal.ofReal (2 * hyperbolicDist u v) ≤ discDist (ball (0 : ℂ) 1) u v := by
  rw [discDist]
  simp only [le_iInf_iff]
  rintro f hf a ha b hb rfl rfl
  have h := hyperbolicDist_map_le (mdifferentiableOn_iff_differentiableOn.1 hf.1) hf.2 ha hb
  rw [hyperbolicDist_comm a, hyperbolicDist_def b, pseudoHyperbolicExpr_eq_norm_div_norm,
    norm_sub_rev b] at h
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The distance of the unit disc is twice the hyperbolic distance. -/
theorem hypEDist_ball_zero_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    hypEDist (ball (0 : ℂ) 1) a b = ENNReal.ofReal (2 * hyperbolicDist a b) := by
  rw [← mem_ball_zero_iff] at ha hb
  refine le_antisymm (hypEDist_le_of_isDisc isDisc_id ha hb) ?_
  rw [hypEDist]
  simp only [le_iInf_iff]
  intro n x h0 hn
  have key : ∀ m, x m ∈ ball (0 : ℂ) 1 → ENNReal.ofReal (2 * hyperbolicDist a (x m)) ≤
      ∑ i ∈ Finset.range m, discDist (ball (0 : ℂ) 1) (x i) (x (i + 1)) := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      by_cases htop : discDist (ball (0 : ℂ) 1) (x m) (x (m + 1)) = ∞
      · simp [htop]
      have hxm : x m ∈ ball (0 : ℂ) 1 := by
        simp only [discDist, iInf_eq_top, not_forall] at htop
        obtain ⟨f, hf, u, hu, _, _, h, -⟩ := htop
        exact h ▸ hf.2 hu
      refine le_trans ?_ (add_le_add (ih hxm) (le_discDist_ball _ _))
      rw [← ENNReal.ofReal_add (mul_nonneg zero_le_two (hyperbolicDist_nonneg _ _))
        (mul_nonneg zero_le_two (hyperbolicDist_nonneg _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hyperbolicDist_triangle ha hm hxm
      linarith
  exact hn ▸ key n (hn.symm ▸ hb)

/-- The density of the unit disc. -/
theorem hypDensity_ball_zero_one {ζ : ℂ} (h : ‖ζ‖ < 1) :
    hypDensity (ball (0 : ℂ) 1) (OpenPartialHomeomorph.refl ℂ) ζ
      = ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) := by
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hφ0 : ‖deriv (discInvolution ζ) 0‖ = 1 - ‖ζ‖ ^ 2 := by
    rw [norm_deriv_discInvolution h h0]
    simp
  have hφζ : ‖deriv (discInvolution ζ) ζ‖ = 1 / (1 - ‖ζ‖ ^ 2) := by
    rw [norm_deriv_discInvolution h h]
    simp
  rw [ENNReal.ofReal_div_of_pos h1, ENNReal.ofReal_ofNat]
  refine le_antisymm ?_ ?_
  · have hf : IsDisc (ball (0 : ℂ) 1) (discInvolution ζ) :=
      isDisc_id.comp (differentiableOn_discInvolution h) (mapsTo_discInvolution h)
    refine iInf_le_of_le _ <| iInf₂_le_of_le hf (discInvolution_zero_right ζ) ?_
    exact le_of_eq (by rw [← hφ0]; rfl)
  · refine le_iInf fun f ↦ le_iInf₂ fun hf hf0 ↦ ?_
    have hfd := mdifferentiableOn_iff_differentiableOn.1 hf.1
    have hg : DifferentiableOn ℂ (discInvolution ζ ∘ f) (ball 0 1) :=
      (differentiableOn_discInvolution h).comp hfd hf.2
    have hg0 : (discInvolution ζ ∘ f) 0 = 0 := by simp [hf0]
    have hle : ‖deriv (discInvolution ζ ∘ f) 0‖ ≤ 1 := by
      refine Complex.norm_deriv_le_one_of_mapsTo_ball hg ?_ one_pos
      rw [hg0]
      exact ((mapsTo_discInvolution h).comp hf.2).mono_right ball_subset_closedBall
    have hdφ : DifferentiableAt ℂ (discInvolution ζ) (f 0) :=
      (differentiableOn_discInvolution h).differentiableAt
        (isOpen_ball.mem_nhds (hf0 ▸ mem_ball_zero_iff.2 h))
    rw [deriv_comp 0 hdφ (hfd.differentiableAt (isOpen_ball.mem_nhds h00)), hf0, norm_mul,
      hφζ, one_div_mul_eq_div, div_le_one h1] at hle
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hle) 2

end UnitDisc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Geodesic
variable [IsManifold 𝓘(ℂ) 1 X] {V : Set X} {p q z : X}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Along the real radius of a disc the distance is at most the difference of the arc lengths. -/
private theorem hypEDist_radius_le {f : ℂ → X} (hf : IsDisc V f) (u v : ℝ) (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    hypEDist V (f (Real.tanh u)) (f (Real.tanh v)) ≤ ENNReal.ofReal (2 * |u - v|) := by
  have hmem : ∀ s : ℝ, ((Real.tanh s : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun s ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩
  have htanh : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.tanh s := fun s hs ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hs) (Real.cosh_pos s).le
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      hyperbolicDist (Real.tanh s) (Real.tanh t) = t - s := fun s t hs hst ↦ by
    have h := hyperbolicDist_radial (htanh s hs) (Real.tanh_strictMono.monotone hst)
      (Real.tanh_lt_one t) (u := 1) (by simp)
    simpa only [mul_one, Real.artanh_tanh] using h
  refine (hypEDist_le_of_isDisc hf (hmem u) (hmem v)).trans_eq ?_
  congr 2
  rcases le_total u v with huv | huv
  · rw [key u v hu huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  · rw [hyperbolicDist_comm, key v u hv huv, abs_of_nonneg (sub_nonneg.2 huv)]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A chain of discs gives a path which is Lipschitz for the distance. -/
private theorem exists_path_of_chain (hp : p ∈ V) (x : ℕ → X) (f : ℕ → ℂ → X) (t : ℕ → ℝ)
    (h0 : x 0 = p) (n : ℕ)
    (h : ∀ i < n, IsDisc V (f i) ∧ t i ∈ Ico (0 : ℝ) 1 ∧ f i 0 = x i ∧ f i (t i) = x (i + 1)) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 (∑ i ∈ Finset.range n, 2 * Real.artanh (t i))) ∧
      MapsTo γ (Icc 0 (∑ i ∈ Finset.range n, 2 * Real.artanh (t i))) V ∧ γ 0 = p ∧
      γ (∑ i ∈ Finset.range n, 2 * Real.artanh (t i)) = x n ∧
      ∀ s ∈ Icc 0 (∑ i ∈ Finset.range n, 2 * Real.artanh (t i)),
        ∀ s' ∈ Icc 0 (∑ i ∈ Finset.range n, 2 * Real.artanh (t i)), s ≤ s' →
          hypEDist V (γ s) (γ s') ≤ ENNReal.ofReal (s' - s) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ p, continuousOn_const, fun _ _ ↦ hp, rfl, by simp [h0],
      fun _ _ _ _ _ ↦ ?_⟩
    simp [hypEDist_self]
  | succ n ih =>
    obtain ⟨γ, hγc, hγm, hγ0, hγL, hγ⟩ := ih fun i hi ↦ h i (by lia)
    obtain ⟨hf, ht, hf0, hft⟩ := h n (by lia)
    set L := ∑ i ∈ Finset.range n, 2 * Real.artanh (t i) with hL
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun i hi ↦
      mul_nonneg zero_le_two (Real.artanh_nonneg (h i (by rw [Finset.mem_range] at hi; lia)).2.1.1)
    set A := Real.artanh (t n) with hA
    have hA0 : 0 ≤ A := Real.artanh_nonneg ht.1
    have htA : Real.tanh A = t n := Real.tanh_artanh ⟨by linarith [ht.1], ht.2⟩
    rw [Finset.sum_range_succ, ← hL, ← hA]
    set g : ℝ → X := fun s ↦ f n (Real.tanh ((s - L) / 2)) with hg
    set γ' : ℝ → X := fun s ↦ if s ≤ L then γ s else g s
    have hgL : g L = x n := by simp [hg, hf0]
    have h1 : ∀ s, s ≤ L → γ' s = γ s := fun s hs ↦ ite_eq_left hs
    have h2 : ∀ s, L ≤ s → γ' s = g s := fun s hs ↦ by
      rcases hs.eq_or_lt with rfl | hs
      · rw [h1 _ le_rfl, hγL, hgL]
      · exact ite_eq_right hs.not_ge
    have hmem : ∀ r : ℝ, ((Real.tanh r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun r ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩
    have hgc : Continuous g := by
      have hc : Continuous fun s : ℝ ↦ ((Real.tanh ((s - L) / 2) : ℝ) : ℂ) := by
        have : Continuous Real.tanh := by
          rw [show Real.tanh = fun r ↦ Real.sinh r / Real.cosh r from
            funext Real.tanh_eq_sinh_div_cosh]
          exact Real.continuous_sinh.div Real.continuous_cosh fun r ↦ (Real.cosh_pos r).ne'
        fun_prop
      exact hf.1.continuousOn.comp_continuous hc fun s ↦ hmem _
    have hgd : ∀ s s', L ≤ s → s ≤ s' → hypEDist V (g s) (g s') ≤ ENNReal.ofReal (s' - s) := by
      intro s s' hs hss'
      refine (hypEDist_radius_le hf _ _ (by linarith) (by linarith)).trans_eq ?_
      congr 1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      ring
    refine ⟨γ', ?_, fun s hs ↦ ?_, by rw [h1 0 hL0, hγ0], ?_, fun s hs s' hs' hss' ↦ ?_⟩
    · rw [← Icc_union_Icc_eq_Icc hL0 (by linarith : L ≤ L + 2 * A)]
      refine ContinuousOn.union_of_isClosed (hγc.congr fun s hs ↦ h1 s hs.2)
        (hgc.continuousOn.congr fun s hs ↦ h2 s hs.1) isClosed_Icc isClosed_Icc
    · rcases le_total s L with hsL | hsL
      · rw [h1 s hsL]
        exact hγm ⟨hs.1, hsL⟩
      · rw [h2 s hsL]
        exact hf.2 (hmem _)
    · rw [h2 _ (by linarith), hg]
      simp only [add_sub_cancel_left, mul_div_cancel_left₀ A (two_ne_zero' ℝ), htA, hft]
    · rcases le_total s' L with hs'L | hs'L
      · rw [h1 s (hss'.trans hs'L), h1 s' hs'L]
        exact hγ s ⟨hs.1, hss'.trans hs'L⟩ s' ⟨hs'.1, hs'L⟩ hss'
      rcases le_total L s with hsL | hsL
      · rw [h2 s hsL, h2 s' hs'L]
        exact hgd s s' hsL hss'
      rw [h1 s hsL, h2 s' hs'L]
      refine (hypEDist_triangle _ (x n) _).trans ?_
      rw [show s' - s = (L - s) + (s' - L) by ring,
        ENNReal.ofReal_add (sub_nonneg.2 hsL) (sub_nonneg.2 hs'L)]
      refine add_le_add ?_ (hgL ▸ hgd L s' le_rfl hs'L)
      exact hγL ▸ hγ s ⟨hs.1, hsL⟩ L ⟨hL0, le_rfl⟩ hsL

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Points at finite distance are joined by paths which are almost geodesics. -/
theorem exists_almost_geodesic (hp : p ∈ V) {c : ℝ} (h : hypEDist V p q < ENNReal.ofReal c) :
    ∃ L ∈ Ico (0 : ℝ) c, ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 L) ∧ MapsTo γ (Icc 0 L) V ∧ γ 0 = p ∧
      γ L = q ∧ ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L,
        hypEDist V (γ s) (γ s') ≤ ENNReal.ofReal |s - s'| := by
  obtain ⟨n, x, f, t, h0, hn, hc, hsum⟩ := exists_chain h
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_path_of_chain hp x f t h0 n hc
  refine ⟨_, ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg zero_le_two
    (Real.artanh_nonneg (hc i (Finset.mem_range.1 hi)).2.1.1), hsum⟩, γ, h1, h2, h3,
    h4.trans hn, fun s hs s' hs' ↦ ?_⟩
  rcases le_total s s' with hss | hss
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss)]
    exact h5 s hs s' hs' hss
  · rw [abs_of_nonneg (sub_nonneg.2 hss), hypEDist_comm]
    exact h5 s' hs' s hs hss

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The form of the previous theorem with sums over partitions of `[0, 1]`. -/
theorem exists_almost_geodesic_Icc (hp : p ∈ V) (h : hypEDist V p q ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) V ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t n = 1 →
        ∑ k ∈ Finset.range n, hypEDist V (γ (t k)) (γ (t (k + 1)))
          ≤ hypEDist V p q + ENNReal.ofReal ε := by
  have hc : hypEDist V p q + ENNReal.ofReal ε
      = ENNReal.ofReal ((hypEDist V p q).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal h]
  obtain ⟨L, hL, γ, h1, h2, h3, h4, h5⟩ := exists_almost_geodesic (q := q)
    (c := (hypEDist V p q).toReal + ε) hp
    (hc ▸ ENNReal.lt_add_right h (ENNReal.ofReal_pos.2 hε).ne')
  have hm : MapsTo (fun u ↦ L * u) (Icc 0 1) (Icc 0 L) := fun u hu ↦
    ⟨mul_nonneg hL.1 hu.1, mul_le_of_le_one_right hL.1 hu.2⟩
  refine ⟨fun u ↦ γ (L * u), h1.comp (by fun_prop) hm, h2.comp hm, by simp [h3], by simp [h4],
    fun n t ht h0 hn ↦ ?_⟩
  have htI : ∀ k ≤ n, t k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨h0 ▸ ht (Nat.zero_le k), hn ▸ ht hk⟩
  have hstep : ∀ k, 0 ≤ L * (t (k + 1) - t k) := fun k ↦
    mul_nonneg hL.1 (sub_nonneg.2 (ht (Nat.le_succ k)))
  calc ∑ k ∈ Finset.range n, hypEDist V (γ (L * t k)) (γ (L * t (k + 1)))
      ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (L * (t (k + 1) - t k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        refine (h5 _ (hm (htI k hk.le)) _ (hm (htI _ hk))).trans_eq ?_
        rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (hstep k)]
    _ = ENNReal.ofReal L := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hstep k, ← Finset.mul_sum,
          Finset.sum_range_sub, h0, hn, sub_zero, mul_one]
    _ ≤ hypEDist V p q + ENNReal.ofReal ε := hc ▸ ENNReal.ofReal_le_ofReal hL.2.le

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Hyperbolic discs are connected. -/
theorem isPreconnected_hypDisc (hz : z ∈ V) (r : ℝ) : IsPreconnected (hypDisc V z r) := by
  refine isPreconnected_of_forall z fun w hw ↦ ?_
  obtain ⟨L, hL, γ, h1, h2, h3, h4, h5⟩ := exists_almost_geodesic hz hw.2
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.1⟩
  refine ⟨γ '' Icc 0 L, ?_, ⟨0, h0, h3⟩, ⟨L, ⟨hL.1, le_rfl⟩, h4⟩, isPreconnected_Icc.image γ h1⟩
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨h2 hs, ?_⟩
  have h := h5 0 h0 s hs
  rw [h3, zero_sub, abs_neg, abs_of_nonneg hs.1] at h
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hs.1.trans_lt (hs.2.trans_lt hL.2))).2
    (hs.2.trans_lt hL.2))

end Geodesic

end FRS
