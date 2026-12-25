/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Core

/-!
# Lemma 2.6: the integrals on the boundary

The bound of the cross integral of `U = C₀ M - v` over the boundary, and the formula for the
integral of `U` over the bidisc.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem continuousOn_setIntegral_ball {f : ℂ × ℂ → ℝ} (hf : Continuous f) (swp : Bool) :
    Continuous fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then
      ∫ a in ball (0 : ℂ) p.1, f (cond swp (circleMap 0 p.1 p.2, a) (a, circleMap 0 p.1 p.2))
    else 0 := by
  have e : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then
      ∫ a in ball (0 : ℂ) p.1, f (cond swp (circleMap 0 p.1 p.2, a) (a, circleMap 0 p.1 p.2))
      else 0) = fun p ↦ ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π), (max p.1 0) ^ 2 * q.1 *
        f (cond swp (circleMap 0 p.1 p.2, circleMap 0 (max p.1 0 * q.1) q.2)
          (circleMap 0 (max p.1 0 * q.1) q.2, circleMap 0 p.1 p.2)) := by
    funext p
    split_ifs with h
    · have hc : Continuous fun q : ℝ × ℝ ↦ p.1 ^ 2 * q.1 *
          f (cond swp (circleMap 0 p.1 p.2, circleMap 0 (p.1 * q.1) q.2)
            (circleMap 0 (p.1 * q.1) q.2, circleMap 0 p.1 p.2)) := by
        cases swp <;> simp only [Bool.cond_false, Bool.cond_true] <;> unfold circleMap <;> fun_prop
      have hcs : Continuous fun a : ℂ ↦
          f (cond swp (circleMap 0 p.1 p.2, a) (a, circleMap 0 p.1 p.2)) := by
        cases swp <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop
      rw [max_eq_left h, setIntegral_ball_eq_scaled h hcs.continuousOn,
        Measure.volume_eq_prod, setIntegral_prod _ (hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)), integral_Icc_eq_interval zero_le_one]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [integral_Icc_eq_interval Real.two_pi_pos.le]
    · simp [max_eq_right (not_le.1 h).le]
  rw [e]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_Icc.prod isCompact_Icc)
  cases swp <;> simp only [Bool.cond_false, Bool.cond_true] <;> unfold circleMap <;> fun_prop

/-- The integral of `U` over a disc of a slice is bounded by the integral on the circle and the
mass of the slice. -/
private theorem slice_le {U : ℂ × ℂ → ℝ} (hU2 : ContDiffOn ℝ 2 U (closedBall 0 1))
    (hU0 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ U z) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ι : ℂ → ℂ × ℂ) (lapw : ℂ × ℂ → ℝ)
    (hι : ∀ a ∈ ball (0 : ℂ) 1, ι a ∈ ball (0 : ℂ × ℂ) 1) (hιc : ContDiff ℝ 2 ι)
    (hΔ : ∀ a ∈ ball (0 : ℂ) 1, Δ (U ∘ ι) a = -lapw (ι a))
    (h0 : ∀ a ∈ ball (0 : ℂ) 1, 0 ≤ lapw (ι a)) :
    ∫ a in ball (0 : ℂ) s, U (ι a)
      ≤ (∫ θ in (0)..(2 * π), U (ι (circleMap 0 s θ))) / 2
        + ∫ a in ball (0 : ℂ) s, lapw (ι a) / 4 := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
  have hg : ContDiffOn ℝ 2 (U ∘ ι) (ball 0 1) :=
    (hU2.mono ball_subset_closedBall).comp hιc.contDiffOn hι
  have h := setIntegral_ball_le_circle hg (s := s) (fun a ha ↦ by
    rw [hΔ a ha]; exact neg_nonpos.2 (h0 a ha)) hs.1.le hs.2
  have e : ∫ a in ball (0 : ℂ) s, -Δ (U ∘ ι) a
      = 4 * ∫ a in ball (0 : ℂ) s, lapw (ι a) / 4 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun a ha ↦ ?_
    rw [hΔ a (ball_subset_ball hs.2.le ha)]
    ring
  rw [e] at h
  have hTn : 0 ≤ ∫ θ in (0)..(2 * π), (U ∘ ι) (circleMap 0 s θ) := by
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hU0 _ ?_
    refine ball_subset_closedBall (hι _ (mem_ball_zero_iff.2 ?_))
    rw [norm_circleMap_zero, abs_of_pos hs.1]; exact hs.2
  have hPn : 0 ≤ ∫ a in ball (0 : ℂ) s, lapw (ι a) / 4 :=
    setIntegral_nonneg measurableSet_ball fun a ha ↦
      div_nonneg (h0 a (ball_subset_ball hs.2.le ha)) zero_le_four
  refine h.trans ?_
  simp only [Function.comp_apply] at hTn ⊢
  have h5 := mul_le_mul_of_nonneg_right hs2 hTn
  have h6 := mul_le_mul_of_nonneg_right hs2 hPn
  rw [one_mul] at h5 h6
  linarith

/-- The cross integral over the boundary is bounded by the integral over the torus and the slice
masses on the torus. -/
theorem crossIntegral_one_le {w U : ℂ × ℂ → ℝ} {M : ℝ} (hw : ContDiff ℝ ∞ w)
    (hU2 : ContDiffOn ℝ 2 U (closedBall 0 1))
    (hU0 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ U z)
    (hUat : ∀ z ∈ ball (0 : ℂ × ℂ) 1, lap₁ U z = -lap₁ w z ∧ lap₂ U z = -lap₂ w z)
    (h11 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₁ w z / 4)
    (h22 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₂ w z / 4)
    (hM : ∀ z ∈ COC.torus 1 1, (∫ ζ in ZB.disc, lap₁ w (ζ, z.2) / 4)
      + ∫ ζ in ZB.disc, lap₂ w (z.1, ζ) / 4 ≤ M) :
    crossIntegral U 1 ≤ torusIntegral U 1 + 2 * π * M := by
  obtain ⟨hc1, hc2⟩ := continuous_lap₁_lap₂ hw
  have hUc : ContinuousOn U (closedBall 0 1) := hU2.continuousOn
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  obtain ⟨V, hVc, hVU⟩ : ∃ V : ℂ × ℂ → ℝ, Continuous V ∧ EqOn V U (closedBall 0 1) := by
    obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_closedBall
      ⟨_, continuousOn_iff_continuous_domRestrict.1 hUc⟩
    exact ⟨V, V.continuous, fun z hz ↦ congrArg (fun f : C(closedBall (0 : ℂ × ℂ) 1, ℝ) ↦
      f ⟨z, hz⟩) hV⟩
  have hnc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, ‖circleMap 0 s a‖ ≤ 1 := fun s hs a ↦ by
    rw [norm_circleMap_zero, abs_of_nonneg hs.1]; exact hs.2
  have hVU' : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → V (a, b) = U (a, b) := fun a b ha hb ↦
    hVU (hmemc a b ha hb)
  -- the three continuous functions of the radius
  set I₁ : ℝ → ℝ := fun s ↦ ∫ β in (0)..(2 * π), if 0 ≤ s then
    ∫ a in ball (0 : ℂ) s, V (a, circleMap 0 s β) else 0 with hI₁
  set I₂ : ℝ → ℝ := fun s ↦ ∫ β in (0)..(2 * π), if 0 ≤ s then
    ∫ a in ball (0 : ℂ) s, V (circleMap 0 s β, a) else 0 with hI₂
  set T : ℝ → ℝ := fun s ↦ ∫ a in (0)..(2 * π), ∫ b in (0)..(2 * π),
    V (circleMap 0 s a, circleMap 0 s b)
  set Φ₁ : ℝ → ℝ := fun s ↦ ∫ β in (0)..(2 * π), if 0 ≤ s then
    ∫ a in ball (0 : ℂ) s, lap₁ w (a, circleMap 0 s β) / 4 else 0 with hΦ₁
  set Φ₂ : ℝ → ℝ := fun s ↦ ∫ β in (0)..(2 * π), if 0 ≤ s then
    ∫ a in ball (0 : ℂ) s, lap₂ w (circleMap 0 s β, a) / 4 else 0 with hΦ₂
  have cI : ∀ (g : ℂ × ℂ → ℝ), Continuous g → ∀ b : Bool, Continuous fun s : ℝ ↦
      ∫ β in (0)..(2 * π), if 0 ≤ s then ∫ a in ball (0 : ℂ) s,
        g (cond b (circleMap 0 s β, a) (a, circleMap 0 s β)) else 0 := fun g hg b ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s β ↦ if 0 ≤ s then ∫ a in ball (0 : ℂ) s,
        g (cond b (circleMap 0 s β, a) (a, circleMap 0 s β)) else 0)
      (continuousOn_setIntegral_ball hg b) 0 (2 * π)
  have hI₁c : Continuous I₁ := cI V hVc false
  have hI₂c : Continuous I₂ := cI V hVc true
  have hΦ₁c : Continuous Φ₁ := cI (fun z ↦ lap₁ w z / 4) (hc1.div_const 4) false
  have hΦ₂c : Continuous Φ₂ := cI (fun z ↦ lap₂ w z / 4) (hc2.div_const 4) true
  have hTc : Continuous T := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s a ↦ ∫ b in (0)..(2 * π), V (circleMap 0 s a, circleMap 0 s b)) ?_ 0 (2 * π)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) b ↦ V (circleMap 0 p.1 p.2, circleMap 0 p.1 b)) ?_ 0 (2 * π)
    unfold Function.uncurry circleMap
    fun_prop
  have hlt : ∀ s ∈ Ioo (0 : ℝ) 1, I₁ s + I₂ s ≤ T s + (Φ₁ s + Φ₂ s) := by
    intro s hs
    have hsc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have hmem1 : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → (a, b) ∈ ball (0 : ℂ × ℂ) 1 := fun a b ha hb ↦ by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt ha hb
    have hbn : ∀ β : ℝ, ‖circleMap 0 s β‖ < 1 := fun β ↦ by
      rw [norm_circleMap_zero, abs_of_pos hs.1]; exact hs.2
    have s1 : ∀ β : ℝ, ∫ a in ball (0 : ℂ) s, V (a, circleMap 0 s β)
        ≤ (∫ θ in (0)..(2 * π), V (circleMap 0 s θ, circleMap 0 s β)) / 2
          + ∫ a in ball (0 : ℂ) s, lap₁ w (a, circleMap 0 s β) / 4 := by
      intro β
      have h := slice_le hU2 hU0 hs (fun a ↦ (a, circleMap 0 s β)) (lap₁ w)
        (fun a ha ↦ hmem1 _ _ (mem_ball_zero_iff.1 ha) (hbn β))
        (contDiff_id.prodMk contDiff_const) (fun a ha ↦ by
          have hz := hmem1 _ _ (mem_ball_zero_iff.1 ha) (hbn β)
          change Δ (fun a ↦ U (a, circleMap 0 s β)) a = _
          rw [laplacian_slice_fst isOpen_ball (hU2.mono ball_subset_closedBall) hz]
          exact (hUat _ hz).1) (fun a ha ↦ by
          have hz := hmem1 _ _ (mem_ball_zero_iff.1 ha) (hbn β)
          linarith [h11 _ (ball_subset_closedBall hz)])
      have e1 : ∫ a in ball (0 : ℂ) s, V (a, circleMap 0 s β)
          = ∫ a in ball (0 : ℂ) s, U (a, circleMap 0 s β) :=
        setIntegral_congr_fun measurableSet_ball fun a ha ↦
          hVU' _ _ ((mem_ball_zero_iff.1 ha).le.trans hsc.2) (hbn β).le
      have e2 : ∫ θ in (0)..(2 * π), V (circleMap 0 s θ, circleMap 0 s β)
          = ∫ θ in (0)..(2 * π), U (circleMap 0 s θ, circleMap 0 s β) :=
        intervalIntegral.integral_congr fun θ _ ↦ hVU' _ _ (hbn θ).le (hbn β).le
      rw [e1, e2]
      exact h
    have s2 : ∀ β : ℝ, ∫ a in ball (0 : ℂ) s, V (circleMap 0 s β, a)
        ≤ (∫ θ in (0)..(2 * π), V (circleMap 0 s β, circleMap 0 s θ)) / 2
          + ∫ a in ball (0 : ℂ) s, lap₂ w (circleMap 0 s β, a) / 4 := by
      intro β
      have h := slice_le hU2 hU0 hs (fun a ↦ (circleMap 0 s β, a)) (lap₂ w)
        (fun a ha ↦ hmem1 _ _ (hbn β) (mem_ball_zero_iff.1 ha))
        (contDiff_const.prodMk contDiff_id) (fun a ha ↦ by
          have hz := hmem1 _ _ (hbn β) (mem_ball_zero_iff.1 ha)
          change Δ (fun a ↦ U (circleMap 0 s β, a)) a = _
          rw [laplacian_slice_snd isOpen_ball (hU2.mono ball_subset_closedBall) hz]
          exact (hUat _ hz).2) (fun a ha ↦ by
          have hz := hmem1 _ _ (hbn β) (mem_ball_zero_iff.1 ha)
          linarith [h22 _ (ball_subset_closedBall hz)])
      have e1 : ∫ a in ball (0 : ℂ) s, V (circleMap 0 s β, a)
          = ∫ a in ball (0 : ℂ) s, U (circleMap 0 s β, a) :=
        setIntegral_congr_fun measurableSet_ball fun a ha ↦
          hVU' _ _ (hbn β).le ((mem_ball_zero_iff.1 ha).le.trans hsc.2)
      have e2 : ∫ θ in (0)..(2 * π), V (circleMap 0 s β, circleMap 0 s θ)
          = ∫ θ in (0)..(2 * π), U (circleMap 0 s β, circleMap 0 s θ) :=
        intervalIntegral.integral_congr fun θ _ ↦ hVU' _ _ (hbn β).le (hbn θ).le
      rw [e1, e2]
      exact h
    -- integrate in the angle
    have i1 : Continuous fun β ↦ ∫ a in ball (0 : ℂ) s, V (a, circleMap 0 s β) := by
      have := (continuousOn_setIntegral_ball hVc false).comp
        (continuous_const.prodMk continuous_id : Continuous fun β : ℝ ↦ (s, β))
      simpa [Function.comp_def, hs.1.le] using this
    have i2 : Continuous fun β ↦ ∫ a in ball (0 : ℂ) s, V (circleMap 0 s β, a) := by
      have := (continuousOn_setIntegral_ball hVc true).comp
        (continuous_const.prodMk continuous_id : Continuous fun β : ℝ ↦ (s, β))
      simpa [Function.comp_def, hs.1.le] using this
    have j1 : Continuous fun β ↦ ∫ a in ball (0 : ℂ) s, lap₁ w (a, circleMap 0 s β) / 4 := by
      have := (continuousOn_setIntegral_ball (hc1.div_const 4) false).comp
        (continuous_const.prodMk continuous_id : Continuous fun β : ℝ ↦ (s, β))
      simpa [Function.comp_def, hs.1.le] using this
    have j2 : Continuous fun β ↦ ∫ a in ball (0 : ℂ) s, lap₂ w (circleMap 0 s β, a) / 4 := by
      have := (continuousOn_setIntegral_ball (hc2.div_const 4) true).comp
        (continuous_const.prodMk continuous_id : Continuous fun β : ℝ ↦ (s, β))
      simpa [Function.comp_def, hs.1.le] using this
    have k1 : Continuous fun β ↦ ∫ θ in (0)..(2 * π), V (circleMap 0 s θ, circleMap 0 s β) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun β θ ↦ V (circleMap 0 s θ, circleMap 0 s β)) ?_ 0 (2 * π)
      unfold Function.uncurry circleMap
      fun_prop
    have k2 : Continuous fun β ↦ ∫ θ in (0)..(2 * π), V (circleMap 0 s β, circleMap 0 s θ) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun β θ ↦ V (circleMap 0 s β, circleMap 0 s θ)) ?_ 0 (2 * π)
      unfold Function.uncurry circleMap
      fun_prop
    have m1 := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      (i1.intervalIntegrable _ _)
      (((k1.div_const 2).add j1).intervalIntegrable _ _) fun β _ ↦ s1 β
    have m2 := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      (i2.intervalIntegrable _ _)
      (((k2.div_const 2).add j2).intervalIntegrable _ _) fun β _ ↦ s2 β
    simp only [Pi.add_apply] at m1 m2
    rw [intervalIntegral.integral_add ((k1.div_const 2).intervalIntegrable _ _)
      (j1.intervalIntegrable _ _), intervalIntegral.integral_div] at m1
    rw [intervalIntegral.integral_add ((k2.div_const 2).intervalIntegrable _ _)
      (j2.intervalIntegrable _ _), intervalIntegral.integral_div] at m2
    have hsw : ∫ β in (0)..(2 * π), ∫ θ in (0)..(2 * π), V (circleMap 0 s θ, circleMap 0 s β)
        = T s := by
      refine intervalIntegral_swap_of_continuousOn
        (g := fun β θ ↦ V (circleMap 0 s θ, circleMap 0 s β))
        Real.two_pi_pos.le Real.two_pi_pos.le (Continuous.continuousOn ?_)
      unfold Function.uncurry circleMap
      fun_prop
    rw [hsw] at m1
    simp only [hI₁, hI₂, hΦ₁, hΦ₂, ite_eq_left hs.1.le]
    have hT' : ∫ β in (0)..(2 * π), ∫ θ in (0)..(2 * π), V (circleMap 0 s β, circleMap 0 s θ)
        = T s := rfl
    rw [hT'] at m2
    linarith
  have h1 : I₁ 1 + I₂ 1 ≤ T 1 + (Φ₁ 1 + Φ₂ 1) := by
    have h := le_on_closure hlt (hI₁c.add hI₂c).continuousOn
      (hTc.add (hΦ₁c.add hΦ₂c)).continuousOn (x := 1)
    rw [closure_Ioo zero_ne_one] at h
    exact h (right_mem_Icc.2 zero_le_one)
  have h1m : ∀ a : ℝ, ‖circleMap 0 1 a‖ ≤ 1 := hnc 1 (right_mem_Icc.2 zero_le_one)
  have eCI : crossIntegral U 1 = I₁ 1 + I₂ 1 := by
    simp only [crossIntegral, hI₁, hI₂, ite_eq_left zero_le_one]
    congr 1 <;> refine intervalIntegral.integral_congr fun β _ ↦
      setIntegral_congr_fun measurableSet_ball fun a ha ↦ ?_
    · exact (hVU' _ _ (mem_ball_zero_iff.1 ha).le (h1m β)).symm
    · exact (hVU' _ _ (h1m β) (mem_ball_zero_iff.1 ha).le).symm
  have eTI : torusIntegral U 1 = T 1 :=
    intervalIntegral.integral_congr fun a _ ↦ intervalIntegral.integral_congr fun b _ ↦
      (hVU' _ _ (h1m a) (h1m b)).symm
  have hΦ : Φ₁ 1 + Φ₂ 1 ≤ 2 * π * M := by
    have j1 : Continuous fun β ↦ ∫ a in ball (0 : ℂ) 1, lap₁ w (a, circleMap 0 1 β) / 4 := by
      have := (continuousOn_setIntegral_ball (hc1.div_const 4) false).comp
        (continuous_const.prodMk continuous_id : Continuous fun β : ℝ ↦ ((1 : ℝ), β))
      simpa [Function.comp_def] using this
    have j2 : Continuous fun β ↦ ∫ a in ball (0 : ℂ) 1, lap₂ w (circleMap 0 1 β, a) / 4 := by
      have := (continuousOn_setIntegral_ball (hc2.div_const 4) true).comp
        (continuous_const.prodMk continuous_id : Continuous fun β : ℝ ↦ ((1 : ℝ), β))
      simpa [Function.comp_def] using this
    simp only [hΦ₁, hΦ₂, ite_eq_left zero_le_one]
    rw [← intervalIntegral.integral_add (j1.intervalIntegrable _ _) (j2.intervalIntegrable _ _)]
    refine (intervalIntegral.integral_mono_on (g := fun _ ↦ M) Real.two_pi_pos.le
      ((j1.add j2).intervalIntegrable _ _) intervalIntegrable_const fun β _ ↦ ?_).trans_eq
      (by simp)
    exact hM (circleMap 0 1 β, circleMap 0 1 β) ⟨by simp, by simp⟩
  rw [eCI, eTI]
  linarith

/-- The integral over the torus of a function with the values of Lemma 2.5 (and `θ₁₂ = 0`)
vanishes. -/
theorem torusIntegral_eq_zero_of_logPot {v : ℂ × ℂ → ℝ} {g₁ g₂ : ℂ × ℝ → ℝ} (hg₁c : Continuous g₁)
    (hg₂c : Continuous g₂)
    (hval : ∀ x y : ℝ, v (cis x, cis y) = π⁻¹ * (logPot g₁ x y + logPot g₂ y x)) :
    torusIntegral v 1 = 0 := by
  have e : torusIntegral v 1
      = ∫ x in (0)..(2 * π), ∫ y in (0)..(2 * π), π⁻¹ * (logPot g₁ x y + logPot g₂ y x) := by
    have hc : ∀ θ : ℝ, circleMap 0 1 θ = cis θ := fun θ ↦ by rw [cis]
    simp only [torusIntegral, hc, hval]
  have k1 : Continuous (Function.uncurry (logPot g₁)) := continuous_logPot hg₁c
  have k2 : Continuous (Function.uncurry fun x y : ℝ ↦ logPot g₂ y x) := by
    have h := (continuous_logPot hg₂c).comp continuous_swap
    exact h
  have l1 : ∀ x, Continuous fun y ↦ logPot g₁ x y := fun x ↦ Continuous.uncurry_left x k1
  have l2 : ∀ x, Continuous fun y ↦ logPot g₂ y x := fun x ↦ Continuous.uncurry_left x k2
  have m1 : Continuous fun x ↦ ∫ y in (0)..(2 * π), logPot g₁ x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' k1 0 (2 * π)
  have m2 : Continuous fun x ↦ ∫ y in (0)..(2 * π), logPot g₂ y x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' k2 0 (2 * π)
  have e2 : ∀ x, ∫ y in (0)..(2 * π), π⁻¹ * (logPot g₁ x y + logPot g₂ y x)
      = π⁻¹ * ((∫ y in (0)..(2 * π), logPot g₁ x y)
        + ∫ y in (0)..(2 * π), logPot g₂ y x) := by
    intro x
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((l1 x).intervalIntegrable _ _) ((l2 x).intervalIntegrable _ _)]
  rw [e]
  simp only [e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (m1.intervalIntegrable _ _) (m2.intervalIntegrable _ _)]
  have z1 : ∫ x in (0)..(2 * π), ∫ y in (0)..(2 * π), logPot g₁ x y = 0 := by
    rw [intervalIntegral_swap_of_continuousOn Real.two_pi_pos.le Real.two_pi_pos.le
      k1.continuousOn]
    simp [integral_logPot_eq_zero hg₁c]
  have z2 : ∫ x in (0)..(2 * π), ∫ y in (0)..(2 * π), logPot g₂ y x = 0 := by
    simp [integral_logPot_eq_zero hg₂c]
  rw [z1, z2, add_zero, mul_zero]

/-- The integral over the bidisc as the integral in the radius of the cross integrals. -/
theorem integral_eq_integral_mul_crossIntegral {U : ℂ × ℂ → ℝ}
    (hUc : ContinuousOn U (closedBall 0 1)) :
    (∫ z in ball (0 : ℂ × ℂ) 1, U z = ∫ t in (0 : ℝ)..1, t * crossIntegral U t) ∧
      IntervalIntegrable (fun t ↦ t * crossIntegral U t) volume 0 1 := by
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  rw [setIntegral_bidisc_eq_crossIntegral hUc]
  obtain ⟨V, hVc, hVU⟩ : ∃ V : ℂ × ℂ → ℝ, Continuous V ∧ EqOn V U (closedBall 0 1) := by
    obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_closedBall
      ⟨_, continuousOn_iff_continuous_domRestrict.1 hUc⟩
    exact ⟨V, V.continuous, fun z hz ↦ congrArg (fun f : C(closedBall (0 : ℂ × ℂ) 1, ℝ) ↦
      f ⟨z, hz⟩) hV⟩
  have hint : ∀ b : Bool, IntervalIntegrable (fun t ↦ t * ∫ s in (0)..(2 * π),
      ∫ a in ball (0 : ℂ) t, U (cond b (circleMap 0 t s, a) (a, circleMap 0 t s)))
      volume 0 1 := by
    intro b
    have hc0 : Continuous fun t : ℝ ↦ t * ∫ s in (0)..(2 * π), if 0 ≤ t then
        ∫ a in ball (0 : ℂ) t, V (cond b (circleMap 0 t s, a) (a, circleMap 0 t s)) else 0 :=
      continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t s ↦ if 0 ≤ t then ∫ a in ball (0 : ℂ) t,
          V (cond b (circleMap 0 t s, a) (a, circleMap 0 t s)) else 0)
        (continuousOn_setIntegral_ball hVc b) 0 (2 * π))
    refine (hc0.intervalIntegrable 0 1).congr fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [ite_eq_left ht.1.le]
    refine setIntegral_congr_fun measurableSet_ball fun a ha ↦ hVU ?_
    have h1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.1 ha).le.trans ht.2
    have h2 : ‖circleMap 0 t s‖ ≤ 1 := by
      rw [norm_circleMap_zero, abs_of_pos ht.1]; exact ht.2
    cases b
    · exact hmemc _ _ h1 h2
    · exact hmemc _ _ h2 h1
  have h1 := hint false
  have h2 := hint true
  simp only [Bool.cond_false, Bool.cond_true] at h1 h2
  have e : (fun t ↦ t * crossIntegral U t) = (fun t ↦ t * ∫ s in (0)..(2 * π),
      ∫ a in ball (0 : ℂ) t, U (a, circleMap 0 t s)) + fun t ↦ t * ∫ s in (0)..(2 * π),
      ∫ a in ball (0 : ℂ) t, U (circleMap 0 t s, a) := by
    funext t
    simp only [crossIntegral, mul_add, Pi.add_apply]
  rw [← intervalIntegral.integral_add h1 h2, e]
  exact ⟨rfl, h1.add h2⟩

end Tesi.Bounded

