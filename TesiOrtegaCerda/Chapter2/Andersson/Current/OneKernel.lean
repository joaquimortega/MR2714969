/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Identities

/-!
# Andersson's formula for currents: the one-variable kernels

A kernel `a ζ z` is *admissible* of order `p` if for every `r < 1` the integral
`∫_{|z| ≤ r} |a ζ z| dm(z)` is bounded by `C (1 - |ζ|²)^p` and `ζ ↦ a ζ ·` is continuous in
`L¹(|z| ≤ r)`. This file has the general tools (blueprint `M50_GeneralData.md`, step C1).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

/-- `ζ ↦ a ζ ·` is continuous in `L¹` of the closed disc of radius `r`. -/
def L1Cont (r : ℝ) (a : ℂ → ℂ → ℂ) : Prop :=
  ∀ ζ₀ ∈ disc, Tendsto (fun ζ ↦ ∫⁻ z in closedBall (0 : ℂ) r, ‖a ζ z - a ζ₀ z‖ₑ) (𝓝 ζ₀) (𝓝 0)

/-- An admissible kernel of order `p`. -/
structure NiceKer (a : ℂ → ℂ → ℂ) (p : ℕ) : Prop where
  /-- The kernel is measurable. -/
  meas : Measurable (Function.uncurry a)
  /-- The weighted bound. -/
  bound : ∀ r, 0 ≤ r → r < 1 → ∃ C : ℝ≥0, ∀ ζ ∈ disc,
    ∫⁻ z in closedBall (0 : ℂ) r, ‖a ζ z‖ₑ ≤ C * ENNReal.ofReal (rho ζ ^ p)
  /-- Continuity in `L¹`. -/
  cont : ∀ r, 0 ≤ r → r < 1 → L1Cont r a

lemma norm_lt_one_of_mem_disc {ζ : ℂ} (h : ζ ∈ disc) : ‖ζ‖ < 1 := mem_ball_zero_iff.1 h

/-- `|1 - ζ̄ z| ≥ 1 - r`. -/
lemma le_norm_one_sub {ζ z : ℂ} {r : ℝ} (hζ : ζ ∈ disc) (hz : z ∈ closedBall (0 : ℂ) r) :
    1 - r ≤ ‖1 - conj ζ * z‖ := by
  have h1 : ‖conj ζ * z‖ ≤ r := by
    rw [norm_mul, RCLike.norm_conj]
    have hz' := mem_closedBall_zero_iff.1 hz
    nlinarith [norm_nonneg ζ, norm_nonneg z, norm_lt_one_of_mem_disc hζ]
  have h2 := norm_sub_norm_le (1 : ℂ) (conj ζ * z)
  rw [norm_one] at h2
  linarith

lemma one_sub_ne_zero' {ζ z : ℂ} {r : ℝ} (hr : r < 1) (hζ : ζ ∈ disc)
    (hz : z ∈ closedBall (0 : ℂ) r) : 1 - conj ζ * z ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (le_norm_one_sub hζ hz))

/-- The general bound: a pointwise estimate with a locally integrable function of `z - ζ`. -/
lemma bound_of_le {a : ℂ → ℂ → ℂ} {p : ℕ} {r C : ℝ} (hr : r < 1) (hC : 0 ≤ C) {M : ℂ → ℝ}
    (hMi : IntegrableOn M (closedBall 0 2))
    (h : ∀ ζ ∈ disc, ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) r),
      ‖a ζ z‖ ≤ C * rho ζ ^ p * M (z - ζ)) :
    ∃ C' : ℝ≥0, ∀ ζ ∈ disc,
      ∫⁻ z in closedBall (0 : ℂ) r, ‖a ζ z‖ₑ ≤ C' * ENNReal.ofReal (rho ζ ^ p) := by
  set I : ℝ≥0∞ := ∫⁻ w in closedBall (0 : ℂ) 2, ‖M w‖ₑ with hI
  have hIt : I ≠ ∞ := hMi.2.ne
  refine ⟨C.toNNReal * I.toNNReal, fun ζ hζ ↦ ?_⟩
  have hρ : 0 ≤ rho ζ ^ p := pow_nonneg (rho_pos hζ).le _
  have h1 : ∫⁻ z in closedBall (0 : ℂ) r, ‖M (z - ζ)‖ₑ ≤ I := by
    rw [hI, ← lintegral_indicator measurableSet_closedBall,
      ← lintegral_indicator measurableSet_closedBall,
      ← lintegral_sub_right_eq_self ((closedBall (0 : ℂ) 2).indicator fun w ↦ ‖M w‖ₑ) ζ]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · have h2 : z - ζ ∈ closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        have := norm_sub_le z ζ
        linarith [norm_lt_one_of_mem_disc hζ]
      rw [indicator_of_mem hz, indicator_of_mem h2]
    · rw [indicator_of_notMem hz]
      exact zero_le
  calc ∫⁻ z in closedBall (0 : ℂ) r, ‖a ζ z‖ₑ
      ≤ ∫⁻ z in closedBall (0 : ℂ) r, ENNReal.ofReal (C * rho ζ ^ p) * ‖M (z - ζ)‖ₑ := by
        refine lintegral_mono_ae ((h ζ hζ).mono fun z hz ↦ ?_)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hz.trans
          (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)))
    _ = ENNReal.ofReal (C * rho ζ ^ p) * ∫⁻ z in closedBall (0 : ℂ) r, ‖M (z - ζ)‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * rho ζ ^ p) * I := mul_le_mul_right h1 _
    _ = (C.toNNReal * I.toNNReal : ℝ≥0) * ENNReal.ofReal (rho ζ ^ p) := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hIt, ENNReal.ofReal_mul hC]
        rw [ENNReal.ofReal]
        ring

/-- A kernel continuous up to the boundary of the disc in `z` is continuous in `L¹`. -/
lemma l1Cont_of_continuousOn {r : ℝ} {c : ℂ → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry c) (disc ×ˢ closedBall 0 r))
    (hm : Measurable (Function.uncurry c)) : L1Cont r c := by
  intro ζ₀ hζ₀
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hζ₀)
  have hK : IsCompact (closedBall ζ₀ δ ×ˢ closedBall (0 : ℂ) r) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono hsub Subset.rfl))
  have h0 : ∫⁻ _ in closedBall (0 : ℂ) r, (0 : ℝ≥0∞) = 0 := by simp
  rw [← h0]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun _ ↦ ENNReal.ofReal (B + B)) (Eventually.of_forall fun ζ ↦ ?_) ?_ ?_ ?_
  · exact ((hm.comp measurable_prodMk_left).sub (hm.comp measurable_prodMk_left)).eNorm
  · filter_upwards [closedBall_mem_nhds ζ₀ hδ] with ζ hζ
    refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (hB (ζ, z) ⟨hζ, hz⟩)
      (hB (ζ₀, z) ⟨mem_closedBall_self hδ.le, hz⟩)))
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  · refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_
    have h1 : ContinuousAt (fun ζ ↦ c ζ z) ζ₀ :=
      (hc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ζ (hζ : ζ ∈ disc) ↦ ⟨hζ, hz⟩).continuousAt (isOpen_ball.mem_nhds hζ₀)
    have h2 := (h1.tendsto.sub (tendsto_const_nhds (x := c ζ₀ z))).eNorm
    simpa using h2

/-- Translations are continuous in `L¹`. -/
lemma tendsto_lintegral_translate {M : ℂ → ℂ} (hM : Integrable M) (ζ₀ : ℂ) :
    Tendsto (fun ζ ↦ ∫⁻ z, ‖M (z - ζ) - M (z - ζ₀)‖ₑ) (𝓝 ζ₀) (𝓝 0) := by
  have hL : MemLp M 1 volume := memLp_one_iff_integrable.2 hM
  let g : C(ℂ, C(ℂ, ℂ)) := ContinuousMap.curry ⟨fun q : ℂ × ℂ ↦ q.2 - q.1, by fun_prop⟩
  have hg : ∀ ζ, MeasurePreserving (g ζ) volume volume := fun ζ ↦
    measurePreserving_sub_right volume ζ
  have h1 : Continuous fun ζ ↦ Lp.compMeasurePreserving (g ζ) (hg ζ) (hL.toLp M) :=
    continuous_const.compMeasurePreservingLp g.continuous hg ENNReal.one_ne_top
  have h2 := tendsto_iff_edist_tendsto_0.1 (h1.tendsto ζ₀)
  refine h2.congr fun ζ ↦ ?_
  rw [Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  have e : ∀ η, (Lp.compMeasurePreserving (g η) (hg η) (hL.toLp M) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ M (z - η) := fun η ↦
    (Lp.coeFn_compMeasurePreserving _ _).trans ((hg η).quasiMeasurePreserving.ae_eq_comp
      hL.coeFn_toLp)
  refine lintegral_congr_ae ?_
  filter_upwards [e ζ, e ζ₀] with z hz hz0
  rw [Pi.sub_apply, hz, hz0]

/-- A continuous factor times a locally integrable function of `z - ζ` is continuous in `L¹`. -/
lemma l1Cont_mul {r : ℝ} (hr : r < 1) {c : ℂ → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry c) (disc ×ˢ closedBall 0 r))
    (hcm : Measurable (Function.uncurry c)) {N : ℂ → ℂ} (hN : Measurable N)
    (hNi : IntegrableOn N (closedBall 0 3)) : L1Cont r fun ζ z ↦ c ζ z * N (z - ζ) := by
  intro ζ₀ hζ₀
  set M : ℂ → ℂ := (closedBall (0 : ℂ) 3).indicator N
  have hMm : Measurable M := hN.indicator measurableSet_closedBall
  have hMi : Integrable M := hNi.integrable_indicator measurableSet_closedBall
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hζ₀)
  have hK : IsCompact (closedBall ζ₀ δ ×ˢ closedBall (0 : ℂ) r) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono hsub Subset.rfl))
  set I : ℝ≥0∞ := ∫⁻ w, ‖M w‖ₑ
  have hI : I ≠ ∞ := hMi.2.ne
  have hNM : ∀ ζ ∈ disc, ∀ z ∈ closedBall (0 : ℂ) r, N (z - ζ) = M (z - ζ) := by
    intro ζ hζ z hz
    refine (indicator_of_mem ?_ _).symm
    rw [mem_closedBall_zero_iff] at hz ⊢
    have := norm_sub_le z ζ
    linarith [norm_lt_one_of_mem_disc hζ]
  have hsq : Tendsto (fun ζ ↦ (∫⁻ z in closedBall (0 : ℂ) r, ‖c ζ z - c ζ₀ z‖ₑ * ‖M (z - ζ)‖ₑ)
      + ENNReal.ofReal B * ∫⁻ z, ‖M (z - ζ) - M (z - ζ₀)‖ₑ) (𝓝 ζ₀) (𝓝 0) := by
    have t1 : Tendsto (fun ζ ↦ ∫⁻ z in closedBall (0 : ℂ) r, ‖c ζ z - c ζ₀ z‖ₑ * ‖M (z - ζ)‖ₑ)
        (𝓝 ζ₀) (𝓝 0) := by
      have hu : UniformContinuousOn (Function.uncurry c) (closedBall ζ₀ δ ×ˢ closedBall 0 r) :=
        hK.uniformContinuousOn_of_continuous (hc.mono (prod_mono hsub Subset.rfl))
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
      obtain ⟨η, hη, hηI⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * I ≤ ε := by
        have h : Tendsto (fun η : ℝ ↦ ENNReal.ofReal η * I) (𝓝[>] 0) (𝓝 0) := by
          have h' := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
            (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))))
            (Or.inr hI)
          simpa using h'
        obtain ⟨η, h1, h2⟩ := ((h.eventually_le_const hε).and self_mem_nhdsWithin).exists
        exact ⟨η, h2, h1⟩
      obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
      filter_upwards [closedBall_mem_nhds ζ₀ hδ, ball_mem_nhds ζ₀ hd] with ζ hζ hζd
      calc ∫⁻ z in closedBall (0 : ℂ) r, ‖c ζ z - c ζ₀ z‖ₑ * ‖M (z - ζ)‖ₑ
          ≤ ∫⁻ z in closedBall (0 : ℂ) r, ENNReal.ofReal η * ‖M (z - ζ)‖ₑ := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall).mono
              fun z hz ↦ mul_le_mul_left ?_ _)
            rw [← ofReal_norm, ← dist_eq_norm]
            refine ENNReal.ofReal_le_ofReal (H (ζ, z) ⟨hζ, hz⟩ (ζ₀, z)
              ⟨mem_closedBall_self hδ.le, hz⟩ ?_).le
            rw [Prod.dist_eq, dist_self]
            exact max_lt hζd hd
        _ ≤ ∫⁻ z, ENNReal.ofReal η * ‖M (z - ζ)‖ₑ := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal η * I := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_right_eq_self (fun w ↦ ‖M w‖ₑ) ζ]
        _ ≤ ε := hηI
    have t2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B)
      (tendsto_lintegral_translate hMi ζ₀) (Or.inr ENNReal.ofReal_ne_top)
    simpa using t1.add t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [isOpen_ball.mem_nhds hζ₀] with ζ hζ
  have hm1 : Measurable fun z ↦ ‖c ζ z - c ζ₀ z‖ₑ * ‖M (z - ζ)‖ₑ :=
    ((hcm.comp measurable_prodMk_left).sub (hcm.comp measurable_prodMk_left)).eNorm.mul
      (hMm.comp (measurable_id.sub_const ζ)).eNorm
  calc ∫⁻ z in closedBall (0 : ℂ) r, ‖c ζ z * N (z - ζ) - c ζ₀ z * N (z - ζ₀)‖ₑ
      ≤ ∫⁻ z in closedBall (0 : ℂ) r, (‖c ζ z - c ζ₀ z‖ₑ * ‖M (z - ζ)‖ₑ
          + ENNReal.ofReal B * ‖M (z - ζ) - M (z - ζ₀)‖ₑ) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_)
        have e : c ζ z * N (z - ζ) - c ζ₀ z * N (z - ζ₀)
            = (c ζ z - c ζ₀ z) * M (z - ζ) + c ζ₀ z * (M (z - ζ) - M (z - ζ₀)) := by
          rw [hNM ζ hζ z hz, hNM ζ₀ hζ₀ z hz]
          ring
        rw [e]
        refine (eNorm_add_le _ _).trans ?_
        rw [eNorm_mul, eNorm_mul]
        refine add_le_add le_rfl (mul_le_mul_left ?_ _)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hB (ζ₀, z) ⟨mem_closedBall_self hδ.le, hz⟩)
    _ = (∫⁻ z in closedBall (0 : ℂ) r, ‖c ζ z - c ζ₀ z‖ₑ * ‖M (z - ζ)‖ₑ)
          + ENNReal.ofReal B * ∫⁻ z in closedBall (0 : ℂ) r, ‖M (z - ζ) - M (z - ζ₀)‖ₑ := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

end Tesi.Andersson
