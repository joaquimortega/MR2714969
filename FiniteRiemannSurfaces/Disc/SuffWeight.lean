/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffPotential
public import TauCeti.Analysis.Complex.PrescribedZeros

/-!
# Interpolation in the disc: the weight and its holomorphic function (blueprint M13, C6)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex InnerProductSpace AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian Real

namespace FRS.Disc

/-- A separated set has only finitely many points within distance `r` of a smaller disc. -/
private theorem exists_finset_far {δ r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : t < 1)
    {Λ : Set ℂ} (hΛ : Sep δ Λ) :
    ∃ L : Finset ℂ, ↑L ⊆ Λ ∧ ∀ z ∈ closedBall (0 : ℂ) t, ∀ l ∈ Λ, l ∉ L → r ≤ dd z l := by
  set r' := 2 * Real.artanh (max t 0) + r
  have hr'0 : 0 < r' := by
    have := Real.artanh_nonneg (le_max_right t 0)
    linarith
  have hfin := (ncard_le_pack hδ hr'0 hΛ (z := 0) (mem_ball_self one_pos)).1
  refine ⟨hfin.toFinset, by simp, fun z hz l hl hlL ↦ ?_⟩
  have hz' : ‖z‖ ≤ t := by simpa using hz
  have hz1 : ‖z‖ < 1 := hz'.trans_lt ht
  have h0 : r' ≤ dd 0 l := not_lt.1 fun h ↦ hlL (hfin.mem_toFinset.2 ⟨hl, h⟩)
  have htri := TauCeti.hyperbolicDist_triangle (z := 0) (w := l) (u := z) (mem_ball_self one_pos)
    (hΛ.1 hl) (mem_ball_zero_iff.2 hz1)
  have h1 : dd 0 z ≤ 2 * Real.artanh (max t 0) := by
    have h : TauCeti.hyperbolicDist 0 z = Real.artanh ‖z‖ := by
      rw [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_comm,
        TauCeti.pseudoHyperbolicExpr_def]
      simp
    rw [dd, h]
    have := Real.artanh_le_artanh (by linarith [norm_nonneg z]) (max_lt ht one_pos)
      (hz'.trans (le_max_left t 0))
    linarith
  simp only [dd] at h0 h1 ⊢
  linarith

/-- Around every point of the disc there is a disc which contains no other point of a separated
set. -/
private theorem exists_ball_inter_subset {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : Sep δ Λ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ 𝔻) : ∃ r > 0, closedBall z₀ r ⊆ 𝔻 ∧ Λ ∩ ball z₀ r ⊆ {z₀} := by
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hz₀)
  have hfin : (Λ ∩ closedBall z₀ r).Finite :=
    (hΛ.locFin hδ).2 _ hrD (isCompact_closedBall _ _)
  have h : ((Λ ∩ closedBall z₀ r) \ {z₀})ᶜ ∈ 𝓝 z₀ :=
    hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨min r s, lt_min hr hs, (closedBall_subset_closedBall (min_le_left _ _)).trans hrD,
    fun z hz ↦ ?_⟩
  by_contra hne
  exact hsub (ball_subset_ball (min_le_right _ _) hz.2)
    ⟨⟨hz.1, ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz.2)⟩, hne⟩

/-- A function which near every point of the disc agrees with a continuous function off the
separated set `Λ` has a continuous extension. -/
private theorem exists_continuousOn_extension {Λ : Set ℂ}
    {T : ℂ → ℝ} (hT : ∀ z₀ ∈ 𝔻, ∃ g : ℂ → ℝ, ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ ContinuousOn g U ∧
      Λ ∩ U ⊆ {z₀} ∧ ∀ z ∈ U, z ∉ Λ → T z = g z) :
    ∃ τ : ℂ → ℝ, ContinuousOn τ 𝔻 ∧ ∀ z ∈ 𝔻, z ∉ Λ → τ z = T z := by
  refine ⟨fun z ↦ limUnder (𝓝[≠] z) T, ?_⟩
  have key : ∀ z₀ ∈ 𝔻, ∃ g : ℂ → ℝ, ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ ContinuousOn g U ∧
      (∀ z ∈ U, limUnder (𝓝[≠] z) T = g z) ∧ ∀ z ∈ U, z ∉ Λ → T z = g z := by
    intro z₀ hz₀
    obtain ⟨g, U, hU, hzU, hg, hsub, heq⟩ := hT z₀ hz₀
    refine ⟨g, U, hU, hzU, hg, fun z hz ↦ ?_, heq⟩
    have hev : ∀ᶠ w in 𝓝[≠] z, g w = T w := by
      have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hz)
      have h2 : ∀ᶠ w in 𝓝[≠] z, w ≠ z₀ := by
        rcases eq_or_ne z z₀ with rfl | h
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
      filter_upwards [h1, h2] with w hw hw0
      exact (heq w hw fun h ↦ hw0 (hsub ⟨h, hw⟩)).symm
    exact (((hg.continuousAt (hU.mem_nhds hz)).mono_left nhdsWithin_le_nhds).congr' hev).limUnder_eq
  refine ⟨fun z₀ hz₀ ↦ ?_, fun z hz hzΛ ↦ ?_⟩
  · obtain ⟨g, U, hU, hzU, hg, hlim, -⟩ := key z₀ hz₀
    refine ((hg.continuousAt (hU.mem_nhds hzU)).congr ?_).continuousWithinAt
    filter_upwards [hU.mem_nhds hzU] with z hz
    exact (hlim z hz).symm
  · obtain ⟨g, U, -, hzU, -, hlim, heq⟩ := key z hz
    exact (hlim z hzU).trans (heq z hzU hzΛ).symm

/-- A holomorphic function on the disc with simple zeros exactly on a separated set. -/
private theorem exists_zeros {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : Sep δ Λ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F 𝔻 ∧ (∀ z ∈ 𝔻, F z = 0 ↔ z ∈ Λ) ∧
      (∀ z ∈ Λ, deriv F z ≠ 0) ∧
      ∀ z ∈ 𝔻, analyticOrderAt F z = (Λ.indicator (fun _ ↦ 1) z : ℕ) := by
  classical
  let m : Function.locallyFinsuppWithin 𝔻 ℕ :=
    { toFun := Λ.indicator fun _ ↦ 1
      supportWithinDomain' := Function.support_subset_iff'.2 fun z hz ↦
        indicator_of_notMem (fun h ↦ hz (hΛ.1 h)) _
      supportLocallyFiniteWithinDomain' := fun z hz ↦ by
        obtain ⟨r, hr, -, hsub⟩ := exists_ball_inter_subset hδ hΛ hz
        refine ⟨ball z r, ball_mem_nhds _ hr, (finite_singleton z).subset fun w hw ↦ ?_⟩
        exact hsub ⟨mem_of_indicator_ne_zero hw.2, hw.1⟩ }
  obtain ⟨F, hF, hord⟩ := TauCeti.exists_holomorphic_with_zero_orders isOpen_ball m
  have hord' : ∀ z ∈ 𝔻, analyticOrderAt F z = (Λ.indicator (fun _ ↦ 1) z : ℕ) := hord
  have han := hF.analyticOnNhd isOpen_ball
  refine ⟨F, hF, fun z hz ↦ ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩, fun z hz ↦ ?_, hord'⟩
  · by_contra h
    have h1 := hord' z hz
    rw [indicator_of_notMem h, Nat.cast_zero, (han z hz).analyticOrderAt_eq_zero] at h1
    exact h1 h0
  · have h1 := hord' z hz
    rw [indicator_of_mem h, Nat.cast_one] at h1
    exact apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [h1]; exact one_ne_zero)
  · have hzD := hΛ.1 hz
    have h1 := hord' z hzD
    rw [indicator_of_mem hz, Nat.cast_one] at h1
    have h0 : F z = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [h1]; exact one_ne_zero)
    have h2 := (han z hzD).analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at h2
    rw [h1] at h2
    have h3 : analyticOrderAt (deriv F) z = 0 := by
      cases hn : analyticOrderAt (deriv F) z with
      | top => rw [hn] at h2; simp at h2
      | coe n =>
        rw [hn] at h2
        have : n + 1 = 1 := by exact_mod_cast h2
        have : n = 0 := by omega
        rw [this, Nat.cast_zero]
    exact ((han z hzD).deriv.analyticOrderAt_eq_zero).1 h3

/-- A separated set is countable. -/
theorem countable_of_sep {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : Sep δ Λ) :
    Λ.Countable := by
  have : Λ ⊆ ⋃ n : ℕ, Λ ∩ closedBall (0 : ℂ) (1 - 1 / (n + 1)) := by
    intro z hz
    have hz1 := mem_ball_zero_iff.1 (hΛ.1 hz)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - ‖z‖ by linarith)
    exact mem_iUnion.2 ⟨n, hz, by rw [mem_closedBall_zero_iff]; linarith⟩
  refine (countable_iUnion fun n ↦ Finite.countable ?_).mono this
  refine (hΛ.locFin hδ).2 _ (closedBall_subset_ball ?_) (isCompact_closedBall _ _)
  exact sub_lt_self _ (by positivity)

/-- The sum over `Λ` of the radial potentials reduces to any finite set containing the points
within distance `R + 1`. -/
private theorem finsum_radialPotential_eq_sum {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) {p : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R + 1) (hp : IsRadialProfile p (Real.tanh ((R + 1) / 2) ^ 2)) {z : ℂ} (hz : z ∈ 𝔻)
    {L : Finset ℂ} (hLΛ : ↑L ⊆ Λ) (hL : ∀ l ∈ Λ, l ∉ L → R + 1 ≤ dd z l) :
    ∑ᶠ l ∈ Λ, radialPotential p (Real.tanh ((R + 1) / 2) ^ 2) (discInvolution l z) =
      ∑ l ∈ L, radialPotential p (Real.tanh ((R + 1) / 2) ^ 2) (discInvolution l z) := by
  refine finsum_mem_eq_sum_of_subset _ (fun l hl ↦ ?_) hLΛ
  by_contra hlL
  refine hl.2 (hp.radialPotential_eq_zero ?_)
  rw [norm_discInvolution_eq_tanh hz (hΛ hl.1)]
  exact tanh_sq_le_tanh_sq (by linarith) (by linarith [hL l hl.1 hlL])

/-- A finite sum of radial potentials is continuous on a part of the disc which avoids their
singularities. -/
private theorem continuousOn_sum_radialPotential {p : ℝ → ℝ} {b : ℝ} (hp : IsRadialProfile p b)
    {U : Set ℂ} (hU : U ⊆ 𝔻) (M : Finset ℂ) (hM : ∀ l ∈ M, l ∈ 𝔻 ∧ l ∉ U) :
    ContinuousOn (fun z ↦ ∑ l ∈ M, radialPotential p b (discInvolution l z)) U := by
  refine continuousOn_finsetSum _ fun l hl z hz ↦ ContinuousAt.continuousWithinAt ?_
  have hl1 := mem_ball_zero_iff.1 (hM l hl).1
  have hzD := hU hz
  have h0 : discInvolution l z ≠ 0 := fun h ↦ (hM l hl).2 <| by
    have := discInvolution_discInvolution hl1 (mem_ball_zero_iff.1 hzD).le
    rw [h, discInvolution_zero_right] at this
    exact this ▸ hz
  exact (hp.contDiffOn_radialPotential.continuousOn.continuousAt
    (isOpen_ne.mem_nhds h0)).comp (f := discInvolution l)
    ((differentiableOn_discInvolution hl1).continuousOn.continuousAt (isOpen_ball.mem_nhds hzD))

/-- The weight `τ` of C6: the extension of `φ + V - log ‖F‖ - 2 π ∑ G(φ_λ)`. -/
private theorem exists_tau {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {Λ : Set ℂ} (hΛ : Sep δ Λ)
    {p : ℝ → ℝ} (hp : IsRadialProfile p (Real.tanh ((R + 1) / 2) ^ 2)) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F 𝔻) (hF0 : ∀ z ∈ 𝔻, F z = 0 ↔ z ∈ Λ)
    (hF1 : ∀ z ∈ Λ, deriv F z ≠ 0) {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ 𝔻) :
    ∃ τ : ℂ → ℝ, ContinuousOn τ 𝔻 ∧ ∀ z ∈ 𝔻, z ∉ Λ → τ z = ψ z - Real.log ‖F z‖ -
      2 * π * ∑ᶠ l ∈ Λ, radialPotential p (Real.tanh ((R + 1) / 2) ^ 2) (discInvolution l z) := by
  set b := Real.tanh ((R + 1) / 2) ^ 2
  refine exists_continuousOn_extension (Λ := Λ) fun z₀ hz₀ ↦ ?_
  obtain ⟨r, hr, hrD, hsub⟩ := exists_ball_inter_subset hδ hΛ hz₀
  have hz₀1 := mem_ball_zero_iff.1 hz₀
  have hrD' : ball z₀ r ⊆ 𝔻 := ball_subset_closedBall.trans hrD
  obtain ⟨t, ht, htD⟩ := exists_lt_subset_ball isClosed_closedBall hrD
  obtain ⟨L, hLΛ, hL⟩ := exists_finset_far hδ (show 0 < R + 1 by linarith) ht hΛ
  have hS : ∀ z ∈ ball z₀ r, ∑ᶠ l ∈ Λ, radialPotential p b (discInvolution l z) =
      ∑ l ∈ L, radialPotential p b (discInvolution l z) := by
    intro z hz
    refine finsum_radialPotential_eq_sum hΛ.1 (by linarith) hp (hrD' hz) hLΛ fun l hl hlL ↦ ?_
    exact hL z (ball_subset_closedBall (htD (ball_subset_closedBall hz))) l hl hlL
  have hsum : ∀ M : Finset ℂ, ↑M ⊆ Λ → z₀ ∉ M →
      ContinuousOn (fun z ↦ ∑ l ∈ M, radialPotential p b (discInvolution l z)) (ball z₀ r) := by
    refine fun M hM hz₀M ↦ continuousOn_sum_radialPotential hp hrD' M fun l hl ↦
      ⟨hΛ.1 (hM hl), fun hlU ↦ hz₀M ?_⟩
    exact mem_singleton_iff.1 (hsub ⟨hM hl, hlU⟩) ▸ hl
  have hFc : ContinuousOn F (ball z₀ r) := hF.continuousOn.mono hrD'
  by_cases h : z₀ ∈ Λ
  swap
  · have hzΛ : ∀ z ∈ ball z₀ r, z ∉ Λ := fun z hz hzΛ ↦
      h (mem_singleton_iff.1 (hsub ⟨hzΛ, hz⟩) ▸ hzΛ)
    refine ⟨fun z ↦ ψ z - Real.log ‖F z‖ - 2 * π * ∑ l ∈ L, radialPotential p b
      (discInvolution l z), ball z₀ r, isOpen_ball, mem_ball_self hr, ?_, hsub,
      fun z hz _ ↦ by rw [hS z hz]⟩
    refine ((hψ.mono hrD').sub (hFc.norm.log fun z hz ↦ ?_)).sub
      (continuousOn_const.mul (hsum L hLΛ fun hc ↦ h (hLΛ hc)))
    exact norm_ne_zero_iff.2 fun h0 ↦ hzΛ z hz ((hF0 z (hrD' hz)).1 h0)
  have hFz₀ : F z₀ = 0 := (hF0 z₀ hz₀).2 h
  have hds : ContinuousOn (dslope F z₀) (ball z₀ r) :=
    (continuousOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).2
      ⟨hFc, hF.differentiableAt (isOpen_ball.mem_nhds hz₀)⟩
  have hF_eq : ∀ z, F z = (z - z₀) * dslope F z₀ z := fun z ↦ by
    rw [← smul_eq_mul, sub_smul_dslope, hFz₀, sub_zero]
  have hds0 : ∀ z ∈ ball z₀ r, dslope F z₀ z ≠ 0 := by
    intro z hz h0
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [dslope_same] at h0
      exact hF1 z h h0
    · have h1 : F z = 0 := by rw [hF_eq z, h0, mul_zero]
      exact hne (mem_singleton_iff.1 (hsub ⟨(hF0 z (hrD' hz)).1 h1, hz⟩))
  have hden : ∀ z ∈ ball z₀ r, 1 - conj z₀ * z ≠ 0 := fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hrD' hz) hz₀
  refine ⟨fun z ↦ ψ z - Real.log (‖dslope F z₀ z‖ * ‖1 - conj z₀ * z‖) +
      regularizedNegLog p b (‖discInvolution z₀ z‖ ^ 2) / 2 -
      2 * π * ∑ l ∈ L.erase z₀, radialPotential p b (discInvolution l z),
    ball z₀ r, isOpen_ball, mem_ball_self hr, ?_, hsub, fun z hz hzΛ ↦ ?_⟩
  · have hlog : ContinuousOn (fun z ↦ Real.log (‖dslope F z₀ z‖ * ‖1 - conj z₀ * z‖))
        (ball z₀ r) :=
      (hds.norm.mul (by fun_prop : Continuous fun z ↦ ‖1 - conj z₀ * z‖).continuousOn).log
        fun z hz ↦ mul_ne_zero (norm_ne_zero_iff.2 (hds0 z hz)) (norm_ne_zero_iff.2 (hden z hz))
    have hreg : ContinuousOn (fun z ↦ regularizedNegLog p b (‖discInvolution z₀ z‖ ^ 2))
        (ball z₀ r) :=
      hp.contDiff_regularizedNegLog.continuous.comp_continuousOn
        (((differentiableOn_discInvolution hz₀1).continuousOn.mono hrD').norm.pow 2)
    exact (((hψ.mono hrD').sub hlog).add (hreg.div_const 2)).sub (continuousOn_const.mul
      (hsum _ (fun l hl ↦ hLΛ (Finset.mem_of_mem_erase hl)) (Finset.notMem_erase _ _)))
  · have hne : z ≠ z₀ := fun e ↦ hzΛ (e ▸ h)
    have hz₀L : z₀ ∈ L := by
      by_contra hc
      have h1 := hL z₀ (ball_subset_closedBall (htD (mem_closedBall_self hr.le))) z₀ h hc
      linarith [dd_self z₀]
    have hG0 : 2 * π * radialPotential p b (discInvolution z₀ z) =
        -Real.log ‖discInvolution z₀ z‖ -
          regularizedNegLog p b (‖discInvolution z₀ z‖ ^ 2) / 2 := by
      have := Real.pi_ne_zero
      rw [radialPotential, Real.log_pow]
      push_cast
      field_simp
      ring
    have hφn : ‖discInvolution z₀ z‖ = ‖z - z₀‖ / ‖1 - conj z₀ * z‖ := by
      rw [discInvolution, norm_div, norm_sub_rev]
    have hz0 : ‖z - z₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    have h1 : ‖dslope F z₀ z‖ ≠ 0 := norm_ne_zero_iff.2 (hds0 z hz)
    have h2 : ‖1 - conj z₀ * z‖ ≠ 0 := norm_ne_zero_iff.2 (hden z hz)
    dsimp only
    rw [hS z hz, ← Finset.add_sum_erase L _ hz₀L, mul_add, hG0, hφn, hF_eq z, norm_mul,
      Real.log_mul hz0 h1, Real.log_mul h1 h2, Real.log_div hz0 h2]
    ring

/-- The weak Laplacian of the weight `τ` of C6. -/
private theorem integral_tau_mul_laplacian {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {Λ : Set ℂ}
    (hΛ : Sep δ Λ) {q : ℝ → ℝ} (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2))
    (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDW c C φ μ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F 𝔻)
    (hord : ∀ z ∈ 𝔻, analyticOrderAt F z = (Λ.indicator (fun _ ↦ 1) z : ℕ)) {τ : ℂ → ℝ}
    (hτ : ∀ z ∈ 𝔻, z ∉ Λ → τ z = φ z + Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z - Real.log ‖F z‖ -
      2 * π * ∑ᶠ l ∈ Λ, radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2)
        (discInvolution l z))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    ∃ L : Finset ℂ, ↑L ⊆ Λ ∧ (∀ z ∈ tsupport χ, ∀ l ∈ Λ, l ∉ L → R + 1 ≤ dd z l) ∧
      ∫ z, τ z * Δ χ z = ∫ z, χ z *
        (((∫ w in 𝔻, qk q z w ∂μ) - 2 * π * ∑ l ∈ L, qk q z l) /
          ∫ y, q (‖y‖ ^ 2) ∂areaDisc) ∂areaDisc := by
  set b := Real.tanh ((R + 1) / 2) ^ 2 with hb
  set a := ∫ y, q (‖y‖ ^ 2) ∂areaDisc with ha
  obtain ⟨t, ht, hKt⟩ := exists_lt_subset_ball (isClosed_tsupport χ) hs
  obtain ⟨L, hLΛ, hL⟩ := exists_finset_far hδ (show 0 < R + 1 by linarith) ht hΛ
  have hKc : ∀ z ∈ tsupport χ, z ∈ closedBall (0 : ℂ) t := fun z hz ↦
    ball_subset_closedBall (hKt hz)
  refine ⟨L, hLΛ, fun z hz ↦ hL z (hKc z hz), ?_⟩
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc : Continuous (Δ χ) := hχ2.continuous_laplacian
  have hΔs : HasCompactSupport (Δ χ) := hc.laplacian
  have hΔK : tsupport (Δ χ) ⊆ tsupport χ := TauCeti.tsupport_laplacian_subset χ
  have hΔt : tsupport (Δ χ) ⊆ 𝔻 := hΔK.trans hs
  have hV := averagedPotential_bounds hR hp h
  rw [← hb] at hV
  -- the four terms
  have h1 := integrable_mul_of_continuousOn_disc h.weight.continuousOn hΔc hΔs hΔt
  have h2 := integrable_mul_of_continuousOn_disc hV.1 hΔc hΔs hΔt
  have hlm := isWeakLogModulus_log_norm isOpen_ball (hF.analyticOnNhd isOpen_ball) hord
  have h3 : Integrable fun z ↦ Real.log ‖F z‖ * Δ χ z :=
    ((hlm.locallyIntegrableOn.integrableOn_compact_subset hΔt hΔs).mul_continuousOn
      hΔc.continuousOn hΔs).integrable_of_forall_notMem_eq_zero fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h4 : ∀ l ∈ L, Integrable fun z ↦ radialPotential (prof q) b (discInvolution l z) * Δ χ z :=
    fun l hl ↦ integrable_potential_mul hp (hΛ.1 (hLΛ hl)) hΔc hΔs hΔt
  have h4' := integrable_finsetSum L h4
  have hΛc := countable_of_sep hδ hΛ
  have hsplit : ∫ z, τ z * Δ χ z = ∫ z, (φ z * Δ χ z + Vq q b μ z * Δ χ z -
      Real.log ‖F z‖ * Δ χ z -
      2 * π * ∑ l ∈ L, radialPotential (prof q) b (discInvolution l z) * Δ χ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hΛc.ae_notMem volume] with z hz
    by_cases h0 : Δ χ z = 0
    · simp [h0]
    have hzK : z ∈ tsupport χ := hΔK (subset_tsupport _ h0)
    have hzD := hs hzK
    have hS : ∑ᶠ l ∈ Λ, radialPotential (prof q) b (discInvolution l z) =
        ∑ l ∈ L, radialPotential (prof q) b (discInvolution l z) :=
      finsum_radialPotential_eq_sum hΛ.1 (by linarith) hp hzD hLΛ (hL z (hKc z hzK))
    rw [hτ z hzD hz, hS, ← Finset.sum_mul]
    ring
  have h12 : Integrable fun z ↦ φ z * Δ χ z + Vq q b μ z * Δ χ z := h1.add h2
  have h123 : Integrable fun z ↦ φ z * Δ χ z + Vq q b μ z * Δ χ z - Real.log ‖F z‖ * Δ χ z :=
    h12.sub h3
  rw [hsplit, integral_sub h123 (h4'.const_mul _), integral_sub h12 h3, integral_add h1 h2,
    integral_const_mul, integral_finsetSum L h4,
    h.weight.integral_mul_laplacian χ hχ hc hs, integral_Vq_mul_laplacian hR hp hq hq0 h hχ hc hs,
    hlm.integral_mul_laplacian χ hχ hc hs, ← ha]
  have hχμ : ∫ w in 𝔻, χ w ∂μ = ∫ w, χ w ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hw (hs h)
  have hzeros : ∑ᶠ z, (Λ.indicator (fun _ ↦ 1) z : ℕ) * χ z = ∑ l ∈ L, χ l := by
    have e : ∀ z, ((Λ.indicator (fun _ ↦ 1) z : ℕ) : ℝ) * χ z = Λ.indicator χ z := fun z ↦ by
      by_cases hz : z ∈ Λ <;> simp [hz]
    simp only [e]
    rw [← finsum_mem_def]
    refine finsum_mem_eq_sum_of_subset _ (fun l hl ↦ ?_) hLΛ
    by_contra hlL
    have h0 := hL l (hKc l (subset_tsupport _ hl.2)) l hl.1 hlL
    linarith [dd_self l]
  have hC4 : ∀ l ∈ L, ∫ z, radialPotential (prof q) b (discInvolution l z) * Δ χ z =
      (∫ z, χ z * qk q z l / a ∂areaDisc) - χ l := fun l hl ↦
    integral_potential_mul_laplacian hp (hΛ.1 (hLΛ hl)) hχ hc hs
  rw [hzeros, hχμ, Finset.sum_congr rfl hC4, Finset.sum_sub_distrib]
  -- integrability for the area of the disc
  have hM : Integrable (fun z ↦ χ z * ((∫ w in 𝔻, qk q z w ∂μ) / a)) areaDisc :=
    integrable_mul_average hp hq hq0 h hχ.continuous hc hs
  have hk : ∀ l ∈ L, Integrable (fun z ↦ χ z * qk q z l / a) areaDisc := fun l _ ↦ by
    exact (integrable_mul_qk hq hχ.continuous hc hs l).div_const _
  have e : (fun z ↦ χ z * (((∫ w in 𝔻, qk q z w ∂μ) - 2 * π * ∑ l ∈ L, qk q z l) / a)) =
      fun z ↦ χ z * ((∫ w in 𝔻, qk q z w ∂μ) / a) - 2 * π * ∑ l ∈ L, χ z * qk q z l / a := by
    funext z
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [e, integral_sub hM ((integrable_finsetSum L hk).const_mul _), integral_const_mul,
    integral_finsetSum L hk]
  ring

/-- The density of the Riesz measure of `τ` in C6 lies between `c ε / 2` and `C`. -/
private theorem density_bounds {q : ℝ → ℝ} {b : ℝ} (hp : IsRadialProfile (prof q) b)
    (hq0 : ∀ x, 0 ≤ q x) {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) {z : ℂ} (hz : z ∈ 𝔻) {S : ℝ≥0∞}
    (hS : S ≤ ENNReal.ofReal (1 - ε / 2) *
      ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) / ENNReal.ofReal (2 * π))) :
    S ≠ ∞ ∧ (∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) ≠ ∞ ∧
      c * ε / 2 ≤ ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ).toReal - 2 * π * S.toReal) /
        (∫ y, q (‖y‖ ^ 2) ∂areaDisc) ∧
      ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ).toReal - 2 * π * S.toReal) /
        (∫ y, q (‖y‖ ^ 2) ∂areaDisc) ≤ C := by
  set a := ∫ y, q (‖y‖ ^ 2) ∂areaDisc
  set I := ∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ
  have ha0 : 0 < a := lt_of_le_of_ne (integral_nonneg fun _ ↦ hq0 _)
    (integral_ne_zero_of_isRadialProfile_prof hp).symm
  have hIC : I ≤ C * ENNReal.ofReal a := lintegral_qk_le hp hq0 h hz
  have hItop : I ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hIC
  have hcI : c * ENNReal.ofReal a ≤ I := by
    have h1 : (c • areaDisc).restrict 𝔻 ≤ μ.restrict 𝔻 := Measure.restrict_mono subset_rfl h.lower
    refine le_trans (le_of_eq ?_) (lintegral_mono' h1 le_rfl)
    have hae : ∀ᵐ w ∂areaDisc, w ∈ 𝔻 := by
      rw [areaDisc]
      exact Measure.ae_smul_measure ae_mem_ball_hyperbolicArea _
    rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem hae, lintegral_smul_measure,
      (lintegral_qk_areaDisc hp hq0 hz).2, ENNReal.smul_def, smul_eq_mul]
  have hπ := Real.pi_pos
  have h2π : (ENNReal.ofReal (2 * π)).toReal = 2 * π := ENNReal.toReal_ofReal (by positivity)
  have hrhs : ENNReal.ofReal (1 - ε / 2) * (I / ENNReal.ofReal (2 * π)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top hItop (ENNReal.ofReal_pos.2 (by positivity)).ne')
  have hStop : S ≠ ∞ := ne_top_of_le_ne_top hrhs hS
  have hsR := ENNReal.toReal_mono hrhs hS
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith), h2π] at hsR
  have h1 : I.toReal ≤ C * a := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hIC
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal ha0.le] at this
  have h2 : c * a ≤ I.toReal := by
    have := ENNReal.toReal_mono hItop hcI
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal ha0.le] at this
  have h3 : 2 * π * S.toReal ≤ (1 - ε / 2) * I.toReal := by
    have := mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * π by positivity)
    refine this.trans_eq ?_
    field_simp
  refine ⟨hStop, hItop, ?_, ?_⟩
  · rw [le_div_iff₀ ha0]
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
  · rw [div_le_iff₀ ha0]
    have : 0 ≤ S.toReal := ENNReal.toReal_nonneg
    nlinarith

/-- Measurability of a density of the form of the one of `τ` in C6. -/
private theorem measurable_density {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) (ν : Measure ℂ)
    [SFinite ν] {Λ : Set ℂ} (hΛ : Λ.Countable) (k d : ℝ≥0∞) :
    Measurable fun z ↦ ((∫⁻ w, f (z, w) ∂ν) - k * ∑' l : Λ, f (z, l)) / d := by
  have : Countable Λ := hΛ.to_subtype
  have h2 : Measurable fun z ↦ ∑' l : Λ, f (z, l) :=
    Measurable.tsum fun l : Λ ↦ hf.comp (measurable_prodMk_right (y := l.val))
  exact (hf.lintegral_prod_right'.sub (measurable_const.mul h2)).div_const _

/-- The two bounds for `‖F‖` in C6. -/
private theorem norm_bounds {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 < R) {Λ : Set ℂ} (hΛ : Sep δ Λ)
    {q : ℝ → ℝ} (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {F : ℂ → ℂ}
    (hF0 : ∀ z ∈ 𝔻, F z = 0 ↔ z ∈ Λ) {φ V τ : ℂ → ℝ} {B : ℝ}
    (hV : ∀ z ∈ 𝔻, 0 ≤ V z ∧ V z ≤ B) (hB : 0 ≤ B)
    (hτ : ∀ z ∈ 𝔻, z ∉ Λ → τ z = φ z + V z - Real.log ‖F z‖ -
      2 * π * ∑ᶠ l ∈ Λ, radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2)
        (discInvolution l z)) :
    (∀ z ∈ 𝔻, ‖F z‖ ≤ Real.exp (B + pack δ (R + 1) * hh (δ / 8)) * Real.exp (φ z - τ z)) ∧
      ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ / 8 ≤ dd z l) →
        (Real.exp (B + pack δ (R + 1) * hh (δ / 8)))⁻¹ * Real.exp (φ z - τ z) ≤ ‖F z‖ := by
  set b := Real.tanh ((R + 1) / 2) ^ 2
  set H := hh (δ / 8) with hH
  set N := pack δ (R + 1)
  have hlogF : ∀ z ∈ 𝔻, z ∉ Λ → F z ≠ 0 ∧ Real.log ‖F z‖ = φ z - τ z + V z -
      2 * π * ∑ᶠ l ∈ Λ, radialPotential (prof q) b (discInvolution l z) := by
    intro z hz hzΛ
    refine ⟨fun h0 ↦ hzΛ ((hF0 z hz).1 h0), ?_⟩
    have := hτ z hz hzΛ
    linarith
  have hG : ∀ z ∈ 𝔻, z ∉ Λ → ∀ l ∈ Λ, 0 ≤ radialPotential (prof q) b (discInvolution l z) := by
    intro z hz hzΛ l hl
    refine hp.radialPotential_nonneg fun h0 ↦ hzΛ ?_
    have := discInvolution_discInvolution (mem_ball_zero_iff.1 (hΛ.1 hl))
      (mem_ball_zero_iff.1 hz).le
    rw [h0, discInvolution_zero_right] at this
    exact this ▸ hl
  have hH0 : 0 ≤ H := by
    have h1 : 0 < Real.tanh (δ / 8 / 2) := tanh_pos_of_pos (by positivity)
    exact neg_nonneg.2 (Real.log_nonpos h1.le (Real.tanh_lt_one _).le)
  have hN0 : 0 ≤ N := div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨fun z hz ↦ ?_, fun z hz hfar ↦ ?_⟩
  · by_cases hzΛ : z ∈ Λ
    · rw [(hF0 z hz).2 hzΛ, norm_zero]
      positivity
    obtain ⟨hFz, e⟩ := hlogF z hz hzΛ
    have hS : 0 ≤ ∑ᶠ l ∈ Λ, radialPotential (prof q) b (discInvolution l z) :=
      finsum_nonneg fun l ↦ finsum_nonneg fun hl ↦ hG z hz hzΛ l hl
    rw [← Real.exp_add, ← Real.exp_log (norm_pos_iff.2 hFz)]
    refine Real.exp_le_exp.2 ?_
    have := (hV z hz).2
    have := mul_nonneg (show 0 ≤ 2 * π by positivity) hS
    have := mul_nonneg hN0 hH0
    linarith
  · have hzΛ : z ∉ Λ := fun hzΛ ↦ by
      have h1 := hfar z hzΛ
      linarith [dd_self z]
    obtain ⟨hFz, e⟩ := hlogF z hz hzΛ
    have hA := ncard_le_pack hδ (show 0 < R + 1 by linarith) hΛ hz
    have hS : ∑ᶠ l ∈ Λ, radialPotential (prof q) b (discInvolution l z) =
        ∑ l ∈ hA.1.toFinset, radialPotential (prof q) b (discInvolution l z) := by
      refine finsum_radialPotential_eq_sum hΛ.1 (by linarith) hp hz (by simp) fun l hl hlL ↦ ?_
      exact not_lt.1 fun h ↦ hlL (hA.1.mem_toFinset.2 ⟨hl, h⟩)
    have hGle : ∀ l ∈ hA.1.toFinset,
        radialPotential (prof q) b (discInvolution l z) ≤ (2 * π)⁻¹ * H := by
      intro l hl
      have hlΛ := (hA.1.mem_toFinset.1 hl).1
      refine (radialPotential_le_gR hp hz (hΛ.1 hlΛ)).trans ?_
      refine mul_le_mul_of_nonneg_left (max_le hH0 ?_) (by positivity)
      have h1 : 0 < Real.tanh (δ / 8 / 2) := tanh_pos_of_pos (by positivity)
      have h2 : Real.tanh (δ / 8 / 2) ≤ Real.tanh (dd z l / 2) := by
        have := tanh_sq_le_tanh_sq (x := δ / 8 / 2) (y := dd z l / 2) (by positivity)
          (by linarith [hfar l hlΛ])
        refine le_of_sq_le_sq this ?_
        rw [← norm_discInvolution_eq_tanh hz (hΛ.1 hlΛ)]
        exact norm_nonneg _
      have h3 := Real.log_le_log h1 h2
      have h4 : Real.log (Real.tanh ((R + 1) / 2)) ≤ 0 := by
        have h5 : 0 ≤ Real.tanh ((R + 1) / 2) := (tanh_pos_of_pos (by linarith)).le
        exact Real.log_nonpos h5 (Real.tanh_lt_one _).le
      simp only [hH, hh]
      linarith
    have hSle : 2 * π * ∑ᶠ l ∈ Λ, radialPotential (prof q) b (discInvolution l z) ≤ N * H := by
      rw [hS]
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hGle)
        (show 0 ≤ 2 * π by positivity)
      rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hA.1] at h1
      refine h1.trans ?_
      have e1 : 2 * π * (((Λ ∩ {w | dd z w < R + 1}).ncard : ℝ) * ((2 * π)⁻¹ * H)) =
          ((Λ ∩ {w | dd z w < R + 1}).ncard : ℝ) * H := by
        field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right hA.2 hH0
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_log (norm_pos_iff.2 hFz)]
    refine Real.exp_le_exp.2 ?_
    have := (hV z hz).1
    linarith

/-- For a kernel supported within distance `R + 1`, the sum over `Λ` of its values reduces to
any finite set containing the points within that distance. -/
private theorem toReal_tsum_qk {q : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R + 1) (hq0 : ∀ x, 0 ≤ q x)
    (hqb : ∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2, q x = 0) {Λ : Set ℂ} {L : Finset ℂ} (hLΛ : ↑L ⊆ Λ)
    {z : ℂ} (hL : ∀ l ∈ Λ, l ∉ L → R + 1 ≤ dd z l) :
    (∑' l : Λ, ENNReal.ofReal (qk q z l)).toReal = ∑ l ∈ L, qk q z l := by
  have h1 : ∑' l : Λ, ENNReal.ofReal (qk q z l) = ∑ l ∈ L, ENNReal.ofReal (qk q z l) := by
    rw [tsum_subtype Λ fun l ↦ ENNReal.ofReal (qk q z l), tsum_eq_sum (s := L)]
    · exact Finset.sum_congr rfl fun l hl ↦ indicator_of_mem (hLΛ hl) _
    · intro l hl
      by_cases hlΛ : l ∈ Λ
      · rw [indicator_of_mem hlΛ, qk, hqb, ENNReal.ofReal_zero]
        exact tanh_sq_le_tanh_sq (by linarith) (by linarith [hL l hlΛ hl])
      · exact indicator_of_notMem hlΛ _
  rw [h1, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun l _ ↦ ENNReal.toReal_ofReal (hq0 _)

/-- The Riesz measure of the weight `τ` of C6 has a density with respect to the hyperbolic area
which lies between `ε c / 2` and `C`, so that `τ` is again a weight with comparable Laplacian. -/
private theorem exists_isDW_tau {c C ε : ℝ≥0} (hc : 0 < c) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 < R)
    {Λ : Set ℂ} (hΛ : Sep δ Λ) {q : ℝ → ℝ}
    (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) (hqc : Continuous q)
    (hq0 : ∀ x, 0 ≤ q x) (hqb : ∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2, q x = 0) {φ : ℂ → ℝ}
    {μ : Measure ℂ} (h : IsDW c C φ μ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F 𝔻)
    (hord : ∀ z ∈ 𝔻, analyticOrderAt F z = (Λ.indicator (fun _ ↦ 1) z : ℕ)) {τ : ℂ → ℝ}
    (hτc : ContinuousOn τ 𝔻)
    (hτ : ∀ z ∈ 𝔻, z ∉ Λ → τ z = φ z + Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z - Real.log ‖F z‖ -
      2 * π * ∑ᶠ l ∈ Λ, radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2)
        (discInvolution l z))
    (hε : 0 < ε) (hε' : ε < 1)
    (hker : ∀ z ∈ 𝔻, ∑' l : Λ, ENNReal.ofReal (qk q z l) ≤ ENNReal.ofReal (1 - ε / 2) *
      ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) / ENNReal.ofReal (2 * π))) :
    ∃ ω : Measure ℂ, IsDW (ε * c / 2) C τ ω := by
  have hεR : (0 : ℝ) < ε := hε
  have hεR1 : (ε : ℝ) < 1 := by exact_mod_cast hε'
  set b := Real.tanh ((R + 1) / 2) ^ 2
  set a := ∫ y, q (‖y‖ ^ 2) ∂areaDisc with ha
  set ρ : ℂ → ℝ≥0∞ := fun z ↦ ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) -
    ENNReal.ofReal (2 * π) * ∑' l : Λ, ENNReal.ofReal (qk q z l)) / ENNReal.ofReal a
  have ha0 : 0 < a := lt_of_le_of_ne (integral_nonneg fun _ ↦ hq0 _)
    (integral_ne_zero_of_isRadialProfile_prof hp).symm
  have := h.weight.sigmaFinite isOpen_ball
  have hρm : Measurable ρ := measurable_density (measurable_qk hqc).ennreal_ofReal (μ.restrict 𝔻)
    (countable_of_sep hδ hΛ) _ _
  have hρv : ∀ z ∈ 𝔻,
      ρ z = ENNReal.ofReal (((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ).toReal -
        2 * π * (∑' l : Λ, ENNReal.ofReal (qk q z l)).toReal) / a) ∧
      ENNReal.ofReal (ε * c / 2 : ℝ≥0) ≤ ρ z ∧ ρ z ≤ C := by
    intro z hz
    obtain ⟨hS, hI, hlow, hup⟩ := density_bounds hp hq0 h hεR hεR1 hz
      (hker z hz)
    rw [← ha] at hlow hup
    have e : ρ z = ENNReal.ofReal (((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ).toReal -
        2 * π * (∑' l : Λ, ENNReal.ofReal (qk q z l)).toReal) / a) := by
      rw [ENNReal.ofReal_div_of_pos ha0, ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity), ENNReal.ofReal_toReal hI,
        ENNReal.ofReal_toReal hS]
    refine ⟨e, ?_, ?_⟩
    · rw [e]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hlow)
      push_cast
      ring
    · rw [e, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hup
  have hae : ∀ᵐ z ∂areaDisc, z ∈ 𝔻 := by
    rw [areaDisc]
    exact Measure.ae_smul_measure ae_mem_ball_hyperbolicArea _
  set ω := areaDisc.withDensity ρ with hω
  have hup : ω ≤ C • areaDisc := by
    refine (withDensity_mono (g := fun _ ↦ (C : ℝ≥0∞))
      (hae.mono fun z hz ↦ (hρv z hz).2.2)).trans_eq ?_
    rw [withDensity_const]
    rfl
  have hlow : (ε * c / 2) • areaDisc ≤ ω := by
    refine le_trans (le_of_eq ?_) (withDensity_mono
      (f := fun _ ↦ ((ε * c / 2 : ℝ≥0) : ℝ≥0∞)) (hae.mono fun z hz ↦ ?_))
    · rw [withDensity_const]
      rfl
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact (hρv z hz).2.1
  have hweight : IsSubharmonicWeight 𝔻 τ ω := by
    refine ⟨hτc, fun K hK hKc ↦ ?_, ?_, fun χ hχ hc' hs ↦ ?_⟩
    · refine (hup K).trans_lt ?_
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (areaDisc_lt_top hKc hK)
    · exact withDensity_absolutelyContinuous _ _ (show areaDisc 𝔻ᶜ = 0 from mem_ae_iff.1 hae)
    obtain ⟨L, hLΛ, hL, heq⟩ := integral_tau_mul_laplacian hδ hR0 hΛ hp hqc hq0 h hF hord hτ
      hχ hc' hs
    rw [heq, hω, integral_withDensity_eq_integral_toReal_smul hρm
      (hae.mono fun z hz ↦ ((hρv z hz).2.2.trans_lt ENNReal.coe_lt_top))]
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    by_cases h0 : χ z = 0
    · simp [h0]
    have hzK : z ∈ tsupport χ := subset_tsupport _ h0
    have hM : ∫ w in 𝔻, qk q z w ∂μ =
        (∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ hq0 _)
        ((measurable_qk hqc).comp (measurable_prodMk_left (x := z))).aestronglyMeasurable
    have hS : (∑' l : Λ, ENNReal.ofReal (qk q z l)).toReal = ∑ l ∈ L, qk q z l :=
      toReal_tsum_qk (by linarith) hq0 hqb hLΛ (hL z hzK)
    obtain ⟨e, hlo, -⟩ := hρv z hz
    have h0' : 0 ≤ ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ).toReal -
        2 * π * (∑' l : Λ, ENNReal.ofReal (qk q z l)).toReal) / a := by
      refine le_of_lt (ENNReal.ofReal_pos.1 (e ▸ lt_of_lt_of_le ?_ hlo))
      refine ENNReal.ofReal_pos.2 ?_
      have : 0 < ε * c / 2 := div_pos (mul_pos hε hc) two_pos
      exact_mod_cast this
    dsimp only
    rw [e, ENNReal.toReal_ofReal h0', hS, hM, smul_eq_mul, mul_comm]
  exact ⟨ω, hweight, hlow, hup⟩

/-- A holomorphic function with simple zeros exactly on `Λ`, comparable to `e ^ (φ - τ)`
away from `Λ`, where `τ` is again a weight with comparable Laplacian. -/
theorem exists_zeros_comparable (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0} (hε : 0 < ε)
    (hε' : ε < 1) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ C₆ > (0 : ℝ), ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∃ (F : ℂ → ℂ) (τ : ℂ → ℝ) (ω : Measure ℂ), IsDW (ε * c / 2) C τ ω ∧ DifferentiableOn ℂ F 𝔻 ∧
        (∀ z ∈ 𝔻, F z = 0 ↔ z ∈ Λ) ∧ (∀ z ∈ Λ, deriv F z ≠ 0) ∧
        (∀ z ∈ 𝔻, ‖F z‖ ≤ C₆ * Real.exp (φ z - τ z)) ∧
        ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ / 8 ≤ dd z l) → C₆⁻¹ * Real.exp (φ z - τ z) ≤ ‖F z‖ := by
  have hεR : (0 : ℝ) < ε := hε
  have hεR1 : (ε : ℝ) < 1 := by exact_mod_cast hε'
  obtain ⟨R₀, hR₀, hC2⟩ := exists_density_smooth_kernel c C hc hδ hεR hεR1
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hR2 : 2 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  obtain ⟨θ, hθ, hker⟩ := hC2 R hR
  obtain ⟨q, hq, hq0, hqa, hqb, hq1, hq2⟩ := exists_smooth_kernel hR2 hθ.1 hθ.2
  set b := Real.tanh ((R + 1) / 2) ^ 2 with hb
  have hx₀ : (0 : ℝ) < Real.tanh (1 / 8) ^ 2 := by
    have := tanh_sq_lt_tanh_sq (x := 0) (y := 1 / 8) le_rfl (by norm_num)
    simpa using this
  have hbI : b ∈ Ioo (Real.tanh (1 / 8) ^ 2) 1 :=
    ⟨tanh_sq_lt_tanh_sq (by norm_num) (by linarith), Real.tanh_sq_lt_one _⟩
  have hne : ∃ x, q x ≠ 0 := by
    refine ⟨Real.tanh (1 / 2 / 2) ^ 2, (lt_of_lt_of_le ?_ (hq1 (1 / 2) le_rfl).1).ne'⟩
    have h1 : Real.tanh (1 / 2 / 2) ^ 2 < Real.tanh (R / 2) ^ 2 :=
      tanh_sq_lt_tanh_sq (by norm_num) (by linarith)
    have h2 : ∀ x : ℝ, 0 < x → 0 < Real.tanh x := fun _ ↦ tanh_pos_of_pos
    have h3 := sq_lt_sq.1 h1
    rw [abs_of_pos (h2 _ (by norm_num)), abs_of_pos (h2 _ (by positivity))] at h3
    exact lt_max_of_lt_right (sub_pos.2 (Real.log_lt_log (h2 _ (by norm_num)) h3))
  have hp : IsRadialProfile (prof q) b := isRadialProfile_prof hq hq0 hx₀ hbI hqa hqb hne
  have hqc := hq.continuous
  set B := 2 * C * Real.log (Real.cosh ((R + 1) / 2))
  set H := hh (δ / 8)
  set N := pack δ (R + 1)
  refine ⟨Real.exp (B + N * H), Real.exp_pos _, fun φ μ h Λ hΛ hdens ↦ ?_⟩
  obtain ⟨F, hF, hF0, hF1, hord⟩ := exists_zeros hδ hΛ
  have hV := averagedPotential_bounds hR0 hp h
  rw [← hb] at hV
  obtain ⟨τ, hτc, hτ⟩ := exists_tau hδ hR0 hΛ hp hF hF0 hF1
    (ψ := fun z ↦ φ z + Vq q b μ z) (h.weight.continuousOn.add hV.1)
  obtain ⟨ω, hω⟩ := exists_isDW_tau hc hδ hR0 hΛ hp hqc hq0 hqb h hF hord hτc hτ hε hε'
    (hker q hq0 hqb hq1 hq2 φ μ h Λ hΛ hdens)
  refine ⟨F, τ, ω, hω, hF, hF0, hF1, ?_⟩
  exact norm_bounds hδ hR0 hΛ hp hF0 (fun z hz ↦ ⟨(hV.2 z hz).1, (hV.2 z hz).2⟩)
    (mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))) hτ

end FRS.Disc
