/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.Ohsawa
import AnalysisToolkit.Weights.Averages
import AnalysisToolkit.Weights.Mollifier
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution

/-!
# Regularization of a weight with `Δ̃ψ ≥ δ` in the sense of distributions

The tools for Theorem 3.5 of chapter 3 for general subharmonic weights
(`blueprint/M40_Complements.md`, C4).

`Tesi.Chapter3.HasInvLapGE ψ δ` says that `ψ` is locally integrable on `𝔻` and that
`Δ̃ψ ≥ δ` in the sense of distributions.  The mollifications `moll ψ s = ψ ⋆ k_s` (with the radial
kernel `k_s` of `AnalysisToolkit`, supported in the disc of radius `s`) are smooth, satisfy the
inequality with a slightly smaller constant on smaller discs, increase with `s` (for separated
scales) and lie above `ψ` almost everywhere.
-/

open MeasureTheory Metric Set Filter AnalysisToolkit BOC
open scoped Topology Laplacian Convolution

noncomputable section

namespace Tesi.Chapter3

/-- `ψ` is a **subharmonic weight on `𝔻` with `Δ̃ψ ≥ δ`**: `ψ` is locally integrable on `𝔻` and
`(1 - |z|²)² ∂∂̄ψ ≥ δ` in the sense of distributions, that is
`δ ∫ χ / (1 - |z|²)² ≤ ∫ ψ ∂∂̄χ` for every smooth `χ ≥ 0` with compact support in `𝔻`
(`∂∂̄ = BOC.lap`, one quarter of the standard Laplacian).  Only the class of `ψ` modulo null sets
matters. -/
structure HasInvLapGE (ψ : ℂ → ℝ) (δ : ℝ) : Prop where
  /-- The weight is locally integrable on the disc. -/
  locallyIntegrableOn : LocallyIntegrableOn ψ 𝔻
  /-- The inequality `Δ̃ψ ≥ δ`, tested against nonnegative test functions. -/
  le_integral : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ 𝔻 →
    (∀ z, 0 ≤ χ z) → δ * ∫ z, χ z / (1 - ‖z‖ ^ 2) ^ 2 ≤ ∫ z, ψ z * lap χ z

/-- The mollification `ψ ⋆ k_s` of `ψ` at scale `s`. -/
def moll (ψ : ℂ → ℝ) (s : ℝ) (z : ℂ) : ℝ := ∫ w, ψ w * mollifierKernel s (z - w)

/-- `moll` as a convolution. -/
theorem moll_eq_convolution (ψ : ℂ → ℝ) (s : ℝ) :
    moll ψ s = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel s := rfl

/-- The kernel is radial, hence even. -/
theorem mollifierKernel_sub_comm (s : ℝ) (z w : ℂ) :
    mollifierKernel s (z - w) = mollifierKernel s (w - z) := by
  have h : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
  change radialKernel (averagingProfile (s ^ 2 / 4) (s ^ 2)) (z - w) =
    radialKernel (averagingProfile (s ^ 2 / 4) (s ^ 2)) (w - z)
  simp only [radialKernel, h]

/-- `moll` with the kernel written first. -/
theorem moll_eq_integral_kernel_mul (ψ : ℂ → ℝ) (s : ℝ) (z : ℂ) :
    moll ψ s z = ∫ w, mollifierKernel s (w - z) * ψ w := by
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only
  rw [mollifierKernel_sub_comm, mul_comm]

/-- `ψ` cut off outside the closed disc of radius `R`. -/
def cut (ψ : ℂ → ℝ) (R : ℝ) : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator ψ

/-- The cut weight is integrable. -/
theorem integrable_cut {ψ : ℂ → ℝ} (hψ : LocallyIntegrableOn ψ 𝔻) {R : ℝ} (hR : R < 1) :
    Integrable (cut ψ R) :=
  (hψ.integrableOn_compact_subset (closedBall_subset_ball hR)
    (isCompact_closedBall 0 R)).integrable_indicator measurableSet_closedBall

/-- Cutting the weight does not change the mollification well inside the disc. -/
theorem moll_cut {ψ : ℂ → ℝ} {R s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) :
    moll (cut ψ R) s z = moll ψ s z := by
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · simp only [cut, indicator_of_mem hw]
  · have : s ≤ ‖z - w‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hw
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    simp only [mollifierKernel_eq_zero hs this, mul_zero]

/-- The mollification of an integrable function is smooth. -/
theorem contDiff_moll {f : ℂ → ℝ} (hf : Integrable f) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (moll f s) := by
  rw [moll_eq_convolution]
  exact (hasCompactSupport_mollifierKernel hs).contDiff_convolution_right _
    hf.locallyIntegrable (contDiff_mollifierKernel s)

/-- The Laplacian falls on the kernel. -/
theorem laplacian_moll {f : ℂ → ℝ} (hf : Integrable f) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Δ (moll f s) z = ∫ w, f w * Δ (mollifierKernel s) (z - w) := by
  rw [moll_eq_convolution, (hasCompactSupport_mollifierKernel hs).laplacian_convolution_right _
    hf.locallyIntegrable ((contDiff_mollifierKernel s).of_le (WithTop.coe_le_coe.2 le_top))]
  rfl

/-- Support of the translated kernel. -/
theorem tsupport_mollifierKernel_sub_subset {s : ℝ} (hs : 0 < s) (z : ℂ) :
    tsupport (fun w ↦ mollifierKernel s (z - w)) ⊆ closedBall z s := by
  refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra h
  exact hw (mollifierKernel_eq_zero hs (not_le.1 h).le)

/-- The Laplacian of `w ↦ k_s (z - w)` is that of `k_s`, at the point `z - w`. -/
theorem laplacian_mollifierKernel_sub (s : ℝ) (z w : ℂ) :
    Δ (fun w ↦ mollifierKernel s (z - w)) w = Δ (mollifierKernel s) (z - w) := by
  have h : ∀ x : ℂ, Δ (fun w ↦ mollifierKernel s (w - x)) =
      fun w ↦ Δ (mollifierKernel s) (w - x) := by
    intro x
    funext w
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_comp_sub]
  have hfun : (fun w ↦ mollifierKernel s (z - w)) = fun w ↦ mollifierKernel s (w - z) :=
    funext fun w ↦ mollifierKernel_sub_comm s z w
  have hsym : ∀ a : ℂ, mollifierKernel s (-a) = mollifierKernel s a := fun a ↦ by
    have := mollifierKernel_sub_comm s 0 a
    rwa [zero_sub, sub_zero] at this
  have hneg : Δ (mollifierKernel s) (w - z) = Δ (mollifierKernel s) (z - w) := by
    have h0 : (fun a ↦ mollifierKernel s (LinearIsometryEquiv.neg ℝ a)) = mollifierKernel s :=
      funext hsym
    have h1 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right
      (LinearIsometryEquiv.neg ℝ (E := ℂ)) (mollifierKernel s)) (z - w)
    rw [show mollifierKernel s ∘ LinearIsometryEquiv.neg ℝ (E := ℂ) = mollifierKernel s
      from h0] at h1
    rw [h1]
    simp
  rw [hfun, h z]
  exact hneg

/-- The distributional inequality tested against the translated kernel. -/
theorem le_lap_moll {ψ : ℂ → ℝ} {δ : ℝ} (h : HasInvLapGE ψ δ) {R s : ℝ} (hR : R < 1)
    (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) :
    δ * ∫ w, mollifierKernel s (z - w) / (1 - ‖w‖ ^ 2) ^ 2 ≤ lap (moll (cut ψ R) s) z := by
  have hsub : closedBall z s ⊆ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hts := tsupport_mollifierKernel_sub_subset hs z
  have key := h.le_integral (fun w ↦ mollifierKernel s (z - w))
    ((contDiff_mollifierKernel s).comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z s)
      ((subset_tsupport _).trans hts))
    (hts.trans (hsub.trans (closedBall_subset_ball hR)))
    (fun w ↦ mollifierKernel_nonneg hs _)
  refine key.trans_eq ?_
  rw [lap, laplacian_moll (integrable_cut h.locallyIntegrableOn hR) hs,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hΔ := laplacian_mollifierKernel_sub s z w
  simp only [lap, hΔ]
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [cut, indicator_of_mem hw]
    ring
  · have h0 : Δ (mollifierKernel s) (z - w) = 0 := by
      rw [← hΔ]
      exact TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hw (hsub (hts h'))
    rw [h0]
    ring

/-- Lower bound for the average of `(1 - |w|²)⁻²`. -/
theorem le_integral_kernel_div {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s < 1) :
    1 / (1 - ‖z‖ ^ 2 + 2 * s) ^ 2 ≤
      ∫ w, mollifierKernel s (z - w) / (1 - ‖w‖ ^ 2) ^ 2 := by
  have hts := tsupport_mollifierKernel_sub_subset hs z
  have hsub : closedBall z s ⊆ 𝔻 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have := norm_sub_norm_le w z
    linarith
  have hk : Continuous fun w ↦ mollifierKernel s (z - w) :=
    (contDiff_mollifierKernel s).continuous.comp (continuous_const.sub continuous_id)
  have h1 : ∫ w, mollifierKernel s (z - w) = 1 := by
    simp_rw [mollifierKernel_sub_comm s z]
    exact integral_mollifierKernel_sub hs z
  have hint : Integrable fun w ↦ mollifierKernel s (z - w) / (1 - ‖w‖ ^ 2) ^ 2 := by
    have h0 : IntegrableOn (fun w ↦ mollifierKernel s (z - w) / (1 - ‖w‖ ^ 2) ^ 2)
        (closedBall z s) :=
      (hk.continuousOn.div ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn
        fun w hw ↦ pow_ne_zero 2 (one_sub_normSq_pos (hsub hw)).ne').integrableOn_compact
          (isCompact_closedBall z s)
    refine h0.integrable_of_forall_notMem_eq_zero fun w hw ↦ ?_
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hw
    simp only [mollifierKernel_eq_zero hs hw.le, zero_div]
  have hint1 : Integrable fun w ↦ mollifierKernel s (z - w) :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall z s) ((subset_tsupport _).trans hts))
  calc 1 / (1 - ‖z‖ ^ 2 + 2 * s) ^ 2
      = ∫ w, mollifierKernel s (z - w) * (1 / (1 - ‖z‖ ^ 2 + 2 * s) ^ 2) := by
        rw [integral_mul_const, h1, one_mul]
    _ ≤ _ := by
        refine integral_mono (hint1.mul_const _) hint fun w ↦ ?_
        by_cases hw : s ≤ ‖z - w‖
        · simp [mollifierKernel_eq_zero hs hw]
        have hwD : w ∈ 𝔻 := hsub (by
          rw [mem_closedBall, dist_comm, dist_eq_norm]; exact (not_le.1 hw).le)
        have hpos := one_sub_normSq_pos hwD
        have h2 : ‖z‖ - s ≤ ‖w‖ := by
          have := norm_sub_norm_le z w
          linarith [not_le.1 hw]
        have h3 : 1 - ‖w‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 + 2 * s := by
          rcases le_or_gt s ‖z‖ with h4 | h4
          · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 h4) h2 2, sq_nonneg s]
          · nlinarith [norm_nonneg z, sq_nonneg ‖w‖]
        simp only
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (mollifierKernel_nonneg hs _) (pow_pos hpos 2)
          (pow_le_pow_left₀ hpos.le h3 2)

/-- The inequality `Δ̃ ≥ δ` for the mollification, with a loss which tends to `1` as `s → 0`. -/
theorem le_invLap_moll_cut {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ) {R s : ℝ}
    (hR : R < 1) (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) :
    δ * ((1 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2 + 2 * s)) ^ 2 ≤ invLap (moll (cut ψ R) s) z := by
  have h1 := le_integral_kernel_div hs (hz.trans_lt hR)
  have h2 := (mul_le_mul_of_nonneg_left h1 hδ).trans (le_lap_moll h hR hs hz)
  rw [invLap]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - ‖z‖ ^ 2)))
  rw [div_pow]
  ring

/-- On a smaller disc the mollification is `C²` and satisfies `Δ̃ ≥ δ`, up to the loss. -/
theorem contDiffOn_moll_and_le_invLap {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ)
    {ρ s : ℝ} (hs : 0 < s) (hρs : ρ + s < 1) :
    ContDiffOn ℝ 2 (moll ψ s) (ball 0 ρ) ∧
      ∀ z ∈ ball (0 : ℂ) ρ,
        δ * ((1 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2 + 2 * s)) ^ 2 ≤ invLap (moll ψ s) z := by
  have hz' : ∀ z ∈ ball (0 : ℂ) ρ, ‖z‖ + s ≤ ρ + s := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    linarith
  have heq : EqOn (moll ψ s) (moll (cut ψ (ρ + s)) s) (ball 0 ρ) := fun z hz ↦
    (moll_cut hs (hz' z hz)).symm
  refine ⟨(((contDiff_moll (integrable_cut h.locallyIntegrableOn hρs) hs).of_le
    (WithTop.coe_le_coe.2 le_top)).contDiffOn).congr heq, fun z hz ↦ ?_⟩
  refine (le_invLap_moll_cut hδ h hρs hs (hz' z hz)).trans_eq ?_
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [invLap, invLap, lap, lap, (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]

/-! ### Monotonicity in the scale -/

/-- Convolution of two kernels commutes. -/
theorem mollifierKernel_convolution_comm (s t : ℝ) :
    mollifierKernel s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel t =
      mollifierKernel t ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel s := by
  conv_lhs => rw [← convolution_flip]
  congr 1
  ext
  simp

/-- Associativity of convolution with two compactly supported continuous kernels. -/
theorem convolution_assoc_mul {f k l : ℂ → ℝ} (hf : Integrable f) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hl : Continuous l) (hlc : HasCompactSupport l) (z : ℂ) :
    ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] l) z =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (k ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] l)) z := by
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hkc
  have hli : Integrable l := hl.integrable_of_hasCompactSupport hlc
  refine convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun a b c ↦ by
      simp [mul_assoc]) hf.aestronglyMeasurable hki.aestronglyMeasurable
    hli.aestronglyMeasurable ?_ ?_ ?_
  · exact Eventually.of_forall fun y ↦
      hkc.convolutionExists_right _ hf.locallyIntegrable hk y
  · exact Eventually.of_forall fun y ↦
      hlc.norm.convolutionExists_right _ hki.norm.locallyIntegrable hl.norm y
  · exact (hkc.norm.convolution _ hlc.norm).convolutionExists_right _ hf.norm.locallyIntegrable
      (hlc.norm.continuous_convolution_right _ hki.norm.locallyIntegrable hl.norm) z

/-- Two mollifications as one convolution. -/
theorem moll_moll_eq_convolution {f : ℂ → ℝ} (hf : Integrable f) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (z : ℂ) :
    moll (moll f s) t z = (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (mollifierKernel s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifierKernel t)) z := by
  rw [moll_eq_convolution, moll_eq_convolution]
  exact convolution_assoc_mul hf (contDiff_mollifierKernel s).continuous
    (hasCompactSupport_mollifierKernel hs) (contDiff_mollifierKernel t).continuous
    (hasCompactSupport_mollifierKernel ht) z

/-- Mollifications commute. -/
theorem moll_moll_comm {f : ℂ → ℝ} (hf : Integrable f) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (z : ℂ) : moll (moll f s) t z = moll (moll f t) s z := by
  rw [moll_moll_eq_convolution hf hs ht, moll_moll_eq_convolution hf ht hs,
    mollifierKernel_convolution_comm]

/-- For a continuous subharmonic weight the averages increase with the scale. -/
theorem moll_le_moll_of_weight {Ω : Set ℂ} {v : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight Ω v μ) (hΩ : IsOpen Ω) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s / 2)
    {z : ℂ} (hz : closedBall z s ⊆ Ω) : moll v t z ≤ moll v s z := by
  have hs : 0 < s := by linarith
  have hpt := isRadialProfile_mollifier ht
  have hps := isRadialProfile_mollifier hs
  have hzs : closedBall z √(s ^ 2) ⊆ Ω := by rwa [Real.sqrt_sq hs.le]
  have hzt : closedBall z √(t ^ 2) ⊆ Ω := by
    rw [Real.sqrt_sq ht.le]
    exact (closedBall_subset_closedBall (by linarith)).trans hz
  have es := h.integral_radialKernel_mul_sub hΩ hps hzs
  have et := h.integral_radialKernel_mul_sub hΩ hpt hzt
  have hmono : ∫ ζ, radialPotential (averagingProfile (t ^ 2 / 4) (t ^ 2)) (t ^ 2) (ζ - z) ∂μ ≤
      ∫ ζ, radialPotential (averagingProfile (s ^ 2 / 4) (s ^ 2)) (s ^ 2) (ζ - z) ∂μ := by
    refine integral_mono (h.integrable_radialPotential_sub hΩ hpt hzt)
      (h.integrable_radialPotential_sub hΩ hps hzs) fun ζ ↦ ?_
    have hanti := regularizedNegLog_averagingProfile_anti (a₁ := t ^ 2 / 4) (b₁ := t ^ 2)
      (a₂ := s ^ 2 / 4) (b₂ := s ^ 2) (by positivity) (by nlinarith [pow_pos ht 2])
      (by nlinarith [pow_pos hs 2]) (by nlinarith [pow_le_pow_left₀ ht.le hts 2])
      (‖ζ - z‖ ^ 2)
    have hπ : (0 : ℝ) ≤ (4 * Real.pi)⁻¹ := by positivity
    simp only [radialPotential]
    nlinarith [mul_le_mul_of_nonneg_left hanti hπ]
  rw [moll_eq_integral_kernel_mul, moll_eq_integral_kernel_mul]
  change (∫ w, radialKernel (averagingProfile (t ^ 2 / 4) (t ^ 2)) (w - z) * v w) ≤
    ∫ w, radialKernel (averagingProfile (s ^ 2 / 4) (s ^ 2)) (w - z) * v w
  linarith

/-- Mollifications of a continuous function converge pointwise. -/
theorem tendsto_moll_of_continuous {g : ℂ → ℝ} (hg : Continuous g) (z : ℂ) :
    Tendsto (fun u ↦ moll g u z) (𝓝[>] 0) (𝓝 (g z)) := by
  simp_rw [moll_eq_integral_kernel_mul]
  exact tendsto_integral_mollifierKernel_mul one_pos
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall z 1)) hg.continuousAt

/-- The mollifications of a subharmonic weight increase with the (separated) scales. -/
theorem moll_le_moll {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ) {s t : ℝ}
    (ht : 0 < t) (hts : t ≤ s / 2) {z : ℂ} (hz : ‖z‖ + s + t < 1) :
    moll ψ t z ≤ moll ψ s z := by
  have hs : 0 < s := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - (‖z‖ + s + t)) / 3 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖z‖ + s + t + 2 * η := ⟨_, rfl⟩
  have hR : R < 1 := by rw [hRdef, hη]; linarith
  have hf := integrable_cut h.locallyIntegrableOn hR
  have key : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      moll (moll (cut ψ R) t) u z ≤ moll (moll (cut ψ R) s) u z := by
    filter_upwards [Ioo_mem_nhdsGT hη0] with u hu
    have hv : ContDiffOn ℝ 2 (moll (cut ψ R) u) (ball 0 (‖z‖ + s + η)) :=
      ((contDiff_moll hf hu.1).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    have hpos : ∀ w ∈ ball (0 : ℂ) (‖z‖ + s + η), 0 ≤ Δ (moll (cut ψ R) u) w := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      have hwu : ‖w‖ + u ≤ R := by rw [hRdef]; linarith [hu.2]
      have h1 := le_invLap_moll_cut hδ h hR hu.1 hwu
      have h2 : 0 < (1 - ‖w‖ ^ 2) ^ 2 :=
        pow_pos (one_sub_normSq_pos (mem_ball_zero_iff.2 (by linarith [hu.1]))) 2
      have h3 : 0 ≤ invLap (moll (cut ψ R) u) w :=
        le_trans (mul_nonneg hδ (sq_nonneg _)) h1
      have h4 := nonneg_of_mul_nonneg_right h3 h2
      rw [lap] at h4
      linarith
    have hw := isSubharmonicWeight_of_contDiffOn isOpen_ball hv hpos
    have := moll_le_moll_of_weight hw isOpen_ball ht hts (z := z)
      (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))
    rwa [moll_moll_comm hf hu.1 ht, moll_moll_comm hf hu.1 hs] at this
  have h1 := tendsto_moll_of_continuous (contDiff_moll hf ht).continuous z
  have h2 := tendsto_moll_of_continuous (contDiff_moll hf hs).continuous z
  have hle := le_of_tendsto_of_tendsto h1 h2 key
  rwa [moll_cut ht (by rw [hRdef]; linarith), moll_cut hs (by rw [hRdef]; linarith)] at hle

/-! ### Almost everywhere convergence -/

/-- Bound of the error by the mean oscillation. -/
theorem abs_moll_sub_le {f : ℂ → ℝ} (hf : Integrable f) {u : ℝ} (hu : 0 < u) (z : ℂ) :
    |moll f u z - f z| ≤ 4 * ⨍ w in closedBall z u, ‖f w - f z‖ := by
  have hk : Continuous fun w ↦ mollifierKernel u (z - w) :=
    (contDiff_mollifierKernel u).continuous.comp (continuous_const.sub continuous_id)
  have hkc : HasCompactSupport fun w ↦ mollifierKernel u (z - w) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z u)
      ((subset_tsupport _).trans (tsupport_mollifierKernel_sub_subset hu z))
  have h1 : ∫ w, mollifierKernel u (z - w) = 1 := by
    simp_rw [mollifierKernel_sub_comm u z]
    exact integral_mollifierKernel_sub hu z
  have hfk : Integrable fun w ↦ f w * mollifierKernel u (z - w) :=
    (hasCompactSupport_mollifierKernel hu).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      hf.locallyIntegrable (contDiff_mollifierKernel u).continuous z
  have hfz : Integrable fun w ↦ f z * mollifierKernel u (z - w) :=
    (hk.integrable_of_hasCompactSupport hkc).const_mul _
  have hsub : moll f u z - f z = ∫ w, (f w - f z) * mollifierKernel u (z - w) := by
    simp_rw [sub_mul]
    rw [integral_sub hfk hfz, integral_const_mul, h1, mul_one]
    rfl
  have hdiff : IntegrableOn (fun w ↦ ‖f w - f z‖) (closedBall z u) :=
    (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hvol : volume.real (closedBall z u) = Real.pi * u ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall]
    simp [hu.le, mul_comm]
  have hb : ∀ w, ‖(f w - f z) * mollifierKernel u (z - w)‖ ≤
      (closedBall z u).indicator (fun w ↦ 4 / (Real.pi * u ^ 2) * ‖f w - f z‖) w := by
    intro w
    by_cases hw : w ∈ closedBall z u
    · rw [indicator_of_mem hw, norm_mul, mul_comm,
        Real.norm_of_nonneg (mollifierKernel_nonneg hu _)]
      refine mul_le_mul_of_nonneg_right ((mollifierKernel_le_indicator hu _).trans ?_)
        (norm_nonneg _)
      refine mul_le_of_le_one_right (by positivity) ?_
      exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
    · have : u ≤ ‖z - w‖ := by
        rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hw
        exact hw.le
      simp [indicator_of_notMem hw, mollifierKernel_eq_zero hu this]
  rw [hsub, ← Real.norm_eq_abs, setAverage_eq, hvol, smul_eq_mul]
  have hint : IntegrableOn (fun w ↦ 4 / (Real.pi * u ^ 2) * ‖f w - f z‖) (closedBall z u) :=
    Integrable.const_mul hdiff _
  refine (norm_integral_le_of_norm_le (hint.integrable_indicator measurableSet_closedBall)
    (Eventually.of_forall hb)).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, integral_const_mul]
  ring

/-- `ψ ⋆ k_u → ψ` almost everywhere on each smaller disc, as `u → 0⁺`. -/
theorem ae_tendsto_moll {ψ : ℂ → ℝ} (hψ : LocallyIntegrableOn ψ 𝔻) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᵐ z, z ∈ ball (0 : ℂ) ρ → Tendsto (fun u ↦ moll ψ u z) (𝓝[>] 0) (𝓝 (ψ z)) := by
  obtain ⟨R, hρR, hR⟩ := exists_between hρ
  have hf := integrable_cut hψ hR
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.locallyIntegrable 1] with z hz hzρ
  rw [mem_ball_zero_iff] at hzρ
  have havg := hz (l := 𝓝[>] (0 : ℝ)) (fun _ ↦ z) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with u (hu : (0 : ℝ) < u)
    simpa using hu.le)
  have hcz : cut ψ R z = ψ z :=
    indicator_of_mem (mem_closedBall_zero_iff.2 (by linarith)) _
  have h0 : Tendsto (fun u ↦ moll (cut ψ R) u z - cut ψ R z) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using havg.const_mul 4)
    filter_upwards [self_mem_nhdsWithin] with u (hu : (0 : ℝ) < u)
    exact abs_moll_sub_le hf hu z
  have h1 := h0.add_const (cut ψ R z)
  simp only [sub_add_cancel, zero_add] at h1
  rw [hcz] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < R - ‖z‖ by linarith)] with u hu
  exact moll_cut hu.1 (by linarith [hu.2])

/-- The mollifications lie above the weight, almost everywhere. -/
theorem ae_le_moll {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ) {ρ s : ℝ}
    (hs : 0 < s) (hρs : ρ + s < 1) : ∀ᵐ z, z ∈ ball (0 : ℂ) ρ → ψ z ≤ moll ψ s z := by
  filter_upwards [ae_tendsto_moll h.locallyIntegrableOn (show ρ < 1 by linarith)] with z hz hzρ
  refine le_of_tendsto (hz hzρ) ?_
  rw [mem_ball_zero_iff] at hzρ
  have h0 : 0 < min (s / 2) (1 - (‖z‖ + s)) := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT h0] with u hu
  have h1 := hu.2.trans_le (min_le_left _ _)
  have h2 := hu.2.trans_le (min_le_right _ _)
  exact moll_le_moll hδ h hu.1 h1.le (by linarith)

end Tesi.Chapter3
