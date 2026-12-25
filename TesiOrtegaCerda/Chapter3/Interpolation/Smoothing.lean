/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.Defs
import BeurlingDensity.Regularization.RadialAux
import BerndtssonOrtegaCerda.Plane.Averaged
import AnalysisToolkit.Weights.Mollifier

/-!
# Smoothing of bounded weights (chapter 3, section 2)

If `φ` is continuous with `Δφ = g`, `0 ≤ g ≤ M`, then `φ * η_s` is a smooth weight at bounded
distance from `φ`, and the density conditions pass from `g` to `φ * η_s` for `s` small.

## Implementation notes

* SIMPLIFICATION: the thesis works directly with `φ`; here the theorems of MR1340337 (for `C²`
  weights) are applied to a mollification of `φ`.
-/

open MeasureTheory Metric Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

/-- The mollification `f * η_s`. -/
def moll (s : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ := ∫ w, f w * mollifierKernel s (z - w)

lemma mollifierKernel_neg (s : ℝ) (u : ℂ) : mollifierKernel s (-u) = mollifierKernel s u := by
  simp only [mollifierKernel, averagingKernel, radialKernel, norm_neg]

lemma mollifierKernel_comm (s : ℝ) (z w : ℂ) :
    mollifierKernel s (z - w) = mollifierKernel s (w - z) := by
  rw [← neg_sub, mollifierKernel_neg]

lemma integral_mollifierKernel_const_sub {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ∫ w, mollifierKernel s (z - w) = 1 := by
  simp_rw [mollifierKernel_comm s z]
  exact integral_mollifierKernel_sub hs z

lemma integrable_mollifierKernel_const_sub {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Integrable fun w ↦ mollifierKernel s (z - w) :=
  (((contDiff_mollifierKernel s).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierKernel hs)).comp_sub_left z

lemma mollifierKernel_const_sub_eq_zero {s : ℝ} (hs : 0 < s) {z w : ℂ} (hw : w ∉ ball z s) :
    mollifierKernel s (z - w) = 0 := by
  apply mollifierKernel_eq_zero hs
  rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hw
  exact hw

lemma integrable_bounded_mul_mollifierKernel {s M : ℝ} (hs : 0 < s) {f : ℂ → ℝ}
    (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (hM : ∀ z, f z ≤ M) (z : ℂ) :
    Integrable fun w ↦ f w * mollifierKernel s (z - w) := by
  refine (integrable_mollifierKernel_const_sub hs z).bdd_mul (c := M)
    hf.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (h0 w)]
  exact hM w

lemma moll_mem_Icc {s M : ℝ} (hs : 0 < s) {f : ℂ → ℝ} (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (hM : ∀ z, f z ≤ M) (z : ℂ) : 0 ≤ moll s f z ∧ moll s f z ≤ M := by
  refine ⟨integral_nonneg fun w ↦ mul_nonneg (h0 w) (mollifierKernel_nonneg hs _), ?_⟩
  calc moll s f z ≤ ∫ w, M * mollifierKernel s (z - w) :=
        integral_mono (integrable_bounded_mul_mollifierKernel hs hf h0 hM z)
          ((integrable_mollifierKernel_const_sub hs z).const_mul M)
          fun w ↦ mul_le_mul_of_nonneg_right (hM w) (mollifierKernel_nonneg hs _)
    _ = M := by rw [integral_const_mul, integral_mollifierKernel_const_sub hs, mul_one]

lemma contDiff_moll {s : ℝ} (hs : 0 < s) {f : ℂ → ℝ} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (moll s f) := by
  have heq : moll s f = MeasureTheory.convolution f (mollifierKernel s)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; simp [moll, MeasureTheory.convolution]
  rw [heq]
  exact (hasCompactSupport_mollifierKernel hs).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hf.locallyIntegrable (contDiff_mollifierKernel s)

variable {φ g : ℂ → ℝ} {Γ : Set ℂ}

/-- The pointwise Laplacian of the mollification is the mollification of the Laplacian. -/
lemma lap_moll (hφ : IsBoundedWeight φ g) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    BOC.lap (moll s φ) z = moll s g z := by
  obtain ⟨M, hM⟩ := hφ.bounded
  set μ : Measure ℂ := volume.withDensity fun w ↦ ENNReal.ofReal (g w) with hμ
  have hm : Measurable fun w ↦ ENNReal.ofReal (g w) := hφ.measurable.ennreal_ofReal
  have hint : ∀ χ : ℂ → ℝ, ∫ w, χ w ∂μ = ∫ w, g w * χ w := by
    intro χ
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      simp [ENNReal.toReal_ofReal (hφ.nonneg w)])
  have hsub : BD.IsSubharmonicWeight φ μ := by
    refine ⟨hφ.continuous, ?_, fun χ hχ hc ↦ ?_⟩
    · refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
      rw [hμ, withDensity_apply _ measurableSet_ball]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun w _ ↦
        ENNReal.ofReal_le_ofReal (hM w)) ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    · rw [hint]; exact hφ.laplacian_eq χ hχ hc
  have h := BD.lap_conv_kernel hsub (contDiff_mollifierKernel s)
    (hasCompactSupport_mollifierKernel hs) (mollifierKernel_neg s) z
  rw [hint] at h
  exact h

lemma goodWeight_moll (hφ : IsBoundedWeight φ g) {s : ℝ} (hs : 0 < s) :
    BOC.GoodWeight (moll s φ) := by
  obtain ⟨M, hM⟩ := hφ.bounded
  have hb := moll_mem_Icc hs hφ.measurable hφ.nonneg hM
  refine ⟨(contDiff_moll hs hφ.continuous).of_le (by simp), fun z ↦ ?_,
    ⟨M, fun z ↦ ?_⟩⟩
  · rw [lap_moll hφ hs]; exact (hb z).1
  · rw [lap_moll hφ hs]; exact (hb z).2

/-- The representation `(φ_t)_s - φ_t = ∫ P_s · 4 (g * η_t)`. -/
lemma moll_moll_sub_eq (hφ : IsBoundedWeight φ g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : ℂ) :
    moll s (moll t φ) z - moll t φ z
      = ∫ w, mollifierPotential s (w - z) * (4 * moll t g w) := by
  set ψ := moll t φ with hψ
  have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_moll ht hφ.continuous
  let κ : ContDiffBump z := ⟨s + 1, s + 2, by linarith, by linarith⟩
  set χ : ℂ → ℝ := fun w ↦ κ w * ψ w with hχ
  have hχc : ContDiff ℝ 2 χ := (κ.contDiff (n := 2)).mul (hψc.of_le (by simp))
  have hχs : HasCompactSupport χ := κ.hasCompactSupport.mul_right
  have heq : ∀ w ∈ ball z (s + 1), χ =ᶠ[𝓝 w] ψ := by
    intro w hw
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    simp only [hχ]
    rw [κ.one_of_mem_closedBall (ball_subset_closedBall hv), one_mul]
  have hsub : ball z s ⊆ ball z (s + 1) := ball_subset_ball (by linarith)
  have key := integral_mollifierPotential_mul_laplacian hs hχc hχs z
  have hχz : χ z = ψ z := (heq z (mem_ball_self (by linarith))).eq_of_nhds
  have h1 : (∫ w, mollifierKernel s (w - z) * χ w) = moll s ψ z := by
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ ball z s
    · simp only [(heq w (hsub hw)).eq_of_nhds, mollifierKernel_comm s z w, mul_comm]
    · simp only [← mollifierKernel_comm s z w, mollifierKernel_const_sub_eq_zero hs hw,
        zero_mul, mul_zero]
  have h2 : (∫ w, mollifierPotential s (w - z) * Laplacian.laplacian χ w)
      = ∫ w, mollifierPotential s (w - z) * (4 * moll t g w) := by
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ ball z s
    · have h := (InnerProductSpace.laplacian_congr_nhds (heq w (hsub hw))).eq_of_nhds
      have h' := lap_moll hφ ht w
      rw [BOC.lap, ← hψ] at h'
      have h4 : Laplacian.laplacian χ w = 4 * moll t g w := by rw [h, ← h']; ring
      simp only [h4]
    · have : mollifierPotential s (w - z) = 0 := by
        apply mollifierPotential_eq_zero hs
        rwa [mem_ball, dist_eq_norm, not_lt] at hw
      simp only [this, zero_mul]
  rw [← h2, key, h1, hχz]

/-- The estimate `0 ≤ (φ_t)_s - φ_t ≤ 4 M ∫ P_s`. -/
lemma moll_moll_sub_mem {M C : ℝ} (hφ : IsBoundedWeight φ g) (hM : ∀ z, g z ≤ M) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hPi : Integrable (mollifierPotential s))
    (hPC : ∫ x, |mollifierPotential s x| ≤ C * s ^ 2) (z : ℂ) :
    0 ≤ moll s (moll t φ) z - moll t φ z ∧
      moll s (moll t φ) z - moll t φ z ≤ 4 * M * (C * s ^ 2) := by
  have hb := moll_mem_Icc ht hφ.measurable hφ.nonneg hM
  have hne : ∀ᵐ w : ℂ, w ≠ z := by
    rw [ae_iff]; simp
  have hP0 : ∀ᵐ w, 0 ≤ mollifierPotential s (w - z) := by
    filter_upwards [hne] with w hw
    exact mollifierPotential_nonneg hs (sub_ne_zero.2 hw)
  have hPz : Integrable fun w ↦ mollifierPotential s (w - z) := hPi.comp_sub_right z
  have hPint : (∫ w, mollifierPotential s (w - z)) ≤ C * s ^ 2 := by
    rw [integral_sub_right_eq_self (mollifierPotential s) z]
    exact (integral_mono hPi hPi.abs fun w ↦ le_abs_self _).trans hPC
  rw [moll_moll_sub_eq hφ hs ht z]
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [hP0] with w hw
    exact mul_nonneg hw (mul_nonneg (by norm_num) (hb w).1)
  · have hM0 : 0 ≤ M := (hφ.nonneg 0).trans (hM 0)
    calc (∫ w, mollifierPotential s (w - z) * (4 * moll t g w))
        ≤ ∫ w, 4 * M * mollifierPotential s (w - z) := by
          refine integral_mono_of_nonneg ?_ (hPz.const_mul _) ?_
          · filter_upwards [hP0] with w hw
            exact mul_nonneg hw (mul_nonneg (by norm_num) (hb w).1)
          · filter_upwards [hP0] with w hw
            rw [mul_comm (4 * M)]
            exact mul_le_mul_of_nonneg_left (by linarith [(hb w).2]) hw
      _ = 4 * M * ∫ w, mollifierPotential s (w - z) := integral_const_mul _ _
      _ ≤ 4 * M * (C * s ^ 2) := mul_le_mul_of_nonneg_left hPint (by positivity)

lemma tendsto_moll {f : ℂ → ℝ} (hf : Continuous f) (x : ℂ) :
    Tendsto (fun t ↦ moll t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := tendsto_integral_mollifierKernel_mul (ζ := x) (r := 1) one_pos
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x 1)) hf.continuousAt
  refine h.congr fun t ↦ integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [mollifierKernel_comm t x w, mul_comm]

lemma tendsto_moll_moll {f : ℂ → ℝ} (hf : Continuous f) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Tendsto (fun t ↦ moll s (moll t f) z) (𝓝[>] 0) (𝓝 (moll s f z)) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall z (s + 1)).exists_bound_of_continuousOn hf.continuousOn
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w ↦ B * mollifierKernel s (z - w)) ?_ ?_
    ((integrable_mollifierKernel_const_sub hs z).const_mul B) (ae_of_all _ fun w ↦ ?_)
  · filter_upwards [hsmall] with t ht
    exact ((contDiff_moll ht.1 hf).continuous.mul
      (((contDiff_mollifierKernel s).continuous).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [hsmall] with t ht
    refine ae_of_all _ fun w ↦ ?_
    by_cases hw : w ∈ ball z s
    · rw [norm_mul, Real.norm_of_nonneg (mollifierKernel_nonneg hs _)]
      refine mul_le_mul_of_nonneg_right ?_ (mollifierKernel_nonneg hs _)
      have hbound : ∀ v, ‖f v * mollifierKernel t (w - v)‖ ≤ B * mollifierKernel t (w - v) := by
        intro v
        by_cases hv : v ∈ ball w t
        · rw [norm_mul, Real.norm_of_nonneg (mollifierKernel_nonneg ht.1 _)]
          refine mul_le_mul_of_nonneg_right (hB v ?_) (mollifierKernel_nonneg ht.1 _)
          rw [mem_closedBall]
          rw [mem_ball] at hv hw
          linarith [dist_triangle v w z, ht.2]
        · simp [mollifierKernel_const_sub_eq_zero ht.1 hv]
      calc ‖moll t f w‖ ≤ ∫ v, B * mollifierKernel t (w - v) :=
            norm_integral_le_of_norm_le ((integrable_mollifierKernel_const_sub ht.1 w).const_mul B)
              (ae_of_all _ hbound)
        _ = B := by
            rw [integral_const_mul, integral_mollifierKernel_const_sub ht.1, mul_one]
    · simp [mollifierKernel_const_sub_eq_zero hs hw]
  · exact (tendsto_moll hf w).mul_const _

/-- The mollification of a bounded weight stays at bounded distance. -/
lemma exists_abs_sub_moll_le (hφ : IsBoundedWeight φ g) {M : ℝ} (hM : ∀ z, g z ≤ M) :
    ∃ C : ℝ, ∀ s, 0 < s → ∀ z, |φ z - moll s φ z| ≤ C * s ^ 2 := by
  obtain ⟨C, _, hC⟩ := exists_integral_abs_mollifierPotential_le
  refine ⟨4 * M * C, fun s hs z ↦ ?_⟩
  have hlim := (tendsto_moll_moll hφ.continuous hs z).sub (tendsto_moll hφ.continuous z)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), moll s (moll t φ) z - moll t φ z ∈
      Icc (0 : ℝ) (4 * M * C * s ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := moll_moll_sub_mem hφ hM hs ht (hC s hs).1 (hC s hs).2 z
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  have h := isClosed_Icc.mem_of_tendsto hlim hmem
  rw [abs_sub_comm, abs_of_nonneg h.1]
  exact h.2

/-! ### Density conditions pass to the mollification -/

lemma volume_ball_ne_zero' (z : ℂ) {r : ℝ} (hr : 0 < r) : volume (ball z r) ≠ 0 :=
  (measure_ball_pos volume z hr).ne'

lemma eventually_small {f : ℝ → ℝ} {a ε : ℝ} (hf : ContinuousAt f 0) (hf0 : f 0 = a)
    (hε : a < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < ε :=
  mem_nhdsWithin_of_mem_nhds (hf.eventually_lt_const (by rwa [hf0]))

/-- Integrating a thin condition against `η_s`. -/
lemma add_le_moll_of_thin {h : ℂ → ℝ} {M : ℝ} (hh : Measurable h) (h0 : ∀ z, 0 ≤ h z)
    (hM : ∀ z, h z ≤ M) {r δ s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (h z - δ)) (z : ℂ) {n : ℕ}
    (hn : ∀ w ∈ ball z s, (n : ℕ∞) ≤ (Γ ∩ ball w r).encard) :
    (n : ℝ) / r ^ 2 + δ ≤ moll s h z := by
  have hae : ∀ᵐ w, ((n : ℝ) / r ^ 2 + δ) * mollifierKernel s (z - w)
      ≤ h w * mollifierKernel s (z - w) := by
    filter_upwards [hthin] with w hw
    by_cases hwz : w ∈ ball z s
    · refine mul_le_mul_of_nonneg_right ?_ (mollifierKernel_nonneg hs _)
      have hle : ENNReal.ofReal ((n : ℝ) / r ^ 2) ≤ count Γ r w := by
        rw [count, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
        refine ENNReal.div_le_div_right ?_ _
        exact_mod_cast ENat.toENNReal_mono (hn w hwz)
      have := (ENNReal.ofReal_lt_ofReal_iff'.1 (hle.trans_lt hw)).1
      linarith
    · simp [mollifierKernel_const_sub_eq_zero hs hwz]
  have hint := integral_mono_ae ((integrable_mollifierKernel_const_sub hs z).const_mul _)
    (integrable_bounded_mul_mollifierKernel hs hh h0 hM z) hae
  rwa [integral_const_mul, integral_mollifierKernel_const_sub hs, mul_one] at hint

/-- A thin condition for a bounded function `h` gives a thin condition for `h * η_s`. -/
lemma thin_moll {h : ℂ → ℝ} {M : ℝ} (hh : Measurable h) (h0 : ∀ z, 0 ≤ h z)
    (hM : ∀ z, h z ≤ M) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (h z - δ)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), s < r ∧ ∀ z, (Γ ∩ ball z (r - s)).Finite ∧
      ((Γ ∩ ball z (r - s)).ncard : ℝ) / (r - s) ^ 2 < moll s h z - δ / 2 := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((r / (r - s)) ^ 2 - 1) * M < δ / 2 := by
    refine eventually_small (a := 0) ?_ ?_ (half_pos hδ)
    · exact (((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (by simpa using hr.ne')).pow 2).sub continuousAt_const).mul continuousAt_const
    · simp [hr.ne']
  filter_upwards [h1, h2, self_mem_nhdsWithin] with s hsr hsM (hs : 0 < s)
  refine ⟨hsr, fun z ↦ ?_⟩
  have hrs : 0 < r - s := sub_pos.2 hsr
  have hsub : ∀ w ∈ ball z s, Γ ∩ ball z (r - s) ⊆ Γ ∩ ball w r := by
    refine fun w hw ↦ inter_subset_inter_right _ (ball_subset_ball' ?_)
    rw [mem_ball'] at hw
    rw [dist_comm, dist_comm w] at *
    linarith
  have hfin : (Γ ∩ ball z (r - s)).Finite := by
    obtain ⟨w, hw, hwt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (volume_ball_ne_zero' z hs) (ae_restrict_of_ae hthin)
    refine Set.Finite.subset ?_ (hsub w hw)
    by_contra hinf
    rw [count, Set.Infinite.encard_eq hinf, ENat.toENNReal_top,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hwt
    exact not_top_lt hwt
  refine ⟨hfin, ?_⟩
  set n : ℕ := (Γ ∩ ball z (r - s)).ncard with hn
  have hint : (n : ℝ) / r ^ 2 + δ ≤ moll s h z :=
    add_le_moll_of_thin hh h0 hM hr hs hthin z fun w hw ↦ by
      rw [hn, hfin.cast_ncard_eq]; exact encard_le_encard (hsub w hw)
  have hmM := (moll_mem_Icc hs hh h0 hM z).2
  have hc1 : 1 ≤ (r / (r - s)) ^ 2 :=
    one_le_pow₀ ((one_le_div hrs).2 (by linarith))
  have heq : (n : ℝ) / (r - s) ^ 2 = (r / (r - s)) ^ 2 * (n / r ^ 2) := by
    field_simp
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left (show (n : ℝ) / r ^ 2 ≤ moll s h z - δ by linarith)
    (zero_le_one.trans hc1),
    mul_le_mul_of_nonneg_left (show moll s h z - δ ≤ M by linarith) (sub_nonneg.2 hc1)]

/-- A dense condition for a bounded function `h` gives a dense condition for `h * η_s`. -/
lemma dense_moll {h : ℂ → ℝ} {M : ℝ} (hh : Measurable h) (h0 : ∀ z, 0 ≤ h z)
    (hM : ∀ z, h z ≤ M) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hdense : ∀ᵐ z, ENNReal.ofReal (h z + δ) < count Γ r z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, (Γ ∩ ball z (r + s)).Infinite ∨
      moll s h z + δ / 2 < ((Γ ∩ ball z (r + s)).ncard : ℝ) / (r + s) ^ 2 := by
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 - (r / (r + s)) ^ 2) * (M + δ) < δ / 2 := by
    refine eventually_small (a := 0) ?_ ?_ (half_pos hδ)
    · exact (continuousAt_const.sub ((continuousAt_const.div
        (continuousAt_const.add continuousAt_id) (by simpa using hr.ne')).pow 2)).mul
        continuousAt_const
    · simp [hr.ne']
  filter_upwards [h2, self_mem_nhdsWithin] with s hsM (hs : 0 < s)
  intro z
  by_cases hfin : (Γ ∩ ball z (r + s)).Finite
  swap
  · exact Or.inl hfin
  refine Or.inr ?_
  set n : ℕ := (Γ ∩ ball z (r + s)).ncard with hn
  have hae : ∀ᵐ w, h w * mollifierKernel s (z - w)
      ≤ ((n : ℝ) / r ^ 2 - δ) * mollifierKernel s (z - w) := by
    filter_upwards [hdense] with w hw
    by_cases hwz : w ∈ ball z s
    · refine mul_le_mul_of_nonneg_right ?_ (mollifierKernel_nonneg hs _)
      have hsub : Γ ∩ ball w r ⊆ Γ ∩ ball z (r + s) := by
        refine inter_subset_inter_right _ (ball_subset_ball' ?_)
        rw [mem_ball] at hwz
        linarith
      have hle : count Γ r w ≤ ENNReal.ofReal ((n : ℝ) / r ^ 2) := by
        rw [count, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
        refine ENNReal.div_le_div_right ?_ _
        have : (Γ ∩ ball w r).encard ≤ (n : ℕ∞) := by
          rw [hn, hfin.cast_ncard_eq]; exact encard_le_encard hsub
        exact_mod_cast ENat.toENNReal_mono this
      have := (ENNReal.ofReal_lt_ofReal_iff'.1 (hw.trans_le hle)).1
      linarith
    · simp [mollifierKernel_const_sub_eq_zero hs hwz]
  have hint := integral_mono_ae (integrable_bounded_mul_mollifierKernel hs hh h0 hM z)
    ((integrable_mollifierKernel_const_sub hs z).const_mul _) hae
  rw [integral_const_mul, integral_mollifierKernel_const_sub hs, mul_one] at hint
  change moll s h z ≤ (n : ℝ) / r ^ 2 - δ at hint
  have hmM := (moll_mem_Icc hs hh h0 hM z).2
  have hrs : 0 < r + s := by linarith
  have hc1 : (r / (r + s)) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hrs).2 (by linarith))
  have hc0 : 0 ≤ (r / (r + s)) ^ 2 := by positivity
  have heq : (n : ℝ) / (r + s) ^ 2 = (r / (r + s)) ^ 2 * (n / r ^ 2) := by
    field_simp
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left (show moll s h z + δ ≤ n / r ^ 2 by linarith) hc0,
    mul_le_mul_of_nonneg_left (show moll s h z + δ ≤ M + δ by linarith) (sub_nonneg.2 hc1)]

/-- Thin passes to the mollification. -/
theorem exists_smooth_thin (hφ : IsBoundedWeight φ g) (h : IsThin g Γ) :
    ∃ φ' : ℂ → ℝ, ∃ K : ℝ, BOC.GoodWeight φ' ∧ (∀ z, |φ z - φ' z| ≤ K) ∧ BOC.IsThin φ' Γ := by
  obtain ⟨M, hM⟩ := hφ.bounded
  obtain ⟨r, hr, δ, hδ, hthin⟩ := h
  obtain ⟨C, hC⟩ := exists_abs_sub_moll_le hφ hM
  obtain ⟨s, ⟨hsr, hs'⟩, hs⟩ := ((thin_moll hφ.measurable hφ.nonneg hM hr hδ hthin).and
    self_mem_nhdsWithin).exists
  refine ⟨moll s φ, C * s ^ 2, goodWeight_moll hφ hs, hC s hs, r - s, sub_pos.2 hsr, δ / 2,
    half_pos hδ, fun z ↦ ⟨(hs' z).1, ?_⟩⟩
  rw [lap_moll hφ hs]; exact (hs' z).2

/-- Dense passes to the mollification. -/
theorem exists_smooth_dense (hφ : IsBoundedWeight φ g) (h : IsDenseFor g Γ) :
    ∃ φ' : ℂ → ℝ, ∃ K : ℝ, BOC.GoodWeight φ' ∧ (∀ z, |φ z - φ' z| ≤ K) ∧
      BOC.IsDenseFor φ' Γ := by
  obtain ⟨M, hM⟩ := hφ.bounded
  obtain ⟨r, hr, δ, hδ, hdense⟩ := h
  obtain ⟨C, hC⟩ := exists_abs_sub_moll_le hφ hM
  obtain ⟨s, hs', hs⟩ := ((dense_moll hφ.measurable hφ.nonneg hM hr hδ hdense).and
    self_mem_nhdsWithin).exists
  refine ⟨moll s φ, C * s ^ 2, goodWeight_moll hφ hs, hC s hs, r + s, by linarith, δ / 2,
    half_pos hδ, fun z ↦ ?_⟩
  rw [lap_moll hφ hs]; exact hs' z

/-! ### Averaged conditions -/

lemma measurable_moll_weight (hφ : IsBoundedWeight φ g) {s : ℝ} (hs : 0 < s) :
    Measurable (moll s g) := by
  have h : moll s g = BOC.lap (moll s φ) := funext fun z ↦ (lap_moll hφ hs z).symm
  rw [h]
  exact (continuousOn_univ.mp (BOC.continuousOn_lap isOpen_univ
    (goodWeight_moll hφ hs).contDiff.contDiffOn)).measurable

lemma integrableOn_ball_of_bounded {F : ℂ → ℝ} {M : ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z)
    (hM : ∀ z, F z ≤ M) (z : ℂ) (r : ℝ) : IntegrableOn F (ball z r) := by
  refine Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne
    hF.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (h0 w)]; exact hM w

lemma measureReal_ball_complex (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

lemma setIntegral_ball_mem {F : ℂ → ℝ} {M : ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z)
    (hM : ∀ z, F z ≤ M) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (∫ w in ball z r, F w) ∧ (∫ w in ball z r, F w) ≤ M * (Real.pi * r ^ 2) := by
  refine ⟨setIntegral_nonneg measurableSet_ball fun w _ ↦ h0 w, ?_⟩
  calc (∫ w in ball z r, F w) ≤ ∫ _ in ball z r, M :=
        setIntegral_mono_on (integrableOn_ball_of_bounded hF h0 hM z r)
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun w _ ↦ hM w
    _ = M * (Real.pi * r ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_ball_complex z hr, mul_comm]

lemma discMean_mem {F : ℂ → ℝ} {M : ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z)
    (hM : ∀ z, F z ≤ M) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    0 ≤ discMean F r z ∧ discMean F r z ≤ M := by
  have h := setIntegral_ball_mem hF h0 hM z hr.le
  have hc : 0 < Real.pi * r ^ 2 := by positivity
  refine ⟨mul_nonneg (inv_nonneg.2 hc.le) h.1, ?_⟩
  rw [discMean, inv_mul_le_iff₀ hc, mul_comm]; exact h.2

lemma discMean_eq_zero_ball (F : ℂ → ℝ) (r : ℝ) (z : ℂ) :
    discMean F r z = (Real.pi * r ^ 2)⁻¹ * ∫ v in ball (0 : ℂ) r, F (z + v) := by
  rw [discMean, BOC.setIntegral_ball_zero_add F z r]

lemma measurable_discMean {F : ℂ → ℝ} (hF : Measurable F) (r : ℝ) : Measurable (discMean F r) := by
  rw [show discMean F r = fun z ↦ (Real.pi * r ^ 2)⁻¹ * ∫ v in ball (0 : ℂ) r, F (z + v) from
    funext (discMean_eq_zero_ball F r)]
  refine measurable_const.mul (StronglyMeasurable.measurable ?_)
  exact StronglyMeasurable.integral_prod_right'
    (f := fun p : ℂ × ℂ ↦ F (p.1 + p.2))
    (hF.comp (measurable_fst.add measurable_snd)).stronglyMeasurable

/-- Averaging over discs commutes with mollification. -/
lemma moll_discMean {F : ℂ → ℝ} {M : ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z)
    (hM : ∀ z, F z ≤ M) {s : ℝ} (hs : 0 < s) (r : ℝ) (z : ℂ) :
    moll s (discMean F r) z = discMean (moll s F) r z := by
  have hint : Integrable (Function.uncurry fun (w v : ℂ) ↦
      F (w + v) * mollifierKernel s (z - w))
      (volume.prod (volume.restrict (ball (0 : ℂ) r))) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine ((integrable_mollifierKernel_const_sub hs z).comp_fst _).bdd_mul (c := M)
      (hF.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (h0 _)]; exact hM _
  have htr : ∀ v : ℂ, (∫ w, F (w + v) * mollifierKernel s (z - w)) = moll s F (z + v) := by
    intro v
    rw [moll, ← integral_add_right_eq_self
      (fun w ↦ F w * mollifierKernel s (z + v - w)) v]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      simp only [show z + v - (w + v) = z - w by ring])
  have hL : moll s (discMean F r) z = (Real.pi * r ^ 2)⁻¹ *
      ∫ w, ∫ v in ball (0 : ℂ) r, F (w + v) * mollifierKernel s (z - w) := by
    rw [moll, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [discMean_eq_zero_ball]
    rw [integral_mul_const, mul_assoc]
  rw [hL, discMean_eq_zero_ball, integral_integral_swap hint]
  simp only [htr]

lemma abs_discMean_sub_le {F : ℂ → ℝ} {M : ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z)
    (hM : ∀ z, F z ≤ M) {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) (z : ℂ) :
    |discMean F r z - discMean F r' z| ≤ M * (1 - (r' / r) ^ 2) := by
  have hr : 0 < r := hr'.trans_le h
  set I := ∫ w in ball z r, F w with hI
  set I' := ∫ w in ball z r', F w with hI'
  have h' := setIntegral_ball_mem hF h0 hM z hr'.le
  have hd : 0 ≤ I - I' ∧ I - I' ≤ M * (Real.pi * r ^ 2) - M * (Real.pi * r' ^ 2) := by
    have hsub : ball z r' ⊆ ball z r := ball_subset_ball h
    have hdiff := setIntegral_sdiff (μ := volume) (f := F) measurableSet_ball
      (integrableOn_ball_of_bounded hF h0 hM z r) hsub
    rw [← hI, ← hI'] at hdiff
    rw [← hdiff]
    refine ⟨setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun w _ ↦ h0 w, ?_⟩
    calc (∫ w in ball z r \ ball z r', F w) ≤ ∫ _ in ball z r \ ball z r', M :=
          setIntegral_mono_on ((integrableOn_ball_of_bounded hF h0 hM z r).mono_set sdiff_subset)
            (integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne))
            (measurableSet_ball.diff measurableSet_ball) fun w _ ↦ hM w
      _ = M * (Real.pi * r ^ 2) - M * (Real.pi * r' ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_sdiff hsub measurableSet_ball
            measure_ball_lt_top.ne, measureReal_ball_complex z hr.le,
            measureReal_ball_complex z hr'.le]
          ring
  set a := Real.pi * r ^ 2 with ha
  set b := Real.pi * r' ^ 2 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hba : b ≤ a := by rw [ha, hb]; gcongr
  have hc : (r' / r) ^ 2 = b / a := by
    rw [ha, hb]; field_simp
  have key : discMean F r z - discMean F r' z = (I - I') / a - I' / b * (1 - b / a) := by
    rw [discMean, discMean, ← hI, ← hI', ← ha, ← hb]; field_simp; ring
  have h1 : (I - I') / a ≤ M * (1 - b / a) := by
    rw [div_le_iff₀ ha0]
    have : M * (1 - b / a) * a = M * a - M * b := by field_simp
    rw [this]; exact hd.2
  have h2 : I' / b ≤ M := by rw [div_le_iff₀ hb0]; exact h'.2
  have h3 : 0 ≤ 1 - b / a := sub_nonneg.2 ((div_le_one ha0).2 hba)
  have h4 : 0 ≤ (I - I') / a := div_nonneg hd.1 ha0.le
  have h5 : 0 ≤ I' / b := div_nonneg h'.1 hb0.le
  rw [key, hc, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  · nlinarith [mul_nonneg h5 h3]

lemma avgLap_moll (hφ : IsBoundedWeight φ g) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    BOC.avgLap (moll s φ) z r = discMean (moll s g) r z := by
  rw [BOC.avgLap, discMean]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun w ↦ lap_moll hφ hs w)

/-- The averaged thin condition passes to the mollification. -/
theorem exists_smooth_thinAvg (hφ : IsBoundedWeight φ g) (h : IsThinAvg g Γ) :
    ∃ φ' : ℂ → ℝ, ∃ K : ℝ, BOC.GoodWeight φ' ∧ (∀ z, |φ z - φ' z| ≤ K) ∧
      BOC.IsThinAvg φ' Γ := by
  obtain ⟨M, hM⟩ := hφ.bounded
  obtain ⟨r, hr, δ, hδ, hthin⟩ := h
  obtain ⟨C, hC⟩ := exists_abs_sub_moll_le hφ hM
  have hG := discMean_mem hφ.measurable hφ.nonneg hM hr
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), M * (1 - ((r - s) / r) ^ 2) < δ / 4 := by
    refine eventually_small (a := 0) ?_ (by simp [hr.ne']) (by positivity)
    exact continuousAt_const.mul (continuousAt_const.sub
      (((continuousAt_const.sub continuousAt_id).div_const r).pow 2))
  obtain ⟨s, ⟨⟨hsr, hs'⟩, h3s⟩, hs⟩ := (((thin_moll (measurable_discMean hφ.measurable r)
    (fun z ↦ (hG z).1) (fun z ↦ (hG z).2) hr hδ (ae_of_all _ hthin)).and h3).and
    self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs
  have hrs : 0 < r - s := sub_pos.2 hsr
  refine ⟨moll s φ, C * s ^ 2, goodWeight_moll hφ hs, hC s hs, r - s, hrs, δ / 4,
    by positivity, fun z ↦ ⟨(hs' z).1, ?_⟩⟩
  have h1 := (hs' z).2
  rw [moll_discMean hφ.measurable hφ.nonneg hM hs0] at h1
  have hb := moll_mem_Icc hs0 hφ.measurable hφ.nonneg hM
  have h2 := abs_discMean_sub_le (F := moll s g) (measurable_moll_weight hφ hs0) (fun w ↦ (hb w).1)
    (fun w ↦ (hb w).2) hrs (show r - s ≤ r by linarith) z
  rw [avgLap_moll hφ hs0]
  linarith [(abs_le.1 h2).2]

/-- The averaged dense condition passes to the mollification. -/
theorem exists_smooth_denseAvg (hφ : IsBoundedWeight φ g) (h : IsDenseAvg g Γ) :
    ∃ φ' : ℂ → ℝ, ∃ K : ℝ, BOC.GoodWeight φ' ∧ (∀ z, |φ z - φ' z| ≤ K) ∧
      BOC.IsDenseAvg φ' Γ := by
  obtain ⟨M, hM⟩ := hφ.bounded
  obtain ⟨r, hr, δ, hδ, hdense⟩ := h
  obtain ⟨C, hC⟩ := exists_abs_sub_moll_le hφ hM
  have hG := discMean_mem hφ.measurable hφ.nonneg hM hr
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), M * (1 - (r / (r + s)) ^ 2) < δ / 4 := by
    refine eventually_small (a := 0) ?_ (by simp [hr.ne']) (by positivity)
    exact continuousAt_const.mul (continuousAt_const.sub ((continuousAt_const.div
      (continuousAt_const.add continuousAt_id) (by simpa using hr.ne')).pow 2))
  obtain ⟨s, ⟨hs', h3s⟩, hs⟩ := (((dense_moll (measurable_discMean hφ.measurable r)
    (fun z ↦ (hG z).1) (fun z ↦ (hG z).2) hr hδ (ae_of_all _ hdense)).and h3).and
    self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs
  refine ⟨moll s φ, C * s ^ 2, goodWeight_moll hφ hs, hC s hs, r + s, by linarith, δ / 4,
    by positivity, fun z ↦ (hs' z).imp_right fun h1 ↦ ?_⟩
  rw [moll_discMean hφ.measurable hφ.nonneg hM hs0] at h1
  have hb := moll_mem_Icc hs0 hφ.measurable hφ.nonneg hM
  have h2 := abs_discMean_sub_le (F := moll s g) (measurable_moll_weight hφ hs0) (fun w ↦ (hb w).1)
    (fun w ↦ (hb w).2) hr (show r ≤ r + s by linarith) z
  rw [avgLap_moll hφ hs0]
  linarith [(abs_le.1 h2).2]

end Tesi.Interpolation
