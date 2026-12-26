/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Wirtinger
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Decay
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Cutoff

/-!
# Extension of a function holomorphic in the first variable in the closed bidisc

Step B3 of the blueprint `M50_GeneralData.md`: a smooth `b` with `∂̄₁ b = 0` in the closed bidisc
agrees there with a smooth `β` in `ℂ²` with `∂̄₁ β = 0` for `|z₁| ≤ 1` and every `z₂`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff Real Topology NNReal

namespace Tesi.Bounded

variable {b : ℂ × ℂ → ℂ} {G : ℝ × ℂ → ℂ} {K : Set ℂ}

private theorem dbar_slice {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (x w : ℂ) :
    DifferentiableAt ℝ (fun y ↦ f (y, w)) x ∧
      AnalysisToolkit.dbar (fun y ↦ f (y, w)) x = ZB.dzbar 0 f (x, w) := by
  have hd : HasFDerivAt (fun y : ℂ ↦ f (y, w))
      ((fderiv ℝ f (x, w)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) x :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)
  refine ⟨hd.differentiableAt, ?_⟩
  have e1 : ZB.dir 0 = (1, 0) := by simp [ZB.dir]
  have e2 : Complex.I • ZB.dir 0 = (Complex.I, 0) := by simp [ZB.dir]
  rw [AnalysisToolkit.dbar, hd.fderiv, ZB.dzbar, e2, e1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  ring

/-! ### The series -/

private noncomputable def term (G : ℝ × ℂ → ℂ) (n : ℕ) (z : ℂ × ℂ) : ℂ :=
  paramCoeff G n z.2 * cutMono n z.1

private noncomputable def series (G : ℝ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := ∑' n, term G n z

private theorem contDiff_term (h : IsPeriodicSupported K G) (n : ℕ) : ContDiff ℝ ∞ (term G n) :=
  ((contDiff_paramCoeff h n).comp contDiff_snd).mul ((contDiff_cutMono n).comp contDiff_fst)

private theorem norm_iteratedFDeriv_comp_clm_le {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (L : ℂ × ℂ →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1) (i : ℕ) (z : ℂ × ℂ) :
    ‖iteratedFDeriv ℝ i (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ i f (L z)‖ := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private theorem exists_norm_iteratedFDeriv_term_le (hK : IsCompact K)
    (h : IsPeriodicSupported K G) (k : ℕ) :
    ∃ C, ∀ n : ℕ, 1 ≤ n → ∀ z, ‖iteratedFDeriv ℝ k (term G n) z‖ ≤ C / (n : ℝ) ^ 2 := by
  choose A hA0 hA using fun i ↦ exists_norm_iteratedFDeriv_paramCoeff_le hK h i (k + 2)
  choose B hB0 hB using exists_norm_iteratedFDeriv_cutMono_le
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i), fun n hn z ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
    ((contDiff_paramCoeff h n).comp contDiff_snd) ((contDiff_cutMono n).comp contDiff_fst) z
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ‖iteratedFDeriv ℝ i (paramCoeff G n ∘ Prod.snd) z‖ ≤ A i / (n : ℝ) ^ (k + 2) :=
    (norm_iteratedFDeriv_comp_clm_le (contDiff_paramCoeff h n) (ContinuousLinearMap.snd ℝ ℂ ℂ)
      (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ) i z).trans (hA i n hn _)
  have h2 : ‖iteratedFDeriv ℝ (k - i) (cutMono n ∘ Prod.fst) z‖ ≤ B (k - i) * (n : ℝ) ^ k :=
    (norm_iteratedFDeriv_comp_clm_le (contDiff_cutMono n) (ContinuousLinearMap.fst ℝ ℂ ℂ)
      (ContinuousLinearMap.norm_fst_le ℝ ℂ ℂ) (k - i) z).trans
      ((hB (k - i) n hn _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn1 (Nat.sub_le _ _)) (hB0 _)))
  have hA' := hA0 i
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp [hn0.ne']

private theorem summable_const_div_sq (C : ℝ) : Summable fun n : ℕ ↦ C / (n : ℝ) ^ 2 := by
  simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left C

private theorem contDiff_series (hK : IsCompact K) (h : IsPeriodicSupported K G) :
    ContDiff ℝ ∞ (series G) := by
  choose C hC using exists_norm_iteratedFDeriv_term_le hK h
  refine contDiff_tsum_of_eventually (N := ⊤) (v := fun k (n : ℕ) ↦ C k / (n : ℝ) ^ 2)
    (contDiff_term h) (fun k _ ↦ summable_const_div_sq (C k)) fun k _ ↦ ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with n hn x
  exact hC k n hn x

private theorem summable_norm_paramCoeff (hK : IsCompact K) (h : IsPeriodicSupported K G)
    (w : ℂ) : Summable fun n ↦ ‖paramCoeff G n w‖ := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_paramCoeff_le hK h 0 2
  refine Summable.of_norm_bounded_eventually_nat (summable_const_div_sq C) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_norm, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  exact hC n hn w

private theorem series_eq_of_norm_le (w : ℂ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    series G (x, w) = ∑' n, paramCoeff G n w * x ^ n :=
  tsum_congr fun n ↦ by rw [term, cutMono_of_norm_le n hx]

private theorem dzbar_series_eq_zero (hK : IsCompact K) (h : IsPeriodicSupported K G)
    (z : ℂ × ℂ) (hz : ‖z.1‖ ≤ 1) : ZB.dzbar 0 (series G) z = 0 := by
  have hs := contDiff_series hK h
  have h0 : EqOn (fun x ↦ ZB.dzbar 0 (series G) (x, z.2)) (fun _ ↦ 0) (ball 0 1) := by
    intro x hx
    have hd : DifferentiableOn ℂ (fun y ↦ ∑' n, paramCoeff G n z.2 * y ^ n) (ball 0 1) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (summable_norm_paramCoeff hK h z.2)
        (fun n ↦ (differentiableOn_const _).mul (differentiableOn_id.pow n)) isOpen_ball
        fun n y hy ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy).le)
    have e : (fun y ↦ series G (y, z.2)) =ᶠ[𝓝 x] fun y ↦ ∑' n, paramCoeff G n z.2 * y ^ n := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact series_eq_of_norm_le z.2 (mem_ball_zero_iff.1 hy).le
    have hC : DifferentiableAt ℂ (fun y ↦ series G (y, z.2)) x :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq e
    have h1 := dbar_slice hs x z.2
    change ZB.dzbar 0 (series G) (x, z.2) = 0
    rw [← h1.2]
    exact (AnalysisToolkit.differentiableAt_iff_dbar_eq_zero h1.1).1 hC
  have h' := h0.closure ((contDiff_dzbar hs 0).continuous.comp
    (continuous_id.prodMk continuous_const)) continuous_const
  rw [closure_ball _ one_ne_zero] at h'
  exact h' (mem_closedBall_zero_iff.2 hz)

/-! ### Identification with `b` in the closed bidisc -/

private theorem cauchyPowerSeries_eq (f : ℂ → ℂ) (y : ℂ) (n : ℕ) :
    cauchyPowerSeries f 0 1 n (fun _ ↦ y) = cf (fun t ↦ f (circleMap 0 1 t)) n * y ^ n := by
  rw [cauchyPowerSeries_apply, circleIntegral, cf, avg, smul_eq_mul]
  conv_rhs => rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  have e : ∀ t : ℝ, deriv (circleMap 0 1) t • ((y / (circleMap 0 1 t - 0)) ^ n •
      (circleMap 0 1 t - 0)⁻¹ • f (circleMap 0 1 t)) =
      Complex.I * (f (circleMap 0 1 t) * ex n t * y ^ n) := by
    intro t
    have h0 : circleMap 0 1 t ≠ 0 := circleMap_ne_center one_ne_zero
    have he : ex n t = (circleMap 0 1 t ^ n)⁻¹ := by
      rw [ex, circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_natCast_mul,
        ← Complex.exp_neg, Int.cast_natCast]
      congr 1
      ring
    rw [deriv_circleMap, sub_zero, he]
    simp only [smul_eq_mul, div_pow]
    field_simp
  rw [intervalIntegral.integral_congr fun t _ ↦ e t, intervalIntegral.integral_const_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private theorem hasSum_cf (hb : ContDiff ℝ ∞ b) (hd : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1,
    ZB.dzbar 0 b z = 0) {w x : ℂ} (hw : ‖w‖ ≤ 1) (hx : x ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ cf (fun t ↦ b (circleMap 0 1 t, w)) n * x ^ n) (b (x, w)) := by
  have hc : Continuous fun y ↦ b (y, w) := hb.continuous.comp (continuous_id.prodMk
    continuous_const)
  have hdiff : DifferentiableOn ℂ (fun y ↦ b (y, w)) (ball 0 1) := fun y hy ↦ by
    have h1 := dbar_slice hb y w
    refine ((AnalysisToolkit.differentiableAt_iff_dbar_eq_zero h1.1).2 ?_).differentiableWithinAt
    rw [h1.2]
    refine hd _ (mem_closedBall_zero_iff.2 ?_)
    exact max_le (mem_ball_zero_iff.1 hy).le hw
  have h := (DiffContOnCl.hasFPowerSeriesOnBall (R := 1) (c := 0) (f := fun y ↦ b (y, w))
    ⟨hdiff, hc.continuousOn⟩ one_pos).hasSum (y := x) (by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      simpa using hx)
  simp only [NNReal.coe_one, cauchyPowerSeries_eq, zero_add] at h
  exact h

private theorem series_eq (hK : IsCompact K) (h : IsPeriodicSupported K G)
    (hb : ContDiff ℝ ∞ b) (hd : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ZB.dzbar 0 b z = 0)
    (hG : ∀ t w, ‖w‖ ≤ 1 → G (t, w) = b (circleMap 0 1 t, w))
    (z : ℂ × ℂ) (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : series G z = b z := by
  rw [mem_closedBall_zero_iff] at hz
  have h1 : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans hz
  have h2 : ‖z.2‖ ≤ 1 := (norm_snd_le z).trans hz
  have hc : ∀ n, paramCoeff G n z.2 = cf (fun t ↦ b (circleMap 0 1 t, z.2)) n := fun n ↦ by
    rw [paramCoeff]
    simp only [hG _ _ h2]
  have h0 : EqOn (fun x ↦ ∑' n, paramCoeff G n z.2 * x ^ n) (fun x ↦ b (x, z.2))
      (ball 0 1) := fun x hx ↦ by
    simp only [hc]
    exact (hasSum_cf hb hd h2 hx).tsum_eq
  have hcont : ContinuousOn (fun x ↦ ∑' n, paramCoeff G n z.2 * x ^ n) (closedBall 0 1) := by
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      (summable_norm_paramCoeff hK h z.2) fun n x hx ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hx))
  have h' := h0.of_subset_closure hcont
    (hb.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  rw [series_eq_of_norm_le z.2 h1]
  exact h' (mem_closedBall_zero_iff.2 h1)

/-- A smooth function holomorphic in `z₁` in the closed bidisc has a smooth extension from the
closed bidisc that is holomorphic in `z₁` for `|z₁| ≤ 1` and every `z₂`. -/
theorem exists_dzbar_extension (hb : ContDiff ℝ ∞ b)
    (hd : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ZB.dzbar 0 b z = 0) :
    ∃ β : ℂ × ℂ → ℂ, ContDiff ℝ ∞ β ∧ (∀ z ∈ closedBall (0 : ℂ × ℂ) 1, β z = b z) ∧
      ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → ZB.dzbar 0 β z = 0 := by
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩
  let G : ℝ × ℂ → ℂ := fun p ↦ (χ p.2 : ℂ) * b (circleMap 0 1 p.1, p.2)
  have hG : IsPeriodicSupported (closedBall (0 : ℂ) 3) G := by
    refine ⟨?_, fun t w ↦ ?_, fun t w hw ↦ ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_snd)).mul
        (hb.comp (((contDiff_circleMap 0 1).comp contDiff_fst).prodMk contDiff_snd))
    · simp only [G, periodic_circleMap 0 1 t]
    · have h0 : χ w = 0 := by
        have h1 : w ∉ Function.support χ := by
          rw [χ.support_eq]
          exact fun h ↦ hw (ball_subset_closedBall h)
        exact Function.notMem_support.1 h1
      simp [G, h0]
  have hK := isCompact_closedBall (0 : ℂ) 3
  refine ⟨series G, contDiff_series hK hG, series_eq hK hG hb hd fun t w hw ↦ ?_,
    dzbar_series_eq_zero hK hG⟩
  have h1 : χ w = 1 := χ.one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (hw.trans (by norm_num [χ])))
  simp [G, h1]

end Tesi.Bounded
