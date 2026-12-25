/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs
import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# Zero sequences in the disc, Jensen's formula, circles (M15, §5, pp. 586–587)

See `blueprint/M15_Theorem51.md`, §1.

* Basic facts on `IsZeroSeqOf f a`: `f` is analytic on `𝔻` with finite orders, the fibres of `a`
  are finite and `{i : |a_i| ≤ r}` is finite for `r < 1` (so the hypothesis `hfin` of
  Theorem 5.1 is automatic in the direction "zero sequence ⇒ condition").
* Jensen's formula on `𝔻` (from Mathlib's `MeromorphicOn.circleAverage_log_norm`), in the two
  one-sided forms used in §5: the lower bound `m log R + C ≤ ⨍ log |f|` and the counting bound
  `∑_{0 < |a_i| ≤ R} log (R/|a_i|) + m log R + C ≤ ⨍_{|z| = R} log |f|`.
* Polar coordinates on `𝔻` (from `OC.lintegral_ball_eq_lintegral_circle`): an a.e. property on
  `𝔻` holds a.e. on a.e. circle.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

variable {ι : Type*} {f : ℂ → ℂ} {a : ι → ℂ}

/-! ## §1 Zero sequences -/

theorem IsZeroSeqOf.analyticOnNhd (h : IsZeroSeqOf f a) : AnalyticOnNhd ℂ f disc :=
  fun _ hz ↦ h.1.analyticAt (isOpen_ball.mem_nhds hz)

/-- The order of vanishing of `f` is finite at every point of `𝔻` (`f ≢ 0`, `𝔻` connected). -/
theorem IsZeroSeqOf.analyticOrderAt_ne_top (h : IsZeroSeqOf f a) {z : ℂ} (hz : z ∈ disc) :
    analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨z₀, hz₀, hfz₀⟩ := h.2.1
  have h0 : analyticOrderAt f z₀ ≠ ⊤ := by
    rw [(h.analyticOnNhd z₀ hz₀).analyticOrderAt_eq_zero.mpr hfz₀]
    simp
  exact h.analyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hz h0

theorem IsZeroSeqOf.finite_setOf_eq (h : IsZeroSeqOf f a) {z : ℂ} (hz : z ∈ disc) :
    {i | a i = z}.Finite := by
  have := h.2.2.2 z hz
  rw [← Set.encard_ne_top_iff, ← this]
  exact h.analyticOrderAt_ne_top hz

/-- On any `B ⊆ 𝔻` the divisor of `f` at `u ∈ B` is the multiplicity `#{i | a i = u}`. -/
theorem IsZeroSeqOf.divisor_eq (h : IsZeroSeqOf f a) {B : Set ℂ} (hB : B ⊆ disc) {u : ℂ}
    (hu : u ∈ B) :
    MeromorphicOn.divisor f B u = (({i | a i = u}.ncard : ℕ) : ℤ) := by
  have hfa : AnalyticOnNhd ℂ f B := h.analyticOnNhd.mono hB
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfa hu, h.2.2.2 u (hB hu),
    ← (h.finite_setOf_eq (hB hu)).cast_ncard_eq]
  simp

/-- A zero sequence has finitely many terms in every disc `|z| ≤ r < 1`. -/
theorem IsZeroSeqOf.finite_norm_le (h : IsZeroSeqOf f a) : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite := by
  intro r hr
  have hB : closedBall (0 : ℂ) r ⊆ disc := closedBall_subset_ball hr
  have hZ : (MeromorphicOn.divisor f (closedBall 0 r)).support.Finite :=
    (MeromorphicOn.divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)
  have hsub : {i | ‖a i‖ ≤ r} ⊆
      ⋃ z ∈ (MeromorphicOn.divisor f (closedBall 0 r)).support, {i | a i = z} := by
    intro i hi
    have hmem : a i ∈ closedBall (0 : ℂ) r := by simpa using hi
    refine mem_iUnion₂.2 ⟨a i, ?_, rfl⟩
    rw [Function.mem_support, h.divisor_eq hB hmem]
    have hpos : 0 < {j | a j = a i}.ncard :=
      (Set.ncard_pos (h.finite_setOf_eq (hB hmem))).2 ⟨i, rfl⟩
    exact_mod_cast hpos.ne'
  refine (hZ.biUnion fun z hz ↦ h.finite_setOf_eq (hB ?_)).subset hsub
  by_contra hzB
  exact hz (by simp [MeromorphicOn.divisor, hzB])

namespace Zeros

/-! ## §2 Jensen's formula -/

/-- The Jensen terms `d(u) log (R/|u|)` are nonnegative, `d` the divisor on `D̄(0, |R|)`. -/
theorem jensen_term_nonneg (hf : AnalyticOnNhd ℂ f disc) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) (u : ℂ) :
    0 ≤ (MeromorphicOn.divisor f (closedBall 0 |R|) u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
  have hB : closedBall (0 : ℂ) |R| ⊆ disc := by
    rw [abs_of_pos hR.1]; exact closedBall_subset_ball hR.2
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 |R|) := hf.mono hB
  by_cases hu : u ∈ closedBall (0 : ℂ) |R|
  · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa u) ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
      rw [mem_closedBall_zero_iff, abs_of_pos hR.1] at hu
      apply Real.log_nonneg
      rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ hn, one_mul]
      exact hu
  · have : MeromorphicOn.divisor f (closedBall 0 |R|) u = 0 := by simp [hu]
    simp [this]

/-- **Jensen on `𝔻`, equality form**, with `m = ord_0 f` and `C = log |trailing coefficient|`. -/
theorem exists_jensen_eq (hf : AnalyticOnNhd ℂ f disc) (hz : ∃ z ∈ disc, f z ≠ 0) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R =
        ∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 |R|) u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹)
          + m * Real.log R + C := by
  obtain ⟨z₀, hz₀, hfz₀⟩ := hz
  have h0 : analyticOrderAt f z₀ ≠ ⊤ := by
    rw [(hf z₀ hz₀).analyticOrderAt_eq_zero.mpr hfz₀]
    simp
  have h00 : analyticOrderAt f 0 ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected hz₀
      (mem_ball_self one_pos) h0
  refine ⟨(analyticOrderAt f 0).toNat, Real.log ‖meromorphicTrailingCoeffAt f 0‖, fun R hR ↦ ?_⟩
  have hB : closedBall (0 : ℂ) |R| ⊆ disc := by
    rw [abs_of_pos hR.1]; exact closedBall_subset_ball hR.2
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 |R|) := hf.mono hB
  rw [hfa.meromorphicOn.circleAverage_log_norm hR.1.ne']
  have hd : (MeromorphicOn.divisor f (closedBall 0 |R|) 0 : ℝ) = (analyticOrderAt f 0).toNat := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfa (by simp)]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h00
    rw [← hn]
    simp
  rw [hd]

/-- **Jensen, lower bound.** For `f` holomorphic on `𝔻`, `f ≢ 0`, there are `m ∈ ℕ` (the order
of `f` at `0`) and `C ∈ ℝ` (`log` of the trailing coefficient) with
`m log R + C ≤ ⨍_{|z| = R} log |f|` for `0 < R < 1`. -/
theorem exists_circleAverage_log_norm_ge (hf : DifferentiableOn ℂ f disc)
    (hz : ∃ z ∈ disc, f z ≠ 0) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1,
      m * Real.log R + C ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
  have hfa : AnalyticOnNhd ℂ f disc := fun _ hz ↦ hf.analyticAt (isOpen_ball.mem_nhds hz)
  obtain ⟨m, C, h⟩ := exists_jensen_eq hfa hz
  refine ⟨m, C, fun R hR ↦ ?_⟩
  rw [h R hR]
  have := finsum_nonneg (jensen_term_nonneg hfa hR)
  linarith

/-- **Jensen, counting form.** If `a` is the zero sequence of `f`, there are `m ∈ ℕ` and `C ∈ ℝ`
with `∑_{i ∈ s} log (R/|a_i|) + m log R + C ≤ ⨍_{|z| = R} log |f|` for `0 < R < 1` and every
finite set `s` of indices with `0 < |a_i| ≤ R`. -/
theorem exists_jensen (h : IsZeroSeqOf f a) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1, ∀ s : Finset ι,
      (∀ i ∈ s, 0 < ‖a i‖ ∧ ‖a i‖ ≤ R) →
        ∑ i ∈ s, Real.log (R / ‖a i‖) + m * Real.log R + C ≤
          Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
  classical
  obtain ⟨m, C, hJ⟩ := exists_jensen_eq h.analyticOnNhd h.2.1
  refine ⟨m, C, fun R hR s hs ↦ ?_⟩
  rw [hJ R hR]
  have hB : closedBall (0 : ℂ) |R| ⊆ disc := by
    rw [abs_of_pos hR.1]; exact closedBall_subset_ball hR.2
  set d := MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) with hd
  set g : ℂ → ℝ := fun u ↦ (d u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹)
  have hg0 : ∀ u, 0 ≤ g u := jensen_term_nonneg h.analyticOnNhd hR
  have hfin : (Function.support d).Finite := d.finiteSupport (isCompact_closedBall 0 |R|)
  have hsupp : Function.support g ⊆ ↑(s.image a ∪ hfin.toFinset) := by
    intro u hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro hdu
    exact hu (by simp [g, hdu])
  suffices ∑ i ∈ s, Real.log (R / ‖a i‖) ≤ ∑ᶠ u, g u by linarith
  rw [finsum_eq_sum_of_support_subset g hsupp]
  have h1 : ∑ i ∈ s, Real.log (R / ‖a i‖) =
      ∑ i ∈ s, (fun u ↦ Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) (a i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [div_eq_mul_inv]
  rw [h1]
  rw [Finset.sum_comp (fun u ↦ Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) a]
  calc ∑ u ∈ s.image a, (Finset.filter (fun i ↦ a i = u) s).card •
        Real.log (R * ‖(0 : ℂ) - u‖⁻¹)
      ≤ ∑ u ∈ s.image a, g u := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
        have hlog : 0 ≤ Real.log (R * ‖(0 : ℂ) - a i‖⁻¹) := by
          apply Real.log_nonneg
          rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ (hs i hi).1, one_mul]
          exact (hs i hi).2
        have hmem : a i ∈ closedBall (0 : ℂ) |R| := by
          rw [mem_closedBall_zero_iff, abs_of_pos hR.1]; exact (hs i hi).2
        have hdv : (d (a i) : ℝ) = {j | a j = a i}.ncard := by
          rw [hd, h.divisor_eq hB hmem]; simp
        have hcard : ((Finset.filter (fun j ↦ a j = a i) s).card : ℝ) ≤ d (a i) := by
          rw [hdv]
          have hsub : ((Finset.filter (fun j ↦ a j = a i) s : Finset ι) : Set ι) ⊆
              {j | a j = a i} := by
            intro j hj; simpa using (Finset.mem_filter.1 hj).2
          have := Set.ncard_le_ncard hsub (h.finite_setOf_eq (hB hmem))
          rw [Set.ncard_coe_finset] at this
          exact_mod_cast this
        simp only [nsmul_eq_mul, g]
        exact mul_le_mul_of_nonneg_right hcard hlog
    _ ≤ ∑ u ∈ s.image a ∪ hfin.toFinset, g u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ ↦ hg0 u

/-! ## §3 Circles -/

/-- `∫_𝔻 g ≤ ∫₀¹ ∫_{(0, 2π]} g(r e^{it}) dt dr` (polar coordinates, `r ≤ 1`). -/
theorem lintegral_disc_le_lintegral_circle {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in disc, g z ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ t in Ioc 0 (2 * Real.pi), g (circleMap 0 r t) := by
  rw [OC.lintegral_ball_eq_lintegral_circle 0 1 hg]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
  calc ENNReal.ofReal r * ∫⁻ t in Ioc 0 (2 * Real.pi), g (circleMap 0 r t)
      ≤ 1 * ∫⁻ t in Ioc 0 (2 * Real.pi), g (circleMap 0 r t) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 hr.2.le
    _ = _ := one_mul _

/-- An a.e. property on `𝔻` holds, for a.e. `r ∈ (0, 1)`, at `r e^{it}` for a.e. `t ∈ (0, 2π]`. -/
theorem ae_circle_of_ae_disc {P : ℂ → Prop} (h : ∀ᵐ z ∂(volume.restrict disc), P z) :
    ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))), P (circleMap 0 r t) := by
  set N := toMeasurable (volume.restrict disc) {z | ¬P z}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : (volume.restrict disc) N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 h
  have hsub : {z | ¬P z} ⊆ N := subset_toMeasurable _ _
  have hind : Measurable (N.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hN
  have h1 : ∫⁻ z in disc, N.indicator (1 : ℂ → ℝ≥0∞) z = 0 := by
    rw [lintegral_indicator_one hN]; exact hN0
  rw [OC.lintegral_ball_eq_lintegral_circle 0 1 hind] at h1
  have hmeas : Measurable fun s : ℝ ↦ ENNReal.ofReal s *
      ∫⁻ t in Ioc 0 (2 * Real.pi), N.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 s t) := by
    refine measurable_id.ennreal_ofReal.mul ?_
    have : Measurable fun x : ℝ × ℝ ↦ N.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 x.1 x.2) :=
      hind.comp (by fun_prop)
    exact this.lintegral_prod_right'
  have h2 := (lintegral_eq_zero_iff' hmeas.aemeasurable).1 h1
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with r hr hr1
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr1.1).ne'
  have h3 : ∫⁻ t in Ioc 0 (2 * Real.pi), N.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 r t) = 0 :=
    (mul_eq_zero.1 hr).resolve_left hr0
  have hind' : Measurable fun t : ℝ ↦ N.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 r t) :=
    hind.comp (by fun_prop)
  filter_upwards [(lintegral_eq_zero_iff hind').1 h3] with t ht
  by_contra hP
  have : circleMap 0 r t ∈ N := hsub hP
  simp [this] at ht

/-- **Circle bridge**: for `g ≥ 0` on the circle `|z| = |r|`, circle integrable,
`ofReal (∫₀^{2π} g(r e^{it}) dt) = ∫⁻_{(0, 2π]} ofReal (g(r e^{it})) dt` (the form of `MemW`). -/
theorem ofReal_intervalIntegral_eq_lintegral_circle {g : ℂ → ℝ} {r : ℝ}
    (hg : CircleIntegrable g 0 r) (hg0 : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ g z) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, g (r * exp (t * I))) =
      ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (g (circleMap 0 r t)) := by
  have hint : IntegrableOn (fun t ↦ g (circleMap 0 r t)) (Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hg
  have e : ∀ t : ℝ, g (r * exp (t * I)) = g (circleMap 0 r t) := fun t ↦ by
    simp [circleMap]
  simp_rw [e]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t ↦ hg0 _ (circleMap_mem_sphere' 0 r t))

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for any real `f` (the Bochner integral is `0` if `f` is not
integrable). -/
theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hg : Integrable g μ
  · calc ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal (∫ x, max (g x) 0 ∂μ) := by
          exact ENNReal.ofReal_le_ofReal
            (integral_mono hg (hg.sup (integrable_zero _ _ _)) fun x ↦ le_max_left _ _)
      _ = ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal (hg.sup (integrable_zero _ _ _))
            (ae_of_all _ fun x ↦ le_max_right _ _)
      _ = _ := by
          refine lintegral_congr fun x ↦ ?_
          rcases le_total (g x) 0 with h | h
          · simp [h]
          · simp [h]
  · simp [integral_undef hg]

end Zeros

end BrOC
