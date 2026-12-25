/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M05 — Growth-normalized translates `φ_ζ` and the isometric translation operator `T_ζ`

Formalization of the first half of §4 (pp. 254–255) and the growth normalization at the start of §3
(pp. 250–251), using the corrected sign convention `Δ φ_ζ(z) = Δφ(z + ζ)` and
`(T_ζ f)(z) = e^{q(z, ζ)} f(z + ζ)` so that `Γ - ζ` pairs with `φ_ζ` (NOTEBOOK N-09).

See `blueprint/M05_Translations.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Translated measure properties -/

lemma translateMeasure_apply (μ : Measure ℂ) (ζ : ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    translateMeasure μ ζ E = μ ((fun w : ℂ ↦ w - ζ) ⁻¹' E) :=
  Measure.map_apply (measurable_id.sub_const ζ) hE

lemma translateMeasure_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    translateMeasure μ ζ E ≤ ENNReal.ofReal M * volume E := by
  rw [translateMeasure_apply μ ζ hE]
  have hpre : MeasurableSet ((fun w : ℂ ↦ w - ζ) ⁻¹' E) := hE.preimage (measurable_id.sub_const ζ)
  calc μ ((fun w : ℂ ↦ w - ζ) ⁻¹' E)
      ≤ ENNReal.ofReal M * volume ((fun w : ℂ ↦ w - ζ) ⁻¹' E) := hφ.measure_le _ hpre
    _ = ENNReal.ofReal M * volume E := by
        congr 1; exact (measurePreserving_sub_right volume ζ).measure_preimage hE.nullMeasurableSet

lemma le_translateMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    ENNReal.ofReal m * volume E ≤ translateMeasure μ ζ E := by
  rw [translateMeasure_apply μ ζ hE]
  have hpre : MeasurableSet ((fun w : ℂ ↦ w - ζ) ⁻¹' E) := hE.preimage (measurable_id.sub_const ζ)
  calc ENNReal.ofReal m * volume E
      = ENNReal.ofReal m * volume ((fun w : ℂ ↦ w - ζ) ⁻¹' E) := by
        congr 1
        exact ((measurePreserving_sub_right volume ζ).measure_preimage hE.nullMeasurableSet).symm
    _ ≤ μ ((fun w : ℂ ↦ w - ζ) ⁻¹' E) := hφ.measure_ge _ hpre

lemma translateMeasure_le_smul {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    translateMeasure μ ζ ≤ ENNReal.ofReal M • volume := by
  rw [Measure.le_iff]
  intro E hE
  simpa [smul_apply, smul_eq_mul] using translateMeasure_le hφ ζ hE

lemma isLocallyFiniteMeasure_translateMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsLocallyFiniteMeasure (translateMeasure μ ζ) := by
  refine ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩⟩
  refine lt_of_le_of_lt (translateMeasure_le hφ ζ measurableSet_ball) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Complex.volume_ball z 1 ▸ ENNReal.coe_lt_top)

lemma translateMeasure_singleton {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ w₀ : ℂ) :
    translateMeasure μ ζ {w₀} = 0 := by
  have h := translateMeasure_le hφ ζ (measurableSet_singleton w₀)
  simp only [measure_singleton, mul_zero, nonpos_iff_eq_zero] at h
  exact h

/-! ### `phiKernel` measurability, integrability, and growth bound -/

lemma measurable_phiKernel_uncurry : Measurable (Function.uncurry phiKernel) := by
  have hdiv : Measurable (fun p : ℂ × ℂ ↦ p.1 / p.2) :=
    Measurable.div measurable_fst measurable_snd
  have h1 : Measurable (fun p : ℂ × ℂ ↦ Real.log ‖1 - p.1 / p.2‖) :=
    Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_const.sub hdiv))
  have hcond : MeasurableSet {p : ℂ × ℂ | 1 ≤ ‖p.2‖} :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_snd)).measurableSet
  have hsq : Measurable (fun p : ℂ × ℂ ↦ (p.1 / p.2) * (p.1 / p.2)) := hdiv.mul hdiv
  have hpoly : Measurable (fun p : ℂ × ℂ ↦ (p.1 / p.2 + (1 / 2 : ℂ) * (p.1 / p.2) ^ 2).re) := by
    simp_rw [sq]
    exact Complex.continuous_re.measurable.comp (hdiv.add (hsq.const_mul (1 / 2 : ℂ)))
  exact h1.add (Measurable.ite hcond hpoly measurable_const)

lemma measurable_phiKernel (z : ℂ) : Measurable (phiKernel z) := by
  have hdiv : Measurable (fun w : ℂ ↦ z / w) := measurable_const.div measurable_id
  have h1 : Measurable (fun w : ℂ ↦ Real.log ‖1 - z / w‖) :=
    Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_const.sub hdiv))
  have hcond : MeasurableSet {w : ℂ | 1 ≤ ‖w‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hsq : Measurable (fun w : ℂ ↦ (z / w) * (z / w)) := hdiv.mul hdiv
  have hpoly : Measurable (fun w : ℂ ↦ (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re) := by
    simp_rw [sq]
    exact Complex.continuous_re.measurable.comp (hdiv.add (hsq.const_mul (1 / 2 : ℂ)))
  exact h1.add (Measurable.ite hcond hpoly measurable_const)

lemma log_one_add_sub_bound {x : ℝ} (hx : |x| ≤ 3 / 4) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 4 * |x| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have htabs_le : ∀ t ∈ uIcc (0 : ℝ) x, |t| ≤ |x| := fun t ht ↦ by
    rcases le_total 0 x with h0x | hx0
    · rw [uIcc_of_le h0x] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0x]; exact ht.2
    · rw [uIcc_of_ge hx0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hx0]; linarith [ht.1]
  have hpos : ∀ t ∈ uIcc (0 : ℝ) x, (1 / 4 : ℝ) ≤ 1 + t := fun t ht ↦ by
    have := (htabs_le t ht).trans hx; linarith [neg_abs_le t]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [hpos t ht]
    have h1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact (hasDerivAt_id t).sub hp
    convert h1.sub h2 using 1; field_simp; ring
  have hbound : ∀ t ∈ uIcc (0 : ℝ) x, ‖deriv g t‖ ≤ 4 * |x| ^ 2 := by
    intro t ht
    have h1t : (1 / 4 : ℝ) ≤ 1 + t := hpos t ht
    have htsq : t ^ 2 ≤ |x| ^ 2 := by have := htabs_le t ht; rw [← sq_abs t]; gcongr
    rw [(hderiv t ht).deriv, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith : 0 < 1 + t),
      div_le_iff₀ (by linarith)]
    calc t ^ 2 ≤ |x| ^ 2 := htsq
      _ = 4 * |x| ^ 2 * (1 / 4) := by ring
      _ ≤ 4 * |x| ^ 2 * (1 + t) := by gcongr
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt) hbound (convex_uIcc 0 x)
    left_mem_uIcc right_mem_uIcc
  simp only [g, hg0, sub_zero, Real.norm_eq_abs] at hmv
  calc |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 4 * |x| ^ 2 * |x| := hmv
    _ = 4 * |x| ^ 3 := by ring

lemma phiKernel_far_bound {z w : ℂ} (hw1 : 1 ≤ ‖w‖) (hzw : 4 * ‖z‖ ≤ ‖w‖) :
    |phiKernel z w| ≤ 60 * (‖z‖ / ‖w‖) ^ 3 := by
  have hw0 : 0 < ‖w‖ := by linarith
  set u : ℂ := z / w
  have hu : ‖u‖ ≤ 1 / 4 := by rw [norm_div, div_le_iff₀ hw0]; linarith
  set x : ℝ := -2 * u.re + ‖u‖ ^ 2
  have hxabs : |x| ≤ 3 * ‖u‖ := by
    have hre : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
    calc |x| ≤ |-2 * u.re| + |‖u‖ ^ 2| := abs_add_le _ _
      _ = 2 * |u.re| + ‖u‖ ^ 2 := by simp [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
      _ ≤ 2 * ‖u‖ + ‖u‖ * ‖u‖ := by gcongr; rw [sq]
      _ ≤ 2 * ‖u‖ + 1 * ‖u‖ := by gcongr; linarith
      _ = 3 * ‖u‖ := by ring
  have hx34 : |x| ≤ 3 / 4 := by linarith
  have hnormSq : ‖1 - u‖ ^ 2 = 1 + x := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg]
    have : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have hlog : Real.log ‖1 - u‖ = (1 / 2 : ℝ) * Real.log (1 + x) := by
    rw [← hnormSq, Real.log_pow, Nat.cast_ofNat]; ring
  have hu2re : (u ^ 2).re = 2 * u.re ^ 2 - ‖u‖ ^ 2 := by
    rw [sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring
  have halg : (1 / 2 : ℝ) * (x - x ^ 2 / 2) + (u + (1 / 2 : ℂ) * u ^ 2).re =
      u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4 := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.add_re, Complex.re_ofReal_mul, hu2re]; simp only [x]; ring
  have hker : phiKernel z w =
      (1 / 2 : ℝ) * (Real.log (1 + x) - (x - x ^ 2 / 2)) +
        (u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4) := by
    unfold phiKernel
    simp only [hw1, ↓reduceIte]
    have h1 : Real.log ‖1 - z / w‖ + (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re =
        Real.log ‖1 - u‖ + (u + (1 / 2 : ℂ) * u ^ 2).re := rfl
    rw [h1, hlog, ← halg]; ring
  rw [hker]
  have h1 : (1 / 2 : ℝ) * |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * (3 * ‖u‖) ^ 3 := by
    calc (1 / 2 : ℝ) * |Real.log (1 + x) - (x - x ^ 2 / 2)|
        ≤ (1 / 2 : ℝ) * (4 * |x| ^ 3) := by gcongr; exact log_one_add_sub_bound hx34
      _ = 2 * |x| ^ 3 := by ring
      _ ≤ 2 * (3 * ‖u‖) ^ 3 := by gcongr
  have hre : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hu4 : ‖u‖ ^ 4 ≤ ‖u‖ ^ 3 := by
    calc ‖u‖ ^ 4 = ‖u‖ * ‖u‖ ^ 3 := by ring
      _ ≤ 1 * ‖u‖ ^ 3 := by gcongr; linarith
      _ = ‖u‖ ^ 3 := one_mul _
  have hpoly : |u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4| ≤ ‖u‖ ^ 3 + (1 / 4 : ℝ) * ‖u‖ ^ 3 := by
    calc |u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4|
        ≤ |u.re * ‖u‖ ^ 2| + |(1 / 4 : ℝ) * ‖u‖ ^ 4| := abs_sub _ _
      _ = |u.re| * ‖u‖ ^ 2 + (1 / 4 : ℝ) * ‖u‖ ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
            abs_of_nonneg (pow_nonneg (norm_nonneg u) 4)]
      _ ≤ ‖u‖ * ‖u‖ ^ 2 + (1 / 4 : ℝ) * ‖u‖ ^ 3 := by gcongr
      _ = ‖u‖ ^ 3 + (1 / 4 : ℝ) * ‖u‖ ^ 3 := by ring
  calc |(1 / 2 : ℝ) * (Real.log (1 + x) - (x - x ^ 2 / 2)) +
        (u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4)|
      ≤ |(1 / 2 : ℝ) * (Real.log (1 + x) - (x - x ^ 2 / 2))| +
          |u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |Real.log (1 + x) - (x - x ^ 2 / 2)| +
          |u.re * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 2 * (3 * ‖u‖) ^ 3 + (‖u‖ ^ 3 + (1 / 4 : ℝ) * ‖u‖ ^ 3) := add_le_add h1 hpoly
    _ ≤ 60 * ‖u‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg u) 3]
    _ = 60 * (‖z‖ / ‖w‖) ^ 3 := by rw [norm_div]

lemma lintegral_ball_abs_log_norm_sub_le_one (a : ℂ) {r : ℝ} (hr1 : r ≤ 1) :
    ∫⁻ w in ball a r, ENNReal.ofReal |Real.log ‖w - a‖| ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  have hm : Measurable fun s : ℝ ↦ ENNReal.ofReal |Real.log s| :=
    ENNReal.measurable_ofReal.comp ((continuous_abs (G := ℝ)).measurable.comp Real.measurable_log)
  rw [BOC.lintegral_ball_comp_norm_sub a r hm]
  calc ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal s * ENNReal.ofReal |Real.log s|
      ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ _ in Ioo (0 : ℝ) r, 1 := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun s hs ↦ ?_)
        have hs0 : 0 < s := hs.1
        have hs1 : s < 1 := hs.2.trans_le hr1
        rw [← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_of_neg (Real.log_neg hs0 hs1), ← Real.log_inv]
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
        calc s * Real.log s⁻¹ ≤ s * (s⁻¹ - 1) := by gcongr
          _ = 1 - s := by field_simp
          _ ≤ 1 := by linarith
    _ = ENNReal.ofReal (2 * Real.pi * r) := by
        rw [setLIntegral_one, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul Real.two_pi_pos.le]

lemma lintegral_ball_abs_log_norm_sub_le (a : ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ w in ball a R, ENNReal.ofReal |Real.log ‖w - a‖| ≤
      ENNReal.ofReal (2 * Real.pi + Real.pi * R ^ 2 * Real.log R) := by
  have hsplit : ball a R = ball a 1 ∪ (ball a R \ ball a 1) := by
    ext w
    simp only [mem_union, mem_ball, Set.mem_sdiff, not_lt]
    constructor
    · intro hw
      by_cases h : dist w a < 1
      · left; exact h
      · right; exact ⟨hw, le_of_not_gt h⟩
    · rintro (hw | ⟨hw, _⟩)
      · exact hw.trans_le hR
      · exact hw
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans ?_
  have h1 := lintegral_ball_abs_log_norm_sub_le_one a le_rfl
  rw [mul_one] at h1
  have h2 : ∫⁻ w in ball a R \ ball a 1, ENNReal.ofReal |Real.log ‖w - a‖| ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * Real.log R) := by
    calc ∫⁻ w in ball a R \ ball a 1, ENNReal.ofReal |Real.log ‖w - a‖|
        ≤ ∫⁻ _ in ball a R \ ball a 1, ENNReal.ofReal (Real.log R) := by
          refine setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball)
            (Filter.Eventually.of_forall fun w hw ↦ ?_)
          apply ENNReal.ofReal_le_ofReal
          have hw1 : 1 ≤ ‖w - a‖ := by simpa [dist_eq_norm] using hw.2
          have hwR : ‖w - a‖ < R := by simpa [dist_eq_norm] using hw.1
          rw [abs_of_nonneg (Real.log_nonneg hw1)]
          exact Real.log_le_log (by linarith) hwR.le
      _ ≤ ∫⁻ _ in ball a R, ENNReal.ofReal (Real.log R) :=
          lintegral_mono_set Set.sdiff_subset
      _ = ENNReal.ofReal (Real.pi * R ^ 2 * Real.log R) := by
          rw [setLIntegral_const, BOC.volume_ball_complex a (by linarith),
            ← ENNReal.ofReal_mul (Real.log_nonneg hR), mul_comm (Real.log R)]
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add Real.two_pi_pos.le (by positivity)]

lemma lintegral_Ioi_inv_sq {R : ℝ} (hR : 0 < R) :
    ∫⁻ s in Ioi R, ENNReal.ofReal (s⁻¹ ^ 2) ≤ ENNReal.ofReal R⁻¹ := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ (Ioc R (R + n)).indicator (fun t ↦ ENNReal.ofReal (t⁻¹ ^ 2)) s
  have hsup : ∀ s, (Ioi R).indicator (fun t ↦ ENNReal.ofReal (t⁻¹ ^ 2)) s = ⨆ n : ℕ, f n s := by
    intro s
    by_cases hs : R < s
    · rw [indicator_of_mem (mem_Ioi.mpr hs)]
      obtain ⟨n, hn⟩ := exists_nat_gt (s - R)
      have hmem : s ∈ Ioc R (R + n) := ⟨hs, by linarith⟩
      refine le_antisymm (le_iSup_of_le n (by simp [f, hmem])) (iSup_le fun k ↦ ?_)
      by_cases hk : s ∈ Ioc R (R + k) <;> simp [f, hk]
    · rw [indicator_of_notMem (fun h ↦ hs (mem_Ioi.mp h))]
      symm
      rw [ENNReal.iSup_eq_zero]
      intro (n : ℕ)
      dsimp only [f]
      rw [indicator_of_notMem (fun (h : s ∈ Ioc R (R + n)) ↦ hs h.1)]
  have hmono : Monotone f := fun m n hmn s ↦
    indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by gcongr)) (fun _ ↦ zero_le) s
  have hmeas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (ENNReal.measurable_ofReal.comp ((measurable_inv.pow_const 2))).indicator measurableSet_Ioc
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [hsup]
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun n ↦ ?_
  rw [lintegral_indicator measurableSet_Ioc]
  have hint : IntervalIntegrable (fun s : ℝ ↦ s⁻¹ ^ 2) volume R (R + n) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_id (α := ℝ)).inv₀ fun s hs ↦ ?_).pow 2
    rw [uIcc_of_le (by linarith)] at hs
    change s ≠ 0
    exact (hR.trans_le hs.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (Filter.Eventually.of_forall fun s ↦ sq_nonneg s⁻¹)]
  apply ENNReal.ofReal_le_ofReal
  have hderiv : ∀ s ∈ uIcc R (R + n), HasDerivAt (fun t : ℝ ↦ -t⁻¹) (s⁻¹ ^ 2) s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hs0 : s ≠ 0 := (hR.trans_le hs.1).ne'
    convert (hasDerivAt_inv hs0).neg using 1
    ring
  rw [← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have : 0 ≤ (R + (n : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
  linarith

lemma lintegral_compl_ball_inv_norm_cube_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ w in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖w‖⁻¹ ^ 3) ≤
      ENNReal.ofReal (2 * Real.pi * R⁻¹) := by
  have hle : ∫⁻ w in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖w‖⁻¹ ^ 3) ≤
      ∫⁻ w, (Ici R).indicator (fun s ↦ ENNReal.ofReal (s⁻¹ ^ 3)) ‖w - (0 : ℂ)‖ := by
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ (ball (0 : ℂ) R)ᶜ
    · have hwR : R ≤ ‖w - (0 : ℂ)‖ := by simpa [mem_ball, dist_zero_right] using hw
      rw [indicator_of_mem hw, indicator_of_mem hwR, sub_zero]
    · rw [indicator_of_notMem hw]; simp
  have hm : Measurable fun s : ℝ ↦ (Ici R).indicator (fun s ↦ ENNReal.ofReal (s⁻¹ ^ 3)) s := by
    refine (ENNReal.measurable_ofReal.comp ?_).indicator measurableSet_Ici
    have hinv3 : Measurable fun s : ℝ ↦ s⁻¹ * (s⁻¹ * s⁻¹) :=
      measurable_inv.mul (measurable_inv.mul measurable_inv)
    simpa only [pow_three] using hinv3
  have hsub : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal s * (Ici R).indicator (fun s ↦ ENNReal.ofReal (s⁻¹ ^ 3)) s =
        (Ici R).indicator (fun s ↦ ENNReal.ofReal (s⁻¹ ^ 2)) s := by
    intro s hs
    by_cases h : R ≤ s
    · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (mem_Ioi.mp hs).le]
      congr 1; field_simp [(mem_Ioi.mp hs).ne']
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  have hset : Ici R ∩ Ioi (0 : ℝ) = Ici R :=
    inter_eq_left.mpr (fun _ hs ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hs, hR]))
  calc ∫⁻ w in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖w‖⁻¹ ^ 3)
      ≤ ∫⁻ w, (Ici R).indicator (fun s ↦ ENNReal.ofReal (s⁻¹ ^ 3)) ‖w - (0 : ℂ)‖ := hle
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi R, ENNReal.ofReal (s⁻¹ ^ 2) := by
        rw [BOC.lintegral_comp_norm_sub (0 : ℂ) hm, setLIntegral_congr_fun measurableSet_Ioi hsub,
          setLIntegral_indicator measurableSet_Ici, hset,
          setLIntegral_congr Ioi_ae_eq_Ici.symm]
    _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal R⁻¹ := by
        gcongr; exact lintegral_Ioi_inv_sq hR
    _ = ENNReal.ofReal (2 * Real.pi * R⁻¹) := (ENNReal.ofReal_mul Real.two_pi_pos.le).symm

lemma lintegral_Ico_one_poly_le {A R₁ : ℝ} (hA : 0 ≤ A) (hR₁ : 1 ≤ R₁) :
    ∫⁻ s in Ico 1 R₁, ENNReal.ofReal s * ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2) ≤
      ENNReal.ofReal (A * R₁ + (1 / 2 : ℝ) * A ^ 2 * Real.log R₁) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ A + (1 / 2 : ℝ) * A ^ 2 * s⁻¹) volume 1 R₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_id (α := ℝ)).inv₀ fun s hs ↦ ?_))
    rw [uIcc_of_le hR₁] at hs; change s ≠ 0; linarith [hs.1]
  have hmono : ∫⁻ s in Ico 1 R₁,
        ENNReal.ofReal s * ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2) ≤
      ∫⁻ s in Ioc 1 R₁, ENNReal.ofReal (A + (1 / 2 : ℝ) * A ^ 2 * s⁻¹) := by
    rw [setLIntegral_congr Ico_ae_eq_Ioc]
    refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun s hs ↦ ?_)
    have hs0 : 0 < s := by linarith [hs.1]
    rw [← ENNReal.ofReal_mul hs0.le]
    apply le_of_eq; congr 1; field_simp
  refine hmono.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1]
  · apply ENNReal.ofReal_le_ofReal
    have hint_inv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 1 R₁ :=
      ((continuousOn_id (α := ℝ)).inv₀ fun s hs ↦ by
        rw [uIcc_of_le hR₁] at hs; change s ≠ 0; linarith [hs.1]).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hR₁,
      intervalIntegral.integral_add intervalIntegrable_const
        (hint_inv.const_mul ((1 / 2 : ℝ) * A ^ 2))]
    have h1 : ∫ _ in (1 : ℝ)..R₁, A = (R₁ - 1) * A := by simp [smul_eq_mul]
    have h2 : ∫ s in (1 : ℝ)..R₁, (1 / 2 : ℝ) * A ^ 2 * s⁻¹ =
        (1 / 2 : ℝ) * A ^ 2 * Real.log R₁ := by
      rw [intervalIntegral.integral_const_mul ((1 / 2 : ℝ) * A ^ 2) (fun s : ℝ ↦ s⁻¹),
        integral_inv_of_pos zero_lt_one (by linarith : 0 < R₁), div_one]
    rw [h1, h2]; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := by linarith [hs.1]
    positivity

/-- Far-field bound for `phiKernel z` outside `B(0, 4A)`. -/
lemma lintegral_phiKernel_far_le (z : ℂ) {A : ℝ} (hA1 : 1 ≤ A) (hzA : ‖z‖ ≤ A) :
    ∫⁻ w in (ball (0 : ℂ) (4 * A))ᶜ, ENNReal.ofReal |phiKernel z w| ≤
      ENNReal.ofReal (30 * Real.pi * A ^ 2) := by
  set R₁ : ℝ := 4 * A
  calc ∫⁻ w in (ball (0 : ℂ) R₁)ᶜ, ENNReal.ofReal |phiKernel z w|
      ≤ ∫⁻ w in (ball (0 : ℂ) R₁)ᶜ, ENNReal.ofReal (60 * A ^ 3) * ENNReal.ofReal (‖w‖⁻¹ ^ 3) := by
        refine setLIntegral_mono_ae' measurableSet_ball.compl
          (Filter.Eventually.of_forall fun w hw ↦ ?_)
        have hwR : R₁ ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hw
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine (phiKernel_far_bound (by linarith) (by linarith)).trans ?_
        rw [div_pow, inv_pow, mul_assoc, div_eq_mul_inv]
        gcongr
    _ = ENNReal.ofReal (60 * A ^ 3) * ∫⁻ w in (ball (0 : ℂ) R₁)ᶜ, ENNReal.ofReal (‖w‖⁻¹ ^ 3) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (60 * A ^ 3) * ENNReal.ofReal (2 * Real.pi * R₁⁻¹) := by
        gcongr; exact lintegral_compl_ball_inv_norm_cube_le (by linarith)
    _ = ENNReal.ofReal (30 * Real.pi * A ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [R₁]; field_simp; ring

/-- Pointwise bound `|Φ(z, w)| ≤ |log |w - z|| + |log |w|| + (polynomial part)`. -/
lemma ofReal_abs_phiKernel_le {z w : ℂ} {A R₁ : ℝ} (hzA : ‖z‖ ≤ A) (hw : w ∈ ball (0 : ℂ) R₁)
    (hw0 : w ≠ 0) (hwz : w ≠ z) :
    ENNReal.ofReal |phiKernel z w| ≤
      ENNReal.ofReal |Real.log ‖w - z‖| + ENNReal.ofReal |Real.log ‖w‖| +
        (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
          (fun w ↦ ENNReal.ofReal (A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2)) w := by
  have hA : 0 ≤ A := (norm_nonneg z).trans hzA
  have hlog_eq : Real.log ‖1 - z / w‖ = Real.log ‖w - z‖ - Real.log ‖w‖ := by
    have : 1 - z / w = (w - z) / w := by field_simp [hw0]
    rw [this, norm_div, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hwz)).ne'
      (norm_pos_iff.mpr hw0).ne']
  have hpoly : |(if 1 ≤ ‖w‖ then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0)| ≤
      if 1 ≤ ‖w‖ then A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2 else 0 := by
    split_ifs with h
    · calc |(z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re|
          ≤ ‖z / w + (1 / 2 : ℂ) * (z / w) ^ 2‖ := Complex.abs_re_le_norm _
        _ ≤ ‖z / w‖ + ‖(1 / 2 : ℂ) * (z / w) ^ 2‖ := norm_add_le _ _
        _ ≤ A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2 := by
            simp only [norm_mul, norm_div, norm_pow]; norm_num; gcongr
    · simp
  have hsum : |phiKernel z w| ≤ |Real.log ‖w - z‖| + |Real.log ‖w‖| +
      if 1 ≤ ‖w‖ then A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2 else 0 := by
    unfold phiKernel
    calc |Real.log ‖1 - z / w‖ + if 1 ≤ ‖w‖ then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0|
        ≤ |Real.log ‖w - z‖ - Real.log ‖w‖| +
            |if 1 ≤ ‖w‖ then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0| := by
          rw [hlog_eq]; exact abs_add_le _ _
      _ ≤ |Real.log ‖w - z‖| + |Real.log ‖w‖| +
            if 1 ≤ ‖w‖ then A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2 else 0 := by
          gcongr; exact abs_sub _ _
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  by_cases h : 1 ≤ ‖w‖
  · have hm : w ∈ ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1 :=
      ⟨hw, by simpa [mem_ball, dist_zero_right] using h⟩
    simp only [h, ↓reduceIte, indicator_of_mem hm, le_refl]
  · have hm : w ∉ ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1 := by simp [mem_ball, dist_zero_right, h]
    simp only [h, ↓reduceIte, ENNReal.ofReal_zero, indicator_of_notMem hm, le_refl]

/-- The polynomial part integrates over the annulus `1 ≤ |w| < R₁` to `O(A R₁ + A² log R₁)`. -/
lemma lintegral_poly_annulus_le {A R₁ : ℝ} (hA : 0 ≤ A) (hR₁ : 1 ≤ R₁) :
    ∫⁻ w in ball (0 : ℂ) R₁,
      (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
        (fun w ↦ ENNReal.ofReal (A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2)) w ≤
      ENNReal.ofReal (2 * Real.pi * (A * R₁ + (1 / 2 : ℝ) * A ^ 2 * Real.log R₁)) := by
  have heq : (fun w : ℂ ↦ (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
      (fun w ↦ ENNReal.ofReal
        (A / ‖w - (0 : ℂ)‖ + (1 / 2 : ℝ) * (A / ‖w - (0 : ℂ)‖) ^ 2)) w) =
      fun w ↦ (Ico 1 R₁).indicator
        (fun s ↦ ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2)) ‖w - (0 : ℂ)‖ := by
    ext w
    by_cases hw : w ∈ ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1
    · have hmem : ‖w - (0 : ℂ)‖ ∈ Ico 1 R₁ :=
        ⟨by simpa [mem_ball, dist_zero_right] using hw.2,
         by simpa [mem_ball, dist_zero_right] using hw.1⟩
      rw [indicator_of_mem hw, indicator_of_mem hmem]
    · have hnot : ‖w - (0 : ℂ)‖ ∉ Ico 1 R₁ := fun hmem ↦ hw
        ⟨by simpa [mem_ball, dist_zero_right] using hmem.2,
         by simpa [mem_ball, dist_zero_right] using hmem.1⟩
      rw [indicator_of_notMem hw, indicator_of_notMem hnot]
  have hm : Measurable (fun s : ℝ ↦ (Ico 1 R₁).indicator
      (fun s ↦ ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2)) s) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).add
      (measurable_const.mul ((measurable_const.div measurable_id).pow_const 2)))).indicator
      measurableSet_Ico
  have hsub : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s * (Ico 1 R₁).indicator
      (fun s ↦ ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2)) s =
      (Ico 1 R₁).indicator (fun s ↦
        ENNReal.ofReal s * ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2)) s := by
    intro s _
    by_cases hs : s ∈ Ico 1 R₁ <;> simp [hs]
  calc ∫⁻ w in ball (0 : ℂ) R₁,
      (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
        (fun w ↦ ENNReal.ofReal (A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2)) w
      ≤ ∫⁻ w, (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
          (fun w ↦ ENNReal.ofReal
            (A / ‖w - (0 : ℂ)‖ + (1 / 2 : ℝ) * (A / ‖w - (0 : ℂ)‖) ^ 2)) w := by
        simp only [sub_zero]
        exact setLIntegral_le_lintegral (μ := volume) _ _
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ s in Ico 1 R₁, ENNReal.ofReal s *
            ENNReal.ofReal (A / s + (1 / 2 : ℝ) * (A / s) ^ 2) := by
        rw [heq, BOC.lintegral_comp_norm_sub (0 : ℂ) hm,
          setLIntegral_congr_fun measurableSet_Ioi hsub,
          setLIntegral_indicator measurableSet_Ico,
          inter_eq_left.mpr (fun _ hs ↦ mem_Ioi.mpr (by linarith [hs.1]))]
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (A * R₁ + (1 / 2 : ℝ) * A ^ 2 * Real.log R₁) :=
        mul_le_mul_of_nonneg_left (lintegral_Ico_one_poly_le hA hR₁) zero_le
    _ = ENNReal.ofReal (2 * Real.pi * (A * R₁ + (1 / 2 : ℝ) * A ^ 2 * Real.log R₁)) :=
        (ENNReal.ofReal_mul Real.two_pi_pos.le).symm

/-- Near-field bound for `phiKernel z` on `B(0, 4A)`. -/
lemma lintegral_phiKernel_near_le (z : ℂ) {A : ℝ} (hA1 : 1 ≤ A) (hzA : ‖z‖ ≤ A) :
    ∫⁻ w in ball (0 : ℂ) (4 * A), ENNReal.ofReal |phiKernel z w| ≤
      ENNReal.ofReal ((2 * Real.pi + Real.pi * (5 * A) ^ 2 * Real.log (5 * A)) +
        (2 * Real.pi + Real.pi * (4 * A) ^ 2 * Real.log (4 * A)) +
        (2 * Real.pi * (A * (4 * A) + (1 / 2 : ℝ) * A ^ 2 * Real.log (4 * A)))) := by
  set R₁ : ℝ := 4 * A
  have hnear_ae : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) R₁)),
      ENNReal.ofReal |phiKernel z w| ≤
        ENNReal.ofReal |Real.log ‖w - z‖| + ENNReal.ofReal |Real.log ‖w‖| +
          (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
            (fun w ↦ ENNReal.ofReal (A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2)) w := by
    have h0z : ({0, z} : Set ℂ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({0, z} : Set ℂ)).measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0z] with w hw hne
    exact ofReal_abs_phiKernel_le hzA hw (fun h ↦ hne (by simp [h])) (fun h ↦ hne (by simp [h]))
  have h1 : ∫⁻ w in ball (0 : ℂ) R₁, ENNReal.ofReal |Real.log ‖w - z‖| ≤
      ENNReal.ofReal (2 * Real.pi + Real.pi * (5 * A) ^ 2 * Real.log (5 * A)) := by
    have hsub : ball (0 : ℂ) R₁ ⊆ ball z (5 * A) := fun w hw ↦ by
      rw [mem_ball, dist_zero_right] at hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
        _ < R₁ + A := by linarith
        _ = 5 * A := by ring
    exact (lintegral_mono_set hsub).trans (lintegral_ball_abs_log_norm_sub_le z (by linarith))
  have h2 : ∫⁻ w in ball (0 : ℂ) R₁, ENNReal.ofReal |Real.log ‖w‖| ≤
      ENNReal.ofReal (2 * Real.pi + Real.pi * R₁ ^ 2 * Real.log R₁) := by
    have heq : (fun w : ℂ ↦ ENNReal.ofReal |Real.log ‖w‖|) =
        fun w ↦ ENNReal.ofReal |Real.log ‖w - 0‖| := by simp
    rw [heq]; exact lintegral_ball_abs_log_norm_sub_le (0 : ℂ) (by linarith)
  have h3 := lintegral_poly_annulus_le (A := A) (R₁ := R₁) (by linarith) (by linarith)
  have hm1 : Measurable (fun w : ℂ ↦ ENNReal.ofReal |Real.log ‖w - z‖|) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs (G := ℝ)).measurable.comp
      (Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_id.sub_const z))))
  have hm2 : Measurable (fun w : ℂ ↦ ENNReal.ofReal |Real.log ‖w‖|) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs (G := ℝ)).measurable.comp
      (Real.measurable_log.comp continuous_norm.measurable))
  have hm12 : Measurable (fun w : ℂ ↦
      ENNReal.ofReal |Real.log ‖w - z‖| + ENNReal.ofReal |Real.log ‖w‖|) := hm1.add hm2
  calc ∫⁻ w in ball (0 : ℂ) R₁, ENNReal.ofReal |phiKernel z w|
      ≤ ∫⁻ w in ball (0 : ℂ) R₁, (ENNReal.ofReal |Real.log ‖w - z‖| +
          ENNReal.ofReal |Real.log ‖w‖| +
          (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
            (fun w ↦ ENNReal.ofReal (A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2)) w) :=
        lintegral_mono_ae hnear_ae
    _ = (∫⁻ w in ball (0 : ℂ) R₁, ENNReal.ofReal |Real.log ‖w - z‖|) +
          (∫⁻ w in ball (0 : ℂ) R₁, ENNReal.ofReal |Real.log ‖w‖|) +
          (∫⁻ w in ball (0 : ℂ) R₁, (ball (0 : ℂ) R₁ \ ball (0 : ℂ) 1).indicator
            (fun w ↦ ENNReal.ofReal (A / ‖w‖ + (1 / 2 : ℝ) * (A / ‖w‖) ^ 2)) w) := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (2 * Real.pi + Real.pi * (5 * A) ^ 2 * Real.log (5 * A)) +
          ENNReal.ofReal (2 * Real.pi + Real.pi * R₁ ^ 2 * Real.log R₁) +
          ENNReal.ofReal (2 * Real.pi * (A * R₁ + (1 / 2 : ℝ) * A ^ 2 * Real.log R₁)) := by
        gcongr
    _ = _ := by
        have hlog5 : 0 ≤ Real.log (5 * A) := Real.log_nonneg (by linarith)
        have hlogR₁ : 0 ≤ Real.log R₁ := Real.log_nonneg (by linarith)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The constants arising from the near and far field are `≤ 500 π A² (1 + log A)`. -/
lemma phiKernel_const_le {A : ℝ} (hA1 : 1 ≤ A) :
    ((2 * Real.pi + Real.pi * (5 * A) ^ 2 * Real.log (5 * A)) +
        (2 * Real.pi + Real.pi * (4 * A) ^ 2 * Real.log (4 * A)) +
        (2 * Real.pi * (A * (4 * A) + (1 / 2 : ℝ) * A ^ 2 * Real.log (4 * A)))) +
      30 * Real.pi * A ^ 2 ≤ 500 * Real.pi * A ^ 2 * (1 + Real.log A) := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hl5 : Real.log (5 * A) ≤ 4 + Real.log A := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hl4 : Real.log (4 * A) ≤ 3 + Real.log A := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle1 : 2 * Real.pi ≤ 2 * Real.pi * A ^ 2 := by nlinarith
  have hle2 : Real.pi * (5 * A) ^ 2 * Real.log (5 * A) ≤
      25 * Real.pi * A ^ 2 * (4 + Real.log A) := by
    have : Real.pi * (5 * A) ^ 2 * Real.log (5 * A) = 25 * Real.pi * A ^ 2 * Real.log (5 * A) := by
      ring
    rw [this]; gcongr
  have hle3 : Real.pi * (4 * A) ^ 2 * Real.log (4 * A) ≤
      16 * Real.pi * A ^ 2 * (3 + Real.log A) := by
    have : Real.pi * (4 * A) ^ 2 * Real.log (4 * A) = 16 * Real.pi * A ^ 2 * Real.log (4 * A) := by
      ring
    rw [this]; gcongr
  have hle4 : 2 * Real.pi * (A * (4 * A) + (1 / 2 : ℝ) * A ^ 2 * Real.log (4 * A)) ≤
      2 * Real.pi * (4 * A ^ 2 + (1 / 2 : ℝ) * A ^ 2 * (3 + Real.log A)) := by
    have : A * (4 * A) = 4 * A ^ 2 := by ring
    rw [this]; gcongr
  calc _ ≤ (2 * Real.pi * A ^ 2 + 25 * Real.pi * A ^ 2 * (4 + Real.log A)) +
          (2 * Real.pi * A ^ 2 + 16 * Real.pi * A ^ 2 * (3 + Real.log A)) +
          (2 * Real.pi * (4 * A ^ 2 + (1 / 2 : ℝ) * A ^ 2 * (3 + Real.log A))) +
          30 * Real.pi * A ^ 2 := by linarith [hle1, hle2, hle3, hle4]
    _ = Real.pi * A ^ 2 * (193 + 42 * Real.log A) := by ring
    _ ≤ Real.pi * A ^ 2 * (500 * (1 + Real.log A)) := by gcongr; linarith
    _ = 500 * Real.pi * A ^ 2 * (1 + Real.log A) := by ring

lemma lintegral_abs_phiKernel_le (z : ℂ) :
    ∫⁻ w, ENNReal.ofReal |phiKernel z w| ≤
      ENNReal.ofReal (500 * Real.pi * (max 1 ‖z‖) ^ 2 * (1 + Real.log (max 1 ‖z‖))) := by
  set A : ℝ := max 1 ‖z‖
  have hA1 : 1 ≤ A := le_max_left 1 ‖z‖
  have hzA : ‖z‖ ≤ A := le_max_right 1 ‖z‖
  have huniv : (univ : Set ℂ) = ball (0 : ℂ) (4 * A) ∪ (ball (0 : ℂ) (4 * A))ᶜ :=
    (union_compl_self _).symm
  have hlog5 : 0 ≤ Real.log (5 * A) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log (4 * A) := Real.log_nonneg (by linarith)
  rw [← setLIntegral_univ, huniv]
  refine ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_phiKernel_near_le z hA1 hzA)
    (lintegral_phiKernel_far_le z hA1 hzA))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (phiKernel_const_le hA1)

lemma integrable_phiKernel_volume (z : ℂ) : Integrable (phiKernel z) volume := by
  refine ⟨(measurable_phiKernel z).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ w, ENNReal.ofReal ‖phiKernel z w‖
      = ∫⁻ w, ENNReal.ofReal |phiKernel z w| := by simp only [Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal (500 * Real.pi * (max 1 ‖z‖) ^ 2 * (1 + Real.log (max 1 ‖z‖))) :=
        lintegral_abs_phiKernel_le z
    _ < ∞ := ENNReal.ofReal_lt_top

lemma integrable_phiKernel_translateMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ z : ℂ) :
    Integrable (phiKernel z) (translateMeasure μ ζ) :=
  ((integrable_phiKernel_volume z).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (translateMeasure_le_smul hφ ζ)

lemma lintegral_abs_phiKernel_translateMeasure_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ z : ℂ) :
    ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ) ≤
      ENNReal.ofReal (M * (500 * Real.pi * (max 1 ‖z‖) ^ 2 * (1 + Real.log (max 1 ‖z‖)))) := by
  have hM : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
  calc ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ)
      ≤ ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(ENNReal.ofReal M • volume) :=
        lintegral_mono' (translateMeasure_le_smul hφ ζ) le_rfl
    _ = ENNReal.ofReal M * ∫⁻ w, ENNReal.ofReal |phiKernel z w| := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal M *
          ENNReal.ofReal (500 * Real.pi * (max 1 ‖z‖) ^ 2 * (1 + Real.log (max 1 ‖z‖))) := by
        gcongr; exact lintegral_abs_phiKernel_le z
    _ = ENNReal.ofReal (M * (500 * Real.pi * (max 1 ‖z‖) ^ 2 * (1 + Real.log (max 1 ‖z‖)))) :=
        (ENNReal.ofReal_mul hM).symm

lemma phiTrans_growth_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ z : ℂ,
      |phiTrans μ ζ z| ≤ C * M * (1 + ‖z‖ ^ 2 * Real.log (max 1 ‖z‖)) := by
  refine ⟨2000 * (Real.exp 1) ^ 2, by positivity, fun ζ z ↦ ?_⟩
  set A : ℝ := max 1 ‖z‖
  have hA1 : 1 ≤ A := le_max_left 1 ‖z‖
  have hM : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
  have hle : ENNReal.ofReal |∫ w, phiKernel z w ∂(translateMeasure μ ζ)| ≤
      ENNReal.ofReal (M * (500 * Real.pi * A ^ 2 * (1 + Real.log A))) := by
    calc ENNReal.ofReal |∫ w, phiKernel z w ∂(translateMeasure μ ζ)|
        = ‖∫ w, phiKernel z w ∂(translateMeasure μ ζ)‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ w, ‖phiKernel z w‖ₑ ∂(translateMeasure μ ζ) :=
          eNorm_integral_le_lintegral_eNorm (phiKernel z)
      _ = ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ) :=
          lintegral_congr fun w ↦ Real.eNorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (M * (500 * Real.pi * A ^ 2 * (1 + Real.log A))) :=
          lintegral_abs_phiKernel_translateMeasure_le hφ ζ z
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have habs : |∫ w, phiKernel z w ∂(translateMeasure μ ζ)| ≤
      M * (500 * Real.pi * A ^ 2 * (1 + Real.log A)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hA_cmp : A ^ 2 * (1 + Real.log A) ≤ 2 * (Real.exp 1) ^ 2 * (1 + ‖z‖ ^ 2 * Real.log A) := by
    by_cases hz : ‖z‖ ≤ Real.exp 1
    · have hAe : A ≤ Real.exp 1 := max_le (Real.one_le_exp zero_le_one) hz
      have hle1 : Real.log A ≤ 1 := by
        simpa [Real.log_exp] using Real.log_le_log (by linarith) hAe
      have h1 : A ^ 2 * (1 + Real.log A) ≤ (Real.exp 1) ^ 2 * 2 := by
        nlinarith [sq_nonneg A, sq_nonneg (Real.exp 1)]
      have h2 : 1 ≤ 1 + ‖z‖ ^ 2 * Real.log A := by nlinarith [sq_nonneg ‖z‖]
      nlinarith [sq_nonneg (Real.exp 1)]
    · push Not at hz
      have hAz : A = ‖z‖ := max_eq_right (le_trans (Real.one_le_exp zero_le_one) hz.le)
      have hl1 : 1 < Real.log A := by
        rw [hAz, ← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hz
      have h1 : A ^ 2 * (1 + Real.log A) ≤ 2 * (‖z‖ ^ 2 * Real.log A) := by
        calc A ^ 2 * (1 + Real.log A) = ‖z‖ ^ 2 * (1 + Real.log A) := by rw [hAz]
          _ ≤ ‖z‖ ^ 2 * (Real.log A + Real.log A) := by gcongr
          _ = 2 * (‖z‖ ^ 2 * Real.log A) := by ring
      have he1 : 1 ≤ (Real.exp 1) ^ 2 := by
        have := Real.one_le_exp zero_le_one; nlinarith
      calc A ^ 2 * (1 + Real.log A) ≤ 2 * (‖z‖ ^ 2 * Real.log A) := h1
        _ ≤ 2 * 1 * (1 + ‖z‖ ^ 2 * Real.log A) := by nlinarith [sq_nonneg ‖z‖]
        _ ≤ 2 * (Real.exp 1) ^ 2 * (1 + ‖z‖ ^ 2 * Real.log A) := by gcongr
  calc |phiTrans μ ζ z|
      = (2 / Real.pi) * |∫ w, phiKernel z w ∂(translateMeasure μ ζ)| := by
        unfold phiTrans; rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 / Real.pi) * (M * (500 * Real.pi * A ^ 2 * (1 + Real.log A))) := by gcongr
    _ = 1000 * M * (A ^ 2 * (1 + Real.log A)) := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ 1000 * M * (2 * (Real.exp 1) ^ 2 * (1 + ‖z‖ ^ 2 * Real.log A)) := by gcongr
    _ = 2000 * (Real.exp 1) ^ 2 * M * (1 + ‖z‖ ^ 2 * Real.log A) := by ring

/-! ### Equicontinuity of `phiTrans` -/

lemma abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, min_comm]; exact this hb ha (le_of_not_ge hab)
  rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)),
    neg_sub, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), ← Real.log_div hb.ne' ha.ne']
  have h1 : b / a = 1 + (b - a) / a := by field_simp; ring
  rw [h1]
  have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + (b - a) / a by positivity)
  linarith

lemma phiKernel_diff_far {R : ℝ} (hR : 0 < R) {z w ξ : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hw : w ∈ closedBall (0 : ℂ) R)
    (hξ : 2 * R + 2 ≤ ‖ξ‖) :
    |phiKernel z ξ - phiKernel w ξ| ≤ (2 * R ^ 2 / ‖ξ‖ ^ 3) * dist z w := by
  have hξ1 : 1 ≤ ‖ξ‖ := by linarith
  have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  let F : ℂ → ℂ := fun u ↦ Complex.log (1 - u / ξ) + u / ξ + (1 / 2 : ℂ) * (u / ξ) ^ 2
  have hF_re : ∀ u : ℂ, (F u).re = phiKernel u ξ := fun u ↦ by
    unfold phiKernel; simp only [F, hξ1, ↓reduceIte, Complex.add_re, Complex.log_re]; ring
  have hdiff : ∀ u ∈ closedBall (0 : ℂ) R,
      HasDerivAt F (-u ^ 2 / (ξ ^ 2 * (ξ - u))) u := by
    intro u hu
    have huR : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hu
    have hsub : ‖u / ξ‖ < 1 := by rw [norm_div, div_lt_one (by linarith)]; linarith
    have hslit : 1 - u / ξ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : |(u / ξ).re| ≤ ‖u / ξ‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.one_re]; linarith [le_abs_self (u / ξ).re]
    have hξu : ξ - u ≠ 0 := by
      intro h; have h' : ξ = u := sub_eq_zero.mp h
      rw [h', div_self (fun hu0 ↦ hξ0 (h'.trans hu0)), norm_one] at hsub
      exact lt_irrefl _ hsub
    have hd2 : HasDerivAt (fun x : ℂ ↦ x / ξ) (1 / ξ) u := (hasDerivAt_id' u).div_const ξ
    have hd1 : HasDerivAt (fun x : ℂ ↦ 1 - x / ξ) (-(1 / ξ)) u := hd2.const_sub (1 : ℂ)
    have hdlog := hd1.clog hslit
    have hd3 := (hd2.pow 2).const_mul (1 / 2 : ℂ)
    have hsum := (hdlog.add hd2).add hd3
    have hderiv_eq : -(1 / ξ) / (1 - u / ξ) + 1 / ξ +
        (1 / 2 : ℂ) * (↑2 * (u / ξ) ^ (2 - 1) * (1 / ξ)) =
        -u ^ 2 / (ξ ^ 2 * (ξ - u)) := by
      have h1u : 1 - u / ξ ≠ 0 := by
        intro h
        apply hξu
        have h' : ξ - u = ξ * (1 - u / ξ) := by field_simp [hξ0]
        rw [h', h, mul_zero]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      field_simp [hξ0, hξu, h1u]
      ring
    exact hsum.congr_deriv hderiv_eq
  have hbound : ∀ u ∈ closedBall (0 : ℂ) R, ‖deriv F u‖ ≤ 2 * R ^ 2 / ‖ξ‖ ^ 3 := by
    intro u hu
    rw [(hdiff u hu).deriv]
    have huR : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hu
    have hξu : ‖ξ‖ / 2 ≤ ‖ξ - u‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub ξ u 0
      simp only [sub_zero] at htri
      linarith
    rw [norm_div, norm_neg, norm_pow, norm_mul, norm_pow]
    calc ‖u‖ ^ 2 / (‖ξ‖ ^ 2 * ‖ξ - u‖)
        ≤ R ^ 2 / (‖ξ‖ ^ 2 * (‖ξ‖ / 2)) := by gcongr
      _ = 2 * R ^ 2 / ‖ξ‖ ^ 3 := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (hdiff u hu).differentiableAt) hbound (convex_closedBall 0 R) hw hz
  calc |phiKernel z ξ - phiKernel w ξ|
      = |(F z - F w).re| := by rw [Complex.sub_re, hF_re, hF_re]
    _ ≤ ‖F z - F w‖ := Complex.abs_re_le_norm _
    _ ≤ (2 * R ^ 2 / ‖ξ‖ ^ 3) * ‖z - w‖ := hmv
    _ = (2 * R ^ 2 / ‖ξ‖ ^ 3) * dist z w := by rw [dist_eq_norm]

lemma lintegral_ball_abs_log_div_le (a : ℂ) {d k : ℝ} (hd : 0 < d) (hk3 : k ≤ 3) :
    ∫⁻ ξ in ball a (k * d), ENNReal.ofReal |Real.log (‖ξ - a‖ / d)| ≤
      ENNReal.ofReal (12 * Real.pi * k * d ^ 2) := by
  have hm : Measurable fun s : ℝ ↦ ENNReal.ofReal |Real.log (s / d)| :=
    ENNReal.measurable_ofReal.comp ((continuous_abs (G := ℝ)).measurable.comp
      (Real.measurable_log.comp (measurable_id.div_const d)))
  rw [BOC.lintegral_ball_comp_norm_sub a (k * d) hm]
  calc ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ s in Ioo (0 : ℝ) (k * d), ENNReal.ofReal s * ENNReal.ofReal |Real.log (s / d)|
      ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ _ in Ioo (0 : ℝ) (k * d), ENNReal.ofReal (6 * d) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun s hs ↦ ?_)
        have hs0 : 0 < s := hs.1
        rw [← ENNReal.ofReal_mul hs0.le]
        apply ENNReal.ofReal_le_ofReal
        set t : ℝ := s / d
        have ht0 : 0 < t := div_pos hs0 hd
        have ht3 : t < 3 := by rw [div_lt_iff₀ hd]; nlinarith [hs.2]
        have htl : t * |Real.log t| ≤ 6 := by
          by_cases ht1 : t < 1
          · rw [abs_of_neg (Real.log_neg ht0 ht1), ← Real.log_inv]
            have := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
            calc t * Real.log t⁻¹ ≤ t * (t⁻¹ - 1) := by gcongr
              _ = 1 - t := by field_simp
              _ ≤ 6 := by linarith
          · push Not at ht1
            rw [abs_of_nonneg (Real.log_nonneg ht1)]
            have hle := Real.log_le_sub_one_of_pos ht0
            calc t * Real.log t ≤ t * (t - 1) := by gcongr
              _ ≤ 3 * (3 - 1) := by gcongr
              _ = 6 := by norm_num
        calc s * |Real.log (s / d)| = d * (t * |Real.log t|) := by simp only [t]; field_simp
          _ ≤ d * 6 := by gcongr
          _ = 6 * d := by ring
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (k * d * (6 * d)) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring_nf
    _ = ENNReal.ofReal (12 * Real.pi * k * d ^ 2) := by
        rw [← ENNReal.ofReal_mul Real.two_pi_pos.le]; congr 1; ring

/-! ### Equicontinuity of the translated potentials

The Lipschitz estimate for `phiTrans μ ζ` on `closedBall 0 R` follows from an `L¹` bound for the
kernel difference `phiKernel z - phiKernel w`: a far-field bound and a near-field bound by an
explicit majorant `kernelMajorant`. -/

/-- The local logarithmic singularity `|log (‖ξ - a‖ / d)|` on the ball `B(a, k d)`. -/
def logTerm (a : ℂ) (d k : ℝ) : ℂ → ℝ≥0∞ :=
  (ball a (k * d)).indicator fun ξ ↦ ENNReal.ofReal |Real.log (‖ξ - a‖ / d)|

/-- The singularity `‖ξ - a‖⁻¹` on the ball `B(a, r)`. -/
def invTerm (a : ℂ) (r : ℝ) : ℂ → ℝ≥0∞ :=
  (ball a r).indicator fun ξ ↦ ENNReal.ofReal ‖ξ - a‖⁻¹

/-- Pointwise majorant of `|phiKernel z ξ - phiKernel w ξ|` on `B(0, R₂)`. -/
def kernelMajorant (z w : ℂ) (R R₂ : ℝ) (ξ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + R) * dist z w) +
    (logTerm z (dist z w) 2 ξ + logTerm w (dist z w) 3 ξ +
      ENNReal.ofReal (2 * dist z w) * invTerm z (R₂ + R) ξ)

lemma measurable_logTerm (a : ℂ) (d k : ℝ) : Measurable (logTerm a d k) :=
  (ENNReal.measurable_ofReal.comp ((continuous_abs (G := ℝ)).measurable.comp
    (Real.measurable_log.comp
      ((continuous_norm.measurable.comp (measurable_id.sub_const a)).div_const d)))).indicator
    measurableSet_ball

lemma measurable_invTerm (a : ℂ) (r : ℝ) : Measurable (invTerm a r) :=
  (ENNReal.measurable_ofReal.comp
    (continuous_norm.measurable.comp (measurable_id.sub_const a)).inv).indicator
    measurableSet_ball

lemma phiKernel_sub_eq {z w ξ : ℂ} (hξ0 : ξ ≠ 0) (hξz : ξ ≠ z) (hξw : ξ ≠ w) :
    phiKernel z ξ - phiKernel w ξ =
      (Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖) +
        if 1 ≤ ‖ξ‖ then ((z - w) / ξ + (1 / 2 : ℂ) * ((z ^ 2 - w ^ 2) / ξ ^ 2)).re else 0 := by
  unfold phiKernel
  have hz_eq : Real.log ‖1 - z / ξ‖ = Real.log ‖ξ - z‖ - Real.log ‖ξ‖ := by
    have : 1 - z / ξ = (ξ - z) / ξ := by field_simp [hξ0]
    rw [this, norm_div, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hξz)).ne'
      (norm_pos_iff.mpr hξ0).ne']
  have hw_eq : Real.log ‖1 - w / ξ‖ = Real.log ‖ξ - w‖ - Real.log ‖ξ‖ := by
    have : 1 - w / ξ = (ξ - w) / ξ := by field_simp [hξ0]
    rw [this, norm_div, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hξw)).ne'
      (norm_pos_iff.mpr hξ0).ne']
  split_ifs with h1
  · rw [hz_eq, hw_eq]
    have : (z / ξ + (1 / 2 : ℂ) * (z / ξ) ^ 2).re - (w / ξ + (1 / 2 : ℂ) * (w / ξ) ^ 2).re =
        ((z - w) / ξ + (1 / 2 : ℂ) * ((z ^ 2 - w ^ 2) / ξ ^ 2)).re := by
      rw [← Complex.sub_re]; congr 1; ring
    linarith
  · rw [hz_eq, hw_eq]; ring

/-- The polynomial part of the kernel difference is `≤ (1 + R) |z - w|`. -/
lemma abs_polyPart_le {R : ℝ} (hR : 0 < R) {z w ξ : ℂ} (hzR : ‖z‖ ≤ R) (hwR : ‖w‖ ≤ R) :
    |if 1 ≤ ‖ξ‖ then ((z - w) / ξ + (1 / 2 : ℂ) * ((z ^ 2 - w ^ 2) / ξ ^ 2)).re else 0| ≤
      (1 + R) * dist z w := by
  split_ifs with h1
  · calc |((z - w) / ξ + (1 / 2 : ℂ) * ((z ^ 2 - w ^ 2) / ξ ^ 2)).re|
        ≤ ‖(z - w) / ξ + (1 / 2 : ℂ) * ((z ^ 2 - w ^ 2) / ξ ^ 2)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(z - w) / ξ‖ + ‖(1 / 2 : ℂ) * ((z - w) * (z + w) / ξ ^ 2)‖ := by
          have : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
          rw [this]; exact norm_add_le _ _
      _ = ‖z - w‖ / ‖ξ‖ + (1 / 2 : ℝ) * (‖z - w‖ * ‖z + w‖ / ‖ξ‖ ^ 2) := by
          simp only [norm_mul, norm_div, norm_pow]; norm_num
      _ ≤ dist z w / 1 + (1 / 2 : ℝ) * (dist z w * (R + R) / 1 ^ 2) := by
          rw [← dist_eq_norm]; gcongr
          exact (norm_add_le z w).trans (add_le_add hzR hwR)
      _ = (1 + R) * dist z w := by ring
  · simp only [abs_zero]; positivity

/-- The logarithmic part of the kernel difference is bounded by the singular terms. -/
lemma ofReal_abs_log_sub_log_le {R R₂ : ℝ} {z w ξ : ℂ} (hzR : ‖z‖ ≤ R) (hzw : z ≠ w)
    (hξz : ξ ≠ z) (hξw : ξ ≠ w) (hξ : ‖ξ‖ < R₂) :
    ENNReal.ofReal |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖| ≤
      logTerm z (dist z w) 2 ξ + logTerm w (dist z w) 3 ξ +
        ENNReal.ofReal (2 * dist z w) * invTerm z (R₂ + R) ξ := by
  unfold logTerm invTerm
  set d : ℝ := dist z w
  have hd : 0 < d := dist_pos.mpr hzw
  have hnz : 0 < ‖ξ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hξz)
  have hnw : 0 < ‖ξ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hξw)
  by_cases hm : ξ ∈ ball z (2 * d)
  · have hmw : ξ ∈ ball w (3 * d) := by
      rw [mem_ball] at hm ⊢; have htri := dist_triangle ξ z w; linarith
    have hlog_div : Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖ =
        Real.log (‖ξ - z‖ / d) - Real.log (‖ξ - w‖ / d) := by
      rw [Real.log_div hnz.ne' hd.ne', Real.log_div hnw.ne' hd.ne']; ring
    have hle_abs : |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖| ≤
        |Real.log (‖ξ - z‖ / d)| + |Real.log (‖ξ - w‖ / d)| := by
      rw [hlog_div]; exact abs_sub _ _
    rw [indicator_of_mem hm, indicator_of_mem hmw]
    calc ENNReal.ofReal |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖|
        ≤ ENNReal.ofReal (|Real.log (‖ξ - z‖ / d)| + |Real.log (‖ξ - w‖ / d)|) :=
          ENNReal.ofReal_le_ofReal hle_abs
      _ = ENNReal.ofReal |Real.log (‖ξ - z‖ / d)| + ENNReal.ofReal |Real.log (‖ξ - w‖ / d)| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := le_add_right le_rfl
  · have hmR : ξ ∈ ball z (R₂ + R) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖ξ - z‖ ≤ ‖ξ‖ + ‖z‖ := norm_sub_le ξ z
        _ < R₂ + R := by linarith
    have h2d : 2 * d ≤ ‖ξ - z‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hm
    have hmin : (1 / 2 : ℝ) * ‖ξ - z‖ ≤ min ‖ξ - z‖ ‖ξ - w‖ := by
      refine le_min (by linarith) ?_
      have := norm_sub_le_norm_sub_add_norm_sub ξ w z
      rw [norm_sub_rev w z, ← dist_eq_norm z w] at this; linarith
    have hdiff : |‖ξ - z‖ - ‖ξ - w‖| ≤ d := by
      refine (abs_norm_sub_norm_le (ξ - z) (ξ - w)).trans_eq ?_
      rw [sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
    have hlog_le : |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖| ≤ 2 * d * ‖ξ - z‖⁻¹ := by
      calc |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖|
          ≤ |‖ξ - z‖ - ‖ξ - w‖| / min ‖ξ - z‖ ‖ξ - w‖ := abs_log_sub_log_le hnz hnw
        _ ≤ d / ((1 / 2 : ℝ) * ‖ξ - z‖) := by gcongr
        _ = 2 * d * ‖ξ - z‖⁻¹ := by field_simp
    rw [indicator_of_mem hmR, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal hlog_le).trans (le_add_left le_rfl)

/-- Pointwise bound `|phiKernel z ξ - phiKernel w ξ| ≤ kernelMajorant` on `B(0, R₂)`. -/
lemma ofReal_abs_phiKernel_sub_le {R R₂ : ℝ} (hR : 0 < R) {z w ξ : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hw : w ∈ closedBall (0 : ℂ) R) (hzw : z ≠ w)
    (hξ : ξ ∈ ball (0 : ℂ) R₂) (hξ0 : ξ ≠ 0) (hξz : ξ ≠ z) (hξw : ξ ≠ w) :
    ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ≤ kernelMajorant z w R R₂ ξ := by
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
  have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
  calc ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ|
      ≤ ENNReal.ofReal ((1 + R) * dist z w + |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖|) := by
        apply ENNReal.ofReal_le_ofReal
        rw [phiKernel_sub_eq hξ0 hξz hξw, add_comm]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_polyPart_le hR hzR hwR) _)
    _ = ENNReal.ofReal ((1 + R) * dist z w) +
          ENNReal.ofReal |Real.log ‖ξ - z‖ - Real.log ‖ξ - w‖| :=
        ENNReal.ofReal_add (by positivity) (abs_nonneg _)
    _ ≤ _ := add_le_add le_rfl
        (ofReal_abs_log_sub_log_le hzR hzw hξz hξw (by simpa using hξ))

lemma lintegral_logTerm_le (a : ℂ) {d k : ℝ} (hd : 0 < d) (hk : k ≤ 3) (S : Set ℂ) :
    ∫⁻ ξ in S, logTerm a d k ξ ≤ ENNReal.ofReal (12 * Real.pi * k * d ^ 2) :=
  calc ∫⁻ ξ in S, logTerm a d k ξ ≤ ∫⁻ ξ, logTerm a d k ξ :=
        setLIntegral_le_lintegral (μ := volume) _ _
    _ = ∫⁻ ξ in ball a (k * d), ENNReal.ofReal |Real.log (‖ξ - a‖ / d)| :=
        lintegral_indicator (μ := volume) measurableSet_ball _
    _ ≤ _ := lintegral_ball_abs_log_div_le a hd hk

lemma lintegral_invTerm_le (a : ℂ) (r : ℝ) (S : Set ℂ) :
    ∫⁻ ξ in S, invTerm a r ξ ≤ ENNReal.ofReal (2 * Real.pi * r) :=
  calc ∫⁻ ξ in S, invTerm a r ξ ≤ ∫⁻ ξ, invTerm a r ξ :=
        setLIntegral_le_lintegral (μ := volume) _ _
    _ = ∫⁻ ξ in ball a r, ENNReal.ofReal ‖ξ - a‖⁻¹ :=
        lintegral_indicator (μ := volume) measurableSet_ball _
    _ = _ := BOC.lintegral_inv_norm_sub_ball a r

/-- Integral of the majorant over `B(0, R₂)`. -/
lemma lintegral_kernelMajorant_le {R R₂ : ℝ} (hR₂ : 0 < R₂) (hR : 0 < R) {z w : ℂ}
    (hzw : z ≠ w) :
    ∫⁻ ξ in ball (0 : ℂ) R₂, kernelMajorant z w R R₂ ξ ≤
      ENNReal.ofReal (Real.pi * R₂ ^ 2 * (1 + R) * dist z w) +
        (ENNReal.ofReal (24 * Real.pi * dist z w ^ 2) +
          ENNReal.ofReal (36 * Real.pi * dist z w ^ 2) +
          ENNReal.ofReal (4 * Real.pi * (R₂ + R) * dist z w)) := by
  have hd : 0 < dist z w := dist_pos.mpr hzw
  set d : ℝ := dist z w
  have hterm0 : ∫⁻ _ in ball (0 : ℂ) R₂, ENNReal.ofReal ((1 + R) * d) =
      ENNReal.ofReal (Real.pi * R₂ ^ 2 * (1 + R) * d) := by
    rw [setLIntegral_const, BOC.volume_ball_complex (0 : ℂ) hR₂.le,
      ← ENNReal.ofReal_mul (by positivity), mul_comm (Real.pi * R₂ ^ 2)]
    ring_nf
  have hterm1 := lintegral_logTerm_le z hd (by norm_num : (2 : ℝ) ≤ 3) (ball (0 : ℂ) R₂)
  have hterm2 := lintegral_logTerm_le w hd (by norm_num : (3 : ℝ) ≤ 3) (ball (0 : ℂ) R₂)
  have hterm3 := lintegral_invTerm_le z (R₂ + R) (ball (0 : ℂ) R₂)
  have hm12 : Measurable (fun ξ ↦ logTerm z d 2 ξ + logTerm w d 3 ξ) :=
    (measurable_logTerm z d 2).add (measurable_logTerm w d 3)
  unfold kernelMajorant
  calc ∫⁻ ξ in ball (0 : ℂ) R₂, (ENNReal.ofReal ((1 + R) * d) +
          (logTerm z d 2 ξ + logTerm w d 3 ξ + ENNReal.ofReal (2 * d) * invTerm z (R₂ + R) ξ))
      = (∫⁻ _ in ball (0 : ℂ) R₂, ENNReal.ofReal ((1 + R) * d)) +
          ((∫⁻ ξ in ball (0 : ℂ) R₂, logTerm z d 2 ξ) +
            (∫⁻ ξ in ball (0 : ℂ) R₂, logTerm w d 3 ξ) +
            (ENNReal.ofReal (2 * d) * ∫⁻ ξ in ball (0 : ℂ) R₂, invTerm z (R₂ + R) ξ)) := by
        rw [lintegral_add_left measurable_const, lintegral_add_left hm12,
          lintegral_add_left (measurable_logTerm z d 2),
          lintegral_const_mul _ (measurable_invTerm z (R₂ + R))]
    _ ≤ ENNReal.ofReal (Real.pi * R₂ ^ 2 * (1 + R) * d) +
          (ENNReal.ofReal (24 * Real.pi * d ^ 2) + ENNReal.ofReal (36 * Real.pi * d ^ 2) +
            ENNReal.ofReal (4 * Real.pi * (R₂ + R) * d)) := by
        rw [hterm0]
        gcongr
        · exact hterm1.trans_eq (by ring_nf)
        · exact hterm2.trans_eq (by ring_nf)
        · refine (mul_le_mul_of_nonneg_left hterm3 zero_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Near-field `L¹` bound on `B(0, 2R + 2)`. -/
lemma lintegral_nearField_le {R : ℝ} (hR : 0 < R) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) R)
    (hw : w ∈ closedBall (0 : ℂ) R) (hzw : z ≠ w) :
    ∫⁻ ξ in ball (0 : ℂ) (2 * R + 2), ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ≤
      ENNReal.ofReal ((Real.pi * (2 * R + 2) ^ 2 * (1 + R) + 120 * Real.pi * R +
        4 * Real.pi * ((2 * R + 2) + R)) * dist z w) := by
  have hd2R : dist z w ≤ 2 * R := by
    calc dist z w ≤ dist z 0 + dist 0 w := dist_triangle z 0 w
      _ ≤ R + R := add_le_add hz (by simpa [dist_comm] using hw)
      _ = 2 * R := by ring
  have h0zw : ({0, z, w} : Set ℂ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (Set.toFinite ({0, z, w} : Set ℂ)).measure_zero volume
  have hpt_ae : ∀ᵐ ξ ∂(volume.restrict (ball (0 : ℂ) (2 * R + 2))),
      ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ≤ kernelMajorant z w R (2 * R + 2) ξ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0zw] with ξ hξ hne
    exact ofReal_abs_phiKernel_sub_le hR hz hw hzw hξ (fun h ↦ hne (by simp [h]))
      (fun h ↦ hne (by simp [h])) (fun h ↦ hne (by simp [h]))
  refine (lintegral_mono_ae hpt_ae).trans
    ((lintegral_kernelMajorant_le (by linarith) hR hzw).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hd2 : dist z w ^ 2 ≤ 2 * R * dist z w := by rw [sq]; gcongr
  nlinarith [Real.pi_pos]

/-- Far-field `L¹` bound outside `B(0, 2R + 2)`. -/
lemma lintegral_farField_le {R : ℝ} (hR : 0 < R) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) R)
    (hw : w ∈ closedBall (0 : ℂ) R) :
    ∫⁻ ξ in (ball (0 : ℂ) (2 * R + 2))ᶜ, ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ≤
      ENNReal.ofReal (2 * Real.pi * R * dist z w) := by
  set R₂ : ℝ := 2 * R + 2
  set d : ℝ := dist z w
  calc ∫⁻ ξ in (ball (0 : ℂ) R₂)ᶜ, ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ|
      ≤ ∫⁻ ξ in (ball (0 : ℂ) R₂)ᶜ,
          ENNReal.ofReal (2 * R ^ 2 * d) * ENNReal.ofReal (‖ξ‖⁻¹ ^ 3) := by
        refine setLIntegral_mono_ae' measurableSet_ball.compl
          (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
        have hξR : R₂ ≤ ‖ξ‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hξ
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine (phiKernel_diff_far hR hz hw hξR).trans (le_of_eq ?_)
        rw [div_eq_mul_inv, inv_pow]; ring
    _ = ENNReal.ofReal (2 * R ^ 2 * d) * ∫⁻ ξ in (ball (0 : ℂ) R₂)ᶜ, ENNReal.ofReal (‖ξ‖⁻¹ ^ 3) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * R ^ 2 * d) * ENNReal.ofReal (2 * Real.pi * R₂⁻¹) := by
        gcongr; exact lintegral_compl_ball_inv_norm_cube_le (by linarith)
    _ ≤ ENNReal.ofReal (2 * Real.pi * R * d) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hle : 2 * R ^ 2 * R₂⁻¹ ≤ R := by
          rw [mul_inv_le_iff₀ (by linarith)]
          nlinarith [show 2 * R ≤ R₂ by simp only [R₂]; linarith]
        calc (2 * R ^ 2 * d) * (2 * Real.pi * R₂⁻¹)
            = 2 * Real.pi * (2 * R ^ 2 * R₂⁻¹) * d := by ring
          _ ≤ 2 * Real.pi * R * d := by gcongr

/-- The Lipschitz constant in `phiTrans_equicontinuous_aux` (before multiplication by `2M/π`). -/
def equicontConst (R : ℝ) : ℝ :=
  2 * Real.pi * R + Real.pi * (2 * R + 2) ^ 2 * (1 + R) + 120 * Real.pi * R +
    4 * Real.pi * ((2 * R + 2) + R)

lemma equicontConst_pos {R : ℝ} (hR : 0 < R) : 0 < equicontConst R := by
  unfold equicontConst; positivity

/-- `L¹` bound for the kernel difference over all of `ℂ`. -/
lemma lintegral_phiKernel_sub_le {R : ℝ} (hR : 0 < R) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hw : w ∈ closedBall (0 : ℂ) R) (hzw : z ≠ w) :
    ∫⁻ ξ, ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ≤
      ENNReal.ofReal (equicontConst R * dist z w) := by
  have huniv : (univ : Set ℂ) = ball (0 : ℂ) (2 * R + 2) ∪ (ball (0 : ℂ) (2 * R + 2))ᶜ :=
    (union_compl_self _).symm
  rw [← setLIntegral_univ, huniv]
  refine (lintegral_union_le _ _ _).trans
    ((add_le_add (lintegral_nearField_le hR hz hw hzw)
      (lintegral_farField_le hR hz hw)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; simp only [equicontConst]; ring

lemma phiTrans_equicontinuous_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ ζ : ℂ, ∀ z w : ℂ, z ∈ closedBall 0 R → w ∈ closedBall 0 R →
      |phiTrans μ ζ z - phiTrans μ ζ w| ≤ L * dist z w := by
  have hM : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
  have hC := equicontConst_pos hR
  refine ⟨(2 * M / Real.pi) * equicontConst R, by
    have := hφ.hm.trans_le hφ.hmM; positivity, fun ζ z w hz hw ↦ ?_⟩
  by_cases hzw : z = w
  · subst hzw; simp
  have hint_z := integrable_phiKernel_translateMeasure hφ ζ z
  have hint_w := integrable_phiKernel_translateMeasure hφ ζ w
  have hdiff_int : |phiTrans μ ζ z - phiTrans μ ζ w| =
      (2 / Real.pi) * |∫ ξ, (phiKernel z ξ - phiKernel w ξ) ∂(translateMeasure μ ζ)| := by
    unfold phiTrans
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← integral_sub hint_z hint_w]
  have htot : ENNReal.ofReal |∫ ξ, (phiKernel z ξ - phiKernel w ξ) ∂(translateMeasure μ ζ)| ≤
      ENNReal.ofReal (M * (equicontConst R * dist z w)) := by
    calc ENNReal.ofReal |∫ ξ, (phiKernel z ξ - phiKernel w ξ) ∂(translateMeasure μ ζ)|
        = ‖∫ ξ, (phiKernel z ξ - phiKernel w ξ) ∂(translateMeasure μ ζ)‖ₑ :=
          (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ ξ, ‖phiKernel z ξ - phiKernel w ξ‖ₑ ∂(translateMeasure μ ζ) :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ ξ, ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ∂(translateMeasure μ ζ) :=
          lintegral_congr fun ξ ↦ Real.eNorm_eq_ofReal_abs _
      _ ≤ ∫⁻ ξ, ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| ∂(ENNReal.ofReal M • volume) :=
          lintegral_mono' (translateMeasure_le_smul hφ ζ) le_rfl
      _ = ENNReal.ofReal M * ∫⁻ ξ, ENNReal.ofReal |phiKernel z ξ - phiKernel w ξ| := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (equicontConst R * dist z w) :=
          mul_le_mul_of_nonneg_left (lintegral_phiKernel_sub_le hR hz hw hzw) zero_le
      _ = ENNReal.ofReal (M * (equicontConst R * dist z w)) := (ENNReal.ofReal_mul hM).symm
  have habs := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
  calc |phiTrans μ ζ z - phiTrans μ ζ w|
      = (2 / Real.pi) * |∫ ξ, (phiKernel z ξ - phiKernel w ξ) ∂(translateMeasure μ ζ)| :=
        hdiff_int
    _ ≤ (2 / Real.pi) * (M * (equicontConst R * dist z w)) := by gcongr
    _ = (2 * M / Real.pi) * equicontConst R * dist z w := by ring

lemma continuous_phiTrans {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) : Continuous (phiTrans μ ζ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨L, _, hL⟩ := phiTrans_equicontinuous_aux hφ (by positivity : 0 < ‖z₀‖ + 1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1 / 2) (ε / (L + 1)), lt_min (by norm_num) (by positivity), fun {z} hz ↦ ?_⟩
  have hz0 : z₀ ∈ closedBall (0 : ℂ) (‖z₀‖ + 1) := by simp [mem_closedBall]
  have hz1 : z ∈ closedBall (0 : ℂ) (‖z₀‖ + 1) := by
    rw [mem_closedBall, dist_zero_right]
    have hlt : dist z z₀ < 1 / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    have htri : ‖z‖ ≤ dist z z₀ + ‖z₀‖ := by
      simpa only [dist_zero_right] using dist_triangle z z₀ 0
    linarith
  have hdiff := hL ζ z z₀ hz1 hz0
  have hdz : dist z z₀ < ε / (L + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  calc dist (phiTrans μ ζ z) (phiTrans μ ζ z₀)
      = |phiTrans μ ζ z - phiTrans μ ζ z₀| := Real.dist_eq _ _
    _ ≤ L * dist z z₀ := hdiff
    _ ≤ (L + 1) * dist z z₀ := by gcongr; linarith
    _ < (L + 1) * (ε / (L + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by linarith)


end BD
