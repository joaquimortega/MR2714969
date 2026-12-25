/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary
import BeurlingDensity.InterpStability

/-!
# Auxiliary lemmas for `BD.jensen_density_bound` (M10)

* divisor counting function and the identity `∑ div · log (R/|z-u|) = ∫₀ᴿ n(s)/s ds`;
* circle-average upper bound for `log |f|` (zeros on the circle handled via
  `circleAverage_congr_codiscreteWithin`);
* uniform pointwise bound in the shifted spaces `𝓕^p_{φ+ε|·-z|²}`;
* the change of variables `t = s + δ` of Step 4.
-/

open MeasureTheory Metric Set Complex Filter Topology MeromorphicOn
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Divisor counting function `∑_{u ∈ B(z,s)} ord_u f` (computed with the divisor of `f` on
`closedBall z R`). -/
def divCount (f : ℂ → ℂ) (z : ℂ) (R s : ℝ) : ℝ :=
  ∑ᶠ u, (ball z s).indicator (fun u ↦ (divisor f (closedBall z R) u : ℝ)) u

lemma entire_analyticOnNhd {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f univ :=
  fun x _ ↦ hf.analyticAt x

lemma divisor_pos_of_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0) {R : ℝ}
    {w : ℂ} (hw : w ∈ closedBall z R) (hfw : f w = 0) :
    0 < divisor f (closedBall z R) w := by
  have hf_an := entire_analyticOnNhd hf
  have hf_ne0 : f ≠ 0 := fun h ↦ hfz (congrFun h z)
  have hne_top : analyticOrderAt f w ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w (fun u ↦ hf_an u trivial)]
    exact hf_ne0
  have hne_zero : analyticOrderAt f w ≠ 0 :=
    (hf_an w trivial).analyticOrderAt_ne_zero.mpr hfw
  rw [(hf_an.mono (subset_univ _)).divisor_apply hw]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hn0 : n ≠ 0 := fun h0 ↦ hne_zero (by rw [← hn, h0]; rfl)
  rw [← hn]
  change (0 : ℤ) < (n : ℤ)
  omega

lemma divisor_nonneg_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (R : ℝ) (u : ℂ) :
    0 ≤ divisor f (closedBall z R) u :=
  ((entire_analyticOnNhd hf).mono (subset_univ _)).divisor_nonneg u

lemma divisor_center_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) : divisor f (closedBall z R) z = 0 := by
  have hf_an := entire_analyticOnNhd hf
  rw [(hf_an.mono (subset_univ _)).divisor_apply (mem_closedBall_self hR),
    (hf_an z trivial).analyticOrderAt_eq_zero.mpr hfz]
  simp


lemma divisor_finite_support {f : ℂ → ℂ} (z : ℂ) (R : ℝ) :
    (divisor f (closedBall z R)).support.Finite :=
  (divisor f (closedBall z R)).finiteSupport (isCompact_closedBall z R)

/-- The zeros of a nonzero entire function in a ball form a finite set. -/
lemma zeros_finite {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0) (s : ℝ) :
    {w | w ∈ ball z s ∧ f w = 0}.Finite := by
  refine (divisor_finite_support (f := f) z |s|).subset fun w hw ↦ ?_
  have hw' : w ∈ closedBall z |s| :=
    ball_subset_closedBall (ball_subset_ball (le_abs_self s) hw.1)
  exact (divisor_pos_of_zero hf hfz hw' hw.2).ne'

lemma divCount_eq_sum {f : ℂ → ℂ} (z : ℂ) (R s : ℝ) :
    divCount f z R s = ∑ u ∈ (divisor_finite_support (f := f) z R).toFinset,
      (ball z s).indicator (fun u ↦ (divisor f (closedBall z R) u : ℝ)) u := by
  unfold divCount
  refine finsum_eq_sum_of_support_subset _ fun u hu ↦ ?_
  rw [Function.mem_support] at hu
  rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
  intro h0
  apply hu
  simp [h0]

lemma ncard_zeros_le_divCount {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0)
    {R s : ℝ} (hsR : s ≤ R) :
    ({w | w ∈ ball z s ∧ f w = 0}.ncard : ℝ) ≤ divCount f z R s := by
  set Z := {w | w ∈ ball z s ∧ f w = 0}
  have hZ := zeros_finite hf hfz s
  rw [divCount_eq_sum, Set.ncard_eq_toFinset_card Z hZ, Finset.card_eq_sum_ones, Nat.cast_sum]
  have hsub : hZ.toFinset ⊆ (divisor_finite_support (f := f) z R).toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    have hw' : w ∈ closedBall z R :=
      ball_subset_closedBall (ball_subset_ball hsR hw.1)
    exact (divisor_pos_of_zero hf hfz hw' hw.2).ne'
  calc ∑ _w ∈ hZ.toFinset, ((1 : ℕ) : ℝ)
      ≤ ∑ w ∈ hZ.toFinset, (ball z s).indicator
          (fun u ↦ (divisor f (closedBall z R) u : ℝ)) w := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        rw [Set.Finite.mem_toFinset] at hw
        have hw' : w ∈ closedBall z R :=
          ball_subset_closedBall (ball_subset_ball hsR hw.1)
        rw [Set.indicator_of_mem hw.1]
        exact_mod_cast Int.add_one_le_of_lt (divisor_pos_of_zero hf hfz hw' hw.2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
        Set.indicator_nonneg (fun w _ ↦ by exact_mod_cast divisor_nonneg_entire hf z R w) u


/-- A single term of the identity `∑ div · log(R/|z-u|) = ∫₀ᴿ n(s)/s ds`. -/
lemma indicator_div_integral {a R : ℝ} (d : ℝ) (ha : 0 < a) (haR : a ≤ R) :
    IntegrableOn (fun s : ℝ ↦ (Ioi a).indicator (fun s ↦ d / s) s) (Ioo 0 R) ∧
      ∫ s in Ioo 0 R, (Ioi a).indicator (fun s ↦ d / s) s = d * Real.log (R * a⁻¹) := by
  have hint : IntegrableOn (fun s : ℝ ↦ d / s) (Ioo a R) := by
    have hc : ContinuousOn (fun s : ℝ ↦ d / s) (Icc a R) :=
      continuousOn_const.div continuousOn_id fun x hx ↦ (ha.trans_le hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hset : Ioo 0 R ∩ Ioi a = Ioo a R := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨ha.trans h1, h2⟩, h1⟩
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi]
    change Integrable _ ((volume.restrict (Ioo 0 R)).restrict (Ioi a))
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, hset]
    exact hint
  · rw [setIntegral_indicator measurableSet_Ioi, hset]
    rcases eq_or_lt_of_le haR with rfl | hlt
    · simp [mul_inv_cancel₀ ha.ne']
    have : ∫ s in Ioo a R, d / s = d * Real.log (R / a) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans hlt),
        div_eq_mul_inv]
    rw [this, div_eq_mul_inv R a]

lemma divCount_div_integrable {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun s ↦ divCount f z R s / s) (Ioo 0 R) ∧
    ∑ᶠ u, (divisor f (closedBall z R) u : ℝ) * Real.log (R * ‖z - u‖⁻¹) =
      ∫ s in Ioo 0 R, divCount f z R s / s := by
  set T := (divisor_finite_support (f := f) z R).toFinset
  have hterm : ∀ u ∈ T, IntegrableOn (fun s : ℝ ↦
      (ball z s).indicator (fun u ↦ (divisor f (closedBall z R) u : ℝ)) u / s) (Ioo 0 R) ∧
      ∫ s in Ioo 0 R, (ball z s).indicator (fun u ↦ (divisor f (closedBall z R) u : ℝ)) u / s =
        (divisor f (closedBall z R) u : ℝ) * Real.log (R * ‖z - u‖⁻¹) := by
    intro u hu
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hu
    have huz : u ≠ z := fun h ↦ hu (by rw [h, divisor_center_eq_zero hf hfz hR.le])
    have hu_cb : u ∈ closedBall z R := (divisor f (closedBall z R)).supportWithinDomain
      (Function.mem_support.mpr hu)
    have ha : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huz.symm)
    have haR : ‖z - u‖ ≤ R := by
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hu_cb; exact hu_cb
    have hfun : (fun s : ℝ ↦ (ball z s).indicator
        (fun u ↦ (divisor f (closedBall z R) u : ℝ)) u / s) =
        (Ioi ‖z - u‖).indicator (fun s ↦ (divisor f (closedBall z R) u : ℝ) / s) := by
      ext s
      by_cases hs : ‖z - u‖ < s
      · have : u ∈ ball z s := by rwa [mem_ball, dist_comm, dist_eq_norm]
        simp [Set.indicator_of_mem this, hs]
      · have : u ∉ ball z s := by rwa [mem_ball, dist_comm, dist_eq_norm]
        simp [Set.indicator_of_notMem this, hs]
    rw [hfun]
    exact indicator_div_integral _ ha haR
  have hfun2 : (fun s ↦ divCount f z R s / s) = fun s ↦ ∑ u ∈ T,
      (ball z s).indicator (fun u ↦ (divisor f (closedBall z R) u : ℝ)) u / s := by
    ext s; rw [divCount_eq_sum, Finset.sum_div]
  rw [hfun2]
  refine ⟨integrable_finsetSum _ fun u hu ↦ (hterm u hu).1, ?_⟩
  rw [integral_finsetSum _ fun u hu ↦ (hterm u hu).1]
  rw [finsum_eq_sum_of_support_subset _ (s := T)]
  · exact Finset.sum_congr rfl fun u hu ↦ ((hterm u hu).2).symm
  · intro u hu
    rw [Function.mem_support] at hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hu; simp [h0]


/-- Circle-average upper bound for `log ‖f‖`, handling zeros of `f` on the circle (where
`Real.log 0 = 0`). -/
lemma circleAverage_log_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0)
    {φ : ℂ → ℝ} (hφ : Continuous φ) {R B c : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hbd : ∀ w ∈ sphere z R, ‖f w‖ ≤ B * Real.exp (φ w + c)) :
    Real.circleAverage (fun w ↦ Real.log ‖f w‖) z R ≤
      Real.circleAverage φ z R + c + Real.log B := by
  set U : ℂ → ℝ := fun w ↦ φ w + c + Real.log B with hU
  have hUc : Continuous U := (hφ.add continuous_const).add continuous_const
  have hUint : CircleIntegrable U z R := hUc.continuousOn.circleIntegrable hR.le
  set g : ℂ → ℝ := fun w ↦ if f w = 0 then U w else Real.log ‖f w‖ with hg
  have han := entire_analyticOnNhd hf
  have hlogint : CircleIntegrable (fun w ↦ Real.log ‖f w‖) z R :=
    (han.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hcod : (fun w ↦ Real.log ‖f w‖) =ᶠ[codiscreteWithin (sphere z |R|)] g := by
    have h0 : f ⁻¹' {0}ᶜ ∈ codiscrete ℂ := han.preimage_zero_mem_codiscrete hfz
    have h1 : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere z |R|) :=
      codiscreteWithin_mono (subset_univ _) h0
    filter_upwards [h1] with w hw
    have : f w ≠ 0 := hw
    simp [hg, this]
  rw [Real.circleAverage_congr_codiscreteWithin hcod hR.ne']
  have hgint : CircleIntegrable g z R := hlogint.congr_codiscreteWithin hcod
  calc Real.circleAverage g z R ≤ Real.circleAverage U z R := by
        refine Real.circleAverage_mono hgint hUint fun w hw ↦ ?_
        rw [abs_of_pos hR] at hw
        by_cases h0 : f w = 0
        · simp [hg, h0]
        · simp only [hg, h0, ite_false]
          have hpos : 0 < ‖f w‖ := norm_pos_iff.mpr h0
          calc Real.log ‖f w‖ ≤ Real.log (B * Real.exp (φ w + c)) :=
                Real.log_le_log hpos (hbd w hw)
            _ = U w := by
                rw [Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp]; simp only [hU]; ring
    _ = Real.circleAverage φ z R + c + Real.log B := by
        have hφint : CircleIntegrable φ z R := hφ.continuousOn.circleIntegrable hR.le
        have hA : CircleIntegrable (fun w ↦ φ w + c) z R :=
          hφint.add (circleIntegrable_const c z R)
        have h1 := Real.circleAverage_fun_add hA (circleIntegrable_const (Real.log B) z R)
        have h2 := Real.circleAverage_fun_add hφint (circleIntegrable_const c z R)
        simp only [hU]
        rw [h1, h2, Real.circleAverage_const, Real.circleAverage_const]

/-- **Jensen–Riesz step:** `∫₀ᴿ n_f(s)/s ds + log |f z| ≤ Real.circleAverage φ z R + c + log B`. -/
lemma integral_divCount_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hfz : f z ≠ 0)
    {φ : ℂ → ℝ} (hφ : Continuous φ) {R B c : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hbd : ∀ w ∈ sphere z R, ‖f w‖ ≤ B * Real.exp (φ w + c)) :
    (∫ s in Ioo 0 R, divCount f z R s / s) + Real.log ‖f z‖ ≤
      Real.circleAverage φ z R + c + Real.log B := by
  have hJ := (AnalyticOnNhd.mono (entire_analyticOnNhd hf)
    (subset_univ (closedBall z |R|))).circleAverage_log_norm hfz
  rw [abs_of_pos hR] at hJ
  rw [← (divCount_div_integrable hf hfz hR).2]
  linarith [circleAverage_log_norm_le hf hfz hφ hR hB hbd]

lemma isBoundedLapWeight_weaken_M {φ : ℂ → ℝ} {μ : Measure ℂ} {m M M' : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hMM' : M ≤ M') :
    IsBoundedLapWeight φ μ m M' :=
  ⟨hφ.subharmonic, hφ.hm, hφ.hmM.trans hMM', hφ.measure_ge, fun E hE ↦
    (hφ.measure_le E hE).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hMM') zero_le)⟩

lemma fockNorm_add_quadratic_le {φ : ℂ → ℝ} (hφc : Continuous φ) (z : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ≥0∞) (f : ℂ → ℂ) (hf : Continuous f) :
    fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ≤ fockNorm φ p f := by
  set ψ : ℂ → ℝ := fun w ↦ φ w + ε * ‖w - z‖ ^ 2
  have hle : ∀ w, Real.exp (-ψ w) ≤ Real.exp (-φ w) := fun w ↦
    Real.exp_le_exp.mpr (by dsimp [ψ]; linarith [mul_nonneg hε (sq_nonneg ‖w - z‖)])
  by_cases hp : p = ∞
  · simp only [fockNorm, hp, ↓reduceIte]
    refine iSup_le fun w ↦ le_iSup_of_le w (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (hle w) (norm_nonneg _)
  · simp only [fockNorm, hp, ↓reduceIte]
    have hψc : Continuous ψ := hφc.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    refine eLpNorm_mono_eNorm_ae
      ((hf.mul (Complex.continuous_ofReal.comp hψc.neg.rexp)).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    rw [eNorm_le_iff_norm_le, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hle w) (norm_nonneg _)

lemma quad_shift_exp_norm (ε : ℝ) (z w : ℂ) :
    ‖Complex.exp ((ε : ℂ) * (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ)))‖ =
      Real.exp (ε * ‖w‖ ^ 2 - ε * ‖w - z‖ ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have hnorm : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * (conj z * w).re + ‖z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re,
      conj_re, conj_im, neg_mul, sub_neg_eq_add]
    ring
  have hre : ((ε : ℂ) * (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ))).re =
      ε * (2 * (conj z * w).re - ‖z‖ ^ 2) := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, ofReal_re, mul_assoc,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre, hnorm]
  ring

lemma fockNorm_conj_quadratic_eq {φ : ℂ → ℝ} (hφc : Continuous φ) (ε : ℝ) (z : ℂ)
    (p : ℝ≥0∞) {f : ℂ → ℂ} (hf : Continuous f) :
    fockNorm (fun w ↦ φ w + ε * ‖w‖ ^ 2) p
      (fun w ↦ Complex.exp ((ε : ℂ) * (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ))) * f w) =
      fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f := by
  set E : ℂ → ℂ := fun w ↦ Complex.exp ((ε : ℂ) * (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ)))
  set ψ : ℂ → ℝ := fun w ↦ φ w + ε * ‖w - z‖ ^ 2
  set ψ_tilde : ℂ → ℝ := fun w ↦ φ w + ε * ‖w‖ ^ 2
  have hpt : ∀ w, ‖E w * f w‖ * Real.exp (-ψ_tilde w) = ‖f w‖ * Real.exp (-ψ w) := fun w ↦ by
    rw [norm_mul, quad_shift_exp_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; dsimp [ψ, ψ_tilde]; ring
  by_cases hp : p = ∞
  · simp only [fockNorm, hp, ↓reduceIte]
    exact iSup_congr fun w ↦ congrArg ENNReal.ofReal (hpt w)
  · simp only [fockNorm, hp, ↓reduceIte]
    have hE_cont : Continuous E := by fun_prop
    have hψc : Continuous ψ := hφc.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hψtc : Continuous ψ_tilde := hφc.add (continuous_const.mul (continuous_norm.pow 2))
    refine eLpNorm_congr_eNorm_ae
      (((hE_cont.mul hf).mul (Complex.continuous_ofReal.comp hψtc.neg.rexp)).aestronglyMeasurable)
      ((hf.mul (Complex.continuous_ofReal.comp hψc.neg.rexp)).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    have hn : ‖E w * f w * (Real.exp (-ψ_tilde w) : ℂ)‖ = ‖f w * (Real.exp (-ψ w) : ℂ)‖ := by
      have e1 : ‖E w * f w * (Real.exp (-ψ_tilde w) : ℂ)‖ =
          ‖E w * f w‖ * Real.exp (-ψ_tilde w) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have e2 : ‖f w * (Real.exp (-ψ w) : ℂ)‖ = ‖f w‖ * Real.exp (-ψ w) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [e1, e2]
      exact hpt w
    calc ‖E w * f w * (Real.exp (-ψ_tilde w) : ℂ)‖ₑ
        = ENNReal.ofReal ‖E w * f w * (Real.exp (-ψ_tilde w) : ℂ)‖ := (ofReal_norm _).symm
      _ = ENNReal.ofReal ‖f w * (Real.exp (-ψ w) : ℂ)‖ := congrArg _ hn
      _ = ‖f w * (Real.exp (-ψ w) : ℂ)‖ₑ := ofReal_norm _

lemma seqNorm_single_exp_eq {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ' : Set ℂ}
    {z : ℂ} (hz : z ∈ Γ') :
    seqNorm φ p Γ' (fun w ↦ if w = z then (Real.exp (φ z) : ℂ) else 0) = 1 := by
  let a : ℂ → ℂ := fun w ↦ if w = z then (Real.exp (φ z) : ℂ) else 0
  change seqNorm φ p Γ' a = 1
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun w _ ↦ ?_
      by_cases hw : w = z
      · subst hw; simp [a, ← Real.exp_add]
      · simp [a, hw]
    · refine le_trans ?_ (le_iSup₂ (f := fun w _ ↦ ENNReal.ofReal (‖a w‖ * Real.exp (-φ w))) z hz)
      simp [a, ← Real.exp_add]
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    rw [seqNorm, ite_eq_right hp']
    have htsum : (∑' w : Γ', ENNReal.ofReal (‖a w‖ * Real.exp (-φ w)) ^ p.toReal) = 1 := by
      rw [tsum_eq_single ⟨z, hz⟩]
      · simp [a, ← Real.exp_add]
      · rintro ⟨w, _⟩ hw
        have hne : w ≠ z := fun h ↦ hw (Subtype.ext h)
        simp only [a, ite_eq_right hne, norm_zero, zero_mul, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hq]
    rw [htsum, ENNReal.one_rpow]

lemma radial_shift_dist_eq {z γ : ℂ} {d : ℝ} (hd : 0 ≤ d) (hdist : d ≤ ‖γ - z‖) :
    let eγ : ℂ := γ - ((d / ‖γ - z‖ : ℝ) : ℂ) * (γ - z)
    dist eγ γ = d ∧ dist eγ z = ‖γ - z‖ - d := by
  intro eγ
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [eγ, dist_eq_norm]
  have hnz : 0 < ‖γ - z‖ := hd_pos.trans_le hdist
  have h1 : dist eγ γ = d := by
    rw [dist_eq_norm, show eγ - γ = -(((d / ‖γ - z‖ : ℝ) : ℂ) * (γ - z)) by dsimp [eγ]; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hnz.ne']
  have h2 : dist eγ z = ‖γ - z‖ - d := by
    have heq : eγ - z = ((1 - d / ‖γ - z‖ : ℝ) : ℂ) * (γ - z) := by
      dsimp [eγ]; push_cast; ring
    have hnn : 0 ≤ 1 - d / ‖γ - z‖ := sub_nonneg.mpr ((div_le_one hnz).mpr hdist)
    rw [dist_eq_norm, heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, sub_mul, one_mul,
      div_mul_cancel₀ _ hnz.ne']
  exact ⟨h1, h2⟩


/-- Pointwise bound with a uniform constant for functions in the shifted weighted spaces
`𝓕^p_{φ + ε|·-z|²}`, obtained from `lemma1_pointwise` after the exact isometry
`f ↦ exp(ε(2 z̄ w - |z|²)) f`. -/
lemma exists_pointwise_const {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (z : ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ f : ℂ → ℂ,
      MemFock (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f → ∀ w : ℂ,
      ‖f w‖ ≤ C₁ * (fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f).toReal *
        Real.exp (φ w + ε * ‖w - z‖ ^ 2) := by
  have hM1 : 0 < M + 1 := by linarith [hφ.hm.trans_le hφ.hmM]
  obtain ⟨C₁, hC₁, hbd⟩ := lemma1_pointwise (M + 1) hM1
  refine ⟨C₁, hC₁, fun z ε hε hε1 f hf w ↦ ?_⟩
  have hφc : Continuous φ := hφ.subharmonic.continuous
  have hbw : IsBoundedLapWeight (fun w ↦ φ w + ε * ‖w‖ ^ 2) (μ + ENNReal.ofReal ε • volume)
      (m + ε) (M + 1) :=
    isBoundedLapWeight_weaken_M (isBoundedLapWeight_add_quadratic hφ hε.le) (by linarith)
  set E : ℂ → ℂ := fun w ↦ Complex.exp ((ε : ℂ) * (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ)))
    with hE
  set ψ : ℂ → ℝ := fun w ↦ φ w + ε * ‖w - z‖ ^ 2
  set ψt : ℂ → ℝ := fun w ↦ φ w + ε * ‖w‖ ^ 2 with hψt
  have hEd : Differentiable ℂ E := by
    have : Differentiable ℂ (fun w : ℂ ↦ (ε : ℂ) * (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ))) := by
      fun_prop
    exact this.cexp
  have hnorm_eq := fockNorm_conj_quadratic_eq hφc ε z p hf.1.continuous
  have hF : MemFock ψt p (fun w ↦ E w * f w) := by
    refine ⟨hEd.mul hf.1, ?_⟩
    rw [hψt, hE, hnorm_eq]
    exact hf.2
  have h1 := hbd ψt _ _ hbw p hp _ hF w
  rw [hψt, hE, hnorm_eq] at h1
  have hfin : fockNorm ψ p f ≠ ∞ := hf.2.ne
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hC₁.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hpt : ‖E w * f w‖ * Real.exp (-ψt w) = ‖f w‖ * Real.exp (-ψ w) := by
    rw [norm_mul, quad_shift_exp_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; dsimp [ψ, ψt]; ring
  have h2 : ‖f w‖ * Real.exp (-ψ w) ≤ C₁ * (fockNorm ψ p f).toReal := by
    rw [← hpt]; exact h1
  calc ‖f w‖ = ‖f w‖ * Real.exp (-ψ w) * Real.exp (ψ w) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ C₁ * (fockNorm ψ p f).toReal * Real.exp (ψ w) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

lemma integrableOn_shift {G : ℝ → ℝ} {a b δ : ℝ} (h : IntegrableOn G (Ioo a b)) :
    IntegrableOn (fun t ↦ G (t - δ)) (Ioo (a + δ) (b + δ)) := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) δ
  have hemb := (Homeomorph.subRight δ).measurableEmbedding
  have hpre : (fun t : ℝ ↦ t - δ) ⁻¹' Ioo a b = Ioo (a + δ) (b + δ) := by
    ext t; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have := (hmp.integrableOn_comp_preimage hemb (f := G) (s := Ioo a b)).mpr h
  rwa [hpre] at this

lemma setIntegral_shift (G : ℝ → ℝ) (a b δ : ℝ) :
    ∫ t in Ioo (a + δ) (b + δ), G (t - δ) = ∫ s in Ioo a b, G s := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) δ
  have hemb := (Homeomorph.subRight δ).measurableEmbedding
  have hpre : (fun t : ℝ ↦ t - δ) ⁻¹' Ioo a b = Ioo (a + δ) (b + δ) := by
    ext t; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have := hmp.setIntegral_preimage_emb hemb G (Ioo a b)
  rwa [hpre] at this

/-- Step 4 of the proof of (6.1): change of variables `t = s + δ`. -/
lemma shifted_integral_le {R δ : ℝ} (hR : 4 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n N : ℝ → ℝ)
    (hn0 : ∀ t, 0 ≤ n t) (hN0 : ∀ s ∈ Ioo 0 R, 0 ≤ N s)
    (hn : ∀ s ∈ Ioo 0 R, n (s + δ) ≤ N s + 1)
    (hNint : IntegrableOn (fun s ↦ N s / s) (Ioo 0 R)) :
    ∫ t in Ioo 2 R, n t / t ≤ (1 - δ / R) * ((∫ s in Ioo 0 R, N s / s) + Real.log R) := by
  set a : ℝ := 1 - δ / R with ha
  have hR0 : 0 < R := by linarith
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, div_le_one hR0]; linarith
  set G : ℝ → ℝ := fun s ↦ (N s + 1) / s with hG
  have hGint1 : IntegrableOn G (Ioo 1 R) := by
    have h1 : IntegrableOn (fun s ↦ N s / s) (Ioo 1 R) :=
      hNint.mono_set (Ioo_subset_Ioo_left zero_le_one)
    have h2 : IntegrableOn (fun s : ℝ ↦ 1 / s) (Ioo 1 R) := by
      have hc : ContinuousOn (fun s : ℝ ↦ 1 / s) (Icc 1 R) :=
        continuousOn_const.div continuousOn_id fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine (h1.add h2).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp only [hG, Pi.add_apply]; rw [add_div]
  have hGint : IntegrableOn G (Ioo (2 - δ) (R - δ)) :=
    hGint1.mono_set (Ioo_subset_Ioo (by linarith) (by linarith))
  have hshift := integrableOn_shift (δ := δ) hGint
  rw [show 2 - δ + δ = 2 by ring, show R - δ + δ = R by ring] at hshift
  have hpt : ∀ t ∈ Ioo 2 R, n t / t ≤ a * G (t - δ) := by
    intro t ht
    have hs : 0 < t - δ := by linarith [ht.1]
    have hN1 := hn (t - δ) ⟨hs, by linarith [ht.2]⟩
    rw [sub_add_cancel] at hN1
    have hNn : 0 ≤ N (t - δ) := hN0 _ ⟨hs, by linarith [ht.2]⟩
    have ht0 : 0 < t := by linarith [ht.1]
    calc n t / t ≤ (N (t - δ) + 1) / t := by gcongr
      _ ≤ a * ((N (t - δ) + 1) / (t - δ)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ ht0 hs]
        have : (t - δ) ≤ a * t := by
          rw [ha]; field_simp; nlinarith [ht.2, hδ]
        nlinarith [this, hNn]
  have hmono : ∫ t in Ioo 2 R, n t / t ≤ ∫ t in Ioo 2 R, a * G (t - δ) := by
    refine integral_mono_of_nonneg ?_ (hshift.const_mul a) ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        div_nonneg (hn0 t) (by linarith [ht.1])
    · exact ae_restrict_of_forall_mem measurableSet_Ioo hpt
  have hG0 : ∀ s ∈ Ioo 1 R, 0 ≤ G s := fun s hs ↦
    div_nonneg (by linarith [hN0 s ⟨by linarith [hs.1], hs.2⟩]) (by linarith [hs.1])
  have hshift_int : ∫ t in Ioo 2 R, G (t - δ) = ∫ s in Ioo (2 - δ) (R - δ), G s := by
    have := setIntegral_shift G (2 - δ) (R - δ) δ
    rwa [show 2 - δ + δ = 2 by ring, show R - δ + δ = R by ring] at this
  have hmono2 : ∫ s in Ioo (2 - δ) (R - δ), G s ≤ ∫ s in Ioo 1 R, G s :=
    setIntegral_mono_set hGint1 (ae_restrict_of_forall_mem measurableSet_Ioo hG0)
      (ae_of_all _ (Ioo_subset_Ioo (by linarith) (by linarith)))
  have hsplit : ∫ s in Ioo 1 R, G s =
      (∫ s in Ioo 1 R, N s / s) + ∫ s in Ioo 1 R, 1 / s := by
    have h2 : IntegrableOn (fun s : ℝ ↦ 1 / s) (Ioo 1 R) := by
      have hc : ContinuousOn (fun s : ℝ ↦ 1 / s) (Icc 1 R) :=
        continuousOn_const.div continuousOn_id fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← integral_add (hNint.mono_set (Ioo_subset_Ioo_left zero_le_one)) h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp only [hG]; rw [add_div]
  have hlog : ∫ s in Ioo 1 R, 1 / s = Real.log R := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    simp_rw [one_div]
    rw [integral_inv_of_pos zero_lt_one hR0, div_one]
  have hN_mono : ∫ s in Ioo 1 R, N s / s ≤ ∫ s in Ioo 0 R, N s / s :=
    setIntegral_mono_set hNint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ div_nonneg (hN0 s hs) hs.1.le)
      (ae_of_all _ (Ioo_subset_Ioo_left zero_le_one))
  calc ∫ t in Ioo 2 R, n t / t ≤ ∫ t in Ioo 2 R, a * G (t - δ) := hmono
    _ = a * ∫ s in Ioo (2 - δ) (R - δ), G s := by rw [integral_const_mul, hshift_int]
    _ ≤ a * ∫ s in Ioo 1 R, G s := mul_le_mul_of_nonneg_left hmono2 ha0
    _ ≤ a * ((∫ s in Ioo 0 R, N s / s) + Real.log R) := by
        rw [hsplit, hlog]; gcongr

/-- `s ↦ μ(B(z,s))/s` is integrable near `0` for a weight with bounded Laplacian. -/
lemma integrableOn_ballMeasure_div {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) (R : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (μ (ball z s)).toReal / s) (Ioo 0 R) := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  have hmono : Monotone (fun t : ℝ ↦ (μ (ball z t)).toReal) := fun s t hst ↦ by
    rcases le_or_gt t 0 with ht0 | _ht0
    · simp [ball_eq_empty.2 (hst.trans ht0), ball_eq_empty.2 ht0]
    · exact ENNReal.toReal_mono ((measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall z t).measure_lt_top).ne (measure_mono (ball_subset_ball hst))
  have hle : ∀ t ∈ Ioo 0 R, (μ (ball z t)).toReal / t ≤ M * Real.pi * t := fun t ht ↦ by
    have hm_le := hφ.measure_le (ball z t) measurableSet_ball
    rw [BOC.volume_ball_complex z ht.1.le, ← ENNReal.ofReal_mul (hφ.hm.le.trans hφ.hmM)] at hm_le
    have hfin : μ (ball z t) ≠ ∞ := (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin] at hm_le
    have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hφ.hm.le.trans hφ.hmM)
      (mul_nonneg Real.pi_pos.le (sq_nonneg t)))).1 hm_le
    calc (μ (ball z t)).toReal / t ≤ (M * Real.pi * t ^ 2) / t :=
          div_le_div_of_nonneg_right (by linarith) ht.1.le
      _ = M * Real.pi * t := by field_simp [ht.1.ne']
  have hbound : IntegrableOn (fun t : ℝ ↦ M * Real.pi * t) (Ioo 0 R) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc (a := 0) (b := R)).mono_set
      Ioo_subset_Icc_self
  refine Integrable.mono' hbound ((hmono.measurable.div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (div_nonneg ENNReal.toReal_nonneg ht.1.le)]
  exact hle t ht

/-- The quadratic term of the weight integrates to `ε R²`. -/
lemma two_div_pi_integral_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R ε : ℝ} (hR : 0 < R) :
    (2 / Real.pi) * ∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s =
      (2 / Real.pi) * (∫ s in Ioo 0 R, (μ (ball z s)).toReal / s) + ε * R ^ 2 := by
  have hq : IntegrableOn (fun s : ℝ ↦ ε * Real.pi * s) (Ioo 0 R) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc (a := 0) (b := R)).mono_set
      Ioo_subset_Icc_self
  have hcongr : ∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s =
      ∫ s in Ioo 0 R, ((μ (ball z s)).toReal / s + ε * Real.pi * s) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by field_simp [hs.1.ne']
  have hid : ∫ s in Ioo 0 R, s = R ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le, integral_id]
    ring
  rw [hcongr, integral_add (integrableOn_ballMeasure_div hφ z R) hq, integral_const_mul, hid]
  field_simp

lemma divCount_nonneg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (R s : ℝ) :
    0 ≤ divCount f z R s := by
  rw [divCount_eq_sum]
  exact Finset.sum_nonneg fun u _ ↦
    Set.indicator_nonneg (fun w _ ↦ by exact_mod_cast divisor_nonneg_entire hf z R w) u

/-- **Steps 3–4 of the proof of (6.1)**, given the test function `f`. -/
lemma jensen_bound_of_test_function {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} {f : ℂ → ℂ} {z : ℂ} {R ε δ B K : ℝ}
    (hR : 4 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 0 < B)
    (hfd : Differentiable ℂ f) (hfz : f z = Real.exp (φ z))
    (hbd : ∀ w, ‖f w‖ ≤ B * Real.exp (φ w + ε * ‖w - z‖ ^ 2))
    (hcnt : ∀ s : ℝ, (Γ ∩ ball z (s + δ)).ncard ≤ {w | w ∈ ball z s ∧ f w = 0}.ncard + 1)
    (hK : Real.log B ≤ K * Real.log (1 / ε)) (hK0 : 0 ≤ K * Real.log (1 / ε)) :
    ∫ s in Ioo 2 R, ((Γ ∩ ball z s).ncard : ℝ) / s ≤
      (1 - δ / R) * (2 / Real.pi) *
        (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s) +
      K * Real.log (1 / ε) + Real.log R := by
  have hR0 : 0 < R := by linarith
  have hfz0 : f z ≠ 0 := by rw [hfz]; exact_mod_cast (Real.exp_pos _).ne'
  have hφc : Continuous φ := hφ.subharmonic.continuous
  have hsph : ∀ w ∈ sphere z R, ‖f w‖ ≤ B * Real.exp (φ w + ε * R ^ 2) := fun w hw ↦ by
    have := hbd w
    rwa [mem_sphere_iff_norm.mp hw] at this
  have hJ := integral_divCount_le hfd hfz0 hφc hR0 hB hsph
  have hlogf : Real.log ‖f z‖ = φ z := by
    rw [hfz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  have hRJ := riesz_jensen hφ z hR0
  have hT := two_div_pi_integral_add_quadratic hφ z (ε := ε) hR0
  have hN : ∫ s in Ioo 0 R, divCount f z R s / s ≤
      (2 / Real.pi) * (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s) +
        K * Real.log (1 / ε) := by
    rw [hT]; linarith
  have hmain := shifted_integral_le hR hδ hδ1 (fun t ↦ ((Γ ∩ ball z t).ncard : ℝ))
    (divCount f z R) (fun t ↦ Nat.cast_nonneg _) (fun s _ ↦ divCount_nonneg hfd z R s)
    (fun s hs ↦ by
      have h1 := hcnt s
      have h2 := ncard_zeros_le_divCount hfd hfz0 hs.2.le
      have h3 : ((Γ ∩ ball z (s + δ)).ncard : ℝ) ≤
          ({w | w ∈ ball z s ∧ f w = 0}.ncard : ℝ) + 1 := by exact_mod_cast h1
      linarith)
    (divCount_div_integrable hfd hfz0 hR0).1
  have ha1 : 1 - δ / R ≤ 1 := by
    have : 0 ≤ δ / R := by positivity
    linarith
  have ha0 : 0 ≤ 1 - δ / R := by
    rw [sub_nonneg, div_le_one hR0]; linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  refine hmain.trans ?_
  set a : ℝ := 1 - δ / R
  set X : ℝ := (2 / Real.pi) * (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s)
  calc a * ((∫ s in Ioo 0 R, divCount f z R s / s) + Real.log R)
      ≤ a * (X + K * Real.log (1 / ε) + Real.log R) := by gcongr
    _ = a * X + a * (K * Real.log (1 / ε) + Real.log R) := by ring
    _ ≤ a * X + (K * Real.log (1 / ε) + Real.log R) := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (add_nonneg hK0 hlogR)]
    _ = a * (2 / Real.pi) * (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s)
        + K * Real.log (1 / ε) + Real.log R := by simp only [X]; ring

end BD
