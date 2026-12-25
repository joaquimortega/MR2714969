/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary.FockBanach

/-!
# M11 — Point removal from a sampling sequence (p. 264, NOTEBOOK N-23)

Auxiliary material for `BD.isSampling_diff_singleton`:
`ℓ^p`-type estimates for `seqNorm` (monotonicity, scaling, Minkowski, splitting off one point),
the division of an entire function by a zero of finite order, and the interpolation argument.

See `blueprint/M11_SamplingNecessity.md`, §5.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### `seqNorm` estimates for `p < ∞` -/

/-- Monotonicity of `seqNorm` in the set and in the pointwise absolute value of the datum. -/
private lemma seqNorm_mono_pt {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ₁ Γ₂ : Set ℂ} (hsub : Γ₁ ⊆ Γ₂) {a b : ℂ → ℂ} (h : ∀ γ ∈ Γ₁, ‖a γ‖ ≤ ‖b γ‖) :
    seqNorm φ p Γ₁ a ≤ seqNorm φ p Γ₂ b := by
  classical
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  simp only [seqNorm, hp', ↓reduceIte]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [tsum_subtype Γ₁ (fun γ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal),
    tsum_subtype Γ₂ (fun γ ↦ ENNReal.ofReal (‖b γ‖ * Real.exp (-φ γ)) ^ p.toReal)]
  refine tsum_le_tsum fun z ↦ ?_
  by_cases hz : z ∈ Γ₁
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub hz)]
    gcongr
    exact h z hz
  · rw [Set.indicator_of_notMem hz]; exact bot_le

/-- Scaling of `seqNorm`. -/
private lemma seqNorm_smul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ)
    (c : ℂ) (a : ℂ → ℂ) :
    seqNorm φ p Γ (c • a) = ENNReal.ofReal ‖c‖ * seqNorm φ p Γ a := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  simp only [seqNorm, hp', ↓reduceIte]
  have hterm : ∀ γ : Γ, ENNReal.ofReal (‖(c • a) γ‖ * Real.exp (-φ γ)) ^ p.toReal =
      ENNReal.ofReal ‖c‖ ^ p.toReal *
        ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal := fun γ ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul (norm_nonneg _)]
    simp [mul_assoc]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Minkowski inequality for `seqNorm`. -/
private lemma seqNorm_le_add {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    {a b c : ℂ → ℂ} (h : ∀ γ ∈ Γ, ‖c γ‖ ≤ ‖a γ‖ + ‖b γ‖) :
    seqNorm φ p Γ c ≤ seqNorm φ p Γ a + seqNorm φ p Γ b := by
  have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp' hp
  simp only [seqNorm, hp', ↓reduceIte]
  let : MeasurableSpace Γ := ⊤
  have : MeasurableSingletonClass Γ := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let fa : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))
  let fb : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (‖b γ‖ * Real.exp (-φ γ))
  have key := ENNReal.lintegral_Lp_add_le (μ := Measure.count) (f := fa) (g := fb)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable hq
  simp only [lintegral_count] at key
  refine le_trans (ENNReal.rpow_le_rpow (tsum_le_tsum fun γ ↦ ?_) (by positivity)) key
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  change ENNReal.ofReal (‖c γ‖ * Real.exp (-φ γ)) ≤ fa γ + fb γ
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h γ γ.2) (Real.exp_pos _).le)

/-- A single term is bounded by the `seqNorm`. -/
private lemma ofReal_le_seqNorm {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    (a : ℂ → ℂ) {γ : ℂ} (hγ : γ ∈ Γ) :
    ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ≤ seqNorm φ p Γ a := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  simp only [seqNorm, hp', ↓reduceIte]
  have hle : ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal ≤
      ∑' x : Γ, ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) ^ p.toReal :=
    le_tsum (f := fun x : Γ ↦ ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) ^ p.toReal)
      ⟨γ, hγ⟩
  have hpow := ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hq.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow

/-- Splitting off one point `γ₀ ∈ Γ`. -/
private lemma seqNorm_le_point_add {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} {γ₀ : ℂ} (hγ₀ : γ₀ ∈ Γ) (a : ℂ → ℂ) :
    seqNorm φ p Γ a ≤ ENNReal.ofReal (‖a γ₀‖ * Real.exp (-φ γ₀)) +
      seqNorm φ p (Γ \ {γ₀}) a := by
  classical
  have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < p.toReal := by linarith
  simp only [seqNorm, hp', ↓reduceIte]
  set F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖a z‖ * Real.exp (-φ z)) ^ p.toReal
  have hsplit : ∀ z, Γ.indicator F z =
      ({γ₀} : Set ℂ).indicator F z + (Γ \ {γ₀}).indicator F z := fun z ↦ by
    by_cases h : z = γ₀
    · subst h; simp [hγ₀]
    · simp [Set.indicator, h]
  have hsum : (∑' γ : Γ, F γ) = F γ₀ + ∑' γ : ↥(Γ \ {γ₀}), F γ := by
    rw [tsum_subtype Γ F, tsum_subtype (Γ \ {γ₀}) F]
    simp_rw [hsplit]
    rw [tsum_add, tsum_eq_single γ₀ (fun z hz ↦ Set.indicator_of_notMem
      (by simpa using hz) _), Set.indicator_of_mem (Set.mem_singleton _)]
  rw [hsum]
  set Y := ∑' γ : ↥(Γ \ {γ₀}), F γ
  have hx : F γ₀ = ENNReal.ofReal (‖a γ₀‖ * Real.exp (-φ γ₀)) ^ p.toReal := rfl
  have hYY : (Y ^ (1 / p.toReal)) ^ p.toReal = Y := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have := ENNReal.rpow_add_rpow_le_add (ENNReal.ofReal (‖a γ₀‖ * Real.exp (-φ γ₀)))
    (Y ^ (1 / p.toReal)) hq
  rwa [hYY, ← hx] at this

/-! ### Dividing out a zero of finite order -/

/-- An entire function that does not vanish identically and vanishes at `γ₁` factors as
`(z - γ₁)^k * h z` with `k ≥ 1` and `h` entire with `h γ₁ ≠ 0`. -/
private lemma exists_pow_mul_of_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {γ₀ γ₁ : ℂ}
    (hγ₀ : f γ₀ ≠ 0) (hγ₁ : f γ₁ = 0) :
    ∃ (k : ℕ) (h : ℂ → ℂ), 1 ≤ k ∧ Differentiable ℂ h ∧ h γ₁ ≠ 0 ∧
      ∀ z, f z = (z - γ₁) ^ k * h z := by
  classical
  have han : AnalyticAt ℂ f γ₁ := hf.analyticAt γ₁
  have hne : ¬ ∀ᶠ z in 𝓝 γ₁, f z = 0 := fun hev ↦ by
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hf.analyticAt z) isPreconnected_univ (Set.mem_univ γ₁) hev (Set.mem_univ γ₀)
    exact hγ₀ this
  obtain ⟨n, g, hg, hg0, hev⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have hn : 1 ≤ n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    have := hev.self_of_nhds
    simp only [pow_zero, one_smul] at this
    exact hg0 (this.symm.trans hγ₁)
  let h : ℂ → ℂ := fun z ↦ if z = γ₁ then g γ₁ else f z / (z - γ₁) ^ n
  have hhg : h =ᶠ[𝓝 γ₁] g := by
    filter_upwards [hev] with w hw
    by_cases hwγ : w = γ₁
    · subst hwγ; simp [h]
    · have : (w - γ₁) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwγ)
      simp only [h, hwγ, ↓reduceIte, hw, smul_eq_mul]
      field_simp
  refine ⟨n, h, hn, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = γ₁
    · subst hz
      exact (hhg.differentiableAt_iff.mpr hg.differentiableAt)
    · have hev' : h =ᶠ[𝓝 z] fun w ↦ f w / (w - γ₁) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        simp [h, hw]
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev')
      exact (hf z).div (((differentiableAt_id.sub_const γ₁)).pow n)
        (pow_ne_zero _ (sub_ne_zero.mpr hz))
  · rw [hhg.eq_of_nhds]; exact hg0
  · intro z
    by_cases hz : z = γ₁
    · subst hz; simp [hγ₁]; omega
    · have : (z - γ₁) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
      simp only [h, hz, ↓reduceIte]
      field_simp

/-! ### Membership of the quotient in `𝓕^p_φ` -/

private lemma norm_mul_expc (a : ℂ) (x : ℝ) :
    ‖a * (Real.exp (-x) : ℂ)‖ = ‖a‖ * Real.exp (-x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- If `f = (z - γ₁)^k h` with `k ≥ 1` lies in `𝓕^p_φ` (`p < ∞`) and `h` is entire, then
`(z - γ₀) h ∈ 𝓕^p_φ`. -/
private lemma memFock_mul_sub_of_pow {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp' : p ≠ ∞) {f h : ℂ → ℂ}
    (hf : MemFock φ p f) {γ₀ γ₁ : ℂ} {k : ℕ} (hk : 1 ≤ k) (hh : Differentiable ℂ h)
    (hfh : ∀ z, f z = (z - γ₁) ^ k * h z) : MemFock φ p (fun z ↦ (z - γ₀) * h z) := by
  have hφc := hφ.subharmonic.continuous
  refine ⟨(differentiable_id.sub_const γ₀).mul hh, ?_⟩
  by_cases hp0 : p = 0
  · have hcont : Continuous fun z ↦ (z - γ₀) * h z * (Real.exp (-φ z) : ℂ) :=
      ((continuous_id.sub continuous_const).mul hh.continuous).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))
    simp only [fockNorm, hp', ↓reduceIte]
    rw [hp0, eLpNorm_exponent_zero hcont.aestronglyMeasurable]
    exact ENNReal.zero_lt_top
  set R₀ : ℝ := ‖γ₁ - γ₀‖ + 1 with hR₀
  have hR₁ : 1 ≤ R₀ := by simp [hR₀]
  let u : ℂ → ℂ := fun z ↦ (z - γ₀) * h z * (Real.exp (-φ z) : ℂ)
  let v : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)
  have hexp : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have hu_cont : Continuous u :=
    ((continuous_id.sub continuous_const).mul hh.continuous).mul hexp
  obtain ⟨B, hB⟩ := (isCompact_closedBall γ₁ R₀).exists_bound_of_continuousOn hu_cont.continuousOn
  have hvlt : eLpNorm v p volume < ∞ := by
    have := hf.2
    simp only [fockNorm, hp', ↓reduceIte] at this
    exact this
  have hvmem : MemLp v p volume := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hvlt
  have hwmem : MemLp ((closedBall γ₁ R₀).indicator fun _ ↦ B) p volume :=
    memLp_indicator_const p isClosed_closedBall.measurableSet.nullMeasurableSet B
      (Or.inr (measure_closedBall_lt_top (x := γ₁) (r := R₀)).ne)
  have hGmem : MemLp (fun z ↦ 2 * ‖v z‖ + (closedBall γ₁ R₀).indicator (fun _ ↦ B) z) p volume :=
    (hvmem.norm.const_mul 2).add hwmem
  have hmem : MemLp u p volume := by
    refine hGmem.of_le hu_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    refine le_trans ?_ (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm)
    by_cases hz : z ∈ closedBall γ₁ R₀
    · rw [Set.indicator_of_mem hz]
      have := hB z hz
      linarith [norm_nonneg (v z)]
    · rw [Set.indicator_of_notMem hz]
      have hz' : R₀ < ‖z - γ₁‖ := by
        simpa [mem_closedBall, dist_eq_norm] using hz
      have h1 : ‖z - γ₀‖ ≤ 2 * ‖z - γ₁‖ ^ k := by
        have : ‖z - γ₀‖ ≤ ‖z - γ₁‖ + ‖γ₁ - γ₀‖ := by
          calc ‖z - γ₀‖ = ‖(z - γ₁) + (γ₁ - γ₀)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have h2 : ‖z - γ₁‖ ≤ ‖z - γ₁‖ ^ k := by
          calc ‖z - γ₁‖ = ‖z - γ₁‖ ^ 1 := (pow_one _).symm
            _ ≤ ‖z - γ₁‖ ^ k := pow_le_pow_right₀ (by linarith) hk
        linarith
      have hvn : ‖v z‖ = ‖z - γ₁‖ ^ k * ‖h z‖ * Real.exp (-φ z) := by
        rw [show v z = f z * (Real.exp (-φ z) : ℂ) from rfl, norm_mul_expc, hfh z, norm_mul,
          norm_pow]
      have hun : ‖u z‖ = ‖z - γ₀‖ * ‖h z‖ * Real.exp (-φ z) := by
        rw [show u z = (z - γ₀) * h z * (Real.exp (-φ z) : ℂ) from rfl, norm_mul_expc, norm_mul]
      rw [hun]
      have hpos : 0 ≤ ‖h z‖ * Real.exp (-φ z) := by positivity
      calc ‖z - γ₀‖ * ‖h z‖ * Real.exp (-φ z) = ‖z - γ₀‖ * (‖h z‖ * Real.exp (-φ z)) := by ring
        _ ≤ 2 * ‖z - γ₁‖ ^ k * (‖h z‖ * Real.exp (-φ z)) := mul_le_mul_of_nonneg_right h1 hpos
        _ = 2 * ‖v z‖ := by rw [hvn]; ring
        _ ≤ 2 * ‖v z‖ + 0 := (add_zero _).ge
  have hlt : eLpNorm u p volume < ∞ := (memLp_iff_eLpNorm_of_ne_zero hp0).1 hmem
  simpa only [fockNorm, hp', ↓reduceIte, u] using hlt

/-! ### Closure properties of `𝓕^p_φ` -/

private lemma memFock_smul {φ : ℂ → ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ} (hf : MemFock φ p f) (c : ℂ) :
    MemFock φ p (c • f) :=
  ⟨hf.1.const_smul c, by
    rw [fockNorm_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

private lemma memFock_add {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf : MemFock φ p f) (hg : MemFock φ p g) : MemFock φ p (f + g) :=
  ⟨hf.1.add hg.1,
    (fockNorm_add_le φ hp f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

private lemma memFock_sub {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf : MemFock φ p f) (hg : MemFock φ p g) : MemFock φ p (f - g) := by
  have : f - g = f + (-1 : ℂ) • g := by ext z; simp [sub_eq_add_neg]
  rw [this]
  exact memFock_add hp hf (memFock_smul hg _)

private lemma memFock_finset_sum {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : Type*}
    (s : Finset ι) {F : ι → ℂ → ℂ} (hF : ∀ i ∈ s, MemFock φ p (F i)) :
    MemFock φ p (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [fockNorm_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memFock_add hp (hF a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-! ### Atoms of `Γ` -/

/-- If some `f ∈ 𝓕^p_φ` is nonzero at `γ₀ ∈ Γ` and vanishes on `Γ \ {γ₀}`, then for each `γ₁ ∈ Γ`
there is `g ∈ 𝓕^p_φ` with `g γ₁ = 1` and `g = 0` on `Γ \ {γ₁}`. -/
private lemma exists_atom {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp' : p ≠ ∞) {Γ : Set ℂ}
    {γ₀ : ℂ} {f : ℂ → ℂ} (hf : MemFock φ p f) (hf0 : f γ₀ ≠ 0)
    (hfΓ : ∀ δ ∈ Γ, δ ≠ γ₀ → f δ = 0) {γ₁ : ℂ} (hγ₁ : γ₁ ∈ Γ) :
    ∃ g : ℂ → ℂ, MemFock φ p g ∧ g γ₁ = 1 ∧ ∀ δ ∈ Γ, δ ≠ γ₁ → g δ = 0 := by
  by_cases h10 : γ₁ = γ₀
  · subst h10
    refine ⟨(f γ₁)⁻¹ • f, memFock_smul hf _, by simp [hf0], fun δ hδ hne ↦ ?_⟩
    simp [hfΓ δ hδ hne]
  · obtain ⟨k, h, hk, hh, hh1, hfh⟩ := exists_pow_mul_of_zero hf.1 hf0 (hfΓ γ₁ hγ₁ h10)
    have hg := memFock_mul_sub_of_pow hφ hp' hf hk hh hfh (γ₀ := γ₀)
    have hne : (γ₁ - γ₀) * h γ₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h10) hh1
    refine ⟨((γ₁ - γ₀) * h γ₁)⁻¹ • fun z ↦ (z - γ₀) * h z, memFock_smul hg _,
      by simp only [Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hne, fun δ hδ hδ1 ↦ ?_⟩
    by_cases hδ0 : δ = γ₀
    · simp [hδ0]
    · have h1 : (δ - γ₁) ^ k * h δ = 0 := by rw [← hfh]; exact hfΓ δ hδ hδ0
      have h2 : h δ = 0 := by
        rcases mul_eq_zero.mp h1 with h3 | h3
        · exact absurd (pow_eq_zero_iff (by omega) |>.mp h3) (sub_ne_zero.mpr hδ1)
        · exact h3
      simp [h2]

/-! ### Interpolation from atoms -/

/-- Finite supports exhaust a datum of finite `seqNorm`: the tail beyond a suitable finite subset
of `Γ` has arbitrarily small `seqNorm`. -/
private lemma exists_finset_tail_small {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} {a : ℂ → ℂ} (ha : seqNorm φ p Γ a < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) (hεt : ε ≠ ∞) :
    ∃ s : Finset ℂ, (↑s : Set ℂ) ⊆ Γ ∧
      seqNorm φ p Γ (fun z ↦ if z ∈ s then 0 else a z) < ε := by
  classical
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  let f : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal
  have hsum : (∑' γ : Γ, f γ) ≠ ∞ := by
    simp only [seqNorm, hp', ↓reduceIte] at ha
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp ha |>.ne
  have hT := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  have hpos : 0 < ε ^ p.toReal := ENNReal.rpow_pos hε hεt
  obtain ⟨s', hs'⟩ := (hT.eventually (gt_mem_nhds hpos)).exists
  refine ⟨s'.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro x hx
    obtain ⟨γ, _, rfl⟩ := Finset.mem_map.mp hx
    exact γ.2
  · simp only [seqNorm, hp', ↓reduceIte]
    have hterm : ∀ γ : Γ, ENNReal.ofReal (‖(if (γ : ℂ) ∈ s'.map (Function.Embedding.subtype _)
        then 0 else a γ)‖ * Real.exp (-φ γ)) ^ p.toReal =
        ({x : Γ | x ∉ s'}).indicator f γ := fun γ ↦ by
      by_cases hγ : γ ∈ s'
      · have : (γ : ℂ) ∈ s'.map (Function.Embedding.subtype _) := Finset.mem_map.mpr ⟨γ, hγ, rfl⟩
        simp [this, hq0, hγ]
      · have : (γ : ℂ) ∉ s'.map (Function.Embedding.subtype _) := by
          intro h
          obtain ⟨γ', hγ', hγγ⟩ := Finset.mem_map.mp h
          exact hγ (Subtype.ext hγγ ▸ hγ')
        simp [this, hγ, f]
    simp_rw [hterm]
    rw [← tsum_subtype ({x : Γ | x ∉ s'}) f]
    calc (∑' x : ↥{x : Γ | x ∉ s'}, f x) ^ (1 / p.toReal) < (ε ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_lt_rpow hs' (by positivity)
      _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Finite combinations of atoms realize finitely supported data. -/
private lemma exists_finite_combo {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ} (a : ℂ → ℂ)
    (H : ∀ γ ∈ Γ, ∃ g : ℂ → ℂ, MemFock φ p g ∧ g γ = 1 ∧ ∀ δ ∈ Γ, δ ≠ γ → g δ = 0)
    (s : Finset ℂ) (hs : (↑s : Set ℂ) ⊆ Γ) :
    ∃ F : ℂ → ℂ, MemFock φ p F ∧ ∀ δ ∈ Γ, F δ = if δ ∈ s then a δ else 0 := by
  classical
  choose! Hf hHf1 hHf2 hHf3 using H
  refine ⟨∑ γ ∈ s, a γ • Hf γ,
    memFock_finset_sum hp s fun γ hγ ↦ memFock_smul (hHf1 γ (hs hγ)) _, fun δ hδ ↦ ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hδs : δ ∈ s
  · rw [Finset.sum_eq_single δ (fun γ hγ hne ↦ by
      rw [hHf3 γ (hs hγ) δ hδ (Ne.symm hne), mul_zero]) (fun h ↦ absurd hδs h),
      hHf2 δ hδ, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd hδs h)]
  · rw [Finset.sum_eq_zero (fun γ hγ ↦ by
      rw [hHf3 γ (hs hγ) δ hδ (fun h ↦ hδs (h ▸ hγ)), mul_zero]), ite_eq_right_iff.mpr
      (fun h ↦ absurd h hδs)]

/-- Interpolation from an exhausting sequence of finite subsets with small tails. -/
private lemma interp_of_exhaustion {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    {C : ℝ≥0} (hsamp : ∀ f, MemFock φ p f → fockNorm φ p f ≤ C * seqNorm φ p Γ f)
    {a : ℂ → ℂ} {t : ℕ → Finset ℂ}
    (htmono : ∀ n k, n ≤ k → t n ⊆ t k)
    (hT : ∀ n, seqNorm φ p Γ (fun z ↦ if z ∈ t n then 0 else a z) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    (hcomb : ∀ n, ∃ F : ℂ → ℂ, MemFock φ p F ∧ ∀ δ ∈ Γ, F δ = if δ ∈ t n then a δ else 0) :
    ∃ G : ℂ → ℂ, MemFock φ p G ∧ ∀ γ ∈ Γ, G γ = a γ := by
  classical
  choose F hFm hFv using hcomb
  let b : ℕ → ℝ≥0∞ := fun n ↦ C * seqNorm φ p Γ (fun z ↦ if z ∈ t n then 0 else a z)
  have hsm : ∀ n k m : ℕ, (∀ δ ∈ Γ, ‖(F n - F k) δ‖ ≤ ‖if δ ∈ t m then 0 else a δ‖) →
      fockNorm φ p (F n - F k) ≤ b m := fun n k m h ↦
    (hsamp _ (memFock_sub hp (hFm n) (hFm k))).trans
      (mul_le_mul_right (seqNorm_mono_pt hp hp' subset_rfl h) _)
  have hdiff : ∀ n k, n ≤ k → fockNorm φ p (F n - F k) ≤ b n ∧
      fockNorm φ p (F k - F n) ≤ b n := fun n k hnk ↦ by
    have hpt : ∀ δ ∈ Γ, ‖(F n - F k) δ‖ ≤ ‖if δ ∈ t n then 0 else a δ‖ := fun δ hδ ↦ by
      simp only [Pi.sub_apply, hFv n δ hδ, hFv k δ hδ]
      by_cases h1 : δ ∈ t n
      · simp [h1, htmono n k hnk h1]
      · by_cases h2 : δ ∈ t k <;> simp [h1, h2]
    refine ⟨hsm n k n hpt, hsm k n n fun δ hδ ↦ ?_⟩
    rw [Pi.sub_apply, norm_sub_rev, ← Pi.sub_apply]
    exact hpt δ hδ
  have hFb : ∀ n k, fockNorm φ p (F n - F k) ≤ b n + b k := fun n k ↦ by
    rcases le_total n k with h | h
    · exact (hdiff n k h).1.trans le_self_add
    · exact (hdiff k n h).2.trans le_add_self
  have hb : Tendsto b atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (Or.inr ENNReal.coe_ne_top)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun n ↦ mul_le_mul_right (hT n).le _
  obtain ⟨G, hG, hlimG⟩ := fock_exists_limit hφ hp hFm hb hFb
  refine ⟨G, hG, fun γ hγ ↦ ?_⟩
  by_cases hγa : a γ = 0
  · refine tendsto_nhds_unique (hlimG γ) ?_
    simp only [hFv _ γ hγ, hγa, ite_self]
    exact tendsto_const_nhds
  · have hc : ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ≠ 0 := by
      simp [hγa, Real.exp_pos]
    obtain ⟨n₀, hn₀⟩ := ENNReal.exists_inv_nat_lt hc
    refine tendsto_nhds_unique (hlimG γ) (tendsto_const_nhds.congr' ?_)
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    have hmem : γ ∈ t n := by
      by_contra hγt
      have h1 := ofReal_le_seqNorm (φ := φ) hp hp'
        (fun z ↦ if z ∈ t n then 0 else a z) hγ
      simp only [hγt, ↓reduceIte] at h1
      have h2 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((n₀ : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (by omega))
      exact absurd (h1.trans_lt (hT n) |>.trans_le h2 |>.trans hn₀) (lt_irrefl _)
    simp only [hFv n γ hγ, hmem, ↓reduceIte]

/-- If `Γ` satisfies the sampling inequality `‖f‖ ≤ C ‖f|Γ‖` on `𝓕^p_φ` (`p < ∞`) and every point of
`Γ` is an atom (some `g ∈ 𝓕^p_φ` is `1` there and `0` on the rest of `Γ`), then `Γ` is
interpolating. -/
private lemma isInterpolating_of_atoms {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    {C : ℝ≥0} (hsamp : ∀ f, MemFock φ p f → fockNorm φ p f ≤ C * seqNorm φ p Γ f)
    (H : ∀ γ ∈ Γ, ∃ g : ℂ → ℂ, MemFock φ p g ∧ g γ = 1 ∧ ∀ δ ∈ Γ, δ ≠ γ → g δ = 0) :
    IsInterpolating φ p Γ := by
  classical
  intro a ha
  have hε : ∀ n : ℕ, 0 < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hεt : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ := fun n ↦
    ENNReal.inv_ne_top.mpr (by simp)
  choose s hsΓ hsT using fun n : ℕ ↦ exists_finset_tail_small hp hp' ha (hε n) (hεt n)
  let t : ℕ → Finset ℂ := fun n ↦ (Finset.range (n + 1)).biUnion s
  have hstΓ : ∀ n, (↑(t n) : Set ℂ) ⊆ Γ := fun n x hx ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    exact hsΓ k hk
  have hst : ∀ n, s n ⊆ t n := fun n x hx ↦
    Finset.mem_biUnion.mpr ⟨n, Finset.self_mem_range_succ n, hx⟩
  have htmono : ∀ n k, n ≤ k → t n ⊆ t k := fun n k hnk x hx ↦ by
    obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj; omega), hjx⟩
  have hT : ∀ n, seqNorm φ p Γ (fun z ↦ if z ∈ t n then 0 else a z) <
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
    (seqNorm_mono_pt hp hp' subset_rfl (fun z _ ↦ by
      by_cases hzv : z ∈ t n
      · simp [hzv]
      · have hzu : z ∉ s n := fun h ↦ hzv (hst n h)
        simp [hzv, hzu])).trans_lt (hsT n)
  obtain ⟨G, hG, hGv⟩ := interp_of_exhaustion hφ hp hp' hsamp htmono hT
    fun n ↦ exists_finite_combo hp a H (t n) (hstΓ n)
  exact ⟨G, hG, hGv⟩

/-! ### The vanishing function -/

/-- If the estimate `|f(γ₀)| e^{-φ(γ₀)} ≤ c ‖f|(Γ∖{γ₀})‖` fails for every `c`, there is
`f ∈ 𝓕^p_φ` with `f(γ₀) = 1` vanishing on `Γ ∖ {γ₀}`. -/
private lemma exists_vanishing {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    {C : ℝ≥0} (hsamp : ∀ f, MemFock φ p f → fockNorm φ p f ≤ C * seqNorm φ p Γ f)
    {γ₀ : ℂ} (hγ₀ : γ₀ ∈ Γ)
    (hcon : ∀ c : ℝ≥0, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      (c : ℝ≥0∞) * seqNorm φ p (Γ \ {γ₀}) f < ENNReal.ofReal (‖f γ₀‖ * Real.exp (-φ γ₀))) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ f γ₀ = 1 ∧ ∀ δ ∈ Γ, δ ≠ γ₀ → f δ = 0 := by
  classical
  choose f hfm hfc using fun n : ℕ ↦ hcon ((n + 1 : ℕ) : ℝ≥0)
  set w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-φ γ₀)) with hw
  have hf0 : ∀ n, f n γ₀ ≠ 0 := fun n h0 ↦ by
    have := hfc n
    simp [h0] at this
  let g : ℕ → ℂ → ℂ := fun n ↦ (f n γ₀)⁻¹ • f n
  have hgm : ∀ n, MemFock φ p (g n) := fun n ↦ memFock_smul (hfm n) _
  have hg0 : ∀ n, g n γ₀ = 1 := fun n ↦ by simp [g, hf0 n]
  have hgs : ∀ n, seqNorm φ p (Γ \ {γ₀}) (g n) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * w := fun n ↦ by
    have hn0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hnorm : 0 < ‖f n γ₀‖ := norm_pos_iff.mpr (hf0 n)
    have h1 := (hfc n).le
    simp only [ENNReal.coe_natCast] at h1
    have h2 : ((n + 1 : ℕ) : ℝ≥0∞) * seqNorm φ p (Γ \ {γ₀}) (g n) ≤ w := by
      simp only [g, seqNorm_smul hp hp', norm_inv]
      calc ((n + 1 : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal ‖f n γ₀‖⁻¹ * seqNorm φ p (Γ \ {γ₀}) (f n))
          = ENNReal.ofReal ‖f n γ₀‖⁻¹ *
              (((n + 1 : ℕ) : ℝ≥0∞) * seqNorm φ p (Γ \ {γ₀}) (f n)) := by ring
        _ ≤ ENNReal.ofReal ‖f n γ₀‖⁻¹ * ENNReal.ofReal (‖f n γ₀‖ * Real.exp (-φ γ₀)) := by
          gcongr
        _ = w := by
          rw [← ENNReal.ofReal_mul (by positivity), hw]
          congr 1
          field_simp
    calc seqNorm φ p (Γ \ {γ₀}) (g n)
        = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) * seqNorm φ p (Γ \ {γ₀}) (g n)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * w := by gcongr
  have hs0 : Tendsto (fun n ↦ seqNorm φ p (Γ \ {γ₀}) (g n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * w) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp (-φ γ₀))))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) hgs
  have hFb : ∀ n k, fockNorm φ p (g n - g k) ≤
      C * seqNorm φ p (Γ \ {γ₀}) (g n) + C * seqNorm φ p (Γ \ {γ₀}) (g k) := fun n k ↦ by
    refine (hsamp _ (memFock_sub hp (hgm n) (hgm k))).trans ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    refine (seqNorm_le_point_add hp hp' hγ₀ _).trans ?_
    have h0 : (g n - g k) γ₀ = 0 := by simp [hg0]
    rw [h0, norm_zero, zero_mul, ENNReal.ofReal_zero, zero_add]
    exact seqNorm_le_add hp hp' fun γ _ ↦ norm_sub_le _ _
  have hb : Tendsto (fun n ↦ (C : ℝ≥0∞) * seqNorm φ p (Γ \ {γ₀}) (g n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hs0 (Or.inr ENNReal.coe_ne_top)
  obtain ⟨G, hG, hlim⟩ := fock_exists_limit hφ hp hgm hb hFb
  refine ⟨G, hG, tendsto_nhds_unique (hlim γ₀) (by simp only [hg0]; exact tendsto_const_nhds),
    fun δ hδ hne ↦ ?_⟩
  have hδ' : δ ∈ Γ \ {γ₀} := ⟨hδ, hne⟩
  have hle : ∀ n, ENNReal.ofReal (‖g n δ‖ * Real.exp (-φ δ)) ≤ seqNorm φ p (Γ \ {γ₀}) (g n) :=
    fun n ↦ ofReal_le_seqNorm hp hp' (g n) hδ'
  have htend : Tendsto (fun n ↦ ENNReal.ofReal (‖g n δ‖ * Real.exp (-φ δ))) atTop
      (𝓝 (ENNReal.ofReal (‖G δ‖ * Real.exp (-φ δ)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hlim δ).norm.mul_const _)
  have := le_of_tendsto_of_tendsto' htend hs0 hle
  have h0 : ‖G δ‖ * Real.exp (-φ δ) ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm this bot_le)
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left h0 (Real.exp_pos _))

/-- **Key estimate for point removal.** If `Γ` is sampling for `𝓕^p_φ` with constant `C`
(`p < ∞`) and not interpolating, then `|f(γ₀)| e^{-φ(γ₀)} ≤ c ‖f|(Γ∖{γ₀})‖` for some `c`. -/
private lemma exists_point_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    {C : ℝ≥0} (hsamp : ∀ f, MemFock φ p f → fockNorm φ p f ≤ C * seqNorm φ p Γ f)
    {γ₀ : ℂ} (hγ₀ : γ₀ ∈ Γ) (hNo : ¬ IsInterpolating φ p Γ) :
    ∃ c : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f →
      ENNReal.ofReal (‖f γ₀‖ * Real.exp (-φ γ₀)) ≤ c * seqNorm φ p (Γ \ {γ₀}) f := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hf1, hfΓ⟩ := exists_vanishing hφ hp hp' hsamp hγ₀ fun c ↦ by
    obtain ⟨f, hf, h⟩ := hcon c
    exact ⟨f, hf, h⟩
  refine hNo (isInterpolating_of_atoms hφ hp hp' hsamp fun γ hγ ↦ ?_)
  exact exists_atom hφ hp' hf (by simp [hf1]) hfΓ hγ

/-- **Point removal** (p. 264, NOTEBOOK N-23), modulo "sampling and interpolating is impossible". -/
theorem isSampling_diff_singleton_of_not_interpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    (hS : IsSampling φ p Γ) (hNo : ¬ IsInterpolating φ p Γ) (γ₀ : ℂ) :
    IsSampling φ p (Γ \ {γ₀}) := by
  by_cases hγ₀ : γ₀ ∈ Γ
  swap
  · rwa [Set.sdiff_singleton_eq_self hγ₀]
  obtain ⟨C, hC, hCs⟩ := hS
  obtain ⟨c, hc⟩ := exists_point_bound hφ hp hp' (fun f hf ↦ (hCs f hf).2) hγ₀ hNo
  refine ⟨C * (c + 1), by positivity, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · calc ((C * (c + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ * seqNorm φ p (Γ \ {γ₀}) f
        ≤ (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f := by
          gcongr
          · exact_mod_cast (le_mul_of_one_le_right C.2 (by simp : (1 : ℝ≥0) ≤ c + 1))
          · exact seqNorm_mono_pt hp hp' Set.sdiff_subset fun _ _ ↦ le_rfl
      _ ≤ fockNorm φ p f := (hCs f hf).1 hp'
  · calc fockNorm φ p f ≤ C * seqNorm φ p Γ f := (hCs f hf).2
      _ ≤ C * (ENNReal.ofReal (‖f γ₀‖ * Real.exp (-φ γ₀)) + seqNorm φ p (Γ \ {γ₀}) f) := by
          gcongr; exact seqNorm_le_point_add hp hp' hγ₀ f
      _ ≤ C * (c * seqNorm φ p (Γ \ {γ₀}) f + seqNorm φ p (Γ \ {γ₀}) f) := by
          gcongr; exact hc f hf
      _ = ((C * (c + 1) : ℝ≥0) : ℝ≥0∞) * seqNorm φ p (Γ \ {γ₀}) f := by
          push_cast; ring

end BD
