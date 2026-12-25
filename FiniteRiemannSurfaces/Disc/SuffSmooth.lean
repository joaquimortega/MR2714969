/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffWeight
public import FiniteRiemannSurfaces.Disc.Local

/-!
# The smooth solution of an interpolation problem in the disc (blueprint M13, part C)

Given local holomorphic phases near the points of a separated sequence, the values are glued
with a cut-off into a function of class `C¹` on the disc.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Real

namespace FRS.Disc

/-- The triangle inequality for `dd`, in the form used to separate the small discs. -/
theorem dd_le_add {a b z : ℂ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hz : z ∈ 𝔻) :
    dd a b ≤ dd z a + dd z b := by
  have := TauCeti.hyperbolicDist_triangle ha hb hz
  rw [TauCeti.hyperbolicDist_comm a z] at this
  simp only [dd]
  linarith

/-- The distance to a point of the disc is continuous on the disc. -/
theorem continuousAt_dd {z a : ℂ} (hz : z ∈ 𝔻) (ha : a ∈ 𝔻) :
    ContinuousAt (fun w ↦ dd w a) z := by
  have hc3 : ContinuousAt (fun w ↦ TauCeti.pseudoHyperbolicExpr w a) z := by
    simp only [TauCeti.pseudoHyperbolicExpr_def]
    refine (ContinuousAt.div (f := fun w : ℂ ↦ w - a) (g := fun w : ℂ ↦ 1 - conj a * w) ?_ ?_
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha)).norm
    · exact continuousAt_id.sub continuousAt_const
    · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
    (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)
  have h0 := TauCeti.pseudoHyperbolicExpr_nonneg z a
  unfold dd
  simp only [TauCeti.hyperbolicDist_def, Real.artanh]
  refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
  · exact ((continuousAt_const.add hc3).div (continuousAt_const.sub hc3)
      (sub_ne_zero.2 hlt.ne')).sqrt
  · exact (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'

/-- A small disc for `dd` is a neighbourhood of each of its points. -/
theorem nhds_dd {z a : ℂ} {r : ℝ} (hz : z ∈ 𝔻) (ha : a ∈ 𝔻) (h : dd z a < r) :
    𝔻 ∩ {w | dd w a < r} ∈ 𝓝 z :=
  inter_mem (isOpen_ball.mem_nhds hz) ((continuousAt_dd hz ha).eventually_lt_const h)

/-- If the terms of a family indexed by a separated set vanish at distance `3 δ / 16` from their
point, then near a point `z` with `dd z l < δ / 2` the sum reduces to the term of `l`. -/
private theorem tsum_eventuallyEq_single {δ : ℝ} {Λ : Set ℂ} (hΛ : Sep δ Λ) {g : Λ → ℂ → ℂ}
    (hg : ∀ l : Λ, ∀ w ∈ 𝔻, 3 * δ / 16 ≤ dd w l → g l w = 0) {z : ℂ} (hz : z ∈ 𝔻) (l : Λ)
    (hl : dd z l < δ / 2) : (fun w ↦ ∑' l : Λ, g l w) =ᶠ[𝓝 z] g l := by
  filter_upwards [nhds_dd hz (hΛ.1 l.property) hl] with w hw
  obtain ⟨hwD, hwl : dd w l < δ / 2⟩ := hw
  refine tsum_eq_single l fun l' hl' ↦ hg l' w hwD ?_
  have h2 := hΛ.2 l l.property l' l'.property fun e ↦ hl' (Subtype.ext e.symm)
  have h3 := dd_le_add (hΛ.1 l.property) (hΛ.1 l'.property) hwD
  linarith [dd_nonneg w l]

/-- If the terms of a family indexed by a set of points of the disc vanish at distance
`3 δ / 16` from their point, then the sum vanishes near the points which are at distance at least
`δ / 4` from the set. -/
private theorem tsum_eventuallyEq_zero {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻)
    {g : Λ → ℂ → ℂ} (hg : ∀ l : Λ, ∀ w ∈ 𝔻, 3 * δ / 16 ≤ dd w l → g l w = 0) {z : ℂ}
    (hz : z ∈ 𝔻) (hfar : ∀ l ∈ Λ, δ / 4 ≤ dd z l) :
    (fun w ↦ ∑' l : Λ, g l w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have h2 : ∀ᶠ w in 𝓝 z, dd w z < δ / 16 :=
    (continuousAt_dd hz hz).eventually_lt_const (by
      change dd z z < _
      rw [dd_self]
      positivity)
  filter_upwards [h2, isOpen_ball.mem_nhds hz] with w hw hwD
  refine (tsum_congr fun l : Λ ↦ hg l w hwD ?_).trans tsum_zero
  have h4 := TauCeti.hyperbolicDist_triangle hz (hΛ l.property) hwD
  rw [TauCeti.hyperbolicDist_comm z w] at h4
  have h5 := hfar l l.property
  simp only [dd] at hw h5 ⊢
  linarith

/-- The invariant `∂̄` derivative of the radial cut-off `X (‖ψ_l w‖²)` about a point `l` of the
disc is bounded by any bound for `X'` on `[0, 1]`. -/
private theorem norm_dbar_radial_cutoff_le {X : ℝ → ℝ} (hX : Differentiable ℝ X) {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv X x‖ ≤ M) {l z : ℂ} (hl : l ∈ 𝔻) (hz : z ∈ 𝔻) :
    (1 - ‖z‖ ^ 2) * ‖dbar (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ)) z‖ ≤ M := by
  have hl1 := mem_ball_zero_iff.1 hl
  have hz1 := mem_ball_zero_iff.1 hz
  have hφ1 : ‖discInvolution l z‖ < 1 := mem_ball_zero_iff.1 (mapsTo_discInvolution hl1 hz)
  have hXd : DifferentiableAt ℝ X (‖discInvolution l z‖ ^ 2) := hX.differentiableAt
  have hhol : DifferentiableAt ℂ (discInvolution l) z :=
    (differentiableOn_discInvolution hl1).differentiableAt (isOpen_ball.mem_nhds hz)
  have hf : DifferentiableAt ℝ (cplx fun u ↦ X (‖u‖ ^ 2)) (discInvolution l z) :=
    ofRealCLM.differentiableAt.comp _ (hXd.comp (f := fun u : ℂ ↦ ‖u‖ ^ 2) _
      (differentiableAt_id.norm_sq ℂ))
  have e : dbar (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ)) z =
      ((deriv X (‖discInvolution l z‖ ^ 2) : ℝ) : ℂ) * discInvolution l z *
        conj (deriv (discInvolution l) z) := by
    rw [show (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ)) =
        fun w ↦ (cplx fun u ↦ X (‖u‖ ^ 2)) (discInvolution l w) from rfl,
      dbar_comp_of_differentiableAt hf hhol, dbar_cplx_comp_norm_sq hXd]
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 ≤ 1 - ‖discInvolution l z‖ ^ 2 := by
    nlinarith [norm_nonneg (discInvolution l z)]
  have h3 : ‖deriv X (‖discInvolution l z‖ ^ 2)‖ ≤ M :=
    hM _ ⟨sq_nonneg _, by nlinarith [norm_nonneg (discInvolution l z)]⟩
  rw [e, norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
    norm_deriv_discInvolution hl1 hz1]
  have h4 : (1 - ‖z‖ ^ 2) * (‖deriv X (‖discInvolution l z‖ ^ 2)‖ * ‖discInvolution l z‖ *
      ((1 - ‖discInvolution l z‖ ^ 2) / (1 - ‖z‖ ^ 2))) =
      ‖deriv X (‖discInvolution l z‖ ^ 2)‖ * ‖discInvolution l z‖ *
        (1 - ‖discInvolution l z‖ ^ 2) := by
    field_simp
  rw [h4]
  refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by nlinarith [sq_nonneg ‖discInvolution l z‖])).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hφ1.le).trans h3

/-- The radial cut-off about `l` of a function holomorphic near `l` in the form `v e^{H - c}` is
of class `C¹`. -/
private theorem contDiffAt_radial_cutoff_mul {X : ℝ → ℝ} (hX : ContDiff ℝ 1 X) {l z : ℂ}
    (hl : l ∈ 𝔻) (hz : z ∈ 𝔻) (hzl : dd z l < 1) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1})) (v c : ℂ) :
    ContDiffAt ℝ 1 (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ) * (v * cexp (H w - c))) z := by
  have hHs : ContDiffAt ℝ 1 H z :=
    ((hH.analyticAt (nhds_dd hz hl hzl)).contDiffAt (n := 1)).restrict_scalars ℝ
  have hφs : ContDiffAt ℝ 1 (discInvolution l) z :=
    ((((differentiableOn_discInvolution (mem_ball_zero_iff.1 hl)).analyticOnNhd isOpen_ball)
      z hz).contDiffAt (n := 1)).restrict_scalars ℝ
  have hχs : ContDiffAt ℝ 1 (fun w ↦ X (‖discInvolution l w‖ ^ 2)) z :=
    hX.contDiffAt.comp z (hφs.norm_sq ℝ)
  exact (ofRealCLM.contDiff.contDiffAt.comp z hχs).mul
    (contDiffAt_const.mul (hHs.sub contDiffAt_const).cexp)

/-- The `∂̄` derivative of a radial cut-off about `l` times a function `v e^{H - c}`, with `H`
holomorphic near `l`, falls on the cut-off only. -/
private theorem dbar_radial_cutoff_mul {X : ℝ → ℝ} (hX : Differentiable ℝ X) {l z : ℂ}
    (hl : l ∈ 𝔻) (hz : z ∈ 𝔻) (hzl : dd z l < 1) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1})) (v c : ℂ) :
    dbar (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ) * (v * cexp (H w - c))) z =
      dbar (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ)) z * (v * cexp (H z - c)) := by
  have hφs : DifferentiableAt ℝ (discInvolution l) z :=
    ((differentiableOn_discInvolution (mem_ball_zero_iff.1 hl)).differentiableAt
      (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
  have hχd : DifferentiableAt ℝ (fun w ↦ (X (‖discInvolution l w‖ ^ 2) : ℂ)) z := by
    refine ofRealCLM.differentiableAt.comp z ?_
    exact (hX.differentiableAt).comp z (hφs.norm_sq ℂ)
  have hhol : DifferentiableAt ℂ (fun w ↦ v * cexp (H w - c)) z := by
    have hH' : DifferentiableAt ℂ H z := hH.differentiableAt (nhds_dd hz hl hzl)
    exact (hH'.sub_const _).cexp.const_mul _
  rw [dbar_mul hχd (hhol.restrictScalars ℝ), dbar_eq_zero_of_differentiableAt hhol, mul_zero,
    add_zero]

/-- The interpolation problem has a solution of class `C¹`, supported near the points, whose
`∂̄` vanishes near them, with bounds depending only on the separation constant. -/
theorem exists_smooth_interp {δ' : ℝ} (hδ'0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ MX : ℝ, ∀ Λ, Sep δ' Λ → ∀ H : Λ → ℂ → ℂ,
      (∀ l : Λ, DifferentiableOn ℂ (H l) (𝔻 ∩ {z | dd z l < 1})) → ∀ v : ℂ → ℂ,
      ∃ u₀ : ℂ → ℂ, ContDiffOn ℝ 1 u₀ 𝔻 ∧
        (∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → u₀ z = 0 ∧ dbar u₀ z = 0) ∧
        (∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 4 →
          ‖u₀ z‖ ≤ ‖v l * cexp (H l z - H l l)‖ ∧
          (1 - ‖z‖ ^ 2) * ‖dbar u₀ z‖ ≤ MX * ‖v l * cexp (H l z - H l l)‖) ∧
        (∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 8 → dbar u₀ z = 0) ∧ ∀ l ∈ Λ, u₀ l = v l := by
  set s₁ := Real.tanh (δ' / 16) ^ 2
  set s₂ := Real.tanh (3 * δ' / 32) ^ 2
  have hs12 : s₁ < s₂ := tanh_sq_lt_tanh_sq (by positivity) (by linarith)
  set X : ℝ → ℝ := smoothCutoff s₁ s₂
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_smoothCutoff _ _
  obtain ⟨MX, hMX⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hXs.continuous_deriv (by exact_mod_cast le_top)).continuousOn
  refine ⟨MX, fun Λ hΛ H hHd v ↦ ?_⟩
  set χ : ℂ → ℂ → ℝ := fun l z ↦ X (‖discInvolution l z‖ ^ 2)
  have hρ : ∀ l ∈ Λ, ∀ z ∈ 𝔻, ‖discInvolution l z‖ = Real.tanh (dd z l / 2) :=
    fun l hl z hz ↦ norm_discInvolution_eq_tanh hz (hΛ.1 hl)
  have hχ0 : ∀ l ∈ Λ, ∀ z ∈ 𝔻, 3 * δ' / 16 ≤ dd z l → χ l z = 0 := by
    intro l hl z hz hd
    refine smoothCutoff_of_ge hs12 ?_
    rw [hρ l hl z hz]
    exact tanh_sq_le_tanh_sq (by positivity) (by linarith)
  have hχ1 : ∀ l ∈ Λ, ∀ z ∈ 𝔻, dd z l ≤ δ' / 8 → χ l z = 1 := by
    intro l hl z hz hd
    refine smoothCutoff_of_le hs12 ?_
    rw [hρ l hl z hz]
    exact tanh_sq_le_tanh_sq (by linarith [dd_nonneg z l]) (by linarith)
  set g₁ : Λ → ℂ → ℂ := fun l z ↦ (χ l z : ℂ) * (v l * cexp (H l z - H l l)) with hg₁
  set u₀ : ℂ → ℂ := fun z ↦ ∑' l : Λ, g₁ l z 
  -- near a point of the disc only one term can be nonzero
  have hg₁0 : ∀ l : Λ, ∀ w ∈ 𝔻, 3 * δ' / 16 ≤ dd w l → g₁ l w = 0 := fun l w hw h ↦ by
    simp only [hg₁, hχ0 l l.property w hw h, Complex.ofReal_zero, zero_mul]
  have hloc : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 2 → u₀ =ᶠ[𝓝 z] g₁ l := fun _ hz l hl ↦
    tsum_eventuallyEq_single hΛ hg₁0 hz l hl
  have hzero' : ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → u₀ =ᶠ[𝓝 z] fun _ ↦ 0 := fun _ hz h ↦
    tsum_eventuallyEq_zero hδ'0 hΛ.1 hg₁0 hz h
  have hg₁s : ∀ (l : Λ), ∀ z ∈ 𝔻, dd z l < 1 → ContDiffAt ℝ 1 (g₁ l) z := fun l z hz hl ↦
    contDiffAt_radial_cutoff_mul (hXs.of_le (by exact_mod_cast le_top)) (hΛ.1 l.property) hz hl
      (hHd l) _ _
  have hu₀s : ContDiffOn ℝ 1 u₀ 𝔻 := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz' : ∃ l : Λ, dd z l < δ' / 4
    · obtain ⟨l, hl⟩ := hz'
      exact (hg₁s l z hz (by linarith)).congr_of_eventuallyEq (hloc z hz l (by linarith))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hzero' z hz fun l hl ↦ not_lt.1 fun h ↦ hz' ⟨⟨l, hl⟩, h⟩)
  -- the `∂̄` of `u₀`
  have hdbar : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 4 →
      dbar u₀ z = dbar (fun w ↦ (χ l w : ℂ)) z * (v l * cexp (H l z - H l l)) ∧
      u₀ z = g₁ l z := by
    intro z hz l hl
    have hl2 : dd z l < δ' / 2 := by linarith
    have he := hloc z hz l hl2
    refine ⟨?_, he.eq_of_nhds⟩
    rw [dbar_congr he]
    exact dbar_radial_cutoff_mul (hXs.differentiable (by simp)) (hΛ.1 l.property) hz
      (hl2.trans_le (by linarith)) (hHd l) _ _
  have hdbar0 : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 8 → dbar u₀ z = 0 := by
    intro z hz l hl
    have hχe : (fun w ↦ (χ l w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [nhds_dd hz (hΛ.1 l.property) hl] with w hw
      rw [hχ1 l l.property w hw.1 hw.2.le, Complex.ofReal_one]
    rw [(hdbar z hz l (by linarith)).1, dbar_congr hχe, dbar_const, zero_mul]
  have hdbar_far : ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → dbar u₀ z = 0 := by
    intro z hz hfar
    rw [dbar_congr (hzero' z hz hfar), dbar_const]
  have hdχ : ∀ l ∈ Λ, ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖dbar (fun w ↦ (χ l w : ℂ)) z‖ ≤ MX :=
    fun l hl z hz ↦ norm_dbar_radial_cutoff_le (hXs.differentiable (by simp)) hMX (hΛ.1 hl) hz
  have hXχ : ∀ l z, |χ l z| ≤ 1 := fun l z ↦ by
    have h := smoothCutoff_mem_Icc s₁ s₂ (‖discInvolution l z‖ ^ 2)
    exact abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2⟩
  refine ⟨u₀, hu₀s, fun z hz hfar ↦ ⟨(hzero' z hz hfar).eq_of_nhds, hdbar_far z hz hfar⟩,
    fun z hz l hl ↦ ⟨?_, ?_⟩, hdbar0, fun l hl ↦ ?_⟩
  · rw [(hdbar z hz l hl).2]
    simp only [hg₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hXχ _ _)
  · rw [(hdbar z hz l hl).1, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdχ l l.property z hz) (norm_nonneg _)
  · have hll : dd l l < δ' / 4 := by
      rw [dd_self]
      positivity
    rw [(hdbar l (hΛ.1 hl) ⟨l, hl⟩ hll).2]
    simp only [hg₁]
    rw [hχ1 l hl l (hΛ.1 hl) (by rw [dd_self]; positivity), sub_self, Complex.exp_zero,
      Complex.ofReal_one, one_mul, mul_one]

end FRS.Disc
