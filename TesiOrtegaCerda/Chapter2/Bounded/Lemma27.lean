/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Defs
public import TesiOrtegaCerda.Chapter2.Bounded.DiscGreen
public import ZeroSetsBidisk.Calculus

/-!
# Lemma 2.7: a formula of Jensen type in the bidisc

## Implementation notes

* CORRECTION. In the proof of the thesis a factor `4` is missing in (78), `D_r × D_t` must be
  `D_t × D_t` in the next display, and the last inner integral is `∫_{max(|z₁|,|z₂|,r₀)}^1 dt/t`.
* SIMPLIFICATION. The proof differentiates `∫_{D_t × T_t} u` in `t`, after the change of variables
  `ζ = t σ e^{iθ}`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian
open scoped ENNReal Topology Real

namespace Tesi.Bounded

variable {u : ℂ × ℂ → ℝ} {r t : ℝ}

/-- The Laplacian of `u` in the second variable. -/
noncomputable def lap₂ (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z (0, 1) (0, 1) + fderiv ℝ (fderiv ℝ u) z (0, Complex.I) (0, Complex.I)

/-- The Laplacian of `u` in the first variable. -/
noncomputable def lap₁ (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ u) z (Complex.I, 0) (Complex.I, 0)

theorem leviCoeff_re {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) (j : Fin 2) :
    (leviCoeff u j j z).re = (fderiv ℝ (fderiv ℝ u) z (ZB.dir j) (ZB.dir j)
      + fderiv ℝ (fderiv ℝ u) z (Complex.I • ZB.dir j) (Complex.I • ZB.dir j)) / 4 := by
  have hc : ContDiffAt ℝ 2 (fun y ↦ (u y : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hu
  have h1 : fderiv ℝ (fun y ↦ (u y : ℂ))
      =ᶠ[𝓝 z] fun y ↦ Complex.ofRealCLM.comp (fderiv ℝ u y) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact (Complex.ofRealCLM.hasFDerivAt.comp y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h2 : ∀ a b, ZB.hess (fun y ↦ (u y : ℂ)) z a b
      = (fderiv ℝ (fderiv ℝ u) z a b : ℂ) := by
    intro a b
    have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h := (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp z
      hd.hasFDerivAt
    rw [ZB.hess, h1.fderiv_eq]
    exact congrArg (fun L ↦ L a b) h.fderiv
  unfold leviCoeff
  rw [ZB.dz_dzbar_eq hc, h2, h2, h2, h2]
  simp [Complex.div_ofNat_re]

theorem leviCoeff_re_snd {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    (leviCoeff u 1 1 z).re = lap₂ u z / 4 := by
  rw [leviCoeff_re hu, lap₂]
  simp [ZB.dir]

theorem leviCoeff_re_fst {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    (leviCoeff u 0 0 z).re = lap₁ u z / 4 := by
  rw [leviCoeff_re hu, lap₁]
  simp [ZB.dir]

/-- The Laplacian of a slice. -/
theorem laplacian_slice_snd {a w : ℂ} {s : Set (ℂ × ℂ)} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (h : (a, w) ∈ s) : Δ (fun w ↦ u (a, w)) w = lap₂ u (a, w) := by
  have hat : ContDiffAt ℝ 2 u (a, w) := hu.contDiffAt (hs.mem_nhds h)
  have hi : ∀ w : ℂ, HasFDerivAt (fun w : ℂ ↦ (a, w)) (ContinuousLinearMap.inr ℝ ℂ ℂ) w :=
    fun w ↦ hasFDerivAt_prodMk_right a w
  have h1 : fderiv ℝ (fun w ↦ u (a, w))
      =ᶠ[𝓝 w] fun w ↦ (fderiv ℝ u (a, w)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) := by
    have hev := (hi w).continuousAt.eventually (hat.eventually (by norm_num))
    filter_upwards [hev] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hi y)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (a, w) :=
    (hat.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℂ ℂ)).hasFDerivAt.comp w (hd.hasFDerivAt.comp w (hi w))
  have h3 : ∀ b c : ℂ, fderiv ℝ (fderiv ℝ (fun w ↦ u (a, w))) w b c
      = fderiv ℝ (fderiv ℝ u) (a, w) (0, b) (0, c) := by
    intro b c
    rw [h1.fderiv_eq]
    exact congrArg (fun L ↦ L b c) h2.fderiv
  rw [laplacian_eq_fderiv_fderiv, h3, h3, lap₂]

theorem continuousOn_lap₂ {s : Set (ℂ × ℂ)} (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s) :
    ContinuousOn (lap₂ u) s := by
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ u)) s :=
    (hu.fderiv_of_isOpen hs (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- The point `(a e^{iθ}, b e^{is})`. -/
noncomputable def torusPt (a b θ s : ℝ) : ℂ × ℂ := (circleMap 0 a θ, circleMap 0 b s)

theorem torusPt_mem_ball {a b R : ℝ} (ha : |a| < R) (hb : |b| < R) (θ s : ℝ) :
    torusPt a b θ s ∈ ball (0 : ℂ × ℂ) R := by
  rw [mem_ball_zero_iff, torusPt, Prod.norm_def]
  simpa using ⟨ha, hb⟩

theorem torusPt_mem_closedBall {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (θ s : ℝ) :
    torusPt a b θ s ∈ closedBall (0 : ℂ × ℂ) R := by
  rw [mem_closedBall_zero_iff, torusPt, Prod.norm_def]
  simpa using ⟨ha, hb⟩

theorem abs_mul_le_of_mem_Icc {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) : |t * σ| ≤ |t| := by
  rw [abs_mul, abs_of_nonneg hσ.1]
  exact mul_le_of_le_one_right (abs_nonneg t) hσ.2

/-- Polar coordinates in the disc, with the radius `t σ`. -/
theorem setIntegral_ball_eq_scaled {f : ℂ → ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (closedBall 0 t)) :
    ∫ z in ball (0 : ℂ) t, f z
      = ∫ σ in (0 : ℝ)..1, ∫ θ in (0)..(2 * π), t ^ 2 * σ * f (circleMap 0 (t * σ) θ) := by
  have hi : IntegrableOn f (ball (0 : ℂ) t) :=
    (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 ht hi]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun s : ℝ ↦ (2 * π * s) • Real.circleAverage f 0 s) t (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  rw [← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_const_mul]
  field_simp

/-- The integral of `u` over `D_t × T_t`. -/
noncomputable def halfCross (u : ℂ × ℂ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0)..(2 * π), ∫ ζ in ball (0 : ℂ) t, u (ζ, circleMap 0 t s)

private noncomputable def box : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 1 ×ˢ Icc 0 (2 * π)

private theorem isCompact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private theorem integral_box {g : ℝ × ℝ × ℝ → ℝ} (hg : ContinuousOn g box) :
    ∫ p in box, g p
      = ∫ s in (0)..(2 * π), ∫ σ in (0 : ℝ)..1, ∫ θ in (0)..(2 * π), g (s, σ, θ) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hi : IntegrableOn g box := hg.integrableOn_compact isCompact_box
  rw [box, Measure.volume_eq_prod, setIntegral_prod g hi, integral_Icc_eq_interval h2π]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le h2π] at hs
  have hs' : ContinuousOn (fun q : ℝ × ℝ ↦ g (s, q)) (Icc 0 1 ×ˢ Icc 0 (2 * π)) :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨hs, hq⟩
  rw [Measure.volume_eq_prod,
    setIntegral_prod _ (hs'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    integral_Icc_eq_interval zero_le_one]
  exact intervalIntegral.integral_congr fun σ _ ↦ integral_Icc_eq_interval h2π

private theorem halfCross_eq_box (hu : ContinuousOn u (closedBall 0 r)) (ht : 0 ≤ t) (htr : t ≤ r) :
    halfCross u t = ∫ p in box, t ^ 2 * p.2.1 * u (torusPt (t * p.2.1) t p.2.2 p.1) := by
  have htabs : |t| ≤ r := (abs_of_nonneg ht).le.trans htr
  have hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      t ^ 2 * p.2.1 * u (torusPt (t * p.2.1) t p.2.2 p.1)) box := by
    refine (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ t ^ 2 * p.2.1).continuousOn.mul ?_
    refine hu.comp (by unfold torusPt circleMap; fun_prop) fun p hp ↦ ?_
    exact torusPt_mem_closedBall ((abs_mul_le_of_mem_Icc hp.2.1 t).trans htabs) htabs _ _
  rw [integral_box hg, halfCross]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  refine setIntegral_ball_eq_scaled ht ?_
  refine hu.comp (by fun_prop) fun ζ hζ ↦ ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  rw [mem_closedBall_zero_iff] at hζ
  simpa using ⟨hζ.trans htr, htabs⟩

private noncomputable def dint (u : ℂ × ℂ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * t * p.2.1 * u (torusPt (t * p.2.1) t p.2.2 p.1)
    + t ^ 2 * p.2.1 * (p.2.1 * fderiv ℝ u (torusPt (t * p.2.1) t p.2.2 p.1)
        (circleMap 0 1 p.2.2, 0)
      + fderiv ℝ u (torusPt (t * p.2.1) t p.2.2 p.1) (0, circleMap 0 1 p.1))

private theorem hasDerivAt_radial (hu : ContDiffOn ℝ 2 u (ball 0 r)) (ht : |t| < r)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (θ s : ℝ) :
    HasDerivAt (fun t ↦ u (torusPt (t * σ) t θ s))
      (σ * fderiv ℝ u (torusPt (t * σ) t θ s) (circleMap 0 1 θ, 0)
        + fderiv ℝ u (torusPt (t * σ) t θ s) (0, circleMap 0 1 s)) t := by
  have hm := torusPt_mem_ball ((abs_mul_le_of_mem_Icc hσ t).trans_lt ht) ht θ s
  have hd : DifferentiableAt ℝ u (torusPt (t * σ) t θ s) :=
    (hu.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hm)
  have h1 : HasDerivAt (fun t : ℝ ↦ circleMap 0 (t * σ) θ) (σ • circleMap 0 1 θ) t := by
    have h := (hasDerivAt_circleMap_radius θ (t * σ)).scomp t ((hasDerivAt_id t).mul_const σ)
    rw [one_mul] at h
    exact h
  have h := hd.hasFDerivAt.comp_hasDerivAt t (h1.prodMk (hasDerivAt_circleMap_radius s t))
  refine h.congr_deriv ?_
  have e : ((σ • circleMap 0 1 θ, circleMap 0 1 s) : ℂ × ℂ)
      = σ • (circleMap 0 1 θ, (0 : ℂ)) + (0, circleMap 0 1 s) := by
    ext1 <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]

private theorem continuousOn_fderiv_torusPt (hu : ContDiffOn ℝ 2 u (ball 0 r)) {a b : ℝ}
    (ha : -r < a) (hb : b < r) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ u (torusPt (p.1 * p.2.2.1) p.1 p.2.2.2 p.2.1))
        (Icc a b ×ˢ box) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ u (torusPt (p.1 * p.2.2.1) p.1 p.2.2.2 p.2.1))
        (Icc a b ×ˢ box) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ torusPt (p.1 * p.2.2.1) p.1 p.2.2.2 p.2.1 := by
    unfold torusPt circleMap; fun_prop
  have hm : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ ↦ torusPt (p.1 * p.2.2.1) p.1 p.2.2.2 p.2.1)
      (Icc a b ×ˢ box) (ball 0 r) := by
    intro p hp
    have h1 : |p.1| < r := abs_lt.2 ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩
    exact torusPt_mem_ball ((abs_mul_le_of_mem_Icc hp.2.2.1 _).trans_lt h1) h1 _ _
  exact ⟨(hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp hc.continuousOn hm,
    hu.continuousOn.comp hc.continuousOn hm⟩

private theorem hasDerivAt_box (hu : ContDiffOn ℝ 2 u (ball 0 r)) (ht : |t| < r) :
    HasDerivAt (fun t ↦ ∫ p in box, t ^ 2 * p.2.1 * u (torusPt (t * p.2.1) t p.2.2 p.1))
      (∫ p in box, dint u t p) t ∧ ContinuousOn (dint u t) box := by
  obtain ⟨c, htc, hcr⟩ := exists_between ht
  have hc : -r < -c := by linarith
  obtain ⟨hD, hU⟩ := continuousOn_fderiv_torusPt hu hc hcr
  have he : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ((circleMap 0 1 p.2.2.2, 0) : ℂ × ℂ))
      (Icc (-c) c ×ˢ box) := by
    exact (by unfold circleMap; fun_prop : Continuous _).continuousOn
  have he' : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ((0, circleMap 0 1 p.2.1) : ℂ × ℂ))
      (Icc (-c) c ×ˢ box) := by
    exact (by unfold circleMap; fun_prop : Continuous _).continuousOn
  have hF' : ContinuousOn (Function.uncurry (dint u)) (Icc (-c) c ×ˢ box) := by
    refine ContinuousOn.add ?_ ?_
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
        2 * p.1 * p.2.2.1).continuousOn.mul hU
    · refine (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
        p.1 ^ 2 * p.2.2.1).continuousOn.mul (ContinuousOn.add ?_ (hD.clm_apply he'))
      exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
        p.2.2.1).continuousOn.mul (hD.clm_apply he)
  have htm : t ∈ Ioo (-c) c := abs_lt.1 htc
  refine ⟨hasDerivAt_integral_compact (F' := dint u) isCompact_box htm ?_ hF' ?_,
    hF'.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦
      ⟨Ioo_subset_Icc_self htm, hp⟩⟩
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
      p.1 ^ 2 * p.2.2.1).continuousOn.mul hU
  intro p hp s hs
  have hsr : |s| < r := (abs_lt.2 hs).trans hcr
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * p.2.1) (2 * s * p.2.1) s := by
    simpa using (hasDerivAt_pow 2 s).mul_const p.2.1
  exact h1.mul (hasDerivAt_radial hu hsr hp.2.1 p.2.2 p.1)

/-- The integration by parts in the radius. -/
private theorem integral_radius (hu : ContDiffOn ℝ 2 u (ball 0 r)) (ht : |t| < r) (θ s : ℝ) :
    ∫ σ in (0 : ℝ)..1, (2 * t * σ * u (torusPt (t * σ) t θ s)
        + t ^ 2 * σ * σ * fderiv ℝ u (torusPt (t * σ) t θ s) (circleMap 0 1 θ, 0))
      = t * u (torusPt t t θ s) := by
  have hI : ∀ σ ∈ uIcc (0 : ℝ) 1, |t * σ| < r := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    exact (abs_mul_le_of_mem_Icc hσ t).trans_lt ht
  have hm : ∀ σ ∈ uIcc (0 : ℝ) 1, torusPt (t * σ) t θ s ∈ ball (0 : ℂ × ℂ) r :=
    fun σ hσ ↦ torusPt_mem_ball (hI σ hσ) ht _ _
  have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun σ ↦ t * σ ^ 2 * u (torusPt (t * σ) t θ s))
      (2 * t * σ * u (torusPt (t * σ) t θ s)
        + t ^ 2 * σ * σ * fderiv ℝ u (torusPt (t * σ) t θ s) (circleMap 0 1 θ, 0)) σ := by
    intro σ hσ
    have hd : DifferentiableAt ℝ u (torusPt (t * σ) t θ s) :=
      (hu.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hm σ hσ))
    have h1 : HasDerivAt (fun σ : ℝ ↦ circleMap 0 (t * σ) θ) (t • circleMap 0 1 θ) σ := by
      have h := (hasDerivAt_circleMap_radius θ (t * σ)).scomp σ ((hasDerivAt_id σ).const_mul t)
      rw [mul_one] at h
      exact h
    have h2 := hd.hasFDerivAt.comp_hasDerivAt σ
      (h1.prodMk (hasDerivAt_const σ (circleMap 0 t s)))
    have e : ((t • circleMap 0 1 θ, 0) : ℂ × ℂ) = t • (circleMap 0 1 θ, (0 : ℂ)) := by
      ext1 <;> simp
    rw [e, map_smul, smul_eq_mul] at h2
    refine (((hasDerivAt_pow 2 σ).const_mul t).mul h2).congr_deriv ?_
    simp only [Function.comp_apply, torusPt, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hc : Continuous fun σ : ℝ ↦ torusPt (t * σ) t θ s := by
    unfold torusPt circleMap; fun_prop
  have hint : IntervalIntegrable (fun σ ↦ 2 * t * σ * u (torusPt (t * σ) t θ s)
      + t ^ 2 * σ * σ * fderiv ℝ u (torusPt (t * σ) t θ s) (circleMap 0 1 θ, 0)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.add ?_ ?_)
    · exact (by fun_prop : Continuous fun σ : ℝ ↦ 2 * t * σ).continuousOn.mul
        (hu.continuousOn.comp hc.continuousOn hm)
    · exact (by fun_prop : Continuous fun σ : ℝ ↦ t ^ 2 * σ * σ).continuousOn.mul
        (((hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp hc.continuousOn
          hm).clm_apply continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private theorem integral_slice_radius (hu : ContDiffOn ℝ 2 u (ball 0 r)) (ht0 : 0 < t)
    (htr : t < r) (s : ℝ) :
    ∫ σ in (0 : ℝ)..1, ∫ θ in (0)..(2 * π), dint u t (s, σ, θ)
      = (∫ θ in (0)..(2 * π), t * u (torusPt t t θ s))
        + ∫ ζ in ball (0 : ℂ) t, fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s) := by
  have ht : |t| < r := by rwa [abs_of_pos ht0]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hD : ContinuousOn (fderiv ℝ u) (ball 0 r) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hc : Continuous fun q : ℝ × ℝ ↦ torusPt (t * q.1) t q.2 s := by
    unfold torusPt circleMap; fun_prop
  have hm : MapsTo (fun q : ℝ × ℝ ↦ torusPt (t * q.1) t q.2 s) (Icc 0 1 ×ˢ Icc 0 (2 * π))
      (ball 0 r) := fun q hq ↦
    torusPt_mem_ball ((abs_mul_le_of_mem_Icc hq.1 t).trans_lt ht) ht _ _
  set A : ℝ → ℝ → ℝ := fun σ θ ↦ 2 * t * σ * u (torusPt (t * σ) t θ s)
    + t ^ 2 * σ * σ * fderiv ℝ u (torusPt (t * σ) t θ s) (circleMap 0 1 θ, 0) with hA
  set B : ℝ → ℝ → ℝ := fun σ θ ↦
    t ^ 2 * σ * fderiv ℝ u (torusPt (t * σ) t θ s) (0, circleMap 0 1 s) with hB
  have hAc : ContinuousOn (Function.uncurry A) (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
    refine ContinuousOn.add ?_ ?_
    · exact (by fun_prop : Continuous fun q : ℝ × ℝ ↦ 2 * t * q.1).continuousOn.mul
        (hu.continuousOn.comp hc.continuousOn hm)
    · refine (by fun_prop : Continuous fun q : ℝ × ℝ ↦ t ^ 2 * q.1 * q.1).continuousOn.mul
        ((hD.comp hc.continuousOn hm).clm_apply ?_)
      exact (by unfold circleMap; fun_prop : Continuous fun q : ℝ × ℝ ↦
        ((circleMap 0 1 q.2, 0) : ℂ × ℂ)).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) (Icc 0 1 ×ˢ Icc 0 (2 * π)) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ t ^ 2 * q.1).continuousOn.mul
      ((hD.comp hc.continuousOn hm).clm_apply continuousOn_const)
  have hint : ∀ {F : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 (2 * π)) →
      IntervalIntegrable (fun σ ↦ ∫ θ in (0)..(2 * π), F σ θ) volume 0 1 ∧
        ∀ σ ∈ uIcc (0 : ℝ) 1, IntervalIntegrable (F σ) volume 0 (2 * π) := by
    intro F hF
    constructor
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      simp only [← integral_Icc_eq_interval h2π]
      exact continuousOn_integral_compact isCompact_Icc isCompact_Icc hF
    · intro σ hσ
      rw [uIcc_of_le zero_le_one] at hσ
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h2π]
      exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hσ, hθ⟩
  have e : ∫ σ in (0 : ℝ)..1, ∫ θ in (0)..(2 * π), dint u t (s, σ, θ)
      = (∫ σ in (0 : ℝ)..1, ∫ θ in (0)..(2 * π), A σ θ)
        + ∫ σ in (0 : ℝ)..1, ∫ θ in (0)..(2 * π), B σ θ := by
    rw [← intervalIntegral.integral_add (hint hAc).1 (hint hBc).1]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [← intervalIntegral.integral_add ((hint hAc).2 σ hσ) ((hint hBc).2 σ hσ)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [dint, hA, hB]
    ring
  rw [e]
  congr 1
  · rw [intervalIntegral_swap_of_continuousOn zero_le_one h2π hAc]
    exact intervalIntegral.integral_congr fun θ _ ↦ integral_radius hu ht θ s
  · refine (setIntegral_ball_eq_scaled (f := fun ζ ↦
      fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s)) ht0.le ?_).symm
    refine (hD.comp (by fun_prop : Continuous fun ζ : ℂ ↦ (ζ, circleMap 0 t s)).continuousOn
      fun ζ hζ ↦ ?_).clm_apply continuousOn_const
    rw [mem_closedBall_zero_iff] at hζ
    rw [mem_ball_zero_iff, Prod.norm_def]
    simpa using ⟨hζ.trans_lt htr, ht⟩

/-- The integral of the radial derivatives over `D_t × T_t`, by Gauss' formula. -/
private theorem integral_normal (hu : ContDiffOn ℝ 2 u (ball 0 r)) (ht0 : 0 < t) (htr : t < r) :
    ∫ s in (0)..(2 * π), ∫ ζ in ball (0 : ℂ) t,
        fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s)
      = (∫ z in ball (0 : ℂ × ℂ) t, lap₂ u z) / t := by
  have ht : |t| < r := by rwa [abs_of_pos ht0]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hD : ContinuousOn (fderiv ℝ u) (ball 0 r) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hmem : ∀ ζ w : ℂ, ‖ζ‖ < r → ‖w‖ < r → (ζ, w) ∈ ball (0 : ℂ × ℂ) r := fun ζ w h1 h2 ↦ by
    rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt h1 h2
  have hsw : ∫ s in (0)..(2 * π), ∫ ζ in ball (0 : ℂ) t,
        fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s)
      = ∫ ζ in ball (0 : ℂ) t, ∫ s in (0)..(2 * π),
        fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s) := by
    simp only [intervalIntegral.integral_of_le h2π]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict]
    have h : ContinuousOn (fun p : ℝ × ℂ ↦
        fderiv ℝ u (p.2, circleMap 0 t p.1) (0, circleMap 0 1 p.1))
        (Icc 0 (2 * π) ×ˢ closedBall 0 t) := by
      refine (hD.comp (by unfold circleMap; fun_prop : Continuous fun p : ℝ × ℂ ↦
        (p.2, circleMap 0 t p.1)).continuousOn fun p hp ↦ ?_).clm_apply
        (by unfold circleMap; fun_prop : Continuous fun p : ℝ × ℂ ↦
          ((0, circleMap 0 1 p.1) : ℂ × ℂ)).continuousOn
      have h1 := mem_closedBall_zero_iff.1 hp.2
      exact hmem _ _ (h1.trans_lt htr) (by simpa using ht)
    exact (h.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have hg : ∀ ζ ∈ ball (0 : ℂ) t, ∫ s in (0)..(2 * π),
      fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s)
        = (∫ w in ball (0 : ℂ) t, lap₂ u (ζ, w)) / t := by
    intro ζ hζ
    have hζr : ‖ζ‖ < r := (mem_ball_zero_iff.1 hζ).trans htr
    have hv : ContDiffOn ℝ 2 (fun w ↦ u (ζ, w)) (ball 0 r) :=
      hu.comp (contDiff_prodMk_right ζ).contDiffOn fun w hw ↦
        hmem _ _ hζr (mem_ball_zero_iff.1 hw)
    have h := gauss_disc hv ht0.le htr
    have e1 : ∫ w in ball (0 : ℂ) t, Δ (fun w ↦ u (ζ, w)) w
        = ∫ w in ball (0 : ℂ) t, lap₂ u (ζ, w) :=
      setIntegral_congr_fun measurableSet_ball fun w hw ↦
        laplacian_slice_snd isOpen_ball hu (hmem _ _ hζr ((mem_ball_zero_iff.1 hw).trans htr))
    rw [e1] at h
    rw [← h, mul_div_cancel_left₀ _ ht0.ne']
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hd : DifferentiableAt ℝ u (ζ, circleMap 0 t s) :=
      (hu.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hmem _ _ hζr (by simpa using ht)))
    have h2 := (hd.hasFDerivAt.comp (circleMap 0 t s)
      (hasFDerivAt_prodMk_right ζ (circleMap 0 t s))).fderiv
    exact (congrArg (fun L ↦ L (circleMap 0 1 s)) h2).symm
  rw [hsw, setIntegral_congr_fun measurableSet_ball hg, integral_div]
  have hi : IntegrableOn (lap₂ u) (ball (0 : ℂ) t ×ˢ ball (0 : ℂ) t) := by
    rw [ball_prod_same]
    exact (((continuousOn_lap₂ isOpen_ball hu).mono
      (closedBall_subset_ball htr)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [show (0 : ℂ × ℂ) = (0, 0) from rfl, ← ball_prod_same, Measure.volume_eq_prod,
    setIntegral_prod]
  rwa [← Measure.volume_eq_prod]

theorem hasDerivAt_halfCross (hu : ContDiffOn ℝ 2 u (ball 0 r))
    (huc : ContinuousOn u (closedBall 0 r)) (ht0 : 0 < t) (htr : t < r) :
    HasDerivAt (halfCross u) (t * (∫ s in (0)..(2 * π), ∫ θ in (0)..(2 * π), u (torusPt t t θ s))
      + (∫ z in ball (0 : ℂ × ℂ) t, lap₂ u z) / t) t := by
  have ht : |t| < r := by rwa [abs_of_pos ht0]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨h1, h2⟩ := hasDerivAt_box hu ht
  have heq : halfCross u
      =ᶠ[𝓝 t] fun t ↦ ∫ p in box, t ^ 2 * p.2.1 * u (torusPt (t * p.2.1) t p.2.2 p.1) := by
    filter_upwards [Ioo_mem_nhds ht0 htr] with x hx
    exact halfCross_eq_box huc hx.1.le hx.2.le
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [integral_box h2, ← integral_normal hu ht0 htr, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr fun s _ ↦ integral_slice_radius hu ht0 htr s]
  have hD : ContinuousOn (fderiv ℝ u) (ball 0 r) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  simp only [intervalIntegral.integral_const_mul]
  have i1 : IntervalIntegrable (fun s ↦ t * ∫ θ in (0)..(2 * π), u (torusPt t t θ s))
      volume 0 (2 * π) := by
    refine (Continuous.const_mul ?_ t).intervalIntegrable _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    exact hu.continuousOn.comp_continuous (f := fun p : ℝ × ℝ ↦ torusPt t t p.2 p.1)
      (by unfold torusPt circleMap; fun_prop) fun p ↦ torusPt_mem_ball ht ht _ _
  have i2 : IntervalIntegrable (fun s ↦ ∫ ζ in ball (0 : ℂ) t,
      fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s)) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    have h : ContinuousOn (fun s ↦ ∫ ζ in closedBall (0 : ℂ) t,
        fderiv ℝ u (ζ, circleMap 0 t s) (0, circleMap 0 1 s)) (Icc 0 (2 * π)) := by
      refine continuousOn_integral_compact (isCompact_closedBall _ _) isCompact_Icc ?_
      refine (hD.comp (by unfold circleMap; fun_prop : Continuous fun p : ℝ × ℂ ↦
        (p.2, circleMap 0 t p.1)).continuousOn fun p hp ↦ ?_).clm_apply
        (by unfold circleMap; fun_prop : Continuous fun p : ℝ × ℂ ↦
          ((0, circleMap 0 1 p.1) : ℂ × ℂ)).continuousOn
      have h1 := mem_closedBall_zero_iff.1 hp.2
      rw [mem_ball_zero_iff, Prod.norm_def]
      simpa using ⟨h1.trans_lt htr, ht⟩
    rw [uIcc_of_le h2π]
    have hae : closedBall (0 : ℂ) t =ᵐ[volume] ball 0 t := by
      rw [← ball_union_sphere]
      exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (Measure.addHaar_sphere _ _ _))
    simpa only [Measure.restrict_congr_set hae] using h
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]

theorem lap₂_comp_swap {s : Set (ℂ × ℂ)} (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s)
    {z : ℂ × ℂ} (hz : z.swap ∈ s) : lap₂ (u ∘ Prod.swap) z = lap₁ u z.swap := by
  set e := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hat : ContDiffAt ℝ 2 u (e z) := hu.contDiffAt (hs.mem_nhds hz)
  have h1 : fderiv ℝ (u ∘ Prod.swap)
      =ᶠ[𝓝 z] fun y ↦ (fderiv ℝ u (e y)).comp (e : ℂ × ℂ →L[ℝ] ℂ × ℂ) := by
    have hev := e.continuous.continuousAt.eventually (hat.eventually (by norm_num))
    filter_upwards [hev] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y e.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (e z) :=
    (hat.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) ℝ).flip
    (e : ℂ × ℂ →L[ℝ] ℂ × ℂ)).hasFDerivAt.comp z (hd.hasFDerivAt.comp z e.hasFDerivAt)
  have h3 : ∀ a b : ℂ × ℂ, fderiv ℝ (fderiv ℝ (u ∘ Prod.swap)) z a b
      = fderiv ℝ (fderiv ℝ u) z.swap a.swap b.swap := by
    intro a b
    rw [h1.fderiv_eq]
    exact congrArg (fun L ↦ L a b) h2.fderiv
  rw [lap₂, lap₁, h3, h3]
  rfl

private theorem swap_mem_ball {z : ℂ × ℂ} {r : ℝ} (hz : z ∈ ball (0 : ℂ × ℂ) r) :
    z.swap ∈ ball (0 : ℂ × ℂ) r := by
  simpa [mem_ball_zero_iff, Prod.norm_def, max_comm] using hz

private theorem swap_mem_closedBall {z : ℂ × ℂ} {r : ℝ} (hz : z ∈ closedBall (0 : ℂ × ℂ) r) :
    z.swap ∈ closedBall (0 : ℂ × ℂ) r := by
  simpa [mem_closedBall_zero_iff, Prod.norm_def, max_comm] using hz

private theorem setIntegral_ball_swap (f : ℂ × ℂ → ℝ) (t : ℝ) :
    ∫ z in ball (0 : ℂ × ℂ) t, f z.swap = ∫ z in ball (0 : ℂ × ℂ) t, f z := by
  rw [show (0 : ℂ × ℂ) = (0, 0) from rfl, ← ball_prod_same, Measure.volume_eq_prod]
  exact setIntegral_prod_swap _ _ f

theorem hasDerivAt_crossIntegral (hu : ContDiffOn ℝ 2 u (ball 0 r))
    (huc : ContinuousOn u (closedBall 0 r)) (ht0 : 0 < t) (htr : t < r) :
    HasDerivAt (crossIntegral u) (2 * t * torusIntegral u t
      + (∫ z in ball (0 : ℂ × ℂ) t, (lap₁ u z + lap₂ u z)) / t) t := by
  have ht : |t| < r := by rwa [abs_of_pos ht0]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hsw : ContDiffOn ℝ 2 (u ∘ Prod.swap) (ball 0 r) :=
    hu.comp (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contDiffOn fun z hz ↦
      swap_mem_ball hz
  have hswc : ContinuousOn (u ∘ Prod.swap) (closedBall 0 r) :=
    huc.comp continuous_swap.continuousOn fun z hz ↦ swap_mem_closedBall hz
  have hsum := (hasDerivAt_halfCross hu huc ht0 htr).add (hasDerivAt_halfCross hsw hswc ht0 htr)
  have e : crossIntegral u = halfCross u + halfCross (u ∘ Prod.swap) := rfl
  rw [e]
  refine hsum.congr_deriv ?_
  have hT : ∫ s in (0)..(2 * π), ∫ θ in (0)..(2 * π), u (torusPt t t θ s)
      = torusIntegral u t := by
    refine intervalIntegral_swap_of_continuousOn (g := fun s θ ↦ u (torusPt t t θ s))
      h2π h2π ?_
    exact (hu.continuousOn.comp_continuous (f := fun p : ℝ × ℝ ↦ torusPt t t p.2 p.1)
      (by unfold torusPt circleMap; fun_prop)
      fun p ↦ torusPt_mem_ball ht ht _ _).continuousOn
  have hT' : ∫ s in (0)..(2 * π), ∫ θ in (0)..(2 * π), (u ∘ Prod.swap) (torusPt t t θ s)
      = torusIntegral u t := rfl
  have hL : ∫ z in ball (0 : ℂ × ℂ) t, lap₂ (u ∘ Prod.swap) z
      = ∫ z in ball (0 : ℂ × ℂ) t, lap₁ u z := by
    rw [← setIntegral_ball_swap (lap₁ u)]
    exact setIntegral_congr_fun measurableSet_ball fun z hz ↦
      lap₂_comp_swap isOpen_ball hu (swap_mem_ball (ball_subset_ball htr.le hz))
  have hint : ∀ {f : ℂ × ℂ → ℝ}, ContinuousOn f (ball 0 r) → IntegrableOn f (ball 0 t) :=
    fun hf ↦ ((hf.mono (closedBall_subset_ball htr)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h1 : ContinuousOn (lap₁ u) (ball 0 r) := by
    have h : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (ball 0 r) :=
      (hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl
    exact ((h.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((h.clm_apply continuousOn_const).clm_apply continuousOn_const)
  rw [hT, hT', hL, integral_add (hint h1) (hint (continuousOn_lap₂ isOpen_ball hu))]
  ring

private theorem continuousOn_crossIntegral (hu : ContinuousOn u (closedBall 0 r)) :
    ContinuousOn (crossIntegral u) (Icc 0 r) := by
  have half : ∀ {v : ℂ × ℂ → ℝ}, ContinuousOn v (closedBall 0 r) →
      ContinuousOn (halfCross v) (Icc 0 r) := by
    intro v hv
    have h : ContinuousOn
        (fun t ↦ ∫ p in box, t ^ 2 * p.2.1 * v (torusPt (t * p.2.1) t p.2.2 p.1)) (Icc 0 r) := by
      refine continuousOn_integral_compact isCompact_box isCompact_Icc ?_
      refine (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
        p.1 ^ 2 * p.2.2.1).continuousOn.mul (hv.comp
          (by unfold torusPt circleMap; fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
            torusPt (p.1 * p.2.2.1) p.1 p.2.2.2 p.2.1).continuousOn fun p hp ↦ ?_)
      have h1 : |p.1| ≤ r := (abs_of_nonneg hp.1.1).le.trans hp.1.2
      exact torusPt_mem_closedBall ((abs_mul_le_of_mem_Icc hp.2.2.1 _).trans h1) h1 _ _
    exact h.congr fun t ht ↦ halfCross_eq_box hv ht.1 ht.2
  exact (half hu).add (half (v := u ∘ Prod.swap)
    (hu.comp continuous_swap.continuousOn fun z hz ↦ swap_mem_closedBall hz))

private theorem continuousOn_torusIntegral (hu : ContinuousOn u (closedBall 0 r)) :
    ContinuousOn (torusIntegral u) (Icc 0 r) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have h : ContinuousOn (fun t ↦ ∫ p in Icc 0 (2 * π) ×ˢ Icc 0 (2 * π),
      u (torusPt t t p.1 p.2)) (Icc 0 r) := by
    refine continuousOn_integral_compact (isCompact_Icc.prod isCompact_Icc) isCompact_Icc ?_
    refine hu.comp (by unfold torusPt circleMap; fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦
      torusPt p.1 p.1 p.2.1 p.2.2).continuousOn fun p hp ↦ ?_
    have h1 : |p.1| ≤ r := (abs_of_nonneg hp.1.1).le.trans hp.1.2
    exact torusPt_mem_closedBall h1 h1 _ _
  refine h.congr fun t ht ↦ ?_
  have h1 : |t| ≤ r := (abs_of_nonneg ht.1).le.trans ht.2
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ u (torusPt t t p.1 p.2))
      (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) :=
    hu.comp (by unfold torusPt circleMap; fun_prop : Continuous fun p : ℝ × ℝ ↦
      torusPt t t p.1 p.2).continuousOn fun p _ ↦ torusPt_mem_closedBall h1 h1 _ _
  change torusIntegral u t
    = ∫ p in Icc 0 (2 * π) ×ˢ Icc 0 (2 * π), u (torusPt t t p.1 p.2)
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)), integral_Icc_eq_interval h2π]
  exact intervalIntegral.integral_congr fun x _ ↦ (integral_Icc_eq_interval h2π).symm

/-- The second derivative of a function of class `C²` up to the boundary is bounded inside. -/
private theorem exists_bound_lap (hr : 0 < r) (hu : ContDiffOn ℝ 2 u (closedBall 0 r)) :
    ∃ C, ∀ z ∈ ball (0 : ℂ × ℂ) r, ‖lap₁ u z + lap₂ u z‖ ≤ C := by
  have hud : UniqueDiffOn ℝ (closedBall (0 : ℂ × ℂ) r) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self hr)⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ × ℂ) r).exists_bound_of_continuousOn
    (hu.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hud)
  have hb : ∀ z ∈ ball (0 : ℂ × ℂ) r, ∀ a b : ℂ × ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ u) z a b‖ ≤ C := by
    intro z hz a b ha hb
    have hn : closedBall (0 : ℂ × ℂ) r ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have e : iteratedFDerivWithin ℝ 2 u (closedBall 0 r) z = iteratedFDeriv ℝ 2 u z :=
      iteratedFDerivWithin_eq_iteratedFDeriv hud (hu.contDiffAt hn)
        (ball_subset_closedBall hz)
    have h := (iteratedFDeriv ℝ 2 u z).le_opNorm ![a, b]
    rw [iteratedFDeriv_two_apply] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ha, hb, mul_one] at h
    exact h.trans (e ▸ hC z (ball_subset_closedBall hz))
  refine ⟨C + C + (C + C), fun z hz ↦ ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  all_goals exact hb z hz _ _ (by simp [Prod.norm_def]) (by simp [Prod.norm_def])

private theorem intervalIntegrable_deriv_part {r₀ : ℝ} (h0 : 0 ≤ r₀) (hr : r₀ < r)
    (hu : ContDiffOn ℝ 2 u (closedBall 0 r)) :
    IntervalIntegrable (fun t ↦ 2 * t * torusIntegral u t
      + (∫ z in ball (0 : ℂ × ℂ) t, (lap₁ u z + lap₂ u z)) / t) volume r₀ r := by
  have hr0 : 0 < r := h0.trans_lt hr
  have huo : ContDiffOn ℝ 2 u (ball 0 r) := hu.mono ball_subset_closedBall
  obtain ⟨C, hC⟩ := exists_bound_lap hr0 hu
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_torusIntegral hu.continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self hr0))
  set V := volume.real (ball (0 : ℂ × ℂ) r) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hvol : ∀ t ∈ Ioo r₀ r, volume.real (ball (0 : ℂ × ℂ) t) ≤ (t / r) ^ 2 * V := by
    intro t ht
    have ht0 : 0 < t := h0.trans_lt ht.1
    have hq : 0 ≤ t / r := by positivity
    have hq1 : t / r ≤ 1 := (div_le_one hr0).2 ht.2.le
    have hball : ∀ x : ℝ, 0 < x → volume.real (ball (0 : ℂ × ℂ) x) = (π * x ^ 2) ^ 2 := by
      intro x hx
      rw [show (0 : ℂ × ℂ) = (0, 0) from rfl, ← ball_prod_same, Measure.volume_eq_prod,
        measureReal_prod_prod, measureReal_def, Complex.volume_ball]
      simp [ENNReal.toReal_ofReal hx.le]
      ring
    rw [hV, hball t ht0, hball r hr0,
      show (π * t ^ 2) ^ 2 = (t / r) ^ 4 * (π * r ^ 2) ^ 2 by field_simp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 (by norm_num)) (by positivity)
  have hbound : ∀ t ∈ Ioo r₀ r, ‖deriv (crossIntegral u) t‖ ≤ 2 * r * D + C * V / r := by
    intro t ht
    have ht0 : 0 < t := h0.trans_lt ht.1
    rw [(hasDerivAt_crossIntegral huo hu.continuousOn ht0 ht.2).deriv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t)]
      exact mul_le_mul (by linarith [ht.2]) (hD t ⟨ht0.le, ht.2.le⟩) (norm_nonneg _)
        (by positivity)
    · have h := norm_setIntegral_le_of_norm_le_const (s := ball (0 : ℂ × ℂ) t)
        (f := fun z ↦ lap₁ u z + lap₂ u z) (μ := volume) (C := C) measure_ball_lt_top
        fun z hz ↦ hC z (ball_subset_ball ht.2.le hz)
      rw [norm_div, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
      refine h.trans ((mul_le_mul_of_nonneg_left (hvol t ht) hC0).trans ?_)
      have hq1 : t / r ≤ 1 := (div_le_one hr0).2 ht.2.le
      have e : C * V / r * t = C * ((t / r) * V) := by ring
      rw [e, pow_two, mul_assoc (t / r)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (mul_nonneg (by positivity) hV0) hq1) hC0
  have hae : ∀ᵐ t ∂volume.restrict (Ioc r₀ r), t ∈ Ioo r₀ r := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hi : IntervalIntegrable (deriv (crossIntegral u)) volume r₀ r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact IntegrableOn.of_bound measure_Ioc_lt_top
      (aestronglyMeasurable_deriv _ _) (2 * r * D + C * V / r) (hae.mono hbound)
  refine hi.congr_ae ?_
  rw [uIoc_of_le hr.le]
  filter_upwards [hae] with t ht
  exact (hasDerivAt_crossIntegral huo hu.continuousOn (h0.trans_lt ht.1) ht.2).deriv

/-- **Lemma 2.7** (a formula of Jensen type in the bidisc). -/
theorem lemma2_7 {u : ℂ × ℂ → ℝ} {r₀ r : ℝ} (hu : ContDiffOn ℝ 2 u (closedBall 0 r))
    (h0 : 0 ≤ r₀) (hr : r₀ ≤ r) :
    crossIntegral u r = 2 * (∫ t in r₀..r, t * torusIntegral u t) + crossIntegral u r₀ +
      4 * ∫ t in r₀..r, (∫ z in ball (0 : ℂ × ℂ) t,
        ((leviCoeff u 0 0 z).re + (leviCoeff u 1 1 z).re)) / t := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  have huo : ContDiffOn ℝ 2 u (ball 0 r) := hu.mono ball_subset_closedBall
  have hi := intervalIntegrable_deriv_part h0 hlt hu
  have hT : IntervalIntegrable (fun t ↦ 2 * t * torusIntegral u t) volume r₀ r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr]
    exact (continuous_const.mul continuous_id).continuousOn.mul
      ((continuousOn_torusIntegral hu.continuousOn).mono (Icc_subset_Icc_left h0))
  have hL : IntervalIntegrable
      (fun t ↦ (∫ z in ball (0 : ℂ × ℂ) t, (lap₁ u z + lap₂ u z)) / t) volume r₀ r :=
    (hi.sub hT).congr fun t _ ↦ by simp only [add_sub_cancel_left]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
    ((continuousOn_crossIntegral hu.continuousOn).mono (Icc_subset_Icc_left h0))
    (fun t ht ↦ hasDerivAt_crossIntegral huo hu.continuousOn (h0.trans_lt ht.1) ht.2) hi
  rw [intervalIntegral.integral_add hT hL] at h
  have e1 : ∫ t in r₀..r, 2 * t * torusIntegral u t = 2 * ∫ t in r₀..r, t * torusIntegral u t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ mul_assoc _ _ _
  have e2 : ∫ t in r₀..r, (∫ z in ball (0 : ℂ × ℂ) t, (lap₁ u z + lap₂ u z)) / t
      = 4 * ∫ t in r₀..r, (∫ z in ball (0 : ℂ × ℂ) t,
        ((leviCoeff u 0 0 z).re + (leviCoeff u 1 1 z).re)) / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr] at ht
    have e : ∫ z in ball (0 : ℂ × ℂ) t, ((leviCoeff u 0 0 z).re + (leviCoeff u 1 1 z).re)
        = (∫ z in ball (0 : ℂ × ℂ) t, (lap₁ u z + lap₂ u z)) / 4 := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      have hz' : ContDiffAt ℝ 2 u z :=
        huo.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball ht.2 hz))
      simp only [leviCoeff_re_fst hz', leviCoeff_re_snd hz']
      ring
    simp only [e]
    ring
  rw [e1, e2] at h
  linear_combination -h

end Tesi.Bounded
