/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TauCeti.Analysis.Fourier.RieszTransform.Basic

/-!
# Proposition 9.5: second derivatives are controlled by the Laplacian in `L^p`

For smooth functions with compact support, `∂_v ∂_w u = -R_v R_w Δu`, and the Riesz transforms are
bounded in `L^p` (Tau Ceti). A `C²` function with compact support is mollified.
-/

open MeasureTheory Metric Set Module InnerProductSpace Filter Topology
open scoped ENNReal NNReal Laplacian LineDeriv SchwartzMap Convolution

noncomputable section

namespace Tesi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A directional derivative of a mollification is the mollification of the derivative. -/
private lemma fderiv_mollify (η : ContDiffBump (0 : E)) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (w : E) :
    (fun x ↦ fderiv ℝ (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x w) =
      η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ fderiv ℝ g y w := by
  funext x
  have hη : LocallyIntegrable (η.normed volume) volume := η.integrable_normed.locallyIntegrable
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hη hg x).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hη (hc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero) x w

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Smoothness of a directional derivative. -/
private lemma contDiff_fderiv_apply {g : E → ℝ} {m : WithTop ℕ∞}
    (hg : ContDiff ℝ (m + 1) g) (w : E) :
    ContDiff ℝ m fun y ↦ fderiv ℝ g y w :=
  (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-- Second directional derivatives commute with mollification. -/
private lemma fderiv_fderiv_mollify (η : ContDiffBump (0 : E)) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (v w : E) :
    (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ
        (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y w) x v) =
      η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v := by
  rw [fderiv_mollify η (hg.of_le one_le_two) hc w]
  exact fderiv_mollify η (contDiff_fderiv_apply (m := 1) hg w) (hc.fderiv_apply ℝ w) v

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian as a sum of second directional derivatives. -/
private lemma laplacian_eq_sum_fderiv {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x : E) :
    Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of the second directional derivatives. -/
private lemma continuous_fderiv_fderiv {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v w : E) :
    Continuous fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v :=
  (contDiff_fderiv_apply (m := 0) (contDiff_fderiv_apply (m := 1) hg w) v).continuous

/-- The Laplacian commutes with mollification. -/
private lemma laplacian_mollify (η : ContDiffBump (0 : E)) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    Δ (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ g := by
  have hη : LocallyIntegrable (η.normed volume) volume := η.integrable_normed.locallyIntegrable
  have hs : ContDiff ℝ 2 (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    hc.contDiff_convolution_right _ hη hg
  funext x
  rw [laplacian_eq_sum_fderiv hs x]
  have h1 : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ
        (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y
          (stdOrthonormalBasis ℝ E i)) x (stdOrthonormalBasis ℝ E i) =
      ∫ t, η.normed volume t * fderiv ℝ (fun y ↦ fderiv ℝ g y (stdOrthonormalBasis ℝ E i))
        (x - t) (stdOrthonormalBasis ℝ E i) := fun i ↦
    congrFun (fderiv_fderiv_mollify η hg hc _ _) x
  simp only [h1]
  rw [← integral_finsetSum]
  · simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [laplacian_eq_sum_fderiv hg, Finset.mul_sum]
  · intro i _
    have hcont := continuous_fderiv_fderiv hg (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i)
    exact (η.continuous_normed.mul (hcont.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport η.hasCompactSupport_normed.mul_right

/-- `L^p` distance between a continuous function with compact support and its mollifications. -/
private lemma eventually_eLpNorm_mollify_sub_le {g : E → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ η : ContDiffBump (0 : E), η.rOut = r →
      eLpNorm ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) p volume ≤
        volume (cthickening 1 (tsupport g)) ^ (1 / p.toReal) * ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (hc.uniformContinuous_of_continuous hg) ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with r hr η hη
  set K := cthickening 1 (tsupport g)
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hb : ∀ x, ‖((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) x‖ ≤
      ‖K.indicator (fun _ ↦ ε) x‖ := by
    intro x
    have hd : dist ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) (g x) ≤ ε := by
      refine η.dist_normed_convolution_le hg.aestronglyMeasurable fun y hy ↦ (hu ?_).le
      rw [mem_ball, hη] at hy
      exact hy.trans (hr.2.trans_le (min_le_left _ _))
    rw [Pi.sub_apply, ← dist_eq_norm]
    by_cases hx : x ∈ K
    · rwa [indicator_of_mem hx, Real.norm_of_nonneg hε.le]
    · have h0 : ∀ y ∈ ball x η.rOut, g y = 0 := by
        intro y hy
        refine image_eq_zero_of_notMem_tsupport fun hyt ↦ hx ?_
        refine mem_cthickening_of_dist_le x y 1 _ hyt ?_
        rw [mem_ball', hη] at hy
        exact (hy.trans (hr.2.trans_le (min_le_right _ _))).le
      have hgx : g x = 0 := h0 x (mem_ball_self η.rOut_pos)
      have h1 : dist ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) (g x) ≤ 0 :=
        η.dist_normed_convolution_le hg.aestronglyMeasurable fun y hy ↦ by
          rw [h0 y hy, hgx, dist_self]
      rw [indicator_of_notMem hx, norm_zero]
      exact h1
  have hη : LocallyIntegrable (η.normed volume) volume := η.integrable_normed.locallyIntegrable
  have hm := ((hc.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hη hg).sub
    hg).aestronglyMeasurable (μ := volume)
  refine (eLpNorm_mono hm hb).trans ((eLpNorm_indicator_const_le _ _ hKm.nullMeasurableSet).trans_eq
    ?_)
  rw [Real.eNorm_of_nonneg hε.le, mul_comm]

/-- The inequality for smooth functions with compact support. -/
private lemma eLpNorm_fderiv_fderiv_le_of_smooth [Nontrivial E] {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) : ∃ C : ℝ≥0, ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ v w : E,
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v) p volume ≤
        C * ‖v‖₊ * (C * ‖w‖₊ * eLpNorm (Δ g) p volume) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp hpt
  refine ⟨C, fun g hg hc v w ↦ ?_⟩
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hcu : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left (map_zero _)
  set u : 𝓢(E, ℂ) := hcu.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hu : (u : E → ℂ) = Complex.ofRealCLM ∘ g := rfl
  have h1 : ∀ (k : E → ℝ), Differentiable ℝ k → ∀ (z x : E),
      fderiv ℝ (Complex.ofRealCLM ∘ k) x z = Complex.ofRealCLM (fderiv ℝ k x z) := by
    intro k hk z x
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hk x), ContinuousLinearMap.fderiv]
    rfl
  have h2 : ∀ x, (∂_{v} (∂_{w} u)) x =
      Complex.ofRealCLM (fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v) := by
    intro x
    have h3 : ((∂_{w} u : 𝓢(E, ℂ)) : E → ℂ) = Complex.ofRealCLM ∘ fun y ↦ fderiv ℝ g y w := by
      funext y
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hu]
      exact h1 g (hg2.differentiable two_ne_zero) w y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h3]
    exact h1 _ ((contDiff_fderiv_apply (m := 1) hg2 w).differentiable one_ne_zero) v x
  have h4 : ∀ x, (Δ u) x = Complex.ofRealCLM (Δ g x) := by
    intro x
    rw [SchwartzMap.laplacian_apply, hu]
    exact hg2.contDiffAt.laplacian_CLM_comp_left
  have hnorm : ∀ k : E → ℝ, Continuous k → ∀ k' : E → ℂ,
      (∀ x, k' x = Complex.ofRealCLM (k x)) → eLpNorm k' p volume = eLpNorm k p volume := by
    intro k hk k' h
    have hk' : k' = Complex.ofRealCLM ∘ k := funext h
    subst hk'
    exact eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.continuous.comp hk).aestronglyMeasurable hk.aestronglyMeasurable
      (.of_forall fun x ↦ by simp)
  have hL : eLpNorm ((∂_{v} (∂_{w} u : 𝓢(E, ℂ)) : 𝓢(E, ℂ)).toLp 2 (volume : Measure E))
        p volume =
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v) p volume := by
    rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _)]
    · exact hnorm _ (continuous_fderiv_fderiv hg2 v w) _ h2
    · exact two_ne_zero
  have hR : eLpNorm ((Δ u).toLp 2 (volume : Measure E)) p volume = eLpNorm (Δ g) p volume := by
    rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _)]
    · have hΔg : Continuous (Δ g) := by
        rw [funext (laplacian_eq_sum_fderiv hg2)]
        exact continuous_finsetSum _ fun i _ ↦ continuous_fderiv_fderiv hg2 _ _
      exact hnorm _ hΔg _ h4
    · exact two_ne_zero
  rw [← hL, SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform,
    eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg, ← hR]
  refine (hC v _).trans (mul_le_mul_right (hC w _) _)

/-- **Proposition 9.5.** The second derivatives of a `C²` function with compact support are
controlled in `L^p`, `1 < p < ∞`, by its Laplacian. -/
theorem proposition9_5 {p : ℝ} (hp : 1 < p) : ∃ A : ℝ, ∀ f : E → ℝ, ContDiff ℝ 2 f →
    HasCompactSupport f → ∀ v w : E,
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * ‖v‖ * ‖w‖) * eLpNorm (Δ f) (ENNReal.ofReal p) volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun f _ _ v w ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  set q := ENNReal.ofReal p with hq
  have hq1 : 1 < q := by simpa [hq] using ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hp, by linarith⟩
  obtain ⟨C, hC⟩ := eLpNorm_fderiv_fderiv_le_of_smooth (E := E) hq1 ENNReal.ofReal_ne_top
  refine ⟨(C : ℝ) * C, fun f hf hc v w ↦ ?_⟩
  have hA : ENNReal.ofReal ((C : ℝ) * C * ‖v‖ * ‖w‖) = C * ‖v‖₊ * (C * ‖w‖₊) := by
    rw [show (C : ℝ) * C * ‖v‖ * ‖w‖ = ((C * ‖v‖₊ * (C * ‖w‖₊) : ℝ≥0) : ℝ) by
      push_cast; ring, ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  rw [hA]
  set A : ℝ≥0∞ := C * ‖v‖₊ * (C * ‖w‖₊) with hAdef
  have hAt : A ≠ ∞ := by
    rw [hAdef]
    exact_mod_cast ENNReal.coe_ne_top (r := C * ‖v‖₊ * (C * ‖w‖₊))
  set D := fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v
  have hD : Continuous D := continuous_fderiv_fderiv hf v w
  have hDc : HasCompactSupport D := (hc.fderiv_apply ℝ w).fderiv_apply ℝ v
  have hΔ : Continuous (Δ f) := by
    rw [funext (laplacian_eq_sum_fderiv hf)]
    exact continuous_finsetSum _ fun i _ ↦ continuous_fderiv_fderiv hf _ _
  have hΔc : HasCompactSupport (Δ f) := by
    refine HasCompactSupport.intro hc fun x hx ↦ ?_
    have h0 := notMem_tsupport_iff_eventuallyEq.1 hx
    rw [(laplacian_congr_nhds h0).eq_of_nhds]
    simp [show (0 : E → ℝ) = fun _ ↦ 0 from rfl, laplacian_eq_sum_fderiv contDiff_const]
  set a := volume (cthickening 1 (tsupport D)) ^ (1 / q.toReal)
  set b := volume (cthickening 1 (tsupport (Δ f))) ^ (1 / q.toReal)
  have hat : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    hDc.isCompact.cthickening.measure_lt_top.ne
  have hbt : b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    hΔc.isCompact.cthickening.measure_lt_top.ne
  have key : ∀ ε : ℝ, 0 < ε → eLpNorm D q volume ≤
      A * (eLpNorm (Δ f) q volume + b * ENNReal.ofReal ε) + a * ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (((eventually_eLpNorm_mollify_sub_le hD hDc q hε).and
      (eventually_eLpNorm_mollify_sub_le hΔ hΔc q hε)).and self_mem_nhdsWithin).exists
    have : (0 : ℝ) < r := hr
    let η : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
    have : LocallyIntegrable (η.normed volume) volume := η.integrable_normed.locallyIntegrable
    set g := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f with hg
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
      η.hasCompactSupport_normed.contDiff_convolution_left _ η.contDiff_normed
        hf.continuous.locallyIntegrable
    have hgc : HasCompactSupport g := η.hasCompactSupport_normed.convolution _ hc
    have hsm := hC g hgs hgc v w
    rw [← mul_assoc, ← hAdef, hg, fderiv_fderiv_mollify η hf hc v w,
      laplacian_mollify η hf hc] at hsm
    have hL : eLpNorm D q volume ≤
        eLpNorm (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) q volume +
          a * ENNReal.ofReal ε := by
      have := eLpNorm_sub_le (f := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D)
        (g := (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) - D) hq1.le
        (μ := volume)
      rw [sub_sub_cancel] at this
      exact this.trans (add_le_add le_rfl (h1 η rfl))
    have hR : eLpNorm (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ f) q volume ≤
        eLpNorm (Δ f) q volume + b * ENNReal.ofReal ε := by
      have := eLpNorm_add_le (f := Δ f)
        (g := (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ f) - Δ f) hq1.le
        (μ := volume)
      rw [add_sub_cancel] at this
      exact this.trans (add_le_add le_rfl (h2 η rfl))
    exact hL.trans (add_le_add (hsm.trans (mul_le_mul_right hR _)) le_rfl)
  have hlim : Tendsto (fun ε : ℝ ↦
        A * (eLpNorm (Δ f) q volume + b * ENNReal.ofReal ε) + a * ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (A * (eLpNorm (Δ f) q volume + b * 0) + a * 0)) := by
    have h0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0))).mono_left
        nhdsWithin_le_nhds
    exact (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul h0 (Or.inr hbt))) (Or.inr hAt)).add
      (ENNReal.Tendsto.const_mul h0 (Or.inr hat))
  simpa using ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

end Tesi
