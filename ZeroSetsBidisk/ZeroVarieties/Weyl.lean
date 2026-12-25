/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.LogModulus.Levi

/-!
# Weyl's lemma for pluriharmonic distributions on the bidisc

A locally integrable `w : D² → ℝ` with `∂_j ∂̄_k w = 0` in the sense of distributions for all
`j, k` agrees almost everywhere with a `C²` function (`ZB.exists_contDiffOn_ae_eq`), by Weyl's
lemma for the Laplacian `4 (∂₁∂̄₁ + ∂₂∂̄₂)` of `ℂ² = ℝ⁴`; the equations then hold pointwise
(`ZB.dz_dzbar_eq_zero_of_integral`), and `w = Re G` almost everywhere with `G` holomorphic
(`ZB.IsPluriharmonic.exists_re_ae_eq`), `G` being a primitive of the closed form
`2 (∂₁w dz₁ + ∂₂w dz₂)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Laplacian InnerProductSpace
open scoped ENNReal Topology ComplexConjugate Distributions Real

namespace ZB

/-- `∂_j ∂̄_k w = 0` for all `j, k`, in the sense of distributions on the bidisc. -/
structure IsPluriharmonic (w : ℂ × ℂ → ℝ) : Prop where
  locallyIntegrableOn : LocallyIntegrableOn w bidisc
  integral_eq_zero : ∀ (j k : Fin 2) (φ : 𝓓(bidisc, ℂ)),
    ∫ z in (bidisc : Set (ℂ × ℂ)), (w z : ℂ) * dz j (dzbar k φ) z = 0

/-! ## Weyl's lemma -/

/-- The identity from `ℂ²` with the Euclidean norm to `ℂ × ℂ`. -/
def ofEuc : WithLp 2 (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ

theorem measurePreserving_ofEuc : MeasurePreserving ofEuc := WithLp.volume_preserving_ofLp ℂ ℂ

/-- The bidisc in the Euclidean `ℂ²`. -/
def bidiscEuc : Opens (WithLp 2 (ℂ × ℂ)) :=
  ⟨ofEuc ⁻¹' bidisc, bidisc.isOpen.preimage ofEuc.continuous⟩

/-- The standard orthonormal basis of the Euclidean `ℂ²`. -/
def eucBasis : OrthonormalBasis (Fin 2 ⊕ Fin 2) ℝ (WithLp 2 (ℂ × ℂ)) :=
  Complex.orthonormalBasisOneI.prod Complex.orthonormalBasisOneI

theorem ofEuc_eucBasis : ofEuc (eucBasis (.inl 0)) = dir 0 ∧
    ofEuc (eucBasis (.inl 1)) = Complex.I • dir 0 ∧ ofEuc (eucBasis (.inr 0)) = dir 1 ∧
    ofEuc (eucBasis (.inr 1)) = Complex.I • dir 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [ofEuc, eucBasis, dir]

/-- `Δ = 4 (∂₁∂̄₁ + ∂₂∂̄₂)`. -/
theorem laplacian_euc {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (x : WithLp 2 (ℂ × ℂ)) :
    Δ (φ ∘ ofEuc) x = 4 * (dz 0 (dzbar 0 φ) (ofEuc x) + dz 1 (dzbar 1 φ) (ofEuc x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := ofEuc_eucBasis
  have key (v : WithLp 2 (ℂ × ℂ)) : iteratedFDeriv ℝ 2 (φ ∘ ofEuc) x ![v, v] =
      hess φ (ofEuc x) (ofEuc v) (ofEuc v) := by
    have h := (ofEuc.toContinuousLinearMap).iteratedFDeriv_comp_right (i := 2) hφ x le_rfl
    have h' := congrArg (fun L ↦ L ![v, v]) h
    refine h'.trans ?_
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
    rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ eucBasis]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, key, h1, h2, h3, h4, dz_dzbar_eq hφ.contDiffAt]
  rw [hess_comm hφ.contDiffAt (Complex.I • dir 0) (dir 0),
    hess_comm hφ.contDiffAt (Complex.I • dir 1) (dir 1)]
  ring

/-- A pluriharmonic distribution is weakly harmonic. -/
theorem IsPluriharmonic.weaklyHarmonicOn {w : ℂ × ℂ → ℝ} (hw : IsPluriharmonic w) :
    TauCeti.WeaklyHarmonicOn volume bidiscEuc (w ∘ ofEuc) := by
  have hemb : MeasurableEmbedding ofEuc := ofEuc.toHomeomorph.measurableEmbedding
  refine TauCeti.weaklyHarmonicOn_iff.2 ⟨fun x hx ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨s, hs, hi⟩ := hw.locallyIntegrableOn (ofEuc x) hx
    refine ⟨ofEuc ⁻¹' s, ?_, (measurePreserving_ofEuc.integrableOn_comp_preimage hemb).2 hi⟩
    exact (ofEuc.continuous.continuousWithinAt.tendsto_nhdsWithin fun y hy ↦ hy) hs
  · let ψ : 𝓓(bidisc, ℂ) :=
      { toFun := fun z ↦ (φ (ofEuc.symm z) : ℂ)
        contDiff' := Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp ofEuc.symm.contDiff)
        hasCompactSupport' := (φ.hasCompactSupport.comp_homeomorph
          ofEuc.symm.toHomeomorph).comp_left (g := ((↑) : ℝ → ℂ)) rfl
        tsupport_subset' := by
          have h1 : tsupport (fun z ↦ (φ (ofEuc.symm z) : ℂ)) ⊆ ofEuc.symm ⁻¹' tsupport φ :=
            closure_minimal (fun z hz ↦ subset_tsupport φ (by simpa using hz))
              ((isClosed_tsupport φ).preimage ofEuc.symm.continuous)
          intro z hz
          have h2 := φ.tsupport_subset (h1 hz)
          simpa [bidiscEuc] using h2 }
    have hψ : (ψ ∘ ofEuc : WithLp 2 (ℂ × ℂ) → ℂ) = Complex.ofRealCLM ∘ φ := by
      ext x
      change ((φ (ofEuc.symm (ofEuc x)) : ℝ) : ℂ) = _
      simp
    have hΔ (x) : ((Δ (φ : WithLp 2 (ℂ × ℂ) → ℝ) x : ℝ) : ℂ) =
        4 * (dz 0 (dzbar 0 ψ) (ofEuc x) + dz 1 (dzbar 1 ψ) (ofEuc x)) := by
      rw [← laplacian_euc (contDiff_two ψ), hψ,
        ((φ.contDiff.of_le (by simp)).contDiffAt (n := 2)).laplacian_CLM_comp_left]
      rfl
    have h0 (j : Fin 2) : ∫ z, (w z : ℂ) * dz j (dzbar j ψ) z = 0 := by
      rw [← hw.integral_eq_zero j j ψ]
      exact (setIntegral_mul_test _ (testDz j (testDzbar j ψ))).symm
    have hi (j : Fin 2) : Integrable fun z ↦ (w z : ℂ) * dz j (dzbar j ψ) z :=
      integrable_mul_test hw.locallyIntegrableOn (testDz j (testDzbar j ψ))
    have h1 : ((∫ x, Δ (φ : WithLp 2 (ℂ × ℂ) → ℝ) x • (w ∘ ofEuc) x : ℝ) : ℂ) =
        ∫ z, 4 * ((w z : ℂ) * dz 0 (dzbar 0 ψ) z + (w z : ℂ) * dz 1 (dzbar 1 ψ) z) := by
      rw [← integral_complex_ofReal, ← measurePreserving_ofEuc.integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [smul_eq_mul, Complex.ofReal_mul, hΔ, Function.comp_apply]
      ring
    rw [integral_const_mul, integral_add (hi 0) (hi 1), h0, h0] at h1
    rw [add_zero, mul_zero] at h1
    exact_mod_cast h1

/-- **Weyl's lemma on the bidisc.** -/
theorem exists_contDiffOn_ae_eq {w : ℂ × ℂ → ℝ} (hw : IsPluriharmonic w) :
    ∃ v : ℂ × ℂ → ℝ, ContDiffOn ℝ 2 v bidisc ∧
      w =ᵐ[volume.restrict (bidisc : Set (ℂ × ℂ))] v := by
  obtain ⟨v, hv, hwv⟩ := hw.weaklyHarmonicOn.exists_harmonicOnNhd_ae_eq
  refine ⟨v ∘ ofEuc.symm, ?_, ?_⟩
  · refine hv.contDiffOn.comp ofEuc.symm.contDiff.contDiffOn fun z hz ↦ ?_
    simpa [bidiscEuc] using hz
  · have h1 := (ae_restrict_iff' bidiscEuc.isOpen.measurableSet).1 hwv
    rw [EventuallyEq, ae_restrict_iff' measurableSet_bidisc]
    have h2 := (measurePreserving_ofEuc.symm ofEuc.toHomeomorph.toMeasurableEquiv
      ).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with z hz hzb
    have h3 := hz (by simpa [bidiscEuc] using hzb)
    simpa using h3

/-! ## The equations hold pointwise -/

theorem integrable_mul_fderiv {f g : ℂ × ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : ℂ × ℂ) :
    Integrable (fun z ↦ f z * fderiv ℝ g z v) ∧ Integrable (fun z ↦ fderiv ℝ f z v * g z) := by
  have hf' : Continuous fun z ↦ fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous fun z ↦ fderiv ℝ g z v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc' : HasCompactSupport fun z ↦ fderiv ℝ g z v :=
    (hgc.fderiv ℝ).comp_left (g := fun L : ℂ × ℂ →L[ℝ] ℂ ↦ L v) rfl
  exact ⟨(hf.continuous.mul hg').integrable_of_hasCompactSupport hgc'.mul_left,
    (hf'.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left⟩

/-- Integration by parts for `fderiv`, one of the functions having compact support. -/
theorem integral_mul_fderiv_eq {f g : ℂ × ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : ℂ × ℂ) :
    ∫ z, f z * fderiv ℝ g z v = -∫ z, fderiv ℝ f z v * g z := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨h1, h2⟩ := integrable_mul_fderiv hf hg hgc v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun z _ ↦ (hf.differentiable one_ne_zero) z) (fun z _ ↦ (hg.differentiable one_ne_zero) z)

theorem integral_mul_dz_eq {f g : ℂ × ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (j : Fin 2) :
    ∫ z, f z * dz j g z = -∫ z, dz j f z * g z := by
  have h1 (v : ℂ × ℂ) := integral_mul_fderiv_eq hf hg hgc v
  obtain ⟨hi1, hi2⟩ := forall_and.1 (integrable_mul_fderiv hf hg hgc)
  have e1 : ∀ z, f z * dz j g z = (1 / 2) * (f z * fderiv ℝ g z (dir j)) -
      Complex.I / 2 * (f z * fderiv ℝ g z (Complex.I • dir j)) := fun z ↦ by rw [dz]; ring
  have e2 : ∀ z, dz j f z * g z = (1 / 2) * (fderiv ℝ f z (dir j) * g z) -
      Complex.I / 2 * (fderiv ℝ f z (Complex.I • dir j) * g z) := fun z ↦ by rw [dz]; ring
  simp_rw [e1, e2]
  rw [integral_sub ((hi1 _).const_mul _) ((hi1 _).const_mul _),
    integral_sub ((hi2 _).const_mul _) ((hi2 _).const_mul _)]
  simp only [integral_const_mul, h1]
  ring

theorem integral_mul_dzbar_eq {f g : ℂ × ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (j : Fin 2) :
    ∫ z, f z * dzbar j g z = -∫ z, dzbar j f z * g z := by
  have h1 (v : ℂ × ℂ) := integral_mul_fderiv_eq hf hg hgc v
  obtain ⟨hi1, hi2⟩ := forall_and.1 (integrable_mul_fderiv hf hg hgc)
  have e1 : ∀ z, f z * dzbar j g z = (1 / 2) * (f z * fderiv ℝ g z (dir j)) +
      Complex.I / 2 * (f z * fderiv ℝ g z (Complex.I • dir j)) := fun z ↦ by rw [dzbar]; ring
  have e2 : ∀ z, dzbar j f z * g z = (1 / 2) * (fderiv ℝ f z (dir j) * g z) +
      Complex.I / 2 * (fderiv ℝ f z (Complex.I • dir j) * g z) := fun z ↦ by rw [dzbar]; ring
  simp_rw [e1, e2]
  rw [integral_add ((hi1 _).const_mul _) ((hi1 _).const_mul _),
    integral_add ((hi2 _).const_mul _) ((hi2 _).const_mul _)]
  simp only [integral_const_mul, h1]
  ring

theorem contDiff_dz {n m : WithTop ℕ∞} {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n)
    (j : Fin 2) : ContDiff ℝ m (dz j f) :=
  (((hf.fderiv_right hm).clm_apply contDiff_const).sub
    (contDiff_const.mul ((hf.fderiv_right hm).clm_apply contDiff_const))).div_const 2

theorem contDiff_dzbar {n m : WithTop ℕ∞} {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n)
    (j : Fin 2) : ContDiff ℝ m (dzbar j f) :=
  (((hf.fderiv_right hm).clm_apply contDiff_const).add
    (contDiff_const.mul ((hf.fderiv_right hm).clm_apply contDiff_const))).div_const 2

/-- A `C²` function with `∂_j ∂̄_k V = 0` weakly on a ball satisfies the equation on the ball. -/
theorem dz_dzbar_eq_zero_of_integral {V : ℂ × ℂ → ℂ} (hV : ContDiff ℝ 2 V) {B : Set (ℂ × ℂ)}
    (hB : IsOpen B) (hBb : B ⊆ bidisc) (j k : Fin 2)
    (h : ∀ φ : 𝓓(bidisc, ℂ), tsupport φ ⊆ B → ∫ z, V z * dz j (dzbar k φ) z = 0) :
    ∀ z ∈ B, dz j (dzbar k V) z = 0 := by
  have h1 : ContDiff ℝ 1 (dz j V) := contDiff_dz hV (by norm_num) j
  have hcont : Continuous (dzbar k (dz j V)) :=
    (contDiff_dzbar (m := 0) h1 (by norm_num) k).continuous
  have hae := hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := dzbar k (dz j V)) (hcont.locallyIntegrable.locallyIntegrableOn _) ?_
  · have h2 : dzbar k (dz j V) =ᵐ[volume.restrict B] fun _ ↦ 0 :=
      (ae_restrict_iff' hB.measurableSet).2 hae
    intro z hz
    rw [dz_dzbar_comm hV.contDiffAt]
    exact Measure.eqOn_open_of_ae_eq h2 hB hcont.continuousOn continuousOn_const hz
  intro g hg hgc hgs
  let φ : 𝓓(bidisc, ℂ) :=
    { toFun := fun z ↦ (g z : ℂ)
      contDiff' := Complex.ofRealCLM.contDiff.comp hg
      hasCompactSupport' := hgc.comp_left (g := ((↑) : ℝ → ℂ)) rfl
      tsupport_subset' := (closure_mono fun z hz ↦ by simpa using hz).trans (hgs.trans hBb) }
  have hφs : tsupport φ ⊆ B :=
    (closure_mono (t := Function.support g) fun z hz ↦ by
      have h' : (g z : ℂ) ≠ 0 := hz
      simpa using h').trans hgs
  have h3 := h φ hφs
  rw [← coe_testDzbar, integral_mul_dz_eq (hV.of_le (by norm_num))
    ((testDzbar k φ).contDiff.of_le (by simp)) (testDzbar k φ).hasCompactSupport, coe_testDzbar,
    integral_mul_dzbar_eq h1 (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, neg_neg] at h3
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change g z • _ = _ * (g z : ℂ)
  rw [Complex.real_smul, mul_comm]

/-- Localization: near each point of the bidisc, `v` coincides with a function `V` of class `C²`
on `ℂ²` with `∂_j ∂̄_k V = 0`. -/
theorem IsPluriharmonic.exists_local {w v : ℂ × ℂ → ℝ} (hw : IsPluriharmonic w)
    (hv : ContDiffOn ℝ 2 v bidisc) (hwv : w =ᵐ[volume.restrict (bidisc : Set (ℂ × ℂ))] v)
    {a : ℂ × ℂ} (ha : a ∈ (bidisc : Set (ℂ × ℂ))) :
    ∃ V : ℂ × ℂ → ℂ, ContDiff ℝ 2 V ∧ ∀ᶠ z in 𝓝 a, V z = v z ∧
      ∀ j k, dz j (dzbar k V) z = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 bidisc.isOpen a ha
  let χ : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχs : tsupport χ ⊆ (bidisc : Set (ℂ × ℂ)) := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hsub
  set V : ℂ × ℂ → ℂ := fun z ↦ ((χ z * v z : ℝ) : ℂ)
  have hV : ContDiff ℝ 2 V := by
    refine Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun z ↦ ?_)
    by_cases hz : z ∈ tsupport χ
    · exact χ.contDiffAt.mul (hv.contDiffAt (bidisc.isOpen.mem_nhds (hχs hz)))
    · have h0 : (fun z ↦ χ z * v z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hVv : ∀ z ∈ ball a (r / 4), V z = v z := fun z hz ↦ by
    simp [V, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hBb : ball a (r / 4) ⊆ (bidisc : Set (ℂ × ℂ)) :=
    (ball_subset_ball (by linarith)).trans hsub
  refine ⟨V, hV, eventually_of_mem (ball_mem_nhds a (by positivity : 0 < r / 4)) fun z hz ↦
    ⟨hVv z hz, fun j k ↦ ?_⟩⟩
  refine dz_dzbar_eq_zero_of_integral hV isOpen_ball hBb j k (fun φ hφ ↦ ?_) z hz
  rw [← hw.integral_eq_zero j k φ]
  have h1 := setIntegral_mul_test (fun z ↦ (w z : ℂ)) (testDz j (testDzbar k φ))
  refine Eq.trans ?_ h1.symm
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_bidisc).1 hwv] with z hz
  by_cases hzB : z ∈ ball a (r / 4)
  · simp only [hVv z hzB, hz (hBb hzB), testDz_apply, coe_testDzbar]
  · have h2 : testDz j (testDzbar k φ) z = 0 := by
      have h3 : z ∉ tsupport φ := fun h' ↦ hzB (hφ h')
      have h4 : (φ : ℂ × ℂ → ℂ) =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 h3
      have h5 : dzbar k φ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [h4.eventuallyEq_nhds] with y hy
        simp [dzbar, hy.fderiv_eq]
      simp [dz, coe_testDzbar, h5.fderiv_eq]
    have h3 : dz j (dzbar k φ) z = 0 := h2
    simp [h2, h3]

/-! ## The holomorphic function -/

/-- A real-linear form on `ℂ²` in terms of its Wirtinger components. -/
theorem clm_apply_eq (L : ℂ × ℂ →L[ℝ] ℂ) (x : ℂ × ℂ) :
    L x = x.1.re * L (dir 0) + x.1.im * L (Complex.I • dir 0) + x.2.re * L (dir 1) +
      x.2.im * L (Complex.I • dir 1) := by
  have h : x = x.1.re • dir 0 + x.1.im • Complex.I • dir 0 + x.2.re • dir 1 +
      x.2.im • Complex.I • dir 1 := by
    ext <;> simp [dir]
  conv_lhs => rw [h]
  simp only [map_add, map_smul, Complex.real_smul]

/-- `df = ∑ ∂_k f dz_k` if `∂̄_k f = 0` for all `k`. -/
theorem fderiv_eq_of_dzbar_eq_zero {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ∀ k, dzbar k f z = 0)
    (x : ℂ × ℂ) : fderiv ℝ f z x = dz 0 f z * x.1 + dz 1 f z * x.2 := by
  have h0 := h 0
  have h1 := h 1
  rw [dzbar] at h0 h1
  rw [clm_apply_eq, dz, dz]
  have e1 : x.1 = x.1.re + x.1.im * Complex.I := (Complex.re_add_im _).symm
  have e2 : x.2 = x.2.re + x.2.im * Complex.I := (Complex.re_add_im _).symm
  generalize (x.1.re : ℂ) = a at *
  generalize (x.1.im : ℂ) = b at *
  generalize (x.2.re : ℂ) = c at *
  generalize (x.2.im : ℂ) = d at *
  rw [e1, e2]
  linear_combination (a - b * Complex.I) * h0 + (c - d * Complex.I) * h1 +
    (b * fderiv ℝ f z (Complex.I • dir 0) + d * fderiv ℝ f z (Complex.I • dir 1)) * Complex.I_sq

/-- **Pluriharmonic distributions are real parts of holomorphic functions.** -/
theorem IsPluriharmonic.exists_re_ae_eq {w : ℂ × ℂ → ℝ} (hw : IsPluriharmonic w) :
    ∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G bidisc ∧
      ∀ᵐ z ∂(volume.restrict (bidisc : Set (ℂ × ℂ))), w z = (G z).re := by
  obtain ⟨v, hv, hwv⟩ := exists_contDiffOn_ae_eq hw
  have hdisc : Convex ℝ (bidisc : Set (ℂ × ℂ)) := (convex_ball 0 1).prod (convex_ball 0 1)
  set vc : ℂ × ℂ → ℂ := fun z ↦ (v z : ℂ)
  -- The closed form `ω = 2 (∂₁v dz₁ + ∂₂v dz₂)`.
  let ω : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ := fun z ↦
    (2 * dz 0 vc z) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (2 * dz 1 vc z) • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hω : ∀ a ∈ (bidisc : Set (ℂ × ℂ)), DifferentiableAt ℝ ω a ∧
      ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x := by
    intro a ha
    obtain ⟨V, hV, hVa⟩ := hw.exists_local hv hwv ha
    have hVv : V =ᶠ[𝓝 a] vc := hVa.mono fun z hz ↦ hz.1
    have hd (j : Fin 2) : DifferentiableAt ℝ (dz j V) a :=
      ((contDiff_dz (m := 1) hV (by norm_num) j).differentiable one_ne_zero) a
    have hωV : ω =ᶠ[𝓝 a] fun z ↦ (2 * dz 0 V z) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (2 * dz 1 V z) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      filter_upwards [hVv.eventuallyEq_nhds] with z hz
      simp only [ω, dz, hz.fderiv_eq]
    have hder : HasFDerivAt ω (((2 : ℂ) • fderiv ℝ (dz 0 V) a).smulRight
          (ContinuousLinearMap.fst ℂ ℂ ℂ) +
        ((2 : ℂ) • fderiv ℝ (dz 1 V) a).smulRight (ContinuousLinearMap.snd ℂ ℂ ℂ)) a :=
      ((((hd 0).hasFDerivAt.const_mul 2).smul_const _).add
        (((hd 1).hasFDerivAt.const_mul 2).smul_const _)).congr_of_eventuallyEq hωV
    refine ⟨hder.differentiableAt, fun x y ↦ ?_⟩
    have hz (j k : Fin 2) : dzbar k (dz j V) a = 0 := by
      rw [← dz_dzbar_comm hV.contDiffAt]; exact hVa.self_of_nhds.2 j k
    rw [hder.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      fderiv_eq_of_dzbar_eq_zero (hz 0), fderiv_eq_of_dzbar_eq_zero (hz 1),
      dz_dz_comm hV.contDiffAt 1 0]
    ring
  obtain ⟨G, hG⟩ := hdisc.exists_forall_hasFDerivAt_of_fderiv_symmetric bidisc.isOpen
    (fun a ha ↦ (hω a ha).1.differentiableWithinAt) fun a ha ↦ (hω a ha).2
  have hvd : DifferentiableOn ℝ v bidisc := hv.differentiableOn (by norm_num)
  have hGr : ∀ a ∈ (bidisc : Set (ℂ × ℂ)), HasFDerivAt (fun z ↦ (G z).re) (fderiv ℝ v a) a := by
    intro a ha
    have h1 := Complex.reCLM.hasFDerivAt.comp a ((hG a ha).restrictScalars ℝ)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
    have h2 : fderiv ℝ vc a = Complex.ofRealCLM.comp (fderiv ℝ v a) :=
      (Complex.ofRealCLM.hasFDerivAt.comp a
        (hvd.differentiableAt (bidisc.isOpen.mem_nhds ha)).hasFDerivAt).fderiv
    have h3 := clm_apply_eq (fderiv ℝ vc a) x
    have h4 : (fderiv ℝ vc a x).re = fderiv ℝ v a x := by rw [h2]; simp
    rw [← h4, h3]
    simp only [ω, dz, h2]
    simp
    ring
  obtain ⟨c, hc⟩ := bidisc.isOpen.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    (f := fun z ↦ (G z).re - v z) hdisc.isPreconnected
    (fun a ha ↦ ((hGr a ha).differentiableAt.sub
      (hvd.differentiableAt (bidisc.isOpen.mem_nhds ha))).differentiableWithinAt) fun a ha ↦ by
      have h := (hGr a ha).sub (hvd.differentiableAt (bidisc.isOpen.mem_nhds ha)).hasFDerivAt
      rw [sub_self] at h
      exact h.fderiv
  refine ⟨fun z ↦ G z - c, fun a ha ↦
    ((hG a ha).differentiableAt.sub_const _).differentiableWithinAt, ?_⟩
  filter_upwards [hwv, ae_restrict_mem measurableSet_bidisc] with z hz hzb
  have := hc z hzb
  simp only [Complex.sub_re, Complex.ofReal_re, hz]
  linarith

end ZB
