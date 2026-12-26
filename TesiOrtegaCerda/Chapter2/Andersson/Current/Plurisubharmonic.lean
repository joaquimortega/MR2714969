/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Theorem14Current
public import TesiOrtegaCerda.Chapter2.Complements.GaussMeasure
import all TesiOrtegaCerda.Chapter2.Complements.GaussMeasure
public import ZeroSetsBidisk.LogModulus.Current

/-!
# Theorem 1.4 for plurisubharmonic functions

A plurisubharmonic function `u` of the bidisc, `≠ -∞` almost everywhere and locally integrable,
satisfies `i∂∂̄u ≥ 0`; hence Andersson's formula holds for `u ∈ L¹(D²)` (blueprint
`M50_GeneralData.md`, step C5).

## Implementation notes

* The positivity is proved on the complex lines of direction `(1, c)`, from the one-variable
  statement for subharmonic functions of the disc and a partition of unity.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric Laplacian InnerProductSpace ProbabilityTheory
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff Distributions ComplexOrder Manifold

namespace Tesi.Andersson

open ZB Tesi.Chapter2 Tesi.Chapter2.Gauss

variable {Ω : Set ℂ} {v : ℂ → EReal}

/-- Subharmonicity is preserved by the affine maps `y ↦ p + δ y`, `δ > 0`. -/
private lemma isSubharmonicOn_affine (hv : IsSubharmonicOn Ω v) {p : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ball p δ ⊆ Ω) : IsSubharmonicOn (ball 0 1) fun y ↦ v (p + δ • y) := by
  have hmem : ∀ y ∈ ball (0 : ℂ) 1, p + δ • y ∈ ball p δ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hy)
  have hc : Continuous fun y : ℂ ↦ p + δ • y := by fun_prop
  refine ⟨hv.upperSemicontinuousOn.comp hc.continuousOn fun y hy ↦ h (hmem y hy),
    fun y hy ↦ hv.lt_top _ (h (hmem y hy)), fun z r hr hz M hM ↦ ?_⟩
  have e : ∀ t, p + δ • circleMap z r t = circleMap (p + δ • z) (δ * r) t := fun t ↦ by
    simp only [circleMap, Complex.real_smul]
    push_cast
    ring
  have hsub : closedBall (p + δ • z) (δ * r) ⊆ Ω := by
    intro w hw
    set y : ℂ := δ⁻¹ • (w - p) with hy
    have e1 : p + δ • y = w := by rw [hy, smul_inv_smul₀ hδ.ne', add_sub_cancel]
    have hyz : y ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have e2 : w - (p + δ • z) = δ • (y - z) := by rw [← e1, smul_sub]; abel
      rw [e2, norm_smul, Real.norm_of_nonneg hδ.le] at hw
      exact le_of_mul_le_mul_left hw hδ
    exact e1 ▸ h (hmem y (hz hyz))
  have hs : ∀ w ∈ sphere (p + δ • z) (δ * r), v w ≤ M := by
    intro w hw
    have e1 : p + δ • (δ⁻¹ • (w - p)) = w := by rw [smul_inv_smul₀ hδ.ne', add_sub_cancel]
    have hy : δ⁻¹ • (w - p) ∈ sphere z r := by
      rw [mem_sphere, dist_eq_norm] at hw ⊢
      have e2 : w - (p + δ • z) = δ • (δ⁻¹ • (w - p) - z) := by
        rw [smul_sub, smul_inv_smul₀ hδ.ne']
        abel
      rw [e2, norm_smul, Real.norm_of_nonneg hδ.le] at hw
      exact mul_left_cancel₀ hδ.ne' hw
    have h' := hM _ hy
    rwa [e1] at h'
  have key := hv.submean (p + δ • z) (δ * r) (mul_pos hδ hr) hsub M hs
  refine le_of_eq_of_le (lintegral_congr fun t ↦ ?_) key
  rw [e t]

private lemma continuous_laplacian {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : Continuous (Δ h) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hc := hh.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.2 le_top)
  exact (hc.eval_const _).add (hc.eval_const _)

private lemma laplacian_eq_zero_of_notMem_tsupport {h : ℂ → ℝ} {x : ℂ} (hx : x ∉ tsupport h) :
    Δ h x = 0 := by
  have h0 : h =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h1 := (h0.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [h1]

private lemma laplacian_affine {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (p : ℂ) (δ : ℝ) (y : ℂ) :
    Δ (fun w ↦ h (p + δ • w)) y = δ ^ 2 * Δ h (p + δ • y) := by
  have h2 : ContDiff ℝ 2 fun w ↦ h (p + w) :=
    (hh.comp (contDiff_const.add contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
  have e : iteratedFDeriv ℝ 2 (fun w ↦ h (p + δ • w)) y
      = δ ^ 2 • iteratedFDeriv ℝ 2 h (p + δ • y) := by
    rw [congrFun (iteratedFDeriv_comp_const_smul (f := fun w ↦ h (p + w)) δ h2) y,
      iteratedFDeriv_comp_add_left]
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, e, smul_apply, smul_eq_mul]
  ring

/-- Positivity of the Laplacian against test functions supported in a disc. -/
private lemma integral_mul_laplacian_disc (hv : IsSubharmonicOn Ω v)
    (hne : ∀ᵐ z ∂volume.restrict Ω, v z ≠ ⊥) {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (hp : ball p δ ⊆ Ω)
    {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ ball p δ) (h0 : ∀ z, 0 ≤ h z) :
    Integrable (fun z ↦ (v z).toReal * Δ h z) ∧ 0 ≤ ∫ z, (v z).toReal * Δ h z := by
  set w : ℂ → EReal := fun y ↦ v (p + δ • y)
  set k : ℂ → ℝ := fun y ↦ h (p + δ • y)
  have hw : IsSubharmonicOn (ball 0 1) w := isSubharmonicOn_affine hv hδ hp
  have hc : Continuous fun y : ℂ ↦ p + δ • y := by fun_prop
  have hks : tsupport k ⊆ ball 0 1 := by
    intro y hy
    have h1 := hsupp (tsupport_comp_subset_preimage h hc hy)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le] at h1
    exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left (h1.trans_eq (mul_one δ).symm) hδ.le)
  have hkc : HasCompactSupport k := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_tsupport _) (hks.trans ball_subset_closedBall)
  have hks' : ContDiff ℝ ∞ k := hh.comp (contDiff_const.add (contDiff_id.const_smul δ))
  have hwne : ∃ y ∈ ball (0 : ℂ) 1, w y ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ z, z ∈ ball p δ → v z ≠ ⊥ :=
      (ae_restrict_iff' measurableSet_ball).1 (ae_restrict_of_ae_restrict_of_subset hp hne)
    refine (measure_ball_pos volume p hδ).ne' (measure_eq_zero_iff_ae_notMem.2
      (h1.mono fun z hz hzb ↦ hz hzb ?_))
    have e1 : p + δ • (δ⁻¹ • (z - p)) = z := by rw [smul_inv_smul₀ hδ.ne', add_sub_cancel]
    have hy : δ⁻¹ • (z - p) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_eq_norm] at hzb
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_lt_iff₀ hδ,
        mul_one]
      exact hzb
    have h' := hcon _ hy
    simp only [w, e1] at h'
    exact h'
  have hpos := integral_mul_laplacian_nonneg hw hwne hks' hkc hks fun y ↦ h0 _
  set F : ℂ → ℝ := fun z ↦ (v z).toReal * Δ h z
  have e : ∀ y, realExt w y * Δ k y = δ ^ 2 * F (p + δ • y) := by
    intro y
    have e1 : Δ k y = δ ^ 2 * Δ h (p + δ • y) := laplacian_affine hh p δ y
    by_cases hy : y ∈ ball (0 : ℂ) 1
    · rw [realExt, indicator_of_mem hy, e1]
      simp only [w, F]
      ring
    · have h2 : Δ k y = 0 := laplacian_eq_zero_of_notMem_tsupport fun h' ↦ hy (hks h')
      rw [e1] at h2
      have h3 : Δ h (p + δ • y) = 0 :=
        (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hδ.ne')
      rw [realExt, indicator_of_notMem hy, zero_mul]
      simp only [F, h3, mul_zero]
  have hint : Integrable fun y ↦ realExt w y * Δ k y := by
    have h1 : IntegrableOn (fun y ↦ realExt w y * Δ k y) (tsupport k) :=
      (integrableOn_realExt hw hwne hkc hks).mul_continuousOn
        (continuous_laplacian hks').continuousOn hkc
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).1 h1
    by_contra h'
    exact hy (show realExt w y * Δ k y = 0 by
      rw [laplacian_eq_zero_of_notMem_tsupport h', mul_zero])
  have hint' : Integrable fun y ↦ F (p + δ • y) := by
    refine (hint.const_mul (δ ^ 2)⁻¹).congr (ae_of_all _ fun y ↦ ?_)
    beta_reduce
    rw [e, inv_mul_cancel_left₀ (pow_ne_zero _ hδ.ne')]
  have hF : Integrable F := by
    have h1 := (integrable_comp_smul_iff volume (fun y ↦ F (p + y)) hδ.ne').1 hint'
    refine (h1.comp_add_left (-p)).congr (ae_of_all _ fun y ↦ ?_)
    simp only [add_neg_cancel_left]
  refine ⟨hF, hpos.trans_eq ?_⟩
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul,
    Measure.integral_comp_smul volume (fun y ↦ F (p + y)), Complex.finrank_real_complex,
    abs_of_nonneg (by positivity), smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hδ.ne'),
    integral_add_left_eq_self F p]

private lemma laplacian_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (x : ℂ) :
    Δ (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, Δ (g i) x := by
  have h2 : ∀ i, ContDiff ℝ 2 (g i) := fun i ↦ (hg i).of_le (WithTop.coe_le_coe.2 le_top)
  have e : iteratedFDeriv ℝ 2 (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, iteratedFDeriv ℝ 2 (g i) x := by
    rw [iteratedFDeriv_sum fun i _ ↦ h2 i, Finset.sum_apply]
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, e, _root_.sum_apply,
    Finset.sum_add_distrib]

/-- **Positivity** of the Laplacian of a subharmonic function in an open set. -/
private lemma integral_mul_laplacian_open (hΩ : IsOpen Ω) (hv : IsSubharmonicOn Ω v)
    (hne : ∀ᵐ z ∂volume.restrict Ω, v z ≠ ⊥) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hsupp : tsupport g ⊆ Ω) (h0 : ∀ z, 0 ≤ g z) :
    0 ≤ ∫ z, (v z).toReal * Δ g z := by
  have hball : ∀ x ∈ tsupport g, ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ Ω := fun x hx ↦
    Metric.isOpen_iff.1 hΩ x (hsupp hx)
  choose! δ hδ0 hδ using hball
  obtain ⟨t, ht, hcov⟩ := hc.isCompact.elim_nhds_subcover (fun x ↦ ball x (δ x))
    fun x hx ↦ ball_mem_nhds x (hδ0 x hx)
  have hU : tsupport g ⊆ ⋃ i : t, ball (i : ℂ) (δ i) := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport g)
    (fun i : t ↦ ball (i : ℂ) (δ i)) (fun _ ↦ isOpen_ball) hU
  set k : t → ℂ → ℝ := fun i z ↦ f i z * g z
  have hk : ∀ i, ContDiff ℝ ∞ (k i) := fun i ↦ (f i).contMDiff.contDiff.mul hg
  have hsum : g = fun z ↦ ∑ i, k i z := by
    funext z
    by_cases hz : z ∈ tsupport g
    · have h1 := f.sum_eq_one hz
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [k]
      rw [← Finset.sum_mul, h1, one_mul]
    · simp [k, image_eq_zero_of_notMem_tsupport hz]
  have hterm := fun i : t ↦ integral_mul_laplacian_disc hv hne (hδ0 i (ht i i.property))
    (hδ i (ht i i.property)) (hk i)
    ((closure_mono fun z hz ↦ left_ne_zero_of_mul hz).trans (hf i))
    fun z ↦ mul_nonneg (f.nonneg i z) (h0 z)
  have e : ∀ z, (v z).toReal * Δ g z = ∑ i, (v z).toReal * Δ (k i) z := fun z ↦ by
    rw [← Finset.mul_sum, ← laplacian_sum Finset.univ hk, ← hsum]
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]
  exact Finset.sum_nonneg fun i _ ↦ (hterm i).2

/-- For almost every `w`, `u ≠ -∞` almost everywhere on the line `s ↦ (s, w + c s)`. -/
private lemma ae_line_ne_bot {u : ℂ × ℂ → EReal}
    (hne : ∀ᵐ z ∂volume.restrict (bidisc : Set (ℂ × ℂ)), u z ≠ ⊥) (c : ℂ) :
    ∀ᵐ w : ℂ, ∀ᵐ s ∂volume.restrict (lineSet c w), u (s, w + c * s) ≠ ⊥ := by
  have h1 : ∀ᵐ z : ℂ × ℂ, z ∈ (bidisc : Set (ℂ × ℂ)) → u z ≠ ⊥ :=
    (ae_restrict_iff' measurableSet_bidisc).1 hne
  have h2 := (measurePreserving_shear c).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ x : ℂ × ℂ, shear c x.swap ∈ (bidisc : Set (ℂ × ℂ)) → u (shear c x.swap) ≠ ⊥ :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℂ))
      (ν := (volume : Measure ℂ))).quasiMeasurePreserving.ae h2
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with w hw
  rw [ae_restrict_iff' (isOpen_lineSet c w).measurableSet]
  exact hw

/-- The integral of `u ∑ ξ_j ξ̄_k ∂_j ∂̄_k φ` on a line is nonnegative. -/
private lemma integral_line_nonneg {u : ℂ × ℂ → EReal} (hu : IsPlurisubharmonicOn bidisc u)
    (c w : ℂ) (hw : ∀ᵐ s ∂volume.restrict (lineSet c w), u (s, w + c * s) ≠ ⊥)
    (φ : 𝓓(bidisc, ℂ)) (hφ : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ s, ((u (s, w + c * s)).toReal : ℂ) * levi c φ (s, w + c * s) := by
  obtain ⟨h1, h2, h3⟩ := line_test φ c w
  set g : ℂ → ℝ := fun s ↦ (φ (s, w + c * s)).re
  have hg : ContDiff ℝ ∞ g := Complex.reCLM.contDiff.comp h1
  have hgc : HasCompactSupport g := h2.comp_left (g := Complex.re) Complex.zero_re
  have hgs : tsupport g ⊆ lineSet c w :=
    (tsupport_comp_subset Complex.zero_re _).trans h3
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦ (Complex.nonneg_iff.1 (hφ _)).1
  have hφg : (fun s ↦ φ (s, w + c * s)) = Complex.ofRealCLM ∘ g := by
    funext s
    have h := Complex.nonneg_iff.1 (hφ (s, w + c * s))
    exact Complex.ext rfl (by simpa using h.2.symm)
  have hsub : IsSubharmonicOn (lineSet c w) fun s ↦ u (s, w + c * s) := by
    have h := hu.subharmonicOn_line (0, w) (1, c)
    have e : ∀ l : ℂ, ((0, w) : ℂ × ℂ) + l • (1, c) = (l, w + c * l) := fun l ↦ by
      simp [mul_comm]
    simp only [e] at h
    exact h
  have key := integral_mul_laplacian_open (isOpen_lineSet c w) hsub hw hg hgc hgs hg0
  have e : ∀ s, ((u (s, w + c * s)).toReal : ℂ) * levi c φ (s, w + c * s)
      = (((u (s, w + c * s)).toReal * Δ g s / 4 : ℝ) : ℂ) := by
    intro s
    have hφ2 : ContDiff ℝ 2 φ := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have hg2 : ContDiffAt ℝ 2 g s := (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    have hl : Δ (Complex.ofRealCLM ∘ g) s = (Δ g s : ℂ) :=
      hg2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    rw [levi_eq_laplacian_line hφ2, hφg, hl]
    push_cast
    ring
  simp only [e]
  rw [integral_complex_ofReal, integral_div]
  exact Complex.zero_le_real.2 (div_nonneg key (by norm_num))

/-- `i∂∂̄u ≥ 0` for a plurisubharmonic function, `≠ -∞` almost everywhere and locally integrable. -/
theorem IsPlurisubharmonicOn.exists_isSolution {u : ℂ × ℂ → EReal}
    (hu : IsPlurisubharmonicOn ZB.bidisc u)
    (hne : ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≠ ⊥)
    (hi : LocallyIntegrableOn (fun z ↦ (u z).toReal) ZB.bidisc) :
    ∃ Θ : ZB.ClosedPositiveCurrent, ZB.IsSolution Θ fun z ↦ (u z).toReal := by
  have hpos : ∀ (c : ℂ) (φ : 𝓓(bidisc, ℂ)), (∀ z, 0 ≤ φ z) →
      0 ≤ ∫ z in (bidisc : Set (ℂ × ℂ)), ((u z).toReal : ℂ) * levi c φ z := by
    intro c φ hφ
    have hint := integrable_mul_test hi (testLevi c φ)
    have h1 := setIntegral_mul_test (fun z ↦ ((u z).toReal : ℂ)) (testLevi c φ)
    simp only [testLevi_apply] at hint h1
    rw [h1, integral_eq_integral_line hint c]
    exact integral_nonneg_of_ae ((ae_line_ne_bot hne c).mono fun w hw ↦
      integral_line_nonneg hu c w hw φ hφ)
  exact ⟨currentOf hi hpos, isSolution_currentOf hi hpos⟩

/-- **Theorem 1.4** for plurisubharmonic `u ∈ L¹(D²)`: `Θ = i∂∂̄u` is a closed positive current with
a density and slices, and for almost every `z` the integrals of `L[Θ](z)` converge and
`u = Π[u] + L[Θ]`. -/
theorem theorem1_4_psh {u : ℂ × ℂ → EReal} (hu : IsPlurisubharmonicOn ZB.bidisc u)
    (hne : ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≠ ⊥)
    (hi : IntegrableOn (fun z ↦ (u z).toReal) ZB.bidisc) :
    ∃ (Θ : ZB.ClosedPositiveCurrent) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ)
      (κ₁ κ₂ : Kernel ℂ ℂ), ZB.IsSolution Θ (fun z ↦ (u z).toReal) ∧ ZB.IsDensity Θ σ H ∧
      ZB.IsSlicing Θ κ₁ κ₂ ∧ ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)),
        HasCurrentSolution σ H κ₁ z ∧ ((u z).toReal : ℂ) =
          pluriharmonicPart (fun ζ ↦ ((u ζ).toReal : ℂ)) z + currentSolution σ H κ₁ z := by
  obtain ⟨Θ, hΘ⟩ := hu.exists_isSolution hne hi.locallyIntegrableOn
  obtain ⟨σ, H, hH⟩ := Θ.exists_density
  obtain ⟨κ₁, κ₂, hκ⟩ := exists_isSlicing Θ
  exact ⟨Θ, σ, H, κ₁, κ₂, hΘ, hH, hκ, theorem1_4_current hΘ hi hH hκ⟩

end Tesi.Andersson
