/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Defs
public import ZeroSetsBidisk.LogModulus
public import AnalysisToolkit.Complex.Wirtinger.IntegrationByParts
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# The current of a graph (Lemma 3.3)

For `g` holomorphic in the disc, `i∂∂̄ log |z₂ - g(z₁)|` is `π / 2` times the current of
integration on the graph of `g`.

## Implementation notes, Part E

* NOTEBOOK: the thesis takes the limit of `log (|z₂ - g(z₁)|² + ε²)`. Here the translation
  `z₂ = g(z₁) + t` is made for fixed `z₁`: the integral of a derivative in `z₁` of a compactly
  supported function vanishes, which trades `∂_{z₁}` for `-g' ∂_{z₂}`, and in `z₂` the fundamental
  solution `∂∂̄ log |z| = (π / 2) δ₀` applies.
* CORRECTION: the lemma of the thesis omits the constant `π / 2` and the sign `-` of `θ₁₂`.
-/

public section

open MeasureTheory Metric Set Filter Laplacian
open scoped ENNReal Topology ComplexConjugate Distributions Real

namespace Tesi.Growth

namespace GraphCurrent

variable {g : ℂ → ℂ}

/-- `g` extended by `0` outside the disc. -/
private noncomputable def ext (g : ℂ → ℂ) : ℂ → ℂ := ZB.disc.indicator g

private lemma ext_of_mem {x : ℂ} (hx : x ∈ ZB.disc) : ext g x = g x := indicator_of_mem hx g

private lemma isOpen_disc' : IsOpen ZB.disc := isOpen_ball

private lemma ext_eventuallyEq {x : ℂ} (hx : x ∈ ZB.disc) : ext g =ᶠ[𝓝 x] g :=
  eventually_of_mem (isOpen_disc'.mem_nhds hx) fun _ hy ↦ ext_of_mem hy

private lemma measurable_ext (hg : DifferentiableOn ℂ g ZB.disc) : Measurable (ext g) := by
  classical
  exact hg.continuousOn.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
    isOpen_disc'.measurableSet

/-- The change of variables `(x, t) ↦ (x, t + g x)`. -/
private noncomputable def shear (hg : DifferentiableOn ℂ g ZB.disc) : ℂ × ℂ ≃ᵐ ℂ × ℂ where
  toFun p := (p.1, p.2 + ext g p.1)
  invFun p := (p.1, p.2 - ext g p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk
    (measurable_snd.add ((measurable_ext hg).comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk
    (measurable_snd.sub ((measurable_ext hg).comp measurable_fst))

private lemma measurePreserving_shear (hg : DifferentiableOn ℂ g ZB.disc) :
    MeasurePreserving (shear hg) := by
  have h : MeasurePreserving (fun p : ℂ × ℂ ↦ (p.1, p.2 + ext g p.1))
      ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y ↦ y + ext g x)
      (measurable_snd.add ((measurable_ext hg).comp measurable_fst))
      (ae_of_all _ fun x ↦ map_add_right_eq_self volume (ext g x))
  exact h

/-- The projection of the support of a test function of the bidisc on the first coordinate. -/
private lemma fst_tsupport (Φ : 𝓓(ZB.bidisc, ℂ)) :
    IsCompact (Prod.fst '' tsupport Φ) ∧ Prod.fst '' tsupport Φ ⊆ ZB.disc :=
  ⟨Φ.hasCompactSupport.image continuous_fst,
    image_subset_iff.2 fun _ hz ↦ (Φ.tsupport_subset hz).1⟩

private lemma eventually_notMem_tsupport (Φ : 𝓓(ZB.bidisc, ℂ)) {x : ℂ}
    (hx : x ∉ Prod.fst '' tsupport Φ) : ∀ᶠ y in 𝓝 x, ∀ s, (y, s) ∉ tsupport Φ := by
  filter_upwards [(fst_tsupport Φ).1.isClosed.isOpen_compl.mem_nhds hx] with y hy s hs
  exact hy ⟨_, hs, rfl⟩

/-- `a(x) Φ(x, t + g x)` is continuous with compact support. -/
private lemma continuous_sheared (hg : DifferentiableOn ℂ g ZB.disc) {a : ℂ → ℂ}
    (ha : ContinuousOn a ZB.disc) (Φ : 𝓓(ZB.bidisc, ℂ)) :
    Continuous (fun p : ℂ × ℂ ↦ a p.1 * Φ (p.1, p.2 + ext g p.1)) ∧
      HasCompactSupport (fun p : ℂ × ℂ ↦ a p.1 * Φ (p.1, p.2 + ext g p.1)) := by
  obtain ⟨hK, hKd⟩ := fst_tsupport Φ
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1 ∈ ZB.disc
    · have h1 : ContinuousAt (ext g) p.1 :=
        (hg.continuousOn.continuousAt (isOpen_disc'.mem_nhds hp)).congr
          (ext_eventuallyEq hp).symm
      refine ContinuousAt.mul ?_ (Φ.continuous.continuousAt.comp ?_)
      · exact (ha.continuousAt (isOpen_disc'.mem_nhds hp)).comp continuousAt_fst
      · exact continuousAt_fst.prodMk (continuousAt_snd.add (h1.comp continuousAt_fst))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [continuousAt_fst.eventually
        (eventually_notMem_tsupport Φ fun h ↦ hp (hKd h))] with q hq
      rw [image_eq_zero_of_notMem_tsupport (hq _), mul_zero]
  · obtain ⟨R, hR⟩ := (Φ.hasCompactSupport.image continuous_snd).isBounded.subset_closedBall 0
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKd)
    refine HasCompactSupport.intro (hK.prod (isCompact_closedBall (0 : ℂ) (R + M))) fun p hp ↦ ?_
    by_contra h
    have h1 := subset_tsupport _ (right_ne_zero_of_mul h)
    have h2 : p.1 ∈ Prod.fst '' tsupport Φ := ⟨_, h1, rfl⟩
    refine hp ⟨h2, ?_⟩
    have h3 := hR ⟨_, h1, rfl⟩
    rw [mem_closedBall_zero_iff, ext_of_mem (hKd h2)] at h3
    rw [mem_closedBall_zero_iff]
    calc ‖p.2‖ = ‖(p.2 + g p.1) - g p.1‖ := by rw [add_sub_cancel_right]
      _ ≤ R + M := (norm_sub_le _ _).trans (add_le_add h3 (hM _ h2))

/-- `log |t| W(x, t)` is integrable for `W` continuous with compact support. -/
private lemma integrable_log_mul {W : ℂ × ℂ → ℂ} (hW : Continuous W) (hc : HasCompactSupport W) :
    Integrable fun p : ℂ × ℂ ↦ (Real.log ‖p.2‖ : ℂ) * W p := by
  have h : LocallyIntegrable fun p : ℂ × ℂ ↦ (Real.log ‖p.2‖ : ℂ) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have h1 := hK.image continuous_fst
    have h2 := hK.image continuous_snd
    refine IntegrableOn.mono_set (t := (Prod.fst '' K) ×ˢ (Prod.snd '' K)) ?_
      fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    have h3 : IntegrableOn (fun t : ℂ ↦ (Real.log ‖t‖ : ℂ)) (Prod.snd '' K) := by
      have h4 := (ZB.locallyIntegrable_log_norm_sub 0).integrableOn_isCompact h2
      simp only [sub_zero] at h4
      exact h4.ofReal
    have : IsFiniteMeasure (volume.restrict (Prod.fst '' K)) :=
      isFiniteMeasure_restrict.2 h1.measure_lt_top.ne
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h3.comp_snd _
  exact h.integrable_smul_right_of_hasCompactSupport hW hc

private lemma sheared_log (a : ℂ → ℂ) (Φ : 𝓓(ZB.bidisc, ℂ)) (p : ℂ × ℂ) :
    (Real.log ‖p.2 + ext g p.1 - g p.1‖ : ℂ) * (a p.1 * Φ (p.1, p.2 + ext g p.1)) =
      (Real.log ‖p.2‖ : ℂ) * (a p.1 * Φ (p.1, p.2 + ext g p.1)) := by
  by_cases hp : p.1 ∈ ZB.disc
  · rw [ext_of_mem hp, add_sub_cancel_right]
  · have : (p.1, p.2 + ext g p.1) ∉ tsupport Φ := fun h ↦ hp (Φ.tsupport_subset h).1
    rw [image_eq_zero_of_notMem_tsupport this]
    simp

/-- The integral of `log |z₂ - g(z₁)| F`. -/
private noncomputable def I (g : ℂ → ℂ) (F : ℂ × ℂ → ℂ) : ℂ :=
  ∫ z : ℂ × ℂ, (Real.log ‖z.2 - g z.1‖ : ℂ) * F z

private lemma integrable_I (hg : DifferentiableOn ℂ g ZB.disc) {a : ℂ → ℂ}
    (ha : ContinuousOn a ZB.disc) (Φ : 𝓓(ZB.bidisc, ℂ)) :
    Integrable fun z : ℂ × ℂ ↦ (Real.log ‖z.2 - g z.1‖ : ℂ) * (a z.1 * Φ z) := by
  rw [← (measurePreserving_shear hg).integrable_comp_emb (shear hg).measurableEmbedding]
  obtain ⟨h1, h2⟩ := continuous_sheared hg ha Φ
  refine (integrable_log_mul h1 h2).congr (ae_of_all _ fun p ↦ ?_)
  exact (sheared_log a Φ p).symm

private lemma I_eq_shear (hg : DifferentiableOn ℂ g ZB.disc) (F : ℂ × ℂ → ℂ)
    (hF : ∀ x ∉ ZB.disc, ∀ s, F (x, s) = 0) :
    I g F = ∫ p : ℂ × ℂ, (Real.log ‖p.2‖ : ℂ) * F (p.1, p.2 + ext g p.1) := by
  rw [I, ← (measurePreserving_shear hg).integral_comp (shear hg).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change (Real.log ‖p.2 + ext g p.1 - g p.1‖ : ℂ) * F (p.1, p.2 + ext g p.1) = _
  dsimp only
  by_cases hp : p.1 ∈ ZB.disc
  · rw [ext_of_mem hp, add_sub_cancel_right]
  · rw [hF _ hp, mul_zero, mul_zero]

/-- `∂` for `s = -1` and `∂̄` for `s = 1`, in one variable. -/
private noncomputable def D1 (s : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (fderiv ℝ f x 1 + s * Complex.I * fderiv ℝ f x Complex.I) / 2

/-- `∂_j` for `s = -1` and `∂̄_j` for `s = 1`. -/
private noncomputable def D2 (s : ℂ) (j : Fin 2) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (fderiv ℝ f z (ZB.dir j) + s * Complex.I * fderiv ℝ f z (Complex.I • ZB.dir j)) / 2

private lemma D2_neg (j : Fin 2) (f : ℂ × ℂ → ℂ) : D2 (-1) j f = ZB.dz j f := by
  funext z
  simp only [D2, ZB.dz]
  ring

private lemma D2_one (j : Fin 2) (f : ℂ × ℂ → ℂ) : D2 1 j f = ZB.dzbar j f := by
  funext z
  simp only [D2, ZB.dzbar]
  ring

/-- `c` for `s = -1` and `conj c` for `s = 1`. -/
private noncomputable def tw (s c : ℂ) : ℂ := c.re - s * Complex.I * c.im

private lemma tw_neg (c : ℂ) : tw (-1) c = c := by
  rw [tw, neg_one_mul, neg_mul, sub_neg_eq_add, mul_comm, Complex.re_add_im]

private lemma tw_one (c : ℂ) : tw 1 c = conj c := by
  apply Complex.ext <;> simp [tw]

/-- `D2 s j Φ` vanishes off the support of `Φ`. -/
private lemma D2_eq_zero_of_notMem_tsupport (s : ℂ) (j : Fin 2) (Φ : 𝓓(ZB.bidisc, ℂ))
    {z : ℂ × ℂ} (hz : z ∉ tsupport Φ) : D2 s j Φ z = 0 := by
  have : fderiv ℝ Φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  simp [D2, this]

/-- `D2 s j Φ` is a test function. -/
private lemma exists_testFunction_D2 (s : ℂ) (j : Fin 2) (Φ : 𝓓(ZB.bidisc, ℂ)) :
    ∃ Ψ : 𝓓(ZB.bidisc, ℂ), ⇑Ψ = D2 s j Φ := by
  have hD : ∀ z ∉ tsupport Φ, D2 s j Φ z = 0 :=
    fun _ ↦ D2_eq_zero_of_notMem_tsupport s j Φ
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ Φ) := Φ.contDiff.fderiv_right (by simp)
  exact ⟨⟨D2 s j Φ, ((h.clm_apply contDiff_const).add
    (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2,
    HasCompactSupport.intro Φ.hasCompactSupport.isCompact hD,
    (closure_minimal (show Function.support (D2 s j Φ) ⊆ tsupport Φ from
      fun z hz ↦ by_contra fun h ↦ hz (hD z h))
      (isClosed_tsupport Φ)).trans Φ.tsupport_subset⟩, rfl⟩

/-- `a(x) g'(x)`, possibly with `g'` conjugated, is continuous in the disc. -/
private lemma continuousOn_mul_tw_deriv (hg : DifferentiableOn ℂ g ZB.disc) (s : ℂ) {a : ℂ → ℂ}
    (ha : ContinuousOn a ZB.disc) : ContinuousOn (fun x ↦ a x * tw s (deriv g x)) ZB.disc := by
  have hg' : ContinuousOn (deriv g) ZB.disc := (hg.deriv isOpen_disc').continuousOn
  refine ha.mul ?_
  unfold tw
  exact (Complex.continuous_ofReal.comp_continuousOn
    (Complex.continuous_re.comp_continuousOn hg')).sub (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn hg')))

/-- Off the projection of the support of `Φ`, the function `a(x) Φ(x, t + g x)` vanishes
locally. -/
private lemma sheared_eventuallyEq_zero (g a : ℂ → ℂ) (Φ : 𝓓(ZB.bidisc, ℂ)) (t : ℂ) {x : ℂ}
    (hx : x ∉ Prod.fst '' tsupport Φ) :
    (fun y ↦ a y * Φ (y, t + ext g y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [eventually_notMem_tsupport Φ hx] with y hy
  simp only [image_eq_zero_of_notMem_tsupport (hy _), mul_zero]

/-- In the disc, `ext g` can be replaced by `g` in `a(x) Φ(x, t + g x)`. -/
private lemma sheared_eventuallyEq (g a : ℂ → ℂ) (Φ : 𝓓(ZB.bidisc, ℂ)) (t : ℂ) {x : ℂ}
    (hx : x ∈ ZB.disc) :
    (fun y ↦ a y * Φ (y, t + ext g y)) =ᶠ[𝓝 x] fun y ↦ a y * Φ (y, t + g y) := by
  filter_upwards [ext_eventuallyEq (g := g) hx] with y hy
  simp only [hy]

/-- The integral of the derivative `D1 s` of `x ↦ a(x) Φ(x, t + g x)` vanishes. -/
private lemma integral_D1_sheared (hg : DifferentiableOn ℂ g ZB.disc) {s : ℂ} (hs : s ^ 2 = 1)
    {a : ℂ → ℂ} (ha : ContDiffOn ℝ 1 a ZB.disc) (Φ : 𝓓(ZB.bidisc, ℂ)) (t : ℂ) :
    ∫ x, D1 s (fun x ↦ a x * Φ (x, t + ext g x)) x = 0 := by
  obtain ⟨hK, hKd⟩ := fst_tsupport Φ
  set A : ℂ → ℂ := fun x ↦ a x * Φ (x, t + ext g x)
  have hgr : ∀ x ∈ ZB.disc, ContDiffAt ℝ 1 g x := fun x hx ↦
    ((hg.analyticOnNhd isOpen_disc' x hx).contDiffAt (n := 1)).restrict_scalars ℝ
  have hΦ1 : ContDiff ℝ 1 Φ := Φ.contDiff.of_le (by simp)
  have hAC : ContDiff ℝ 1 A := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ZB.disc
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (sheared_eventuallyEq g a Φ t hx)
      exact (ha.contDiffAt (isOpen_disc'.mem_nhds hx)).mul
        (hΦ1.contDiffAt.comp x (contDiffAt_id.prodMk (contDiffAt_const.add (hgr x hx))))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (sheared_eventuallyEq_zero g a Φ t fun h ↦ hx (hKd h))
  have hAs : HasCompactSupport A :=
    HasCompactSupport.intro hK fun x hx ↦ (sheared_eventuallyEq_zero g a Φ t hx).eq_of_nhds
  rcases sq_eq_one_iff.1 hs with h | h
  · have : D1 s A = AnalysisToolkit.dbar A := by
      funext x
      simp only [D1, h, AnalysisToolkit.dbar, one_mul]
      ring
    rw [this]
    exact AnalysisToolkit.integral_dbar_eq_zero hAC hAs
  · have : D1 s A = AnalysisToolkit.dz A := by
      funext x
      simp only [D1, h, AnalysisToolkit.dz]
      ring
    rw [this]
    exact AnalysisToolkit.integral_dz_eq_zero hAC hAs

/-- The chain rule along the graph: `D1 s` of `a(x) Φ(x, t + g x)`. -/
private lemma D1_sheared (hg : DifferentiableOn ℂ g ZB.disc) {s : ℂ} (hs : s ^ 2 = 1)
    {a : ℂ → ℂ} (ha : ContDiffOn ℝ 1 a ZB.disc) (ha0 : ∀ x ∈ ZB.disc, D1 s a x = 0)
    (Φ : 𝓓(ZB.bidisc, ℂ)) (t : ℂ) {x : ℂ} (hx : x ∈ ZB.disc) :
    D1 s (fun x ↦ a x * Φ (x, t + ext g x)) x =
      a x * D2 s 0 Φ (x, t + g x) + a x * tw s (deriv g x) * D2 s 1 Φ (x, t + g x) := by
  have hΦ1 : ContDiff ℝ 1 Φ := Φ.contDiff.of_le (by simp)
  have had : DifferentiableAt ℝ a x :=
    (ha.contDiffAt (isOpen_disc'.mem_nhds hx)).differentiableAt one_ne_zero
  have hgd : HasFDerivAt g
      (deriv g x • ContinuousLinearMap.id ℝ ℂ) x :=
    ((hg.differentiableAt (isOpen_disc'.mem_nhds hx)).hasDerivAt).complexToReal_fderiv
  have hcomp : HasFDerivAt (fun y ↦ Φ (y, t + g y))
      ((fderiv ℝ Φ (x, t + g x)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (deriv g x • ContinuousLinearMap.id ℝ ℂ))) x :=
    ((hΦ1.differentiable one_ne_zero) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hgd.const_add t))
  have hder := (had.hasFDerivAt.mul hcomp).congr_of_eventuallyEq (sheared_eventuallyEq g a Φ t hx)
  set L := fderiv ℝ Φ (x, t + g x) with hL
  have hsplit : ∀ v : ℂ, L (v, deriv g x * v) = L (v, 0) + L (0, deriv g x * v) := by
    intro v
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hlin : ∀ c : ℂ, L (0, c) = c.re • L (0, 1) + c.im • L (0, Complex.I) := by
    intro c
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h0 := ha0 x hx
  simp only [D1] at h0 ⊢
  rw [hder.fderiv]
  have hs' : s ^ 2 * Complex.I ^ 2 = -1 := by rw [hs, Complex.I_sq, one_mul]
  have d0 : ZB.dir 0 = (1, 0) := rfl
  have d1 : ZB.dir 1 = (0, 1) := rfl
  simp only [D2, tw, d0, d1, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    ← hL, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  have hsplit1 := hsplit 1
  rw [mul_one] at hsplit1
  rw [hsplit1, hsplit Complex.I, hlin (deriv g x), hlin (deriv g x * Complex.I)]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.real_smul, Complex.ofReal_neg]
  linear_combination (Φ (x, t + g x)) * h0 +
    (a x * (deriv g x).im * L (0, Complex.I) / 2) * hs'

/-- The integrals of `log |z₂ - g(z₁)|` against a derivative along the graph vanish. -/
private lemma I_tangential (hg : DifferentiableOn ℂ g ZB.disc) {s : ℂ} (hs : s ^ 2 = 1)
    {a : ℂ → ℂ} (ha : ContDiffOn ℝ 1 a ZB.disc) (ha0 : ∀ x ∈ ZB.disc, D1 s a x = 0)
    (Φ : 𝓓(ZB.bidisc, ℂ)) :
    I g (fun z ↦ a z.1 * D2 s 0 Φ z) +
      I g (fun z ↦ a z.1 * tw s (deriv g z.1) * D2 s 1 Φ z) = 0 := by
  have hKd := (fst_tsupport Φ).2
  have hD : ∀ j, ∀ z ∉ tsupport Φ, D2 s j Φ z = 0 :=
    fun j _ ↦ D2_eq_zero_of_notMem_tsupport s j Φ
  obtain ⟨Ψ₀, h₀⟩ := exists_testFunction_D2 s 0 Φ
  obtain ⟨Ψ₁, h₁⟩ := exists_testFunction_D2 s 1 Φ
  have hac := continuousOn_mul_tw_deriv hg s ha.continuousOn
  have hint₀ := integrable_I hg ha.continuousOn Ψ₀
  have hint₁ := integrable_I hg hac Ψ₁
  rw [h₀] at hint₀
  rw [h₁] at hint₁
  set F : ℂ × ℂ → ℂ := fun z ↦
    a z.1 * D2 s 0 Φ z + a z.1 * tw s (deriv g z.1) * D2 s 1 Φ z with hF
  have hsum : I g (fun z ↦ a z.1 * D2 s 0 Φ z) +
      I g (fun z ↦ a z.1 * tw s (deriv g z.1) * D2 s 1 Φ z) = I g F := by
    rw [I, I, I, ← integral_add hint₀ hint₁]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [hF, mul_add]
  have hF0 : ∀ x ∉ ZB.disc, ∀ t, F (x, t) = 0 := by
    intro x hx t
    have : (x, t) ∉ tsupport Φ := fun h ↦ hx (Φ.tsupport_subset h).1
    simp [hF, hD _ _ this]
  rw [hsum, I_eq_shear hg F hF0]
  have hintF : Integrable fun p : ℂ × ℂ ↦
      (Real.log ‖p.2‖ : ℂ) * F (p.1, p.2 + ext g p.1) := by
    have h1 := continuous_sheared hg ha.continuousOn Ψ₀
    have h2 := continuous_sheared hg hac Ψ₁
    rw [h₀] at h1
    rw [h₁] at h2
    refine ((integrable_log_mul h1.1 h1.2).add (integrable_log_mul h2.1 h2.2)).congr
      (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.add_apply, hF, mul_add]
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  simp only [Pi.zero_apply]
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [← integral_D1_sheared hg hs ha Φ t]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change F (x, t + ext g x) = D1 s (fun x ↦ a x * Φ (x, t + ext g x)) x
  by_cases hx : x ∈ ZB.disc
  · rw [D1_sheared hg hs ha ha0 Φ t hx, ext_of_mem hx]
  · rw [hF0 x hx]
    have := (sheared_eventuallyEq_zero g a Φ t fun h ↦ hx (hKd h)).fderiv_eq (𝕜 := ℝ)
    simp [D1, this]

/-- `∫ log |t - c| ∂₂∂̄₂φ(x, t) dm(t) = (π / 2) φ(x, c)`. -/
private lemma integral_log_slice (φ : 𝓓(ZB.bidisc, ℂ)) (x c : ℂ) :
    ∫ t : ℂ, (Real.log ‖t - c‖ : ℂ) * ZB.dz 1 (ZB.dzbar 1 φ) (x, t) =
      (π / 2 : ℝ) * φ (x, c) := by
  set χ : ℂ → ℂ := fun t ↦ φ (x, t) with hχ
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
    φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hχs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (φ.hasCompactSupport.image continuous_snd) fun t ht ↦ ?_
    change φ (x, t) = 0
    exact image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨(x, t), h, rfl⟩
  have hχ2 : ContDiff ℝ 2 χ := hχC.of_le (by simp)
  have hφ2 := ZB.contDiff_two φ
  -- the derivatives of the slice
  have hslice : ∀ f : ℂ × ℂ → ℂ, Differentiable ℝ f → ∀ t v : ℂ,
      fderiv ℝ (fun t ↦ f (x, t)) t v = fderiv ℝ f (x, t) (0, v) := by
    intro f hf t v
    have h : HasFDerivAt (fun t : ℂ ↦ f (x, t))
        ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) t :=
      (hf (x, t)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)
    rw [h.fderiv]
    rfl
  have d1 : ZB.dir 1 = (0, 1) := rfl
  have hbar : AnalysisToolkit.dbar χ = fun t ↦ ZB.dzbar 1 φ (x, t) := by
    funext t
    simp only [AnalysisToolkit.dbar, ZB.dzbar, hχ, d1, Prod.smul_mk, smul_eq_mul,
      mul_one, hslice φ (hφ2.differentiable two_ne_zero)]
    ring_nf
  have hlap : ∀ t, ZB.dz 1 (ZB.dzbar 1 φ) (x, t) = Δ χ t / 4 := by
    intro t
    have h4 := AnalysisToolkit.dz_dbar_eq_laplacian (z := t) hχ2.contDiffAt
    rw [hbar, one_div_mul_eq_div] at h4
    rw [← h4]
    have hb : Differentiable ℝ (ZB.dzbar 1 φ) :=
      (ZB.testDzbar 1 φ).contDiff.differentiable (by simp)
    simp only [AnalysisToolkit.dz, ZB.dz, d1, Prod.smul_mk, smul_eq_mul, mul_one,
      hslice _ hb]
    ring_nf
  have hg : AnalyticOnNhd ℂ (fun t : ℂ ↦ t - c) univ := fun t _ ↦
    analyticAt_id.sub analyticAt_const
  have hord : ∀ u : ℂ, u ≠ c → analyticOrderAt (fun t : ℂ ↦ t - c) u = 0 := fun u hu ↦
    (hg u trivial).analyticOrderAt_eq_zero.2 (sub_ne_zero.2 hu)
  have hordc : analyticOrderAt (fun t : ℂ ↦ t - c) c = 1 := by
    simp
  have hne : ∀ u ∈ (univ : Set ℂ), analyticOrderAt (fun t : ℂ ↦ t - c) u ≠ ⊤ := by
    intro u _
    rcases eq_or_ne u c with rfl | hu
    · rw [hordc]; exact ENat.one_ne_top
    · rw [hord u hu]; exact ENat.zero_ne_top
  have h := ZB.integral_log_norm_mul_laplacian_eq_complex isOpen_univ hg hne hχC hχs
    (subset_univ _)
  have hsum : ∑ᶠ u, (analyticOrderNatAt (fun t : ℂ ↦ t - c) u : ℂ) * χ u = χ c := by
    rw [finsum_eq_single _ c]
    · simp [analyticOrderNatAt, hordc]
    · intro u hu
      simp [analyticOrderNatAt, hord u hu]
  rw [hsum] at h
  simp only [hlap, mul_div_assoc']
  rw [integral_div, h, hχ]
  push_cast
  ring

/-- The value of `I` on a multiple of `∂₂∂̄₂φ`. -/
private lemma I_normal (hg : DifferentiableOn ℂ g ZB.disc) {b : ℂ → ℂ}
    (hb : ContinuousOn b ZB.disc) (φ : 𝓓(ZB.bidisc, ℂ)) :
    I g (fun z ↦ b z.1 * ZB.dz 1 (ZB.dzbar 1 φ) z) =
      (π / 2 : ℝ) * ∫ x in ZB.disc, φ (x, g x) * b x := by
  have hint := integrable_I hg hb (ZB.testDz 1 (ZB.testDzbar 1 φ))
  simp only [ZB.coe_testDz, ZB.coe_testDzbar] at hint
  rw [I, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    ← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    simp only [mul_left_comm _ (b x)]
    rw [integral_const_mul, integral_log_slice]
    ring
  · intro x hx
    have : (x, g x) ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h).1
    rw [image_eq_zero_of_notMem_tsupport this]
    simp

private lemma coeff_eq_I {Θ : ZB.ClosedPositiveCurrent}
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖) (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    Θ.coeff j k φ = I g (ZB.dz j (ZB.dzbar k φ)) := by
  rw [hΘ.coeff_eq]
  exact ZB.setIntegral_mul_test (fun z ↦ (Real.log ‖z.2 - g z.1‖ : ℂ))
    (ZB.testDz j (ZB.testDzbar k φ))

end GraphCurrent

open GraphCurrent in
/-- **Lemma 3.3**: the current of the graph `{(λ, g(λ))}`, with its constant `π / 2` and with the
sign of `θ₁₂` corrected. Points of the graph outside the bidisc do not count, because `φ = 0` there.
-/
theorem lemma3_3 {Θ : ZB.ClosedPositiveCurrent} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖) (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    Θ.coeff j k φ = (Real.pi / 2 : ℝ) *
      ∫ w in ZB.disc, φ (w, g w) * (graphNormal g j w * conj (graphNormal g k w)) := by
  have hopen : IsOpen ZB.disc := isOpen_ball
  have han : AnalyticOnNhd ℂ (deriv g) ZB.disc := (hg.analyticOnNhd hopen).deriv
  have hg'r : ContDiffOn ℝ 1 (deriv g) ZB.disc := fun x hx ↦
    ((han x hx).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hg' : ContinuousOn (deriv g) ZB.disc := hg'r.continuousOn
  have hcg' : ContinuousOn (fun x ↦ conj (deriv g x)) ZB.disc :=
    Complex.continuous_conj.comp_continuousOn hg'
  have h1 : ContDiffOn ℝ 1 (fun _ : ℂ ↦ (1 : ℂ)) ZB.disc := contDiffOn_const
  have h10 : ∀ s : ℂ, ∀ x ∈ ZB.disc, D1 s (fun _ ↦ 1) x = 0 := by
    intro s x _
    simp [D1]
  -- `∂̄g' = 0`
  have hfd : ∀ x ∈ ZB.disc, ∀ v : ℂ, fderiv ℝ (deriv g) x v = deriv (deriv g) x * v := by
    intro x hx v
    rw [((han x hx).differentiableAt.hasDerivAt.complexToReal_fderiv).fderiv]
    simp
  have hbar : ∀ x ∈ ZB.disc, D1 1 (deriv g) x = 0 := by
    intro x hx
    simp only [D1, hfd x hx, one_mul, mul_one]
    linear_combination (deriv (deriv g) x / 2) * Complex.I_sq
  have hsq : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hsq' : (1 : ℂ) ^ 2 = 1 := one_pow 2
  -- commutation of the derivatives
  have hc : ∀ j k : Fin 2, ZB.dz j (ZB.dzbar k φ) = ZB.dzbar k (ZB.dz j φ) := fun j k ↦
    funext fun z ↦ ZB.dz_dzbar_comm (ZB.contDiff_two φ).contDiffAt j k
  have hn0 : graphNormal g 0 = deriv g := by
    funext w
    simp [graphNormal]
  have hn1 : graphNormal g 1 = fun _ ↦ -1 := by
    funext w
    simp [graphNormal]
  have h11 := I_normal hg (b := fun _ ↦ 1) continuousOn_const φ
  simp only [one_mul, mul_one] at h11
  rw [coeff_eq_I hΘ]
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, hn0, hn1]
  · have e1 := I_tangential hg hsq h1 (h10 _) (ZB.testDzbar 0 φ)
    have e2 := I_tangential hg hsq' hg'r hbar (ZB.testDz 1 φ)
    simp only [D2_neg, D2_one, ZB.coe_testDz, ZB.coe_testDzbar, tw_neg, tw_one, one_mul,
      ← hc] at e1 e2
    have e3 := I_normal hg (b := fun x ↦ deriv g x * conj (deriv g x)) (hg'.mul hcg') φ
    rw [← e3]
    linear_combination e1 - e2
  · have e1 := I_tangential hg hsq h1 (h10 _) (ZB.testDzbar 1 φ)
    simp only [D2_neg, ZB.coe_testDzbar, tw_neg, one_mul] at e1
    rw [I_normal hg hg' φ] at e1
    simp only [map_neg, map_one, mul_neg, mul_one, integral_neg]
    linear_combination e1
  · have e1 := I_tangential hg hsq' h1 (h10 _) (ZB.testDz 1 φ)
    simp only [D2_one, ZB.coe_testDz, tw_one, one_mul, ← hc] at e1
    rw [I_normal hg hcg' φ] at e1
    simp only [neg_one_mul, mul_neg, integral_neg]
    linear_combination e1
  · simp only [map_neg, map_one, mul_neg, mul_one, neg_neg]
    exact h11

end Tesi.Growth
