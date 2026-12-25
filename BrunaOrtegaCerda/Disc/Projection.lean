/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Kernel
import OrtegaCerdaMultipliers.ModelKernels

/-!
# Lemma 4.1 and the harmonic Bergman projection `ℙ` (M12, §4.1, pp. 582–583)

See `blueprint/M12_DiscKernels.md`, §3.

* `schur_test_weighted`: the Schur test with a weight `h` (Hölder + Tonelli), for `ℝ≥0∞` kernels.
* `lintegral_inv_normSq_mul_rpow_le`: the Forelli–Rudin integral
  `∫_𝔻 |1 − z ζ̄|⁻² (1 − |ζ|)^{−s} dA(ζ) ≤ 2π/(s(1−s)) (1 − |z|)^{−s}` (`0 < s < 1`), from
  `OC.lintegral_disc_rpow_div_normSq`.
* `BrOC.lemma4_1`: the kernel `|1 − z ζ̄|⁻²` is bounded on `L^p(𝔻)`, `1 < p < ∞`.
* `harmonicProj_bounded`: `ℙ` is bounded on `L^p(𝔻)`, `1 < p < ∞`.
* `isWeakLaplacian_harmonicProj`: `ℙ v` is weakly harmonic for `v ∈ L¹(𝔻)`.
* `integral_harmonicProj_mul_eq`: `ℙ` is symmetric on `L²(𝔻)`.

## Implementation notes

* `schur_test_weighted` is proved via `schur_pointwise` (Hölder step) and
  `schur_test_weighted_of_measurable`; `a.e.` representatives are used for `F`, `u`, `w`, `v`
  (`harmonicProj_congr_ae`) since `MemLp` here does not carry a measurable representative.
* Symmetry (§2.7) uses `integrable_harmonicBergmanKernel_mul` (Fubini on `𝔻 × 𝔻`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- The pointwise Hölder step of the weighted Schur test. -/
theorem schur_pointwise {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {k : X → ℝ≥0∞} (hk : Measurable k) {h : X → ℝ≥0∞} (hh : Measurable h)
    (h0 : ∀ᵐ y ∂ν, h y ≠ 0) (htop : ∀ᵐ y ∂ν, h y ≠ ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    {A : ℝ≥0∞} {hx : ℝ≥0∞} (hA : ∫⁻ y, k y * h y ^ q ∂ν ≤ A * hx ^ q) {F : X → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ y, k y * F y ∂ν) ^ p ≤
      A ^ (p / q) * hx ^ p * ∫⁻ y, k y * F y ^ p * (h y ^ p)⁻¹ ∂ν := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hinv' : q⁻¹ + p⁻¹ = 1 := by rw [add_comm]; exact hinv
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
    (f := fun y => k y ^ q⁻¹ * h y) (g := fun y => k y ^ p⁻¹ * F y * (h y)⁻¹)
    (((hk.pow_const _).mul hh).aemeasurable)
    ((((hk.pow_const _).mul hF).mul hh.inv).aemeasurable)
  have e1 : ∀ᵐ y ∂ν, ((fun y => k y ^ q⁻¹ * h y) * fun y => k y ^ p⁻¹ * F y * (h y)⁻¹) y
      = k y * F y := by
    filter_upwards [h0, htop] with y h0 ht
    simp only [Pi.mul_apply]
    calc k y ^ q⁻¹ * h y * (k y ^ p⁻¹ * F y * (h y)⁻¹)
        = (k y ^ q⁻¹ * k y ^ p⁻¹) * F y * (h y * (h y)⁻¹) := by ring
      _ = k y * F y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.2 hq0.le) (inv_nonneg.2 hp0.le), hinv',
          ENNReal.rpow_one, ENNReal.mul_inv_cancel h0 ht, mul_one]
  have e2 : ∀ y, (k y ^ q⁻¹ * h y) ^ q = k y * h y ^ q := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne',
      ENNReal.rpow_one]
  have e3 : ∀ y, (k y ^ p⁻¹ * F y * (h y)⁻¹) ^ p = k y * F y ^ p * (h y ^ p)⁻¹ := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.inv_rpow]
  rw [lintegral_congr_ae e1] at hH
  simp only [e2, e3] at hH
  calc (∫⁻ y, k y * F y ∂ν) ^ p
      ≤ ((∫⁻ y, k y * h y ^ q ∂ν) ^ (1 / q) *
          (∫⁻ y, k y * F y ^ p * (h y ^ p)⁻¹ ∂ν) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = (∫⁻ y, k y * h y ^ q ∂ν) ^ (p / q) * ∫⁻ y, k y * F y ^ p * (h y ^ p)⁻¹ ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_eq_div, one_div_mul_eq_div, div_self hp0.ne', ENNReal.rpow_one]
    _ ≤ (A * hx ^ q) ^ (p / q) * ∫⁻ y, k y * F y ^ p * (h y ^ p)⁻¹ ∂ν := by
        gcongr
    _ = A ^ (p / q) * hx ^ p * ∫⁻ y, k y * F y ^ p * (h y ^ p)⁻¹ ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp0.le hq0.le), ← ENNReal.rpow_mul,
          mul_div_cancel₀ _ hq0.ne']

/-- The weighted Schur test for a measurable function `F`. -/
theorem schur_test_weighted_of_measurable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {h : X → ℝ≥0∞}
    (hh : Measurable h) (h0 : ∀ᵐ x ∂ν, h x ≠ 0) (htop : ∀ᵐ x ∂ν, h x ≠ ∞) {p q : ℝ}
    (hpq : p.HolderConjugate q) {A B : ℝ≥0∞}
    (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y * h y ^ q ∂ν ≤ A * h x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h x ^ p ∂ν ≤ B * h y ^ p) {F : X → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, (∫⁻ y, k x y * F y ∂ν) ^ p ∂ν ≤ A ^ (p / q) * B * ∫⁻ x, F x ^ p ∂ν := by
  have hp0 : 0 < p := hpq.pos
  have hky : ∀ x, Measurable (k x) := fun x => hk.of_uncurry_left
  have hkx : ∀ y, Measurable fun x => k x y := fun y => hk.of_uncurry_right
  set c : X → ℝ≥0∞ := fun y => F y ^ p * (h y ^ p)⁻¹ with hc
  have hcm : Measurable c := (hF.pow_const _).mul (hh.pow_const _).inv
  have hG : Measurable fun q' : X × X => h q'.1 ^ p * (k q'.1 q'.2 * c q'.2) :=
    ((hh.comp measurable_fst).pow_const _).mul (hk.mul (hcm.comp measurable_snd))
  have step1 : ∫⁻ x, (∫⁻ y, k x y * F y ∂ν) ^ p ∂ν ≤
      ∫⁻ x, A ^ (p / q) * (h x ^ p * ∫⁻ y, k x y * c y ∂ν) ∂ν := by
    refine lintegral_mono_ae (hA.mono fun x hx => ?_)
    have := schur_pointwise (hky x) hh h0 htop hpq hx hF
    calc _ ≤ _ := this
      _ = _ := by
        rw [mul_assoc]
        simp only [hc, mul_assoc]
  have hGm : Measurable fun x => ∫⁻ y, h x ^ p * (k x y * c y) ∂ν := hG.lintegral_prod_right'
  have step2 : ∫⁻ x, A ^ (p / q) * (h x ^ p * ∫⁻ y, k x y * c y ∂ν) ∂ν =
      A ^ (p / q) * ∫⁻ y, (∫⁻ x, k x y * h x ^ p ∂ν) * c y ∂ν := by
    rw [lintegral_const_mul _ (by
      have : (fun x => h x ^ p * ∫⁻ y, k x y * c y ∂ν) =
          fun x => ∫⁻ y, h x ^ p * (k x y * c y) ∂ν :=
        funext fun x => (lintegral_const_mul _ ((hky x).mul hcm)).symm
      rw [this]; exact hGm)]
    congr 1
    calc ∫⁻ x, h x ^ p * ∫⁻ y, k x y * c y ∂ν ∂ν
        = ∫⁻ x, ∫⁻ y, h x ^ p * (k x y * c y) ∂ν ∂ν := by
          refine lintegral_congr fun x => ?_
          exact (lintegral_const_mul _ ((hky x).mul hcm)).symm
      _ = ∫⁻ y, ∫⁻ x, h x ^ p * (k x y * c y) ∂ν ∂ν := lintegral_lintegral_swap hG.aemeasurable
      _ = ∫⁻ y, (∫⁻ x, k x y * h x ^ p ∂ν) * c y ∂ν := by
          refine lintegral_congr fun y => ?_
          calc ∫⁻ x, h x ^ p * (k x y * c y) ∂ν = ∫⁻ x, (k x y * h x ^ p) * c y ∂ν :=
                lintegral_congr fun x => by ring
            _ = _ := lintegral_mul_const _ ((hkx y).mul (hh.pow_const _))
  have step3 : ∫⁻ y, (∫⁻ x, k x y * h x ^ p ∂ν) * c y ∂ν ≤ B * ∫⁻ y, F y ^ p ∂ν := by
    rw [← lintegral_const_mul _ (hF.pow_const _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hB, h0, htop] with y hy hy0 hyt
    have hpos : h y ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hy0) hyt).ne'
    have htp : h y ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hyt
    calc (∫⁻ x, k x y * h x ^ p ∂ν) * c y ≤ (B * h y ^ p) * c y := by gcongr
      _ = B * F y ^ p := by
        simp only [hc]
        rw [mul_assoc, mul_comm (h y ^ p), mul_assoc, ENNReal.inv_mul_cancel hpos htp, mul_one]
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ A ^ (p / q) * (B * ∫⁻ y, F y ^ p ∂ν) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- **Weighted Schur test.** Let `k ≥ 0` be a measurable kernel on a `σ`-finite (s-finite) measure
space, `h` a weight with `0 < h < ∞` a.e., `p, q` conjugate exponents, and
`∫ k(x, y) h(y)^q dν(y) ≤ A h(x)^q`, `∫ k(x, y) h(x)^p dν(x) ≤ B h(y)^p` (a.e.).  Then
`∫ (∫ k(x, y) F(y) dν(y))^p dν(x) ≤ A^{p/q} B ∫ F^p dν`. -/
theorem schur_test_weighted {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {h : X → ℝ≥0∞} (hh : Measurable h)
    (h0 : ∀ᵐ x ∂ν, h x ≠ 0) (htop : ∀ᵐ x ∂ν, h x ≠ ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y * h y ^ q ∂ν ≤ A * h x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h x ^ p ∂ν ≤ B * h y ^ p) {F : X → ℝ≥0∞}
    (hF : AEMeasurable F ν) :
    ∫⁻ x, (∫⁻ y, k x y * F y ∂ν) ^ p ∂ν ≤ A ^ (p / q) * B * ∫⁻ x, F x ^ p ∂ν := by
  have hT : (fun x ↦ ∫⁻ y, k x y * F y ∂ν) = fun x ↦ ∫⁻ y, k x y * hF.mk F y ∂ν := by
    funext x
    exact lintegral_congr_ae (hF.ae_eq_mk.mono fun y hy => by simp only [hy])
  have hT2 : ∫⁻ x, F x ^ p ∂ν = ∫⁻ x, hF.mk F x ^ p ∂ν :=
    lintegral_congr_ae (hF.ae_eq_mk.mono fun y hy => by simp only [hy])
  rw [hT2]
  have hT3 : ∫⁻ x, (∫⁻ y, k x y * F y ∂ν) ^ p ∂ν =
      ∫⁻ x, (∫⁻ y, k x y * hF.mk F y ∂ν) ^ p ∂ν :=
    lintegral_congr fun x => by rw [congrFun hT x]
  rw [hT3]
  exact schur_test_weighted_of_measurable hk hh h0 htop hpq hA hB hF.measurable_mk

/-- The pointwise rewriting used for the Forelli–Rudin integrals. -/
theorem ofReal_inv_sq_mul_ofReal {z ζ : ℂ} {X : ℝ} :
    ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal X =
      ENNReal.ofReal (X / ‖1 - conj z * ζ‖ ^ 2) := by
  have h1 : 1 - conj z * ζ = conj (1 - z * conj ζ) := by simp [mul_comm]
  rw [← ENNReal.ofReal_mul (by positivity), h1, Complex.norm_conj, inv_pow, div_eq_mul_inv,
    mul_comm]

/-- **Forelli–Rudin** (the case needed for Lemma 4.1): for `0 < s < 1` and `z ∈ 𝔻`,
`∫_𝔻 |1 − z ζ̄|⁻² (1 − |ζ|)^{−s} dA(ζ) ≤ 2π/(s(1−s)) (1 − |z|)^{−s}`. -/
theorem lintegral_inv_normSq_mul_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ∈ disc) :
    ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s)) ≤
      ENNReal.ofReal (2 * Real.pi / (s * (1 - s))) * ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) := by
  have hs : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  calc ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) *
        ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s))
      = ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s) / ‖1 - conj z * ζ‖ ^ 2) :=
        lintegral_congr fun ζ => ofReal_inv_sq_mul_ofReal
    _ ≤ ENNReal.ofReal (2 * Real.pi / (s * (1 - s)) * (1 - ‖z‖) ^ (-s)) :=
        OC.lintegral_disc_rpow_div_normSq hs0 hs1 hz
    _ = _ := ENNReal.ofReal_mul (div_nonneg (by positivity) hs.le)

/-- The same Forelli–Rudin bound, integrating in the first variable. -/
theorem lintegral_inv_normSq_mul_rpow_le' {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ζ : ℂ}
    (hζ : ζ ∈ disc) :
    ∫⁻ z in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) ≤
      ENNReal.ofReal (2 * Real.pi / (s * (1 - s))) * ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s)) := by
  have hs : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  calc ∫⁻ z in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) *
        ENNReal.ofReal ((1 - ‖z‖) ^ (-s))
      = ∫⁻ z in disc, ENNReal.ofReal ((1 - ‖z‖) ^ (-s) / ‖1 - conj ζ * z‖ ^ 2) := by
        refine lintegral_congr fun z => ?_
        rw [ofReal_inv_sq_mul_ofReal]
        have : ‖1 - conj z * ζ‖ = ‖1 - conj ζ * z‖ := by
          rw [← Complex.norm_conj (1 - conj ζ * z)]; simp [mul_comm]
        rw [this]
    _ ≤ ENNReal.ofReal (2 * Real.pi / (s * (1 - s)) * (1 - ‖ζ‖) ^ (-s)) :=
        OC.lintegral_disc_rpow_div_normSq hs0 hs1 hζ
    _ = _ := ENNReal.ofReal_mul (div_nonneg (by positivity) hs.le)

end Disc

/-- **Lemma 4.1** (p. 582). The kernel `|1 − z ζ̄|⁻²` defines a bounded integral operator on
`L^p(𝔻)`, `1 < p < ∞`: there is `C` with
`∫_𝔻 (∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ))^p dA(z) ≤ C ∫_𝔻 F^p dA` for every measurable `F ≥ 0`. -/
theorem lemma4_1 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℂ → ℝ≥0∞, AEMeasurable F (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, F z ^ p := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  set s₁ : ℝ := 1 / (2 * p) with hs₁
  set s₂ : ℝ := 1 / (2 * q) with hs₂
  set a : ℝ := 1 / (2 * p * q) with ha
  have hs₁0 : 0 < s₁ := by positivity
  have hs₂0 : 0 < s₂ := by positivity
  have hpqe : q + p = p * q := by
    have := hinv
    field_simp at this
    linarith
  have hsum : s₁ + s₂ = 1 / 2 := by
    rw [hs₁, hs₂]; field_simp; linarith
  have hs₁1 : s₁ < 1 := by linarith
  have hs₂1 : s₂ < 1 := by linarith
  have hs₁a : a * q = s₁ := by rw [ha, hs₁]; field_simp
  have hs₂a : a * p = s₂ := by rw [ha, hs₂]; field_simp
  set k : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦ ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) with hk
  set h : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ (-a)) with hh
  have hkm : Measurable (Function.uncurry k) := by
    unfold Function.uncurry
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hhm : Measurable h := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hpow : ∀ ζ ∈ disc, ∀ t : ℝ, 0 ≤ t → h ζ ^ t = ENNReal.ofReal ((1 - ‖ζ‖) ^ (-(a * t))) := by
    intro ζ hζ t ht
    have h1 : 0 < 1 - ‖ζ‖ := by linarith [OC.norm_lt_one_of_mem_disc hζ]
    simp only [hh]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1.le _) ht, ← Real.rpow_mul h1.le]
    congr 2
    ring
  have hmem : ∀ᵐ x ∂(volume.restrict disc), x ∈ disc :=
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx ↦ hx)
  have hh0 : ∀ᵐ x ∂(volume.restrict disc), h x ≠ 0 := by
    filter_upwards [hmem] with x hx
    have h1 : 0 < 1 - ‖x‖ := by linarith [OC.norm_lt_one_of_mem_disc hx]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h1 _)).ne'
  have hhtop : ∀ᵐ x ∂(volume.restrict disc), h x ≠ ∞ :=
    Eventually.of_forall fun x ↦ ENNReal.ofReal_ne_top
  have hA : ∀ᵐ x ∂(volume.restrict disc), ∫⁻ y, k x y * h y ^ q ∂(volume.restrict disc) ≤
      ENNReal.ofReal (2 * Real.pi / (s₁ * (1 - s₁))) * h x ^ q := by
    filter_upwards [hmem] with x hx
    rw [hpow x hx q hq0.le, hs₁a]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_))
      (Disc.lintegral_inv_normSq_mul_rpow_le hs₁0 hs₁1 hx)
    simp only [hk]
    rw [hpow y hy q hq0.le, hs₁a]
  have hB : ∀ᵐ y ∂(volume.restrict disc), ∫⁻ x, k x y * h x ^ p ∂(volume.restrict disc) ≤
      ENNReal.ofReal (2 * Real.pi / (s₂ * (1 - s₂))) * h y ^ p := by
    filter_upwards [hmem] with y hy
    rw [hpow y hy p hp0.le, hs₂a]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_))
      (Disc.lintegral_inv_normSq_mul_rpow_le' hs₂0 hs₂1 hy)
    simp only [hk]
    rw [hpow x hx p hp0.le, hs₂a]
  have hpos1 : 0 ≤ 2 * Real.pi / (s₁ * (1 - s₁)) := by
    have : 0 < 1 - s₁ := by linarith
    positivity
  have hpos2 : 0 ≤ 2 * Real.pi / (s₂ * (1 - s₂)) := by
    have : 0 < 1 - s₂ := by linarith
    positivity
  refine ⟨(2 * Real.pi / (s₁ * (1 - s₁))) ^ (p / q) * (2 * Real.pi / (s₂ * (1 - s₂))),
    mul_nonneg (Real.rpow_nonneg hpos1 _) hpos2, fun F hF ↦ ?_⟩
  have := Disc.schur_test_weighted hkm hhm hh0 hhtop hpq hA hB hF
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos1 _),
    ← ENNReal.ofReal_rpow_of_nonneg hpos1 (div_nonneg hp0.le hq0.le)]
  exact this

namespace Disc

/-- The kernel of `ℙ` is measurable. -/
theorem measurable_harmonicBergmanKernel :
    Measurable (Function.uncurry harmonicBergmanKernel) := by
  unfold harmonicBergmanKernel Function.uncurry
  fun_prop

/-- The kernel of `ℙ` is symmetric. -/
theorem harmonicBergmanKernel_comm (z ζ : ℂ) :
    harmonicBergmanKernel z ζ = harmonicBergmanKernel ζ z := by
  have h : 1 - conj z * ζ = conj (1 - conj ζ * z) := by simp [mul_comm]
  unfold harmonicBergmanKernel
  rw [h, ← map_inv₀, ← map_pow, Complex.conj_re]

/-- `|P(z, ζ)| ≤ 2 |1 − ζ̄ z|⁻² + 1`. -/
theorem abs_harmonicBergmanKernel_le_aux (z ζ : ℂ) :
    |harmonicBergmanKernel z ζ| ≤ 2 * ‖1 - conj ζ * z‖⁻¹ ^ 2 + 1 := by
  unfold harmonicBergmanKernel
  have h1 : |((1 - conj ζ * z)⁻¹ ^ 2).re| ≤ ‖1 - conj ζ * z‖⁻¹ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow, norm_inv]
  calc |2 * ((1 - conj ζ * z)⁻¹ ^ 2).re - 1|
      ≤ |2 * ((1 - conj ζ * z)⁻¹ ^ 2).re| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_one]
      have : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [this]
      linarith

/-- `|P(z, ζ)| ≤ 6 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻`. -/
theorem abs_harmonicBergmanKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |harmonicBergmanKernel z ζ| ≤ 6 * ‖1 - z * conj ζ‖⁻¹ ^ 2 := by
  have h := abs_harmonicBergmanKernel_le_aux z ζ
  have hw : ‖1 - z * conj ζ‖ = ‖1 - conj ζ * z‖ := by rw [mul_comm]
  have hpos := OC.norm_one_sub_conj_mul_pos hζ hz
  have hle : ‖1 - conj ζ * z‖ ≤ 2 := by
    have := OC.norm_one_sub_conj_mul_le ζ z
    have h1 := OC.norm_lt_one_of_mem_disc hz
    have h2 := OC.norm_lt_one_of_mem_disc hζ
    nlinarith [norm_nonneg z, norm_nonneg ζ]
  have h4 : 1 ≤ 4 * ‖1 - conj ζ * z‖⁻¹ ^ 2 := by
    have : (2 : ℝ)⁻¹ ≤ ‖1 - conj ζ * z‖⁻¹ := inv_anti₀ hpos hle
    nlinarith
  rw [hw]
  linarith

/-- For `|z| ≤ r < 1` and `|ζ| ≤ 1`, `|P(z, ζ)| ≤ 2/(1 − r)² + 1`. -/
theorem abs_harmonicBergmanKernel_le_of_norm_le {r : ℝ} (hr : r < 1) {z ζ : ℂ} (hz : ‖z‖ ≤ r)
    (hζ : ‖ζ‖ ≤ 1) : |harmonicBergmanKernel z ζ| ≤ 2 / (1 - r) ^ 2 + 1 := by
  have h := abs_harmonicBergmanKernel_le_aux z ζ
  have hD := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
  have hr0 : 0 < 1 - r := by linarith
  have hD' : 1 - r ≤ ‖1 - conj ζ * z‖ := by
    nlinarith [norm_nonneg z, norm_nonneg ζ]
  have : ‖1 - conj ζ * z‖⁻¹ ^ 2 ≤ ((1 - r)⁻¹) ^ 2 := by
    exact pow_le_pow_left₀ (inv_nonneg.2 (hr0.trans_le hD').le) (inv_anti₀ hr0 hD') 2
  calc _ ≤ _ := h
    _ ≤ 2 * ((1 - r)⁻¹) ^ 2 + 1 := by linarith
    _ = _ := by rw [inv_pow]; ring

/-- `P(·, ζ)` is harmonic where `1 − ζ̄ z ≠ 0` (in particular on a neighbourhood of the closed
disc when `ζ ∈ 𝔻`). -/
theorem harmonicOnNhd_harmonicBergmanKernel (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ harmonicBergmanKernel z ζ)
      {z | 1 - conj ζ * z ≠ 0} := by
  intro z hz
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - conj ζ * z) z := by fun_prop
  have hG : AnalyticAt ℂ (fun z : ℂ ↦ 2 * (1 - conj ζ * z)⁻¹ ^ 2 - 1) z :=
    (analyticAt_const.mul ((h1.inv hz).pow 2)).sub analyticAt_const
  have := hG.harmonicAt_re
  convert this using 2
  simp [harmonicBergmanKernel]

/-- `ℙ v` is strongly measurable when `v` is a.e. strongly measurable on `𝔻`. -/
theorem stronglyMeasurable_harmonicProj {v : ℂ → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict disc)) :
    StronglyMeasurable (harmonicProj v) := by
  have hmk := hv.stronglyMeasurable_mk
  have h : harmonicProj v = fun z ↦ Real.pi⁻¹ *
      ∫ ζ, hv.mk v ζ * harmonicBergmanKernel z ζ ∂(volume.restrict disc) := by
    funext z
    unfold harmonicProj
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hv.ae_eq_mk] with ζ hζ
    rw [hζ]
  rw [h]
  refine StronglyMeasurable.const_mul ?_ _
  have : StronglyMeasurable fun q : ℂ × ℂ ↦ hv.mk v q.2 * harmonicBergmanKernel q.1 q.2 :=
    (hmk.comp_measurable measurable_snd).mul measurable_harmonicBergmanKernel.stronglyMeasurable
  exact this.integral_prod_right'

/-- `ℙ v` is determined by the a.e. class of `v` on `𝔻`. -/
theorem harmonicProj_congr_ae {u v : ℂ → ℝ} (h : u =ᵐ[volume.restrict disc] v) :
    harmonicProj u = harmonicProj v := by
  funext z
  unfold harmonicProj
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with ζ hζ
  rw [hζ]

/-- Local bound `|ℙ v(x)| ≲_r ‖v‖_{L¹(𝔻)}` for `|x| ≤ r < 1`. -/
theorem abs_harmonicProj_le {v : ℂ → ℝ} (hv : IntegrableOn v disc) {r : ℝ} (hr : r < 1) {x : ℂ}
    (hx : ‖x‖ ≤ r) :
    |harmonicProj v x| ≤ Real.pi⁻¹ * (2 / (1 - r) ^ 2 + 1) * ∫ ζ in disc, |v ζ| := by
  unfold harmonicProj
  rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  have hM : ∫ ζ in disc, (2 / (1 - r) ^ 2 + 1) * |v ζ| =
      (2 / (1 - r) ^ 2 + 1) * ∫ ζ in disc, |v ζ| := integral_const_mul _ _
  rw [← hM]
  refine norm_integral_le_of_norm_le (hv.abs.const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ζ hζ ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_harmonicBergmanKernel_le_of_norm_le hr hx (OC.norm_lt_one_of_mem_disc hζ).le)
    (abs_nonneg _)

/-- Almost every point of `ℂ × 𝔻` has second coordinate in `𝔻`. -/
theorem ae_snd_mem_disc :
    ∀ᵐ q ∂((volume : Measure ℂ).prod (volume.restrict disc)), q.2 ∈ disc :=
  QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_restrict_mem measurableSet_ball)

/-- `ℙ v` is weakly harmonic for measurable `v ∈ L¹(𝔻)`. -/
theorem isWeakLaplacian_harmonicProj_of_measurable {v : ℂ → ℝ} (hvm : Measurable v)
    (hv : IntegrableOn v disc) : IsWeakLaplacian disc (harmonicProj v) 0 := by
  set ν : Measure ℂ := volume.restrict disc
  have hsm := stronglyMeasurable_harmonicProj hvm.aestronglyMeasurable
  refine ⟨?_, fun Φ hΦ ↦ ?_⟩
  · rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
    intro k hk hkc
    obtain ⟨r, hr, hkr⟩ := exists_subset_closedBall_of_subset_disc hkc.isClosed hk
    refine Measure.integrableOn_of_bounded (M := Real.pi⁻¹ * (2 / (1 - r) ^ 2 + 1) *
      ∫ ζ in disc, |v ζ|) hkc.measure_lt_top.ne hsm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hkc.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_harmonicProj_le hv hr (mem_closedBall_zero_iff.1 (hkr hx))
  · obtain ⟨hΦs, hΦc, hΦt⟩ := hΦ
    have hΦ2 : ContDiff ℝ 2 Φ := hΦs.of_le (by norm_cast)
    obtain ⟨r, hr, htr⟩ := exists_subset_closedBall_of_subset_disc (isClosed_tsupport Φ) hΦt
    set L : ℂ → ℝ := Δ Φ with hL
    have hLc : Continuous L := OC.continuous_laplacian hΦ2
    have hLs : HasCompactSupport L := OC.hasCompactSupport_laplacian hΦc
    have hLt : tsupport L ⊆ closedBall 0 r := (OC.tsupport_laplacian_subset Φ).trans htr
    have hLi : Integrable L := hLc.integrable_of_hasCompactSupport hLs
    set M : ℝ := 2 / (1 - r) ^ 2 + 1
    set F : ℂ × ℂ → ℝ := fun q ↦ v q.2 * harmonicBergmanKernel q.1 q.2 * L q.1 with hF
    have hFm : Measurable F :=
      ((hvm.comp measurable_snd).mul measurable_harmonicBergmanKernel).mul
        (hLc.measurable.comp measurable_fst)
    have hB : Integrable (fun q : ℂ × ℂ ↦ M * (|L q.1| * |v q.2|)) (volume.prod ν) :=
      (hLi.abs.mul_prod hv.abs).const_mul M
    have hFi : Integrable F (volume.prod ν) := by
      refine hB.mono' hFm.aestronglyMeasurable ?_
      have hae : ∀ᵐ q ∂(volume.prod ν), q.2 ∈ disc := ae_snd_mem_disc
      filter_upwards [hae] with q hq
      rw [Real.norm_eq_abs]
      by_cases hx : ‖q.1‖ ≤ r
      · have h1 := abs_harmonicBergmanKernel_le_of_norm_le hr hx
          (OC.norm_lt_one_of_mem_disc hq).le
        simp only [hF, abs_mul]
        calc |v q.2| * |harmonicBergmanKernel q.1 q.2| * |L q.1|
            ≤ |v q.2| * M * |L q.1| := by gcongr
          _ = _ := by ring
      · have : L q.1 = 0 := by
          by_contra h0
          exact hx (mem_closedBall_zero_iff.1 (hLt (subset_tsupport _ h0)))
        simp [hF, this]
    have hlhs : ∫ x, harmonicProj v x * L x =
        Real.pi⁻¹ * ∫ x, ∫ ζ, F (x, ζ) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [harmonicProj, hF]
      rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
    have hFi' : Integrable (Function.uncurry fun x ζ ↦ F (x, ζ)) (volume.prod ν) := hFi
    rw [hlhs, integral_integral_swap hFi']
    have hzero : ∀ᵐ ζ ∂ν, ∫ x, F (x, ζ) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hΩ : IsOpen {x : ℂ | 1 - conj ζ * x ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
      have hdΩ : disc ⊆ {x : ℂ | 1 - conj ζ * x ≠ 0} :=
        fun x hx ↦ OC.one_sub_conj_mul_ne_zero_of_mem hζ hx
      have h0 := OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd hΩ
        (harmonicOnNhd_harmonicBergmanKernel ζ) hΦ2 hΦc (hΦt.trans hdΩ)
      have : ∀ x, F (x, ζ) = v ζ * (harmonicBergmanKernel x ζ * L x) := fun x ↦ by
        simp only [hF, hL]; ring
      simp only [this]
      rw [integral_const_mul, h0, mul_zero]
    rw [integral_eq_zero_of_ae hzero]
    simp

/-- For `v ∈ L¹(𝔻)`, `ℙ v` is weakly harmonic on `𝔻` (Fubini and `∫ P(·, ζ) ΔΦ = 0`). -/
theorem isWeakLaplacian_harmonicProj {v : ℂ → ℝ} (hv : IntegrableOn v disc) :
    IsWeakLaplacian disc (harmonicProj v) 0 := by
  have hvm := hv.aestronglyMeasurable
  rw [harmonicProj_congr_ae hvm.ae_eq_mk]
  exact isWeakLaplacian_harmonicProj_of_measurable hvm.stronglyMeasurable_mk.measurable
    (hv.congr_fun_ae hvm.ae_eq_mk)


/-- Pointwise bound `|ℙ v(z)| ≲ ∫ |1 − z ζ̄|⁻² |v(ζ)|`. -/
theorem enorm_harmonicProj_le (v : ℂ → ℝ) {z : ℂ} (hz : z ∈ disc) :
    ‖harmonicProj v z‖ₑ ≤ ENNReal.ofReal (6 / Real.pi) *
      ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ := by
  unfold harmonicProj
  rw [eNorm_mul]
  have h1 : ‖Real.pi⁻¹‖ₑ = ENNReal.ofReal Real.pi⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by positivity)]
  rw [h1]
  have h2 : ‖∫ ζ in disc, v ζ * harmonicBergmanKernel z ζ‖ₑ ≤
      ENNReal.ofReal 6 * ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
    rw [eNorm_mul]
    have := abs_harmonicBergmanKernel_le hz hζ
    have h3 : ‖harmonicBergmanKernel z ζ‖ₑ ≤ ENNReal.ofReal (6 * ‖1 - z * conj ζ‖⁻¹ ^ 2) := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal this
    rw [ENNReal.ofReal_mul (by norm_num)] at h3
    calc ‖v ζ‖ₑ * ‖harmonicBergmanKernel z ζ‖ₑ ≤ ‖v ζ‖ₑ * (ENNReal.ofReal 6 *
        ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2)) := by gcongr
      _ = ENNReal.ofReal 6 * (ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ) := by ring
  calc ENNReal.ofReal Real.pi⁻¹ * ‖∫ ζ in disc, v ζ * harmonicBergmanKernel z ζ‖ₑ
      ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal 6 *
        ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- **`ℙ` is bounded on `L^p(𝔻)`, `1 < p < ∞`** (p. 582, after Lemma 4.1). -/
theorem harmonicProj_bounded {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℝ, MemLp v (ENNReal.ofReal p) (volume.restrict disc) →
      MemLp (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ∧
        eLpNorm (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ≤
          ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal p) (volume.restrict disc) := by
  obtain ⟨C₁, hC₁, hC⟩ := lemma4_1 hp
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨6 / Real.pi * C₁ ^ (1 / p), by positivity, fun v hv ↦ ?_⟩
  have hPm := (stronglyMeasurable_harmonicProj hv.aestronglyMeasurable).aestronglyMeasurable
    (μ := volume.restrict disc)
  have hbound : eLpNorm (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ≤
      ENNReal.ofReal (6 / Real.pi * C₁ ^ (1 / p)) *
        eLpNorm v (ENNReal.ofReal p) (volume.restrict disc) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hpt hPm, hpr,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hpt hv.aestronglyMeasurable, hpr]
    have hvm : AEMeasurable (fun ζ ↦ ‖v ζ‖ₑ) (volume.restrict disc) := hv.aestronglyMeasurable.eNorm
    have key : ∫⁻ z in disc, ‖harmonicProj v z‖ₑ ^ p ≤
        ENNReal.ofReal (6 / Real.pi) ^ p * (ENNReal.ofReal C₁ * ∫⁻ z in disc, ‖v z‖ₑ ^ p) := by
      calc ∫⁻ z in disc, ‖harmonicProj v z‖ₑ ^ p
          ≤ ∫⁻ z in disc, (ENNReal.ofReal (6 / Real.pi) *
              ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ) ^ p := by
            refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
            exact ENNReal.rpow_le_rpow (enorm_harmonicProj_le v hz) hp0.le
        _ = ∫⁻ z in disc, ENNReal.ofReal (6 / Real.pi) ^ p *
              (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ) ^ p :=
            lintegral_congr fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ = ENNReal.ofReal (6 / Real.pi) ^ p *
              ∫⁻ z in disc,
                (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ‖v ζ‖ₑ) ^ p := by
            exact lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
        _ ≤ _ := by gcongr; exact hC _ hvm
    calc (∫⁻ z in disc, ‖harmonicProj v z‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (6 / Real.pi) ^ p *
            (ENNReal.ofReal C₁ * ∫⁻ z in disc, ‖v z‖ₑ ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow key (by positivity)
      _ = ENNReal.ofReal (6 / Real.pi) * ENNReal.ofReal C₁ ^ (1 / p) *
            (∫⁻ z in disc, ‖v z‖ₑ ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
          ring
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hC₁ (by positivity)]
  refine ⟨?_, hbound⟩
  have hlt := lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp0).ne').2 hlt


/-- `‖P(z, ζ)‖ₑ ≤ 6 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻`, in `ℝ≥0∞`. -/
theorem enorm_harmonicBergmanKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    ‖harmonicBergmanKernel z ζ‖ₑ ≤
      ENNReal.ofReal 6 * ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) := by
  rw [← ENNReal.ofReal_mul (by norm_num), ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (abs_harmonicBergmanKernel_le hz hζ)

/-- Integrability of `u(ζ) P(z, ζ) w(z)` on `𝔻 × 𝔻` for `L²` functions. -/
theorem integrable_harmonicBergmanKernel_mul {u w : ℂ → ℝ} (hu : Measurable u)
    (hw : Measurable w) (hu2 : MemLp u 2 (volume.restrict disc))
    (hw2 : MemLp w 2 (volume.restrict disc)) :
    Integrable (fun q : ℂ × ℂ ↦ u q.2 * harmonicBergmanKernel q.1 q.2 * w q.1)
      ((volume.restrict disc).prod (volume.restrict disc)) := by
  set ν : Measure ℂ := volume.restrict disc
  obtain ⟨C, -, hC⟩ := lemma4_1 (p := 2) one_lt_two
  have hGm : Measurable fun q : ℂ × ℂ ↦ u q.2 * harmonicBergmanKernel q.1 q.2 * w q.1 :=
    ((hu.comp measurable_snd).mul measurable_harmonicBergmanKernel).mul (hw.comp measurable_fst)
  refine ⟨hGm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hGm.eNorm.aemeasurable]
  have hfin : ∀ {f : ℂ → ℝ}, MemLp f 2 ν → ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν < ∞ := by
    intro f hf
    have h1 := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat] at h1
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact lt_irrefl _ h1
  set T : ℂ → ℝ≥0∞ := fun a ↦ ∫⁻ b in disc, ENNReal.ofReal (‖1 - a * conj b‖⁻¹ ^ 2) * ‖u b‖ₑ
  have hTm : Measurable T := by
    have : Measurable fun q : ℂ × ℂ ↦ ENNReal.ofReal (‖1 - q.1 * conj q.2‖⁻¹ ^ 2) * ‖u q.2‖ₑ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hu.comp measurable_snd).eNorm
    exact this.lintegral_prod_right'
  have h1 : ∫⁻ a, ∫⁻ b, ‖u b * harmonicBergmanKernel a b * w a‖ₑ ∂ν ∂ν ≤
      ∫⁻ a, ENNReal.ofReal 6 * (‖w a‖ₑ * T a) ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun x hx ↦ hx)] with a ha
    calc ∫⁻ b, ‖u b * harmonicBergmanKernel a b * w a‖ₑ ∂ν
        ≤ ∫⁻ b in disc, ENNReal.ofReal 6 *
            (‖w a‖ₑ * (ENNReal.ofReal (‖1 - a * conj b‖⁻¹ ^ 2) * ‖u b‖ₑ)) := by
          refine setLIntegral_mono' measurableSet_ball fun b hb ↦ ?_
          rw [eNorm_mul, eNorm_mul]
          calc ‖u b‖ₑ * ‖harmonicBergmanKernel a b‖ₑ * ‖w a‖ₑ
              ≤ ‖u b‖ₑ * (ENNReal.ofReal 6 * ENNReal.ofReal (‖1 - a * conj b‖⁻¹ ^ 2)) *
                ‖w a‖ₑ := by
                gcongr
                exact enorm_harmonicBergmanKernel_le ha hb
            _ = _ := by ring
      _ = ENNReal.ofReal 6 * (‖w a‖ₑ * T a) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ eNorm_ne_top]
  refine lt_of_le_of_lt h1 ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun a ↦ ‖w a‖ₑ) (g := T) hw.eNorm.aemeasurable hTm.aemeasurable
  have hT2 : ∫⁻ a, T a ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν :=
    hC (fun ζ ↦ ‖u ζ‖ₑ) hu.eNorm.aemeasurable
  have hw3 := hfin hw2
  have hu3 := hfin hu2
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hH ?_)
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw3.ne) ?_
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lt_of_le_of_lt hT2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu3)).ne

/-- Symmetry of `ℙ` for measurable `L²` functions. -/
theorem integral_harmonicProj_mul_eq_of_measurable {u w : ℂ → ℝ} (hu : Measurable u)
    (hw : Measurable w) (hu2 : MemLp u 2 (volume.restrict disc))
    (hw2 : MemLp w 2 (volume.restrict disc)) :
    ∫ z in disc, harmonicProj u z * w z = ∫ z in disc, u z * harmonicProj w z := by
  set ν : Measure ℂ := volume.restrict disc
  have hI := integrable_harmonicBergmanKernel_mul hu hw hu2 hw2
  have hL : ∫ z in disc, harmonicProj u z * w z =
      Real.pi⁻¹ * ∫ a, ∫ b, u b * harmonicBergmanKernel a b * w a ∂ν ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    simp only [harmonicProj]
    rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
  have hR : ∫ z in disc, u z * harmonicProj w z =
      Real.pi⁻¹ * ∫ b, ∫ a, u b * harmonicBergmanKernel a b * w a ∂ν ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [harmonicProj]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only
    rw [harmonicBergmanKernel_comm y x]
    ring
  rw [hL, hR, integral_integral_swap hI]

/-- `ℙ` is symmetric on `L²(𝔻)`: `∫ ℙu · w = ∫ u · ℙw`. -/
theorem integral_harmonicProj_mul_eq {u w : ℂ → ℝ} (hu : MemLp u 2 (volume.restrict disc))
    (hw : MemLp w 2 (volume.restrict disc)) :
    ∫ z in disc, harmonicProj u z * w z = ∫ z in disc, u z * harmonicProj w z := by
  have hue := hu.aestronglyMeasurable.ae_eq_mk
  have hwe := hw.aestronglyMeasurable.ae_eq_mk
  have hum : Measurable (hu.aestronglyMeasurable.mk u) :=
    hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hwm : Measurable (hw.aestronglyMeasurable.mk w) :=
    hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h := integral_harmonicProj_mul_eq_of_measurable hum hwm (hu.ae_eq hue) (hw.ae_eq hwe)
  rw [← harmonicProj_congr_ae hue, ← harmonicProj_congr_ae hwe] at h
  calc ∫ z in disc, harmonicProj u z * w z
      = ∫ z in disc, harmonicProj u z * hw.aestronglyMeasurable.mk w z :=
        integral_congr_ae (hwe.mono fun z hz ↦ by simp only [hz])
    _ = ∫ z in disc, hu.aestronglyMeasurable.mk u z * harmonicProj w z := h
    _ = _ := integral_congr_ae (hue.mono fun z hz ↦ by simp only [hz])

end Disc

end BrOC
