/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Dbar.Duality

/-!
# M09 — Hörmander's L²-estimate for `∂̄` on open subsets of `ℂ`

See `blueprint/M09_Hormander.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary regularity lemmas -/

theorem contDiffOn_conj {n : WithTop ℕ∞} {f : ℂ → ℂ} {s : Set ℂ} (h : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun w ↦ conj (f w)) s :=
  Complex.conjCLE.contDiff.comp_contDiffOn h

theorem contDiffOn_dz_of_isOpen {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) : ContDiffOn ℝ 1 (dz f) Ω := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ f z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ f z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

theorem contDiffOn_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} {Ω : Set ℂ} (hφ : ContDiffOn ℝ n φ Ω) :
    ContDiffOn ℝ n (cplx φ) Ω :=
  ofRealCLM.contDiff.comp_contDiffOn hφ

/-- A real function continuous on the open set `Ω`, vanishing off the topological support of a
compactly supported `f` with `tsupport f ⊆ Ω`, is integrable on `ℂ`. -/
theorem integrable_of_continuousOn_of_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) {h : ℂ → ℝ} (hh : ContinuousOn h Ω)
    (hfh : ∀ z ∉ tsupport f, h z = 0) : Integrable h := by
  have hsupp : Function.support h ⊆ tsupport f := fun z hz ↦ by_contra fun h' ↦ hz (hfh z h')
  exact (continuous_of_continuousOn_of_tsupport_subset hΩ hh
    ((closure_minimal hsupp (isClosed_tsupport f)).trans hs)).integrable_of_hasCompactSupport
    (hc.mono' hsupp)

/-- The Bochner–Kodaira divergence identity, pointwise on `Ω`. -/
theorem bk_pointwise {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) {z : ℂ} (hz : z ∈ Ω) :
    dbar (fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)) z -
        dz (fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)) z =
      (((‖dbar γ z‖ ^ 2 - lap ψ z * ‖γ z‖ ^ 2 - ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2) *
        Real.exp (ψ z) : ℝ) : ℂ) := by
  have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hcψ : ContDiffAt ℝ 2 (cplx ψ) z := contDiffAt_cplx hψz
  have dγ : DifferentiableAt ℝ γ z := hγ.differentiable two_ne_zero z
  have dbγ : DifferentiableAt ℝ (dbar γ) z := (contDiff_dbar hγ).differentiable one_ne_zero z
  have dzγ : DifferentiableAt ℝ (dz γ) z := (contDiff_dz hγ).differentiable one_ne_zero z
  have dψ : DifferentiableAt ℝ (cplx ψ) z := hcψ.differentiableAt (by norm_num)
  have dzψ : DifferentiableAt ℝ (dz (cplx ψ)) z :=
    differentiableAt_dz (differentiableAt_fderiv_of_contDiffAt hcψ)
  have dE : DifferentiableAt ℝ (fun w ↦ Complex.exp (cplx ψ w)) z := dψ.cexp
  have dcb : DifferentiableAt ℝ (fun w ↦ conj (dbar γ w)) z := differentiableAt_conj dbγ
  have dγψ : DifferentiableAt ℝ (fun w ↦ γ w * dz (cplx ψ) w) z := dγ.mul dzψ
  have dq : DifferentiableAt ℝ (fun w ↦ dz γ w + γ w * dz (cplx ψ) w) z := dzγ.add dγψ
  have dcq : DifferentiableAt ℝ (fun w ↦ conj (dz γ w + γ w * dz (cplx ψ) w)) z :=
    differentiableAt_conj dq
  have dγb : DifferentiableAt ℝ (fun w ↦ γ w * conj (dbar γ w)) z := dγ.mul dcb
  have dγq : DifferentiableAt ℝ (fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w)) z :=
    dγ.mul dcq
  rw [dbar_mul dγb dE, dbar_mul dγ dcb, dbar_conj dbγ, dbar_cexp dψ, dbar_cplx_eq_conj_dz,
    dz_dbar_comm hγ.contDiffAt, dz_mul dγq dE, dz_mul dγ dcq, dz_conj dq, dz_cexp dψ,
    dbar_add dzγ dγψ, dbar_mul dγ dzψ, dbar_dz_cplx hψz]
  have hE : Complex.exp (cplx ψ z) = ((Real.exp (ψ z) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; rfl
  rw [hE]
  push_cast
  rw [← Complex.mul_conj' (dbar γ z), ← Complex.mul_conj' (γ z),
    ← Complex.mul_conj' (dz γ z + γ z * dz (cplx ψ) z)]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  ring

private theorem bk_A1_reg {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    let A₁ : ℂ → ℂ := fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)
    ContDiff ℝ 1 A₁ ∧ HasCompactSupport A₁ ∧ tsupport A₁ ⊆ tsupport γ := by
  intro A₁
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hEΩ : ContDiffOn ℝ 1 (fun w ↦ Complex.exp (cplx ψ w)) Ω :=
    ((contDiffOn_cplx hψ).of_le (by norm_num)).cexp
  have hts₁' : tsupport A₁ ⊆ tsupport γ :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  refine ⟨contDiff_of_contDiffOn_of_tsupport_subset hΩ
    ((hγ1.contDiffOn.mul (contDiffOn_conj (contDiff_dbar hγ).contDiffOn)).mul hEΩ)
    (hts₁'.trans hs), hc.mono' ((subset_tsupport A₁).trans hts₁'), hts₁'⟩

private theorem bk_A2_reg {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    let A₂ : ℂ → ℂ := fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w) *
      Complex.exp (cplx ψ w)
    ContDiff ℝ 1 A₂ ∧ HasCompactSupport A₂ ∧ tsupport A₂ ⊆ tsupport γ := by
  intro A₂
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hEΩ : ContDiffOn ℝ 1 (fun w ↦ Complex.exp (cplx ψ w)) Ω :=
    ((contDiffOn_cplx hψ).of_le (by norm_num)).cexp
  have hdzψ : ContDiffOn ℝ 1 (dz (cplx ψ)) Ω := contDiffOn_dz_of_isOpen hΩ (contDiffOn_cplx hψ)
  have hts₂' : tsupport A₂ ⊆ tsupport γ :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  refine ⟨contDiff_of_contDiffOn_of_tsupport_subset hΩ
    ((hγ1.contDiffOn.mul (contDiffOn_conj
      ((contDiff_dz hγ).contDiffOn.add (hγ1.contDiffOn.mul hdzψ)))).mul hEΩ)
    (hts₂'.trans hs), hc.mono' ((subset_tsupport A₂).trans hts₂'), hts₂'⟩

private theorem bk_hpt {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hs : tsupport γ ⊆ Ω) (z : ℂ) :
    ((‖dbar γ z‖ ^ 2 * Real.exp (ψ z) : ℝ) : ℂ) =
      (((lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) : ℝ) : ℂ) +
        ((‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) : ℝ) : ℂ)) +
      (dbar (fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)) z -
        dz (fun w ↦ γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)) z) := by
  by_cases hz : z ∈ Ω
  · rw [bk_pointwise hΩ hψ hγ hz]
    push_cast
    ring
  · have hzγ : z ∉ tsupport γ := fun h ↦ hz (hs h)
    have h1 : z ∉ tsupport (fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)) :=
      fun h ↦ hzγ ((tsupport_mul_subset_left.trans tsupport_mul_subset_left) h)
    have h2 : z ∉ tsupport (fun w ↦
        γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)) :=
      fun h ↦ hzγ ((tsupport_mul_subset_left.trans tsupport_mul_subset_left) h)
    have hg0 : γ z = 0 := image_eq_zero_of_notMem_tsupport hzγ
    have hdb0 : dbar γ z = 0 := dbar_eq_zero_of_notMem_tsupport hzγ
    have hdz0 : dz γ z = 0 := dz_eq_zero_of_notMem_tsupport hzγ
    have hd10 : dbar (fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)) z = 0 :=
      dbar_eq_zero_of_notMem_tsupport h1
    have hd20 : dz (fun w ↦
        γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)) z = 0 :=
      dz_eq_zero_of_notMem_tsupport h2
    simp only [hg0, hdb0, hdz0, hd10, hd20, norm_zero, zero_mul, mul_zero,
      zero_pow two_ne_zero, add_zero, sub_zero, Complex.ofReal_zero]

private theorem bk_integrable_terms {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ)
    (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    Integrable (fun z ↦ lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) ∧
    Integrable (fun z ↦ ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z)) := by
  have hdzψ : ContDiffOn ℝ 1 (dz (cplx ψ)) Ω := contDiffOn_dz_of_isOpen hΩ (contDiffOn_cplx hψ)
  have hEc : ContinuousOn (fun z ↦ Real.exp (ψ z)) Ω := hψ.continuousOn.rexp
  refine ⟨integrable_of_continuousOn_of_eq_zero hΩ hc hs
    (((continuousOn_lap hΩ hψ).mul (hγ.continuous.norm.pow 2).continuousOn).mul hEc)
    (fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]),
    integrable_of_continuousOn_of_eq_zero hΩ hc hs
      ((((contDiff_dz hγ).continuous.continuousOn.add
        (hγ.continuous.continuousOn.mul hdzψ.continuousOn)).norm.pow 2).mul hEc)
      (fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz, dz_eq_zero_of_notMem_tsupport hz])⟩

private theorem integral_eq_add_of_zero_div {T T₁ T₂ : ℂ → ℝ} {D₁ D₂ : ℂ → ℂ}
    (hi₁ : Integrable T₁) (hi₂ : Integrable T₂) (hd₁ : Integrable D₁) (hd₂ : Integrable D₂)
    (hpt : ∀ z, (T z : ℂ) = ((T₁ z : ℂ) + (T₂ z : ℂ)) + (D₁ z - D₂ z))
    (hz₁ : ∫ z, D₁ z = 0) (hz₂ : ∫ z, D₂ z = 0) :
    ∫ z, T z = (∫ z, T₁ z) + ∫ z, T₂ z := by
  have h1 : Integrable (fun z ↦ (T₁ z : ℂ)) := Complex.ofRealCLM.integrable_comp hi₁
  have h2 : Integrable (fun z ↦ (T₂ z : ℂ)) := Complex.ofRealCLM.integrable_comp hi₂
  have h12 : Integrable (fun z ↦ (T₁ z : ℂ) + (T₂ z : ℂ)) := h1.add h2
  have hd12 : Integrable (fun z ↦ D₁ z - D₂ z) := hd₁.sub hd₂
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_complex_ofReal]
  calc ∫ z, (T z : ℂ)
      = ∫ z, ((T₁ z : ℂ) + (T₂ z : ℂ)) + (D₁ z - D₂ z) := integral_congr_ae (.of_forall hpt)
    _ = (∫ z, (T₁ z : ℂ) + (T₂ z : ℂ)) + ∫ z, D₁ z - D₂ z := integral_add h12 hd12
    _ = ((∫ z, (T₁ z : ℂ)) + ∫ z, (T₂ z : ℂ)) + ((∫ z, D₁ z) - ∫ z, D₂ z) := by
          rw [integral_add h1 h2, integral_sub hd₁ hd₂]
    _ = (∫ z, (T₁ z : ℂ)) + ∫ z, (T₂ z : ℂ) := by rw [hz₁, hz₂, sub_zero, add_zero]

/-- The Bochner–Kodaira identity (BK), with the intended parenthesisation
`∫ |∂̄γ|² e^ψ = (∫ Δψ |γ|² e^ψ) + ∫ |∂γ + γ ∂ψ|² e^ψ`. -/
theorem apriori_identity' {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) =
      (∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) +
        ∫ z, ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) := by
  obtain ⟨hA₁, hc₁, -⟩ := bk_A1_reg hΩ hψ hγ hc hs
  obtain ⟨hA₂, hc₂, -⟩ := bk_A2_reg hΩ hψ hγ hc hs
  obtain ⟨hi₁, hi₂⟩ := bk_integrable_terms hΩ hψ hγ hc hs
  have hd₁ : Integrable (dbar fun w ↦ γ w * conj (dbar γ w) * Complex.exp (cplx ψ w)) :=
    (continuousOn_univ.1 (continuousOn_dbar isOpen_univ hA₁.contDiffOn)
      ).integrable_of_hasCompactSupport (hasCompactSupport_dbar hc₁)
  have hd₂ : Integrable (dz fun w ↦
      γ w * conj (dz γ w + γ w * dz (cplx ψ) w) * Complex.exp (cplx ψ w)) :=
    (continuousOn_univ.1 (continuousOn_dz isOpen_univ hA₂.contDiffOn)
      ).integrable_of_hasCompactSupport (hasCompactSupport_dz hc₂)
  exact integral_eq_add_of_zero_div hi₁ hi₂ hd₁ hd₂ (bk_hpt hΩ hψ hγ hs)
    (integral_dbar_eq_zero hA₁ hc₁) (integral_dz_eq_zero hA₂ hc₂)

/-- The Bochner–Kodaira identity (BK) of `blueprint/M09_Hormander.md`.  (The scaffold version of
this statement omitted the parentheses around the first summand, so that it parsed as
`∫ z, (a z + ∫ z', b z')`; caught by the implementer and corrected here.) -/
theorem apriori_identity {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) =
      (∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) +
        ∫ z, ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) :=
  apriori_identity' hΩ hψ hγ hc hs

theorem apriori_estimate {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) ≤ ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) := by
  have h0 : 0 ≤ ∫ z, ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) :=
    integral_nonneg fun z ↦ by positivity
  rw [apriori_identity' hΩ hψ hγ hc hs]
  linarith

theorem hormander {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ lap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧
      IsWeakDbarSol Ω U g := by
  have hψc : ContinuousOn ψ Ω := hψ.continuousOn
  have hw : ContinuousOn (fun z ↦ Real.exp (-ψ z)) Ω := hψc.neg.rexp
  have hw0 : ∀ z ∈ Ω, 0 < Real.exp (-ψ z) := fun z _ ↦ Real.exp_pos _
  have hK : ContinuousOn (fun z ↦ Real.exp (-ψ z) / Λ z) Ω :=
    hw.div hΛ fun z hz ↦ (hΛ0 z hz).ne'
  have hK0 : ∀ z ∈ Ω, 0 < Real.exp (-ψ z) / Λ z := fun z hz ↦ div_pos (Real.exp_pos _) (hΛ0 z hz)
  have hI' : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * (Real.exp (-ψ z) / Λ z)) =
      ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) := by
    simp_rw [mul_div_assoc]
  have hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / (Real.exp (-ψ z) / Λ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / Real.exp (-ψ z)) := by
    intro γ hγ hc hs
    have hγ2 : ContDiff ℝ 2 γ := contDiff_two_of_contDiff_top hγ
    have hEc : ContinuousOn (fun z ↦ Real.exp (ψ z)) Ω := hψc.rexp
    have hi₁ : Integrable fun z ↦ lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) := by
      refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
      · exact ((continuousOn_lap hΩ hψ).mul (hγ2.continuous.norm.pow 2).continuousOn).mul hEc
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have hi₂ : Integrable fun z ↦ ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) := by
      refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
      · exact ((contDiff_dbar hγ2).continuous.norm.pow 2).continuousOn.mul hEc
      · simp [dbar_eq_zero_of_notMem_tsupport hz]
    have hnn : ∀ z, 0 ≤ lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) := by
      intro z
      by_cases hz : z ∈ Ω
      · have := (hΛ0 z hz).trans_le (hΛψ z hz)
        positivity
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]
    have hsupp₁ : Function.support
        (fun z ↦ ENNReal.ofReal (lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z))) ⊆ Ω := by
      intro z hz
      by_contra hzΩ
      exact hz (by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hzΩ (hs h)])
    have hsupp₂ : Function.support
        (fun z ↦ ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z))) ⊆ Ω := by
      intro z hz
      by_contra hzΩ
      exact hz (by simp [dbar_eq_zero_of_notMem_tsupport fun h ↦ hzΩ (hs h)])
    calc ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / (Real.exp (-ψ z) / Λ z))
        ≤ ∫⁻ z in Ω, ENNReal.ofReal (lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) := by
          refine setLIntegral_mono' hΩ.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
          rw [div_div_eq_mul_div, Real.exp_neg, div_inv_eq_mul, mul_comm (‖γ z‖ ^ 2) (Λ z)]
          have := hΛψ z hz
          gcongr
      _ = ∫⁻ z, ENNReal.ofReal (lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) :=
          setLIntegral_eq_of_support_subset hsupp₁
      _ = ENNReal.ofReal (∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) :=
          (ofReal_integral_eq_lintegral_ofReal hi₁ (Filter.Eventually.of_forall hnn)).symm
      _ ≤ ENNReal.ofReal (∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
          ENNReal.ofReal_le_ofReal (apriori_estimate hΩ hψ hγ2 hc hs)
      _ = ∫⁻ z, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
          ofReal_integral_eq_lintegral_ofReal hi₂
            (Filter.Eventually.of_forall fun z ↦ by positivity)
      _ = ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
          (setLIntegral_eq_of_support_subset hsupp₂).symm
      _ = ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / Real.exp (-ψ z)) := by
          simp_rw [Real.exp_neg, div_inv_eq_mul]
  obtain ⟨U, hU, hUsol⟩ := weighted_dbar_duality hΩ hw hw0 hK hK0 hAP hg (hI'.trans_lt hI)
  exact ⟨U, hU.trans_eq hI', hUsol⟩

end BOC
