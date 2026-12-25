/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Potentials
public import ZeroSetsBidisk.TestOperators
public import ZeroSetsBidisk.Slices

/-!
# The mass of the slices

Measurability of the kernels and the equivalence between
`∫ f dm < ∞`, where `f = sliceMass κ₁ κ₂ ε`, and the weighted Blaschke condition of Theorem 2.4.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## Measurability -/

section comp

variable {X : Type*} [MeasurableSpace X] {f g : X → ℂ}

theorem measurable_mKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ mKer (f x) (g x) :=
  (measurable_mKer.comp (hf.prodMk hg) :)

theorem measurable_hKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ hKer (f x) (g x) :=
  (measurable_hKer.comp (hf.prodMk hg) :)

theorem measurable_tKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ tKer (f x) (g x) :=
  (measurable_tKer.comp (hf.prodMk hg) :)

end comp

theorem exists_abs_hKer_le : ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc,
    |hKer ζ z| ≤ C * (rho ζ / ‖1 - conj ζ * z‖ ^ 3) :=
  ⟨7, fun _ hζ _ hz ↦ abs_hKer_le hζ hz⟩

theorem exists_norm_tKer_le : ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc,
    ‖tKer ζ z‖ ≤ C * (rho ζ ^ 2 / ‖1 - conj ζ * z‖ ^ 3) :=
  ⟨3, fun _ hζ _ hz ↦ norm_tKer_le hζ hz⟩

theorem volume_disc_lt_top : volume disc < ∞ := measure_ball_lt_top

theorem volume_restrict_bidisc : (volume : Measure (ℂ × ℂ)).restrict bidisc =
    (volume.restrict disc).prod (volume.restrict disc) := by
  rw [Measure.prod_restrict]; rfl

theorem measurableSet_pdisc_graph (ε : ℝ) : MeasurableSet {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2} := by
  have h1 : MeasurableSet {q : ℂ × ℂ | q.1 ∈ disc} := measurable_fst measurableSet_disc
  have h2 : MeasurableSet {q : ℂ × ℂ | ‖q.1 - q.2‖ / ‖1 - conj q.1 * q.2‖ < ε} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact h1.inter h2

/-! ## Areas and masses -/

/-- Fubini: `∫_D μ(D_z) dm(z) = ∫ |D_ζ| dμ(ζ)`. -/
theorem lintegral_measure_pdisc {μ : Measure ℂ} [SFinite μ] (hμ : μ discᶜ = 0) (ε : ℝ) :
    ∫⁻ z in disc, μ (pdisc ε z) = ∫⁻ ζ, volume (pdisc ε ζ) ∂μ := by
  have hG := measurableSet_pdisc_graph ε
  have hd : ∀ᵐ ζ ∂μ, ζ ∈ disc := hμ
  calc ∫⁻ z in disc, μ (pdisc ε z)
      = ∫⁻ z in disc, ∫⁻ ζ, {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator 1 (ζ, z) ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        have hm : MeasurableSet (pdisc ε z) := measurable_prodMk_right (y := z) hG
        rw [← lintegral_indicator_one hm]
        rfl
    _ = ∫⁻ ζ, (∫⁻ z in disc, {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator 1 (ζ, z)) ∂μ := by
        refine lintegral_lintegral_swap (f := fun z ζ ↦
          {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator (1 : ℂ × ℂ → ℝ≥0∞) (ζ, z)) ?_
        exact ((measurable_one.indicator hG).comp measurable_swap).aemeasurable
    _ = ∫⁻ ζ, volume (pdisc ε ζ) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hd] with ζ hζ
        have hm : MeasurableSet {z : ℂ | ζ ∈ pdisc ε z} := measurable_prodMk_left hG
        have h1 : (fun z ↦ {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator (1 : ℂ × ℂ → ℝ≥0∞) (ζ, z)) =
            {z : ℂ | ζ ∈ pdisc ε z}.indicator 1 := rfl
        rw [h1, lintegral_indicator_one hm, Measure.restrict_apply hm]
        congr 1
        ext z
        exact ⟨fun h ↦ (mem_pdisc_comm hζ h.2).1 h.1, fun h ↦ ⟨(mem_pdisc_comm hζ h.1).2 h, h.1⟩⟩

/-- `∫_{D²} κ_w(D_z) ≤ C ∫_D ∫ (1 - |ζ|²)² dκ_w dm(w)`. -/
theorem exists_lintegral_kernel_pdisc_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ w in disc, ∫⁻ z in disc, κ w (pdisc ε z) ≤
        C * ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ w := by
  obtain ⟨C, hC0, hC⟩ := volume_pdisc_le hε0 hε1
  refine ⟨C.toNNReal, fun κ hκ ↦ ?_⟩
  have := hκ.isSFiniteKernel
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [lintegral_measure_pdisc (hκ.measure_compl w), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ ζ ∂κ w, ζ ∈ disc from hκ.measure_compl w] with ζ hζ
  refine (hC ζ hζ).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC0.le]; rfl

/-- `∫_D ∫ (1 - |ζ|²)² dκ_w dm(w) ≤ C ∫_{D²} κ_w(D_z)`. -/
theorem exists_lintegral_rho_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ w ≤
        C * ∫⁻ w in disc, ∫⁻ z in disc, κ w (pdisc ε z) := by
  obtain ⟨c, hc0, hc⟩ := volume_pdisc_ge hε0 hε1
  refine ⟨c⁻¹.toNNReal, fun κ hκ ↦ ?_⟩
  have := hκ.isSFiniteKernel
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [lintegral_measure_pdisc (hκ.measure_compl w), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ ζ ∂κ w, ζ ∈ disc from hκ.measure_compl w] with ζ hζ
  calc ENNReal.ofReal (rho ζ ^ 2) = c⁻¹.toNNReal * ENNReal.ofReal (c * rho ζ ^ 2) := by
        change _ = ENNReal.ofReal c⁻¹ * _
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ _ := by gcongr; exact hc ζ hζ

/-- `(w, z) ↦ κ_w(D_z)` is measurable. -/
theorem measurable_kernel_pdisc' (κ : Kernel ℂ ℂ) [IsSFiniteKernel κ] (ε : ℝ) :
    Measurable fun q : ℂ × ℂ ↦ κ q.1 (pdisc ε q.2) := by
  have h : MeasurableSet {q : (ℂ × ℂ) × ℂ | q.2 ∈ pdisc ε q.1.2} :=
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) (measurableSet_pdisc_graph ε)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) h

theorem measurable_sliceMass {κ₁ κ₂ : Kernel ℂ ℂ} (h₁ : IsSliceKernel κ₁) (h₂ : IsSliceKernel κ₂)
    (ε : ℝ) : Measurable (sliceMass κ₁ κ₂ ε) := by
  have := h₁.isSFiniteKernel
  have := h₂.isSFiniteKernel
  exact ((measurable_kernel_pdisc' κ₁ ε).comp measurable_swap).add (measurable_kernel_pdisc' κ₂ ε)

/-- Tonelli on the bidisc, first variable outside. -/
theorem lintegral_bidisc {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), F z = ∫⁻ z₁ in disc, ∫⁻ z₂ in disc, F (z₁, z₂) := by
  rw [volume_restrict_bidisc, lintegral_prod _ hF.aemeasurable]

/-- Tonelli on the bidisc, second variable outside. -/
theorem lintegral_bidisc_symm {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), F z = ∫⁻ z₂ in disc, ∫⁻ z₁ in disc, F (z₁, z₂) := by
  rw [volume_restrict_bidisc, lintegral_prod_symm _ hF.aemeasurable]

theorem lintegral_sliceMass {κ₁ κ₂ : Kernel ℂ ℂ} (h₁ : IsSliceKernel κ₁) (h₂ : IsSliceKernel κ₂)
    (ε : ℝ) : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z =
      (∫⁻ w in disc, ∫⁻ z in disc, κ₁ w (pdisc ε z)) +
        ∫⁻ w in disc, ∫⁻ z in disc, κ₂ w (pdisc ε z) := by
  have := h₁.isSFiniteKernel
  have := h₂.isSFiniteKernel
  have hm : Measurable fun z : ℂ × ℂ ↦ κ₁ z.2 (pdisc ε z.1) :=
    (measurable_kernel_pdisc' κ₁ ε).comp measurable_swap
  unfold sliceMass
  rw [lintegral_add_left hm, lintegral_bidisc_symm hm,
    lintegral_bidisc (measurable_kernel_pdisc' κ₂ ε)]

/-- `∫ f dm < ∞` is the weighted Blaschke condition of Theorem 2.4. -/
theorem lintegral_sliceMass_lt_top_iff {κ₁ κ₂ : Kernel ℂ ℂ} (h₁ : IsSliceKernel κ₁)
    (h₂ : IsSliceKernel κ₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z < ∞ ↔
      (∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w) +
        ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ₂ w < ∞ := by
  obtain ⟨C, hC⟩ := exists_lintegral_kernel_pdisc_le hε0.le hε1
  obtain ⟨C', hC'⟩ := exists_lintegral_rho_sq_le hε0 hε1
  rw [lintegral_sliceMass h₁ h₂, ENNReal.add_lt_top, ENNReal.add_lt_top]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(hC' κ₁ h₁).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
      (hC' κ₂ h₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h')⟩
  · rintro ⟨h, h'⟩
    exact ⟨(hC κ₁ h₁).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
      (hC κ₂ h₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h')⟩

/-- On the bidisc `Lᵖ ⊆ L¹`. -/
theorem lintegral_lt_top_of_rpow {f : ℂ × ℂ → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (h : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), f z ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), f z < ∞ := by
  have hv : volume (bidisc : Set (ℂ × ℂ)) < ∞ := by
    rw [← Measure.restrict_apply_univ, volume_restrict_bidisc, ← univ_prod_univ,
      Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top volume_disc_lt_top volume_disc_lt_top
  calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), f z ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (1 + f z ^ p) := by
        refine lintegral_mono fun z ↦ ?_
        rcases le_total (f z) 1 with h1 | h1
        · exact h1.trans le_self_add
        · calc f z = f z ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ f z ^ p := ENNReal.rpow_le_rpow_of_exponent_le h1 hp
            _ ≤ _ := le_add_self
    _ < ∞ := by
        rw [lintegral_add_left measurable_const]
        simpa using ⟨hv, h⟩

end ZB
