/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Potentials

/-!
# Lemma 2.8

`lemma28` is Lemma 2.8 of the paper for `1 < p < ∞`; `exists_lintegral_lemma28_le` is the norm
estimate behind it. The proof follows pp. 113-115: the logarithm is bounded outside `D_{z₂}(δ)`; the
far part is estimated by the sub-mean value property, Fubini's theorem and the boundedness of the
operator with kernel `|1 - η̄₁z₁|⁻² |1 - η̄₂z₂|⁻²`; in the near part this is done in the first
variable only, and Hölder's inequality and Fubini's theorem (`lintegral_near_rpow_le`) take care
of the logarithm.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## The weight `(1 - |z|²)⁻²` -/

/-- The weight `ρ(z)⁻²`, comparable to `|D_z(ε)|⁻¹`. -/
@[expose] noncomputable def invSq (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((rho z ^ 2)⁻¹)

@[fun_prop]
theorem measurable_invSq : Measurable invSq := (measurable_rho.pow_const 2).inv.ennreal_ofReal

theorem ofReal_sq_mul_invSq {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (rho z ^ 2) * invSq z = 1 := by
  have := rho_pos hz
  rw [invSq, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one]

/-- `ρ(ζ)⁻² ≤ C ρ(η)⁻²` for `η ∈ D_ζ(ε)`. -/
theorem exists_invSq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ η ∈ pdisc ε ζ, invSq ζ ≤ C * invSq η := by
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  refine ⟨((4 / (1 - ε ^ 2)) ^ 2).toNNReal, fun ζ hζ η hη ↦ ?_⟩
  have h1 := rho_le_of_mem_pdisc' hε0.le hε1 hζ hη
  have h2 := rho_pos hζ
  have h3 := rho_pos hη.1
  rw [invSq, invSq]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_mul (by positivity)).le
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  gcongr

/-- `ρ(z)⁻² |D_z(ε)| ≤ C`. -/
theorem exists_invSq_mul_volume_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, invSq z * volume (pdisc ε z) ≤ C := by
  obtain ⟨C, hC, h⟩ := volume_pdisc_le hε0.le hε1
  refine ⟨C.toNNReal, fun z hz ↦ ?_⟩
  calc _ ≤ invSq z * ENNReal.ofReal (C * rho z ^ 2) := by gcongr; exact h z hz
    _ = ENNReal.ofReal C * (ENNReal.ofReal (rho z ^ 2) * invSq z) := by
        rw [ENNReal.ofReal_mul hC.le]; ring
    _ = _ := by rw [ofReal_sq_mul_invSq hz, mul_one]; rfl

/-- `|1 - ζ̄z|⁻² ≤ C ∫_{D_ζ(ε)} |1 - η̄z|⁻² ρ(η)⁻² dm(η)` (the sub-mean value step, p. 113). -/
theorem exists_pKer_le_lintegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc,
      pKer ζ z ≤ C * ∫⁻ η in pdisc ε ζ, pKer η z * invSq η := by
  obtain ⟨A, hA⟩ := exists_pKer_le hε0 hε1
  obtain ⟨B, hB⟩ := exists_invSq_le hε0 hε1
  obtain ⟨C, hC⟩ := exists_mul_le_lintegral_pdisc hε0 hε1
  refine ⟨C * (A * B), fun ζ hζ z hz ↦ ?_⟩
  calc pKer ζ z = ENNReal.ofReal (rho ζ ^ 2) * (pKer ζ z * invSq ζ) := by
        rw [mul_left_comm, ofReal_sq_mul_invSq hζ, mul_one]
    _ ≤ C * ∫⁻ η in pdisc ε ζ, (A * B : ℝ≥0) * (pKer η z * invSq η) := by
        refine hC ζ hζ _ _ fun η hη ↦ ?_
        calc _ ≤ (A * pKer η z) * (B * invSq η) := by
              gcongr
              · exact hA ζ hζ z hz η hη
              · exact hB ζ hζ η hη
          _ = _ := by push_cast; ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul C, mul_assoc]

/-! ## Boxes -/

/-- The set of pairs `(ζ, z)` with `z ∈ D²`, `ζ ∈ D_{z₁}(ε) × D_{z₂}(ε)`. -/
def boxRel (ε : ℝ) : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
  {x | (x.1.1, x.2.1) ∈ pdiscRel ε ∧ (x.1.2, x.2.2) ∈ pdiscRel ε}

theorem mem_boxRel {ε : ℝ} {ζ z : ℂ × ℂ} :
    (ζ, z) ∈ boxRel ε ↔ (ζ.1, z.1) ∈ pdiscRel ε ∧ (ζ.2, z.2) ∈ pdiscRel ε := Iff.rfl

theorem measurableSet_boxRel (ε : ℝ) : MeasurableSet (boxRel ε) := by
  have h1 : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ (x.1.1, x.2.1) := by fun_prop
  have h2 : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ (x.1.2, x.2.2) := by fun_prop
  exact (h1 (measurableSet_pdiscRel ε)).inter (h2 (measurableSet_pdiscRel ε))

/-- The fibre over `z ∈ D²`. -/
theorem setOf_mem_boxRel_left {ε : ℝ} {z : ℂ × ℂ} (hz : z ∈ disc ×ˢ disc) :
    {ζ | (ζ, z) ∈ boxRel ε} = pdisc ε z.1 ×ˢ pdisc ε z.2 := by
  ext ζ
  simp [mem_boxRel, mem_pdiscRel, hz.1, hz.2]

/-- The fibre over `ζ ∈ D²`. -/
theorem setOf_mem_boxRel_right {ε : ℝ} {ζ : ℂ × ℂ} (hζ : ζ ∈ disc ×ˢ disc) :
    {z | (ζ, z) ∈ boxRel ε} = pdisc ε ζ.1 ×ˢ pdisc ε ζ.2 := by
  ext z
  simp only [mem_ofPred_eq, mem_boxRel, mem_pdiscRel, mem_prod]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(mem_pdisc_comm hζ.1 h1).1 h2, (mem_pdisc_comm hζ.2 h3).1 h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.1, (mem_pdisc_comm hζ.1 h1.1).2 h1⟩, h2.1, (mem_pdisc_comm hζ.2 h2.1).2 h2⟩

theorem box_subset (ε : ℝ) (z : ℂ × ℂ) : pdisc ε z.1 ×ˢ pdisc ε z.2 ⊆ disc ×ˢ disc :=
  prod_mono (pdisc_subset_disc _ _) (pdisc_subset_disc _ _)

theorem measurableSet_box (ε : ℝ) (z : ℂ × ℂ) : MeasurableSet (pdisc ε z.1 ×ˢ pdisc ε z.2) :=
  (measurableSet_pdisc _ _).prod (measurableSet_pdisc _ _)

/-- Integrals of products over boxes. -/
theorem lintegral_box_mul (ε : ℝ) (ζ : ℂ × ℂ) {f g : ℂ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ z in pdisc ε ζ.1 ×ˢ pdisc ε ζ.2, f z.1 * g z.2 =
      (∫⁻ z in pdisc ε ζ.1, f z) * ∫⁻ z in pdisc ε ζ.2, g z := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

/-! ## The operator with kernel `|1 - η̄₁z₁|⁻² |1 - η̄₂z₂|⁻²` -/

/-- Boundedness on `Lᵖ(D²)`, `1 < p < ∞` (p. 113, bottom). -/
theorem lintegral_pKer_prod_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, Measurable G →
      ∫⁻ z in disc ×ˢ disc, (∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * G η) ^ p ≤
        C * ∫⁻ z in disc ×ˢ disc, G z ^ p := by
  obtain ⟨C, h⟩ := lintegral_pKer_rpow_le hp
  refine ⟨C * C, fun G hG ↦ ?_⟩
  set ν : Measure ℂ := volume.restrict disc
  have hν : (volume.restrict (disc ×ˢ disc) : Measure (ℂ × ℂ)) = ν.prod ν := by
    rw [Measure.prod_restrict]; rfl
  set J : ℂ × ℂ → ℝ≥0∞ := fun x ↦ ∫⁻ w, pKer w x.2 * G (x.1, w) ∂ν
  have hJm : Measurable J := by
    have h2 : Measurable fun x : (ℂ × ℂ) × ℂ ↦ (x.1.1, x.2) := by fun_prop
    have h3 : Measurable fun x : (ℂ × ℂ) × ℂ ↦ pKer x.2 x.1.2 :=
      measurable_pKer_comp measurable_snd (measurable_snd.comp measurable_fst)
    have h4 : Measurable fun x : (ℂ × ℂ) × ℂ ↦ G (x.1.1, x.2) := hG.comp h2
    exact (h3.mul h4).lintegral_prod_right'
  rw [hν]
  have e : ∀ z : ℂ × ℂ, ∫⁻ η, pKer η.1 z.1 * pKer η.2 z.2 * G η ∂ν.prod ν =
      ∫⁻ w, pKer w z.1 * J (w, z.2) ∂ν := by
    intro z
    have h1 : Measurable fun w ↦ pKer w z.1 := measurable_pKer_comp measurable_id measurable_const
    have h2 : Measurable fun w ↦ pKer w z.2 := measurable_pKer_comp measurable_id measurable_const
    have h3 : Measurable fun η : ℂ × ℂ ↦ pKer η.1 z.1 * pKer η.2 z.2 * G η :=
      ((h1.comp measurable_fst).mul (h2.comp measurable_snd)).mul hG
    rw [lintegral_prod _ h3.aemeasurable]
    refine lintegral_congr fun w ↦ ?_
    have h4 : Measurable fun y ↦ pKer y z.2 * G (w, y) := h2.mul (hG.comp measurable_prodMk_left)
    change _ = pKer w z.1 * ∫⁻ y, pKer y z.2 * G (w, y) ∂ν
    rw [← lintegral_const_mul _ h4]
    simp only [mul_assoc]
  simp only [e]
  calc _ ≤ C * ∫⁻ z, J z ^ p ∂ν.prod ν :=
        lintegral_rpow_prod_fst_le (T := fun g z ↦ ∫⁻ w, pKer w z * g w ∂ν) h hJm.aemeasurable
    _ ≤ C * (C * ∫⁻ z, G z ^ p ∂ν.prod ν) := by
        gcongr
        exact lintegral_rpow_prod_snd_le (T := fun g z ↦ ∫⁻ w, pKer w z * g w ∂ν) h
          hG.aemeasurable
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

/-! ## The far part -/

/-- The function `z ↦ ρ(z₁)⁻² ρ(z₂)⁻² μ(D_z(ε))` on the bidisc, comparable to `μ(D_z)/|D_z|`. -/
@[expose] noncomputable def boxAvg (μ : Measure (ℂ × ℂ)) (ε : ℝ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  invSq z.1 * invSq z.2 * μ {ζ | (ζ, z) ∈ boxRel ε}

theorem measurable_boxAvg (μ : Measure (ℂ × ℂ)) [SFinite μ] (ε : ℝ) : Measurable (boxAvg μ ε) :=
  ((measurable_invSq.comp measurable_fst).mul (measurable_invSq.comp measurable_snd)).mul
    (measurable_measure_prodMk_right (measurableSet_boxRel ε))

/-- The first integral in (14), pointwise. -/
theorem exists_far_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ → μ (disc ×ˢ disc)ᶜ = 0 → ∀ z ∈ disc ×ˢ disc,
      ∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 ∂μ ≤
        C * ∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * boxAvg μ ε η := by
  obtain ⟨A, hA⟩ := exists_pKer_le_lintegral hε0 hε1
  refine ⟨A * A, fun μ _ hμ z hz ↦ ?_⟩
  have hk : ∀ w : ℂ, Measurable fun η ↦ pKer η w * invSq η := fun w ↦
    (measurable_pKer_comp measurable_id measurable_const).mul measurable_invSq
  set k : ℂ × ℂ → ℝ≥0∞ := fun η ↦ (pKer η.1 z.1 * invSq η.1) * (pKer η.2 z.2 * invSq η.2)
  have hkm : Measurable k := ((hk z.1).comp measurable_fst).mul ((hk z.2).comp measurable_snd)
  refine (lintegral_le_of_le_average (m := volume.restrict (disc ×ˢ disc))
    (measurableSet_boxRel ε) hkm (C := (A * A : ℝ≥0)) ?_).trans_eq ?_
  · have hae : ∀ᵐ ζ ∂μ, ζ ∈ disc ×ˢ disc := hμ
    filter_upwards [hae] with ζ hζ
    have e : ∀ η, (boxRel ε).indicator (fun x ↦ k x.2) (ζ, η) =
        (pdisc ε ζ.1 ×ˢ pdisc ε ζ.2).indicator k η := by
      intro η
      rw [← setOf_mem_boxRel_right hζ]; rfl
    simp only [e]
    rw [lintegral_indicator (measurableSet_box ε ζ), Measure.restrict_restrict
      (measurableSet_box ε ζ), inter_eq_self_of_subset_left (box_subset ε ζ),
      lintegral_box_mul ε ζ (hk z.1) (hk z.2)]
    calc _ ≤ _ := mul_le_mul' (hA ζ.1 hζ.1 z.1 hz.1) (hA ζ.2 hζ.2 z.2 hz.2)
      _ = _ := by push_cast; ring
  · congr 1
    refine lintegral_congr fun η ↦ ?_
    simp only [k, boxAvg]
    ring

/-! ## The near part -/

/-- The logarithm `log |φ|⁻²` as an extended nonnegative function. -/
@[expose] noncomputable def logPhi (x : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (‖1 - conj x.1 * x.2‖ ^ 2 / ‖x.1 - x.2‖ ^ 2))

/-- The inner integral of the near part, after the sub-mean value step in the first variable. -/
@[expose] noncomputable def nearAvg (μ : Measure (ℂ × ℂ)) (δ : ℝ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  invSq z.1 * invSq z.2 * ∫⁻ ζ in {ζ | (ζ, z) ∈ boxRel δ}, logPhi (ζ.2, z.2) ∂μ

theorem measurable_logPhi_snd :
    Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ logPhi (x.1.2, x.2.2) :=
  measurable_log.comp (by fun_prop : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ (x.1.2, x.2.2))

theorem measurable_nearAvg (μ : Measure (ℂ × ℂ)) [SFinite μ] (δ : ℝ) :
    Measurable (nearAvg μ δ) := by
  have h := (measurable_logPhi_snd.indicator (measurableSet_boxRel δ)).lintegral_prod_left'
    (μ := μ)
  refine ((measurable_invSq.comp measurable_fst).mul (measurable_invSq.comp measurable_snd)).mul ?_
  convert h using 2 with z
  have hS : MeasurableSet {ζ | (ζ, z) ∈ boxRel δ} :=
    measurable_prodMk_right (measurableSet_boxRel δ)
  rw [← lintegral_indicator hS]
  rfl

/-- The near part, pointwise: the sub-mean value step in the first variable (p. 114, top). -/
theorem exists_near_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ → μ (disc ×ˢ disc)ᶜ = 0 → ∀ z ∈ disc ×ˢ disc,
      invSq z.2 * ∫⁻ ζ in {ζ | ζ.2 ∈ pdisc δ z.2}, pKer ζ.1 z.1 * logPhi (ζ.2, z.2) ∂μ ≤
        C * ∫⁻ η in disc, pKer η z.1 * nearAvg μ δ (η, z.2) := by
  obtain ⟨A, hA⟩ := exists_pKer_le_lintegral hδ0 hδ1
  refine ⟨A, fun μ _ hμ z hz ↦ ?_⟩
  have hl : Measurable fun ζ : ℂ × ℂ ↦ logPhi (ζ.2, z.2) :=
    measurable_log.comp (by fun_prop : Measurable fun ζ : ℂ × ℂ ↦ (ζ.2, z.2))
  have hk : Measurable fun η ↦ pKer η z.1 * invSq η :=
    (measurable_pKer_comp measurable_id measurable_const).mul measurable_invSq
  set ν := (μ.restrict {ζ | ζ.2 ∈ pdisc δ z.2}).withDensity fun ζ ↦ logPhi (ζ.2, z.2)
  have hE : MeasurableSet {x : (ℂ × ℂ) × ℂ | (x.1.1, x.2) ∈ pdiscRel δ} :=
    (by fun_prop : Measurable fun x : (ℂ × ℂ) × ℂ ↦ (x.1.1, x.2)) (measurableSet_pdiscRel δ)
  have hae : ∀ᵐ ζ ∂ν, ζ ∈ disc ×ˢ disc := by
    refine (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae ?_)
    exact hμ
  have hpm : Measurable fun ζ : ℂ × ℂ ↦ pKer ζ.1 z.1 :=
    measurable_pKer_comp measurable_fst measurable_const
  have h1 := lintegral_le_of_le_average (μ := ν) (m := volume.restrict disc) hE hk (C := (A : ℝ≥0∞))
    (K := fun ζ ↦ pKer ζ.1 z.1) (by
      filter_upwards [hae] with ζ hζ
      refine (hA ζ.1 hζ.1 z.1 hz.1).trans_eq ?_
      rw [← lintegral_indicator_pdiscRel hζ.1]
      rfl)
  have h2 : ∫⁻ ζ in {ζ | ζ.2 ∈ pdisc δ z.2}, pKer ζ.1 z.1 * logPhi (ζ.2, z.2) ∂μ =
      ∫⁻ ζ, pKer ζ.1 z.1 ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hl hpm]
    exact lintegral_congr fun ζ ↦ mul_comm _ _
  rw [h2]
  have hi : invSq z.2 ≠ ∞ := ENNReal.ofReal_ne_top
  calc _ ≤ _ := mul_le_mul' le_rfl h1
    _ = A * ∫⁻ η in disc, invSq z.2 * (pKer η z.1 * invSq η *
          ν {ζ | (ζ, η) ∈ {x : (ℂ × ℂ) × ℂ | (x.1.1, x.2) ∈ pdiscRel δ}}) := by
        rw [lintegral_const_mul' _ _ hi]; ring
    _ = _ := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_disc fun η _ ↦ ?_
        have hSη : MeasurableSet {ζ : ℂ × ℂ | (ζ, η) ∈
            {x : (ℂ × ℂ) × ℂ | (x.1.1, x.2) ∈ pdiscRel δ}} := measurable_prodMk_right hE
        simp only [nearAvg]
        rw [withDensity_apply _ hSη, Measure.restrict_restrict hSη]
        have e : {ζ : ℂ × ℂ | (ζ, η) ∈ {x : (ℂ × ℂ) × ℂ | (x.1.1, x.2) ∈ pdiscRel δ}} ∩
            {ζ | ζ.2 ∈ pdisc δ z.2} = {ζ | (ζ, (η, z.2)) ∈ boxRel δ} := by
          ext ζ
          simp [mem_boxRel, mem_pdiscRel, hz.2]
        rw [e]; ring

/-- The hypothesis of `lintegral_near_rpow_le` for the logarithm in the second variable. -/
theorem exists_box_log_le {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc ×ˢ disc,
      ∫⁻ z in pdisc δ ζ.1 ×ˢ pdisc δ ζ.2, (invSq z.1 * invSq z.2 * logPhi (ζ.2, z.2)) ^ p ≤
        C * ∫⁻ z in pdisc δ ζ.1 ×ˢ pdisc δ ζ.2, (invSq z.1 * invSq z.2) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨A, hA⟩ := exists_invSq_le hδ0 hδ1
  obtain ⟨B, hB⟩ := exists_lintegral_log_rpow_le hp hδ0 hδ1
  obtain ⟨C, hC⟩ := exists_mul_le_lintegral_pdisc hδ0 hδ1
  -- in one variable
  have hA' : ∀ ζ ∈ disc, ∀ η ∈ pdisc δ ζ, invSq η ≤ A * invSq ζ := fun ζ hζ η hη ↦
    hA η hη.1 ζ ((mem_pdisc_comm hη.1 hζ).1 hη)
  have h2 : ∀ ζ ∈ disc, ∫⁻ z in pdisc δ ζ, (invSq z * logPhi (ζ, z)) ^ p ≤
      (A ^ p * B * (C * A ^ p) : ℝ≥0) * ∫⁻ z in pdisc δ ζ, invSq z ^ p := by
    intro ζ hζ
    have hAp : (A : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top
    have hi : (A * invSq ζ) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    calc _ ≤ ∫⁻ z in pdisc δ ζ, (A * invSq ζ) ^ p * logPhi (ζ, z) ^ p := by
          refine setLIntegral_mono' (measurableSet_pdisc δ ζ) fun z hz ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
          gcongr
          exact hA' ζ hζ z hz
      _ ≤ (A * invSq ζ) ^ p * (B * ENNReal.ofReal (rho ζ ^ 2)) := by
          rw [lintegral_const_mul' _ _ hi]
          gcongr
          exact hB ζ hζ
      _ = A ^ p * B * (ENNReal.ofReal (rho ζ ^ 2) * invSq ζ ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]; ring
      _ ≤ A ^ p * B * (C * ∫⁻ z in pdisc δ ζ, A ^ p * invSq z ^ p) := by
          refine mul_le_mul' le_rfl (hC ζ hζ _ _ fun η hη ↦ ?_)
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
          exact ENNReal.rpow_le_rpow (hA ζ hζ η hη) hp0
      _ = _ := by
          rw [lintegral_const_mul' _ _ hAp]
          push_cast [ENNReal.coe_rpow_of_nonneg _ hp0]
          ring
  refine ⟨A ^ p * B * (C * A ^ p), fun ζ hζ ↦ ?_⟩
  have hm1 : Measurable fun z ↦ invSq z ^ p := measurable_invSq.pow_const p
  have hm2 : Measurable fun z ↦ (invSq z * logPhi (ζ.2, z)) ^ p :=
    (measurable_invSq.mul (measurable_log.comp measurable_prodMk_left)).pow_const p
  have e1 : ∀ z : ℂ × ℂ, (invSq z.1 * invSq z.2 * logPhi (ζ.2, z.2)) ^ p =
      invSq z.1 ^ p * (invSq z.2 * logPhi (ζ.2, z.2)) ^ p := fun z ↦ by
    rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  have e2 : ∀ z : ℂ × ℂ, (invSq z.1 * invSq z.2) ^ p = invSq z.1 ^ p * invSq z.2 ^ p :=
    fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0
  simp only [e1, e2]
  rw [lintegral_box_mul δ ζ hm1 hm2, lintegral_box_mul δ ζ hm1 hm1, mul_left_comm]
  gcongr
  exact h2 ζ.2 hζ.2

/-- The near part in `Lᵖ` (pp. 114-115). -/
theorem exists_nearAvg_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ →
      ∫⁻ z in disc ×ˢ disc, nearAvg μ δ z ^ p ≤ C * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p := by
  obtain ⟨δ, hδ0, -, hδ1, hδ⟩ := exists_pdisc_subset_of_common hε0
  obtain ⟨C, hC⟩ := exists_box_log_le hp hδ0 hδ1
  refine ⟨δ, hδ0, hδ1, C, fun μ hμ ↦ ?_⟩
  refine lintegral_near_rpow_le (μ := μ) (m := volume.restrict (disc ×ˢ disc))
    (v := fun z ↦ invSq z.1 * invSq z.2) (L := fun x ↦ logPhi (x.1.2, x.2.2))
    (measurableSet_boxRel δ) (measurableSet_boxRel ε) measurable_logPhi_snd
    ((measurable_invSq.comp measurable_fst).mul (measurable_invSq.comp measurable_snd)) hp ?_ ?_
  · intro ζ z η hz hη x hx
    have h1 := mem_boxRel.1 hz
    have h2 := mem_boxRel.1 hη
    have h3 := mem_boxRel.1 hx
    simp only [mem_pdiscRel] at h1 h2 h3
    refine mem_boxRel.2 ?_
    simp only [mem_pdiscRel]
    exact ⟨⟨h2.1.1, hδ _ h1.1.1 _ h2.1.1 _ h1.1.2 h2.1.2 h3.1.2⟩,
      h2.2.1, hδ _ h1.2.1 _ h2.2.1 _ h1.2.2 h2.2.2 h3.2.2⟩
  · intro ζ
    by_cases hζ : ζ ∈ disc ×ˢ disc
    · rw [setOf_mem_boxRel_right hζ, Measure.restrict_restrict (measurableSet_box δ ζ),
        inter_eq_self_of_subset_left (box_subset δ ζ)]
      exact hC ζ hζ
    · have e : {z | (ζ, z) ∈ boxRel δ} = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz ↦ hζ ?_
        have h1 := mem_boxRel.1 hz
        simp only [mem_pdiscRel] at h1
        exact ⟨h1.1.2.1, h1.2.2.1⟩
      rw [e]; simp

/-! ## The norm estimate -/

/-- Pointwise splitting of the kernel of Lemma 2.8. -/
theorem lemma28_kernel_le {δ : ℝ} (hδ0 : 0 < δ) {ζ z : ℂ × ℂ} (hζ : ζ ∈ disc ×ˢ disc)
    (hz : z ∈ disc ×ˢ disc) :
    pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ≤
      ENNReal.ofReal (1 + δ⁻¹ ^ 2) * (pKer ζ.1 z.1 * pKer ζ.2 z.2) +
        4 * invSq z.2 * {ζ : ℂ × ℂ | ζ.2 ∈ pdisc δ z.2}.indicator
          (fun ζ ↦ pKer ζ.1 z.1 * logPhi (ζ.2, z.2)) ζ := by
  have hd : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + δ⁻¹ ^ 2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by have := sq_nonneg δ⁻¹; linarith)
  have hN := norm_one_sub_pos hζ.2 hz.2
  have hρ := rho_pos hz.2
  by_cases hm : ζ ∈ {ζ : ℂ × ℂ | ζ.2 ∈ pdisc δ z.2}
  · rw [indicator_of_mem hm]
    have h1 : pKer ζ.2 z.2 ≤ 4 * invSq z.2 := by
      rw [pKer, invSq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h2 : rho z.2 ≤ 2 * ‖1 - conj ζ.2 * z.2‖ := by
        rw [Complex.norm_one_sub_conj_mul_comm]; exact rho_le_two_mul hz.2 hζ.2
      calc rho z.2 ^ 2 ≤ (2 * ‖1 - conj ζ.2 * z.2‖) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ = 1 * (pKer ζ.1 z.1 * pKer ζ.2 z.2) +
          pKer ζ.2 z.2 * (pKer ζ.1 z.1 * logPhi (ζ.2, z.2)) := by ring
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hm, mul_zero, add_zero, mul_comm]
    gcongr
    have h1 := div_le_inv_of_notMem_pdisc hδ0 hζ.2 hm
    rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
    gcongr
    refine ENNReal.ofReal_le_ofReal ?_
    simp only
    rw [← div_pow]
    calc _ ≤ (‖1 - conj ζ.2 * z.2‖ / ‖ζ.2 - z.2‖) ^ 2 := Real.log_le_self (by positivity)
      _ ≤ _ := by gcongr

/-- The integrated form of `lemma28_kernel_le`. -/
theorem lemma28_integral_le {δ : ℝ} (hδ0 : 0 < δ) {μ : Measure (ℂ × ℂ)}
    (hμ : μ (disc ×ˢ disc)ᶜ = 0) {z : ℂ × ℂ} (hz : z ∈ disc ×ˢ disc) :
    ∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ ≤
      ENNReal.ofReal (1 + δ⁻¹ ^ 2) * (∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 ∂μ) + 4 * (invSq z.2 *
        ∫⁻ ζ in {ζ | ζ.2 ∈ pdisc δ z.2}, pKer ζ.1 z.1 * logPhi (ζ.2, z.2) ∂μ) := by
  have hae : ∀ᵐ ζ ∂μ, ζ ∈ disc ×ˢ disc := hμ
  have hm : Measurable fun ζ : ℂ × ℂ ↦ pKer ζ.1 z.1 * pKer ζ.2 z.2 :=
    (measurable_pKer_comp measurable_fst measurable_const).mul
      (measurable_pKer_comp measurable_snd measurable_const)
  have hSz : MeasurableSet {ζ : ℂ × ℂ | ζ.2 ∈ pdisc δ z.2} :=
    measurable_snd (measurableSet_pdisc δ z.2)
  have h4 : 4 * invSq z.2 ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  calc _ ≤ _ := lintegral_mono_ae (hae.mono fun ζ hζ ↦ lemma28_kernel_le hδ0 hζ hz)
    _ = _ := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
          lintegral_const_mul' _ _ h4, lintegral_indicator hSz, mul_assoc 4]

theorem measurable_farPotential {G : ℂ × ℂ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun z : ℂ × ℂ ↦
      ∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * G η := by
  have e3 : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ pKer x.1.1 x.2.1 :=
    measurable_pKer_comp (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have e4 : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ pKer x.1.2 x.2.2 :=
    measurable_pKer_comp (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  exact ((e3.mul e4).mul (hG.comp measurable_fst)).lintegral_prod_left'

/-- Lemma 2.8 as a norm estimate, for measures on the bidisc. -/
theorem exists_lintegral_lemma28_le {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ → μ (disc ×ˢ disc)ᶜ = 0 →
      ∫⁻ z in disc ×ˢ disc,
        (∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ) ^ p ≤
        C * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  obtain ⟨δ, hδ0, hδ1, C₅, h₅⟩ := exists_nearAvg_rpow_le hp.le hε0
  obtain ⟨C₁, h₁⟩ := exists_far_le hε0 hε1
  obtain ⟨C₂, h₂⟩ := exists_near_le hδ0 hδ1
  obtain ⟨C₃, h₃⟩ := lintegral_pKer_prod_rpow_le hp
  obtain ⟨C₄, h₄⟩ := lintegral_pKer_rpow_le hp
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal (1 + δ⁻¹ ^ 2) := ⟨_, rfl⟩
  refine ⟨2 ^ (p - 1) * ((a * C₁) ^ p * C₃ + (4 * C₂) ^ p * (C₄ * C₅)), fun μ hμs hμ ↦ ?_⟩
  have hS : MeasurableSet (disc ×ˢ disc) := measurableSet_disc.prod measurableSet_disc
  set P : ℂ × ℂ → ℝ≥0∞ := fun z ↦
    ∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * boxAvg μ ε η
  set Q : ℂ × ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ η in disc, pKer η z.1 * nearAvg μ δ (η, z.2)
  have hb := measurable_boxAvg μ ε
  have hPm : Measurable P := measurable_farPotential hb
  have key : ∀ z ∈ disc ×ˢ disc,
      (∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ) ^ p ≤
        2 ^ (p - 1) * ((a * C₁) ^ p * P z ^ p + (4 * C₂) ^ p * Q z ^ p) := by
    intro z hz
    refine (ENNReal.rpow_le_rpow (lemma28_integral_le hδ0 hμ hz) hp0).trans ?_
    rw [← ha]
    calc _ ≤ (a * C₁ * P z + 4 * C₂ * Q z) ^ p := by
          refine ENNReal.rpow_le_rpow ?_ hp0
          rw [mul_assoc, mul_assoc]
          exact add_le_add (mul_le_mul' le_rfl (h₁ μ hμs hμ z hz))
            (mul_le_mul' le_rfl (h₂ μ hμs hμ z hz))
      _ ≤ 2 ^ (p - 1) * ((a * C₁ * P z) ^ p + (4 * C₂ * Q z) ^ p) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ (P z) hp0, ENNReal.mul_rpow_of_nonneg _ (Q z) hp0]
  have hQle : ∫⁻ z in disc ×ˢ disc, Q z ^ p ≤
      C₄ * (C₅ * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (h₅ μ hμs))
    have hν := restrict_bidisc
    rw [coe_bidisc] at hν
    rw [hν]
    exact lintegral_rpow_prod_fst_le (T := fun g z ↦ ∫⁻ w in disc, pKer w z * g w) h₄
      (measurable_nearAvg μ δ).aemeasurable
  have c1 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp1 (by simp)
  have c2 : ((a : ℝ≥0∞) * C₁) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
  have c3 : ((4 : ℝ≥0∞) * C₂) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0
    (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
  calc _ ≤ ∫⁻ z in disc ×ˢ disc,
        2 ^ (p - 1) * ((a * C₁) ^ p * P z ^ p + (4 * C₂) ^ p * Q z ^ p) :=
        setLIntegral_mono' hS key
    _ = 2 ^ (p - 1) * ((a * C₁) ^ p * (∫⁻ z in disc ×ˢ disc, P z ^ p) +
          (4 * C₂) ^ p * ∫⁻ z in disc ×ˢ disc, Q z ^ p) := by
        rw [lintegral_const_mul' _ _ c1, lintegral_add_left ((hPm.pow_const p).const_mul _),
          lintegral_const_mul' _ _ c2, lintegral_const_mul' _ _ c3]
    _ ≤ 2 ^ (p - 1) * ((a * C₁) ^ p * (C₃ * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p) +
          (4 * C₂) ^ p * (C₄ * (C₅ * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p))) := by
        gcongr
        exact h₃ _ hb
    _ = _ := by
        push_cast [ENNReal.coe_rpow_of_nonneg _ hp0, ENNReal.coe_rpow_of_nonneg _ hp1]
        ring

/-! ## Lemma 2.8 -/

/-- The hypothesis of Lemma 2.8 implies that `μ` is σ-finite on the bidisc. -/
theorem sigmaFinite_restrict_of_lintegral_lt_top {μ : Measure (ℂ × ℂ)} {p : ℝ} (hp : 0 < p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ : ∫⁻ z in disc ×ˢ disc, (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
      volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞) :
    SigmaFinite (μ.restrict (disc ×ˢ disc)) := by
  have hvol : ∀ z ∈ disc ×ˢ disc, volume (pdisc ε z.1 ×ˢ pdisc ε z.2) ≠ 0 ∧
      volume (pdisc ε z.1 ×ˢ pdisc ε z.2) ≠ ∞ := by
    intro z hz
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ⟨mul_ne_zero (volume_pdisc_pos hε0 hε1 hz.1).ne' (volume_pdisc_pos hε0 hε1 hz.2).ne',
      ENNReal.mul_ne_top (volume_pdisc_lt_top _ _).ne (volume_pdisc_lt_top _ _).ne⟩
  -- every point lies in a box of finite measure
  have h1 : ∀ x ∈ disc ×ˢ disc, ∃ z ∈ disc ×ˢ disc, x ∈ pdisc ε z.1 ×ˢ pdisc ε z.2 ∧
      μ (pdisc ε z.1 ×ˢ pdisc ε z.2) < ∞ := by
    intro x hx
    by_contra! hcon
    refine hμ.ne (top_le_iff.1 ?_)
    calc (∞ : ℝ≥0∞) = ∞ * volume (pdisc ε x.1 ×ˢ pdisc ε x.2) :=
          (ENNReal.top_mul (hvol x hx).1).symm
      _ = ∫⁻ _ in pdisc ε x.1 ×ˢ pdisc ε x.2, (∞ : ℝ≥0∞) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in pdisc ε x.1 ×ˢ pdisc ε x.2, (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
            volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p := by
          refine setLIntegral_mono' (measurableSet_box ε x) fun z hz ↦ ?_
          have hzD := box_subset ε x hz
          have hxz : x ∈ pdisc ε z.1 ×ˢ pdisc ε z.2 :=
            ⟨(mem_pdisc_comm hx.1 hzD.1).2 hz.1, (mem_pdisc_comm hx.2 hzD.2).2 hz.2⟩
          rw [top_le_iff.1 (hcon z hzD hxz), ENNReal.top_div_of_ne_top (hvol z hzD).2,
            ENNReal.top_rpow_of_pos hp]
      _ ≤ _ := lintegral_mono_set (box_subset ε x)
  choose! c hc hxc hfin using h1
  obtain ⟨t, hts, htc, htU⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := disc ×ˢ disc)
    (f := fun x ↦ pdisc ε (c x).1 ×ˢ pdisc ε (c x).2) fun x hx ↦
      mem_nhdsWithin_of_mem_nhds (((isOpen_pdisc (hc x hx).1).prod
        (isOpen_pdisc (hc x hx).2)).mem_nhds (hxc x hx))
  refine Measure.sigmaFinite_of_countable (S := insert (disc ×ˢ disc)ᶜ
    ((fun x ↦ pdisc ε (c x).1 ×ˢ pdisc ε (c x).2) '' t)) ((htc.image _).insert _) ?_ ?_
  · rintro s (rfl | ⟨x, hx, rfl⟩)
    · have hS : MeasurableSet (disc ×ˢ disc) := measurableSet_disc.prod measurableSet_disc
      rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · exact (Measure.restrict_apply_le _ _).trans_lt (hfin x (hts hx))
  · rw [sUnion_insert, sUnion_image, eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ disc ×ˢ disc
    · exact Or.inr (htU hx)
    · exact Or.inl hx

/-- **Lemma 2.8**, for `1 < p` (it is false for `p = 1`). In Lean the logarithm is `0`, not `+∞`,
at `ζ₂ = z₂`; this changes the inner integral only for a null set of `z`. -/
theorem lemma28 {μ : Measure (ℂ × ℂ)} {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
      volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (∫⁻ ζ in (bidisc : Set (ℂ × ℂ)),
      ENNReal.ofReal ((1 + Real.log (‖1 - conj ζ.2 * z.2‖ ^ 2 / ‖ζ.2 - z.2‖ ^ 2)) /
        (‖1 - conj ζ.1 * z.1‖ ^ 2 * ‖1 - conj ζ.2 * z.2‖ ^ 2)) ∂μ) ^ p < ∞ := by
  rw [coe_bidisc] at hμ ⊢
  have hp0 : 0 < p := by linarith
  have hS : MeasurableSet (disc ×ˢ disc) := measurableSet_disc.prod measurableSet_disc
  have hσ := sigmaFinite_restrict_of_lintegral_lt_top hp0 hε0 hε1 hμ
  obtain ⟨C, hC⟩ := exists_lintegral_lemma28_le hp hε0 hε1
  obtain ⟨B, hB⟩ := exists_invSq_mul_volume_le hε0 hε1
  have hν0 : μ.restrict (disc ×ˢ disc) (disc ×ˢ disc)ᶜ = 0 := by
    rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
  have h1 := hC (μ.restrict (disc ×ˢ disc)) inferInstance hν0
  -- the kernel
  have h2 : ∀ z ∈ disc ×ˢ disc, ∫⁻ ζ in disc ×ˢ disc,
      ENNReal.ofReal ((1 + Real.log (‖1 - conj ζ.2 * z.2‖ ^ 2 / ‖ζ.2 - z.2‖ ^ 2)) /
        (‖1 - conj ζ.1 * z.1‖ ^ 2 * ‖1 - conj ζ.2 * z.2‖ ^ 2)) ∂μ =
      ∫⁻ ζ in disc ×ˢ disc, pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ := by
    intro z hz
    refine setLIntegral_congr_fun hS fun ζ hζ ↦ ?_
    have hl : 0 ≤ Real.log (‖1 - conj ζ.2 * z.2‖ ^ 2 / ‖ζ.2 - z.2‖ ^ 2) := by
      rcases (norm_nonneg (ζ.2 - z.2)).eq_or_lt with hd | hd
      · simp [← hd]
      · refine Real.log_nonneg ?_
        rw [one_le_div (by positivity)]
        have := (norm_sub_lt_norm_one_sub hζ.2 hz.2).le
        gcongr
    simp only [pKer, logPhi]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hl,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_div_comm, one_mul, one_div, ← div_eq_inv_mul]
  -- the density
  have h3 : ∀ z ∈ disc ×ˢ disc, boxAvg (μ.restrict (disc ×ˢ disc)) ε z ≤
      (B * B : ℝ≥0) * (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
        volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) := by
    intro z hz
    have hv : volume (pdisc ε z.1 ×ˢ pdisc ε z.2) =
        volume (pdisc ε z.1) * volume (pdisc ε z.2) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hv0 : volume (pdisc ε z.1) * volume (pdisc ε z.2) ≠ 0 :=
      mul_ne_zero (volume_pdisc_pos hε0 hε1 hz.1).ne' (volume_pdisc_pos hε0 hε1 hz.2).ne'
    have hvt : volume (pdisc ε z.1) * volume (pdisc ε z.2) ≠ ∞ :=
      ENNReal.mul_ne_top (volume_pdisc_lt_top _ _).ne (volume_pdisc_lt_top _ _).ne
    rw [boxAvg, setOf_mem_boxRel_left hz, hv]
    have hw : invSq z.1 * invSq z.2 ≤ (B * B : ℝ≥0) / (volume (pdisc ε z.1) *
        volume (pdisc ε z.2)) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt)]
      calc _ = (invSq z.1 * volume (pdisc ε z.1)) * (invSq z.2 * volume (pdisc ε z.2)) := by ring
        _ ≤ B * B := mul_le_mul' (hB z.1 hz.1) (hB z.2 hz.2)
        _ = _ := by push_cast; rfl
    calc _ ≤ (B * B : ℝ≥0) / (volume (pdisc ε z.1) * volume (pdisc ε z.2)) *
          μ (pdisc ε z.1 ×ˢ pdisc ε z.2) := mul_le_mul' hw (Measure.restrict_apply_le _ _)
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have h4 : ((B * B : ℝ≥0) : ℝ≥0∞) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
  calc _ = ∫⁻ z in disc ×ˢ disc, (∫⁻ ζ in disc ×ˢ disc,
        pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ) ^ p :=
        setLIntegral_congr_fun hS fun z hz ↦ by simp only [h2 z hz]
    _ ≤ _ := h1
    _ ≤ C * ∫⁻ z in disc ×ˢ disc, (B * B : ℝ≥0) ^ p * (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
        volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' hS fun z hz ↦ ?_)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact ENNReal.rpow_le_rpow (h3 z hz) hp0.le
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ h4]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top h4.lt_top hμ)

end ZB
