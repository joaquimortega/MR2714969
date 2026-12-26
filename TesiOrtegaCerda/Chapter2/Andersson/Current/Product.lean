/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.OneKernel

/-!
# Andersson's formula for currents: kernels in the bidisc

For admissible one-variable kernels `a`, `b` of orders `p`, `q` and a continuous function `φ` with
compact support in the bidisc, `ζ ↦ ∫ a(ζ₁, z₁) b(ζ₂, z₂) φ(z) dm(z)` is continuous and bounded by
`C (1 - |ζ₁|²)^p (1 - |ζ₂|²)^q` (blueprint `M50_GeneralData.md`, step C1).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

variable {a b : ℂ → ℂ → ℂ} {p q : ℕ} {r : ℝ} {φ : ℂ × ℂ → ℂ}

/-- The closed bidisc of radius `r`. -/
def box (r : ℝ) : Set (ℂ × ℂ) := closedBall 0 r ×ˢ closedBall 0 r

/-- The weight `(1 - |ζ₁|²)^p (1 - |ζ₂|²)^q`. -/
def weight (p q : ℕ) (ζ : ℂ × ℂ) : ℝ := rho ζ.1 ^ p * rho ζ.2 ^ q

lemma isCompact_box (r : ℝ) : IsCompact (box r) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

lemma measurableSet_box' (r : ℝ) : MeasurableSet (box r) :=
  measurableSet_closedBall.prod measurableSet_closedBall

lemma box_subset_bidisc (hr : r < 1) : box r ⊆ (bidisc : Set (ℂ × ℂ)) := fun _ hz ↦
  ⟨closedBall_subset_ball hr hz.1, closedBall_subset_ball hr hz.2⟩

lemma weight_nonneg {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : 0 ≤ weight p q ζ :=
  mul_nonneg (pow_nonneg (rho_pos hζ.1).le _) (pow_nonneg (rho_pos hζ.2).le _)

lemma lintegral_box_mul {f g : ℂ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    ∫⁻ z in box r, f z.1 * g z.2
      = (∫⁻ x in closedBall (0 : ℂ) r, f x) * ∫⁻ y in closedBall (0 : ℂ) r, g y := by
  rw [box, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

lemma NiceKer.measurable_apply (h : NiceKer a p) (ζ : ℂ) : Measurable fun z ↦ a ζ z :=
  h.meas.comp measurable_prodMk_left

/-- The integral of `|a b|` over a smaller bidisc is bounded by the weight. -/
lemma exists_lintegral_prod_le (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ (bidisc : Set (ℂ × ℂ)),
      ∫⁻ z in box r, ‖a ζ.1 z.1 * b ζ.2 z.2‖ₑ ≤ C * ENNReal.ofReal (weight p q ζ) := by
  obtain ⟨A, hA⟩ := ha.bound r hr0 hr
  obtain ⟨B, hB⟩ := hb.bound r hr0 hr
  refine ⟨A * B, fun ζ hζ ↦ ?_⟩
  simp only [eNorm_mul]
  rw [lintegral_box_mul (ha.measurable_apply _).eNorm (hb.measurable_apply _).eNorm]
  refine (mul_le_mul' (hA _ hζ.1) (hB _ hζ.2)).trans_eq ?_
  rw [weight, ENNReal.ofReal_mul (pow_nonneg (rho_pos hζ.1).le _), ENNReal.coe_mul]
  ring

/-- The product kernel is continuous in `L¹` of a smaller bidisc. -/
lemma tendsto_lintegral_prod_sub (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    {ζ₀ : ℂ × ℂ} (hζ₀ : ζ₀ ∈ (bidisc : Set (ℂ × ℂ))) :
    Tendsto (fun ζ : ℂ × ℂ ↦
      ∫⁻ z in box r, ‖a ζ.1 z.1 * b ζ.2 z.2 - a ζ₀.1 z.1 * b ζ₀.2 z.2‖ₑ) (𝓝 ζ₀) (𝓝 0) := by
  obtain ⟨A, hA⟩ := ha.bound r hr0 hr
  obtain ⟨B, hB⟩ := hb.bound r hr0 hr
  have hA' : ∀ x ∈ disc, ∫⁻ z in closedBall (0 : ℂ) r, ‖a x z‖ₑ ≤ A := fun x hx ↦
    (hA x hx).trans (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2
      (pow_le_one₀ (rho_pos hx).le (by simp only [rho]; nlinarith [norm_nonneg x]))))
  have hB' : ∀ x ∈ disc, ∫⁻ z in closedBall (0 : ℂ) r, ‖b x z‖ₑ ≤ B := fun x hx ↦
    (hB x hx).trans (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2
      (pow_le_one₀ (rho_pos hx).le (by simp only [rho]; nlinarith [norm_nonneg x]))))
  have h1 := (ha.cont r hr0 hr _ hζ₀.1).comp (continuous_fst.tendsto ζ₀)
  have h2 := (hb.cont r hr0 hr _ hζ₀.2).comp (continuous_snd.tendsto ζ₀)
  have h := (ENNReal.Tendsto.mul_const (b := (B : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top))
  rw [zero_mul, mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [bidisc.isOpen.mem_nhds hζ₀] with ζ hζ
  have m1 : Measurable fun x ↦ ‖a ζ.1 x - a ζ₀.1 x‖ₑ :=
    ((ha.measurable_apply _).sub (ha.measurable_apply _)).eNorm
  have m2 : Measurable fun y ↦ ‖b ζ.2 y - b ζ₀.2 y‖ₑ :=
    ((hb.measurable_apply _).sub (hb.measurable_apply _)).eNorm
  have m3 := (hb.measurable_apply ζ.2).eNorm
  have m4 := (ha.measurable_apply ζ₀.1).eNorm
  calc _ ≤ ∫⁻ z in box r, (‖a ζ.1 z.1 - a ζ₀.1 z.1‖ₑ * ‖b ζ.2 z.2‖ₑ
          + ‖a ζ₀.1 z.1‖ₑ * ‖b ζ.2 z.2 - b ζ₀.2 z.2‖ₑ) := by
        refine lintegral_mono fun z ↦ ?_
        have e : a ζ.1 z.1 * b ζ.2 z.2 - a ζ₀.1 z.1 * b ζ₀.2 z.2
            = (a ζ.1 z.1 - a ζ₀.1 z.1) * b ζ.2 z.2
              + a ζ₀.1 z.1 * (b ζ.2 z.2 - b ζ₀.2 z.2) := by ring
        rw [e]
        refine (eNorm_add_le _ _).trans_eq ?_
        rw [eNorm_mul, eNorm_mul]
    _ ≤ _ := by
        have m5 : Measurable fun z : ℂ × ℂ ↦ ‖a ζ.1 z.1 - a ζ₀.1 z.1‖ₑ * ‖b ζ.2 z.2‖ₑ :=
          (m1.comp measurable_fst).mul (m3.comp measurable_snd)
        rw [lintegral_add_left m5, lintegral_box_mul m1 m3, lintegral_box_mul m4 m2]
        exact add_le_add (mul_le_mul_right (hB' _ hζ.2) _) (mul_le_mul_left (hA' _ hζ₀.1) _)

/-! ### The integrals against a test function -/

/-- A continuous function supported in a smaller bidisc is bounded. -/
lemma exists_bound_of_support (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖φ z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_box r).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ box r
  · exact (hM z hz).trans (le_max_left _ _)
  · simp [hs z hz]

/-- `∫ a(ζ₁, z₁) b(ζ₂, z₂) φ(z) dm(z)`. -/
def kerInt (a b : ℂ → ℂ → ℂ) (φ : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ :=
  ∫ z, a ζ.1 z.1 * b ζ.2 z.2 * φ z

lemma kerInt_eq_setIntegral (hs : ∀ z ∉ box r, φ z = 0) (ζ : ℂ × ℂ) :
    kerInt a b φ ζ = ∫ z in box r, a ζ.1 z.1 * b ζ.2 z.2 * φ z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hs z hz, mul_zero]).symm

lemma integrableOn_prod_mul (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    IntegrableOn (fun z ↦ a ζ.1 z.1 * b ζ.2 z.2 * φ z) (box r) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_support hφ hs
  obtain ⟨C, hC⟩ := exists_lintegral_prod_le ha hb hr0 hr
  have hm : Measurable fun z : ℂ × ℂ ↦ a ζ.1 z.1 * b ζ.2 z.2 :=
    ((ha.measurable_apply _).comp measurable_fst).mul
      ((hb.measurable_apply _).comp measurable_snd)
  have h : IntegrableOn (fun z : ℂ × ℂ ↦ a ζ.1 z.1 * b ζ.2 z.2) (box r) :=
    ⟨hm.aestronglyMeasurable,
      (hC ζ hζ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  exact h.mul_bdd (c := M) hφ.aestronglyMeasurable (ae_of_all _ hM)

/-- **The weighted bound**. -/
lemma exists_norm_kerInt_le (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ (bidisc : Set (ℂ × ℂ)), ‖kerInt a b φ ζ‖ ≤ C * weight p q ζ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_support hφ hs
  obtain ⟨C, hC⟩ := exists_lintegral_prod_le ha hb hr0 hr
  refine ⟨M * C, mul_nonneg hM0 C.coe_nonneg, fun ζ hζ ↦ ?_⟩
  have hw : 0 ≤ weight p q ζ := weight_nonneg hζ
  have h : ‖kerInt a b φ ζ‖ₑ ≤ ENNReal.ofReal (M * C * weight p q ζ) := by
    rw [kerInt_eq_setIntegral hs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ z in box r, ‖a ζ.1 z.1 * b ζ.2 z.2 * φ z‖ₑ
        ≤ ∫⁻ z in box r, ENNReal.ofReal M * ‖a ζ.1 z.1 * b ζ.2 z.2‖ₑ := by
          refine lintegral_mono fun z ↦ ?_
          rw [eNorm_mul, mul_comm, ← ofReal_norm (φ z)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM z)) _
      _ ≤ ENNReal.ofReal M * (C * ENNReal.ofReal (weight p q ζ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hC ζ hζ) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hM0 C.coe_nonneg), ENNReal.ofReal_mul hM0,
            ENNReal.ofReal_coe_nnreal, mul_assoc]
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hM0 C.coe_nonneg) hw)).1 h

/-- **Continuity** of `∫ a b φ` in the bidisc. -/
lemma continuousOn_kerInt (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0) :
    ContinuousOn (kerInt a b φ) (bidisc : Set (ℂ × ℂ)) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_support hφ hs
  intro ζ₀ hζ₀
  refine ContinuousAt.continuousWithinAt (tendsto_iff_edist_tendsto_0.2 ?_)
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    (tendsto_lintegral_prod_sub ha hb hr0 hr hζ₀) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [bidisc.isOpen.mem_nhds hζ₀] with ζ hζ
  rw [eDist_eq_eNorm_sub, kerInt_eq_setIntegral hs, kerInt_eq_setIntegral hs, ← integral_sub
    (integrableOn_prod_mul ha hb hr0 hr hφ hs hζ) (integrableOn_prod_mul ha hb hr0 hr hφ hs hζ₀),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
  rw [← sub_mul, eNorm_mul, mul_comm, ← ofReal_norm (φ z)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM z)) _

/-! ### The integral of the slice term -/

/-- `∫ a(ζ₁, x) φ(x, ζ₂) dm(x)`. -/
def sliceInt (a : ℂ → ℂ → ℂ) (φ : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ := ∫ x, a ζ.1 x * φ (x, ζ.2)

lemma sliceInt_eq_setIntegral (hs : ∀ z ∉ box r, φ z = 0) (ζ : ℂ × ℂ) :
    sliceInt a φ ζ = ∫ x in closedBall (0 : ℂ) r, a ζ.1 x * φ (x, ζ.2) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hs (x, ζ.2) fun h ↦ hx h.1, mul_zero]).symm

lemma integrableOn_slice_mul (ha : NiceKer a p) (hr0 : 0 ≤ r) (hr : r < 1) (hφ : Continuous φ)
    (hs : ∀ z ∉ box r, φ z = 0) {x : ℂ} (hx : x ∈ disc) (y : ℂ) :
    IntegrableOn (fun t ↦ a x t * φ (t, y)) (closedBall 0 r) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_support hφ hs
  obtain ⟨C, hC⟩ := ha.bound r hr0 hr
  have h : IntegrableOn (fun t ↦ a x t) (closedBall 0 r) :=
    ⟨(ha.measurable_apply _).aestronglyMeasurable,
      (hC x hx).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  have hc : Continuous fun t ↦ φ (t, y) := by fun_prop
  exact h.mul_bdd (c := M) hc.aestronglyMeasurable (ae_of_all _ fun t ↦ hM _)

lemma exists_norm_sliceInt_le (ha : NiceKer a p) (hr0 : 0 ≤ r) (hr : r < 1) (hφ : Continuous φ)
    (hs : ∀ z ∉ box r, φ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ (bidisc : Set (ℂ × ℂ)), ‖sliceInt a φ ζ‖ ≤ C * weight p 0 ζ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_support hφ hs
  obtain ⟨C, hC⟩ := ha.bound r hr0 hr
  refine ⟨M * C, mul_nonneg hM0 C.coe_nonneg, fun ζ hζ ↦ ?_⟩
  have hρ : 0 ≤ rho ζ.1 ^ p := pow_nonneg (rho_pos hζ.1).le _
  have h : ‖sliceInt a φ ζ‖ₑ ≤ ENNReal.ofReal (M * C * rho ζ.1 ^ p) := by
    rw [sliceInt_eq_setIntegral hs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ x in closedBall (0 : ℂ) r, ‖a ζ.1 x * φ (x, ζ.2)‖ₑ
        ≤ ∫⁻ x in closedBall (0 : ℂ) r, ENNReal.ofReal M * ‖a ζ.1 x‖ₑ := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_mul, mul_comm, ← ofReal_norm (φ (x, ζ.2))]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM _)) _
      _ ≤ ENNReal.ofReal M * (C * ENNReal.ofReal (rho ζ.1 ^ p)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hC _ hζ.1) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hM0 C.coe_nonneg), ENNReal.ofReal_mul hM0,
            ENNReal.ofReal_coe_nnreal, mul_assoc]
  rw [← ofReal_norm] at h
  rw [weight, pow_zero, mul_one]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hM0 C.coe_nonneg) hρ)).1 h

lemma continuousOn_sliceInt (ha : NiceKer a p) (hr0 : 0 ≤ r) (hr : r < 1) (hφ : Continuous φ)
    (hs : ∀ z ∉ box r, φ z = 0) : ContinuousOn (sliceInt a φ) (bidisc : Set (ℂ × ℂ)) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_support hφ hs
  obtain ⟨C, hC⟩ := ha.bound r hr0 hr
  intro ζ₀ hζ₀
  refine ContinuousAt.continuousWithinAt (tendsto_iff_edist_tendsto_0.2 ?_)
  have h1 : Tendsto (fun ζ : ℂ × ℂ ↦ ENNReal.ofReal M *
      ∫⁻ x in closedBall (0 : ℂ) r, ‖a ζ.1 x - a ζ₀.1 x‖ₑ) (𝓝 ζ₀) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      ((ha.cont r hr0 hr _ hζ₀.1).comp (continuous_fst.tendsto ζ₀)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h
  have h2 : Tendsto (fun ζ : ℂ × ℂ ↦
      ∫⁻ x in closedBall (0 : ℂ) r, ‖a ζ₀.1 x * (φ (x, ζ.2) - φ (x, ζ₀.2))‖ₑ) (𝓝 ζ₀) (𝓝 0) := by
    have h0 : ∫⁻ _ in closedBall (0 : ℂ) r, (0 : ℝ≥0∞) = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun x ↦ ENNReal.ofReal (M + M) * ‖a ζ₀.1 x‖ₑ) (Eventually.of_forall fun ζ ↦ ?_)
      (Eventually.of_forall fun ζ ↦ ae_of_all _ fun x ↦ ?_) ?_ (ae_of_all _ fun x ↦ ?_)
    · have hc : Continuous fun x ↦ φ (x, ζ.2) - φ (x, ζ₀.2) := by fun_prop
      exact ((ha.measurable_apply _).mul hc.measurable).eNorm
    · rw [eNorm_mul, mul_comm, ← ofReal_norm (_ - _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _)))) _
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hC _ hζ₀.1).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
    · have hc : Continuous fun ζ : ℂ × ℂ ↦ a ζ₀.1 x * (φ (x, ζ.2) - φ (x, ζ₀.2)) := by fun_prop
      have h := (hc.tendsto ζ₀).eNorm
      simpa using h
  have h := h1.add h2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [bidisc.isOpen.mem_nhds hζ₀] with ζ hζ
  have m1 : Measurable fun x ↦ ENNReal.ofReal M * ‖a ζ.1 x - a ζ₀.1 x‖ₑ :=
    (((ha.measurable_apply _).sub (ha.measurable_apply _)).eNorm).const_mul _
  rw [eDist_eq_eNorm_sub, sliceInt_eq_setIntegral hs, sliceInt_eq_setIntegral hs, ← integral_sub
    (integrableOn_slice_mul ha hr0 hr hφ hs hζ.1 _)
    (integrableOn_slice_mul ha hr0 hr hφ hs hζ₀.1 _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left m1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  have e : a ζ.1 x * φ (x, ζ.2) - a ζ₀.1 x * φ (x, ζ₀.2)
      = (a ζ.1 x - a ζ₀.1 x) * φ (x, ζ.2) + a ζ₀.1 x * (φ (x, ζ.2) - φ (x, ζ₀.2)) := by ring
  rw [e]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [eNorm_mul, mul_comm, ← ofReal_norm (φ (x, ζ.2))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM _)) _

end Tesi.Andersson
