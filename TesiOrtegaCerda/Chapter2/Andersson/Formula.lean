/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Green
public import ZeroSetsBidisk.Calculus
public import ZeroSetsBidisk.Operators

/-!
# Andersson's formula: Fubini and slices

Integrals of `k₁(ζ₁) k₂(ζ₂) G(ζ)` over the bidisc as iterated integrals, the slices of a function
of class `C²` near the closed bidisc and of its derivatives, and the integrability of the
one-variable kernels. Theorem 1.4 is in `Andersson/Theorem14.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology

namespace Tesi.Andersson

open ZB

/-! ## Kernels on the disc and their tensor products -/

/-- The closed bidisc. -/
abbrev cbidisc : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 1

lemma bidisc_subset_cbidisc : (bidisc : Set (ℂ × ℂ)) ⊆ cbidisc :=
  prod_mono disc_subset_closedBall disc_subset_closedBall

lemma cbidisc_subset_ball {R : ℝ} (hR : 1 < R) : cbidisc ⊆ ball (0 : ℂ × ℂ) R := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  rw [mem_closedBall_zero_iff] at h1 h2
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact (max_le h1 h2).trans_lt hR

lemma integrable_tensor {k₁ k₂ : ℂ → ℂ} (h₁ : IntegrableOn k₁ disc) (h₂ : IntegrableOn k₂ disc)
    {G : ℂ × ℂ → ℂ} (hG : ContinuousOn G cbidisc) :
    IntegrableOn (fun x ↦ k₁ x.1 * k₂ x.2 * G x) bidisc := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have h : IntegrableOn (fun x : ℂ × ℂ ↦ k₁ x.1 * k₂ x.2) bidisc := by
    rw [IntegrableOn, restrict_bidisc]
    exact h₁.mul_prod h₂
  refine h.mul_bdd (c := C)
    ((hG.mono bidisc_subset_cbidisc).aestronglyMeasurable measurableSet_bidisc) ?_
  filter_upwards [ae_restrict_mem measurableSet_bidisc] with x hx
  exact hC x (bidisc_subset_cbidisc hx)

/-- Fubini: integration in the first variable first. -/
lemma integral_tensor_fst {k₁ k₂ : ℂ → ℂ} (h₁ : IntegrableOn k₁ disc)
    (h₂ : IntegrableOn k₂ disc) {G : ℂ × ℂ → ℂ} (hG : ContinuousOn G cbidisc) :
    ∫ x in (bidisc : Set (ℂ × ℂ)), k₁ x.1 * k₂ x.2 * G x =
      ∫ b in disc, k₂ b * ∫ a in disc, k₁ a * G (a, b) := by
  have h := integrable_tensor h₁ h₂ hG
  rw [IntegrableOn, restrict_bidisc] at h
  rw [restrict_bidisc, integral_prod_symm _ h]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  ring

/-- Fubini: integration in the second variable first. -/
lemma integral_tensor_snd {k₁ k₂ : ℂ → ℂ} (h₁ : IntegrableOn k₁ disc)
    (h₂ : IntegrableOn k₂ disc) {G : ℂ × ℂ → ℂ} (hG : ContinuousOn G cbidisc) :
    ∫ x in (bidisc : Set (ℂ × ℂ)), k₁ x.1 * k₂ x.2 * G x =
      ∫ a in disc, k₁ a * ∫ b in disc, k₂ b * G (a, b) := by
  have h := integrable_tensor h₁ h₂ hG
  rw [IntegrableOn, restrict_bidisc] at h
  rw [restrict_bidisc, integral_prod _ h]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  ring

/-- The partial integral in the second variable is integrable in the first. -/
lemma integrableOn_fst {k₁ k₂ : ℂ → ℂ} {G : ℂ × ℂ → ℂ} (h₁ : IntegrableOn k₁ disc)
    (h₂ : IntegrableOn k₂ disc) (hG : ContinuousOn G cbidisc) :
    IntegrableOn (fun a ↦ k₁ a * ∫ b in disc, k₂ b * G (a, b)) disc := by
  have hi := integrable_tensor h₁ h₂ hG
  rw [IntegrableOn, restrict_bidisc] at hi
  refine hi.integral_prod_left.congr (.of_forall fun a ↦ ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun b ↦ mul_assoc _ _ _)

/-- The partial integral in the first variable is integrable in the second. -/
lemma integrableOn_snd {k₁ k₂ : ℂ → ℂ} {G : ℂ × ℂ → ℂ} (h₁ : IntegrableOn k₁ disc)
    (h₂ : IntegrableOn k₂ disc) (hG : ContinuousOn G cbidisc) :
    IntegrableOn (fun b ↦ k₂ b * ∫ a in disc, k₁ a * G (a, b)) disc := by
  have hi := integrable_tensor h₁ h₂ hG
  rw [IntegrableOn, restrict_bidisc] at hi
  refine hi.integral_prod_right.congr (.of_forall fun b ↦ ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun a ↦ by ring)

/-! ## Slices -/

lemma mem_cbidisc_left {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ disc) :
    (a, b) ∈ cbidisc := ⟨ha, disc_subset_closedBall hb⟩

lemma contDiffOn_slice_fst {G : ℂ × ℂ → ℂ} {R : ℝ} {n : ℕ∞ω} (hR : 1 < R)
    (hG : ContDiffOn ℝ n G (ball 0 R)) {b : ℂ} (hb : b ∈ disc) :
    ContDiffOn ℝ n (fun a ↦ G (a, b)) (ball 0 R) := by
  refine hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun a ha ↦ ?_
  rw [mem_ball_zero_iff, Prod.norm_def]
  rw [mem_ball_zero_iff] at ha
  exact max_lt ha ((mem_disc.1 hb).trans hR)

lemma contDiffOn_slice_snd {G : ℂ × ℂ → ℂ} {R : ℝ} {n : ℕ∞ω} (hR : 1 < R)
    (hG : ContDiffOn ℝ n G (ball 0 R)) {a : ℂ} (ha : a ∈ disc) :
    ContDiffOn ℝ n (fun b ↦ G (a, b)) (ball 0 R) := by
  refine hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun b hb ↦ ?_
  rw [mem_ball_zero_iff, Prod.norm_def]
  rw [mem_ball_zero_iff] at hb
  exact max_lt ((mem_disc.1 ha).trans hR) hb

lemma dz_fst_eq {G : ℂ × ℂ → ℂ} {a b : ℂ} (hG : DifferentiableAt ℝ G (a, b)) :
    dz 0 G (a, b) = dz₁ (fun x ↦ G (x, b)) a ∧
      dzbar 0 G (a, b) = dzbar₁ (fun x ↦ G (x, b)) a := by
  have h : HasFDerivAt (fun x ↦ G (x, b))
      ((fderiv ℝ G (a, b)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) a :=
    hG.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a b)
  unfold dz dzbar dz₁ dzbar₁
  rw [h.fderiv]
  simp [dir]

lemma dz_snd_eq {G : ℂ × ℂ → ℂ} {a b : ℂ} (hG : DifferentiableAt ℝ G (a, b)) :
    dz 1 G (a, b) = dz₁ (fun y ↦ G (a, y)) b ∧
      dzbar 1 G (a, b) = dzbar₁ (fun y ↦ G (a, y)) b := by
  have h : HasFDerivAt (fun y ↦ G (a, y))
      ((fderiv ℝ G (a, b)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) b :=
    hG.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
  unfold dz dzbar dz₁ dzbar₁
  rw [h.fderiv]
  simp [dir]

lemma contDiffOn_dz {G : ℂ × ℂ → ℂ} {R : ℝ} (hG : ContDiffOn ℝ 2 G (ball 0 R)) (j : Fin 2) :
    ContDiffOn ℝ 1 (dz j G) (ball 0 R) ∧ ContDiffOn ℝ 1 (dzbar j G) (ball 0 R) := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ G) (ball 0 R) :=
    hG.fderiv_of_isOpen isOpen_ball (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ G x (dir j)) (ball 0 R) :=
    hd.clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ 1 (fun x ↦ I * fderiv ℝ G x (I • dir j)) (ball 0 R) :=
    contDiffOn_const.mul (hd.clm_apply contDiffOn_const)
  exact ⟨(h1.sub h2).div_const 2, (h1.add h2).div_const 2⟩

lemma continuousOn_dz_dz {G : ℂ × ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hG : ContDiffOn ℝ 1 G (ball 0 R)) (j : Fin 2) :
    ContinuousOn (dz j G) cbidisc ∧ ContinuousOn (dzbar j G) cbidisc := by
  have hd := (hG.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (cbidisc_subset_ball hR)
  have h1 := hd.clm_apply (continuousOn_const (c := dir j))
  have h2 := (continuousOn_const (c := I)).mul
    (hd.clm_apply (continuousOn_const (c := I • dir j)))
  exact ⟨(h1.sub h2).div_const 2, (h1.add h2).div_const 2⟩

/-! ## The one-variable identities on slices -/

/-- The data of Theorem 1.4: a function of class `C²` near the closed bidisc and a point. -/
structure Data (u : ℂ × ℂ → ℂ) (R : ℝ) (z : ℂ × ℂ) : Prop where
  one_lt : 1 < R
  contDiffOn : ContDiffOn ℝ 2 u (ball 0 R)
  fst_mem : z.1 ∈ disc
  snd_mem : z.2 ∈ disc

/-- `E v = ∫ v / π`, `B v` and `B̄ v` are integrals against these kernels. -/
def eK : ℂ → ℂ := fun _ ↦ 1 / Real.pi

lemma integrableOn_eK : IntegrableOn eK disc :=
  integrableOn_disc_of_continuousOn continuousOn_const

lemma integrableOn_bK {z : ℂ} (hz : z ∈ disc) : IntegrableOn (fun ζ ↦ bKer ζ z) disc :=
  integrableOn_disc_of_continuousOn (continuousOn_bKer hz)

lemma integrableOn_bcK {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (fun ζ ↦ conj (bKer ζ z)) disc :=
  integrableOn_disc_of_continuousOn (continuous_conj.comp_continuousOn (continuousOn_bKer hz))

lemma integrableOn_tK {z : ℂ} (hz : z ∈ disc) : IntegrableOn (fun ζ ↦ tKer ζ z) disc :=
  integrableOn_disc_of_continuousOn (continuousOn_tKer hz)

lemma integrableOn_tcK {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (fun ζ ↦ conj (tKer ζ z)) disc :=
  integrableOn_disc_of_continuousOn (continuous_conj.comp_continuousOn (continuousOn_tKer hz))

lemma integrableOn_scK {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (fun ζ ↦ conj (sKer ζ z)) disc :=
  conjCLE.toContinuousLinearMap.integrable_comp (integrableOn_sKer hz)

lemma integrableOn_mK {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (fun ζ ↦ (mKer ζ z : ℂ)) disc := by
  have h1 : IntegrableOn (fun ζ ↦ (Real.log ‖ζ - z‖ : ℂ)) disc :=
    (integrableOn_log_norm_sub z).ofReal
  have h2 : ContinuousOn (fun ζ ↦ (Real.log (‖1 - conj ζ * z‖ ^ 2) : ℂ)) (closedBall 0 1) := by
    refine continuous_ofReal.comp_continuousOn (ContinuousOn.log (by fun_prop) fun ζ hζ ↦ ?_)
    refine pow_ne_zero _ (norm_ne_zero_iff.2 fun h ↦ ?_)
    have h3 : ‖conj ζ * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, Complex.norm_conj] at h3
    rw [mem_closedBall_zero_iff] at hζ
    have := mem_disc.1 hz
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have h := (((h1.const_mul 2).sub (integrableOn_disc_of_continuousOn h2)).add
    (integrableOn_disc_of_continuousOn (continuousOn_mRat hz))).div_const (Real.pi : ℂ)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc z] with ζ hζ hne
  rw [ofReal_mKer_eq hz hζ hne, Real.log_pow]
  push_cast
  simp only [Pi.add_apply, Pi.sub_apply]

end Tesi.Andersson
