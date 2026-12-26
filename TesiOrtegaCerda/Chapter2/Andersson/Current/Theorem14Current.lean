/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.TestIdentities

/-!
# Theorem 1.4 for potentials in `L¹`

`u = Π[u] + L[Θ]` almost everywhere, for `u ∈ L¹(D²)` with `i∂∂̄u = Θ ≥ 0` (blueprint
`M50_GeneralData.md`, part C).

## Implementation notes

* "Almost every `z`" cannot be avoided: `u` is given almost everywhere, and the slices `θ₁₁(·, z₂)`
  exist for almost every `z₂` only.
-/

public noncomputable section

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff

namespace Tesi.Andersson

open ZB

variable {u : ℂ × ℂ → ℝ} {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
  {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {κ₁ κ₂ : Kernel ℂ ℂ} {r : ℝ} {φ : ℂ × ℂ → ℂ}

/-- The sum of the three terms of `Π` and the terms of `L`. -/
private def formulaSum (u : ℂ × ℂ → ℝ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ)
    (κ₁ : Kernel ℂ ℂ) (z : ℂ × ℂ) : ℂ :=
  (∑ i, ∫ ζ, (piTerm i).a ζ.1 z.1 * (piTerm i).b ζ.2 z.2 * (u ζ : ℂ)
      ∂(volume.restrict (bidisc : Set (ℂ × ℂ))))
    + ((∑ i, ∫ ζ, (lTerm i).a ζ.1 z.1 * (lTerm i).b ζ.2 z.2 * H (lj i) (lk i) ζ ∂σ)
      + ∫ w, (mKer w z.1 : ℂ) * 1 ∂(κ₁ z.2))

/-- The formula against a test function: the limit of the identities for the regularizations. -/
private lemma integral_mul_eq_sum_kerInt (hu : IsSolution Θ u)
    (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (hH : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂)
    (hr0 : 0 ≤ r) (hr : r < 1) (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), φ z * (u z : ℂ)
      = (∑ i, ∫ ζ in (bidisc : Set (ℂ × ℂ)),
          kerInt (piTerm i).a (piTerm i).b φ ζ * (u ζ : ℂ))
        + ((∑ i, ∫ ζ, kerInt (lTerm i).a (lTerm i).b φ ζ * H (lj i) (lk i) ζ ∂σ)
          + ∫ ζ, sliceInt (fun w x ↦ (mKer w x : ℂ)) φ ζ * H 0 0 ζ ∂σ) := by
  have := sigmaFinite_of_isDensity hH
  have hw := integrable_weight_coeff hu hi hH hκ
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_support hφ hs
  have l0 := tendsto_integral_mul_uReg hi (g := φ) hφ.continuousOn hM0
    fun z _ ↦ by simpa [weight] using hM z
  have l1 : ∀ i, Tendsto (fun n ↦ ∫ ζ in (bidisc : Set (ℂ × ℂ)),
      kerInt (piTerm i).a (piTerm i).b φ ζ * (uReg u n ζ : ℂ)) atTop
      (𝓝 (∫ ζ in (bidisc : Set (ℂ × ℂ)),
        kerInt (piTerm i).a (piTerm i).b φ ζ * (u ζ : ℂ))) := fun i ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_norm_kerInt_le (piTerm i).ha (piTerm i).hb hr0 hr hφ hs
    have h : (piTerm i).p = 0 ∧ (piTerm i).q = 0 := by fin_cases i <;> exact ⟨rfl, rfl⟩
    rw [h.1, h.2] at hC
    exact tendsto_integral_mul_uReg hi
      (continuousOn_kerInt (piTerm i).ha (piTerm i).hb hr0 hr hφ hs) hC0 hC
  have l2 : ∀ i, Tendsto (fun n ↦ ∫ ζ in (bidisc : Set (ℂ × ℂ)),
      kerInt (lTerm i).a (lTerm i).b φ ζ *
        dz (lj i) (dzbar (lk i) fun ζ ↦ (uReg u n ζ : ℂ)) ζ) atTop
      (𝓝 (∫ ζ, kerInt (lTerm i).a (lTerm i).b φ ζ * H (lj i) (lk i) ζ ∂σ)) := fun i ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_norm_kerInt_le (lTerm i).ha (lTerm i).hb hr0 hr hφ hs
    exact tendsto_integral_mul_theta hu hi hH (hw i)
      (continuousOn_kerInt (lTerm i).ha (lTerm i).hb hr0 hr hφ hs) hC0 hC
  have l3 : Tendsto (fun n ↦ ∫ ζ in (bidisc : Set (ℂ × ℂ)),
      sliceInt (fun w x ↦ (mKer w x : ℂ)) φ ζ *
        dz 0 (dzbar 0 fun ζ ↦ (uReg u n ζ : ℂ)) ζ) atTop
      (𝓝 (∫ ζ, sliceInt (fun w x ↦ (mKer w x : ℂ)) φ ζ * H 0 0 ζ ∂σ)) := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_sliceInt_le niceKer_mKer hr0 hr hφ hs
    exact tendsto_integral_mul_theta hu hi hH (hw 1)
      (continuousOn_sliceInt niceKer_mKer hr0 hr hφ hs) hC0 hC
  have l := (tendsto_finsetSum Finset.univ fun i _ ↦ l1 i).add
    ((tendsto_finsetSum Finset.univ fun i _ ↦ l2 i).add l3)
  exact tendsto_nhds_unique l0 (l.congr fun n ↦ (integral_mul_uReg hi hr0 hr hφ hs n).symm)

/-- The formula on a smaller bidisc. -/
private lemma ae_formula_box (hu : IsSolution Θ u) (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ)))
    (hH : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r),
      (u z : ℂ) = formulaSum u σ H κ₁ z := by
  have := sigmaFinite_of_isDensity hH
  have := hκ.left.isSFiniteKernel
  have hσ := ae_mem_bidisc_of_compl hH.measure_compl
  have hν := ae_mem_restrict_bidisc
  have hw := integrable_weight_coeff hu hi hH hκ
  have hwu := integrable_weight_potential hi
  have huc : AEStronglyMeasurable (fun ζ ↦ (u ζ : ℂ))
      (volume.restrict (bidisc : Set (ℂ × ℂ))) := (Integrable.ofReal hi).aestronglyMeasurable
  have hHm : ∀ j k, AEStronglyMeasurable (H j k) σ := fun j k ↦
    (hH.measurable j k).aestronglyMeasurable
  have h1 : ∀ i, IntegrableOn (fun z ↦ ∫ ζ, (piTerm i).a ζ.1 z.1 * (piTerm i).b ζ.2 z.2 *
      (u ζ : ℂ) ∂(volume.restrict (bidisc : Set (ℂ × ℂ)))) (box r) := fun i ↦
    integrableOn_ker (piTerm i).ha (piTerm i).hb hr0 hr hν huc (hwu i)
  have h2 : ∀ i, IntegrableOn (fun z ↦ ∫ ζ, (lTerm i).a ζ.1 z.1 * (lTerm i).b ζ.2 z.2 *
      H (lj i) (lk i) ζ ∂σ) (box r) := fun i ↦
    integrableOn_ker (lTerm i).ha (lTerm i).hb hr0 hr hσ (hHm _ _) (hw i)
  have hfin := lintegral_slice_one_lt_top hr0 hr hH hκ (hw 1)
  have h3 : IntegrableOn (fun z : ℂ × ℂ ↦ ∫ w, (mKer w z.1 : ℂ) * 1 ∂(κ₁ z.2)) (box r) :=
    integrableOn_slice (G := fun _ ↦ 1) niceKer_mKer measurable_const hfin
  have hS1 := integrable_finsetSum Finset.univ fun i _ ↦ h1 i
  have hS2 := integrable_finsetSum Finset.univ fun i _ ↦ h2 i
  have hsum : IntegrableOn (formulaSum u σ H κ₁) (box r) := hS1.add (hS2.add h3)
  have hub : IntegrableOn (fun z ↦ (u z : ℂ)) (box r) :=
    (Integrable.ofReal hi).mono_measure (Measure.restrict_mono (box_subset_bidisc hr) le_rfl)
  set U : Set (ℂ × ℂ) := ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r
  have hUo : IsOpen U := isOpen_ball.prod isOpen_ball
  have hUb : U ⊆ box r := prod_mono ball_subset_closedBall ball_subset_closedBall
  have key : ∀ᵐ z ∂volume, z ∈ U → (u z : ℂ) - formulaSum u σ H κ₁ z = 0 := by
    refine hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hub.sub hsum).mono_set hUb).locallyIntegrableOn fun g hg _ hgs ↦ ?_
    set φ : ℂ × ℂ → ℂ := fun z ↦ (g z : ℂ) with hφdef
    have hφ : Continuous φ := Complex.continuous_ofReal.comp hg.continuous
    have hs : ∀ z ∉ box r, φ z = 0 := fun z hz ↦ by
      rw [hφdef]
      simp only [Complex.ofReal_eq_zero]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (hUb (hgs h))
    have e0 : ∫ z, g z • ((u z : ℂ) - formulaSum u σ H κ₁ z)
        = ∫ z in box r, φ z * ((u z : ℂ) - formulaSum u σ H κ₁ z) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hs z hz, zero_mul]]
      simp only [hφdef, Complex.real_smul]
    have i1 : IntegrableOn (fun z ↦ φ z * (u z : ℂ)) (box r) :=
      IntegrableOn.continuousOn_mul hφ.continuousOn hub (isCompact_box r)
    have i2 : IntegrableOn (fun z ↦ φ z * formulaSum u σ H κ₁ z) (box r) :=
      IntegrableOn.continuousOn_mul hφ.continuousOn hsum (isCompact_box r)
    have j1 : ∀ i, IntegrableOn (fun z ↦ φ z * ∫ ζ, (piTerm i).a ζ.1 z.1 *
        (piTerm i).b ζ.2 z.2 * (u ζ : ℂ) ∂(volume.restrict (bidisc : Set (ℂ × ℂ)))) (box r) :=
      fun i ↦ IntegrableOn.continuousOn_mul hφ.continuousOn (h1 i) (isCompact_box r)
    have j2 : ∀ i, IntegrableOn (fun z ↦ φ z * ∫ ζ, (lTerm i).a ζ.1 z.1 *
        (lTerm i).b ζ.2 z.2 * H (lj i) (lk i) ζ ∂σ) (box r) :=
      fun i ↦ IntegrableOn.continuousOn_mul hφ.continuousOn (h2 i) (isCompact_box r)
    have j3 : IntegrableOn (fun z : ℂ × ℂ ↦ φ z * ∫ w, (mKer w z.1 : ℂ) * 1 ∂(κ₁ z.2))
        (box r) := IntegrableOn.continuousOn_mul hφ.continuousOn h3 (isCompact_box r)
    have T1 := integrable_finsetSum Finset.univ fun i _ ↦ j1 i
    have T2 := integrable_finsetSum Finset.univ fun i _ ↦ j2 i
    have T23 : IntegrableOn (fun z ↦ (∑ i, φ z * ∫ ζ, (lTerm i).a ζ.1 z.1 *
        (lTerm i).b ζ.2 z.2 * H (lj i) (lk i) ζ ∂σ)
        + φ z * ∫ w, (mKer w z.1 : ℂ) * 1 ∂(κ₁ z.2)) (box r) := T2.add j3
    have eF : ∫ z in box r, φ z * formulaSum u σ H κ₁ z
        = (∑ i, ∫ ζ in (bidisc : Set (ℂ × ℂ)),
            kerInt (piTerm i).a (piTerm i).b φ ζ * (u ζ : ℂ))
          + ((∑ i, ∫ ζ, kerInt (lTerm i).a (lTerm i).b φ ζ * H (lj i) (lk i) ζ ∂σ)
            + ∫ ζ, sliceInt (fun w x ↦ (mKer w x : ℂ)) φ ζ * H 0 0 ζ ∂σ) := by
      simp only [formulaSum, mul_add, Finset.mul_sum]
      rw [integral_add T1 T23, integral_add T2 j3, integral_finsetSum _ fun i _ ↦ j1 i,
        integral_finsetSum _ fun i _ ↦ j2 i]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ integral_mul_ker (piTerm i).ha (piTerm i).hb
          hr0 hr hν huc (hwu i) hφ hs
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ integral_mul_ker (lTerm i).ha (lTerm i).hb
          hr0 hr hσ (hHm _ _) (hw i) hφ hs
      exact integral_mul_slice_current niceKer_mKer hr0 hr hφ hs hH hκ (hw 1)
    have eu : ∫ z in box r, φ z * (u z : ℂ) = ∫ z in (bidisc : Set (ℂ × ℂ)), φ z * (u z : ℂ) :=
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_bidisc
        (box_subset_bidisc hr) fun z hz ↦ by rw [hs z hz.2, zero_mul]).symm
    have lim : ∫ z in (bidisc : Set (ℂ × ℂ)), φ z * (u z : ℂ)
        = ∫ z in box r, φ z * formulaSum u σ H κ₁ z :=
      (integral_mul_eq_sum_kerInt hu hi hH hκ hr0 hr hφ hs).trans eF.symm
    rw [e0]
    simp only [mul_sub]
    rw [integral_sub i1 i2, eu, lim, sub_self]
  rw [ae_restrict_iff' hUo.measurableSet]
  exact key.mono fun z h hz ↦ sub_eq_zero.1 (h hz)

/-- The integrals of `L[Θ](z)` converge for almost every `z` of a smaller bidisc, and they sum to
the expression of the formula. -/
private lemma ae_current_box (hu : IsSolution Θ u) (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ)))
    (hH : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∀ᵐ z ∂volume.restrict (box r), HasCurrentSolution σ H κ₁ z ∧
      formulaSum u σ H κ₁ z
        = pluriharmonicPart (fun ζ ↦ (u ζ : ℂ)) z + currentSolution σ H κ₁ z := by
  have := sigmaFinite_of_isDensity hH
  have := hκ.left.isSFiniteKernel
  have hσ := ae_mem_bidisc_of_compl hH.measure_compl
  have hν := ae_mem_restrict_bidisc
  have hw := integrable_weight_coeff hu hi hH hκ
  have huc : AEStronglyMeasurable (fun ζ ↦ (u ζ : ℂ))
      (volume.restrict (bidisc : Set (ℂ × ℂ))) := (Integrable.ofReal hi).aestronglyMeasurable
  have a1 := ae_all_iff.2 fun i ↦ ae_integrable_ker (piTerm i).ha (piTerm i).hb hr0 hr hν huc
    (integrable_weight_potential hi i)
  have a2 := ae_all_iff.2 fun i ↦ ae_integrable_ker (lTerm i).ha (lTerm i).hb hr0 hr hσ
    (hH.measurable (lj i) (lk i)).aestronglyMeasurable (hw i)
  have a3 : ∀ᵐ z ∂volume.restrict (box r),
      Integrable (fun w ↦ (mKer w z.1 : ℂ)) (κ₁ z.2) := by
    have hfin := lintegral_slice_lt_top niceKer_mKer hr0 hr hH hκ hσ (hw 1)
    have hm : Measurable fun z : ℂ × ℂ ↦ ∫⁻ w, ‖(mKer w z.1 : ℂ)‖ₑ ∂(κ₁ z.2) := by
      have h : Measurable fun x : (ℂ × ℂ) × ℂ ↦ ‖(mKer x.2 x.1.1 : ℂ)‖ₑ :=
        (niceKer_mKer.meas.comp (measurable_snd.prodMk measurable_fst.fst)).eNorm
      exact Measurable.lintegral_kernel_prod_right (κ := κ₁.comap Prod.snd measurable_snd) h
    exact (ae_lt_top hm hfin.ne).mono fun z hz ↦
      ⟨(niceKer_mKer.meas.comp measurable_prodMk_right).aestronglyMeasurable, hz⟩
  filter_upwards [a1, a2, a3] with z h1 h2 h3
  have i0 : Integrable (fun ζ ↦ (1 / Real.pi : ℝ) * mKer ζ.2 z.2 * H 1 1 ζ) σ :=
    (h2 0).congr (ae_of_all _ fun ζ ↦ by simp [lTerm, lj, lk])
  have i1 : Integrable (fun ζ ↦ (1 / Real.pi : ℝ) * mKer ζ.1 z.1 * H 0 0 ζ) σ :=
    (h2 1).congr (ae_of_all _ fun ζ ↦ by simp [lTerm, lj, lk])
  have i5 : Integrable (fun ζ ↦ mKer ζ.1 z.1 * conj (bKer ζ.2 z.2) * H 0 0 ζ) σ :=
    (h2 5).neg.congr (ae_of_all _ fun ζ ↦ by simp [lTerm, lj, lk])
  have i6 : Integrable (fun ζ ↦ conj (tKer ζ.1 z.1) * conj (sKer ζ.2 z.2) * H 1 0 ζ) σ := h2 6
  have i234 : Integrable (fun ζ ↦ (tKer ζ.1 z.1 * sKer ζ.2 z.2 +
      conj (sKer ζ.1 z.1) * conj (tKer ζ.2 z.2) - tKer ζ.1 z.1 * conj (tKer ζ.2 z.2)) *
        H 0 1 ζ) σ :=
    (((h2 2).add (h2 3)).add (h2 4)).congr (ae_of_all _ fun ζ ↦ by
      simp only [lTerm, lj, lk, Matrix.cons_val, Pi.add_apply]
      ring)
  refine ⟨⟨i0, i1, i234, h3, i5, i6⟩, ?_⟩
  have hpi : pluriharmonicPart (fun ζ ↦ (u ζ : ℂ)) z
      = ∑ i, ∫ ζ, (piTerm i).a ζ.1 z.1 * (piTerm i).b ζ.2 z.2 * (u ζ : ℂ)
          ∂(volume.restrict (bidisc : Set (ℂ × ℂ))) := pluriharmonicPart_eq_sum h1
  have e0 : ∫ ζ, (lTerm 0).a ζ.1 z.1 * (lTerm 0).b ζ.2 z.2 * H (lj 0) (lk 0) ζ ∂σ
      = ∫ ζ, (1 / Real.pi : ℝ) * mKer ζ.2 z.2 * H 1 1 ζ ∂σ :=
    integral_congr_ae (ae_of_all _ fun ζ ↦ by simp [lTerm, lj, lk])
  have e1 : ∫ ζ, (lTerm 1).a ζ.1 z.1 * (lTerm 1).b ζ.2 z.2 * H (lj 1) (lk 1) ζ ∂σ
      = ∫ ζ, (1 / Real.pi : ℝ) * mKer ζ.1 z.1 * H 0 0 ζ ∂σ :=
    integral_congr_ae (ae_of_all _ fun ζ ↦ by simp [lTerm, lj, lk])
  have e5 : ∫ ζ, (lTerm 5).a ζ.1 z.1 * (lTerm 5).b ζ.2 z.2 * H (lj 5) (lk 5) ζ ∂σ
      = -∫ ζ, mKer ζ.1 z.1 * conj (bKer ζ.2 z.2) * H 0 0 ζ ∂σ := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun ζ ↦ by simp [lTerm, lj, lk])
  have e6 : ∫ ζ, (lTerm 6).a ζ.1 z.1 * (lTerm 6).b ζ.2 z.2 * H (lj 6) (lk 6) ζ ∂σ
      = ∫ ζ, conj (tKer ζ.1 z.1) * conj (sKer ζ.2 z.2) * H 1 0 ζ ∂σ := rfl
  have e234 : ∫ ζ, (tKer ζ.1 z.1 * sKer ζ.2 z.2 + conj (sKer ζ.1 z.1) * conj (tKer ζ.2 z.2) -
        tKer ζ.1 z.1 * conj (tKer ζ.2 z.2)) * H 0 1 ζ ∂σ
      = (∫ ζ, (lTerm 2).a ζ.1 z.1 * (lTerm 2).b ζ.2 z.2 * H (lj 2) (lk 2) ζ ∂σ)
        + (∫ ζ, (lTerm 3).a ζ.1 z.1 * (lTerm 3).b ζ.2 z.2 * H (lj 3) (lk 3) ζ ∂σ)
        + ∫ ζ, (lTerm 4).a ζ.1 z.1 * (lTerm 4).b ζ.2 z.2 * H (lj 4) (lk 4) ζ ∂σ := by
    have h23 : Integrable (fun ζ ↦ (lTerm 2).a ζ.1 z.1 * (lTerm 2).b ζ.2 z.2 * H (lj 2) (lk 2) ζ
        + (lTerm 3).a ζ.1 z.1 * (lTerm 3).b ζ.2 z.2 * H (lj 3) (lk 3) ζ) σ := (h2 2).add (h2 3)
    rw [← integral_add (h2 2) (h2 3), ← integral_add h23 (h2 4)]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [lTerm, lj, lk, Matrix.cons_val]
    ring
  have esl : ∫ w, (mKer w z.1 : ℂ) * 1 ∂(κ₁ z.2) = ∫ w, (mKer w z.1 : ℂ) ∂(κ₁ z.2) := by
    simp only [mul_one]
  rw [formulaSum, currentSolution, hpi, Fin.sum_univ_seven, e0, e1, e5, e6, e234, esl]
  ring

/-- **Theorem 1.4** for `u ∈ L¹(D²)` with `i∂∂̄u = Θ ≥ 0`: for almost every `z` the integrals of
`L[Θ](z)` converge and `u = Π[u] + L[Θ]`. -/
theorem theorem1_4_current {Θ : ZB.ClosedPositiveCurrent} {u : ℂ × ℂ → ℝ} (hu : ZB.IsSolution Θ u)
    (hi : IntegrableOn u ZB.bidisc) {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
    (hH : ZB.IsDensity Θ σ H) {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), HasCurrentSolution σ H κ₁ z ∧
      (u z : ℂ) = pluriharmonicPart (fun ζ ↦ (u ζ : ℂ)) z + currentSolution σ H κ₁ z := by
  set ρ : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2) with hρdef
  have hρ1 : ∀ n, ρ n < 1 := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 2) := by positivity
    simp only [hρdef]; linarith
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hρdef]; linarith
  have hcover : (bidisc : Set (ℂ × ℂ)) ⊆ ⋃ n, ball (0 : ℂ) (ρ n) ×ˢ ball (0 : ℂ) (ρ n) := by
    intro z hz
    have h1 := norm_lt_one_of_mem_disc hz.1
    have h2 := norm_lt_one_of_mem_disc hz.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (max_lt h1 h2))
    have h3 : max ‖z.1‖ ‖z.2‖ < ρ n := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [hρdef]; linarith
    exact mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt h3),
      mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt h3)⟩
  refine ae_restrict_of_ae_restrict_of_subset hcover ((ae_restrict_iUnion_iff _ _).2 fun n ↦ ?_)
  have h1 := ae_formula_box hu hi hH hκ (hρ0 n) (hρ1 n)
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (prod_mono ball_subset_closedBall ball_subset_closedBall :
      ball (0 : ℂ) (ρ n) ×ˢ ball (0 : ℂ) (ρ n) ⊆ box (ρ n))
    (ae_current_box hu hi hH hκ (hρ0 n) (hρ1 n))
  filter_upwards [h1, h2] with z e h
  exact ⟨h.1, e.trans h.2⟩

end Tesi.Andersson
