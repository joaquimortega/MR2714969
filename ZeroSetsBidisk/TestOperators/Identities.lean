/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.TestOperators.LogKernel

/-!
# Operators on test functions: the identities (O1), (O3), (O4)

For `F` smooth on the bidisc with compact support in the first variable: the functions `M F`, `H F`,
`T F`, `T̄ F` are smooth, the derivatives in the other variable commute with the operators, and
`∂₀∂̄₀ M F = F - H F`, `M ∂₀∂̄₀F = F`, `H ∂₀∂̄₀F = 0`, `H ∂₀F = ∂₀ T ∂₀F`, `T ∂̄₀F = 0`,
`T̄ ∂₀F = 0`, `∂̄₀ M ∂₀F = F - T ∂₀F`, `∂₀ M ∂̄₀F = F - T̄ ∂̄₀F`. The last section contains the same
statements for `opSnd`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal ComplexConjugate ContDiff Topology

namespace ZB

variable {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ}

/-! ## Linearity -/

/-- The integrands of `opFst k F` are integrable, for `k` smooth on `D × D`. -/
theorem integrable_opFst_of_smooth {k : ℂ → ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) (hF : FstCompact F)
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    Integrable (fun w ↦ k ζ.1 w * F (w, ζ.2)) (volume.restrict disc) := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK fun w hw ↦ by
    rw [hF.eq_zero w hw _ hζ.2, mul_zero])).restrict
  exact (contDiffOn_integrand hk hK.isClosed hKd hF).continuousOn.comp_continuous
    (f := fun w : ℂ ↦ (ζ, w)) (continuous_const.prodMk continuous_id) fun w ↦ ⟨hζ, mem_univ w⟩

theorem integrable_opFst_kerL (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    Integrable (fun w ↦ kerL ζ.1 w * F (w, ζ.2)) (volume.restrict disc) := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  exact (integrable_logKernel_mul (hF.contDiff_slice hK.isClosed hKd hζ.2).continuous
    (hF.hasCompactSupport_slice hK hζ.2) ζ.1).restrict

/-- Almost everywhere on the disc, `m = L + S`. -/
theorem ae_kerM_eq {z : ℂ} (hz : z ∈ disc) :
    ∀ᵐ w ∂volume.restrict disc, kerM z w = kerL z w + kerS z w := by
  filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne volume z)] with w hw hne
  exact kerM_eq_add hz hw hne.symm

/-- The decomposition of the operator with kernel `m`. -/
theorem opFst_kerM_eq (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst kerM F ζ = opFst kerL F ζ + opFst kerS F ζ := by
  rw [opFst, opFst, opFst, ← integral_add (integrable_opFst_kerL hF hζ)
    (integrable_opFst_of_smooth contDiffOn_kerS hF hζ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_kerM_eq hζ.1] with w hw
  rw [hw, add_mul]

theorem dz_add {G₁ G₂ : ℂ × ℂ → ℂ} (h₁ : DifferentiableAt ℝ G₁ ζ) (h₂ : DifferentiableAt ℝ G₂ ζ)
    (j : Fin 2) : dz j (fun ζ ↦ G₁ ζ + G₂ ζ) ζ = dz j G₁ ζ + dz j G₂ ζ ∧
      dzbar j (fun ζ ↦ G₁ ζ + G₂ ζ) ζ = dzbar j G₁ ζ + dzbar j G₂ ζ := by
  have h : fderiv ℝ (fun ζ ↦ G₁ ζ + G₂ ζ) ζ = fderiv ℝ G₁ ζ + fderiv ℝ G₂ ζ := fderiv_add h₁ h₂
  constructor
  · simp only [dz, h, _root_.add_apply]; ring
  · simp only [dzbar, h, _root_.add_apply]; ring

/-! ## (O1) -/

theorem contDiffOn_opFst_kerM (hF : FstCompact F) : ContDiffOn ℝ ∞ (opFst kerM F) bidisc :=
  ((contDiffOn_opFst_kerL hF).add (contDiffOn_opFst_of_smooth contDiffOn_kerS hF)).congr
    fun _ hζ ↦ opFst_kerM_eq hF hζ

theorem contDiffOn_opFst_tKer (hF : FstCompact F) : ContDiffOn ℝ ∞ (opFst tKer F) bidisc :=
  contDiffOn_opFst_of_smooth contDiffOn_tKer hF

theorem contDiffOn_opFst_kerTbar (hF : FstCompact F) : ContDiffOn ℝ ∞ (opFst kerTbar F) bidisc :=
  contDiffOn_opFst_of_smooth contDiffOn_kerTbar hF

theorem conj_kerM (ζ w : ℂ) : conj (kerM ζ w) = kerM ζ w := conj_ofReal _

theorem conj_opFst_kerM (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst kerM F ζ) = opFst kerM (fun ζ ↦ conj (F ζ)) ζ := by
  simp only [conj_opFst, conj_kerM]

theorem conj_opFst_tKer (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst tKer F ζ) = opFst kerTbar (fun ζ ↦ conj (F ζ)) ζ := by
  simp only [conj_opFst]; rfl

theorem conj_opFst_kerTbar (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst kerTbar F ζ) = opFst tKer (fun ζ ↦ conj (F ζ)) ζ := by
  simp only [conj_opFst, kerTbar, conj_conj]

/-- The derivatives of `M F`, on the level of the decomposition. -/
theorem dz_opFst_kerM_eq (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (j : Fin 2) :
    dz j (opFst kerM F) ζ = opFst kerL (dz j F) ζ + dz j (opFst kerS F) ζ ∧
      dzbar j (opFst kerM F) ζ = opFst kerL (dzbar j F) ζ + dzbar j (opFst kerS F) ζ := by
  have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL hF) hζ
  have h2 := differentiableAt_of_contDiffOn (contDiffOn_opFst_of_smooth contDiffOn_kerS hF) hζ
  have h3 : EqOn (opFst kerM F) (fun ζ ↦ opFst kerL F ζ + opFst kerS F ζ) bidisc :=
    fun ζ hζ ↦ opFst_kerM_eq hF hζ
  have h4 := dz_opFst_kerL hF j hζ
  rw [dz_congr h3 j hζ, dzbar_congr h3 j hζ, (dz_add h1 h2 j).1, (dz_add h1 h2 j).2, h4.1, h4.2]
  exact ⟨rfl, rfl⟩

/-- (O1) The derivatives in the other variable commute with `M`. -/
theorem dz_one_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 1 (opFst kerM F) ζ = opFst kerM (dz 1 F) ζ ∧
      dzbar 1 (opFst kerM F) ζ = opFst kerM (dzbar 1 F) ζ := by
  have h := dz_opFst_kerM_eq hF hζ 1
  have h1 := dz_one_opFst_of_smooth contDiffOn_kerS hF hζ
  rw [h.1, h.2, h1.1, h1.2, opFst_kerM_eq (hF.dz 1) hζ, opFst_kerM_eq (hF.dzbar 1) hζ]
  exact ⟨rfl, rfl⟩

/-- (O1) The derivatives in the other variable commute with `T`. -/
theorem dz_one_opFst_tKer (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 1 (opFst tKer F) ζ = opFst tKer (dz 1 F) ζ ∧
      dzbar 1 (opFst tKer F) ζ = opFst tKer (dzbar 1 F) ζ :=
  dz_one_opFst_of_smooth contDiffOn_tKer hF hζ

/-- (O1) The derivatives in the other variable commute with `T̄`. -/
theorem dz_one_opFst_kerTbar (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 1 (opFst kerTbar F) ζ = opFst kerTbar (dz 1 F) ζ ∧
      dzbar 1 (opFst kerTbar F) ζ = opFst kerTbar (dzbar 1 F) ζ :=
  dz_one_opFst_of_smooth contDiffOn_kerTbar hF hζ

/-! ## Integration by parts in `w` -/

/-- A kernel that is smooth on `D × D` is smooth in `w`. -/
theorem contDiffOn_kernel_snd {k : ℂ → ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) {z : ℂ} (hz : z ∈ disc) :
    ContDiffOn ℝ ∞ (k z) disc :=
  hk.comp (f := fun w : ℂ ↦ (z, w)) (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hw ↦ ⟨hz, hw⟩

/-- `k ∂₀F = -(∂_w k) F` for the operators. -/
theorem opFst_dz {k a b : ℂ → ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc))
    (hab : ∀ ζ ∈ disc, ∀ w ∈ disc, HasWirtAt (fun w ↦ k ζ w) (a ζ w) (b ζ w) w)
    (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst k (dz 0 F) ζ = -opFst a F ζ ∧ opFst k (dzbar 0 F) ζ = -opFst b F ζ :=
  integral_mul_dz (contDiffOn_kernel_snd hk hζ.1) (hab ζ.1 hζ.1) hF hζ.2

theorem opFst_zero (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : opFst (fun _ _ ↦ 0) F ζ = 0 := by simp [opFst]

theorem opFst_neg (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    opFst (fun ζ w ↦ -k ζ w) F ζ = -opFst k F ζ := by simp [opFst, integral_neg]

/-- `Q ∂̄₀F = 0`. -/
theorem opFst_qKer_dzbar (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst qKer (dzbar 0 F) ζ = 0 := by
  have h := (opFst_dz (a := fun z w ↦ dz₁ (qKer z) w) (b := fun _ _ ↦ 0) contDiffOn_qKer
    (fun z hz w hw ↦ (hasWirtAt_qKer_snd hz hw).choose_spec.self_left) hF hζ).2
  rw [h, opFst_zero, neg_zero]

/-- (O4) `T ∂̄₀F = 0`. -/
theorem opFst_tKer_dzbar (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst tKer (dzbar 0 F) ζ = 0 := by
  have h := (opFst_dz contDiffOn_tKer (fun z hz w hw ↦ hasWirtAt_tKer_snd hz hw) hF hζ).2
  rw [h, opFst_zero, neg_zero]

/-- (O4) `T̄ ∂₀F = 0`. -/
theorem opFst_kerTbar_dz (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst kerTbar (dz 0 F) ζ = 0 := by
  have h := opFst_tKer_dzbar hF.star hζ
  have h1 : dzbar 0 (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (dz 0 F ζ) :=
    funext fun ζ ↦ dzbar_conj 0 F ζ
  rw [h1] at h
  rw [← conj_conj (opFst kerTbar (dz 0 F) ζ), conj_opFst_kerTbar, h, map_zero]

/-- `∂₀ T F = Q F`. -/
theorem dz_zero_opFst_tKer (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opFst tKer F) ζ = opFst qKer F ζ :=
  (dz_zero_opFst_of_smooth contDiffOn_tKer hF (fun _ hz _ hw ↦ hasWirtAt_tKer_fst hz hw) hζ).1

/-- `H ∂₀F = Q ∂₀F`. -/
theorem opFst_kerH_dz (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst kerH (dz 0 F) ζ = opFst qKer (dz 0 F) ζ := by
  have hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerH p.1 p.2 - qKer p.1 p.2) (disc ×ˢ disc) :=
    contDiffOn_kerH.sub contDiffOn_qKer
  have h := (opFst_dz (k := fun ζ w ↦ kerH ζ w - qKer ζ w) (a := fun _ _ ↦ 0)
    (b := fun z w ↦ dzbar₁ (fun w ↦ kerH z w - qKer z w) w) hk
    (fun z hz w hw ↦ by
      have h1 := (hasWirtAt_qKer_snd hz hw).choose_spec.star.add
        (HasWirtAt.const (2 * rho z / Real.pi : ℂ) w)
      refine (h1.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).self_right.congr' (by simp) rfl
      rw [kerH_eq]; ring) hF hζ).1
  rw [opFst_zero, neg_zero, opFst] at h
  simp only [sub_mul] at h
  rw [integral_sub (integrable_opFst_of_smooth contDiffOn_kerH (hF.dz 0) hζ)
    (integrable_opFst_of_smooth contDiffOn_qKer (hF.dz 0) hζ)] at h
  exact sub_eq_zero.1 h

/-- (O4) `H ∂₀F = ∂₀ T ∂₀F`. -/
theorem opFst_kerH_dz_eq (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst kerH (dz 0 F) ζ = dz 0 (opFst tKer (dz 0 F)) ζ := by
  rw [opFst_kerH_dz hF hζ, dz_zero_opFst_tKer (hF.dz 0) hζ]

/-- (O3) `H ∂₀∂̄₀F = 0`. -/
theorem opFst_kerH_dz_dzbar (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst kerH (dz 0 (dzbar 0 F)) ζ = 0 := by
  rw [opFst_kerH_dz (hF.dzbar 0) hζ,
    opFst_congr (fun _ h ↦ dz_dzbar_comm (contDiffAt_two hF.contDiffOn h) 0 0) hζ,
    opFst_qKer_dzbar (hF.dz 0) hζ]

/-- (O3) `M ∂₀∂̄₀F = F`. -/
theorem opFst_kerM_dz_dzbar (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opFst kerM (dz 0 (dzbar 0 F)) ζ = F ζ := by
  have h1 := (opFst_dz contDiffOn_kerS (fun z hz w hw ↦ hasWirtAt_kerS_snd hz hw)
    (hF.dzbar 0) hζ).1
  have h2 := (opFst_dz (a := fun z w ↦ dz₁ (dwS z) w) (b := fun _ _ ↦ 0) contDiffOn_dwS
    (fun z hz w hw ↦ (hasWirtAt_dwS_snd hz hw).choose_spec.self_left) hF hζ).2
  rw [opFst_kerM_eq ((hF.dzbar 0).dz 0) hζ, opFst_kerL_dz_dzbar hF hζ.2, h1, h2, opFst_zero]
  simp

/-- `∂₀ M F = L ∂₀F + (∂_ζ S) F`, and similarly for `∂̄₀`. -/
theorem dz_zero_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opFst kerM F) ζ = opFst kerL (dz 0 F) ζ + opFst dzS F ζ ∧
      dzbar 0 (opFst kerM F) ζ =
        opFst kerL (dzbar 0 F) ζ + opFst (fun ζ w ↦ conj (dzS ζ w)) F ζ := by
  have h := dz_opFst_kerM_eq hF hζ 0
  have h1 := dz_zero_opFst_of_smooth contDiffOn_kerS hF
    (fun z hz w hw ↦ hasWirtAt_kerS_fst hz hw) hζ
  rw [h.1, h.2, h1.1, h1.2]
  exact ⟨rfl, rfl⟩

/-- (O3) `∂̄₀∂₀ M F = F - H F`. -/
theorem dzbar_dz_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dzbar 0 (dz 0 (opFst kerM F)) ζ = F ζ - opFst kerH F ζ := by
  have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL (hF.dz 0)) hζ
  have h2 := differentiableAt_of_contDiffOn (contDiffOn_opFst_of_smooth contDiffOn_dzS hF) hζ
  have h3 := (dz_zero_opFst_of_smooth (a := fun z w ↦ dz₁ (fun z ↦ dzS z w) z)
    (b := fun ζ w ↦ -kerH ζ w) contDiffOn_dzS hF
    (fun z hz w hw ↦ (hasWirtAt_dzS hz hw).choose_spec.self_left) hζ).2
  rw [dzbar_congr (fun ζ hζ ↦ (dz_zero_opFst_kerM hF hζ).1) 0 hζ, (dz_add h1 h2 0).2,
    (dz_opFst_kerL (hF.dz 0) 0 hζ).2, h3, opFst_neg,
    opFst_congr (fun _ h ↦ (dz_dzbar_comm (contDiffAt_two hF.contDiffOn h) 0 0).symm) hζ,
    opFst_kerL_dz_dzbar hF hζ.2, sub_eq_add_neg]

/-- (O3) `∂₀∂̄₀ M F = F - H F`. -/
theorem dz_dzbar_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (dzbar 0 (opFst kerM F)) ζ = F ζ - opFst kerH F ζ := by
  rw [dz_dzbar_comm (contDiffAt_two (contDiffOn_opFst_kerM hF) hζ) 0 0, dzbar_dz_opFst_kerM hF hζ]

/-- (O4) `∂̄₀ M ∂₀F = F - T ∂₀F`. -/
theorem dzbar_opFst_kerM_dz (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dzbar 0 (opFst kerM (dz 0 F)) ζ = F ζ - opFst tKer (dz 0 F) ζ := by
  have e1 : EqOn (opFst kerM (dz 0 F))
      (fun ζ ↦ opFst kerL (dz 0 F) ζ + opFst (fun ζ w ↦ -dwS ζ w) F ζ) bidisc := fun ζ hζ ↦ by
    simp only [opFst_neg]
    rw [opFst_kerM_eq (hF.dz 0) hζ,
      (opFst_dz contDiffOn_kerS (fun z hz w hw ↦ hasWirtAt_kerS_snd hz hw) hF hζ).1]
  have hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ -dwS p.1 p.2) (disc ×ˢ disc) := contDiffOn_dwS.neg
  have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL (hF.dz 0)) hζ
  have h2 := differentiableAt_of_contDiffOn (contDiffOn_opFst_of_smooth
    (k := fun ζ w ↦ -dwS ζ w) hk hF) hζ
  have h3 := (dz_zero_opFst_of_smooth (k := fun ζ w ↦ -dwS ζ w)
    (a := fun z w ↦ dz₁ (fun z ↦ -dwS z w) z)
    (b := fun ζ w ↦ -(3 * rho ζ ^ 2 * uKer ζ w ^ 4 / Real.pi)) hk hF (fun z hz w hw ↦ by
      have h4 := (hasWirtAt_dwS_fst hz hw).choose_spec.const_mul (-1)
      refine (h4.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).self_left.congr' rfl (by ring)
      ring) hζ).2
  rw [dzbar_congr e1 0 hζ, (dz_add h1 h2 0).2, (dz_opFst_kerL (hF.dz 0) 0 hζ).2, h3,
    opFst_congr (fun _ h ↦ (dz_dzbar_comm (contDiffAt_two hF.contDiffOn h) 0 0).symm) hζ,
    opFst_kerL_dz_dzbar hF hζ.2,
    (opFst_dz contDiffOn_tKer (fun z hz w hw ↦ hasWirtAt_tKer_snd hz hw) hF hζ).1, ← opFst_neg]
  simp only [neg_neg, opFst_neg]
  ring

/-- (O4) `∂₀ M ∂̄₀F = F - T̄ ∂̄₀F`. -/
theorem dz_opFst_kerM_dzbar (hF : FstCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opFst kerM (dzbar 0 F)) ζ = F ζ - opFst kerTbar (dzbar 0 F) ζ := by
  have h := congrArg conj (dzbar_opFst_kerM_dz hF.star hζ)
  have h1 : dz 0 (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (dzbar 0 F ζ) :=
    funext fun ζ ↦ dz_conj 0 F ζ
  have h2 : opFst kerM (fun ζ ↦ conj (dzbar 0 F ζ)) = fun ζ ↦ conj (opFst kerM (dzbar 0 F) ζ) :=
    funext fun ζ ↦ (conj_opFst_kerM _ ζ).symm
  rw [h1, h2, dzbar_conj, conj_conj, map_sub, conj_conj, conj_opFst_tKer] at h
  simpa only [conj_conj] using h

/-! ## The operators in the second variable -/

section Snd

theorem contDiffOn_opSnd {k : ℂ → ℂ → ℂ}
    (h : ∀ {G : ℂ × ℂ → ℂ}, FstCompact G → ContDiffOn ℝ ∞ (opFst k G) bidisc)
    (hF : SndCompact F) : ContDiffOn ℝ ∞ (opSnd k F) bidisc :=
  contDiffOn_comp_swap (h hF)

/-- An identity on the bidisc for the first variable gives one for the second. -/
theorem comp_swap_dz_one (F : ℂ × ℂ → ℂ) :
    dz 1 F ∘ Prod.swap = dz 0 (F ∘ Prod.swap) ∧ dzbar 1 F ∘ Prod.swap = dzbar 0 (F ∘ Prod.swap) ∧
      dz 0 F ∘ Prod.swap = dz 1 (F ∘ Prod.swap) ∧
      dzbar 0 F ∘ Prod.swap = dzbar 1 (F ∘ Prod.swap) :=
  ⟨funext fun ζ ↦ (dz_comp_swap F ζ 0).symm, funext fun ζ ↦ (dzbar_comp_swap F ζ 0).symm,
    funext fun ζ ↦ (dz_comp_swap F ζ 1).symm, funext fun ζ ↦ (dzbar_comp_swap F ζ 1).symm⟩

theorem dz_opSnd (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    dz 1 (opSnd k F) ζ = dz 0 (opFst k (F ∘ Prod.swap)) ζ.swap ∧
      dzbar 1 (opSnd k F) ζ = dzbar 0 (opFst k (F ∘ Prod.swap)) ζ.swap ∧
      dz 0 (opSnd k F) ζ = dz 1 (opFst k (F ∘ Prod.swap)) ζ.swap ∧
      dzbar 0 (opSnd k F) ζ = dzbar 1 (opFst k (F ∘ Prod.swap)) ζ.swap :=
  ⟨(dz_comp_swap _ ζ.swap 0).symm, (dzbar_comp_swap _ ζ.swap 0).symm,
    (dz_comp_swap _ ζ.swap 1).symm, (dzbar_comp_swap _ ζ.swap 1).symm⟩

/-- (O1) `∂₀ M₁F = M₁ ∂₀F`. -/
theorem dz_zero_opSnd_kerM (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opSnd kerM F) ζ = opSnd kerM (dz 0 F) ζ ∧
      dzbar 0 (opSnd kerM F) ζ = opSnd kerM (dzbar 0 F) ζ := by
  have h := dz_one_opFst_kerM hF (swap_mem_bidisc.2 hζ)
  simp only [dz_opSnd, opSnd_eq, comp_swap_dz_one]
  exact h

/-- (O1) `∂₀ T₁F = T₁ ∂₀F`. -/
theorem dz_zero_opSnd_tKer (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opSnd tKer F) ζ = opSnd tKer (dz 0 F) ζ ∧
      dzbar 0 (opSnd tKer F) ζ = opSnd tKer (dzbar 0 F) ζ := by
  have h := dz_one_opFst_tKer hF (swap_mem_bidisc.2 hζ)
  simp only [dz_opSnd, opSnd_eq, comp_swap_dz_one]
  exact h

/-- (O1) `∂₀ T̄₁F = T̄₁ ∂₀F`. -/
theorem dz_zero_opSnd_kerTbar (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opSnd kerTbar F) ζ = opSnd kerTbar (dz 0 F) ζ ∧
      dzbar 0 (opSnd kerTbar F) ζ = opSnd kerTbar (dzbar 0 F) ζ := by
  have h := dz_one_opFst_kerTbar hF (swap_mem_bidisc.2 hζ)
  simp only [dz_opSnd, opSnd_eq, comp_swap_dz_one]
  exact h

/-- (O3) `M₁ ∂₁∂̄₁F = F`. -/
theorem opSnd_kerM_dz_dzbar (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opSnd kerM (dz 1 (dzbar 1 F)) ζ = F ζ := by
  have h := opFst_kerM_dz_dzbar hF (swap_mem_bidisc.2 hζ)
  simp only [opSnd_eq, comp_swap_dz_one]
  exact h

/-- (O4) `T₁ ∂̄₁F = 0`. -/
theorem opSnd_tKer_dzbar (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opSnd tKer (dzbar 1 F) ζ = 0 := by
  have h := opFst_tKer_dzbar hF (swap_mem_bidisc.2 hζ)
  simp only [opSnd_eq, comp_swap_dz_one]
  exact h

/-- (O4) `T̄₁ ∂₁F = 0`. -/
theorem opSnd_kerTbar_dz (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    opSnd kerTbar (dz 1 F) ζ = 0 := by
  have h := opFst_kerTbar_dz hF (swap_mem_bidisc.2 hζ)
  simp only [opSnd_eq, comp_swap_dz_one]
  exact h

/-- (O4) `∂₁ M₁ ∂̄₁F = F - T̄₁ ∂̄₁F`. -/
theorem dz_opSnd_kerM_dzbar (hF : SndCompact F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 1 (opSnd kerM (dzbar 1 F)) ζ = F ζ - opSnd kerTbar (dzbar 1 F) ζ := by
  have h := dz_opFst_kerM_dzbar hF (swap_mem_bidisc.2 hζ)
  simp only [dz_opSnd, opSnd_eq, comp_swap_dz_one]
  exact h

end Snd

end ZB
