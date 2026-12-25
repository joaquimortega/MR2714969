/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Kernels

/-!
# Operators on test functions: smoothness and derivatives

The class `ZB.SuppFst K F` of the functions `F` that are smooth on the bidisc and vanish for
`w ∉ K`, the symmetric class `ZB.SuppSnd`, and the operators `ZB.opFst k` for a
kernel `k` that is smooth on `D × D`: the result is smooth on the bidisc, and the derivatives pass
under the integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal ComplexConjugate ContDiff Topology Distributions Convolution

namespace ZB

/-! ## Elementary facts on `dz` and `dzbar` -/

/-- A function that is smooth on the bidisc is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F bidisc) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : DifferentiableAt ℝ F ζ :=
  (hF.contDiffAt (isOpen_bidisc.mem_nhds hζ)).differentiableAt (by simp)

theorem dz_congr {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) (j : Fin 2) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dz j F ζ = dz j G ζ := by
  simp only [dz, (h.eventuallyEq_of_mem (isOpen_bidisc.mem_nhds hζ)).fderiv_eq]

theorem dzbar_congr {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) (j : Fin 2) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dzbar j F ζ = dzbar j G ζ := by
  simp only [dzbar, (h.eventuallyEq_of_mem (isOpen_bidisc.mem_nhds hζ)).fderiv_eq]

theorem contDiffOn_fderiv_apply {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F bidisc) (v : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (fun ζ ↦ fderiv ℝ F ζ v) bidisc :=
  (hF.fderiv_of_isOpen isOpen_bidisc (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_dz {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F bidisc) (j : Fin 2) :
    ContDiffOn ℝ ∞ (dz j F) bidisc :=
  ((contDiffOn_fderiv_apply hF _).sub
    (contDiffOn_const.mul (contDiffOn_fderiv_apply hF _))).div_const 2

theorem contDiffOn_dzbar {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F bidisc) (j : Fin 2) :
    ContDiffOn ℝ ∞ (dzbar j F) bidisc :=
  ((contDiffOn_fderiv_apply hF _).add
    (contDiffOn_const.mul (contDiffOn_fderiv_apply hF _))).div_const 2

/-- The derivatives of a conjugate; no differentiability is needed. -/
theorem dz_conj (j : Fin 2) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    dz j (fun ζ ↦ conj (F ζ)) ζ = conj (dzbar j F ζ) := by
  have h : fderiv ℝ (fun ζ ↦ conj (F ζ)) ζ = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F ζ) :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).comp_fderiv
  simp only [dz, dzbar, h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

theorem dzbar_conj (j : Fin 2) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    dzbar j (fun ζ ↦ conj (F ζ)) ζ = conj (dz j F ζ) := by
  have h : fderiv ℝ (fun ζ ↦ conj (F ζ)) ζ = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F ζ) :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).comp_fderiv
  simp only [dz, dzbar, h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  ring

/-- `∂₀F` and `∂̄₀F` are derivatives of the slices `F(·, ζ₂)`. -/
theorem fderiv_slice {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : DifferentiableAt ℝ F ζ) (v : ℂ) :
    fderiv ℝ (fun w ↦ F (w, ζ.2)) ζ.1 v = fderiv ℝ F ζ (v, 0) := by
  have h : HasFDerivAt (fun w ↦ F (w, ζ.2)) _ ζ.1 :=
    HasFDerivAt.comp (g := F) ζ.1 hF.hasFDerivAt (hasFDerivAt_prodMk_left ζ.1 ζ.2)
  rw [h.fderiv]; simp

theorem dz_zero_eq_slice {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : DifferentiableAt ℝ F ζ) :
    dz 0 F ζ = dz₁ (fun w ↦ F (w, ζ.2)) ζ.1 := by
  simp [dz, dz₁, dir, fderiv_slice hF]

theorem dzbar_zero_eq_slice {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : DifferentiableAt ℝ F ζ) :
    dzbar 0 F ζ = dzbar₁ (fun w ↦ F (w, ζ.2)) ζ.1 := by
  simp [dzbar, dzbar₁, dir, fderiv_slice hF]

/-- The regularity needed to commute the derivatives. -/
theorem contDiffAt_two {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F bidisc) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : ContDiffAt ℝ 2 F ζ :=
  (hF.contDiffAt (isOpen_bidisc.mem_nhds hζ)).of_le (WithTop.coe_le_coe.2 le_top)

/-! ## The classes of functions -/

/-- `F` is smooth on the bidisc and vanishes on `(D ∖ K) × D` (and for `w ∉ D`). -/
structure SuppFst (K : Set ℂ) (F : ℂ × ℂ → ℂ) : Prop where
  /-- Smoothness on the bidisc. -/
  contDiffOn : ContDiffOn ℝ ∞ F bidisc
  /-- Support in the first variable. -/
  eq_zero : ∀ w ∉ K, ∀ ζ₂ ∈ disc, F (w, ζ₂) = 0

/-- `F` is smooth on the bidisc and vanishes on `D × (D ∖ K)`. -/
def SuppSnd (K : Set ℂ) (F : ℂ × ℂ → ℂ) : Prop := SuppFst K (F ∘ Prod.swap)

/-- `F` is smooth on the bidisc, with compact support in the first variable. -/
def FstCompact (F : ℂ × ℂ → ℂ) : Prop := ∃ K ⊆ disc, IsCompact K ∧ SuppFst K F

/-- `F` is smooth on the bidisc, with compact support in the second variable. -/
def SndCompact (F : ℂ × ℂ → ℂ) : Prop := FstCompact (F ∘ Prod.swap)

theorem contDiffOn_comp_swap {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F bidisc) :
    ContDiffOn ℝ ∞ (F ∘ Prod.swap) bidisc :=
  hF.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h ↦ swap_mem_bidisc.2 h

namespace SuppFst

variable {K : Set ℂ} {F : ℂ × ℂ → ℂ}

theorem differentiableAt (hF : SuppFst K F) {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    DifferentiableAt ℝ F ζ := differentiableAt_of_contDiffOn hF.contDiffOn hζ

/-- `F` vanishes near the points `(w, ζ₂)`, `w ∉ K`. -/
theorem eventuallyEq_zero (hF : SuppFst K F) (hK : IsClosed K) {w ζ₂ : ℂ} (hw : w ∉ K)
    (hζ : ζ₂ ∈ disc) : F =ᶠ[𝓝 (w, ζ₂)] 0 := by
  filter_upwards [(hK.isOpen_compl.prod isOpen_disc).mem_nhds (mk_mem_prod hw hζ)] with p hp
  exact hF.eq_zero p.1 hp.1 p.2 hp.2

/-- `F` is smooth on `ℂ × D`. -/
theorem contDiffOn_univ (hF : SuppFst K F) (hK : IsClosed K) (hKd : K ⊆ disc) :
    ContDiffOn ℝ ∞ F (univ ×ˢ disc) := by
  rintro ⟨w, ζ₂⟩ ⟨-, hζ⟩
  by_cases hw : w ∈ K
  · exact (hF.contDiffOn.contDiffAt
      (isOpen_bidisc.mem_nhds ⟨hKd hw, hζ⟩)).contDiffWithinAt
  · exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (hF.eventuallyEq_zero hK hw hζ)).contDiffWithinAt

theorem fderiv_eq_zero (hF : SuppFst K F) (hK : IsClosed K) {w ζ₂ : ℂ} (hw : w ∉ K)
    (hζ : ζ₂ ∈ disc) : fderiv ℝ F (w, ζ₂) = 0 := by
  rw [(hF.eventuallyEq_zero hK hw hζ).fderiv_eq]; simp

theorem dz (hF : SuppFst K F) (hK : IsClosed K) (j : Fin 2) : SuppFst K (dz j F) :=
  ⟨contDiffOn_dz hF.contDiffOn j, fun w hw ζ₂ hζ ↦ by simp [ZB.dz, hF.fderiv_eq_zero hK hw hζ]⟩

theorem dzbar (hF : SuppFst K F) (hK : IsClosed K) (j : Fin 2) : SuppFst K (dzbar j F) :=
  ⟨contDiffOn_dzbar hF.contDiffOn j,
    fun w hw ζ₂ hζ ↦ by simp [ZB.dzbar, hF.fderiv_eq_zero hK hw hζ]⟩

theorem star (hF : SuppFst K F) : SuppFst K (fun ζ ↦ conj (F ζ)) :=
  ⟨hF.contDiffOn.star, fun w hw ζ₂ hζ ↦ by simp [hF.eq_zero w hw ζ₂ hζ]⟩

/-- The slices `F(·, ζ₂)` are smooth. -/
theorem contDiff_slice (hF : SuppFst K F) (hK : IsClosed K) (hKd : K ⊆ disc) {ζ₂ : ℂ}
    (hζ : ζ₂ ∈ disc) : ContDiff ℝ ∞ fun w ↦ F (w, ζ₂) :=
  _root_.contDiffOn_univ.1 ((hF.contDiffOn_univ hK hKd).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _, hζ⟩)

theorem hasCompactSupport_slice (hF : SuppFst K F) (hK : IsCompact K) {ζ₂ : ℂ} (hζ : ζ₂ ∈ disc) :
    HasCompactSupport fun w ↦ F (w, ζ₂) :=
  HasCompactSupport.intro hK fun w hw ↦ hF.eq_zero w hw ζ₂ hζ

end SuppFst

/-- A test function has compact support in each variable. -/
theorem exists_suppFst_suppSnd (φ : 𝓓(bidisc, ℂ)) :
    ∃ K ⊆ disc, IsCompact K ∧ SuppFst K φ ∧ SuppSnd K φ := by
  have hc := φ.hasCompactSupport.isCompact
  refine ⟨Prod.fst '' tsupport φ ∪ Prod.snd '' tsupport φ, ?_,
    (hc.image continuous_fst).union (hc.image continuous_snd), ⟨φ.contDiff.contDiffOn, ?_⟩,
    ⟨contDiffOn_comp_swap φ.contDiff.contDiffOn, ?_⟩⟩
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (φ.tsupport_subset hp).1
    · exact (φ.tsupport_subset hp).2
  · exact fun w hw z _ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hw (.inl ⟨_, h, rfl⟩)
  · intro w hw z _
    exact image_eq_zero_of_notMem_tsupport (x := (z, w)) fun h ↦ hw (.inr ⟨(z, w), h, rfl⟩)

theorem FstCompact.of_testFunction (φ : 𝓓(bidisc, ℂ)) : FstCompact φ :=
  let ⟨K, h1, h2, h3, _⟩ := exists_suppFst_suppSnd φ; ⟨K, h1, h2, h3⟩

theorem SndCompact.of_testFunction (φ : 𝓓(bidisc, ℂ)) : SndCompact φ :=
  let ⟨K, h1, h2, _, h3⟩ := exists_suppFst_suppSnd φ; ⟨K, h1, h2, h3⟩

namespace FstCompact

variable {F : ℂ × ℂ → ℂ}

theorem contDiffOn (hF : FstCompact F) : ContDiffOn ℝ ∞ F bidisc :=
  let ⟨_, _, _, h⟩ := hF; h.contDiffOn

theorem dz (hF : FstCompact F) (j : Fin 2) : FstCompact (dz j F) :=
  let ⟨K, h1, h2, h⟩ := hF; ⟨K, h1, h2, h.dz h2.isClosed j⟩

theorem dzbar (hF : FstCompact F) (j : Fin 2) : FstCompact (dzbar j F) :=
  let ⟨K, h1, h2, h⟩ := hF; ⟨K, h1, h2, h.dzbar h2.isClosed j⟩

theorem star (hF : FstCompact F) : FstCompact (fun ζ ↦ conj (F ζ)) :=
  let ⟨K, h1, h2, h⟩ := hF; ⟨K, h1, h2, h.star⟩

end FstCompact

namespace SndCompact

variable {F : ℂ × ℂ → ℂ}

end SndCompact

/-! ## The operators: algebra -/

/-- `opSnd` is `opFst` with the coordinates exchanged. -/
theorem opSnd_eq (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    opSnd k F ζ = opFst k (F ∘ Prod.swap) ζ.swap := rfl

theorem conj_opFst (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst k F ζ) = opFst (fun ζ w ↦ conj (k ζ w)) (fun ζ ↦ conj (F ζ)) ζ := by
  simp only [opFst, ← integral_conj, map_mul]

theorem conj_opSnd (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opSnd k F ζ) = opSnd (fun ζ w ↦ conj (k ζ w)) (fun ζ ↦ conj (F ζ)) ζ := by
  simp only [opSnd, ← integral_conj, map_mul]

theorem opFst_congr {k : ℂ → ℂ → ℂ} {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) :
    EqOn (opFst k F) (opFst k G) bidisc := fun ζ hζ ↦
  setIntegral_congr_fun isOpen_disc.measurableSet fun w hw ↦ by
    simp only [h (show (w, ζ.2) ∈ (bidisc : Set (ℂ × ℂ)) from ⟨hw, hζ.2⟩)]

/-- The integral over the disc is an integral over `ℂ`. -/
theorem setIntegral_disc_eq {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) (hKd : K ⊆ disc)
    {ζ₂ : ℂ} (hζ : ζ₂ ∈ disc) (k : ℂ → ℂ) :
    ∫ w in disc, k w * F (w, ζ₂) = ∫ w, k w * F (w, ζ₂) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    rw [hF.eq_zero w (fun h ↦ hw (hKd h)) ζ₂ hζ, mul_zero]

/-! ## Integrals depending on a parameter -/

section Parameter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℂ → ℂ} {s : Set P}
  {k : Set ℂ}

/-- Smoothness of an integral with compact support in the variable of integration. -/
theorem contDiffOn_integral_param (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p x, p ∈ s → x ∉ k → g p x = 0) (hg : ContDiffOn ℝ ∞ ↿g (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ w, g p w) s := by
  have h := contDiffOn_convolution_right_with_param (μ := volume) (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ) hs hk hgs (locallyIntegrable_const (1 : ℝ)) hg
  refine (h.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun p hp ↦ ⟨hp, mem_univ (0 : ℂ)⟩).congr fun p _ ↦ ?_
  simp only [Function.comp_apply, convolution_def, ContinuousLinearMap.lsmul_apply, one_smul, id]
  exact (integral_sub_left_eq_self (fun w ↦ g p w) volume 0).symm

/-- Differentiation under the integral sign. -/
theorem hasFDerivAt_integral_param (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p x, p ∈ s → x ∉ k → g p x = 0) (hg : ContDiffOn ℝ ∞ ↿g (s ×ˢ univ)) {p : P}
    (hp : p ∈ s) :
    HasFDerivAt (fun p ↦ ∫ w, g p w) (∫ w, fderiv ℝ (fun p ↦ g p w) p) p ∧
      Integrable fun w ↦ fderiv ℝ (fun p ↦ g p w) p := by
  have hopen : IsOpen (s ×ˢ (univ : Set ℂ)) := hs.prod isOpen_univ
  have hg1 : ContDiffOn ℝ 1 ↿g (s ×ˢ univ) := hg.of_le (by simp)
  -- the derivative of a slice
  let R : (P × ℂ →L[ℝ] ℂ) →L[ℝ] P →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ P (P × ℂ) ℂ).flip (ContinuousLinearMap.inl ℝ P ℂ)
  have hR (w : ℂ) : fderiv ℝ (fun p ↦ g p w) p = R (fderiv ℝ ↿g (p, w)) := by
    have h1 : DifferentiableAt ℝ ↿g (p, w) := (hg1.differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds ⟨hp, mem_univ w⟩)
    exact (HasFDerivAt.comp (g := ↿g) p h1.hasFDerivAt (hasFDerivAt_prodMk_left p w)).fderiv
  have hint : Integrable fun w ↦ fderiv ℝ ↿g (p, w) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hg1.continuousOn_fderiv_of_isOpen hopen le_rfl).comp_continuous
        (continuous_const.prodMk continuous_id) fun w ↦ ⟨hp, mem_univ w⟩
    · refine HasCompactSupport.intro hk fun w hw ↦ ?_
      refine (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
      filter_upwards [(hs.prod hk.isClosed.isOpen_compl).mem_nhds (mk_mem_prod hp hw)] with q hq
      exact hgs q.1 q.2 hq.1 hq.2
  simp only [hR]
  refine ⟨?_, R.integrable_comp hint⟩
  have h := (hasFDerivAt_convolution_right_with_param (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) hs hk hgs (locallyIntegrable_const (1 : ℝ)) hg1 (p, 0) hp).comp
      p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0 : ℂ))
  refine (h.congr_of_eventuallyEq (.of_forall fun p' ↦ ?_)).congr_fderiv ?_
  · simp only [Function.comp_apply, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, one_smul]
  · rw [R.integral_comp_comm hint]
    simp only [convolution_eq_swap]
    congr 1
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    ext v <;> simp

end Parameter

/-! ## Kernels that are smooth on `D × D` -/

/-- The integrand of `opFst k F` is smooth on `D² × ℂ`. -/
theorem contDiffOn_integrand {k : ℂ → ℂ → ℂ} {K : Set ℂ} {F : ℂ × ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) (hK : IsClosed K)
    (hKd : K ⊆ disc) (hF : SuppFst K F) :
    ContDiffOn ℝ ∞ ↿(fun (ζ : ℂ × ℂ) (w : ℂ) ↦ k ζ.1 w * F (w, ζ.2))
      ((bidisc : Set (ℂ × ℂ)) ×ˢ univ) := by
  rintro ⟨ζ, w⟩ ⟨hζ, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hF1 : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ ↦ F (q.2, q.1.2)) (ζ, w) :=
    ((hF.contDiffOn_univ hK hKd).contDiffAt ((isOpen_univ.prod isOpen_disc).mem_nhds
      (mk_mem_prod (mem_univ w) hζ.2))).comp (ζ, w) (f := fun q : (ℂ × ℂ) × ℂ ↦ (q.2, q.1.2))
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffAt
  by_cases hw : w ∈ K
  · have hk1 : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ ↦ k q.1.1 q.2) (ζ, w) :=
      (hk.contDiffAt ((isOpen_disc.prod isOpen_disc).mem_nhds
        (mk_mem_prod hζ.1 (hKd hw)))).comp (ζ, w) (f := fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.2))
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact hk1.mul hF1
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have h1 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ (q.2, q.1.2)) (ζ, w) := by fun_prop
    filter_upwards [h1.eventually (hF.eventuallyEq_zero hK hw hζ.2)] with q hq
    have hq' : F (q.2, q.1.2) = 0 := hq
    simp [Function.HasUncurry.uncurry, hq']

/-- (O1) for smooth kernels. -/
theorem contDiffOn_opFst_of_smooth {k : ℂ → ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) (hF : FstCompact F) :
    ContDiffOn ℝ ∞ (opFst k F) bidisc := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  refine (contDiffOn_integral_param isOpen_bidisc hK (fun ζ w hζ hw ↦ ?_)
    (contDiffOn_integrand hk hK.isClosed hKd hF)).congr fun ζ hζ ↦
      setIntegral_disc_eq hF hKd hζ.2 (k ζ.1)
  rw [hF.eq_zero w hw _ hζ.2, mul_zero]

/-- The derivative of `opFst k F`, for smooth kernels. -/
theorem fderiv_opFst_of_smooth {k : ℂ → ℂ → ℂ} {K : Set ℂ} {F : ℂ × ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) (hK : IsCompact K)
    (hKd : K ⊆ disc) (hF : SuppFst K F) {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (v : ℂ × ℂ) :
    fderiv ℝ (opFst k F) ζ v = ∫ w, fderiv ℝ (fun ζ : ℂ × ℂ ↦ k ζ.1 w * F (w, ζ.2)) ζ v ∧
      Integrable fun w ↦ fderiv ℝ (fun ζ : ℂ × ℂ ↦ k ζ.1 w * F (w, ζ.2)) ζ v := by
  have h := hasFDerivAt_integral_param isOpen_bidisc hK (fun ζ w hζ hw ↦ by
    rw [hF.eq_zero w hw _ hζ.2, mul_zero]) (contDiffOn_integrand hk hK.isClosed hKd hF) hζ
  refine ⟨?_, h.2.apply_continuousLinearMap v⟩
  rw [← ContinuousLinearMap.integral_apply h.2, ← h.1.fderiv]
  refine congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ ↦ L v) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [isOpen_bidisc.mem_nhds hζ] with ζ' hζ'
  exact setIntegral_disc_eq hF hKd hζ'.2 (k ζ'.1)

/-- The derivative of the integrand of `opFst k F`. -/
theorem fderiv_integrand {k a b : ℂ → ℂ → ℂ} {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hK : IsClosed K)
    (hKd : K ⊆ disc) (hF : SuppFst K F)
    (hab : ∀ ζ ∈ disc, ∀ w ∈ disc, HasWirtAt (fun ζ ↦ k ζ w) (a ζ w) (b ζ w) ζ) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (w : ℂ) (v : ℂ × ℂ) :
    fderiv ℝ (fun ζ : ℂ × ℂ ↦ k ζ.1 w * F (w, ζ.2)) ζ v =
      (a ζ.1 w * v.1 + b ζ.1 w * conj v.1) * F (w, ζ.2) +
        k ζ.1 w * fderiv ℝ F (w, ζ.2) (0, v.2) := by
  by_cases hw : w ∈ K
  · have h1 : HasFDerivAt (fun ζ : ℂ × ℂ ↦ k ζ.1 w) _ ζ :=
      HasFDerivAt.comp (g := fun z ↦ k z w) ζ (hab ζ.1 hζ.1 w (hKd hw)) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun ζ : ℂ × ℂ ↦ F (w, ζ.2)) _ ζ :=
      HasFDerivAt.comp (g := F) ζ
        (hF.differentiableAt (ζ := (w, ζ.2)) ⟨hKd hw, hζ.2⟩).hasFDerivAt
        ((hasFDerivAt_const w ζ).prodMk hasFDerivAt_snd)
    have h3 : HasFDerivAt (fun ζ : ℂ × ℂ ↦ k ζ.1 w * F (w, ζ.2)) _ ζ := h1.mul h2
    rw [h3.fderiv]
    simp
    ring
  · have h1 : (fun ζ : ℂ × ℂ ↦ k ζ.1 w * F (w, ζ.2)) =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
      filter_upwards [isOpen_bidisc.mem_nhds hζ] with ζ' hζ'
      rw [hF.eq_zero w hw _ hζ'.2, mul_zero]
    rw [h1.fderiv_eq, hF.eq_zero w hw _ hζ.2, hF.fderiv_eq_zero hK hw hζ.2]
    simp

/-- Derivatives of `opFst k F` in the first variable, for smooth kernels. -/
theorem dz_zero_opFst_of_smooth {k a b : ℂ → ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) (hF : FstCompact F)
    (hab : ∀ ζ ∈ disc, ∀ w ∈ disc, HasWirtAt (fun ζ ↦ k ζ w) (a ζ w) (b ζ w) ζ) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (opFst k F) ζ = opFst a F ζ ∧ dzbar 0 (opFst k F) ζ = opFst b F ζ := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  have h1 := fderiv_opFst_of_smooth hk hK hKd hF hζ (dir 0)
  have h2 := fderiv_opFst_of_smooth hk hK hKd hF hζ (I • dir 0)
  constructor
  · rw [dz, h1.1, h2.1, ← integral_const_mul, ← integral_sub h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq hF hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [fderiv_integrand hK.isClosed hKd hF hab hζ]
    have h0 : fderiv ℝ F (w, ζ.2) (0, 0) = 0 := map_zero _
    simp [dir, h0]
    linear_combination (b ζ.1 w - a ζ.1 w) * F (w, ζ.2) / 2 * I_sq
  · rw [dzbar, h1.1, h2.1, ← integral_const_mul, ← integral_add h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq hF hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [fderiv_integrand hK.isClosed hKd hF hab hζ]
    have h0 : fderiv ℝ F (w, ζ.2) (0, 0) = 0 := map_zero _
    simp [dir, h0]
    linear_combination (a ζ.1 w - b ζ.1 w) * F (w, ζ.2) / 2 * I_sq

/-- Derivatives of `opFst k F` in the second variable, for smooth kernels. -/
theorem dz_one_opFst_of_smooth {k : ℂ → ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) (hF : FstCompact F)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 1 (opFst k F) ζ = opFst k (dz 1 F) ζ ∧ dzbar 1 (opFst k F) ζ = opFst k (dzbar 1 F) ζ := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  have hab : ∀ ζ ∈ disc, ∀ w ∈ disc, HasWirtAt (fun ζ ↦ k ζ w) (dz₁ (fun ζ ↦ k ζ w) ζ)
      (dzbar₁ (fun ζ ↦ k ζ w) ζ) ζ := fun ζ hζ w hw ↦ HasWirtAt.of_differentiableAt <|
    ((hk.contDiffAt ((isOpen_disc.prod isOpen_disc).mem_nhds (mk_mem_prod hζ hw))).comp ζ
      (f := fun ζ : ℂ ↦ (ζ, w))
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  have h1 := fderiv_opFst_of_smooth hk hK hKd hF hζ (dir 1)
  have h2 := fderiv_opFst_of_smooth hk hK hKd hF hζ (I • dir 1)
  constructor
  · rw [dz, h1.1, h2.1, ← integral_const_mul, ← integral_sub h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq (hF.dz hK.isClosed 1) hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [fderiv_integrand hK.isClosed hKd hF hab hζ]
    simp [dir, dz]
    ring
  · rw [dzbar, h1.1, h2.1, ← integral_const_mul, ← integral_add h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq (hF.dzbar hK.isClosed 1) hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [fderiv_integrand hK.isClosed hKd hF hab hζ]
    simp [dir, dzbar]
    ring

/-! ## Integration by parts in the variable of integration -/

/-- `∫ k ∂f = - ∫ ∂k f` and `∫ k ∂̄f = - ∫ ∂̄k f` for `f = F(·, ζ₂)`. -/
theorem integral_mul_dz {κ a b : ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hκ : ContDiffOn ℝ ∞ κ disc)
    (hab : ∀ w ∈ disc, HasWirtAt κ (a w) (b w) w) (hF : FstCompact F) {ζ₂ : ℂ}
    (hζ : ζ₂ ∈ disc) :
    ∫ w in disc, κ w * dz 0 F (w, ζ₂) = -∫ w in disc, a w * F (w, ζ₂) ∧
      ∫ w in disc, κ w * dzbar 0 F (w, ζ₂) = -∫ w in disc, b w * F (w, ζ₂) := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  have hcl := hK.isClosed
  set f : ℂ → ℂ := fun w ↦ F (w, ζ₂) with hf
  have hfs : ContDiff ℝ ∞ f := hF.contDiff_slice hcl hKd hζ
  have hts : tsupport f ⊆ K := closure_minimal (fun w hw ↦ by_contra fun h ↦
    hw (hF.eq_zero w h ζ₂ hζ)) hcl
  have hκd (w : ℂ) (hw : w ∈ disc) : HasFDerivAt κ (wirtCLM (a w) (b w)) w := hab w hw
  have hfd (w v : ℂ) : fderiv ℝ f w v = fderiv ℝ F (w, ζ₂) (v, 0) :=
    fderiv_slice (ζ := (w, ζ₂)) (((hF.contDiffOn_univ hcl hKd).contDiffAt
      ((isOpen_univ.prod isOpen_disc).mem_nhds (mk_mem_prod (mem_univ w) hζ))).differentiableAt
        (by simp)) v
  -- continuity of products supported in `K`
  have key {p q : ℂ → ℂ} (hp : ContinuousOn p disc) (hq : Continuous q)
      (hq0 : ∀ w ∉ K, q w = 0) : Integrable fun w ↦ p w * q w := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro hK fun w hw ↦ by simp [hq0 w hw])
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    by_cases hw : w ∈ K
    · exact (hp.continuousAt (isOpen_disc.mem_nhds (hKd hw))).mul hq.continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hw] with x hx
      simp [hq0 x hx]
  have hf0 (w : ℂ) (hw : w ∉ K) : f w = 0 := hF.eq_zero w hw ζ₂ hζ
  have hf0' (v w : ℂ) (hw : w ∉ K) : fderiv ℝ f w v = 0 := by
    rw [hfd, hF.fderiv_eq_zero hcl hw hζ]; simp
  have hκ1 (v : ℂ) : ContinuousOn (fun w ↦ fderiv ℝ κ w v) disc :=
    (hκ.continuousOn_fderiv_of_isOpen isOpen_disc (by simp)).clm_apply continuousOn_const
  have hf1 (v : ℂ) : Continuous fun w ↦ fderiv ℝ f w v :=
    (hfs.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 (v : ℂ) := key hκ.continuousOn (hf1 v) (hf0' v)
  have i2 (v : ℂ) := key (hκ1 v) hfs.continuous hf0
  have ibp (v : ℂ) : ∫ w, κ w * fderiv ℝ f w v = -∫ w, fderiv ℝ κ w v * f w :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 v) (i1 v)
      (key hκ.continuousOn hfs.continuous hf0)
      (fun x hx ↦ (hκd x (hKd (hts hx))).differentiableAt)
      (fun x _ ↦ hfs.differentiable (by simp) x)
  constructor
  · rw [setIntegral_disc_eq (hF.dz hcl 0) hKd hζ, setIntegral_disc_eq hF hKd hζ]
    have e1 : (fun w ↦ κ w * dz 0 F (w, ζ₂)) = fun w ↦
        (κ w * fderiv ℝ f w 1 - I * (κ w * fderiv ℝ f w I)) / 2 := by
      funext w; simp [dz, dir, hfd]; ring
    have e2 : (fun w ↦ a w * F (w, ζ₂)) = fun w ↦
        (fderiv ℝ κ w 1 * f w - I * (fderiv ℝ κ w I * f w)) / 2 := by
      funext w
      by_cases hw : w ∈ K
      · rw [(hab w (hKd hw)).fderiv_apply, (hab w (hKd hw)).fderiv_apply]
        simp only [map_one, conj_I, hf]
        linear_combination (a w - b w) * F (w, ζ₂) / 2 * I_sq
      · simp [hf0 w hw, hF.eq_zero w hw ζ₂ hζ]
    rw [e1, e2, integral_div, integral_div, integral_sub (i1 1) ((i1 I).const_mul I),
      integral_sub (i2 1) ((i2 I).const_mul I), integral_const_mul, integral_const_mul, ibp, ibp]
    ring
  · rw [setIntegral_disc_eq (hF.dzbar hcl 0) hKd hζ, setIntegral_disc_eq hF hKd hζ]
    have e1 : (fun w ↦ κ w * dzbar 0 F (w, ζ₂)) = fun w ↦
        (κ w * fderiv ℝ f w 1 + I * (κ w * fderiv ℝ f w I)) / 2 := by
      funext w; simp [dzbar, dir, hfd]; ring
    have e2 : (fun w ↦ b w * F (w, ζ₂)) = fun w ↦
        (fderiv ℝ κ w 1 * f w + I * (fderiv ℝ κ w I * f w)) / 2 := by
      funext w
      by_cases hw : w ∈ K
      · rw [(hab w (hKd hw)).fderiv_apply, (hab w (hKd hw)).fderiv_apply]
        simp only [map_one, conj_I, hf]
        linear_combination (b w - a w) * F (w, ζ₂) / 2 * I_sq
      · simp [hf0 w hw, hF.eq_zero w hw ζ₂ hζ]
    rw [e1, e2, integral_div, integral_div, integral_add (i1 1) ((i1 I).const_mul I),
      integral_add (i2 1) ((i2 I).const_mul I), integral_const_mul, integral_const_mul, ibp, ibp]
    ring

end ZB
