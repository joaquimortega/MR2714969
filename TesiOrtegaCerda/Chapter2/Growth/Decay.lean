/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.KernelBounds
public import TesiOrtegaCerda.Chapter2.Growth.DualIdentities
public import ZeroSetsBidisk.Sufficiency.Verification

/-!
# Decay of the operators and closedness for the weight `(1 - |ζ|²)ⁿ`

The weighted mass of the current, the extended closedness for functions without compact support
(generalizing `ZeroSetsBidisk.Sufficiency.Verification`), and the decay at the boundary of the
operators: `ρ^(n+1)` for `S`, `S̄`, `T`, `T̄`, `ρ^(n+2)` for `M`, `ρⁿ` for `E`, `B`, `B̄`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate ContDiff Topology Distributions

namespace Tesi.Growth.Sym

open ZB

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {n : ℕ}

/-! ## The weighted mass -/

/-- `∫ (ρ₁ρ₂)ⁿ ρ_j ρ_k |H_jk| dσ < ∞` for all `j, k`. -/
def HasMassN (n : ℕ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) : Prop :=
  ∀ j k, ∫⁻ ζ, ENNReal.ofReal (rho ζ.1 ^ (n + wexp 0 j k) * rho ζ.2 ^ (n + wexp 1 j k)) *
    ‖H j k ζ‖ₑ ∂σ < ⊤

theorem measurable_rho_mul_rho (a b : ℕ) :
    Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho ζ.1 ^ a * rho ζ.2 ^ b) :=
  (((continuous_rho.measurable.comp measurable_fst).pow_const a).mul
    ((continuous_rho.measurable.comp measurable_snd).pow_const b)).ennreal_ofReal

/-- The off-diagonal condition follows from the diagonal ones. -/
theorem hasMassN_of_diag (h : IsDensity Θ σ H)
    (h0 : ∫⁻ ζ, ENNReal.ofReal (rho ζ.1 ^ (n + 2) * rho ζ.2 ^ n) * ‖H 0 0 ζ‖ₑ ∂σ < ⊤)
    (h1 : ∫⁻ ζ, ENNReal.ofReal (rho ζ.1 ^ n * rho ζ.2 ^ (n + 2)) * ‖H 1 1 ζ‖ₑ ∂σ < ⊤) :
    HasMassN n σ H := by
  have h01 : ∫⁻ ζ, ENNReal.ofReal (rho ζ.1 ^ (n + 1) * rho ζ.2 ^ (n + 1)) * ‖H 0 1 ζ‖ₑ ∂σ <
      ⊤ := by
    have hs : ∫⁻ ζ, (ENNReal.ofReal (rho ζ.1 ^ (n + 2) * rho ζ.2 ^ n) * ‖H 0 0 ζ‖ₑ +
        ENNReal.ofReal (rho ζ.1 ^ n * rho ζ.2 ^ (n + 2)) * ‖H 1 1 ζ‖ₑ) ∂σ < ⊤ := by
      have hm : Measurable fun ζ ↦
          ENNReal.ofReal (rho ζ.1 ^ (n + 2) * rho ζ.2 ^ n) * ‖H 0 0 ζ‖ₑ :=
        (measurable_rho_mul_rho _ _).mul (h.measurable 0 0).eNorm
      rw [lintegral_add_left hm]
      exact ENNReal.add_lt_top.2 ⟨h0, h1⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hs
    filter_upwards [h.ae_mem] with ζ hζ
    have r0 := (rho_pos hζ.1).le
    have r1 := (rho_pos hζ.2).le
    have key := h.two_mul_norm_le (rho ζ.1) (rho ζ.2) ζ
    have key' := mul_le_mul_of_nonneg_left key
      (mul_nonneg (pow_nonneg r0 n) (pow_nonneg r1 n))
    have hn : 0 ≤ rho ζ.1 ^ (n + 1) * rho ζ.2 ^ (n + 1) * ‖H 0 1 ζ‖ := by positivity
    have e1 : rho ζ.1 ^ n * rho ζ.2 ^ n * (2 * (rho ζ.1 * rho ζ.2 * ‖H 0 1 ζ‖)) =
        2 * (rho ζ.1 ^ (n + 1) * rho ζ.2 ^ (n + 1) * ‖H 0 1 ζ‖) := by ring
    have e2 : rho ζ.1 ^ n * rho ζ.2 ^ n *
          (rho ζ.1 ^ 2 * ‖H 0 0 ζ‖ + rho ζ.2 ^ 2 * ‖H 1 1 ζ‖) =
        rho ζ.1 ^ (n + 2) * rho ζ.2 ^ n * ‖H 0 0 ζ‖ +
          rho ζ.1 ^ n * rho ζ.2 ^ (n + 2) * ‖H 1 1 ζ‖ := by ring
    rw [e1, e2] at key'
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro j k
  fin_cases j <;> fin_cases k
  · simpa [wexp] using h0
  · simpa [wexp] using h01
  · have : ∀ ζ, ‖H 1 0 ζ‖ₑ = ‖H 0 1 ζ‖ₑ := fun ζ ↦ by
      rw [← ofReal_norm, ← ofReal_norm, h.norm_symm]
    simpa [wexp, this] using h01
  · simpa [wexp] using h1

theorem integrable_mul_of_decayN (h : IsDensity Θ σ H) (hm : HasMassN n σ H) {j k : Fin 2}
    {F : ℂ × ℂ → ℂ} (hF : Decay (n + wexp 0 j k) (n + wexp 1 j k) F)
    (hFm : AEStronglyMeasurable F σ) : Integrable (fun ζ ↦ F ζ * H j k ζ) σ := by
  refine ⟨hFm.mul (h.measurable j k).aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC⟩ := hF
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦ C *
    (ENNReal.ofReal (rho ζ.1 ^ (n + wexp 0 j k) * rho ζ.2 ^ (n + wexp 1 j k)) *
      ‖H j k ζ‖ₑ)) ?_) ?_
  · filter_upwards [h.ae_mem] with ζ hζ
    rw [eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC ζ hζ)
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hm j k)

theorem integrable_mul_of_smooth (h : IsDensity Θ σ H) (hm : HasMassN n σ H) {j k : Fin 2}
    {F : ℂ × ℂ → ℂ} (hF : Decay (n + wexp 0 j k) (n + wexp 1 j k) F)
    (hFs : ContDiffOn ℝ ∞ F bidisc) : Integrable (fun ζ ↦ F ζ * H j k ζ) σ :=
  integrable_mul_of_decayN h hm hF (h.aestronglyMeasurable_of_contDiffOn hFs)

/-! ## Closedness under decay conditions -/

theorem coord_measurable (l : Fin 2) : Measurable (coord l) := by
  unfold coord; split_ifs
  · exact measurable_fst
  · exact measurable_snd

theorem aesm_div_rho (h : IsDensity Θ σ H) {G : ℂ × ℂ → ℂ} (hG : ContDiffOn ℝ ∞ G bidisc)
    (i : Fin 2) : AEStronglyMeasurable (fun ζ ↦ G ζ / rho (coord i ζ)) σ := by
  simp only [div_eq_mul_inv]
  exact (h.aestronglyMeasurable_of_contDiffOn hG).mul (Complex.measurable_ofReal.comp
    (continuous_rho.measurable.comp (coord_measurable i))).inv.aestronglyMeasurable

theorem wexp_shift (j k l : Fin 2) :
    (n + wexp 0 j k + if l = 0 then 1 else 0) = n + (wexp 0 j k + if l = 0 then 1 else 0) ∧
    (n + wexp 1 j k + if l = 1 then 1 else 0) = n + (wexp 1 j k + if l = 1 then 1 else 0) :=
  ⟨add_assoc _ _ _, add_assoc _ _ _⟩

/-- Extended closedness, `∂_l θ_jk = ∂_j θ_lk`, under decay conditions. -/
theorem integral_dz_eq_of_decayN (h : IsDensity Θ σ H) (hm : HasMassN n σ H) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G bidisc) (j k l : Fin 2)
    (h1 : Decay (n + wexp 0 j k) (n + wexp 1 j k) (dz l G))
    (h2 : Decay (n + wexp 0 j k + if l = 0 then 1 else 0)
      (n + wexp 1 j k + if l = 1 then 1 else 0) G)
    (h3 : Decay (n + wexp 0 l k) (n + wexp 1 l k) (dz j G)) :
    ∫ ζ, dz l G ζ * H j k ζ ∂σ = ∫ ζ, dz j G ζ * H l k ζ ∂σ := by
  refine h.integral_dz_eq (j := j) (k := k) (l := l) hG
    (integrable_mul_of_smooth h hm h1 (contDiffOn_dz hG l))
    (integrable_mul_of_decayN h hm h2.div_rho (aesm_div_rho h hG l))
    (integrable_mul_of_smooth h hm h3 (contDiffOn_dz hG j))
    (integrable_mul_of_decayN h hm (Decay.div_rho j ?_) (aesm_div_rho h hG j))
  rw [(wexp_shift j k l).1, (wexp_shift j k l).2, wexp_add 0 j k l, wexp_add 1 j k l,
    ← (wexp_shift l k j).1, ← (wexp_shift l k j).2] at h2
  exact h2

/-- Extended closedness, `∂̄_l θ_jk = ∂̄_k θ_jl`, under decay conditions. -/
theorem integral_dzbar_eq_of_decayN (h : IsDensity Θ σ H) (hm : HasMassN n σ H)
    {G : ℂ × ℂ → ℂ} (hG : ContDiffOn ℝ ∞ G bidisc) (j k l : Fin 2)
    (h1 : Decay (n + wexp 0 j k) (n + wexp 1 j k) (dzbar l G))
    (h2 : Decay (n + wexp 0 j k + if l = 0 then 1 else 0)
      (n + wexp 1 j k + if l = 1 then 1 else 0) G)
    (h3 : Decay (n + wexp 0 j l) (n + wexp 1 j l) (dzbar k G)) :
    ∫ ζ, dzbar l G ζ * H j k ζ ∂σ = ∫ ζ, dzbar k G ζ * H j l ζ ∂σ := by
  refine h.integral_dzbar_eq (j := j) (k := k) (l := l) hG
    (integrable_mul_of_smooth h hm h1 (contDiffOn_dzbar hG l))
    (integrable_mul_of_decayN h hm h2.div_rho (aesm_div_rho h hG l))
    (integrable_mul_of_smooth h hm h3 (contDiffOn_dzbar hG k))
    (integrable_mul_of_decayN h hm (Decay.div_rho k ?_) (aesm_div_rho h hG k))
  rw [wexp_comm 0 j k, wexp_comm 1 j k, (wexp_shift k j l).1, (wexp_shift k j l).2,
    wexp_add 0 k j l, wexp_add 1 k j l, ← (wexp_shift l j k).1, ← (wexp_shift l j k).2,
    wexp_comm 0 l j, wexp_comm 1 l j] at h2
  exact h2

/-! ## The operator of the singular kernel -/

theorem opS_eq_opFst_kerSing {F : ℂ × ℂ → ℂ} (hF : FstCompact F) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ bidisc) : opS n F ζ = opFst (kerSing n) F ζ := by
  have hL : IntegrableOn (fun w ↦ (Real.pi : ℂ)⁻¹ * (ζ.1 - w)⁻¹ * F (w, ζ.2)) disc := by
    obtain ⟨K, hKd, hK, hF⟩ := hF
    have h := ((hF.hasCompactSupport_slice hK hζ.2).convolutionExists_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℂ) Complex.locallyIntegrable_inv
      (hF.contDiff_slice hK.isClosed hKd hζ.2).continuous ζ.1).integrable_swap
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
    unfold IntegrableOn
    simpa only [mul_assoc] using (h.const_mul (Real.pi : ℂ)⁻¹).restrict
  have hD := integrable_opFst_of_smooth (contDiffOn_kerD (n + 1)) hF hζ
  rw [opS, opFst_kerL_dz hF hζ.2]
  simp only [opFst]
  rw [← integral_sub hD hL]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne volume ζ.1)] with w hw hne
  have e : (w - ζ.1)⁻¹ = -(ζ.1 - w)⁻¹ := by rw [← neg_sub, inv_neg]
  rw [kerSing_eq hζ.1 hw hne.symm, e]; ring

theorem opSc_eq_opFst_kerSingc {F : ℂ × ℂ → ℂ} (hF : FstCompact F) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ bidisc) : opSc n F ζ = opFst (kerSingc n) F ζ := by
  have h := congrArg conj (opS_eq_opFst_kerSing (n := n) hF.star hζ)
  rw [conj_opS, conj_opFst] at h
  simp only [conj_conj] at h
  exact h

theorem kernelDecay_star {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : KernelDecay k a) :
    KernelDecay (fun ζ w ↦ conj (k ζ w)) a := by
  refine ⟨Complex.continuous_conj.measurable.comp hk.measurable, fun K hK hKc ↦ ?_⟩
  obtain ⟨C, hC⟩ := hk.lintegral_le K hK hKc
  refine ⟨C, fun ζ hζ ↦ le_of_eq_of_le (lintegral_congr fun w ↦ ?_) (hC ζ hζ)⟩
  rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

theorem kernelDecay_kerSingc (n : ℕ) : KernelDecay (kerSingc n) (n + 1) :=
  kernelDecay_star (kernelDecay_kerSing n)

theorem kernelDecay_kerTc (n : ℕ) : KernelDecay (kerTc n) (n + 1) :=
  kernelDecay_star (kernelDecay_kerT n)

theorem kernelDecay_kerBc (n : ℕ) : KernelDecay (kerBc n) n :=
  kernelDecay_star (kernelDecay_kerB n)

/-! ## Decay of the operators -/

/-- The operator `X` in the first variable gains the decay `ρ(ζ₁)^a`. -/
def Gains (X : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ) (a : ℕ) : Prop :=
  ∀ (F : ℂ × ℂ → ℂ) (b : ℕ), FstCompact F → Decay 0 b F → Decay a b (X F)

theorem gains_opFst {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : KernelDecay k a) : Gains (opFst k) a :=
  fun _ _ hF h ↦ Decay.opFst hk hF h

theorem gains_opS (n : ℕ) : Gains (opS n) (n + 1) := fun _ _ hF h ↦
  (Decay.opFst (kernelDecay_kerSing n) hF h).congr fun _ hζ ↦ opS_eq_opFst_kerSing hF hζ

theorem gains_opSc (n : ℕ) : Gains (opSc n) (n + 1) := fun _ _ hF h ↦
  (Decay.opFst (kernelDecay_kerSingc n) hF h).congr fun _ hζ ↦ opSc_eq_opFst_kerSingc hF hζ

theorem gains_opM (n : ℕ) : Gains (opFst (kerM n)) (n + 2) := gains_opFst (kernelDecay_kerM n)

theorem gains_opT (n : ℕ) : Gains (opFst (kerT n)) (n + 1) := gains_opFst (kernelDecay_kerT n)

theorem gains_opTc (n : ℕ) : Gains (opFst (kerTc n)) (n + 1) := gains_opFst (kernelDecay_kerTc n)

theorem gains_opE (n : ℕ) : Gains (opFst (kerE n)) n := gains_opFst (kernelDecay_kerE n)

theorem gains_opB (n : ℕ) : Gains (opFst (kerB n)) n := gains_opFst (kernelDecay_kerB n)

theorem gains_opBc (n : ℕ) : Gains (opFst (kerBc n)) n := gains_opFst (kernelDecay_kerBc n)

/-! ## Operators in the second variable -/

variable {X Y : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ} {F : ℂ × ℂ → ℂ}

theorem contDiffOn_onSnd (hY : Regular Y) (hF : SndCompact F) :
    ContDiffOn ℝ ∞ (onSnd Y F) bidisc := contDiffOn_comp_swap (hY.smooth _ hF)

theorem fstCompact_onSnd (hY : Regular Y) (hF : FstCompact F) (hF' : SndCompact F) :
    FstCompact (onSnd Y F) := by
  obtain ⟨K, hKd, hK, h⟩ := hF
  exact ⟨K, hKd, hK, contDiffOn_onSnd hY hF', fun w hw ζ₂ hζ ↦
    hY.vanish (F ∘ Prod.swap) Kᶜ hK.isClosed.isOpen_compl
      (fun x hx y hy ↦ h.eq_zero y hy x hx) ζ₂ hζ w hw⟩

theorem decay_onSnd {a d : ℕ} (hY : Gains Y d) (hF : SndCompact F) (h : Decay a 0 F) :
    Decay a d (onSnd Y F) := (hY _ a hF h.swap).swap

theorem dz_onSnd (hY : Regular Y) (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (onSnd Y F) ζ = onSnd Y (dz 0 F) ζ ∧ dzbar 0 (onSnd Y F) ζ = onSnd Y (dzbar 0 F) ζ := by
  have hs := swap_mem_bidisc.2 hζ
  have e1 : dz 1 (F ∘ Prod.swap) = dz 0 F ∘ Prod.swap := (comp_swap_dz_one F).2.2.1.symm
  have e2 : dzbar 1 (F ∘ Prod.swap) = dzbar 0 F ∘ Prod.swap := (comp_swap_dz_one F).2.2.2.symm
  constructor
  · refine (dz_comp_swap (Y (F ∘ Prod.swap)) ζ 0).trans ?_
    exact (hY.dz_one _ hF _ hs).trans (by rw [e1]; rfl)
  · refine (dzbar_comp_swap (Y (F ∘ Prod.swap)) ζ 0).trans ?_
    exact (hY.dzbar_one _ hF _ hs).trans (by rw [e2]; rfl)

theorem dz_one_onSnd (Y : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    dz 1 (onSnd Y F) ζ = dz 0 (Y (F ∘ Prod.swap)) ζ.swap ∧
      dzbar 1 (onSnd Y F) ζ = dzbar 0 (Y (F ∘ Prod.swap)) ζ.swap :=
  ⟨dz_comp_swap (Y (F ∘ Prod.swap)) ζ 1, dzbar_comp_swap (Y (F ∘ Prod.swap)) ζ 1⟩

end Tesi.Growth.Sym
