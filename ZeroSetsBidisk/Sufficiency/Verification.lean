/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Sufficiency.Pairing

/-!
# The explicit solution solves `i ∂∂̄u = Θ`

`ZB.fourSum σ H ψ` is the pairing of the explicit solution with the test function `ψ`. Extended
closedness of the current and the identities (O1)–(O4) for the operators give
`fourSum σ H (∂_j ∂̄_k φ) = θ_jk(φ)`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Distributions

namespace ZB

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {κ₁ κ₂ : Kernel ℂ ℂ}

/-! ## Closedness under decay conditions -/

theorem Decay.div_rho {a b : ℕ} {G : ℂ × ℂ → ℂ} (l : Fin 2)
    (h : Decay (a + if l = 0 then 1 else 0) (b + if l = 1 then 1 else 0) G) :
    Decay a b fun ζ ↦ G ζ / rho (coord l ζ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ζ hζ ↦ ?_⟩
  have h0 := rho_pos hζ.1
  have h1 := rho_pos hζ.2
  have h2 := hC ζ hζ
  have hl : 0 < rho (coord l ζ) := by unfold coord; split_ifs <;> assumption
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ hl]
  refine h2.trans (le_of_eq ?_)
  fin_cases l <;> simp [coord, pow_succ] <;> ring

theorem IsDensity.aestronglyMeasurable_of_contDiffOn (h : IsDensity Θ σ H) {F : ℂ × ℂ → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc) : AEStronglyMeasurable F σ := by
  rw [← Measure.restrict_eq_self_of_ae_mem h.ae_mem]
  exact hF.continuousOn.aestronglyMeasurable measurableSet_bidisc

theorem wexp_add (i j k l : Fin 2) :
    wexp i j k + (if l = i then 1 else 0) = wexp i l k + if j = i then 1 else 0 := by
  unfold wexp; omega

theorem wexp_comm (i j k : Fin 2) : wexp i j k = wexp i k j := add_comm _ _

/-- Extended closedness, `∂_l θ_jk = ∂_j θ_lk`, under decay conditions. -/
theorem integral_dz_eq_of_decay (h : IsDensity Θ σ H) (hm : HasMass σ H) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G bidisc) (j k l : Fin 2)
    (h1 : Decay (wexp 0 j k) (wexp 1 j k) (dz l G))
    (h2 : Decay (wexp 0 j k + if l = 0 then 1 else 0) (wexp 1 j k + if l = 1 then 1 else 0) G)
    (h3 : Decay (wexp 0 l k) (wexp 1 l k) (dz j G)) :
    ∫ ζ, dz l G ζ * H j k ζ ∂σ = ∫ ζ, dz j G ζ * H l k ζ ∂σ := by
  have hr : ∀ i : Fin 2, AEStronglyMeasurable (fun ζ ↦ G ζ / rho (coord i ζ)) σ := fun i ↦ by
    have : Measurable (coord i) := by
      unfold coord; split_ifs
      · exact measurable_fst
      · exact measurable_snd
    simp only [div_eq_mul_inv]
    exact (h.aestronglyMeasurable_of_contDiffOn hG).mul
      (Complex.measurable_ofReal.comp (measurable_rho.comp this)).inv.aestronglyMeasurable
  refine h.integral_dz_eq (j := j) (k := k) (l := l) hG
    (integrable_mul_of_decay h hm h1 (h.aestronglyMeasurable_of_contDiffOn (contDiffOn_dz hG l)))
    (integrable_mul_of_decay h hm h2.div_rho (hr l))
    (integrable_mul_of_decay h hm h3 (h.aestronglyMeasurable_of_contDiffOn (contDiffOn_dz hG j)))
    (integrable_mul_of_decay h hm (Decay.div_rho j ?_) (hr j))
  rwa [wexp_add 0 j k l, wexp_add 1 j k l] at h2

/-- Extended closedness, `∂̄_l θ_jk = ∂̄_k θ_jl`, under decay conditions. -/
theorem integral_dzbar_eq_of_decay (h : IsDensity Θ σ H) (hm : HasMass σ H) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G bidisc) (j k l : Fin 2)
    (h1 : Decay (wexp 0 j k) (wexp 1 j k) (dzbar l G))
    (h2 : Decay (wexp 0 j k + if l = 0 then 1 else 0) (wexp 1 j k + if l = 1 then 1 else 0) G)
    (h3 : Decay (wexp 0 j l) (wexp 1 j l) (dzbar k G)) :
    ∫ ζ, dzbar l G ζ * H j k ζ ∂σ = ∫ ζ, dzbar k G ζ * H j l ζ ∂σ := by
  have hr : ∀ i : Fin 2, AEStronglyMeasurable (fun ζ ↦ G ζ / rho (coord i ζ)) σ := fun i ↦ by
    have : Measurable (coord i) := by
      unfold coord; split_ifs
      · exact measurable_fst
      · exact measurable_snd
    simp only [div_eq_mul_inv]
    exact (h.aestronglyMeasurable_of_contDiffOn hG).mul
      (Complex.measurable_ofReal.comp (measurable_rho.comp this)).inv.aestronglyMeasurable
  refine h.integral_dzbar_eq (j := j) (k := k) (l := l) hG
    (integrable_mul_of_decay h hm h1 (h.aestronglyMeasurable_of_contDiffOn (contDiffOn_dzbar hG l)))
    (integrable_mul_of_decay h hm h2.div_rho (hr l))
    (integrable_mul_of_decay h hm h3 (h.aestronglyMeasurable_of_contDiffOn (contDiffOn_dzbar hG k)))
    (integrable_mul_of_decay h hm (Decay.div_rho k ?_) (hr k))
  rw [wexp_comm 0 j k, wexp_comm 1 j k, wexp_add 0 k j l, wexp_add 1 k j l] at h2
  rwa [wexp_comm 0 j l, wexp_comm 1 j l]

/-! ## The pairing -/

/-- `θ₁₁(M₁ψ) + θ₂₂(H₁M₂ψ) + θ₁₂(T₁T̄₂ψ) + θ₂₁(T̄₁T₂ψ)` (paper indices). -/
@[expose] noncomputable def fourSum (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ)
    (ψ : ℂ × ℂ → ℂ) : ℂ :=
  ∫ ζ, opFst kerM ψ ζ * H 0 0 ζ ∂σ + ∫ ζ, opFst kerH (opSnd kerM ψ) ζ * H 1 1 ζ ∂σ +
    ∫ ζ, opFst tKer (opSnd kerTbar ψ) ζ * H 0 1 ζ ∂σ +
      ∫ ζ, opFst kerTbar (opSnd tKer ψ) ζ * H 1 0 ζ ∂σ

/-- The conjugate of a test function. -/
@[expose] noncomputable def conjTest (φ : 𝓓(bidisc, ℂ)) : 𝓓(bidisc, ℂ) where
  toFun z := conj (φ z)
  contDiff' := Complex.conjCLE.contDiff.comp φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.comp_left (map_zero _)
  tsupport_subset' :=
    (closure_mono (Function.support_comp_subset (map_zero _) φ)).trans φ.tsupport_subset

theorem conjTest_apply (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ) : conjTest φ z = conj (φ z) := rfl

/-- The pairing of the solution with a test function. -/
theorem integral_sol_mul (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hm : HasMass σ H)
    (ψ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), (sol κ₁ κ₂ σ H z : ℂ) * ψ z = fourSum σ H ψ := by
  obtain ⟨iA, eA⟩ := integral_solA_mul h hκ hm ψ
  obtain ⟨iB, eB⟩ := integral_solB_mul h hκ hm ψ
  obtain ⟨iC, eC⟩ := integral_solC_mul h hm ψ
  obtain ⟨iD, eD⟩ := integral_solC_mul h hm (conjTest ψ)
  have hconj : ∀ z, conj (solC σ H z * conjTest ψ z) = conj (solC σ H z) * ψ z := fun z ↦ by
    simp [conjTest_apply]
  have iD' : IntegrableOn (fun z ↦ conj (solC σ H z) * ψ z) bidisc := by
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp iD).congr (ae_of_all _ hconj)
  have eD' : ∫ z in (bidisc : Set (ℂ × ℂ)), conj (solC σ H z) * ψ z =
      ∫ ζ, opFst kerTbar (opSnd tKer ψ) ζ * H 1 0 ζ ∂σ := by
    simp only [← hconj]
    rw [integral_conj, eD, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [map_mul, h.conj_symm, conj_opFst]
    congr 2
    funext x
    rw [conj_opSnd]
    simp [kerTbar, conjTest_apply]
  have hsum : ∀ z, (sol κ₁ κ₂ σ H z : ℂ) * ψ z = (solA κ₁ z : ℂ) * ψ z + (solB κ₂ z : ℂ) * ψ z +
      solC σ H z * ψ z + conj (solC σ H z) * ψ z := fun z ↦ by
    have : ((2 * (solC σ H z).re : ℝ) : ℂ) = solC σ H z + conj (solC σ H z) :=
      (Complex.add_conj _).symm
    rw [sol, Complex.ofReal_add, this]; push_cast; ring
  simp only [hsum]
  have iAB : IntegrableOn (fun z ↦ (solA κ₁ z : ℂ) * ψ z + (solB κ₂ z : ℂ) * ψ z) bidisc :=
    iA.add iB
  have iABC : IntegrableOn (fun z ↦ (solA κ₁ z : ℂ) * ψ z + (solB κ₂ z : ℂ) * ψ z +
      solC σ H z * ψ z) bidisc := iAB.add iC
  rw [integral_add iABC iD', integral_add iAB iC, integral_add iA iB,
    eA, eB, eC, eD', fourSum]

/-! ## Auxiliary facts -/

/-- `∂_j ∂̄_k φ` as a test function; the two orders agree. -/
theorem testDz_testDzbar_comm (φ : 𝓓(bidisc, ℂ)) (j k : Fin 2) :
    testDz j (testDzbar k φ) = testDzbar k (testDz j φ) := by
  ext z
  by_cases hz : z ∈ (bidisc : Set (ℂ × ℂ))
  · exact dz_dzbar_comm (contDiffAt_two φ.contDiff.contDiffOn hz) j k
  · rw [TestFunction.zero_on_compl _ hz, TestFunction.zero_on_compl _ hz]

theorem integrable_opFst_integrand {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : KernelDecay k a) {F : ℂ × ℂ → ℂ}
    (hF : FstCompact F) (h : Decay 0 0 F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    IntegrableOn (fun w ↦ k ζ.1 w * F (w, ζ.2)) disc := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨K, hK, hKc, hK0⟩ := hF
  obtain ⟨C, hC⟩ := hk.lintegral_le K hK hKc
  have hFm : ContinuousOn (fun w ↦ F (w, ζ.2)) disc :=
    hK0.contDiffOn.continuousOn.comp (by fun_prop) fun w hw ↦ ⟨hw, hζ.2⟩
  have hkm : Measurable fun w ↦ k ζ.1 w := hk.measurable.comp measurable_prodMk_left
  refine ⟨hkm.aestronglyMeasurable.mul (hFm.aestronglyMeasurable measurableSet_disc), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ w in disc, ‖k ζ.1 w * F (w, ζ.2)‖ₑ
      ≤ ∫⁻ w in disc, K.indicator (fun w ↦ B * ‖k ζ.1 w‖ₑ) w := by
        refine setLIntegral_mono' measurableSet_disc fun w hw ↦ ?_
        by_cases hwK : w ∈ K
        · rw [indicator_of_mem hwK, eNorm_mul, mul_comm]
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((hB (w, ζ.2) ⟨hw, hζ.2⟩).trans (by simp))
        · simp [hK0.eq_zero w hwK _ hζ.2]
    _ ≤ ∫⁻ w in K, B * ‖k ζ.1 w‖ₑ := by
        rw [lintegral_indicator hKc.measurableSet]
        exact lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ((hC ζ.1 hζ.1).trans_lt (by finiteness))

theorem opFst_sub {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : KernelDecay k a) {F G : ℂ × ℂ → ℂ}
    (hF : FstCompact F) (h : Decay 0 0 F) (hG : FstCompact G) (h' : Decay 0 0 G) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ bidisc) : opFst k (fun ζ ↦ F ζ - G ζ) ζ = opFst k F ζ - opFst k G ζ := by
  simp only [opFst, mul_sub]
  exact integral_sub (integrable_opFst_integrand hk hF h hζ)
    (integrable_opFst_integrand hk hG h' hζ)

/-- Integrals against `H_jk σ` only see the values on the bidisc. -/
theorem IsDensity.integral_congr (h : IsDensity Θ σ H) {F G : ℂ × ℂ → ℂ} (j k : Fin 2)
    (hFG : ∀ ζ ∈ bidisc, F ζ = G ζ) : ∫ ζ, F ζ * H j k ζ ∂σ = ∫ ζ, G ζ * H j k ζ ∂σ := by
  refine integral_congr_ae ?_
  filter_upwards [h.ae_mem] with ζ hζ
  rw [hFG ζ hζ]

theorem IsDensity.integral_eq_zero (h : IsDensity Θ σ H) {F : ℂ × ℂ → ℂ} (j k : Fin 2)
    (hF : ∀ ζ ∈ bidisc, F ζ = 0) : ∫ ζ, F ζ * H j k ζ ∂σ = 0 := by
  rw [h.integral_congr j k (G := fun _ ↦ 0) hF]; simp

theorem integrable_testFunction_mul (h : IsDensity Θ σ H) (hm : HasMass σ H) (j k : Fin 2)
    (φ : 𝓓(bidisc, ℂ)) : Integrable (fun ζ ↦ φ ζ * H j k ζ) σ :=
  integrable_mul_of_decay h hm (decay_testFunction _ _ φ)
    φ.continuous.measurable.aestronglyMeasurable

theorem opFst_eq_zero_of_eq_zero {k : ℂ → ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hF : ∀ ζ ∈ bidisc, F ζ = 0)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) : opFst k F ζ = 0 := by
  rw [opFst_congr (G := fun _ ↦ 0) hF hζ]; simp [opFst]

/-! ## The coefficient `(0, 0)` -/

theorem fourSum_zero_zero (h : IsDensity Θ σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum σ H (testDz 0 (testDzbar 0 φ)) = Θ.coeff 0 0 φ := by
  have hF := FstCompact.of_testFunction φ
  have hS := SndCompact.of_testFunction φ
  have h1 : ∫ ζ, opFst kerM (testDz 0 (testDzbar 0 φ)) ζ * H 0 0 ζ ∂σ = Θ.coeff 0 0 φ := by
    rw [h.coeff_eq]
    exact h.integral_congr 0 0 fun ζ hζ ↦ opFst_kerM_dz_dzbar hF hζ
  have h2 : ∫ ζ, opFst kerH (opSnd kerM (testDz 0 (testDzbar 0 φ))) ζ * H 1 1 ζ ∂σ = 0 := by
    refine h.integral_eq_zero 1 1 fun ζ hζ ↦ ?_
    have e : EqOn (opSnd kerM (testDz 0 (testDzbar 0 φ))) (dz 0 (dzbar 0 (opSnd kerM φ)))
        bidisc := fun x hx ↦ by
      rw [dz_congr (G := opSnd kerM (testDzbar 0 φ))
        (fun y hy ↦ (dz_zero_opSnd_kerM hS hy).2) 0 hx]
      exact ((dz_zero_opSnd_kerM (SndCompact.of_testFunction (testDzbar 0 φ)) hx).1).symm
    rw [opFst_congr e hζ]
    exact opFst_kerH_dz_dzbar (fstCompact_opSnd_kerM φ) hζ
  have h3 : ∫ ζ, opFst tKer (opSnd kerTbar (testDz 0 (testDzbar 0 φ))) ζ * H 0 1 ζ ∂σ = 0 := by
    refine h.integral_eq_zero 0 1 fun ζ hζ ↦ ?_
    rw [testDz_testDzbar_comm]
    have e : EqOn (opSnd kerTbar (testDzbar 0 (testDz 0 φ)))
        (dzbar 0 (opSnd kerTbar (testDz 0 φ))) bidisc := fun x hx ↦
      ((dz_zero_opSnd_kerTbar (SndCompact.of_testFunction (testDz 0 φ)) hx).2).symm
    rw [opFst_congr e hζ]
    exact opFst_tKer_dzbar (fstCompact_opSnd_kerTbar (testDz 0 φ)) hζ
  have h4 : ∫ ζ, opFst kerTbar (opSnd tKer (testDz 0 (testDzbar 0 φ))) ζ * H 1 0 ζ ∂σ = 0 := by
    refine h.integral_eq_zero 1 0 fun ζ hζ ↦ ?_
    have e : EqOn (opSnd tKer (testDz 0 (testDzbar 0 φ)))
        (dz 0 (opSnd tKer (testDzbar 0 φ))) bidisc := fun x hx ↦
      ((dz_zero_opSnd_tKer (SndCompact.of_testFunction (testDzbar 0 φ)) hx).1).symm
    rw [opFst_congr e hζ]
    exact opFst_kerTbar_dz (fstCompact_opSnd_tKer (testDzbar 0 φ)) hζ
  rw [fourSum, h1, h2, h3, h4]; ring

/-! ## The coefficient `(1, 1)` -/

/-- `θ₀₀(M₀∂₁∂̄₁φ) = θ₁₀(∂̄₁∂₀M₀φ)`. -/
theorem integral_opFst_kerM_one_one_aux (h : IsDensity Θ σ H) (hm : HasMass σ H)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ ζ, opFst kerM (testDz 1 (testDzbar 1 φ)) ζ * H 0 0 ζ ∂σ =
      ∫ ζ, dzbar 1 (dz 0 (opFst kerM φ)) ζ * H 1 0 ζ ∂σ := by
  have hF := FstCompact.of_testFunction φ
  have hF' := FstCompact.of_testFunction (testDzbar 1 φ)
  have e1 : ∀ ζ ∈ bidisc, dz 1 (opFst kerM (testDzbar 1 φ)) ζ =
      opFst kerM (testDz 1 (testDzbar 1 φ)) ζ := fun ζ hζ ↦ (dz_one_opFst_kerM hF' hζ).1
  have e2 : ∀ ζ ∈ bidisc, dz 0 (opFst kerM (testDzbar 1 φ)) ζ =
      dzbar 1 (dz 0 (opFst kerM φ)) ζ := fun ζ hζ ↦ by
    rw [← dz_dzbar_comm (contDiffAt_two (contDiffOn_opFst_kerM hF) hζ) 0 1]
    exact dz_congr (fun y hy ↦ ((dz_one_opFst_kerM hF hy).2).symm) 0 hζ
  rw [← h.integral_congr 0 0 e1, ← h.integral_congr 1 0 e2]
  refine integral_dz_eq_of_decay h hm (contDiffOn_opFst_kerM hF') 0 0 1 ?_ ?_ ?_
  · exact ((decay_opFst_testFunction kernelDecay_kerM 0 _).congr e1).mono (by decide) (by decide)
  · exact (decay_opFst_testFunction kernelDecay_kerM 1 _).mono (by decide) (by decide)
  · exact (decay_dz_opFst_kerM 1 _).mono (by decide) (by decide)

/-- `θ₀₀(M₀∂₁∂̄₁φ) = θ₁₁(φ - H₀φ)`. -/
theorem integral_opFst_kerM_one_one (h : IsDensity Θ σ H) (hm : HasMass σ H)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ ζ, opFst kerM (testDz 1 (testDzbar 1 φ)) ζ * H 0 0 ζ ∂σ =
      ∫ ζ, (φ ζ - opFst kerH φ ζ) * H 1 1 ζ ∂σ := by
  have hF := FstCompact.of_testFunction φ
  have hG := contDiffOn_opFst_kerM hF
  have e1 : ∀ ζ ∈ bidisc, dzbar 1 (dz 0 (opFst kerM φ)) ζ =
      dz 0 (opFst kerM (testDzbar 1 φ)) ζ := fun ζ hζ ↦ by
    rw [← dz_dzbar_comm (contDiffAt_two hG hζ) 0 1]
    exact dz_congr (fun y hy ↦ (dz_one_opFst_kerM hF hy).2) 0 hζ
  have e2 : ∀ ζ ∈ bidisc, dzbar 0 (dz 0 (opFst kerM φ)) ζ = φ ζ - opFst kerH φ ζ := fun ζ hζ ↦ by
    rw [← dz_dzbar_comm (contDiffAt_two hG hζ) 0 0]
    exact dz_dzbar_opFst_kerM hF hζ
  rw [integral_opFst_kerM_one_one_aux h hm, ← h.integral_congr 1 1 e2]
  refine integral_dzbar_eq_of_decay h hm (contDiffOn_dz hG 0) 1 0 1 ?_ ?_ ?_
  · exact ((decay_dz_opFst_kerM 1 _).congr e1).mono (by decide) (by decide)
  · exact (decay_dz_opFst_kerM 2 _).mono (by decide) (by decide)
  · exact (((decay_testFunction 0 2 φ).sub
      ((decay_opFst_testFunction kernelDecay_kerH 2 φ).mono (by decide) le_rfl)).congr e2).mono
      (by decide) (by decide)

theorem fourSum_one_one (h : IsDensity Θ σ H) (hm : HasMass σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum σ H (testDz 1 (testDzbar 1 φ)) = Θ.coeff 1 1 φ := by
  have hS := SndCompact.of_testFunction φ
  have h2 : ∫ ζ, opFst kerH (opSnd kerM (testDz 1 (testDzbar 1 φ))) ζ * H 1 1 ζ ∂σ =
      ∫ ζ, opFst kerH φ ζ * H 1 1 ζ ∂σ :=
    h.integral_congr 1 1 fun ζ hζ ↦ opFst_congr (fun x hx ↦ opSnd_kerM_dz_dzbar hS hx) hζ
  have h3 : ∫ ζ, opFst tKer (opSnd kerTbar (testDz 1 (testDzbar 1 φ))) ζ * H 0 1 ζ ∂σ = 0 :=
    h.integral_eq_zero 0 1 fun ζ hζ ↦ opFst_eq_zero_of_eq_zero (fun x hx ↦
      opSnd_kerTbar_dz (SndCompact.of_testFunction (testDzbar 1 φ)) hx) hζ
  have h4 : ∫ ζ, opFst kerTbar (opSnd tKer (testDz 1 (testDzbar 1 φ))) ζ * H 1 0 ζ ∂σ = 0 := by
    rw [testDz_testDzbar_comm]
    exact h.integral_eq_zero 1 0 fun ζ hζ ↦ opFst_eq_zero_of_eq_zero (fun x hx ↦
      opSnd_tKer_dzbar (SndCompact.of_testFunction (testDz 1 φ)) hx) hζ
  have i1 := integrable_testFunction_mul h hm 1 1 φ
  have i2 : Integrable (fun ζ ↦ opFst kerH φ ζ * H 1 1 ζ) σ :=
    integrable_mul_of_decay h hm
      ((decay_opFst_testFunction kernelDecay_kerH 2 φ).mono (by decide) (by decide))
      (measurable_opFst kernelDecay_kerH.measurable φ.continuous.measurable).aestronglyMeasurable
  rw [fourSum, integral_opFst_kerM_one_one h hm, h2, h3, h4, h.coeff_eq]
  simp only [sub_mul]
  rw [integral_sub i1 i2]; ring

/-! ## The coefficient `(0, 1)` -/

/-- `θ₀₀(M₀∂₀∂̄₁φ) = θ₀₁(φ - T₀∂₀φ)`. -/
theorem integral_opFst_kerM_zero_one (h : IsDensity Θ σ H) (hm : HasMass σ H)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ ζ, opFst kerM (testDz 0 (testDzbar 1 φ)) ζ * H 0 0 ζ ∂σ =
      ∫ ζ, (φ ζ - opFst tKer (testDz 0 φ) ζ) * H 0 1 ζ ∂σ := by
  have hF := FstCompact.of_testFunction φ
  have hF' := FstCompact.of_testFunction (testDz 0 φ)
  have e1 : ∀ ζ ∈ bidisc, dzbar 1 (opFst kerM (testDz 0 φ)) ζ =
      opFst kerM (testDz 0 (testDzbar 1 φ)) ζ := fun ζ hζ ↦ by
    rw [testDz_testDzbar_comm]; exact (dz_one_opFst_kerM hF' hζ).2
  have e2 : ∀ ζ ∈ bidisc, dzbar 0 (opFst kerM (testDz 0 φ)) ζ =
      φ ζ - opFst tKer (testDz 0 φ) ζ := fun ζ hζ ↦ dzbar_opFst_kerM_dz hF hζ
  rw [← h.integral_congr 0 0 e1, ← h.integral_congr 0 1 e2]
  refine integral_dzbar_eq_of_decay h hm (contDiffOn_opFst_kerM hF') 0 0 1 ?_ ?_ ?_
  · exact ((decay_opFst_testFunction kernelDecay_kerM 0 _).congr e1).mono (by decide) (by decide)
  · exact (decay_opFst_testFunction kernelDecay_kerM 1 _).mono (by decide) (by decide)
  · exact (((decay_testFunction 2 1 φ).sub (decay_opFst_testFunction kernelDecay_tKer 1 _)).congr
      e2).mono (by decide) (by decide)

/-- `∂₁(T₀M₁ψ) = T₀∂₀φ - T₀T̄₁ψ` for `ψ = ∂₀∂̄₁φ`. -/
theorem dz_one_opFst_tKer_opSnd_kerM (φ : 𝓓(bidisc, ℂ)) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opFst tKer (opSnd kerM (testDz 0 (testDzbar 1 φ)))) ζ =
      opFst tKer (testDz 0 φ) ζ - opFst tKer (opSnd kerTbar (testDz 0 (testDzbar 1 φ))) ζ := by
  rw [(dz_one_opFst_tKer (fstCompact_opSnd_kerM _) hζ).1, testDz_testDzbar_comm,
    ← opFst_sub kernelDecay_tKer (FstCompact.of_testFunction _) (decay_testFunction 0 0 _)
      (fstCompact_opSnd_kerTbar _)
      ((decay_opSnd_testFunction kernelDecay_kerTbar 0 _).mono le_rfl (by decide)) hζ]
  exact opFst_congr (fun x hx ↦
    dz_opSnd_kerM_dzbar (SndCompact.of_testFunction (testDz 0 φ)) hx) hζ

/-- `θ₁₁(H₀M₁ψ) = θ₀₁(T₀∂₀φ - T₀T̄₁ψ)` for `ψ = ∂₀∂̄₁φ`. -/
theorem integral_opFst_kerH_zero_one (h : IsDensity Θ σ H) (hm : HasMass σ H)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ ζ, opFst kerH (opSnd kerM (testDz 0 (testDzbar 1 φ))) ζ * H 1 1 ζ ∂σ =
      ∫ ζ, (opFst tKer (testDz 0 φ) ζ -
        opFst tKer (opSnd kerTbar (testDz 0 (testDzbar 1 φ))) ζ) * H 0 1 ζ ∂σ := by
  set ψ := testDz 0 (testDzbar 1 φ)
  have hMψ := fstCompact_opSnd_kerM ψ
  have e : EqOn (opSnd kerM ψ) (dz 0 (opSnd kerM (testDzbar 1 φ))) bidisc := fun x hx ↦
    ((dz_zero_opSnd_kerM (SndCompact.of_testFunction (testDzbar 1 φ)) hx).1).symm
  have e1 : ∀ ζ ∈ bidisc, dz 0 (opFst tKer (opSnd kerM ψ)) ζ = opFst kerH (opSnd kerM ψ) ζ :=
    fun ζ hζ ↦ by
      rw [opFst_congr e hζ, opFst_kerH_dz_eq (fstCompact_opSnd_kerM (testDzbar 1 φ)) hζ]
      exact dz_congr (opFst_congr e) 0 hζ
  have e2 := fun ζ hζ ↦ dz_one_opFst_tKer_opSnd_kerM φ (ζ := ζ) hζ
  rw [← h.integral_congr 1 1 e1, ← h.integral_congr 0 1 e2]
  have d0 : Decay 0 2 (opSnd kerM ψ) := decay_opSnd_testFunction kernelDecay_kerM 0 ψ
  have d1 : Decay 0 2 (opSnd kerTbar ψ) := decay_opSnd_testFunction kernelDecay_kerTbar 0 ψ
  refine integral_dz_eq_of_decay h hm (contDiffOn_opFst_tKer hMψ) 1 1 0 ?_ ?_ ?_
  · exact ((Decay.opFst kernelDecay_kerH hMψ d0).congr e1).mono (by decide) (by decide)
  · exact (Decay.opFst kernelDecay_tKer hMψ d0).mono (by decide) (by decide)
  · exact (((decay_opFst_testFunction kernelDecay_tKer 2 _).sub
      (Decay.opFst kernelDecay_tKer (fstCompact_opSnd_kerTbar ψ) d1)).congr e2).mono
      (by decide) (by decide)

theorem fourSum_zero_one (h : IsDensity Θ σ H) (hm : HasMass σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum σ H (testDz 0 (testDzbar 1 φ)) = Θ.coeff 0 1 φ := by
  set ψ := testDz 0 (testDzbar 1 φ)
  have h4 : ∫ ζ, opFst kerTbar (opSnd tKer ψ) ζ * H 1 0 ζ ∂σ = 0 := by
    refine h.integral_eq_zero 1 0 fun ζ hζ ↦ ?_
    have e : EqOn (opSnd tKer ψ) (dz 0 (opSnd tKer (testDzbar 1 φ))) bidisc := fun x hx ↦
      ((dz_zero_opSnd_tKer (SndCompact.of_testFunction (testDzbar 1 φ)) hx).1).symm
    rw [opFst_congr e hζ]
    exact opFst_kerTbar_dz (fstCompact_opSnd_tKer (testDzbar 1 φ)) hζ
  have i0 := integrable_testFunction_mul h hm 0 1 φ
  have i1 : Integrable (fun ζ ↦ opFst tKer (testDz 0 φ) ζ * H 0 1 ζ) σ :=
    integrable_mul_of_decay h hm
      ((decay_opFst_testFunction kernelDecay_tKer 1 _).mono (by decide) (by decide))
      (measurable_opFst kernelDecay_tKer.measurable
        (testDz 0 φ).continuous.measurable).aestronglyMeasurable
  have i2 : Integrable (fun ζ ↦ opFst tKer (opSnd kerTbar ψ) ζ * H 0 1 ζ) σ :=
    integrable_mul_of_decay h hm
      ((Decay.opFst kernelDecay_tKer (fstCompact_opSnd_kerTbar ψ)
        (decay_opSnd_testFunction kernelDecay_kerTbar 0 ψ)).mono (by decide) (by decide))
      (measurable_opFst kernelDecay_tKer.measurable (measurable_opSnd kernelDecay_kerTbar.measurable
        ψ.continuous.measurable)).aestronglyMeasurable
  rw [fourSum, integral_opFst_kerM_zero_one h hm, integral_opFst_kerH_zero_one h hm, h4,
    h.coeff_eq]
  simp only [sub_mul]
  rw [integral_sub i0 i1, integral_sub i1 i2]; ring

/-! ## Conclusion -/

theorem coeff_one_zero_eq (h : IsDensity Θ σ H) (φ : 𝓓(bidisc, ℂ)) :
    Θ.coeff 1 0 φ = conj (Θ.coeff 0 1 (conjTest φ)) := by
  rw [h.coeff_eq, h.coeff_eq, ← integral_conj]
  simp [conjTest_apply, h.conj_symm]

theorem testDz_testDzbar_conjTest (φ : 𝓓(bidisc, ℂ)) (z : ℂ × ℂ) :
    testDz 0 (testDzbar 1 (conjTest φ)) z = conj (testDz 1 (testDzbar 0 φ) z) := by
  have h1 : testDzbar 1 (conjTest φ) = conjTest (testDz 1 φ) := by
    ext x; exact dzbar_conj 1 φ x
  rw [h1, testDz_testDzbar_comm]
  exact dz_conj 0 (testDz 1 φ) z

/-- The explicit solution solves the equation. -/
theorem coeff_eq_integral_sol (h : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hm : HasMass σ H)
    (j k : Fin 2) (φ : 𝓓(bidisc, ℂ)) :
    Θ.coeff j k φ =
      ∫ z in (bidisc : Set (ℂ × ℂ)), (sol κ₁ κ₂ σ H z : ℂ) * dz j (dzbar k φ) z := by
  have hs := integral_sol_mul h hκ hm
  fin_cases j <;> fin_cases k
  · exact ((hs _).trans (fourSum_zero_zero h φ)).symm
  · exact ((hs _).trans (fourSum_zero_one h hm φ)).symm
  · change Θ.coeff 1 0 φ = _
    rw [coeff_one_zero_eq h, ← fourSum_zero_one h hm, ← hs, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [testDz_testDzbar_conjTest, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rfl
  · exact ((hs _).trans (fourSum_one_one h hm φ)).symm

end ZB
