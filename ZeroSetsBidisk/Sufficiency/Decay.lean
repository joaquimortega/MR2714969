/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Sufficiency.LpBound

/-!
# Decay of the operators at the boundary

`Decay a b F` means `|F(ζ)| ≤ C ρ(ζ₁)^a ρ(ζ₂)^b` on the bidisc. A kernel `k` with
`∫_K |k(ζ, w)| dm(w) ≤ C_K ρ(ζ)^a` for every compact `K ⊆ D` maps functions with compact support
in one variable to functions that decay like `ρ^a` in that variable.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Distributions

namespace ZB

/-! ## Decay of functions -/

/-- `|F(ζ)| ≤ C ρ(ζ₁)^a ρ(ζ₂)^b` on the bidisc. -/
@[expose] def Decay (a b : ℕ) (F : ℂ × ℂ → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ ζ ∈ bidisc, ‖F ζ‖ ≤ C * (rho ζ.1 ^ a * rho ζ.2 ^ b)

theorem Decay.mono {a b a' b' : ℕ} {F : ℂ × ℂ → ℂ} (h : Decay a b F) (ha : a' ≤ a)
    (hb : b' ≤ b) : Decay a' b' F := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ζ hζ ↦ (hC ζ hζ).trans ?_⟩
  have h1 := rho_pos hζ.1
  have h2 := rho_pos hζ.2
  gcongr _ * (?_ * ?_)
  · exact pow_le_pow_of_le_one h1.le (rho_le_one _) ha
  · exact pow_le_pow_of_le_one h2.le (rho_le_one _) hb

theorem Decay.congr {a b : ℕ} {F G : ℂ × ℂ → ℂ} (h : Decay a b F)
    (hG : ∀ ζ ∈ bidisc, G ζ = F ζ) : Decay a b G := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ ↦ by rw [hG ζ hζ]; exact hC ζ hζ⟩

theorem Decay.sub {a b : ℕ} {F G : ℂ × ℂ → ℂ} (h : Decay a b F) (h' : Decay a b G) :
    Decay a b fun ζ ↦ F ζ - G ζ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ ↦ (norm_sub_le _ _).trans ?_⟩
  push_cast
  linarith [hC ζ hζ, hC' ζ hζ]

/-- A test function has compact support in each variable. -/
theorem exists_compact_testFunction (φ : 𝓓(bidisc, ℂ)) :
    ∃ K₀ ⊆ disc, ∃ K₁ ⊆ disc, IsCompact K₀ ∧ IsCompact K₁ ∧
      ∀ ζ : ℂ × ℂ, (ζ.1 ∉ K₀ ∨ ζ.2 ∉ K₁) → φ ζ = 0 := by
  refine ⟨Prod.fst '' tsupport φ, ?_, Prod.snd '' tsupport φ, ?_,
    φ.hasCompactSupport.isCompact.image continuous_fst,
    φ.hasCompactSupport.isCompact.image continuous_snd, fun ζ h ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (φ.tsupport_subset hz).1
  · rintro _ ⟨z, hz, rfl⟩; exact (φ.tsupport_subset hz).2
  · by_contra h0
    have hz : ζ ∈ tsupport φ := subset_tsupport _ h0
    exact h.elim (fun h ↦ h ⟨ζ, hz, rfl⟩) fun h ↦ h ⟨ζ, hz, rfl⟩

/-- A test function decays at any rate. -/
theorem decay_testFunction (a b : ℕ) (φ : 𝓓(bidisc, ℂ)) : Decay a b φ := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hc : Continuous fun ζ : ℂ × ℂ ↦ rho ζ.1 ^ a * rho ζ.2 ^ b := by unfold rho; fun_prop
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases (tsupport φ).eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun ζ _ ↦ ?_⟩
    have : φ ζ = 0 := image_eq_zero_of_notMem_tsupport (by simp [he])
    simp [this]
  · obtain ⟨x, hx, hmin⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn hne hc.continuousOn
    have hx' := φ.tsupport_subset hx
    have hpos : 0 < rho x.1 ^ a * rho x.2 ^ b :=
      mul_pos (pow_pos (rho_pos hx'.1) _) (pow_pos (rho_pos hx'.2) _)
    refine ⟨⟨M / (rho x.1 ^ a * rho x.2 ^ b), by positivity⟩, fun ζ hζ ↦ ?_⟩
    have h1 := rho_pos hζ.1
    have h2 := rho_pos hζ.2
    by_cases hz : ζ ∈ tsupport φ
    · refine (hM ζ).trans ?_
      change M ≤ M / _ * _
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (hmin hz) hM0
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) (mul_pos (pow_pos h1 _) (pow_pos h2 _)).le

/-! ## Decay of kernels -/

/-- `∫_K |k(ζ, w)| dm(w) ≤ C_K ρ(ζ)^a` for every compact `K ⊆ D`. -/
structure KernelDecay (k : ℂ → ℂ → ℂ) (a : ℕ) : Prop where
  measurable : Measurable (Function.uncurry k)
  lintegral_le : ∀ K ⊆ disc, IsCompact K → ∃ C : ℝ≥0, ∀ ζ ∈ disc,
    ∫⁻ w in K, ‖k ζ w‖ₑ ≤ C * ENNReal.ofReal (rho ζ ^ a)

theorem KernelDecay.of_norm_le {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : Measurable (Function.uncurry k))
    {C : ℝ≥0} (h : ∀ ζ ∈ disc, ∀ z ∈ disc, ‖k ζ z‖ ≤ C * (rho ζ ^ a / ‖1 - conj ζ * z‖ ^ 3)) :
    KernelDecay k a := by
  refine ⟨hk, fun K hK hKc ↦ ?_⟩
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, r < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, by simp⟩
    · obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, mem_disc.1 (hK hx), fun w hw ↦ hmax hw⟩
  have hr' : 0 ≤ C / (1 - r) ^ 3 := div_nonneg C.coe_nonneg (pow_nonneg (by linarith) 3)
  have hv : volume disc < ∞ := volume_disc_lt_top
  refine ⟨(C / (1 - r) ^ 3).toNNReal * (volume disc).toNNReal, fun ζ hζ ↦ ?_⟩
  have h1 : ∀ w ∈ K, ‖k ζ w‖ₑ ≤ ENNReal.ofReal (C / (1 - r) ^ 3 * rho ζ ^ a) := by
    intro w hw
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((h ζ hζ w (hK hw)).trans ?_)
    have h2 : 1 - r ≤ ‖1 - conj ζ * w‖ := by
      have h3 : ‖conj ζ * w‖ ≤ r := by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [mem_disc.1 hζ, hr w hw, norm_nonneg ζ, norm_nonneg w]
      have := norm_sub_norm_le (1 : ℂ) (conj ζ * w)
      rw [norm_one] at this
      linarith
    have := (rho_pos hζ).le
    calc C * (rho ζ ^ a / ‖1 - conj ζ * w‖ ^ 3) ≤ C * (rho ζ ^ a / (1 - r) ^ 3) := by gcongr
      _ = _ := by ring
  calc ∫⁻ w in K, ‖k ζ w‖ₑ ≤ ∫⁻ _ in K, ENNReal.ofReal (C / (1 - r) ^ 3 * rho ζ ^ a) :=
        setLIntegral_mono' hKc.measurableSet h1
    _ ≤ ENNReal.ofReal (C / (1 - r) ^ 3 * rho ζ ^ a) * volume disc := by
        rw [setLIntegral_const]; gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hr', ENNReal.coe_mul, ENNReal.coe_toNNReal hv.ne]
        change _ = ENNReal.ofReal _ * _ * _
        ring

/-- The rate `ρ²` for `m` (`ρ³` is true, `ρ²` is enough): one-variable potential estimate with
`p = 1` for a point mass. -/
theorem kernelDecay_kerM : KernelDecay kerM 2 := by
  refine ⟨Complex.measurable_ofReal.comp measurable_mKer, fun K hK _ ↦ ?_⟩
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, hC⟩ := lintegral_potential_rpow_le le_rfl h0 h1
  obtain ⟨V, hV0, hV⟩ := volume_pdisc_le h0.le h1
  refine ⟨C * V.toNNReal, fun ζ hζ ↦ ?_⟩
  have hd : Measure.dirac ζ discᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_disc.compl]; simp [hζ]
  have h2 := hC (Measure.dirac ζ) inferInstance hd
  simp only [ENNReal.rpow_one] at h2
  rw [lintegral_measure_pdisc hd, lintegral_dirac] at h2
  simp only [lintegral_dirac] at h2
  calc ∫⁻ w in K, ‖kerM ζ w‖ₑ ≤ ∫⁻ w in disc, ‖kerM ζ w‖ₑ := lintegral_mono_set hK
    _ = ∫⁻ w in disc, ‖mKer ζ w‖ₑ := by
        refine lintegral_congr fun w ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, kerM, Complex.norm_real]
    _ ≤ C * volume (pdisc (1 / 2) ζ) := h2
    _ ≤ C * ENNReal.ofReal (V * rho ζ ^ 2) := by gcongr; exact hV ζ hζ
    _ = _ := by rw [ENNReal.ofReal_mul hV0.le, ENNReal.coe_mul, mul_assoc]; rfl

theorem kernelDecay_kerH : KernelDecay kerH 1 := by
  obtain ⟨C, hC⟩ := exists_abs_hKer_le
  refine KernelDecay.of_norm_le (C := C) (Complex.measurable_ofReal.comp measurable_hKer) ?_
  intro ζ hζ z hz
  rw [kerH, Complex.norm_real, pow_one]
  exact hC ζ hζ z hz

theorem kernelDecay_tKer : KernelDecay tKer 2 := by
  obtain ⟨C, hC⟩ := exists_norm_tKer_le
  exact KernelDecay.of_norm_le measurable_tKer hC

theorem kernelDecay_kerTbar : KernelDecay kerTbar 2 := by
  obtain ⟨C, hC⟩ := exists_norm_tKer_le
  refine KernelDecay.of_norm_le (C := C)
    (Complex.continuous_conj.measurable.comp measurable_tKer) ?_
  intro ζ hζ z hz
  rw [kerTbar, RCLike.norm_conj]
  exact hC ζ hζ z hz

/-! ## Decay of the operators -/

theorem Decay.opFst {k : ℂ → ℂ → ℂ} {a b : ℕ} (hk : KernelDecay k a) {F : ℂ × ℂ → ℂ}
    (hF : FstCompact F) (h : Decay 0 b F) : Decay a b (opFst k F) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨K, hK, hKc, hK0⟩ := hF
  obtain ⟨C, hC⟩ := hk.lintegral_le K hK hKc
  refine ⟨C * B, fun ζ hζ ↦ ?_⟩
  have h1 := (rho_pos hζ.1).le
  have h2 := (rho_pos hζ.2).le
  have h3 : ‖ZB.opFst k F ζ‖ₑ ≤ ENNReal.ofReal ((C * B : ℝ≥0) * (rho ζ.1 ^ a * rho ζ.2 ^ b)) := by
    calc ‖ZB.opFst k F ζ‖ₑ ≤ ∫⁻ w in disc, ‖k ζ.1 w * F (w, ζ.2)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ w in disc, K.indicator
            (fun w ↦ ENNReal.ofReal (B * rho ζ.2 ^ b) * ‖k ζ.1 w‖ₑ) w := by
          refine setLIntegral_mono' measurableSet_disc fun w hw ↦ ?_
          by_cases hwK : w ∈ K
          · rw [indicator_of_mem hwK, eNorm_mul, mul_comm]
            gcongr
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ((hB (w, ζ.2) ⟨hw, hζ.2⟩).trans ?_)
            simp
          · simp [hK0.eq_zero w hwK _ hζ.2]
      _ ≤ ∫⁻ w in K, ENNReal.ofReal (B * rho ζ.2 ^ b) * ‖k ζ.1 w‖ₑ := by
          rw [lintegral_indicator hKc.measurableSet]
          exact lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl
      _ ≤ ENNReal.ofReal (B * rho ζ.2 ^ b) * (C * ENNReal.ofReal (rho ζ.1 ^ a)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hC ζ.1 hζ.1
      _ = _ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

theorem Decay.swap {a b : ℕ} {F : ℂ × ℂ → ℂ} (h : Decay a b F) : Decay b a (F ∘ Prod.swap) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ζ hζ ↦ (hC ζ.swap ⟨hζ.2, hζ.1⟩).trans (le_of_eq ?_)⟩
  rw [Prod.fst_swap, Prod.snd_swap, mul_comm (rho ζ.2 ^ a)]

theorem Decay.opSnd {k : ℂ → ℂ → ℂ} {a b : ℕ} (hk : KernelDecay k b) {F : ℂ × ℂ → ℂ}
    (hF : SndCompact F) (h : Decay a 0 F) : Decay a b (opSnd k F) :=
  (Decay.opFst hk hF h.swap).swap

/-- The operators in the second variable preserve compactness of the support in the first one. -/
theorem fstCompact_opSnd {k : ℂ → ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hF : FstCompact F)
    (h : ContDiffOn ℝ (⊤ : ℕ∞) (opSnd k F) bidisc) : FstCompact (opSnd k F) := by
  obtain ⟨K, hK, hKc, h0⟩ := hF
  refine ⟨K, hK, hKc, h, fun w hw ζ _ ↦ ?_⟩
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  simp [h0.eq_zero w hw x hx]

theorem fstCompact_opSnd_kerM (φ : 𝓓(bidisc, ℂ)) : FstCompact (opSnd kerM φ) :=
  fstCompact_opSnd (FstCompact.of_testFunction φ)
    (contDiffOn_opSnd contDiffOn_opFst_kerM (SndCompact.of_testFunction φ))

theorem fstCompact_opSnd_tKer (φ : 𝓓(bidisc, ℂ)) : FstCompact (opSnd tKer φ) :=
  fstCompact_opSnd (FstCompact.of_testFunction φ)
    (contDiffOn_opSnd contDiffOn_opFst_tKer (SndCompact.of_testFunction φ))

theorem fstCompact_opSnd_kerTbar (φ : 𝓓(bidisc, ℂ)) : FstCompact (opSnd kerTbar φ) :=
  fstCompact_opSnd (FstCompact.of_testFunction φ)
    (contDiffOn_opSnd contDiffOn_opFst_kerTbar (SndCompact.of_testFunction φ))

theorem decay_opFst_testFunction {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : KernelDecay k a) (b : ℕ)
    (φ : 𝓓(bidisc, ℂ)) : Decay a b (opFst k φ) :=
  Decay.opFst hk (FstCompact.of_testFunction φ) (decay_testFunction 0 b φ)

theorem decay_opSnd_testFunction {k : ℂ → ℂ → ℂ} {b : ℕ} (hk : KernelDecay k b) (a : ℕ)
    (φ : 𝓓(bidisc, ℂ)) : Decay a b (opSnd k φ) :=
  Decay.opSnd hk (SndCompact.of_testFunction φ) (decay_testFunction a 0 φ)

/-- `∂₀ M₀ φ = O(ρ₀ ρ₁^b)` for every `b`. -/
theorem decay_dz_opFst_kerM (b : ℕ) (φ : 𝓓(bidisc, ℂ)) : Decay 1 b (dz 0 (opFst kerM φ)) := by
  obtain ⟨C, hC⟩ := exists_norm_dz_opFst_kerM_le φ
  obtain ⟨_, _, K, hK, _, hKc, h0⟩ := exists_compact_testFunction φ
  have hz : ∀ ζ : ℂ × ℂ, ζ.2 ∉ K → dz 0 (opFst kerM φ) ζ = 0 := fun ζ hζ ↦ by
    have h1 : opFst kerM φ =ᶠ[nhds ζ] fun _ ↦ 0 := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hKc.isClosed.isOpen_compl.mem_nhds hζ)] with x hx
      have h2 : ∀ w, φ (w, x.2) = 0 := fun w ↦ h0 (w, x.2) (Or.inr hx)
      simp [opFst, h2]
    simp [dz, h1.fderiv_eq]
  have hc : Continuous fun w : ℂ ↦ rho w ^ b := by unfold rho; fun_prop
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun ζ _ ↦ by simp [hz ζ (by simp [he])]⟩
  · obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne hc.continuousOn
    have hpos : 0 < rho x ^ b := pow_pos (rho_pos (hK hx)) _
    refine ⟨C / ⟨rho x ^ b, hpos.le⟩, fun ζ hζ ↦ ?_⟩
    have h1 := rho_pos hζ.1
    have h2 := rho_pos hζ.2
    by_cases hζK : ζ.2 ∈ K
    · have h3 : rho x ^ b ≤ rho ζ.2 ^ b := hmin hζK
      calc ‖dz 0 (opFst kerM φ) ζ‖ ≤ C * rho ζ.1 := hC ζ hζ
        _ ≤ C * rho ζ.1 * (rho ζ.2 ^ b / rho x ^ b) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div hpos).2 h3)
        _ = C / rho x ^ b * (rho ζ.1 ^ 1 * rho ζ.2 ^ b) := by ring
    · rw [hz ζ hζK, norm_zero]; positivity

end ZB
