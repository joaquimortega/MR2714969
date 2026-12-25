/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter1.Results

/-!
# Chapter 1 of the thesis: claims stated without a number

The inclusions between the classes of §7 (`RB_p = BrOC.MemA`, `B_p = BrOC.MemB`,
`AB_p = BrOC.MemW`), subsequences of zero sequences of `AB_p`, the example
`exp (-(1 + z) / (1 - z))` of §7, the equivalent condition of the remark after the proof of
Theorem 1.1, and a companion of Lemma 1.3.

## Implementation notes

* CORRECTION (§7, example): the thesis prints `f = exp ((1 + z) / (1 - z))`, for which
  `log⁻ |f| = 0`; the function with `log⁺ |f| = 0` is `exp (-(1 + z) / (1 - z))`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace Tesi.Chapter1

open BrOC BrOC.Disc

/-! ## §7. The Beller classes -/

/-- **§7, the inclusions** `RB_p ⊂ B_p ⊂ AB_p`, for `1 ≤ p`. -/
theorem beller_inclusions {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} :
    (MemA p f → MemB p f) ∧ (MemB p f → MemW p f) :=
  ⟨fun h ↦ h.memB, fun h ↦ h.memW hp⟩

/-- **§7, the case `p = 1`**: the classes `RB_1`, `B_1` and `AB_1` coincide. -/
theorem beller_classes_one {f : ℂ → ℂ} :
    (MemA 1 f ↔ MemB 1 f) ∧ (MemB 1 f ↔ MemW 1 f) :=
  ⟨⟨fun h ↦ h.memB, fun h ↦ memA_one_iff_memW_one.2 (h.memW le_rfl)⟩,
    ⟨fun h ↦ h.memW le_rfl, fun h ↦ (memA_one_iff_memW_one.2 h).memB⟩⟩

/-- **§7, subsequences for `AB_p`**: a subsequence of a zero sequence of a function of `AB_p` is a
zero sequence of a function of `AB_p`. -/
theorem zeros_subsequence_memW {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι)
    (h : ∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) :
    ∃ g : ℂ → ℂ, MemW p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) := by
  obtain ⟨f, hfW, hf⟩ := h
  have ha : ∀ i, a i ∈ disc := hf.2.2.1
  have h0 : {i | a i = 0}.Finite :=
    (hf.finite_norm_le 0 one_pos).subset fun i (hi : a i = 0) ↦ by simp [hi]
  have h0s : {i : s | a i = 0}.Finite := h0.preimage Subtype.val_injective.injOn
  have hR : RadialCondition p a :=
    (theorem7_1 hp a ha h0).1 ⟨f, hfW, hf⟩
  refine (theorem7_1 hp (fun i : s ↦ a i) (fun i ↦ ha i) h0s).2 ?_
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) hR
  have hc : annulusCount (fun i : s ↦ a i) k ≤ annulusCount a k := by
    refine ENat.toENNReal_le.2 ?_
    rw [← Subtype.val_injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hi
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hc (by linarith))

/-- The function `exp (-(1 + z) / (1 - z))` of §7. -/
private def bellerExample (z : ℂ) : ℂ := Complex.exp (-((1 + z) / (1 - z)))

private theorem log_norm_bellerExample (z : ℂ) :
    Real.log ‖bellerExample z‖ = -((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) := by
  rw [bellerExample, Complex.norm_exp, Real.log_exp, neg_re, Complex.div_re,
    ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 2
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
  ring

/-- **§7, the example** (corrected sign). `f = exp (-(1 + z) / (1 - z))` is holomorphic on `𝔻`,
`log⁺ |f| = 0` there, so `f ∈ B_p` for every `p`, but `log |f| ∉ L²(𝔻)`. -/
theorem beller_example :
    (∀ z ∈ disc, Real.posLog ‖Complex.exp (-((1 + z) / (1 - z)))‖ = 0) ∧
      (∀ p : ℝ, MemB p (fun z ↦ Complex.exp (-((1 + z) / (1 - z))))) ∧
      ¬ MemLp (fun z ↦ Real.log ‖Complex.exp (-((1 + z) / (1 - z)))‖) 2
        (volume.restrict disc) := by
  change (∀ z ∈ disc, Real.posLog ‖bellerExample z‖ = 0) ∧ (∀ p : ℝ, MemB p bellerExample) ∧
    ¬ MemLp (fun z ↦ Real.log ‖bellerExample z‖) 2 (volume.restrict disc)
  have hne : ∀ z ∈ disc, (1 : ℂ) - z ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero] at h
    simp [← h, disc] at hz
  have hpos : ∀ z ∈ disc, Real.posLog ‖bellerExample z‖ = 0 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [disc] using hz
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (norm_nonneg _),
      ← Real.log_nonpos_iff (norm_nonneg _), log_norm_bellerExample z]
    have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1.le
    exact neg_nonpos.2 (div_nonneg (by linarith) (sq_nonneg _))
  have hd : DifferentiableOn ℂ bellerExample disc := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have h : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) z :=
      DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (hne z hz)
    exact h.fun_neg.cexp
  refine ⟨hpos, fun p ↦ ⟨hd, ⟨0, by simp [disc], Complex.exp_ne_zero _⟩, ?_⟩, fun hL ↦ ?_⟩
  · refine (memLp_congr_ae ?_).2 MemLp.zero
    filter_upwards [ae_restrict_mem (show MeasurableSet disc from measurableSet_ball)] with z hz
    exact hpos z hz
  -- `∫ (log |f|)²` is at least `π / 81` on each disc `D(1 - d, d / 2)`
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖Real.log ‖bellerExample z‖‖ₑ ^ (2 : ℝ) with hF
  have hfin : ∫⁻ z in disc, F z ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (two_ne_zero) ENNReal.ofNat_ne_top
      hL.eLpNorm_lt_top
    simpa [hF] using this.ne
  set s : ℕ → Set ℂ := fun n ↦ ball ((1 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) (((n : ℝ) + 1)⁻¹ / 2)
  have hd0 : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  have hd1 : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left n.cast_nonneg)
  have hmem : ∀ n, ∀ z ∈ s n, z ∈ disc ∧ 2 / (9 * ((n : ℝ) + 1)⁻¹) ≤
      (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    intro n z hz
    have h0 := hd0 n
    have h1 := hd1 n
    set d := ((n : ℝ) + 1)⁻¹
    rw [mem_ball, dist_eq_norm] at hz
    have hc : ‖((1 - d : ℝ) : ℂ)‖ = 1 - d := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hz1 : ‖z‖ ≤ 1 - d / 2 := by
      have := norm_le_norm_add_norm_sub' z ((1 - d : ℝ) : ℂ)
      linarith
    have hzd : z ∈ disc := by simpa [disc] using lt_of_le_of_lt hz1 (by linarith)
    refine ⟨hzd, ?_⟩
    have h2 : ‖1 - z‖ ≤ 3 * d / 2 := by
      have e : 1 - z = (d : ℂ) - (z - ((1 - d : ℝ) : ℂ)) := by push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
      linarith
    have h3 : 0 < ‖1 - z‖ := norm_pos_iff.2 (hne z hzd)
    have h4 : d / 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ h3.le h2 2]
  have hsub : ∀ n, s n ⊆ disc := fun n z hz ↦ (hmem n z hz).1
  have hvol : ∀ n, volume (s n) = ENNReal.ofReal (Real.pi * (((n : ℝ) + 1)⁻¹ / 2) ^ 2) :=
    fun n ↦ OC.volume_ball_complex _ (by positivity)
  have hlow : ∀ n, ENNReal.ofReal (Real.pi / 81) ≤ ∫⁻ z in s n, F z ∂(volume.restrict disc) := by
    intro n
    have h0 := hd0 n
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (hsub n)]
    have hpt : ∀ z ∈ s n, ENNReal.ofReal ((2 / (9 * ((n : ℝ) + 1)⁻¹)) ^ 2) ≤ F z := by
      intro z hz
      have h := (hmem n z hz).2
      have hq : 0 ≤ 2 / (9 * ((n : ℝ) + 1)⁻¹) := by positivity
      rw [hF]
      dsimp only
      rw [log_norm_bellerExample, eNorm_neg,
        Real.eNorm_of_nonneg (hq.trans h), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (hq.trans h)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq h 2)
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_ball hpt)
    rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := h0.ne'
    field_simp
    ring
  have hlim : Tendsto (fun n ↦ (volume.restrict disc) (s n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := ENNReal.tendsto_ofReal (((h1.div_const 2).pow 2).const_mul Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2.trans_eq ?_)
      (fun _ ↦ zero_le) (fun n ↦ (Measure.restrict_apply_le _ _).trans_eq (hvol n))
    simp
  have h0 := tendsto_setLIntegral_zero hfin hlim
  have := ge_of_tendsto' h0 hlow
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith [div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 81)]

/-! ## The remark after the proof of Theorem 1.1 -/

private theorem norm_lt_one_of_mem {z : ℂ} (hz : z ∈ disc) : ‖z‖ < 1 := by simpa [disc] using hz

/-- A Euclidean disc of radius `r (1 - |w|)` is contained in `D_w(r)`
(copy of the private lemma of `Chapter1/Results`). -/
private theorem ball_subset_pseudoDisc' {w : ℂ} (hw : w ∈ disc) {r : ℝ} (hr : r ≤ 1) :
    ball w (r * (1 - ‖w‖)) ⊆ pseudoDisc w r := by
  intro ζ hζ
  have hw1 := norm_lt_one_of_mem hw
  rw [mem_ball, dist_eq_norm] at hζ
  have h1 : ‖ζ‖ < 1 := by
    have := norm_le_norm_add_norm_sub' ζ w
    nlinarith
  have hζd : ζ ∈ disc := by simpa [disc] using h1
  have hr0 : 0 < r := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hζ) (by linarith)
  have hD : 1 - ‖w‖ ≤ ‖1 - conj w * ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj w * ζ)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg w]
  refine ⟨hζd, ?_⟩
  rw [OC.pseudoHyp, div_lt_iff₀ (lt_of_lt_of_le (by linarith) hD), norm_sub_rev]
  exact hζ.trans_le (mul_le_mul_of_nonneg_left hD hr0.le)

private theorem measurableSet_pseudoGraph' (ε : ℝ) :
    MeasurableSet {q : ℂ × ℂ | q.2 ∈ pseudoDisc q.1 ε} := by
  refine ((measurableSet_ball (x := (0 : ℂ)) (ε := 1)).preimage measurable_snd).inter
    (measurableSet_lt (f := fun q : ℂ × ℂ ↦ OC.pseudoHyp q.1 q.2) (g := fun _ ↦ ε)
      ?_ measurable_const)
  unfold OC.pseudoHyp
  fun_prop

private theorem sigmaFinite_restrict_disc' {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) : SigmaFinite (μ.restrict disc) := by
  refine ⟨⟨⟨fun n ↦ closedBall 0 (1 - 1 / (n + 1)) ∪ discᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : closedBall (0 : ℂ) (1 - 1 / (n + 1)) ⊆ disc :=
      closedBall_subset_ball (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                 linarith)
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact (Measure.restrict_apply_le _ _).trans_lt (hμ _ (isCompact_closedBall _ _) hsub)
    · simp [disc, Measure.restrict_apply measurableSet_ball.compl]
  · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
    by_cases hz : z ∈ disc
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (show 0 < 1 - ‖z‖ by linarith [norm_lt_one_of_mem hz])
      refine ⟨n, Or.inl ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith
    · exact ⟨0, Or.inr hz⟩

/-- **Remark after the proof of Theorem 1.1.** The condition `μ (D_w(ε)) ∈ L^p(𝔻)` is equivalent
to `∫ μ(D_z(ε))^{p-1} (1 - |z|²)² dμ(z) < ∞`, for `1 ≤ p` and `0 < ε < 1`. -/
theorem remark_theorem1_1 {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ w in disc, μ (pseudoDisc w ε) ^ p < ∞ ↔
      ∫⁻ z in disc, μ (pseudoDisc z ε) ^ (p - 1) * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) ∂μ < ∞ := by
  have hp1 : 0 ≤ p - 1 := by linarith
  obtain ⟨hε0, hε1⟩ := hε
  constructor
  · intro h
    set δ := (1 + ε) / 2 with hδ
    set η := (1 - ε) / 2 with hη
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hη0 : 0 < η := by rw [hη]; linarith
    have hηδ : η < δ := by rw [hη, hδ]; linarith
    have hη1 : η < 1 := by rw [hη]; linarith
    have hfin := (proposition1_2 hp (δ := ε) (ε := δ) ⟨hε0, hε1⟩
      ⟨hδ0, by rw [hδ]; linarith⟩ hμ).1 h
    have := sigmaFinite_restrict_disc' hμ
    have hres : ∀ (w : ℂ) (r : ℝ), μ (pseudoDisc w r) = μ.restrict disc (pseudoDisc w r) :=
      fun w r ↦ (Measure.restrict_eq_self μ
        (show pseudoDisc w r ⊆ disc from fun _ h ↦ h.1)).symm
    have hmeas : ∀ r : ℝ, Measurable fun w ↦ μ (pseudoDisc w r) := fun r ↦ by
      simp_rw [hres _ r]
      exact measurable_measure_prodMk_left (measurableSet_pseudoGraph' r)
    have hsec : ∀ (w : ℂ) (r : ℝ), MeasurableSet (pseudoDisc w r) :=
      fun w r ↦ (measurableSet_pseudoGraph' r).preimage measurable_prodMk_left
    set Φ : ℂ → ℝ≥0∞ := fun z ↦ μ (pseudoDisc z ε) ^ (p - 1) with hΦ
    have hΦm : Measurable Φ := (hmeas ε).pow_const _
    obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → ℝ≥0∞, F = fun w z ↦ (pseudoDisc w η).indicator Φ z :=
      ⟨_, rfl⟩
    have hFm : Measurable (Function.uncurry F) := by
      have e : Function.uncurry F = {q : ℂ × ℂ | q.2 ∈ pseudoDisc q.1 η}.indicator
          (fun q ↦ Φ q.2) := by rw [hF]; rfl
      rw [e]
      exact (hΦm.comp measurable_snd).indicator (measurableSet_pseudoGraph' η)
    -- the inner integral in `w`
    have h1 : ∀ w ∈ disc, ∫⁻ z, F w z ∂(μ.restrict disc) ≤ μ (pseudoDisc w δ) ^ p := by
      intro w hw
      have hpt : ∀ z, F w z ≤
          (pseudoDisc w δ).indicator (fun _ ↦ μ (pseudoDisc w δ) ^ (p - 1)) z := by
        intro z
        by_cases hz : z ∈ pseudoDisc w η
        · have hzδ : z ∈ pseudoDisc w δ := ⟨hz.1, hz.2.trans hηδ⟩
          rw [hF]
          simp only [indicator_of_mem hz, indicator_of_mem hzδ, hΦ]
          refine ENNReal.rpow_le_rpow (measure_mono fun ζ hζ ↦ ⟨hζ.1, ?_⟩) hp1
          refine (OC.pseudoHyp_triangle hw hz.1 hζ.1).trans_lt ?_
          have h2 := hz.2
          have h3 := hζ.2
          linarith only [h2, h3, show δ = η + ε by rw [hη, hδ]; ring]
        · simp [hF, indicator_of_notMem hz]
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_indicator_const (hsec _ _), ← hres]
      conv_rhs => rw [show p = (p - 1) + 1 by ring,
        ENNReal.rpow_add_of_nonneg _ _ hp1 zero_le_one, ENNReal.rpow_one]
    -- the inner integral in `z`
    set c := Real.pi * η ^ 2 / 4 with hc
    have hc0 : 0 < c := by positivity
    have h2 : ∀ z ∈ disc, ENNReal.ofReal c *
        (Φ z * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2)) ≤ ∫⁻ w in disc, F w z := by
      intro z hz
      have hz1 := norm_lt_one_of_mem hz
      have hle : ∀ w, (pseudoDisc z η).indicator (fun _ ↦ Φ z) w ≤ F w z := by
        intro w
        by_cases h : w ∈ pseudoDisc z η
        · have h' : z ∈ pseudoDisc w η := ⟨hz, OC.pseudoHyp_comm z w ▸ h.2⟩
          simp [hF, indicator_of_mem h, indicator_of_mem h']
        · simp [indicator_of_notMem h]
      refine le_trans ?_ (lintegral_mono hle)
      rw [lintegral_indicator_const (hsec _ _), Measure.restrict_eq_self volume
        (show pseudoDisc z η ⊆ disc from fun _ h ↦ h.1), mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      refine le_trans ?_ (measure_mono (ball_subset_pseudoDisc' hz hη1.le))
      rw [OC.volume_ball_complex _ (mul_nonneg hη0.le (by linarith)),
        ← ENNReal.ofReal_mul hc0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (1 - ‖z‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖z‖) ^ 2 := by
        have a : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have b : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [sq_nonneg (1 - ‖z‖)]
        nlinarith [pow_le_pow_left₀ a b 2]
      calc c * (1 - ‖z‖ ^ 2) ^ 2 ≤ c * (4 * (1 - ‖z‖) ^ 2) := mul_le_mul_of_nonneg_left h3 hc0.le
        _ = Real.pi * (η * (1 - ‖z‖)) ^ 2 := by rw [hc]; ring
    have h3 : ENNReal.ofReal c *
        ∫⁻ z in disc, Φ z * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) ∂μ < ∞ := by
      have hswap : ∫⁻ z in disc, (∫⁻ w in disc, F w z) ∂μ =
          ∫⁻ w in disc, ∫⁻ z, F w z ∂(μ.restrict disc) :=
        (lintegral_lintegral_swap hFm.aemeasurable).symm
      calc ENNReal.ofReal c * ∫⁻ z in disc, Φ z * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) ∂μ
          = ∫⁻ z in disc, ENNReal.ofReal c *
              (Φ z * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2)) ∂μ :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ z in disc, (∫⁻ w in disc, F w z) ∂μ := setLIntegral_mono' measurableSet_ball h2
        _ = ∫⁻ w in disc, ∫⁻ z, F w z ∂(μ.restrict disc) := hswap
        _ ≤ ∫⁻ w in disc, μ (pseudoDisc w δ) ^ p := setLIntegral_mono' measurableSet_ball h1
        _ < ∞ := hfin
    exact ENNReal.lt_top_of_mul_ne_top_right h3.ne (ENNReal.ofReal_pos.2 hc0).ne'
  · intro h
    have hΩ : ∫⁻ x in disc, μ (ball x (ε * bdist disc x)) ^ (p - 1) *
        ENNReal.ofReal (bdist disc x ^ 2) ∂μ < ∞ := by
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_) h
      have hz1 := norm_lt_one_of_mem hz
      rw [bdist_disc hz]
      refine mul_le_mul' (ENNReal.rpow_le_rpow
        (measure_mono (ball_subset_pseudoDisc' hz hε1.le)) hp1) (ENNReal.ofReal_le_ofReal ?_)
      exact pow_le_pow_left₀ (by linarith) (by nlinarith [norm_nonneg z]) 2
    have hpot := (remark3_4 (E := ℂ) (by simp) isC2Domain_disc hμ hp ⟨hε0, hε1⟩).2 hΩ
    have hT := theorem3_1 (E := ℂ) (by simp) isC2Domain_disc hμ hp
    have e : (∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in disc, localPotential disc lam μ x ^ p < ∞) →
        ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
          IsWeakLaplacian disc u μ := (hT.out 2 1).1
    exact (theorem1_1 hp ⟨hε0, hε1⟩ hμ).1 (e ⟨ε, ⟨hε0, hε1⟩, hpot⟩)

/-! ## Lemma 1.3: a companion -/

/-- **Lemma 1.3, companion.** Under the hypotheses of `lemma1_3`, the same bound holds for the
integral of the absolute value, `‖∫ K(·, y) |f(y)| dμ(y)‖_p ≤ C ‖f‖_p`; in particular, for
`f ∈ L^p(μ)` the integral defining `Tf` converges absolutely a.e. -/
theorem lemma1_3_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : Measurable (Function.uncurry K)) (hK0 : ∀ x y, 0 ≤ K x y) {p q : ℝ}
    (hpq : p.HolderConjugate q) {C : ℝ} {h : X → ℝ} (hh : Measurable h) (hh0 : ∀ x, 0 < h x)
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (K x y * h y ^ q) ∂μ ≤ ENNReal.ofReal (C * h x ^ q))
    (h₂ : ∀ᵐ y ∂μ, ∫⁻ x, ENNReal.ofReal (K x y * h x ^ p) ∂μ ≤ ENNReal.ofReal (C * h y ^ p))
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) * ‖f y‖ₑ ∂μ) ^ p ∂μ ≤
      ENNReal.ofReal C ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have e : ∀ (r : ℝ) (x : X), ENNReal.ofReal (h x) ^ r = ENNReal.ofReal (h x ^ r) :=
    fun r x ↦ ENNReal.ofReal_rpow_of_pos (hh0 x)
  have hKm : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (K x y)) :=
    ENNReal.measurable_ofReal.comp hK
  refine ZB.lemma26 (μ := μ) (K := fun x y ↦ ENNReal.ofReal (K x y)) hKm hpq
    (C := ENNReal.ofReal C) (h := fun x ↦ ENNReal.ofReal (h x)) hh.ennreal_ofReal
    (fun x ↦ (ENNReal.ofReal_pos.2 (hh0 x)).ne') (fun _ ↦ ENNReal.ofReal_ne_top) ?_ ?_
    (f := fun x ↦ ‖f x‖ₑ) hf.eNorm
  · filter_upwards [h₁] with x hx
    simp_rw [e q, ← ENNReal.ofReal_mul (hK0 x _)]
    rwa [← ENNReal.ofReal_mul' (Real.rpow_nonneg (hh0 x).le _)]
  · filter_upwards [h₂] with y hy
    simp_rw [e p, ← ENNReal.ofReal_mul (hK0 _ y)]
    rwa [← ENNReal.ofReal_mul' (Real.rpow_nonneg (hh0 y).le _)]

end Tesi.Chapter1
