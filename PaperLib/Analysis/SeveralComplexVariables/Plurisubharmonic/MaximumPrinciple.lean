module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Topology.ConnectedComponents

/-!
# Plurisubharmonicity of Holomorphic Moduli and Maximum Principles

Proves plurisubharmonicity of `log ‖f‖` and `‖f‖ ^ p` (`0 < p`) for holomorphic `f : V → ℂ` on
open sets via Jensen's formula, establishes the strong and compact boundary maximum principles for
plurisubharmonic functions, and provides `[Nontrivial V]` positive and negative witnesses.

## Main declarations

* `Complex.continuousOn_log_ofReal_norm`, `Complex.isPlurisubharmonicOn_log_ofReal_norm`,
  `Complex.continuousOn_norm_rpow`, `Complex.isPlurisubharmonicOn_norm_rpow`: continuity and
  plurisubharmonicity of `log ‖f‖` and `‖f‖ ^ p` (`0 < p`) for holomorphic `f : V → ℂ` on open
  sets, proved via Jensen's formula on unit disc slices.
* `Complex.IsPlurisubharmonicOn.eq_of_le_of_isConnected`,
  `Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le`,
  `Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le_lt_top`: strong maximum principle on
  connected open sets and compact boundary maximum principle on nonempty compact subsets of
  nontrivial complex normed spaces.
* `Complex.exists_isPlurisubharmonicOn_and_not_isPlurisubharmonicOn`: `[Nontrivial V]` positive
  and negative plurisubharmonicity witnesses on nonempty open subsets.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Complex

private lemma circleMap_mem_disc_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z v : V) (θ : ℝ) :
    z + circleMap 0 1 θ • v ∈ (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 :=
  mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))

private lemma neZero_volume_restrict_two_pi :
    NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨fun h ↦ by
    have h0 := Measure.ext_iff.1 h (Ioc 0 (2 * Real.pi)) measurableSet_Ioc
    simp only [Measure.restrict_apply_self, Real.volume_Ioc, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h0
    linarith [Real.pi_pos]⟩

private lemma average_restrict_two_pi_eq_circleAverage (g : ℂ → ℝ) :
    (⨍ θ, g (circleMap 0 1 θ) ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_eq_intervalAverage, ← uIoc_of_le Real.two_pi_pos.le]

/-! ### Plurisubharmonicity of `log ‖f‖` and `‖f‖ ^ p` for holomorphic functions -/

section Holomorphic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma analyticOnNhd_closedBall_slice {U : Set V} (hU : IsOpen U) {f : V → ℂ}
    (hf : DifferentiableOn ℂ f U) {z v : V}
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) :
    AnalyticOnNhd ℂ (fun ζ : ℂ ↦ f (z + ζ • v)) (closedBall (0 : ℂ) 1) := by
  let h : ℂ → V := fun ζ ↦ z + ζ • v
  have hh_diff : Differentiable ℂ h := fun _ ↦
    (differentiableAt_const z).add (differentiableAt_id.smul_const v)
  intro ζ hζ
  exact ((hf.comp hh_diff.differentiableOn (mapsTo_preimage h U)).analyticOnNhd
    (hU.preimage hh_diff.continuous)) ζ (hD (mem_image_of_mem h hζ))

private lemma jensen_log_norm_le_and_ae_ne_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) (hg0 : g 0 ≠ 0) :
    Real.log ‖g 0‖ ≤ Real.circleAverage (fun ζ ↦ Real.log ‖g ζ‖) 0 1 ∧
      (∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), g (circleMap 0 1 θ) ≠ 0) := by
  have hg' : AnalyticOnNhd ℂ g (closedBall 0 |(1 : ℝ)|) := by simpa using hg
  have hj := hg'.circleAverage_log_norm (R := 1) hg0
  have hdiv_nonneg : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u : ℝ) *
      Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg' u) ?_
      by_cases hu0 : u = 0
      · subst hu0; simp
      · refine Real.log_nonneg ?_
        have hpos : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hu0))
        rw [one_mul, ← one_div, one_le_div hpos]
        simpa [dist_eq_norm'] using hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hne_top : ∀ u ∈ closedBall (0 : ℂ) 1, meromorphicOrderAt g u ≠ ⊤ := fun u hu ↦ by
    have h0_ne : meromorphicOrderAt g 0 ≠ ⊤ := by
      rw [(hg 0 (by simp)).meromorphicOrderAt_eq, (hg 0 (by simp)).analyticOrderAt_eq_zero.2 hg0]
      simp
    exact (hg.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨nonempty_closedBall.2 zero_le_one, (convex_closedBall 0 1).isPreconnected⟩).1
      ⟨⟨0, by simp⟩, h0_ne⟩ ⟨u, hu⟩
  have hcod : ∀ᶠ ζ in codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|), g ζ ≠ 0 :=
    codiscreteWithin_mono (by simpa using (sphere_subset_closedBall : sphere (0 : ℂ) 1 ⊆ _))
      (hg.meromorphicOn.codiscreteWithin_setOfPred_ne_zero hne_top)
  have hae : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), g (circleMap 0 1 θ) ≠ 0 :=
    ae_restrict_le_codiscreteWithin measurableSet_Ioc
      (codiscreteWithin_mono (subset_univ _) ((circleMap_preimage_codiscrete one_ne_zero) hcod))
  exact ⟨by linarith, hae⟩

/-- If `f : V → ℂ` is complex differentiable on `U`, then the extended logarithmic modulus
`z ↦ ENNReal.log (ENNReal.ofReal ‖f z‖)` (mapping `0` to `⊥`) is continuous on `U`. -/
theorem continuousOn_log_ofReal_norm {f : V → ℂ} {U : Set V} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fun z ↦ ENNReal.log (ENNReal.ofReal ‖f z‖)) U :=
  ENNReal.continuous_log.comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn hf.continuousOn.norm)

/-- **Plurisubharmonicity of `log ‖f‖`.** If `U ⊆ V` is open and `f : V → ℂ` is complex
differentiable on `U`, then `z ↦ ENNReal.log (ENNReal.ofReal ‖f z‖)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_log_ofReal_norm {f : V → ℂ} {U : Set V}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    IsPlurisubharmonicOn (fun z ↦ ENNReal.log (ENNReal.ofReal ‖f z‖)) U := by
  refine ⟨fun _ _ ↦ ENNReal.log_lt_top_iff.2 ENNReal.ofReal_lt_top,
    (continuousOn_log_ofReal_norm hf).upperSemicontinuousOn, fun z _ v hD M hM ↦ ?_⟩
  by_cases hfz : f z = 0
  · simp [hfz]
  · let g : ℂ → ℂ := fun ζ ↦ f (z + ζ • v)
    have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := analyticOnNhd_closedBall_slice hU hf hD
    have hg0 : g 0 ≠ 0 := by simpa [g] using hfz
    obtain ⟨hlog, hae⟩ := jensen_log_norm_le_and_ae_ne_zero hg hg0
    let μ := volume.restrict (Ioc 0 (2 * Real.pi))
    have hae_eq : (fun θ : ℝ ↦
        ((M : EReal) - ENNReal.log (ENNReal.ofReal ‖g (circleMap 0 1 θ)‖)).toENNReal) =ᵐ[μ]
        fun θ : ℝ ↦ ENNReal.ofReal (M - Real.log ‖g (circleMap 0 1 θ)‖) := by
      filter_upwards [hae] with θ hθ
      rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hθ), ← EReal.coe_sub,
        EReal.real_coe_toENNReal]
    have hae_nonneg : 0 ≤ᵐ[μ] fun θ : ℝ ↦ M - Real.log ‖g (circleMap 0 1 θ)‖ := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with θ hθ hθ_mem
      have hle : ENNReal.log (ENNReal.ofReal ‖g (circleMap 0 1 θ)‖) ≤ M := hM θ hθ_mem
      rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hθ), EReal.coe_le_coe_iff] at hle
      exact sub_nonneg.2 hle
    have hc_log : CircleIntegrable (fun ζ ↦ Real.log ‖g ζ‖) 0 1 :=
      (hg.mono (by simpa using sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm
    have hint : Integrable (fun θ : ℝ ↦ M - Real.log ‖g (circleMap 0 1 θ)‖) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1
        (intervalIntegrable_const.sub hc_log)
    have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - ENNReal.log (ENNReal.ofReal ‖f (z + circleMap 0 1 θ • v)‖)).toENNReal) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - Real.log ‖g (circleMap 0 1 θ)‖)) := by
      change (∫⁻ θ, ((M : EReal) - ENNReal.log (ENNReal.ofReal ‖g (circleMap 0 1 θ)‖)).toENNReal ∂μ)
        = _
      rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint hae_nonneg,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    dsimp only
    rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
      ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hfz), ← EReal.coe_sub, EReal.real_coe_toENNReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const hc_log,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [Real.circleAverage_def, smul_eq_mul] at hlog
    have hg0_eq : g 0 = f z := by simp [g]
    rw [hg0_eq] at hlog
    linarith

/-- If `f : V → ℂ` is complex differentiable on `U` and `0 < p`, then `z ↦ ‖f z‖ ^ p` is continuous
on `U`. -/
theorem continuousOn_norm_rpow {f : V → ℂ} {U : Set V} (hf : DifferentiableOn ℂ f U)
    {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun z ↦ ‖f z‖ ^ p) U :=
  hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le

/-- **Plurisubharmonicity of `‖f‖ ^ p`.** If `U ⊆ V` is open, `f : V → ℂ` is complex differentiable
on `U`, and `0 < p`, then `z ↦ ((‖f z‖ ^ p : ℝ) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_norm_rpow {f : V → ℂ} {U : Set V}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {p : ℝ} (hp : 0 < p) :
    IsPlurisubharmonicOn (fun z ↦ ((‖f z‖ ^ p : ℝ) : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff (continuousOn_norm_rpow hf hp)).2 fun z _ v hD ↦ ?_
  let g : ℂ → ℂ := fun ζ ↦ f (z + ζ • v)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := analyticOnNhd_closedBall_slice hU hf hD
  by_cases hg0 : g 0 = 0
  · have hfz : f z = 0 := by simpa [g] using hg0
    simp only [hfz, norm_zero, Real.zero_rpow hp.ne']
    exact Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
  · obtain ⟨hlog, hae⟩ := jensen_log_norm_le_and_ae_ne_zero hg hg0
    let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have : NeZero μ := neZero_volume_restrict_two_pi
    have hc : CircleIntegrable (fun ζ ↦ Real.log ‖g ζ‖) 0 1 :=
      (hg.mono (by simpa using sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm
    have hint_log : Integrable (fun θ ↦ p * Real.log ‖g (circleMap 0 1 θ)‖) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hc).const_mul p
    have hcont_rpow : Continuous fun θ ↦ ‖g (circleMap 0 1 θ)‖ ^ p :=
      (hg.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)).norm.rpow_const
        fun _ ↦ Or.inr hp.le
    have hae_exp : (Real.exp ∘ fun θ ↦ p * Real.log ‖g (circleMap 0 1 θ)‖) =ᵐ[μ]
        fun θ ↦ ‖g (circleMap 0 1 θ)‖ ^ p := by
      filter_upwards [hae] with θ hθ
      simp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (norm_pos_iff.2 hθ), mul_comm]
    have hconv := convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hint_log
      (((hcont_rpow.intervalIntegrable 0 (2 * Real.pi)).1).congr hae_exp.symm)
    have havg_exp : (⨍ θ, Real.exp (p * Real.log ‖g (circleMap 0 1 θ)‖) ∂μ) =
        Real.circleAverage (fun ζ ↦ ‖g ζ‖ ^ p) 0 1 := by
      change (⨍ θ, (Real.exp ∘ fun θ ↦ p * Real.log ‖g (circleMap 0 1 θ)‖) θ ∂μ) = _
      rw [average_congr hae_exp]
      exact average_restrict_two_pi_eq_circleAverage (fun ζ ↦ ‖g ζ‖ ^ p)
    have havg_log : (⨍ θ, p * Real.log ‖g (circleMap 0 1 θ)‖ ∂μ) =
        p * Real.circleAverage (fun ζ ↦ Real.log ‖g ζ‖) 0 1 := by
      rw [average_const_mul]
      exact congrArg (p * ·) (average_restrict_two_pi_eq_circleAverage (fun ζ ↦ Real.log ‖g ζ‖))
    rw [havg_log, havg_exp] at hconv
    have hg0_eq : g 0 = f z := by simp [g]
    calc
      ‖f z‖ ^ p = Real.exp (p * Real.log ‖g 0‖) := by
        rw [← hg0_eq, Real.rpow_def_of_pos (norm_pos_iff.2 hg0), mul_comm]
      _ ≤ Real.exp (p * Real.circleAverage (fun ζ ↦ Real.log ‖g ζ‖) 0 1) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog hp.le)
      _ ≤ Real.circleAverage (fun ζ ↦ ‖f (z + ζ • v)‖ ^ p) 0 1 := hconv

end Holomorphic

/-! ### Strong and compact boundary maximum principles -/

section MaximumPrinciples

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Strong maximum principle for plurisubharmonic functions.** Let `U ⊆ V` be a connected open
set and let `u : V → EReal` be plurisubharmonic on `U`. If `z₀ ∈ U` satisfies `u z ≤ u z₀` for all
`z ∈ U`, then `u z = u z₀` for all `z ∈ U`. -/
theorem IsPlurisubharmonicOn.eq_of_le_of_isConnected {u : V → EReal} {U : Set V}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hu : IsPlurisubharmonicOn u U)
    {z₀ : V} (hz₀ : z₀ ∈ U) (hmax : ∀ z ∈ U, u z ≤ u z₀) :
    ∀ z ∈ U, u z = u z₀ := by
  rcases eq_bot_or_bot_lt (u z₀) with hbot | hbot
  · exact fun z hz ↦ (le_bot_iff.1 ((hmax z hz).trans_eq hbot)).trans hbot.symm
  · lift u z₀ to ℝ using ⟨hu.ne_top hz₀, hbot.ne'⟩ with m hm
    let S : Set V := {z ∈ U | (m : EReal) ≤ u z}
    have hz₀S : z₀ ∈ S := ⟨hz₀, hm.le⟩
    have hS_open : IsOpen S := by
      refine isOpen_iff_mem_nhds.2 fun z ⟨hzU, hzm⟩ ↦ ?_
      have huz_eq : u z = m := le_antisymm (hmax z hzU) hzm
      obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU_open z hzU
      refine mem_of_superset (ball_mem_nhds z hR) fun w hw ↦ ⟨hball hw, ?_⟩
      by_contra! hlt
      obtain ⟨c, hwc, hcm⟩ := EReal.exists_rat_btwn_of_lt hlt
      have hcm_real : (c : ℝ) < m := EReal.coe_lt_coe_iff.1 (by exact_mod_cast hcm)
      let v : V := w - z
      have hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U := by
        rintro _ ⟨ζ, hζ, rfl⟩
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg v) (mem_closedBall_zero_iff.1 hζ)).trans_lt
          (by simpa [v, dist_eq_norm] using hw)
      have hw_circle : z + circleMap 0 1 (2 * Real.pi) • v = w := by
        simp [circleMap, exp_two_pi_mul_I, v]
      have hγ_usc : UpperSemicontinuousAt (fun θ : ℝ ↦ u (z + circleMap 0 1 θ • v))
          (2 * Real.pi) := fun y hy ↦ by
        have hu_w : ∀ᶠ x in 𝓝 w, u x < y := by
          have hw_within := hu.upperSemicontinuousOn w (hball hw) y (hw_circle ▸ hy)
          rwa [nhdsWithin_eq_nhds.2 (hU_open.mem_nhds (hball hw))] at hw_within
        have hcont_at : ContinuousAt (fun θ : ℝ ↦ z + circleMap 0 1 θ • v) (2 * Real.pi) :=
          (by fun_prop : Continuous fun θ : ℝ ↦ z + circleMap 0 1 θ • v).continuousAt
        exact hcont_at.tendsto.eventually (hw_circle.symm ▸ hu_w)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.1
        (hγ_usc _ (by exact_mod_cast (hw_circle ▸ hwc)))
      let δ' : ℝ := min (δ / 2) Real.pi
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) Real.pi_pos
      have hIoc_sub : Ioc (2 * Real.pi - δ') (2 * Real.pi) ⊆ Ioc (0 : ℝ) (2 * Real.pi) :=
        fun θ hθ ↦ ⟨by linarith [min_le_right (δ / 2) Real.pi, Real.pi_pos, hθ.1], hθ.2⟩
      have hdef := hu.deficit_lintegral_le hzU hD fun θ _ ↦
        hmax _ (hD (circleMap_mem_disc_image z v θ))
      rw [huz_eq, ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.toENNReal_zero] at hdef
      have hlower : ENNReal.ofReal (m - (c : ℝ)) * ENNReal.ofReal δ' ≤
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ((m : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal := by
        calc
          ENNReal.ofReal (m - (c : ℝ)) * ENNReal.ofReal δ'
            = ∫⁻ _ in Ioc (2 * Real.pi - δ') (2 * Real.pi), ENNReal.ofReal (m - (c : ℝ)) := by
              rw [setLIntegral_const, Real.volume_Ioc]; ring_nf
          _ ≤ ∫⁻ θ in Ioc (2 * Real.pi - δ') (2 * Real.pi),
              ((m : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal := by
              refine setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ ?_
              have hdist : dist θ (2 * Real.pi) < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hθ.2)]
                linarith [min_le_left (δ / 2) Real.pi, hθ.1, hδ_pos]
              rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
              exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hδ_lt hdist).le)
          _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ((m : EReal) - u (z + circleMap 0 1 θ • v)).toENNReal :=
              lintegral_mono_set hIoc_sub
      have hpos : 0 < (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (ENNReal.ofReal (m - (c : ℝ)) * ENNReal.ofReal δ') :=
        ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
          (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hcm_real)).ne'
            (ENNReal.ofReal_pos.2 hδ'_pos).ne').ne'
      exact (hpos.trans_le ((mul_le_mul_of_nonneg_left hlower zero_le).trans hdef)).false
    have hU_compl_open : IsOpen (U \ S) := by
      obtain ⟨V', hV'_open, hV'_eq⟩ :=
        upperSemicontinuousOn_iff_preimage_Iio.1 hu.upperSemicontinuousOn (m : EReal)
      have heq : U \ S = U ∩ V' := by
        rw [← hV'_eq]; ext x; simp [S, not_le]
      exact heq ▸ hU_open.inter hV'_open
    have hunion : U ⊆ S ∪ (U \ S) := fun x hx ↦ by
      classical
      exact if hxS : x ∈ S then Or.inl hxS else Or.inr ⟨hx, hxS⟩
    rcases hU_conn.isPreconnected.subset_or_subset hS_open hU_compl_open
      disjoint_sdiff_self_right hunion with hsub | hsub
    · exact fun z hz ↦ le_antisymm (hmax z hz) (hsub hz).2
    · exact absurd hz₀S (hsub hz₀).2

/-- **Compact boundary maximum principle for plurisubharmonic functions.** On a nontrivial complex
normed space `V`, if `K ⊆ V` is nonempty and compact and `u : V → EReal` is upper semicontinuous
within `K` and plurisubharmonic on `interior K`, then `u` attains its maximum on `K` at a point of
`frontier K`. -/
theorem IsPlurisubharmonicOn.exists_mem_frontier_forall_le [Nontrivial V] {u : V → EReal}
    {K : Set V} (hK : IsCompact K) (hne : K.Nonempty) (hu_usc : UpperSemicontinuousOn u K)
    (hu : IsPlurisubharmonicOn u (interior K)) :
    ∃ z₀ ∈ frontier K, ∀ z ∈ K, u z ≤ u z₀ := by
  obtain ⟨x₀, hx₀K, hxmax⟩ := hu_usc.exists_isMaxOn hne hK
  by_cases hx₀_int : x₀ ∈ interior K
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let S : Set ℂ := {ζ : ℂ | x₀ + ζ • v ∈ K}
    let O : Set ℂ := {ζ : ℂ | x₀ + ζ • v ∈ interior K}
    have haff_cont : Continuous fun ζ : ℂ ↦ x₀ + ζ • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hS_closed : IsClosed S := hK.isClosed.preimage haff_cont
    obtain ⟨R, hR⟩ := hK.isBounded.exists_pos_norm_le
    have hS_sub : S ⊆ closedBall (0 : ℂ) ((R + ‖x₀‖) / ‖v‖) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff, le_div_iff₀ (norm_pos_iff.2 hv), ← norm_smul,
        show ‖ζ • v‖ = ‖(x₀ + ζ • v) - x₀‖ by rw [add_sub_cancel_left]]
      exact (norm_sub_le _ _).trans (add_le_add (hR.2 _ hζ) le_rfl)
    have hS_comp : IsCompact S := (isCompact_closedBall 0 _).of_isClosed_subset hS_closed hS_sub
    have hO_open : IsOpen O := isOpen_interior.preimage haff_cont
    have h0O : (0 : ℂ) ∈ O := by simpa [O] using hx₀_int
    have hOS : O ⊆ S := fun _ hζ ↦ interior_subset (s := K) hζ
    let C : Set ℂ := connectedComponentIn O 0
    have hC_open : IsOpen C := hO_open.connectedComponentIn
    have h0C : (0 : ℂ) ∈ C := mem_connectedComponentIn h0O
    have hC_conn : IsConnected C := ⟨⟨0, h0C⟩, isPreconnected_connectedComponentIn⟩
    have hCO : C ⊆ O := connectedComponentIn_subset O 0
    have hCS : C ⊆ S := hCO.trans hOS
    have : PathConnectedSpace ℂ := IsTopologicalAddGroup.pathConnectedSpace
    have hC_ne_univ : C ≠ univ := fun huniv ↦
      noncompact_univ ℂ (hS_comp.of_isClosed_subset isClosed_univ (huniv ▸ hCS))
    obtain ⟨ζ_star, hζ_fr⟩ := nonempty_frontier_iff.2 ⟨⟨0, h0C⟩, hC_ne_univ⟩
    have hζ_notO : ζ_star ∉ O :=
      TauCeti.frontier_connectedComponentIn_subset_compl hO_open 0 hζ_fr
    rw [hC_open.frontier_eq] at hζ_fr
    have hζS : ζ_star ∈ S := hS_closed.closure_subset_iff.2 hCS hζ_fr.1
    let z₀ : V := x₀ + ζ_star • v
    have hz₀_fr : z₀ ∈ frontier K := by
      rw [hK.isClosed.frontier_eq]; exact ⟨hζS, hζ_notO⟩
    let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hpsh_O : IsPlurisubharmonicOn (fun ζ : ℂ ↦ u (x₀ + ζ • v)) O := by
      have hpull := hu.comp_continuousLinearMap_add_const L x₀
      have hfn : (fun w : ℂ ↦ u (L w + x₀)) = fun ζ : ℂ ↦ u (x₀ + ζ • v) := by
        funext ζ; simp [L, add_comm x₀]
      have hset : {w : ℂ | L w + x₀ ∈ interior K} = O := by
        ext ζ; simp [L, O, add_comm x₀]
      rwa [hfn, hset] at hpull
    have hpsh_C : IsPlurisubharmonicOn (fun ζ : ℂ ↦ u (x₀ + ζ • v)) C := hpsh_O.mono hCO
    have hconst_C : ∀ ζ ∈ C, u (x₀ + ζ • v) = u x₀ := by
      have hmax_C : ∀ ζ ∈ C, u (x₀ + ζ • v) ≤ u (x₀ + (0 : ℂ) • v) := fun ζ hζ ↦ by
        simpa using isMaxOn_iff.1 hxmax _ (hCS hζ)
      exact fun ζ hζ ↦ by simpa using hpsh_C.eq_of_le_of_isConnected hC_open hC_conn h0C hmax_C ζ hζ
    have hle_z₀ : u x₀ ≤ u z₀ := by
      by_contra! hlt
      have husc_z₀ : ∀ᶠ y in 𝓝[K] z₀, u y < u x₀ := hu_usc z₀ hζS (u x₀) hlt
      have hmap : Tendsto (fun ζ : ℂ ↦ x₀ + ζ • v) (𝓝[C] ζ_star) (𝓝[K] z₀) :=
        (haff_cont.tendsto ζ_star).inf (tendsto_principal_principal.2 fun ζ hζ ↦ hCS hζ)
      have : (𝓝[C] ζ_star).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_fr.1
      obtain ⟨ζ, hζ_lt, hζC⟩ := ((hmap.eventually husc_z₀).and self_mem_nhdsWithin).exists
      exact (hζ_lt.ne (hconst_C ζ hζC)).elim
    exact ⟨z₀, hz₀_fr, fun z hz ↦ (isMaxOn_iff.1 hxmax z hz).trans hle_z₀⟩
  · refine ⟨x₀, ?_, fun z hz ↦ isMaxOn_iff.1 hxmax z hz⟩
    rw [hK.isClosed.frontier_eq]; exact ⟨hx₀K, hx₀_int⟩

/-- **Compact boundary maximum principle with finite-above maximum.** Under the hypotheses of
`Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le`, if `u z < ⊤` for all `z ∈ K`, then the
frontier maximizer `z₀ ∈ frontier K` also satisfies `u z₀ < ⊤`. -/
theorem IsPlurisubharmonicOn.exists_mem_frontier_forall_le_lt_top [Nontrivial V] {u : V → EReal}
    {K : Set V} (hK : IsCompact K) (hne : K.Nonempty) (hu_usc : UpperSemicontinuousOn u K)
    (hu_top : ∀ z ∈ K, u z < ⊤) (hu : IsPlurisubharmonicOn u (interior K)) :
    ∃ z₀ ∈ frontier K, u z₀ < ⊤ ∧ ∀ z ∈ K, u z ≤ u z₀ := by
  obtain ⟨z₀, hz₀_fr, hz₀_max⟩ := hu.exists_mem_frontier_forall_le hK hne hu_usc
  exact ⟨z₀, hz₀_fr, hu_top z₀ (hK.isClosed.frontier_subset hz₀_fr), hz₀_max⟩

end MaximumPrinciples

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- On any nontrivial complex normed space `V` and nonempty open set `U ⊆ V`, there exist both
nonconstant plurisubharmonic functions (such as `z ↦ ‖ℓ z‖ ^ 2` for a nonzero `ℓ : V →L[ℂ] ℂ`) and
smooth non-plurisubharmonic functions (such as `z ↦ -‖ℓ (z - z₀)‖ ^ 2` around `z₀ ∈ U`). -/
theorem exists_isPlurisubharmonicOn_and_not_isPlurisubharmonicOn [Nontrivial V]
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    (∃ u : V → EReal, (∃ z₁ z₂, u z₁ ≠ u z₂) ∧ IsPlurisubharmonicOn u U) ∧
      (∃ w : V → EReal, ¬ IsPlurisubharmonicOn w U) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, _, hℓv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.2 hv)
  refine ⟨⟨fun z ↦ ((‖ℓ z‖ ^ (2 : ℝ) : ℝ) : EReal), ?_,
      isPlurisubharmonicOn_norm_rpow hU ℓ.differentiableOn two_pos⟩, ?_⟩
  · refine ⟨0, v, fun heq ↦ ?_⟩
    have h0 : (0 : ℝ) = ‖ℓ v‖ ^ (2 : ℝ) := EReal.coe_eq_coe_iff.1 (by simpa using heq)
    have hpos : 0 < ‖ℓ v‖ ^ (2 : ℝ) := by
      rw [hℓv, RCLike.norm_of_nonneg (norm_nonneg v)]
      exact Real.rpow_pos_of_pos (norm_pos_iff.2 hv) 2
    linarith
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
    let φ : V → ℝ := fun z ↦ -‖ℓ (z - z₀)‖ ^ 2
    refine ⟨fun z ↦ (φ z : EReal), fun hpsh ↦ ?_⟩
    have hφ_cont : ContinuousOn φ U :=
      ((continuous_norm.comp (ℓ.continuous.comp (continuous_id.sub continuous_const))).pow
        2).neg.continuousOn
    let r : ℝ := R / (2 * ‖v‖)
    have hr_pos : 0 < r := div_pos hR (mul_pos two_pos (norm_pos_iff.2 hv))
    have hD : (fun ζ : ℂ ↦ z₀ + ζ • (r • v)) '' closedBall (0 : ℂ) 1 ⊆ U := by
      rintro _ ⟨ζ, hζ, rfl⟩
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg hr_pos.le]
      have h1 : r * ‖v‖ = R / 2 := by
        dsimp [r]; field_simp [(norm_pos_iff.2 hv).ne']
      rw [h1]
      exact (mul_le_of_le_one_left (half_pos hR).le (mem_closedBall_zero_iff.1 hζ)).trans_lt
        (half_lt_self hR)
    have hle := hpsh.le_circleAverage hφ_cont hz₀ hD
    have hφ0 : φ z₀ = 0 := by simp [φ]
    have hsph : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
        φ (z₀ + ζ • (r • v)) = -(r ^ 2 * ‖v‖ ^ 2) := by
      intro ζ hζ
      have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
      dsimp [φ]
      rw [add_sub_cancel_left, map_smul, ← Complex.coe_smul, map_smul, hℓv, smul_eq_mul,
        smul_eq_mul, norm_mul, hζ1, one_mul, norm_mul, Complex.norm_of_nonneg hr_pos.le,
        RCLike.norm_of_nonneg (norm_nonneg v), mul_pow]
    rw [hφ0, Real.circleAverage_const_on_circle hsph] at hle
    linarith [mul_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos (norm_pos_iff.2 hv))]

end Witnesses

end Complex
