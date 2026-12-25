/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BeurlingDensity.BergmanAndDbar.TheoremABSharedAux
import BeurlingDensity.BergmanAndDbar.TheoremBAux
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# Diagonal lower bound for the Bergman kernel and uniform peak functions
(`BeurlingDensity.BergmanAndDbar.TheoremBDiagAux`)

Proves `bergmanKernel_diag_lower_aux` (a lower bound `c e^{2φ(z)} ≤ Re K(z, z)`) by constructing
an explicit peak function in the Fock space (a cut-off exponential corrected by Hörmander's
`L²` estimate with a singular weight), and deduces `exists_uniform_peak_aux`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### The cut-off exponential and its `∂̄` -/

/-- Smooth cut-off peaks `f₀ = χ e^{c₀ + h}`, with `χ = 1` on `B̄(z, 1/2)` and supported in
`B̄(z, 1)`, together with pointwise bounds on `f₀` and `∂̄f₀` (with a constant `B` independent of
`z`, `c₀` and `h`). -/
lemma exists_cutoff_peak : ∃ B : ℝ, ∀ (z c₀ : ℂ) (h : ℂ → ℂ),
    DifferentiableOn ℂ h (ball z 2) → ∃ f₀ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f₀ ∧
      (∀ w ∈ closedBall z (1 / 2), f₀ w = Complex.exp (c₀ + h w)) ∧
      (∀ w, ‖f₀ w‖ ≤ ‖Complex.exp (c₀ + h w)‖) ∧ (∀ w ∉ ball z 1, f₀ w = 0) ∧
      (∀ w ∈ ball z (1 / 2), dbar f₀ w = 0) ∧ (∀ w ∉ closedBall z 1, dbar f₀ w = 0) ∧
      (∀ w ∈ closedBall z 1, ‖dbar f₀ w‖ ≤ B * ‖Complex.exp (c₀ + h w)‖) ∧
      ∀ w ∈ ball z (1 / 2), DifferentiableAt ℂ f₀ w := by
  let χ₀ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ₀_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ (χ₀ u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ₀.contDiff
  have hdχ₀_cont : Continuous (dbar (fun u ↦ (χ₀ u : ℂ))) := by
    rw [show dbar (fun u ↦ (χ₀ u : ℂ)) = BOC.dbar (fun u ↦ (χ₀ u : ℂ)) from rfl]
    exact (BOC.contDiff_dbar (hχ₀_cd.of_le (by norm_num))).continuous
  obtain ⟨B_dχ, hB_dχ⟩ := hdχ₀_cont.bounded_above_of_compact_support
    (BOC.hasCompactSupport_dbar (χ₀.hasCompactSupport.comp_left Complex.ofReal_zero))
  refine ⟨max B_dχ 0, fun z c₀ h hh ↦ ?_⟩
  obtain ⟨χ, hχ_cd, hχ_ts, hχ_one, hχ_norm, hχ_zero, hdχ_ball, hdχ_out, hdχ_B⟩ :=
    exists_cutoff_of_bump χ₀ (r := 1 / 2) (R := 1) rfl rfl z
      (B := max B_dχ 0) fun u ↦ (hB_dχ u).trans (le_max_left _ _)
  obtain ⟨hf_cd, -, hf_dbar⟩ := cutoff_mul_cexp_props (c := z) (r := 1) (R := 2)
    (h := fun w ↦ c₀ + h w) (by norm_num) hχ_cd hχ_ts (hh.const_add _)
  refine ⟨fun w ↦ χ w * Complex.exp (c₀ + h w), hf_cd,
    fun w hw ↦ by simp [hχ_one w hw], fun w ↦ ?_, fun w hw ↦ by simp [hχ_zero w hw],
    fun w hw ↦ ?_, fun w hw ↦ ?_, fun w _ ↦ ?_, fun w hw ↦ ?_⟩
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ_norm w)
  · rw [hf_dbar w, hdχ_ball w hw, zero_mul]
  · rw [hf_dbar w, hdχ_out w hw, zero_mul]
  · rw [hf_dbar w, norm_mul]; exact mul_le_mul_of_nonneg_right (hdχ_B w) (norm_nonneg _)
  · have hev : (fun u ↦ χ u * Complex.exp (c₀ + h u)) =ᶠ[𝓝 w] fun u ↦ Complex.exp (c₀ + h u) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      simp [hχ_one u (ball_subset_closedBall hu)]
    exact (((hh.differentiableAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by norm_num) hw))).const_add _).cexp).congr_of_eventuallyEq hev

/-! ### The singular weight `ψt = 2ψ + w(· - z)` -/

/-- The weight `2ψ + w_{a,b}(· - z)` is smooth off `z` and has Laplacian at least `m`, where
`a = 1/m`. -/
lemma singularWeight_props {m b : ℝ} (hm : 0 < m) (hab : 1 / m < b) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_lap : ∀ w, m ≤ paperLap ψ w) (z : ℂ) :
    ContDiffOn ℝ 2 (fun w ↦ 2 * ψ w + BOC.wFun (1 / m) b (w - z)) ({z}ᶜ : Set ℂ) ∧
      ∀ w ∈ ({z}ᶜ : Set ℂ), m ≤ BOC.lap (fun w ↦ 2 * ψ w + BOC.wFun (1 / m) b (w - z)) w := by
  have ha : 0 < 1 / m := by positivity
  refine ⟨(contDiff_const.mul hψ).contDiffOn.add
    (((BOC.contDiffOn_wFun ha hab).of_le (by norm_num)).comp
      (contDiff_id.sub contDiff_const).contDiffOn fun w hw ↦ sub_ne_zero.mpr hw), fun w hw ↦ ?_⟩
  have hne : w - z ≠ 0 := sub_ne_zero.mpr hw
  have h1 : ContDiffAt ℝ 2 (fun u ↦ 2 * ψ u) w := (contDiff_const.mul hψ).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun u ↦ BOC.wFun (1 / m) b (u - z)) w :=
    (((BOC.contDiffOn_wFun ha hab).of_le (by norm_num)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hne)).comp w (contDiffAt_id.sub contDiffAt_const)
  rw [BOC.lap_add h1 h2, BOC.lap_const_mul 2 hψ.contDiffAt, BOC.lap_comp_sub,
    BOC.lap_wFun ha hab hne, ← paperLap_eq_boc_lap]
  have hkl : Real.pi * BOC.kernel (1 / m) b (w - z) ≤ m := calc
    Real.pi * BOC.kernel (1 / m) b (w - z) ≤ Real.pi * (Real.pi * (1 / m))⁻¹ :=
      mul_le_mul_of_nonneg_left (BOC.kernel_le ha hab (w - z)) Real.pi_pos.le
    _ = m := by field_simp
  linarith [hψ_lap w]

/-! ### `L²` estimates for the data and the corrected solution -/

/-- The weighted `L²` norm of `∂̄f₀` against the singular weight. -/
lemma lintegral_cutoff_dbar_le {m M B Cw : ℝ} {ψ : ℂ → ℝ} {g h : ℂ → ℂ} {z : ℂ} {a b : ℝ}
    (hm : 0 < m) (hCw : ∀ w, w ∉ ball z (1 / 2) → -Cw ≤ BOC.wFun a b (w - z))
    (hg0 : ∀ w ∈ ball z (1 / 2), g w = 0) (hg1 : ∀ w ∉ closedBall z 1, g w = 0)
    (hgb : ∀ w ∈ closedBall z 1, ‖g w‖ ≤ B * Real.exp (ψ z + (h w).re))
    (hhv : ∀ w ∈ ball z 2, |ψ w - ψ z - (h w).re| ≤ 96 * M) :
    ∫⁻ w in ({z}ᶜ : Set ℂ),
        ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z))) / m) ≤
      ENNReal.ofReal (Real.pi * B ^ 2 * Real.exp (max Cw 0 + 192 * M) / m) := by
  calc ∫⁻ w in ({z}ᶜ : Set ℂ),
          ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z))) / m)
      ≤ ∫⁻ _ in closedBall z 1,
          ENNReal.ofReal (B ^ 2 * Real.exp (max Cw 0 + 192 * M) / m) := by
        rw [← lintegral_indicator isOpen_compl_singleton.measurableSet,
          ← lintegral_indicator measurableSet_closedBall]
        refine lintegral_mono fun w ↦ ?_
        by_cases hwΩ : w ∈ ({z}ᶜ : Set ℂ)
        · by_cases hwann : w ∈ closedBall z 1 \ ball z (1 / 2)
          · rw [indicator_of_mem hwΩ, indicator_of_mem hwann.1]
            refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hm.le)
            have hw2 : w ∈ ball z 2 := closedBall_subset_ball (by norm_num) hwann.1
            have hwf' : -BOC.wFun a b (w - z) ≤ max Cw 0 := by
              linarith [hCw w hwann.2, le_max_left Cw 0]
            have hval := (abs_le.mp (hhv w hw2)).1
            have hexp_le : Real.exp (2 * ψ z + 2 * (h w).re) *
                Real.exp (-(2 * ψ w + BOC.wFun a b (w - z))) ≤ Real.exp (max Cw 0 + 192 * M) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            have hgsq : ‖g w‖ ^ 2 ≤ B ^ 2 * Real.exp (2 * ψ z + 2 * (h w).re) := by
              have := pow_le_pow_left₀ (norm_nonneg _) (hgb w hwann.1) 2
              rwa [mul_pow, show Real.exp (ψ z + (h w).re) ^ 2 =
                Real.exp (2 * ψ z + 2 * (h w).re) by rw [sq, ← Real.exp_add]; congr 1; ring]
                at this
            calc ‖g w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))
                ≤ B ^ 2 * (Real.exp (2 * ψ z + 2 * (h w).re) *
                    Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) := by
                  rw [← mul_assoc]; gcongr
              _ ≤ B ^ 2 * Real.exp (max Cw 0 + 192 * M) := by gcongr
          · rw [indicator_of_mem hwΩ]
            by_cases h1 : w ∈ closedBall z 1
            · simp [hg0 w (by_contra fun hn ↦ hwann ⟨h1, hn⟩)]
            · simp [hg1 w h1]
        · rw [indicator_of_notMem hwΩ]; exact bot_le
    _ = ENNReal.ofReal (Real.pi * B ^ 2 * Real.exp (max Cw 0 + 192 * M) / m) := by
        rw [setLIntegral_const, Complex.volume_closedBall]
        simp only [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal,
          NNReal.coe_real_pi]
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- A holomorphic function on a punctured ball with finite weighted `L²` norm against the
singular weight has `∫ |V|²/|w - z|² < ∞`. -/
lemma lintegral_div_normSq_lt_top {ψ : ℂ → ℝ} (hψ : Continuous ψ) {z : ℂ} {a b Cs R : ℝ}
    {v V : ℂ → ℂ} (hCs : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), |BOC.sFun a b t| ≤ Cs)
    (hVae : ∀ᵐ w ∂(volume.restrict (ball z (1 / 2) \ {z})), v w = V w)
    (hv : ∫⁻ w in ball z (1 / 2) \ {z},
      ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) ≤
        ENNReal.ofReal R) :
    ∫⁻ w in ball z (1 / 2), ENNReal.ofReal (‖V w‖ ^ 2 / ‖w - z‖ ^ 2) < ∞ := by
  set Ω₀ : Set ℂ := ball z (1 / 2) \ {z}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨B_ψ, hB_ψ⟩ := (isCompact_closedBall z (1 / 2)).exists_bound_of_continuousOn
    hψ.continuousOn
  have hB_ψ' : ∀ w ∈ Ω₀, ψ w ≤ B_ψ := fun w hw ↦
    (le_abs_self _).trans (hB_ψ w (ball_subset_closedBall hw.1))
  have hset_ae : (ball z (1 / 2) : Set ℂ) =ᵐ[volume] Ω₀ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun w hw ↦ by_contra fun hne ↦ hw.2 ⟨hw.1, hne⟩)
      (measure_singleton z), by rw [sdiff_eq_empty.mpr sdiff_subset, measure_empty]⟩
  rw [setLIntegral_congr hset_ae]
  have hpt_V : ∀ w ∈ Ω₀, ENNReal.ofReal (‖V w‖ ^ 2 / ‖w - z‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (2 * B_ψ + Cs)) *
        ENNReal.ofReal (‖V w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) := fun w hw ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw_norm : ‖w - z‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hw.1
    have hw_sq : ‖w - z‖ ^ 2 ≤ 1 / 4 := calc
      ‖w - z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm.le 2
      _ = 1 / 4 := by norm_num
    have hcs_le := (abs_le.mp (hCs _ ⟨sq_nonneg _, hw_sq⟩)).2
    have hne : w - z ≠ 0 := sub_ne_zero.mpr hw.2
    have hexp : (‖w - z‖ ^ 2)⁻¹ ≤ Real.exp (2 * B_ψ + Cs) *
        Real.exp (-(2 * ψ w + BOC.wFun a b (w - z))) := calc
      (‖w - z‖ ^ 2)⁻¹ = Real.exp (-Real.log (‖w - z‖ ^ 2)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ ≤ Real.exp (2 * B_ψ + Cs - (2 * ψ w + BOC.wFun a b (w - z))) := by
            refine Real.exp_le_exp.mpr ?_
            have hbw' := hB_ψ' w hw
            simp only [show BOC.wFun a b (w - z) =
              Real.log (‖w - z‖ ^ 2) + BOC.sFun a b (‖w - z‖ ^ 2) from rfl]; linarith
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]
    calc ‖V w‖ ^ 2 / ‖w - z‖ ^ 2 = ‖V w‖ ^ 2 * (‖w - z‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖V w‖ ^ 2 * (Real.exp (2 * B_ψ + Cs) *
            Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) := by gcongr
      _ = _ := by ring
  have hV_congr : ∫⁻ w in Ω₀, ENNReal.ofReal (‖V w‖ ^ 2 *
        Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) =
      ∫⁻ w in Ω₀, ENNReal.ofReal (‖v w‖ ^ 2 *
        Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) := by
    refine lintegral_congr_ae ?_; filter_upwards [hVae] with w hw; rw [hw]
  calc ∫⁻ w in Ω₀, ENNReal.ofReal (‖V w‖ ^ 2 / ‖w - z‖ ^ 2)
      ≤ ∫⁻ w in Ω₀, ENNReal.ofReal (Real.exp (2 * B_ψ + Cs)) *
          ENNReal.ofReal (‖V w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) :=
        setLIntegral_mono' hΩ₀_open.measurableSet hpt_V
    _ = ENNReal.ofReal (Real.exp (2 * B_ψ + Cs)) * ∫⁻ w in Ω₀,
          ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hV_congr]
    _ ≤ ENNReal.ofReal (Real.exp (2 * B_ψ + Cs)) * ENNReal.ofReal R := by gcongr
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Removing the singularity: `F₀` holomorphic off `z` and equal to `f₀ - V` near `z`
(with `f₀`, `V` holomorphic at `z`) extends by `f₀ z - V z` to an entire function. -/
lemma differentiable_update_of_eq_sub {z c : ℂ} {F₀ f₀ V : ℂ → ℂ}
    (hF₀ : DifferentiableOn ℂ F₀ ({z}ᶜ : Set ℂ)) (hf₀ : DifferentiableAt ℂ f₀ z)
    (hV : DifferentiableOn ℂ V (ball z (1 / 2)))
    (hnear : ∀ w ∈ ball z (1 / 2) \ {z}, F₀ w = f₀ w - V w) (hz : f₀ z - V z = c) :
    Differentiable ℂ (Function.update F₀ z c) := fun w ↦ by
  by_cases hwz : w = z
  · subst hwz
    have hev : Function.update F₀ w c =ᶠ[𝓝 w] fun u ↦ f₀ u - V u := by
      filter_upwards [ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      by_cases huz : u = w
      · subst huz; simp [hz]
      · simp [Function.update_of_ne huz, hnear u ⟨hu, huz⟩]
    exact (hf₀.sub (hV.differentiableAt (ball_mem_nhds w (by norm_num)))).congr_of_eventuallyEq hev
  · have hwΩ : w ∈ ({z}ᶜ : Set ℂ) := hwz
    have hev : Function.update F₀ z c =ᶠ[𝓝 w] F₀ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hwΩ] with u hu
      exact Function.update_of_ne hu _ _
    exact (hF₀.differentiableAt
      (isOpen_compl_singleton.mem_nhds hwΩ)).congr_of_eventuallyEq hev

/-- `L²` norm of the cut-off peak. -/
lemma eLpNorm_cutoff_peak_le {ψ : ℂ → ℝ} {z : ℂ} {M : ℝ} {f₀ h : ℂ → ℂ} (hψ : Continuous ψ)
    (hf₀ : Continuous f₀) (hn : ∀ w, ‖f₀ w‖ ≤ ‖Complex.exp ((ψ z : ℂ) + h w)‖)
    (hs : ∀ w ∉ ball z 1, f₀ w = 0) (hhv : ∀ w ∈ ball z 2, |ψ w - ψ z - (h w).re| ≤ 96 * M) :
    eLpNorm (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * Real.exp (192 * M))) := by
  refine eLpNorm_mul_exp_two_le_ofReal_sqrt hψ hf₀.aestronglyMeasurable (by positivity) ?_
  refine (lintegral_sq_mul_exp_le_of_ball (c := z) (r := 1) (D := Real.exp (192 * M))
    zero_le_one hs fun w hw ↦ ?_).trans_eq (by rw [one_pow, mul_one])
  have hval := (abs_le.mp (hhv w (ball_subset_ball (by norm_num) hw))).1
  have hfn : ‖f₀ w‖ ^ 2 ≤ Real.exp (2 * ψ z + 2 * (h w).re) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hn w) 2
    rwa [Complex.norm_exp, add_re, ofReal_re, show Real.exp (ψ z + (h w).re) ^ 2 =
      Real.exp (2 * ψ z + 2 * (h w).re) by rw [sq, ← Real.exp_add]; congr 1; ring] at this
  calc ‖f₀ w‖ ^ 2 * Real.exp (-2 * ψ w)
      ≤ Real.exp (2 * ψ z + 2 * (h w).re) * Real.exp (-2 * ψ w) := by gcongr
    _ ≤ Real.exp (192 * M) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- The Fock norm of a function equal a.e. to `f₀ - v` is at most the sum of the norms. -/
lemma fockNorm_two_le_of_ae_eq_sub {ψ : ℂ → ℝ} {F f₀ v : ℂ → ℂ} {X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y)
    (hae : (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) =ᵐ[volume]
      fun w ↦ (f₀ w - v w) * (Real.exp (-ψ w) : ℂ))
    (hf₀ : eLpNorm (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) 2 volume ≤ ENNReal.ofReal X)
    (hv : eLpNorm (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) 2 volume ≤ ENNReal.ofReal Y) :
    fockNorm ψ 2 F ≤ ENNReal.ofReal (X + Y) := by
  simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  rw [eLpNorm_congr_ae hae, show (fun w ↦ (f₀ w - v w) * (Real.exp (-ψ w) : ℂ)) =
    (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) - (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) by
      ext w; simp [sub_mul]]
  calc eLpNorm ((fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) -
          (fun w ↦ v w * (Real.exp (-ψ w) : ℂ))) 2 volume
      ≤ eLpNorm (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) 2 volume +
          eLpNorm (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) 2 volume := eLpNorm_sub_le one_le_two
    _ ≤ ENNReal.ofReal X + ENNReal.ofReal Y := add_le_add hf₀ hv
    _ = ENNReal.ofReal (X + Y) := (ENNReal.ofReal_add hX hY).symm

/-- Comparing the Fock norms for `φ` and for the smoother `ψ` (with `0 ≤ ψ - φ ≤ M`) after
multiplication by the constant `e^{φ(z) - ψ(z)} ≤ 1`. -/
lemma fockNorm_two_scale_le {φ ψ : ℂ → ℝ} {M : ℝ} {F : ℂ → ℂ} (z : ℂ)
    (hφ : Measurable φ) (hψ : Measurable ψ) (hψ_sub : ∀ w, 0 ≤ ψ w - φ w ∧ ψ w - φ w ≤ M) :
    fockNorm φ 2 (fun w ↦ (Real.exp (φ z - ψ z) : ℂ) * F w) ≤
      ENNReal.ofReal (Real.exp M) * fockNorm ψ 2 F := by
  have h1 := fockNorm_le_of_abs_sub_le hφ hψ
    (fun w ↦ by rw [abs_sub_comm, abs_of_nonneg (hψ_sub w).1]; exact (hψ_sub w).2) 2
    (fun w ↦ (Real.exp (φ z - ψ z) : ℂ) * F w)
  have h2 : fockNorm ψ 2 (fun w ↦ (Real.exp (φ z - ψ z) : ℂ) * F w) ≤ fockNorm ψ 2 F := by
    have hexp_le1 : ‖(Real.exp (φ z - ψ z) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [(hψ_sub z).1]
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
    rw [show (fun w ↦ (Real.exp (φ z - ψ z) : ℂ) * F w * (Real.exp (-ψ w) : ℂ)) =
        (Real.exp (φ z - ψ z) : ℂ) • (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) by
          ext w; simp [mul_assoc],
      eLpNorm_const_smul]
    calc ‖(Real.exp (φ z - ψ z) : ℂ)‖ₑ * eLpNorm (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) 2 volume
        ≤ 1 * eLpNorm (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) 2 volume := by
          gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hexp_le1
      _ = _ := one_mul _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)

/-- The entire correction of the peak: if `v` solves `∂̄ v = ∂̄ f₀` off `z` with finite weighted
`L²` norm against the singular weight, then `f₀ - v` extends to an entire function `F`
(with `F z = f₀ z`) agreeing a.e. with `f₀ - v`. -/
lemma exists_entire_peak_correction {ψ : ℂ → ℝ} (hψ : Continuous ψ) {z : ℂ} {a b Cs R : ℝ}
    {f₀ v : ℂ → ℂ} (hCs : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), |BOC.sFun a b t| ≤ Cs)
    (hf₀_cd : ContDiff ℝ (⊤ : ℕ∞) f₀) (hf₀_dif : ∀ w ∈ ball z (1 / 2), DifferentiableAt ℂ f₀ w)
    (hv_sol : BOC.IsWeakDbarSol ({z}ᶜ : Set ℂ) v (dbar f₀))
    (hg_ball : ∀ w ∈ ball z (1 / 2), dbar f₀ w = 0)
    (hv : ∫⁻ w in ({z}ᶜ : Set ℂ),
      ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-(2 * ψ w + BOC.wFun a b (w - z)))) ≤
        ENNReal.ofReal R) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F z = f₀ z ∧
      (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) =ᵐ[volume]
        fun w ↦ (f₀ w - v w) * (Real.exp (-ψ w) : ℂ) := by
  set Ω₀ : Set ℂ := ball z (1 / 2) \ {z}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.sdiff isClosed_singleton
  have hΩ₀_sub : Ω₀ ⊆ ({z}ᶜ : Set ℂ) := fun w hw ↦ hw.2
  obtain ⟨V, hV_diff, hV_ae⟩ := BOC.IsWeakDbarSol.exists_holomorphic hΩ₀_open
    ((hv_sol.mono hΩ₀_sub).congr hΩ₀_open fun w hw ↦ by simp [hg_ball w hw.1])
  obtain ⟨V_ext, hV_ext_diff, hV_ext_z, hV_ext_eq⟩ := BOC.removable_of_lintegral_div_normSq
    (by norm_num : (0 : ℝ) < 1 / 2) hV_diff
    (lintegral_div_normSq_lt_top hψ hCs hV_ae ((lintegral_mono_set hΩ₀_sub).trans hv))
  have hf₀_sol : BOC.IsWeakDbarSol ({z}ᶜ : Set ℂ) f₀ (dbar f₀) :=
    (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ
      (hf₀_cd.of_le (by norm_num)).contDiffOn).mono (subset_univ _)
  have hfv_sol : BOC.IsWeakDbarSol ({z}ᶜ : Set ℂ) (f₀ - v) 0 := by
    simpa only [sub_self] using BOC.IsWeakDbarSol.sub hf₀_sol hv_sol
  obtain ⟨F₀, hF₀_diff, hF₀_ae⟩ :=
    BOC.IsWeakDbarSol.exists_holomorphic isOpen_compl_singleton hfv_sol
  have hF₀_near : ∀ w ∈ Ω₀, F₀ w = f₀ w - V_ext w := by
    have hF₀_ae0 : F₀ =ᵐ[volume.restrict Ω₀] fun w ↦ f₀ w - V_ext w := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ₀_sub hF₀_ae, hV_ae,
        ae_restrict_mem hΩ₀_open.measurableSet] with w hw1 hw2 hw0
      rw [← hw1, Pi.sub_apply, hw2, hV_ext_eq w hw0]
    exact Measure.eqOn_open_of_ae_eq hF₀_ae0 hΩ₀_open (hF₀_diff.continuousOn.mono hΩ₀_sub)
      ((hf₀_cd.continuous.continuousOn).sub (hV_ext_diff.continuousOn.mono sdiff_subset))
  set F : ℂ → ℂ := Function.update F₀ z (f₀ z)
  have hF_diff : Differentiable ℂ F := differentiable_update_of_eq_sub hF₀_diff
    (hf₀_dif z (mem_ball_self (by norm_num))) hV_ext_diff hF₀_near
    (by rw [hV_ext_z, sub_zero])
  have hF_ae : (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) =ᵐ[volume]
      fun w ↦ (f₀ w - v w) * (Real.exp (-ψ w) : ℂ) := by
    rw [← restrict_compl_singleton (μ := volume) z]
    filter_upwards [hF₀_ae, ae_restrict_mem isOpen_compl_singleton.measurableSet] with w hw hwΩ
    dsimp only [F]; rw [Function.update_of_ne hwΩ, ← hw]; rfl
  exact ⟨F, hF_diff, Function.update_self _ _ _, hF_ae⟩

/-- Final step of the diagonal lower bound: a peak function `f` with `f z = e^{φ(z)}` of Fock norm
at most `A` yields `(A²)⁻¹ e^{2φ(z)} ≤ Re K(z, z)`. -/
lemma diag_lower_of_peak {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ} {A : ℝ} (hA : 0 < A)
    (hf_z : f z = (Real.exp (φ z) : ℂ)) (hf_norm : fockNorm φ 2 f ≤ ENNReal.ofReal A)
    (hcs : ‖f z‖ ^ 2 ≤ (K z z).re * (fockNorm φ 2 f).toReal ^ 2) :
    (A ^ 2)⁻¹ * Real.exp (2 * φ z) ≤ (K z z).re := by
  have hfn_real : (fockNorm φ 2 f).toReal ≤ A := ENNReal.toReal_le_of_le_ofReal hA.le hf_norm
  have hnorm_fz : ‖f z‖ ^ 2 = Real.exp (2 * φ z) := by
    rw [hf_z, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  have hK_nn : 0 ≤ (K z z).re := by
    by_contra hlt; rw [not_le] at hlt
    have hle0 : (K z z).re * (fockNorm φ 2 f).toReal ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlt.le (sq_nonneg _)
    linarith [Real.exp_pos (2 * φ z), hnorm_fz, hcs]
  have hle : Real.exp (2 * φ z) ≤ (K z z).re * A ^ 2 := calc
    Real.exp (2 * φ z) = ‖f z‖ ^ 2 := hnorm_fz.symm
    _ ≤ (K z z).re * (fockNorm φ 2 f).toReal ^ 2 := hcs
    _ ≤ (K z z).re * A ^ 2 := by gcongr
  rw [← div_le_iff₀ (sq_pos_of_pos hA), div_eq_mul_inv, mul_comm] at hle
  exact hle

/-! ### The diagonal lower bound -/

/-- Auxiliary version of `BD.bergmanKernel_diag_lower`. -/
theorem bergmanKernel_diag_lower_aux (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z : ℂ, c * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0 := by
  have ha : 0 < 1 / m := by positivity
  have hab : 1 / m < 2 / m := div_lt_div_of_pos_right (by norm_num) hm
  obtain ⟨C_w, hC_w⟩ := BOC.exists_wFun_ge ha hab (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C_s, hC_s⟩ := BOC.exists_abs_sFun_le ha hab (1 / 4 : ℝ)
  obtain ⟨B, hpeak⟩ := exists_cutoff_peak
  set A₀ : ℝ := Real.pi * B ^ 2 * Real.exp (max C_w 0 + 192 * M)
  set A : ℝ := Real.exp M * (Real.sqrt (Real.pi * Real.exp (192 * M)) + Real.sqrt (A₀ / m))
  have hA : 0 < A := mul_pos (Real.exp_pos _)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Real.exp_pos _)))
      (Real.sqrt_nonneg _))
  refine ⟨(A ^ 2)⁻¹, by positivity, fun φ μ hφ K hK z ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hψ_sub' : ∀ w, 0 ≤ ψ w - φ w ∧ ψ w - φ w ≤ M := fun w ↦ by
    simpa only [one_pow, mul_one] using hψ_sub w
  have hψ2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by norm_num)
  obtain ⟨h, hh_diff, hh_z, hh_val⟩ := exists_holo_approx (R := 2) (R' := 3) (by norm_num)
    (by norm_num) hψ2
    (fun w ↦ abs_le.mpr ⟨by linarith [(hψ_lap w).1, hm], (hψ_lap w).2⟩) z
  have hh_val' : ∀ w ∈ ball z 2, |ψ w - ψ z - (h w).re| ≤ 96 * M := fun w hw ↦ by
    simpa only [show (16 : ℝ) * M * 2 * 3 = 96 * M by ring] using hh_val w hw
  obtain ⟨f₀, hf₀_cd, hf₀_one, hf₀_nrm, hf₀_zero, hg_ball, hg_out, hg_B, hf₀_dif⟩ :=
    hpeak z (ψ z) h hh_diff
  have hg_cd : ContDiff ℝ 1 (dbar f₀) := by
    rw [show dbar f₀ = BOC.dbar f₀ from rfl]; exact BOC.contDiff_dbar (hf₀_cd.of_le (by norm_num))
  obtain ⟨hψt_cd, hψt_lap⟩ := singularWeight_props hm hab hψ2 (fun w ↦ (hψ_lap w).1) z
  have hg_int := lintegral_cutoff_dbar_le (M := M) (Cw := C_w) (ψ := ψ) (g := dbar f₀) (h := h)
    (z := z) (a := 1 / m) (b := 2 / m) (B := B) hm
    (fun w hw ↦ hC_w (w - z) (by simpa [mem_ball, dist_eq_norm] using hw)) hg_ball hg_out
    (fun w hw ↦ (hg_B w hw).trans_eq (by rw [Complex.norm_exp, add_re, ofReal_re])) hh_val'
  obtain ⟨v, hv_bound, hv_sol⟩ := BOC.hormander isOpen_compl_singleton hψt_cd continuousOn_const
    (fun _ _ ↦ hm) hψt_lap hg_cd.continuous.aestronglyMeasurable
    (hg_int.trans_lt ENNReal.ofReal_lt_top)
  have hv_bound' := hv_bound.trans hg_int
  have hv_psi_bound : ∫⁻ w in ({z}ᶜ : Set ℂ), ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-2 * ψ w)) ≤
      ENNReal.ofReal (A₀ / m) := by
    refine (setLIntegral_mono' isOpen_compl_singleton.measurableSet fun w hw ↦ ?_).trans hv_bound'
    refine ENNReal.ofReal_le_ofReal ?_
    have hwnon := BOC.wFun_nonpos ha hab (sub_ne_zero.mpr hw)
    have hexp : Real.exp (-2 * ψ w) ≤
        Real.exp (-(2 * ψ w + BOC.wFun (1 / m) (2 / m) (w - z))) :=
      Real.exp_le_exp.mpr (by linarith)
    gcongr
  obtain ⟨F, hF_diff, hF_z, hF_ae⟩ := exists_entire_peak_correction hψ_cd.continuous hC_s hf₀_cd
    hf₀_dif hv_sol hg_ball hv_bound'
  have hf₀_z : f₀ z = (Real.exp (ψ z) : ℂ) := by
    rw [hf₀_one z (mem_closedBall_self (by norm_num)), hh_z, add_zero, Complex.ofReal_exp]
  have hv_norm : eLpNorm (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (A₀ / m)) := by
    rw [← restrict_compl_singleton (μ := volume) z]
    have hv_meas : AEStronglyMeasurable (fun w ↦ v w * (Real.exp (-ψ w) : ℂ))
        (volume.restrict ({z}ᶜ : Set ℂ)) :=
      hv_sol.1.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hψ_cd.continuous.neg.rexp).aestronglyMeasurable
    refine eLpNorm_two_le_ofReal_sqrt_of_lintegral_le hv_meas (by positivity) ?_
    rw [setLIntegral_congr_fun isOpen_compl_singleton.measurableSet fun w _ ↦ eNorm_mul_exp_sq w]
    exact hv_psi_bound
  have hF_norm := fockNorm_two_le_of_ae_eq_sub (by positivity) (by positivity) hF_ae
    (eLpNorm_cutoff_peak_le hψ_cd.continuous hf₀_cd.continuous hf₀_nrm hf₀_zero hh_val') hv_norm
  set f : ℂ → ℂ := fun w ↦ (Real.exp (φ z - ψ z) : ℂ) * F w
  have hf_z : f z = (Real.exp (φ z) : ℂ) := by
    simp only [f, hF_z, hf₀_z, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  have hf_norm : fockNorm φ 2 f ≤ ENNReal.ofReal A :=
    (fockNorm_two_scale_le z hφ.subharmonic.continuous.measurable hψ_cd.continuous.measurable
      hψ_sub').trans ((mul_le_mul_of_nonneg_left hF_norm bot_le).trans_eq
        (by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]))
  obtain ⟨him, hcs⟩ := bergmanKernel_diag_cs_le hφ.subharmonic.continuous hK
    ⟨hF_diff.const_mul _, hf_norm.trans_lt ENNReal.ofReal_lt_top⟩ z
  exact ⟨diag_lower_of_peak hA hf_z hf_norm hcs, him⟩

/-! ### Uniform peak functions -/

/-- A function with `|f(w)| e^{-φ(w)} ≤ D e^{-ε|w - z|}` has Fock norm at most
`D · max 1 (2π/ε²)` (for every `1 ≤ p ≤ ∞`). -/
lemma fockNorm_le_of_exp_decay {φ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ε D : ℝ}
    (hε : 0 < ε) (hD : 0 ≤ D) (z : ℂ) (hφ : Continuous φ) (hf : Continuous f)
    (hpt : ∀ w, ‖f w‖ * Real.exp (-φ w) ≤ D * Real.exp (-ε * dist w z)) :
    fockNorm φ p f ≤ ENNReal.ofReal (D * max 1 (2 * Real.pi / ε ^ 2)) := by
  by_cases hp_inf : p = ∞
  · simp only [fockNorm, hp_inf, ↓reduceIte]
    refine iSup_le fun w ↦ ENNReal.ofReal_le_ofReal ?_
    have hexp1 : Real.exp (-ε * dist w z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hε.le, (dist_nonneg : 0 ≤ dist w z)])
    calc ‖f w‖ * Real.exp (-φ w) ≤ D * Real.exp (-ε * dist w z) := hpt w
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ D * max 1 (2 * Real.pi / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    set q : ℝ := p.toReal
    have hq1 : 1 ≤ q := ENNReal.toReal_mono hp_inf hp
    have hq0 : 0 < q := by linarith
    have hm_f : AEStronglyMeasurable (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) volume :=
      (hf.mul
        (Complex.continuous_ofReal.comp hφ.neg.rexp)).aestronglyMeasurable
    have hpow : eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume ^ q ≤
        ENNReal.ofReal (D ^ q * (2 * Real.pi / ε ^ 2)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hm_f, one_div,
        ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
      calc ∫⁻ w, ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ ^ q
          ≤ ∫⁻ w, ENNReal.ofReal (D ^ q) *
              ENNReal.ofReal (Real.exp (-(q * ε) * dist w z)) := by
            refine lintegral_mono fun w ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc (‖f w‖ * Real.exp (-φ w)) ^ q
                ≤ (D * Real.exp (-ε * dist w z)) ^ q :=
                  Real.rpow_le_rpow (by positivity) (hpt w) hq0.le
              _ = D ^ q * Real.exp (-(q * ε) * dist w z) := by
                  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
                  congr 2; ring
        _ = ENNReal.ofReal (D ^ q) * ENNReal.ofReal (2 * Real.pi / (q * ε) ^ 2) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_exp_neg_mul_dist z (by positivity)]
        _ ≤ ENNReal.ofReal (D ^ q * (2 * Real.pi / ε ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hq_sq : ε ^ 2 ≤ (q * ε) ^ 2 :=
              pow_le_pow_left₀ hε.le (le_mul_of_one_le_left hε.le hq1) 2
            have hdiv : 2 * Real.pi / (q * ε) ^ 2 ≤ 2 * Real.pi / ε ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hq_sq
            gcongr
    have hnorm_le := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq0.le),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at hnorm_le
    simp only [fockNorm, hp_inf, ↓reduceIte]
    refine hnorm_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax_rpow : (2 * Real.pi / ε ^ 2) ^ (1 / q) ≤ max 1 (2 * Real.pi / ε ^ 2) := by
      rcases le_or_gt (2 * Real.pi / ε ^ 2) 1 with h1 | h1
      · exact (Real.rpow_le_one (by positivity) h1 (by positivity)).trans (le_max_left _ _)
      · have hq_inv : 1 / q ≤ 1 := div_le_one_of_le₀ hq1 hq0.le
        exact ((Real.rpow_le_rpow_of_exponent_le h1.le hq_inv).trans_eq
          (Real.rpow_one _)).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left hmax_rpow (by positivity)

/-- Auxiliary version of `BD.exists_uniform_peak`. -/
theorem exists_uniform_peak_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ z : ℂ, ∃ f : ℂ → ℂ,
      MemFock φ p f ∧ f z = (Real.exp (φ z) : ℂ) ∧ fockNorm φ p f ≤ C := by
  obtain ⟨C_B, ε, hC_B, hε, hB⟩ := theoremB_aux m M hφ.hm hφ.hmM
  obtain ⟨K, hK, hK_bd⟩ := hB φ μ hφ
  obtain ⟨c, hc, hdiag⟩ := bergmanKernel_diag_lower_aux m M hφ.hm hφ.hmM
  set C_peak : ℝ := (C_B / c) * max 1 (2 * Real.pi / ε ^ 2)
  have hC_peak : 0 < C_peak := by positivity
  refine ⟨C_peak.toNNReal, Real.toNNReal_pos.mpr hC_peak, fun z ↦ ?_⟩
  obtain ⟨hdiag_re, hdiag_im⟩ := hdiag φ μ hφ K hK z
  have hKzz_pos : 0 < (K z z).re := lt_of_lt_of_le (by positivity) hdiag_re
  have hKzz_ne : K z z ≠ 0 := fun h0 ↦ by simp [h0] at hKzz_pos
  have hKzz_norm : c * Real.exp (2 * φ z) ≤ ‖K z z‖ := by
    have hre : ‖K z z‖ = (K z z).re := by
      rw [← Complex.re_add_im (K z z), hdiag_im, ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_of_nonneg hKzz_pos.le, Complex.ofReal_re]
    rwa [hre]
  let f : ℂ → ℂ := fun w ↦ (K w z / K z z) * (Real.exp (φ z) : ℂ)
  have hf_diff : Differentiable ℂ f := (((hK.1 z).1.div_const _).mul_const _)
  have hf_z : f z = (Real.exp (φ z) : ℂ) := by simp [f, div_self hKzz_ne]
  have hf_pt : ∀ w, ‖f w‖ * Real.exp (-φ w) ≤ (C_B / c) * Real.exp (-ε * dist w z) := fun w ↦ by
    simp only [f, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (φ w + φ z - ε * dist w z) * Real.exp (φ z) * Real.exp (-φ w) =
        Real.exp (2 * φ z) * Real.exp (-ε * dist w z) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2ne : Real.exp (2 * φ z) ≠ 0 := (Real.exp_pos _).ne'
    calc (‖K w z‖ / ‖K z z‖) * Real.exp (φ z) * Real.exp (-φ w)
        ≤ (C_B * Real.exp (φ w + φ z - ε * dist w z)) / (c * Real.exp (2 * φ z)) *
            Real.exp (φ z) * Real.exp (-φ w) := by gcongr; exact hK_bd w z
      _ = C_B * (Real.exp (φ w + φ z - ε * dist w z) * Real.exp (φ z) * Real.exp (-φ w)) /
            (c * Real.exp (2 * φ z)) := by ring
      _ = (C_B / c) * Real.exp (-ε * dist w z) := by rw [hexp]; field_simp [h2ne]
  have hf_norm : fockNorm φ p f ≤ (C_peak.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_peak hC_peak.le]
    exact fockNorm_le_of_exp_decay hp hε (by positivity) z hφ.subharmonic.continuous
      hf_diff.continuous hf_pt
  exact ⟨f, ⟨hf_diff, hf_norm.trans_lt ENNReal.coe_lt_top⟩, hf_z, hf_norm⟩

end BD
