/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# Shared helpers for the Theorem A / Theorem B auxiliary proofs
(`BeurlingDensity.BergmanAndDbar.TheoremABSharedAux`)

Square-integral to `L²`-norm estimates on balls, the pointwise estimate of a holomorphic
function by its local `L²` norm (`exists_local_pointwise_bound`), and smooth cut-off functions,
used by `TheoremALocalAux`, `TheoremAAux`, `TheoremBAux` and `TheoremBDiagAux`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- An `L²` norm is bounded by `√C` once the integral of its squared norm is at most `C`. -/
lemma eLpNorm_two_le_ofReal_sqrt_of_lintegral_le {μ : Measure ℂ} {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  have h1 : eLpNorm f 2 μ ≤ (ENNReal.ofReal C) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hsq (by norm_num)
  rwa [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]

/-- Weighted `L²` norm bound from the integral `∫ |f|² e^{-2φ} ≤ C`. -/
lemma eLpNorm_mul_exp_two_le_ofReal_sqrt {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) ≤ ENNReal.ofReal C) :
    eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) 2 volume ≤ ENNReal.ofReal (Real.sqrt C) := by
  refine eLpNorm_two_le_ofReal_sqrt_of_lintegral_le ?_ hC ?_
  · simpa only [neg_one_mul] using aeStronglyMeasurable_mul_exp hφ hf (-1)
  · simpa only [eNorm_mul_exp_sq] using hsq

/-- Weighted `L²` mass of a function supported in a ball: if `|F|² e^{-2φ} ≤ D` on `B(c, r)` and
`F = 0` off the ball, then `∫ |F|² e^{-2φ} ≤ π r² D`. -/
lemma lintegral_sq_mul_exp_le_of_ball {φ : ℂ → ℝ} {c : ℂ} {r D : ℝ} (hr : 0 ≤ r) {F : ℂ → ℂ}
    (hsupp : ∀ w ∉ ball c r, F w = 0)
    (hbd : ∀ w ∈ ball c r, ‖F w‖ ^ 2 * Real.exp (-2 * φ w) ≤ D) :
    ∫⁻ w, ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.pi * r ^ 2 * D) := by
  have hsupp' : Function.support
      (fun w ↦ ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w))) ⊆ ball c r := fun w hw ↦ by
    by_contra hnw; exact hw (by simp [hsupp w hnw])
  rw [← setLIntegral_eq_of_support_subset hsupp']
  calc ∫⁻ w in ball c r, ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w))
      ≤ ∫⁻ _ in ball c r, ENNReal.ofReal D :=
        setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.ofReal_le_ofReal (hbd w hw)
    _ = ENNReal.ofReal (Real.pi * r ^ 2 * D) := by
        rw [setLIntegral_const, BOC.volume_ball_complex c hr, mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Local `L²` bound on the unit ball for a function with weighted `L²` decay
`∫ |u|² e^{-2φ + 2ε|w-c|} ≤ R`, with a scale factor `s` compensating the weight. -/
lemma eLpNorm_mul_exp_ball_le_of_decay {φ : ℂ → ℝ} {ε R s : ℝ} {c z : ℂ} {u : ℂ → ℂ}
    (hu : AEStronglyMeasurable (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) (volume.restrict (ball z 1)))
    (hs : 0 ≤ s) (hR : 0 ≤ R) (hsw : ∀ w ∈ ball z 1, 1 ≤ s * Real.exp (2 * ε * dist w c))
    (hdecay : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) ≤
      ENNReal.ofReal R) :
    eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball z 1)) ≤
      ENNReal.ofReal (Real.sqrt (s * R)) := by
  refine eLpNorm_two_le_ofReal_sqrt_of_lintegral_le hu (by positivity) ?_
  calc ∫⁻ w in ball z 1, ‖u w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ)
      = ∫⁻ w in ball z 1, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) :=
        setLIntegral_congr_fun measurableSet_ball fun w _ ↦ eNorm_mul_exp_sq w
    _ ≤ ∫⁻ w in ball z 1, ENNReal.ofReal s *
          ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        rw [← ENNReal.ofReal_mul hs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (-2 * φ w) ≤ s * Real.exp (-2 * φ w + 2 * ε * dist w c) := by
          calc Real.exp (-2 * φ w) = 1 * Real.exp (-2 * φ w) := (one_mul _).symm
            _ ≤ (s * Real.exp (2 * ε * dist w c)) * Real.exp (-2 * φ w) :=
              mul_le_mul_of_nonneg_right (hsw w hw) (Real.exp_pos _).le
            _ = _ := by rw [add_comm (-2 * φ w), Real.exp_add]; ring
        calc ‖u w‖ ^ 2 * Real.exp (-2 * φ w)
            ≤ ‖u w‖ ^ 2 * (s * Real.exp (-2 * φ w + 2 * ε * dist w c)) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal s * ∫⁻ w in ball z 1,
          ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal s * ENNReal.ofReal R :=
        mul_le_mul_of_nonneg_left ((setLIntegral_le_lintegral _ _).trans hdecay) zero_le
    _ = ENNReal.ofReal (s * R) := (ENNReal.ofReal_mul hs).symm

/-- Local `L²` bound on the unit ball around `z`, far from the centre `c` of the decay: the
decay `e^{-ε|w-c|}` is compensated by the factor `e^{2ε - 2ε|z-c|}`. -/
lemma eLpNorm_mul_exp_ball_le_far {φ : ℂ → ℝ} {ε R : ℝ} {c z : ℂ} {u : ℂ → ℂ} (hε : 0 ≤ ε)
    (hu : AEStronglyMeasurable (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) (volume.restrict (ball z 1)))
    (hR : 0 ≤ R)
    (hdecay : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) ≤
      ENNReal.ofReal R) :
    eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball z 1)) ≤
      ENNReal.ofReal (Real.exp (ε - ε * dist z c) * Real.sqrt R) := by
  have hsq : Real.sqrt (Real.exp (2 * ε - 2 * ε * dist z c)) = Real.exp (ε - ε * dist z c) := by
    rw [show 2 * ε - 2 * ε * dist z c = (ε - ε * dist z c) + (ε - ε * dist z c) by ring,
      Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hsw : ∀ w ∈ ball z 1, 1 ≤ Real.exp (2 * ε - 2 * ε * dist z c) *
      Real.exp (2 * ε * dist w c) := fun w hw ↦ by
    rw [← Real.exp_add, ← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have htri := dist_triangle z w c
    rw [dist_comm z w] at htri
    rw [mem_ball] at hw
    nlinarith
  have key := eLpNorm_mul_exp_ball_le_of_decay hu (Real.exp_pos _).le hR hsw hdecay
  rwa [Real.sqrt_mul (Real.exp_pos _).le, hsq] at key

/-- The local `L²` pointwise estimate for holomorphic functions on unit balls, with constant `C`,
as provided by `exists_local_pointwise_bound` (for `p = 2`). -/
def LocalL2PointBound (φ : ℂ → ℝ) (C : ℝ) : Prop :=
  ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 1) →
    ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤ ENNReal.ofReal C *
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball a 1))

/-- Pointwise bound of a holomorphic `H` on `ball a 1` by the local `L²` norm of any function
`G` that agrees with `H e^{-φ}` almost everywhere on the ball. -/
lemma norm_mul_exp_le_of_eLpNorm_le {φ : ℂ → ℝ} {C_pt X : ℝ} {a : ℂ} {H G : ℂ → ℂ}
    (hpt : LocalL2PointBound φ C_pt) (hC : 0 ≤ C_pt) (hX : 0 ≤ X)
    (hH : DifferentiableOn ℂ H (ball a 1))
    (hae : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball a 1)] G)
    (hG : eLpNorm G 2 (volume.restrict (ball a 1)) ≤ ENNReal.ofReal X) :
    ‖H a‖ * Real.exp (-φ a) ≤ C_pt * X := by
  have h := (hpt a H hH).trans (mul_le_mul_of_nonneg_left
    ((eLpNorm_congr_ae hae).trans_le hG) zero_le)
  rwa [← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

/-! ### Cut-off functions -/

/-- A smooth cut-off `χ` built from a bump function with radii `r` and `R` centred at `c`,
together with its elementary properties. -/
lemma exists_cutoff_of_bump (b : ContDiffBump (0 : ℂ)) {r R : ℝ} (hb1 : b.rIn = r)
    (hb2 : b.rOut = R) (c : ℂ) {B : ℝ} (hB : ∀ z : ℂ, ‖dbar (fun w ↦ (b w : ℂ)) z‖ ≤ B) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ tsupport χ ⊆ closedBall c R ∧
      (∀ z ∈ closedBall c r, χ z = 1) ∧ (∀ z, ‖χ z‖ ≤ 1) ∧ (∀ z ∉ ball c R, χ z = 0) ∧
      (∀ z ∈ ball c r, dbar χ z = 0) ∧ (∀ z ∉ closedBall c R, dbar χ z = 0) ∧
      ∀ z, ‖dbar χ z‖ ≤ B := by
  set χ : ℂ → ℂ := fun z ↦ (b (z - c) : ℂ)
  have hzero : ∀ z, z ∉ ball c R → χ z = 0 := fun z hz ↦ by
    rw [mem_ball, not_lt, dist_eq_norm] at hz
    simp [χ, b.zero_of_le_dist (show b.rOut ≤ dist (z - c) 0 by
      simpa [hb2, dist_zero_right] using hz)]
  have hts : tsupport χ ⊆ closedBall c R := closure_minimal (fun z hz ↦ by_contra fun hz' ↦
    hz (hzero z fun h ↦ hz' (ball_subset_closedBall h))) isClosed_closedBall
  refine ⟨χ, (Complex.ofRealCLM.contDiff.comp b.contDiff).comp (contDiff_id.sub contDiff_const),
    hts, fun z hz ↦ ?_, fun z ↦ ?_, hzero, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · simp [χ, b.one_of_mem_closedBall (by rw [hb1]; simpa [mem_closedBall, dist_eq_norm] using hz)]
  · simpa [χ, Real.norm_of_nonneg b.nonneg] using b.le_one
  · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using by
        simp [χ, b.one_of_mem_closedBall (by
          rw [hb1]; simpa [mem_closedBall, dist_eq_norm] using ball_subset_closedBall hw)]
    rw [dbar_eq_boc_dbar, BOC.dbar_congr hev]; simp [BOC.dbar]
  · rw [dbar_eq_boc_dbar, BOC.dbar_congr
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hts h))]
    simp [BOC.dbar]
  · rw [dbar_eq_boc_dbar, BOC.dbar_comp_sub (fun w ↦ (b w : ℂ)) c z, ← dbar_eq_boc_dbar]
    exact hB (z - c)

/-- Multiplying a cut-off `χ` supported in `B̄(c, r)` by `e^h` (with `h` holomorphic on `B(c, R)`,
`r < R`) keeps it smooth and compactly supported, and `∂̄(χ e^h) = (∂̄χ) e^h`. -/
lemma cutoff_mul_cexp_props {χ h : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hrR : r < R)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hts : tsupport χ ⊆ closedBall c r)
    (hh : DifferentiableOn ℂ h (ball c R)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ χ z * Complex.exp (h z)) ∧
      tsupport (fun z ↦ χ z * Complex.exp (h z)) ⊆ closedBall c r ∧
      ∀ z, dbar (fun z ↦ χ z * Complex.exp (h z)) z = dbar χ z * Complex.exp (h z) := by
  have hη_tsupp : tsupport (fun z ↦ χ z * Complex.exp (h z)) ⊆ closedBall c r :=
    tsupport_mul_subset_left.trans hts
  refine ⟨BOC.contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
    (hχ.contDiffOn.mul ((hh.cexp.contDiffOn isOpen_ball).restrict_scalars ℝ))
    (hη_tsupp.trans (closedBall_subset_ball hrR)), hη_tsupp, fun z ↦ ?_⟩
  by_cases hz : z ∈ ball c R
  · have he_d : DifferentiableAt ℂ (fun w ↦ Complex.exp (h w)) z :=
      hh.cexp.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [dbar_eq_boc_dbar, BOC.dbar_mul (hχ.differentiable (by simp) z)
      (he_d.restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt he_d,
      mul_zero, add_zero, ← dbar_eq_boc_dbar]
  · have hz2 : z ∉ closedBall c r := fun h ↦ hz (closedBall_subset_ball hrR h)
    rw [dbar_eq_boc_dbar, dbar_eq_boc_dbar,
      BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz2 (hη_tsupp h)),
      BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz2 (hts h))]
    simp [BOC.dbar]

/-- Local holomorphic approximation of a `C²` weight with bounded Laplacian: there is a function
`h`, holomorphic on `B(c, R)` with `h(c) = 0`, such that `|φ - φ(c) - Re h| ≤ 16 M R R'`. -/
lemma exists_holo_approx {M R R' : ℝ} (hR : 0 < R) (hRR : R < R') {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hbounds : ∀ z, |paperLap φ z| ≤ M) (c : ℂ) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c R) ∧ h c = 0 ∧
      ∀ z ∈ ball c R, |φ z - φ c - (h z).re| ≤ 16 * M * R * R' := by
  obtain ⟨G, hGd, hGc, hGb⟩ := BOC.exists_local_holo_approx (φ := φ) (a := c) (R := R)
    (R' := R') (M := M) hR hRR hφ.contDiffOn fun z _ ↦ by
      rw [← paperLap_eq_boc_lap]; exact hbounds z
  refine ⟨fun w ↦ 2 * G w, hGd.const_mul 2, by simp [hGc], fun z hz ↦ ?_⟩
  simpa only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] using hGb z hz

/-- Far-field bound: a holomorphic `H` that agrees on `B(z, 1)` with `w₀`, where `w₀` has weighted
`L²` decay about `c`, satisfies `|H z| e^{-φ z} ≤ C_pt e^{ε - ε|z - c|} √R`. -/
lemma norm_mul_exp_neg_le_of_far_decay {φ : ℂ → ℝ} {c z : ℂ} {ε C_pt R : ℝ} {w₀ H : ℂ → ℂ}
    (hpt : LocalL2PointBound φ C_pt) (hC : 0 ≤ C_pt) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hφ : Continuous φ) (hw₀ : AEStronglyMeasurable w₀ volume)
    (hdecay : ∫⁻ w, ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) ≤
      ENNReal.ofReal R)
    (hH : DifferentiableOn ℂ H (ball z 1))
    (hae : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
      fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) :
    ‖H z‖ * Real.exp (-φ z) ≤ C_pt * (Real.exp (ε - ε * dist z c) * Real.sqrt R) :=
  norm_mul_exp_le_of_eLpNorm_le hpt hC (by positivity) hH hae
    (eLpNorm_mul_exp_ball_le_far hε ((hw₀.mul (Complex.continuous_ofReal.comp
      hφ.neg.rexp).aestronglyMeasurable).mono_measure Measure.restrict_le_self) hR hdecay)

end BD
