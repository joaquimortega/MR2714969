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
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M03 (auxiliary) — Theorem B (off-diagonal decay of the Bergman kernel)

Proves `theoremB_aux` and supporting
Bergman kernel helpers for `BeurlingDensity/BergmanAndDbar.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Shared `L²` and `lintegral` helpers -/

private lemma sqrt_exp_two (x : ℝ) : Real.sqrt (Real.exp (2 * x)) = Real.exp x := by
  rw [show 2 * x = x + x by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

/-! ### Bergman kernel uniqueness, existence, and extremal inequality -/

private lemma continuous_mul_exp_ae_eq (φ : ℂ → ℝ) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hae : (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ g z * (Real.exp (-φ z) : ℂ)) : f = g := by
  have hae' : f =ᵐ[volume.restrict univ] g := by
    rw [Measure.restrict_univ]
    exact hae.mono fun z hz ↦ mul_right_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hz
  exact funext fun z ↦ Measure.eqOn_open_of_ae_eq hae' isOpen_univ hf.continuousOn
    hg.continuousOn (mem_univ z)

/-- Uniqueness of the Bergman kernel for `𝓕^2_φ`. -/
theorem isBergmanKernel_unique {φ : ℂ → ℝ} {K₁ K₂ : ℂ → ℂ → ℂ}
    (hK₁ : IsBergmanKernel φ K₁) (hK₂ : IsBergmanKernel φ K₂) : K₁ = K₂ := by
  ext z ζ
  have h1 : K₁ z ζ = ∫ w, K₂ z w * K₁ w ζ * (Real.exp (-2 * φ w) : ℂ) :=
    hK₂.2.2 (fun w ↦ K₁ w ζ) (hK₁.1 ζ) z
  have h2 : conj (K₁ z ζ) = ∫ w, K₁ ζ w * K₂ w z * (Real.exp (-2 * φ w) : ℂ) := by
    rw [h1, ← integral_conj]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, ← hK₁.2.1 ζ w, ← hK₂.2.1 w z]; ring
  have h3 : K₂ ζ z = ∫ w, K₁ ζ w * K₂ w z * (Real.exp (-2 * φ w) : ℂ) :=
    hK₁.2.2 (fun w ↦ K₂ w z) (hK₂.1 z) ζ
  rw [← h3] at h2
  calc K₁ z ζ = conj (conj (K₁ z ζ)) := (conj_conj _).symm
    _ = conj (K₂ ζ z) := by rw [h2]
    _ = K₂ z ζ := (hK₂.2.1 z ζ).symm

private lemma fockSubspace_norm_eq {φ : ℂ → ℝ}
    {x : fockSubspace φ} {f : ℂ → ℂ}
    (hae : (x.1 : ℂ → ℂ) =ᵐ[volume] fun z ↦ f z * (Real.exp (-φ z) : ℂ)) :
    fockNorm φ 2 f = ENNReal.ofReal ‖x‖ := by
  simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  rw [← eLpNorm_congr_ae hae, show ‖x‖ = ‖x.1‖ from rfl, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]

private def fockRep {φ : ℂ → ℝ} (x : fockSubspace φ) : ℂ → ℂ :=
  Classical.choose x.2

private lemma fockRep_spec {φ : ℂ → ℝ} (x : fockSubspace φ) :
    MemFock φ 2 (fockRep x) ∧
      ∀ᵐ z ∂volume, (x.1 : ℂ → ℂ) z = fockRep x z * (Real.exp (-φ z) : ℂ) :=
  Classical.choose_spec x.2

private lemma fockRep_add {φ : ℂ → ℝ} (x y : fockSubspace φ) :
    fockRep (x + y) = fun z ↦ fockRep x z + fockRep y z := by
  have hxy := fockRep_spec (x + y)
  have hx := fockRep_spec x
  have hy := fockRep_spec y
  refine continuous_mul_exp_ae_eq φ hxy.1.1.continuous
    (hx.1.1.continuous.add hy.1.1.continuous) ?_
  filter_upwards [hxy.2, hx.2, hy.2, Lp.coeFn_add x.1 y.1] with z hz1 hzx hzy hadd
  have hcoe : (x + y).1 = x.1 + y.1 := rfl
  rw [hcoe] at hz1; rw [← hz1, hadd, Pi.add_apply, hzx, hzy]; ring

private lemma fockRep_smul {φ : ℂ → ℝ} (c : ℂ) (x : fockSubspace φ) :
    fockRep (c • x) = fun z ↦ c * fockRep x z := by
  have hcx := fockRep_spec (c • x)
  have hx := fockRep_spec x
  refine continuous_mul_exp_ae_eq φ hcx.1.1.continuous
    (continuous_const.mul hx.1.1.continuous) ?_
  filter_upwards [hcx.2, hx.2, Lp.coeFn_smul c x.1] with z hz1 hzx hsmul
  have hcoe : (c • x).1 = c • x.1 := rfl
  rw [hcoe] at hz1; rw [← hz1, hsmul, Pi.smul_apply, smul_eq_mul, hzx]; ring

private lemma fockRep_memLp {φ : ℂ → ℝ} (hφc : Continuous φ) {f : ℂ → ℂ} (hf : MemFock φ 2 f) :
    MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  rw [memLp_two_mul_exp_iff hφc hf.1.continuous.aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral hφc hf.1.continuous.aestronglyMeasurable]
  exact ENNReal.pow_lt_top (by simpa [fockNorm] using hf.2)

private lemma integrable_mul_conj_exp {φ : ℂ → ℝ} (hφc : Continuous φ) {f g : ℂ → ℂ}
    (hf : MemFock φ 2 f) (hg : MemFock φ 2 g) :
    Integrable (fun w ↦ f w * conj (g w) * (Real.exp (-2 * φ w) : ℂ)) := by
  have hfl := fockRep_memLp hφc hf
  have hgl := fockRep_memLp hφc hg
  have hg_conj : MemLp (fun w ↦ conj (g w * (Real.exp (-φ w) : ℂ))) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((eLpNorm_mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable hgl.aestronglyMeasurable)
        fun w ↦ by simp).trans_lt hgl.eLpNorm_lt_top)
  refine (hfl.integrable_mul hg_conj).congr (.of_forall fun w ↦ ?_)
  simp only [Pi.mul_apply, map_mul, Complex.conj_ofReal]
  rw [show f w * (Real.exp (-φ w) : ℂ) * (conj (g w) * (Real.exp (-φ w) : ℂ)) =
      f w * conj (g w) * ((Real.exp (-φ w) * Real.exp (-φ w) : ℝ) : ℂ) by push_cast; ring,
    ← Real.exp_add]
  congr 3; ring

private lemma memFock_eq_of_rep_eq {φ : ℂ → ℝ} (hφc : Continuous φ) {f g : ℂ → ℂ}
    (hf : MemFock φ 2 f) (hg : MemFock φ 2 g)
    (hrep : ∀ h : ℂ → ℂ, MemFock φ 2 h →
      ∫ w, h w * conj (f w) * (Real.exp (-2 * φ w) : ℂ) =
        ∫ w, h w * conj (g w) * (Real.exp (-2 * φ w) : ℂ)) : f = g := by
  let diff : ℂ → ℂ := fun w ↦ f w - g w
  have hdiff_mem : MemFock φ 2 diff := by
    simpa only [diff, sub_eq_add_neg] using memFock_add one_le_two hf
      (by simpa using memFock_smul (-1 : ℂ) hg)
  have hzero_int : ∫ w, diff w * conj (diff w) * (Real.exp (-2 * φ w) : ℂ) = 0 := by
    have heq : (fun w ↦ diff w * conj (diff w) * (Real.exp (-2 * φ w) : ℂ)) =
        fun w ↦ diff w * conj (f w) * (Real.exp (-2 * φ w) : ℂ) -
          diff w * conj (g w) * (Real.exp (-2 * φ w) : ℂ) := by
      ext w; simp only [diff, map_sub]; ring
    rw [heq, integral_sub (integrable_mul_conj_exp hφc hdiff_mem hf)
      (integrable_mul_conj_exp hφc hdiff_mem hg), hrep diff hdiff_mem, sub_self]
  have hi := integrable_mul_conj_exp hφc hdiff_mem hdiff_mem
  have hre_eq : ∀ w, (diff w * conj (diff w) * (Real.exp (-2 * φ w) : ℂ)).re =
      ‖diff w‖ ^ 2 * Real.exp (-2 * φ w) := fun w ↦ by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hi_real : Integrable (fun w ↦ ‖diff w‖ ^ 2 * Real.exp (-2 * φ w)) :=
    (Complex.reCLM.integrable_comp hi).congr (.of_forall fun w ↦ hre_eq w)
  have hre0 : ∫ w, ‖diff w‖ ^ 2 * Real.exp (-2 * φ w) = 0 := by
    have h1 := (Complex.reCLM.integral_comp_comm hi).trans (congrArg Complex.re hzero_int)
    simp only [Complex.reCLM_apply, Complex.zero_re] at h1
    exact (integral_congr_ae (.of_forall fun w ↦ (hre_eq w).symm)).trans h1
  have hnorm0 : ∫⁻ w, ENNReal.ofReal (‖diff w‖ ^ 2 * Real.exp (-2 * φ w)) = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi_real (.of_forall fun _ ↦ by positivity), hre0,
      ENNReal.ofReal_zero]
  have hm_nn : Measurable fun w ↦ ENNReal.ofReal (‖diff w‖ ^ 2 * Real.exp (-2 * φ w)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hdiff_mem.1.continuous.norm.pow 2).mul (hφc.const_mul (-2)).rexp).measurable
  have hae0 : diff =ᵐ[volume.restrict univ] fun _ ↦ 0 := by
    rw [lintegral_eq_zero_iff hm_nn] at hnorm0
    rw [Measure.restrict_univ]
    filter_upwards [hnorm0] with w hw
    have hsq0 : ‖diff w‖ ^ 2 ≤ 0 := (mul_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hw)).elim
      (fun h ↦ absurd h.2 (not_le.mpr (Real.exp_pos _))) (fun h ↦ h.1)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (diff w)])
  ext w
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae0 isOpen_univ
    hdiff_mem.1.continuous.continuousOn continuous_zero.continuousOn (mem_univ w))

private lemma memFock_inner_eq {φ : ℂ → ℝ} (x y : fockSubspace φ) :
    inner ℂ x y = ∫ w, fockRep y w * conj (fockRep x w) * (Real.exp (-2 * φ w) : ℂ) := by
  change inner ℂ x.1 y.1 = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(fockRep_spec x).2, (fockRep_spec y).2] with w hwx hwy
  rw [hwx, hwy, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  have hexp : (Real.exp (-φ w) : ℂ) * (Real.exp (-φ w) : ℂ) = (Real.exp (-2 * φ w) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc conj (fockRep x w) * (Real.exp (-φ w) : ℂ) *
        (fockRep y w * (Real.exp (-φ w) : ℂ))
      = fockRep y w * conj (fockRep x w) *
          ((Real.exp (-φ w) : ℂ) * (Real.exp (-φ w) : ℂ)) := by ring
    _ = fockRep y w * conj (fockRep x w) * (Real.exp (-2 * φ w) : ℂ) := by rw [hexp]

/-- Existence of the Bergman kernel for any bounded-Laplacian weight. -/
theorem exists_isBergmanKernel {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K := by
  have hφc := hφ.subharmonic.continuous
  obtain ⟨C₀, hC₀, hpt⟩ := lemma1_pointwise M (hφ.hm.trans_le hφ.hmM)
  let S := fockSubspace φ
  have : CompleteSpace S := (isClosed_fockSubspace hφ).completeSpace_coe
  let evLin : ℂ → S →ₗ[ℂ] ℂ := fun ζ ↦
    { toFun := fun x ↦ fockRep x ζ
      map_add' := fun x y ↦ by rw [fockRep_add]
      map_smul' := fun c x ↦ by rw [fockRep_smul]; rfl }
  let ev : ℂ → StrongDual ℂ S := fun ζ ↦
    (evLin ζ).mkContinuous (C₀ * Real.exp (φ ζ)) fun x ↦ by
      have hx := fockRep_spec x
      have h1 := hpt φ μ m hφ 2 one_le_two (fockRep x) hx.1 ζ
      rw [fockSubspace_norm_eq hx.2, ← ENNReal.ofReal_mul hC₀.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      calc ‖evLin ζ x‖ = (‖fockRep x ζ‖ * Real.exp (-φ ζ)) * Real.exp (φ ζ) := by
            simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ (C₀ * ‖x‖) * Real.exp (φ ζ) := by gcongr
        _ = C₀ * Real.exp (φ ζ) * ‖x‖ := by ring
  let k : ℂ → S := fun ζ ↦ (InnerProductSpace.toDual ℂ S).symm (ev ζ)
  let K : ℂ → ℂ → ℂ := fun z ζ ↦ fockRep (k ζ) z
  have hev_eq : ∀ ζ (x : S), inner ℂ (k ζ) x = fockRep x ζ := fun ζ x ↦ by
    simp [k, ev, evLin]
  have hsym : ∀ z ζ : ℂ, K z ζ = conj (K ζ z) := fun z ζ ↦ by
    rw [show K z ζ = inner ℂ (k z) (k ζ) from (hev_eq z (k ζ)).symm,
      show K ζ z = inner ℂ (k ζ) (k z) from (hev_eq ζ (k z)).symm,
      memFock_inner_eq, memFock_inner_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, conj_conj]; ring
  refine ⟨K, fun ζ ↦ (fockRep_spec (k ζ)).1, hsym, fun f hf z ↦ ?_⟩
  have hf_lp := fockRep_memLp hφc hf
  let x : S := ⟨hf_lp.toLp, f, hf, hf_lp.coeFn_toLp⟩
  have hfx_eq : fockRep x = f := by
    refine continuous_mul_exp_ae_eq φ (fockRep_spec x).1.1.continuous hf.1.continuous ?_
    filter_upwards [(fockRep_spec x).2, hf_lp.coeFn_toLp] with w hw1 hw2
    rw [← hw1]; exact hw2
  calc f z = fockRep x z := by rw [hfx_eq]
    _ = inner ℂ (k z) x := (hev_eq z x).symm
    _ = ∫ ζ, fockRep x ζ * conj (fockRep (k z) ζ) * (Real.exp (-2 * φ ζ) : ℂ) :=
        memFock_inner_eq (k z) x
    _ = ∫ ζ, K z ζ * f ζ * (Real.exp (-2 * φ ζ) : ℂ) := by
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only; rw [hfx_eq, show fockRep (k z) ζ = K ζ z from rfl, ← hsym z ζ]; ring

/-- Extremal Cauchy–Schwarz bound and reality on the diagonal for any Bergman kernel. -/
lemma bergmanKernel_diag_cs_le {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {f : ℂ → ℂ} (hf : MemFock φ 2 f) (z : ℂ) :
    (K z z).im = 0 ∧ ‖f z‖ ^ 2 ≤ (K z z).re * (fockNorm φ 2 f).toReal ^ 2 := by
  refine ⟨Complex.conj_eq_iff_im.mp (hK.2.1 z z).symm, ?_⟩
  have hf_lp := fockRep_memLp hφc hf
  have hk_lp := fockRep_memLp hφc (hK.1 z)
  let F_lp : Lp ℂ 2 volume := hf_lp.toLp
  let K_lp : Lp ℂ 2 volume := hk_lp.toLp
  have hexp : ∀ ζ, (Real.exp (-φ ζ) : ℂ) * (Real.exp (-φ ζ) : ℂ) = (Real.exp (-2 * φ ζ) : ℂ) :=
    fun ζ ↦ by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hfz : f z = inner ℂ K_lp F_lp := by
    rw [hK.2.2 f hf z, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, hk_lp.coeFn_toLp] with ζ hζf hζk
    rw [hζf, hζk, RCLike.inner_apply', map_mul, Complex.conj_ofReal, ← hK.2.1 z ζ, ← hexp ζ]
    ring
  have hk_re : ‖K_lp‖ ^ 2 = (K z z).re := by
    have h1 : inner ℂ K_lp K_lp = K z z := by
      rw [hK.2.2 _ (hK.1 z) z, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp.coeFn_toLp] with ζ hζk
      rw [hζk, RCLike.inner_apply', map_mul, Complex.conj_ofReal, ← hK.2.1 z ζ, ← hexp ζ]; ring
    have h2 : ((‖K_lp‖ ^ 2 : ℝ) : ℂ) = K z z := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) K_lp).symm.trans h1
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h2)
  have hfnorm : ‖F_lp‖ = (fockNorm φ 2 f).toReal := by
    simp only [F_lp, Lp.norm_toLp, fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  have hcs : ‖f z‖ ≤ ‖K_lp‖ * ‖F_lp‖ := by rw [hfz]; exact norm_inner_le_norm K_lp F_lp
  calc ‖f z‖ ^ 2 ≤ (‖K_lp‖ * ‖F_lp‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖K_lp‖ ^ 2 * ‖F_lp‖ ^ 2 := by ring
    _ = (K z z).re * (fockNorm φ 2 f).toReal ^ 2 := by rw [hk_re, hfnorm]

/-! ### Theorem B for `C²` weights -/

private def peakKernel : ℂ → ℝ := BOC.kernel (1 / 16 : ℝ) (1 / 4 : ℝ)

private lemma peakKernel_props :
    ContDiff ℝ (⊤ : ℕ∞) peakKernel ∧ (∀ u, 0 ≤ peakKernel u) ∧
    (∀ u, 1 / 2 ≤ ‖u‖ → peakKernel u = 0) ∧ (∫ u, peakKernel u = 1) ∧
    (∃ B₀ B₁ : ℝ, 0 < B₀ ∧ 0 ≤ B₁ ∧
      (∀ u, peakKernel u ≤ B₀) ∧ (∀ u, ‖dbar (BOC.cplx peakKernel) u‖ ≤ B₁)) := by
  have ha : (0 : ℝ) < 1 / 16 := by norm_num
  have hab : (1 / 16 : ℝ) < 1 / 4 := by norm_num
  have hcd : ContDiff ℝ (⊤ : ℕ∞) peakKernel := BOC.contDiff_kernel _ _
  have hsupp : ∀ u, 1 / 2 ≤ ‖u‖ → peakKernel u = 0 := fun u hu ↦
    BOC.kernel_eq_zero hab (by nlinarith)
  have hcs_d : HasCompactSupport (dbar (BOC.cplx peakKernel)) := by
    refine BOC.hasCompactSupport_dbar ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (1 / 2)) ?_
    intro u hu; rw [mem_closedBall, dist_zero_right]; by_contra hlt
    exact hu (by dsimp [BOC.cplx]; rw [hsupp u (not_le.mp hlt).le, Complex.ofReal_zero])
  have hcont_d : Continuous (dbar (BOC.cplx peakKernel)) := by
    rw [show dbar (BOC.cplx peakKernel) = BOC.dbar (BOC.cplx peakKernel) from rfl]
    exact (BOC.contDiff_dbar ((BOC.contDiff_cplx hcd).of_le (by norm_num))).continuous
  obtain ⟨B₁, hB₁⟩ := hcont_d.bounded_above_of_compact_support hcs_d
  refine ⟨hcd, BOC.kernel_nonneg ha hab, hsupp, BOC.integral_kernel ha hab,
    (Real.pi * (1 / 16 : ℝ))⁻¹, max B₁ 0, by positivity, le_max_right _ _,
    BOC.kernel_le ha hab, fun u ↦ (hB₁ u).trans (le_max_left _ _)⟩

private lemma dbar_cplx_norm_le {α : ℂ → ℝ} {z : ℂ} :
    ‖dbar (BOC.cplx α) z‖ ≤ ‖fderiv ℝ α z‖ := by
  rw [dbar, BOC.fderiv_cplx]
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have h1 : ‖((fderiv ℝ α z 1 : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ α z‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; simpa using (fderiv ℝ α z).le_opNorm 1
  have hI : ‖I * ((fderiv ℝ α z I : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ α z‖ := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa using (fderiv ℝ α z).le_opNorm I
  calc ‖(1 / 2 : ℂ) * (((fderiv ℝ α z 1 : ℝ) : ℂ) + I * ((fderiv ℝ α z I : ℝ) : ℂ))‖
      = (1 / 2 : ℝ) * ‖((fderiv ℝ α z 1 : ℝ) : ℂ) + I * ((fderiv ℝ α z I : ℝ) : ℂ)‖ := by
        rw [norm_mul]; simp
    _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ α z‖ + ‖fderiv ℝ α z‖) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h1 hI)
    _ = ‖fderiv ℝ α z‖ := by ring

private lemma dbar_two_cplx_sub_conj_holo {φ : ℂ → ℝ} {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hφ : DifferentiableAt ℝ φ z) (hh : DifferentiableOn ℂ h U) :
    dbar (fun w ↦ 2 * (φ w : ℂ) - conj (h w)) z =
      2 * dbar (BOC.cplx (fun w ↦ φ w - (h w).re)) z := by
  have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (hU.mem_nhds hz)
  have hhR : DifferentiableAt ℝ h z := hh_at.restrictScalars ℝ
  have hconjR : DifferentiableAt ℝ (fun w ↦ conj (h w)) z := BOC.differentiableAt_conj hhR
  have hcφ : DifferentiableAt ℝ (BOC.cplx φ) z := ofRealCLM.differentiableAt.comp z hφ
  have hc2φ : DifferentiableAt ℝ (fun w ↦ 2 * (φ w : ℂ)) z := hcφ.const_mul 2
  have hre : BOC.cplx (fun w ↦ (h w).re) = fun w ↦ (1 / 2 : ℂ) * (h w + conj (h w)) := by
    ext w; apply Complex.ext
    · simp [BOC.cplx]; ring
    · simp [BOC.cplx]
  have hreR : DifferentiableAt ℝ (BOC.cplx (fun w ↦ (h w).re)) z := by
    rw [hre]; exact (hhR.add hconjR).const_mul _
  have hcsub : BOC.cplx (fun w ↦ φ w - (h w).re) =
      fun w ↦ BOC.cplx φ w - BOC.cplx (fun u ↦ (h u).re) w := by ext w; simp [BOC.cplx]
  rw [dbar_eq_boc_dbar, dbar_eq_boc_dbar, BOC.dbar_sub hc2φ hconjR,
    show (fun w ↦ 2 * (φ w : ℂ)) = fun w ↦ 2 * BOC.cplx φ w from rfl,
    BOC.dbar_const_mul 2 hcφ, BOC.dbar_conj hhR, hcsub, BOC.dbar_sub hcφ hreR, hre,
    show (fun w ↦ (1 / 2 : ℂ) * (h w + conj (h w))) =
      fun w ↦ (1 / 2 : ℂ) * ((h + fun u ↦ conj (h u)) w) from rfl,
    BOC.dbar_const_mul _ (hhR.add hconjR),
    show (h + fun u ↦ conj (h u)) = fun w ↦ h w + conj (h w) from rfl,
    BOC.dbar_add hhR hconjR, BOC.dbar_eq_zero_of_differentiableAt hh_at, BOC.dbar_conj hhR]
  ring

private lemma local_reproducing_integral {f h : ℂ → ℂ} {ζ₀ : ℂ}
    (hf : Differentiable ℂ f) (hh : DifferentiableOn ℂ h (ball ζ₀ 2)) (hh₀ : h ζ₀ = 0) :
    ∫ w, (peakKernel (w - ζ₀) : ℂ) * (f w * Complex.exp (-h w)) = f ζ₀ := by
  have ⟨hpk_cd, _, hpk_supp, hpk_int, _⟩ := peakKernel_props
  let F : ℂ → ℂ := fun w ↦ f w * Complex.exp (-h w)
  have hF_diff : DifferentiableOn ℂ F (ball ζ₀ 2) := hf.differentiableOn.mul hh.neg.cexp
  let Gint : ℂ → ℂ := fun w ↦ (peakKernel (w - ζ₀) : ℂ) * F w
  have hG_supp : ∀ w ∉ ball ζ₀ 1, Gint w = 0 := fun w hw ↦ by
    have h1 : 1 ≤ dist w ζ₀ := not_lt.mp (by simpa [mem_ball] using hw)
    simp [Gint, hpk_supp (w - ζ₀) (by rw [← dist_eq_norm]; linarith)]
  have hG_int_ball : IntegrableOn Gint (ball ζ₀ 1) := by
    have hcs : ContinuousOn Gint (closedBall ζ₀ 1) :=
      (Complex.continuous_ofReal.comp (hpk_cd.continuous.comp
        (continuous_id.sub continuous_const))).continuousOn.mul
        (hF_diff.continuousOn.mono (closedBall_subset_ball (by norm_num)))
    exact (hcs.integrableOn_compact (isCompact_closedBall ζ₀ 1)).mono_set ball_subset_closedBall
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG_supp,
    BOC.setIntegral_ball_eq_intervalIntegral_circleAverage ζ₀ zero_le_one hG_int_ball]
  let ρ : ℝ → ℝ := fun s ↦ BOC.planeProfile (1 / 16 : ℝ) (1 / 4 : ℝ) (s ^ 2) / Real.pi
  have hcircle : ∀ s ∈ uIcc (0 : ℝ) 1,
      (2 * Real.pi * s) • Real.circleAverage Gint ζ₀ s =
        (2 * Real.pi * s * ρ s : ℝ) • f ζ₀ := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have hsub : closedBall ζ₀ |s| ⊆ ball ζ₀ 2 := by
      rw [abs_of_nonneg hs.1]; exact closedBall_subset_ball (by linarith [hs.2])
    have hpk_sph : ∀ w ∈ sphere ζ₀ |s|, peakKernel (w - ζ₀) = ρ s := fun w hw ↦ by
      rw [mem_sphere, dist_eq_norm] at hw; simp only [peakKernel, BOC.kernel, ρ]; rw [hw, sq_abs]
    have hcongr : Real.circleAverage Gint ζ₀ s = Real.circleAverage ((ρ s : ℂ) • F) ζ₀ s :=
      Real.circleAverage_congr_sphere fun w hw ↦ by
        simp only [Gint, Pi.smul_apply, hpk_sph w hw, smul_eq_mul]
    rw [hcongr, Real.circleAverage_smul, (hF_diff.diffContOnCl_ball hsub).circleAverage]
    simp only [F, hh₀, neg_zero, Complex.exp_zero, mul_one, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc]; push_cast; ring
  rw [intervalIntegral.integral_congr hcircle, intervalIntegral.integral_smul_const]
  have hreal : (∫ s in (0 : ℝ)..1, (2 * Real.pi * s * ρ s : ℝ)) = 1 := by
    have hpi_int : IntegrableOn peakKernel (ball (0 : ℂ) 1) :=
      (hpk_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hpolar := BOC.setIntegral_ball_eq_intervalIntegral_circleAverage (0 : ℂ)
      zero_le_one hpi_int
    have hpk_1 : ∫ w in ball (0 : ℂ) 1, peakKernel w = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by
        rw [mem_ball, dist_zero_right, not_lt] at hw; exact hpk_supp w (by linarith))]
      exact hpk_int
    have hc_real : ∀ s ∈ uIcc (0 : ℝ) 1,
        (2 * Real.pi * s) • Real.circleAverage peakKernel (0 : ℂ) s = 2 * Real.pi * s * ρ s :=
      fun s hs ↦ by
        have h1 : Real.circleAverage peakKernel (0 : ℂ) s =
            Real.circleAverage (fun _ ↦ ρ s) (0 : ℂ) s :=
          Real.circleAverage_congr_sphere fun w hw ↦ by
            rw [mem_sphere, dist_zero_right] at hw; rw [uIcc_of_le zero_le_one] at hs
            simp only [peakKernel, BOC.kernel, ρ]; rw [hw, abs_of_nonneg hs.1]
        rw [h1, Real.circleAverage_const, smul_eq_mul]
    rw [hpk_1, intervalIntegral.integral_congr hc_real] at hpolar; exact hpolar.symm
  rw [hreal, one_smul]

private lemma lintegral_ball_sq_mul_exp_le {φ : ℂ → ℝ} {ζ₀ : ℂ} {M B : ℝ}
    {F : ℂ → ℂ} (hsupp : ∀ w ∉ ball ζ₀ 1, F w = 0)
    (hbd : ∀ w ∈ ball ζ₀ 1, ‖F w‖ ^ 2 * Real.exp (-2 * φ w) ≤
      B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :
    ∫⁻ w, ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.pi * B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) := by
  have hsupp' : Function.support
      (fun w ↦ ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w))) ⊆ ball ζ₀ 1 := fun w hw ↦ by
    by_contra hnw; exact hw (by simp [hsupp w hnw])
  rw [← setLIntegral_eq_of_support_subset hsupp']
  calc ∫⁻ w in ball ζ₀ 1, ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w))
      ≤ ∫⁻ _ in ball ζ₀ 1,
          ENNReal.ofReal (B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :=
        setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.ofReal_le_ofReal (hbd w hw)
    _ = ENNReal.ofReal (Real.pi * B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) := by
        rw [setLIntegral_const, BOC.volume_ball_complex ζ₀ zero_le_one, one_pow, mul_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### The peak function `G` and its `L²` bounds -/

/-- The peak function `G(w) = ρ(w - ζ₀) e^{2φ(w) - conj h(w)}` used to build the Bergman kernel
at `ζ₀`, where `h` is a local holomorphic approximation of `φ`. -/
private def peakG (φ : ℂ → ℝ) (h : ℂ → ℂ) (ζ₀ : ℂ) : ℂ → ℂ := fun w ↦
  (peakKernel (w - ζ₀) : ℂ) * Complex.exp (2 * (φ w : ℂ) - conj (h w))

/-- The peak function `G` vanishes outside `B(ζ₀, 1/2)`. -/
private lemma peakG_eq_zero {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ w : ℂ} (hw : w ∉ ball ζ₀ (1 / 2)) :
    peakG φ h ζ₀ w = 0 := by
  obtain ⟨-, -, hpk_supp, -⟩ := peakKernel_props
  simp [peakG, hpk_supp (w - ζ₀) (by simpa [mem_ball, dist_eq_norm] using hw)]

/-- The support of `G` lies in `B̄(ζ₀, 1/2)`. -/
private lemma tsupport_peakG_subset (φ : ℂ → ℝ) (h : ℂ → ℂ) (ζ₀ : ℂ) :
    tsupport (peakG φ h ζ₀) ⊆ closedBall ζ₀ (1 / 2) :=
  closure_minimal (fun _ hw ↦ by_contra fun hmem ↦
    hw (peakG_eq_zero fun hb ↦ hmem (ball_subset_closedBall hb))) isClosed_closedBall

/-- The peak function `G` is `C²`. -/
private lemma contDiff_peakG {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ : ℂ} (hφ : ContDiff ℝ 2 φ)
    (hh : DifferentiableOn ℂ h (ball ζ₀ 2)) : ContDiff ℝ 2 (peakG φ h ζ₀) := by
  have hpk_cd := peakKernel_props.1
  have h1 : ContDiffOn ℝ 2 (fun w ↦ (peakKernel (w - ζ₀) : ℂ)) (ball ζ₀ 2) :=
    ((Complex.ofRealCLM.contDiff.comp (hpk_cd.comp (contDiff_id.sub contDiff_const))).of_le
      (by norm_num)).contDiffOn
  have hhh : ContDiffOn ℝ 2 h (ball ζ₀ 2) := (hh.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hcφ : ContDiffOn ℝ 2 (fun w ↦ 2 * (φ w : ℂ)) (ball ζ₀ 2) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).contDiffOn
  exact BOC.contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
    (h1.mul (hcφ.sub (Complex.conjCLE.contDiff.comp_contDiffOn hhh)).cexp)
    ((tsupport_peakG_subset φ h ζ₀).trans (closedBall_subset_ball (by norm_num)))

/-- `∂̄G` vanishes outside `B(ζ₀, 1)`. -/
private lemma dbar_peakG_eq_zero {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ w : ℂ} (hw : w ∉ ball ζ₀ 1) :
    dbar (peakG φ h ζ₀) w = 0 :=
  BOC.dbar_eq_zero_of_notMem_tsupport fun ht ↦
    hw (closedBall_subset_ball (by norm_num) (tsupport_peakG_subset φ h ζ₀ ht))

/-- The modulus of `e^{2φ(w) - conj h(w)}` is `e^{2φ(w) - Re h(w)}`. -/
private lemma norm_cexp_two_sub_conj (φ : ℂ → ℝ) (h : ℂ → ℂ) (w : ℂ) :
    ‖Complex.exp (2 * (φ w : ℂ) - conj (h w))‖ = Real.exp (2 * φ w - (h w).re) := by
  rw [Complex.norm_exp, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
    mul_zero, sub_zero, conj_re]

/-- Pointwise bound `e^{2(2φ - Re h)} e^{-2φ} ≤ e^{384 M} e^{2φ(ζ₀)}` from the local
approximation `|φ - φ(ζ₀) - Re h| ≤ 192 M`. -/
private lemma exp_sq_mul_exp_neg_le {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ w : ℂ} {M : ℝ}
    (hval : |φ w - φ ζ₀ - (h w).re| ≤ 192 * M) :
    Real.exp (2 * φ w - (h w).re) ^ 2 * Real.exp (-2 * φ w) ≤
      Real.exp (384 * M) * Real.exp (2 * φ ζ₀) := by
  have := (abs_le.mp hval).2
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- `L²` bound for the peak function `G`. -/
private lemma lintegral_peakG_sq_le {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ : ℂ} {M B₀ : ℝ}
    (hB₀ : ∀ u, peakKernel u ≤ B₀) (hval : ∀ w ∈ ball ζ₀ 2, |φ w - φ ζ₀ - (h w).re| ≤ 192 * M) :
    ∫⁻ w, ENNReal.ofReal (‖peakG φ h ζ₀ w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.pi * B₀ ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) := by
  obtain ⟨-, hpk_nn, -⟩ := peakKernel_props
  refine (lintegral_sq_mul_exp_le_of_ball (c := ζ₀) (r := 1)
    (D := B₀ ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) zero_le_one
    (fun w hw ↦ peakG_eq_zero fun hb ↦ hw (ball_subset_ball (by norm_num) hb))
    fun w hw ↦ ?_).trans_eq (by rw [one_pow, mul_one]; congr 1; ring)
  rw [show ‖peakG φ h ζ₀ w‖ = ‖(peakKernel (w - ζ₀) : ℂ)‖ *
      ‖Complex.exp (2 * (φ w : ℂ) - conj (h w))‖ from norm_mul _ _, norm_cexp_two_sub_conj,
    mul_pow, mul_assoc, Complex.norm_real, Real.norm_of_nonneg (hpk_nn _)]
  calc peakKernel (w - ζ₀) ^ 2 * (Real.exp (2 * φ w - (h w).re) ^ 2 * Real.exp (-2 * φ w))
      ≤ B₀ ^ 2 * (Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :=
        mul_le_mul (pow_le_pow_left₀ (hpk_nn _) (hB₀ (w - ζ₀)) 2)
          (exp_sq_mul_exp_neg_le (hval w (ball_subset_ball (by norm_num) hw)))
          (by positivity) (by positivity)
    _ = _ := by ring

/-- Formula for `∂̄G` via the product rule. -/
private lemma dbar_peakG_eq {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ w : ℂ} (hφ : ContDiff ℝ 2 φ)
    (hh : DifferentiableOn ℂ h (ball ζ₀ 2)) (hw : w ∈ ball ζ₀ 2) :
    dbar (peakG φ h ζ₀) w = (dbar (BOC.cplx peakKernel) (w - ζ₀) +
      (peakKernel (w - ζ₀) : ℂ) * dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w) *
      Complex.exp (2 * (φ w : ℂ) - conj (h w)) := by
  have hpk_cd := peakKernel_props.1
  have hpkR : DifferentiableAt ℝ (fun u ↦ (peakKernel (u - ζ₀) : ℂ)) w :=
    ((Complex.ofRealCLM.contDiff.comp (hpk_cd.comp
      (contDiff_id.sub contDiff_const))).differentiable (by simp)) w
  have hhR : DifferentiableAt ℝ h w :=
    (hh.differentiableAt (isOpen_ball.mem_nhds hw)).restrictScalars ℝ
  have hφR : DifferentiableAt ℝ φ w := (hφ.differentiable (by simp)) w
  have hexp_argR : DifferentiableAt ℝ (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w :=
    ((ofRealCLM.differentiableAt.comp w hφR).const_mul 2).sub (BOC.differentiableAt_conj hhR)
  rw [dbar_eq_boc_dbar, show peakG φ h ζ₀ = fun u ↦ (peakKernel (u - ζ₀) : ℂ) *
      Complex.exp (2 * (φ u : ℂ) - conj (h u)) from rfl,
    BOC.dbar_mul hpkR hexp_argR.cexp, BOC.dbar_cexp hexp_argR, ← dbar_eq_boc_dbar,
    ← dbar_eq_boc_dbar, show dbar (fun u ↦ (peakKernel (u - ζ₀) : ℂ)) w =
      BOC.dbar (fun u ↦ BOC.cplx peakKernel (u - ζ₀)) w from rfl,
    BOC.dbar_comp_sub (BOC.cplx peakKernel) ζ₀ w,
    show BOC.dbar (BOC.cplx peakKernel) (w - ζ₀) = dbar (BOC.cplx peakKernel) (w - ζ₀) from rfl]
  ring

/-- `L²` bound for `∂̄G`. -/
private lemma lintegral_dbar_peakG_sq_le {φ : ℂ → ℝ} {h : ℂ → ℂ} {ζ₀ : ℂ} {M B₀ B₁ : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hh : DifferentiableOn ℂ h (ball ζ₀ 2)) (hB₀ : 0 ≤ B₀)
    (hB₀_le : ∀ u, peakKernel u ≤ B₀) (hB₁_le : ∀ u, ‖dbar (BOC.cplx peakKernel) u‖ ≤ B₁)
    (hval : ∀ w ∈ ball ζ₀ 2, |φ w - φ ζ₀ - (h w).re| ≤ 192 * M)
    (hgrad : ∀ w ∈ ball ζ₀ 2, ‖fderiv ℝ (fun u ↦ φ u - (h u).re) w‖ ≤ 48 * M) :
    ∫⁻ w, ENNReal.ofReal (‖dbar (peakG φ h ζ₀) w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.pi * (B₁ + B₀ * (96 * M)) ^ 2 * Real.exp (384 * M) *
        Real.exp (2 * φ ζ₀)) := by
  obtain ⟨-, hpk_nn, -⟩ := peakKernel_props
  refine (lintegral_sq_mul_exp_le_of_ball (c := ζ₀) (r := 1)
    (D := (B₁ + B₀ * (96 * M)) ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) zero_le_one
    (fun w hw ↦ dbar_peakG_eq_zero hw) fun w hw ↦ ?_).trans_eq
    (by rw [one_pow, mul_one]; congr 1; ring)
  have hw2 : w ∈ ball ζ₀ 2 := ball_subset_ball (by norm_num) hw
  have hdbar_arg : ‖dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w‖ ≤ 96 * M := by
    rw [dbar_two_cplx_sub_conj_holo isOpen_ball hw2 ((hφ.differentiable (by simp)) w) hh,
      norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖dbar (BOC.cplx (fun u ↦ φ u - (h u).re)) w‖
        ≤ 2 * ‖fderiv ℝ (fun u ↦ φ u - (h u).re) w‖ := by gcongr; exact dbar_cplx_norm_le
      _ ≤ 2 * (48 * M) := by gcongr; exact hgrad w hw2
      _ = 96 * M := by ring
  have hfac_norm : ‖dbar (BOC.cplx peakKernel) (w - ζ₀) +
      (peakKernel (w - ζ₀) : ℂ) * dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w‖ ≤
      B₁ + B₀ * (96 * M) := by
    refine (norm_add_le _ _).trans (add_le_add (hB₁_le _) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpk_nn _)]
    exact mul_le_mul (hB₀_le _) hdbar_arg (norm_nonneg _) hB₀
  rw [dbar_peakG_eq hφ hh hw2, norm_mul, norm_cexp_two_sub_conj, mul_pow, mul_assoc]
  calc ‖dbar (BOC.cplx peakKernel) (w - ζ₀) +
          (peakKernel (w - ζ₀) : ℂ) * dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w‖ ^ 2 *
          (Real.exp (2 * φ w - (h w).re) ^ 2 * Real.exp (-2 * φ w))
      ≤ (B₁ + B₀ * (96 * M)) ^ 2 * (Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfac_norm 2)
          (exp_sq_mul_exp_neg_le (hval w hw2)) (by positivity) (by positivity)
    _ = _ := by ring

/-! ### Correcting the peak function -/

/-- Correcting `G` by a solution `u` of `∂̄u = ∂̄G` with finite weighted `L²` norm gives an entire
function `H = G - u` with controlled Fock norm. -/
private lemma exists_corrected_peak {φ : ℂ → ℝ} {G u : ℂ → ℂ} {a b : ℝ} (hφ : Continuous φ)
    (hG_cd : ContDiff ℝ 2 G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu_sol : IsWeakDbarSol univ u (dbar G))
    (hG_int : ∫⁻ w, ENNReal.ofReal (‖G w‖ ^ 2 * Real.exp (-2 * φ w)) ≤ ENNReal.ofReal a)
    (hu_int : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) ≤ ENNReal.ofReal b) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ᵐ w ∂volume, H w = G w - u w) ∧
      fockNorm φ 2 H ≤ ENNReal.ofReal (Real.sqrt a + Real.sqrt b) := by
  have hG_sol : IsWeakDbarSol univ G (dbar G) :=
    (isWeakDbarSol_iff_boc _ _ _).mpr
      (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ (hG_cd.of_le (by norm_num)).contDiffOn)
  have hGu_sol : BOC.IsWeakDbarSol univ (G - u) 0 := by
    simpa only [sub_self] using BOC.IsWeakDbarSol.sub
      ((isWeakDbarSol_iff_boc _ _ _).mp hG_sol) ((isWeakDbarSol_iff_boc _ _ _).mp hu_sol)
  obtain ⟨H, hH_diff, hH_ae⟩ := BOC.IsWeakDbarSol.exists_holomorphic isOpen_univ hGu_sol
  rw [Measure.restrict_univ] at hH_ae
  have hu_meas : AEStronglyMeasurable u volume :=
    hu_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  refine ⟨H, differentiableOn_univ.mp hH_diff, hH_ae.mono fun w hw ↦ hw.symm, ?_⟩
  have hH_lp_hae : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume]
      (fun w ↦ G w * (Real.exp (-φ w) : ℂ)) - (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) := by
    filter_upwards [hH_ae] with w hw; simp only [Pi.sub_apply] at hw ⊢; rw [← hw]; ring
  have hG_norm := eLpNorm_mul_exp_two_le_ofReal_sqrt hφ hG_cd.continuous.aestronglyMeasurable
    ha hG_int
  have hu_norm := eLpNorm_mul_exp_two_le_ofReal_sqrt hφ hu_meas hb hu_int
  simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  rw [eLpNorm_congr_ae hH_lp_hae]
  calc eLpNorm ((fun w ↦ G w * (Real.exp (-φ w) : ℂ)) -
          (fun w ↦ u w * (Real.exp (-φ w) : ℂ))) 2 volume
      ≤ eLpNorm (fun w ↦ G w * (Real.exp (-φ w) : ℂ)) 2 volume +
          eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume := eLpNorm_sub_le one_le_two
    _ ≤ ENNReal.ofReal (Real.sqrt a) + ENNReal.ofReal (Real.sqrt b) := add_le_add hG_norm hu_norm
    _ = _ := (ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm

/-- The peak function `G` reproduces holomorphic functions at `ζ₀` against the weight `e^{-2φ}`. -/
private lemma peakG_reproducing {φ : ℂ → ℝ} {h f : ℂ → ℂ} {ζ₀ : ℂ}
    (hh : DifferentiableOn ℂ h (ball ζ₀ 2)) (hh₀ : h ζ₀ = 0) (hf : Differentiable ℂ f) :
    ∫ w, f w * conj (peakG φ h ζ₀ w) * (Real.exp (-2 * φ w) : ℂ) = f ζ₀ := by
  have heq : (fun w ↦ f w * conj (peakG φ h ζ₀ w) * (Real.exp (-2 * φ w) : ℂ)) =
      fun w ↦ (peakKernel (w - ζ₀) : ℂ) * (f w * Complex.exp (-h w)) := by
    ext w
    simp only [peakG, map_mul, Complex.conj_ofReal, map_sub, conj_conj, ← Complex.exp_conj,
      map_ofNat]
    have hex : Complex.exp (2 * (φ w : ℂ) - h w) * (Real.exp (-2 * φ w) : ℂ) =
        Complex.exp (-h w) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    calc f w * ((peakKernel (w - ζ₀) : ℂ) * Complex.exp (2 * (φ w : ℂ) - h w)) *
          (Real.exp (-2 * φ w) : ℂ)
        = (peakKernel (w - ζ₀) : ℂ) * (f w *
            (Complex.exp (2 * (φ w : ℂ) - h w) * (Real.exp (-2 * φ w) : ℂ))) := by ring
      _ = (peakKernel (w - ζ₀) : ℂ) * (f w * Complex.exp (-h w)) := by rw [hex]
  rw [heq]; exact local_reproducing_integral hf hh hh₀

/-- The corrected peak `H = G - u` reproduces the value at `ζ₀` on the Fock space `𝓕²_φ`. -/
private lemma reproducing_corrected_peak {φ : ℂ → ℝ} {G u H : ℂ → ℂ} {ζ₀ : ℂ} {b : ℝ}
    (hφ : Continuous φ) (hG_cont : Continuous G) (hG_ts : tsupport G ⊆ closedBall ζ₀ (1 / 2))
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_int : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) ≤ ENNReal.ofReal b)
    (hH_ae : ∀ᵐ w ∂volume, H w = G w - u w)
    (hu_orth : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0)
    (hG_rep : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∫ w, f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ) = f ζ₀)
    {f : ℂ → ℂ} (hf : MemFock φ 2 f) :
    ∫ w, f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ) = f ζ₀ := by
  have hu_lp := (memLp_two_mul_exp_iff hφ hu_meas).mpr (hu_int.trans_lt ENNReal.ofReal_lt_top)
  have hf_lp := fockRep_memLp hφ hf
  have hi_G : Integrable (fun w ↦ f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ)) :=
    ((hf.1.continuous.mul (Complex.conjCLE.continuous.comp hG_cont)).mul
      (Complex.continuous_ofReal.comp
        (hφ.const_mul (-2)).rexp)).integrable_of_hasCompactSupport
      (((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ζ₀ (1 / 2))
        fun w hw ↦ hG_ts (subset_tsupport G hw)).comp_left
        Complex.conjCLE.map_zero).mul_left.mul_right)
  have hi_u : Integrable (fun w ↦ f w * conj (u w) * (Real.exp (-2 * φ w) : ℂ)) := by
    have hu_conj_lp : MemLp (fun w ↦ conj (u w) * (Real.exp (-φ w) : ℂ)) 2 volume := by
      have h1 : AEStronglyMeasurable (fun w ↦ conj (u w) * (Real.exp (-φ w) : ℂ)) volume :=
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hu_meas).mul
          (Complex.continuous_ofReal.comp hφ.neg.rexp).aestronglyMeasurable
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        ((eLpNorm_mono h1 fun w ↦ by simp).trans_lt hu_lp.eLpNorm_lt_top)
    exact (hf_lp.integrable_mul hu_conj_lp).congr (.of_forall fun w ↦ by
      dsimp only [Pi.mul_apply]
      rw [show f w * (Real.exp (-φ w) : ℂ) * (conj (u w) * (Real.exp (-φ w) : ℂ)) =
          f w * conj (u w) * ((Real.exp (-φ w) * Real.exp (-φ w) : ℝ) : ℂ) by push_cast; ring,
        ← Real.exp_add]
      congr 3; ring)
  have hconj_H : (fun w ↦ f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ)) =ᵐ[volume]
      (fun w ↦ f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ) -
        f w * conj (u w) * (Real.exp (-2 * φ w) : ℂ)) := by
    filter_upwards [hH_ae] with w hw; rw [hw, map_sub]; ring
  have hu_orth' : ∫ w, f w * conj (u w) * (Real.exp (-2 * φ w) : ℂ) = 0 := by
    have h0 := congrArg conj (hu_orth f hf)
    rw [← integral_conj] at h0
    simp only [map_zero, map_mul, conj_conj, Complex.conj_ofReal] at h0
    rw [← h0]; exact integral_congr_ae (.of_forall fun w ↦ by ring)
  rw [integral_congr_ae hconj_H, integral_sub hi_G hi_u, hG_rep f hf.1, hu_orth', sub_zero]

/-- Pointwise bound for the corrected peak: near `ζ₀` from its Fock norm, far from `ζ₀` from the
exponential decay of the correction `u`. -/
private lemma norm_corrected_peak_le {φ : ℂ → ℝ} {G u H : ℂ → ℂ} {ζ₀ z : ℂ}
    {ε C_pt X Y : ℝ} (hpt : LocalL2PointBound φ C_pt) (hC : 0 < C_pt) (hε : 0 < ε)
    (hY : 0 ≤ Y) (hYX : Y ≤ X) (hφ : Continuous φ) (hH_diff : Differentiable ℂ H)
    (hH_ae : ∀ᵐ w ∂volume, H w = G w - u w)
    (hH_norm : fockNorm φ 2 H ≤ ENNReal.ofReal (X * Real.exp (φ ζ₀)))
    (hG_supp : ∀ w ∉ ball ζ₀ (1 / 2), G w = 0) (hu_meas : AEStronglyMeasurable u volume)
    (hu_decay : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) ≤
      ENNReal.ofReal (Y ^ 2 * Real.exp (2 * φ ζ₀))) :
    ‖H z‖ ≤ C_pt * Real.exp (2 * ε) * X * Real.exp (φ z + φ ζ₀ - ε * dist z ζ₀) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hexp_z : ‖H z‖ = (‖H z‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  by_cases hdist : dist z ζ₀ < 2
  · have h3 : ‖H z‖ * Real.exp (-φ z) ≤ C_pt * (X * Real.exp (φ ζ₀)) :=
      norm_mul_exp_le_of_eLpNorm_le hpt hC.le (by positivity) hH_diff.differentiableOn
        (G := fun w ↦ H w * (Real.exp (-φ w) : ℂ)) Filter.EventuallyEq.rfl
        (by simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte] at hH_norm
            exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hH_norm)
    have hexp_dist : 1 ≤ Real.exp (2 * ε) * Real.exp (-ε * dist z ζ₀) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hε.le, hdist]
    calc ‖H z‖ = (‖H z‖ * Real.exp (-φ z)) * Real.exp (φ z) := hexp_z
      _ ≤ (C_pt * (X * Real.exp (φ ζ₀))) * Real.exp (φ z) := by gcongr
      _ ≤ (C_pt * (X * Real.exp (φ ζ₀))) * Real.exp (φ z) *
            (Real.exp (2 * ε) * Real.exp (-ε * dist z ζ₀)) := by
          nth_rw 1 [← mul_one ((C_pt * (X * Real.exp (φ ζ₀))) * Real.exp (φ z))]; gcongr
      _ = _ := by simp only [neg_mul, sub_eq_add_neg, Real.exp_add]; ring
  · rw [not_lt] at hdist
    have hae_ball : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
        fun w ↦ (fun w ↦ -u w) w * (Real.exp (-φ w) : ℂ) := by
      filter_upwards [ae_restrict_of_ae hH_ae, ae_restrict_mem measurableSet_ball] with w hw hwb
      rw [hw, hG_supp w (fun hb ↦ by
        have := dist_triangle z w ζ₀; rw [mem_ball] at hwb hb; rw [dist_comm z w] at this
        linarith), zero_sub]
    have hdecay' : ∫⁻ w, ENNReal.ofReal (‖-u w‖ ^ 2 *
        Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) ≤
          ENNReal.ofReal (Y ^ 2 * Real.exp (2 * φ ζ₀)) := by
      simpa only [norm_neg] using hu_decay
    have h3 := norm_mul_exp_neg_le_of_far_decay hpt hC.le hε.le (by positivity) hφ hu_meas.neg
      hdecay'
      hH_diff.differentiableOn hae_ball
    have hsq : Real.sqrt (Y ^ 2 * Real.exp (2 * φ ζ₀)) = Y * Real.exp (φ ζ₀) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hY, sqrt_exp_two]
    rw [hsq] at h3
    calc ‖H z‖ = (‖H z‖ * Real.exp (-φ z)) * Real.exp (φ z) := hexp_z
      _ ≤ (C_pt * (Real.exp (ε - ε * dist z ζ₀) * (Y * Real.exp (φ ζ₀)))) * Real.exp (φ z) := by
          gcongr
      _ ≤ (C_pt * (Real.exp (2 * ε - ε * dist z ζ₀) * (X * Real.exp (φ ζ₀)))) *
            Real.exp (φ z) := by
          have : Real.exp (ε - ε * dist z ζ₀) ≤ Real.exp (2 * ε - ε * dist z ζ₀) :=
            Real.exp_le_exp.mpr (by linarith)
          gcongr
      _ = _ := by
          rw [show 2 * ε - ε * dist z ζ₀ = 2 * ε + (-ε * dist z ζ₀) by ring,
            show φ z + φ ζ₀ - ε * dist z ζ₀ = φ z + φ ζ₀ + (-ε * dist z ζ₀) by ring,
            Real.exp_add, Real.exp_add, Real.exp_add]
          ring

private lemma theoremB_contDiff (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  obtain ⟨C_DB, ε, hC_DB, hε, hDB⟩ := delin_berndtsson_decay_aux m M 1 hm hmM one_pos
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_local_pointwise_bound M 1 (hm.trans_le hmM) one_pos le_rfl
  obtain ⟨-, -, -, -, B₀, B₁, hB₀, -, hB₀_le, hB₁_le⟩ := peakKernel_props
  set A₁ : ℝ := Real.pi * B₀ ^ 2 * Real.exp (384 * M)
  set A₂ : ℝ := Real.pi * (B₁ + B₀ * (96 * M)) ^ 2 * Real.exp (384 * M)
  set X : ℝ := Real.sqrt A₁ + Real.sqrt (C_DB * A₂)
  have hA₁ : 0 < A₁ := by positivity
  refine ⟨C_pt * Real.exp (2 * ε) * X, ε, by positivity, hε, fun φ hφ hφ_lap ↦ ?_⟩
  have hbw := isBoundedLapWeight_of_contDiff hφ hm hmM hφ_lap
  obtain ⟨K, hK⟩ := exists_isBergmanKernel hbw
  refine ⟨K, hK, fun z ζ₀ ↦ ?_⟩
  have hM_lap : ∀ w ∈ ball ζ₀ 3, |paperLap φ w| ≤ M := fun w _ ↦
    abs_le.mpr ⟨by linarith [(hφ_lap w).1, hm], (hφ_lap w).2⟩
  obtain ⟨h, hh, hh₀, hh_val, hh_grad⟩ := exists_local_holo_approx_deriv (φ := φ) (a := ζ₀)
    (R := 2) (R' := 3) (M := M) (by norm_num) (by norm_num) hφ.contDiffOn hM_lap
  have hh_val' : ∀ w ∈ ball ζ₀ 2, |φ w - φ ζ₀ - (h w).re| ≤ 192 * M := fun w hw ↦ by
    simpa only [show (32 : ℝ) * M * 2 * 3 = 192 * M by ring] using hh_val w hw
  have hh_grad' : ∀ w ∈ ball ζ₀ 2, ‖fderiv ℝ (fun u ↦ φ u - (h u).re) w‖ ≤ 48 * M :=
    fun w hw ↦ by simpa only [show (16 : ℝ) * M * 3 = 48 * M by ring] using hh_grad w hw
  have hG_cd := contDiff_peakG hφ hh
  have hg_cd : ContDiff ℝ 1 (dbar (peakG φ h ζ₀)) := by
    rw [show dbar (peakG φ h ζ₀) = BOC.dbar (peakG φ h ζ₀) from rfl]
    exact BOC.contDiff_dbar (hG_cd.of_le (by norm_num))
  have hG_int := lintegral_peakG_sq_le hB₀_le hh_val'
  have hg_int := lintegral_dbar_peakG_sq_le hφ hh hB₀.le hB₀_le hB₁_le hh_val' hh_grad'
  obtain ⟨u, hu_sol, hu_orth, hu_decay⟩ := hDB φ hφ hφ_lap ζ₀ (dbar (peakG φ h ζ₀))
    hg_cd.continuous.aestronglyMeasurable (fun w hw ↦ dbar_peakG_eq_zero hw)
    (hg_int.trans_lt ENNReal.ofReal_lt_top)
  have hu_decay' : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) ≤
      ENNReal.ofReal (C_DB * A₂ * Real.exp (2 * φ ζ₀)) := by
    refine hu_decay.trans ?_
    calc ENNReal.ofReal C_DB * ∫⁻ w, ENNReal.ofReal (‖dbar (peakG φ h ζ₀) w‖ ^ 2 *
          Real.exp (-2 * φ w))
        ≤ ENNReal.ofReal C_DB * ENNReal.ofReal (A₂ * Real.exp (2 * φ ζ₀)) := by gcongr
      _ = ENNReal.ofReal (C_DB * A₂ * Real.exp (2 * φ ζ₀)) := by
          rw [← ENNReal.ofReal_mul hC_DB.le]; congr 1; ring
  have hu_int : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (C_DB * A₂ * Real.exp (2 * φ ζ₀)) := by
    refine (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_).trans hu_decay'
    have hexp : Real.exp (-2 * φ w) ≤ Real.exp (-2 * φ w + 2 * ε * dist w ζ₀) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg hε.le (dist_nonneg : 0 ≤ dist w ζ₀)])
    gcongr
  have hu_meas : AEStronglyMeasurable u volume :=
    hu_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  obtain ⟨H, hH_diff, hH_ae, hH_norm'⟩ := exists_corrected_peak hφ.continuous hG_cd
    (a := A₁ * Real.exp (2 * φ ζ₀)) (b := C_DB * A₂ * Real.exp (2 * φ ζ₀)) (by positivity)
    (by positivity) hu_sol hG_int hu_int
  have hH_norm : fockNorm φ 2 H ≤ ENNReal.ofReal (X * Real.exp (φ ζ₀)) := by
    have e1 : Real.sqrt (A₁ * Real.exp (2 * φ ζ₀)) = Real.sqrt A₁ * Real.exp (φ ζ₀) := by
      rw [Real.sqrt_mul hA₁.le, sqrt_exp_two]
    have e2 : Real.sqrt (C_DB * A₂ * Real.exp (2 * φ ζ₀)) =
        Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀) := by
      rw [Real.sqrt_mul (by positivity), sqrt_exp_two]
    refine hH_norm'.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [e1, e2]; simp only [X]; ring
  have hH_mem : MemFock φ 2 H := ⟨hH_diff, hH_norm.trans_lt ENNReal.ofReal_lt_top⟩
  have hH_eq_K : H = fun w ↦ K w ζ₀ := by
    refine memFock_eq_of_rep_eq hφ.continuous hH_mem (hK.1 ζ₀) fun f hf ↦ ?_
    rw [reproducing_corrected_peak hφ.continuous hG_cd.continuous
      (tsupport_peakG_subset φ h ζ₀) hu_meas hu_int hH_ae hu_orth
      (fun f hf ↦ peakG_reproducing hh hh₀ hf) hf, hK.2.2 f hf ζ₀]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [hK.2.1 ζ₀ w]; ring
  rw [← congrFun hH_eq_K z]
  exact norm_corrected_peak_le (hpt φ _ m hbw 2 one_le_two ENNReal.ofNat_ne_top) hC_pt hε
    (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hφ.continuous hH_diff
    hH_ae hH_norm (fun w hw ↦ peakG_eq_zero hw) hu_meas
    (by rwa [Real.sq_sqrt (by positivity)])

/-! ### Passing from `C²` weights to general bounded-Laplacian weights -/

/-- Smooth approximations `ψ_n ↓ φ` with `m ≤ Δψ_n ≤ M`, `0 ≤ ψ_n - φ ≤ M`, converging locally
uniformly. -/
private lemma exists_smooth_approx_seq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ ψ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n w, m ≤ paperLap (ψ n) w ∧ paperLap (ψ n) w ≤ M) ∧
      (∀ n w, 0 ≤ ψ n w - φ w ∧ ψ n w - φ w ≤ M) ∧ TendstoLocallyUniformly ψ φ atTop := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hex : ∀ n, ∃ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ w, m ≤ paperLap ψ w ∧ paperLap ψ w ≤ M) ∧
      (∀ w, 0 ≤ ψ w - φ w ∧ ψ w - φ w ≤ M * δ n ^ 2) := fun n ↦ by
    obtain ⟨ψ, h1, h2, _, h3, _, _⟩ := exists_smooth_mollification hφ (by positivity : 0 < δ n)
    exact ⟨ψ, h1, h2, h3⟩
  choose ψ hψ_cd hψ_lap hψ_sub using hex
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_le1 : ∀ n, δ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity)
  refine ⟨ψ, hψ_cd, hψ_lap, fun n w ↦ ⟨(hψ_sub n w).1, ?_⟩, ?_⟩
  · have hsq : δ n ^ 2 ≤ 1 := by nlinarith [hδ_le1 n, show (0 : ℝ) ≤ δ n by positivity]
    exact (hψ_sub n w).2.trans (mul_le_of_le_one_right (hφ.hm.trans_le hφ.hmM).le hsq)
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro S _; rw [Metric.tendstoUniformlyOn_iff]; intro r hr
    have hlim : Tendsto (fun n ↦ M * δ n ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hδ0.pow 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hr))
    refine eventually_atTop.mpr ⟨N, fun n hn w _ ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hψ_sub n w).1]
    exact (hψ_sub n w).2.trans_lt (hN n hn)

/-- Kernel bounds pass to the locally uniform limit. -/
private lemma norm_le_of_tendsto_kernel_bd {φ : ℂ → ℝ} {ψ : ℕ → ℂ → ℝ}
    {Kn : ℕ → ℂ → ℂ → ℂ} {σ : ℕ → ℕ} {H : ℂ → ℂ} {ζ : ℂ} {C_B ε : ℝ}
    (hψ_unif : TendstoLocallyUniformly ψ φ atTop) (hσ_mono : StrictMono σ)
    (hH_loc : TendstoLocallyUniformly (fun j z ↦ Kn (σ j) z ζ) H atTop)
    (hKn_bd : ∀ n z w, ‖Kn n z w‖ ≤ C_B * Real.exp (ψ n z + ψ n w - ε * dist z w)) (z : ℂ) :
    ‖H z‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  have h_lhs : Tendsto (fun j ↦ ‖Kn (σ j) z ζ‖) atTop (𝓝 ‖H z‖) :=
    (hH_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).norm
  have h_rhs : Tendsto (fun j ↦ C_B * Real.exp (ψ (σ j) z + ψ (σ j) ζ - ε * dist z ζ))
      atTop (𝓝 (C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))) := by
    have hz := (hψ_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).comp
      hσ_mono.tendsto_atTop
    have hζ := (hψ_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ζ)).comp
      hσ_mono.tendsto_atTop
    exact tendsto_const_nhds.mul ((hz.add hζ).sub_const _).rexp
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun j ↦ hKn_bd (σ j) z ζ)

/-- An entire function with Gaussian-type decay `|H(w)| ≤ C e^{φ(w) + φ(ζ) - ε|w - ζ|}` lies in
`𝓕²_φ`. -/
private lemma memFock_two_of_exp_decay {φ : ℂ → ℝ} {H : ℂ → ℂ} {ζ : ℂ} {C_B ε : ℝ}
    (hφ : Continuous φ) (hε : 0 < ε) (hH_diff : Differentiable ℂ H)
    (hH_bd : ∀ z, ‖H z‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ)) : MemFock φ 2 H := by
  refine ⟨hH_diff, ?_⟩
  simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  have hlt : eLpNorm (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) 2 volume ^ 2 < ∞ := by
    rw [eLpNorm_two_sq_eq_lintegral hφ hH_diff.continuous.aestronglyMeasurable]
    calc ∫⁻ w, ENNReal.ofReal (‖H w‖ ^ 2 * Real.exp (-2 * φ w))
        ≤ ∫⁻ w, ENNReal.ofReal (C_B ^ 2 * Real.exp (2 * φ ζ)) *
            ENNReal.ofReal (Real.exp (-(2 * ε) * dist w ζ)) := by
          refine lintegral_mono fun w ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hH_bd w) 2
          calc ‖H w‖ ^ 2 * Real.exp (-2 * φ w)
              ≤ (C_B * Real.exp (φ w + φ ζ - ε * dist w ζ)) ^ 2 * Real.exp (-2 * φ w) := by
                gcongr
            _ = C_B ^ 2 * (Real.exp (φ w + φ ζ - ε * dist w ζ) *
                  Real.exp (φ w + φ ζ - ε * dist w ζ) * Real.exp (-2 * φ w)) := by ring
            _ = C_B ^ 2 * Real.exp (2 * φ ζ) * Real.exp (-(2 * ε) * dist w ζ) := by
                rw [← Real.exp_add, ← Real.exp_add, mul_assoc (C_B ^ 2), ← Real.exp_add]
                congr 2; ring
      _ = ENNReal.ofReal (C_B ^ 2 * Real.exp (2 * φ ζ)) *
            ∫⁻ w, ENNReal.ofReal (Real.exp (-(2 * ε) * dist w ζ)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := by
          rw [lintegral_exp_neg_mul_dist ζ (by positivity)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hlt; exact lt_irrefl ∞ hlt

/-- Dominated convergence: if the kernels `K_n(·, ζ)` for the approximating weights `ψ_n` reproduce
`f` and converge locally uniformly to `H`, then `H` reproduces `f` for `φ`. -/
private lemma tendsto_integral_kernel_rep {φ : ℂ → ℝ} {ψ : ℕ → ℂ → ℝ} {Kn : ℕ → ℂ → ℂ → ℂ}
    {σ : ℕ → ℕ} {H f : ℂ → ℂ} {ζ : ℂ} {C_B ε M B_f : ℝ} (hC_B : 0 ≤ C_B) (hε : 0 < ε)
    (hf : Continuous f)
    (hψ_cont : ∀ n, Continuous (ψ n)) (hψ_unif : TendstoLocallyUniformly ψ φ atTop)
    (hσ_mono : StrictMono σ) (hKn_cont : ∀ n, Continuous fun z ↦ Kn n z ζ)
    (hKn_bd : ∀ n z w, ‖Kn n z w‖ ≤ C_B * Real.exp (ψ n z + ψ n w - ε * dist z w))
    (hH_loc : TendstoLocallyUniformly (fun j z ↦ Kn (σ j) z ζ) H atTop)
    (hM_sub : ∀ n w, 0 ≤ ψ n w - φ w ∧ ψ n w - φ w ≤ M)
    (hf_bd : ∀ w, ‖f w‖ * Real.exp (-φ w) ≤ B_f)
    (hF_int_val : ∀ j, ∫ w, f w * conj (Kn (σ j) w ζ) * (Real.exp (-2 * ψ (σ j) w) : ℂ) = f ζ) :
    ∫ w, f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ) = f ζ := by
  set bound : ℂ → ℝ := fun w ↦ C_B * Real.exp (φ ζ + M) * B_f * Real.exp (-ε * dist w ζ)
  have hbound_int : Integrable bound := by
    have h1 : ∫⁻ w, ENNReal.ofReal (Real.exp (-ε * dist w ζ)) < ∞ := by
      rw [lintegral_exp_neg_mul_dist ζ hε]; exact ENNReal.ofReal_lt_top
    exact (Integrable.const_mul ⟨(Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.dist continuous_const))).aestronglyMeasurable,
      by simpa [hasFiniteIntegral_iff_norm, Real.norm_of_nonneg (Real.exp_pos _).le] using h1⟩ _)
  let F : ℕ → ℂ → ℂ := fun j w ↦ f w * conj (Kn (σ j) w ζ) * (Real.exp (-2 * ψ (σ j) w) : ℂ)
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦
    ((hf.mul (Complex.conjCLE.continuous.comp (hKn_cont (σ j)))).mul
      (Complex.continuous_ofReal.comp
        ((hψ_cont (σ j)).const_mul (-2)).rexp)).aestronglyMeasurable
  have hF_dom : ∀ j, ∀ᵐ w ∂volume, ‖F j w‖ ≤ bound w := fun j ↦ ae_of_all _ fun w ↦ by
    simp only [F, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, bound]
    have h1 := hKn_bd (σ j) w ζ
    have h2 : ψ (σ j) ζ ≤ φ ζ + M := by linarith [(hM_sub (σ j) ζ).2]
    have h3 : φ w ≤ ψ (σ j) w := by linarith [(hM_sub (σ j) w).1]
    have hexp_eq : Real.exp (ψ (σ j) w + ψ (σ j) ζ - ε * dist w ζ) * Real.exp (-2 * ψ (σ j) w) =
        Real.exp (ψ (σ j) ζ) * Real.exp (-ψ (σ j) w) * Real.exp (-ε * dist w ζ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ‖f w‖ * ‖Kn (σ j) w ζ‖ * Real.exp (-2 * ψ (σ j) w)
        ≤ ‖f w‖ * (C_B * Real.exp (ψ (σ j) w + ψ (σ j) ζ - ε * dist w ζ)) *
            Real.exp (-2 * ψ (σ j) w) := by gcongr
      _ = C_B * ‖f w‖ * (Real.exp (ψ (σ j) w + ψ (σ j) ζ - ε * dist w ζ) *
            Real.exp (-2 * ψ (σ j) w)) := by ring
      _ = C_B * ‖f w‖ * (Real.exp (ψ (σ j) ζ) * Real.exp (-ψ (σ j) w) *
            Real.exp (-ε * dist w ζ)) := by rw [hexp_eq]
      _ = C_B * (Real.exp (ψ (σ j) ζ) * (‖f w‖ * Real.exp (-ψ (σ j) w)) *
            Real.exp (-ε * dist w ζ)) := by ring
      _ ≤ C_B * (Real.exp (φ ζ + M) * (‖f w‖ * Real.exp (-φ w)) *
            Real.exp (-ε * dist w ζ)) := by gcongr
      _ ≤ C_B * (Real.exp (φ ζ + M) * B_f * Real.exp (-ε * dist w ζ)) := by
          gcongr; exact hf_bd w
      _ = C_B * Real.exp (φ ζ + M) * B_f * Real.exp (-ε * dist w ζ) := by ring
  have hF_lim : ∀ᵐ w ∂volume,
      Tendsto (fun j ↦ F j w) atTop (𝓝 (f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ))) :=
    ae_of_all _ fun w ↦ by
      have hK_lim : Tendsto (fun j ↦ conj (Kn (σ j) w ζ)) atTop (𝓝 (conj (H w))) :=
        Complex.conjCLE.continuous.continuousAt.tendsto.comp
          (hH_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w))
      have hψ_lim : Tendsto (fun j ↦ (Real.exp (-2 * ψ (σ j) w) : ℂ)) atTop
          (𝓝 (Real.exp (-2 * φ w) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul ((hψ_unif.tendstoLocallyUniformlyOn.tendsto_at
            (mem_univ w)).comp hσ_mono.tendsto_atTop)).rexp)
      exact (tendsto_const_nhds.mul hK_lim).mul hψ_lim
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
  rw [show (fun j ↦ ∫ w, F j w) = fun _ ↦ f ζ from funext hF_int_val] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-! ### Theorem B for general `IsBoundedLapWeight` -/

/-- Auxiliary version of Theorem B (`BD.theoremB`). -/
theorem theoremB_aux (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  obtain ⟨C_B, ε, hC_B, hε, hcont⟩ := theoremB_contDiff m M hm hmM
  refine ⟨C_B, ε, hC_B, hε, fun φ μ hφ ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_isBergmanKernel hφ
  refine ⟨K, hK, fun z₀ ζ ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_lap, hψ_sub, hψ_unif⟩ := exists_smooth_approx_seq hφ
  choose Kn hKn hKn_bd using fun n ↦
    hcont (ψ n) ((hψ_cd n).of_le (by norm_num)) (hψ_lap n)
  have hKn_unif_bd : ∀ n z, ‖Kn n z ζ‖ ≤ (C_B * Real.exp (φ ζ + M)) * Real.exp (ψ n z) := by
    intro n z
    have h1 : ψ n ζ ≤ φ ζ + M := by linarith [(hψ_sub n ζ).2]
    have h2 : ψ n z + ψ n ζ - ε * dist z ζ ≤ ψ n z + (φ ζ + M) := by
      linarith [mul_nonneg hε.le (dist_nonneg : 0 ≤ dist z ζ)]
    calc ‖Kn n z ζ‖ ≤ C_B * Real.exp (ψ n z + ψ n ζ - ε * dist z ζ) := hKn_bd n z ζ
      _ ≤ C_B * Real.exp (ψ n z + (φ ζ + M)) := by gcongr
      _ = (C_B * Real.exp (φ ζ + M)) * Real.exp (ψ n z) := by rw [Real.exp_add]; ring
  obtain ⟨σ, H, hσ_mono, hH_diff, hH_loc, _⟩ := exists_subseq_tendstoLocallyUniformly_fock
    hψ_unif hφ.subharmonic.continuous (fun n ↦ ((hKn n).1 ζ).1) hKn_unif_bd
  have hH_bd := norm_le_of_tendsto_kernel_bd hψ_unif hσ_mono hH_loc hKn_bd
  have hH_mem := memFock_two_of_exp_decay hφ.subharmonic.continuous hε hH_diff hH_bd
  have hH_rep : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ w, f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ) = f ζ := fun f hf ↦ by
    obtain ⟨C_f, hC_f, hpt_f⟩ := lemma1_pointwise M (hm.trans_le hmM)
    have hf_inf : ∀ w, ‖f w‖ * Real.exp (-φ w) ≤ C_f * (fockNorm φ 2 f).toReal := fun w ↦ by
      have h1 := hpt_f φ μ m hφ 2 one_le_two f hf w
      rwa [← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_mul hC_f.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    refine tendsto_integral_kernel_rep hC_B.le hε hf.1.continuous (fun n ↦ (hψ_cd n).continuous)
      hψ_unif hσ_mono (fun n ↦ ((hKn n).1 ζ).1.continuous) hKn_bd hH_loc hψ_sub hf_inf
      fun j ↦ ?_
    have hf_j : MemFock (ψ (σ j)) 2 f :=
      (memFock_iff_of_abs_sub_le (hψ_cd (σ j)).continuous.measurable
        hφ.subharmonic.continuous.measurable (fun w ↦ by
          rw [abs_of_nonneg (hψ_sub (σ j) w).1]; exact (hψ_sub (σ j) w).2) 2 f).mpr hf
    rw [(hKn (σ j)).2.2 f hf_j ζ]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [(hKn (σ j)).2.1 ζ w]; ring
  have hH_eq_K : H = fun w ↦ K w ζ := by
    refine memFock_eq_of_rep_eq hφ.subharmonic.continuous hH_mem (hK.1 ζ) fun f hf ↦ ?_
    rw [hH_rep f hf, hK.2.2 f hf ζ]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [hK.2.1 ζ w]; ring
  rw [← congrFun hH_eq_K z₀]
  exact hH_bd z₀

/-- Any Bergman kernel for a bounded-Laplacian weight satisfies the Theorem B off-diagonal decay. -/
theorem bergmanKernel_decay_of_isBergmanKernel (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  obtain ⟨C, ε, hC, hε, hB⟩ := theoremB_aux m M hm hmM
  refine ⟨C, ε, hC, hε, fun φ μ hφ K hK z ζ ↦ ?_⟩
  obtain ⟨K₀, hK₀, hbd⟩ := hB φ μ hφ
  rw [isBergmanKernel_unique hK hK₀]
  exact hbd z ζ

end BD
