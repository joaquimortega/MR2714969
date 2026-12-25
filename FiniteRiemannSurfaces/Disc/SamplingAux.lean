/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Jensen
public import FiniteRiemannSurfaces.Disc.Local

/-!
# Sampling in the disc: the class of sampling sets and its invariance (blueprint M13, part E)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- `E` is a sampling set for the weighted sup norm with constant `K`. -/
def IsSampW (φ : ℂ → ℝ) (E : Set ℂ) (K : ℝ≥0) : Prop :=
  ∀ f, MemP ∞ φ f → nrm φ 𝔻 f ≤ K * nrm φ E f

/-! ### The distance `dd` -/

/-- The triangle inequality for `dd` in the disc. -/
theorem dd_triangle {z w u : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (hu : u ∈ 𝔻) :
    dd z w ≤ dd z u + dd u w := by
  have h := TauCeti.hyperbolicDist_triangle hz hw hu
  simp only [dd]
  linarith

/-- `discInvolution z` is an involution of the disc. -/
theorem discInvolution_twice {z w : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    discInvolution z (discInvolution z w) = w :=
  discInvolution_discInvolution (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw).le

/-- `discInvolution z` maps the disc into itself. -/
theorem discInvolution_maps {z : ℂ} (hz : z ∈ 𝔻) : MapsTo (discInvolution z) 𝔻 𝔻 :=
  mapsTo_discInvolution (mem_ball_zero_iff.1 hz)

/-- `discInvolution z` is injective on the disc. -/
theorem discInvolution_injOn {z : ℂ} (hz : z ∈ 𝔻) : InjOn (discInvolution z) 𝔻 :=
  fun a ha b hb h ↦ by
    have := congrArg (discInvolution z) h
    rwa [discInvolution_twice hz ha, discInvolution_twice hz hb] at this

/-- Distances from `z` become distances from the origin. -/
theorem dd_zero_map {z w : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    dd 0 (discInvolution z w) = dd z w := by
  have h := dd_map hz hz hw
  rwa [discInvolution_self] at h

/-! ### The weighted sup norm -/

/-- The norm `nrm` is the weighted sup norm of `Defs`. -/
theorem nrm_eq_supNorm (φ : ℂ → ℝ) (E : Set ℂ) (f : ℂ → ℂ) : nrm φ E f = supNorm E φ f :=
  iSup_congr fun v ↦ iSup_congr fun _ ↦ enorm_mul_exp f v

/-- Membership in the space for `p = ∞`. -/
theorem memP_top_iff {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ} :
    MemP ∞ φ f ↔ DifferentiableOn ℂ f 𝔻 ∧ nrm φ 𝔻 f < ∞ := by
  refine and_congr_right fun hf ↦ ?_
  rw [eLpNorm_top_wt hφ hf.continuousOn, nrm_eq_supNorm]

/-- A pointwise bound bounds the norm. -/
theorem nrm_le_ofReal {φ : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℂ} {a : ℝ}
    (h : ∀ z ∈ S, ‖wt φ f z‖ ≤ a) : nrm φ S f ≤ ENNReal.ofReal a :=
  iSup₂_le fun z hz ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h z hz)

/-- A finite norm bounds the values. -/
theorem norm_wt_le_toReal {φ : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℂ} (h : nrm φ S f ≠ ∞) {z : ℂ}
    (hz : z ∈ S) : ‖wt φ f z‖ ≤ (nrm φ S f).toReal := by
  have h1 : ‖wt φ f z‖ₑ ≤ nrm φ S f := le_iSup₂ (f := fun z (_ : z ∈ S) ↦ ‖wt φ f z‖ₑ) z hz
  have := ENNReal.toReal_mono h h1
  rwa [toReal_eNorm] at this

/-- If every point of a sampling set is close to a point of `F`, then `F` is sampling with the
double constant. -/
theorem isSampW_of_close {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {E F : Set ℂ} (hE : E ⊆ 𝔻)
    {K : ℝ≥0} (hK : 1 ≤ K) {C_L δ : ℝ} (hC : 0 ≤ C_L) (hδ : C_L * δ * K ≤ 1 / 2)
    (hL : ∀ f, MemP ∞ φ f → ∀ z ∈ 𝔻, ∀ w ∈ 𝔻,
      |‖wt φ f z‖ - ‖wt φ f w‖| ≤ C_L * dd z w * (nrm φ 𝔻 f).toReal)
    (hS : IsSampW φ E K) (hF : ∀ x ∈ E, ∃ y ∈ F, y ∈ 𝔻 ∧ dd x y ≤ δ) :
    IsSampW φ F (2 * K) := by
  intro f hf
  have htop : nrm φ 𝔻 f ≠ ∞ := ((memP_top_iff hφ).1 hf).2.ne
  have h2K : ((2 * K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < 2 * K := mul_pos two_pos (lt_of_lt_of_le one_pos hK)
    exact_mod_cast this.ne'
  rcases eq_or_ne (nrm φ F f) ∞ with hFt | hFt
  · rw [hFt, ENNReal.mul_top h2K]
    exact le_top
  set N := (nrm φ 𝔻 f).toReal with hN
  set a := (nrm φ F f).toReal with ha
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hEb : nrm φ E f ≤ ENNReal.ofReal (a + C_L * δ * N) := by
    refine nrm_le_ofReal fun x hx ↦ ?_
    obtain ⟨y, hyF, hy𝔻, hxy⟩ := hF x hx
    have h1 := (abs_le.1 (hL f hf x (hE hx) y hy𝔻)).2
    have h2 := norm_wt_le_toReal hFt hyF
    have h3 : C_L * dd x y * N ≤ C_L * δ * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hC) hN0
    rw [← ha] at h2
    linarith
  have hb : 0 ≤ a + C_L * δ * N := by
    have h1 : nrm φ E f ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEb
    rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h2 : nrm φ 𝔻 f ≤ 0 := by
        refine (hS f hf).trans_eq ?_
        simp [nrm]
      have h3 : N = 0 := by rw [hN, nonpos_iff_eq_zero.1 h2, ENNReal.toReal_zero]
      rw [h3, mul_zero, add_zero]
      exact ha0
    · obtain ⟨y, -, -, hxy⟩ := hF x hx
      have hd : 0 ≤ dd x y := by
        rw [dd_eq_artanh]
        exact mul_nonneg zero_le_two (Real.artanh_nonneg (norm_nonneg _))
      exact add_nonneg ha0 (mul_nonneg (mul_nonneg hC (hd.trans hxy)) hN0)
  have h1 : N ≤ K * (a + C_L * δ * N) := by
    have := (hS f hf).trans (mul_le_mul_right hEb _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg] at this
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg K.coe_nonneg hb) this
  have h2 : N ≤ 2 * K * a := by
    have := mul_le_mul_of_nonneg_right hδ hN0
    nlinarith
  calc nrm φ 𝔻 f = ENNReal.ofReal N := (ENNReal.ofReal_toReal htop).symm
    _ ≤ ENNReal.ofReal (2 * K * a) := ENNReal.ofReal_le_ofReal h2
    _ = ((2 * K : ℝ≥0) : ℝ≥0∞) * nrm φ F f := by
      rw [ENNReal.ofReal_mul (by positivity), ha, ENNReal.ofReal_toReal hFt,
        ← ENNReal.ofReal_coe_nnreal]
      norm_num

/-- `∂̄` of a function of `‖h‖²` with `h` holomorphic. -/
theorem norm_dbar_comp_normSq_le {Θ : ℝ → ℝ} {d : ℝ} {h : ℂ → ℂ} {w : ℂ}
    (hh : DifferentiableAt ℂ h w) (hΘ : HasDerivAt Θ d (‖h w‖ ^ 2)) :
    ‖dbar (fun v ↦ (Θ (‖h v‖ ^ 2) : ℂ)) w‖ ≤ ‖d‖ * (2 * ‖h w‖ * ‖deriv h w‖) := by
  have h1 := (hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ).norm_sq
  have h3 := ofRealCLM.hasFDerivAt.comp w (hΘ.comp_hasFDerivAt w h1)
  have h4 : HasFDerivAt (fun v ↦ (Θ (‖h v‖ ^ 2) : ℂ)) _ w := h3
  have h5 : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ (fun v ↦ (Θ (‖h v‖ ^ 2) : ℂ)) w v‖ ≤
      ‖d‖ * (2 * ‖h w‖ * ‖deriv h w‖) := by
    intro v hv
    rw [h4.fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ofRealCLM_apply,
      Complex.norm_real, smul_eq_mul, norm_mul, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Real.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq ?_) zero_le_two
    rw [norm_mul, hv, one_mul]
  have h6 := h5 1 norm_one
  have h7 := h5 I Complex.norm_I
  have h8 := norm_add_le (fderiv ℝ (fun v ↦ (Θ (‖h v‖ ^ 2) : ℂ)) w 1)
    (I * fderiv ℝ (fun v ↦ (Θ (‖h v‖ ^ 2) : ℂ)) w I)
  rw [norm_mul, Complex.norm_I, one_mul] at h8
  rw [dbar, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  linarith

/-! ### Invariance under the automorphisms of the disc -/

/-- Transport of the norm by `discInvolution z`. -/
theorem nrm_image {φ : ℂ → ℝ} {z : ℂ} (hz : z ∈ 𝔻) {S : Set ℂ} (hS : S ⊆ 𝔻) (g : ℂ → ℂ) :
    nrm (φ ∘ discInvolution z) (discInvolution z '' S) g = nrm φ S (g ∘ discInvolution z) := by
  rw [nrm, nrm, iSup_image]
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
  simp only [wt, Function.comp_apply, discInvolution_twice hz (hS hx)]

/-- Transport of the norm on the whole disc. -/
theorem nrm_disc_comp {φ : ℂ → ℝ} {z : ℂ} (hz : z ∈ 𝔻) (g : ℂ → ℂ) :
    nrm (φ ∘ discInvolution z) 𝔻 g = nrm φ 𝔻 (g ∘ discInvolution z) := by
  have h : discInvolution z '' 𝔻 = 𝔻 :=
    Subset.antisymm (discInvolution_maps hz).image_subset
      fun w hw ↦ ⟨_, discInvolution_maps hz hw, discInvolution_twice hz hw⟩
  have h1 := nrm_image (φ := φ) hz Subset.rfl g
  rwa [h] at h1

/-- Sampling sets are moved to sampling sets by `discInvolution z`. -/
theorem IsSampW.image {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) {Λ : Set ℂ}
    (hΛ : Λ ⊆ 𝔻) {K : ℝ≥0} (h : IsSampW φ Λ K) :
    IsSampW (φ ∘ discInvolution z) (discInvolution z '' Λ) K := by
  intro g hg
  have hz1 := mem_ball_zero_iff.1 hz
  have hφ' : ContinuousOn (φ ∘ discInvolution z) 𝔻 :=
    hφ.comp (differentiableOn_discInvolution hz1).continuousOn (discInvolution_maps hz)
  obtain ⟨hgd, hgn⟩ := (memP_top_iff hφ').1 hg
  rw [nrm_disc_comp hz, nrm_image hz hΛ]
  refine h _ ((memP_top_iff hφ).2 ⟨?_, nrm_disc_comp hz g ▸ hgn⟩)
  exact hgd.comp (differentiableOn_discInvolution hz1) (discInvolution_maps hz)

/-- Separation is preserved by `discInvolution z`. -/
theorem Sep.image {δ : ℝ} {Λ : Set ℂ} (h : Sep δ Λ) {z : ℂ} (hz : z ∈ 𝔻) :
    Sep δ (discInvolution z '' Λ) := by
  refine ⟨((discInvolution_maps hz).mono_left h.1).image_subset, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [dd_map hz (h.1 ha) (h.1 hb)]
  exact h.2 a ha b hb fun e ↦ hab (e ▸ rfl)

/-- Local finiteness is preserved by `discInvolution z`. -/
theorem LocFin.image {Λ : Set ℂ} (h : LocFin Λ) {z : ℂ} (hz : z ∈ 𝔻) :
    LocFin (discInvolution z '' Λ) := by
  refine ⟨((discInvolution_maps hz).mono_left h.1).image_subset, fun K hK hKc ↦ ?_⟩
  have hc : IsCompact (discInvolution z '' K) :=
    hKc.image_of_continuousOn
      ((differentiableOn_discInvolution (mem_ball_zero_iff.1 hz)).continuousOn.mono hK)
  refine ((h.2 _ ((discInvolution_maps hz).mono_left hK).image_subset hc).image
    (discInvolution z)).subset ?_
  rintro w ⟨⟨a, ha, rfl⟩, hw⟩
  exact ⟨a, ⟨ha, _, hw, discInvolution_twice hz (h.1 ha)⟩, rfl⟩

/-- The sum of the kernel over a set, moved to the origin. -/
theorem discSum_image {R : ℝ} {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    discSum R (discInvolution z '' Λ) 0 = discSum R Λ z := by
  rw [discSum, discSum,
    tsum_image (fun w ↦ ENNReal.ofReal (kap R 0 w)) ((discInvolution_injOn hz).mono hΛ)]
  exact tsum_congr fun l ↦ by rw [kap, kap, dd_zero_map hz (hΛ l.property)]

/-- The mass of the kernel, moved to the origin. -/
theorem discMass_map (R : ℝ) (μ : Measure ℂ) {z : ℂ} (hz : z ∈ 𝔻) :
    discMass R ((μ.restrict 𝔻).map (discInvolution z)) 0 = discMass R μ z := by
  have hψm : Measurable (discInvolution z) := by unfold discInvolution; fun_prop
  have hdd : Measurable fun w ↦ dd 0 w := by
    simp only [dd_zero_left]
    have h2 : Measurable Real.artanh := by
      unfold Real.artanh
      fun_prop
    exact (h2.comp measurable_norm).const_mul 2
  have htanh : Measurable Real.tanh := by
    have e : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    exact Real.measurable_sinh.div Real.measurable_cosh
  have hg : Measurable fun w ↦ gR R (dd 0 w) := by
    unfold gR
    exact measurable_const.max (measurable_const.sub
      (Real.measurable_log.comp (htanh.comp (hdd.div_const 2))))
  have hF : Measurable fun w ↦ ENNReal.ofReal (kap R 0 w) := by
    unfold kap
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt measurable_const hdd) hg measurable_const)
  unfold discMass
  rw [setLIntegral_map measurableSet_ball hF hψm,
    Measure.restrict_restrict (hψm measurableSet_ball),
    inter_eq_self_of_subset_right (s := discInvolution z ⁻¹' 𝔻) (discInvolution_maps hz)]
  congr 1
  exact setLIntegral_congr_fun measurableSet_ball fun w hw ↦ by
    simp only [kap, dd_zero_map hz hw]

/-! ### Averages over circles -/

/-- Comparison of circle averages when the inequality holds outside a countable set. -/
theorem circleAverage_mono_of_countable {f g : ℂ → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hf : CircleIntegrable f 0 s) (hg : CircleIntegrable g 0 s) {T : Set ℂ} (hT : T.Countable)
    (h : ∀ x ∈ sphere (0 : ℂ) |s|, x ∉ T → f x ≤ g x) :
    Real.circleAverage f 0 s ≤ Real.circleAverage g 0 s := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 Real.two_pi_pos.le)
  refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le hf hg ?_
  filter_upwards [(hT.preimage_circleMap 0 hs).ae_notMem volume] with θ hθ
  exact h _ (circleMap_mem_sphere' 0 s θ) hθ

/-- The zeros of a holomorphic function on a disc that does not vanish at the centre are
countable. -/
theorem countable_zeros_ball {f : ℂ → ℂ} {r : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (h00 : (0 : ℂ) ∈ ball (0 : ℂ) r) (h0 : f 0 ≠ 0) : (ball (0 : ℂ) r ∩ f ⁻¹' {0}).Countable := by
  have h1 := hf.preimage_zero_mem_codiscreteWithin h0 h00
    ((convex_ball (0 : ℂ) r).isConnected ⟨0, h00⟩)
  rw [mem_codiscreteWithin] at h1
  set T := ball (0 : ℂ) r ∩ f ⁻¹' {0} with hT
  have : DiscreteTopology T := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    have h2 := h1 x hx.1
    have e : T = ball (0 : ℂ) r \ (f ⁻¹' {0}ᶜ) := by
      ext y
      simp [hT]
    rw [e]
    exact disjoint_iff.1 h2
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- The hyperbolic radius `R` in the disc is the euclidean radius `tR R`. -/
theorem mem_ball_tR_iff {R : ℝ} {w : ℂ} (hw : w ∈ 𝔻) : w ∈ ball (0 : ℂ) (tR R) ↔ dd 0 w < R := by
  rw [dd_symm, dd_lt_iff hw (mem_ball_self one_pos), discInvolution_zero_left, norm_neg,
    mem_ball_zero_iff, tR]

/-- `tR R` lies in the unit interval. -/
theorem tR_mem_Ioo {R : ℝ} (hR : 0 < R) : tR R ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, Real.tanh_lt_one _⟩
  rw [tR, Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)

/-- `tR` is strictly increasing on the positive reals. -/
theorem tR_lt_tR {a b : ℝ} (ha : 0 < a) (hab : a < b) : tR a < tR b := by
  have hA := tR_mem_Ioo ha
  have hB := tR_mem_Ioo (ha.trans hab)
  refine lt_of_not_ge fun h ↦ ?_
  have h1 := Real.artanh_le_artanh (x := tR b) (y := tR a) (by linarith [hB.1]) hA.2 h
  rw [tR, tR, Real.artanh_tanh, Real.artanh_tanh] at h1
  linarith

end FRS.Disc
