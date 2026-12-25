/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Local

/-!
# Interpolation in the disc: the smooth kernel and its profile (blueprint M13, C1 to C3)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- The square of the hyperbolic tangent is monotone on the nonnegative numbers. -/
theorem tanh_sq_le_tanh_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    Real.tanh x ^ 2 ≤ Real.tanh y ^ 2 := by
  have h0 : 0 ≤ Real.tanh x := by simpa using Real.tanh_strictMono.monotone hx
  exact pow_le_pow_left₀ h0 (Real.tanh_strictMono.monotone h) 2

/-- The square of the hyperbolic tangent is strictly monotone on the nonnegative numbers. -/
theorem tanh_sq_lt_tanh_sq {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    Real.tanh x ^ 2 < Real.tanh y ^ 2 := by
  have h0 : 0 ≤ Real.tanh x := by simpa using Real.tanh_strictMono.monotone hx
  exact pow_lt_pow_left₀ (Real.tanh_strictMono h) h0 two_ne_zero

/-- A lower bound for `tanh (1/4)`, giving `-log (tanh (1/4)) ≤ 2`. -/
private theorem neg_two_le_log_tanh : -2 ≤ Real.log (Real.tanh (1 / 4)) := by
  have hpos : 0 < Real.tanh (1 / 4) := tanh_pos_of_pos (by norm_num)
  rw [Real.le_log_iff_exp_le hpos]
  have h1 : Real.exp (-2) ≤ 1 / 5 := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine h1.trans ?_
  rw [Real.tanh_eq]
  have h2 := Real.add_one_le_exp (1 / 4 : ℝ)
  have h3 : Real.exp (-(1 / 4)) = (Real.exp (1 / 4))⁻¹ := Real.exp_neg _
  have h4 := Real.exp_pos (1 / 4 : ℝ)
  have h5 : (Real.exp (1 / 4))⁻¹ ≤ 4 / 5 := by
    rw [inv_eq_one_div, div_le_iff₀ h4]; linarith
  have h6 : 0 < (Real.exp (1 / 4))⁻¹ := inv_pos.2 h4
  rw [h3, le_div_iff₀ (by positivity)]
  linarith

/-- The truncated logarithm `max 0 (L - log (max x a) / 2)`, with `a > 0`, is uniformly
continuous. -/
private theorem uniformContinuous_max_sub_log (L : ℝ) {a : ℝ} (ha : 0 < a) :
    UniformContinuous fun x ↦ max 0 (L - Real.log (max x a) / 2) := by
  have hlog : LipschitzWith a⁻¹.toNNReal fun x ↦ Real.log (max x a) := by
    refine LipschitzWith.of_le_add_mul' _ fun x y ↦ ?_
    have hmx : 0 < max x a := lt_max_of_lt_right ha
    have hmy : 0 < max y a := lt_max_of_lt_right ha
    have h1 := Real.log_le_sub_one_of_pos (div_pos hmx hmy)
    rw [Real.log_div hmx.ne' hmy.ne'] at h1
    have h2 : max x a / max y a - 1 ≤ a⁻¹ * dist x y := by
      rw [div_sub_one hmy.ne', inv_mul_eq_div]
      have h3 : max x a - max y a ≤ dist x y := by
        rw [sub_le_iff_le_add', Real.dist_eq]
        refine max_le ?_ ?_
        · linarith [le_max_left y a, le_abs_self (x - y)]
        · linarith [le_max_right y a, abs_nonneg (x - y)]
      exact (div_le_div_of_nonneg_right h3 hmy.le).trans
        (div_le_div_of_nonneg_left dist_nonneg ha (le_max_right _ _))
    linarith
  have h : LipschitzWith 1 fun y : ℝ ↦ max 0 (L - y / 2) := by
    refine LipschitzWith.of_le_add fun x y ↦ ?_
    rw [Real.dist_eq]
    refine max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
    linarith [le_max_right 0 (L - y / 2), neg_le_abs (x - y), abs_nonneg (x - y)]
  exact h.uniformContinuous.comp hlog.uniformContinuous

/-- A smooth nonnegative function `q` of `x = tanh² (d / 2)` which vanishes near `0` and near
`1` and approximates the truncated Green function for `d ≥ 1 / 2`. -/
theorem exists_smooth_kernel {R θ : ℝ} (hR : 2 ≤ R) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
    (∀ x, 0 ≤ q x) ∧ (∀ x ≤ Real.tanh (1 / 8) ^ 2, q x = 0) ∧ (∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2,
    q x = 0) ∧
    (∀ d ≥ 1 / 2, gR R d ≤ q (Real.tanh (d / 2) ^ 2) ∧ q (Real.tanh (d / 2) ^ 2) ≤ gR R d + 2 * θ) ∧
    ∀ d ∈ Icc (0 : ℝ) (1 / 2), q (Real.tanh (d / 2) ^ 2) ≤ 4 := by
  set x₀ := Real.tanh (1 / 8) ^ 2
  set x₁ := Real.tanh (1 / 4) ^ 2 with hx₁
  set xR := Real.tanh (R / 2) ^ 2
  set b := Real.tanh ((R + 1) / 2) ^ 2
  set L := Real.log (Real.tanh (R / 2))
  have h01 : x₀ < x₁ := tanh_sq_lt_tanh_sq (by norm_num) (by norm_num)
  have hRb : xR < b := tanh_sq_lt_tanh_sq (by linarith) (by linarith)
  have h14 : 0 < Real.tanh (1 / 4) := tanh_pos_of_pos (by norm_num)
  have hx1 : 0 < x₁ := pow_pos h14 2
  have hRpos : 0 < Real.tanh (R / 2) := tanh_pos_of_pos (by linarith)
  have hL0 : L ≤ 0 := Real.log_nonpos hRpos.le (Real.tanh_lt_one _).le
  set Q : ℝ → ℝ := fun x ↦ max 0 (L - Real.log (max x x₁) / 2) with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x ↦ le_max_left _ _
  have hQu : UniformContinuous Q := uniformContinuous_max_sub_log L hx1
  obtain ⟨g, hg, hgQ⟩ := hQu.exists_contDiff_dist_le hθ
  have hg' : ∀ x, Q x - θ < g x ∧ g x < Q x + θ := fun x ↦ by
    have := abs_lt.1 (Real.dist_eq (g x) (Q x) ▸ hgQ x)
    constructor <;> linarith [this.1, this.2]
  set χ : ℝ → ℝ := fun x ↦ Real.smoothTransition ((x - x₀) / (x₁ - x₀)) * smoothCutoff xR b x
    with hχ
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (smoothCutoff_mem_Icc _ _ _).1
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦
    (mul_le_of_le_one_left (smoothCutoff_mem_Icc _ _ _).1 (Real.smoothTransition.le_one _)).trans
      (smoothCutoff_mem_Icc _ _ _).2
  set q : ℝ → ℝ := fun x ↦ (g x + θ) * χ x with hq
  have hg0 : ∀ x, 0 ≤ g x + θ := fun x ↦ by linarith [(hg' x).1, hQ0 x]
  have hqle : ∀ x, q x ≤ Q x + 2 * θ := fun x ↦ by
    refine (mul_le_of_le_one_right (hg0 x) (hχ1 x)).trans ?_
    linarith [(hg' x).2]
  have hQd : ∀ d, 1 / 2 ≤ d → Q (Real.tanh (d / 2) ^ 2) = gR R d := by
    intro d hd
    have h1 : x₁ ≤ Real.tanh (d / 2) ^ 2 := tanh_sq_le_tanh_sq (by norm_num) (by linarith)
    simp only [hQ, max_eq_left h1, Real.log_pow, gR]
    congr 1
    push_cast
    ring
  refine ⟨q, ?_, fun x ↦ mul_nonneg (hg0 x) (hχ0 x), fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · exact (hg.add contDiff_const).mul
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_smoothCutoff _ _))
  · have : (x - x₀) / (x₁ - x₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 h01.le)
    simp only [hq, hχ, Real.smoothTransition.zero_of_nonpos this, zero_mul, mul_zero]
  · simp only [hq, hχ, smoothCutoff_of_ge hRb hx, mul_zero]
  · have hd0 : 0 ≤ d / 2 := by linarith [show (0 : ℝ) ≤ d by linarith]
    have h1 : x₁ ≤ Real.tanh (d / 2) ^ 2 := tanh_sq_le_tanh_sq (by norm_num) (by linarith)
    rcases le_or_gt (Real.tanh (d / 2) ^ 2) xR with h2 | h2
    · have hχd : χ (Real.tanh (d / 2) ^ 2) = 1 := by
        have h3 : 1 ≤ (Real.tanh (d / 2) ^ 2 - x₀) / (x₁ - x₀) := by
          rw [le_div_iff₀ (sub_pos.2 h01)]; linarith
        simp only [hχ, Real.smoothTransition.one_of_one_le h3, smoothCutoff_of_le hRb h2, mul_one]
      rw [← hQd d hd]
      simp only [hq, hχd, mul_one]
      constructor
      · linarith [(hg' (Real.tanh (d / 2) ^ 2)).1]
      · linarith [(hg' (Real.tanh (d / 2) ^ 2)).2]
    · have hRd : R ≤ d := by
        by_contra h
        exact absurd (tanh_sq_le_tanh_sq hd0 (show d / 2 ≤ R / 2 by linarith)) (not_le.2 h2)
      have hgR : gR R d = 0 := by
        refine max_eq_left (sub_nonpos.2 ?_)
        exact Real.log_le_log hRpos (Real.tanh_strictMono.monotone (by linarith))
      refine ⟨hgR ▸ mul_nonneg (hg0 _) (hχ0 _), ?_⟩
      have := hqle (Real.tanh (d / 2) ^ 2)
      rwa [hQd d hd] at this
  · have h1 : Real.tanh (d / 2) ^ 2 ≤ x₁ :=
      tanh_sq_le_tanh_sq (by linarith [hd.1]) (by linarith [hd.2])
    have h2 : Q (Real.tanh (d / 2) ^ 2) ≤ 2 := by
      simp only [hQ, max_eq_right h1]
      simp only [hx₁, Real.log_pow]
      refine max_le zero_le_two ?_
      push_cast
      linarith [neg_two_le_log_tanh]
    exact (hqle _).trans (by linarith)

/-- The kernel of C1 at the points `z, w`. -/
noncomputable def qk (q : ℝ → ℝ) (z w : ℂ) : ℝ := q (Real.tanh (dd z w / 2) ^ 2)

/-- The sum of a constant over the points of `Λ` that lie in `S`. -/
private theorem tsum_indicator_const {Λ S : Set ℂ} (h : (Λ ∩ S).Finite) (a : ℝ≥0∞) :
    ∑' l : Λ, S.indicator (fun _ ↦ a) l.val = (Λ ∩ S).ncard * a := by
  rw [tsum_subtype Λ (S.indicator fun _ ↦ a), indicator_indicator,
    ← tsum_subtype (Λ ∩ S) fun _ ↦ a, ENNReal.tsum_set_const, ← h.cast_ncard_eq,
    ENat.toENNReal_coe]

/-- For `R` large, the density condition for the truncated Green function implies the density
condition for every kernel which is close enough to it. -/
theorem exists_density_smooth_kernel (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hε' : ε < 1) :
    ∃ R₀ ≥ (2 : ℝ), ∀ R ≥ R₀, ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ q : ℝ → ℝ, (∀ x, 0 ≤ q x) →
      (∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2, q x = 0) →
      (∀ d ≥ 1 / 2, gR R d ≤ q (Real.tanh (d / 2) ^ 2) ∧ q (Real.tanh (d / 2) ^ 2) ≤ gR R d + 2 *
      θ) →
      (∀ d ∈ Icc (0 : ℝ) (1 / 2), q (Real.tanh (d / 2) ^ 2) ≤ 4) →
      ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
        (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
        ∀ z ∈ 𝔻, ∑' l : Λ, ENNReal.ofReal (qk q z l) ≤ ENNReal.ofReal (1 - ε / 2) *
          ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)) := by
  set K : ℝ := 1 + 4 * pack δ 1
  have hcr : (0 : ℝ) < c := hc
  refine ⟨max 2 (2 + 2 * K / (ε * c)), le_max_left _ _, fun R hR ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hKR : K ≤ ε / 2 * (c * (R - 2)) := by
    have h : 2 * K / (ε * c) ≤ R - 2 := by linarith [(le_max_right _ _).trans hR]
    rw [div_le_iff₀ (mul_pos hε hcr)] at h
    nlinarith
  set P := pack δ (R + 1)
  have hm : (1 : ℝ) ≤ max 1 P := le_max_left _ _
  refine ⟨(2 * max 1 P)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  set θ := (2 * max 1 P)⁻¹ with hθ
  intro q hq0 hqb hq1 hq2 φ μ h Λ hΛ hN z hz
  have hkap : ∀ w, kap R z w ≤ qk q z w := by
    intro w
    rw [kap]
    split_ifs with h'
    · exact (hq1 _ h'.le).1
    · exact hq0 _
  have hmass : discMass R μ z ≤
      (∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
    refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
    refine .of_forall fun w ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hkap w)
  set S₁ := {w | dd z w < R + 1}
  set S₂ := {w | dd z w < 1}
  have hpt : ∀ l : Λ, ENNReal.ofReal (qk q z l) ≤ ENNReal.ofReal (kap R z l) +
      (S₁.indicator (fun _ ↦ ENNReal.ofReal (2 * θ)) l.val +
        S₂.indicator (fun _ ↦ (4 : ℝ≥0∞)) l.val) := by
    rintro ⟨l, hl⟩
    have hd := dd_nonneg z l
    rcases lt_or_ge (1 / 2) (dd z l) with h' | h'
    · rcases lt_or_ge (dd z l) (R + 1) with h'' | h''
      · have hle : qk q z l ≤ kap R z l + 2 * θ := by
          rw [kap, ite_eq_left h']
          exact (hq1 _ h'.le).2
        refine (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans ?_)
        refine add_le_add le_rfl (le_trans ?_ le_self_add)
        rw [indicator_of_mem (show l ∈ S₁ from h'')]
      · have : qk q z l = 0 := hqb _ (tanh_sq_le_tanh_sq (by linarith) (by linarith))
        rw [this, ENNReal.ofReal_zero]
        exact zero_le
    · have h4 : qk q z l ≤ 4 := hq2 _ ⟨hd, h'⟩
      refine (ENNReal.ofReal_le_ofReal h4).trans (le_trans ?_ le_add_self)
      refine le_trans ?_ le_add_self
      rw [indicator_of_mem (show l ∈ S₂ by change dd z l < 1; linarith), ENNReal.ofReal_ofNat]
  have h1 := ncard_le_pack hδ (show 0 < R + 1 by linarith) hΛ hz
  have h2 := ncard_le_pack hδ one_pos hΛ hz
  have herr : ((Λ ∩ S₁).ncard : ℝ≥0∞) * ENNReal.ofReal (2 * θ) + (Λ ∩ S₂).ncard * 4 ≤
      ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ((Λ ∩ S₁).ncard : ℝ) * (2 * θ) ≤ 1 := by
      have e : 2 * θ = (max 1 P)⁻¹ := by rw [hθ, mul_inv, ← mul_assoc]; norm_num
      rw [e, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact h1.2.trans (le_max_right _ _)
    linarith [h2.2]
  have hS : ∑' l : Λ, ENNReal.ofReal (qk q z l) ≤ discSum R Λ z + ENNReal.ofReal K := by
    refine (Summable.tsum_le_tsum hpt CompleteLattice.summable CompleteLattice.summable).trans ?_
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      tsum_indicator_const h1.1,
      tsum_indicator_const h2.1]
    exact add_le_add le_rfl herr
  have hF := (discMass_bounds h (show 1 ≤ R by linarith) hz).1
  have hK' : ENNReal.ofReal K ≤ ENNReal.ofReal (ε / 2) * discMass R μ z := by
    refine (ENNReal.ofReal_le_ofReal hKR).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hF _
  refine hS.trans ((add_le_add (hN z hz) hK').trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity),
    show 1 - ε + ε / 2 = 1 - ε / 2 by ring]
  exact mul_le_mul_right hmass _

/-- The profile of C3. -/
noncomputable def prof (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 1 then 4 * Real.pi * q x / ((1 - x) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) else 0

/-- The integral of a radial function for `areaDisc`, as an integral over `[0, b]`. -/
private theorem integral_areaDisc_radial {q : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h₂ : ∀ x ≥ b, q x = 0) :
    ∫ w, q (‖w‖ ^ 2) ∂areaDisc = 4 * Real.pi * ∫ t in (0 : ℝ)..b, q t / (1 - t) ^ 2 := by
  set F : ℝ → ℝ := fun t ↦ q t / (1 - t) ^ 2 with hF
  have hF0 : ∀ t, b ≤ t → F t = 0 := fun t ht ↦ by simp only [hF, h₂ t ht, zero_div]
  have h1 : ∫ w, q (‖w‖ ^ 2) ∂areaDisc = 4 * ∫ w : ℂ, F (‖w - 0‖ ^ 2) := by
    rw [areaDisc, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      integral_hyperbolicArea]
    push_cast
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 1)
      (f := fun w : ℂ ↦ F (‖w - 0‖ ^ 2))]
    · refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [hF, sub_zero, smul_eq_mul, inv_pow]
      rw [div_eq_inv_mul]
    · intro w hw
      have : 1 ≤ ‖w‖ := by simpa using hw
      exact hF0 _ (by rw [sub_zero]; nlinarith)
  have h2 : ∫ t in Ioi (0 : ℝ), F t = ∫ t in (0 : ℝ)..b, F t := by
    rw [intervalIntegral.integral_of_le hb0]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht ↦ hF0 t ?_
    exact le_of_lt (not_le.1 fun hle ↦ ht.2 ⟨ht.1, hle⟩)
  rw [h1, integral_comp_norm_sub_sq 0 F, h2, smul_eq_mul, mul_assoc]

/-- The profile of a smooth kernel is a radial profile. -/
theorem isRadialProfile_prof {q : ℝ → ℝ} {x₀ b : ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (h0 : ∀ x, 0 ≤ q x)
    (hx₀ : 0 < x₀) (hb : b ∈ Ioo x₀ 1) (h₁ : ∀ x ≤ x₀, q x = 0) (h₂ : ∀ x ≥ b, q x = 0)
    (hne : ∃ x, q x ≠ 0) :
    AnalysisToolkit.IsRadialProfile (prof q) b := by
  have hb0 : 0 < b := hx₀.trans hb.1
  set a := ∫ w, q (‖w‖ ^ 2) ∂areaDisc with ha
  set I := ∫ t in (0 : ℝ)..b, q t / (1 - t) ^ 2 with hI
  have haI : a = 4 * Real.pi * I := integral_areaDisc_radial hb0.le hb.2 h₂
  have hcont : ContinuousOn (fun t ↦ q t / (1 - t) ^ 2) (Icc 0 b) :=
    hq.continuous.continuousOn.div (by fun_prop) fun t ht ↦
      pow_ne_zero _ (by linarith [ht.2, hb.2])
  have hIpos : 0 < I := by
    obtain ⟨x, hx⟩ := hne
    have hx1 : x₀ < x := lt_of_not_ge fun h ↦ hx (h₁ x h)
    have hx2 : x < b := lt_of_not_ge fun h ↦ hx (h₂ x h)
    refine intervalIntegral.integral_pos hb0 hcont (fun t _ ↦ ?_)
      ⟨x, ⟨(hx₀.trans hx1).le, hx2.le⟩, ?_⟩
    · exact div_nonneg (h0 t) (sq_nonneg _)
    · exact div_pos (lt_of_le_of_ne (h0 x) hx.symm) (pow_pos (by linarith [hb.2]) 2)
  have hapos : 0 < a := haI ▸ mul_pos (mul_pos four_pos Real.pi_pos) hIpos
  have hzero : ∀ t, b ≤ t → prof q t = 0 := fun t ht ↦ by
    simp only [prof, h₂ t ht, mul_zero, zero_div, ite_self]
  have hz0 : ∀ t ≤ x₀, prof q t = 0 := fun t ht ↦ by
    simp only [prof, h₁ t ht, mul_zero, zero_div, ite_self]
  refine ⟨hb0, ?_, fun t ↦ ?_, hzero, ⟨x₀, hx₀, fun t ht ↦ ?_⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge t 1 with ht | ht
    · have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ 4 * Real.pi * q x / ((1 - x) ^ 2 * a)) t :=
        (contDiffAt_const.mul hq.contDiffAt).div
          (((contDiffAt_const.sub contDiffAt_id).pow 2).mul contDiffAt_const)
          (mul_ne_zero (pow_ne_zero _ (by linarith)) hapos.ne')
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact ite_eq_left hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hb.2.trans_le ht)] with x hx
      exact hzero x (le_of_lt hx)
  · simp only [prof]
    split_ifs
    · exact div_nonneg (mul_nonneg (by positivity) (h0 t))
        (mul_nonneg (sq_nonneg _) hapos.le)
    · exact le_rfl
  · rw [hz0 t ht.le, hz0 0 hx₀.le]
  · have e : ∫ t in (0 : ℝ)..b, prof q t =
        ∫ t in (0 : ℝ)..b, 4 * Real.pi / a * (q t / (1 - t) ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hb0.le] at ht
      simp only [prof, ite_eq_left (ht.2.trans_lt hb.2), ← ha]
      rw [div_mul_div_comm, mul_comm a]
    rw [e, intervalIntegral.integral_const_mul, ← hI, haI]
    field_simp

end FRS.Disc
