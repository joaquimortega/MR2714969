/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.NecessityLocal
public import FiniteRiemannSurfaces.Disc.NecessityJensen

/-!
# Interpolation in the disc: the density condition is necessary (blueprint M13, part D)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- Points moved by at most `δ / 4` from two points at distance at least `δ` stay at distance at
least `δ / 2`. -/
private theorem half_le_dd_of_dd_le {δ η : ℝ} {a b a' b' : ℂ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻)
    (ha' : a' ∈ 𝔻) (hb' : b' ∈ 𝔻) (hab : δ ≤ dd a b) (hη : η ≤ δ / 4) (haa : dd a' a ≤ η)
    (hbb : dd b' b ≤ η) : δ / 2 ≤ dd a' b' := by
  have h2 := TauCeti.hyperbolicDist_triangle ha hb ha'
  have h3 := TauCeti.hyperbolicDist_triangle ha' hb hb'
  rw [dd, TauCeti.hyperbolicDist_comm] at haa
  rw [dd] at hab hbb ⊢
  linarith

/-- For points at distance at most `1/8` the quantities `1 - |z|²` are comparable. -/
private theorem one_sub_sq_le_three_mul_of_dd_le {l w : ℂ} (hl : l ∈ 𝔻) (hw : w ∈ 𝔻)
    (h : dd w l ≤ 1 / 8) :
    1 - ‖l‖ ^ 2 ≤ 3 * (1 - ‖w‖ ^ 2) ∧ 1 - ‖w‖ ^ 2 ≤ 3 * (1 - ‖l‖ ^ 2) := by
  have h1 := norm_discInvolution_le_dd hw hl
  have h3 := one_sub_sq_le_three_mul hl hw (by linarith)
  exact ⟨h3.2, h3.1⟩

/-- The data on `Λ` obtained from data `w` at the moved points `e l`, through the local phases
`H l`, have norm controlled by the norm of `w`. -/
private theorem eLpNorm_cnt1_pullback_le {A : ℝ} {φ : ℂ → ℝ} {Λ Λ₁ : Set ℂ} (hΛc : Λ.Countable)
    (hΛ𝔻 : Λ ⊆ 𝔻) (hΛ₁ : Λ₁ ⊆ Λ) {e : ℂ → ℂ} (he : ∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ 1 / 8)
    (hinj : InjOn e Λ₁) {H : ℂ → ℂ → ℂ}
    (hH : ∀ l ∈ Λ₁, ∀ z ∈ 𝔻, dd z l < 1 → |(H l z).re - φ z| ≤ A) (w : ℂ → ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (wt φ (Λ₁.indicator fun l ↦ w (e l) * exp (H l l - H l (e l)))) p (cnt1 Λ) ≤
      ((3 * Real.exp (2 * A)).toNNReal : ℝ≥0∞) * eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) := by
  set v : ℂ → ℂ := Λ₁.indicator fun l ↦ w (e l) * exp (H l l - H l (e l)) with hv
  have hΓ𝔻 : e '' Λ₁ ⊆ 𝔻 := image_subset_iff.2 fun l hl ↦ (he l hl).1
  have hΓc : (e '' Λ₁).Countable := (hΛc.mono hΛ₁).image e
  have h1 := eLpNorm_cnt1_le_of_map hΛc hΓ𝔻 hΓc e (wt φ v) (wt φ w) (M := 3)
    (B := Real.exp (2 * A)) (by norm_num) (p := p) (fun x _ hx0 ↦ by
      have hx : x ∈ Λ₁ := by
        by_contra hx
        exact hx0 (by simp [wt, hv, indicator_of_notMem hx])
      have hx𝔻 := hΛ𝔻 (hΛ₁ hx)
      have hdd : dd (e x) x < 1 := (he x hx).2.trans_lt (by norm_num)
      refine ⟨mem_image_of_mem e hx,
        (one_sub_sq_le_three_mul_of_dd_le hx𝔻 (he x hx).1 (he x hx).2).1, ?_⟩
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), norm_wt,
        norm_wt, hv, indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := (abs_le.1 (hH x hx x hx𝔻 (by rw [dd_self]; exact one_pos))).2
      have h3 := (abs_le.1 (hH x hx (e x) (he x hx).1 hdd)).1
      rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _),
        ← Real.exp_add, Complex.sub_re]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _))
    (hinj.mono fun x hx ↦ by
      by_contra h
      exact hx.2 (by simp [wt, hv, indicator_of_notMem h])) hp
  refine h1.trans_eq ?_
  congr 1
  rw [← ENNReal.ofReal_mul (by norm_num)]
  rfl

/-- The error at the moved points of a function `f` which takes on `Λ₁` the values obtained from
`w` is controlled by the oscillation of `f e^{-H l}`. -/
private theorem eLpNorm_cnt1_error_le {A : ℝ} {φ : ℂ → ℝ} {Λ Λ₁ : Set ℂ} (hΛc : Λ.Countable)
    (hΛ𝔻 : Λ ⊆ 𝔻) (hΛ₁ : Λ₁ ⊆ Λ) {e : ℂ → ℂ} (he : ∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ 1 / 8)
    {H : ℂ → ℂ → ℂ} (hH : ∀ l ∈ Λ₁, ∀ z ∈ 𝔻, dd z l < 1 → |(H l z).re - φ z| ≤ A)
    {w f : ℂ → ℂ} (hfv : ∀ l ∈ Λ₁, f l = w (e l) * exp (H l l - H l (e l))) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (wt φ (w - f)) p (cnt1 (e '' Λ₁)) ≤
      ((3 * Real.exp A).toNNReal : ℝ≥0∞) * eLpNorm (Λ₁.indicator fun l ↦
        f (e l) * exp (-H l (e l)) - f l * exp (-H l l)) p (cnt1 Λ) := by
  set a : ℂ → ℂ := Λ₁.indicator fun l ↦ f (e l) * exp (-H l (e l)) - f l * exp (-H l l) with ha
  have hΓc : (e '' Λ₁).Countable := (hΛc.mono hΛ₁).image e
  set g := Function.invFunOn e Λ₁
  have hgm : ∀ y ∈ e '' Λ₁, g y ∈ Λ₁ ∧ e (g y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have h1 := eLpNorm_cnt1_le_of_map hΓc hΛ𝔻 hΛc g (wt φ (w - f)) a (M := 3)
    (B := Real.exp A) (by norm_num) (p := p) (fun y hy _ ↦ by
      obtain ⟨hl, hle⟩ := hgm y hy
      set l := g y
      have hl𝔻 := hΛ𝔻 (hΛ₁ hl)
      have hdd : dd (e l) l < 1 := (he l hl).2.trans_lt (by norm_num)
      refine ⟨hΛ₁ hl, hle ▸ (one_sub_sq_le_three_mul_of_dd_le hl𝔻 (he l hl).1 (he l hl).2).2, ?_⟩
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), norm_wt,
        ha, indicator_of_mem hl, ← hle]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := (abs_le.1 (hH l hl (e l) (he l hl).1 hdd)).2
      have e1 : f l * exp (-H l l) = w (e l) * exp (-H l (e l)) := by
        rw [hfv l hl, mul_assoc, ← Complex.exp_add]
        ring_nf
      have e2 : ‖f (e l) * exp (-H l (e l)) - f l * exp (-H l l)‖ =
          ‖(w - f) (e l)‖ * Real.exp (-(H l (e l)).re) := by
        rw [e1, ← sub_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Pi.sub_apply,
          norm_sub_rev]
      rw [e2, mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _))
    (fun y hy z hz hyz ↦ by
      rw [← (hgm y hy.1).2, ← (hgm z hz.1).2, hyz]) hp
  refine h1.trans_eq ?_
  congr 1
  rw [← ENNReal.ofReal_mul (by norm_num)]
  rfl

/-- One step of the iteration of D3: data on the moved points are interpolated up to an error
with at most half of their norm. -/
private theorem exists_approx (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ η₀ > (0 : ℝ),
    ∃ K' : ℝ≥0, η₀ ≤ δ / 4 ∧ η₀ ≤ 1 / 8 ∧
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K →
      ∀ Λ₁ ⊆ Λ, ∀ e : ℂ → ℂ, (∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀) → InjOn e Λ₁ →
        ∀ w : ℂ → ℂ, eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) < ∞ → ∃ f, MemP p φ f ∧
          eLpNorm (wt φ f) p dm1 ≤ K' * eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) ∧
          eLpNorm (wt φ (w - f)) p (cnt1 (e '' Λ₁)) ≤
            2⁻¹ * eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) := by
  obtain ⟨A, hA⟩ := exists_local_phase C 1
  obtain ⟨C_o, hosc⟩ := exists_osc_le_eLpNorm A
  set N₀ : ℝ := max 1 (pack δ (1 / 2))
  have : 1 ≤ N₀ := le_max_left _ _
  set C' : ℝ≥0 := (3 * Real.exp (2 * A)).toNNReal
  set D : ℝ≥0 := (3 * Real.exp A).toNNReal * N₀.toNNReal * C_o with hD
  set η₀ : ℝ := min (min (δ / 4) (1 / 8)) (1 / (2 * (D * (K * C') + 1)))
  have hη₀0 : 0 < η₀ := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have hη₀δ : η₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀8 : η₀ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η₀, hη₀0, K * C', hη₀δ, hη₀8, fun c φ μ h Λ hΛ p hp hi Λ₁ hΛ₁ e he hinj w hw ↦ ?_⟩
  set Γ := e '' Λ₁
  have hΛc : Λ.Countable := (hΛ.locFin hδ).countable
  have hΛ𝔻 := hΛ.1
  have hH : ∀ a, ∃ H : ℂ → ℂ, a ∈ 𝔻 → DifferentiableOn ℂ H (𝔻 ∩ {z | dd z a < 1}) ∧
      ∀ z ∈ 𝔻, dd z a < 1 → |(H z).re - φ z| ≤ A := by
    intro a
    by_cases ha : a ∈ 𝔻
    · obtain ⟨H, hH⟩ := hA c φ μ h a ha
      exact ⟨H, fun _ ↦ hH⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose H hH using hH
  have he8 : ∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ 1 / 8 := fun l hl ↦
    ⟨(he l hl).1, (he l hl).2.trans hη₀8⟩
  have hHA : ∀ l ∈ Λ₁, ∀ z ∈ 𝔻, dd z l < 1 → |(H l z).re - φ z| ≤ A := fun l hl ↦
    (hH l (hΛ𝔻 (hΛ₁ hl))).2
  -- the data on `Λ`
  set v : ℂ → ℂ := Λ₁.indicator fun l ↦ w (e l) * exp (H l l - H l (e l)) with hv
  have hvn : eLpNorm (wt φ v) p (cnt1 Λ) ≤ C' * eLpNorm (wt φ w) p (cnt1 Γ) :=
    eLpNorm_cnt1_pullback_le hΛc hΛ𝔻 hΛ₁ he8 hinj hHA w hp
  obtain ⟨f, hf, hfv, hfn⟩ := hi v (hvn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw))
  have hfn' : eLpNorm (wt φ f) p dm1 ≤ (K * C' : ℝ≥0) * eLpNorm (wt φ w) p (cnt1 Γ) := by
    rw [ENNReal.coe_mul, mul_assoc]
    exact hfn.trans (mul_le_mul_right hvn _)
  refine ⟨f, hf, hfn', ?_⟩
  -- the error
  set a : ℂ → ℂ := Λ₁.indicator fun l ↦ f (e l) * exp (-H l (e l)) - f l * exp (-H l l) with ha
  have han : eLpNorm a p (cnt1 Λ) ≤ ENNReal.ofReal N₀ * (C_o * ENNReal.ofReal η₀) *
      eLpNorm (wt φ f) p dm1 := by
    have h1 := eLpNorm_cnt1_le_of_local hδ hΛ hp a (wt φ f) (C_o * ENNReal.ofReal η₀)
      fun l hl ↦ by
        by_cases hl1 : l ∈ Λ₁
        swap
        · simp [ha, indicator_of_notMem hl1]
        have hl𝔻 := hΛ𝔻 hl
        rw [ha, indicator_of_mem hl1]
        exact hosc φ l hl𝔻 (H l) (hH l hl𝔻).1 (hH l hl𝔻).2 p hp f
          (hf.1.mono inter_subset_left) η₀ hη₀8 (e l) (he l hl1).1 (he l hl1).2
    exact h1.trans (mul_le_mul_right (eLpNorm_indicator_discs_le hΛc hΛ𝔻 _ _) _)
  have hEn : eLpNorm (wt φ (w - f)) p (cnt1 Γ) ≤
      ((3 * Real.exp A).toNNReal : ℝ≥0∞) * eLpNorm a p (cnt1 Λ) :=
    eLpNorm_cnt1_error_le hΛc hΛ𝔻 hΛ₁ he8 hHA
      (fun l hl ↦ by rw [hfv l (hΛ₁ hl), hv, indicator_of_mem hl]) hp
  have hsmall : D * ENNReal.ofReal η₀ * (K * C' : ℝ≥0) ≤ (2⁻¹ : ℝ≥0∞) := by
    have h1 : (D : ℝ) * η₀ * (K * C' : ℝ≥0) ≤ 2⁻¹ := by
      have h2 : η₀ ≤ 1 / (2 * (D * (K * C') + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      push_cast
      nlinarith [hη₀0]
    have h3 := ENNReal.ofReal_le_ofReal h1
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul D.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat] at h3
  calc eLpNorm (wt φ (w - f)) p (cnt1 Γ)
      ≤ ((3 * Real.exp A).toNNReal : ℝ≥0∞) * (ENNReal.ofReal N₀ * (C_o * ENNReal.ofReal η₀) *
          ((K * C' : ℝ≥0) * eLpNorm (wt φ w) p (cnt1 Γ))) :=
        hEn.trans (mul_le_mul_right (han.trans (mul_le_mul_right hfn' _)) _)
    _ = D * ENNReal.ofReal η₀ * (K * C' : ℝ≥0) * eLpNorm (wt φ w) p (cnt1 Γ) := by
        rw [hD]
        simp only [ENNReal.coe_mul, ENNReal.ofReal]
        ring
    _ ≤ 2⁻¹ * eLpNorm (wt φ w) p (cnt1 Γ) := mul_le_mul_left hsmall _

/-- The values of holomorphic functions with finite weighted norm are locally uniformly bounded
by the norm. -/
private theorem exists_norm_le_of_eLpNorm_le {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDW c C φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : r < 1) :
    ∃ B : ℝ, ∀ f, DifferentiableOn ℂ f 𝔻 → ∀ N : ℝ≥0∞, N ≠ ∞ → eLpNorm (wt φ f) p dm1 ≤ N →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B * N.toReal := by
  obtain ⟨C_D, hD⟩ := exists_value_le_eLpNorm C
  rcases le_or_gt r 0 with hr0 | hr0
  · exact ⟨0, fun f _ N _ _ z hz ↦ absurd hz (by simp [ball_eq_empty.2 hr0])⟩
  have hsub : closedBall (0 : ℂ) r ⊆ 𝔻 := closedBall_subset_ball hr
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
    (Real.continuous_exp.comp_continuousOn (h.weight.continuousOn.mono hsub))
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨M * (1 - r ^ 2)⁻¹ * C_D, fun f hf N hN hfN z hz ↦ ?_⟩
  have hzr := mem_ball_zero_iff.1 hz
  have hz𝔻 : z ∈ 𝔻 := hsub (ball_subset_closedBall hz)
  have hzpos := one_sub_sq_pos hz𝔻
  have h1 := hD c φ μ h z hz𝔻 p hp f (hf.mono inter_subset_left)
  have h2 := h1.trans (mul_le_mul_right ((eLpNorm_indicator_le _
    (measurableSet_disc_dd hz𝔻 _).nullMeasurableSet).trans hfN) _)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hN) h2
  have hs : 0 < (1 - ‖z‖ ^ 2) ^ (p.toReal)⁻¹ := Real.rpow_pos_of_pos hzpos _
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, toReal_eNorm,
    norm_wt, ENNReal.coe_toReal] at h3
  have h4 : 1 - r ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ (p.toReal)⁻¹ := by
    have h5 : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hzr.le 2
      linarith
    refine h5.trans ?_
    conv_lhs => rw [← Real.rpow_one (1 - ‖z‖ ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_ge hzpos (sub_le_self _ (sq_nonneg _))
      (inv_toReal_le_one hp)
  have h7 : Real.exp (φ z) ≤ M := hM ⟨z, ball_subset_closedBall hz, rfl⟩
  have hM0 : 0 ≤ M := (Real.exp_pos _).le.trans h7
  have h8 : (1 - r ^ 2) * (‖f z‖ * Real.exp (-φ z)) ≤ C_D * N.toReal :=
    (mul_le_mul_of_nonneg_right h4 (by positivity)).trans h3
  have e : ‖f z‖ = Real.exp (φ z) * (1 - r ^ 2)⁻¹ *
      ((1 - r ^ 2) * (‖f z‖ * Real.exp (-φ z))) := by
    rw [Real.exp_neg]
    field_simp
  rw [e]
  calc Real.exp (φ z) * (1 - r ^ 2)⁻¹ * ((1 - r ^ 2) * (‖f z‖ * Real.exp (-φ z)))
      ≤ M * (1 - r ^ 2)⁻¹ * (C_D * N.toReal) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h7 (inv_nonneg.2 hr2.le)) h8
          (mul_nonneg hr2.le (by positivity)) (mul_nonneg hM0 (inv_nonneg.2 hr2.le))
    _ = M * (1 - r ^ 2)⁻¹ * C_D * N.toReal := by ring

/-- A series of functions of the space whose norms decrease like `2⁻ⁿ` converges to a function of
the space. -/
private theorem exists_memP_hasSum {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) 𝔻) {M : ℝ≥0∞}
    (hM : M ≠ ∞) (hfn : ∀ n, eLpNorm (wt φ (f n)) p dm1 ≤ M * 2⁻¹ ^ n) :
    ∃ g, MemP p φ g ∧ eLpNorm (wt φ g) p dm1 ≤ 2 * M ∧
      ∀ z ∈ 𝔻, HasSum (fun n ↦ f n z) (g z) := by
  have hφ := h.weight.continuousOn
  have hsum : ∑' n, M * (2⁻¹ : ℝ≥0∞) ^ n = 2 * M := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  have htot : 2 * M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM
  set b : ℕ → ℝ := fun n ↦ (M * 2⁻¹ ^ n).toReal
  have hbfin : ∀ n, M * (2⁻¹ : ℝ≥0∞) ^ n ≠ ∞ := fun n ↦
    ENNReal.mul_ne_top hM (ENNReal.pow_ne_top (by norm_num))
  have hbs : Summable b := ENNReal.summable_toReal (hsum ▸ htot)
  have hbound : ∀ r < (1 : ℝ), ∃ B : ℝ, ∀ n, ∀ z ∈ ball (0 : ℂ) r, ‖f n z‖ ≤ B * b n := by
    intro r hr
    obtain ⟨B, hB⟩ := exists_norm_le_of_eLpNorm_le h hp hr
    exact ⟨B, fun n z hz ↦ hB (f n) (hf n) _ (hbfin n) (hfn n) z hz⟩
  have hsz : ∀ z ∈ 𝔻, Summable fun n ↦ f n z := by
    intro z hz
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hz)
    obtain ⟨B, hB⟩ := hbound r hr2
    exact Summable.of_norm_bounded (hbs.mul_left B) fun n ↦ hB n z (mem_ball_zero_iff.2 hr1)
  set g : ℂ → ℂ := fun z ↦ ∑' n, f n z
  have hgd : DifferentiableOn ℂ g 𝔻 := by
    intro z hz
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hz)
    obtain ⟨B, hB⟩ := hbound r hr2
    have h1 := differentiableOn_tsum_of_summable_norm (hbs.mul_left B)
      (fun n ↦ (hf n).mono (ball_subset_ball hr2.le)) isOpen_ball hB
    exact (h1.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hr1))).differentiableWithinAt
  -- the norm
  have hgn : eLpNorm (wt φ g) p dm1 ≤ 2 * M := by
    set S : ℕ → ℂ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, wt φ (f k) with hS
    have hSm : ∀ n, AEStronglyMeasurable (S n) dm1 := fun n ↦
      Finset.aestronglyMeasurable_sum _ fun k _ ↦
        aestronglyMeasurable_wt hφ (hf k).continuousOn
    have hlim : ∀ᵐ z ∂dm1, Tendsto (fun n ↦ S n z) atTop (𝓝 (wt φ g z)) := by
      refine ae_mem_dm1.mono fun z hz ↦ ?_
      have h1 := ((hsz z hz).hasSum.mul_right (Real.exp (-φ z) : ℂ)).tendsto_sum_nat
      simpa only [hS, Finset.sum_apply, wt] using h1
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hSm _
      (aestronglyMeasurable_wt hφ hgd.continuousOn) hlim).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
    rw [← hsum]
    refine (eLpNorm_sum_le hp).trans ?_
    exact (Finset.sum_le_sum fun k _ ↦ hfn k).trans (sum_le_tsum _)
  exact ⟨g, ⟨hgd, hgn.trans_lt (lt_top_iff_ne_top.2 htot)⟩, hgn, fun z hz ↦ (hsz z hz).hasSum⟩

/-- Stability of interpolation under a small motion of the points. -/
theorem exists_interpWith_of_dd_le (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ η₀ > (0 : ℝ),
    ∃ K' : ℝ≥0, η₀ ≤ δ / 4 ∧ η₀ ≤ 1 / 8 ∧
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K →
      ∀ Λ₁ ⊆ Λ, ∀ e : ℂ → ℂ, (∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀) →
        InjOn e Λ₁ ∧ IsInterpWith p φ (e '' Λ₁) K' := by
  obtain ⟨η₀, hη₀, K₁, hδ4, h8, hstep⟩ := exists_approx C hδ K
  refine ⟨η₀, hη₀, 2 * K₁, hδ4, h8, fun c φ μ h Λ hΛ p hp hi Λ₁ hΛ₁ e he ↦ ?_⟩
  have hinj : InjOn e Λ₁ := by
    intro a ha b hb hab
    by_contra hne
    have h1 := half_le_dd_of_dd_le (hΛ.1 (hΛ₁ ha)) (hΛ.1 (hΛ₁ hb)) (he a ha).1 (he b hb).1
      (hΛ.2 a (hΛ₁ ha) b (hΛ₁ hb) hne) hδ4 (he a ha).2 (he b hb).2
    rw [hab, dd_self] at h1
    linarith
  refine ⟨hinj, fun v hv ↦ ?_⟩
  set Γ := e '' Λ₁
  have hΓ𝔻 : Γ ⊆ 𝔻 := image_subset_iff.2 fun l hl ↦ (he l hl).1
  have hΓc : Γ.Countable := (((hΛ.locFin hδ).countable).mono hΛ₁).image e
  set N : (ℂ → ℂ) → ℝ≥0∞ := fun w ↦ eLpNorm (wt φ w) p (cnt1 Γ)
  change N v < ∞ at hv
  have hF : ∀ w, ∃ f, N w < ∞ → MemP p φ f ∧ eLpNorm (wt φ f) p dm1 ≤ K₁ * N w ∧
      N (w - f) ≤ 2⁻¹ * N w := by
    intro w
    by_cases hw : N w < ∞
    · obtain ⟨f, hf⟩ := hstep c φ μ h Λ hΛ p hp hi Λ₁ hΛ₁ e he hinj w hw
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose F hF using hF
  set w : ℕ → ℂ → ℂ := fun n ↦ (fun u ↦ u - F u)^[n] v
  have hw0 : w 0 = v := rfl
  have hws : ∀ n, w (n + 1) = w n - F (w n) := fun n ↦
    Function.iterate_succ_apply' (fun u ↦ u - F u) n v
  have hwn : ∀ n, N (w n) ≤ 2⁻¹ ^ n * N v := by
    intro n
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      have h1 : N (w n) < ∞ := ih.trans_lt (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top (by norm_num)) hv)
      rw [hws, pow_succ', mul_assoc]
      exact (hF (w n) h1).2.2.trans (mul_le_mul_right ih _)
  have hwfin : ∀ n, N (w n) < ∞ := fun n ↦
    (hwn n).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) hv)
  set f : ℕ → ℂ → ℂ := fun n ↦ F (w n) with hf
  have hfm : ∀ n, MemP p φ (f n) := fun n ↦ (hF (w n) (hwfin n)).1
  have hfn : ∀ n, eLpNorm (wt φ (f n)) p dm1 ≤ (K₁ * N v) * 2⁻¹ ^ n := by
    intro n
    refine (hF (w n) (hwfin n)).2.1.trans ?_
    rw [mul_assoc, mul_comm (N v)]
    exact mul_le_mul_right (hwn n) _
  obtain ⟨g, hg, hgn, hsz⟩ := exists_memP_hasSum h hp (fun n ↦ (hfm n).1)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hv).ne hfn
  refine ⟨g, hg, fun γ hγ ↦ ?_, by rwa [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]⟩
  -- the values
  have hγ𝔻 := hΓ𝔻 hγ
  have hpart : ∀ n, ∑ k ∈ Finset.range n, f k γ = v γ - w n γ := by
    intro n
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hws, Pi.sub_apply]
      simp only [hf]
      ring
  have hwγ : Tendsto (fun n ↦ w n γ) atTop (𝓝 0) := by
    set s : ℝ := (1 - ‖γ‖ ^ 2) ^ (p.toReal)⁻¹ with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos (one_sub_sq_pos hγ𝔻) _
    have h1 : ∀ n, ‖w n γ‖ ≤ (2⁻¹ : ℝ) ^ n * (N v).toReal * (s⁻¹ * Real.exp (φ γ)) := by
      intro n
      have h2 := (enorm_le_eLpNorm_cnt1 hΓ𝔻 hΓc (wt φ (w n)) hp hγ).trans (hwn n)
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (by norm_num)) hv.ne) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← hs, ENNReal.toReal_ofReal hs0.le,
        toReal_eNorm, norm_wt, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h3
      have e : ‖w n γ‖ = s * (‖w n γ‖ * Real.exp (-φ γ)) * (s⁻¹ * Real.exp (φ γ)) := by
        rw [Real.exp_neg]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    refine squeeze_zero_norm h1 ?_
    have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    simpa using (h4.mul_const (N v).toReal).mul_const (s⁻¹ * Real.exp (φ γ))
  have h1 := (hsz γ hγ𝔻).tendsto_sum_nat
  have h2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k γ) atTop (𝓝 (v γ)) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hwγ
  exact tendsto_nhds_unique h1 h2

/-- The integral in Jensen's formula on a circle of radius `s ≤ tanh (r / 2)` is at most the
integral of the truncated Green function of radius `r`. -/
private theorem ofReal_setIntegral_log_le {μ : Measure ℂ} {r s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsr : s ≤ Real.tanh (r / 2)) :
    ENNReal.ofReal (∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ) ≤
      ∫⁻ w in 𝔻, ENNReal.ofReal (gR r (dd 0 w)) ∂μ := by
  have hsub : ball (0 : ℂ) s ⊆ 𝔻 := ball_subset_ball hs1.le
  have h2 : ∀ w ∈ ball (0 : ℂ) s, ENNReal.ofReal (Real.log (s / ‖w‖)) ≤
      ENNReal.ofReal (gR r (dd 0 w)) := by
    intro w hw
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gR_dd_zero_of_norm_lt _ (mem_ball_zero_iff.1 (hsub hw))]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have h3 : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [Real.log_div hs0.ne' h3.ne']
    exact le_max_of_le_right (sub_le_sub_right (Real.log_le_log hs0 hsr) _)
  have h4 : ∀ w ∈ ball (0 : ℂ) s, 0 ≤ Real.log (s / ‖w‖) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    exact Real.log_nonneg ((one_le_div (norm_pos_iff.2 hw0)).2 (mem_ball_zero_iff.1 hw).le)
  by_cases hi : Integrable (fun w ↦ Real.log (s / ‖w‖)) (μ.restrict (ball 0 s))
  swap
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le
  rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_ball).mono h4)]
  exact (setLIntegral_mono' measurableSet_ball h2).trans (lintegral_mono_set hsub)

/-- Jensen with an `L^p` bound. -/
theorem tsum_gR_le_of_zeros {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemP p φ f) (h0 : f 0 = (Real.exp (φ 0) : ℝ))
    {K₂ : ℝ≥0} (hK : 1 ≤ K₂)
    (hn : eLpNorm (wt φ f) p dm1 ≤ K₂) {Z : Set ℂ} (hZ : LocFin Z) (hz : ∀ a ∈ Z, f a = 0) {R : ℝ}
    (hR : 1 ≤ R) : ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) ≤ ENNReal.ofReal (Real.log K₂) +
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
  have hφ := h.weight.continuousOn
  have hf0 : f 0 ≠ 0 := by
    rw [h0]
    exact_mod_cast (Real.exp_pos _).ne'
  have hK1 : (1 : ℝ) ≤ K₂ := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K₂ := one_pos.trans_le hK1
  obtain ⟨s, hs, hs0, hs1, hmean⟩ := exists_radius hφ hp hf.1 hf0 hK0 hR
    (by rwa [ENNReal.ofReal_coe_nnreal])
  set tR := Real.tanh (R / 2)
  have htR0 : 0 < tR := tanh_pos_of_pos (by linarith)
  have hg : ∀ a ∈ 𝔻, gR R (dd 0 a) = max 0 (Real.log tR - Real.log ‖a‖) := fun a ha ↦
    gR_dd_zero_of_norm_lt R (mem_ball_zero_iff.1 ha)
  have hsub : closedBall (0 : ℂ) s ⊆ 𝔻 := closedBall_subset_ball hs1
  set J : ℝ := (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ with hJ
  have hjw : Real.circleAverage φ 0 s - φ 0 = J :=
    jensen_weight h.weight h.upper ⟨hs0, hs1⟩
  have hfin : ∀ S : Finset Z, ∑ a ∈ S, gR R (dd 0 (a : ℂ)) ≤ Real.log K₂ + J := by
    intro S
    set S₀ : Finset ℂ := (S.image Subtype.val).filter fun a ↦ ‖a‖ < tR with hS₀
    have hmem : ∀ a ∈ S₀, a ∈ Z ∧ ‖a‖ < tR := by
      intro a ha
      rw [hS₀, Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨x, _, rfl⟩, h2⟩ := ha
      exact ⟨x.property, h2⟩
    have ha0 : ∀ a ∈ Z, 0 < ‖a‖ := fun a ha ↦
      norm_pos_iff.2 fun h' ↦ hf0 (h' ▸ hz a ha)
    have e1 : ∑ a ∈ S, gR R (dd 0 (a : ℂ)) = ∑ a ∈ S₀, Real.log (tR / ‖a‖) := by
      have e2 : ∑ a ∈ S, gR R (dd 0 (a : ℂ)) =
          ∑ a ∈ S.image Subtype.val, max 0 (Real.log tR - Real.log ‖a‖) := by
        rw [Finset.sum_image Subtype.val_injective.injOn]
        exact Finset.sum_congr rfl fun a _ ↦ hg a (hZ.1 a.property)
      rw [e2, hS₀, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha
      have h1 := ha0 _ x.property
      split_ifs with h2
      · rw [Real.log_div htR0.ne' h1.ne', max_eq_right]
        exact sub_nonneg.2 (Real.log_le_log h1 h2.le)
      · exact max_eq_left (sub_nonpos.2 (Real.log_le_log htR0 (not_lt.1 h2)))
    have h3 := jensen_fun hs0 ((hf.1.analyticOnNhd isOpen_ball).mono hsub) hf0 S₀ fun a ha ↦
      ⟨mem_ball_zero_iff.2 ((hmem a ha).2.trans_le hs.1), hz a (hmem a ha).1⟩
    have h4 : ∑ a ∈ S₀, Real.log (tR / ‖a‖) ≤ ∑ a ∈ S₀, Real.log (s / ‖a‖) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h1 := ha0 a (hmem a ha).1
      exact Real.log_le_log (div_pos htR0 h1) (div_le_div_of_nonneg_right hs.1 h1.le)
    have h5 : Real.log ‖f 0‖ = φ 0 := by
      rw [h0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.log_exp]
    rw [e1]
    linarith
  have hint : ENNReal.ofReal J ≤
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
    have h1 := ofReal_setIntegral_log_le (μ := μ) (r := R + 1) hs0 hs1 hs.2
    have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    rw [hJ, ENNReal.ofReal_mul (inv_nonneg.2 hπ.le), ENNReal.ofReal_inv_of_pos hπ, mul_comm,
      ← div_eq_mul_inv]
    exact ENNReal.div_le_div_right h1 _
  refine CompleteLattice.summable.tsum_le_of_sum_le fun S ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun a : Z ↦ gR R (dd 0 (a : ℂ)))
    fun a _ ↦ le_max_left _ _]
  exact (ENNReal.ofReal_le_ofReal (hfin S)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl hint))

/-- The point at distance `η` closer to `z` than `l`, on the hyperbolic geodesic from `z`
to `l`. -/
private noncomputable def moveTowards (z : ℂ) (η : ℝ) (l : ℂ) : ℂ :=
  discInvolution z
    ((Real.tanh ((dd z l - η) / 2) / Real.tanh (dd z l / 2) : ℝ) * discInvolution z l)

/-- The distance from `z`, read at the origin through `discInvolution z`. -/
private theorem dd_eq_dd_zero_discInvolution (z w : ℂ) :
    dd z w = dd 0 (discInvolution z w) := by
  rw [dd_symm z w, dd_eq_artanh, dd_zero_left]

/-- The moved point lies in the disc, at distance at most `η` from `l` and at distance
`dd z l - η` from `z`. -/
private theorem dd_moveTowards {z l : ℂ} (hz : z ∈ 𝔻) (hl : l ∈ 𝔻) {η : ℝ} (hη : 0 < η)
    (hη8 : η ≤ 1 / 8) (hd2 : 1 / 2 < dd z l) :
    moveTowards z η l ∈ 𝔻 ∧ dd (moveTowards z η l) l ≤ η ∧
      dd z (moveTowards z η l) = dd z l - η := by
  have hz1 := mem_ball_zero_iff.1 hz
  set ψ := discInvolution z with hψ
  have hψm : MapsTo ψ 𝔻 𝔻 := mapsTo_discInvolution hz1
  have hψψ : ∀ w ∈ 𝔻, ψ (ψ w) = w := fun w hw ↦
    discInvolution_discInvolution hz1 (mem_ball_zero_iff.1 hw).le
  set d := dd z l with hd
  have hψl : ‖ψ l‖ = Real.tanh (d / 2) := by
    rw [hψ, norm_discInvolution_eq_tanh hl hz, hd, dd_symm]
  have ha : 0 < Real.tanh ((d - η) / 2) := tanh_pos_of_pos (by linarith)
  have hb : 0 < Real.tanh (d / 2) := tanh_pos_of_pos (by linarith)
  set u : ℂ := ψ l / (Real.tanh (d / 2) : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, hψl, div_self hb.ne']
  have hψlu : ψ l = (Real.tanh (d / 2) : ℂ) * u := by
    rw [hu, mul_div_cancel₀]
    exact_mod_cast hb.ne'
  set v : ℂ := (Real.tanh ((d - η) / 2) : ℂ) * u with hv
  have hvn : ‖v‖ = Real.tanh ((d - η) / 2) := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hu1, mul_one]
  have hv𝔻 : v ∈ 𝔻 := mem_ball_zero_iff.2 (hvn ▸ Real.tanh_lt_one _)
  have hev : moveTowards z η l = ψ v := by
    rw [moveTowards, ← hψ, ← hd, hv, hu]
    congr 1
    push_cast
    ring
  have hle : Real.tanh ((d - η) / 2) ≤ Real.tanh (d / 2) :=
    Real.tanh_strictMono.monotone (by linarith)
  rw [hev]
  refine ⟨hψm hv𝔻, ?_, ?_⟩
  · have h1 : dd (ψ v) l = dd v (ψ l) := by
      rw [← dd_map hz hv𝔻 (hψm hl), ← hψ, hψψ l hl]
    rw [h1, dd, hψlu, hv, hyperbolicDist_radial ha.le hle (Real.tanh_lt_one _) hu1,
      Real.artanh_tanh, Real.artanh_tanh]
    linarith
  · rw [dd_eq_dd_zero_discInvolution z, ← hψ, hψψ v hv𝔻, dd_zero_left, hvn,
      Real.artanh_tanh]
    ring

/-- The mass of the kernel at `z`, read at the origin for the measure moved by
`discInvolution z`. -/
private theorem setLIntegral_gR_map_discInvolution {z : ℂ} (hz : z ∈ 𝔻) (μ : Measure ℂ) (r : ℝ) :
    ∫⁻ w in 𝔻, ENNReal.ofReal (gR r (dd 0 w)) ∂(μ.restrict 𝔻).map (discInvolution z) =
      ∫⁻ w in 𝔻, ENNReal.ofReal (gR r (dd z w)) ∂μ := by
  have hψm : MapsTo (discInvolution z) 𝔻 𝔻 := mapsTo_discInvolution (mem_ball_zero_iff.1 hz)
  have hψmeas : Measurable (discInvolution z) := by unfold discInvolution; fun_prop
  rw [setLIntegral_map measurableSet_ball (measurable_gR r 0).ennreal_ofReal hψmeas,
    Measure.restrict_restrict (hψmeas measurableSet_ball),
    inter_eq_self_of_subset_right (s := discInvolution z ⁻¹' 𝔻) hψm]
  exact setLIntegral_congr_fun measurableSet_ball fun w _ ↦ by
    simp only [dd_eq_dd_zero_discInvolution z w]

/-- The numerator of the density only sees the points at distance larger than `1/2`. -/
private theorem discSum_eq_tsum (R : ℝ) (Λ : Set ℂ) (z : ℂ) :
    discSum R Λ z =
      ∑' l : {l | l ∈ Λ ∧ 1 / 2 < dd z l}, ENNReal.ofReal (gR R (dd z l)) := by
  have hkap : ∀ l, ENNReal.ofReal (kap R z l) =
      {l | 1 / 2 < dd z l}.indicator (fun l ↦ ENNReal.ofReal (gR R (dd z l))) l := by
    intro l
    by_cases hl : 1 / 2 < dd z l
    · rw [kap, ite_eq_left hl, indicator_of_mem (show l ∈ {l | 1 / 2 < dd z l} from hl)]
    · rw [kap, ite_eq_right hl, indicator_of_notMem (show l ∉ {l | 1 / 2 < dd z l} from hl),
        ENNReal.ofReal_zero]
  rw [discSum, tsum_congr fun l : Λ ↦ hkap l, tsum_subtype Λ
    ({l | 1 / 2 < dd z l}.indicator fun l ↦ ENNReal.ofReal (gR R (dd z l))),
    indicator_indicator, ← tsum_subtype]
  rfl

/-- Jensen's inequality at `z` for a function of the space with the largest possible value at `z`:
the sum of the Green function over its separated zeros is at most the mass of the kernel plus a
constant. -/
private theorem tsum_gR_le_discMass {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ 𝔻) {f : ℂ → ℂ} (hfm : MemP p φ f)
    (hfz : f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ)) {K₃ : ℝ≥0}
    (hK : 1 ≤ K₃) (hfn : eLpNorm (wt φ f) p dm1 ≤ K₃) {δ : ℝ} (hδ : 0 < δ) {Γ : Set ℂ}
    (hΓ : Sep δ Γ) (hf0 : ∀ γ ∈ Γ, f γ = 0) {R : ℝ} (hR : 1 ≤ R) :
    ∑' γ : Γ, ENNReal.ofReal (gR R (dd z γ)) ≤
      discMass R μ z + ENNReal.ofReal (Real.log K₃ + 2 * C + C / Real.pi) := by
  have hz1 := mem_ball_zero_iff.1 hz
  set ψ := discInvolution z
  have hψm : MapsTo ψ 𝔻 𝔻 := mapsTo_discInvolution hz1
  have hψψ : ∀ w ∈ 𝔻, ψ (ψ w) = w := fun w hw ↦
    discInvolution_discInvolution hz1 (mem_ball_zero_iff.1 hw).le
  have hψ0 : ψ 0 = z := discInvolution_zero_right z
  have hΓ𝔻 := hΓ.1
  -- the point `z` is moved to `0`
  set t : ℝ := (p.toReal)⁻¹
  set φ' := shiftW φ z t with hφ'
  set μ' := (μ.restrict 𝔻).map ψ
  have h' : IsDW c C φ' μ' := isDW_shiftW h hz t
  set g := f ∘ ψ with hg
  have hgn : eLpNorm (wt φ' g) p dm1 = eLpNorm (wt φ f) p dm1 :=
    eLpNorm_shiftW h.weight.continuousOn hfm.1 hz hp
  have hgm : MemP p φ' g :=
    ⟨hfm.1.comp (differentiableOn_discInvolution hz1) hψm, hgn ▸ hfm.2⟩
  have hg0 : g 0 = (Real.exp (φ' 0) : ℝ) := by
    have hpos := one_sub_sq_pos hz
    have e1 : φ' 0 = φ z - t * Real.log (1 - ‖z‖ ^ 2) := by
      simp [hφ', shiftW, sub_eq_add_neg]
    rw [hg, Function.comp_apply, hψ0, hfz, e1, Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 2
    ring
  set Z : Set ℂ := ψ '' Γ with hZ
  have hZsep : Sep δ Z := by
    refine ⟨image_subset_iff.2 fun γ hγ ↦ hψm (hΓ𝔻 hγ), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [dd_map hz (hΓ𝔻 ha) (hΓ𝔻 hb)]
    exact hΓ.2 a ha b hb fun h' ↦ hab (h' ▸ rfl)
  have hgZ : ∀ a ∈ Z, g a = 0 := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [hg, Function.comp_apply, hψψ γ (hΓ𝔻 hγ), hf0 γ hγ]
  have hJ := tsum_gR_le_of_zeros h' hp hgm hg0 hK (hgn ▸ hfn) (hZsep.locFin hδ) hgZ hR
  rw [setLIntegral_gR_map_discInvolution hz] at hJ
  have hinj : InjOn ψ Γ := fun a ha b hb hab ↦ by
    rw [← hψψ a (hΓ𝔻 ha), ← hψψ b (hΓ𝔻 hb), hab]
  have hsum : ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) =
      ∑' γ : Γ, ENNReal.ofReal (gR R (dd z γ)) := by
    rw [hZ, tsum_image (fun a ↦ ENNReal.ofReal (gR R (dd 0 a))) hinj]
    exact tsum_congr fun γ ↦ by rw [dd_eq_dd_zero_discInvolution z]
  have hA5 := discMass_bounds h (R := R + 1) (by linarith) hz
  have hA5' := discMass_bounds h (R := R) hR hz
  rw [← hsum]
  refine hJ.trans ?_
  have h1 := hA5.2.2.1.trans (add_le_add hA5'.2.2.2 le_rfl)
  refine (add_le_add le_rfl h1).trans_eq ?_
  have hlog : 0 ≤ Real.log K₃ := Real.log_nonneg (by exact_mod_cast hK)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hlog (by positivity)]
  ring

/-- D6: interpolation implies the upper bound of the density. -/
theorem discSum_le_of_interp (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) :
    ∃ η B : ℝ, 0 < η ∧ ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpWith p φ Λ K → ∀ z ∈ 𝔻, ∀ R > 1,
        ENNReal.ofReal (1 + η) * discSum R Λ z ≤ discMass R μ z + ENNReal.ofReal B := by
  obtain ⟨η₀, hη₀, K', hδ4, h8, hD3⟩ := exists_interpWith_of_dd_le C hδ K
  obtain ⟨K₂, hD4⟩ := exists_vanishing_test_function c C hc (half_pos hδ) K'
  set K₃ : ℝ≥0 := max 1 K₂
  refine ⟨η₀ / 2, Real.log K₃ + 2 * C + C / Real.pi, by positivity,
    fun φ μ h Λ hΛ p hp hi z hz R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  -- the points moved towards `z`
  set Λ₁ : Set ℂ := {l | l ∈ Λ ∧ 1 / 2 < dd z l}
  set e : ℂ → ℂ := moveTowards z η₀
  have hmove : ∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀ ∧ dd z (e l) = dd z l - η₀ := fun l hl ↦
    dd_moveTowards hz (hΛ.1 hl.1) hη₀ h8 hl.2
  obtain ⟨hinj, hiΓ⟩ := hD3 c φ μ h Λ hΛ p hp hi Λ₁ (fun l hl ↦ hl.1) e
    fun l hl ↦ ⟨(hmove l hl).1, (hmove l hl).2.1⟩
  have hΓsep : Sep (δ / 2) (e '' Λ₁) := by
    refine ⟨image_subset_iff.2 fun l hl ↦ (hmove l hl).1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hne : a ≠ b := fun h' ↦ hab (h' ▸ rfl)
    exact half_le_dd_of_dd_le (hΛ.1 ha.1) (hΛ.1 hb.1) (hmove a ha).1 (hmove b hb).1
      (hΛ.2 a ha.1 b hb.1 hne) hδ4 (hmove a ha).2.1 (hmove b hb).2.1
  obtain ⟨f, hfm, hf0, hfz, hfn⟩ := hD4 φ μ h _ hΓsep p hp hiΓ z hz fun γ hγ ↦ by
    obtain ⟨l, hl, rfl⟩ := hγ
    rw [(hmove l hl).2.2]
    linarith [hl.2]
  have hright := tsum_gR_le_discMass h hp hz hfm hfz (K₃ := K₃) (le_max_left _ _)
    (hfn.trans (by exact_mod_cast le_max_right _ _)) (half_pos hδ) hΓsep hf0 hR.le
  have hleft : ENNReal.ofReal (1 + η₀ / 2) * discSum R Λ z ≤
      ∑' γ : e '' Λ₁, ENNReal.ofReal (gR R (dd z γ)) := by
    rw [tsum_image (fun a ↦ ENNReal.ofReal (gR R (dd z a))) hinj, discSum_eq_tsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l ↦ ?_
    rw [(hmove l l.property).2.2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_gR_sub hR0 l.property.2 hη₀ (h8.trans (by norm_num)))
  exact hleft.trans hright

end FRS.Disc
