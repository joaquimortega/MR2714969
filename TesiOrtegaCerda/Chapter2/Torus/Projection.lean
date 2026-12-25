/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Torus.Corner
public import CharpentierOrtegaCerda.OneVar.Factorization

/-!
# M22: the negative parts of the Laurent series of `g` are bounded

`norm_lminus_le_of_denominator` (one variable): if `q = c ζ ^ m e ^ g` on `r < |ζ| < 1` and a
polynomial of degree at most `N` times `q` is holomorphic in the disc, then the part of `g` with
negative exponents is bounded by `(2N + |m|) log (1 / (1 - r / σ))` outside the circle of radius
`σ`.

The boundedness of these parts gives, in `n` variables, a function `G` holomorphic in the
polydisc with `g - G` bounded on a corner (`exists_sub_bounded`, in `Proposition22`).

Blueprint `M22_RudinDn.md`; this is C3 of `reviews/rv5_M21_M22.md`.
-/

@[expose] public section

open Metric Set Filter Topology Complex Polynomial
open scoped Real

namespace Tesi.Torus

variable {n : ℕ} {r : ℝ}

/-- `‖log (1 - x)‖ ≤ log (1 / (1 - ‖x‖))` in the unit disc. -/
theorem norm_log_one_sub_le {x : ℂ} (hx : ‖x‖ < 1) : ‖log (1 - x)‖ ≤ -Real.log (1 - ‖x‖) := by
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log hx)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, sub_zero] at h1
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖x‖) (by rwa [abs_norm])
  rw [← norm_neg]
  refine h1.norm_le_of_bounded h2 fun k ↦ le_of_eq ?_
  rw [norm_div, norm_pow]
  congr 1
  rw [show ((k + 1 : ℕ) : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The logarithm of `∏ (1 - a / ζ)` for roots `a` in `|a| ≤ r`. -/
noncomputable def rootLog (M : Multiset ℂ) (ζ : ℂ) : ℂ := (M.map fun a ↦ log (1 - a / ζ)).sum

theorem rootLog_cons (a : ℂ) (M : Multiset ℂ) :
    rootLog (a ::ₘ M) = fun ζ ↦ log (1 - a / ζ) + rootLog M ζ := by
  funext ζ
  simp [rootLog]

theorem norm_div_lt_one_of_le (hr : 0 ≤ r) {a ζ : ℂ} (ha : ‖a‖ ≤ r) (hζ : r < ‖ζ‖) :
    ‖a / ζ‖ < 1 := by
  rw [norm_div, div_lt_one (hr.trans_lt hζ)]
  exact ha.trans_lt hζ

theorem one_sub_div_mem_slitPlane (hr : 0 ≤ r) {a ζ : ℂ} (ha : ‖a‖ ≤ r) (hζ : r < ‖ζ‖) :
    1 - a / ζ ∈ slitPlane := by
  refine Or.inl ?_
  have h := (re_le_norm (a / ζ)).trans_lt (norm_div_lt_one_of_le hr ha hζ)
  simpa using h

theorem differentiableOn_rootLog (hr : 0 ≤ r) {M : Multiset ℂ} (hM : ∀ a ∈ M, ‖a‖ ≤ r) :
    DifferentiableOn ℂ (rootLog M) {ζ | r < ‖ζ‖} := by
  induction M using Multiset.induction_on with
  | empty =>
    have : rootLog 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [rootLog]
    rw [this]
    exact differentiableOn_const _
  | cons a M ih =>
    rw [rootLog_cons]
    refine DifferentiableOn.add (fun ζ hζ ↦ ?_) (ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb))
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans_lt hζ)
    have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 - a / ζ) ζ :=
      (differentiableAt_const (c := (1 : ℂ))).sub
        ((differentiableAt_const (c := a)).div differentiableAt_id h0)
    exact (hd.clog (one_sub_div_mem_slitPlane hr (hM a (Multiset.mem_cons_self a M)) hζ))
      |>.differentiableWithinAt

theorem tendsto_rootLog (M : Multiset ℂ) : Tendsto (rootLog M) (cocompact ℂ) (𝓝 0) := by
  have h1 : ∀ a : ℂ, Tendsto (fun ζ : ℂ ↦ log (1 - a / ζ)) (cocompact ℂ) (𝓝 0) := by
    intro a
    have h2 : Tendsto (fun ζ : ℂ ↦ 1 - a / ζ) (cocompact ℂ) (𝓝 1) := by
      have h3 : Tendsto (fun ζ : ℂ ↦ ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      simpa [div_eq_mul_inv] using (h3.const_mul a).const_sub 1
    have h4 := (continuousAt_clog one_mem_slitPlane).tendsto.comp h2
    rwa [log_one] at h4
  induction M using Multiset.induction_on with
  | empty =>
    have : rootLog 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [rootLog]
    rw [this]
    exact tendsto_const_nhds
  | cons a M ih =>
    rw [rootLog_cons]
    simpa using (h1 a).add ih

theorem norm_rootLog_le (hr : 0 ≤ r) {M : Multiset ℂ} (hM : ∀ a ∈ M, ‖a‖ ≤ r) {σ : ℝ}
    (hσ : r < σ) {ζ : ℂ} (hζ : σ < ‖ζ‖) :
    ‖rootLog M ζ‖ ≤ M.card * -Real.log (1 - r / σ) := by
  have h1 : ∀ a : ℂ, ‖a‖ ≤ r → ‖log (1 - a / ζ)‖ ≤ -Real.log (1 - r / σ) := by
    intro a ha
    have h2 := norm_div_lt_one_of_le hr ha (hσ.trans hζ)
    refine (norm_log_one_sub_le h2).trans (neg_le_neg ?_)
    have h3 : r / σ < 1 := (div_lt_one (hr.trans_lt hσ)).2 hσ
    refine Real.log_le_log (by linarith) (sub_le_sub_left ?_ _)
    rw [norm_div]
    exact div_le_div₀ hr ha (hr.trans_lt hσ) hζ.le
  induction M using Multiset.induction_on with
  | empty => simp [rootLog]
  | cons a M ih =>
    rw [rootLog_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (norm_add_le _ _).trans (add_le_add
      (ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb)) (h1 a (hM a (Multiset.mem_cons_self a M)))
      |>.trans_eq (by ring) |>.trans_eq' (by ring))

theorem prod_sub_eq_pow_mul_exp_rootLog (hr : 0 ≤ r) {M : Multiset ℂ} (hM : ∀ a ∈ M, ‖a‖ ≤ r)
    {ζ : ℂ} (hζ : r < ‖ζ‖) :
    (M.map fun a ↦ ζ - a).prod = ζ ^ M.card * exp (rootLog M ζ) := by
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans_lt hζ)
  induction M using Multiset.induction_on with
  | empty => simp [rootLog]
  | cons a M ih =>
    have hne := slitPlane_ne_zero
      (one_sub_div_mem_slitPlane hr (hM a (Multiset.mem_cons_self a M)) hζ)
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb),
      rootLog_cons, Multiset.card_cons]
    simp only [exp_add, exp_log hne]
    field_simp
    ring

/-- A polynomial splits into the factor with the roots in `|a| ≤ r`, which is monic, and a factor
without zeros in a slightly larger disc. -/
theorem exists_split_roots {A : ℂ[X]} (hA : A ≠ 0) (hr1 : r < 1) :
    ∃ (B : Multiset ℂ) (A₂ : ℂ[X]) (t : ℝ), (∀ a ∈ B, ‖a‖ ≤ r) ∧ B.card ≤ A.natDegree ∧
      r < t ∧ t < 1 ∧ (∀ w : ℂ, ‖w‖ ≤ t → A₂.eval w ≠ 0) ∧
      ∀ w : ℂ, A.eval w = (B.map fun a ↦ w - a).prod * A₂.eval w := by
  classical
  set B := A.roots.filter fun a ↦ ‖a‖ ≤ r with hB
  set B' := A.roots.filter fun a ↦ ¬ ‖a‖ ≤ r with hB'
  set S : Finset ℝ := insert 1 (B'.toFinset.image fun a ↦ ‖a‖)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hmin : r < S.min' hSne := by
    refine (Finset.lt_min'_iff _ _).2 fun x hx ↦ ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hr1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact not_le.1 (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 ha)).2
  have hmin1 : S.min' hSne ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨B, C A.leadingCoeff * (B'.map fun a ↦ X - C a).prod, (r + S.min' hSne) / 2,
    fun a ha ↦ (Multiset.mem_filter.1 ha).2,
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_roots' A),
    by linarith, by linarith, fun w hw h0 ↦ ?_, fun w ↦ ?_⟩
  · rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact leadingCoeff_ne_zero.2 hA h
    obtain ⟨a, ha, hwa⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hwa
    have : S.min' hSne ≤ ‖a‖ := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 ha)))
    rw [hwa] at hw
    linarith
  · have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := A)
      (IsAlgClosed.card_roots_eq_natDegree)
    conv_lhs => rw [← h, ← Multiset.filter_add_not (fun a ↦ ‖a‖ ≤ r) A.roots]
    rw [← hB, ← hB']
    simp only [Multiset.map_add, Multiset.prod_add, eval_mul, eval_C, eval_multiset_prod,
      Multiset.map_map, Function.comp_def, eval_sub, eval_X]
    ring

/-- The holomorphic function `A₁ q` on the whole disc, `A₁` the factor of `A` with the small
roots. -/
theorem exists_extension_of_split {q E : ℂ → ℂ} (hq : DifferentiableOn ℂ q (COC.annulus r 1))
    (hE : DifferentiableOn ℂ E (ball 0 1)) {A A₂ : ℂ[X]} {B : Multiset ℂ} {t : ℝ}
    (hrt : r < t) (hA₂ : ∀ w : ℂ, ‖w‖ ≤ t → A₂.eval w ≠ 0)
    (hAB : ∀ w : ℂ, A.eval w = (B.map fun a ↦ w - a).prod * A₂.eval w)
    (hAq : ∀ ζ ∈ COC.annulus r 1, A.eval ζ * q ζ = E ζ) :
    ∃ E₁ : ℂ → ℂ, DifferentiableOn ℂ E₁ (ball 0 1) ∧
      ∀ ζ ∈ COC.annulus r 1, E₁ ζ = (B.map fun a ↦ ζ - a).prod * q ζ := by
  classical
  set P : ℂ[X] := (B.map fun a ↦ X - C a).prod with hP
  have hPe : ∀ w : ℂ, P.eval w = (B.map fun a ↦ w - a).prod := by
    intro w
    simp [hP, eval_multiset_prod, Multiset.map_map]
  set E₁ : ℂ → ℂ := fun w ↦ if ‖w‖ < t then E w / A₂.eval w else P.eval w * q w with hE₁
  have hon : ∀ ζ ∈ COC.annulus r 1, E₁ ζ = P.eval ζ * q ζ := by
    intro ζ hζ
    by_cases h : ‖ζ‖ < t
    · simp only [hE₁, ite_eq_left h]
      rw [div_eq_iff (hA₂ ζ h.le), ← hAq ζ hζ, hAB, hPe]
      ring
    · simp only [hE₁, ite_eq_right h]
  refine ⟨E₁, fun w hw ↦ ?_, fun ζ hζ ↦ by rw [hon ζ hζ, hPe]⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [mem_ball_zero_iff] at hw
  by_cases h : ‖w‖ < t
  · have hd : DifferentiableAt ℂ (fun y ↦ E y / A₂.eval y) w :=
      (hE.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).div
        A₂.differentiableAt (hA₂ w h.le)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
    simp only [hE₁, ite_eq_left (show ‖y‖ < t from hy)]
  · have hwa : w ∈ COC.annulus r 1 := ⟨hrt.trans_le (not_lt.1 h), hw⟩
    have hd : DifferentiableAt ℂ (fun y ↦ P.eval y * q y) w :=
      P.differentiableAt.mul (hq.differentiableAt ((COC.isOpen_annulus r 1).mem_nhds hwa))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(COC.isOpen_annulus r 1).mem_nhds hwa] with y hy using hon y hy

/-- The negative part of a sum of two logarithms of roots and a function holomorphic on a disc
is the sum of the logarithms of roots. -/
theorem lminus_rootLog_sub_add {M N : Multiset ℂ} (hr : 0 ≤ r) (hM : ∀ a ∈ M, ‖a‖ ≤ r)
    (hN : ∀ a ∈ N, ‖a‖ ≤ r) {V : ℂ → ℂ} {R σ : ℝ} (hV : DifferentiableOn ℂ V (ball 0 R))
    (hσ : r < σ) (hσR : σ < R) {w : ℂ} (hw : σ < ‖w‖) :
    COC.lminus σ (fun ζ ↦ (rootLog M ζ - rootLog N ζ) + V ζ) w = rootLog M w - rootLog N w := by
  have hσ0 : 0 ≤ σ := hr.trans hσ.le
  have hd := (differentiableOn_rootLog hr hM).sub (differentiableOn_rootLog hr hN)
  have hsph : sphere (0 : ℂ) σ ⊆ {ζ | r < ‖ζ‖} := fun ζ hζ ↦ by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hζ]
    exact hσ
  have hadd := COC.lminus_add (F := fun ζ ↦ rootLog M ζ - rootLog N ζ) (G := V) hσ0
    (hd.continuousOn.mono hsph)
    (hV.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hσR))) hw.ne'
  rw [hadd, COC.lminus_eq_zero hσ0 hσR hV hw, add_zero]
  refine COC.lminus_eq_self hr hσ hd ?_ hw
  have := (tendsto_rootLog M).sub (tendsto_rootLog N)
  rwa [sub_zero] at this

/-- **The bound of the negative part** (one variable). -/
theorem norm_lminus_le_of_denominator {q g E : ℂ → ℂ} (hr : 0 < r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (COC.annulus r 1)) {c : ℂ} (hc : c ≠ 0) {m : ℤ}
    (hqg : ∀ ζ ∈ COC.annulus r 1, q ζ = c * ζ ^ m * exp (g ζ)) {A : ℂ[X]} (hA : A ≠ 0)
    {N : ℕ} (hN : A.natDegree ≤ N) (hE : DifferentiableOn ℂ E (ball 0 1))
    (hAq : ∀ ζ ∈ COC.annulus r 1, A.eval ζ * q ζ = E ζ) {σ : ℝ} (hσ : r < σ) {w : ℂ}
    (hσw : σ < ‖w‖) (hw : ‖w‖ < 1) :
    ‖COC.lminus σ g w‖ ≤ (2 * N + |(m : ℝ)|) * -Real.log (1 - r / σ) := by
  have hq : DifferentiableOn ℂ q (COC.annulus r 1) := by
    refine DifferentiableOn.congr (fun ζ hζ ↦ ?_) hqg
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans hζ.1)
    exact (((differentiableAt_zpow.2 (Or.inl h0)).const_mul c).mul
      (hg.differentiableAt ((COC.isOpen_annulus r 1).mem_nhds hζ)).cexp).differentiableWithinAt
  obtain ⟨B, A₂, t, hB, hBc, hrt, -, hA₂, hAB⟩ := exists_split_roots hA hr1
  obtain ⟨E₁, hE₁, hE₁q⟩ := exists_extension_of_split hq hE hrt hA₂ hAB hAq
  set R : ℝ := (‖w‖ + 1) / 2 with hRdef
  have hwR : ‖w‖ < R := by linarith
  have hR1 : R < 1 := by linarith
  have hrR : r < R := (hσ.trans hσw).trans hwR
  have hq0 : ∀ ζ ∈ COC.annulus r 1, q ζ ≠ 0 := fun ζ hζ ↦ by
    rw [hqg ζ hζ]
    exact mul_ne_zero (mul_ne_zero hc (zpow_ne_zero _ (norm_pos_iff.1 (hr.trans hζ.1))))
      (exp_ne_zero _)
  have hE₁0 : ∀ ζ : ℂ, r < ‖ζ‖ → ‖ζ‖ < R → E₁ ζ ≠ 0 := by
    intro ζ h1 h2
    have hζ : ζ ∈ COC.annulus r 1 := ⟨h1, h2.trans hR1⟩
    rw [hE₁q ζ hζ]
    refine mul_ne_zero (Multiset.prod_ne_zero fun h ↦ ?_) (hq0 ζ hζ)
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
    rw [sub_eq_zero.1 h0] at h1
    exact absurd (hB a ha) (not_le.2 h1)
  obtain ⟨P, hPm, hProots, -, -, v, hv, hv0, hPv⟩ :=
    COC.exists_eq_polynomial_mul hrR (hE₁.mono (ball_subset_ball hR1.le)) hE₁0
  obtain ⟨V, hV, hVe⟩ := COC.exists_log_of_convex isOpen_ball (convex_ball (0 : ℂ) R) hv hv0
  set Λ : ℂ → ℂ := fun ζ ↦ rootLog P.roots ζ - rootLog B ζ with hΛ
  have hPc : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hPe : ∀ ζ : ℂ, P.eval ζ = (P.roots.map fun a ↦ ζ - a).prod := fun ζ ↦ by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hPc]
    simp [eval_multiset_prod, Multiset.map_map]
  have hsub : COC.annulus r R ⊆ COC.annulus r 1 := fun ζ hζ ↦ ⟨hζ.1, hζ.2.trans hR1⟩
  have hkey : ∀ ζ ∈ COC.annulus r R,
      c * ζ ^ m * exp (g ζ) = ζ ^ ((P.natDegree : ℤ) - B.card) * exp (Λ ζ + V ζ) := by
    intro ζ hζ
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans hζ.1)
    have hζR : ζ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hζ.2
    have h1 := hE₁q ζ (hsub hζ)
    rw [hPv ζ hζR, hPe, prod_sub_eq_pow_mul_exp_rootLog hr.le hProots hζ.1,
      prod_sub_eq_pow_mul_exp_rootLog hr.le hB hζ.1, hPc, hqg ζ (hsub hζ), ← hVe ζ hζR] at h1
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, hΛ]
    simp only [exp_add, exp_sub]
    have := exp_ne_zero (rootLog B ζ)
    field_simp
    linear_combination -h1
  have hΛd : DifferentiableOn ℂ Λ (COC.annulus r R) :=
    ((differentiableOn_rootLog hr.le hProots).sub (differentiableOn_rootLog hr.le hB)).mono
      fun ζ hζ ↦ hζ.1
  have hVd : DifferentiableOn ℂ V (COC.annulus r R) :=
    hV.mono fun ζ hζ ↦ mem_ball_zero_iff.2 hζ.2
  have hgd := hg.mono hsub
  have hexp : ∀ ζ ∈ COC.annulus r R,
      exp (log c + g ζ - (Λ ζ + V ζ)) = ζ ^ ((P.natDegree : ℤ) - B.card - m) := by
    intro ζ hζ
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans hζ.1)
    have := exp_ne_zero (Λ ζ + V ζ)
    have := zpow_ne_zero m h0
    rw [exp_sub, exp_add, exp_log hc, zpow_sub₀ h0 _ m, div_eq_div_iff (by assumption)
      (by assumption)]
    linear_combination hkey ζ hζ
  have hdeg : (P.natDegree : ℤ) - B.card - m = 0 := by
    have hsph : sphere (0 : ℂ) σ ⊆ COC.annulus r R :=
      COC.sphere_subset_annulus hσ (hσw.trans hwR)
    refine COC.eq_zero_of_exp_eq_zpow (hr.trans hσ) ?_ fun ζ hζ ↦ hexp ζ (hsph hζ)
    exact ((hgd.continuousOn.const_add _).sub (hΛd.continuousOn.add hVd.continuousOn)).mono hsph
  obtain ⟨K, hK⟩ := COC.exists_int_of_exp_eq (COC.isPreconnected_annulus r R)
    (f := fun ζ ↦ log c + g ζ) (g := fun ζ ↦ Λ ζ + V ζ)
    (hgd.continuousOn.const_add _) (hΛd.continuousOn.add hVd.continuousOn) fun ζ hζ ↦ by
      have h1 := hexp ζ hζ
      rwa [hdeg, zpow_zero, exp_sub, div_eq_one_iff_eq (exp_ne_zero _)] at h1
  have hgc : EqOn g (fun ζ ↦ Λ ζ + (V ζ + (K * (2 * π * I) - log c))) (sphere 0 |σ|) := by
    intro ζ hζ
    rw [abs_of_pos (hr.trans hσ)] at hζ
    have h1 := hK ζ (COC.sphere_subset_annulus hσ (hσw.trans hwR) hζ)
    linear_combination h1
  rw [COC.lminus_congr hgc, hΛ, lminus_rootLog_sub_add hr.le hProots hB
    (hV.add_const _) hσ (hσw.trans hwR) hσw]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_rootLog_le hr.le hProots hσ hσw)
    (norm_rootLog_le hr.le hB hσ hσw)).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · have h1 : (P.roots.card : ℝ) = B.card + m := by
      rw [hPc]
      exact_mod_cast show (P.natDegree : ℤ) = B.card + m by omega
    have h2 : (B.card : ℝ) ≤ N := by exact_mod_cast hBc.trans hN
    linarith [le_abs_self (m : ℝ)]
  · have h3 : r / σ < 1 := (div_lt_one (hr.trans hσ)).2 hσ
    have h4 : 0 ≤ r / σ := div_nonneg hr.le (hr.trans hσ).le
    exact neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))

end Tesi.Torus
