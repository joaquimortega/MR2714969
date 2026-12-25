/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.OneVar.Factorization

/-!
# M03 — Circle means of `log |g|` and the argument principle

Blueprint `M03_OneVar.md`, §3.4, §3.5 and §3.8:

* `circleAverage_log_norm_eq_natDegree_mul`: in the factorized situation `g = P · e` on `D_R`
  (roots of `P` in `|a| ≤ s`), the circle mean of `log |g|` over `|w| = r ∈ (s, R)` is
  `deg P · log r + log |e(0)|`;
* `circleAverage_log_norm_sub`: Jensen's formula on a zero-free annulus (contract; it is used by
  `OneVar/LocalConstancy.lean`);
* `circleAverage_log_norm_mono`: circle means of `log |g|` are nondecreasing in the radius
  (for radii `> 0`; the radius `0` is excluded because `Real.log 0 = 0`);
* `zeroCount_eq_circleIntegral`: the argument principle (contract).
-/

@[expose] public section

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- `log |P(w)|` as a finite sum over the distinct roots, when `P(w) ≠ 0`. -/
theorem log_norm_eval_eq_sum {P : Polynomial ℂ} (hP : P.Monic) {w : ℂ} (hw : P.eval w ≠ 0) :
    Real.log ‖P.eval w‖ =
      ∑ a ∈ P.roots.toFinset, (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖ := by
  classical
  have hne : ∀ a ∈ P.roots.toFinset, ‖(w - a) ^ P.rootMultiplicity a‖ ≠ 0 := by
    intro a ha
    rw [eval_eq_prod_toFinset hP] at hw
    exact norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hw a ha)
  rw [eval_eq_prod_toFinset hP, norm_prod, Real.log_prod hne]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [norm_pow, Real.log_pow]

/-- Circle means of `log |P · e|` in the factorized situation of `exists_eq_polynomial_mul`. -/
theorem circleAverage_log_norm_eq_natDegree_mul {g e : ℂ → ℂ} {P : Polynomial ℂ} {s R : ℝ}
    (hP : P.Monic) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) (he : DifferentiableOn ℂ e (ball 0 R))
    (he0 : ∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) (hgPe : ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w)
    (hs : 0 ≤ s) {r : ℝ} (hsr : s < r) (hrR : r < R) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r =
      P.natDegree * Real.log r + Real.log ‖e 0‖ := by
  have hr : 0 < r := hs.trans_lt hsr
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 R := by
    rw [abs_of_pos hr]; exact closedBall_subset_ball hrR
  have hee : AnalyticOnNhd ℂ e (closedBall 0 |r|) := (he.analyticOnNhd isOpen_ball).mono hsub
  have hPne : ∀ w ∈ sphere (0 : ℂ) |r|, P.eval w ≠ 0 := by
    intro w hw h0
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hw
    have := hroots w ((Polynomial.mem_roots hP.ne_zero).2 h0)
    linarith
  have hsph : ∀ w ∈ sphere (0 : ℂ) |r|, w ∈ ball (0 : ℂ) R := fun w hw ↦
    hsub (sphere_subset_closedBall hw)
  have hint1 : ∀ a : ℂ, CircleIntegrable (fun w ↦ Real.log ‖w - a‖) 0 r := fun a ↦
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  have hint2 : CircleIntegrable (fun w ↦ Real.log ‖e w‖) 0 r :=
    (hee.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hcongr : Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r =
      Real.circleAverage (fun w ↦ ∑ a ∈ P.roots.toFinset,
        (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖ + Real.log ‖e w‖) 0 r := by
    refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
    have hew : e w ≠ 0 := he0 w (hsph w hw)
    rw [hgPe w (hsph w hw), norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hPne w hw))
      (norm_ne_zero_iff.2 hew), log_norm_eval_eq_sum hP (hPne w hw)]
  have hint3 : ∀ a : ℂ, CircleIntegrable
      (fun w ↦ (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖) 0 r := fun a ↦
    (hint1 a).const_mul _
  have hsum : Real.circleAverage (fun w ↦ ∑ a ∈ P.roots.toFinset,
      (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖) 0 r = ∑ a ∈ P.roots.toFinset,
      Real.circleAverage (fun w ↦ (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖) 0 r := by
    refine (congrArg (fun f ↦ Real.circleAverage f 0 r) ?_).trans
      (Real.circleAverage_sum (c := 0) (R := r) (s := P.roots.toFinset)
        (f := fun a w ↦ (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖) fun a _ ↦ hint3 a)
    ext w
    simp [Finset.sum_apply]
  rw [hcongr, ← Pi.add_def, Real.circleAverage_add, hsum]
  · have h1 : ∀ a ∈ P.roots.toFinset, Real.circleAverage (fun w ↦
        (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖) 0 r = P.rootMultiplicity a * Real.log r := by
      intro a ha
      have hsm := Real.circleAverage_fun_smul (c := 0) (R := r) (a := (P.rootMultiplicity a : ℝ))
        (f := fun w ↦ Real.log ‖w - a‖)
      simp only [smul_eq_mul] at hsm
      have := hroots a (Multiset.mem_toFinset.1 ha)
      rw [hsm, circleAverage_log_norm_sub_const_of_mem_closedBall]
      rw [mem_closedBall_zero_iff, abs_of_pos hr]; linarith
    rw [Finset.sum_congr rfl h1, hee.circleAverage_log_norm_of_ne_zero
      (fun u hu ↦ he0 u (hsub hu)), ← Finset.sum_mul]
    congr 2
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq]
    push_cast
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Polynomial.count_roots]
  · have := CircleIntegrable.sum (c := 0) (R := r) P.roots.toFinset fun a _ ↦ hint3 a
    simpa only [Finset.sum_fn] using this
  · exact hint2

/-- **Jensen's formula on an annulus.**  If `g` is holomorphic on a neighbourhood of the closed
disc `|w| ≤ ρ'` and has no zeros in the closed annulus `ρ ≤ |w| ≤ ρ'` (`0 < ρ ≤ ρ'`), then the
circle means of `log |g|` satisfy
`∫_{T_{ρ'}} log |g| dσ - ∫_{T_ρ} log |g| dσ = (number of zeros in D_ρ) · log (ρ'/ρ)`. -/
theorem circleAverage_log_norm_sub {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) ρ' ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ) := by
  obtain ⟨s, R, hs0, hsρ, hρ'R, hball, hz⟩ :=
    exists_annulus_ne_zero hU hg.continuousOn hρ hρρ' hρU hne
  obtain ⟨P, hP, hroots, -, hcount, e, he, he0, hgPe⟩ :=
    exists_eq_polynomial_mul (by linarith : s < R) (hg.mono hball) hz
  rw [circleAverage_log_norm_eq_natDegree_mul hP hroots he he0 hgPe hs0
      (hsρ.trans_le hρρ') hρ'R,
    circleAverage_log_norm_eq_natDegree_mul hP hroots he he0 hgPe hs0 hsρ (by linarith),
    hcount ρ hsρ (by linarith), Real.log_div (by linarith) hρ.ne']
  ring

/-- **Monotonicity of circle means of `log |g|`** in the radius (sub-mean value property of the
subharmonic function `log |g|`), for `0 < r ≤ r'`.  False for `r = 0` when `g 0 = 0`, because
`Real.log 0 = 0`. -/
theorem circleAverage_log_norm_mono {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    (hr'U : closedBall (0 : ℂ) r' ⊆ U) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r ≤
      Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r' := by
  have hR : 0 < r' := hr.trans_le hrr'
  have hA : AnalyticOnNhd ℂ g (closedBall 0 r') := (hg.analyticOnNhd hU).mono hr'U
  have hsub : closedBall (0 : ℂ) |r| ⊆ closedBall 0 |r'| := by
    rw [abs_of_pos hr, abs_of_pos hR]; exact closedBall_subset_closedBall hrr'
  have hAR : AnalyticOnNhd ℂ g (closedBall 0 |r'|) := by rwa [abs_of_pos hR]
  have hAr : AnalyticOnNhd ℂ g (closedBall 0 |r|) := hAR.mono hsub
  rw [hAr.meromorphicOn.circleAverage_log_norm hr.ne',
    hAR.meromorphicOn.circleAverage_log_norm hR.ne']
  set Dr := MeromorphicOn.divisor g (closedBall 0 |r|)
  set DR := MeromorphicOn.divisor g (closedBall 0 |r'|)
  have hDR0 : 0 ≤ DR := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAR
  have heq : ∀ u ∈ closedBall (0 : ℂ) |r|, Dr u = DR u := fun u hu ↦ by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAr hu,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hAR (hsub hu)]
  have h0 : Dr 0 = DR 0 := heq 0 (by simp)
  have hsum : ∑ᶠ u, (Dr u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) ≤
      ∑ᶠ u, (DR u : ℝ) * Real.log (r' * ‖0 - u‖⁻¹) := by
    apply finsum_le_finsum
    · exact (Dr.finiteSupport (isCompact_closedBall _ _)).subset (fun u hu ↦ by
        simp only [Function.mem_support] at hu ⊢; intro h; apply hu; simp [h])
    · exact (DR.finiteSupport (isCompact_closedBall _ _)).subset (fun u hu ↦ by
        simp only [Function.mem_support] at hu ⊢; intro h; apply hu; simp [h])
    · intro u
      by_cases hu0 : u = 0
      · simp [hu0]
      have hu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      simp only [zero_sub, norm_neg]
      by_cases hur : u ∈ closedBall (0 : ℂ) |r|
      · rw [heq u hur]
        apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg (hDR0 u))
        apply Real.log_le_log (by positivity)
        gcongr
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur]
        simp only [Int.cast_zero, zero_mul]
        by_cases huR : u ∈ closedBall (0 : ℂ) |r'|
        · apply mul_nonneg (Int.cast_nonneg (hDR0 u))
          apply Real.log_nonneg
          rw [mem_closedBall_zero_iff, abs_of_pos hR] at huR
          rw [le_mul_inv_iff₀ hu]; simpa using huR
        · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huR]
  have hlog : (Dr 0 : ℝ) * Real.log r ≤ DR 0 * Real.log r' := by
    rw [h0]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hr hrr') (Int.cast_nonneg (hDR0 0))
  linarith

/-- `1 / (w - z)` is circle integrable when `z` is inside the circle. -/
theorem circleIntegrable_inv_sub {z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : ‖z‖ < ρ) :
    CircleIntegrable (fun w ↦ 1 / (w - z)) 0 ρ := by
  refine ContinuousOn.circleIntegrable hρ fun w hw ↦ ?_
  have : w - z ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl
    rw [mem_sphere_zero_iff_norm] at hw; linarith
  exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) this).continuousWithinAt

/-- Circle integrability of `∑ 1/(w - z)` over a multiset of points inside the circle. -/
theorem circleIntegrable_sum_inv_sub (m : Multiset ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z ∈ m, ‖z‖ < ρ) :
    CircleIntegrable (fun w ↦ (m.map fun z ↦ 1 / (w - z)).sum) 0 ρ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (circleIntegrable_inv_sub hρ (h b (Multiset.mem_cons_self b m))).add
      (ih fun z hz ↦ h z (Multiset.mem_cons_of_mem hz))

/-- The circle integral of `∑ 1/(w - z)` over a multiset of points inside the circle. -/
theorem circleIntegral_sum_inv_sub (m : Multiset ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z ∈ m, ‖z‖ < ρ) :
    ∮ w in C(0, ρ), (m.map fun z ↦ 1 / (w - z)).sum = 2 * π * I * Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | cons a m ih =>
    have ha : ‖a‖ < ρ := h a (Multiset.mem_cons_self a m)
    have hm : ∀ z ∈ m, ‖z‖ < ρ := fun z hz ↦ h z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [circleIntegral.integral_add (circleIntegrable_inv_sub hρ ha)
      (circleIntegrable_sum_inv_sub m hρ hm), ih hm]
    have : ∮ w in C(0, ρ), 1 / (w - a) = 2 * π * I := by
      simp only [one_div]
      exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using ha)
    rw [this, Multiset.card_cons]
    push_cast; ring

/-- **Argument principle.**  If `g` is holomorphic on a neighbourhood of the closed disc
`|w| ≤ ρ` (`0 ≤ ρ`) and has no zeros on the circle `|w| = ρ`, then the number of its zeros in
`D_ρ` is `(2πi)⁻¹ ∮_{|w| = ρ} g'/g`. -/
theorem zeroCount_eq_circleIntegral {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closedBall (0 : ℂ) ρ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) :
    (zeroCount g ρ : ℂ) = (2 * π * I)⁻¹ * ∮ w in C(0, ρ), deriv g w / g w := by
  rcases hρ.eq_or_lt with rfl | hρpos
  · simp [zeroCount_of_nonpos]
  obtain ⟨s, R, -, hsρ, hρR, hball, hz⟩ :=
    exists_annulus_ne_zero hU hg.continuousOn hρpos le_rfl hρU
      (fun w h1 h2 ↦ hne w (by simpa using le_antisymm h2 h1))
  obtain ⟨P, hP, hroots, -, hcount, e, he, he0, hgPe⟩ :=
    exists_eq_polynomial_mul (by linarith : s < R) (hg.mono hball) hz
  have hPne : ∀ w ∈ sphere (0 : ℂ) ρ, P.eval w ≠ 0 := by
    intro w hw h0
    rw [mem_sphere_zero_iff_norm] at hw
    have := hroots w ((Polynomial.mem_roots hP.ne_zero).2 h0)
    linarith
  have hsph : ∀ w ∈ sphere (0 : ℂ) ρ, w ∈ ball (0 : ℂ) R := fun w hw ↦ by
    rw [mem_sphere_zero_iff_norm] at hw
    rw [mem_ball_zero_iff]; linarith
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hd : ∀ w ∈ sphere (0 : ℂ) ρ, deriv g w / g w =
      (P.roots.map fun z ↦ 1 / (w - z)).sum + deriv e w / e w := by
    intro w hw
    have hwR := hsph w hw
    have hev : g =ᶠ[𝓝 w] fun x ↦ P.eval x * e x :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hwR) hgPe
    have hea : DifferentiableAt ℂ e w := (he.differentiableAt (isOpen_ball.mem_nhds hwR))
    rw [hev.deriv_eq, deriv_fun_mul P.differentiableAt hea, hgPe w hwR,
      ← (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero (hPne w hw),
      Polynomial.deriv]
    have h1 := hPne w hw
    have h2 := he0 w hwR
    field_simp
  rw [circleIntegral.integral_congr hρ hd]
  have hroots' : ∀ z ∈ P.roots, ‖z‖ < ρ := fun z hz ↦ (hroots z hz).trans_lt hsρ
  have hcI := circleIntegrable_sum_inv_sub P.roots hρ hroots'
  have hcE : CircleIntegrable (fun w ↦ deriv e w / e w) 0 ρ := by
    refine ContinuousOn.circleIntegrable hρ ?_
    have hde : DifferentiableOn ℂ (fun w ↦ deriv e w / e w) (ball 0 R) :=
      (he.deriv isOpen_ball).div he (fun w hw ↦ he0 w hw)
    exact hde.continuousOn.mono fun w hw ↦ hsph w hw
  rw [circleIntegral.integral_add hcI hcE]
  have h0 : ∮ w in C(0, ρ), deriv e w / e w = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hρ countable_empty ?_ ?_
    · exact (he.deriv isOpen_ball |>.div he fun w hw ↦ he0 w hw).continuousOn.mono hsub
    · intro w hw
      have hwR : w ∈ ball (0 : ℂ) R := hsub (ball_subset_closedBall hw.1)
      exact ((he.deriv isOpen_ball).div he (fun w hw ↦ he0 w hw)).differentiableAt
        (isOpen_ball.mem_nhds hwR)
  rw [h0, add_zero, circleIntegral_sum_inv_sub _ hρ hroots', hcount ρ hsρ hρR,
    (IsAlgClosed.splits P).natDegree_eq_card_roots]
  field_simp

end COC
