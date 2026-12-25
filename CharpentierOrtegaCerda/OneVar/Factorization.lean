/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic

/-!
# M03 — Factorization of a holomorphic function on a disc

Blueprint `M03_OneVar.md`, §3.1–§3.3 and §3.7.  A holomorphic function `g` on the disc `D_R`
without zeros in the annulus `s < |w| < R` is `P · e`, with `P` a monic polynomial whose roots are
the zeros of `g` (with multiplicity) and `e` holomorphic without zeros
(`exists_eq_polynomial_mul`, from Mathlib's `MeromorphicOn.extract_zeros_poles`).

Contract statements (M03): `exists_eq_polynomial_mul`, `log_norm_eval_eq_finsum`,
`norm_eval_le_two_pow`.  Also: the lower bound `pow_sub_le_norm_eval` for a monic polynomial
outside the disc containing its roots, and `exists_annulus_ne_zero`, which widens a zero-free
closed annulus inside an open set to a zero-free open annulus.
-/

@[expose] public section

open Metric Set Filter Topology Complex

namespace COC

/-- The order of vanishing of `P · e` at `a` (`e a ≠ 0`) is the root multiplicity of `a`. -/
theorem analyticOrderNatAt_eq_rootMultiplicity_of_eventuallyEq {g e : ℂ → ℂ} {P : Polynomial ℂ}
    {a : ℂ} (hP : P ≠ 0) (he : AnalyticAt ℂ e a) (hea : e a ≠ 0)
    (hg : g =ᶠ[𝓝 a] fun w ↦ P.eval w * e w) :
    analyticOrderNatAt g a = P.rootMultiplicity a := by
  set k := P.rootMultiplicity a
  set Q := P /ₘ (Polynomial.X - Polynomial.C a) ^ k
  have hPQ : (Polynomial.X - Polynomial.C a) ^ k * Q = P :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P a
  have hQa : Q.eval a ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a hP
  have hQan : AnalyticAt ℂ (fun w ↦ Q.eval w) a := Q.differentiable.analyticAt a
  have hPan : AnalyticAt ℂ (fun w ↦ P.eval w) a := P.differentiable.analyticAt a
  have hgan : AnalyticAt ℂ g a :=
    (hPan.mul he).congr hg.symm
  have hord : analyticOrderAt g a = k := by
    rw [hgan.analyticOrderAt_eq_natCast]
    refine ⟨fun w ↦ Q.eval w * e w, hQan.mul he, mul_ne_zero hQa hea, ?_⟩
    filter_upwards [hg] with w hw
    rw [hw, ← hPQ]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, smul_eq_mul]
    ring
  simp [analyticOrderNatAt, hord]

/-- Equality along `codiscreteWithin U` of two continuous functions on an open set `U` is equality
on `U`. -/
theorem eqOn_of_eventuallyEq_codiscreteWithin {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hfg : f =ᶠ[codiscreteWithin U] g) :
    EqOn f g U := by
  intro z hz
  rw [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE] at hfg
  have h1 : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [hfg z hz, nhdsWithin_le_nhds (hU.mem_nhds hz)] with y hy hyU using hy hyU
  have := ((hf.continuousAt (hU.mem_nhds hz)).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hg.continuousAt (hU.mem_nhds hz))).1 h1
  exact this.eq_of_nhds

/-- A factorized rational function with finitely many nonnegative exponents is a polynomial. -/
theorem finprod_sub_zpow_eq_eval {d : ℂ → ℤ} (hd : d.support.Finite) (hd0 : 0 ≤ d) :
    (∏ᶠ u, (· - u) ^ d u) = fun w ↦
      (∏ u ∈ hd.toFinset, (Polynomial.X - Polynomial.C u) ^ (d u).toNat).eval w := by
  change Function.factorizedRational d = _
  rw [Function.FactorizedRational.finprod_eq_fun hd]
  ext w
  rw [Polynomial.eval_prod, finprod_eq_prod_of_mulSupport_subset (s := hd.toFinset)]
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← zpow_natCast, Int.toNat_of_nonneg (hd0 u)]
  · intro u hu
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    intro h
    simp [h] at hu

/-- Orders of a function holomorphic on `D_R`, zero-free on the annulus `s < |w| < R` and not
identically zero (`hgw₀`): all orders are finite, and the divisor on `D_R` has finite support in
the closed disc `|a| ≤ s`. -/
theorem divisor_support_of_annulus {g : ℂ → ℂ} {s R : ℝ} (hsR : s < R) (hR : 0 < R)
    (gan : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) :
    (∀ a ∈ ball (0 : ℂ) R, analyticOrderAt g a ≠ ⊤) ∧
      (∀ a ∈ (MeromorphicOn.divisor g (ball 0 R)).support, ‖a‖ ≤ s) ∧
      (MeromorphicOn.divisor g (ball 0 R)).support.Finite := by
  set U := ball (0 : ℂ) R
  -- a zero-free point
  set m := (max s 0 + R) / 2
  have hm0 : 0 ≤ m := by
    have := le_max_right s 0; simp only [m]; linarith
  have hw₀U : (m : ℂ) ∈ U := by
    simp only [U, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hm0, m]
    have := max_lt hsR hR; linarith
  have hgw₀ : g (m : ℂ) ≠ 0 := by
    apply hne
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0, m]
      have := max_lt hsR hR; have := le_max_left s 0; linarith
    · simpa [U] using hw₀U
  have hfin : ∀ a ∈ U, analyticOrderAt g a ≠ ⊤ := fun a ha ↦
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected gan (convex_ball 0 R).isPreconnected
      hw₀U ha
      (by rw [(gan _ hw₀U).analyticOrderAt_eq_zero.2 hgw₀]; exact ENat.zero_ne_top)
  set D := MeromorphicOn.divisor g U
  have hD : ∀ a ∈ U, D a = (analyticOrderNatAt g a : ℤ) := fun a ha ↦
    divisor_apply_eq_analyticOrderNatAt gan ha
  have hDsupp : ∀ a ∈ D.support, a ∈ U ∧ ‖a‖ ≤ s := by
    intro a ha
    have haU : a ∈ U := D.supportWithinDomain ha
    refine ⟨haU, le_of_not_gt fun has ↦ ?_⟩
    have h0 : analyticOrderNatAt g a = 0 := by
      have : analyticOrderAt g a = 0 :=
        (gan a haU).analyticOrderAt_eq_zero.2 (hne a has (by simpa [U] using haU))
      simp [analyticOrderNatAt, this]
    exact ha (by rw [hD a haU, h0]; rfl)
  refine ⟨hfin, fun a ha ↦ (hDsupp a ha).2, ?_⟩
  obtain ⟨s', hs's, hs'R⟩ : ∃ s', max s 0 < s' ∧ s' < R := exists_between (max_lt hsR hR)
  have hsub : closedBall (0 : ℂ) s' ⊆ U := closedBall_subset_ball hs'R
  refine ((MeromorphicOn.divisor g (closedBall 0 s')).finiteSupport
    (isCompact_closedBall 0 s')).subset fun a ha ↦ ?_
  obtain ⟨haU, has⟩ := hDsupp a ha
  have hac : a ∈ closedBall (0 : ℂ) s' := by
    rw [mem_closedBall, dist_zero_right]; have := le_max_left s 0; linarith
  rw [Function.mem_support, divisor_apply_eq_analyticOrderNatAt (gan.mono hsub) hac,
    ← hD a haU]
  exact ha

/-- The zero count of `g` on `D_ρ` is the degree of a polynomial `P` whose roots lie in `|a| ≤ s`
and whose root multiplicities are the orders of `g` on `D_R`. -/
theorem zeroCount_eq_natDegree_of_roots {g : ℂ → ℂ} {s R ρ : ℝ} {P : Polynomial ℂ} (hP0 : P ≠ 0)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s)
    (hmult : ∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a)
    (hsρ : s < ρ) (hρR : ρ < R) : zeroCount g ρ = P.natDegree := by
  classical
  have hrootsU : ∀ a ∈ P.roots.toFinset, a ∈ ball (0 : ℂ) ρ ∧ a ∈ ball (0 : ℂ) R := by
    intro a ha
    have := hroots a (Multiset.mem_toFinset.1 ha)
    exact ⟨by rw [mem_ball, dist_zero_right]; linarith,
      by rw [mem_ball, dist_zero_right]; linarith⟩
  rw [zeroCount, finsum_mem_eq_sum_of_subset (t := P.roots.toFinset)]
  · rw [Finset.sum_congr rfl fun a ha ↦ (hmult a (hrootsU a ha).2).symm,
      (IsAlgClosed.splits P).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun a _ ↦ (Polynomial.count_roots P).symm
  · rintro a ⟨haρ, ha0⟩
    have haU : a ∈ ball (0 : ℂ) R := ball_subset_ball hρR.le haρ
    rw [Function.mem_support, ← hmult a haU] at ha0
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP0).2 (Polynomial.rootMultiplicity_pos hP0 |>.1
      (Nat.pos_of_ne_zero ha0))
  · intro a ha
    exact (hrootsU a ha).1

/-- **Factorization on a disc.**  If `g` is holomorphic on the disc `D_R` and has no zeros in the
annulus `s < |w| < R` (with `s < R`), then `g = P · e` on `D_R` where `P` is a monic polynomial
whose roots lie in the closed disc `|a| ≤ s`, with multiplicities the orders of vanishing of `g`
in `D_R`,
and `e` is holomorphic and zero-free on `D_R`.  In particular `zeroCount g ρ = deg P` for every
`ρ ∈ (s, R)`.  (`g` is assumed not identically zero through the existence of a zero-free point.) -/
theorem exists_eq_polynomial_mul {g : ℂ → ℂ} {s R : ℝ} (hsR : s < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) :
    ∃ P : Polynomial ℂ, P.Monic ∧ (∀ a ∈ P.roots, ‖a‖ ≤ s) ∧
      (∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a) ∧
      (∀ ρ, s < ρ → ρ < R → zeroCount g ρ = P.natDegree) ∧
      ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (ball 0 R) ∧ (∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) ∧
        ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w := by
  classical
  -- trivial case: empty ball
  rcases le_or_gt R 0 with hR | hR
  · have hb : ball (0 : ℂ) R = ∅ := ball_eq_empty.2 hR
    refine ⟨1, Polynomial.monic_one, by simp, by simp [hb], fun ρ _ hρR ↦ ?_, fun _ ↦ 1,
      by simp [hb], by simp [hb], by simp [hb]⟩
    simp [zeroCount, ball_eq_empty.2 (hρR.le.trans hR)]
  set U := ball (0 : ℂ) R
  have hUo : IsOpen U := isOpen_ball
  have gan : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hUo
  obtain ⟨hfin, hDsupp', hDfin⟩ := divisor_support_of_annulus hsR hR gan hne
  set D := MeromorphicOn.divisor g U
  have hDsupp : ∀ a ∈ D.support, a ∈ U ∧ ‖a‖ ≤ s := fun a ha ↦
    ⟨D.supportWithinDomain ha, hDsupp' a ha⟩
  have hD0 : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg gan
  -- extraction
  obtain ⟨e, he, he0, heq⟩ := gan.meromorphicOn.extract_zeros_poles
    (fun u ↦ by
      rw [(gan u u.2).meromorphicOrderAt_eq]
      intro h
      exact hfin u u.2 (by simpa using h)) hDfin
  set P : Polynomial ℂ := ∏ u ∈ hDfin.toFinset, (Polynomial.X - Polynomial.C u) ^ (D u).toNat
  have hPeval := finprod_sub_zpow_eq_eval hDfin hD0
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun u _ ↦ (Polynomial.monic_X_sub_C u).pow _
  have hP0 : P ≠ 0 := hPmonic.ne_zero
  have hgPe : EqOn g (fun w ↦ P.eval w * e w) U := by
    refine eqOn_of_eventuallyEq_codiscreteWithin hUo gan.continuousOn
      (P.continuous.continuousOn.mul he.continuousOn) ?_
    filter_upwards [heq] with w hw
    rw [hw]
    change (∏ᶠ u, (· - u) ^ D u) w • e w = _
    rw [hPeval]
    rfl
  have hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s := by
    intro a ha
    have h0 : P.eval a = 0 := (Polynomial.mem_roots hP0).1 ha
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, pow_eq_zero_iff',
      sub_eq_zero] at h0
    obtain ⟨u, hu, rfl, -⟩ := h0
    exact (hDsupp a (by simpa using hu)).2
  have hmult : ∀ a ∈ U, P.rootMultiplicity a = analyticOrderNatAt g a := by
    intro a ha
    refine (analyticOrderNatAt_eq_rootMultiplicity_of_eventuallyEq hP0 (he a ha)
      (he0 ⟨a, ha⟩) ?_).symm
    filter_upwards [hUo.mem_nhds ha] with w hw using hgPe hw
  refine ⟨P, hPmonic, hroots, hmult, fun ρ hsρ hρR ↦ ?_, e, he.differentiableOn,
    fun w hw ↦ he0 ⟨w, hw⟩, hgPe⟩
  exact zeroCount_eq_natDegree_of_roots hP0 hroots hmult hsρ hρR

/-- A monic polynomial over `ℂ` as a finite product over its distinct roots. -/
theorem eval_eq_prod_toFinset {P : Polynomial ℂ} (hP : P.Monic) (w : ℂ) :
    P.eval w = ∏ a ∈ P.roots.toFinset, (w - a) ^ P.rootMultiplicity a := by
  classical
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP, Finset.prod_multiset_map_count]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [Polynomial.count_roots]

/-- `log |P(w)|` as a sum over the zeros of `g`, in the setting of `exists_eq_polynomial_mul`. -/
theorem log_norm_eval_eq_finsum {g : ℂ → ℂ} {s R : ℝ} {P : Polynomial ℂ} (hP : P.Monic)
    (hPg : ∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) {ρ : ℝ} (hsρ : s < ρ)
    (hρR : ρ ≤ R) :
    Real.log ‖P.eval w‖ =
      ∑ᶠ a ∈ ball (0 : ℂ) ρ, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖ := by
  classical
  have hne : ∀ a ∈ P.roots.toFinset, ‖w - a‖ ≠ 0 := by
    intro a ha
    have := hroots a (Multiset.mem_toFinset.1 ha)
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl; linarith
  have hball : ∀ a ∈ P.roots.toFinset, a ∈ ball (0 : ℂ) ρ := by
    intro a ha
    have := hroots a (Multiset.mem_toFinset.1 ha)
    rw [mem_ball, dist_zero_right]; linarith
  rw [eval_eq_prod_toFinset hP, norm_prod, Real.log_prod (fun a ha ↦ by
    rw [norm_pow]; exact pow_ne_zero _ (hne a ha))]
  rw [finsum_mem_eq_sum_of_subset (t := P.roots.toFinset)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [norm_pow, Real.log_pow, hPg a (ball_subset_ball hρR (hball a ha))]
  · rintro a ⟨haρ, ha0⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Function.mem_support, ← hPg a (ball_subset_ball hρR haρ)] at ha0
    have h1 : P.rootMultiplicity a ≠ 0 := by
      intro h; apply ha0; simp [h]
    exact (Polynomial.mem_roots hP.ne_zero).2
      ((Polynomial.rootMultiplicity_pos hP.ne_zero).1 (Nat.pos_of_ne_zero h1))
  · exact fun a ha ↦ hball a ha

/-- For `|w| = 1` and roots in the closed unit disc, `|P(w)| ≤ 2^{deg P}` for a monic `P`. -/
theorem norm_eval_le_two_pow {P : Polynomial ℂ} (hP : P.Monic) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖P.eval w‖ ≤ 2 ^ P.natDegree := by
  classical
  rw [eval_eq_prod_toFinset hP, norm_prod, (IsAlgClosed.splits P).natDegree_eq_card_roots,
    ← Multiset.toFinset_sum_count_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun a _ ↦ by positivity) fun a ha ↦ ?_
  rw [norm_pow, Polynomial.count_roots]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  calc ‖w - a‖ ≤ ‖w‖ + ‖a‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [hw]; linarith [hroots a (Multiset.mem_toFinset.1 ha)]

/-- For a monic polynomial whose roots lie in `|α| ≤ s`, `(|w| - s)^{deg P} ≤ |P(w)|` when
`s ≤ |w|`. -/
theorem pow_sub_le_norm_eval {P : Polynomial ℂ} (hP : P.Monic) {s : ℝ}
    (hroots : ∀ α ∈ P.roots, ‖α‖ ≤ s) {w : ℂ} (hw : s ≤ ‖w‖) :
    (‖w‖ - s) ^ P.natDegree ≤ ‖P.eval w‖ := by
  classical
  rw [eval_eq_prod_toFinset hP, norm_prod, (IsAlgClosed.splits P).natDegree_eq_card_roots,
    ← Multiset.toFinset_sum_count_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun a _ ↦ pow_nonneg (sub_nonneg.2 hw) _) fun a ha ↦ ?_
  rw [norm_pow, Polynomial.count_roots]
  refine pow_le_pow_left₀ (sub_nonneg.2 hw) ?_ _
  calc ‖w‖ - s ≤ ‖w‖ - ‖a‖ := by linarith [hroots a (Multiset.mem_toFinset.1 ha)]
    _ ≤ ‖w - a‖ := norm_sub_norm_le _ _

/-- Radial projection onto the circle of radius `t`. -/
theorem norm_radial_mul {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖((t / ‖w‖ : ℝ) : ℂ) * w‖ = t ∧ ‖w - ((t / ‖w‖ : ℝ) : ℂ) * w‖ = |‖w‖ - t| := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  · have : w - ((t / ‖w‖ : ℝ) : ℂ) * w = ((1 - t / ‖w‖ : ℝ) : ℂ) * w := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : (1 - t / ‖w‖) * ‖w‖ = ‖w‖ - t := by field_simp
    rw [← abs_of_pos hw', ← abs_mul, abs_of_pos hw']
    rw [this]

/-- **Widening a zero-free annulus.**  If `g` is continuous on an open set `U` containing the closed
disc `|w| ≤ ρ'` and has no zeros in the closed annulus `ρ ≤ |w| ≤ ρ'` (`0 < ρ ≤ ρ'`), then it has
no zeros in a larger open annulus `s < |w| < R`, `0 ≤ s < ρ`, `ρ' < R`, with `D_R ⊆ U`. -/
theorem exists_annulus_ne_zero {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ') (hρU : closedBall (0 : ℂ) ρ' ⊆ U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    ∃ s R : ℝ, 0 ≤ s ∧ s < ρ ∧ ρ' < R ∧ ball (0 : ℂ) R ⊆ U ∧
      ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0 := by
  set K : Set ℂ := {w | ρ ≤ ‖w‖} ∩ closedBall 0 ρ'
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 ρ').inter_left (isClosed_le continuous_const continuous_norm)
  have hV : IsOpen (U ∩ g ⁻¹' {0}ᶜ) := hg.isOpen_inter_preimage hU isOpen_compl_singleton
  have hKV : K ⊆ U ∩ g ⁻¹' {0}ᶜ := fun w hw ↦
    ⟨hρU hw.2, hne w hw.1 (by simpa using hw.2)⟩
  obtain ⟨δ₁, hδ₁, hth₁⟩ := hKc.exists_thickening_subset_open hV hKV
  obtain ⟨δ₂, hδ₂, hth₂⟩ := (isCompact_closedBall (0 : ℂ) ρ').exists_thickening_subset_open hU hρU
  set δ := min (min δ₁ δ₂) ρ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < δ₁ := by
    have := min_le_left (min δ₁ δ₂) ρ; have := min_le_left δ₁ δ₂
    have : 0 < min (min δ₁ δ₂) ρ := by positivity
    simp only [hδ]; linarith
  have hδ2 : δ < δ₂ := by
    have := min_le_left (min δ₁ δ₂) ρ; have := min_le_right δ₁ δ₂
    have : 0 < min (min δ₁ δ₂) ρ := by positivity
    simp only [hδ]; linarith
  have hδ3 : δ < ρ := by
    have := min_le_right (min δ₁ δ₂) ρ
    have : 0 < min (min δ₁ δ₂) ρ := by positivity
    simp only [hδ]; linarith
  refine ⟨ρ - δ, ρ' + δ, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro w hw
    apply hth₂
    rw [Metric.mem_thickening_iff]
    by_cases hwρ : ‖w‖ ≤ ρ'
    · exact ⟨w, by simpa using hwρ, by simpa using hδ₂⟩
    · push Not at hwρ
      have hw0 : w ≠ 0 := by rintro rfl; simp at hwρ; linarith
      obtain ⟨h1, h2⟩ := norm_radial_mul hw0 (t := ρ') (by linarith)
      refine ⟨((ρ' / ‖w‖ : ℝ) : ℂ) * w, by simpa using h1.le, ?_⟩
      rw [dist_eq_norm, h2, abs_of_pos (by linarith)]
      rw [mem_ball_zero_iff] at hw
      linarith
  · intro w hw1 hw2
    have hmem : w ∈ U ∩ g ⁻¹' {0}ᶜ := by
      apply hth₁
      rw [Metric.mem_thickening_iff]
      by_cases hwK : w ∈ K
      · exact ⟨w, hwK, by simpa using hδ₁⟩
      · have hw0 : w ≠ 0 := by
          rintro rfl; simp at hw1; linarith
        by_cases hlt : ‖w‖ < ρ
        · obtain ⟨h1, h2⟩ := norm_radial_mul hw0 (t := ρ) hρ.le
          refine ⟨((ρ / ‖w‖ : ℝ) : ℂ) * w, ⟨h1.ge, by simpa using h1.le.trans hρρ'⟩, ?_⟩
          rw [dist_eq_norm, h2, abs_sub_comm, abs_of_pos (by linarith)]
          linarith
        · push Not at hlt
          have hgt : ρ' < ‖w‖ := by
            by_contra hh; exact hwK ⟨hlt, by simpa using not_lt.1 hh⟩
          obtain ⟨h1, h2⟩ := norm_radial_mul hw0 (t := ρ') (by linarith)
          refine ⟨((ρ' / ‖w‖ : ℝ) : ℂ) * w, ⟨h1.ge.trans' hρρ', by simpa using h1.le⟩, ?_⟩
          rw [dist_eq_norm, h2, abs_of_pos (by linarith)]
          linarith
    exact hmem.2

end COC
