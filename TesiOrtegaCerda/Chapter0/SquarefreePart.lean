/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.RiemannExtension
public import TauCeti.Analysis.Complex.Weierstrass
public import TauCeti.Analysis.Analytic.SingularDirection

/-!
# The square-free part of a Weierstrass polynomial

A monic polynomial `W` in one variable, with coefficients holomorphic near a point, has near this
point a square-free part with holomorphic coefficients, whose roots are simple where a holomorphic
function `δ`, not identically zero, does not vanish (`exists_reduced_coeff`). The square-free part
is taken over the field of fractions of the ring of holomorphic functions on a ball, which is
integrally closed by Riemann's extension theorem.
-/

open Set Metric Filter Polynomial
open scoped Topology nonZeroDivisors

public section

namespace Tesi.Cousin

/-- Two functions continuous at `q` which agree near `q` where `φ` does not vanish agree at `q`,
if `φ` is not identically zero near `q`. -/
theorem eq_of_frequently_ne_zero {X : Type*} [TopologicalSpace X] {f g φ : X → ℂ} {q : X}
    (hf : ContinuousAt f q) (hg : ContinuousAt g q) (hφ : ∃ᶠ z in 𝓝 q, φ z ≠ 0)
    (h : ∀ᶠ z in 𝓝 q, φ z ≠ 0 → f z = g z) : f q = g q := by
  by_contra hne
  refine hφ ?_
  filter_upwards [h, (hf.sub hg).eventually_ne (sub_ne_zero.2 hne)] with z hz hz' hφz
  exact hz' (sub_eq_zero.2 (hz hφz))

section Ball

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A function holomorphic on a ball, not identically zero there, is not identically zero near any
point of the ball. -/
private lemma frequently_ne_zero_of_ball {f : E' → ℂ} {x₀ : E'} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball x₀ r)) (h0 : ∃ y ∈ ball x₀ r, f y ≠ 0) {x : E'}
    (hx : x ∈ ball x₀ r) : ∃ᶠ z in 𝓝 x, f z ≠ 0 := by
  intro hcon
  obtain ⟨y, hy, hy0⟩ := h0
  exact hy0 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x₀ r).isPreconnected hx (hcon.mono fun _ ↦ not_not.1) hy)

/-- The ring of holomorphic functions on a set, as a ring of functions on the set. -/
private def holOn (B : Set E') : Subring (B → ℂ) where
  carrier := {φ | ∃ f : E' → ℂ, AnalyticOnNhd ℂ f B ∧ ∀ x : B, f x = φ x}
  zero_mem' := ⟨0, analyticOnNhd_const, fun _ ↦ rfl⟩
  one_mem' := ⟨1, analyticOnNhd_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
    exact ⟨f + g, hf.add hg, fun x ↦ by simp [hf', hg']⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
    exact ⟨f * g, hf.mul hg, fun x ↦ by simp [hf', hg']⟩
  neg_mem' := by
    rintro _ ⟨f, hf, hf'⟩
    exact ⟨-f, hf.neg, fun x ↦ by simp [hf']⟩

/-- Evaluation of a holomorphic function at a point. -/
private def holEval (B : Set E') (x : B) : holOn B →+* ℂ :=
  (Pi.evalRingHom (fun _ : B ↦ ℂ) x).comp (holOn B).subtype

private def holMk {B : Set E'} (f : E' → ℂ) (hf : AnalyticOnNhd ℂ f B) : holOn B :=
  ⟨fun x ↦ f x, f, hf, fun _ ↦ rfl⟩

private noncomputable def holRep {B : Set E'} (φ : holOn B) : E' → ℂ := φ.property.choose

private lemma analyticOnNhd_holRep {B : Set E'} (φ : holOn B) :
    AnalyticOnNhd ℂ (holRep φ) B := φ.property.choose_spec.1

private lemma holEval_eq {B : Set E'} (φ : holOn B) (x : B) : holEval B x φ = holRep φ x :=
  (φ.property.choose_spec.2 x).symm

private lemma eq_zero_of_holRep {B : Set E'} {φ : holOn B} (h : EqOn (holRep φ) 0 B) : φ = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  exact (holEval_eq φ x).trans (h x.property)

private lemma isDomain_holOn (x₀ : E') {r : ℝ} (hr : 0 < r) : IsDomain (holOn (ball x₀ r)) := by
  have : Nontrivial (holOn (ball x₀ r)) :=
    (holEval (ball x₀ r) ⟨x₀, mem_ball_self hr⟩).domain_nontrivial
  have : NoZeroDivisors (holOn (ball x₀ r)) := by
    refine ⟨fun {φ ψ} h ↦ or_iff_not_imp_left.2 fun hφ ↦ eq_zero_of_holRep fun x hx ↦ ?_⟩
    have h0 : ∃ y ∈ ball x₀ r, holRep φ y ≠ 0 := by
      by_contra! hc
      exact hφ (eq_zero_of_holRep hc)
    refine eq_of_frequently_ne_zero (φ := holRep φ)
      (analyticOnNhd_holRep ψ x hx).continuousAt continuousAt_const
      (frequently_ne_zero_of_ball (analyticOnNhd_holRep φ) h0 hx) ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz hφz
    have := congrArg (holEval (ball x₀ r) ⟨z, hz⟩) h
    rw [map_mul, map_zero, holEval_eq, holEval_eq] at this
    exact (mul_eq_zero.1 this).resolve_left hφz
  exact NoZeroDivisors.to_isDomain _

/-- A root of a monic polynomial is bounded by its coefficients. -/
private lemma norm_le_of_isRoot_monic {P : ℂ[X]} (hP : P.Monic) {a : ℂ} (ha : P.IsRoot a) :
    ‖a‖ ≤ 1 + ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ := by
  have h := (ha.norm_lt_cauchyBound hP.ne_zero).le
  have h2 : cauchyBound P ≤ 1 + ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖₊ := by
    rw [cauchyBound, hP.leadingCoeff, nnNorm_one, div_one, add_comm]
    exact add_le_add_right
      (Finset.sup_le fun k hk ↦ Finset.single_le_sum (fun _ _ ↦ zero_le) hk) 1
  simpa using NNReal.coe_le_coe.2 (h.trans h2)

/-- The ring of holomorphic functions on a ball is integrally closed: a quotient which is integral
is locally bounded, so it extends by Riemann's theorem. -/
private lemma exists_mul_eq_of_scaleRoots [FiniteDimensional ℂ E'] {x₀ : E'} {r : ℝ}
    {P : (holOn (ball x₀ r))[X]} (hP : P.Monic) {a b : holOn (ball x₀ r)} (hb : b ≠ 0)
    (h : (P.scaleRoots b).eval a = 0) : ∃ G : holOn (ball x₀ r), G * b = a := by
  set f : E' → ℂ := fun x ↦ holRep a x / holRep b x
  set A : Set E' := {z | ∀ _ : Unit, holRep b z = 0}
  have hA : ∀ z, z ∈ (ball x₀ r) \ A ↔ z ∈ (ball x₀ r) ∧ holRep b z ≠ 0 := fun z ↦ by simp [A]
  have hroot : ∀ z ∈ (ball x₀ r) \ A, ‖f z‖ ≤
      1 + ∑ k ∈ Finset.range P.natDegree, ‖holRep (P.coeff k) z‖ := by
    intro z hz
    obtain ⟨hzB, hbz⟩ := (hA z).1 hz
    set ev := holEval (ball x₀ r) ⟨z, hzB⟩
    have hbe : ev b = holRep b z := holEval_eq _ _
    have hae : ev a = holRep a z := holEval_eq _ _
    have h1 : eval₂ ev (ev b * f z) (P.scaleRoots b) = 0 := by
      rw [show ev b * f z = ev a by simp only [hbe, hae, f]; field_simp, eval₂_at_apply, h,
        map_zero]
    rw [scaleRoots_eval₂_mul] at h1
    have h2 : (P.map ev).IsRoot (f z) := by
      rw [IsRoot.def, eval_map]
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (hbe ▸ hbz))
    have h3 := norm_le_of_isRoot_monic (hP.map ev) h2
    rw [hP.natDegree_map] at h3
    simpa only [coeff_map, ev, holEval_eq] using h3
  obtain ⟨G, hG, hGf⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero
    (ι := Unit) (g := fun _ ↦ holRep b) (U := (ball x₀ r)) (f := f) isOpen_ball
    (fun _ ↦ analyticOnNhd_holRep b)
    (fun z hz ↦ by
      obtain ⟨hzB, hbz⟩ := (hA z).1 hz
      exact ((analyticOnNhd_holRep a z hzB).div (analyticOnNhd_holRep b z hzB)
        hbz).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      set M : E' → ℝ := fun z ↦ 1 + ∑ k ∈ Finset.range P.natDegree, ‖holRep (P.coeff k) z‖
      have hM : ContinuousAt M x := continuousAt_const.add <| tendsto_finsetSum _ fun k _ ↦
        (analyticOnNhd_holRep (P.coeff k) x hx).continuousAt.norm
      refine ⟨{z | M z < M x + 1} ∩ (ball x₀ r), inter_mem (hM.eventually_lt_const (lt_add_one _))
        (isOpen_ball.mem_nhds hx), M x + 1, ?_⟩
      rintro _ ⟨z, ⟨⟨hzM, hzB⟩, hzA⟩, rfl⟩
      exact (hroot z ⟨hzB, hzA⟩).trans hzM.le)
  refine ⟨holMk G hG, Subtype.ext (funext fun x ↦ ?_)⟩
  have h0 : ∃ y ∈ (ball x₀ r), holRep b y ≠ 0 := by
    by_contra! hc
    exact hb (eq_zero_of_holRep hc)
  have key : G x * holRep b x = holRep a x := by
    refine eq_of_frequently_ne_zero (f := fun z ↦ G z * holRep b z) (g := holRep a)
      (φ := holRep b)
      ((hG x x.property).continuousAt.mul (analyticOnNhd_holRep b x x.property).continuousAt)
      (analyticOnNhd_holRep a x x.property).continuousAt
      (frequently_ne_zero_of_ball (analyticOnNhd_holRep b) h0 x.property) ?_
    filter_upwards [isOpen_ball.mem_nhds x.property] with z hz hbz
    rw [hGf ((hA z).2 ⟨hz, hbz⟩)]
    exact div_mul_cancel₀ _ hbz
  have ha := holEval_eq a x
  have hb' := holEval_eq b x
  change G x * holEval (ball x₀ r) x b = holEval (ball x₀ r) x a
  rw [ha, hb']
  exact key

private lemma isIntegrallyClosed_holOn [FiniteDimensional ℂ E'] {x₀ : E'} {r : ℝ}
    [IsDomain (holOn (ball x₀ r))] : IsIntegrallyClosed (holOn (ball x₀ r)) := by
  set R := holOn (ball x₀ r)
  refine (isIntegrallyClosed_iff (FractionRing R)).2 fun {y} hy ↦ ?_
  obtain ⟨P, hP, hPy⟩ := hy
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hφb : φ b ≠ 0 := (map_ne_zero_iff φ hφ).2 hb0
  have h1 : eval₂ φ (φ b * (φ a / φ b)) (P.scaleRoots b) = 0 := by
    rw [scaleRoots_eval₂_mul, hPy, mul_zero]
  rw [mul_div_cancel₀ _ hφb, eval₂_at_apply, map_eq_zero_iff φ hφ] at h1
  obtain ⟨G, hG⟩ := exists_mul_eq_of_scaleRoots hP hb0 h1
  exact ⟨G, by rw [eq_div_iff hφb, ← map_mul, hG]⟩

/-- The square-free part of a monic polynomial over an integrally closed domain of characteristic
zero, with a Bézout identity which shows that it is separable where `δ` does not vanish. -/
private lemma exists_squarefree_part {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CharZero R] {W : R[X]} (hW : W.Monic) :
    ∃ (S A C' : R[X]) (δ : R) (n : ℕ), S.Monic ∧ S ∣ W ∧ W ∣ S ^ n ∧ δ ≠ 0 ∧
      A * S + C' * derivative S = C δ := by
  set K := FractionRing R
  set φ := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap (R := R) hφ
  obtain ⟨y, n, hy, hyW, hWy⟩ := exists_squarefree_dvd_pow_of_ne_zero (hW.map φ).ne_zero
  have hy0 : y ≠ 0 := hy.ne_zero
  have hass : Associated y (y * C y.leadingCoeff⁻¹) :=
    associated_mul_unit_right _ _ (isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero
      (leadingCoeff_ne_zero.2 hy0))))
  have hm : (y * C y.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hy0
  have hsq : Squarefree (y * C y.leadingCoeff⁻¹) := hy.squarefree_of_dvd hass.symm.dvd
  have hdW : y * C y.leadingCoeff⁻¹ ∣ W.map φ := hass.symm.dvd.trans hyW
  have hWd : W.map φ ∣ (y * C y.leadingCoeff⁻¹) ^ n := hWy.trans (pow_dvd_pow_of_dvd hass.dvd n)
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hW hdW
  rw [hm.leadingCoeff, C_1, mul_one] at hS
  rw [← hS] at hm hsq hdW hWd
  have hSm : S.Monic := monic_of_injective hφ hm
  have hsep : (S.map φ).Separable := PerfectField.separable_iff_squarefree.2 hsq
  obtain ⟨A, B, hAB⟩ := hsep
  obtain ⟨a, ha, hA⟩ := IsLocalization.integerNormalization_spec R⁰ A
  obtain ⟨b, hb, hB⟩ := IsLocalization.integerNormalization_spec R⁰ B
  refine ⟨S, C b * IsLocalization.integerNormalization R⁰ A,
    C a * IsLocalization.integerNormalization R⁰ B, a * b, n, hSm,
    (Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map (K := K) hW hSm hdW),
    (Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map (K := K) (hSm.pow n) hW
      (by rwa [Polynomial.map_pow])),
    mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb), ?_⟩
  apply map_injective φ hφ
  rw [derivative_map] at hAB
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, map_C, map_C, map_C, hA, hB, map_mul, map_mul]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
  linear_combination C (φ a) * C (φ b) * hAB

/-- The square-free part of a monic polynomial with coefficients analytic at `x₀`, and a
holomorphic function `δ ≢ 0` off whose zeros it has simple roots. -/
lemma exists_reduced_coeff [FiniteDimensional ℂ E'] {x₀ : E'} {d : ℕ}
    {c : Fin d → E' → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) x₀) :
    ∃ r > 0, ∃ (e n : ℕ) (s : Fin e → E' → ℂ) (δ : E' → ℂ),
      (∀ i, AnalyticOnNhd ℂ (s i) (ball x₀ r)) ∧ AnalyticOnNhd ℂ δ (ball x₀ r) ∧
      (∀ x ∈ ball x₀ r, ∃ᶠ z in 𝓝 x, δ z ≠ 0) ∧ ∀ x ∈ ball x₀ r,
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x) ∣
          TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) ∧
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) ∣
          TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x) ^ n ∧
        (δ x ≠ 0 → IsCoprime (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x))
          (derivative (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x)))) := by
  obtain ⟨r, hr, hcr⟩ : ∃ r > 0, ∀ x ∈ ball x₀ r, ∀ i, AnalyticAt ℂ (c i) x :=
    Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i ↦ (hc i).eventually_analyticAt)
  have := isDomain_holOn x₀ hr
  have := isIntegrallyClosed_holOn (x₀ := x₀) (r := r)
  have : CharZero (holOn (ball x₀ r)) := by
    refine ⟨fun m k h ↦ Nat.cast_injective (R := ℂ) ?_⟩
    simpa using congrArg (holEval (ball x₀ r) ⟨x₀, mem_ball_self hr⟩) h
  set W : (holOn (ball x₀ r))[X] :=
    TauCeti.Polynomial.monicOfCoeff fun i ↦ holMk (c i) fun x hx ↦ hcr x hx i
  obtain ⟨S, A, C', δ, n, hS, hSW, hWS, hδ, hbez⟩ :=
    exists_squarefree_part (W := W) (TauCeti.Polynomial.monic_monicOfCoeff _)
  have hδ0 : ∃ y ∈ (ball x₀ r), holRep δ y ≠ 0 := by
    by_contra! hcon
    exact hδ (eq_zero_of_holRep hcon)
  refine ⟨r, hr, S.natDegree, n, fun i ↦ holRep (S.coeff i), holRep δ,
    fun i ↦ analyticOnNhd_holRep _, analyticOnNhd_holRep δ,
    fun x hx ↦ frequently_ne_zero_of_ball (analyticOnNhd_holRep δ) hδ0 hx, fun x hx ↦ ?_⟩
  set ev := holEval (ball x₀ r) ⟨x, hx⟩
  have hWx : W.map ev = TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) :=
    TauCeti.Polynomial.map_monicOfCoeff _ _
  have hSx : S.map ev = TauCeti.Polynomial.monicOfCoeff
      (fun i : Fin S.natDegree ↦ holRep (S.coeff i) x) := by
    conv_lhs => rw [← TauCeti.Polynomial.monicOfCoeff_coeff hS rfl]
    rw [TauCeti.Polynomial.map_monicOfCoeff]
    exact congrArg _ (funext fun i ↦ holEval_eq _ _)
  rw [← hWx, ← hSx]
  refine ⟨Polynomial.map_dvd ev hSW, ?_, fun hδx ↦ ?_⟩
  · rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd ev hWS
  · have h := congrArg (Polynomial.map ev) hbez
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map,
      holEval_eq] at h
    refine ⟨C (holRep δ x)⁻¹ * A.map ev, C (holRep δ x)⁻¹ * C'.map ev, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hδx, C_1]


end Ball

/-- The roots of a monic polynomial with small lower coefficients are small. -/
lemma norm_lt_of_isRoot_of_small {e : ℕ} {c : Fin e → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℂ}
    (hc : ∑ i, ‖c i‖ < min ρ 1 ^ e) (ha : (TauCeti.Polynomial.monicOfCoeff c).IsRoot a) :
    ‖a‖ < ρ := by
  rw [IsRoot.def, TauCeti.Polynomial.eval_monicOfCoeff, add_eq_zero_iff_eq_neg] at ha
  have h1 : ‖a‖ ^ e ≤ ∑ i : Fin e, ‖c i‖ * ‖a‖ ^ (i : ℕ) := by
    rw [← norm_pow, ha, norm_neg]
    exact (norm_sum_le _ _).trans_eq (by simp)
  have hσ1 : min ρ 1 ^ e ≤ 1 := pow_le_one₀ (le_min hρ.le zero_le_one) (min_le_right _ _)
  have ha1 : ‖a‖ < 1 := by
    by_contra! h
    have h2 : ‖a‖ ^ e ≤ (∑ i, ‖c i‖) * ‖a‖ ^ e := by
      refine h1.trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h i.isLt.le) (norm_nonneg _)
    have h3 : (∑ i, ‖c i‖) * ‖a‖ ^ e < 1 * ‖a‖ ^ e :=
      mul_lt_mul_of_pos_right (hc.trans_le hσ1) (pow_pos (one_pos.trans_le h) _)
    linarith
  have h4 : ‖a‖ ^ e < min ρ 1 ^ e := by
    refine h1.trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hc)
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha1.le)
  exact (lt_of_pow_lt_pow_left₀ e (le_min hρ.le zero_le_one) h4).trans_le (min_le_left _ _)

end Tesi.Cousin
