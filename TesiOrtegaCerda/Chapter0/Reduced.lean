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
# The reduced equation of a hypersurface

If `f` is holomorphic near `p` and does not vanish identically near `p`, then near `p` there is a
holomorphic `P` with the same zeros as `f` which divides every holomorphic function vanishing on
these zeros (`exists_reduced_equation`).

After a linear change of variables and the Weierstrass preparation theorem, `f = W u` with `W` a
monic polynomial in the last variable, with coefficients in the ring of holomorphic functions on a
ball. `P` is the square-free part of `W` over the field of fractions of this ring.

The ring is integrally closed, by Riemann's extension theorem, so the square-free part has
holomorphic coefficients and divides `W` everywhere on the ball.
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

/-- The square-free part of a monic polynomial with coefficients analytic at `x₀`. -/
private lemma exists_reduced_coeff [FiniteDimensional ℂ E'] {x₀ : E'} {d : ℕ}
    {c : Fin d → E' → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) x₀) :
    ∃ r > 0, ∃ (e n : ℕ) (s : Fin e → E' → ℂ) (δ : E' → ℂ),
      (∀ i, AnalyticOnNhd ℂ (s i) (ball x₀ r)) ∧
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
    fun i ↦ analyticOnNhd_holRep _,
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

/-- A Weierstrass polynomial with analytic coefficients is analytic in both variables. -/
private lemma analyticAt_eval_monic {e : ℕ} {s : Fin e → E' → ℂ} {w₀ : ℂ} {q : E' × ℂ}
    (hs : ∀ i, AnalyticAt ℂ (s i) q.1) :
    AnalyticAt ℂ (fun z : E' × ℂ ↦
      (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i z.1)).eval (z.2 - w₀)) q := by
  simp only [TauCeti.Polynomial.eval_monicOfCoeff]
  refine ((analyticAt_snd.fun_sub analyticAt_const).fun_pow _).fun_add
    (Finset.univ.analyticAt_fun_sum fun i _ ↦ ?_)
  exact ((hs i).comp_of_eq analyticAt_fst rfl).fun_mul
    ((analyticAt_snd.fun_sub analyticAt_const).fun_pow _)

/-- The roots of a monic polynomial with small lower coefficients are small. -/
private lemma norm_lt_of_isRoot_of_small {e : ℕ} {c : Fin e → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℂ}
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

/-- The order of a monic polynomial, as a function, is finite. -/
private lemma analyticOrderAt_eval_ne_top {P : ℂ[X]} (hP : P.Monic) (w₀ w₁ : ℂ) :
    analyticOrderAt (fun w ↦ P.eval (w - w₀)) w₁ ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  have han : AnalyticOnNhd ℂ (fun w ↦ P.eval (w - w₀)) univ := fun w _ ↦ by
    have : AnalyticAt ℂ (fun w : ℂ ↦ w - w₀) w := analyticAt_id.fun_sub analyticAt_const
    exact (AnalyticOnNhd.eval_polynomial P _ (mem_univ _)).comp this
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ w₁) h
  refine hP.ne_zero (Polynomial.funext fun z ↦ ?_)
  simpa using h0 (mem_univ (z + w₀))

/-- If `P = V u` near a point, with `V` a monic polynomial in `w` and `u` holomorphic, and if the
reduced polynomial `S` of `P` is coprime to its derivative, then `V` has simple roots. -/
private lemma nodup_roots_of_eventuallyEq {S V : ℂ[X]} (hS : IsCoprime S (derivative S))
    (hV : V ≠ 0) {w₀ w₁ : ℂ} {u : ℂ → ℂ}
    (h : ∀ a, V.IsRoot a → DifferentiableAt ℂ u (a + w₁) ∧
      (fun t ↦ S.eval (t - w₀)) =ᶠ[𝓝 (a + w₁)] fun t ↦ V.eval (t - w₁) * u t) :
    V.roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.2 fun a ↦ ?_
  rw [count_roots]
  by_contra! hlt
  obtain ⟨ha, ha'⟩ := (one_lt_rootMultiplicity_iff_isRoot hV).1 hlt
  obtain ⟨hud, heq⟩ := h a ha
  have h1 : HasDerivAt (fun t ↦ S.eval (t - w₀)) (S.derivative.eval (a + w₁ - w₀))
      (a + w₁) := (S.hasDerivAt _).comp_sub_const _ _
  have h2 := ((V.hasDerivAt (a + w₁ - w₁)).comp_sub_const _ _).mul hud.hasDerivAt
  rw [add_sub_cancel_right, show V.eval a = 0 from ha,
    show V.derivative.eval a = 0 from ha', zero_mul, zero_mul, add_zero] at h2
  have h3 : S.derivative.eval (a + w₁ - w₀) = 0 := h1.unique (h2.congr_of_eventuallyEq heq)
  have h4 : S.eval (a + w₁ - w₀) = 0 := by
    have := heq.self_of_nhds
    simpa [show V.eval a = 0 from ha] using this
  obtain ⟨A, B, hAB⟩ := hS
  simpa [h3, h4] using congrArg (eval (a + w₁ - w₀)) hAB

/-- A polynomial of degree `< m` which vanishes at `m` distinct points is zero. -/
private lemma eq_zero_of_nodup_roots {V : ℂ[X]} {m : ℕ} (hV : V.natDegree = m)
    (hnodup : V.roots.Nodup) {r : Fin m → ℂ}
    (h : ∀ a, V.IsRoot a → ∑ j, r j * a ^ (j : ℕ) = 0) (hV0 : V ≠ 0) (i : Fin m) : r i = 0 := by
  classical
  set R : ℂ[X] := ∑ j : Fin m, monomial (j : ℕ) (r j)
  have hR : R = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R V.roots.toFinset (fun a ha ↦ ?_) ?_
    · have ha' : V.IsRoot a := (mem_roots hV0).1 (Multiset.mem_toFinset.1 ha)
      simpa [R, eval_finsetSum] using h a ha'
    · rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hV]
      refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (Fin.pos i)).2 fun j _ ↦ ?_)
      exact (natDegree_monomial_le _).trans_lt j.isLt
  have := congrArg (fun p : ℂ[X] ↦ p.coeff i) hR
  simpa [R, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using this

/-- Property (R) of the reduced equation at a point: the remainder of the division of `g` vanishes
where the roots are simple. -/
private lemma exists_eq_mul_of_vanishing [FiniteDimensional ℂ E'] {e : ℕ} {s : Fin e → E' → ℂ}
    {δ : E' → ℂ} {w₀ : ℂ} {q : E' × ℂ} {P g : E' × ℂ → ℂ}
    (hPdef : ∀ z, P z = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i z.1)).eval (z.2 - w₀))
    (hs : ∀ i, AnalyticAt ℂ (s i) q.1) (hδ : ∀ᶠ x in 𝓝 q.1, ∃ᶠ z in 𝓝 x, δ z ≠ 0)
    (hsep : ∀ᶠ x in 𝓝 q.1, δ x ≠ 0 →
      IsCoprime (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x))
        (derivative (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x))))
    (hg : AnalyticAt ℂ g q) (hvan : ∀ᶠ z in 𝓝 q, P z = 0 → g z = 0) :
    ∃ h : E' × ℂ → ℂ, AnalyticAt ℂ h q ∧ g =ᶠ[𝓝 q] fun z ↦ h z * P z := by
  obtain ⟨x₁, w₁⟩ := q
  have hP : AnalyticAt ℂ P (x₁, w₁) := by
    rw [funext hPdef]
    exact analyticAt_eval_monic hs
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (show
      analyticOrderAt (fun w ↦ P (x₁, w)) w₁ ≠ ⊤ by
    simp only [hPdef]
    exact analyticOrderAt_eval_ne_top (TauCeti.Polynomial.monic_monicOfCoeff _) _ _)
  obtain ⟨h, rem, hh, hrem, hdiv⟩ := AnalyticAt.exists_weierstrassDivision hg hP hm.symm
  obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ := hP.exists_weierstrassPreparation hm.symm
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (hprep.eventually_nhds.and
    ((hu.eventually_analyticAt.and (hu.continuousAt.eventually_ne hu0)).and (hdiv.and hvan)))
  have hsmall : ∀ᶠ x in 𝓝 x₁, ∑ i, ‖c i x‖ < min ρ 1 ^ m := by
    have h0 : Tendsto (fun x ↦ ∑ i, ‖c i x‖) (𝓝 x₁) (𝓝 (∑ _i : Fin m, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ ↦ by
        simpa [hc0 i] using (hc i).continuousAt.tendsto.norm
    rw [Finset.sum_const_zero] at h0
    exact h0.eventually_lt_const (pow_pos (lt_min hρ one_pos) _)
  have key : ∀ i, ∀ᶠ x in 𝓝 x₁, δ x ≠ 0 → rem i x = 0 := by
    intro i
    filter_upwards [hsmall, hsep, ball_mem_nhds x₁ hρ] with x hx hxs hxρ hδx
    set V := TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)
    have hV : V.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
    have hmem : ∀ a, V.IsRoot a → (x, a + w₁) ∈ ball (x₁, w₁) ρ := fun a ha ↦ by
      rw [← ball_prod_same]
      exact ⟨hxρ, by simpa [dist_eq_norm] using norm_lt_of_isRoot_of_small hρ hx ha⟩
    have hPzero : ∀ a, V.IsRoot a → P (x, a + w₁) = 0 := fun a ha ↦ by
      rw [(hgood _ (hmem a ha)).1.self_of_nhds]
      simp only [add_sub_cancel_right]
      rw [show V.eval a = 0 from ha, zero_mul]
    have hnodup : V.roots.Nodup := by
      refine nodup_roots_of_eventuallyEq (hxs hδx) hV.ne_zero (w₀ := w₀) (w₁ := w₁)
        (u := fun t ↦ u (x, t)) fun a ha ↦ ?_
      have hz := hgood _ (hmem a ha)
      refine ⟨(hz.2.1.1.curry_right).differentiableAt, ?_⟩
      have ht : Tendsto (fun t : ℂ ↦ (x, t)) (𝓝 (a + w₁)) (𝓝 (x, a + w₁)) :=
        (Continuous.prodMk_right x).tendsto _
      filter_upwards [ht.eventually hz.1] with t ht
      rw [← hPdef (x, t)]
      exact ht
    refine eq_zero_of_nodup_roots (TauCeti.Polynomial.natDegree_monicOfCoeff _) hnodup
      (r := fun j ↦ rem j x) (fun a ha ↦ ?_) hV.ne_zero i
    have hz := hgood _ (hmem a ha)
    have h1 := hz.2.2.1
    dsimp only at h1
    rw [hz.2.2.2 (hPzero a ha), hPzero a ha, zero_mul, zero_add] at h1
    simpa using h1.symm
  have hzero : ∀ i, rem i =ᶠ[𝓝 x₁] 0 := fun i ↦ by
    filter_upwards [(key i).eventually_nhds, hδ, (hrem i).eventually_analyticAt] with x hx hxδ hxa
    exact eq_of_frequently_ne_zero hxa.continuousAt continuousAt_const hxδ hx
  refine ⟨h, hh, ?_⟩
  have hfst : ∀ᶠ z : E' × ℂ in 𝓝 (x₁, w₁), ∀ i, rem i z.1 = 0 :=
    continuousAt_fst.eventually (p := fun x ↦ ∀ i, rem i x = 0) (eventually_all.2 hzero)
  filter_upwards [hdiv, hfst] with z hz hz0
  simp [hz, hz0, mul_comm]

/-- The reduced equation in coordinates `(x, w)` in which `f` has finite order in `w`. -/
private lemma exists_reduced_of_order [FiniteDimensional ℂ E'] {f : E' × ℂ → ℂ} {p : E' × ℂ}
    (hf : AnalyticAt ℂ f p) {d : ℕ} (hd : analyticOrderAt (fun w ↦ f (p.1, w)) p.2 = d)
    {N : Set (E' × ℂ)} (hN : N ∈ 𝓝 p) :
    ∃ (U : Set (E' × ℂ)) (P : E' × ℂ → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ AnalyticOnNhd ℂ P U ∧
      (∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ z ∈ W, P z ≠ 0) ∧ (∀ z ∈ U, P z = 0 ↔ f z = 0) ∧
      ∀ q ∈ U, ∀ g : E' × ℂ → ℂ, AnalyticAt ℂ g q → (∀ᶠ z in 𝓝 q, P z = 0 → g z = 0) →
        ∃ h : E' × ℂ → ℂ, AnalyticAt ℂ h q ∧ g =ᶠ[𝓝 q] fun z ↦ h z * P z := by
  obtain ⟨x₀, w₀⟩ := p
  obtain ⟨c, u, hc, -, hu, hu0, hprep⟩ := hf.exists_weierstrassPreparation hd
  obtain ⟨r, hr, e, n, s, δ, hs, hδ, hS⟩ := exists_reduced_coeff hc
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1
    (hprep.and ((hu.continuousAt.eventually_ne hu0).and hN))
  set σ := min ρ r
  have hσ : 0 < σ := lt_min hρ hr
  set U := ball (x₀, w₀) σ with hU
  set P : E' × ℂ → ℂ :=
    fun z ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i z.1)).eval (z.2 - w₀)
  have hUx : ∀ z ∈ U, z.1 ∈ ball x₀ r := fun z hz ↦ by
    rw [hU, ← ball_prod_same] at hz
    exact ball_subset_ball (min_le_right _ _) hz.1
  have hUg := fun z (hz : z ∈ U) ↦ hgood z (ball_subset_ball (min_le_left _ _) hz)
  refine ⟨U, P, isOpen_ball, mem_ball_self hσ, fun z hz ↦ (hUg z hz).2.2,
    fun z hz ↦ analyticAt_eval_monic fun i ↦ hs i _ (hUx z hz), ?_, ?_, ?_⟩
  · rintro W - hW ⟨⟨x, w⟩, hz⟩
    have hslice : {t : ℂ | (x, t) ∈ W} ∈ 𝓝 w :=
      (hW.preimage (Continuous.prodMk_right x)).mem_nhds hz
    set S := TauCeti.Polynomial.monicOfCoeff (fun i ↦ s i x)
    have hfin : {t : ℂ | S.eval (t - w₀) = 0}.Finite :=
      (finite_setOfPred_isRoot (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero).preimage
        sub_left_injective.injOn
    obtain ⟨t, ht, ht0⟩ := ((infinite_of_mem_nhds w hslice).sdiff hfin).nonempty
    exact ⟨(x, t), ht, ht0⟩
  · intro z hz
    have hfz : f z = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z.1)).eval (z.2 - w₀) * u z :=
      (hUg z hz).1
    rw [hfz, mul_eq_zero, or_iff_left (hUg z hz).2.1]
    obtain ⟨h1, h2, -⟩ := hS z.1 (hUx z hz)
    refine ⟨fun h ↦ eval_eq_zero_of_dvd_of_eval_eq_zero h1 h, fun h ↦ ?_⟩
    have := eval_eq_zero_of_dvd_of_eval_eq_zero h2 h
    rw [eval_pow] at this
    exact eq_zero_of_pow_eq_zero this
  · intro q hq g hg hvan
    have hqx := isOpen_ball.mem_nhds (hUx q hq)
    refine exists_eq_mul_of_vanishing (s := s) (δ := δ) (w₀ := w₀) (fun _ ↦ rfl)
      (fun i ↦ hs i _ (hUx q hq)) ?_ ?_ hg hvan
    · filter_upwards [hqx] with x hx using hδ x hx
    · filter_upwards [hqx] with x hx using (hS x hx).2.2

end Ball

/-- **The reduced equation of a hypersurface.** If `f` is holomorphic near `p` and does not vanish
identically near `p`, there are an arbitrarily small open `U ∋ p` and `P` holomorphic in `U`, not
identically zero on any open subset, with the zeros of `f`, which divides every holomorphic
function that vanishes on these zeros. -/
theorem exists_reduced_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {p : E} (hf : AnalyticAt ℂ f p)
    (hf0 : ∃ᶠ z in 𝓝 p, f z ≠ 0) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ (U : Set E) (P : E → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ DifferentiableOn ℂ P U ∧
      (∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ z ∈ W, P z ≠ 0) ∧ (∀ z ∈ U, P z = 0 ↔ f z = 0) ∧
      ∀ q ∈ U, ∀ g : E → ℂ, AnalyticAt ℂ g q → (∀ᶠ z in 𝓝 q, P z = 0 → g z = 0) →
        ∃ h : E → ℂ, AnalyticAt ℂ h q ∧ g =ᶠ[𝓝 q] fun z ↦ h z * P z := by
  by_cases hfp : f p = 0
  swap
  · obtain ⟨U, hUN, hUo, hpU⟩ := _root_.eventually_nhds_iff.1
      ((hf.continuousAt.eventually_ne hfp).and hN)
    refine ⟨U, 1, hUo, hpU, fun z hz ↦ (hUN z hz).2, differentiableOn_const _,
      fun W _ _ ⟨z, hz⟩ ↦ ⟨z, hz, one_ne_zero⟩,
      fun z hz ↦ iff_of_false one_ne_zero (hUN z hz).1, fun q _ g hg _ ↦ ⟨g, hg, ?_⟩⟩
    exact Eventually.of_forall fun z ↦ (mul_one (g z)).symm
  have : Nontrivial E := by
    obtain ⟨z, hz⟩ := hf0.exists
    exact nontrivial_of_ne z p fun h ↦ hz (h ▸ hfp)
  set n := Module.finrank ℂ E - 1
  have hn : Module.finrank ℂ ((Fin n → ℂ) × ℂ) = Module.finrank ℂ E := by
    have := Module.finrank_pos (R := ℂ) (M := E)
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  set L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq hn
  have hfL : AnalyticAt ℂ (fun z ↦ f (L z)) (L.symm p) :=
    hf.comp_of_eq (L.analyticAt _) (L.apply_symm_apply p)
  have hfL0 : ¬ (fun z ↦ f (L z)) =ᶠ[𝓝 (L.symm p)] 0 := fun h ↦ by
    have ht : Tendsto L.symm (𝓝 p) (𝓝 (L.symm p)) := L.symm.continuous.tendsto p
    refine hf0 ((ht.eventually h).mono fun z hz ↦ not_not.2 ?_)
    simpa using hz
  obtain ⟨L', hL'⟩ := TauCeti.exists_continuousLinearEquiv_forall_analyticOrderAt_ne_top
    (𝕜 := ℂ) (ι := Unit) (f := fun _ z ↦ f (L z)) (p := L.symm p) (fun _ ↦ hfL) (fun _ ↦ hfL0)
  set M := L'.trans L
  have hMp : M (M.symm p) = p := M.apply_symm_apply p
  have hfM : AnalyticAt ℂ (fun z ↦ f (M z)) (M.symm p) := hf.comp_of_eq (M.analyticAt _) hMp
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1
    (show analyticOrderAt (fun t ↦ f (M ((M.symm p).1, t))) (M.symm p).2 ≠ ⊤ from hL' ())
  have hMN : M ⁻¹' N ∈ 𝓝 (M.symm p) := M.continuous.continuousAt.preimage_mem_nhds
    (by rwa [hMp])
  obtain ⟨U, P, hUo, hpU, hUN, hPa, hPne, hPf, hR⟩ := exists_reduced_of_order hfM hd.symm hMN
  have htend : ∀ q, Tendsto M.symm (𝓝 q) (𝓝 (M.symm q)) := fun q ↦ M.symm.continuous.tendsto q
  refine ⟨M.symm ⁻¹' U, fun z ↦ P (M.symm z), hUo.preimage M.symm.continuous, hpU,
    fun z hz ↦ by simpa using hUN hz, fun z hz ↦ ?_, fun W hW hWo hWne ↦ ?_,
    fun z hz ↦ by simpa using hPf _ hz, fun q hq g hg hvan ↦ ?_⟩
  · exact ((hPa _ hz).comp (M.symm.analyticAt z)).differentiableAt.differentiableWithinAt
  · obtain ⟨z, hz, hz0⟩ := hPne (M ⁻¹' W) (fun z hz ↦ by simpa using hW hz)
      (hWo.preimage M.continuous) (hWne.preimage M.surjective)
    exact ⟨M z, hz, by simpa using hz0⟩
  · have hq' : M (M.symm q) = q := M.apply_symm_apply q
    have ht : Tendsto M (𝓝 (M.symm q)) (𝓝 q) := by
      simpa only [hq'] using M.continuous.tendsto (M.symm q)
    obtain ⟨h, hh, heq⟩ := hR (M.symm q) hq (fun z ↦ g (M z))
      (hg.comp_of_eq (M.analyticAt _) hq') ((ht.eventually hvan).mono fun z hz h0 ↦
        hz (by simpa using h0))
    refine ⟨fun z ↦ h (M.symm z), hh.comp (M.symm.analyticAt q), ?_⟩
    filter_upwards [(htend q).eventually heq] with z hz
    simpa using hz

end Tesi.Cousin
