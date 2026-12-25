/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import CharpentierOrtegaCerda.Osgood
public import TauCeti.Analysis.Analytic.SingularDirection
public import TauCeti.Analysis.Complex.Weierstrass
public import TauCeti.Analysis.Meromorphic.Germ

/-!
# Local factorization without common factors

Near each point of the bidisc, two holomorphic functions `F`, `h`, not identically zero, satisfy
`F B = h A` with holomorphic `A`, `B` whose common zeros are isolated.

After a linear change of variables and the Weierstrass preparation theorem, `F = u P` and
`h = v Q` with `P`, `Q` monic polynomials in the second variable. The polynomials are divided by
their greatest common divisor in `K[X]`, where `K` is the field of meromorphic germs in the first
variable.

## Implementation notes

* SIMPLIFICATION: the field of meromorphic germs replaces the discrete valuation ring of
  holomorphic germs and Gauss' lemma: `F B = h A` does not change if `A` and `B` are multiplied by
  the same function of the first variable.
-/

open Set Metric Filter Polynomial
open scoped Topology

public section

namespace Tesi.Alexander

/-- Two polynomials with function coefficients which agree as polynomials with germ coefficients
agree at all points near the filter. -/
private lemma eventually_map_eval {l : Filter ℂ} {S T : (ℂ → ℂ)[X]}
    (h : S.map (Germ.coeRingHom l) = T.map (Germ.coeRingHom l)) :
    ∀ᶠ x in l, S.map (Pi.evalRingHom (fun _ ↦ ℂ) x) = T.map (Pi.evalRingHom (fun _ ↦ ℂ) x) := by
  have hc : ∀ n ∈ Finset.range (S.natDegree + T.natDegree + 1),
      ∀ᶠ x in l, S.coeff n x = T.coeff n x := fun n _ ↦ by
    have := congrArg (fun R ↦ R.coeff n) h
    simp only [coeff_map] at this
    exact Germ.coe_eq.1 this
  filter_upwards [(eventually_all_finset _).2 hc] with x hx
  ext n
  simp only [coeff_map, Pi.evalRingHom_apply]
  by_cases hn : n ∈ Finset.range (S.natDegree + T.natDegree + 1)
  · exact hx n hn
  · rw [Finset.mem_range] at hn
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A finite family of meromorphic functions, not all zero, can be divided by one of them so that
all the quotients are analytic. -/
private lemma exists_analytic_quotients {ι : Type*} [Finite ι] {x₀ : ℂ} {f : ι → ℂ → ℂ}
    (hf : ∀ i, MeromorphicAt (f i) x₀) (h0 : ∃ i, ¬ f i =ᶠ[𝓝[≠] x₀] 0) :
    ∃ j, ¬ f j =ᶠ[𝓝[≠] x₀] 0 ∧
      ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g x₀ ∧ g =ᶠ[𝓝[≠] x₀] f k / f j := by
  have htop : ∀ i, meromorphicOrderAt (f i) x₀ = ⊤ ↔ f i =ᶠ[𝓝[≠] x₀] 0 := fun i ↦
    meromorphicOrderAt_eq_top_iff
  obtain ⟨i₀, hi₀⟩ := h0
  have : Nonempty {i // ¬ f i =ᶠ[𝓝[≠] x₀] 0} := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨⟨j, hj⟩, hmin⟩ := Finite.exists_min
    fun i : {i // ¬ f i =ᶠ[𝓝[≠] x₀] 0} ↦ meromorphicOrderAt (f i.val) x₀
  refine ⟨j, hj, fun k ↦ ?_⟩
  have hq : MeromorphicAt (f k / f j) x₀ := (hf k).div (hf j)
  refine ⟨toMeromorphicNFAt (f k / f j) x₀, ?_, hq.eq_nhdsNE_toMeromorphicNFAt.symm⟩
  refine meromorphicNFAt_toMeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
  rw [hq.meromorphicOrderAt_toMeromorphicNFAt, div_eq_mul_inv,
    meromorphicOrderAt_mul (hf k) (hf j).inv, meromorphicOrderAt_inv]
  by_cases hk : f k =ᶠ[𝓝[≠] x₀] 0
  · rw [(htop k).2 hk, WithTop.top_add]
    exact le_top
  · have h1 : meromorphicOrderAt (f j) x₀ ≤ meromorphicOrderAt (f k) x₀ := hmin ⟨k, hk⟩
    have h2 : meromorphicOrderAt (f j) x₀ ≠ ⊤ := fun h ↦ hj ((htop j).1 h)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h2
    rw [← hm] at h1 ⊢
    calc (0 : WithTop ℤ) = (m : WithTop ℤ) + ((-m : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
      _ ≤ _ := by
          rw [WithTop.LinearOrderedAddCommGroup.coe_neg]
          exact add_le_add_left h1 _

/-- The coefficients of a finite family of germs, divided by one of them, have representatives
analytic at the point, and one of the quotients is `1` there. -/
private lemma exists_analytic_normalization {ι : Type*} [Finite ι] {x₀ : ℂ}
    (φ : ι → TauCeti.meromorphicGerms ℂ x₀) (h0 : ∃ i, φ i ≠ 0) :
    ∃ t : TauCeti.meromorphicGerms ℂ x₀, t ≠ 0 ∧ ∃ α : ι → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (α i) x₀) ∧
      (∀ i, (α i : Germ (𝓝[≠] x₀) ℂ) = ((t⁻¹ * φ i : TauCeti.meromorphicGerms ℂ x₀) :
        Germ (𝓝[≠] x₀) ℂ)) ∧ ∃ j, α j x₀ = 1 := by
  choose f hf hfφ using fun i ↦ TauCeti.meromorphicGerms.exists_mk (φ i)
  have hco : ∀ i, (f i : Germ (𝓝[≠] x₀) ℂ) = (φ i : Germ (𝓝[≠] x₀) ℂ) := fun i ↦ by
    rw [← hfφ i, TauCeti.meromorphicGerms.coe_mk]
  have hzero : ∀ i, f i =ᶠ[𝓝[≠] x₀] 0 ↔ φ i = 0 := fun i ↦ by
    rw [← Germ.coe_eq, hco, Germ.coe_zero, ZeroMemClass.coe_eq_zero]
  obtain ⟨i₀, hi₀⟩ := h0
  obtain ⟨j, hj, hq⟩ := exists_analytic_quotients hf ⟨i₀, mt (hzero i₀).1 hi₀⟩
  choose α hα hαq using hq
  have hj0 : φ j ≠ 0 := mt (hzero j).2 hj
  refine ⟨φ j, hj0, α, hα, fun i ↦ ?_, j, ?_⟩
  · rw [Germ.coe_eq.2 (hαq i), inv_mul_eq_div, TauCeti.meromorphicGerms.coe_div, ← hco, ← hco,
      Germ.coe_div]
  · have hne : ∀ᶠ x in 𝓝[≠] x₀, f j x ≠ 0 := (hf j).eventually_eq_zero_or_eventually_ne_zero
      |>.resolve_left hj
    have h1 : α j =ᶠ[𝓝[≠] x₀] fun _ ↦ 1 := by
      filter_upwards [hαq j, hne] with x hx hx0
      rw [hx, Pi.div_apply, div_self hx0]
    exact tendsto_nhds_unique ((hα j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' h1.symm)

/-- The polynomial `∑ α_i X^i` with coefficients evaluated at `x`. -/
private noncomputable def polyAt {N : ℕ} (α : Fin N → ℂ → ℂ) (x : ℂ) : ℂ[X] :=
  ∑ i : Fin N, monomial (i : ℕ) (α i x)

private lemma coeff_polyAt {N : ℕ} (α : Fin N → ℂ → ℂ) (x : ℂ) (i : Fin N) :
    (polyAt α x).coeff i = α i x := by
  rw [polyAt, finsetSum_coeff, Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · exact fun j _ hj ↦ coeff_monomial_of_ne _ fun h ↦ hj (Fin.ext h.symm)
  · simp

/-- A lift of a polynomial with germ coefficients: the coefficients are given functions. -/
private lemma map_lift {x₀ : ℂ} {N : ℕ} (α : Fin N → ℂ → ℂ)
    (S : (TauCeti.meromorphicGerms ℂ x₀)[X]) (hS : S.natDegree < N)
    (hα : ∀ i : Fin N, (α i : Germ (𝓝[≠] x₀) ℂ) = (S.coeff i : Germ (𝓝[≠] x₀) ℂ)) :
    (∑ i : Fin N, monomial (i : ℕ) (α i)).map (Germ.coeRingHom (𝓝[≠] x₀)) =
      S.map (TauCeti.meromorphicGerms ℂ x₀).subtype := by
  conv_rhs => rw [S.as_sum_range' N hS, ← Fin.sum_univ_eq_sum_range]
  simp only [Polynomial.map_sum, map_monomial]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hα i)

private lemma map_eval_lift {N : ℕ} (α : Fin N → ℂ → ℂ) (x : ℂ) :
    (∑ i : Fin N, monomial (i : ℕ) (α i)).map (Pi.evalRingHom (fun _ ↦ ℂ) x) = polyAt α x := by
  simp [polyAt, Polynomial.map_sum, map_monomial]

/-- Two polynomials over a field, the second not zero, after division by their greatest common
divisor. -/
private lemma exists_coprime_cofactors {K : Type*} [Field K] (P Q : K[X]) (hQ : Q ≠ 0) :
    ∃ A B : K[X], P * B = Q * A ∧ IsCoprime A B := by
  classical
  have hG : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
  have hPA := EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_left P Q)
  have hQB := EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_right P Q)
  have hco := isCoprime_div_gcd_div_gcd (p := P) hQ
  generalize P / GCDMonoid.gcd P Q = A at hPA hco
  generalize Q / GCDMonoid.gcd P Q = B at hQB hco
  generalize GCDMonoid.gcd P Q = G at hPA hQB
  exact ⟨A, B, by rw [← hPA, ← hQB]; ring, hco⟩

/-- Coprime polynomials with germ coefficients, multiplied by a suitable germ, have analytic
coefficients, not all of them zero at the point. -/
private lemma exists_normalized_lifts {x₀ : ℂ} (A B : (TauCeti.meromorphicGerms ℂ x₀)[X])
    (hAB : IsCoprime A B) :
    ∃ t : TauCeti.meromorphicGerms ℂ x₀, t ≠ 0 ∧ ∃ (N : ℕ) (α β : Fin N → ℂ → ℂ),
      (∀ i, AnalyticAt ℂ (α i) x₀) ∧ (∀ i, AnalyticAt ℂ (β i) x₀) ∧
      (∑ i : Fin N, monomial (i : ℕ) (α i)).map (Germ.coeRingHom (𝓝[≠] x₀)) =
        (C t⁻¹ * A).map (TauCeti.meromorphicGerms ℂ x₀).subtype ∧
      (∑ i : Fin N, monomial (i : ℕ) (β i)).map (Germ.coeRingHom (𝓝[≠] x₀)) =
        (C t⁻¹ * B).map (TauCeti.meromorphicGerms ℂ x₀).subtype ∧
      (polyAt α x₀ ≠ 0 ∨ polyAt β x₀ ≠ 0) := by
  set N := max A.natDegree B.natDegree + 1
  have hAN : A.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hBN : B.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have h0 : ∃ i, Sum.elim (fun i : Fin N ↦ A.coeff i) (fun i : Fin N ↦ B.coeff i) i ≠ 0 := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun h ↦ by
        obtain ⟨U, V, hUV⟩ := hAB
        simp [hA, h] at hUV
      exact ⟨.inr ⟨B.natDegree, hBN⟩, leadingCoeff_ne_zero.2 hB⟩
    · exact ⟨.inl ⟨A.natDegree, hAN⟩, leadingCoeff_ne_zero.2 hA⟩
  obtain ⟨t, ht, φ, hφ, hφg, j, hj⟩ := exists_analytic_normalization _ h0
  refine ⟨t, ht, N, fun i ↦ φ (.inl i), fun i ↦ φ (.inr i), fun i ↦ hφ _, fun i ↦ hφ _,
    map_lift _ _ ((natDegree_C_mul_le _ _).trans_lt hAN) fun i ↦ by
      rw [hφg, coeff_C_mul]; rfl,
    map_lift _ _ ((natDegree_C_mul_le _ _).trans_lt hBN) fun i ↦ by
      rw [hφg, coeff_C_mul]; rfl, ?_⟩
  rcases j with j | j
  · refine .inl fun h ↦ one_ne_zero (α := ℂ) ?_
    rw [← hj, ← coeff_polyAt (fun i ↦ φ (.inl i)), h, coeff_zero]
  · refine .inr fun h ↦ one_ne_zero (α := ℂ) ?_
    rw [← hj, ← coeff_polyAt (fun i ↦ φ (.inr i)), h, coeff_zero]

/-- A Bézout identity between lifts of polynomials with germ coefficients holds at the points near
the filter. -/
private lemma eventually_isCoprime {x₀ : ℂ} {S T : (ℂ → ℂ)[X]}
    {A B : (TauCeti.meromorphicGerms ℂ x₀)[X]}
    (hS : S.map (Germ.coeRingHom (𝓝[≠] x₀)) = A.map (TauCeti.meromorphicGerms ℂ x₀).subtype)
    (hT : T.map (Germ.coeRingHom (𝓝[≠] x₀)) = B.map (TauCeti.meromorphicGerms ℂ x₀).subtype)
    (hAB : IsCoprime A B) :
    ∀ᶠ x in 𝓝[≠] x₀, IsCoprime (S.map (Pi.evalRingHom (fun _ ↦ ℂ) x))
      (T.map (Pi.evalRingHom (fun _ ↦ ℂ) x)) := by
  obtain ⟨U, V, hUV⟩ := hAB
  have hγ : Function.Surjective (Germ.coeRingHom (R := ℂ) (𝓝[≠] x₀)) := fun g ↦
    Germ.inductionOn g fun f ↦ ⟨f, rfl⟩
  obtain ⟨U', hU'⟩ := map_surjective _ hγ (U.map (TauCeti.meromorphicGerms ℂ x₀).subtype)
  obtain ⟨V', hV'⟩ := map_surjective _ hγ (V.map (TauCeti.meromorphicGerms ℂ x₀).subtype)
  have := eventually_map_eval (l := 𝓝[≠] x₀) (S := U' * S + V' * T) (T := 1) (by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, hU', hV',
      hS, hT, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
      Polynomial.map_one])
  filter_upwards [this] with x hx
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one] at hx
  exact ⟨_, _, hx⟩

/-- A monic polynomial with analytic coefficients, as a polynomial over the meromorphic germs. -/
private lemma exists_germ_monic {x₀ : ℂ} {d : ℕ} {c : Fin d → ℂ → ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) x₀) :
    ∃ P : (TauCeti.meromorphicGerms ℂ x₀)[X], P.Monic ∧
      (TauCeti.Polynomial.monicOfCoeff c).map (Germ.coeRingHom (𝓝[≠] x₀)) =
        P.map (TauCeti.meromorphicGerms ℂ x₀).subtype := by
  refine ⟨TauCeti.Polynomial.monicOfCoeff
    fun i ↦ TauCeti.meromorphicGerms.mk (c i) (hc i).meromorphicAt,
    TauCeti.Polynomial.monic_monicOfCoeff _, ?_⟩
  rw [TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.map_monicOfCoeff]
  refine congrArg _ (funext fun i ↦ ?_)
  exact (TauCeti.meromorphicGerms.coe_mk (c i) (hc i).meromorphicAt).symm

/-- The algebraic step: two monic polynomials with analytic coefficients, divided by their greatest
common divisor over the meromorphic germs and normalized. -/
private lemma exists_coprime_polynomials {x₀ : ℂ} {d e : ℕ} {c : Fin d → ℂ → ℂ}
    {c' : Fin e → ℂ → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) x₀) (hc' : ∀ i, AnalyticAt ℂ (c' i) x₀) :
    ∃ (N : ℕ) (α β : Fin N → ℂ → ℂ), (∀ i, AnalyticAt ℂ (α i) x₀) ∧
      (∀ i, AnalyticAt ℂ (β i) x₀) ∧
      (∀ᶠ x in 𝓝[≠] x₀, TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) * polyAt β x =
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ c' i x) * polyAt α x) ∧
      (∀ᶠ x in 𝓝[≠] x₀, IsCoprime (polyAt α x) (polyAt β x)) ∧
      (polyAt α x₀ ≠ 0 ∨ polyAt β x₀ ≠ 0) := by
  obtain ⟨P, -, hP⟩ := exists_germ_monic hc
  obtain ⟨Q, hQm, hQ⟩ := exists_germ_monic hc'
  obtain ⟨A, B, hPQ, hAB⟩ := exists_coprime_cofactors P Q hQm.ne_zero
  obtain ⟨t, ht, N, α, β, hα, hβ, hαm, hβm, h0⟩ := exists_normalized_lifts A B hAB
  have hco : IsCoprime (C t⁻¹ * A) (C t⁻¹ * B) := by
    have hu : IsUnit (C t⁻¹) := isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero ht))
    exact (isCoprime_mul_unit_left hu _ _).2 hAB
  refine ⟨N, α, β, hα, hβ, ?_, ?_, h0⟩
  · have hPQ' : P * (C t⁻¹ * B) = Q * (C t⁻¹ * A) := by
      rw [mul_left_comm, hPQ, mul_left_comm]
    have := eventually_map_eval (l := 𝓝[≠] x₀)
      (S := TauCeti.Polynomial.monicOfCoeff c * ∑ i : Fin N, monomial (i : ℕ) (β i))
      (T := TauCeti.Polynomial.monicOfCoeff c' * ∑ i : Fin N, monomial (i : ℕ) (α i))
      (by rw [Polynomial.map_mul, Polynomial.map_mul, hP, hQ, hαm, hβm, ← Polynomial.map_mul,
        ← Polynomial.map_mul, hPQ'])
    filter_upwards [this] with x hx
    rw [Polynomial.map_mul, Polynomial.map_mul, map_eval_lift, map_eval_lift,
      TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.map_monicOfCoeff] at hx
    exact hx
  · filter_upwards [eventually_isCoprime hαm hβm hco] with x hx
    rwa [map_eval_lift, map_eval_lift] at hx

/-- Two functions continuous at `p` which agree near `p` off the hyperplane `z.1 = p.1` agree near
`p`. -/
private lemma eventuallyEq_of_fst_ne {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : ∀ᶠ z in 𝓝 p, ContinuousAt f z) (hg : ∀ᶠ z in 𝓝 p, ContinuousAt g z)
    (h : ∀ᶠ z in 𝓝 p, z.1 ≠ p.1 → f z = g z) : f =ᶠ[𝓝 p] g := by
  filter_upwards [h.eventually_nhds, hf, hg] with z hz hfz hgz
  have ht : Tendsto (fun x : ℂ ↦ (x, z.2)) (𝓝[≠] z.1) (𝓝 z) :=
    ((Continuous.prodMk_left z.2).tendsto z.1).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ x in 𝓝[≠] z.1, x ≠ p.1 := by
    by_cases hz1 : z.1 = p.1
    · rw [hz1]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz1)
  have heq : (fun x ↦ f (x, z.2)) =ᶠ[𝓝[≠] z.1] fun x ↦ g (x, z.2) := by
    filter_upwards [ht.eventually hz, hne] with x hx hx1
    exact hx hx1
  exact tendsto_nhds_unique (hfz.tendsto.comp ht) ((hgz.tendsto.comp ht).congr' heq.symm)

private lemma analyticAt_polynomial_part {N : ℕ} {α : Fin N → ℂ → ℂ} {p : ℂ × ℂ}
    (hα : ∀ i, AnalyticAt ℂ (α i) p.1) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (polyAt α z.1).eval (z.2 - p.2)) p := by
  have : (fun z : ℂ × ℂ ↦ (polyAt α z.1).eval (z.2 - p.2)) =
      fun z ↦ ∑ i : Fin N, α i z.1 * (z.2 - p.2) ^ (i : ℕ) := by
    funext z
    simp [polyAt, eval_finsetSum]
  rw [this]
  refine Finset.univ.analyticAt_fun_sum fun i _ ↦ ?_
  exact ((hα i).comp_of_eq analyticAt_fst rfl).fun_mul
    ((analyticAt_snd.fun_sub analyticAt_const).fun_pow _)

/-- The common zeros are isolated: off the line `z.1 = p.1` the polynomials are coprime, and on
this line one of the two polynomials is not zero. -/
private lemma eventually_ne_or_ne {N : ℕ} {α β : Fin N → ℂ → ℂ} {p : ℂ × ℂ}
    (hco : ∀ᶠ x in 𝓝[≠] p.1, IsCoprime (polyAt α x) (polyAt β x))
    (h0 : polyAt α p.1 ≠ 0 ∨ polyAt β p.1 ≠ 0) :
    ∀ᶠ z in 𝓝[≠] p, (polyAt α z.1).eval (z.2 - p.2) ≠ 0 ∨
      (polyAt β z.1).eval (z.2 - p.2) ≠ 0 := by
  have hroot : ∀ S : ℂ[X], S ≠ 0 → ∀ᶠ w in 𝓝 p.2, w ≠ p.2 → S.eval (w - p.2) ≠ 0 := by
    intro S hS
    have hfin : {w : ℂ | S.eval (w - p.2) = 0}.Finite :=
      (finite_setOfPred_isRoot hS).preimage sub_left_injective.injOn
    have : ∀ᶠ w in 𝓝 p.2, w ∉ {w : ℂ | S.eval (w - p.2) = 0} \ {p.2} :=
      (hfin.sdiff (t := {p.2})).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [this] with w hw hne h
    exact hw ⟨h, hne⟩
  have h2 : ∀ᶠ z : ℂ × ℂ in 𝓝 p, z.2 ≠ p.2 → (polyAt α p.1).eval (z.2 - p.2) ≠ 0 ∨
      (polyAt β p.1).eval (z.2 - p.2) ≠ 0 := by
    refine continuous_snd.continuousAt.eventually
      (p := fun w ↦ w ≠ p.2 → (polyAt α p.1).eval (w - p.2) ≠ 0 ∨
        (polyAt β p.1).eval (w - p.2) ≠ 0) ?_
    rcases h0 with h | h
    · filter_upwards [hroot _ h] with w hw hne using .inl (hw hne)
    · filter_upwards [hroot _ h] with w hw hne using .inr (hw hne)
  have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 p, z.1 ≠ p.1 → IsCoprime (polyAt α z.1) (polyAt β z.1) :=
    continuous_fst.continuousAt.eventually
      (p := fun x ↦ x ≠ p.1 → IsCoprime (polyAt α x) (polyAt β x))
      (eventually_nhdsWithin_iff.1 hco)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2] with z hz1 hz2 hzp
  by_cases hx : z.1 = p.1
  · rw [hx]
    exact hz2 fun h ↦ hzp (Prod.ext hx h)
  · obtain ⟨a, b, hab⟩ := hz1 hx
    by_contra! hcon
    have := congrArg (eval (z.2 - p.2)) hab
    simp [hcon.1, hcon.2] at this

/-- The local factorization in good coordinates. -/
private lemma exists_local_pair_of_order {F h : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : AnalyticAt ℂ F p)
    (hh : AnalyticAt ℂ h p) (hF0 : analyticOrderAt (fun w ↦ F (p.1, w)) p.2 ≠ ⊤)
    (hh0 : analyticOrderAt (fun w ↦ h (p.1, w)) p.2 ≠ ⊤) :
    ∃ A B : ℂ × ℂ → ℂ, AnalyticAt ℂ A p ∧ AnalyticAt ℂ B p ∧
      (∀ᶠ z in 𝓝 p, F z * B z = h z * A z) ∧ ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0 := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 hF0
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 hh0
  obtain ⟨c, u, hc, -, hu, hu0, hFu⟩ := hF.exists_weierstrassPreparation hd.symm
  obtain ⟨c', v, hc', -, hv, hv0, hhv⟩ := hh.exists_weierstrassPreparation he.symm
  obtain ⟨N, α, β, hα, hβ, hPQ, hco, h0⟩ := exists_coprime_polynomials hc hc'
  set a : ℂ × ℂ → ℂ := fun z ↦ (polyAt α z.1).eval (z.2 - p.2)
  set b : ℂ × ℂ → ℂ := fun z ↦ (polyAt β z.1).eval (z.2 - p.2)
  have hA : AnalyticAt ℂ (fun z ↦ u z * a z) p := hu.mul (analyticAt_polynomial_part hα)
  have hB : AnalyticAt ℂ (fun z ↦ v z * b z) p := hv.mul (analyticAt_polynomial_part hβ)
  refine ⟨_, _, hA, hB, ?_, ?_⟩
  · refine eventuallyEq_of_fst_ne (p := p)
      ((hF.fun_mul hB).eventually_analyticAt.mono fun z hz ↦ hz.continuousAt)
      ((hh.fun_mul hA).eventually_analyticAt.mono fun z hz ↦ hz.continuousAt) ?_
    have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 p, z.1 ≠ p.1 →
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z.1) * polyAt β z.1 =
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ c' i z.1) * polyAt α z.1 :=
      continuous_fst.continuousAt.eventually (p := fun x ↦ x ≠ p.1 →
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) * polyAt β x =
        TauCeti.Polynomial.monicOfCoeff (fun i ↦ c' i x) * polyAt α x)
        (eventually_nhdsWithin_iff.1 hPQ)
    filter_upwards [hFu, hhv, h1] with z hzF hzh hz hne
    have := congrArg (eval (z.2 - p.2)) (hz hne)
    simp only [eval_mul] at this
    rw [hzF, hzh]
    simp only [a, b]
    linear_combination u z * v z * this
  · filter_upwards [eventually_ne_or_ne hco h0,
      nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hu0),
      nhdsWithin_le_nhds (hv.continuousAt.eventually_ne hv0)] with z hz huz hvz
    exact hz.imp (mul_ne_zero huz) (mul_ne_zero hvz)

/-- **Local factorization without common factors** at a point `p`, for functions analytic at `p`
which do not vanish identically near `p`. -/
private lemma exists_local_pair {F h : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : AnalyticAt ℂ F p)
    (hh : AnalyticAt ℂ h p) (hF0 : ¬ F =ᶠ[𝓝 p] 0) (hh0 : ¬ h =ᶠ[𝓝 p] 0) :
    ∃ A B : ℂ × ℂ → ℂ, AnalyticAt ℂ A p ∧ AnalyticAt ℂ B p ∧
      (∀ᶠ z in 𝓝 p, F z * B z = h z * A z) ∧ ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0 := by
  obtain ⟨L, hL⟩ := TauCeti.exists_continuousLinearEquiv_forall_analyticOrderAt_ne_top
    (𝕜 := ℂ) (E := ℂ) (f := ![F, h]) (p := p)
    (Fin.forall_fin_two.2 ⟨hF, hh⟩) (Fin.forall_fin_two.2 ⟨hF0, hh0⟩)
  set q := L.symm p with hq
  have hLq : L q = p := L.apply_symm_apply p
  have hcomp : ∀ {f : ℂ × ℂ → ℂ}, AnalyticAt ℂ f p → AnalyticAt ℂ (fun z ↦ f (L z)) q :=
    fun hf ↦ hf.comp_of_eq (L.analyticAt _) hLq
  obtain ⟨A, B, hA, hB, heq, hne⟩ :=
    exists_local_pair_of_order (hcomp hF) (hcomp hh) (hL 0) (hL 1)
  have hback : Tendsto L.symm (𝓝 p) (𝓝 q) := L.symm.continuous.tendsto p
  have hA' : AnalyticAt ℂ (fun z ↦ A (L.symm z)) p := hA.comp_of_eq (L.symm.analyticAt _) hq.symm
  have hB' : AnalyticAt ℂ (fun z ↦ B (L.symm z)) p := hB.comp_of_eq (L.symm.analyticAt _) hq.symm
  refine ⟨_, _, hA', hB', ?_, ?_⟩
  · filter_upwards [hback.eventually heq] with z hz
    simpa using hz
  · have hback' : Tendsto L.symm (𝓝[≠] p) (𝓝[≠] q) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hback.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun h ↦ hz (L.symm.injective h)
    exact hback'.eventually hne

/-- A holomorphic function of the bidisc, not identically zero, does not vanish identically near
any point. -/
theorem frequently_ne_zero {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) :
    ∃ᶠ z in 𝓝 p, h z ≠ 0 := by
  intro hcon
  obtain ⟨z, hz, hz0⟩ := hh0
  have han := COC.analyticOnNhd_of_differentiableOn isOpen_ball hh
  exact hz0 (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ × ℂ) 1).isPreconnected hp (hcon.mono fun _ ↦ not_not.1) hz)

/-- **Local factorization without common factors** in a neighbourhood of a point of the bidisc. -/
theorem exists_local_coprime {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hF0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0)
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) :
    ∃ (U : Set (ℂ × ℂ)) (A B : ℂ × ℂ → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ ball 0 1 ∧
      DifferentiableOn ℂ A U ∧ DifferentiableOn ℂ B U ∧ (∀ z ∈ U, F z * B z = h z * A z) ∧
      ∀ z ∈ U, z ≠ p → A z ≠ 0 ∨ B z ≠ 0 := by
  have han : ∀ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → AnalyticAt ℂ f p := fun f hf ↦
    COC.analyticOnNhd_of_differentiableOn isOpen_ball hf p hp
  have hnz : ∀ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) → ¬ f =ᶠ[𝓝 p] 0 := fun f hf hf0 h ↦
    frequently_ne_zero hf hf0 hp (h.mono fun _ hz ↦ not_not.2 hz)
  obtain ⟨A, B, hA, hB, heq, hne⟩ :=
    exists_local_pair (han F hF) (han h hh) (hnz F hF hF0) (hnz h hh hh0)
  have hall := (heq.and ((eventually_nhdsWithin_iff.1 hne).and
    ((hA.eventually_analyticAt.and hB.eventually_analyticAt).and (isOpen_ball.mem_nhds hp))))
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hall
  exact ⟨U, A, B, hUo, hpU, fun z hz ↦ (hU z hz).2.2.2,
    fun z hz ↦ (hU z hz).2.2.1.1.differentiableAt.differentiableWithinAt,
    fun z hz ↦ (hU z hz).2.2.1.2.differentiableAt.differentiableWithinAt,
    fun z hz ↦ (hU z hz).1, fun z hz h ↦ (hU z hz).2.1 h⟩

end Tesi.Alexander
