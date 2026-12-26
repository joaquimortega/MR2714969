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
public import TesiOrtegaCerda.Chapter0.SquarefreePart

/-!
# The reduced equation of a hypersurface

If `f` is holomorphic near `p` and does not vanish identically near `p`, then near `p` there is a
holomorphic `P` with the same zeros as `f` which divides every holomorphic function vanishing on
these zeros (`exists_reduced_equation`).

After a linear change of variables and the Weierstrass preparation theorem, `f = W u` with `W` a
monic polynomial in the last variable, with coefficients in the ring of holomorphic functions on a
ball. `P` is the square-free part of `W` (`Chapter0/SquarefreePart.lean`).
-/

open Set Metric Filter Polynomial
open scoped Topology nonZeroDivisors

public section

namespace Tesi.Cousin

section Ball

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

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
  obtain ⟨r, hr, e, n, s, δ, hs, -, hδ, hS⟩ := exists_reduced_coeff hc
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
