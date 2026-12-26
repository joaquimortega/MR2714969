/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.LocalModel
public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Regular
public import TauCeti.Analysis.Complex.RiemannExtension

/-!
# The sheets of a local model

Over the points where `δ` does not vanish the hypersurface is, locally, a union of
disjoint holomorphic graphs of regular points; these points are dense in the hypersurface; and a
locally constant function there is constant.
-/

open Set Metric Filter Polynomial
open scoped Topology

@[expose] public section

namespace Tesi.Cousin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace LocalModel

variable {X : Set E} {p : E} {N : Set E} (L : LocalModel X p N)

/-- The Weierstrass polynomial at `x`. -/
noncomputable def P (x : Fin L.n → ℂ) : ℂ[X] := TauCeti.Polynomial.monicOfCoeff fun i ↦ L.s i x

/-- The coordinates. -/
noncomputable def chart (z : (Fin L.n → ℂ) × ℂ) : E := p + L.M z

/-- The inverse of the coordinates. -/
noncomputable def coord (y : E) : (Fin L.n → ℂ) × ℂ := L.M.symm (y - p)

/-- The set of the `x` where the roots are simple. -/
def good : Set (Fin L.n → ℂ) := {x | x ∈ ball 0 L.r ∧ L.δ x ≠ 0}

lemma chart_coord (y : E) : L.chart (L.coord y) = y := by simp [chart, coord]

lemma coord_chart (z : (Fin L.n → ℂ) × ℂ) : L.coord (L.chart z) = z := by simp [chart, coord]

lemma continuous_chart : Continuous L.chart := by unfold chart; fun_prop

lemma continuous_coord : Continuous L.coord := by unfold coord; fun_prop

lemma analyticAt_coord (y : E) : AnalyticAt ℂ L.coord y :=
  (L.M.symm.analyticAt _).comp (analyticAt_id.fun_sub analyticAt_const)

lemma monic_P (x : Fin L.n → ℂ) : (L.P x).Monic := TauCeti.Polynomial.monic_monicOfCoeff _

lemma natDegree_P (x : Fin L.n → ℂ) : (L.P x).natDegree = L.e :=
  TauCeti.Polynomial.natDegree_monicOfCoeff _

lemma card_roots_P (x : Fin L.n → ℂ) : (L.P x).roots.card = L.e := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_P]

lemma mem_roots_P {x : Fin L.n → ℂ} {a : ℂ} : a ∈ (L.P x).roots ↔ (L.P x).eval a = 0 := by
  rw [mem_roots (L.monic_P x).ne_zero, IsRoot.def]

lemma norm_lt_of_root {x : Fin L.n → ℂ} (hx : x ∈ ball 0 L.r) {a : ℂ}
    (ha : (L.P x).eval a = 0) : a ∈ ball (0 : ℂ) L.ρ :=
  mem_ball_zero_iff.2 ((L.norm_root x hx a ha).trans (half_lt_self L.ρ_pos))

lemma chart_mem_of_root {x : Fin L.n → ℂ} (hx : x ∈ ball 0 L.r) {a : ℂ}
    (ha : (L.P x).eval a = 0) : L.chart (x, a) ∈ X :=
  (L.mem_iff x hx a (L.norm_lt_of_root hx ha)).2 ha

lemma isOpen_good : IsOpen L.good :=
  L.analytic_δ.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton

/-- The equation in the coordinates of `E`. -/
lemma analyticAt_eval_P {x : Fin L.n → ℂ} (hx : x ∈ ball 0 L.r) (a : ℂ) :
    AnalyticAt ℂ (fun z : (Fin L.n → ℂ) × ℂ ↦ (L.P z.1).eval z.2) (x, a) := by
  simp only [P, TauCeti.Polynomial.eval_monicOfCoeff]
  refine (analyticAt_snd.fun_pow _).fun_add (Finset.univ.analyticAt_fun_sum fun i _ ↦ ?_)
  exact ((L.analytic_s i x hx).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)

lemma deriv_eval_ne_zero {x : Fin L.n → ℂ} (hx : x ∈ L.good) {a : ℂ} (ha : (L.P x).eval a = 0) :
    (L.P x).derivative.eval a ≠ 0 := by
  intro h
  have h1 : 1 < (L.P x).rootMultiplicity a :=
    (one_lt_rootMultiplicity_iff_isRoot (L.monic_P x).ne_zero).2 ⟨ha, h⟩
  have h2 := Multiset.nodup_iff_count_le_one.1 (L.nodup x hx.1 hx.2) a
  rw [count_roots] at h2
  exact absurd (h1.trans_le h2) (lt_irrefl 1)

/-- The points over simple roots are regular. -/
lemma chart_mem_regularPart {x : Fin L.n → ℂ} (hx : x ∈ L.good) {a : ℂ}
    (ha : (L.P x).eval a = 0) : L.chart (x, a) ∈ regularPart X := by
  set g : E → ℂ := fun y ↦ (L.P (L.coord y).1).eval (L.coord y).2
  have hg : AnalyticAt ℂ g (L.chart (x, a)) :=
    (L.analyticAt_eval_P hx.1 a).comp_of_eq (L.analyticAt_coord _) (L.coord_chart _)
  refine ⟨L.chart_mem_of_root hx.1 ha, g, hg, fun h0 ↦ ?_, ?_⟩
  · have hline : HasDerivAt (fun t ↦ L.chart (x, t)) (L.M (0, 1)) a := by
      have h1 : HasDerivAt (fun t : ℂ ↦ ((x, t) : (Fin L.n → ℂ) × ℂ)) (0, 1) a :=
        (hasDerivAt_const a x).prodMk (hasDerivAt_id a)
      exact ((L.M.hasFDerivAt).comp_hasDerivAt a h1).const_add p
    have h2 := (hg.differentiableAt.hasFDerivAt).comp_hasDerivAt a hline
    have h3 : (g ∘ fun t ↦ L.chart (x, t)) = fun t ↦ (L.P x).eval t :=
      funext fun t ↦ by simp [g, L.coord_chart]
    rw [h0, h3, zero_apply] at h2
    exact L.deriv_eval_ne_zero hx ha (((L.P x).hasDerivAt a).unique h2)
  · have hbox : ∀ᶠ y in 𝓝 (L.chart (x, a)), L.coord y ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ := by
      refine (L.continuous_coord.tendsto _).eventually ?_
      rw [L.coord_chart]
      exact (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hx.1, L.norm_lt_of_root hx.1 ha⟩
    filter_upwards [hbox] with y hy
    have := L.mem_iff _ hy.1 _ hy.2
    change L.chart (L.coord y) ∈ X ↔ _ at this
    rwa [L.chart_coord] at this

/-- A bounded locally constant function on the good set is constant. -/
lemma eq_of_locally_const {χ : (Fin L.n → ℂ) → ℂ} {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    (hχ : ∀ x ∈ L.good, ∀ᶠ y in 𝓝 x, χ y = χ x) {x y : Fin L.n → ℂ} (hx : x ∈ L.good)
    (hy : y ∈ L.good) : χ x = χ y := by
  have hZ : ball 0 L.r \ {z | ∀ _ : Unit, L.δ z = 0} = L.good := by
    ext z; simp [good]
  obtain ⟨G, hG, hGχ⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero
    (ι := Unit) (g := fun _ ↦ L.δ) (U := ball 0 L.r) (f := χ) isOpen_ball
    (fun _ ↦ L.analytic_δ)
    (hZ ▸ fun z hz ↦ ((differentiableAt_const (χ z)).congr_of_eventuallyEq
      (hχ z hz)).differentiableWithinAt)
    (fun _ _ ↦ ⟨univ, univ_mem, C, by rintro _ ⟨z, -, rfl⟩; exact hC z⟩)
  rw [hZ] at hGχ
  have hd0 : ∀ z ∈ L.good, fderiv ℂ G z = 0 := fun z hz ↦ by
    have : G =ᶠ[𝓝 z] fun _ ↦ χ z := by
      filter_upwards [L.isOpen_good.mem_nhds hz, hχ z hz] with t ht ht'
      rw [hGχ ht, ht']
    rw [this.fderiv_eq, fderiv_const_apply]
  have hd : EqOn (fderiv ℂ G) 0 (ball 0 L.r) := fun z hz ↦ by
    by_contra hne
    have h1 := ((hG z hz).fderiv.continuousAt).eventually_ne hne
    obtain ⟨t, ⟨ht, htb⟩, htδ⟩ :=
      ((L.frequently_δ z hz).and_eventually (h1.and (isOpen_ball.mem_nhds hz))).exists.imp
        fun t ht ↦ (show (fderiv ℂ G t ≠ 0 ∧ t ∈ ball 0 L.r) ∧ L.δ t ≠ 0 from ⟨ht.2, ht.1⟩)
    exact ht (hd0 t ⟨htb, htδ⟩)
  rw [← hGχ hx, ← hGχ hy]
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun z hz ↦ (hG z hz).differentiableAt.differentiableWithinAt) hd hx.1 hy.1

/-- The roots near a point of the good set are holomorphic functions. -/
private lemma exists_roots {x₁ : Fin L.n → ℂ} (hx₁ : x₁ ∈ L.good) :
    ∃ α : Fin L.e → (Fin L.n → ℂ) → ℂ, ∀ᶠ x in 𝓝 x₁, x ∈ L.good ∧
      (∀ j, AnalyticAt ℂ (α j) x) ∧
      (L.P x).roots = Finset.univ.val.map fun j ↦ α j x := by
  classical
  have hcard : (L.P x₁).roots.toFinset.card = L.e := by
    rw [Multiset.toFinset_card_of_nodup (show (L.P x₁).roots.Nodup from L.nodup x₁ hx₁.1 hx₁.2),
      card_roots_P]
  set a : Fin L.e → ℂ := fun j ↦ ((L.P x₁).roots.toFinset.equivFinOfCardEq hcard).symm j
  have hainj : Function.Injective a := fun i j h ↦
    ((L.P x₁).roots.toFinset.equivFinOfCardEq hcard).symm.injective (Subtype.ext h)
  have ha : ∀ j, (L.P x₁).eval (a j) = 0 := fun j ↦
    L.mem_roots_P.1 (Multiset.mem_toFinset.1 (Subtype.property _))
  have key : ∀ j, ∃ α : (Fin L.n → ℂ) → ℂ, α x₁ = a j ∧ AnalyticAt ℂ α x₁ ∧
      ∀ᶠ x in 𝓝 x₁, (L.P x).eval (α x) = 0 := fun j ↦ by
    have hd : deriv (fun w ↦ (L.P x₁).eval w) (a j) ≠ 0 := by
      rw [Polynomial.deriv]
      exact L.deriv_eval_ne_zero hx₁ (ha j)
    obtain ⟨α, u, hα, hα0, -, -, heq⟩ := exists_eventuallyEq_sub_mul
      (G := fun z : (Fin L.n → ℂ) × ℂ ↦ (L.P z.1).eval z.2) (L.analyticAt_eval_P hx₁.1 (a j))
      (ha j) hd
    refine ⟨α, hα0, hα, ?_⟩
    have ht : Tendsto (fun x ↦ (x, α x)) (𝓝 x₁) (𝓝 (x₁, a j)) := by
      rw [← hα0]
      exact continuousAt_id.prodMk hα.continuousAt
    filter_upwards [ht.eventually heq] with x hx
    rw [hx, sub_self, zero_mul]
  choose α hα0 hα heq using key
  have hinj : ∀ᶠ x in 𝓝 x₁, ∀ i j, i ≠ j → α i x ≠ α j x := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    have := ((hα i).continuousAt.sub (hα j).continuousAt).eventually_ne
      (show α i x₁ - α j x₁ ≠ 0 by rw [hα0, hα0, sub_ne_zero]; exact hainj.ne hij)
    filter_upwards [this] with x hx _ using sub_ne_zero.1 hx
  refine ⟨α, ?_⟩
  filter_upwards [L.isOpen_good.mem_nhds hx₁, eventually_all.2 fun j ↦
    (hα j).eventually_analyticAt, eventually_all.2 heq, hinj] with x hx hxa hxr hxi
  refine ⟨hx, hxa, (Multiset.eq_of_le_of_card_le ?_ ?_).symm⟩
  · refine (Multiset.le_iff_subset (Finset.univ.nodup.map fun i j h ↦ ?_)).2 fun b hb ↦ ?_
    · by_contra hij
      exact hxi i j hij h
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
      exact L.mem_roots_P.2 (hxr j)
  · simp [card_roots_P]

/-- **The sheets**: near a point of the good set the roots are holomorphic functions, and the
connected component of the regular part which contains a point of a sheet does not change along
the sheet. -/
lemma exists_sheets {x₁ : Fin L.n → ℂ} (hx₁ : x₁ ∈ L.good) :
    ∃ α : Fin L.e → (Fin L.n → ℂ) → ℂ, ∀ᶠ x in 𝓝 x₁, x ∈ L.good ∧
      (∀ j, AnalyticAt ℂ (α j) x) ∧
      (L.P x).roots = Finset.univ.val.map (fun j ↦ α j x) ∧
      ∀ j z, L.chart (x, α j x) ∈ connectedComponentIn (regularPart X) z ↔
        L.chart (x₁, α j x₁) ∈ connectedComponentIn (regularPart X) z := by
  obtain ⟨α, h⟩ := L.exists_roots hx₁
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨α, ?_⟩
  filter_upwards [ball_mem_nhds x₁ hτ] with x hx
  obtain ⟨hxg, hxa, hxr⟩ := hball x hx
  refine ⟨hxg, hxa, hxr, fun j z ↦ ?_⟩
  set S := (fun x ↦ L.chart (x, α j x)) '' ball x₁ τ
  have hS : IsPreconnected S := by
    refine (convex_ball x₁ τ).isPreconnected.image _ fun y hy ↦ ?_
    exact (L.continuous_chart.continuousAt.comp
      (continuousAt_id.prodMk ((hball y hy).2.1 j).continuousAt)).continuousWithinAt
  have hSR : S ⊆ regularPart X := by
    rintro _ ⟨y, hy, rfl⟩
    refine L.chart_mem_regularPart (hball y hy).1 (L.mem_roots_P.1 ?_)
    rw [(hball y hy).2.2]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  have h1 : L.chart (x, α j x) ∈ S := ⟨x, hx, rfl⟩
  have h2 : L.chart (x₁, α j x₁) ∈ S := ⟨x₁, mem_ball_self hτ, rfl⟩
  have key : ∀ a ∈ S, ∀ b ∈ S, a ∈ connectedComponentIn (regularPart X) z →
      b ∈ connectedComponentIn (regularPart X) z := fun a ha b hb h ↦ by
    rw [connectedComponentIn_eq h]
    exact hS.subset_connectedComponentIn ha hSR hb
  exact ⟨key _ h1 _ h2, key _ h2 _ h1⟩

/-- A product of `w - a` over at most `e` numbers `a` away from `w` is bounded below. -/
lemma le_norm_prod_sub {m : Multiset ℂ} {w : ℂ} {ε : ℝ} (hε : 0 < ε) {e : ℕ} (hm : m.card ≤ e)
    (h : ∀ a ∈ m, ε ≤ ‖w - a‖) : min ε 1 ^ e ≤ ‖(m.map fun a ↦ w - a).prod‖ := by
  have h0 : 0 ≤ min ε 1 := le_min hε.le zero_le_one
  refine (pow_le_pow_of_le_one h0 (min_le_right _ _) hm).trans ?_
  clear hm
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul ((min_le_left _ _).trans (h a (Multiset.mem_cons_self _ _)))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)) (pow_nonneg h0 _) (norm_nonneg _)

/-- The points over the good set are dense in the zeros of `P`. -/
lemma mem_closure_good {x₀ : Fin L.n → ℂ} (hx₀ : x₀ ∈ ball 0 L.r) {a₀ : ℂ}
    (ha₀ : (L.P x₀).eval a₀ = 0) :
    (x₀, a₀) ∈ closure {z : (Fin L.n → ℂ) × ℂ | z.1 ∈ L.good ∧ (L.P z.1).eval z.2 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have h0 : Tendsto (fun x ↦ ‖(L.P x).eval a₀‖) (𝓝 x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun x ↦ (L.P x).eval a₀) x₀ :=
      (L.analyticAt_eval_P hx₀ a₀).continuousAt.comp_of_eq
        (continuousAt_id.prodMk continuousAt_const) rfl
    simpa [ha₀] using hc.tendsto.norm
  have hpos : 0 < min ε 1 ^ L.e := pow_pos (lt_min hε one_pos) _
  obtain ⟨x, hxδ, hx, hxb, hxd⟩ := ((L.frequently_δ x₀ hx₀).and_eventually
    ((h0.eventually_lt_const hpos).and ((isOpen_ball.eventually_mem (mem_ball_self hε)).and
      (isOpen_ball.eventually_mem hx₀)))).exists
  obtain ⟨a, ha, haε⟩ : ∃ a ∈ (L.P x).roots, ‖a₀ - a‖ < ε := by
    by_contra! hc
    refine (le_norm_prod_sub hε (L.card_roots_P x).le hc).not_gt (lt_of_eq_of_lt ?_ hx)
    rw [(IsAlgClosed.splits (L.P x)).eval_eq_prod_roots_of_monic (L.monic_P x)]
  refine ⟨(x, a), ⟨⟨hxd, hxδ⟩, L.mem_roots_P.1 ha⟩, ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (by rw [dist_comm]; exact hxb) (by rwa [dist_eq_norm])

end LocalModel

end Tesi.Cousin
