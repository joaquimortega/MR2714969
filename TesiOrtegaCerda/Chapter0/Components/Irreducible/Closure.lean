/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Sheets

/-!
# The equation of the closure of a component

In a local model, the product of the `w - a` over the roots `a` whose point lies in a given
connected component `C` of the regular part extends to a holomorphic function on the whole box,
whose zeros are the closure of `C`.
-/

open Set Metric Filter Polynomial
open scoped Topology

@[expose] public section

namespace Tesi.Cousin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace LocalModel

variable {X : Set E} {p : E} {N : Set E} (L : LocalModel X p N)

open Classical in
/-- The product of the `w - a` over the roots `a` above `x` whose point is in `C`. -/
noncomputable def compProd (C : Set E) (z : (Fin L.n → ℂ) × ℂ) : ℂ :=
  (((L.P z.1).roots.filter fun a ↦ L.chart (z.1, a) ∈ C).map fun a ↦ z.2 - a).prod

open Classical in
/-- Near a point of the good set, `compProd` is a product over a fixed set of sheets. -/
lemma compProd_eventually {x₁ : Fin L.n → ℂ} (hx₁ : x₁ ∈ L.good) (z : E) :
    ∃ (α : Fin L.e → (Fin L.n → ℂ) → ℂ) (J : Finset (Fin L.e)), ∀ᶠ x in 𝓝 x₁,
      x ∈ L.good ∧ (∀ j, AnalyticAt ℂ (α j) x) ∧
      (L.P x).roots = Finset.univ.val.map (fun j ↦ α j x) ∧
      (∀ j, L.chart (x, α j x) ∈ connectedComponentIn (regularPart X) z ↔ j ∈ J) ∧
      ∀ w, L.compProd (connectedComponentIn (regularPart X) z) (x, w) =
        ∏ j ∈ J, (w - α j x) := by
  obtain ⟨α, h⟩ := L.exists_sheets hx₁
  refine ⟨α, Finset.univ.filter fun j ↦
    L.chart (x₁, α j x₁) ∈ connectedComponentIn (regularPart X) z, ?_⟩
  filter_upwards [h] with x ⟨hx, hxa, hxr, hxc⟩
  refine ⟨hx, hxa, hxr, fun j ↦ by simp [hxc j z], fun w ↦ ?_⟩
  rw [compProd, hxr, Multiset.filter_map, Multiset.map_map]
  simp only [Function.comp_def, hxc]
  rfl

lemma analyticAt_compProd (z : E) {q : (Fin L.n → ℂ) × ℂ} (hq : q.1 ∈ L.good) :
    AnalyticAt ℂ (L.compProd (connectedComponentIn (regularPart X) z)) q := by
  obtain ⟨α, J, h⟩ := L.compProd_eventually hq z
  have h1 : AnalyticAt ℂ (fun t : (Fin L.n → ℂ) × ℂ ↦ ∏ j ∈ J, (t.2 - α j t.1)) q := by
    refine J.analyticAt_fun_prod fun j _ ↦ analyticAt_snd.fun_sub ?_
    exact (h.self_of_nhds.2.1 j).comp_of_eq analyticAt_fst rfl
  refine h1.congr ?_
  have : ∀ᶠ t : (Fin L.n → ℂ) × ℂ in 𝓝 q, _ := continuousAt_fst.eventually h
  filter_upwards [this] with t ht using (ht.2.2.2.2 t.2).symm

lemma norm_compProd_le {C : Set E} {x : Fin L.n → ℂ} (hx : x ∈ ball 0 L.r) (w : ℂ) :
    ‖L.compProd C (x, w)‖ ≤ (max (‖w‖ + L.ρ) 1) ^ L.e := by
  classical
  have key : ∀ m : Multiset ℂ, (∀ a ∈ m, ‖w - a‖ ≤ max (‖w‖ + L.ρ) 1) →
      ‖(m.map fun a ↦ w - a).prod‖ ≤ max (‖w‖ + L.ρ) 1 ^ m.card := fun m ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
      exact mul_le_mul (h a (Multiset.mem_cons_self _ _))
        (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _)
        (zero_le_one.trans (le_max_right _ _))
  refine (key _ fun a ha ↦ ?_).trans (pow_le_pow_right₀ (le_max_right _ _)
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans (L.card_roots_P x).le))
  have h := mem_ball_zero_iff.1 (L.norm_lt_of_root hx
    (L.mem_roots_P.1 (Multiset.mem_of_mem_filter ha)))
  exact ((norm_sub_le _ _).trans (by simpa using h.le)).trans (le_max_left _ _)

/-- `compProd` extends to a holomorphic function on the box, which is not identically zero near
any point. -/
lemma exists_extension (z : E) :
    ∃ Q : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 L.r ×ˢ univ) ∧
      (∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good →
        Q q = L.compProd (connectedComponentIn (regularPart X) z) q) ∧
      ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ ball 0 L.r → ∃ᶠ t in 𝓝 q, L.δ t.1 ≠ 0 ∧ Q t ≠ 0 := by
  classical
  set C := connectedComponentIn (regularPart X) z
  set U : Set ((Fin L.n → ℂ) × ℂ) := ball 0 L.r ×ˢ univ
  have hU : IsOpen U := isOpen_ball.prod isOpen_univ
  have hZ : ∀ q, q ∈ U \ {t : (Fin L.n → ℂ) × ℂ | ∀ _ : Unit, L.δ t.1 = 0} ↔ q.1 ∈ L.good :=
    fun q ↦ by simp [U, good]
  obtain ⟨Q, hQ, hQe⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero
    (ι := Unit) (g := fun _ t ↦ L.δ t.1) (U := U) (f := L.compProd C) hU
    (fun _ t ht ↦ show AnalyticAt ℂ (fun s : (Fin L.n → ℂ) × ℂ ↦ L.δ s.1) t from
      AnalyticAt.comp (f := Prod.fst) (L.analytic_δ t.1 ht.1) analyticAt_fst)
    (fun q hq ↦ (L.analyticAt_compProd z ((hZ q).1 hq)).differentiableAt.differentiableWithinAt)
    (fun q hq ↦ by
      refine ⟨U ∩ {t | ‖t.2‖ < ‖q.2‖ + 1}, inter_mem (hU.mem_nhds hq)
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
          (lt_add_one _)), (max (‖q.2‖ + 1 + L.ρ) 1) ^ L.e, ?_⟩
      rintro _ ⟨t, ⟨⟨htU, ht⟩, -⟩, rfl⟩
      refine (L.norm_compProd_le htU.1 t.2).trans (pow_le_pow_left₀
        (zero_le_one.trans (le_max_right _ _)) (max_le_max ?_ le_rfl) _)
      exact add_le_add ht.le le_rfl)
  have hQg : ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good → Q q = L.compProd C q := fun q hq ↦
    hQe ((hZ q).2 hq)
  refine ⟨Q, hQ, hQg, fun q hq ↦ Metric.nhds_basis_ball.frequently_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨x, hxδ, hxd, hxb⟩ := ((L.frequently_δ q.1 hq).and_eventually
    ((isOpen_ball.eventually_mem (mem_ball_self hε)).and
      (isOpen_ball.eventually_mem hq))).exists
  obtain ⟨w, hw, hw0⟩ := ((infinite_of_mem_nhds q.2 (ball_mem_nhds q.2 hε)).sdiff
    (finite_setOfPred_isRoot (L.monic_P x).ne_zero)).nonempty
  refine ⟨(x, w), ?_, hxδ, ?_⟩
  · rw [mem_ball, Prod.dist_eq]
    exact max_lt hxd hw
  rw [hQg (x, w) ⟨hxb, hxδ⟩, compProd]
  refine Multiset.prod_ne_zero fun h ↦ ?_
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
  refine hw0 ?_
  have h1 := L.mem_roots_P.1 (Multiset.mem_of_mem_filter ha)
  change w - a = 0 at h0
  change (L.P x).eval w = 0
  rwa [sub_eq_zero.1 h0]

/-- A zero of the extension in the box lies in the closure of the component. -/
private lemma mem_closure_of_eq_zero {C : Set E} {Q : (Fin L.n → ℂ) × ℂ → ℂ}
    (hQg : ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good → Q q = L.compProd C q)
    {q : (Fin L.n → ℂ) × ℂ} (hq : q.1 ∈ ball 0 L.r) (hQc : ContinuousAt Q q) (h0 : Q q = 0) :
    L.chart q ∈ closure C := by
  classical
  by_contra hc
  have h1 : ∀ᶠ t in 𝓝 q, L.chart t ∉ C := by
    have := L.continuous_chart.continuousAt.eventually
      (isClosed_closure.isOpen_compl.eventually_mem hc)
    exact this.mono fun t ht h ↦ ht (subset_closure h)
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hpos : 0 < min (ε / 2) 1 ^ L.e := pow_pos (lt_min (half_pos hε) one_pos) _
  have h2 : ∀ᶠ t in 𝓝 q, ‖Q t‖ < min (ε / 2) 1 ^ L.e :=
    (show Tendsto (fun t ↦ ‖Q t‖) (𝓝 q) (𝓝 0) by
      simpa [h0] using hQc.tendsto.norm).eventually_lt_const hpos
  have hfr : ∃ᶠ t : (Fin L.n → ℂ) × ℂ in 𝓝 q, L.δ t.1 ≠ 0 := by
    refine Metric.nhds_basis_ball.frequently_iff.2 fun η hη ↦ ?_
    obtain ⟨x, hxδ, hxd⟩ := ((L.frequently_δ q.1 hq).and_eventually
      (isOpen_ball.eventually_mem (mem_ball_self hη))).exists
    exact ⟨(x, q.2), by rw [mem_ball, Prod.dist_eq]; exact max_lt hxd (by simpa using hη), hxδ⟩
  obtain ⟨t, htδ, htQ, htb, htd⟩ := (hfr.and_eventually (h2.and
    (((continuous_fst.tendsto q).eventually (isOpen_ball.eventually_mem hq)).and
      (isOpen_ball.eventually_mem (mem_ball_self (half_pos hε)))))).exists
  refine htQ.not_ge ?_
  rw [hQg t ⟨htb, htδ⟩, compProd]
  refine le_norm_prod_sub (half_pos hε)
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans (L.card_roots_P _).le) fun a ha ↦ ?_
  by_contra! hlt
  refine hεC (t.1, a) ?_ (Multiset.mem_filter.1 ha).2
  rw [mem_ball, Prod.dist_eq] at htd ⊢
  refine max_lt ((le_max_left _ _).trans_lt (htd.trans (half_lt_self hε))) ?_
  have h3 : dist t.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt htd
  have h4 : dist a t.2 < ε / 2 := by rwa [dist_comm, dist_eq_norm]
  exact (dist_triangle _ t.2 _).trans_lt (by linarith)

/-- A point of the closure of the component in the box is a zero of the extension. -/
private lemma eq_zero_of_mem_closure [FiniteDimensional ℂ E] {z : E} {Q : (Fin L.n → ℂ) × ℂ → ℂ}
    (hQg : ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good →
      Q q = L.compProd (connectedComponentIn (regularPart X) z) q)
    {q : (Fin L.n → ℂ) × ℂ} (hq : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) (hQc : ContinuousAt Q q)
    (h : L.chart q ∈ closure (connectedComponentIn (regularPart X) z)) : Q q = 0 := by
  classical
  set C := connectedComponentIn (regularPart X) z
  have key : ∃ᶠ t in 𝓝 q, Q t = 0 := by
    rw [frequently_iff]
    intro O hO
    obtain ⟨O', hO'O, hO'o, hqO'⟩ := _root_.mem_nhds_iff.1
      (inter_mem hO ((isOpen_ball.prod isOpen_ball).mem_nhds hq))
    have himg : IsOpen (L.coord ⁻¹' O') := hO'o.preimage L.continuous_coord
    obtain ⟨c, hcO, hcC⟩ := mem_closure_iff.1 h _ himg
      (by rwa [mem_preimage, L.coord_chart])
    obtain ⟨V, hVo, hcV, hVC⟩ := exists_inter_subset_connectedComponentIn hcC
    have hcX : c ∈ X := (connectedComponentIn_subset _ _ hcC).1
    set t₀ := L.coord c
    have ht₀ : t₀ ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ := (hO'O hcO).2
    have hP0 : (L.P t₀.1).eval t₀.2 = 0 :=
      (L.mem_iff _ ht₀.1 _ ht₀.2).1 (by change L.chart t₀ ∈ X; rwa [L.chart_coord])
    have hopen : IsOpen (O' ∩ L.chart ⁻¹' V) := hO'o.inter (hVo.preimage L.continuous_chart)
    obtain ⟨t, ⟨htO, htV⟩, htg, htP⟩ := mem_closure_iff.1 (L.mem_closure_good ht₀.1 hP0) _ hopen
      ⟨hcO, by rwa [mem_preimage, L.chart_coord]⟩
    refine ⟨t, (hO'O htO).1, ?_⟩
    have htC : L.chart t ∈ C := hVC ⟨L.chart_mem_of_root htg.1 htP, htV⟩
    rw [hQg t htg, compProd]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨t.2, ?_, sub_self _⟩)
    exact Multiset.mem_filter.2 ⟨L.mem_roots_P.2 htP, htC⟩
  by_contra hne
  exact key (hQc.eventually_ne hne)

/-- **The equation of the closure of a component** in the box of a local model. -/
theorem exists_equation [FiniteDimensional ℂ E] (z : E) :
    ∃ Q : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 L.r ×ˢ univ) ∧
      (∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good →
        Q q = L.compProd (connectedComponentIn (regularPart X) z) q) ∧
      (∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ ball 0 L.r → ∃ᶠ t in 𝓝 q, L.δ t.1 ≠ 0 ∧ Q t ≠ 0) ∧
      ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ,
        (Q q = 0 ↔ L.chart q ∈ closure (connectedComponentIn (regularPart X) z)) := by
  obtain ⟨Q, hQ, hQg, hne⟩ := L.exists_extension z
  refine ⟨Q, hQ, hQg, hne, fun q hq ↦ ?_⟩
  have hQc := (hQ q ⟨hq.1, mem_univ _⟩).continuousAt
  exact ⟨L.mem_closure_of_eq_zero hQg hq.1 hQc, L.eq_zero_of_mem_closure hQg hq hQc⟩

end LocalModel

end Tesi.Cousin
