/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.LocalForm

/-!
# The equations of the components in a local model

In a local model at a point of the zero set of a Cousin datum, each function of the datum is a unit
times the product of the powers of the equations of the components, and these equations are units
times the given reduced equations.

## Implementation notes

CORRECTION: to compare the equation of a component in the local model with a given reduced
equation one needs that the former is reduced, and the bound of the quotient of `f i` by the
product of the equations comes from the maximum principle in `w`; Riemann's theorem alone does not
give it.
-/

open Set Metric Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type v} {Ω : Set E} {U : ι → Set E} {f : ι → E → ℂ}

section Point

variable {X : Set E}

/-- A regular point whose component has closure equal to a given irreducible component. -/
noncomputable def compPoint (Y : irreducibleComponents Ω X) : E := Y.property.choose

lemma compPoint_mem (Y : irreducibleComponents Ω X) : compPoint Y ∈ regularPart X :=
  Y.property.choose_spec.1

/-- The component is the closure of the component of its point. -/
lemma val_eq_compPoint (Y : irreducibleComponents Ω X) :
    Y.val = Ω ∩ closure (connectedComponentIn (regularPart X) (compPoint Y)) :=
  Y.property.choose_spec.2

/-- A regular point of `X` in a component `Y` belongs to the component of the regular part whose
closure is `Y`. -/
lemma component_compPoint [FiniteDimensional ℂ E]
    (Y : irreducibleComponents Ω X) {y : E} (hy : y ∈ regularPart X)
    (hyY : y ∈ Y.val) : connectedComponentIn (regularPart X) (compPoint Y) =
      connectedComponentIn (regularPart X) y :=
  component_eq_of_mem hy (val_eq_compPoint Y ▸ hyY)

/-- A regular point lies on one component only. -/
lemma eq_of_mem_regularPart [FiniteDimensional ℂ E] {Y Z : irreducibleComponents Ω X}
    {y : E}
    (hy : y ∈ regularPart X) (hyY : y ∈ Y.val) (hyZ : y ∈ Z.val) : Y = Z :=
  Subtype.ext <| by
    rw [val_eq_compPoint Y, val_eq_compPoint Z, component_compPoint Y hy hyY,
      component_compPoint Z hy hyZ]

/-- Near a point of `Ω` there are only the components through the point. -/
lemma eventually_mem_of_mem [FiniteDimensional ℂ E] (hX : IsAnalyticHypersurface Ω X)
    {p : E} (hp : p ∈ Ω) :
    ∀ᶠ w in 𝓝 p, ∀ Y : irreducibleComponents Ω X, w ∈ Y.val → p ∈ Y.val := by
  obtain ⟨V, hV, hfin⟩ := (irreducibleComponents_spec hX).2.1 p hp
  have h : ∀ᶠ w in 𝓝 p, ∀ Y ∈ {Y ∈ irreducibleComponents Ω X | (Y ∩ V).Nonempty},
      w ∈ Y → p ∈ Y := by
    refine (eventually_all_finite hfin).2 fun Y hY ↦ ?_
    by_cases hpY : p ∈ Y
    · exact Eventually.of_forall fun _ _ ↦ hpY
    obtain ⟨z, -, rfl⟩ := hY.1
    have hpc : p ∉ closure (connectedComponentIn (regularPart X) z) := fun h ↦ hpY ⟨hp, h⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpc] with w hw hwY
    exact absurd hwY.2 hw
  filter_upwards [h, hV] with w hw hwV Y hwY
  exact hw Y.val ⟨Y.property, w, hwY, hwV⟩ hwY

end Point

/-- The multiplicity of the datum on an irreducible component of its zero set. -/
@[expose] noncomputable def compMult (U : ι → Set E) (f : ι → E → ℂ)
    (Y : irreducibleComponents Ω (zeroSet U f)) : ℕ :=
  mult U f (compPoint Y)

/-- The multiplicity at a regular point of `Y`. -/
lemma mult_eq_compMult [FiniteDimensional ℂ E] (hf : IsCousinDatum Ω U f)
    (Y : irreducibleComponents Ω (zeroSet U f)) {y : E} (hy : y ∈ regularPart (zeroSet U f))
    (hyY : y ∈ Y.val) : mult U f y = compMult U f Y := by
  have h := component_compPoint Y hy hyY
  refine hf.mult_eq_of_mem (z := compPoint Y) ?_ (mem_connectedComponentIn (compPoint_mem Y))
  rw [h]
  exact mem_connectedComponentIn hy

section Model

variable {p : E} {N : Set E} (L : LocalModel (zeroSet U f) p N)

/-- The equations of the components in a local model. -/
structure Equations (Ω : Set E) where
  /-- The equation of a component. -/
  Q : irreducibleComponents Ω (zeroSet U f) → (Fin L.n → ℂ) × ℂ → ℂ
  analytic : ∀ Y, AnalyticOnNhd ℂ (Q Y) (ball 0 L.r ×ˢ univ)
  compProd : ∀ Y, ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good →
    Q Y q = L.compProd (connectedComponentIn (regularPart (zeroSet U f)) (compPoint Y)) q
  frequently : ∀ Y, ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ ball 0 L.r →
    ∃ᶠ t in 𝓝 q, L.δ t.1 ≠ 0 ∧ Q Y t ≠ 0
  zero_iff : ∀ Y, ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, (Q Y q = 0 ↔
    L.chart q ∈ closure (connectedComponentIn (regularPart (zeroSet U f)) (compPoint Y)))

/-- The equations of the components exist. -/
lemma nonempty_equations [FiniteDimensional ℂ E] : Nonempty (Equations L Ω) := by
  choose Q h1 h2 h3 h4 using fun Y : irreducibleComponents Ω (zeroSet U f) ↦
    L.exists_equation (compPoint Y)
  exact ⟨⟨Q, h1, h2, h3, h4⟩⟩

variable {L} (A : Equations L Ω)

/-- In the box, the zeros of the equation of `Y` are the points of `Y`. -/
private lemma Equations.eq_zero_iff (hN : N ⊆ Ω) (Y : irreducibleComponents Ω (zeroSet U f))
    {q : (Fin L.n → ℂ) × ℂ} (hq : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) :
    A.Q Y q = 0 ↔ L.chart q ∈ Y.val := by
  have hqΩ : L.chart q ∈ Ω := hN (L.box_subset (L.chart_mem_box hq))
  rw [A.zero_iff Y q hq, val_eq_compPoint Y]
  exact ⟨fun h ↦ ⟨hqΩ, h⟩, fun h ↦ h.2⟩

private lemma norm_lt_of_mem {q : (Fin L.n → ℂ) × ℂ}
    (hq : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) (h : L.chart q ∈ zeroSet U f) :
    ‖q.2‖ < L.ρ / 2 :=
  L.norm_root _ hq.1 _ ((L.mem_iff _ hq.1 _ hq.2).1 h)

/-- At a zero over the good set in `Y`, the equation of `Y` is a regular equation of `X`. -/
private lemma Equations.isRegularEquation [FiniteDimensional ℂ E]
    (hX : IsAnalyticHypersurface Ω (zeroSet U f))
    (hN : N ⊆ Ω) (Y : irreducibleComponents Ω (zeroSet U f)) {q : (Fin L.n → ℂ) × ℂ}
    (hqg : q.1 ∈ L.good) (hqρ : q.2 ∈ ball (0 : ℂ) L.ρ) (hqY : L.chart q ∈ Y.val)
    (hqR : L.chart q ∈ regularPart (zeroSet U f)) :
    IsRegularEquation (zeroSet U f) (L.chart q) fun y ↦ A.Q Y (L.coord y) := by
  refine L.isRegularEquation_equation hX hN (A.analytic Y) (A.compProd Y) (A.zero_iff Y)
    hqg hqρ ?_
  rw [component_compPoint Y hqR hqY]
  exact mem_connectedComponentIn hqR

/-- `f i` and the product of the equations of the components divide each other near the points
above the good set. -/
private lemma Equations.divides [FiniteDimensional ℂ E] (hf : IsCousinDatum Ω U f)
    (hN : N ⊆ Ω) {i : ι} (hNi : N ⊆ U i) (hNp : ∀ w ∈ N,
      ∀ Y : irreducibleComponents Ω (zeroSet U f), w ∈ Y.val → p ∈ Y.val)
    {s : Finset (irreducibleComponents Ω (zeroSet U f))} (hs : ∀ Y, p ∈ Y.val → Y ∈ s)
    {q : (Fin L.n → ℂ) × ℂ} (hqg : q.1 ∈ L.good) (hqρ : q.2 ∈ ball (0 : ℂ) L.ρ) :
    ∃ k : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticAt ℂ k q ∧ k q ≠ 0 ∧
      (fun t ↦ f i (L.chart t)) =ᶠ[𝓝 q] fun t ↦ k t * ∏ Y ∈ s, A.Q Y t ^ compMult U f Y := by
  classical
  have hX := hf.isAnalyticHypersurface
  have hqb : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ := ⟨hqg.1, hqρ⟩
  have hqN : L.chart q ∈ N := L.box_subset (L.chart_mem_box hqb)
  have hchart : AnalyticAt ℂ L.chart q := analyticAt_const.add (L.M.analyticAt _)
  have hfa : AnalyticAt ℂ (fun t ↦ f i (L.chart t)) q :=
    (hf.analyticAt (hNi hqN)).comp_of_eq hchart rfl
  have hQa : ∀ Y, AnalyticAt ℂ (A.Q Y) q := fun Y ↦ A.analytic Y q ⟨hqg.1, mem_univ _⟩
  have hprod : ∀ t : Finset (irreducibleComponents Ω (zeroSet U f)),
      AnalyticAt ℂ (fun w ↦ ∏ Y ∈ t, A.Q Y w ^ compMult U f Y) q := fun t ↦
    t.analyticAt_fun_prod fun Y _ ↦ (hQa Y).fun_pow _
  by_cases hqX : L.chart q ∈ zeroSet U f
  swap
  · have h0 : ∏ Y ∈ s, A.Q Y q ^ compMult U f Y ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun Y _ ↦ pow_ne_zero _ fun h ↦ hqX <|
        hX.inter_closure_subset _ (val_eq_compPoint Y ▸ (A.eq_zero_iff hN Y hqb).1 h)
    refine ⟨_, hfa.fun_div (hprod s) h0, div_ne_zero
      (fun h ↦ hqX ((hf.mem_zeroSet_iff (hNi hqN)).2 h)) h0, ?_⟩
    filter_upwards [(hprod s).continuousAt.eventually_ne h0] with t ht
    exact (div_mul_cancel₀ _ ht).symm
  have hqR : L.chart q ∈ regularPart (zeroSet U f) :=
    L.chart_mem_regularPart hqg ((L.mem_iff _ hqg.1 _ hqρ).1 hqX)
  set Y₀ : irreducibleComponents Ω (zeroSet U f) := ⟨_, _, hqR, rfl⟩
  have hqY : L.chart q ∈ Y₀.val :=
    ⟨hN hqN, subset_closure (mem_connectedComponentIn hqR)⟩
  have hY₀ : Y₀ ∈ s := hs _ (hNp _ hqN _ hqY)
  obtain ⟨h, hh, hh0, heq⟩ := hf.eq_mul_pow_mult (hNi hqN) hqX
    (A.isRegularEquation hX hN Y₀ hqg hqρ hqY hqR)
  rw [mult_eq_compMult hf Y₀ hqR hqY] at heq
  have hR0 : ∏ Y ∈ s.erase Y₀, A.Q Y q ^ compMult U f Y ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun Y hY ↦ pow_ne_zero _ fun h0 ↦ (Finset.mem_erase.1 hY).1 <|
      eq_of_mem_regularPart hqR ((A.eq_zero_iff hN Y hqb).1 h0) hqY
  have hha : AnalyticAt ℂ (fun t ↦ h (L.chart t)) q := hh.comp_of_eq hchart rfl
  refine ⟨_, hha.fun_div (hprod (s.erase Y₀)) hR0, div_ne_zero hh0 hR0, ?_⟩
  filter_upwards [hchart.continuousAt.eventually heq,
    (hprod (s.erase Y₀)).continuousAt.eventually_ne hR0] with t ht htR
  rw [ht, L.coord_chart, ← Finset.mul_prod_erase s (fun Y ↦ A.Q Y t ^ compMult U f Y) hY₀]
  field_simp

/-- `f i` is a unit times the product of the equations of the components, near `p`. -/
lemma Equations.exists_unit [FiniteDimensional ℂ E] (hf : IsCousinDatum Ω U f)
    (hN : N ⊆ Ω) {i : ι} (hNi : N ⊆ U i) (hNp : ∀ w ∈ N,
      ∀ Y : irreducibleComponents Ω (zeroSet U f), w ∈ Y.val → p ∈ Y.val)
    {s : Finset (irreducibleComponents Ω (zeroSet U f))} (hs : ∀ Y, p ∈ Y.val → Y ∈ s) :
    ∃ a : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0 ≠ 0 ∧
      (fun t ↦ f i (L.chart t)) =ᶠ[𝓝 0] fun t ↦ a t * ∏ Y ∈ s, A.Q Y t ^ compMult U f Y := by
  have hX := hf.isAnalyticHypersurface
  set D : (Fin L.n → ℂ) × ℂ → ℂ := fun t ↦ f i (L.chart t)
  set G : (Fin L.n → ℂ) × ℂ → ℂ := fun t ↦ ∏ Y ∈ s, A.Q Y t ^ compMult U f Y
  have hD : AnalyticOnNhd ℂ D (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) := fun q hq ↦
    (hf.analyticAt (hNi (L.box_subset (L.chart_mem_box hq)))).comp_of_eq
      (analyticAt_const.add (L.M.analyticAt _)) rfl
  have hG : AnalyticOnNhd ℂ G (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) := fun q hq ↦
    s.analyticAt_fun_prod fun Y _ ↦ (A.analytic Y q ⟨hq.1, mem_univ _⟩).fun_pow _
  have hD0 : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, D q = 0 → ‖q.2‖ < L.ρ / 2 := fun q hq h ↦
    norm_lt_of_mem hq ((hf.mem_zeroSet_iff (hNi (L.box_subset (L.chart_mem_box hq)))).2 h)
  have hG0 : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, G q = 0 → ‖q.2‖ < L.ρ / 2 := fun q hq h ↦ by
    obtain ⟨Y, -, hY⟩ := Finset.prod_eq_zero_iff.1 h
    exact norm_lt_of_mem hq <| hX.inter_closure_subset _ <|
      val_eq_compPoint Y ▸ (A.eq_zero_iff hN Y hq).1 (eq_zero_of_pow_eq_zero hY)
  obtain ⟨a, ha, hDa⟩ := L.exists_quotient hD hG hG0 fun q hqg hqρ ↦ by
    obtain ⟨k, hk, -, h⟩ := A.divides hf hN hNi hNp hs hqg hqρ
    exact ⟨k, hk, h⟩
  obtain ⟨b, hb, hGb⟩ := L.exists_quotient hG hD hD0 fun q hqg hqρ ↦ by
    obtain ⟨k, hk, hk0, h⟩ := A.divides hf hN hNi hNp hs hqg hqρ
    refine ⟨fun t ↦ (k t)⁻¹, hk.fun_inv hk0, ?_⟩
    filter_upwards [h, hk.continuousAt.eventually_ne hk0] with t ht ht0
    change D t = k t * G t at ht
    rw [ht, inv_mul_cancel_left₀ ht0]
  have h0 := L.zero_mem_smallBox
  have h1 : a 0 * b 0 = 1 := by
    refine eq_of_frequently_ne_zero (f := a * b) (g := fun _ ↦ 1) (φ := D)
      ((ha 0 h0).continuousAt.mul (hb 0 h0).continuousAt) continuousAt_const
      (L.frequently_ne_zero_of_zeros hD hD0 (L.smallBox_subset h0)) ?_
    filter_upwards [L.isOpen_smallBox.mem_nhds h0] with t ht htD
    refine mul_right_cancel₀ htD ?_
    rw [one_mul, Pi.mul_apply, mul_assoc, ← hGb t ht, ← hDa t ht]
  exact ⟨a, ha 0 h0, left_ne_zero_of_mul_eq_one h1,
    by filter_upwards [L.isOpen_smallBox.mem_nhds h0] with t ht using hDa t ht⟩

/-- A given reduced equation of a component through `p` is a multiple of the equation of the
component in the local model. -/
private lemma Equations.exists_reduced_eq_mul [FiniteDimensional ℂ E]
    (hf : IsCousinDatum Ω U f) (hN : N ⊆ Ω) {i : ι} (hNi : N ⊆ U i)
    (Y : irreducibleComponents Ω (zeroSet U f)) {g : E → ℂ}
    (hg : ∀ w ∈ N, IsReducedEquation (Y.val ∩ U i) w g) :
    ∃ a : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ a L.smallBox ∧
      ∀ q ∈ L.smallBox, g (L.chart q) = a q * A.Q Y q := by
  have hX := hf.isAnalyticHypersurface
  have hNbox : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, L.chart q ∈ N := fun q hq ↦
    L.box_subset (L.chart_mem_box hq)
  have hchart : ∀ q, AnalyticAt ℂ L.chart q := fun q ↦ analyticAt_const.add (L.M.analyticAt _)
  have hg' : AnalyticOnNhd ℂ (fun t ↦ g (L.chart t)) (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) :=
    fun q hq ↦ (hg _ (hNbox q hq)).analyticAt.comp_of_eq (hchart q) rfl
  have hQ : AnalyticOnNhd ℂ (A.Q Y) (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) :=
    (A.analytic Y).mono (prod_mono Subset.rfl (subset_univ _))
  refine L.exists_quotient hg' hQ (fun q hq h ↦ norm_lt_of_mem hq <| hX.inter_closure_subset _ <|
    val_eq_compPoint Y ▸ (A.eq_zero_iff hN Y hq).1 h) fun q hqg hqρ ↦ ?_
  have hqb : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ := ⟨hqg.1, hqρ⟩
  by_cases h0 : A.Q Y q = 0
  swap
  · refine ⟨_, (hg' q hqb).fun_div (hQ q hqb) h0, ?_⟩
    filter_upwards [(hQ q hqb).continuousAt.eventually_ne h0] with t ht
    exact (div_mul_cancel₀ _ ht).symm
  have hqY := (A.eq_zero_iff hN Y hqb).1 h0
  have hqX := hX.inter_closure_subset _ (val_eq_compPoint Y ▸ hqY)
  have hqR : L.chart q ∈ regularPart (zeroSet U f) :=
    L.chart_mem_regularPart hqg ((L.mem_iff _ hqg.1 _ hqρ).1 hqX)
  have hreg := A.isRegularEquation hX hN Y hqg hqρ hqY hqR
  have hregY : IsRegularEquation (Y.val ∩ U i) (L.chart q) fun y ↦ A.Q Y (L.coord y) := by
    obtain ⟨V, hVo, hqV, hVC⟩ := exists_inter_subset_connectedComponentIn
      (mem_connectedComponentIn hqR)
    refine ⟨hreg.1, hreg.2.1, ?_⟩
    filter_upwards [hreg.2.2, hVo.mem_nhds hqV,
      (hf.isOpen i).mem_nhds (hNi (hNbox q hqb))] with w hw hwV hwU
    rw [← hw]
    refine ⟨fun h ↦ hX.inter_closure_subset _ (val_eq_compPoint Y ▸ h.1), fun h ↦ ⟨?_, hwU⟩⟩
    rw [val_eq_compPoint Y, component_compPoint Y hqR hqY]
    exact ⟨hf.subset_domain i hwU, subset_closure (hVC ⟨h, hwV⟩)⟩
  have hgq := hg _ (hNbox q hqb)
  obtain ⟨k, hk, hgk⟩ := hregY.isReducedEquation.dvd hgq.analyticAt
    (hgq.eventually_mem_iff.mono fun w h ↦ h.1)
  refine ⟨fun t ↦ k (L.chart t), hk.comp_of_eq (hchart q) rfl, ?_⟩
  filter_upwards [(hchart q).continuousAt.eventually hgk] with t ht
  rw [ht, L.coord_chart]

/-- The equation of a component through `p` is a unit times a given reduced equation of it. -/
lemma Equations.exists_eq_unit_mul [FiniteDimensional ℂ E]
    (hf : IsCousinDatum Ω U f) (hN : N ⊆ Ω) {i : ι} (hNi : N ⊆ U i) (hpN : p ∈ N)
    (Y : irreducibleComponents Ω (zeroSet U f)) {g : E → ℂ}
    (hg : ∀ w ∈ N, IsReducedEquation (Y.val ∩ U i) w g) :
    ∃ c : E → ℂ, AnalyticAt ℂ c p ∧ c p ≠ 0 ∧
      (fun w ↦ A.Q Y (L.coord w)) =ᶠ[𝓝 p] fun w ↦ c w * g w := by
  obtain ⟨a, ha, hga⟩ := A.exists_reduced_eq_mul hf hN hNi Y hg
  have h0 := L.zero_mem_smallBox
  have hQa : AnalyticAt ℂ (fun w ↦ A.Q Y (L.coord w)) p :=
    (A.analytic Y 0 ⟨mem_ball_self L.r_pos, mem_univ _⟩).comp_of_eq (L.analyticAt_coord _)
      L.coord_self
  have hbox : L.box ∈ 𝓝 p := L.isOpen_box.mem_nhds L.mem_box
  obtain ⟨b, hb, hQb⟩ := (hg p hpN).dvd hQa <| by
    filter_upwards [hbox] with w hw hwY
    have h := (A.eq_zero_iff hN Y hw).2
    rw [L.chart_coord] at h
    exact h hwY.1
  have hco : Tendsto L.coord (𝓝 p) (𝓝 0) := L.coord_self ▸ L.continuous_coord.tendsto p
  have haa : AnalyticAt ℂ (fun w ↦ a (L.coord w)) p :=
    (ha 0 h0).comp_of_eq (L.analyticAt_coord _) L.coord_self
  have hfr : ∃ᶠ w in 𝓝 p, A.Q Y (L.coord w) ≠ 0 := by
    have hch : Tendsto L.chart (𝓝 0) (𝓝 p) := by
      have := L.continuous_chart.tendsto 0
      rwa [show L.chart 0 = p by simp [LocalModel.chart]] at this
    refine hch.frequently ((A.frequently Y 0 (mem_ball_self L.r_pos)).mono fun t ht ↦ ?_)
    rw [L.coord_chart]
    exact ht.2
  have hga' : ∀ᶠ w in 𝓝 p, g w = a (L.coord w) * A.Q Y (L.coord w) := by
    filter_upwards [hco.eventually (L.isOpen_smallBox.mem_nhds h0)] with w hw
    have h := hga _ hw
    rwa [L.chart_coord] at h
  have h1 : b p * a (L.coord p) = 1 := by
    refine eq_of_frequently_ne_zero (f := fun w ↦ b w * a (L.coord w)) (g := fun _ ↦ 1)
      (hb.continuousAt.mul haa.continuousAt) continuousAt_const hfr ?_
    filter_upwards [hQb, hga'] with w h1 h2 h3
    refine mul_right_cancel₀ h3 ?_
    rw [one_mul, mul_assoc, ← h2, ← h1]
  exact ⟨b, hb, left_ne_zero_of_mul_eq_one h1, hQb⟩

end Model

end Tesi.Cousin
