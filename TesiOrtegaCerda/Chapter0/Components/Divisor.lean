/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.ReducedEquation
public import TesiOrtegaCerda.Chapter0.Theorem13
public import TesiOrtegaCerda.Chapter0.DomainOfHolomorphy
public import TesiOrtegaCerda.Chapter0.Contractible

/-!
# Theorem 1.3 for divisors given by irreducible hypersurfaces with multiplicities

A divisor `(X_i, m_i)` is the divisor of the Cousin datum `(U_p, ∏ f_{i,p}^{m_i})`, where the
`f_{i,p}` are reduced equations of the `X_i` which meet a neighbourhood of `p` (blueprint
`M50_GeneralData.md`, D2 and D3).

## Implementation notes

* SIMPLIFICATION: the reduced equations of the `X i` which do not meet the neighbourhood are taken
  equal to `1`, so two local products are compared over the union of their index sets.
* SIMPLIFICATION: the zeros and the orders at the regular points follow from the local form, since
  a regular equation is reduced (`definesDivisor_of_local_form`).
-/

open Set Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type v} {Ω : Set E}
  {X : ι → Set E} {m : ι → ℕ} {F : E → ℂ}

/-- The local form of `F` at all points implies that `F` defines the divisor: the statements on the
zeros and on the orders at the regular points follow from it. -/
theorem definesDivisor_of_local_form [FiniteDimensional ℂ E]
    (hX : ∀ i, IsAnalyticHypersurface Ω (X i)) (hfin : ∀ p ∈ Ω, {i | p ∈ X i}.Finite)
    (hm : ∀ i, 1 ≤ m i) (hF : DifferentiableOn ℂ F Ω)
    (hloc : ∀ p ∈ Ω, ∀ s : Finset ι, (∀ i, i ∈ s ↔ p ∈ X i) → ∀ f : ι → E → ℂ,
      (∀ i ∈ s, IsReducedEquation (X i) p (f i)) →
        ∃ h : E → ℂ, AnalyticAt ℂ h p ∧ h p ≠ 0 ∧
          F =ᶠ[𝓝 p] fun z ↦ h z * ∏ i ∈ s, f i z ^ m i) :
    DefinesDivisor Ω X m F := by
  refine ⟨hF, ?_, fun i z hz hne g hg ↦ ?_, hloc⟩
  · ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨hz, hz0⟩
      have h : ∀ i, ∃ f : E → ℂ, IsReducedEquation (X i) z f :=
        fun i ↦ (hX i).exists_isReducedEquation hz
      choose f hf using h
      obtain ⟨u, -, hu0, hFu⟩ := hloc z hz (hfin z hz).toFinset
        (fun i ↦ (hfin z hz).mem_toFinset) f fun i _ ↦ hf i
      rw [hFu.self_of_nhds, mul_eq_zero, or_iff_right hu0, Finset.prod_eq_zero_iff] at hz0
      obtain ⟨i, -, hi⟩ := hz0
      exact ⟨i, (hf i).apply_eq_zero_iff.1 (eq_zero_of_pow_eq_zero hi)⟩
    · rintro ⟨i, hi⟩
      have hz : z ∈ Ω := (hX i).1 hi
      refine ⟨hz, ?_⟩
      have h : ∀ i, ∃ f : E → ℂ, IsReducedEquation (X i) z f :=
        fun i ↦ (hX i).exists_isReducedEquation hz
      choose f hf using h
      obtain ⟨u, -, -, hFu⟩ := hloc z hz (hfin z hz).toFinset
        (fun i ↦ (hfin z hz).mem_toFinset) f fun i _ ↦ hf i
      have h0 : ∏ j ∈ (hfin z hz).toFinset, f j z ^ m j = 0 :=
        Finset.prod_eq_zero ((hfin z hz).mem_toFinset.2 hi) <| by
          rw [(hf i).apply_eq_zero_iff.2 hi, zero_pow (Nat.one_le_iff_ne_zero.1 (hm i))]
      exact hFu.self_of_nhds.trans (by simp only [h0, mul_zero])
  · obtain ⟨u, hu, hu0, hFu⟩ := hloc z ((hX i).1 hz) {i}
      (fun j ↦ by
        rw [Finset.mem_singleton]
        exact ⟨fun h ↦ h ▸ hz, fun h ↦ by_contra fun hj ↦ hne j hj h⟩)
      (fun _ ↦ g) fun j hj ↦ by
        rw [Finset.mem_singleton.1 hj]
        exact hg.isReducedEquation
    exact ⟨u, hu, hu0, by simpa only [Finset.prod_singleton] using hFu⟩

/-- The local data of a divisor at `p ∈ Ω`: a neighbourhood `U` of `p`, the finite set of the
indices `i` for which `X i` may meet `U`, and reduced equations of all the `X i` at all points of
`U`, equal to `1` for the other indices. -/
private lemma exists_divisor_chart [FiniteDimensional ℂ E] (hΩ : IsOpen Ω)
    (hX : IsDivisor Ω X m) {p : E} (hp : p ∈ Ω) :
    ∃ (U : Set E) (s : Finset ι) (g : ι → E → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧
      (∀ i, ∀ q ∈ U, q ∈ X i → i ∈ s) ∧ (∀ i, ∀ q ∈ U, IsReducedEquation (X i) q (g i)) ∧
      (∀ i ∈ s, DifferentiableOn ℂ (g i) U) ∧ ∀ i ∈ s, ∀ q ∈ U, ∃ᶠ z in 𝓝 q, g i z ≠ 0 := by
  classical
  obtain ⟨V, hV, hfin⟩ := hX.locallyFinite p hp
  set s := hfin.toFinset
  have h : ∀ i, ∃ (U : Set E) (f : E → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧
      DifferentiableOn ℂ f U ∧ (∀ q ∈ U, ∃ᶠ z in 𝓝 q, f z ≠ 0) ∧
      ∀ q ∈ U, IsReducedEquation (X i) q f := fun i ↦ by
    obtain ⟨U, f, h1, h2, h3, -, h4, h5, h6⟩ :=
      (hX.irreducible i).isAnalyticHypersurface.exists_isReducedEquation_nhds hp univ_mem
    exact ⟨U, f, h1, h2, h3, h4, h5, h6⟩
  choose W f hWo hpW _ hf hf0 hR using h
  set U := interior V ∩ Ω ∩ ⋂ i ∈ s, W i
  have hUo : IsOpen U :=
    (isOpen_interior.inter hΩ).inter (isOpen_biInter_finset fun i _ ↦ hWo i)
  have hUW : ∀ i ∈ s, U ⊆ W i := fun i hi q hq ↦ mem_iInter₂.1 hq.2 i hi
  have hmem : ∀ i, ∀ q ∈ U, q ∈ X i → i ∈ s := fun i q hq hqi ↦
    hfin.mem_toFinset.2 ⟨q, hqi, interior_subset hq.1.1⟩
  refine ⟨U, s, fun i ↦ if i ∈ s then f i else 1, hUo,
    ⟨⟨mem_interior_iff_mem_nhds.2 hV, hp⟩, mem_iInter₂.2 fun i _ ↦ hpW i⟩,
    fun q hq ↦ hq.1.2, hmem, fun i q hq ↦ ?_, fun i hi ↦ ?_, fun i hi q hq ↦ ?_⟩
  · simp only
    split_ifs with hi
    · exact hR i q (hUW i hi hq)
    · refine isReducedEquation_one ?_
      filter_upwards [hUo.mem_nhds hq] with z hz hzi using hi (hmem i z hz hzi)
  · simp only [ite_eq_left hi]
    exact (hf i).mono (hUW i hi)
  · simp only [ite_eq_left hi]
    exact hf0 i q (hUW i hi hq)

/-- Two functions whose quotient is locally a unit at every point of `U` define the same divisor. -/
lemma sameDivisorOn_of_local_unit {P Q : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hQ0 : ∀ q ∈ U, ∃ᶠ z in 𝓝 q, Q z ≠ 0)
    (h : ∀ q ∈ U, ∃ u : E → ℂ, AnalyticAt ℂ u q ∧ u q ≠ 0 ∧ P =ᶠ[𝓝 q] fun z ↦ u z * Q z) :
    SameDivisorOn P Q U := by
  choose! u hu hu0 heq using h
  have hH : ∀ q ∈ U, (fun z ↦ u z z) =ᶠ[𝓝 q] u q := fun q hq ↦ by
    filter_upwards [hU.mem_nhds hq, (heq q hq).eventually_nhds,
      (hu q hq).eventually_analyticAt] with z hz hzq hza
    refine eq_of_frequently_ne_zero (f := u z) (g := u q) (hu z hz).continuousAt
      hza.continuousAt (hQ0 z hz) ?_
    filter_upwards [heq z hz, hzq] with t ht1 ht2 ht0
    exact mul_right_cancel₀ ht0 (ht1.symm.trans ht2)
  refine ⟨fun z ↦ u z z, ⟨fun q hq ↦ ?_, fun q hq ↦ hu0 q hq⟩,
    fun q hq ↦ (heq q hq).self_of_nhds⟩
  exact ((hu q hq).congr (hH q hq).symm).differentiableAt.differentiableWithinAt

/-- The product `∏ f_{i,p} ^ m_i` of a chart, up to a unit, does not change if more indices are
taken, provided that `X i` does not pass through the point for the new indices `i`. -/
private lemma exists_unit_prod_of_subset {s t : Finset ι} {g : ι → E → ℂ} {q : E}
    (hR : ∀ i, IsReducedEquation (X i) q (g i)) (ht : ∀ i ∈ t, q ∈ X i → i ∈ s) (hst : s ⊆ t) :
    ∃ u : E → ℂ, AnalyticAt ℂ u q ∧ u q ≠ 0 ∧
      (fun z ↦ ∏ i ∈ s, g i z ^ m i) =ᶠ[𝓝 q] fun z ↦ u z * ∏ i ∈ t, g i z ^ m i := by
  classical
  have h1 : ∀ i ∈ t, i ∉ s → g i q ≠ 0 := fun i hi hn h0 ↦
    hn (ht i hi ((hR i).apply_eq_zero_iff.1 h0))
  have hd : AnalyticAt ℂ (fun z ↦ ∏ i ∈ t \ s, g i z ^ m i) q :=
    (t \ s).analyticAt_fun_prod fun i _ ↦ (hR i).analyticAt.fun_pow _
  have hd0 : ∏ i ∈ t \ s, g i q ^ m i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi ↦
    pow_ne_zero _ (h1 i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2)
  refine ⟨_, hd.fun_inv hd0, inv_ne_zero hd0, ?_⟩
  filter_upwards [hd.continuousAt.eventually_ne hd0] with z hz
  rw [← Finset.prod_sdiff hst, inv_mul_cancel_left₀ hz]

/-- The products of two charts differ by a unit at the common points. -/
private lemma exists_unit_charts {s s' : Finset ι} {g g' : ι → E → ℂ} {q : E}
    (hR : ∀ i, IsReducedEquation (X i) q (g i)) (hR' : ∀ i, IsReducedEquation (X i) q (g' i))
    (hs : ∀ i, q ∈ X i → i ∈ s) (hs' : ∀ i, q ∈ X i → i ∈ s') :
    ∃ u : E → ℂ, AnalyticAt ℂ u q ∧ u q ≠ 0 ∧
      (fun z ↦ ∏ i ∈ s, g i z ^ m i) =ᶠ[𝓝 q] fun z ↦ u z * ∏ i ∈ s', g' i z ^ m i := by
  classical
  obtain ⟨a, ha, ha0, haP⟩ := exists_unit_prod_of_subset (m := m) (t := s ∪ s') hR
    (fun i _ hi ↦ hs i hi) Finset.subset_union_left
  obtain ⟨b, hb, hb0, hbP⟩ := exists_unit_prod_of_subset (m := m) (t := s ∪ s') hR'
    (fun i _ hi ↦ hs' i hi) Finset.subset_union_right
  obtain ⟨c, hc, hc0, hcP⟩ := exists_unit_prod_pow (s ∪ s') (X := X) (f := g') (g := g) m
    (fun i _ ↦ hR' i) fun i _ ↦ hR i
  refine ⟨fun z ↦ a z * c z * (b z)⁻¹, (ha.fun_mul hc).fun_mul (hb.fun_inv hb0),
    mul_ne_zero (mul_ne_zero ha0 hc0) (inv_ne_zero hb0), ?_⟩
  filter_upwards [haP, hbP, hcP, hb.continuousAt.eventually_ne hb0] with z h1 h2 h3 h4
  rw [h1, h3, h2, mul_assoc (a z * c z), inv_mul_cancel_left₀ h4, mul_assoc]

/-- **D2.** Every divisor of `Ω` is the divisor of a Cousin datum `(U_p, ∏ f_{i,p} ^ m_i)`, with
the local form at every point of each `U_p`. -/
private lemma exists_isCousinDatum_of_isDivisor [FiniteDimensional ℂ E] (hΩ : IsOpen Ω)
    (hX : IsDivisor Ω X m) :
    ∃ (U : Ω → Set E) (P : Ω → E → ℂ), IsCousinDatum Ω U P ∧ (∀ p : Ω, (p : E) ∈ U p) ∧
      ∀ p : Ω, ∀ q ∈ U p, ∀ t : Finset ι, (∀ i, i ∈ t ↔ q ∈ X i) → ∀ f : ι → E → ℂ,
        (∀ i ∈ t, IsReducedEquation (X i) q (f i)) →
          ∃ h : E → ℂ, AnalyticAt ℂ h q ∧ h q ≠ 0 ∧
            P p =ᶠ[𝓝 q] fun z ↦ h z * ∏ i ∈ t, f i z ^ m i := by
  have h : ∀ p : Ω, ∃ (U : Set E) (s : Finset ι) (g : ι → E → ℂ), IsOpen U ∧ (p : E) ∈ U ∧
      U ⊆ Ω ∧ (∀ i, ∀ q ∈ U, q ∈ X i → i ∈ s) ∧
      (∀ i, ∀ q ∈ U, IsReducedEquation (X i) q (g i)) ∧
      (∀ i ∈ s, DifferentiableOn ℂ (g i) U) ∧ ∀ i ∈ s, ∀ q ∈ U, ∃ᶠ z in 𝓝 q, g i z ≠ 0 :=
    fun p ↦ exists_divisor_chart hΩ hX p.property
  choose U s g hUo hpU hUΩ hmem hR hg hg0 using h
  set P : Ω → E → ℂ := fun p z ↦ ∏ i ∈ s p, g p i z ^ m i
  have hP : ∀ p, DifferentiableOn ℂ (P p) (U p) := fun p q hq ↦
    ((s p).analyticAt_fun_prod fun i hi ↦ ((hg p i hi).analyticOnNhd_of_finiteDimensional
      (hUo p) q hq).fun_pow (m i)).differentiableAt.differentiableWithinAt
  have hP0 : ∀ p, ∀ q ∈ U p, ∃ᶠ z in 𝓝 q, P p z ≠ 0 := fun p ↦
    frequently_prod_pow_ne_zero (hUo p) (s p) m
      (fun i hi ↦ (hg p i hi).analyticOnNhd_of_finiteDimensional (hUo p)) (hg0 p)
  refine ⟨U, P, ⟨hUo, ?_, hP, fun p V hV hVo ⟨q, hq⟩ ↦ ?_, fun p p' ↦ ?_⟩, hpU,
    fun p q hq t ht f hf ↦ ?_⟩
  · exact Subset.antisymm (iUnion_subset hUΩ) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hpU _⟩
  · obtain ⟨z, hz0, hz⟩ := ((hP0 p q (hV hq)).and_eventually (hVo.mem_nhds hq)).exists
    exact ⟨z, hz, hz0⟩
  · exact sameDivisorOn_of_local_unit ((hUo p).inter (hUo p')) (fun q hq ↦ hP0 p' q hq.2)
      fun q hq ↦ exists_unit_charts (fun i ↦ hR p i q hq.1) (fun i ↦ hR p' i q hq.2)
        (fun i ↦ hmem p i q hq.1) fun i ↦ hmem p' i q hq.2
  · classical
    -- at `q` the equations `f i`, and `1` for the other indices, form a second chart
    set f' : ι → E → ℂ := fun i ↦ if i ∈ t then f i else 1
    have hf' : ∀ i, IsReducedEquation (X i) q (f' i) := fun i ↦ by
      by_cases hi : i ∈ t
      · simpa only [f', ite_eq_left hi] using hf i hi
      · have h1 := (hR p i q hq).apply_eq_zero_iff.not.2 (mt (ht i).2 hi)
        simp only [f', ite_eq_right hi]
        refine isReducedEquation_one ?_
        filter_upwards [(hR p i q hq).eventually_mem_iff,
          (hR p i q hq).analyticAt.continuousAt.eventually_ne h1] with z hz hz0
        exact mt hz.1 hz0
    obtain ⟨u, hu, hu0, huP⟩ := exists_unit_charts (m := m) (fun i ↦ hR p i q hq) hf'
      (fun i ↦ hmem p i q hq) fun i ↦ (ht i).2
    refine ⟨u, hu, hu0, huP.trans (Eventually.of_forall fun z ↦ ?_)⟩
    refine congrArg (u z * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
    simp only [f', ite_eq_left hi]

/-- The part of a hypersurface of `Ω` in an open subset of `Ω`. -/
lemma IsAnalyticHypersurface.inter {Y U : Set E} (hY : IsAnalyticHypersurface Ω Y) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) : IsAnalyticHypersurface U (Y ∩ U) := by
  refine ⟨inter_subset_right, fun p hp ↦ ?_⟩
  obtain ⟨V, h, hVo, hpV, -, hh, hh0, hVz⟩ := hY.2 p (hUΩ hp)
  refine ⟨V ∩ U, h, hVo.inter hU, ⟨hpV, hp⟩, inter_subset_right, hh.mono inter_subset_left,
    fun W hW ↦ hh0 W (hW.trans inter_subset_left), ?_⟩
  ext z
  have := Set.ext_iff.1 hVz z
  simp only [mem_inter_iff, mem_ofPred_eq] at this ⊢
  tauto

/-- **Every divisor comes from a Cousin datum**, in every open set `Ω`: each function of the datum
defines the divisor in its open set. -/
theorem IsDivisor.exists_isCousinDatum [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type v} {X : ι → Set E} {m : ι → ℕ} (hX : IsDivisor Ω X m) :
    ∃ (U : Ω → Set E) (f : Ω → E → ℂ), IsCousinDatum Ω U f ∧
      ∀ p, DefinesDivisor (U p) (fun i ↦ X i ∩ U p) m (f p) := by
  obtain ⟨U, P, hP, -, hloc⟩ := exists_isCousinDatum_of_isDivisor hΩ hX
  have hUΩ : ∀ p, U p ⊆ Ω := fun p ↦ (subset_iUnion U p).trans_eq hP.iUnion_eq
  refine ⟨U, P, hP, fun p ↦ definesDivisor_of_local_form
    (fun i ↦ (hX.irreducible i).isAnalyticHypersurface.inter (hP.isOpen p) (hUΩ p))
    (fun q hq ↦ ?_) hX.one_le (hP.differentiableOn p) fun q hq t ht f hf ↦ ?_⟩
  · obtain ⟨V, hV, hfin⟩ := hX.locallyFinite q (hUΩ p hq)
    exact hfin.subset fun i hi ↦ ⟨q, hi.1, mem_of_mem_nhds hV⟩
  · refine hloc p q hq t (fun i ↦ (ht i).trans (and_iff_left hq)) f fun i hi ↦
      (hf i hi).congr_set ?_
    filter_upwards [(hP.isOpen p).mem_nhds hq] with z hz using and_iff_left hz

/-- **Theorem 1.3** for divisors given by irreducible hypersurfaces with multiplicities: if `Ω` is
pseudoconvex and `Ȟ²(Ω, ℤ) = 0`, some `F ∈ H(Ω)` defines the divisor. -/
theorem theorem1_3_components [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsPseudoconvex Ω)
    (hH : CechH2Zero Ω) {ι : Type v} {X : ι → Set E} {m : ι → ℕ} (hX : IsDivisor Ω X m) :
    ∃ F : E → ℂ, DefinesDivisor Ω X m F := by
  obtain ⟨U, P, hcousin, hpU, hPloc⟩ := exists_isCousinDatum_of_isDivisor hΩ.1 hX
  obtain ⟨F, hF, hFP⟩ := theorem1_3_divisor hΩ hH hcousin
  refine ⟨F, definesDivisor_of_local_form (fun i ↦ (hX.irreducible i).isAnalyticHypersurface)
    (fun p hp ↦ ?_) hX.one_le hF fun p hp t ht f hf ↦ ?_⟩
  · obtain ⟨V, hV, hfin⟩ := hX.locallyFinite p hp
    exact hfin.subset fun i hi ↦ ⟨p, hi, mem_of_mem_nhds hV⟩
  obtain ⟨v, hv, hFv⟩ := hFP ⟨p, hp⟩
  obtain ⟨u, hu, hu0, huP⟩ := hPloc ⟨p, hp⟩ p (hpU _) t ht f hf
  have hUp : U ⟨p, hp⟩ ∈ 𝓝 p := (hcousin.isOpen _).mem_nhds (hpU _)
  have hva : AnalyticAt ℂ v p :=
    hv.1.analyticOnNhd_of_finiteDimensional (hcousin.isOpen _) p (hpU ⟨p, hp⟩)
  refine ⟨fun z ↦ v z * u z, hva.fun_mul hu, mul_ne_zero (hv.2 p (hpU ⟨p, hp⟩)) hu0, ?_⟩
  filter_upwards [huP, hUp] with z h1 h2
  rw [hFv z h2, h1, mul_assoc]

/-- In a convex open set, such as a ball or a polydisc, every divisor is principal. -/
theorem theorem1_3_components_convex [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) {ι : Type v} {X : ι → Set E} {m : ι → ℕ} (hX : IsDivisor Ω X m) :
    ∃ F : E → ℂ, DefinesDivisor Ω X m F :=
  theorem1_3_components (isPseudoconvex_of_convex hΩ hc) (cechH2Zero_of_convex hc) hX

end Tesi.Cousin
