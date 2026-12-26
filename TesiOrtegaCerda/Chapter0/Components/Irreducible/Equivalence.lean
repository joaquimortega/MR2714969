/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Multiplicity

/-!
# Equivalent Cousin data and divisors

Two Cousin data are equivalent if and only if they have the same divisor (chapter 0, §1), and the
multiplicities of the divisor of a Cousin datum are unique.
-/

open Set Filter Topology

public section

namespace Tesi.Cousin

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A regular equation depends only on the set near the point. -/
lemma IsRegularEquation.congr_set {X Y : Set E} {p : E} {f : E → ℂ} (hf : IsRegularEquation X p f)
    (h : ∀ᶠ z in 𝓝 p, z ∈ X ↔ z ∈ Y) : IsRegularEquation Y p f := by
  refine ⟨hf.1, hf.2.1, ?_⟩
  filter_upwards [hf.2.2, h] with z h1 h2 using h2.symm.trans h1

variable [FiniteDimensional ℂ E] {Ω X : Set E}

/-- If `F` and `G` differ by a unit near a point of the component `Y`, and they define divisors on
the irreducible components of `X`, these have the same multiplicity on `Y`. -/
private lemma multiplicity_eq (hX : IsAnalyticHypersurface Ω X) {U V : Set E} {F G : E → ℂ}
    {m m' : irreducibleComponents Ω X → ℕ} (Y : irreducibleComponents Ω X)
    (hU : U ∈ 𝓝 (compPoint Y)) (hV : V ∈ 𝓝 (compPoint Y))
    (hF : DefinesDivisor U (fun Y ↦ Y.val ∩ U) m F)
    (hG : DefinesDivisor V (fun Y ↦ Y.val ∩ V) m' G)
    (hFG : ∃ a : E → ℂ, AnalyticAt ℂ a (compPoint Y) ∧ a (compPoint Y) ≠ 0 ∧
      F =ᶠ[𝓝 (compPoint Y)] fun z ↦ a z * G z) : m Y = m' Y := by
  have hy := compPoint_mem Y
  have hyΩ : compPoint Y ∈ Ω := hX.1 hy.1
  have hyY : compPoint Y ∈ Y.val := val_eq_compPoint Y ▸
    ⟨hyΩ, subset_closure (mem_connectedComponentIn hy)⟩
  have hother : ∀ Z : irreducibleComponents Ω X, Z ≠ Y → compPoint Y ∉ Z.val := fun Z hZ h ↦
    hZ (eq_of_mem_regularPart hy h hyY)
  obtain ⟨g, hg⟩ := hy.2
  -- near the point, `X` is `Y`
  have hXY : ∀ᶠ z in 𝓝 (compPoint Y), z ∈ X ↔ z ∈ Y.val := by
    filter_upwards [eventually_mem_of_mem hX hyΩ] with z hz
    have hun := (irreducibleComponents_spec hX).2.2
    refine ⟨fun h ↦ ?_, fun h ↦ hun ▸ mem_sUnion_of_mem h Y.property⟩
    obtain ⟨Z, hZ, hzZ⟩ := mem_sUnion.1 (hun.symm ▸ h)
    by_cases hZY : (⟨Z, hZ⟩ : irreducibleComponents Ω X) = Y
    · exact hZY ▸ hzZ
    · exact absurd (hz ⟨Z, hZ⟩ hzZ) (hother _ hZY)
  have key : ∀ {W : Set E} (_ : W ∈ 𝓝 (compPoint Y)),
      IsRegularEquation (Y.val ∩ W) (compPoint Y) g := fun {W} hW ↦ by
    refine hg.congr_set ?_
    filter_upwards [hXY, hW] with z h1 h2
    rw [h1, mem_inter_iff, and_iff_left h2]
  obtain ⟨h, hh, hh0, hFh⟩ := hF.order Y _ ⟨hyY, mem_of_mem_nhds hU⟩
    (fun Z hZ h ↦ hother Z hZ h.1) g (key hU)
  obtain ⟨h', hh', hh0', hGh⟩ := hG.order Y _ ⟨hyY, mem_of_mem_nhds hV⟩
    (fun Z hZ h ↦ hother Z hZ h.1) g (key hV)
  obtain ⟨a, ha, ha0, hFGa⟩ := hFG
  refine eq_of_mul_pow_eventuallyEq hg hy.1 hh hh0 (ha.fun_mul hh') (mul_ne_zero ha0 hh0') ?_
  filter_upwards [hFh, hGh, hFGa] with z h1 h2 h3
  rw [← h1, h3, h2, mul_assoc]

variable {ι : Type v} {ι' : Type w} {U : ι → Set E} {V : ι' → Set E} {f : ι → E → ℂ}
  {g : ι' → E → ℂ}

/-- The multiplicities of the divisor of a Cousin datum are unique. -/
theorem IsCousinDatum.multiplicity_unique (hf : IsCousinDatum Ω U f)
    {m m' : irreducibleComponents Ω (⋃ i, {z ∈ U i | f i z = 0}) → ℕ}
    (hm : ∀ i, DefinesDivisor (U i) (fun Y ↦ Y.val ∩ U i) m (f i))
    (hm' : ∀ i, DefinesDivisor (U i) (fun Y ↦ Y.val ∩ U i) m' (f i)) : m = m' := by
  funext Y
  obtain ⟨i, hi⟩ := mem_iUnion.1 (compPoint_mem Y).1
  have hU := (hf.isOpen i).mem_nhds hi.1
  exact multiplicity_eq hf.isAnalyticHypersurface Y hU hU (hm i) (hm' i)
    ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ (one_mul _).symm⟩

/-- **Two Cousin data are equivalent if and only if they have the same divisor**: `f_i / g_j` is
holomorphic without zeros in `U_i ∩ V_j`, for all `i` and `j`, if and only if one divisor, on the
irreducible components of the zero set, is defined by the `f_i` and by the `g_j`. -/
theorem IsCousinDatum.equivalent_iff (hf : IsCousinDatum Ω U f) (hg : IsCousinDatum Ω V g) :
    (∀ i j, SameDivisorOn (f i) (g j) (U i ∩ V j)) ↔
      ∃ m : irreducibleComponents Ω (⋃ i, {z ∈ U i | f i z = 0}) → ℕ,
        IsDivisor Ω Subtype.val m ∧ (∀ i, DefinesDivisor (U i) (fun Y ↦ Y.val ∩ U i) m (f i)) ∧
          ∀ j, DefinesDivisor (V j) (fun Y ↦ Y.val ∩ V j) m (g j) := by
  constructor
  · intro h
    obtain ⟨m, hm, hmf⟩ := hf.exists_isDivisor
    have hZ : ⋃ j, {z ∈ V j | g j z = 0} = ⋃ i, {z ∈ U i | f i z = 0} := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, h0⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 ((Set.ext_iff.1 hf.iUnion_eq z).2 (hg.subset_domain j hj))
        obtain ⟨a, -, ha⟩ := h i j
        exact ⟨i, hi, by rw [ha z ⟨hi, hj⟩, h0, mul_zero]⟩
      · rintro ⟨i, hi, h0⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 ((Set.ext_iff.1 hg.iUnion_eq z).2 (hf.subset_domain i hi))
        obtain ⟨a, ha0, ha⟩ := h i j
        have h1 := ha z ⟨hi, hj⟩
        rw [h0] at h1
        exact ⟨j, hj, (mul_eq_zero.1 h1.symm).resolve_left (ha0.2 z ⟨hi, hj⟩)⟩
    have hgd := hg.exists_isDivisor
    rw [hZ] at hgd
    obtain ⟨m', -, hmg⟩ := hgd
    have hmm : m = m' := by
      funext Y
      obtain ⟨i, hi⟩ := mem_iUnion.1 (compPoint_mem Y).1
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((Set.ext_iff.1 hg.iUnion_eq _).2
        (hf.subset_domain i hi.1))
      obtain ⟨a, ha, haf⟩ := h i j
      have ho := (hf.isOpen i).inter (hg.isOpen j)
      refine multiplicity_eq hf.isAnalyticHypersurface Y ((hf.isOpen i).mem_nhds hi.1)
        ((hg.isOpen j).mem_nhds hj) (hmf i) (hmg j)
        ⟨a, ha.1.analyticOnNhd_of_finiteDimensional ho _ ⟨hi.1, hj⟩, ha.2 _ ⟨hi.1, hj⟩, ?_⟩
      filter_upwards [ho.mem_nhds ⟨hi.1, hj⟩] with z hz using haf z hz
    exact ⟨m, hm, hmf, fun j ↦ hmm ▸ hmg j⟩
  · rintro ⟨m, hm, hmf, hmg⟩ i j
    refine sameDivisorOn_of_local_unit ((hf.isOpen i).inter (hg.isOpen j)) (fun q hq ↦ ?_)
      fun q hq ↦ ?_
    · rw [frequently_nhds_iff]
      intro W hqW hW
      obtain ⟨z, hz, hz0⟩ := hg.exists_ne_zero j (W ∩ V j) inter_subset_right
        (hW.inter (hg.isOpen j)) ⟨q, hqW, hq.2⟩
      exact ⟨z, hz.1, hz0⟩
    have hqΩ := hf.subset_domain i hq.1
    obtain ⟨N, hN, hfin⟩ := hm.locallyFinite q hqΩ
    have hs : {Y : irreducibleComponents Ω (⋃ i, {z ∈ U i | f i z = 0}) | q ∈ Y.val}.Finite :=
      hfin.subset fun Y hY ↦ ⟨q, hY, mem_of_mem_nhds hN⟩
    choose e he using fun Y ↦ (hm.irreducible Y).isAnalyticHypersurface.exists_isReducedEquation hqΩ
    have hloc : ∀ {W : Set E}, W ∈ 𝓝 q → ∀ Y : irreducibleComponents Ω _,
        IsReducedEquation (Y.val ∩ W) q (e Y) := fun hW Y ↦ (he Y).congr_set <| by
      filter_upwards [hW] with z hz using (and_iff_left hz).symm
    have hU := (hf.isOpen i).mem_nhds hq.1
    have hV := (hg.isOpen j).mem_nhds hq.2
    obtain ⟨a, ha, ha0, hfa⟩ := (hmf i).local_form q hq.1 hs.toFinset
      (fun Y ↦ by simp [hq.1]) e fun Y _ ↦ hloc hU Y
    obtain ⟨b, hb, hb0, hgb⟩ := (hmg j).local_form q hq.2 hs.toFinset
      (fun Y ↦ by simp [hq.2]) e fun Y _ ↦ hloc hV Y
    refine ⟨fun z ↦ a z * (b z)⁻¹, ha.fun_mul (hb.fun_inv hb0),
      mul_ne_zero ha0 (inv_ne_zero hb0), ?_⟩
    filter_upwards [hfa, hgb, hb.continuousAt.eventually_ne hb0] with z h1 h2 h3
    rw [h1, h2, mul_assoc, inv_mul_cancel_left₀ h3]

end Tesi.Cousin
