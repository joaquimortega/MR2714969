/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Points
public import TesiOrtegaCerda.Chapter0.Components.Divisor

/-!
# Every Cousin datum has a divisor

The divisor of a Cousin datum is formed by the irreducible components of its zero set, with their
multiplicities (`IsCousinDatum.exists_isDivisor`).
-/

open Set Metric Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type v} {Ω : Set E} {U : ι → Set E} {f : ι → E → ℂ}

/-- **The local form** of the datum at a point of its zero set. -/
private lemma local_form [FiniteDimensional ℂ E] (hf : IsCousinDatum Ω U f) {i : ι} {p : E}
    (hp : p ∈ U i) (hpX : p ∈ zeroSet U f)
    {s : Finset (irreducibleComponents Ω (zeroSet U f))} (hs : ∀ Y, Y ∈ s ↔ p ∈ Y.val)
    {g : irreducibleComponents Ω (zeroSet U f) → E → ℂ}
    (hg : ∀ Y ∈ s, IsReducedEquation (Y.val ∩ U i) p (g Y)) :
    ∃ h : E → ℂ, AnalyticAt ℂ h p ∧ h p ≠ 0 ∧
      f i =ᶠ[𝓝 p] fun z ↦ h z * ∏ Y ∈ s, g Y z ^ compMult U f Y := by
  have hX := hf.isAnalyticHypersurface
  set N : Set E := {w | w ∈ U i ∧
    (∀ Y : irreducibleComponents Ω (zeroSet U f), w ∈ Y.val → p ∈ Y.val) ∧
    ∀ Y ∈ s, IsReducedEquation (Y.val ∩ U i) w (g Y)}
  have hN : N ∈ 𝓝 p := by
    have h1 : ∀ᶠ w in 𝓝 p, ∀ Y ∈ s, IsReducedEquation (Y.val ∩ U i) w (g Y) :=
      (eventually_all_finset s).2 fun Y hY ↦ (hg Y hY).eventually
    filter_upwards [(hf.isOpen i).mem_nhds hp,
      eventually_mem_of_mem hX (hf.subset_domain i hp), h1] with w h2 h3 h4
    exact ⟨h2, h3, h4⟩
  have hNi : N ⊆ U i := fun w hw ↦ hw.1
  have hNΩ : N ⊆ Ω := hNi.trans (hf.subset_domain i)
  obtain ⟨L⟩ := exists_localModel hX hpX hN
  obtain ⟨A⟩ := nonempty_equations (Ω := Ω) L
  obtain ⟨a, ha, ha0, hfa⟩ := A.exists_unit hf hNΩ hNi (fun w hw ↦ hw.2.1)
    (fun Y hY ↦ (hs Y).2 hY)
  have hQ : ∀ Y ∈ s, ∃ c : E → ℂ, AnalyticAt ℂ c p ∧ c p ≠ 0 ∧
      (fun w ↦ A.Q Y (L.coord w)) =ᶠ[𝓝 p] fun w ↦ c w * g Y w := fun Y hY ↦
    A.exists_eq_unit_mul hf hNΩ hNi (mem_of_mem_nhds hN) Y fun w hw ↦ hw.2.2 Y hY
  choose! c hc hc0 hQc using hQ
  have hco : Tendsto L.coord (𝓝 p) (𝓝 0) := L.coord_self ▸ L.continuous_coord.tendsto p
  have haa : AnalyticAt ℂ (fun w ↦ a (L.coord w)) p :=
    ha.comp_of_eq (L.analyticAt_coord _) L.coord_self
  refine ⟨fun w ↦ a (L.coord w) * ∏ Y ∈ s, c Y w ^ compMult U f Y,
    haa.fun_mul (s.analyticAt_fun_prod fun Y hY ↦ (hc Y hY).fun_pow _),
    mul_ne_zero (by rwa [L.coord_self])
      (Finset.prod_ne_zero_iff.2 fun Y hY ↦ pow_ne_zero _ (hc0 Y hY)), ?_⟩
  filter_upwards [hco.eventually hfa, (eventually_all_finset s).2 hQc] with w h1 h2
  rw [L.chart_coord] at h1
  rw [h1, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun Y hY ↦ by rw [h2 Y hY, mul_pow])

/-- **Every Cousin datum has a divisor** `(X_k, m_k)`: the `X_k` are the irreducible components of
its zero set, and each `f_i` defines the divisor in `U_i`. -/
theorem IsCousinDatum.exists_isDivisor [FiniteDimensional ℂ E] {ι : Type v} {Ω : Set E}
    {U : ι → Set E} {f : ι → E → ℂ} (hf : IsCousinDatum Ω U f) :
    ∃ m : irreducibleComponents Ω (⋃ i, {z ∈ U i | f i z = 0}) → ℕ,
      IsDivisor Ω Subtype.val m ∧
        ∀ i, DefinesDivisor (U i) (fun Y ↦ Y.val ∩ U i) m (f i) := by
  change ∃ m : irreducibleComponents Ω (zeroSet U f) → ℕ, _
  have hX := hf.isAnalyticHypersurface
  obtain ⟨hirr, hfin, hunion⟩ := irreducibleComponents_spec hX
  have hsub : ∀ Y : irreducibleComponents Ω (zeroSet U f), Y.val ⊆ zeroSet U f := fun Y ↦
    (subset_sUnion_of_mem Y.property).trans_eq hunion
  have hdiv : IsDivisor Ω (Subtype.val : irreducibleComponents Ω (zeroSet U f) → Set E)
      (compMult U f) := by
    refine ⟨fun Y ↦ hirr _ Y.property, Subtype.val_injective, fun p hp ↦ ?_,
      fun Y ↦ hf.one_le_mult (compPoint_mem Y)⟩
    obtain ⟨V, hV, h⟩ := hfin p hp
    exact ⟨V, hV, (h.preimage Subtype.val_injective.injOn).subset fun Y hY ↦ ⟨Y.property, hY⟩⟩
  refine ⟨compMult U f, hdiv, fun i ↦ definesDivisor_of_local_form (fun Y ↦ ?_) (fun p hp ↦ ?_)
    hdiv.one_le (hf.differentiableOn i) fun p hp s hs g hg ↦ ?_⟩
  · exact (hirr _ Y.property).isAnalyticHypersurface.inter (hf.isOpen i) (hf.subset_domain i)
  · obtain ⟨V, hV, h⟩ := hdiv.locallyFinite p (hf.subset_domain i hp)
    exact h.subset fun Y hY ↦ ⟨p, hY.1, mem_of_mem_nhds hV⟩
  · have hs' : ∀ Y, Y ∈ s ↔ p ∈ Y.val := fun Y ↦ (hs Y).trans (and_iff_left hp)
    by_cases hpX : p ∈ zeroSet U f
    · exact local_form hf hp hpX hs' hg
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun Y hY ↦ hpX (hsub Y ((hs' Y).1 hY))
    refine ⟨f i, hf.analyticAt hp, fun h ↦ hpX ((hf.mem_zeroSet_iff hp).2 h), ?_⟩
    simp [hs0]

end Tesi.Cousin
