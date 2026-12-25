/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs

/-!
# Theorem 1.1: if the second Cousin problem is solvable, every divisor is principal
-/

open Set

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function holomorphic in an open `W ⊆ U i` that is `1` where `f i ≠ 0` is `1` in `W`. -/
private theorem eq_one_of_ne_zero {Ω : Set E} {ι : Type v} {U : ι → Set E} {f : ι → E → ℂ}
    (hf : IsCousinDatum Ω U f) (i : ι) (W : Set E) (hW : IsOpen W) (hWU : W ⊆ U i) (G : E → ℂ)
    (hG : DifferentiableOn ℂ G W) (h1 : ∀ z ∈ W, f i z ≠ 0 → G z = 1) : ∀ z ∈ W, G z = 1 := by
  intro z hz
  by_contra hne
  have hopen : IsOpen (W ∩ G ⁻¹' {1}ᶜ) :=
    hG.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  obtain ⟨w, hw, hw0⟩ := hf.exists_ne_zero i _ (inter_subset_left.trans hWU) hopen ⟨z, hz, hne⟩
  exact hw.2 (h1 w hw.1 hw0)

/-- **Theorem 1.1**: if the second Cousin problem is always solvable, every divisor is
principal. -/
theorem theorem1_1 {Ω : Set E} (h : CousinTwo.{u, v} Ω) {ι : Type v} {U : ι → Set E}
    {f : ι → E → ℂ} (hf : IsCousinDatum Ω U f) : IsPrincipal Ω U f := by
  classical
  choose g hg hgf using hf.sameDivisorOn
  have key := eq_one_of_ne_zero hf
  have hU := hf.isOpen
  obtain ⟨G, hG, hGg⟩ := h ι U g hU hf.iUnion_eq hg (fun i j z hz ↦ by
      have := key i (U i ∩ U j) ((hU i).inter (hU j)) inter_subset_left
        (fun z ↦ g i j z * g j i z) ((hg i j).1.mul ((hg j i).1.mono (inter_comm _ _).le))
        (fun z hz h0 ↦ mul_right_cancel₀ h0 (by
          rw [mul_assoc, ← hgf j i z hz.symm, ← hgf i j z hz, one_mul])) z hz
      exact eq_inv_of_mul_eq_one_left this)
    (fun i j k z hz ↦ key i (U i ∩ U j ∩ U k) (((hU i).inter (hU j)).inter (hU k))
        (inter_subset_left.trans inter_subset_left) (fun z ↦ g i j z * g j k z * g k i z)
        ((((hg i j).1.mono (s := U i ∩ U j ∩ U k) fun z hz ↦ hz.1).mul
          ((hg j k).1.mono (s := U i ∩ U j ∩ U k) fun z hz ↦ ⟨hz.1.2, hz.2⟩)).mul
          ((hg k i).1.mono (s := U i ∩ U j ∩ U k) fun z hz ↦ ⟨hz.2, hz.1.1⟩))
        (fun z hz h0 ↦ mul_right_cancel₀ h0 (by
          rw [mul_assoc, ← hgf k i z ⟨hz.2, hz.1.1⟩, mul_assoc, ← hgf j k z ⟨hz.1.2, hz.2⟩,
            ← hgf i j z hz.1, one_mul])) z hz)
  let F : E → ℂ := fun z ↦ if hz : ∃ i, z ∈ U i then f hz.choose z / G hz.choose z else 0
  have hF : ∀ i, ∀ z ∈ U i, F z = (G i z)⁻¹ * f i z := fun i z hz ↦ by
    have hz' : ∃ i, z ∈ U i := ⟨i, hz⟩
    simp only [F, dite_eq_left hz']
    have h1 := hz'.choose_spec
    rw [hgf _ i z ⟨h1, hz⟩, hGg _ i z ⟨h1, hz⟩]
    have := (hG _).2 z h1
    field_simp
  have hu : ∀ i, IsUnitOn (fun z ↦ (G i z)⁻¹) (U i) := fun i ↦
    ⟨(hG i).1.inv (hG i).2, fun z hz ↦ inv_ne_zero ((hG i).2 z hz)⟩
  refine ⟨F, ?_, fun i ↦ ⟨_, hu i, hF i⟩⟩
  rw [← hf.iUnion_eq]
  exact DifferentiableOn.iUnion_of_isOpen
    (fun i ↦ ((hu i).1.mul (hf.differentiableOn i)).congr (hF i)) hU

end Tesi.Cousin
