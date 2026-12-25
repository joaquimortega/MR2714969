/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Alexander.Coprime
public import TesiOrtegaCerda.Chapter0.CousinTwo
public import CharpentierOrtegaCerda.Basic
public import TauCeti.Analysis.Complex.Hartogs

/-!
# Global factorization without common factors

The local factorizations `F B_p = h A_p` of `Coprime.lean` differ by units on the intersections:
`A_p / A_q = B_p / B_q` is holomorphic without zeros outside two points, and extends to them by
Hartogs' theorem. The second Cousin problem in the bidisc gives the global pair `(A, B)`.

## Implementation notes

* SIMPLIFICATION: the second Cousin problem is applied directly to the units `A_p / A_q`, so no
  Cousin datum is needed.
-/

open Set Metric Filter Complex
open scoped Topology

public section

namespace Tesi.Alexander

/-- If `h g = 0` on an open subset of the bidisc, with `h ≢ 0` holomorphic and `g` continuous,
then `g = 0` there. -/
private lemma eq_zero_of_mul_eq_zero {h g : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWb : W ⊆ ball 0 1) (hg : ContinuousOn g W) (hhg : ∀ z ∈ W, h z * g z = 0) :
    ∀ z ∈ W, g z = 0 := by
  intro z hz
  by_contra hne
  have hev : ∀ᶠ w in 𝓝 z, g w ≠ 0 ∧ w ∈ W :=
    ((hg.continuousAt (hW.mem_nhds hz)).eventually_ne hne).and (hW.mem_nhds hz)
  obtain ⟨w, hw, hgw, hwW⟩ := ((frequently_ne_zero hh hh0 (hWb hz)).and_eventually hev).exists
  exact mul_ne_zero hw hgw (hhg w hwW)

/-- A local pair without common factors on an open subset of the bidisc. -/
private structure LocalPair (F h : ℂ × ℂ → ℂ) where
  U : Set (ℂ × ℂ)
  A : ℂ × ℂ → ℂ
  B : ℂ × ℂ → ℂ
  p : ℂ × ℂ
  isOpen : IsOpen U
  mem : p ∈ U
  subset : U ⊆ ball 0 1
  diffA : DifferentiableOn ℂ A U
  diffB : DifferentiableOn ℂ B U
  eq : ∀ z ∈ U, F z * B z = h z * A z
  ne : ∀ z ∈ U, z ≠ p → A z ≠ 0 ∨ B z ≠ 0

variable {F h : ℂ × ℂ → ℂ}

/-- The numerator of a local pair does not vanish identically near any point. -/
private lemma LocalPair.frequently_A_ne_zero (P : LocalPair F h)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0)
    {z : ℂ × ℂ} (hz : z ∈ P.U) : ∃ᶠ w in 𝓝 z, P.A w ≠ 0 := by
  intro hcon
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.eventually_nhds_iff.1
    (hcon.and (P.isOpen.mem_nhds hz))
  have hB : ∀ w ∈ W, P.B w = 0 :=
    eq_zero_of_mul_eq_zero hF hF0 hWo (fun w hw ↦ P.subset (hW w hw).2)
      (P.diffB.continuousOn.mono fun w hw ↦ (hW w hw).2) fun w hw ↦ by
        rw [P.eq w (hW w hw).2, not_not.1 (hW w hw).1, mul_zero]
  have : (𝓝[≠] z).NeBot := Module.punctured_nhds_neBot ℂ (ℂ × ℂ) z
  have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ W := nhdsWithin_le_nhds (hWo.mem_nhds hzW)
  have h2 : ∀ᶠ w in 𝓝[≠] z, w ≠ P.p := by
    by_cases hzp : z = P.p
    · rw [hzp]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzp)
  obtain ⟨w, hwW, hwp⟩ := (h1.and h2).exists
  rcases P.ne w (hW w hwW).2 hwp with h | h
  exacts [h (not_not.1 (hW w hwW).1), h (hB w hwW)]

/-- Outside the two centres, the quotient `A / A' = B / B'` is holomorphic without zeros. -/
private lemma exists_quotient_off (P Q : LocalPair F h) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g ((P.U ∩ Q.U) \ {P.p, Q.p}) ∧
      (∀ z ∈ (P.U ∩ Q.U) \ {P.p, Q.p}, P.A z = g z * Q.A z ∧ P.B z = g z * Q.B z ∧ g z ≠ 0) := by
  classical
  set V := P.U ∩ Q.U
  have hVo : IsOpen V := P.isOpen.inter Q.isOpen
  have hcross : ∀ z ∈ V, P.A z * Q.B z = Q.A z * P.B z := by
    have := eq_zero_of_mul_eq_zero hh hh0 hVo (inter_subset_left.trans P.subset)
      (g := fun z ↦ P.A z * Q.B z - Q.A z * P.B z)
      (((P.diffA.continuousOn.mono inter_subset_left).mul
        (Q.diffB.continuousOn.mono inter_subset_right)).sub
        ((Q.diffA.continuousOn.mono inter_subset_right).mul
          (P.diffB.continuousOn.mono inter_subset_left)))
      fun z hz ↦ by linear_combination P.B z * Q.eq z hz.2 - Q.B z * P.eq z hz.1
    exact fun z hz ↦ sub_eq_zero.1 (this z hz)
  set g : ℂ × ℂ → ℂ := fun z ↦ if Q.A z ≠ 0 then P.A z / Q.A z else P.B z / Q.B z
  have hmem : ∀ z ∈ V \ {P.p, Q.p}, z ∈ V ∧ z ≠ P.p ∧ z ≠ Q.p := fun z hz ↦
    ⟨hz.1, fun h ↦ hz.2 (.inl h), fun h ↦ hz.2 (.inr h)⟩
  have hgA : ∀ z ∈ V, Q.A z ≠ 0 → g z = P.A z / Q.A z := fun z _ h ↦ by simp [g, h]
  have hgB : ∀ z ∈ V, Q.B z ≠ 0 → g z = P.B z / Q.B z := fun z hz h ↦ by
    by_cases hA : Q.A z = 0
    · simp [g, hA]
    · rw [hgA z hz hA, div_eq_div_iff hA h, hcross z hz, mul_comm]
  refine ⟨g, fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;> obtain ⟨hzV, hzP, hzQ⟩ := hmem z hz
  · have key : ∀ f f' : ℂ × ℂ → ℂ, DifferentiableOn ℂ f V → DifferentiableOn ℂ f' V →
        f' z ≠ 0 → (∀ w ∈ V, f' w ≠ 0 → g w = f w / f' w) → DifferentiableAt ℂ g z := by
      intro f f' hf hf' hz0 hg
      have h1 := (hf.differentiableAt (hVo.mem_nhds hzV)).mul
        ((hf'.differentiableAt (hVo.mem_nhds hzV)).inv hz0)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hVo.mem_nhds hzV,
        (hf'.continuousOn.continuousAt (hVo.mem_nhds hzV)).eventually_ne hz0] with w hw hw0
      exact (hg w hw hw0).trans (div_eq_mul_inv _ _)
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases Q.ne z hzV.2 hzQ with h0 | h0
    · exact key P.A Q.A (P.diffA.mono inter_subset_left) (Q.diffA.mono inter_subset_right) h0 hgA
    · exact key P.B Q.B (P.diffB.mono inter_subset_left) (Q.diffB.mono inter_subset_right) h0 hgB
  · rcases Q.ne z hzV.2 hzQ with h0 | h0
    · have hA : P.A z = g z * Q.A z := by rw [hgA z hzV h0, div_mul_cancel₀ _ h0]
      have hB : P.B z = g z * Q.B z := mul_left_cancel₀ h0 (by
        rw [← hcross z hzV, hA]; ring)
      refine ⟨hA, hB, fun hg ↦ ?_⟩
      rcases P.ne z hzV.1 hzP with h | h
      exacts [h (by rw [hA, hg, zero_mul]), h (by rw [hB, hg, zero_mul])]
    · have hB : P.B z = g z * Q.B z := by rw [hgB z hzV h0, div_mul_cancel₀ _ h0]
      have hA : P.A z = g z * Q.A z := mul_right_cancel₀ h0 (by
        rw [hcross z hzV, hB]; ring)
      refine ⟨hA, hB, fun hg ↦ ?_⟩
      rcases P.ne z hzV.1 hzP with h | h
      exacts [h (by rw [hA, hg, zero_mul]), h (by rw [hB, hg, zero_mul])]

/-- Two local pairs differ by a unit on the intersection of their domains. -/
private lemma exists_transition (P Q : LocalPair F h) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ g : ℂ × ℂ → ℂ, Tesi.Cousin.IsUnitOn g (P.U ∩ Q.U) ∧
      ∀ z ∈ P.U ∩ Q.U, P.A z = g z * Q.A z ∧ P.B z = g z * Q.B z := by
  set V := P.U ∩ Q.U
  have hVo : IsOpen V := P.isOpen.inter Q.isOpen
  have hfr : 2 ≤ Module.finrank ℂ (ℂ × ℂ) := by simp
  have hfin : ({P.p, Q.p} : Set (ℂ × ℂ)).Finite := toFinite _
  obtain ⟨g, hgd, hg⟩ := exists_quotient_off P Q hh hh0
  obtain ⟨g', hg'd, hg'⟩ := exists_quotient_off Q P hh hh0
  rw [inter_comm Q.U, pair_comm Q.p] at hg'd hg'
  obtain ⟨G, hG, hGg⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_of_finite hfr hVo hfin hgd
  obtain ⟨G', hG', hGg'⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_of_finite hfr hVo hfin hg'd
  have hdense : V ⊆ closure (V \ {P.p, Q.p}) := by
    have : ∀ x : ℂ × ℂ, (𝓝[≠] x).NeBot := fun x ↦ Module.punctured_nhds_neBot ℂ (ℂ × ℂ) x
    exact (dense_univ.sdiff_finite hfin).open_subset_closure_inter hVo |>.trans
      (closure_mono fun z hz ↦ ⟨hz.1, hz.2.2⟩)
  have hGc : ContinuousOn G V := hG.continuousOn
  have hG'c : ContinuousOn G' V := hG'.continuousOn
  have hext : ∀ f f' : ℂ × ℂ → ℂ, ContinuousOn f V → ContinuousOn f' V →
      EqOn f f' (V \ {P.p, Q.p}) → EqOn f f' V := fun f f' hf hf' heq ↦
    heq.of_subset_closure hf hf' sdiff_subset hdense
  have hGG' : EqOn (fun z ↦ G z * G' z) (fun _ ↦ 1) V := by
    refine hext _ _ (hGc.mul hG'c) continuousOn_const fun z hz ↦ ?_
    have h1 := hg z hz
    have h2 := hg' z hz
    simp only [hGg hz, hGg' hz]
    rcases Q.ne z hz.1.2 (fun h ↦ hz.2 (.inr h)) with h0 | h0
    · exact mul_right_cancel₀ h0 (by
        rw [mul_comm (g z), mul_assoc, ← h1.1, ← h2.1, one_mul])
    · exact mul_right_cancel₀ h0 (by
        rw [mul_comm (g z), mul_assoc, ← h1.2.1, ← h2.2.1, one_mul])
  refine ⟨G, ⟨hG.differentiableOn, fun z hz hz0 ↦ ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have := hGG' hz
    simp [hz0] at this
  · exact hext P.A (fun z ↦ G z * Q.A z) (P.diffA.continuousOn.mono inter_subset_left)
      (hGc.mul (Q.diffA.continuousOn.mono inter_subset_right))
      (fun w hw ↦ by simp only [hGg hw]; exact (hg w hw).1) hz
  · exact hext P.B (fun z ↦ G z * Q.B z) (P.diffB.continuousOn.mono inter_subset_left)
      (hGc.mul (Q.diffB.continuousOn.mono inter_subset_right))
      (fun w hw ↦ by simp only [hGg hw]; exact (hg w hw).2.1) hz

/-- The transition units of a family of local pairs satisfy the hypotheses of the second Cousin
problem, so that the family can be corrected to a global pair. -/
private lemma exists_units_glue {ι : Type} (P : ι → LocalPair F h)
    (hcov : ⋃ i, (P i).U = ball 0 1) (hF : DifferentiableOn ℂ F (ball 0 1))
    (hF0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ g : ι → ℂ × ℂ → ℂ, (∀ i, Tesi.Cousin.IsUnitOn (g i) (P i).U) ∧
      ∀ i j, ∀ z ∈ (P i).U ∩ (P j).U,
        (P i).A z / g i z = (P j).A z / g j z ∧ (P i).B z / g i z = (P j).B z / g j z := by
  choose G hG hGAB using fun i j ↦ exists_transition (P i) (P j) hh hh0
  have key : ∀ (i : ι) (W : Set (ℂ × ℂ)), IsOpen W → W ⊆ (P i).U → ∀ u : ℂ × ℂ → ℂ,
      ContinuousOn u W → (∀ z ∈ W, (P i).A z = u z * (P i).A z) → ∀ z ∈ W, u z = 1 := by
    intro i W hW hWU u hu heq z hz
    by_contra hne
    have hev : ∀ᶠ w in 𝓝 z, u w ≠ 1 ∧ w ∈ W :=
      ((hu.continuousAt (hW.mem_nhds hz)).eventually_ne hne).and (hW.mem_nhds hz)
    obtain ⟨w, hw, hu1, hwW⟩ :=
      (((P i).frequently_A_ne_zero hF hF0 (hWU hz)).and_eventually hev).exists
    exact hu1 (mul_right_cancel₀ hw (by rw [one_mul, ← heq w hwW]))
  have hopen : ∀ i, IsOpen (P i).U := fun i ↦ (P i).isOpen
  have hb : ZB.bidisc = ball (0 : ℂ × ℂ) 1 := (COC.ball_zero_eq_prod 1).symm
  have hinv : ∀ i j, ∀ z ∈ (P i).U ∩ (P j).U, G i j z = (G j i z)⁻¹ := by
    intro i j z hz
    refine eq_inv_of_mul_eq_one_left (key i _ ((hopen i).inter (hopen j)) inter_subset_left
      (fun z ↦ G i j z * G j i z) ?_ (fun w hw ↦ ?_) z hz)
    · exact (hG i j).1.continuousOn.mul ((hG j i).1.continuousOn.mono (inter_comm _ _).le)
    · rw [mul_assoc, ← (hGAB j i w ⟨hw.2, hw.1⟩).1, ← (hGAB i j w hw).1]
  have hcoc : ∀ i j k, ∀ z ∈ (P i).U ∩ (P j).U ∩ (P k).U, G i j z * G j k z * G k i z = 1 := by
    intro i j k
    refine key i _ (((hopen i).inter (hopen j)).inter (hopen k))
      (inter_subset_left.trans inter_subset_left) _ ?_ fun w hw ↦ ?_
    · exact (((hG i j).1.continuousOn.mono inter_subset_left).mul
        ((hG j k).1.continuousOn.mono (subset_inter
          (inter_subset_left.trans inter_subset_right) inter_subset_right))).mul
        ((hG k i).1.continuousOn.mono (subset_inter inter_subset_right
          (inter_subset_left.trans inter_subset_left)))
    · rw [mul_assoc, ← (hGAB k i w ⟨hw.2, hw.1.1⟩).1, mul_assoc,
        ← (hGAB j k w ⟨hw.1.2, hw.2⟩).1, ← (hGAB i j w hw.1).1]
  obtain ⟨g, hg, hgG⟩ := Tesi.Cousin.cousinTwo_bidisc.{0} ι (fun i ↦ (P i).U) G hopen
    (hcov.trans hb.symm) hG hinv hcoc
  refine ⟨g, hg, fun i j z hz ↦ ?_⟩
  have hi := (hg i).2 z hz.1
  have hj := (hg j).2 z hz.2
  have hA := (hGAB i j z hz).1
  have hB := (hGAB i j z hz).2
  rw [hgG i j z hz] at hA hB
  constructor
  · rw [hA]; field_simp
  · rw [hB]; field_simp

/-- Two holomorphic functions of the bidisc, not identically zero, can be written without common
factors: `F B = h A`, where the common zeros of `A` and `B` are isolated. -/
theorem exists_coprime_factorization {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hF0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0)
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ A B : ℂ × ℂ → ℂ, DifferentiableOn ℂ A (ball 0 1) ∧ DifferentiableOn ℂ B (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, A z ≠ 0) ∧ (∃ z ∈ ball (0 : ℂ × ℂ) 1, B z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, F z * B z = h z * A z) ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0 := by
  classical
  have hloc : ∀ p : ball (0 : ℂ × ℂ) 1, ∃ P : LocalPair F h, P.p = p := fun p ↦ by
    obtain ⟨U, A, B, hU, hpU, hUb, hA, hB, heq, hne⟩ :=
      exists_local_coprime hF hh hF0 hh0 p.property
    exact ⟨⟨U, A, B, p, hU, hpU, hUb, hA, hB, heq, hne⟩, rfl⟩
  choose P hP using hloc
  have hmem : ∀ p : ball (0 : ℂ × ℂ) 1, (p : ℂ × ℂ) ∈ (P p).U := fun p ↦ hP p ▸ (P p).mem
  have hcov : ⋃ p, (P p).U = ball 0 1 :=
    Subset.antisymm (iUnion_subset fun p ↦ (P p).subset)
      fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hmem _⟩
  obtain ⟨g, hg, hglue⟩ := exists_units_glue P hcov hF hF0 hh hh0
  let A : ℂ × ℂ → ℂ := fun z ↦
    if hz : z ∈ ball (0 : ℂ × ℂ) 1 then (P ⟨z, hz⟩).A z / g ⟨z, hz⟩ z else 0
  let B : ℂ × ℂ → ℂ := fun z ↦
    if hz : z ∈ ball (0 : ℂ × ℂ) 1 then (P ⟨z, hz⟩).B z / g ⟨z, hz⟩ z else 0
  have hAB : ∀ p, ∀ z ∈ (P p).U, A z = (P p).A z / g p z ∧ B z = (P p).B z / g p z := by
    intro p z hz
    have hzb := (P p).subset hz
    simp only [A, B, dite_eq_left hzb]
    exact hglue _ _ z ⟨hmem ⟨z, hzb⟩, hz⟩
  have hdiff : ∀ (f : ℂ × ℂ → ℂ) (f' : ball (0 : ℂ × ℂ) 1 → ℂ × ℂ → ℂ),
      (∀ p, DifferentiableOn ℂ (f' p) (P p).U) → (∀ p, EqOn f (fun z ↦ f' p z / g p z) (P p).U) →
      DifferentiableOn ℂ f (ball 0 1) := by
    intro f f' hf' heq
    rw [← hcov]
    exact DifferentiableOn.iUnion_of_isOpen
      (fun p ↦ ((hf' p).mul ((hg p).1.inv (hg p).2)).congr fun z hz ↦
        (heq p hz).trans (div_eq_mul_inv _ _)) fun p ↦ (P p).isOpen
  have hAd : DifferentiableOn ℂ A (ball 0 1) :=
    hdiff A _ (fun p ↦ (P p).diffA) fun p z hz ↦ (hAB p z hz).1
  have hBd : DifferentiableOn ℂ B (ball 0 1) :=
    hdiff B _ (fun p ↦ (P p).diffB) fun p z hz ↦ (hAB p z hz).2
  have heq : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z * B z = h z * A z := by
    intro z hz
    have h1 := hmem ⟨z, hz⟩
    rw [(hAB _ z h1).1, (hAB _ z h1).2, ← mul_div_assoc, ← mul_div_assoc, (P _).eq z h1]
  have hiso : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0 := by
    intro p hp
    have h1 : ∀ᶠ z in 𝓝[≠] p, z ∈ (P ⟨p, hp⟩).U :=
      nhdsWithin_le_nhds ((P _).isOpen.mem_nhds (hmem ⟨p, hp⟩))
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hzp
    rw [(hAB _ z hz).1, (hAB _ z hz).2]
    have hg0 := (hg _).2 z hz
    exact ((P _).ne z hz (by rwa [hP])).imp (div_ne_zero · hg0) (div_ne_zero · hg0)
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 1 := mem_ball_self one_pos
  have hA0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, A z ≠ 0 := by
    have h1 := hmem ⟨0, h0⟩
    obtain ⟨z, hz, hzU⟩ := (((P _).frequently_A_ne_zero hF hF0 h1).and_eventually
      ((P _).isOpen.mem_nhds h1)).exists
    refine ⟨z, (P _).subset hzU, ?_⟩
    rw [(hAB _ z hzU).1]
    exact div_ne_zero hz ((hg _).2 z hzU)
  refine ⟨A, B, hAd, hBd, hA0, ?_, heq, hiso⟩
  by_contra! hB0
  obtain ⟨z, hz, hzA⟩ := hA0
  exact hzA (eq_zero_of_mul_eq_zero hh hh0 isOpen_ball subset_rfl hAd.continuousOn
    (fun w hw ↦ by rw [← heq w hw, hB0 w hw, mul_zero]) z hz)

end Tesi.Alexander
