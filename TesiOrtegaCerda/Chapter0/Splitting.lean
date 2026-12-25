/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.CousinOne
public import CharpentierOrtegaCerda.Laurent.Log

/-!
# Cousin's method: splitting and merging in the bidisc

To solve the second Cousin problem in the bidisc without cohomology: a holomorphic function near
the overlap of two compact products splits as a difference (solving `∂̄u = ω` near a compact
product), and therefore two solutions of the multiplicative problem can be merged.
-/

open Set Metric Complex Filter
open scoped ContDiff Manifold ComplexConjugate Topology

public noncomputable section

namespace Tesi.Cousin

universe v

/-- A real-linear map on `Fin 2 → ℂ` that is antilinear and vanishes on the basis is zero. -/
private theorem eq_zero_of_single (L : (Fin 2 → ℂ) →L[ℝ] ℂ) (hI : ∀ v, L (I • v) = -I * L v)
    (h : ∀ j, L (Pi.single j 1) = 0) : L = 0 := by
  have h1 : ∀ (j) (c : ℂ), L (Pi.single j c) = 0 := fun j c ↦ by
    have : (Pi.single j c : Fin 2 → ℂ) = c.re • (Pi.single j 1 : Fin 2 → ℂ) +
        c.im • (I • (Pi.single j 1 : Fin 2 → ℂ)) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [this, map_add, map_smul, map_smul, hI, h]; simp
  ext v
  rw [← Finset.univ_sum_single v, map_sum]
  simp [h1]

private theorem dbarForm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : E → ℂ}
    {z : E} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : E) :
    dbarForm (fun x ↦ a x - b x) z v = dbarForm a z v - dbarForm b z v := by
  have h := (ha.hasFDerivAt.sub hb.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun x ↦ a x - b x) z = fderiv ℝ a z - fderiv ℝ b z := h
  simp only [dbarForm_apply, h', sub_apply]
  ring

private theorem dbarForm_eq_zero_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a : E → ℂ} {z : E} (ha : DifferentiableAt ℂ a z) (v : E) :
    dbarForm a z v = 0 := by
  have h := (ha.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [dbarForm_apply, h]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  linear_combination (fderiv ℂ a z v / 2) * I_sq

/-- Two smooth functions on `P × W` and `Q × W` whose difference is holomorphic on the overlap can
be corrected, near a compact product, by one smooth function so that both become holomorphic. -/
private theorem exists_correction {P Q W : Set ℂ} (hP : IsOpen P) (hQ : IsOpen Q) (hW : IsOpen W)
    {a b : (Fin 2 → ℂ) → ℂ} (ha : ContDiffOn ℝ ∞ a (univ.pi ![P, W]))
    (hb : ContDiffOn ℝ ∞ b (univ.pi ![Q, W]))
    (hab : DifferentiableOn ℂ (fun w ↦ a w - b w) (univ.pi ![P ∩ Q, W]))
    {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L) (hKP : K ⊆ P ∪ Q) (hLW : L ⊆ W) :
    ∃ (u : (Fin 2 → ℂ) → ℂ) (O : Set (Fin 2 → ℂ)), IsOpen O ∧ univ.pi ![K, L] ⊆ O ∧
      O ⊆ univ.pi ![P ∪ Q, W] ∧
      DifferentiableOn ℂ (fun w ↦ a w - u w) (O ∩ univ.pi ![P, W]) ∧
      DifferentiableOn ℂ (fun w ↦ b w - u w) (O ∩ univ.pi ![Q, W]) := by
  classical
  have hopen : ∀ {X : Set ℂ}, IsOpen X → IsOpen (univ.pi ![X, W]) := fun hX ↦
    isOpen_set_pi finite_univ fun i _ ↦ by fin_cases i <;> assumption
  have hmem : ∀ {X : Set ℂ} {w : Fin 2 → ℂ}, w ∈ univ.pi ![X, W] ↔ w 0 ∈ X ∧ w 1 ∈ W := by
    intro X w
    simp [Fin.forall_fin_two]
  let η : (Fin 2 → ℂ) → (Fin 2 → ℂ) →L[ℝ] ℂ := fun w ↦
    if w 0 ∈ P then dbarForm a w else dbarForm b w
  have hηa : EqOn η (dbarForm a) (univ.pi ![P, W]) := fun w hw ↦ by
    simp [η, (hmem.1 hw).1]
  have hηb : EqOn η (dbarForm b) (univ.pi ![Q, W]) := fun w hw ↦ by
    by_cases hP0 : w 0 ∈ P
    swap
    · simp [η, hP0]
    have hw' : w ∈ univ.pi ![P ∩ Q, W] := hmem.2 ⟨⟨hP0, (hmem.1 hw).1⟩, (hmem.1 hw).2⟩
    have haw : DifferentiableAt ℝ a w :=
      (ha.contDiffAt ((hopen hP).mem_nhds (hmem.2 ⟨hP0, (hmem.1 hw).2⟩))).differentiableAt
        (by simp)
    have hbw : DifferentiableAt ℝ b w :=
      (hb.contDiffAt ((hopen hQ).mem_nhds hw)).differentiableAt (by simp)
    rw [hηa (hmem.2 ⟨hP0, (hmem.1 hw).2⟩)]
    ext v
    refine sub_eq_zero.1 ?_
    rw [← dbarForm_sub haw hbw]
    exact dbarForm_eq_zero_of_differentiableAt
      (hab.differentiableAt ((hopen (hP.inter hQ)).mem_nhds hw')) v
  -- near each point, `η` is `∂̄` of a smooth function
  have hloc : ∀ w ∈ univ.pi ![P ∪ Q, W], ∃ (g : (Fin 2 → ℂ) → ℂ) (s : Set (Fin 2 → ℂ)),
      IsOpen s ∧ w ∈ s ∧ ContDiffOn ℝ ∞ g s ∧ EqOn η (dbarForm g) s := fun w hw ↦ by
    obtain ⟨h0 | h0, h1⟩ := hmem.1 hw
    · exact ⟨a, _, hopen hP, hmem.2 ⟨h0, h1⟩, ha, hηa⟩
    · exact ⟨b, _, hopen hQ, hmem.2 ⟨h0, h1⟩, hb, hηb⟩
  have hηs : ContDiffOn ℝ ∞ η (univ.pi ![P ∪ Q, W]) := fun w hw ↦ by
    obtain ⟨g, s, hs, hws, hg, he⟩ := hloc w hw
    exact (((contDiffOn_dbarForm hs hg).congr he).contDiffAt (hs.mem_nhds hws)).contDiffWithinAt
  have hcl : ∀ w ∈ univ.pi ![P ∪ Q, W], ∀ i j : Fin 2,
      TauCeti.conjWirtingerDeriv (fun y ↦ η y (Pi.single j 1)) w (Pi.single i 1) =
        TauCeti.conjWirtingerDeriv (fun y ↦ η y (Pi.single i 1)) w (Pi.single j 1) := by
    intro w hw i j
    obtain ⟨g, s, hs, hws, hg, he⟩ := hloc w hw
    have hd : DifferentiableAt ℝ η w :=
      (hηs.contDiffAt ((hopen (hP.union hQ)).mem_nhds hw)).differentiableAt (by simp)
    have hap : ∀ x v : Fin 2 → ℂ, fderiv ℝ (fun y ↦ η y x) w v = fderiv ℝ η w v x := by
      intro x v
      rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const x w)).fderiv]
      simp
    have hη' : fderiv ℝ η w = fderiv ℝ (dbarForm g) w :=
      (he.eventuallyEq_of_mem (hs.mem_nhds hws)).fderiv_eq
    have := dbarForm_closed hs hg hws (Pi.single i 1) (Pi.single j 1)
    simp only [TauCeti.conjWirtingerDeriv_apply, hap, hη', smul_eq_mul]
    rw [this]
  have hKc : ∀ i, IsCompact ((![K, L] : Fin 2 → Set ℂ) i) := fun i ↦ by
    fin_cases i <;> assumption
  have hKU : ∀ i, (![K, L] : Fin 2 → Set ℂ) i ⊆ (![P ∪ Q, W] : Fin 2 → Set ℂ) i := fun i ↦ by
    fin_cases i <;> assumption
  obtain ⟨u, hu⟩ := TauCeti.exists_contDiffAt_conjWirtingerDeriv_apply_single_eventually_eq_of_pi
    (U := ![P ∪ Q, W]) (fun i ↦ by fin_cases i; exacts [hP.union hQ, hW])
    (f := fun j y ↦ η y (Pi.single j 1)) (fun j ↦ hηs.clm_apply contDiffOn_const) hcl hKc hKU
  obtain ⟨O, hO, hKO, hOu⟩ := eventually_nhdsSet_iff_exists.1 hu
  have key : ∀ (g : (Fin 2 → ℂ) → ℂ) (X : Set ℂ), IsOpen X → X ⊆ P ∪ Q →
      ContDiffOn ℝ ∞ g (univ.pi ![X, W]) → EqOn η (dbarForm g) (univ.pi ![X, W]) →
      DifferentiableOn ℂ (fun w ↦ g w - u w) (O ∩ univ.pi ![P ∪ Q, W] ∩ univ.pi ![X, W]) := by
    intro g X hX _ hg he w hw
    obtain ⟨⟨hwO, -⟩, hwX⟩ := hw
    have hgw : DifferentiableAt ℝ g w :=
      (hg.contDiffAt ((hopen hX).mem_nhds hwX)).differentiableAt (by simp)
    have huw : DifferentiableAt ℝ u w := (hOu w hwO).1.differentiableAt (by simp)
    refine (differentiableAt_of_dbarForm_eq_zero (hgw.sub huw) fun v ↦ ?_).differentiableWithinAt
    have h0 : dbarForm (fun x ↦ g x - u x) w = 0 := by
      refine eq_zero_of_single _ (dbarForm_smul_I _ _) fun j ↦ ?_
      have := (hOu w hwO).2 j
      rw [TauCeti.conjWirtingerDeriv_apply] at this
      rw [dbarForm_sub hgw huw, ← he hwX, dbarForm_apply u, sub_eq_zero]
      simp only [smul_eq_mul] at this
      rw [← this]; ring
    exact congrArg (fun T ↦ T v) h0
  refine ⟨u, O ∩ univ.pi ![P ∪ Q, W], hO.inter (hopen (hP.union hQ)),
    subset_inter hKO fun w hw ↦ ?_, inter_subset_right,
    key a P hP subset_union_left ha hηa, key b Q hQ subset_union_right hb hηb⟩
  exact fun i _ ↦ hKU i (hw i (mem_univ i))

/-- **Splitting** of a holomorphic function on `(D₁ ∩ D₂) × W` near the compact product
`(A₁ ∪ A₂) × B`. -/
theorem exists_splitting {D₁ D₂ W A₁ A₂ B : Set ℂ} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hW : IsOpen W) (hA₁ : IsCompact A₁) (hA₂ : IsCompact A₂) (hB : IsCompact B) (h₁ : A₁ ⊆ D₁)
    (h₂ : A₂ ⊆ D₂) (hBW : B ⊆ W) {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h ((D₁ ∩ D₂) ×ˢ W)) :
    ∃ (k₁ k₂ : ℂ × ℂ → ℂ) (N₁ N₂ : Set (ℂ × ℂ)), IsOpen N₁ ∧ IsOpen N₂ ∧ A₁ ×ˢ B ⊆ N₁ ∧
      A₂ ×ˢ B ⊆ N₂ ∧ N₁ ⊆ D₁ ×ˢ W ∧ N₂ ⊆ D₂ ×ˢ W ∧ DifferentiableOn ℂ k₁ N₁ ∧
      DifferentiableOn ℂ k₂ N₂ ∧ ∀ z ∈ N₁ ∩ N₂, h z = k₁ z - k₂ z := by
  classical
  obtain ⟨P, hP, hAP, hPD, -⟩ := exists_open_between_and_isCompact_closure hA₁ hD₁ h₁
  obtain ⟨Q, hQ, hAQ, hQD, -⟩ := exists_open_between_and_isCompact_closure hA₂ hD₂ h₂
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    (s := closure Q \ D₁) (t := closure P \ D₂) (isClosed_closure.sdiff hD₁)
    (isClosed_closure.sdiff hD₂)
    (disjoint_left.2 fun x hx hx' ↦ hx.2 (hPD hx'.1))
  have hχ : ContDiff ℝ ∞ (fun x ↦ (χ x : ℂ)) :=
    ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 χ.contMDiff)
  have hhs : ∀ z ∈ (D₁ ∩ D₂) ×ˢ W, ContDiffAt ℝ ∞ h z := fun z hz ↦
    ((DifferentiableOn.analyticOnNhd_of_finiteDimensional hh
      ((hD₁.inter hD₂).prod hW) z hz).contDiffAt).restrict_scalars ℝ
  let v₁ : ℂ × ℂ → ℂ := fun z ↦ if z.1 ∈ D₂ then (1 - (χ z.1 : ℂ)) * h z else 0
  let v₂ : ℂ × ℂ → ℂ := fun z ↦ if z.1 ∈ D₁ then -(χ z.1 : ℂ) * h z else 0
  have hv₁ : ∀ z ∈ P ×ˢ W, ContDiffAt ℝ ∞ v₁ z := fun z hz ↦ by
    by_cases hz2 : z.1 ∈ D₂
    · have hz' : z ∈ (D₁ ∩ D₂) ×ˢ W := ⟨⟨hPD (subset_closure hz.1), hz2⟩, hz.2⟩
      have h1 : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ ↦ (1 - (χ y.1 : ℂ)) * h y) z :=
        (contDiffAt_const.sub (hχ.contDiffAt.comp z contDiffAt_fst)).mul (hhs z hz')
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hD₂.preimage continuous_fst).mem_nhds hz2] with y hy
      exact ite_eq_left hy
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have := eventually_nhdsSet_iff_forall.1 hχ1 z.1 ⟨subset_closure hz.1, hz2⟩
      filter_upwards [continuous_fst.continuousAt.eventually this] with y hy
      simp [v₁, hy]
  have hv₂ : ∀ z ∈ Q ×ˢ W, ContDiffAt ℝ ∞ v₂ z := fun z hz ↦ by
    by_cases hz1 : z.1 ∈ D₁
    · have hz' : z ∈ (D₁ ∩ D₂) ×ˢ W := ⟨⟨hz1, hQD (subset_closure hz.1)⟩, hz.2⟩
      have h1 : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ ↦ -(χ y.1 : ℂ) * h y) z :=
        (hχ.contDiffAt.comp z contDiffAt_fst).neg.mul (hhs z hz')
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hD₁.preimage continuous_fst).mem_nhds hz1] with y hy
      exact ite_eq_left hy
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have := eventually_nhdsSet_iff_forall.1 hχ0 z.1 ⟨subset_closure hz.1, hz1⟩
      filter_upwards [continuous_fst.continuousAt.eventually this] with y hy
      simp [v₂, hy]
  have hsub : ∀ z, z.1 ∈ P → z.1 ∈ Q → v₁ z - v₂ z = h z := fun z hzP hzQ ↦ by
    simp only [v₁, v₂, ite_eq_left (hQD (subset_closure hzQ)),
      ite_eq_left (hPD (subset_closure hzP))]
    ring
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let eR : (Fin 2 → ℂ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℝ ℂ
  have hmem : ∀ (X : Set ℂ) (w : Fin 2 → ℂ), w ∈ univ.pi ![X, W] ↔ e w ∈ X ×ˢ W := by
    intro X w
    simp only [mem_univ_pi, Fin.forall_fin_two]; rfl
  have hva : ∀ (v : ℂ × ℂ → ℂ) (X : Set ℂ), (∀ z ∈ X ×ˢ W, ContDiffAt ℝ ∞ v z) →
      ContDiffOn ℝ ∞ (fun w ↦ v (e w)) (univ.pi ![X, W]) := fun v X hv w hw ↦
    ((hv _ ((hmem X w).1 hw)).comp w eR.contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨u, O, hO, hKO, -, ha, hb⟩ := exists_correction hP hQ hW (hva v₁ P hv₁)
    (hva v₂ Q hv₂) (by
      intro w hw
      have hw' := (hmem _ w).1 hw
      have hz' : e w ∈ (D₁ ∩ D₂) ×ˢ W :=
        ⟨⟨hPD (subset_closure hw'.1.1), hQD (subset_closure hw'.1.2)⟩, hw'.2⟩
      have hhe := (hh.differentiableAt (((hD₁.inter hD₂).prod hW).mem_nhds hz')).comp w
        e.differentiableAt
      refine (hhe.congr_of_eventuallyEq ?_).differentiableWithinAt
      have : IsOpen (e ⁻¹' ((P ∩ Q) ×ˢ W)) := ((hP.inter hQ).prod hW).preimage e.continuous
      filter_upwards [this.mem_nhds hw'] with y hy
      exact hsub _ hy.1.1 hy.1.2)
    (hA₁.union hA₂) hB (union_subset_union hAP hAQ) hBW
  have hfin : ∀ (v : ℂ × ℂ → ℂ) (X : Set ℂ),
      DifferentiableOn ℂ (fun w ↦ v (e w) - u w) (O ∩ univ.pi ![X, W]) →
      DifferentiableOn ℂ (fun z ↦ v z - u (e.symm z)) (e.symm ⁻¹' O ∩ X ×ˢ W) := by
    intro v X hv
    have hmaps : MapsTo e.symm (e.symm ⁻¹' O ∩ X ×ˢ W) (O ∩ univ.pi ![X, W]) := fun z hz ↦
      ⟨hz.1, (hmem X _).2 (by rw [e.apply_symm_apply]; exact hz.2)⟩
    refine (hv.comp e.symm.differentiable.differentiableOn hmaps).congr fun z _ ↦ ?_
    simp
  have hsubN : ∀ (A X : Set ℂ), A ⊆ X → A ⊆ A₁ ∪ A₂ → A ×ˢ B ⊆ e.symm ⁻¹' O ∩ X ×ˢ W := by
    intro A X hAX hA z hz
    refine ⟨hKO ?_, hAX hz.1, hBW hz.2⟩
    intro i _
    fin_cases i
    exacts [hA hz.1, hz.2]
  have hOo : IsOpen (e.symm ⁻¹' O) := hO.preimage e.symm.continuous
  refine ⟨fun z ↦ v₁ z - u (e.symm z), fun z ↦ v₂ z - u (e.symm z), e.symm ⁻¹' O ∩ P ×ˢ W,
    e.symm ⁻¹' O ∩ Q ×ˢ W, hOo.inter (hP.prod hW), hOo.inter (hQ.prod hW),
    hsubN A₁ P hAP subset_union_left, hsubN A₂ Q hAQ subset_union_right,
    fun z hz ↦ ⟨hPD (subset_closure hz.2.1), hz.2.2⟩,
    fun z hz ↦ ⟨hQD (subset_closure hz.2.1), hz.2.2⟩, hfin v₁ P ha, hfin v₂ Q hb,
    fun z hz ↦ ?_⟩
  rw [← hsub z hz.1.2.1 hz.2.2.1]
  ring

end Tesi.Cousin
