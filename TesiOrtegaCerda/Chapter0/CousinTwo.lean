/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import TesiOrtegaCerda.Chapter0.Principal
public import TesiOrtegaCerda.Chapter0.Splitting
public import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction

/-!
# The second Cousin problem in the bidisc, and Theorem 1.3

Cousin's method: the problem is solved near small compact products, the solutions are merged with
the splitting of holomorphic functions, and the solutions on an exhaustion of the bidisc are glued
with the first Cousin problem.

## Implementation notes

* SIMPLIFICATION: the thesis obtains the second Cousin problem from `H²(Ω, ℤ) = 0`. It uses it only
  in the bidisc, where Cousin's original method suffices.
* NOTEBOOK: Theorem 1.3 is stated for divisors given by a Cousin datum. That an analytic set of pure
  dimension `1` has reduced local equations is not formalized.
-/

open Set Metric Complex Filter
open scoped Topology

public noncomputable section

namespace Tesi.Cousin

universe v

variable {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ι → ℂ × ℂ → ℂ}

/-- The data of a second Cousin problem in the bidisc. -/
private structure IsCocycle (U : ι → Set (ℂ × ℂ)) (f : ι → ι → ℂ × ℂ → ℂ) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  iUnion_eq : ⋃ i, U i = (ZB.bidisc : Set (ℂ × ℂ))
  isUnitOn : ∀ i j, IsUnitOn (f i j) (U i ∩ U j)
  symm : ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = (f j i z)⁻¹
  mul : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i j z * f j k z * f k i z = 1

/-- The problem has a solution on the open set `N`. -/
private structure IsSolOn (U : ι → Set (ℂ × ℂ)) (f : ι → ι → ℂ × ℂ → ℂ) (N : Set (ℂ × ℂ))
    (g : ι → ℂ × ℂ → ℂ) : Prop where
  isUnitOn : ∀ i, IsUnitOn (g i) (U i ∩ N)
  eq_div : ∀ i j, ∀ z ∈ U i ∩ U j ∩ N, f i j z = g i z / g j z

/-- The problem is solvable on a neighbourhood of `K`. -/
private def Solved (U : ι → Set (ℂ × ℂ)) (f : ι → ι → ℂ × ℂ → ℂ) (K : Set (ℂ × ℂ)) : Prop :=
  ∃ (N : Set (ℂ × ℂ)) (g : ι → ℂ × ℂ → ℂ),
    IsOpen N ∧ K ⊆ N ∧ N ⊆ (ZB.bidisc : Set (ℂ × ℂ)) ∧ IsSolOn U f N g

private theorem solved_empty : Solved U f ∅ :=
  ⟨∅, fun _ _ ↦ 1, isOpen_empty, empty_subset _, empty_subset _,
    fun _ ↦ ⟨differentiableOn_const 1, fun _ _ ↦ one_ne_zero⟩, fun _ _ _ hz ↦ hz.2.elim⟩

/-- A compact set contained in a set of the cover is solved. -/
private theorem solved_of_subset (h : IsCocycle U f) {K : Set (ℂ × ℂ)} {k : ι} (hK : K ⊆ U k) :
    Solved U f K := by
  refine ⟨U k, fun i ↦ f i k, h.isOpen k, hK, h.iUnion_eq ▸ subset_iUnion U k,
    fun i ↦ h.isUnitOn i k, fun i j z hz ↦ ?_⟩
  have h1 := h.mul i j k z hz
  rw [h.symm k i z ⟨hz.2, hz.1.1⟩, mul_inv_eq_one₀ ((h.isUnitOn i k).2 z ⟨hz.1.1, hz.2⟩)] at h1
  rw [eq_div_iff ((h.isUnitOn j k).2 z ⟨hz.1.2, hz.2⟩), h1]

/-- The quotient of two solutions of the problem does not depend on the index: it is a unit. -/
private theorem exists_quotient (h : IsCocycle U f) {N₁ N₂ : Set (ℂ × ℂ)}
    {g₁ g₂ : ι → ℂ × ℂ → ℂ} (h₁ : IsSolOn U f N₁ g₁) (h₂ : IsSolOn U f N₂ g₂)
    (hN₁ : IsOpen N₁) (hN₂ : IsOpen N₂) (hN : N₁ ⊆ (ZB.bidisc : Set (ℂ × ℂ))) :
    ∃ q : ℂ × ℂ → ℂ, IsUnitOn q (N₁ ∩ N₂) ∧
      ∀ i, ∀ z ∈ U i ∩ (N₁ ∩ N₂), g₁ i z = q z * g₂ i z := by
  classical
  have hex : ∀ z ∈ N₁ ∩ N₂, ∃ i, z ∈ U i := fun z hz ↦
    mem_iUnion.1 (h.iUnion_eq.symm ▸ hN hz.1)
  let q : ℂ × ℂ → ℂ := fun z ↦
    if hz : ∃ i, z ∈ U i then g₁ hz.choose z / g₂ hz.choose z else 1
  have hq : ∀ i, ∀ z ∈ U i ∩ (N₁ ∩ N₂), q z = g₁ i z / g₂ i z := by
    intro i z hz
    have hz' : ∃ i, z ∈ U i := ⟨i, hz.1⟩
    simp only [q, dite_eq_left hz']
    set j := hz'.choose
    have hj : z ∈ U j := hz'.choose_spec
    have e1 := h₁.eq_div j i z ⟨⟨hj, hz.1⟩, hz.2.1⟩
    have e2 := h₂.eq_div j i z ⟨⟨hj, hz.1⟩, hz.2.2⟩
    have n1 := (h₁.isUnitOn i).2 z ⟨hz.1, hz.2.1⟩
    have n2 := (h₂.isUnitOn i).2 z ⟨hz.1, hz.2.2⟩
    have m2 := (h₂.isUnitOn j).2 z ⟨hj, hz.2.2⟩
    rw [e1, div_eq_div_iff n1 n2] at e2
    rw [div_eq_div_iff m2 n2]
    exact e2.trans (mul_comm _ _)
  have hq0 : ∀ z ∈ N₁ ∩ N₂, q z ≠ 0 := fun z hz ↦ by
    obtain ⟨i, hi⟩ := hex z hz
    rw [hq i z ⟨hi, hz⟩]
    exact div_ne_zero ((h₁.isUnitOn i).2 z ⟨hi, hz.1⟩) ((h₂.isUnitOn i).2 z ⟨hi, hz.2⟩)
  refine ⟨q, ⟨?_, hq0⟩, fun i z hz ↦ ?_⟩
  · have : N₁ ∩ N₂ = ⋃ i, U i ∩ (N₁ ∩ N₂) := by
      rw [← iUnion_inter, h.iUnion_eq, inter_eq_right.2 (inter_subset_left.trans hN)]
    rw [this]
    refine DifferentiableOn.iUnion_of_isOpen (fun i ↦ ?_)
      fun i ↦ (h.isOpen i).inter (hN₁.inter hN₂)
    have d1 : DifferentiableOn ℂ (g₁ i) (U i ∩ (N₁ ∩ N₂)) :=
      (h₁.isUnitOn i).1.mono fun z hz ↦ ⟨hz.1, hz.2.1⟩
    have d2 : DifferentiableOn ℂ (g₂ i) (U i ∩ (N₁ ∩ N₂)) :=
      (h₂.isUnitOn i).1.mono fun z hz ↦ ⟨hz.1, hz.2.2⟩
    have n2 : ∀ z ∈ U i ∩ (N₁ ∩ N₂), g₂ i z ≠ 0 := fun z hz ↦
      (h₂.isUnitOn i).2 z ⟨hz.1, hz.2.2⟩
    exact (d1.mul (d2.inv n2)).congr fun z hz ↦ (hq i z hz).trans (div_eq_mul_inv _ _)
  · rw [hq i z hz, div_mul_cancel₀ _ ((h₂.isUnitOn i).2 z ⟨hz.1, hz.2.2⟩)]

/-- A solution multiplied by the exponential of a holomorphic function is a solution. -/
private theorem IsSolOn.mul_exp {N M : Set (ℂ × ℂ)} {g : ι → ℂ × ℂ → ℂ} (hg : IsSolOn U f N g)
    (hMN : M ⊆ N) {k : ℂ × ℂ → ℂ} (hk : DifferentiableOn ℂ k M) :
    IsSolOn U f M fun i z ↦ g i z * exp (k z) where
  isUnitOn i := ⟨((hg.isUnitOn i).1.mono (inter_subset_inter_right _ hMN)).mul
    (hk.mono inter_subset_right).cexp,
    fun z hz ↦ mul_ne_zero ((hg.isUnitOn i).2 z ⟨hz.1, hMN hz.2⟩) (exp_ne_zero _)⟩
  eq_div i j z hz := by
    rw [mul_div_mul_right _ _ (exp_ne_zero _)]
    exact hg.eq_div i j z ⟨hz.1, hMN hz.2⟩

private theorem IsSolOn.mono {N M : Set (ℂ × ℂ)} {g : ι → ℂ × ℂ → ℂ} (hg : IsSolOn U f N g)
    (hMN : M ⊆ N) : IsSolOn U f M g where
  isUnitOn i := ⟨(hg.isUnitOn i).1.mono (inter_subset_inter_right _ hMN),
    fun z hz ↦ (hg.isUnitOn i).2 z ⟨hz.1, hMN hz.2⟩⟩
  eq_div i j z hz := hg.eq_div i j z ⟨hz.1, hMN hz.2⟩

/-- Two solutions that agree on the overlap give a solution on the union. -/
private theorem exists_isSolOn_union {N M : Set (ℂ × ℂ)} {g₁ g₂ : ι → ℂ × ℂ → ℂ}
    (hU : ∀ i, IsOpen (U i)) (hN : IsOpen N) (hM : IsOpen M) (h₁ : IsSolOn U f N g₁)
    (h₂ : IsSolOn U f M g₂) (he : ∀ i, ∀ z ∈ U i ∩ (N ∩ M), g₁ i z = g₂ i z) :
    ∃ g, IsSolOn U f (N ∪ M) g := by
  classical
  let g : ι → ℂ × ℂ → ℂ := fun i z ↦ if z ∈ N then g₁ i z else g₂ i z
  have hg₁ : ∀ i, EqOn (g i) (g₁ i) (U i ∩ N) := fun i z hz ↦ ite_eq_left hz.2
  have hg₂ : ∀ i, EqOn (g i) (g₂ i) (U i ∩ M) := fun i z hz ↦ by
    by_cases hzN : z ∈ N
    · exact (ite_eq_left hzN).trans (he i z ⟨hz.1, hzN, hz.2⟩)
    · exact ite_eq_right hzN
  refine ⟨g, fun i ↦ ⟨?_, fun z hz ↦ ?_⟩, fun i j z hz ↦ ?_⟩
  · rw [inter_union_distrib_left]
    exact ((h₁.isUnitOn i).1.congr (hg₁ i)).union_of_isOpen
      ((h₂.isUnitOn i).1.congr (hg₂ i)) ((hU i).inter hN) ((hU i).inter hM)
  · rcases hz.2 with hz2 | hz2
    · rw [hg₁ i ⟨hz.1, hz2⟩]; exact (h₁.isUnitOn i).2 z ⟨hz.1, hz2⟩
    · rw [hg₂ i ⟨hz.1, hz2⟩]; exact (h₂.isUnitOn i).2 z ⟨hz.1, hz2⟩
  · rcases hz.2 with hz2 | hz2
    · rw [hg₁ i ⟨hz.1.1, hz2⟩, hg₁ j ⟨hz.1.2, hz2⟩]; exact h₁.eq_div i j z ⟨hz.1, hz2⟩
    · rw [hg₂ i ⟨hz.1.1, hz2⟩, hg₂ j ⟨hz.1.2, hz2⟩]; exact h₂.eq_div i j z ⟨hz.1, hz2⟩

/-- **Merging** of solutions on two compact products with the same second factor. -/
private theorem solved_union (h : IsCocycle U f) {A₁ A₂ B : Set ℂ} (hA₁ : IsCompact A₁)
    (hA₂ : IsCompact A₂) (hB : IsCompact B) (cA₁ : Convex ℝ A₁) (cA₂ : Convex ℝ A₂)
    (cB : Convex ℝ B) (h₁ : Solved U f (A₁ ×ˢ B)) (h₂ : Solved U f (A₂ ×ˢ B)) :
    Solved U f ((A₁ ∪ A₂) ×ˢ B) := by
  obtain ⟨N₁, g₁, hN₁, hK₁, hb₁, hg₁⟩ := h₁
  obtain ⟨N₂, g₂, hN₂, hK₂, hb₂, hg₂⟩ := h₂
  obtain ⟨δ₁, hδ₁, hs₁⟩ := (hA₁.prod hB).exists_thickening_subset_open hN₁ hK₁
  obtain ⟨δ₂, hδ₂, hs₂⟩ := (hA₂.prod hB).exists_thickening_subset_open hN₂ hK₂
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hprod : ∀ A : Set ℂ, thickening δ A ×ˢ thickening δ B ⊆ thickening δ (A ×ˢ B) := by
    rintro A ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨a', ha', da⟩ := mem_thickening_iff.1 ha
    obtain ⟨b', hb', db⟩ := mem_thickening_iff.1 hb
    exact mem_thickening_iff.2 ⟨(a', b'), ⟨ha', hb'⟩, by rw [Prod.dist_eq]; exact max_lt da db⟩
  set D₁ := thickening δ A₁
  set D₂ := thickening δ A₂
  set W := thickening δ B
  have hM₁ : D₁ ×ˢ W ⊆ N₁ := (hprod A₁).trans ((thickening_mono (min_le_left _ _) _).trans hs₁)
  have hM₂ : D₂ ×ˢ W ⊆ N₂ := (hprod A₂).trans ((thickening_mono (min_le_right _ _) _).trans hs₂)
  have hM₁o : IsOpen (D₁ ×ˢ W) := isOpen_thickening.prod isOpen_thickening
  have hM₂o : IsOpen (D₂ ×ˢ W) := isOpen_thickening.prod isOpen_thickening
  have hg₁' := hg₁.mono hM₁
  have hg₂' := hg₂.mono hM₂
  obtain ⟨q, hq, hqg⟩ := exists_quotient h hg₁' hg₂' hM₁o hM₂o (hM₁.trans hb₁)
  have hI : D₁ ×ˢ W ∩ D₂ ×ˢ W = (D₁ ∩ D₂) ×ˢ W := by rw [prod_inter_prod, inter_self]
  rw [hI] at hq hqg
  have hIo : IsOpen ((D₁ ∩ D₂) ×ˢ W) :=
    (isOpen_thickening.inter isOpen_thickening).prod isOpen_thickening
  have hIc : Convex ℝ ((D₁ ∩ D₂) ×ˢ W) :=
    ((cA₁.thickening δ).inter (cA₂.thickening δ)).prod (cB.thickening δ)
  obtain ⟨L, hL, hLq⟩ := COC.exists_log_of_convex hIo hIc hq.1 hq.2
  obtain ⟨k₁, k₂, M₁, M₂, hMo₁, hMo₂, hKM₁, hKM₂, hMD₁, hMD₂, hk₁, hk₂, hk⟩ :=
    exists_splitting (D₁ := D₁) (D₂ := D₂) (W := W) isOpen_thickening isOpen_thickening
      isOpen_thickening hA₁ hA₂ hB (self_subset_thickening hδ _) (self_subset_thickening hδ _)
      (self_subset_thickening hδ _) hL
  have s₁ := hg₁'.mul_exp hMD₁ hk₁.fun_neg
  have s₂ := hg₂'.mul_exp hMD₂ hk₂.fun_neg
  obtain ⟨g, hg⟩ := exists_isSolOn_union h.isOpen hMo₁ hMo₂ s₁ s₂ fun i z hz ↦ by
    have hz1 := hMD₁ hz.2.1
    have hz2 := hMD₂ hz.2.2
    have hzI : z ∈ (D₁ ∩ D₂) ×ˢ W := ⟨⟨hz1.1, hz2.1⟩, hz1.2⟩
    rw [hqg i z ⟨hz.1, hzI⟩, ← hLq z hzI, hk z hz.2, mul_right_comm, ← exp_add, mul_comm]
    congr 2; ring
  refine ⟨M₁ ∪ M₂, g, hMo₁.union hMo₂, ?_,
    union_subset (hMD₁.trans (hM₁.trans hb₁)) (hMD₂.trans (hM₂.trans hb₂)), hg⟩
  rw [union_prod]
  exact union_subset_union hKM₁ hKM₂

/-- The exchange of the two variables. -/
private theorem isCocycle_swap (h : IsCocycle U f) :
    IsCocycle (fun i ↦ Prod.swap ⁻¹' U i) fun i j z ↦ f i j z.swap := by
  have hs : Differentiable ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) := differentiable_snd.prodMk
    differentiable_fst
  refine ⟨fun i ↦ (h.isOpen i).preimage continuous_swap, ?_,
    fun i j ↦ ⟨(h.isUnitOn i j).1.comp hs.differentiableOn fun _ hz ↦ hz,
      fun z hz ↦ (h.isUnitOn i j).2 _ hz⟩,
    fun i j z hz ↦ h.symm i j _ hz, fun i j k z hz ↦ h.mul i j k _ hz⟩
  rw [← preimage_iUnion, h.iUnion_eq]
  ext z
  exact and_comm

private theorem solved_swap {K : Set (ℂ × ℂ)}
    (hK : Solved (fun i ↦ Prod.swap ⁻¹' U i) (fun i j z ↦ f i j z.swap) (Prod.swap ⁻¹' K)) :
    Solved U f K := by
  obtain ⟨N, g, hN, hKN, hNb, hg⟩ := hK
  have hs : Differentiable ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) := differentiable_snd.prodMk
    differentiable_fst
  refine ⟨Prod.swap ⁻¹' N, fun i z ↦ g i z.swap, hN.preimage continuous_swap,
    fun z hz ↦ hKN (show z.swap.swap ∈ K by simpa using hz), fun z hz ↦ ?_,
    fun i ↦ ⟨(hg.isUnitOn i).1.comp hs.differentiableOn fun z hz ↦ ?_,
      fun z hz ↦ (hg.isUnitOn i).2 _ ?_⟩, fun i j z hz ↦ ?_⟩
  · have := hNb hz
    exact ⟨this.2, this.1⟩
  · exact ⟨by simpa using hz.1, hz.2⟩
  · exact ⟨by simpa using hz.1, hz.2⟩
  · have := hg.eq_div i j z.swap ⟨by simpa using hz.1, hz.2⟩
    simpa using this

private theorem solved_union_right (h : IsCocycle U f) {A B₁ B₂ : Set ℂ} (hA : IsCompact A)
    (hB₁ : IsCompact B₁) (hB₂ : IsCompact B₂) (cA : Convex ℝ A) (cB₁ : Convex ℝ B₁)
    (cB₂ : Convex ℝ B₂) (h₁ : Solved U f (A ×ˢ B₁)) (h₂ : Solved U f (A ×ˢ B₂)) :
    Solved U f (A ×ˢ (B₁ ∪ B₂)) := by
  have key : ∀ B : Set ℂ, Solved U f (A ×ˢ B) →
      Solved (fun i ↦ Prod.swap ⁻¹' U i) (fun i j z ↦ f i j z.swap) (B ×ˢ A) := by
    intro B hB
    refine solved_swap (U := fun i ↦ Prod.swap ⁻¹' U i) (f := fun i j z ↦ f i j z.swap) ?_
    simpa only [← preimage_comp, Prod.swap_swap_eq, preimage_id, preimage_swap_prod,
      Prod.swap_swap] using hB
  refine solved_swap ?_
  rw [preimage_swap_prod]
  exact solved_union (isCocycle_swap h) hB₁ hB₂ hA cB₁ cB₂ cA (key _ h₁) (key _ h₂)

/-! ### Bisection -/

/-- The closed rectangle `[a, b] × [c, d]` of the plane. -/
private def rect (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d

private theorem isCompact_inter_rect {A : Set ℂ} (hA : IsCompact A) (a b c d : ℝ) :
    IsCompact (A ∩ rect a b c d) :=
  hA.inter_right (isClosed_Icc.reProdIm isClosed_Icc)

private theorem convex_inter_rect {A : Set ℂ} (hA : Convex ℝ A) (a b c d : ℝ) :
    Convex ℝ (A ∩ rect a b c d) :=
  hA.inter (((convex_Icc a b).linear_preimage reLm).inter ((convex_Icc c d).linear_preimage imLm))

private theorem inter_rect_union_re (A : Set ℂ) {a m b c d : ℝ} (h1 : a ≤ m) (h2 : m ≤ b) :
    A ∩ rect a m c d ∪ A ∩ rect m b c d = A ∩ rect a b c d := by
  rw [← inter_union_distrib_left]
  congr 1
  rw [rect, rect, rect, ← Icc_union_Icc_eq_Icc h1 h2]
  ext z
  simp only [mem_union, mem_reProdIm]
  tauto

private theorem inter_rect_union_im (A : Set ℂ) {a b c m d : ℝ} (h1 : c ≤ m) (h2 : m ≤ d) :
    A ∩ rect a b c m ∪ A ∩ rect a b m d = A ∩ rect a b c d := by
  rw [← inter_union_distrib_left]
  congr 1
  rw [rect, rect, rect, ← Icc_union_Icc_eq_Icc h1 h2]
  ext z
  simp only [mem_union, mem_reProdIm]
  tauto

/-- The compact set cut out of `A × B` by the closed box with corners `l` and `u`. -/
private def cell (A B : Set ℂ) (l u : Fin 4 → ℝ) : Set (ℂ × ℂ) :=
  (A ∩ rect (l 0) (u 0) (l 1) (u 1)) ×ˢ (B ∩ rect (l 2) (u 2) (l 3) (u 3))

/-- If the sixteen halves of a box are solved, the box is solved. -/
private theorem solved_cell_of_halves (h : IsCocycle U f) {A B : Set ℂ} (hA : IsCompact A)
    (hB : IsCompact B) (cA : Convex ℝ A) (cB : Convex ℝ B) (J : BoxIntegral.Box (Fin 4))
    (hs : ∀ s, Solved U f (cell A B (J.splitCenterBox s).lower (J.splitCenterBox s).upper)) :
    Solved U f (cell A B J.lower J.upper) := by
  classical
  let m : Fin 4 → ℝ := fun i ↦ (J.lower i + J.upper i) / 2
  have hlm : ∀ i, J.lower i ≤ m i := fun i ↦ by
    have := J.lower_le_upper i; simp only [m]; linarith
  have hmu : ∀ i, m i ≤ J.upper i := fun i ↦ by
    have := J.lower_le_upper i; simp only [m]; linarith
  let lo : Bool → Fin 4 → ℝ := fun b i ↦ cond b (m i) (J.lower i)
  let hi : Bool → Fin 4 → ℝ := fun b i ↦ cond b (J.upper i) (m i)
  have hQ : ∀ b0 b1 b2 b3 : Bool, Solved U f
      ((A ∩ rect (lo b0 0) (hi b0 0) (lo b1 1) (hi b1 1)) ×ˢ
        (B ∩ rect (lo b2 2) (hi b2 2) (lo b3 3) (hi b3 3))) := by
    intro b0 b1 b2 b3
    let b : Fin 4 → Bool := ![b0, b1, b2, b3]
    have hl : (J.splitCenterBox {i | b i = true}).lower = fun i ↦ lo (b i) i := by
      funext i
      cases hb : b i <;> simp [BoxIntegral.Box.splitCenterBox, Set.piecewise, hb, lo, m]
    have hu : (J.splitCenterBox {i | b i = true}).upper = fun i ↦ hi (b i) i := by
      funext i
      cases hb : b i <;> simp [BoxIntegral.Box.splitCenterBox, Set.piecewise, hb, hi, m]
    have := hs {i | b i = true}
    rw [hl, hu] at this
    exact this
  -- merge in the four coordinates, one after the other
  have h3 : ∀ b0 b1 b2 : Bool, Solved U f
      ((A ∩ rect (lo b0 0) (hi b0 0) (lo b1 1) (hi b1 1)) ×ˢ
        (B ∩ rect (lo b2 2) (hi b2 2) (J.lower 3) (J.upper 3))) := by
    intro b0 b1 b2
    rw [← inter_rect_union_im B (hlm 3) (hmu 3)]
    exact solved_union_right h (isCompact_inter_rect hA ..) (isCompact_inter_rect hB ..)
      (isCompact_inter_rect hB ..) (convex_inter_rect cA ..) (convex_inter_rect cB ..)
      (convex_inter_rect cB ..) (hQ b0 b1 b2 false) (hQ b0 b1 b2 true)
  have h2 : ∀ b0 b1 : Bool, Solved U f
      ((A ∩ rect (lo b0 0) (hi b0 0) (lo b1 1) (hi b1 1)) ×ˢ
        (B ∩ rect (J.lower 2) (J.upper 2) (J.lower 3) (J.upper 3))) := by
    intro b0 b1
    rw [← inter_rect_union_re B (hlm 2) (hmu 2)]
    exact solved_union_right h (isCompact_inter_rect hA ..) (isCompact_inter_rect hB ..)
      (isCompact_inter_rect hB ..) (convex_inter_rect cA ..) (convex_inter_rect cB ..)
      (convex_inter_rect cB ..) (h3 b0 b1 false) (h3 b0 b1 true)
  have h1 : ∀ b0 : Bool, Solved U f
      ((A ∩ rect (lo b0 0) (hi b0 0) (J.lower 1) (J.upper 1)) ×ˢ
        (B ∩ rect (J.lower 2) (J.upper 2) (J.lower 3) (J.upper 3))) := by
    intro b0
    rw [← inter_rect_union_im A (hlm 1) (hmu 1)]
    exact solved_union h (isCompact_inter_rect hA ..) (isCompact_inter_rect hA ..)
      (isCompact_inter_rect hB ..) (convex_inter_rect cA ..) (convex_inter_rect cA ..)
      (convex_inter_rect cB ..) (h2 b0 false) (h2 b0 true)
  rw [cell, ← inter_rect_union_re A (hlm 0) (hmu 0)]
  exact solved_union h (isCompact_inter_rect hA ..) (isCompact_inter_rect hA ..)
    (isCompact_inter_rect hB ..) (convex_inter_rect cA ..) (convex_inter_rect cA ..)
    (convex_inter_rect cB ..) (h1 false) (h1 true)

/-- The problem is solved near each compact convex product in the bidisc. -/
private theorem solved_prod (h : IsCocycle U f) {A B : Set ℂ} (hA : IsCompact A)
    (hB : IsCompact B) (cA : Convex ℝ A) (cB : Convex ℝ B) (hAd : A ⊆ ball 0 1)
    (hBd : B ⊆ ball 0 1) : Solved U f (A ×ˢ B) := by
  let I : BoxIntegral.Box (Fin 4) := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  have hsq : ∀ C : Set ℂ, C ⊆ ball 0 1 → C ∩ rect (-1) 1 (-1) 1 = C := fun C hC ↦ by
    refine inter_eq_left.2 fun z hz ↦ ?_
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hC hz)
    exact ⟨abs_le.1 ((abs_re_le_norm z).trans h1.le), abs_le.1 ((abs_im_le_norm z).trans h1.le)⟩
  have key : Solved U f (cell A B I.lower I.upper) := by
    refine BoxIntegral.Box.subbox_induction_on' (p := fun J ↦ Solved U f (cell A B J.lower J.upper))
      I (fun J _ hs ↦ solved_cell_of_halves h hA hB cA cB J hs) fun z _ ↦ ?_
    let Φ : (Fin 4 → ℝ) → ℂ × ℂ := fun y ↦ (⟨y 0, y 1⟩, ⟨y 2, y 3⟩)
    have hΦ : Continuous Φ := by
      have : ∀ i j : Fin 4, Continuous fun y : Fin 4 → ℝ ↦ (⟨y i, y j⟩ : ℂ) := fun i j ↦ by
        simp only [Complex.mk_eq_add_mul_I]; fun_prop
      exact (this 0 1).prodMk (this 2 3)
    have hV : ∃ V : Set (ℂ × ℂ), IsOpen V ∧ Φ z ∈ V ∧
        ∀ K ⊆ V, K ⊆ A ×ˢ B → Solved U f K := by
      by_cases hz : Φ z ∈ A ×ˢ B
      · have : Φ z ∈ ⋃ i, U i := h.iUnion_eq.symm ▸ ⟨hAd hz.1, hBd hz.2⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 this
        exact ⟨U k, h.isOpen k, hk, fun K hK _ ↦ solved_of_subset h hK⟩
      · refine ⟨(A ×ˢ B)ᶜ, (hA.prod hB).isClosed.isOpen_compl, hz, fun K hK hK' ↦ ?_⟩
        have : K = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hK hx (hK' hx)
        exact this ▸ solved_empty
    obtain ⟨V, hVo, hzV, hVs⟩ := hV
    refine ⟨Φ ⁻¹' V, mem_nhdsWithin_of_mem_nhds ((hVo.preimage hΦ).mem_nhds hzV),
      fun J _ _ _ hJ _ ↦ hVs _ ?_ (prod_mono inter_subset_left inter_subset_left)⟩
    rintro ⟨a, b⟩ ⟨⟨-, ha⟩, -, hb⟩
    have hy : (![a.re, a.im, b.re, b.im] : Fin 4 → ℝ) ∈ BoxIntegral.Box.Icc J := by
      rw [BoxIntegral.Box.Icc_def]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      exacts [ha.1.1, ha.2.1, hb.1.1, hb.2.1, ha.1.2, ha.2.2, hb.1.2, hb.2.2]
    exact hJ hy
  have e : cell A B I.lower I.upper = A ×ˢ B := by
    simp only [cell, I, hsq A hAd, hsq B hBd]
  exact e ▸ key

/-! ### The exhaustion -/

/-- The first Cousin problem for the cover by an exhaustion glues solutions on the pieces that
differ by exponentials. -/
private theorem glue_exhaustion (hU : ∀ i, IsOpen (U i))
    (hUΩ : ⋃ i, U i = (ZB.bidisc : Set (ℂ × ℂ))) {P : ℕ → Set (ℂ × ℂ)}
    (hP : ∀ n, IsOpen (P n)) (hPm : Monotone P) (hPΩ : ⋃ n, P n = (ZB.bidisc : Set (ℂ × ℂ)))
    {G : ℕ → ι → ℂ × ℂ → ℂ} (hG : ∀ n, IsSolOn U f (P n) (G n)) {H : ℕ → ℂ × ℂ → ℂ}
    (hH : ∀ n, DifferentiableOn ℂ (H n) (P n))
    (hGH : ∀ n i, ∀ z ∈ U i ∩ P n, G (n + 1) i z = exp (H n z) * G n i z) :
    ∃ g : ι → ℂ × ℂ → ℂ, (∀ i, IsUnitOn (g i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = g i z / g j z := by
  classical
  let S : ℕ → ℂ × ℂ → ℂ := fun n z ↦ ∑ j ∈ Finset.range n, H j z
  have hS : ∀ m n, m ≤ n → DifferentiableOn ℂ (fun z ↦ S n z - S m z) (P m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      refine (ih.add ((hH n).mono (hPm hmn))).congr fun z _ ↦ ?_
      simp only [S, Finset.sum_range_succ, Pi.add_apply]; ring
  have hGS : ∀ m n, m ≤ n → ∀ i, ∀ z ∈ U i ∩ P m, G n i z = exp (S n z - S m z) * G m i z := by
    intro m n hmn i z hz
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [hGH n i z ⟨hz.1, hPm hmn hz.2⟩, ih, ← mul_assoc, ← exp_add]
      simp only [S, Finset.sum_range_succ]; congr 2; ring
  obtain ⟨k, hk, hkS⟩ := theorem1_2_bidisc.{0} ℕ P (fun m n z ↦ S m z - S n z) hP hPΩ (fun m n ↦ by
      rcases le_total m n with hmn | hmn
      · exact ((hS m n hmn).neg.congr fun z _ ↦ by simp).mono inter_subset_left
      · exact (hS n m hmn).mono inter_subset_right)
    (fun m n z _ ↦ by ring) (fun m n l z _ ↦ by ring)
  have hkey : ∀ m n i, ∀ z ∈ U i, z ∈ P m → z ∈ P n →
      G m i z * exp (-k m z) = G n i z * exp (-k n z) := by
    have aux : ∀ m n, m ≤ n → ∀ i, ∀ z ∈ U i, z ∈ P m → z ∈ P n →
        G m i z * exp (-k m z) = G n i z * exp (-k n z) := by
      intro m n hmn i z hi hm hn
      rw [hGS m n hmn i z ⟨hi, hm⟩, mul_right_comm, ← exp_add, mul_comm]
      congr 2
      linear_combination hkS m n z ⟨hm, hn⟩
    intro m n i z hi hm hn
    rcases le_total m n with hmn | hmn
    exacts [aux m n hmn i z hi hm hn, (aux n m hmn i z hi hn hm).symm]
  have hex : ∀ z ∈ (ZB.bidisc : Set (ℂ × ℂ)), ∃ n, z ∈ P n := fun z hz ↦ mem_iUnion.1 (hPΩ ▸ hz)
  have hUs : ∀ i, U i ⊆ (ZB.bidisc : Set (ℂ × ℂ)) := fun i ↦ hUΩ ▸ subset_iUnion U i
  let N : ℂ × ℂ → ℕ := fun z ↦ if hz : ∃ n, z ∈ P n then hz.choose else 0
  have hN : ∀ z ∈ (ZB.bidisc : Set (ℂ × ℂ)), z ∈ P (N z) := fun z hz ↦ by
    simp only [N, dite_eq_left (hex z hz)]; exact (hex z hz).choose_spec
  let g : ι → ℂ × ℂ → ℂ := fun i z ↦ G (N z) i z * exp (-k (N z) z)
  have hg : ∀ n i, ∀ z ∈ U i ∩ P n, g i z = G n i z * exp (-k n z) := fun n i z hz ↦
    hkey _ _ i z hz.1 (hN z (hUs i hz.1)) hz.2
  refine ⟨g, fun i ↦ ⟨?_, fun z hz ↦ ?_⟩, fun i j z hz ↦ ?_⟩
  · have : U i = ⋃ n, U i ∩ P n := by rw [← inter_iUnion, hPΩ, inter_eq_left.2 (hUs i)]
    rw [this]
    exact DifferentiableOn.iUnion_of_isOpen (fun n ↦ (((hG n).isUnitOn i).1.mul
      ((hk n).mono inter_subset_right).neg.cexp).congr (hg n i)) fun n ↦ (hU i).inter (hP n)
  · exact mul_ne_zero (((hG _).isUnitOn i).2 z ⟨hz, hN z (hUs i hz)⟩) (exp_ne_zero _)
  · rw [(hG _).eq_div i j z ⟨hz, hN z (hUs i hz.1)⟩]
    simp only [g]
    rw [mul_div_mul_right _ _ (exp_ne_zero _)]

/-- The second Cousin problem is always solvable in the bidisc. -/
theorem cousinTwo_bidisc : CousinTwo.{0, v} (ZB.bidisc : Set (ℂ × ℂ)) := by
  intro ι U f hU hUΩ hf hs hm
  have h : IsCocycle U f := ⟨hU, hUΩ, hf, hs, hm⟩
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2)
  have hr1 : ∀ n, r n < 1 := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 2) := by positivity
    simp only [r]; linarith
  have hrm : Monotone r := fun a b hab ↦ by
    simp only [r]; gcongr
  have hbd : (ZB.bidisc : Set (ℂ × ℂ)) = ball 0 1 := (COC.ball_zero_eq_prod 1).symm
  have hsol : ∀ n, ∃ g, IsSolOn U f (ball 0 (r n)) g := fun n ↦ by
    have hsub : closedBall (0 : ℂ) (r n) ⊆ ball 0 1 := closedBall_subset_ball (hr1 n)
    obtain ⟨N, g, -, hK, -, hg⟩ := solved_prod h (isCompact_closedBall (0 : ℂ) (r n))
      (isCompact_closedBall 0 (r n)) (convex_closedBall _ _) (convex_closedBall _ _) hsub hsub
    rw [closedBall_prod_same] at hK
    exact ⟨g, hg.mono (ball_subset_closedBall.trans hK)⟩
  choose G hG using hsol
  have hPb : ∀ n, ball (0 : ℂ × ℂ) (r n) ⊆ (ZB.bidisc : Set (ℂ × ℂ)) := fun n ↦
    hbd ▸ ball_subset_ball (hr1 n).le
  have hstep : ∀ n, ∃ H : ℂ × ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (r n)) ∧
      ∀ i, ∀ z ∈ U i ∩ ball 0 (r n), G (n + 1) i z = exp (H z) * G n i z := by
    intro n
    have hmono : ball (0 : ℂ × ℂ) (r n) ⊆ ball 0 (r (n + 1)) :=
      ball_subset_ball (hrm n.le_succ)
    obtain ⟨q, hq, hqG⟩ := exists_quotient h (hG (n + 1)) (hG n) isOpen_ball isOpen_ball
      (hPb _)
    rw [inter_eq_right.2 hmono] at hq hqG
    obtain ⟨H, hH, hHq⟩ := COC.exists_log_of_convex isOpen_ball (convex_ball _ _) hq.1 hq.2
    exact ⟨H, hH, fun i z hz ↦ by rw [hqG i z hz, hHq z hz.2]⟩
  choose H hH hGH using hstep
  refine glue_exhaustion hU hUΩ (P := fun n ↦ ball 0 (r n)) (fun _ ↦ isOpen_ball)
    (fun a b hab ↦ ball_subset_ball (hrm hab)) ?_ hG hH hGH
  refine Subset.antisymm (iUnion_subset hPb) fun z hz ↦ ?_
  rw [hbd, mem_ball_zero_iff] at hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
  refine mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 ?_⟩
  have : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) := by gcongr; norm_num
  simp only [r]
  linarith

/-- **Theorem 1.3** in the bidisc: every divisor, given by a Cousin datum, is principal. The thesis
states it for an analytic set `X` of pure dimension `1`; that `X` has reduced local equations, which
form a Cousin datum, is not formalized. -/
theorem theorem1_3_bidisc {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ℂ × ℂ → ℂ}
    (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) :
    IsPrincipal (ZB.bidisc : Set (ℂ × ℂ)) U f :=
  theorem1_1 cousinTwo_bidisc hf

end Tesi.Cousin
