/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Singular.Defs

/-!
# Affine singular simplices

Blueprint `M50_GeneralData.md`, F5: a 1-cochain which is a cocycle on the simplices of a convex set
has a primitive there, along affine simplices.
-/

open Set Convexity

public noncomputable section

namespace Tesi.Cousin

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The image of a face is in the image of the simplex. -/
lemma range_singularFace {n : ℕ} (i : Fin (n + 2)) (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) :
    range (singularFace i σ) ⊆ range σ := by
  rintro _ ⟨w, rfl⟩
  exact ⟨_, rfl⟩

/-- The coboundary of a function on the points: its value at the end minus that at the origin. -/
lemma singularCoboundary_zero (g : C(StdSimplex ℝ (Fin 1), X) → ℤ)
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    singularCoboundary g σ = g (singularFace 0 σ) - g (singularFace 1 σ) :=
  (Fin.sum_univ_two _).trans (by simp [sub_eq_add_neg])

/-- The coboundary of a function on the 1-simplices. -/
lemma singularCoboundary_one (g : C(StdSimplex ℝ (Fin 2), X) → ℤ) (σ : C(StdSimplex ℝ (Fin 3), X)) :
    singularCoboundary g σ =
      g (singularFace 0 σ) - g (singularFace 1 σ) + g (singularFace 2 σ) :=
  (Fin.sum_univ_three _).trans (by simp [sub_eq_add_neg])

/-- The coboundary at `σ` depends only on the values at the faces of `σ`. -/
lemma singularCoboundary_congr {n : ℕ} {g g' : C(StdSimplex ℝ (Fin (n + 1)), X) → ℤ}
    {σ : C(StdSimplex ℝ (Fin (n + 2)), X)}
    (h : ∀ i, g (singularFace i σ) = g' (singularFace i σ)) :
    singularCoboundary g σ = singularCoboundary g' σ :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}

/-- The affine simplex with vertices `p` in a convex set `C ⊆ Ω`. -/
def affineSimplex {C : Set E} (hC : Convex ℝ C) (hCΩ : C ⊆ Ω) {n : ℕ} (p : Fin (n + 1) → E)
    (hp : ∀ i, p i ∈ C) : C(StdSimplex ℝ (Fin (n + 1)), Ω) where
  toFun w := ⟨∑ i, w.weights i • p i, hCΩ (hC.sum_mem (fun i _ ↦ w.nonneg i)
    w.total_of_fintype fun i _ ↦ hp i)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ ↦ ?_) _
    have : Continuous fun w : StdSimplex ℝ (Fin (n + 1)) ↦ w.weights i := by fun_prop
    exact this.smul continuous_const

/-- An affine simplex stays in the convex set of its vertices. -/
lemma range_affineSimplex {C : Set E} (hC : Convex ℝ C) (hCΩ : C ⊆ Ω) {n : ℕ} (p : Fin (n + 1) → E)
    (hp : ∀ i, p i ∈ C) : range (affineSimplex hC hCΩ p hp) ⊆ (↑) ⁻¹' C := by
  rintro _ ⟨w, rfl⟩
  exact hC.sum_mem (fun i _ ↦ w.nonneg i) w.total_of_fintype fun i _ ↦ hp i

/-- The faces of an affine simplex are affine. -/
lemma singularFace_affineSimplex {C C' : Set E} (hC : Convex ℝ C) (hCΩ : C ⊆ Ω)
    (hC' : Convex ℝ C') (hC'Ω : C' ⊆ Ω) {n : ℕ} (p : Fin (n + 2) → E)
    (hp : ∀ i, p i ∈ C) (q : Fin (n + 1) → E) (hq : ∀ i, q i ∈ C')
    (i : Fin (n + 2)) (h : ∀ j, p (i.succAbove j) = q j) :
    singularFace i (affineSimplex hC hCΩ p hp) = affineSimplex hC' hC'Ω q hq := by
  ext w
  change ∑ k, (StdSimplex.map i.succAbove w).weights k • p k = ∑ j, w.weights j • q j
  rw [← Finsupp.sum_fintype (StdSimplex.map i.succAbove w).weights (fun k t ↦ t • p k) (by simp),
    ← Finsupp.sum_fintype w.weights (fun k t ↦ t • q k) (by simp)]
  change (Finsupp.mapDomain i.succAbove w.weights).sum _ = _
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
  simp only [h]

/-- An affine simplex of dimension `0` has the constant value `p 0`. -/
lemma affineSimplex_zero {C : Set E} (hC : Convex ℝ C) (hCΩ : C ⊆ Ω) (p : Fin 1 → E)
    (hp : ∀ i, p i ∈ C)
    (w) : (affineSimplex hC hCΩ p hp w : E) = p 0 := by
  have h := w.total_of_fintype
  change ∑ i, w.weights i • p i = p 0
  rw [Fin.sum_univ_one] at h ⊢
  rw [h, one_smul]

/-- **F5.** If `φ` is a cocycle on the 2-simplices in the convex set `C`, there is `K` with
`φ([x, y]) = K(y) - K(x)` for the affine 1-simplices with vertices `x, y ∈ C`. -/
lemma exists_primitive {C : Set E} (hC : Convex ℝ C) (hCΩ : C ⊆ Ω) {a : E} (ha : a ∈ C)
    {φ : C(StdSimplex ℝ (Fin 2), Ω) → ℤ}
    (hφ : ∀ ρ : C(StdSimplex ℝ (Fin 3), Ω), range ρ ⊆ (↑) ⁻¹' C → singularCoboundary φ ρ = 0) :
    ∃ K : E → ℤ, ∀ x ∈ C, ∀ y ∈ C, ∀ (C' : Set E) (hC' : Convex ℝ C') (hC'Ω : C' ⊆ Ω)
      (hp : ∀ i, (![x, y] : Fin 2 → E) i ∈ C'),
        φ (affineSimplex hC' hC'Ω ![x, y] hp) = K y - K x := by
  classical
  have h2 : ∀ x ∈ C, ∀ i, (![a, x] : Fin 2 → E) i ∈ C := fun x hx i ↦ by
    fin_cases i <;> [exact ha; exact hx]
  refine ⟨fun x ↦ if hx : x ∈ C then φ (affineSimplex hC hCΩ ![a, x] (h2 x hx)) else 0,
    fun x hx y hy C' hC' hC'Ω hp ↦ ?_⟩
  have hq : ∀ i, (![a, x, y] : Fin 3 → E) i ∈ C := fun i ↦ by
    fin_cases i <;> [exact ha; exact hx; exact hy]
  have h1 := hφ (affineSimplex hC hCΩ ![a, x, y] hq) (range_affineSimplex _ _ _ _)
  rw [singularCoboundary_one,
    singularFace_affineSimplex hC hCΩ hC' hC'Ω _ _ ![x, y] hp 0 (by intro j; fin_cases j <;> rfl),
    singularFace_affineSimplex hC hCΩ hC hCΩ _ _ ![a, y] (h2 y hy) 1
      (by intro j; fin_cases j <;> rfl),
    singularFace_affineSimplex hC hCΩ hC hCΩ _ _ ![a, x] (h2 x hx) 2
      (by intro j; fin_cases j <;> rfl)] at h1
  simp only [dite_true, hx, hy]
  linarith

end Tesi.Cousin
