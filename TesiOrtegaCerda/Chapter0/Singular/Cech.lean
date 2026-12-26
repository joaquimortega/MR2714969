/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.CechH2
public import TesiOrtegaCerda.Chapter0.Components.Divisor
public import TesiOrtegaCerda.Chapter0.Singular.Affine
public import TesiOrtegaCerda.Chapter0.Singular.Cochains

/-!
# Theorem 1.3 with singular cohomology

Blueprint `M50_GeneralData.md`, part F: if the singular group `H²(Ω, ℤ)` is zero, so is the Čech
group. The cover is refined by balls, and the cocycle is carried to a singular one and back.
-/

open Set Convexity Metric

public section

namespace Tesi.Cousin

universe u v

/-- The function on the simplices of dimension `0` given by a function on the points. -/
private noncomputable def onPoints {X : Type*} [TopologicalSpace X] (e : X → ℤ)
    (σ : C(StdSimplex ℝ (Fin 1), X)) : ℤ := e (σ default)

private lemma singularCoboundary_onPoints {X : Type*} [TopologicalSpace X] (e : X → ℤ)
    (σ : C(StdSimplex ℝ (Fin 2), X)) : singularCoboundary (onPoints e) σ =
      e (σ (StdSimplex.map (Fin.succAbove 0) default)) -
        e (σ (StdSimplex.map (Fin.succAbove 1) default)) :=
  singularCoboundary_zero _ _

/-- **F2 to F4.** From `e_ab`, with `de_bd - de_ad + de_ab = 0` on the 1-simplices in
`W_a ∩ W_b ∩ W_d`, to 1-cochains `φ_a` that are cocycles on `W_a`, with `φ_b - φ_a = de_ab` on the
1-simplices in `W_a ∩ W_b`. -/
private lemma exists_cochains {X : Type u} [TopologicalSpace X] (h : SingularH2Zero X)
    {κ : Type v} {W : κ → Set X} (hW : ∀ a, IsOpen (W a)) (hWc : ⋃ a, W a = univ)
    {e : κ → κ → X → ℤ} (he : ∀ a b d (σ : C(StdSimplex ℝ (Fin 2), X)), range σ ⊆ W a →
      range σ ⊆ W b → range σ ⊆ W d → singularCoboundary (onPoints (e b d)) σ -
        singularCoboundary (onPoints (e a d)) σ + singularCoboundary (onPoints (e a b)) σ = 0) :
    ∃ φ : κ → C(StdSimplex ℝ (Fin 2), X) → ℤ,
      (∀ a b (σ : C(StdSimplex ℝ (Fin 2), X)), range σ ⊆ W a → range σ ⊆ W b →
        φ b σ = φ a σ + singularCoboundary (onPoints (e a b)) σ) ∧
      ∀ a (ρ : C(StdSimplex ℝ (Fin 3), X)), range ρ ⊆ W a → singularCoboundary (φ a) ρ = 0 := by
  classical
  have hs : ∀ {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)), ∃ s : κ,
      ∀ a, range σ ⊆ W a → range σ ⊆ W s := fun σ ↦ by
    by_cases h : ∃ a, range σ ⊆ W a
    · exact ⟨h.choose, fun _ _ ↦ h.choose_spec⟩
    · obtain ⟨s, -⟩ := mem_iUnion.1 (hWc.symm ▸ mem_univ (σ default) : σ default ∈ ⋃ a, W a)
      exact ⟨s, fun a ha ↦ (h ⟨a, ha⟩).elim⟩
  choose s hs using @hs
  let f : κ → C(StdSimplex ℝ (Fin 2), X) → ℤ :=
    fun a σ ↦ singularCoboundary (onPoints (e (s σ) a)) σ
  have hf : ∀ a b (σ : C(StdSimplex ℝ (Fin 2), X)), range σ ⊆ W a → range σ ⊆ W b →
      f b σ = f a σ + singularCoboundary (onPoints (e a b)) σ := fun a b σ ha hb ↦ by
    have := he (s σ) a b σ (hs σ a ha) ha hb
    simp only [f]
    linarith
  have hadd : ∀ (p q : C(StdSimplex ℝ (Fin 2), X) → ℤ) (σ),
      singularCoboundary (fun σ ↦ p σ + q σ) σ =
        singularCoboundary p σ + singularCoboundary q σ :=
    fun p q σ ↦ by simp only [singularCoboundary, mul_add, Finset.sum_add_distrib]
  let g : C(StdSimplex ℝ (Fin 3), X) → ℤ := fun ρ ↦ singularCoboundary (f (s ρ)) ρ
  have hg : ∀ a (ρ : C(StdSimplex ℝ (Fin 3), X)), range ρ ⊆ W a →
      g ρ = singularCoboundary (f a) ρ := fun a ρ ha ↦ by
    have h1 := singularCoboundary_congr (g := f (s ρ))
      (g' := fun σ ↦ f a σ + singularCoboundary (onPoints (e a (s ρ))) σ) (σ := ρ) fun i ↦
        hf a (s ρ) (singularFace i ρ) ((range_singularFace i ρ).trans ha)
          ((range_singularFace i ρ).trans (hs ρ a ha))
    rw [hadd _ (singularCoboundary (onPoints (e a (s ρ)))), coboundary_coboundary, add_zero] at h1
    exact h1
  obtain ⟨k, hk⟩ := h.exists_small hW hWc g fun σ ⟨a, ha⟩ ↦ (singularCoboundary_congr fun i ↦
    hg a _ ((range_singularFace i σ).trans ha)).trans (coboundary_coboundary _ _)
  refine ⟨fun a σ ↦ f a σ - k σ, fun a b σ ha hb ↦ ?_, fun a ρ ha ↦ ?_⟩
  · linarith [hf a b σ ha hb]
  · have h1 := (hg a ρ ha).symm.trans (hk ρ ⟨a, ha⟩)
    simp only [singularCoboundary_one] at h1 ⊢
    linarith

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **F6.** If `φ`, `ψ` have primitives `K`, `L` along the affine simplices of the convex sets `A`,
`B`, and `ψ - φ = de`, then `e - L + K` is constant on `A ∩ B`. -/
private lemma sub_add_eq {Ω A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) (hAΩ : A ⊆ Ω)
    {φ ψ : C(StdSimplex ℝ (Fin 2), Ω) → ℤ} {K L : E → ℤ} {e : Ω → ℤ}
    (hφ : ∀ x ∈ A, ∀ y ∈ A, ∀ (C : Set E) (hC : Convex ℝ C) (hCΩ : C ⊆ Ω)
      (hp : ∀ i, (![x, y] : Fin 2 → E) i ∈ C), φ (affineSimplex hC hCΩ ![x, y] hp) = K y - K x)
    (hψ : ∀ x ∈ B, ∀ y ∈ B, ∀ (C : Set E) (hC : Convex ℝ C) (hCΩ : C ⊆ Ω)
      (hp : ∀ i, (![x, y] : Fin 2 → E) i ∈ C), ψ (affineSimplex hC hCΩ ![x, y] hp) = L y - L x)
    (he : ∀ σ : C(StdSimplex ℝ (Fin 2), Ω), range σ ⊆ (↑) ⁻¹' A → range σ ⊆ (↑) ⁻¹' B →
      ψ σ = φ σ + singularCoboundary (onPoints e) σ)
    {x y : E} (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) :
    e ⟨y, hAΩ hy.1⟩ - L y + K y = e ⟨x, hAΩ hx.1⟩ - L x + K x := by
  have hC := hA.inter hB
  have hCΩ : A ∩ B ⊆ Ω := inter_subset_left.trans hAΩ
  have hp : ∀ i, (![x, y] : Fin 2 → E) i ∈ A ∩ B := fun i ↦ by
    fin_cases i <;> [exact hx; exact hy]
  have hr := range_affineSimplex hC hCΩ _ hp
  have h3 := he _ (hr.trans fun _ h ↦ h.1) (hr.trans fun _ h ↦ h.2)
  have hv : ∀ (z : E) (hz : z ∈ A ∩ B) (hz' : ∀ i, (![z] : Fin 1 → E) i ∈ A ∩ B),
      onPoints e (affineSimplex hC hCΩ ![z] hz') = e ⟨z, hCΩ hz⟩ := fun z hz hz' ↦
    congrArg e (Subtype.ext (affineSimplex_zero hC hCΩ _ hz' _))
  rw [singularCoboundary_zero,
    singularFace_affineSimplex hC hCΩ hC hCΩ _ _ ![y] (by simpa using hy) 0
      (by intro j; fin_cases j; rfl),
    singularFace_affineSimplex hC hCΩ hC hCΩ _ _ ![x] (by simpa using hx) 1
      (by intro j; fin_cases j; rfl), hv y hy, hv x hx,
    hφ x hx.1 y hy.1 _ hC hCΩ hp, hψ x hx.2 y hy.2 _ hC hCΩ hp] at h3
  linarith

/-- If the singular group `H²(Ω, ℤ)` is zero, so is the Čech group. -/
theorem cechH2Zero_of_singularH2Zero {Ω : Set E} (h : SingularH2Zero Ω) : CechH2Zero Ω := by
  classical
  intro ι U c hU hUΩ hc hcoc
  have hUs : ∀ i, U i ⊆ Ω := fun i ↦ hUΩ ▸ subset_iUnion U i
  -- the refinement by balls
  have href : ∀ a : Ω, ∃ i, ∃ r > 0, ball (a : E) r ⊆ U i := fun a ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUΩ.symm ▸ a.property : (a : E) ∈ ⋃ i, U i)
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hU i) a hi
    exact ⟨i, r, hr, h⟩
  choose τ r hr hrU using href
  set V : Ω → Set E := fun a ↦ ball (a : E) (r a)
  have hVc : ∀ a, Convex ℝ (V a) := fun a ↦ convex_ball _ _
  have hVΩ : ∀ a, V a ⊆ Ω := fun a ↦ (hrU a).trans (hUs _)
  have hVa : ∀ a : Ω, (a : E) ∈ V a := fun a ↦ mem_ball_self (hr a)
  set W : Ω → Set Ω := fun a ↦ (↑) ⁻¹' V a
  let e : Ω → Ω → Ω → ℤ := fun a b x ↦ c (τ x) (τ a) (τ b) x
  have F1 : ∀ a b d (x : Ω), x ∈ W a → x ∈ W b → x ∈ W d →
      c (τ a) (τ b) (τ d) x = e b d x - e a d x + e a b x := fun a b d x ha hb hd ↦ by
    have := hcoc (τ x) (τ a) (τ b) (τ d) x ⟨⟨⟨hrU x (hVa x), hrU a ha⟩, hrU b hb⟩, hrU d hd⟩
    simp only [e]
    linarith
  have F2 : ∀ a b d (σ : C(StdSimplex ℝ (Fin 2), Ω)), range σ ⊆ W a → range σ ⊆ W b →
      range σ ⊆ W d → singularCoboundary (onPoints (e b d)) σ -
        singularCoboundary (onPoints (e a d)) σ + singularCoboundary (onPoints (e a b)) σ = 0 := by
    intro a b d σ ha hb hd
    have hcσ : Continuous fun w ↦ c (τ a) (τ b) (τ d) (σ w) :=
      (hc (τ a) (τ b) (τ d)).comp_continuous (continuous_subtypeVal.comp σ.continuous)
        fun w ↦ ⟨⟨hrU a (ha ⟨w, rfl⟩), hrU b (hb ⟨w, rfl⟩)⟩, hrU d (hd ⟨w, rfl⟩)⟩
    have hconst := hcσ.isConst_of_preconnectedSpace (StdSimplex.map (Fin.succAbove 0) default)
      (StdSimplex.map (Fin.succAbove 1) default)
    beta_reduce at hconst
    rw [F1 a b d _ (ha ⟨_, rfl⟩) (hb ⟨_, rfl⟩) (hd ⟨_, rfl⟩),
      F1 a b d _ (ha ⟨_, rfl⟩) (hb ⟨_, rfl⟩) (hd ⟨_, rfl⟩)] at hconst
    simp only [singularCoboundary_onPoints]
    linarith
  obtain ⟨φ, hφe, hφ⟩ := exists_cochains h (W := W)
    (fun a ↦ isOpen_ball.preimage continuous_subtypeVal)
    (eq_univ_of_forall fun a ↦ mem_iUnion.2 ⟨a, hVa a⟩) F2
  choose K hK using fun a ↦ exists_primitive (hVc a) (hVΩ a) (hVa a) (hφ a)
  let b : Ω → Ω → E → ℤ := fun a a' x ↦
    (if hx : x ∈ Ω then e a a' ⟨x, hx⟩ else 0) - K a' x + K a x
  refine ⟨Ω, V, τ, b, fun a ↦ isOpen_ball, Subset.antisymm (iUnion_subset hVΩ) fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, hVa _⟩, hrU, fun a a' ↦ ?_, fun a a' a'' z hz ↦ ?_⟩
  · rcases (V a ∩ V a').eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]
      exact continuousOn_empty _
    · refine (continuousOn_const (c := b a a' x)).congr fun y hy ↦ ?_
      simp only [b, dite_true, hVΩ a hx.1, hVΩ a hy.1]
      exact sub_add_eq (hVc a) (hVc a') (hVΩ a) (hK a) (hK a') (hφe a a') hx hy
  · have hzΩ := hVΩ a hz.1.1
    have := F1 a a' a'' ⟨z, hzΩ⟩ hz.1.1 hz.1.2 hz.2
    simp only [b, dite_true, hzΩ]
    linarith

variable [FiniteDimensional ℂ E]

/-- **Theorem 1.3**, with singular cohomology: if `Ω` is pseudoconvex and
`H²(Ω, ℤ) = 0`, every analytic set `X ⊆ Ω` of pure dimension `n - 1` is the set of zeros of a
function holomorphic in `Ω`. -/
theorem theorem1_3_singular {Ω X : Set E} (hΩ : IsPseudoconvex Ω) (hH : SingularH2Zero Ω)
    (hX : IsAnalyticHypersurface Ω X) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ X = {z ∈ Ω | F z = 0} :=
  theorem1_3 hΩ (cechH2Zero_of_singularH2Zero hH) hX

/-- **Theorem 1.3** for divisors `(X_i, m_i)`, with singular cohomology. -/
theorem theorem1_3_components_singular {Ω : Set E} (hΩ : IsPseudoconvex Ω)
    (hH : SingularH2Zero Ω) {ι : Type v} {X : ι → Set E} {m : ι → ℕ} (hX : IsDivisor Ω X m) :
    ∃ F : E → ℂ, DefinesDivisor Ω X m F :=
  theorem1_3_components hΩ (cechH2Zero_of_singularH2Zero hH) hX

end Tesi.Cousin
