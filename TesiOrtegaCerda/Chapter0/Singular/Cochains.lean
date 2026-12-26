/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import TesiOrtegaCerda.Chapter0.Singular.Defs

/-!
# Singular cochains as functions, and small simplices

Blueprint `M50_GeneralData.md`, F4. The functions on the singular simplices are the cochains of
Tau Ceti, with coefficients in `ℤ` lifted to the universe of the space. The theorem of small
simplices gives a retraction of the singular chains onto those subordinate to an open cover.
-/

open Set Convexity CategoryTheory Limits SSet
open scoped Simplicial

public noncomputable section

namespace Tesi.Cousin

universe u v

/-- The ring `ℤ` in the universe of the space. -/
private abbrev ZZ : Type u := ULift.{u} ℤ

/-- The coefficients `ℤ`, as a module over itself. -/
private abbrev RR : ModuleCat.{u} ZZ.{u} := ModuleCat.of ZZ ZZ

variable {X : Type u} [TopologicalSpace X]

/-- The coboundary in coordinates, on a simplicial set that maps to the singular one. -/
private lemma values_d {K : SSet.{u}} (p : K ⟶ TopCat.toSSet.obj (TopCat.of X)) {n : ℕ}
    (g : C(StdSimplex ℝ (Fin (n + 1)), X) → ℤ) (φ : (K.chainComplex RR.{u}).X n ⟶ RR.{u})
    (hφ : ∀ σ : K _⦋n⦌, (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} K n φ σ : ZZ.{u}) =
      ULift.up (g ((TopCat.of X).toSSetObjEquiv _ (p.app _ σ))))
    (σ : K _⦋n + 1⦌) :
    (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} K (n + 1)
      ((K.chainComplex RR.{u}).d (n + 1) n ≫ φ) σ : ZZ.{u}) =
        ULift.up (singularCoboundary g ((TopCat.of X).toSSetObjEquiv _ (p.app _ σ))) := by
  rw [TauCeti.cochainValuesEquiv_d]
  apply ULift.down_injective
  have hs : ∀ (s : Finset (Fin (n + 2))) (f : Fin (n + 2) → ZZ.{u}),
      (∑ i ∈ s, f i).down = ∑ i ∈ s, (f i).down := fun s f ↦
    map_sum (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ) f s
  refine (hs _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 := hφ (K.δ i σ)
  rw [show (TopCat.of X).toSSetObjEquiv _ (p.app _ (K.δ i σ)) =
    singularFace i ((TopCat.of X).toSSetObjEquiv _ (p.app _ σ)) by
      rw [SSet.δ_naturality_apply]; rfl] at h1
  rw [h1]
  exact smul_eq_mul _ _

/-- The step on small simplices, for a simplicial set with a retraction of its chains. -/
private lemma exists_of_retraction (h : SingularH2Zero X) {S : SSet.{u}}
    (ι : S ⟶ TopCat.toSSet.obj (TopCat.of X))
    (r : (TopCat.toSSet.obj (TopCat.of X)).chainComplex RR.{u} ⟶ S.chainComplex RR.{u})
    (hr : (chainComplexMap ι RR.{u}).f 2 ≫ r.f 2 = 𝟙 _)
    (g : C(StdSimplex ℝ (Fin 3), X) → ℤ)
    (hg : ∀ σ : S _⦋3⦌,
      singularCoboundary g ((TopCat.of X).toSSetObjEquiv (.op ⦋3⦌) (ι.app _ σ)) = 0) :
    ∃ k : C(StdSimplex ℝ (Fin 2), X) → ℤ, ∀ τ : S _⦋2⦌,
      g ((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌) (ι.app _ τ)) =
        singularCoboundary k ((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌) (ι.app _ τ)) := by
  let φ : (S.chainComplex RR.{u}).X 2 ⟶ RR.{u} :=
    (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} S 2).symm
    fun σ ↦ ULift.up (g ((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌) (ι.app _ σ)))
  have hφ : ∀ σ, TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} S 2 φ σ =
      ULift.up (g ((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌) (ι.app _ σ))) := fun σ ↦
    congrFun ((TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} S 2).apply_symm_apply _) σ
  clear_value φ
  have hdφ : (S.chainComplex RR.{u}).d 3 2 ≫ φ = 0 := by
    apply (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} S 3).injective
    funext σ
    rw [map_zero]
    exact (values_d ι g φ hφ σ).trans (congrArg ULift.up (hg σ))
  have hψd : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex RR.{u}).d 3 2 ≫ r.f 2 ≫ φ = 0 := by
    rw [← Category.assoc, ← r.comm, Category.assoc, hdφ, comp_zero]
  have hψ : (chainComplexMap ι RR.{u}).f 2 ≫ r.f 2 ≫ φ = φ := by
    rw [← Category.assoc, hr, Category.id_comp]
  generalize r.f 2 ≫ φ = ψ at hψd hψ
  let G : C(StdSimplex ℝ (Fin 3), X) → ℤ := fun σ ↦ ULift.down
    (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} _ 2 ψ
      (((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌)).symm σ) : ZZ.{u})
  have hG : ∀ σ, (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} _ 2 ψ σ : ZZ.{u}) =
      ULift.up (G ((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌) σ)) := fun σ ↦ by
    apply ULift.down_injective
    simp only [G, Equiv.symm_apply_apply]
  clear_value G
  obtain ⟨k, hk⟩ := h G fun σ ↦ by
    obtain ⟨σ', rfl⟩ := ((TopCat.of X).toSSetObjEquiv (.op ⦋3⦌)).surjective σ
    have h1 := values_d (𝟙 _) G ψ hG σ'
    rw [hψd, map_zero] at h1
    exact (congrArg ULift.down h1).symm
  refine ⟨k, fun τ ↦ ?_⟩
  have h1 := TauCeti.cochainValuesEquiv_chainComplexMap ZZ.{u} RR.{u} S ι 2 ψ τ
  rw [hψ, hφ, hG] at h1
  exact (congrArg ULift.down h1).trans (hk _)

/-- **F4.** If `H²(X, ℤ) = 0`, a 2-cochain that is a cocycle on the simplices subordinate to an open
cover is a coboundary on them. -/
theorem SingularH2Zero.exists_small (h : SingularH2Zero X)
    {κ : Type v} {V : κ → Set X} (hV : ∀ a, IsOpen (V a)) (hc : ⋃ a, V a = univ)
    (g : C(StdSimplex ℝ (Fin 3), X) → ℤ)
    (hg : ∀ σ : C(StdSimplex ℝ (Fin 4), X), (∃ a, range σ ⊆ V a) → singularCoboundary g σ = 0) :
    ∃ k : C(StdSimplex ℝ (Fin 2), X) → ℤ, ∀ σ : C(StdSimplex ℝ (Fin 3), X),
      (∃ a, range σ ⊆ V a) → g σ = singularCoboundary k σ := by
  obtain ⟨k, hk⟩ := exists_of_retraction h ((TopCat.of X).smallSingularSubcomplex V).ι
    (TauCeti.smallSingularChainHomotopyEquiv (X := TopCat.of X) RR.{u} V hV hc).inv
    (congrArg (fun q ↦ q.f 2) (TauCeti.chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv
      (X := TopCat.of X) RR.{u} V hV hc)) g fun σ ↦
      hg _ ((TopCat.mem_smallSingularSubcomplex_iff (TopCat.of X) V σ.val).1 σ.property)
  refine ⟨k, fun σ hσ ↦ ?_⟩
  obtain ⟨σ', rfl⟩ := ((TopCat.of X).toSSetObjEquiv (.op ⦋2⦌)).surjective σ
  exact hk ⟨σ', (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of X) V σ').2 hσ⟩

/-- The cochain of a function on the singular simplices. -/
private def toCochain (n : ℕ) (g : C(StdSimplex ℝ (Fin (n + 1)), X) → ℤ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex RR.{u}).X n ⟶ RR.{u} :=
  (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} _ n).symm
    fun σ ↦ ULift.up (g ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌) σ))

private lemma toCochain_surjective (n : ℕ) :
    Function.Surjective (toCochain (X := X) n) := fun φ ↦ by
  refine ⟨fun σ ↦ ULift.down (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} _ n φ
    (((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌)).symm σ) : ZZ.{u}), ?_⟩
  rw [toCochain, LinearEquiv.symm_apply_eq]
  funext σ
  simp only [Equiv.symm_apply_apply]

private lemma toCochain_injective (n : ℕ) :
    Function.Injective (toCochain (X := X) n) := fun g g' h ↦ by
  have h1 := (TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} _ n).symm.injective h
  funext σ
  obtain ⟨σ', rfl⟩ := ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌)).surjective σ
  exact congrArg ULift.down (congrFun h1 σ')

private lemma d_toCochain (n : ℕ) (g : C(StdSimplex ℝ (Fin (n + 1)), X) → ℤ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex RR.{u}).d (n + 1) n ≫ toCochain n g =
      toCochain (n + 1) (singularCoboundary g) := by
  rw [toCochain, toCochain, LinearEquiv.eq_symm_apply]
  funext σ
  exact values_d (𝟙 _) g _ (fun τ ↦
    congrFun ((TauCeti.cochainValuesEquiv ZZ.{u} RR.{u} _ n).apply_symm_apply _) τ) σ

/-- `SingularH2Zero X` says that the singular cohomology group `H²(X, ℤ)` is zero: the cohomology
in degree `2` of the complex `Hom(C_•(X), ℤ)`, `C_•(X)` the complex of singular chains.
`ULift ℤ` is `ℤ` in the universe of `X`. -/
theorem singularH2Zero_iff_isZero_homology : SingularH2Zero X ↔
    IsZero ((((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).linearYonedaObj (ULift.{u} ℤ)
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homology 2) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 1 2 3 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have h0 : toCochain (X := X) 3 (fun _ ↦ 0) = 0 := by
    rw [toCochain, LinearEquiv.symm_apply_eq, map_zero]; rfl
  constructor
  · intro h φ hφ
    obtain ⟨g, rfl⟩ := toCochain_surjective 2 φ
    obtain ⟨k, hk⟩ := h g fun σ ↦ congrFun (toCochain_injective 3
      ((d_toCochain 2 g).symm.trans (Eq.trans hφ h0.symm))) σ
    exact ⟨toCochain 1 k, (d_toCochain 1 k).trans (congrArg _ (funext hk).symm)⟩
  · intro h g hg
    obtain ⟨φ, hφ⟩ := h (toCochain 2 g) ((d_toCochain 2 g).trans
      ((congrArg _ (funext hg)).trans h0))
    obtain ⟨k, rfl⟩ := toCochain_surjective 1 φ
    exact ⟨k, fun σ ↦ (congrFun (toCochain_injective 2
      ((d_toCochain 1 k).symm.trans hφ)) σ).symm⟩

/-- `SingularH2Zero X` says that `H²(X, ℤ) = 0` in the singular cohomology of Tau Ceti. -/
theorem singularH2Zero_iff_isZero : SingularH2Zero X ↔
    IsZero ((TopCat.of X).singularCohomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
      (ULift.{u} ℤ) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) 2) :=
  singularH2Zero_iff_isZero_homology

/-- Contractible spaces, for example nonempty convex sets, satisfy the condition. -/
theorem singularH2Zero_of_contractibleSpace [ContractibleSpace X] : SingularH2Zero X :=
  singularH2Zero_iff_isZero.2 <|
    have : ContractibleSpace (TopCat.of X) := ‹_›
    TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ two_ne_zero

/-- Convex sets satisfy the condition. -/
theorem singularH2Zero_of_convex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) : SingularH2Zero C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact fun _ _ ↦ ⟨fun _ ↦ 0, fun σ ↦ (σ default).property.elim⟩
  · have := hC.contractibleSpace hne
    exact singularH2Zero_of_contractibleSpace

/-- `ddg = 0`. -/
lemma coboundary_coboundary {n : ℕ} (g : C(StdSimplex ℝ (Fin (n + 1)), X) → ℤ)
    (σ : C(StdSimplex ℝ (Fin (n + 3)), X)) : singularCoboundary (singularCoboundary g) σ = 0 := by
  have h0 : toCochain (X := X) (n + 2) (fun _ ↦ 0) = 0 := by
    rw [toCochain, LinearEquiv.symm_apply_eq, map_zero]; rfl
  refine congrFun (toCochain_injective (n + 2) (Eq.trans ?_ h0.symm)) σ
  rw [← d_toCochain, ← d_toCochain, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]

end Tesi.Cousin
