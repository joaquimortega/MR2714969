/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.Cousin
public import TauCeti.Analysis.Complex.Wirtinger.Polydisc
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.PartitionOfUnity.CechSplitting

/-!
# Theorem 1.2: the first Cousin problem

The argument of the thesis: split the cocycle with a partition of unity and correct the splitting
with a solution of `∂̄u = ω`. In the plane and in the bidisc the problem is solvable
unconditionally.

## Implementation notes

* NOTEBOOK: the sign in the thesis, `g_i = ∑ ρ_k f_ki`, gives `g_i - g_j = -f_ij`.
* NOTEBOOK: the thesis uses that `Ω` is a domain of holomorphy only to solve `∂̄u = ω`; this is the
  hypothesis `DbarSolvable Ω`.
-/

open Set Metric Complex TopologicalSpace
open scoped ContDiff Manifold ComplexConjugate

public noncomputable section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The form `∂̄u`, `v ↦ (Du(z)v + i Du(z)(iv)) / 2`. -/
def dbarForm (u : E → ℂ) (z : E) : E →L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (fderiv ℝ u z +
    I • (fderiv ℝ u z).comp ((I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))

theorem dbarForm_apply (u : E → ℂ) (z v : E) :
    dbarForm u z v = (fderiv ℝ u z v + I * fderiv ℝ u z (I • v)) / 2 := by
  simp [dbarForm, div_eq_inv_mul, mul_add]

theorem dbarForm_smul_I (u : E → ℂ) (z v : E) :
    dbarForm u z (I • v) = -I * dbarForm u z v := by
  have : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
  simp only [dbarForm_apply, this, map_neg]
  linear_combination (fderiv ℝ u z (I • v) / 2) * I_sq

theorem contDiffOn_dbarForm {u : E → ℂ} {s : Set E} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) : ContDiffOn ℝ ∞ (dbarForm u) s := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ u) s := hu.fderiv_of_isOpen hs (by simp)
  exact (h.add ((h.clm_comp contDiffOn_const).const_smul I)).const_smul (2⁻¹ : ℂ)

/-- `∂̄u` is `∂̄`-closed. -/
theorem dbarForm_closed {u : E → ℂ} {s : Set E} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) {z : E} (hz : z ∈ s) (v w : E) :
    fderiv ℝ (dbarForm u) z v w + I * fderiv ℝ (dbarForm u) z (I • v) w =
      fderiv ℝ (dbarForm u) z w v + I * fderiv ℝ (dbarForm u) z (I • w) v := by
  have huz : ContDiffAt ℝ ∞ u z := hu.contDiffAt (hs.mem_nhds hz)
  have h2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (huz.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (dbarForm u) z :=
    ((contDiffOn_dbarForm hs hu).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hD : ∀ a b, fderiv ℝ (dbarForm u) z a b =
      (fderiv ℝ (fderiv ℝ u) z a b + I * fderiv ℝ (fderiv ℝ u) z a (I • b)) / 2 := by
    intro a b
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv
    have h3 := (((h2.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).add
      ((h2.hasFDerivAt.clm_apply (hasFDerivAt_const (I • b) z)).const_mul I)).const_mul
      (2⁻¹ : ℂ)).fderiv
    have e : (fun y ↦ dbarForm u y b) =
        fun y ↦ (2⁻¹ : ℂ) * (fderiv ℝ u y b + I * fderiv ℝ u y (I • b)) := by
      funext y; rw [dbarForm_apply, div_eq_inv_mul]
    have h4 := congrArg (fun L : E →L[ℝ] ℂ ↦ L a) (h1.symm.trans (e ▸ h3))
    simp only [div_eq_inv_mul, mul_add]
    simpa using h4
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ u) z a b = fderiv ℝ (fderiv ℝ u) z b a :=
    huz.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  simp only [hD]
  rw [hsym w v, hsym w (I • v), hsym (I • w) v, hsym (I • w) (I • v)]
  ring

/-- A real differentiable function with `∂̄u = 0` is holomorphic. -/
theorem differentiableAt_of_dbarForm_eq_zero {u : E → ℂ} {z : E}
    (hu : DifferentiableAt ℝ u z) (h : ∀ v, dbarForm u z v = 0) : DifferentiableAt ℂ u z := by
  refine (differentiableAt_iff_restrictScalars ℝ hu).2 ?_
  set L := fderiv ℝ u z with hL
  have hI : ∀ v, L (I • v) = I * L v := fun v ↦ by
    have := h v
    rw [dbarForm_apply, ← hL, div_eq_zero_iff] at this
    have h0 := this.resolve_right two_ne_zero
    linear_combination (-I) * h0 + L (I • v) * I_sq
  refine ⟨{ toFun := L, map_add' := map_add L, map_smul' := fun c v ↦ ?_, cont := L.continuous },
    ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have : c • v = c.re • v + c.im • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  change L (c • v) = c * L v
  rw [this, map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul, ← mul_assoc,
    ← add_mul, Complex.re_add_im]

/-- Smooth splitting of an additive cocycle of holomorphic functions. -/
private theorem exists_smooth_splitting [FiniteDimensional ℂ E] {ι : Type v} {Ω : Set E}
    {U : ι → Set E} {f : ι → ι → E → ℂ} (hU : ∀ i, IsOpen (U i)) (hUΩ : ⋃ i, U i = Ω)
    (hf : ∀ i j, DifferentiableOn ℂ (f i j) (U i ∩ U j))
    (hadd : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i j z + f j k z = f i k z) :
    ∃ G : ι → E → ℂ, (∀ i, ContDiffOn ℝ ∞ (G i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = G j z - G i z := by
  have hΩ : IsOpen Ω := hUΩ ▸ isOpen_iUnion hU
  let W : Opens E := ⟨Ω, hΩ⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : LocallyCompactSpace W := hΩ.locallyCompactSpace
  have hUs : ∀ i, U i ⊆ Ω := fun i ↦ hUΩ ▸ subset_iUnion U i
  let V : ι → Set W := fun i ↦ Subtype.val ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) := (hU i).preimage continuous_subtypeVal
  have hVcov : ⋃ i, V i = univ := eq_univ_of_forall fun z ↦ by
    have : (z : E) ∈ ⋃ i, U i := hUΩ.symm ▸ z.property
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨i, hi⟩
  have hξ (i j : ι) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun z : W ↦ f i j z) (V i ∩ V j) := fun z hz ↦ by
    have hcd : ContDiffAt ℝ ∞ (f i j) z := by
      have hA : AnalyticOnNhd ℂ (f i j) (U i ∩ U j) :=
        DifferentiableOn.analyticOnNhd_of_finiteDimensional (hf i j) ((hU i).inter (hU j))
      exact ((hA z hz).contDiffAt).restrict_scalars ℝ
    exact (contMDiffAt_subtype_iff.2 hcd.contMDiffAt).contMDiffWithinAt
  obtain ⟨g, hg, hgξ, -⟩ := TauCeti.exists_contMDiffOn_eq_smul_sub_of_cocycle
    (ψ := fun _ _ _ ↦ (1 : ℝ)) hV hVcov hξ fun i j k z hz ↦ by
      rw [one_smul]; exact hadd i j k z hz
  let G : ι → E → ℂ := fun i ↦ Subtype.val.extend (g i) 0
  have hG (i : ι) {z : E} (hz : z ∈ Ω) : G i z = g i ⟨z, hz⟩ :=
    Subtype.val_injective.extend_apply (g i) 0 ⟨z, hz⟩
  refine ⟨G, fun i z hz ↦ ?_, fun i j z hz ↦ ?_⟩
  · have hgz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (g i) (⟨z, hUs i hz⟩ : W) :=
      (hg i).contMDiffAt ((hV i).mem_nhds hz)
    exact (contMDiffAt_iff_contDiffAt.1 (hgz.extend_subtypeVal 0)).contDiffWithinAt
  · rw [hG i (hUs i hz.1), hG j (hUs i hz.1), hgξ i j ⟨z, hUs i hz.1⟩ hz, one_smul]

/-- **Theorem 1.2**, the argument of the thesis: if `∂̄u = ω` is solvable in `Ω`, the first Cousin
problem is always solvable. -/
theorem theorem1_2 [FiniteDimensional ℂ E] {Ω : Set E} (h : DbarSolvable Ω) :
    CousinOne.{u, v} Ω := by
  classical
  intro ι U f hU hUΩ hf hanti hco
  have hΩ : IsOpen Ω := hUΩ ▸ isOpen_iUnion hU
  have hUs : ∀ i, U i ⊆ Ω := fun i ↦ hUΩ ▸ subset_iUnion U i
  obtain ⟨G, hG, hGf⟩ := exists_smooth_splitting hU hUΩ hf fun i j k z hz ↦ by
    have h1 := hco i j k z hz
    have h2 := hanti k i z ⟨hz.2, hz.1.1⟩
    linear_combination h1 - h2
  have hGd : ∀ i, ∀ z ∈ U i, DifferentiableAt ℝ (G i) z := fun i z hz ↦
    ((hG i).contDiffAt ((hU i).mem_nhds hz)).differentiableAt (by simp)
  have hfd : ∀ i j, ∀ z ∈ U i ∩ U j, DifferentiableAt ℂ (f i j) z := fun i j z hz ↦
    (hf i j).differentiableAt (((hU i).inter (hU j)).mem_nhds hz)
  -- the forms `∂̄(G i)` agree on the overlaps
  have hglue : ∀ i j, ∀ z ∈ U i ∩ U j, dbarForm (G i) z = dbarForm (G j) z := by
    intro i j z hz
    have he : G j =ᶠ[nhds z] G i + f i j :=
      Filter.eventually_of_mem (((hU i).inter (hU j)).mem_nhds hz) fun w hw ↦ by
        simp only [Pi.add_apply, hGf i j w hw, add_sub_cancel]
    have hfR := (hfd i j z hz).hasFDerivAt.restrictScalars ℝ
    have hD : fderiv ℝ (G j) z =
        fderiv ℝ (G i) z + (fderiv ℂ (f i j) z).restrictScalars ℝ := by
      rw [he.fderiv_eq]; exact ((hGd i z hz.1).hasFDerivAt.add hfR).fderiv
    ext v
    have hI : (fderiv ℂ (f i j) z) (I • v) = I * fderiv ℂ (f i j) z v := by
      rw [map_smul, smul_eq_mul]
    simp only [dbarForm_apply, hD, add_apply, ContinuousLinearMap.coe_restrictScalars', hI]
    linear_combination (-(fderiv ℂ (f i j) z v) / 2) * I_sq
  have hex : ∀ z ∈ Ω, ∃ i, z ∈ U i := fun z hz ↦ mem_iUnion.1 (hUΩ.symm ▸ hz)
  let η : E → E →L[ℝ] ℂ := fun z ↦ if hz : ∃ i, z ∈ U i then dbarForm (G hz.choose) z else 0
  have hη : ∀ i, ∀ z ∈ U i, η z = dbarForm (G i) z := fun i z hz ↦ by
    have hz' : ∃ i, z ∈ U i := ⟨i, hz⟩
    simp only [η, dite_eq_left hz']
    exact hglue _ i z ⟨hz'.choose_spec, hz⟩
  have hηe : ∀ i, ∀ z ∈ U i, η =ᶠ[nhds z] dbarForm (G i) := fun i z hz ↦
    Filter.eventually_of_mem ((hU i).mem_nhds hz) (hη i)
  have hηs : ContDiffOn ℝ ∞ η Ω := fun z hz ↦ by
    obtain ⟨i, hi⟩ := hex z hz
    exact (((contDiffOn_dbarForm (hU i) (hG i)).contDiffAt ((hU i).mem_nhds hi))
      |>.congr_of_eventuallyEq
      (hηe i z hi)).contDiffWithinAt
  obtain ⟨u, hu, hud⟩ := h η hηs
    (fun z hz v ↦ by
      obtain ⟨i, hi⟩ := hex z hz
      rw [hη i z hi, dbarForm_smul_I])
    (fun z hz v w ↦ by
      obtain ⟨i, hi⟩ := hex z hz
      rw [(hηe i z hi).fderiv_eq]
      exact dbarForm_closed (hU i) (hG i) hi v w)
  have hud' : ∀ z ∈ Ω, DifferentiableAt ℝ u z := fun z hz ↦
    (hu.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨fun i ↦ u - G i, fun i z hz ↦ ?_, fun i j z hz ↦ ?_⟩
  · have h1 := hud' z (hUs i hz)
    refine (differentiableAt_of_dbarForm_eq_zero (h1.sub (hGd i z hz))
      fun v ↦ ?_).differentiableWithinAt
    have h2 : dbarForm u z v = dbarForm (G i) z v := by
      rw [← hη i z hz, dbarForm_apply, hud z (hUs i hz)]
    have h3 := (h1.hasFDerivAt.sub (hGd i z hz).hasFDerivAt).fderiv
    rw [dbarForm_apply, dbarForm_apply] at h2
    rw [dbarForm_apply, h3]
    simp only [sub_apply]
    linear_combination h2
  · simp only [Pi.sub_apply, hGf i j z hz]
    ring

/-- **Theorem 1.2** in the plane: the first Cousin problem is solvable in every open set. -/
theorem theorem1_2_plane {Ω : Set ℂ} : CousinOne.{0, v} Ω := by
  intro ι U f hU _ hf _ hc
  obtain ⟨b, hb, h⟩ := TauCeti.exists_differentiableOn_sub_eq_of_cocycle hU hf hc
  exact ⟨b, hb, fun i j z hz ↦ (h i j z hz).symm⟩

/-- A real linear map `A` with `A (i a) = -i A a` is antilinear. -/
private theorem apply_smul_of_antilinear (A : ℂ × ℂ → ℂ) (hadd : ∀ a b, A (a + b) = A a + A b)
    (hsmul : ∀ (t : ℝ) a, A (t • a) = t * A a) (hI : ∀ a, A (I • a) = -I * A a) (c : ℂ)
    (a : ℂ × ℂ) : A (c • a) = conj c * A a := by
  have : c • a = c.re • a + c.im • (I • a) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [this, hadd, hsmul, hsmul, hI, ← mul_assoc]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- The equation `∂̄u = ω` is solvable in the bidisc. -/
theorem dbarSolvable_bidisc : DbarSolvable (ZB.bidisc : Set (ℂ × ℂ)) := by
  intro η hη hanti hcl
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let eR : (Fin 2 → ℂ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℝ ℂ
  have hpre : ∀ w, w ∈ (univ.pi fun _ : Fin 2 ↦ ball (0 : ℂ) 1) ↔
      e w ∈ (ZB.bidisc : Set (ℂ × ℂ)) := by
    intro w
    simp only [mem_univ_pi, Fin.forall_fin_two]; rfl
  have hmaps : MapsTo e (univ.pi fun _ : Fin 2 ↦ ball (0 : ℂ) 1) ZB.bidisc :=
    fun w hw ↦ (hpre w).1 hw
  have hηd : ∀ z ∈ (ZB.bidisc : Set (ℂ × ℂ)), DifferentiableAt ℝ η z := fun z hz ↦
    (hη.contDiffAt (ZB.bidisc.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hder : ∀ w ∈ (univ.pi fun _ : Fin 2 ↦ ball (0 : ℂ) 1), ∀ a v,
      fderiv ℝ (fun w ↦ η (e w) a) w v = fderiv ℝ η (e w) (e v) a := by
    intro w hw a v
    have h1 := (hηd _ (hmaps hw)).hasFDerivAt.comp w eR.hasFDerivAt
    have h2 := (h1.clm_apply (hasFDerivAt_const a w)).fderiv
    change fderiv ℝ (fun w ↦ (η ∘ e) w a) w v = _
    rw [h2]
    simp [e, eR]
  obtain ⟨u, hu, hud⟩ := TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_single_eq_of_polydisc
    (c := fun _ : Fin 2 ↦ (0 : ℂ)) (r := fun _ ↦ 1)
    (f := fun j w ↦ η (e w) (e (Pi.single j 1)))
    (fun j ↦ (hη.comp eR.contDiff.contDiffOn hmaps).clm_apply contDiffOn_const)
    (fun w hw i j ↦ by
      simp only [TauCeti.conjWirtingerDeriv_apply, hder w hw, map_smul]
      have := hcl (e w) (hmaps hw) (e (Pi.single i 1)) (e (Pi.single j 1))
      simp only [smul_eq_mul] at this ⊢
      rw [this])
  refine ⟨u ∘ e.symm, hu.comp eR.symm.contDiff.contDiffOn
    fun z hz ↦ (hpre _).2 (by simpa using hz), fun z hz v ↦ ?_⟩
  have hw := (hpre (e.symm z)).2 (by simpa using hz)
  have hopen : IsOpen (univ.pi fun _ : Fin 2 ↦ ball (0 : ℂ) 1) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hdu : ∀ a, fderiv ℝ (u ∘ e.symm) z a = fderiv ℝ u (e.symm z) (e.symm a) := fun a ↦ by
    have h1 := ((hu.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp z
      eR.symm.hasFDerivAt
    exact congrArg (fun L ↦ L a) h1.fderiv
  have hsum : v = v.1 • e (Pi.single 0 1) + v.2 • e (Pi.single 1 1) := by
    ext <;> simp [e]
  let B : ℂ × ℂ → ℂ := fun v ↦
    (fderiv ℝ (u ∘ e.symm) z v + I * fderiv ℝ (u ∘ e.symm) z (I • v)) / 2
  have hB := apply_smul_of_antilinear B (fun a b ↦ by simp only [B, smul_add, map_add]; ring)
    (fun t a ↦ by simp only [B, smul_comm I t a, map_smul, Complex.real_smul]; ring)
    (fun a ↦ by
      have : I • I • a = -a := by rw [smul_smul, I_mul_I, neg_one_smul]
      simp only [B, this, map_neg]
      linear_combination ((fderiv ℝ (u ∘ e.symm) z (I • a)) / 2) * I_sq)
  have hE := apply_smul_of_antilinear (η z) (map_add _) 
    (fun t a ↦ by rw [map_smul, Complex.real_smul])
    (hanti z hz)
  have hj : ∀ j, B (e (Pi.single j 1)) = η z (e (Pi.single j 1)) := fun j ↦ by
    have := hud _ hw j
    rw [TauCeti.conjWirtingerDeriv_apply, e.apply_symm_apply] at this
    rw [← this]
    simp only [B, hdu, map_smul, e.symm_apply_apply, smul_eq_mul]; ring
  have hBa : ∀ a b, B (a + b) = B a + B b := fun a b ↦ by simp only [B, smul_add, map_add]; ring
  change B v = η z v
  rw [hsum, hBa, map_add, hB, hB, hE, hE, hj, hj]

/-- **Theorem 1.2** in the bidisc. -/
theorem theorem1_2_bidisc : CousinOne.{0, v} (ZB.bidisc : Set (ℂ × ℂ)) :=
  theorem1_2 dbarSolvable_bidisc

end Tesi.Cousin
