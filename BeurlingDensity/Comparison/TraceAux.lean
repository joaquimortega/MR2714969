/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs

/-!
# M07 aux — trace of the compression `P_I P_S` on a finite-dimensional subspace

Abstract Hilbert-space facts used in the trace comparison of `BeurlingDensity.Comparison`
(Lemma 4, pp. 256–258): for finite-dimensional subspaces `W_I`, `W_S` of an inner product space `E`,
the compression `T = P_{W_I} P_{W_S}|_{W_I}` has `tr T ≤ dim W_S`, and if `W_I` is spanned by a
family `k` with biorthogonal family `kS` of norm at most `M_I`, then
`∑ i, (1 - M_I ‖k i - P_S (k i)‖) ≤ tr T`.
-/

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace BD

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The compression `T v = P_{W_I} (P_{W_S} v)` of `P_{W_S}` to `W_I`. -/
def compressOp (W_I W_S : Submodule ℂ E) [W_I.HasOrthogonalProjection]
    [W_S.HasOrthogonalProjection] : W_I →ₗ[ℂ] W_I where
  toFun v := W_I.orthogonalProjectionOnto (W_S.starProjection (v : E))
  map_add' u v := by simp [map_add]
  map_smul' c v := by simp [map_smul]

variable (W_I W_S : Submodule ℂ E) [W_I.HasOrthogonalProjection] [W_S.HasOrthogonalProjection]

/-- `⟪T v, v⟫ = ⟪P_S v, v⟫`. -/
lemma inner_compressOp_self (v : W_I) :
    ⟪compressOp W_I W_S v, v⟫_ℂ = ⟪W_S.starProjection (v : E), (v : E)⟫_ℂ := by
  change ⟪W_I.orthogonalProjectionOnto (W_S.starProjection (v : E)), v⟫_ℂ = _
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _

/-- The compression `P_I P_S|_{W_I}` is symmetric. -/
lemma compressOp_isSymmetric : (compressOp W_I W_S).IsSymmetric := fun u v ↦ by
  change ⟪W_I.orthogonalProjectionOnto (W_S.starProjection (u : E)), v⟫_ℂ =
    ⟪u, W_I.orthogonalProjectionOnto (W_S.starProjection (v : E))⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact Submodule.inner_starProjection_left_eq_right W_S (u : E) (v : E)

/-- `0 ≤ ⟪T v, v⟫ ≤ ‖v‖²`. -/
lemma compressOp_quad (v : W_I) :
    0 ≤ (⟪compressOp W_I W_S v, v⟫_ℂ).re ∧ (⟪compressOp W_I W_S v, v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
  have hre := Submodule.re_inner_starProjection_eq_normSq W_S (v : E)
  change (⟪W_S.starProjection (v : E), (v : E)⟫_ℂ).re = _ at hre
  rw [inner_compressOp_self, hre]
  refine ⟨sq_nonneg _, ?_⟩
  have hle : ‖W_S.orthogonalProjectionOnto (v : E)‖ ≤ ‖(v : E)‖ := by
    calc ‖W_S.orthogonalProjectionOnto (v : E)‖
        ≤ ‖W_S.orthogonalProjectionOnto‖ * ‖(v : E)‖ := W_S.orthogonalProjectionOnto.le_opNorm _
      _ ≤ 1 * ‖(v : E)‖ := by gcongr; exact W_S.orthogonalProjectionOnto_norm_le
      _ = ‖(v : E)‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end Trace

section Upper

/-- Eigenvalues of a symmetric operator with `0 ≤ ⟪T v, v⟫ ≤ ‖v‖²` lie in `[0, 1]`. -/
lemma eigenvalue_mem_Icc_of_quad {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {T : W →ₗ[ℂ] W} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℂ W = n)
    (hq : ∀ v, 0 ≤ (⟪T v, v⟫_ℂ).re ∧ (⟪T v, v⟫_ℂ).re ≤ ‖v‖ ^ 2) (r : Fin n) :
    0 ≤ hT.eigenvalues hn r ∧ hT.eigenvalues hn r ≤ 1 := by
  let eb := hT.eigenvectorBasis hn
  have heig : T (eb r) = (hT.eigenvalues hn r : ℂ) • eb r := hT.apply_eigenvectorBasis hn r
  have hin : (⟪T (eb r), eb r⟫_ℂ).re = hT.eigenvalues hn r := by
    rw [heig, inner_smul_left (eb r) (eb r) (hT.eigenvalues hn r : ℂ), eb.inner_eq_one r, mul_one,
      Complex.conj_ofReal, Complex.ofReal_re]
  have hq' := hq (eb r)
  rwa [hin, eb.orthonormal.norm_eq_one r, one_pow] at hq'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (W_I W_S : Submodule ℂ E) [FiniteDimensional ℂ W_I] [FiniteDimensional ℂ W_S]

/-- The number of nonzero eigenvalues of `P_I P_S|_{W_I}` is at most `dim W_S`. -/
lemma card_ne_zero_eigenvalues_le_finrank :
    Fintype.card {r : Fin (Module.finrank ℂ W_I) //
      (compressOp_isSymmetric W_I W_S).eigenvalues rfl r ≠ 0} ≤ Module.finrank ℂ W_S := by
  have hT_sym := compressOp_isSymmetric W_I W_S
  let eb := hT_sym.eigenvectorBasis rfl
  let lam := hT_sym.eigenvalues rfl
  let Q : W_I →ₗ[ℂ] W_S :=
    { toFun := fun v ↦ W_S.orthogonalProjectionOnto (v : E)
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun c v ↦ by simp [map_smul] }
  have hQ_inner : ∀ r s, ⟪Q (eb r), Q (eb s)⟫_ℂ = if r = s then (lam r : ℂ) else 0 := fun r s ↦ by
    have h1 : ⟪Q (eb r), Q (eb s)⟫_ℂ =
        ⟪W_S.starProjection (eb r : E), W_S.starProjection (eb s : E)⟫_ℂ := rfl
    rw [h1, Submodule.inner_starProjection_left_eq_right W_S,
      W_S.starProjection_eq_self_iff.mpr (W_S.starProjection_apply_mem _)]
    have h2 : ⟪(eb r : E), W_S.starProjection (eb s : E)⟫_ℂ = ⟪eb r, compressOp W_I W_S (eb s)⟫_ℂ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (eb r) _).symm
    rw [h2, hT_sym.apply_eigenvectorBasis rfl s, inner_smul_right,
      orthonormal_iff_ite.mp eb.orthonormal r s]
    by_cases hrs : r = s <;> simp [hrs, lam]
  have hli : LinearIndependent ℂ (fun r : {r // lam r ≠ 0} ↦ Q (eb r.1)) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun r hr ↦ ?_) (fun r s hrs ↦ ?_)
    · have h0 : ⟪Q (eb r.1), Q (eb r.1)⟫_ℂ = 0 := by rw [hr, inner_zero_left]
      simp only [hQ_inner, ↓reduceIte, Complex.ofReal_eq_zero] at h0
      exact r.2 h0
    · dsimp only
      rw [hQ_inner, ite_eq_right_iff]
      exact fun h ↦ absurd (Subtype.ext h) hrs
  exact hli.fintype_card_le_finrank

/-- The trace of the compression `P_I P_S|_{W_I}` is at most `dim W_S`. -/
lemma re_trace_compressOp_le_finrank :
    ((compressOp W_I W_S).trace ℂ W_I).re ≤ (Module.finrank ℂ W_S : ℝ) := by
  have hT_sym := compressOp_isSymmetric W_I W_S
  have hbd := eigenvalue_mem_Icc_of_quad hT_sym rfl (compressOp_quad W_I W_S)
  have hcard := card_ne_zero_eigenvalues_le_finrank W_I W_S
  calc ((compressOp W_I W_S).trace ℂ W_I).re
      = ∑ r, hT_sym.eigenvalues rfl r := hT_sym.re_trace_eq_sum_eigenvalues rfl
    _ = ∑ r ∈ Finset.univ.filter (fun r ↦ hT_sym.eigenvalues rfl r ≠ 0),
          hT_sym.eigenvalues rfl r := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> simp_all
    _ ≤ ∑ _r ∈ Finset.univ.filter (fun r ↦ hT_sym.eigenvalues rfl r ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ (hbd r).2
    _ = (Fintype.card {r // hT_sym.eigenvalues rfl r ≠ 0} : ℝ) := by
        simp [Fintype.card_subtype]
    _ ≤ (Module.finrank ℂ W_S : ℝ) := Nat.cast_le.mpr hcard

end Upper

section Lower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [DecidableEq ι] {k kS : ι → E}

instance finiteDimensional_span_range [Finite ι] (k : ι → E) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range k)) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range k)

/-- Coordinates in the basis `k` of its span are given by pairing with the dual family. -/
lemma repr_span_eq_inner [Finite ι] (hli : LinearIndependent ℂ k)
    (hbio : ∀ i j, ⟪k j, kS i⟫_ℂ = if j = i then 1 else 0)
    (v : Submodule.span ℂ (Set.range k)) (i : ι) :
    ((Module.Basis.span hli).repr v) i =
      ⟪(Submodule.span ℂ (Set.range k)).starProjection (kS i), (v : E)⟫_ℂ := by
  have := Fintype.ofFinite ι
  have hv_coe : (v : E) = ∑ j, ((Module.Basis.span hli).repr v) j • k j := by
    conv_lhs => rw [← (Module.Basis.span hli).sum_repr v]
    simp [Module.Basis.span_apply]
  rw [hv_coe, inner_sum]
  have hterm : ∀ j, ⟪(Submodule.span ℂ (Set.range k)).starProjection (kS i),
      ((Module.Basis.span hli).repr v) j • k j⟫_ℂ =
      if j = i then ((Module.Basis.span hli).repr v) i else 0 := fun j ↦ by
    rw [inner_smul_right,
      Submodule.inner_starProjection_left_eq_right (Submodule.span ℂ (Set.range k)),
      ((Submodule.span ℂ (Set.range k)).starProjection_eq_self_iff (v := k j)).mpr
        (Submodule.subset_span ⟨j, rfl⟩),
      ← inner_conj_symm, hbio i j]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm]
  simp

/-- The trace of `P_I P_S|_{W_I}` in terms of the biorthogonal family. -/
lemma trace_compressOp_eq [Fintype ι] (hli : LinearIndependent ℂ k)
    (hbio : ∀ i j, ⟪k j, kS i⟫_ℂ = if j = i then 1 else 0)
    (W_S : Submodule ℂ E) [FiniteDimensional ℂ W_S] :
    ((compressOp (Submodule.span ℂ (Set.range k)) W_S).trace ℂ _) =
      ∑ i, (1 + ⟪(Submodule.span ℂ (Set.range k)).starProjection (kS i),
        W_S.starProjection (k i) - k i⟫_ℂ) := by
  set W_I := Submodule.span ℂ (Set.range k)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.span hli), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
    repr_span_eq_inner hli hbio (compressOp W_I W_S ((Module.Basis.span hli) i)) i]
  have hk_mem : k i ∈ W_I := Submodule.subset_span ⟨i, rfl⟩
  have hT_coe : ((compressOp W_I W_S ⟨k i, hk_mem⟩ : W_I) : E) =
      W_I.starProjection (W_S.starProjection (k i)) := by
    simp [compressOp]
  have hself : ⟪W_I.starProjection (kS i), k i⟫_ℂ = 1 := by
    rw [Submodule.inner_starProjection_left_eq_right W_I,
      (W_I.starProjection_eq_self_iff (v := k i)).mpr hk_mem, ← inner_conj_symm, hbio i i]
    simp
  have hPI_id : ⟪W_I.starProjection (kS i), W_I.starProjection (W_S.starProjection (k i))⟫_ℂ =
      ⟪W_I.starProjection (kS i), W_S.starProjection (k i)⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right W_I,
      W_I.starProjection_eq_self_iff.mpr (W_I.starProjection_apply_mem _),
      ← Submodule.inner_starProjection_left_eq_right W_I]
  rw [Module.Basis.span_apply, hT_coe, hPI_id, ← hself, ← inner_add_right, add_sub_cancel]

/-- Lower bound for the trace of `P_I P_S|_{W_I}` when `W_I` is spanned by `k` with biorthogonal
family `kS`, `‖kS i‖ ≤ M_I`. -/
lemma sum_le_re_trace_compressOp [Fintype ι] {M_I : ℝ} (hli : LinearIndependent ℂ k)
    (hbio : ∀ i j, ⟪k j, kS i⟫_ℂ = if j = i then 1 else 0) (hkS : ∀ i, ‖kS i‖ ≤ M_I)
    (W_S : Submodule ℂ E) [FiniteDimensional ℂ W_S] :
    (∑ i, (1 - M_I * ‖k i - W_S.starProjection (k i)‖)) ≤
      ((compressOp (Submodule.span ℂ (Set.range k)) W_S).trace ℂ _).re := by
  set W_I := Submodule.span ℂ (Set.range k)
  rw [trace_compressOp_eq hli hbio, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Complex.add_re, Complex.one_re]
  have h3 : ‖W_I.starProjection (kS i)‖ ≤ M_I := by
    calc ‖W_I.starProjection (kS i)‖
        ≤ ‖W_I.starProjection‖ * ‖kS i‖ := W_I.starProjection.le_opNorm _
      _ ≤ 1 * M_I := mul_le_mul W_I.starProjection_norm_le (hkS i) (norm_nonneg _) zero_le_one
      _ = M_I := one_mul _
  have hcs : |(⟪W_I.starProjection (kS i), W_S.starProjection (k i) - k i⟫_ℂ).re| ≤
      M_I * ‖k i - W_S.starProjection (k i)‖ := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (W_I.starProjection (kS i))
      (W_S.starProjection (k i) - k i)
    rw [norm_sub_rev] at h2
    calc |(⟪W_I.starProjection (kS i), W_S.starProjection (k i) - k i⟫_ℂ).re|
        ≤ ‖⟪W_I.starProjection (kS i), W_S.starProjection (k i) - k i⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖W_I.starProjection (kS i)‖ * ‖k i - W_S.starProjection (k i)‖ := h2
      _ ≤ M_I * ‖k i - W_S.starProjection (k i)‖ := by gcongr
  linarith [(abs_le.mp hcs).1]

end Lower

end BD
