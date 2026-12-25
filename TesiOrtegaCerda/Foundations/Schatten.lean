/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Schatten classes of operators between Hilbert spaces

Copied from `FockHankel/Schatten.lean` and the definition `MemSchatten` of `FockHankel/Defs.lean` of
https://github.com/joaquimortega/MR2754834 (same author, Apache 2.0); see `VENDORED.md`.

The class `S^p` is defined by the summability of the `p`-th powers of the singular numbers. The file
proves that this is the definition with eigenvalues (`memSchatten_iff_eigenvalues`), the criterion
of Gohberg and Krein with orthonormal bases for `p ≥ 2` (`memSchatten_iff_forall_hilbertBasis`), the
ideal property, and that `T ∈ S^p` if and only if `T* T ∈ S^{p/2}`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace Tesi

universe u

/-- The operator `T` between Hilbert spaces belongs to the Schatten class `S^p`: the `p`-th powers
of its singular numbers `s_n(T) = inf {‖T - R‖ : rank R ≤ n}` are summable. For `p > 0` this says,
by `memSchatten_iff_eigenvalues`, that `T` is compact and that the eigenvalues of `(T* T)^{1/2}` are
in `ℓ^p`. -/
def MemSchatten (p : ℝ) {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) : Prop :=
  Summable fun n ↦ (T.singularValue n : ℝ) ^ p

section General

/-! ### Lemmas over an arbitrary `RCLike` field -/

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A sum of nonnegative reals is finite in `[0, ∞]` if and only if the family is summable. -/
private theorem tsum_ofReal_lt_top_iff_summable {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑' i, ENNReal.ofReal (f i) < ∞ ↔ Summable f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_lt_top⟩
  simpa only [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal h.ne

/-- The `p`-th power in `[0, ∞]` of a nonnegative real is that of the real power. -/
theorem coe_rpow_eq_ofReal (x : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    (x : ℝ≥0∞) ^ p = ENNReal.ofReal ((x : ℝ) ^ p) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg x.coe_nonneg hp, ENNReal.ofReal_coe_nnreal]

/-- The **layer cake formula** for a sum of `p`-th powers:
`∑ f_i^p = p ∫_0^∞ #{f > t} t^{p-1} dt`. -/
theorem tsum_ofReal_rpow_eq_lintegral_count {ι : Type*} [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 0 < p) :
    ∑' i, ENNReal.ofReal (f i ^ p) = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), Measure.count {i | t < f i} * ENNReal.ofReal (t ^ (p - 1)) := by
  rw [← lintegral_count]
  exact lintegral_rpow_eq_lintegral_meas_lt_mul Measure.count (ae_of_all _ hf)
    Measurable.of_discrete.aemeasurable hp

/-- The counting functions of the singular numbers of `T` and of the norms `‖T b_i‖` agree, if the
images `T b_i` are pairwise orthogonal. -/
private theorem count_lt_singularValue_eq {T : E →L[𝕜] F} {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (b : HilbertBasis ι 𝕜 E)
    (horth : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {t : ℝ} (ht : 0 ≤ t) :
    Measure.count {n | t < (T.singularValue n : ℝ)} = Measure.count {i | t < ‖T (b i)‖} := by
  have hbdd : BddAbove (Set.range fun i ↦ ‖T (b i)‖) := ⟨‖T‖, by
    rintro _ ⟨i, rfl⟩; simpa [b.orthonormal.1 i] using T.le_opNorm (b i)⟩
  simp_rw [b.singularValue_eq_decreasingRearrangement horth]
  by_cases hf : {i | t < ‖T (b i)‖}.Finite
  · rw [TauCeti.setOf_lt_decreasingRearrangement ht hf,
      Measure.count_apply_finite _ hf, ← Finset.coe_range, Measure.count_apply_finset]
    simp
  · rw [Measure.count_apply_infinite hf]
    have : {n | t < TauCeti.decreasingRearrangement (fun i ↦ ‖T (b i)‖) n} = univ := by
      ext n
      obtain ⟨u, hu, hu'⟩ := Set.Infinite.exists_subset_card_eq hf (n + 1)
      simpa using
        (TauCeti.lt_decreasingRearrangement_iff hbdd ht n).2 ⟨u, hu', fun i hi ↦ hu hi⟩
    rw [this, Measure.count_apply_infinite Set.infinite_univ]

/-- If `T` is not compact, its singular numbers stay above some `ε > 0`. -/
private theorem exists_pos_lt_singularValue [CompleteSpace F] {T : E →L[𝕜] F}
    (hT : ¬ IsCompactOperator T) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ n, ε < T.singularValue n := by
  rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue] at hT
  by_contra! hcon
  refine hT (tendsto_order.2 ⟨fun a ha ↦ (not_lt_zero ha).elim, fun a ha ↦ ?_⟩)
  obtain ⟨n, hn⟩ := hcon (a / 2) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact ((T.antitone_singularValue hm).trans hn).trans_lt (half_lt_self ha)

/-- If all singular numbers of `T` are above `ε`, then, off any finite-dimensional subspace, there
is a unit vector with `‖T x‖ ≥ ε`. -/
private theorem exists_unit_mem_orthogonal_le_norm_apply {T : E →L[𝕜] F} {ε : ℝ≥0}
    (hσ : ∀ n, ε < T.singularValue n) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧ (ε : ℝ) ≤ ‖T x‖ := by
  by_contra! hcon
  have hle : ‖T ∘L Vᗮ.subtypeL‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ ε.property fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : ‖(x : E)‖ ≠ 0 := by simpa using hx
    have := hcon (((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • (x : E)) (Vᗮ.smul_mem _ x.property)
      (by rw [norm_smul]; simp [hx'])
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_lt_iff₀ (by positivity)] at this
    simpa [mul_comm] using this.le
  have := T.singularValue_le_nnnorm_comp_orthogonal (V := V) (n := Module.finrank 𝕜 V)
    (Module.finrank_eq_rank 𝕜 V).ge
  exact absurd (this.trans (by exact_mod_cast hle)) (not_le.2 (hσ _))

/-- A non-compact operator is bounded below on an orthonormal sequence. -/
private theorem exists_orthonormal_le_norm_apply [CompleteSpace F] {T : E →L[𝕜] F}
    (hT : ¬ IsCompactOperator T) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ x : ℕ → E, Orthonormal 𝕜 x ∧ ∀ n, ε ≤ ‖T (x n)‖ := by
  obtain ⟨ε, hε, hσ⟩ := exists_pos_lt_singularValue hT
  have step (V : Submodule 𝕜 E) (hV : FiniteDimensional 𝕜 V) :
      ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧ (ε : ℝ) ≤ ‖T x‖ :=
    exists_unit_mem_orthogonal_le_norm_apply hσ V
  choose! f hf using step
  -- strong recursion: `x n` is chosen orthogonal to the span of the previous ones
  let x : ℕ → E := fun n ↦ Nat.strongRec (motive := fun _ ↦ E)
    (fun n ih ↦ f (Submodule.span 𝕜 (Set.range fun k : Fin n ↦ ih k k.isLt))) n
  have hx (n) : x n = f (Submodule.span 𝕜 (Set.range fun k : Fin n ↦ x k)) := by
    simp only [x]; rw [Nat.strongRec_eq]
  have hxs (n) := hf (Submodule.span 𝕜 (Set.range fun k : Fin n ↦ x k))
    (FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _))
  simp_rw [← hx] at hxs
  have hlt (m n) (hmn : m < n) : ⟪x m, x n⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal _ _).1 (hxs n).1 _ (Submodule.subset_span ⟨⟨m, hmn⟩, rfl⟩)
  refine ⟨ε, hε, x, ⟨fun n ↦ (hxs n).2.1, fun m n hmn ↦ ?_⟩, fun n ↦ (hxs n).2.2⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt m n h
  · rw [← inner_conj_symm, hlt n m h, map_zero]

end General

variable {E : Type u} {F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `b` is an orthonormal basis of eigenvectors of `(T* T)^{1/2}`, with eigenvalues `s i ≥ 0`. -/
structure IsSingularBasis (T : E →L[ℂ] F) {ι : Type*} (b : HilbertBasis ι ℂ E) (s : ι → ℝ) :
    Prop where
  nonneg : ∀ i, 0 ≤ s i
  apply_eq : ∀ i, (T.adjoint ∘L T) (b i) = ((s i ^ 2 : ℝ) : ℂ) • b i

/-- `⟨x, T* T x⟩ = ‖T x‖²`. -/
private theorem norm_sq_eq_inner_adjoint_comp_self (T : E →L[ℂ] F) (x : E) :
    ⟪x, (T.adjoint ∘L T) x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
  simp [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]

/-- If `T* T` is compact, the eigenvectors of `T* T` are a basis of singular vectors of `T`. -/
private theorem exists_isSingularBasis_of_adjoint_comp_self {T : E →L[ℂ] F}
    (hT : IsCompactOperator (T.adjoint ∘L T)) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (s : ι → ℝ), IsSingularBasis T b s := by
  obtain ⟨s, b, nu, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hT
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric
  have hj (j) : (T.adjoint ∘L T) (b j) = nu j • b j := by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev j).1
  refine ⟨s, b, fun i ↦ ‖T (b i)‖, fun i ↦ norm_nonneg _, fun j ↦ ?_⟩
  rw [← norm_sq_eq_inner_adjoint_comp_self, hj, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.1 j]
  simp

/-- A compact operator has a basis of singular vectors. -/
theorem exists_isSingularBasis {T : E →L[ℂ] F} (hT : IsCompactOperator T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (s : ι → ℝ), IsSingularBasis T b s :=
  exists_isSingularBasis_of_adjoint_comp_self (hT.clm_comp _)

/-- In a basis of singular vectors, the singular value at `i` is `‖T b_i‖`. -/
theorem IsSingularBasis.eq_norm {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E} {s : ι → ℝ}
    (h : IsSingularBasis T b s) (i : ι) : s i = ‖T (b i)‖ := by
  have h1 := norm_sq_eq_inner_adjoint_comp_self T (b i)
  rw [h.apply_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
  have h2 : s i ^ 2 = ‖T (b i)‖ ^ 2 := by
    have h3 : ((s i ^ 2 : ℝ) : ℂ) = ((‖T (b i)‖ ^ 2 : ℝ) : ℂ) := by simpa using h1
    exact_mod_cast h3
  exact (pow_left_inj₀ (h.nonneg i) (norm_nonneg _) two_ne_zero).1 h2

/-- A basis of singular vectors of `T`, with values `s`, is one of `T* T`, with values `s²`. -/
theorem IsSingularBasis.adjoint_comp_self {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E}
    {s : ι → ℝ} (h : IsSingularBasis T b s) :
    IsSingularBasis (T.adjoint ∘L T) b fun i ↦ s i ^ 2 := by
  refine ⟨fun i ↦ sq_nonneg _, fun i ↦ ?_⟩
  rw [(ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint.adjoint_eq,
    ContinuousLinearMap.comp_apply, h.apply_eq, map_smul, h.apply_eq, smul_smul]
  congr 1; push_cast; ring

/-- The images of the vectors of a basis of singular vectors are pairwise orthogonal. -/
theorem IsSingularBasis.pairwise {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E}
    {s : ι → ℝ} (h : IsSingularBasis T b s) :
    Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_ℂ = 0 := fun i j hij ↦ by
  beta_reduce
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h.apply_eq,
    inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero]

/-- The sum of the `p`-th powers of the singular numbers, computed in a basis of singular
vectors. -/
theorem tsum_singularValue_rpow_eq {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E} {s : ι → ℝ}
    (h : IsSingularBasis T b s) {p : ℝ} (hp : 0 < p) :
    ∑' n, (T.singularValue n : ℝ≥0∞) ^ p = ∑' i, ENNReal.ofReal (s i) ^ p := by
  obtain rfl : s = fun i ↦ ‖T (b i)‖ := funext h.eq_norm
  let _ : MeasurableSpace ι := ⊤
  simp_rw [coe_rpow_eq_ofReal _ hp.le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [tsum_ofReal_rpow_eq_lintegral_count (fun n ↦ NNReal.coe_nonneg _) hp,
    tsum_ofReal_rpow_eq_lintegral_count (fun i ↦ norm_nonneg (T (b i))) hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [count_lt_singularValue_eq b h.pairwise (le_of_lt ht)]

omit [CompleteSpace E] [CompleteSpace F] in
/-- `T ∈ S^p` in terms of a sum in `[0, ∞]`. -/
theorem memSchatten_iff_tsum_lt_top {p : ℝ} (hp : 0 < p) {T : E →L[ℂ] F} :
    MemSchatten p T ↔ ∑' n, (T.singularValue n : ℝ≥0∞) ^ p < ∞ := by
  simp_rw [coe_rpow_eq_ofReal _ hp.le]
  exact (tsum_ofReal_lt_top_iff_summable fun n ↦ by positivity).symm

omit [CompleteSpace E] in
/-- The operators of `S^p` are compact. -/
theorem MemSchatten.isCompactOperator {p : ℝ} (hp : 0 < p) {T : E →L[ℂ] F} (hT : MemSchatten p T) :
    IsCompactOperator T :=
  ContinuousLinearMap.isCompactOperator_of_summable_singularValue_rpow hp
    (by simpa [MemSchatten, ← NNReal.summable_coe] using hT)

/-- **The definition of the paper** (end of Section 2): `T ∈ S^p` if and only if `T` is compact and
the eigenvalues of `(T* T)^{1/2}`, repeated according to their multiplicity, are in `ℓ^p`. -/
theorem memSchatten_iff_eigenvalues {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] F) :
    MemSchatten p T ↔ IsCompactOperator T ∧ ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (s : ι → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∀ i, (T.adjoint ∘L T) (b i) = ((s i ^ 2 : ℝ) : ℂ) • b i) ∧
        Summable fun i ↦ s i ^ p := by
  have key {ι : Type u} {b : HilbertBasis ι ℂ E} {s : ι → ℝ} (h : IsSingularBasis T b s) :
      MemSchatten p T ↔ Summable fun i ↦ s i ^ p := by
    rw [memSchatten_iff_tsum_lt_top hp, tsum_singularValue_rpow_eq h hp]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (h.nonneg _) hp.le]
    exact tsum_ofReal_lt_top_iff_summable fun i ↦ Real.rpow_nonneg (h.nonneg i) p
  constructor
  · intro h
    have hc := h.isCompactOperator hp
    obtain ⟨ι, b, s, hb⟩ := exists_isSingularBasis hc
    exact ⟨hc, ι, b, s, hb.nonneg, hb.apply_eq, (key hb).1 h⟩
  · rintro ⟨-, ι, b, s, h1, h2, h3⟩
    exact (key ⟨h1, h2⟩).2 h3

omit [CompleteSpace E] [CompleteSpace F] in
/-- The classes `S^p` increase with `p`. -/
theorem MemSchatten.mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {T : E →L[ℂ] F}
    (hT : MemSchatten p T) : MemSchatten q T := by
  refine Summable.of_norm_bounded_eventually_nat hT ?_
  filter_upwards [hT.tendsto_atTop_zero.eventually_le_const one_pos] with n hn
  have h1 : (T.singularValue n : ℝ) ≤ 1 := by
    by_contra! h; exact absurd hn (not_le.2 (Real.one_lt_rpow h hp))
  rw [Real.norm_of_nonneg (by positivity)]
  rcases eq_or_lt_of_le (NNReal.coe_nonneg (T.singularValue n)) with h | h
  · rw [← h, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans_le hpq).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h h1 hpq

/-- Parseval for `⟨x, T* T x⟩` in a basis of singular vectors: `‖T x‖² = ∑ s_i² |⟨b_i, x⟩|²`. -/
private theorem eNorm_apply_sq_eq_tsum {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E}
    {s : ι → ℝ} (h : IsSingularBasis T b s) (x : E) :
    ‖T x‖ₑ ^ 2 = ∑' i, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (s i) ^ 2 := by
  have e1 := b.hasSum_inner_mul_inner x ((T.adjoint ∘L T) x)
  have e2 (i) : ⟪x, b i⟫_ℂ * ⟪b i, (T.adjoint ∘L T) x⟫_ℂ =
      ((‖⟪b i, x⟫_ℂ‖ ^ 2 * s i ^ 2 : ℝ) : ℂ) := by
    have : ⟪b i, (T.adjoint ∘L T) x⟫_ℂ = ⟪(T.adjoint ∘L T) (b i), x⟫_ℂ := by
      exact ((ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric (b i) x).symm
    rw [this, h.apply_eq, inner_smul_left, Complex.conj_ofReal, mul_left_comm,
      ← inner_conj_symm, Complex.conj_mul']
    push_cast; ring
  simp_rw [e2, norm_sq_eq_inner_adjoint_comp_self] at e1
  have e4 := Complex.hasSum_ofReal.1 e1
  have e5 := ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) e4.summable
  rw [e4.tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at e5
  rw [e5]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_pow (h.nonneg i)]

/-- **Jensen's inequality** for the singular numbers: `‖T x‖^p ≤ ∑ s_i^p |⟨x, b_i⟩|²` for `p ≥ 2`
and `‖x‖ ≤ 1`. -/
theorem ofReal_norm_apply_rpow_le {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E} {s : ι → ℝ}
    (h : IsSingularBasis T b s) {p : ℝ} (hp : 2 ≤ p) {x : E} (hx : ‖x‖ ≤ 1) :
    ENNReal.ofReal (‖T x‖ ^ p) ≤ ∑' i, ENNReal.ofReal (s i) ^ p * ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 := by
  have hw : ∑' i, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 ≤ 1 := by
    rw [b.tsum_eNorm_inner_sq]; exact pow_le_one₀ zero_le (by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 hx)
  have hp2 : 1 ≤ p / 2 := by linarith
  have h2 : ‖T x‖ₑ ^ 2 ≤ (∑' i, ENNReal.ofReal (s i) ^ p * ‖⟪b i, x⟫_ℂ‖ₑ ^ 2) ^ (p / 2)⁻¹ := by
    rw [eNorm_apply_sq_eq_tsum h, tsum_eq_iSup_sum]
    refine iSup_le fun t ↦ ?_
    refine (ENNReal.inner_le_weight_mul_Lp_of_nonneg t hp2 _ _).trans ?_
    have h3 : (∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2) ^ (1 - (p / 2)⁻¹) ≤ 1 :=
      ENNReal.rpow_le_one ((sum_le_tsum t).trans hw)
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hp2))
    refine (mul_le_of_le_one_left zero_le h3).trans ?_
    gcongr
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_le_tsum t)
    rw [mul_comm, ← ENNReal.rpow_natCast (ENNReal.ofReal _), ← ENNReal.rpow_mul]
    push_cast
    rw [mul_div_cancel₀ p two_ne_zero]
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
  have h4 := ENNReal.rpow_le_rpow h2 (by linarith : 0 ≤ p / 2)
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h4
  push_cast at h4
  rwa [mul_div_cancel₀ p two_ne_zero] at h4

/-- For `p ≥ 2` and every orthonormal basis, `∑ ‖T b_i‖^p` is at most the sum of the `p`-th powers
of the singular numbers. -/
theorem tsum_norm_apply_rpow_le {p : ℝ} (hp : 2 ≤ p) (T : E →L[ℂ] F) {ι : Type*}
    (b : HilbertBasis ι ℂ E) :
    ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ p) ≤ ∑' n, (T.singularValue n : ℝ≥0∞) ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne (∑' n, (T.singularValue n : ℝ≥0∞) ^ p) ∞ with h | h
  · rw [h]; exact le_top
  obtain ⟨κ, e, s, he⟩ := exists_isSingularBasis
    (((memSchatten_iff_tsum_lt_top hp0).2 h.lt_top).isCompactOperator hp0)
  calc _ ≤ ∑' i, ∑' k, ENNReal.ofReal (s k) ^ p * ‖⟪e k, b i⟫_ℂ‖ₑ ^ 2 :=
        tsum_le_tsum fun i ↦ ofReal_norm_apply_rpow_le he hp (b.orthonormal.1 i).le
    _ = ∑' k, ENNReal.ofReal (s k) ^ p * ∑' i, ‖⟪b i, e k⟫_ℂ‖ₑ ^ 2 := by
        rw [tsum_comm]
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun i ↦ ?_
        rw [← inner_conj_symm, RCLike.eNorm_conj]
    _ = _ := by
        rw [tsum_singularValue_rpow_eq he hp0]
        refine tsum_congr fun k ↦ ?_
        rw [b.tsum_eNorm_inner_sq, ← ofReal_norm, e.orthonormal.1 k]; simp

/-- If `∑ ‖T b_i‖^p < ∞` for every orthonormal basis, then `T` is compact. -/
private theorem isCompactOperator_of_forall_summable {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] F)
    (h : ∀ (ι : Type u) (b : HilbertBasis ι ℂ E), Summable fun i ↦ ‖T (b i)‖ ^ p) :
    IsCompactOperator T := by
  by_contra hn
  obtain ⟨ε, hε, x, hon, hx⟩ := exists_orthonormal_le_norm_apply hn
  obtain ⟨w, b, hw, hb⟩ := hon.toSubtypeRange.exists_hilbertBasis_extension
  have hinj : Function.Injective fun n ↦ (⟨x n, hw ⟨n, rfl⟩⟩ : w) := fun m n hmn ↦
    hon.linearIndependent.injective (congrArg Subtype.val hmn)
  have hs := ((h w b).comp_injective hinj).tendsto_atTop_zero
  have hε' : (0 : ℝ) < ε ^ p := by positivity
  obtain ⟨n, hn⟩ := (hs.eventually_lt_const hε').exists
  refine absurd hn (not_lt.2 ?_)
  simp only [Function.comp_apply, hb]
  gcongr
  exact hx n

/-- **The criterion of Gohberg and Krein** used in the proof of Theorem 5: for `p ≥ 2` a bounded
operator `T` is in `S^p` if and only if `∑ ‖T b_i‖^p < ∞` for every orthonormal basis `(b_i)`. -/
theorem memSchatten_iff_forall_hilbertBasis {p : ℝ} (hp : 2 ≤ p) (T : E →L[ℂ] F) :
    MemSchatten p T ↔
      ∀ (ι : Type u) (b : HilbertBasis ι ℂ E), Summable fun i ↦ ‖T (b i)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun h ι b ↦ ?_, fun h ↦ ?_⟩
  · exact (tsum_ofReal_lt_top_iff_summable fun i ↦ by positivity).1
      ((tsum_norm_apply_rpow_le hp T b).trans_lt ((memSchatten_iff_tsum_lt_top hp0).1 h))
  · obtain ⟨ι, b, s, hb⟩ :=
      exists_isSingularBasis (isCompactOperator_of_forall_summable hp0 T h)
    rw [memSchatten_iff_tsum_lt_top hp0, tsum_singularValue_rpow_eq hb hp0]
    refine lt_of_eq_of_lt (tsum_congr fun i ↦ ?_) (h ι b).tsum_ofReal_lt_top
    rw [hb.eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

omit [CompleteSpace E] in
/-- If `‖T x‖ ≤ C ‖S x‖` for all `x` and `S ∈ S^p`, `p > 0`, then `T ∈ S^p`. -/
theorem MemSchatten.of_norm_apply_le {p : ℝ} (hp : 0 < p) {S : E →L[ℂ] G} (hS : MemSchatten p S)
    {T : E →L[ℂ] F} {C : ℝ} (h : ∀ x, ‖T x‖ ≤ C * ‖S x‖) : MemSchatten p T := by
  have h' (x : E) : ‖T x‖ ≤ (C.toNNReal : ℝ) * ‖S x‖ :=
    (h x).trans (by gcongr; exact Real.le_coe_toNNReal C)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hS.mul_left ((C.toNNReal : ℝ) ^ p))
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  exact_mod_cast ContinuousLinearMap.singularValue_le_mul_of_forall_norm_apply_le h' n

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] in
/-- The ideal property of `S^p`. -/
theorem MemSchatten.comp_comp {p : ℝ} (hp : 0 < p) {T : F →L[ℂ] G} (hT : MemSchatten p T)
    (A : G →L[ℂ] H) (B : E →L[ℂ] F) : MemSchatten p (A ∘L T ∘L B) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hT.mul_left ((‖A‖ * ‖B‖) ^ p))
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  have h2 : ((A ∘L T ∘L B).singularValue n : ℝ) ≤ ‖A‖ * T.singularValue n * ‖B‖ := by
    exact_mod_cast ContinuousLinearMap.singularValue_comp_comp_le A T B n
  linarith [mul_right_comm ‖A‖ (T.singularValue n : ℝ) ‖B‖]

/-- `T* T ∈ S^{p/2}` if and only if `T ∈ S^p`. -/
theorem memSchatten_adjoint_comp_self_iff {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] F) :
    MemSchatten (p / 2) (T.adjoint ∘L T) ↔ MemSchatten p T := by
  have key (hc : IsCompactOperator (T.adjoint ∘L T)) :
      MemSchatten (p / 2) (T.adjoint ∘L T) ↔ MemSchatten p T := by
    obtain ⟨ι, b, s, h⟩ := exists_isSingularBasis_of_adjoint_comp_self hc
    have h2 := h.adjoint_comp_self
    rw [memSchatten_iff_tsum_lt_top (by positivity), memSchatten_iff_tsum_lt_top hp,
      tsum_singularValue_rpow_eq h2 (by positivity), tsum_singularValue_rpow_eq h hp]
    refine iff_of_eq (congrArg (· < ∞) (tsum_congr fun i ↦ ?_))
    rw [ENNReal.ofReal_pow (h.nonneg i), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; push_cast; ring
  exact ⟨fun h ↦ (key (h.isCompactOperator (by positivity))).1 h,
    fun h ↦ (key ((h.isCompactOperator hp).clm_comp _)).2 h⟩

end Tesi
