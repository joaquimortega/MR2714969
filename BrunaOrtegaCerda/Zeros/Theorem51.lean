/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Classes
import BrunaOrtegaCerda.Zeros.LogModulus
import BrunaOrtegaCerda.Zeros.Hardy
import BrunaOrtegaCerda.Disc.Decomposition
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Theorem31

/-!
# Theorem 5.1 and the remarks after it (M15, §5.1, pp. 586–588)

See `blueprint/M15_Theorem51.md`, §§5–7.

* `theorem5_1_A`: zero sequences of `𝒜_p` ⟺ (6) — Theorem 3.1 for `μ = 2π ∑ δ_{a_i}` (cited by
  its pinned statement, M09), `dyadic_iff` (M14), `Δ log |f| = μ` and its converse.
* `theorem5_1_W`: zero sequences of `𝒲_p` ⟺ (7).
  - Necessity: Jensen's formula in the corrected one-sided form
    `N(r) log (R/r) ≤ ⨍_{|z| = R} log |f| + const` (the printed two-sided "`≃`" is false, E-17),
    for all `R` in a dyadic interval, then integration in `R`.
  - Sufficiency for `p > 1`: `u = 𝕂[μ]`, `u⁺ ≤ (2π)⁻¹ ∫ (1 − |ζ|²)²/|1 − ζ̄z|² dμ`
    (`log s + 1 − s ≤ 0`), the Poisson integral
    `∫₀^{2π} |1 − ζ̄ r e^{it}|^{−2} dt = 2π/(1 − r²|ζ|²)`, dyadic discretization and the
    discrete Hardy inequalities (Hardy for the averaging operator fails at `p = 1`); for `p = 1`,
    (7) = (6) and `𝒜_1 ⊂ 𝒲_1`.
* §5.1 remarks: (6) ⇒ (7) (Jensen's inequality for convex functions), the equality case, (6) ⟺ (7)
  for angularly uniform sequences, and "(7) is necessary on the radii for `𝒜_p`, `ℬ_p`"
  (sufficiency of (7) on the radii is Theorem 5.2, M16).

The implementation needs `BrOC.theorem3_1` (M09, `BrunaOrtegaCerda/Theorem31.lean`), cited by its
pinned statement in the blueprint and not imported by the scaffold.

## Implementation notes

* New helper declarations (all with docstrings): `circleAverage_log_norm_le`,
  `radialCondition_one_iff`, `ofReal_one_sub_sq_bounds`, `exists_mem_Ico_dyadic`,
  `tsum_dyadic_rpow_lt_top`.  `ofReal (2⁻¹ ^ n) = 2⁻¹ ^ n` is M14's `Disc.ofReal_inv_two_pow`
  and `(a + b)^p ≤ 2^p (a^p + b^p)` is `rpow_add_le_two_mul` (`Zeros/Classes.lean`).
* `radialCondition_of_memW`: `(a + b)^p ≤ 2^p (a^p + b^p)` is used (valid for all `p ≥ 0`).
* `theorem3_1` is indexed 1-based in `List.TFAE.out` (`T.out 1 5`, `T.out 3 1`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Zeros

variable {ι : Type*}

/-! ## §1 Counting functions and `μ = 2π ∑ δ_{a_i}` -/

/-- A sequence in `𝔻` with finitely many terms in each disc `|z| ≤ r < 1` has a countable index
type. -/
theorem countable_of_finite_norm_le {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) : Countable ι := by
  have h : (univ : Set ι) = ⋃ n : ℕ, {i | ‖a i‖ ≤ 1 - 1 / ((n : ℝ) + 2)} := by
    ext i
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    have hi : 0 < 1 - ‖a i‖ := by
      have := ha i
      rw [mem_ball_zero_iff] at this
      linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hi
    refine ⟨n, ?_⟩
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hc : (univ : Set ι).Countable := by
    rw [h]
    refine countable_iUnion fun n ↦ (hfin _ ?_).countable
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  exact countable_univ_iff.mp hc

/-- `μ(T_{kj}) = 2π n_{kj}`. -/
theorem zeroMeasure_dyadicRegion (a : ι → ℂ) (k j : ℕ) :
    zeroMeasure a (dyadicRegion k j) = ENNReal.ofReal (2 * Real.pi) * dyadicCount a k j := by
  rw [zeroMeasure_apply a (Disc.measurableSet_dyadicRegion k j)]
  rfl

/-- `μ(A_k) = 2π N_k`. -/
theorem zeroMeasure_dyadicAnnulus (a : ι → ℂ) (k : ℕ) :
    zeroMeasure a (dyadicAnnulus k) = ENNReal.ofReal (2 * Real.pi) * annulusCount a k := by
  rw [zeroMeasure_apply a (Disc.measurableSet_dyadicAnnulus k)]
  rfl

/-- `N_k = ∑_{j=1}^{2^k} n_{kj}` (with `n_{kj}`, not the printed `n_{jk}`, E-07). -/
theorem annulusCount_eq_sum (a : ι → ℂ) (k : ℕ) :
    annulusCount a k = ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j := by
  have hμ := zeroMeasure_dyadicAnnulus a k
  rw [Disc.dyadicAnnulus_eq_biUnion, measure_biUnion_finset] at hμ
  · simp_rw [zeroMeasure_dyadicRegion] at hμ
    rw [← Finset.mul_sum] at hμ
    exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).1 hμ).symm
  · intro j _ j' _ hjj'
    exact Disc.disjoint_dyadicRegion (by simpa using hjj')
  · intro j _
    exact Disc.measurableSet_dyadicRegion k j

/-- (6) in terms of `μ = 2π ∑ δ_{a_i}`. -/
theorem dyadicCondition_iff_zeroMeasure {p : ℝ} (hp : 0 ≤ p) (a : ι → ℂ) :
    DyadicCondition p a ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), zeroMeasure a (dyadicRegion k j) ^ p < ∞ := by
  have hc0 : (ENNReal.ofReal (2 * Real.pi)) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hctop : (ENNReal.ofReal (2 * Real.pi)) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  have key : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), zeroMeasure a (dyadicRegion k j) ^ p =
      (ENNReal.ofReal (2 * Real.pi)) ^ p * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp_rw [zeroMeasure_dyadicRegion, ENNReal.mul_rpow_of_nonneg _ _ hp]
    rw [← Finset.mul_sum, mul_left_comm]
  rw [DyadicCondition, key]
  constructor
  · intro h
    exact ENNReal.mul_lt_top hctop.lt_top h
  · intro h
    by_contra hS
    rw [not_lt, top_le_iff] at hS
    rw [hS, ENNReal.mul_top hc0] at h
    exact lt_irrefl _ h

/-! ## §2 The class `𝒜_p` -/

/-- Theorem 5.1, first part, `⇒`. -/
theorem dyadicCondition_of_memA {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ} (hf : MemA p f)
    (ha : IsZeroSeqOf f a) : DyadicCondition p a := by
  have hμ := zeroMeasure_lt_top ha.finite_norm_le
  have hu := ha.isWeakLaplacian_log_norm
  have T := theorem3_1 (E := ℂ) (by rw [Complex.finrank_real_complex]) isC2Domain_disc hμ hp
  have h0 : ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
      IsWeakLaplacian disc u (zeroMeasure a) := ⟨_, hf.2.2, hu⟩
  have h5 := (T.out 1 5).1 h0
  have h1 := h5 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := (dyadic_iff (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ hp hμ).1 h1
  exact (dyadicCondition_iff_zeroMeasure (by linarith) a).2 h2

/-- Theorem 5.1, first part, `⇐`. -/
theorem exists_memA_of_dyadicCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h6 : DyadicCondition p a) :
    ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by
  have hμ := zeroMeasure_lt_top hfin
  have T := theorem3_1 (E := ℂ) (by rw [Complex.finrank_real_complex]) isC2Domain_disc hμ hp
  have h2 := (dyadic_iff (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ hp hμ).2
    ((dyadicCondition_iff_zeroMeasure (by linarith) a).1 h6)
  have h3 : ∃ lam ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in disc, localMaximal disc lam (zeroMeasure a) x ^ p < ∞ :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h2⟩
  obtain ⟨u, hu⟩ := (T.out 3 1).1 h3
  obtain ⟨g, hg, hae⟩ := exists_isZeroSeqOf_log_norm_ae_eq ha hfin hu.2
  exact ⟨g, ⟨hg.1, hg.2.1, hu.1.ae_eq (hae.mono fun z hz ↦ hz.symm)⟩, hg⟩

/-! ## §3 The class `𝒲_p`: necessity of (7) -/

/-- `⨍_{|z| = R} log |f| ≤ (2π)⁻¹ ∫₀^{2π} log⁺ |f(R e^{it})| dt` for `R ∈ (0, 1)`. -/
theorem circleAverage_log_norm_le {f : ℂ → ℂ} {a : ι → ℂ} (h : IsZeroSeqOf f a) {R : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖ := by
  have hsub : sphere (0 : ℂ) |R| ⊆ disc := fun z hz ↦ by
    have : ‖z‖ = |R| := by simpa using hz
    rw [mem_ball_zero_iff, this, abs_of_pos hR.1]; exact hR.2
  have hmer : MeromorphicOn f (sphere (0 : ℂ) |R|) := fun z hz ↦
    (h.analyticOnNhd z (hsub hz)).meromorphicAt
  have hmono := Real.circleAverage_mono hmer.circleIntegrable_log_norm
    hmer.circleIntegrable_posLog_norm (f₂ := fun z ↦ Real.posLog ‖f z‖) fun x _ ↦ by
      rw [Real.posLog_apply]; exact le_max_right _ _
  refine hmono.trans (le_of_eq ?_)
  rw [Real.circleAverage_def, smul_eq_mul]
  simp [circleMap]

/-- **Jensen on one annulus** (p. 587, corrected form of the printed "`N(r)(1 − r) ≃ …`"): there
is `D ≥ 0` with `2^{−k} N_k ≤ 8 ((2π)⁻¹ ∫₀^{2π} log⁺ |f(Re^{it})| dt + D)` for every `k` and every
`R ∈ [1 − 2^{−k−2}, 1 − 2^{−k−3})`. -/
theorem exists_annulusCount_le {f : ℂ → ℂ} {a : ι → ℂ} (ha : IsZeroSeqOf f a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ R ∈ Ico (1 - (2 : ℝ)⁻¹ ^ (k + 2)) (1 - (2 : ℝ)⁻¹ ^ (k + 3)),
      (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k ≤
        ENNReal.ofReal (8 * ((2 * Real.pi)⁻¹ *
          (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) + D)) := by
  obtain ⟨m, C, hJ⟩ := exists_jensen ha
  refine ⟨m * Real.log 2 + |C|, by positivity, fun k R hR ↦ ?_⟩
  set x : ℝ := (2 : ℝ)⁻¹ ^ (k + 2) with hx
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := by
    have : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [hx]; norm_num at this ⊢; linarith
  have e1 : (2 : ℝ)⁻¹ ^ (k + 1) = 2 * x := by rw [hx, pow_succ _ (k + 1)]; ring
  have e3 : (2 : ℝ)⁻¹ ^ (k + 3) = x / 2 := by rw [hx, pow_succ _ (k + 2)]; ring
  have e0 : (2 : ℝ)⁻¹ ^ k = 4 * x := by
    rw [hx, pow_add]; norm_num; ring
  have hR1 : 1 - x ≤ R := hR.1
  have hR2 : R < 1 - x / 2 := by have := hR.2; rw [e3] at this; exact this
  have hR01 : R ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set S : Set ι := {i | a i ∈ dyadicAnnulus k} with hS
  have hSfin : S.Finite := (ha.finite_norm_le (1 - 2⁻¹ ^ (k + 1)) (by
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      linarith)).subset fun i hi ↦ hi.2
  have hmem : ∀ i ∈ hSfin.toFinset, 0 < ‖a i‖ ∧ ‖a i‖ ≤ R := by
    intro i hi
    have hi' : a i ∈ dyadicAnnulus k := by simpa [hS] using hi
    obtain ⟨h1, h2⟩ := hi'
    rw [e1] at h2
    rw [e0] at h1
    exact ⟨by linarith, by linarith⟩
  have hJ' := hJ R hR01 hSfin.toFinset hmem
  have hlog : ∀ i ∈ hSfin.toFinset, x / 2 ≤ Real.log (R / ‖a i‖) := by
    intro i hi
    have hi' : a i ∈ dyadicAnnulus k := by simpa [hS] using hi
    obtain ⟨-, h2⟩ := hi'
    rw [e1] at h2
    have hpos : 0 < ‖a i‖ := (hmem i hi).1
    have h3 : 1 + x ≤ R / ‖a i‖ := by
      rw [le_div_iff₀ hpos]; nlinarith
    have h4 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + x)
    have h5 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; nlinarith
    have h6 : Real.log (1 + x) ≤ Real.log (R / ‖a i‖) :=
      Real.log_le_log (by positivity) h3
    linarith
  have hsum : (hSfin.toFinset.card : ℝ) * (x / 2) ≤
      ∑ i ∈ hSfin.toFinset, Real.log (R / ‖a i‖) := by
    have := Finset.card_nsmul_le_sum hSfin.toFinset (fun i ↦ Real.log (R / ‖a i‖)) (x / 2) hlog
    simpa using this
  have havg := (hJ'.trans (circleAverage_log_norm_le ha hR01))
  have hlogR : -Real.log 2 ≤ Real.log R := by
    have : Real.log (1 / 2) ≤ Real.log R :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [one_div, Real.log_inv] at this
    exact this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmlog : -(m * Real.log 2) ≤ m * Real.log R := by
    have := mul_le_mul_of_nonneg_left hlogR hm0
    linarith
  have hN : annulusCount a k = (hSfin.toFinset.card : ℝ≥0∞) := by
    unfold annulusCount
    rw [← hS, hSfin.encard_eq_coe_toFinset_card]
    simp
  rw [hN, ← Disc.ofReal_inv_two_pow, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [e0]
  have := neg_abs_le C
  nlinarith [abs_nonneg C, le_abs_self C]

/-- `(2^{−k})^{p+1} N^p = 8 · 2^{−k−3} (2^{−k} N)^p` in `ℝ≥0∞`, `p ≥ 0` (the last step of
`radialCondition_of_memW`). -/
private theorem inv_two_pow_rpow_add_one_mul {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (N : ℝ≥0∞) :
    ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * N ^ p =
      8 * ((2 : ℝ≥0∞)⁻¹ ^ (k + 3) * ((2 : ℝ≥0∞)⁻¹ ^ k * N) ^ p) := by
  have hne0 : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := by simp
  have hnetop : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := by simp
  have h8 : (8 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (k + 3) = (2 : ℝ≥0∞)⁻¹ ^ k := by
    rw [pow_add]
    have : (8 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 3 = 1 := by
      rw [show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← mul_pow,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
    rw [show (8 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞)⁻¹ ^ 3) =
      (8 * (2 : ℝ≥0∞)⁻¹ ^ 3) * (2 : ℝ≥0∞)⁻¹ ^ k by ring, this, one_mul]
  rw [ENNReal.rpow_add _ _ hne0 hnetop, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp]
  calc ((2 : ℝ≥0∞)⁻¹ ^ k) ^ p * (2 : ℝ≥0∞)⁻¹ ^ k * N ^ p
      = (2 : ℝ≥0∞)⁻¹ ^ k * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ p * N ^ p) := by ring
    _ = (8 * (2 : ℝ≥0∞)⁻¹ ^ (k + 3)) *
        (((2 : ℝ≥0∞)⁻¹ ^ k) ^ p * N ^ p) := by rw [h8]
    _ = _ := by ring

/-- **Necessity of (7)** (p. 587), via Jensen's formula. -/
theorem radialCondition_of_memW {p : ℝ} (hp : 0 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ} (hf : MemW p f)
    (ha : IsZeroSeqOf f a) : RadialCondition p a := by
  obtain ⟨D, hD0, hD⟩ := exists_annulusCount_le ha
  set c : ℝ≥0∞ := ENNReal.ofReal (8 * (2 * Real.pi)⁻¹) ^ p
  set d : ℝ≥0∞ := ENNReal.ofReal (8 * D) ^ p
  set Φ : ℝ → ℝ≥0∞ := fun R ↦
    ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) ^ p
  have hΦfin : ∫⁻ r in Ioo (0 : ℝ) 1, Φ r < ∞ := hf.2.2
  set Iv : ℕ → Set ℝ := fun k ↦ Ico (1 - (2 : ℝ)⁻¹ ^ (k + 2)) (1 - (2 : ℝ)⁻¹ ^ (k + 3)) with hI
  have hIsub : ∀ k, Iv k ⊆ Ioo (0 : ℝ) 1 := fun k R hR ↦ by
    have h1 : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 3) := by positivity
    have := hR.1; have := hR.2
    constructor <;> norm_num at h1 <;> linarith [hR.1, hR.2]
  have hIdisj : Pairwise (Function.onFun Disjoint Iv) := by
    have key : ∀ k k' : ℕ, k < k' → Disjoint (Iv k) (Iv k') := fun k k' hkk ↦ by
      rw [Set.disjoint_left]
      intro R hR hR'
      have : (2 : ℝ)⁻¹ ^ (k' + 2) ≤ (2 : ℝ)⁻¹ ^ (k + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hR.2, hR'.1]
    intro k k' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k k' h
    · exact (key k' k h).symm
  have hIvol : ∀ k, volume (Iv k) = (2 : ℝ≥0∞)⁻¹ ^ (k + 3) := fun k ↦ by
    rw [hI, Real.volume_Ico, ← Disc.ofReal_inv_two_pow]
    congr 1
    rw [pow_succ _ (k + 2)]; ring
  have hpt : ∀ k, ∀ R ∈ Iv k, ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) ^ p ≤
      2 ^ p * (c * Φ R + d) := by
    intro k R hR
    have h1 := hD k R hR
    have hJ0 : 0 ≤ ∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖ :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ Real.posLog_nonneg
    have hsplit : ENNReal.ofReal (8 * ((2 * Real.pi)⁻¹ *
        (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) + D)) =
        ENNReal.ofReal (8 * (2 * Real.pi)⁻¹) * ENNReal.ofReal
          (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) +
        ENNReal.ofReal (8 * D) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1; ring
    rw [hsplit] at h1
    calc _ ≤ (ENNReal.ofReal (8 * (2 * Real.pi)⁻¹) * ENNReal.ofReal
          (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) +
        ENNReal.ofReal (8 * D)) ^ p := ENNReal.rpow_le_rpow h1 hp
      _ ≤ 2 ^ p * ((ENNReal.ofReal (8 * (2 * Real.pi)⁻¹) * ENNReal.ofReal
          (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖)) ^ p +
          ENNReal.ofReal (8 * D) ^ p) := rpow_add_le_two_mul hp _ _
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  have hterm : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 3) * ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) ^ p ≤
      2 ^ p * (c * (∫⁻ R in Iv k, Φ R) + d * (2 : ℝ≥0∞)⁻¹ ^ (k + 3)) := fun k ↦ by
    have hmeas : MeasurableSet (Iv k) := measurableSet_Ico
    calc (2 : ℝ≥0∞)⁻¹ ^ (k + 3) * ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) ^ p
        = ∫⁻ _ in Iv k, ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) ^ p := by
          rw [setLIntegral_const, hIvol, mul_comm]
      _ ≤ ∫⁻ R in Iv k, 2 ^ p * (c * Φ R + d) := setLIntegral_mono' hmeas (hpt k)
      _ = 2 ^ p * (c * (∫⁻ R in Iv k, Φ R) + d * (2 : ℝ≥0∞)⁻¹ ^ (k + 3)) := by
          have h2p : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp (by simp)
          have hcne : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' _ _ h2p, lintegral_add_right' _ measurable_const.aemeasurable,
            lintegral_const_mul' _ _ hcne, setLIntegral_const, hIvol]
  have hsum : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 3) *
      ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) ^ p < ∞ := by
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have h1 : ∑' k : ℕ, (∫⁻ R in Iv k, Φ R) < ∞ := by
      rw [← lintegral_iUnion (fun k ↦ measurableSet_Ico) hIdisj]
      exact lt_of_le_of_lt (lintegral_mono_set (iUnion_subset hIsub)) hΦfin
    have h2 : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 3) < ∞ := by
      simp_rw [pow_add]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      simp only [ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    have hcne : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
    have hdne : d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
    exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hp (by simp)).lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hcne.lt_top h1,
        ENNReal.mul_lt_top hdne.lt_top h2⟩)
  simp_rw [RadialCondition, inv_two_pow_rpow_add_one_mul hp]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (by simp) hsum

/-! ## §4 The class `𝒲_p`: sufficiency of (7) -/

/-- **`u⁺ ≲ ∫ (1 − |ζ|²)²/|1 − ζ̄z|² dμ`, pointwise** (p. 587, "because `log s + 1 − s ≤ 0`"):
`K(z, ζ) ≤ (2π)⁻¹ (1 − |ζ|²)²/|1 − ζ̄ z|²` on `𝔻 × 𝔻` (also at `ζ = z`). -/
theorem discKernel_le_poisson {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    discKernel z ζ ≤ (2 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) := by
  have hD : 0 < ‖1 - conj ζ * z‖ := OC.norm_one_sub_conj_mul_pos hζ hz
  have hid := OC.norm_one_sub_conj_mul_sq_sub ζ z
  have hζ1 : ‖ζ‖ < 1 := by simpa using hζ
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hc : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hd : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set D := ‖1 - conj ζ * z‖ with hDdef
  have hY : 0 ≤ (1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2 := by positivity
  have hbracket : Real.log (‖ζ - z‖ ^ 2 / D ^ 2) + (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / D ^ 2 +
      ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 ≤ 2 * ((1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2) := by
    by_cases hzz : ζ = z
    · subst hzz
      have hDz : D = 1 - ‖ζ‖ ^ 2 := OC.norm_one_sub_conj_mul_self hz
      rw [hDz]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, Real.log_zero, zero_add]
      have h1 : (1 - ‖ζ‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2) ^ 2 = 1 := by
        rw [← sq]; exact div_self (pow_ne_zero 2 hc.ne')
      have h2 : (1 - ‖ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2) = 1 := div_self hc.ne'
      have h3 : (1 - ‖ζ‖ ^ 2) ^ 2 / (1 - ‖ζ‖ ^ 2) ^ 2 = 1 := div_self (pow_ne_zero 2 hc.ne')
      rw [h1, h2, h3]
      nlinarith [norm_nonneg ζ]
    · have hpos : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzz)
      have hu : 0 < ‖ζ - z‖ ^ 2 / D ^ 2 := by positivity
      have hlog := Real.log_le_sub_one_of_pos hu
      have hu' : ‖ζ - z‖ ^ 2 / D ^ 2 = 1 - (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / D ^ 2 := by
        rw [← hid]; field_simp; ring
      have h3 : ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 ≤ (1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2 := by
        rw [div_pow]
        have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        calc ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2) ≤ 1 * ((1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2) := by gcongr
          _ = _ := one_mul _
      rw [hu'] at hlog ⊢
      linarith
  unfold discKernel
  calc (4 * Real.pi)⁻¹ * _ ≤ (4 * Real.pi)⁻¹ * (2 * ((1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2)) := by
        gcongr
    _ = (2 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) ^ 2 / D ^ 2) := by
        field_simp; ring

/-- **The Poisson integral**: `∫₀^{2π} |1 − ζ̄ r e^{it}|^{−2} dt = 2π/(1 − r²|ζ|²)` (mean value
property of the harmonic function `z ↦ Re((1 + ζ̄z)/(1 − ζ̄z))`). -/
theorem lintegral_circle_inv_normSq {ζ : ℂ} (hζ : ζ ∈ disc) {r : ℝ} (hr : |r| ≤ 1) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖1 - conj ζ * circleMap 0 r t‖⁻¹ ^ 2) =
      ENNReal.ofReal (2 * Real.pi / (1 - r ^ 2 * ‖ζ‖ ^ 2)) := by
  have hζ1 : ‖ζ‖ < 1 := by simpa using hζ
  have hr1 : |r| ≤ 1 := hr
  have hne : ∀ z ∈ closedBall (0 : ℂ) |r|, 1 - conj ζ * z ≠ 0 := by
    intro z hz
    apply OC.one_sub_conj_mul_ne_zero (a := ζ) (ζ := z)
    have hz' : ‖z‖ ≤ |r| := by simpa using hz
    calc ‖ζ‖ * ‖z‖ ≤ ‖ζ‖ * 1 := by gcongr; exact hz'.trans hr1
      _ < 1 := by linarith
  have hharm : InnerProductSpace.HarmonicOnNhd (Disc.poissonPart ζ) (closedBall 0 |r|) :=
    (Disc.harmonicOnNhd_poissonPart ζ).mono hne
  have hmean := hharm.circleAverage_eq
  rw [Real.circleAverage_def] at hmean
  have hp0 : Disc.poissonPart ζ 0 = 1 - ‖ζ‖ ^ 2 := by simp [Disc.poissonPart]
  have hden : 0 < 1 - r ^ 2 * ‖ζ‖ ^ 2 := by
    have : r ^ 2 ≤ 1 := by nlinarith [abs_nonneg r, sq_abs r]
    nlinarith [norm_nonneg ζ, sq_nonneg r]
  have hc : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hD : ∀ t, ‖1 - conj ζ * circleMap 0 r t‖ ≠ 0 := fun t ↦
    norm_ne_zero_iff.2 (hne _ (by simp [circleMap]))
  have hpt : ∀ t, Disc.poissonPart ζ (circleMap 0 r t) =
      (1 - ‖ζ‖ ^ 2) * (1 - r ^ 2 * ‖ζ‖ ^ 2) * (‖1 - conj ζ * circleMap 0 r t‖⁻¹) ^ 2 := by
    intro t
    have hne' : 1 - conj ζ * circleMap 0 r t ≠ 0 := norm_ne_zero_iff.1 (hD t)
    unfold Disc.poissonPart
    rw [Disc.re_div_one_add _ hne']
    have hw : ‖conj ζ * circleMap 0 r t‖ ^ 2 = r ^ 2 * ‖ζ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, norm_circleMap_zero, mul_pow, sq_abs]; ring
    rw [hw, inv_pow, div_eq_mul_inv]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul, hp0, smul_eq_mul] at hmean
  set I := ∫ t in (0 : ℝ)..2 * Real.pi, (‖1 - conj ζ * circleMap 0 r t‖⁻¹) ^ 2 with hI
  have hI' : I = 2 * Real.pi / (1 - r ^ 2 * ‖ζ‖ ^ 2) := by
    rw [eq_div_iff hden.ne']
    have h2 : (2 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) * (1 - r ^ 2 * ‖ζ‖ ^ 2) * I) = 1 - ‖ζ‖ ^ 2 :=
      hmean
    field_simp at h2
    nlinarith [h2, hc, Real.pi_pos]
  have hcont : Continuous fun t ↦ (‖1 - conj ζ * circleMap 0 r t‖⁻¹) ^ 2 := by
    have : Continuous fun t ↦ ‖1 - conj ζ * circleMap 0 r t‖ := by
      have := continuous_circleMap (0 : ℂ) r
      fun_prop
    exact (this.inv₀ hD).pow 2
  rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← hI, hI']
  · exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun t ↦ by positivity

/-- `𝕂[μ](z)⁺ ≤ (2π)⁻¹ ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ(ζ)`. -/
theorem ofReal_discSolution_le (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (discSolution μ z) ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ := by
  unfold discSolution
  refine (ofReal_integral_le_lintegral_ofReal _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (discKernel_le_poisson hz hζ)

/-- **The circle averages of `u⁺`** (p. 587):
`∫₀^{2π} 𝕂[μ](re^{it})⁺ dt ≤ ∫_𝔻 (1 − |ζ|²)²/(1 − r²|ζ|²) dμ(ζ)`. -/
theorem lintegral_circle_discSolution_le (μ : Measure ℂ) [SFinite μ] {r : ℝ} (hr : |r| < 1) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (discSolution μ (circleMap 0 r t)) ≤
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)) ∂μ := by
  have hmem : ∀ t, circleMap 0 r t ∈ disc := fun t ↦ by
    simpa [circleMap] using hr
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (ζ : ℂ) ↦
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * circleMap 0 r t‖ ^ 2)) := by
    have := continuous_circleMap (0 : ℂ) r
    unfold Function.uncurry
    fun_prop
  calc ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (discSolution μ (circleMap 0 r t))
      ≤ ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ ζ in disc, ENNReal.ofReal
            ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * circleMap 0 r t‖ ^ 2) ∂μ :=
        lintegral_mono fun t ↦ ofReal_discSolution_le μ (hmem t)
    _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ t in Ioc 0 (2 * Real.pi),
          ∫⁻ ζ in disc, ENNReal.ofReal
            ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * circleMap 0 r t‖ ^ 2) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ ζ in disc, (∫⁻ (t : ℝ) in Ioc 0 (2 * Real.pi),
            ENNReal.ofReal
            ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * circleMap 0 r t‖ ^ 2)) ∂μ := by
        rw [lintegral_lintegral_swap hmeas.aemeasurable]
    _ = ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
        have hζ1 : ‖ζ‖ < 1 := by simpa using hζ
        have hden : 0 < 1 - r ^ 2 * ‖ζ‖ ^ 2 := by
          have : r ^ 2 < 1 := by nlinarith [abs_nonneg r, sq_abs r]
          nlinarith [norm_nonneg ζ, sq_nonneg r]
        have h1 : ∀ t, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * circleMap 0 r t‖ ^ 2) =
            ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) *
              ENNReal.ofReal (‖1 - conj ζ * circleMap 0 r t‖⁻¹ ^ 2) := fun t ↦ by
          rw [← ENNReal.ofReal_mul (by positivity), inv_pow, div_eq_mul_inv]
        simp_rw [h1]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_circle_inv_normSq hζ hr.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hden.ne']

/-- (7) at `p = 1` as a series `∑ 2^{−2k} N_k`. -/
theorem radialCondition_one_iff (a : ι → ℂ) :
    RadialCondition 1 a ↔ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * annulusCount a k < ∞ := by
  have h : ∀ k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k) ^ ((1 : ℝ) + 1) * annulusCount a k ^ (1 : ℝ) =
      (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * annulusCount a k := fun k ↦ by
    rw [one_add_one_eq_two, ENNReal.rpow_two, ← pow_mul, mul_comm k 2, ENNReal.rpow_one]
  simp only [RadialCondition, h]

/-- On the annulus `A_k`, `(1 − |ζ|²)²` is comparable to `2^{−2k}`. -/
theorem ofReal_one_sub_sq_bounds {k : ℕ} {ζ : ℂ} (hζ : ζ ∈ dyadicAnnulus k) :
    (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) ≤ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∧
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ≤ 4 * (2 : ℝ≥0∞)⁻¹ ^ (2 * k) := by
  obtain ⟨h1, h2⟩ := Disc.one_sub_norm_mem_of_mem_dyadicAnnulus hζ
  have h0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hz1 : ‖ζ‖ < 1 := by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))]
  have e := Disc.ofReal_inv_two_pow
  constructor
  · rw [← e]
    apply ENNReal.ofReal_le_ofReal
    have : (2 : ℝ)⁻¹ ^ (2 * k + 2) = ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [this]
    have : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith
    have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    exact pow_le_pow_left₀ hp this 2
  · have : ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ (2 * k)) = 4 * (2 : ℝ≥0∞)⁻¹ ^ (2 * k) := by
      rw [ENNReal.ofReal_mul (by norm_num), e]; simp
    rw [← this]
    apply ENNReal.ofReal_le_ofReal
    have h3 : 1 - ‖ζ‖ ^ 2 ≤ 2 * (2 : ℝ)⁻¹ ^ k := by nlinarith
    have h4 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith
    calc (1 - ‖ζ‖ ^ 2) ^ 2 ≤ (2 * (2 : ℝ)⁻¹ ^ k) ^ 2 := pow_le_pow_left₀ h4 h3 2
      _ = 4 * (2 : ℝ)⁻¹ ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring_nf

/-- `∫_𝔻 (1 − |ζ|²)² dμ < ∞ ⟺ ∑ 2^{−2k} N_k < ∞` (p. 587), for `μ = 2π ∑ δ_{a_i}` with finitely
many `a_i = 0`. -/
theorem lintegral_one_sub_sq_zeroMeasure_lt_top_iff (a : ι → ℂ) (hfin0 : {i | a i = 0}.Finite) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(zeroMeasure a) < ∞ ↔
      RadialCondition 1 a := by
  set g : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) with hg
  set h : ℂ → ℝ≥0∞ := disc.indicator g with hh
  have hout : ∀ ζ ∉ disc, h ζ = 0 := fun ζ hζ ↦ indicator_of_notMem hζ _
  have hint : ∫⁻ ζ in disc, g ζ ∂(zeroMeasure a) =
      ENNReal.ofReal (2 * Real.pi) * ∑' i, h (a i) := by
    rw [← lintegral_indicator measurableSet_ball, lintegral_zeroMeasure]
  have h0 : h 0 = 1 := by simp [hh, hg]
  have hn0 : ({i | a i = 0}.encard : ℝ≥0∞) ≠ ⊤ := by
    have := hfin0.encard_lt_top
    simpa using this.ne
  rw [hint, tsum_eq_add_tsum_dyadicAnnulus a hout, h0, mul_one, radialCondition_one_iff]
  have hc : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hind : ∀ k ζ, ζ ∈ dyadicAnnulus k → h ζ = g ζ := fun k ζ hζ ↦
    indicator_of_mem (Disc.dyadicAnnulus_subset_disc k hζ) _
  have hup : ∀ k, ∑' i, (dyadicAnnulus k).indicator h (a i) ≤
      4 * (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * annulusCount a k := fun k ↦
    tsum_indicator_dyadicAnnulus_le a k fun ζ hζ ↦ by
      rw [hind k ζ hζ]; exact (ofReal_one_sub_sq_bounds hζ).2
  have hlo : ∀ k, (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) * annulusCount a k ≤
      ∑' i, (dyadicAnnulus k).indicator h (a i) := fun k ↦
    le_tsum_indicator_dyadicAnnulus a k fun ζ hζ ↦ by
      rw [hind k ζ hζ]; exact (ofReal_one_sub_sq_bounds hζ).1
  constructor
  · intro hlt
    have hS : ∑' k : ℕ, ∑' i, (dyadicAnnulus k).indicator h (a i) < ⊤ := by
      by_contra hS
      rw [not_lt, top_le_iff] at hS
      rw [hS, add_top, ENNReal.mul_top hc0] at hlt
      exact lt_irrefl _ hlt
    have h1 : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ 2 * ((2 : ℝ≥0∞)⁻¹ ^ (2 * k) * annulusCount a k) < ⊤ := by
      refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) hS
      refine le_trans (le_of_eq ?_) (hlo k)
      rw [← mul_assoc, ← pow_add]; ring_nf
    rw [ENNReal.tsum_mul_left] at h1
    by_contra hR
    rw [not_lt, top_le_iff] at hR
    rw [hR, ENNReal.mul_top (by simp)] at h1
    exact lt_irrefl _ h1
  · intro hlt
    refine ENNReal.mul_lt_top hc.lt_top (ENNReal.add_lt_top.2 ⟨hn0.lt_top, ?_⟩)
    refine lt_of_le_of_lt (tsum_le_tsum hup) ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp) hlt

/-- (7) for `p ≥ 1` implies (7) for `p = 1` (Hölder; "as corresponds to `𝒲_p ⊂ 𝒲_1`"). -/
theorem radialCondition_one_of_radialCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ}
    (h7 : RadialCondition p a) : RadialCondition 1 a := by
  have hx : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ p := by
    intro x
    rcases le_total x 1 with h | h
    · exact h.trans le_self_add
    · refine le_add_left ?_
      calc x = x ^ (1 : ℝ) := (ENNReal.rpow_one x).symm
        _ ≤ x ^ p := ENNReal.rpow_le_rpow_of_exponent_le h hp
  have hgeo : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k < ∞ := by
    rw [ENNReal.tsum_geometric]
    simp
  have hsum : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k + ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * annulusCount a k ^ p)
      < ∞ := by
    rw [tsum_add]
    exact ENNReal.add_lt_top.2 ⟨hgeo, h7⟩
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) hsum
  have hne0 : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := by simp
  have hnetop : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := by simp
  rw [one_add_one_eq_two, ENNReal.rpow_two, ENNReal.rpow_one, ENNReal.rpow_add _ _ hne0 hnetop,
    ENNReal.rpow_one, sq]
  calc (2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k
      = (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) := by ring
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ k * (1 + ((2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k) ^ p) := by
      gcongr; exact hx _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; ring

/-- **Per-radius bound** (step of the sufficiency): for `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`,
`∫₀^{2π} 𝕂[μ](re^{it})⁺ dt ≤ 2π (#{i : a_i = 0} + 4 ∑_{k<m} 2^{−k}N_k
  + 8 ∑_{k'} 2^{−k'} (2^{−(m+k')} N_{m+k'}))`. -/
theorem lintegral_circle_discSolution_le_dyadic {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {m : ℕ} {r : ℝ}
    (hr : r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1))) :
    ∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t)) ≤
      ENNReal.ofReal (2 * Real.pi) * (({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k))) := by
  have := countable_of_finite_norm_le ha hfin
  have : SFinite (zeroMeasure a) := by unfold zeroMeasure; infer_instance
  have hr0 : 0 ≤ r := by
    have : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hr.1]
  have hr1 : r < 1 := by
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    linarith [hr.2]
  have habs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  refine (lintegral_circle_discSolution_le (zeroMeasure a) habs).trans ?_
  rw [← lintegral_indicator measurableSet_ball, lintegral_zeroMeasure]
  gcongr
  exact tsum_kernel_le_dyadic a hr

/-- Every `r ∈ [0, 1)` lies in some `[1 − 2^{−m}, 1 − 2^{−m−1})`. -/
theorem exists_mem_Ico_dyadic {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ m : ℕ, r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1)) := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 1 - r) (y := (2 : ℝ)⁻¹)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  exact ⟨n, by linarith, by linarith⟩

/-- The series bound for the dyadic discretization, from the discrete Hardy inequalities. -/
theorem tsum_dyadic_rpow_lt_top {p : ℝ} (hp : 1 < p) {a : ι → ℂ} {n₀ : ℝ≥0∞} (hn₀ : n₀ ≠ ⊤)
    (h7 : RadialCondition p a) :
    ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (n₀ + 4 * ∑ k ∈ Finset.range m,
        (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
      8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k))) ^ p
      < ∞ := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 ≤ p := by linarith
  set x : ℕ → ℝ≥0∞ := fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k with hx
  have hR : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p < ∞ := by
    have h : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p =
        ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * annulusCount a k ^ p := fun k ↦ by
      have hne0 : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := by simp
      have hnetop : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := by simp
      rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.rpow_add _ _ hne0 hnetop,
        ENNReal.rpow_one]
      ring
    simp_rw [h]
    exact h7
  obtain ⟨C₁, -, hardy1⟩ := hardy_left hp1
  obtain ⟨C₂, -, hardy2⟩ := hardy_right hp
  have hgeo : ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m < ∞ := by
    rw [ENNReal.tsum_geometric]; simp
  have h3 : ∀ m : ℕ, (n₀ + 4 * ∑ k ∈ Finset.range m, x k +
      8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p ≤
      3 ^ (p - 1) * (n₀ ^ p + 4 ^ p * (∑ k ∈ Finset.range m, x k) ^ p +
        8 ^ p * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p) := fun m ↦ by
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 3))
      ![n₀, 4 * ∑ k ∈ Finset.range m, x k, 8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)] hp1
    simpa [Fin.sum_univ_three, ENNReal.mul_rpow_of_nonneg _ _ hp0] using this
  have hmul : ∀ m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (n₀ + 4 * ∑ k ∈ Finset.range m, x k +
      8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p ≤
      3 ^ (p - 1) * (n₀ ^ p * (2 : ℝ≥0∞)⁻¹ ^ m +
        4 ^ p * ((2 : ℝ≥0∞)⁻¹ ^ m * (∑ k ∈ Finset.range m, x k) ^ p) +
        8 ^ p * ((2 : ℝ≥0∞)⁻¹ ^ m * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p)) :=
    fun m ↦ by
      calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m * (3 ^ (p - 1) * (n₀ ^ p + 4 ^ p * (∑ k ∈ Finset.range m, x k) ^ p +
        8 ^ p * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p)) := by gcongr; exact h3 m
        _ = _ := by ring
  refine lt_of_le_of_lt (tsum_le_tsum hmul) ?_
  rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  have hfin1 : ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑ k ∈ Finset.range m, x k) ^ p < ⊤ :=
    lt_of_le_of_lt (hardy1 x) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)
  have hfin2 : ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p < ⊤ :=
    lt_of_le_of_lt (hardy2 x) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)
  have hc : ∀ q : ℝ≥0∞, q ≠ ⊤ → q ^ p < ⊤ := fun q hq ↦
    ENNReal.rpow_lt_top_of_nonneg hp0 hq
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top (hc _ hn₀) hgeo
  · exact ENNReal.mul_lt_top (hc _ (by simp)) hfin1
  · exact ENNReal.mul_lt_top (hc _ (by simp)) hfin2

/-- **The key estimate of the sufficiency** (p. 587), `p > 1`:
`∫₀¹ (∫₀^{2π} 𝕂[μ](re^{it})⁺ dt)^p dr < ∞` under (7). -/
theorem lintegral_circle_discSolution_rpow_lt_top {p : ℝ} (hp : 1 < p) {a : ι → ℂ}
    (ha : ∀ i, a i ∈ disc) (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h7 : RadialCondition p a) :
    ∫⁻ r in Ioo (0 : ℝ) 1,
      (∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t))) ^ p < ∞ := by
  have hp0 : 0 ≤ p := by linarith
  have hn₀ : ({i | a i = 0}.encard : ℝ≥0∞) ≠ ⊤ := by
    have hf0 : {i | a i = 0}.Finite := (hfin 0 zero_lt_one).subset fun i hi ↦ by
      simp only [mem_ofPred_eq] at hi ⊢; simp [hi]
    simpa using hf0.encard_lt_top.ne
  set J : ℕ → ℝ≥0∞ := fun m ↦ ({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k))
  have hcover : Ioo (0 : ℝ) 1 ⊆ ⋃ m : ℕ, Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1)) := by
    intro _ hr
    obtain ⟨m, hm⟩ := exists_mem_Ico_dyadic hr.1.le hr.2
    exact mem_iUnion.2 ⟨m, hm⟩
  have hterm : ∀ m : ℕ, ∫⁻ r in Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1)),
      (∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t))) ^ p ≤
      ENNReal.ofReal (2 * Real.pi) ^ p * ((2 : ℝ≥0∞)⁻¹ ^ m * J m ^ p) := fun m ↦ by
    calc _ ≤ ∫⁻ _ in Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1)),
          (ENNReal.ofReal (2 * Real.pi) * J m) ^ p :=
          setLIntegral_mono' measurableSet_Ico fun r hr ↦
            ENNReal.rpow_le_rpow (lintegral_circle_discSolution_le_dyadic ha hfin hr) hp0
      _ = (ENNReal.ofReal (2 * Real.pi) * J m) ^ p * ENNReal.ofReal
          ((1 - (2 : ℝ)⁻¹ ^ (m + 1)) - (1 - (2 : ℝ)⁻¹ ^ m)) := by
          rw [setLIntegral_const, Real.volume_Ico]
      _ ≤ ENNReal.ofReal (2 * Real.pi) ^ p * ((2 : ℝ≥0∞)⁻¹ ^ m * J m ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
          have : ENNReal.ofReal ((1 - (2 : ℝ)⁻¹ ^ (m + 1)) - (1 - (2 : ℝ)⁻¹ ^ m)) ≤
              (2 : ℝ≥0∞)⁻¹ ^ m := by
            rw [← Disc.ofReal_inv_two_pow]
            apply ENNReal.ofReal_le_ofReal
            have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
            linarith
          exact (mul_le_mul_right this _).trans_eq (by ring)
  calc _ ≤ ∫⁻ r in ⋃ m : ℕ, Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1)),
        (∫⁻ t in Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t))) ^ p :=
        lintegral_mono_set hcover
    _ ≤ ∑' m : ℕ, ∫⁻ r in Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1)),
        (∫⁻ t in Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t))) ^ p :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (2 * Real.pi) ^ p * ((2 : ℝ≥0∞)⁻¹ ^ m * J m ^ p) :=
        tsum_le_tsum hterm
    _ < ∞ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
          (tsum_dyadic_rpow_lt_top hp hn₀ h7)

/-- **Sufficiency of (7)** for `p > 1`. -/
theorem exists_memW_of_radialCondition {p : ℝ} (hp : 1 < p) {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h7 : RadialCondition p a) :
    ∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a := by
  have hp0 : 0 ≤ p := by linarith
  have hn0 : {i | a i = 0}.Finite := (hfin 0 zero_lt_one).subset fun i hi ↦ by
    simp only [mem_ofPred_eq] at hi ⊢; simp [hi]
  have hint : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(zeroMeasure a) < ∞ :=
    (lintegral_one_sub_sq_zeroMeasure_lt_top_iff a hn0).2
      (radialCondition_one_of_radialCondition hp.le h7)
  have hu := Disc.isWeakLaplacian_discSolution hint
  obtain ⟨g, hg, hae⟩ := exists_isZeroSeqOf_log_norm_ae_eq ha hfin hu
  refine ⟨g, ⟨hg.1, hg.2.1, ?_⟩, hg⟩
  have hkey := ae_circle_of_ae_disc hae
  have hmem : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), r ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    (lintegral_circle_discSolution_rpow_lt_top hp ha hfin h7)
  have h1 : ∀ x : ℝ, ENNReal.ofReal (Real.posLog x) = ENNReal.ofReal (Real.log x) := fun x ↦ by
    rcases le_total 0 (Real.log x) with h | h
    · rw [Real.posLog_apply, max_eq_right h]
    · rw [Real.posLog_apply, max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  filter_upwards [hkey, hmem] with r hr hrm
  refine ENNReal.rpow_le_rpow ?_ hp0
  have hcont : CircleIntegrable (fun z ↦ Real.posLog ‖g z‖) 0 r := by
    have hcg : ContinuousOn g (sphere (0 : ℂ) |r|) := by
      refine hg.1.continuousOn.mono fun z hz ↦ ?_
      have : ‖z‖ = |r| := by simpa using hz
      rw [mem_ball_zero_iff, this, abs_of_pos hrm.1]; exact hrm.2
    exact (Real.continuous_posLog.comp_continuousOn
      (continuous_norm.comp_continuousOn hcg)).circleIntegrable'
  rw [ofReal_intervalIntegral_eq_lintegral_circle (g := fun z ↦ Real.posLog ‖g z‖) hcont
    (fun _ _ ↦ Real.posLog_nonneg)]
  refine lintegral_mono_ae ?_
  filter_upwards [hr] with t ht
  rw [h1, ht]

/-- For `p = 1`, (6) and (7) coincide. -/
theorem dyadicCondition_one_iff_radialCondition_one (a : ι → ℂ) :
    DyadicCondition 1 a ↔ RadialCondition 1 a := by
  have key : ∀ k, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ (1 : ℝ) =
      ((2 : ℝ≥0∞)⁻¹ ^ k) ^ ((1 : ℝ) + 1) * annulusCount a k ^ (1 : ℝ) := by
    intro k
    simp_rw [ENNReal.rpow_one]
    rw [← annulusCount_eq_sum, one_add_one_eq_two, ENNReal.rpow_two, ← pow_mul, mul_comm k 2]
  simp_rw [DyadicCondition, RadialCondition, key]

end Zeros

/-- **Theorem 5.1, first part** (p. 586). `a` is the zero sequence of a function of `𝒜_p(𝔻)` iff
(6): `∑_k 2^{−2k} ∑_{j=1}^{2^k} n_{kj}^p < ∞`. -/
theorem theorem5_1_A {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔ DyadicCondition p a := by
  exact ⟨fun ⟨f, hf, h⟩ ↦ Zeros.dyadicCondition_of_memA hp hf h,
    Zeros.exists_memA_of_dyadicCondition hp ha hfin⟩

/-- **Theorem 5.1, second part** (p. 586). `a` is the zero sequence of a function of `𝒲_p(𝔻)` iff
(7): `∑_k 2^{−(p+1)k} N_k^p < ∞`. -/
theorem theorem5_1_W {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) ↔ RadialCondition p a := by
  refine ⟨fun ⟨f, hf, h⟩ ↦ Zeros.radialCondition_of_memW (by linarith) hf h, fun h7 ↦ ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp1
  · obtain ⟨f, hf, h⟩ := (theorem5_1_A le_rfl a ha hfin).2
      ((Zeros.dyadicCondition_one_iff_radialCondition_one a).2 h7)
    exact ⟨f, (hf.memB).memW le_rfl, h⟩
  · exact Zeros.exists_memW_of_radialCondition hp1 ha hfin h7

namespace Zeros

variable {ι : Type*}

/-! ## §5 Remarks after Theorem 5.1 (p. 588) -/

/-- **Jensen's inequality for convex functions** (p. 588):
`N_k^p (2^{−k})^{p−1} ≤ ∑_{j=1}^{2^k} n_{kj}^p`. -/
theorem annulusCount_rpow_le {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (k : ℕ) :
    annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) ≤
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.Icc 1 (2 ^ k))
    (fun j ↦ dyadicCount a k j) hp
  rw [← annulusCount_eq_sum, Nat.card_Icc, Nat.add_sub_cancel] at h
  have h2 : ((2 : ℝ≥0∞) ^ k) ^ (p - 1) * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← mul_pow,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, ENNReal.one_rpow]
  calc annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1)
      ≤ (((2 ^ k : ℕ) : ℝ≥0∞) ^ (p - 1) * ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p) *
        ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) := by gcongr
    _ = ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p := by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_right_comm, h2, one_mul]

/-- **(6) is stronger than (7)** (p. 588). -/
theorem radialCondition_of_dyadicCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ}
    (h6 : DyadicCondition p a) : RadialCondition p a := by
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) h6
  have h1 : ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) =
      (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) := by
    have hne0 : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := by simp
    have hnetop : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := by simp
    have : p + 1 = 2 + (p - 1) := by ring
    rw [this, ENNReal.rpow_add _ _ hne0 hnetop, ENNReal.rpow_two, ← pow_mul, mul_comm k 2]
  rw [h1, mul_assoc, mul_comm (((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1))]
  gcongr
  exact annulusCount_rpow_le hp a k

/-- **The equality case** (p. 588), `p > 1`: equality in `annulusCount_rpow_le` forces all
`n_{kj}`, `1 ≤ j ≤ 2^k`, to be equal (to `N_k/2^k`). -/
theorem dyadicCount_eq_of_rpow_eq {p : ℝ} (hp : 1 < p) (a : ι → ℂ) (k : ℕ)
    (hN : annulusCount a k < ∞)
    (heq : annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) =
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p) :
    ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j * 2 ^ k = annulusCount a k := by
  have hsum := annulusCount_eq_sum a k
  have hle : ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ≤ annulusCount a k := by
    intro j hj
    rw [hsum]
    exact Finset.single_le_sum (f := fun j ↦ dyadicCount a k j) (fun _ _ ↦ zero_le) hj
  have hfin : ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ≠ ⊤ :=
    fun j hj ↦ ((hle j hj).trans_lt hN).ne
  set y : ℕ → ℝ := fun j ↦ (dyadicCount a k j).toReal with hy
  set w : ℝ := (2 : ℝ)⁻¹ ^ k with hw
  have hw0 : 0 < w := by positivity
  have hcard : ((Finset.Icc 1 (2 ^ k)).card : ℝ) = 2 ^ k := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; rfl
  have hwc : ∑ _j ∈ Finset.Icc 1 (2 ^ k), w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hw, ← mul_pow, mul_inv_cancel₀ (by norm_num),
      one_pow]
  have hY : ∑ j ∈ Finset.Icc 1 (2 ^ k), y j = (annulusCount a k).toReal := by
    rw [hsum, ENNReal.toReal_sum hfin]
  have hw' : ((2 : ℝ≥0∞)⁻¹ ^ k).toReal = w := by
    rw [ENNReal.toReal_pow, hw]; simp
  have h1 := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hw',
    ENNReal.toReal_sum (fun j hj ↦ ENNReal.rpow_ne_top_of_nonneg (by linarith) (hfin j hj))] at h1
  simp_rw [← ENNReal.toReal_rpow] at h1
  have hconv := (strictConvexOn_rpow hp).map_sum_eq_iff_of_pos
    (t := Finset.Icc 1 (2 ^ k)) (w := fun _ ↦ w) (p := y) (fun _ _ ↦ hw0) hwc
    (fun j _ ↦ ENNReal.toReal_nonneg)
  have heqY : (∑ j ∈ Finset.Icc 1 (2 ^ k), w • y j) ^ p =
      ∑ j ∈ Finset.Icc 1 (2 ^ k), w • y j ^ p := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    rw [hY, Real.mul_rpow hw0.le ENNReal.toReal_nonneg]
    simp only [hy] at h1 ⊢
    rw [← h1]
    have : w ^ p = w * w ^ (p - 1) := by
      rw [← Real.rpow_one_add' hw0.le (by linarith)]; congr 1; ring
    rw [this]; ring
  have hall := (hconv.1 heqY)
  intro j hj
  have hyj : ∀ i ∈ Finset.Icc 1 (2 ^ k), y i = y j := fun i hi ↦ hall hi hj
  have hYj : (annulusCount a k).toReal = 2 ^ k * y j := by
    rw [← hY, Finset.sum_congr rfl hyj, Finset.sum_const, nsmul_eq_mul, hcard]
  have hN' : annulusCount a k = ENNReal.ofReal ((annulusCount a k).toReal) :=
    (ENNReal.ofReal_toReal hN.ne).symm
  have hnj : dyadicCount a k j = ENNReal.ofReal (y j) :=
    (ENNReal.ofReal_toReal (hfin j hj)).symm
  rw [hN', hYj, hnj, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp [mul_comm]

/-- **(6) ⟺ (7) for angularly uniform sequences** (p. 588): if `n_{kj} = N_k/2^k` for all `k, j`,
the two conditions coincide. -/
theorem dyadicCondition_iff_radialCondition_of_uniform {p : ℝ} (hp : 0 ≤ p) (a : ι → ℂ)
    (h : ∀ k, ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j * 2 ^ k = annulusCount a k) :
    DyadicCondition p a ↔ RadialCondition p a := by
  have key : ∀ k, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p =
      ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * annulusCount a k ^ p := by
    intro k
    have hne0 : (2 : ℝ≥0∞)⁻¹ ^ k ≠ 0 := by simp
    have hnetop : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := by simp
    have hn : ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j =
        annulusCount a k * (2 : ℝ≥0∞)⁻¹ ^ k := by
      intro j hj
      rw [← h k j hj, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp),
        one_pow, mul_one]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hn j hj], Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ENNReal.rpow_add _ _ hne0 hnetop, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp, Nat.cast_pow, Nat.cast_ofNat, pow_mul, sq]
    have hk : (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
    rw [mul_pow]
    generalize (((2 : ℝ≥0∞)⁻¹ ^ k) ^ p) = z
    generalize annulusCount a k ^ p = y
    calc (2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞)⁻¹ ^ k * (2 ^ k * (y * z))
        = ((2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k) * ((2 : ℝ≥0∞)⁻¹ ^ k * (y * z)) := by ring
      _ = z * (2 : ℝ≥0∞)⁻¹ ^ k * y := by rw [hk, one_mul]; ring
  simp_rw [DyadicCondition, RadialCondition, key]

/-- (7) only depends on the radii `r_i = |a_i|`. -/
theorem radialCondition_norm_iff (p : ℝ) (a : ι → ℂ) :
    RadialCondition p (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) ↔ RadialCondition p a := by
  have h : ∀ k, annulusCount (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) k = annulusCount a k := by
    intro k
    simp [annulusCount, dyadicAnnulus]
  simp only [RadialCondition, h]

/-- **(7) is necessary on the radii** (p. 588): the radii `r_i = |a_i|` of the zeros of a function
of `ℬ_p(𝔻)` (in particular of `𝒜_p(𝔻)`) satisfy (7).  (Sufficiency: Theorem 5.2, M16.) -/
theorem radialCondition_radii_of_memB {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ}
    (hf : MemB p f) (ha : IsZeroSeqOf f a) : RadialCondition p (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) := by
  exact (radialCondition_norm_iff p a).2 (radialCondition_of_memW (by linarith) (hf.memW hp) ha)

end Zeros

end BrOC
