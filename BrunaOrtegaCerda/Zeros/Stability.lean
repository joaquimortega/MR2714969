/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Dyadic
import OrtegaCerdaMultipliers.Foundations.DiscGeometry

/-!
# §5.3: the dyadic condition under subsequences and pseudo-hyperbolic perturbations (M17, p. 589)

See `blueprint/M17_Theorem53.md`, §§1–4.  This file does not import M15, so that M14–M16 could use
it; the two claims of §5.3 that need Theorem 5.1 (`BrOC.zeroSeq_A_subtype`,
`BrOC.zeroSeq_A_hyperbolic`) are stated in `Zeros/Theorem53.lean`.

* `BrOC.DyadicCondition.subtype`, `BrOC.RadialCondition.subtype`: (6) and (7) pass to subsequences.
* `BrOC.DyadicCondition.of_pseudoHyp_lt`: (6) is hyperbolically stable.  The geometric input is
  that a pseudo-hyperbolic `δ`-neighbourhood of a dyadic region `T_{kj}` meets at most `M(δ)` dyadic
  regions `T_{k'j'}`, all with `|k − k'| < K(δ)` (`exists_index_gap`, `exists_card_nearSet_le`; the
  dyadic geometry itself is M14's, `Disc/Dyadic.lean`); the transfer of (6) is then the abstract
  counting lemma `tsum_mul_rpow_le_of_le_sum`.

## Implementation notes

* New private helpers: `hstep`, `hstep_pos`, `near_angle_claim` (the angular claim of blueprint
  3.4a); public helper `Stab.mem_dyadicRegion_facts` (blueprint 2.3 in one statement).
* `exists_card_nearSet_le`: instead of the fibrewise count, `nearSet` is covered by
  `⋃_{k'} image (k', ·) (filter ...)` over `k' ∈ [k+1−K, k+K)` (`Finset.card_biUnion_le`).
* `card_filter_isNear_le_of_lt`, `exists_card_filter_isNear_le`: the case of an empty set of near
  indices is treated separately (the generation gap `k' < k + K` is only available for a near pair).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Stab

/-! ## The dyadic condition as a sum over index pairs -/

/-- The weight of condition (6) on index pairs `(k, j)`: `2^{−2k}` if `1 ≤ j ≤ 2^k`, else `0`. -/
def dyadicWeight (x : ℕ × ℕ) : ℝ≥0∞ :=
  if 1 ≤ x.2 ∧ x.2 ≤ 2 ^ x.1 then (2 : ℝ≥0∞)⁻¹ ^ (2 * x.1) else 0

/-- (6) as one sum over `ℕ × ℕ`. -/
theorem dyadicCondition_iff_tsum {ι : Type*} {p : ℝ} {a : ι → ℂ} :
    DyadicCondition p a ↔ ∑' x : ℕ × ℕ, dyadicWeight x * dyadicCount a x.1 x.2 ^ p < ∞ := by
  unfold DyadicCondition
  rw [show ∑' x : ℕ × ℕ, dyadicWeight x * dyadicCount a x.1 x.2 ^ p =
    ∑' k, ∑' j, dyadicWeight (k, j) * dyadicCount a k j ^ p from
    tsum_prod (f := fun k j ↦ dyadicWeight (k, j) * dyadicCount a k j ^ p)]
  refine Iff.of_eq (congrArg (· < ∞) (tsum_congr fun k ↦ ?_))
  rw [Finset.mul_sum]
  symm
  rw [tsum_eq_sum (s := Finset.Icc 1 (2 ^ k))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.1 hj
    simp [dyadicWeight, hj'.1, hj'.2]
  · intro j hj
    have hj' : ¬ (1 ≤ j ∧ j ≤ 2 ^ k) := fun h ↦ hj (Finset.mem_Icc.2 h)
    simp [dyadicWeight, hj']

/-- Each `n_{kj}` is finite when the sequence has no accumulation point in `𝔻`. -/
theorem dyadicCount_lt_top {ι : Type*} {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    (k j : ℕ) : dyadicCount a k j < ∞ := by
  have hlt : 1 - (2 : ℝ)⁻¹ ^ (k + 1) < 1 := by
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    linarith
  have hsub : {i | a i ∈ dyadicRegion k j} ⊆ {i | ‖a i‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1)} :=
    fun i hi ↦ hi.2.1
  unfold dyadicCount
  exact ENat.toENNReal_lt_top.2 ((hfin _ hlt).subset hsub).encard_lt_top

/-! ## Subsequences -/

theorem dyadicCount_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) (k j : ℕ) :
    dyadicCount (fun i : s ↦ a i) k j ≤ dyadicCount a k j := by
  unfold dyadicCount
  refine ENat.toENNReal_le.2 ?_
  have : {i : s | a i ∈ dyadicRegion k j}.encard =
      (Subtype.val '' {i : s | a i ∈ dyadicRegion k j}).encard :=
    (Subtype.val_injective.injOn.encard_image).symm
  rw [this]
  exact Set.encard_le_encard (by rintro _ ⟨i, hi, rfl⟩; exact hi)

theorem annulusCount_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) (k : ℕ) :
    annulusCount (fun i : s ↦ a i) k ≤ annulusCount a k := by
  unfold annulusCount
  refine ENat.toENNReal_le.2 ?_
  have : {i : s | a i ∈ dyadicAnnulus k}.encard =
      (Subtype.val '' {i : s | a i ∈ dyadicAnnulus k}).encard :=
    (Subtype.val_injective.injOn.encard_image).symm
  rw [this]
  exact Set.encard_le_encard (by rintro _ ⟨i, hi, rfl⟩; exact hi)

end Stab

/-- (6) passes to subsequences. -/
theorem DyadicCondition.subtype {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {a : ι → ℂ}
    (h : DyadicCondition p a) (s : Set ι) : DyadicCondition p (fun i : s ↦ a i) := by
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) h
  gcongr with j
  exact Stab.dyadicCount_subtype_le a s k j

/-- (7) passes to subsequences. -/
theorem RadialCondition.subtype {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {a : ι → ℂ}
    (h : RadialCondition p a) (s : Set ι) : RadialCondition p (fun i : s ↦ a i) := by
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) h
  gcongr
  exact Stab.annulusCount_subtype_le a s k

namespace Stab

/-! ## Geometry of the dyadic regions under pseudo-hyperbolic perturbation -/

/-- **Radial comparability** on pseudo-hyperbolic discs: `ρ(z, w) < δ < 1` implies
`(1 − δ)/4 · (1 − |z|) ≤ 1 − |w|` (from `OC.one_sub_normSq_comparable`). -/
theorem one_sub_norm_le_of_pseudoHyp_lt {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) {δ : ℝ}
    (hδ : δ < 1) (h : OC.pseudoHyp z w < δ) : (1 - δ) / 4 * (1 - ‖z‖) ≤ 1 - ‖w‖ := by
  have h0 : 0 < δ := lt_of_le_of_lt (OC.pseudoHyp_nonneg _ _) h
  have h1 := (OC.one_sub_normSq_comparable hz hw hδ h).1
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hz0 := norm_nonneg z
  have hA : (1 - δ) / 2 ≤ (1 - δ) / (1 + δ) := by
    apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have h2 : (1 - δ) / 2 * (1 - ‖z‖) ≤ (1 - δ) / (1 + δ) * (1 - ‖z‖ ^ 2) := by
    apply mul_le_mul hA (by nlinarith) (by linarith) (by
      apply div_nonneg <;> linarith)
  nlinarith

/-- **Euclidean size** of pseudo-hyperbolic discs: `ρ(z, w) < δ < 1` implies
`|w − z| < 2/(1 − δ) · (1 − |z|)` (from `OC.pseudoBall_subset_ball`). -/
theorem norm_sub_lt_of_pseudoHyp_lt {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) {δ : ℝ}
    (hδ : δ < 1) (h : OC.pseudoHyp z w < δ) : ‖w - z‖ < 2 / (1 - δ) * (1 - ‖z‖) := by
  have h0 : 0 < δ := lt_of_le_of_lt (OC.pseudoHyp_nonneg _ _) h
  have h1 := OC.pseudoBall_subset_ball hz hδ ⟨hw, h⟩
  rw [mem_ball, dist_eq_norm] at h1
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hz0 := norm_nonneg z
  refine lt_of_lt_of_le h1 ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
  have h3 : 0 ≤ 2 - δ * (1 + ‖z‖) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hz1.le) h3]

/-- Unit vectors: `|w/|w| − z/|z|| ≤ 2|w − z|/|z|`. -/
theorem norm_div_norm_sub_div_norm_le {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖w / (‖w‖ : ℂ) - z / (‖z‖ : ℂ)‖ ≤ 2 * ‖w - z‖ / ‖z‖ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hzn.ne'
  by_cases hw : w = 0
  · subst hw
    have : ‖(0 : ℂ) / ((‖(0 : ℂ)‖ : ℝ) : ℂ) - z / (‖z‖ : ℂ)‖ = 1 := by
      simp [hzn.ne']
    rw [this, zero_sub, norm_neg, le_div_iff₀ hzn]
    linarith
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hwc : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwn.ne'
    have key : w / (‖w‖ : ℂ) - z / (‖z‖ : ℂ) =
        (((‖z‖ - ‖w‖ : ℝ) : ℂ) / ‖z‖) * (w / ‖w‖) + (w - z) / ‖z‖ := by
      push_cast
      field_simp
      ring
    rw [key]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(((‖z‖ - ‖w‖ : ℝ) : ℂ) / ‖z‖) * (w / (‖w‖ : ℂ))‖ ≤ ‖w - z‖ / ‖z‖ := by
      have e : ‖(((‖z‖ - ‖w‖ : ℝ) : ℂ) / ‖z‖) * (w / (‖w‖ : ℂ))‖ = |‖z‖ - ‖w‖| / ‖z‖ := by
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self hwn.ne', mul_one]
      rw [e]
      gcongr
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le w z
    have h2 : ‖(w - z) / (‖z‖ : ℂ)‖ = ‖w - z‖ / ‖z‖ := by
      simp
    rw [h2]
    linarith [h1, show 2 * ‖w - z‖ / ‖z‖ = ‖w - z‖ / ‖z‖ + ‖w - z‖ / ‖z‖ by ring]

/-- **Chord and arc**: some representative of `B − A` modulo `2π` has absolute value at most
`(π/2) |e^{iB} − e^{iA}|`. -/
theorem exists_int_abs_sub_le (A B : ℝ) :
    ∃ m : ℤ, |B - A - 2 * Real.pi * m| ≤ Real.pi / 2 * ‖exp (B * I) - exp (A * I)‖ := by
  have hp := Real.pi_pos
  obtain ⟨m, t, ht, hBt⟩ : ∃ (m : ℤ) (t : ℝ), t ∈ Ioc (-Real.pi) Real.pi ∧
      B - A - 2 * Real.pi * m = t :=
    ⟨toIocDiv Real.two_pi_pos (-Real.pi) (B - A), toIocMod Real.two_pi_pos (-Real.pi) (B - A),
      by simpa [two_mul] using toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (B - A), by
        rw [← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (B - A), zsmul_eq_mul]
        ring⟩
  refine ⟨m, ?_⟩
  rw [hBt]
  have hB : (B : ℂ) * I = A * I + I * t + m * (2 * Real.pi * I) := by
    have : (B : ℂ) = A + t + 2 * Real.pi * m := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) (show B = A + t + 2 * Real.pi * m by linarith)
      simpa using this
    rw [this]
    ring
  have hexp : exp (B * I) - exp (A * I) = exp (A * I) * (exp (I * t) - 1) := by
    rw [hB, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  have hsin : |t| / Real.pi ≤ |Real.sin (t / 2)| := by
    rcases le_total 0 t with h0 | h0
    · have := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith [ht.2])
      rw [abs_of_nonneg h0]
      refine le_trans ?_ (le_abs_self _)
      convert this using 1
      field_simp
    · have := Real.mul_le_sin (x := -t / 2) (by linarith) (by linarith [ht.1])
      rw [abs_of_nonpos h0]
      refine le_trans ?_ (neg_le_abs _)
      have e : Real.sin (-t / 2) = -Real.sin (t / 2) := by
        rw [neg_div, Real.sin_neg]
      rw [e] at this
      convert this using 1
      field_simp
  rw [div_le_iff₀ hp] at hsin
  rw [abs_two]
  nlinarith

/-- **Angles of nearby points**: for `z, w ≠ 0` some representative of
`arg₀₂π w − arg₀₂π z` modulo `2π` is at most `π |w − z|/|z|` (2.2, 2.7, 2.8). -/
theorem exists_int_abs_arg02pi_sub_le {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ m : ℤ, |arg02pi w - arg02pi z - 2 * Real.pi * m| ≤ Real.pi * ‖w - z‖ / ‖z‖ := by
  have e : ∀ u : ℂ, u ≠ 0 → exp (arg02pi u * I) = u / (‖u‖ : ℂ) := fun u hu ↦ by
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)), mul_comm]
    exact Disc.norm_mul_exp_arg02pi_mul_I u
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le (arg02pi z) (arg02pi w)
  refine ⟨m, hm.trans ?_⟩
  rw [e w hw, e z hz]
  calc Real.pi / 2 * ‖w / (‖w‖ : ℂ) - z / (‖z‖ : ℂ)‖
      ≤ Real.pi / 2 * (2 * ‖w - z‖ / ‖z‖) :=
        mul_le_mul_of_nonneg_left (norm_div_norm_sub_div_norm_le hz w) (by positivity)
    _ = Real.pi * ‖w - z‖ / ‖z‖ := by ring

/-- **Counting arcs**: at most `2η/h + 2` of the intervals `((j − 1)h, jh]` meet
`[c − η, c + η]`. -/
theorem card_le_of_forall_exists_mem_Ioc {t : Finset ℕ} {h c η : ℝ} (hh : 0 < h) (hη : 0 ≤ η)
    (ht : ∀ j ∈ t, ∃ β ∈ Ioc (((j : ℝ) - 1) * h) (j * h), |β - c| ≤ η) :
    (t.card : ℝ) ≤ 2 * η / h + 2 := by
  set a : ℤ := ⌈(c - η) / h⌉
  set b : ℤ := ⌈(c + η) / h⌉
  have hmaps : ∀ j ∈ t, (j : ℤ) ∈ Finset.Icc a b := by
    intro j hj
    obtain ⟨β, ⟨hβ1, hβ2⟩, hβ3⟩ := ht j hj
    have hb1 := abs_le.1 hβ3
    rw [Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.2
      rw [div_le_iff₀ hh]
      push_cast
      linarith
    · have h1 : (((j : ℤ) - 1 : ℤ) : ℝ) < (c + η) / h := by
        rw [lt_div_iff₀ hh]
        push_cast
        linarith
      have := Int.lt_ceil.2 h1
      omega
  have hcard : t.card ≤ (Finset.Icc a b).card :=
    Finset.card_le_card_of_injOn (fun j : ℕ ↦ (j : ℤ)) hmaps Nat.cast_injective.injOn
  rw [Int.card_Icc] at hcard
  have ha := Int.le_ceil ((c - η) / h)
  have hb := Int.ceil_lt_add_one ((c + η) / h)
  have hη' : 0 ≤ 2 * η / h := by positivity
  have hsub : (c + η) / h - (c - η) / h = 2 * η / h := by ring
  calc (t.card : ℝ) ≤ ((b + 1 - a).toNat : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * η / h + 2 := by
      rcases le_or_gt 0 (b + 1 - a) with h0 | h0
      · have : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
          rw [Int.toNat_of_nonneg h0]
        have h2 : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast this
        rw [h2]
        push_cast
        linarith
      · rw [Int.toNat_of_nonpos h0.le]
        simp
        linarith

/-! ## Near dyadic regions -/

/-- Basic facts on a point `z` of a dyadic region `T_{kj}` (blueprint 2.3). -/
theorem mem_dyadicRegion_facts {k j : ℕ} {z : ℂ} (hz : z ∈ dyadicRegion k j) :
    z ∈ disc ∧ z ≠ 0 ∧ 1 ≤ j ∧ j ≤ 2 ^ k ∧ (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z‖ ∧
      1 - ‖z‖ < (2 : ℝ)⁻¹ ^ k := by
  have hA := Disc.dyadicRegion_subset_dyadicAnnulus k j hz
  have hj : j ∈ Finset.Icc 1 (2 ^ k) := by
    by_contra hj'
    rw [Disc.dyadicRegion_eq_empty hj'] at hz
    exact hz
  refine ⟨Disc.dyadicAnnulus_subset_disc k hA, ?_, (Finset.mem_Icc.1 hj).1,
    (Finset.mem_Icc.1 hj).2,
    (Disc.one_sub_norm_mem_of_mem_dyadicAnnulus hA).1,
    (Disc.one_sub_norm_mem_of_mem_dyadicAnnulus hA).2⟩
  rintro rfl
  exact Disc.zero_notMem_dyadicAnnulus k hA

/-- Two index pairs are `δ`-near if their dyadic regions contain points at pseudo-hyperbolic
distance `< δ`. -/
def IsNear (δ : ℝ) (x y : ℕ × ℕ) : Prop :=
  ∃ z ∈ dyadicRegion x.1 x.2, ∃ w ∈ dyadicRegion y.1 y.2, OC.pseudoHyp z w < δ

theorem IsNear.symm {δ : ℝ} {x y : ℕ × ℕ} (h : IsNear δ x y) : IsNear δ y x := by
  obtain ⟨z, hz, w, hw, h⟩ := h
  exact ⟨w, hw, z, hz, by rwa [OC.pseudoHyp_comm]⟩

theorem IsNear.mono {δ δ' : ℝ} (hδ : δ ≤ δ') {x y : ℕ × ℕ} (h : IsNear δ x y) :
    IsNear δ' x y := by
  obtain ⟨z, hz, w, hw, h⟩ := h
  exact ⟨z, hz, w, hw, lt_of_lt_of_le h hδ⟩

/-- A `δ`-near pair is a pair of nonempty regions: `1 ≤ y.2 ≤ 2^{y.1}`. -/
theorem IsNear.index_mem {δ : ℝ} {x y : ℕ × ℕ} (h : IsNear δ x y) : 1 ≤ y.2 ∧ y.2 ≤ 2 ^ y.1 := by
  obtain ⟨_, _, w, hw, _⟩ := h
  have := mem_dyadicRegion_facts hw
  exact ⟨this.2.2.1, this.2.2.2.1⟩

open Classical in
/-- The index pairs `δ`-near `x`, within the box `k' ≤ k + K`, `j' ≤ 2^{k+K}`. -/
def nearSet (δ : ℝ) (K : ℕ) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (x.1 + K + 1)) ×ˢ (Finset.range (2 ^ (x.1 + K) + 1))).filter (IsNear δ x)

/-- **Radial index gap**: near regions have generations `k' < k + K(δ)`. -/
theorem exists_index_gap {δ : ℝ} (hδ : δ < 1) :
    ∃ K : ℕ, ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (8 / (1 - δ)) (one_lt_two (α := ℝ))
  refine ⟨K, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz, w, hw, h⟩ := hxy
  obtain ⟨hzd, -, -, -, hz1, -⟩ := mem_dyadicRegion_facts hz
  obtain ⟨hwd, -, -, -, -, hw2⟩ := mem_dyadicRegion_facts hw
  have h1 := one_sub_norm_le_of_pseudoHyp_lt hzd hwd hδ h
  have h2 : (1 - δ) / 4 * (2 : ℝ)⁻¹ ^ (x.1 + 1) < (2 : ℝ)⁻¹ ^ y.1 :=
    lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hz1 (by positivity)) h1) hw2
  by_contra hcon
  push Not at hcon
  have hQ : (0 : ℝ) < 2 ^ x.1 := by positivity
  have hP : (2 : ℝ) ^ x.1 * 2 ^ K ≤ 2 ^ y.1 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two hcon
  have h3 : (8 / (1 - δ)) * 2 ^ x.1 < 2 ^ x.1 * 2 ^ K := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hK hQ
  have e : (1 - δ) / 4 * (2 : ℝ)⁻¹ ^ (x.1 + 1) = ((8 / (1 - δ)) * 2 ^ x.1)⁻¹ := by
    rw [inv_pow, pow_succ]
    field_simp
    norm_num
  rw [e, inv_pow] at h2
  have h4 : ((2 : ℝ) ^ y.1)⁻¹ ≤ ((8 / (1 - δ)) * 2 ^ x.1)⁻¹ :=
    inv_anti₀ (by positivity) (h3.le.trans hP)
  linarith

/-- With the gap `K`, every pair near `x` lies in `nearSet δ K x`. -/
theorem mem_nearSet_of_isNear {δ : ℝ} {K : ℕ} (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K)
    {x y : ℕ × ℕ} (h : IsNear δ x y) : y ∈ nearSet δ K x := by
  have hy1 := hK x y h
  have hy2 := h.index_mem
  have hy3 : y.2 ≤ 2 ^ (x.1 + K) := hy2.2.trans (pow_le_pow_right₀ one_le_two hy1.le)
  simp only [nearSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, h⟩

/-- The angular width `h_k = 2 · 2^{−k} π` of the dyadic regions of generation `k`. -/
private def hstep (k : ℕ) : ℝ := 2 * (2 : ℝ)⁻¹ ^ k * Real.pi

private theorem hstep_pos (k : ℕ) : 0 < hstep k := by
  unfold hstep
  positivity

/-- Angular position of a near region (fine generations): it lies within `η` of one of the three
translates `c + 2π m`, `|m| ≤ 1`, of the centre `c` of the angular interval of `T_{kj}`. -/
private theorem near_angle_claim {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1) {k j k' j' : ℕ}
    (hk : 16 / (1 - δ) < 2 ^ k) (hn : IsNear δ (k, j) (k', j')) :
    ∃ m : ℤ, |m| ≤ 1 ∧ ∃ β ∈ Ioc (((j' : ℝ) - 1) * hstep k') (j' * hstep k'),
      |β - (((j : ℝ) - 1 / 2) * hstep k + 2 * Real.pi * m)| ≤
        hstep k / 2 + 2 * Real.pi * (2 / (1 - δ)) * (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨z, hz, w, hw, h⟩ := hn
  obtain ⟨hzd, hz0, -, -, -, hz2⟩ := mem_dyadicRegion_facts hz
  obtain ⟨hwd, hw0, -, -, -, -⟩ := mem_dyadicRegion_facts hw
  have hδ1 : 0 < 1 - δ := by linarith
  have hpi := Real.pi_pos
  have hq : (0 : ℝ) < 2 ^ k := by positivity
  have hk' : 16 < (1 - δ) * 2 ^ k := by
    rw [div_lt_iff₀ hδ1] at hk
    linarith
  have hu_eq : (2 : ℝ)⁻¹ ^ k * 2 ^ k = 1 := by
    rw [inv_pow]
    field_simp
  have hu_pos : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  have hu16 : (2 : ℝ)⁻¹ ^ k < 1 / 16 := by nlinarith
  have hzn : 0 < ‖z‖ := by
    have := hz.1
    linarith
  have hdist := norm_sub_lt_of_pseudoHyp_lt hzd hwd hδ h
  have hdist2 : ‖w - z‖ ≤ 2 / (1 - δ) * (2 : ℝ)⁻¹ ^ k :=
    hdist.le.trans (mul_le_mul_of_nonneg_left hz2.le (by positivity))
  obtain ⟨m, hm⟩ := exists_int_abs_arg02pi_sub_le hz0 hw0
  have h2 : Real.pi * ‖w - z‖ / ‖z‖ ≤ 2 * Real.pi * ‖w - z‖ := by
    rw [div_le_iff₀ hzn]
    nlinarith [norm_nonneg (w - z), mul_nonneg hpi.le (norm_nonneg (w - z))]
  have h3 : 2 * Real.pi * ‖w - z‖ ≤ 2 * Real.pi * (2 / (1 - δ) * (2 : ℝ)⁻¹ ^ k) :=
    mul_le_mul_of_nonneg_left hdist2 (by positivity)
  have h5 : 2 / (1 - δ) * (2 : ℝ)⁻¹ ^ k < 1 / 8 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ1]
    nlinarith
  have hX' : |arg02pi w - arg02pi z - 2 * Real.pi * m| < Real.pi / 4 + 0 := by
    refine lt_of_le_of_lt (hm.trans (h2.trans h3)) ?_
    nlinarith
  have hA := Disc.arg02pi_mem_Ioc z
  have hB := Disc.arg02pi_mem_Ioc w
  have hX1 := abs_lt.1 hX'
  have hmlt : (m : ℝ) < 2 := by nlinarith [hA.1, hA.2, hB.1, hB.2]
  have hmgt : (-2 : ℝ) < m := by nlinarith [hA.1, hA.2, hB.1, hB.2]
  have hmlt' : m < 2 := by exact_mod_cast hmlt
  have hmgt' : -2 < m := by exact_mod_cast hmgt
  refine ⟨m, abs_le.2 ⟨by omega, by omega⟩, arg02pi w, ?_, ?_⟩
  · have e1 : ((j' : ℝ) - 1) * hstep k' = ((j' : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k') * Real.pi := by
      unfold hstep
      ring
    have e2 : (j' : ℝ) * hstep k' = (j' : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k') * Real.pi := by
      unfold hstep
      ring
    rw [e1, e2]
    exact ⟨hw.2.2.1, hw.2.2.2⟩
  · have e1 : ((j : ℝ) - 1) * hstep k = ((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi := by
      unfold hstep
      ring
    have e2 : (j : ℝ) * hstep k = (j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi := by
      unfold hstep
      ring
    have hz3 := hz.2.2.1
    have hz4 := hz.2.2.2
    rw [← e1] at hz3
    rw [← e2] at hz4
    have hA' : |arg02pi z - (((j : ℝ) - 1 / 2) * hstep k)| ≤ hstep k / 2 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have : arg02pi w - (((j : ℝ) - 1 / 2) * hstep k + 2 * Real.pi * m) =
        (arg02pi w - arg02pi z - 2 * Real.pi * m) +
          (arg02pi z - (((j : ℝ) - 1 / 2) * hstep k)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have := hm.trans (h2.trans h3)
    nlinarith

open Classical in
/-- **Angular count, fine generations** (`2^k > 16/(1 − δ)`): at most
`3 (2^K (1 + 4/(1 − δ)) + 2)` indices `j'` give a region `T_{k'j'}` near `T_{kj}`. -/
theorem card_filter_isNear_le_of_lt {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) {k : ℕ} (hk : 16 / (1 - δ) < 2 ^ k)
    (j k' : ℕ) (t : Finset ℕ) :
    ((t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card : ℝ) ≤
      3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2) := by
  by_cases hex : ∃ j', IsNear δ (k, j) (k', j')
  swap
  · have : t.filter (fun j' ↦ IsNear δ (k, j) (k', j')) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j' _ hn ↦ hex ⟨j', hn⟩
    rw [this]
    have : 0 ≤ 4 / (1 - δ) := div_nonneg (by norm_num) (by linarith)
    have : (0 : ℝ) ≤ 3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2) := by positivity
    simpa using this
  obtain ⟨j₀, hj₀⟩ := hex
  have hkK : k' < k + K := hK (k, j) (k', j₀) hj₀
  have hδ0 : 0 < δ := by
    obtain ⟨z, _, w, _, h⟩ := hj₀
    exact lt_of_le_of_lt (OC.pseudoHyp_nonneg _ _) h
  set η : ℝ := hstep k / 2 + 2 * Real.pi * (2 / (1 - δ)) * (2 : ℝ)⁻¹ ^ k with hη_def
  have hη : 0 ≤ η := by
    have := hstep_pos k
    positivity
  let Jm : ℤ → Finset ℕ := fun m ↦ t.filter (fun j' ↦ ∃ β ∈ Ioc (((j' : ℝ) - 1) * hstep k')
    (j' * hstep k'), |β - (((j : ℝ) - 1 / 2) * hstep k + 2 * Real.pi * m)| ≤ η)
  have hsub : t.filter (fun j' ↦ IsNear δ (k, j) (k', j')) ⊆ Jm (-1) ∪ Jm 0 ∪ Jm 1 := by
    intro j' hj'
    rw [Finset.mem_filter] at hj'
    obtain ⟨m, hm, hβ⟩ := near_angle_claim hδ0 hδ hk hj'.2
    have hm3 : m = -1 ∨ m = 0 ∨ m = 1 := by
      rcases abs_le.1 hm with ⟨h1, h2⟩
      omega
    simp only [Finset.mem_union, Jm, Finset.mem_filter]
    rcases hm3 with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨hj'.1, hβ⟩)
    · exact Or.inl (Or.inr ⟨hj'.1, hβ⟩)
    · exact Or.inr ⟨hj'.1, hβ⟩
  have hJ : ∀ m : ℤ, ((Jm m).card : ℝ) ≤ 2 * η / hstep k' + 2 := fun m ↦
    card_le_of_forall_exists_mem_Ioc (hstep_pos k') hη
      (fun j' hj' ↦ (Finset.mem_filter.1 hj').2)
  have hbound : 2 * η / hstep k' ≤ 2 ^ K * (1 + 4 / (1 - δ)) := by
    have hu' : 0 < (2 : ℝ)⁻¹ ^ k' := by positivity
    have hkk : (2 : ℝ)⁻¹ ^ k ≤ 2 ^ K * (2 : ℝ)⁻¹ ^ k' := by
      have h1 : (2 : ℝ)⁻¹ ^ (k + K) ≤ (2 : ℝ)⁻¹ ^ k' :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK.le
      have h2 : (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ (k + K) = (2 : ℝ)⁻¹ ^ k := by
        rw [pow_add, inv_pow 2 K]
        field_simp
      calc (2 : ℝ)⁻¹ ^ k = 2 ^ K * (2 : ℝ)⁻¹ ^ (k + K) := h2.symm
        _ ≤ 2 ^ K * (2 : ℝ)⁻¹ ^ k' := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc 2 * η / hstep k' = ((2 : ℝ)⁻¹ ^ k / (2 : ℝ)⁻¹ ^ k') * (1 + 2 * (2 / (1 - δ))) := by
          rw [hη_def]
          unfold hstep
          field_simp
      _ ≤ 2 ^ K * (1 + 2 * (2 / (1 - δ))) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hu').2 hkk) (by positivity)
      _ = 2 ^ K * (1 + 4 / (1 - δ)) := by ring
  have hc : (t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card ≤
      (Jm (-1)).card + (Jm 0).card + (Jm 1).card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add_left (Finset.card_union_le _ _) _))
  have hc' : ((t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card : ℝ) ≤
      (Jm (-1)).card + (Jm 0).card + (Jm 1).card := by exact_mod_cast hc
  linarith [hJ (-1), hJ 0, hJ 1]

open Classical in
/-- **Angular count**: for fixed `(k, j)` and `k'`, at most `A(δ)` indices `j'` give a region
`T_{k'j'}` near `T_{kj}`. -/
theorem exists_card_filter_isNear_le {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) :
    ∃ A : ℕ, ∀ (k j k' : ℕ) (t : Finset ℕ),
      (t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card ≤ A := by
  refine ⟨⌈16 * 2 ^ K / (1 - δ) + 3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2)⌉₊, fun k j k' t ↦ ?_⟩
  have hnn : (0 : ℝ) ≤ 3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2) := by positivity
  suffices h : ((t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card : ℝ) ≤
      16 * 2 ^ K / (1 - δ) + 3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2) by
    exact_mod_cast h.trans (Nat.le_ceil _)
  by_cases hk : 16 / (1 - δ) < 2 ^ k
  · have := card_filter_isNear_le_of_lt hδ hK hk j k' t
    have : 0 ≤ 16 * 2 ^ K / (1 - δ) := by positivity
    linarith
  · push Not at hk
    rcases (t.filter fun j' ↦ IsNear δ (k, j) (k', j')).eq_empty_or_nonempty with he | hne
    · rw [he]
      simp only [Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ 16 * 2 ^ K / (1 - δ) := by positivity
      linarith
    · obtain ⟨j', hj'⟩ := hne
      rw [Finset.mem_filter] at hj'
      have hkK : k' < k + K := hK (k, j) (k', j') hj'.2
      have hsub : (t.filter fun j' ↦ IsNear δ (k, j) (k', j')) ⊆ Finset.Icc 1 (2 ^ k') := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_Icc.2 (IsNear.index_mem hy.2)
      have hc : (t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card ≤ 2 ^ (k + K) :=
        (Finset.card_le_card hsub).trans (by
          simpa using pow_le_pow_right₀ (one_le_two (α := ℕ)) hkK.le)
      have hc' : ((t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card : ℝ) ≤ 2 ^ (k + K) := by
        exact_mod_cast hc
      rw [pow_add] at hc'
      have : (2 : ℝ) ^ k * 2 ^ K ≤ 16 / (1 - δ) * 2 ^ K :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      have e : 16 / (1 - δ) * 2 ^ K = 16 * 2 ^ K / (1 - δ) := by ring
      linarith

/-- **A `δ`-neighbourhood of a dyadic region meets boundedly many dyadic regions.** -/
theorem exists_card_nearSet_le {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) :
    ∃ M : ℕ, ∀ x : ℕ × ℕ, (nearSet δ K x).card ≤ M := by
  classical
  obtain ⟨A, hA⟩ := exists_card_filter_isNear_le hδ hK
  refine ⟨(2 * K + 1) * A, fun x ↦ ?_⟩
  obtain ⟨k, j⟩ := x
  let R : Finset ℕ := Finset.Ico (k + 1 - K) (k + K)
  let T : Finset ℕ := Finset.range (2 ^ (k + K) + 1)
  have hsub : nearSet δ K (k, j) ⊆ R.biUnion (fun k' ↦
      (T.filter fun j' ↦ IsNear δ (k, j) (k', j')).image (fun j' ↦ (k', j'))) := by
    intro y hy
    simp only [nearSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    have h1 := hK (k, j) y hy.2
    have h2 := hK y (k, j) (IsNear.symm hy.2)
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, R, T,
      Finset.mem_Ico, Finset.mem_range]
    exact ⟨y.1, ⟨by simp only at h2; omega, by simp only at h1; omega⟩, y.2, ⟨hy.1.2, hy.2⟩, rfl⟩
  have hRc : R.card ≤ 2 * K + 1 := by
    simp only [R, Nat.card_Ico]
    omega
  calc (nearSet δ K (k, j)).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k' ∈ R, ((T.filter fun j' ↦ IsNear δ (k, j) (k', j')).image
          (fun j' ↦ (k', j'))).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ R, A := Finset.sum_le_sum fun k' _ ↦
          Finset.card_image_le.trans (hA k j k' T)
    _ = R.card * A := by simp
    _ ≤ (2 * K + 1) * A := Nat.mul_le_mul_right _ hRc

/-! ## Transfer of the dyadic condition -/

/-- **Abstract transfer lemma.** Let `f x ≤ Σ_{y ∈ N x} g y` where `w₁ x ≠ 0`, with `#N x ≤ M`,
`N` symmetric on the support of `w₁`, and `w₁ x ≤ C w₂ y` for `y ∈ N x`. Then
`Σ w₁ f^p ≤ M^{p−1} M C Σ w₂ g^p` (`p ≥ 1`). -/
theorem tsum_mul_rpow_le_of_le_sum {α : Type*} {p : ℝ} (hp : 1 ≤ p) {w₁ w₂ f g : α → ℝ≥0∞}
    {N : α → Finset α} {M : ℕ} {C : ℝ≥0∞} (hcard : ∀ x, (N x).card ≤ M)
    (hsymm : ∀ x y, w₁ x ≠ 0 → y ∈ N x → x ∈ N y)
    (hw : ∀ x y, w₁ x ≠ 0 → y ∈ N x → w₁ x ≤ C * w₂ y)
    (hfg : ∀ x, w₁ x ≠ 0 → f x ≤ ∑ y ∈ N x, g y) :
    ∑' x, w₁ x * f x ^ p ≤ (M : ℝ≥0∞) ^ (p - 1) * M * C * ∑' y, w₂ y * g y ^ p := by
  classical
  have hp1 : (0 : ℝ) ≤ p - 1 := by linarith
  have h1 : ∀ x, w₁ x * f x ^ p ≤ (M : ℝ≥0∞) ^ (p - 1) * ∑ y ∈ N x, w₁ x * g y ^ p := by
    intro x
    by_cases hx : w₁ x = 0
    · simp [hx]
    · have a1 : f x ^ p ≤ (∑ y ∈ N x, g y) ^ p :=
        ENNReal.rpow_le_rpow (hfg x hx) (by linarith)
      have a2 := ENNReal.rpow_sum_le_const_mul_sum_rpow (N x) g hp
      have a3 : (((N x).card : ℕ) : ℝ≥0∞) ^ (p - 1) ≤ (M : ℝ≥0∞) ^ (p - 1) :=
        ENNReal.rpow_le_rpow (by exact_mod_cast hcard x) hp1
      calc w₁ x * f x ^ p ≤ w₁ x * ((M : ℝ≥0∞) ^ (p - 1) * ∑ y ∈ N x, g y ^ p) := by
            gcongr
            exact a1.trans (a2.trans (by gcongr))
        _ = (M : ℝ≥0∞) ^ (p - 1) * ∑ y ∈ N x, w₁ x * g y ^ p := by
            rw [mul_left_comm, Finset.mul_sum]
  have hex : ∀ x, ∑ y ∈ N x, w₁ x * g y ^ p =
      ∑' y, if y ∈ N x then w₁ x * g y ^ p else 0 := fun x ↦ by
    rw [tsum_eq_sum (s := N x) (fun y hy ↦ by simp [hy])]
    exact Finset.sum_congr rfl (fun y hy ↦ by simp [hy])
  have hcol : ∀ y, ∑' x, (if y ∈ N x then w₁ x * g y ^ p else 0) ≤
      (M : ℝ≥0∞) * C * (w₂ y * g y ^ p) := by
    intro y
    calc ∑' x, (if y ∈ N x then w₁ x * g y ^ p else 0)
        ≤ ∑' x, (if x ∈ N y then C * w₂ y * g y ^ p else 0) := by
          refine tsum_le_tsum fun x ↦ ?_
          by_cases hyx : y ∈ N x
          · by_cases hx0 : w₁ x = 0
            · simp [hx0]
            · simp only [hyx, hsymm x y hx0 hyx, ite_true]
              gcongr
              exact hw x y hx0 hyx
          · simp [hyx]
      _ = ∑ _x ∈ N y, C * w₂ y * g y ^ p := by
          rw [tsum_eq_sum (s := N y) (fun x hx ↦ by simp [hx])]
          exact (Finset.sum_congr rfl (fun x hx ↦ by simp [hx])).symm
      _ = ((N y).card : ℝ≥0∞) * (C * w₂ y * g y ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ≥0∞) * (C * w₂ y * g y ^ p) := by
          gcongr
          exact hcard y
      _ = (M : ℝ≥0∞) * C * (w₂ y * g y ^ p) := by ring
  calc ∑' x, w₁ x * f x ^ p
      ≤ ∑' x, (M : ℝ≥0∞) ^ (p - 1) * ∑ y ∈ N x, w₁ x * g y ^ p := tsum_le_tsum h1
    _ = (M : ℝ≥0∞) ^ (p - 1) * ∑' x, ∑' y, (if y ∈ N x then w₁ x * g y ^ p else 0) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr hex
    _ = (M : ℝ≥0∞) ^ (p - 1) * ∑' y, ∑' x, (if y ∈ N x then w₁ x * g y ^ p else 0) := by
        rw [tsum_comm]
    _ ≤ (M : ℝ≥0∞) ^ (p - 1) * ∑' y, (M : ℝ≥0∞) * C * (w₂ y * g y ^ p) := by
        gcongr with y
        exact hcol y
    _ = (M : ℝ≥0∞) ^ (p - 1) * M * C * ∑' y, w₂ y * g y ^ p := by
        rw [ENNReal.tsum_mul_left]
        ring

/-- For generations `k ≥ k₀` (with `δ ≤ 1 − 2^{−k₀}`) each point `b_i ∈ T_{kj}` has its partner
`a_i` in a region near `T_{kj}`: `n_{kj}(b) ≤ Σ_{y ∈ nearSet} n_y(a)`. -/
theorem dyadicCount_le_sum_nearSet {ι : Type*} {δ : ℝ} {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) {a b : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hab : ∀ i, OC.pseudoHyp (b i) (a i) < δ) {k₀ : ℕ} (hk₀ : δ ≤ 1 - (2 : ℝ)⁻¹ ^ k₀)
    {x : ℕ × ℕ} (hx : k₀ ≤ x.1) :
    dyadicCount b x.1 x.2 ≤ ∑ y ∈ nearSet δ K x, dyadicCount a y.1 y.2 := by
  have hsub : {i | b i ∈ dyadicRegion x.1 x.2} ⊆
      ⋃ y ∈ nearSet δ K x, {i | a i ∈ dyadicRegion y.1 y.2} := by
    intro i hi
    obtain ⟨-, -, -, -, -, hb2⟩ := mem_dyadicRegion_facts hi
    have hai : a i ≠ 0 := by
      intro h0
      have h1 := hab i
      rw [h0, OC.pseudoHyp_zero_right] at h1
      have h2 : (2 : ℝ)⁻¹ ^ x.1 ≤ (2 : ℝ)⁻¹ ^ k₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hx
      linarith
    obtain ⟨k, hk⟩ := Disc.exists_mem_dyadicAnnulus (ha i) hai
    rw [Disc.dyadicAnnulus_eq_biUnion] at hk
    simp only [Set.mem_iUnion] at hk
    obtain ⟨j, -, hk⟩ := hk
    have hnear : IsNear δ x (k, j) := ⟨b i, hi, a i, hk, hab i⟩
    simp only [Set.mem_iUnion]
    exact ⟨(k, j), mem_nearSet_of_isNear hK hnear, hk⟩
  unfold dyadicCount
  calc ((({i | b i ∈ dyadicRegion x.1 x.2}).encard : ℕ∞) : ℝ≥0∞)
      ≤ (((⋃ y ∈ nearSet δ K x, {i | a i ∈ dyadicRegion y.1 y.2}).encard : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Set.encard_le_encard hsub)
    _ ≤ ((∑ y ∈ nearSet δ K x, ({i | a i ∈ dyadicRegion y.1 y.2}).encard : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Finset.set_encard_biUnion_le _ _)
    _ = ∑ y ∈ nearSet δ K x, (({i | a i ∈ dyadicRegion y.1 y.2}).encard : ℝ≥0∞) := by
        generalize nearSet δ K x = S
        induction S using Finset.induction_on with
        | empty => simp
        | insert y S hy ih =>
          rw [Finset.sum_insert hy, Finset.sum_insert hy, ENat.toENNReal_add, ih]

/-- The generations `k < k₀` contribute finitely to (6). -/
theorem tsum_dyadicWeight_low_lt_top {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) (k₀ : ℕ) :
    ∑' x : ℕ × ℕ, (if x.1 < k₀ then dyadicWeight x else 0) * dyadicCount b x.1 x.2 ^ p < ∞ := by
  classical
  rw [tsum_eq_sum (s := Finset.range k₀ ×ˢ Finset.range (2 ^ k₀ + 1))]
  · refine ENNReal.sum_lt_top.2 fun x _ ↦ ENNReal.mul_lt_top ?_ ?_
    · split_ifs
      · simp only [dyadicWeight]
        split_ifs
        · exact ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 two_pos)
        · exact ENNReal.zero_lt_top
      · exact ENNReal.zero_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg hp (dyadicCount_lt_top hbfin _ _).ne
  · intro x hx
    by_cases h1 : x.1 < k₀
    · have h2 : ¬ (1 ≤ x.2 ∧ x.2 ≤ 2 ^ x.1) := fun h ↦ hx (Finset.mem_product.2
        ⟨Finset.mem_range.2 h1, Finset.mem_range.2 (lt_of_le_of_lt
          (h.2.trans (pow_le_pow_right₀ one_le_two h1.le)) (Nat.lt_succ_self _))⟩)
      simp [dyadicWeight, h1, h2]
    · simp [h1]

/-- Pseudo-hyperbolically close sequences: no accumulation point in `𝔻` passes from `a` to `b`. -/
theorem finite_norm_le_of_pseudoHyp_lt {ι : Type*} {δ : ℝ} (hδ : δ < 1) {a b : ι → ℂ}
    (ha : ∀ i, a i ∈ disc) (hb : ∀ i, b i ∈ disc) (hab : ∀ i, OC.pseudoHyp (a i) (b i) < δ)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite := by
  intro r hr
  have hpos : 0 < (1 - δ) / 4 * (1 - r) := by
    have : 0 < 1 - r := by linarith
    positivity
  refine (hfin (1 - (1 - δ) / 4 * (1 - r)) (by linarith)).subset fun i hi ↦ ?_
  have h1 := one_sub_norm_le_of_pseudoHyp_lt (hb i) (ha i) hδ
    (by rw [OC.pseudoHyp_comm]; exact hab i)
  have hi' : ‖b i‖ ≤ r := hi
  change ‖a i‖ ≤ 1 - (1 - δ) / 4 * (1 - r)
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 - ‖b i‖ by linarith)
    (show 0 ≤ (1 - δ) / 4 by positivity)]

end Stab

/-- **(6) is hyperbolically stable.** -/
theorem DyadicCondition.of_pseudoHyp_lt {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1)
    {a b : ι → ℂ} (ha : ∀ i, a i ∈ disc) (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite)
    (hab : ∀ i, OC.pseudoHyp (a i) (b i) < δ) (h : DyadicCondition p a) :
    DyadicCondition p b := by
  classical
  obtain ⟨K, hK⟩ := Stab.exists_index_gap hδ
  obtain ⟨M, hM⟩ := Stab.exists_card_nearSet_le hδ hK
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, δ ≤ 1 - (2 : ℝ)⁻¹ ^ k₀ := by
    by_cases h0 : δ ≤ 0
    · exact ⟨0, by norm_num; linarith⟩
    · obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hδ) (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨k₀, by linarith⟩
  rw [Stab.dyadicCondition_iff_tsum] at h ⊢
  have hsplit : ∀ x : ℕ × ℕ, Stab.dyadicWeight x * dyadicCount b x.1 x.2 ^ p =
      (if k₀ ≤ x.1 then Stab.dyadicWeight x else 0) * dyadicCount b x.1 x.2 ^ p +
      (if x.1 < k₀ then Stab.dyadicWeight x else 0) * dyadicCount b x.1 x.2 ^ p := by
    intro x
    by_cases hx : k₀ ≤ x.1
    · simp [hx, not_lt.2 hx]
    · simp [hx, lt_of_not_ge hx]
  rw [tsum_congr hsplit, tsum_add]
  refine ENNReal.add_lt_top.2 ⟨?_, Stab.tsum_dyadicWeight_low_lt_top (by linarith) hbfin k₀⟩
  have hmain := Stab.tsum_mul_rpow_le_of_le_sum (α := ℕ × ℕ) hp
    (w₁ := fun x ↦ if k₀ ≤ x.1 then Stab.dyadicWeight x else 0) (w₂ := Stab.dyadicWeight)
    (f := fun x ↦ dyadicCount b x.1 x.2) (g := fun y ↦ dyadicCount a y.1 y.2)
    (N := Stab.nearSet δ K) (M := M) (C := 4 ^ K) hM
    (fun x y _ hy ↦ Stab.mem_nearSet_of_isNear hK
      (Stab.IsNear.symm (Finset.mem_filter.1 hy).2))
    (fun x y hx hy ↦ ?_)
    (fun x hx ↦ ?_)
  · refine lt_of_le_of_lt hmain ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top M))
      (ENNReal.natCast_lt_top M)) (ENNReal.pow_lt_top (by norm_num))) ?_
    exact h
  · have hk : k₀ ≤ x.1 := by
      by_contra h'
      simp [h'] at hx
    simp only [hk, ite_true] at hx ⊢
    have hxv : 1 ≤ x.2 ∧ x.2 ≤ 2 ^ x.1 := by
      by_contra h'
      simp [Stab.dyadicWeight, h'] at hx
    have hn := (Finset.mem_filter.1 hy).2
    have hyv := Stab.IsNear.index_mem hn
    have hy1 := hK x y hn
    simp only [Stab.dyadicWeight, hxv, hyv, and_self, ite_true]
    have h4 : (2 : ℝ≥0∞)⁻¹ ^ (2 * K) * 4 ^ K = 1 := by
      rw [pow_mul, ← mul_pow]
      have : ((2 : ℝ≥0∞)⁻¹) ^ 2 * 4 = 1 := by
        rw [← ENNReal.inv_pow]
        have : (2 : ℝ≥0∞) ^ 2 = 4 := by norm_num
        rw [this]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [this, one_pow]
    calc (2 : ℝ≥0∞)⁻¹ ^ (2 * x.1)
        = (2 : ℝ≥0∞)⁻¹ ^ (2 * x.1) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * K) * 4 ^ K) := by
          rw [h4, mul_one]
      _ = (2 : ℝ≥0∞)⁻¹ ^ (2 * (x.1 + K)) * 4 ^ K := by
          rw [← mul_assoc, ← pow_add]
          ring_nf
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * y.1) * 4 ^ K := by
          exact mul_le_mul_left (pow_le_pow_of_le_one zero_le
            (ENNReal.inv_le_one.2 one_le_two) (by omega)) _
      _ = 4 ^ K * (2 : ℝ≥0∞)⁻¹ ^ (2 * y.1) := mul_comm _ _
  · have hk : k₀ ≤ x.1 := by
      by_contra h'
      simp [h'] at hx
    simp only [hk, ite_true] at hx ⊢
    exact Stab.dyadicCount_le_sum_nearSet hK ha
      (fun i ↦ by rw [OC.pseudoHyp_comm]; exact hab i) hk₀ hk

end BrOC
