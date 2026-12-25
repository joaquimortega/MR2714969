/-
From PaperLib (https://github.com/google-deepmind/formal-papers, commit da9b15a), by The Formal
Papers Authors, Apache 2.0 license. Modified in this repository: see VENDORED.md.
-/
module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Abel's Lemma and Monomial Convergence Domains

This module establishes Abel's lemma for multivariate
Banach-valued monomial series $\sum_{\alpha \in \mathbb{N}^\iota} z^\alpha c_\alpha$: geometric
majorant summability, uniform convergence on compact sub-polydiscs, analyticity and complex
differentiability on open polydiscs and on the open domain of absolute convergence
`Complex.monomialConvDomain`, equality with the interior of the bounded-term locus
`Complex.monomialBoundedSet`, and
nontrivial membership separation witnesses.

## Main declarations

* `Complex.summable_prod_pow_mul_norm_of_norm_smul_le`,
  `Complex.tsum_prod_pow_mul_norm_le_of_norm_smul_le`,
  `Complex.summable_norm_monomial_of_norm_smul_le`,
  `Complex.tendstoUniformlyOn_monomial_of_norm_smul_le`,
  `Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le`,
  `Complex.differentiableOn_monomial_tsum_of_norm_smul_le`: Abel's lemma for monomial series.
* `Complex.monomialBoundedSet`, `Complex.monomialConvDomain`,
  `Complex.monomialConvDomain_eq_interior_monomialBoundedSet`,
  `Complex.analyticOnNhd_tsum_monomialConvDomain`,
  `Complex.differentiableOn_tsum_monomialConvDomain`,
  `Complex.exists_mem_and_notMem_monomialBoundedSet`,
  `Complex.exists_mem_and_notMem_monomialConvDomain`: the domain of convergence and
  nontrivial membership separation witnesses.

## References

* Xue Zhang, *Periodic multivariate formal power series*, arXiv:2206.05525 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Abel's Lemma and Monomial Convergence Domains -/

section AbelNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]

private lemma prod_pow_mul_norm_le_geometric {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) (α : ι → ℕ) :
    (∏ i, r i ^ α i) * ‖c α‖ ≤ M * ∏ i, (r i / ‖w i‖) ^ α i := by
  have hw₀ (i : ι) : 0 < ‖w i‖ := (hr₀ i).trans_lt (hrw i)
  have hreq (i : ι) : r i = (r i / ‖w i‖) * ‖w i‖ := (div_mul_cancel₀ (r i) (hw₀ i).ne').symm
  have hq₀ (i : ι) : 0 ≤ r i / ‖w i‖ := div_nonneg (hr₀ i) (hw₀ i).le
  calc
    (∏ i, r i ^ α i) * ‖c α‖
        = (∏ i, (r i / ‖w i‖) ^ α i) * ((∏ i, ‖w i‖ ^ α i) * ‖c α‖) := by
          conv_lhs => enter [1, 2, i]; rw [hreq i, mul_pow]
          rw [Finset.prod_mul_distrib, mul_assoc]
    _ = (∏ i, (r i / ‖w i‖) ^ α i) * ‖(∏ i, w i ^ α i) • c α‖ := by
          simp only [norm_smul, norm_prod, norm_pow]
    _ ≤ (∏ i, (r i / ‖w i‖) ^ α i) * M :=
          mul_le_mul_of_nonneg_left (hc α) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hq₀ i) _)
    _ = M * ∏ i, (r i / ‖w i‖) ^ α i := mul_comm _ _

private lemma hasSum_prod_ratio_geometric {w : ι → ℂ} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, (r i / ‖w i‖) ^ α i) (∏ i, (1 - r i / ‖w i‖)⁻¹) := by
  refine TauCeti.hasSum_prod_geometric_of_norm_lt_one fun i ↦ ?_
  have hw₀ : 0 < ‖w i‖ := (hr₀ i).trans_lt (hrw i)
  rw [Real.norm_of_nonneg (div_nonneg (hr₀ i) hw₀.le), div_lt_one hw₀]
  exact hrw i

/-- **Abel's lemma (numerical majorant summability).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ`
and `0 ≤ r i < ‖w i‖` for all `i : ι`, then `∑_α r^α ‖c α‖` is summable. -/
theorem summable_prod_pow_mul_norm_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    Summable (fun α : ι → ℕ ↦ (∏ i, r i ^ α i) * ‖c α‖) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr₀ i) _) (norm_nonneg _))
    (prod_pow_mul_norm_le_geometric hc hr₀ hrw)
    ((hasSum_prod_ratio_geometric hr₀ hrw).summable.mul_left M)

/-- **Abel's lemma (geometric majorant bound).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ` and
`0 ≤ r i < ‖w i‖` for all `i : ι`, then `∑' α, r^α ‖c α‖ ≤ M * ∏ i, (1 - r i / ‖w i‖)⁻¹`. -/
theorem tsum_prod_pow_mul_norm_le_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    (∑' α : ι → ℕ, (∏ i, r i ^ α i) * ‖c α‖) ≤ M * ∏ i, (1 - r i / ‖w i‖)⁻¹ := by
  have hs := (hasSum_prod_ratio_geometric hr₀ hrw).mul_left M
  rw [← hs.tsum_eq]
  exact (summable_prod_pow_mul_norm_of_norm_smul_le hc hr₀ hrw).tsum_le_tsum
    (prod_pow_mul_norm_le_geometric hc hr₀ hrw) hs.summable

/-- **Abel's lemma (pointwise absolute summability).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ`
and `‖z i‖ < ‖w i‖` for all `i : ι`, then `∑_α ‖z^α • c α‖` is summable. -/
theorem summable_norm_monomial_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {z : ι → ℂ}
    (hzw : ∀ i, ‖z i‖ < ‖w i‖) :
    Summable (fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) := by
  have heq : (fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) =
      fun α : ι → ℕ ↦ (∏ i, ‖z i‖ ^ α i) * ‖c α‖ := by ext α; simp [norm_smul, norm_prod]
  rw [heq]
  exact summable_prod_pow_mul_norm_of_norm_smul_le hc (fun i ↦ norm_nonneg (z i)) hzw

/-- The *bounded-term locus* `ℬ(c) = {z : ι → ℂ | ∃ M, ∀ α, ‖z^α • c α‖ ≤ M}` of a multi-indexed
family `c : (ι → ℕ) → E`. -/
def monomialBoundedSet (c : (ι → ℕ) → E) : Set (ι → ℂ) :=
  {z | ∃ M : ℝ, ∀ α : ι → ℕ, ‖(∏ i, z i ^ α i) • c α‖ ≤ M}

/-- Definitional unfolding of `Complex.monomialBoundedSet`. -/
theorem monomialBoundedSet_def (c : (ι → ℕ) → E) :
    monomialBoundedSet c = {z | ∃ M : ℝ, ∀ α : ι → ℕ, ‖(∏ i, z i ^ α i) • c α‖ ≤ M} := by
  rw [monomialBoundedSet]

/-- Membership characterization of `Complex.monomialBoundedSet`. -/
@[simp, grind =]
theorem mem_monomialBoundedSet_iff {c : (ι → ℕ) → E} {z : ι → ℂ} :
    z ∈ monomialBoundedSet c ↔ ∃ M : ℝ, ∀ α : ι → ℕ, ‖(∏ i, z i ^ α i) • c α‖ ≤ M := by
  rw [monomialBoundedSet]; rfl

/-- The bounded-term locus of the zero coefficient family is `Set.univ`. -/
@[simp, grind =]
theorem monomialBoundedSet_zero : monomialBoundedSet (0 : (ι → ℕ) → E) = univ := by
  ext z
  simp only [mem_monomialBoundedSet_iff, Pi.zero_apply, smul_zero, norm_zero, mem_univ, iff_true]
  exact ⟨0, fun _ ↦ le_rfl⟩

/-- `0` always belongs to `monomialBoundedSet c` (`‖0^α • c α‖ ≤ ‖c 0‖`). -/
theorem zero_mem_monomialBoundedSet (c : (ι → ℕ) → E) : (0 : ι → ℂ) ∈ monomialBoundedSet c := by
  refine ⟨‖c 0‖, fun α ↦ ?_⟩
  by_cases hα : α = 0
  · subst hα; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    have hprod : (∏ j, (0 : ℂ) ^ α j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [hprod]

/-- The *open domain of absolute convergence*
`𝒟(c) = interior {z : ι → ℂ | Summable fun α ↦ ‖z^α • c α‖}` of `c : (ι → ℕ) → E`. -/
noncomputable def monomialConvDomain (c : (ι → ℕ) → E) : Set (ι → ℂ) :=
  interior {z | Summable fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖}

/-- Definitional unfolding of `Complex.monomialConvDomain`. -/
theorem monomialConvDomain_def (c : (ι → ℕ) → E) :
    monomialConvDomain c = interior {z | Summable fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖} := by
  rw [monomialConvDomain]

/-- The open domain of absolute convergence of the zero coefficient family is `Set.univ`. -/
@[simp, grind =]
theorem monomialConvDomain_zero : monomialConvDomain (0 : (ι → ℕ) → E) = univ := by
  have heq :
      {z : ι → ℂ | Summable fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • (0 : (ι → ℕ) → E) α‖} = univ := by
    ext z; simp
  rw [monomialConvDomain_def, heq, interior_univ]

/-- `monomialConvDomain c` is open in `ι → ℂ`. -/
theorem isOpen_monomialConvDomain (c : (ι → ℕ) → E) : IsOpen (monomialConvDomain c) :=
  isOpen_interior

/-- At every `z ∈ monomialConvDomain c`, the norm series `∑_α ‖z^α • c α‖` is summable. -/
theorem summable_norm_of_mem_monomialConvDomain {c : (ι → ℕ) → E} {z : ι → ℂ}
    (hz : z ∈ monomialConvDomain c) :
    Summable (fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) :=
  interior_subset hz

private lemma radial_outward_mem_ball (z : ι → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ ball z ε, ∀ i, ‖w i‖ = ‖z i‖ + 3 * ε / 4 := by
  classical
  let w : ι → ℂ := fun i ↦
    if z i = 0 then ((3 * ε / 4 : ℝ) : ℂ)
    else (((‖z i‖ + 3 * ε / 4) / ‖z i‖ : ℝ) : ℂ) * z i
  refine ⟨w, (ball_pi z hε).symm ▸ fun i _ ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm]
    dsimp [w]
    split_ifs with hzi
    · rw [hzi, sub_zero, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · have hz_pos : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
      have hdiff : (((‖z i‖ + 3 * ε / 4) / ‖z i‖ : ℝ) : ℂ) * z i - z i =
          ((3 * ε / 4 / ‖z i‖ : ℝ) : ℂ) * z i := by
        rw [add_div, div_self hz_pos.ne']; push_cast; ring
      rw [hdiff, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz_pos.ne']
      linarith
  · dsimp [w]
    split_ifs with hzi
    · rw [hzi, norm_zero, zero_add, norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_pos_iff.mpr hzi).ne']

private lemma exists_mem_monomialBoundedSet_of_mem_interior {c : (ι → ℕ) → E} {z : ι → ℂ}
    (hz : z ∈ interior (monomialBoundedSet c)) :
    ∃ w ∈ monomialBoundedSet c, ∀ i, ‖z i‖ < ‖w i‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨w, hw_ball, hw_norm⟩ := radial_outward_mem_ball z hε
  exact ⟨w, interior_subset (hball hw_ball), fun i ↦ by rw [hw_norm i]; linarith⟩

/-- If `w ∈ monomialBoundedSet c`, then the open polydisc `∏_i B(0, ‖w i‖)` lies in
`monomialConvDomain c`. -/
theorem pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet {c : (ι → ℕ) → E}
    {w : ι → ℂ} (hw : w ∈ monomialBoundedSet c) :
    (univ.pi fun i ↦ ball (0 : ℂ) ‖w i‖) ⊆ monomialConvDomain c := by
  obtain ⟨M, hM⟩ := hw
  exact interior_maximal
    (fun z hz ↦ summable_norm_monomial_of_norm_smul_le hM fun i ↦
      mem_ball_zero_iff.mp (hz i trivial))
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball)

/-- The open domain of absolute convergence `monomialConvDomain c` equals the interior of the
bounded-term locus `monomialBoundedSet c`. -/
theorem monomialConvDomain_eq_interior_monomialBoundedSet (c : (ι → ℕ) → E) :
    monomialConvDomain c = interior (monomialBoundedSet c) := by
  apply Subset.antisymm
  · refine interior_mono fun z hz ↦ ?_
    obtain ⟨M, hM⟩ := hz.tendsto_cofinite_zero.bddAbove_range_of_cofinite
    exact ⟨M, fun α ↦ hM ⟨α, rfl⟩⟩
  · intro z hz
    obtain ⟨w, hw_mem, hzw⟩ := exists_mem_monomialBoundedSet_of_mem_interior hz
    exact pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hw_mem fun i _ ↦
      mem_ball_zero_iff.mpr (hzw i)

private lemma exp_convex_bound {x y : ι → ℝ} {a b M₁ M₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) {c : (ι → ℕ) → E}
    (hx : ∀ α : ι → ℕ, ‖(∏ i, (Real.exp (x i) : ℂ) ^ α i) • c α‖ ≤ M₁)
    (hy : ∀ α : ι → ℕ, ‖(∏ i, (Real.exp (y i) : ℂ) ^ α i) • c α‖ ≤ M₂)
    (α : ι → ℕ) :
    ‖(∏ i, (Real.exp (a * x i + b * y i) : ℂ) ^ α i) • c α‖ ≤ M₁ ^ a * M₂ ^ b := by
  have hM₁_pos : 0 ≤ M₁ := zero_le_one.trans hM₁
  have hprod_exp (u : ι → ℝ) :
      ‖(∏ i, (Real.exp (u i) : ℂ) ^ α i) • c α‖ =
        Real.exp (∑ i, (α i : ℝ) * u i) * ‖c α‖ := by
    simp only [norm_smul, norm_prod, norm_pow, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_sum]
  rw [hprod_exp]
  by_cases hc0 : c α = 0
  · rw [hc0, norm_zero, mul_zero]; positivity
  · have htx : Real.exp (∑ i, (α i : ℝ) * x i) * ‖c α‖ ≤ M₁ := hprod_exp x ▸ hx α
    have hty : Real.exp (∑ i, (α i : ℝ) * y i) * ‖c α‖ ≤ M₂ := hprod_exp y ▸ hy α
    have hnx : 0 ≤ Real.exp (∑ i, (α i : ℝ) * x i) * ‖c α‖ := by positivity
    have hny : 0 ≤ Real.exp (∑ i, (α i : ℝ) * y i) * ‖c α‖ := by positivity
    have hsplit : Real.exp (∑ i, (α i : ℝ) * (a * x i + b * y i)) * ‖c α‖ =
        (Real.exp (∑ i, (α i : ℝ) * x i) * ‖c α‖) ^ a *
          (Real.exp (∑ i, (α i : ℝ) * y i) * ‖c α‖) ^ b := by
      rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),
        Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul, ← Real.exp_mul]
      have hlin : (∑ i, (α i : ℝ) * (a * x i + b * y i)) =
          (∑ i, (α i : ℝ) * x i) * a + (∑ i, (α i : ℝ) * y i) * b := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin, Real.exp_add]
      have hc_pow : ‖c α‖ ^ a * ‖c α‖ ^ b = ‖c α‖ := by
        rw [← Real.rpow_add (norm_pos_iff.mpr hc0), hab, Real.rpow_one]
      calc
        Real.exp ((∑ i, (α i : ℝ) * x i) * a) * Real.exp ((∑ i, (α i : ℝ) * y i) * b) * ‖c α‖
            = Real.exp ((∑ i, (α i : ℝ) * x i) * a) *
                Real.exp ((∑ i, (α i : ℝ) * y i) * b) * (‖c α‖ ^ a * ‖c α‖ ^ b) := by
              rw [hc_pow]
        _ = _ := by ring
    rw [hsplit]
    exact mul_le_mul (Real.rpow_le_rpow hnx htx ha) (Real.rpow_le_rpow hny hty hb)
      (Real.rpow_nonneg hny b) (Real.rpow_nonneg hM₁_pos a)

private lemma const_monomial_separation [Nonempty ι] [Nontrivial E] :
    ∃ (c : (ι → ℕ) → E) (z₁ z₂ : ι → ℂ),
      z₁ ≠ 0 ∧ z₁ ∈ monomialConvDomain c ∧ z₂ ∉ monomialBoundedSet c := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c : (ι → ℕ) → E := fun _ ↦ v
  let z₁ : ι → ℂ := fun _ ↦ (2⁻¹ : ℂ)
  let z₂ : ι → ℂ := fun _ ↦ (2 : ℂ)
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by have hi := congr_fun h0 i₀; norm_num [z₁] at hi
  have h1_bdd : (1 : ι → ℂ) ∈ monomialBoundedSet c := ⟨‖v‖, fun _ ↦ by simp [c]⟩
  have hz₁_conv : z₁ ∈ monomialConvDomain c :=
    pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet h1_bdd fun i _ ↦ by
      rw [mem_ball_zero_iff, Pi.one_apply, norm_one]
      dsimp [z₁]; rw [norm_inv, norm_ofNat]; norm_num
  refine ⟨c, z₁, z₂, hz₁_ne, hz₁_conv, ?_⟩
  rintro ⟨M, hM⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨k, hk⟩ := exists_nat_gt (M / ‖v‖)
  have hprod : (∏ i : ι, z₂ i ^ Pi.single i₀ k i) = (2 : ℂ) ^ k := by
    rw [Finset.prod_eq_single i₀]
    · simp [z₂]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  have hbound : (2 : ℝ) ^ k * ‖v‖ ≤ M := by
    have hMk := hM (Pi.single i₀ k)
    rwa [hprod, norm_smul, norm_pow, norm_ofNat] at hMk
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
  linarith [(div_lt_iff₀ hv_pos).mp (hk.trans hk_pow)]

/-- Non-vacuity positive and negative membership witness for `monomialBoundedSet` when `ι` is
nonempty and `E` is nontrivial: there exist `c : (ι → ℕ) → E`, a nonzero
`z₁ ∈ monomialBoundedSet c`, and `z₂ ∉ monomialBoundedSet c`. -/
theorem exists_mem_and_notMem_monomialBoundedSet [Nonempty ι] [Nontrivial E] :
    ∃ (c : (ι → ℕ) → E) (z₁ z₂ : ι → ℂ),
      z₁ ≠ 0 ∧ z₁ ∈ monomialBoundedSet c ∧ z₂ ∉ monomialBoundedSet c := by
  obtain ⟨c, z₁, z₂, hz₁_ne, hz₁_conv, hz₂_not_bdd⟩ := const_monomial_separation (E := E) (ι := ι)
  rw [monomialConvDomain_eq_interior_monomialBoundedSet] at hz₁_conv
  exact ⟨c, z₁, z₂, hz₁_ne, interior_subset hz₁_conv, hz₂_not_bdd⟩

/-- Non-vacuity positive and negative membership witness for `monomialConvDomain` when `ι` is
nonempty and `E` is nontrivial: there exist `c : (ι → ℕ) → E`, a nonzero
`z₁ ∈ monomialConvDomain c`, and `z₂ ∉ monomialConvDomain c`. -/
theorem exists_mem_and_notMem_monomialConvDomain [Nonempty ι] [Nontrivial E] :
    ∃ (c : (ι → ℕ) → E) (z₁ z₂ : ι → ℂ),
      z₁ ≠ 0 ∧ z₁ ∈ monomialConvDomain c ∧ z₂ ∉ monomialConvDomain c := by
  obtain ⟨c, z₁, z₂, hz₁_ne, hz₁_conv, hz₂_not_bdd⟩ := const_monomial_separation (E := E) (ι := ι)
  refine ⟨c, z₁, z₂, hz₁_ne, hz₁_conv, fun hz₂_conv ↦ hz₂_not_bdd ?_⟩
  rw [monomialConvDomain_eq_interior_monomialBoundedSet] at hz₂_conv
  exact interior_subset hz₂_conv

end AbelNormed

section AbelBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

/-- **Abel's lemma (uniform convergence on compact sub-polydiscs).** If `‖w^α • c α‖ ≤ M` for all
`α : ι → ℕ` and `0 ≤ r i < ‖w i‖` for all `i : ι`, then the finite partial sums of
`∑_α z^α • c α` converge uniformly on `∏_i closedBall 0 (r i)`. -/
theorem tendstoUniformlyOn_monomial_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    TendstoUniformlyOn
      (fun A : Finset (ι → ℕ) ↦ fun z : ι → ℂ ↦ ∑ α ∈ A, (∏ i, z i ^ α i) • c α)
      (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α) atTop
      (univ.pi fun i ↦ closedBall 0 (r i)) := by
  refine tendstoUniformlyOn_tsum (summable_prod_pow_mul_norm_of_norm_smul_le hc hr₀ hrw)
    fun α z hz ↦ ?_
  rw [norm_smul, norm_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
    (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [mem_closedBall, dist_zero_right] using hz i trivial) _

private lemma differentiable_finset_prod_complex {κ : Type*} (s : Finset κ) {f : κ → ℂ → ℂ}
    (hf : ∀ j ∈ s, Differentiable ℂ (f j)) :
    Differentiable ℂ (fun x : ℂ ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using differentiable_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace E] in
private lemma differentiable_monomial_slice [DecidableEq ι] (c : (ι → ℕ) → E)
    (α : ι → ℕ) (y : ι → ℂ) (i : ι) :
    Differentiable ℂ (fun x : ℂ ↦ (∏ j, Function.update y i x j ^ α j) • c α) := by
  refine (differentiable_finset_prod_complex Finset.univ fun j _ ↦ ?_).smul
    (differentiable_const (c α))
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using
      (differentiable_pow (α j) : Differentiable ℂ fun x : ℂ ↦ x ^ α j)
  · simpa only [Function.update_of_ne hji] using differentiable_const (y j ^ α j)

/-- **Abel's lemma (analyticity on the open polydisc).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ`,
then the monomial series sum `z ↦ ∑' α, z^α • c α` is complex-analytic on `∏_i B(0, ‖w i‖)`. -/
theorem analyticOnNhd_monomial_tsum_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α)
      (univ.pi fun i ↦ ball 0 ‖w i‖) := by
  classical
  intro z hz
  have hzw (i : ι) : ‖z i‖ < ‖w i‖ := mem_ball_zero_iff.mp (hz i trivial)
  let r : ι → ℝ := fun i ↦ (‖z i‖ + ‖w i‖) / 2
  have hr₀ (i : ι) : 0 ≤ r i := by dsimp [r]; positivity
  have hzr (i : ι) : ‖z i‖ < r i := by dsimp [r]; linarith [hzw i]
  have hrw (i : ι) : r i < ‖w i‖ := by dsimp [r]; linarith [hzw i]
  have hmaj : Summable (fun α : ι → ℕ ↦ (∏ i, r i ^ α i) * ‖c α‖) :=
    summable_prod_pow_mul_norm_of_norm_smul_le hc hr₀ hrw
  have hbound (α : ι → ℕ) (y : ι → ℂ) (hy : y ∈ univ.pi fun i ↦ closedBall (0 : ℂ) (r i)) :
      ‖(∏ i, y i ^ α i) • c α‖ ≤ (∏ i, r i ^ α i) * ‖c α‖ := by
    rw [norm_smul, norm_prod]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
      (norm_nonneg _)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [mem_closedBall, dist_zero_right] using hy i trivial) _
  set V := univ.pi fun i ↦ ball (0 : ℂ) (r i)
  have hV_open : IsOpen V := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hzV : z ∈ V := fun i _ ↦ mem_ball_zero_iff.mpr (hzr i)
  have hcont : ContinuousOn (fun y : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, y i ^ α i) • c α) V :=
    ((tendstoUniformlyOn_monomial_of_norm_smul_le hc hr₀ hrw).mono
      (pi_mono fun _ _ ↦ ball_subset_closedBall)).continuousOn
      (Frequently.of_forall fun _ ↦ Continuous.continuousOn (by fun_prop))
  refine hcont.analyticAt_of_differentiableAt_update (hV_open.mem_nhds hzV) fun y hy i ↦ ?_
  have hslice : DifferentiableOn ℂ
      (fun x : ℂ ↦ ∑' α : ι → ℕ, (∏ j, Function.update y i x j ^ α j) • c α)
      (ball (0 : ℂ) (r i)) := by
    refine differentiableOn_tsum_of_summable_norm hmaj
      (fun α ↦ (differentiable_monomial_slice c α y i).differentiableOn) isOpen_ball
      (fun α x hx ↦ hbound α (Function.update y i x) fun j _ ↦ ?_)
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using ball_subset_closedBall hx
    · simpa only [Function.update_of_ne hji] using ball_subset_closedBall (hy j trivial)
  exact hslice.differentiableAt (isOpen_ball.mem_nhds (hy i trivial))

/-- **Abel's lemma (complex differentiability on the open polydisc).** If `‖w^α • c α‖ ≤ M` for all
`α : ι → ℕ`, then `z ↦ ∑' α, z^α • c α` is complex differentiable on `∏_i B(0, ‖w i‖)`. -/
theorem differentiableOn_monomial_tsum_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) :
    DifferentiableOn ℂ (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α)
      (univ.pi fun i ↦ ball 0 ‖w i‖) :=
  (analyticOnNhd_monomial_tsum_of_norm_smul_le hc).differentiableOn

/-- The monomial series sum `z ↦ ∑' α, z^α • c α` is complex-analytic on its open domain of
absolute convergence `monomialConvDomain c`. -/
theorem analyticOnNhd_tsum_monomialConvDomain (c : (ι → ℕ) → E) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α)
      (monomialConvDomain c) := by
  intro z hz
  rw [monomialConvDomain_eq_interior_monomialBoundedSet] at hz
  obtain ⟨w, ⟨M, hM⟩, hzw⟩ := exists_mem_monomialBoundedSet_of_mem_interior hz
  exact analyticOnNhd_monomial_tsum_of_norm_smul_le hM z fun i _ ↦
    mem_ball_zero_iff.mpr (hzw i)

/-- The monomial series sum `z ↦ ∑' α, z^α • c α` is complex differentiable on
`monomialConvDomain c`. -/
theorem differentiableOn_tsum_monomialConvDomain (c : (ι → ℕ) → E) :
    DifferentiableOn ℂ (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α)
      (monomialConvDomain c) :=
  (analyticOnNhd_tsum_monomialConvDomain c).differentiableOn

end AbelBanach

end Complex
