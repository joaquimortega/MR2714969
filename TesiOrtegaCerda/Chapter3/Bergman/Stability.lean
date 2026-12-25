/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter3.Bergman.Counting
public import TesiOrtegaCerda.Chapter3.Bergman.Local
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Constant of interpolation, separation and stability in `B^p_α` (M36)

Chapter 3, §6 of the thesis: an interpolating sequence has a constant of interpolation, it is
separated (Proposition 6.3), and it stays interpolating under small pseudohyperbolic perturbations
(Lemma 6.4).

## Implementation notes

### Part B

* SIMPLIFICATION. `exists_interpolatesWith` uses Baire's theorem on `ℓ^p(Γ)` instead of the open
  mapping theorem on `B^p_α`, so the completeness of `B^p_α` is not needed. The sets of the data
  solved by a function of norm at most `n` are closed by Montel and Fatou
  (`exists_subseq_tendsto`).
* SIMPLIFICATION. In Lemma 6.4 the series `∑ f_j` of the iteration of the thesis is not shown to
  converge: the compactness lemma is applied to its partial sums, which have bounded norm.
* CORRECTION. In Lemma 6.4 the estimate of `R_Γ f - R_{Γ'} f` in `ℓ^p` does not follow from
  Lemma 6.2, which is a bound at each point. It comes from the local estimate and the separation of
  `Γ` (disjoint pseudohyperbolic discs), and the constant depends on the separation.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Bergman

variable {p α : ℝ}

/-! ### The pseudohyperbolic distance -/

theorem rho_comm (z w : ℂ) : rho z w = rho w z := by
  unfold rho
  rw [norm_sub_rev, ← Complex.norm_conj (1 - conj z * w)]
  simp [mul_comm]

/-! ### Norms -/

/-- The norm of `ℓ^p`, with values in `ℝ≥0∞`. -/
noncomputable def lpNormE {ι : Type*} (p : ℝ) (u : ι → ℂ) : ℝ≥0∞ :=
  (∑' a, ‖u a‖ₑ ^ p) ^ (1 / p)

/-- The weight `(1 - |z|²)^{(α+2)/p}` of the normalized values. -/
theorem weightFactor_pos {z : ℂ} (hz : z ∈ disc) (p α : ℝ) :
    0 < (1 - ‖z‖ ^ 2) ^ ((α + 2) / p) := by
  refine Real.rpow_pos_of_pos ?_ _
  have := mem_ball_zero_iff.1 hz
  nlinarith [norm_nonneg z]

theorem enorm_normalized_rpow (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ disc) (c : ℂ → ℂ) :
    ‖normalized p α c z‖ₑ ^ p = ENNReal.ofReal (‖c z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α + 2)) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have hw := weightFactor_pos hz p α
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, normalized, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hw.le, mul_comm,
    Real.mul_rpow (norm_nonneg _) hw.le, ← Real.rpow_mul h1, div_mul_cancel₀ _ hp0.ne']

theorem seqNorm_eq_lpNormE (hp : 1 ≤ p) {Γ : Set ℂ} (hΓ : Γ ⊆ disc) (c : ℂ → ℂ) :
    seqNorm p α Γ c = lpNormE p (fun a : Γ ↦ normalized p α c a) := by
  unfold seqNorm lpNormE
  congr 1
  exact tsum_congr fun a ↦ (enorm_normalized_rpow hp (hΓ a.property) c).symm

/-- Any normalized values on a set of the disc are the ones of some function. -/
theorem exists_normalized_eq {Γ : Set ℂ} (hΓ : Γ ⊆ disc) (u : Γ → ℂ) :
    ∃ c : ℂ → ℂ, ∀ a : Γ, normalized p α c a = u a := by
  classical
  refine ⟨fun z ↦ if h : z ∈ Γ then u ⟨z, h⟩ / ((1 - ‖z‖ ^ 2) ^ ((α + 2) / p) : ℝ) else 0,
    fun a ↦ ?_⟩
  simp only [normalized, a.property, dite_eq_left, Subtype.coe_eta]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (weightFactor_pos (hΓ a.property) p α).ne')

theorem eq_of_normalized_eq {z : ℂ} (hz : z ∈ disc) {f g : ℂ → ℂ}
    (h : normalized p α f z = normalized p α g z) : f z = g z :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (weightFactor_pos hz p α).ne') h

/-! ### Compactness -/

/-- The pointwise bound of the normalized values by the norm. -/
theorem exists_enorm_normalized_le (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ f, DifferentiableOn ℂ f disc → ∀ z ∈ disc,
      ‖normalized p α f z‖ₑ ≤ C * bergmanNorm p α f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := exists_normalized_rpow_le hp (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C ^ (1 / p), fun f hf z hz ↦ ?_⟩
  have h : ‖normalized p α f z‖ₑ ^ p ≤ C * bergmanNorm p α f ^ p := by
    refine (hC f hf z hz).trans ?_
    rw [← lintegral_enorm_rpow_eq hp hf]
    gcongr
    exact Measure.restrict_le_self
  have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hp0.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hp0.le)] at h'

/-- A sequence bounded in `B^p_α` has a subsequence which converges at each point of the disc to a
function with the same bound (Montel and Fatou).

Adapted from `exists_subseq_tendsto_bergman` of MR2277823,
`DensitiesHarmonicMeasure/Bergman.lean` (same author, Apache-2.0). -/
theorem exists_subseq_tendsto (hp : 1 ≤ p) {B : ℝ≥0∞} (hB : B ≠ ∞) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) disc) (hn : ∀ n, bergmanNorm p α (f n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g disc ∧
      (∀ z ∈ disc, Tendsto (fun n ↦ f (φ n) z) atTop (𝓝 (g z))) ∧ bergmanNorm p α g ≤ B := by
  obtain ⟨C, hC⟩ := exists_enorm_normalized_le hp
  set D : ℝ := (C * B).toReal
  have hCB : (C : ℝ≥0∞) * B ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hB
  have hbdd : TauCeti.IsLocallyBoundedOn f disc := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ z hz ↦ absurd hz (notMem_empty z)⟩
    have hcont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ ((α + 2) / p)) K := by
      refine (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).rpow_const
        fun z hz ↦ Or.inl ?_
      have := mem_ball_zero_iff.1 (hK hz)
      exact (by nlinarith [norm_nonneg z] : 0 < 1 - ‖z‖ ^ 2).ne'
    obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne hcont
    have hm0 := weightFactor_pos (hK hz₀) p α
    refine ⟨D / (1 - ‖z₀‖ ^ 2) ^ ((α + 2) / p), fun n z hz ↦ (le_div_iff₀ hm0).2 ?_⟩
    have h1 : ‖normalized p α (f n) z‖ₑ ≤ C * B :=
      (hC _ (hf n) z (hK hz)).trans (by gcongr; exact hn n)
    have h2 := ENNReal.toReal_mono hCB h1
    rw [toReal_eNorm, normalized, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weightFactor_pos (hK hz) p α).le, mul_comm] at h2
    exact (mul_le_mul_of_nonneg_left (hmin hz) (norm_nonneg _)).trans h2
  obtain ⟨φ, g, hφ, hg, hlim⟩ := TauCeti.montel isOpen_ball hf hbdd
  have hpt : ∀ z ∈ disc, Tendsto (fun n ↦ f (φ n) z) atTop (𝓝 (g z)) := fun z hz ↦
    hlim.tendsto_at hz
  refine ⟨φ, g, hφ, hg, hpt, ?_⟩
  have hae : ∀ᵐ z ∂weight α, Tendsto (fun n ↦ f (φ n) z) atTop (𝓝 (g z)) := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hpt z hz
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun n ↦ aestronglyMeasurable_weight (hf (φ n)) α) g
    (aestronglyMeasurable_weight hg α) hae).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hn (φ n))

/-! ### The constant of interpolation -/

/-- A constant of interpolation can be enlarged. -/
theorem InterpolatesWith.mono {Γ : Set ℂ} {M M' : ℝ≥0} (h : InterpolatesWith p α Γ M)
    (hM : M ≤ M') : InterpolatesWith p α Γ M' := by
  intro c hc
  obtain ⟨f, hf, hfc, hfn⟩ := h c hc
  refine ⟨f, hf, hfc, hfn.trans ?_⟩
  gcongr

/-- The norm `lpNormE` of an element of `ℓ^p` is its norm. -/
private theorem lpNormE_coe_lp {ι : Type*} (hp : 1 ≤ p)
    (v : lp (fun _ : ι ↦ ℂ) (ENNReal.ofReal p)) :
    lpNormE p (fun a ↦ v a) = ENNReal.ofReal ‖v‖ := by
  have hp0 : 0 < p := by linarith
  have htr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hs : Summable fun a : ι ↦ ‖v a‖ ^ p := by
    have := (lp.memℓp v).summable (p := ENNReal.ofReal p) (htr.symm ▸ hp0)
    rwa [htr] at this
  have hs0 : 0 ≤ ∑' a : ι, ‖v a‖ ^ p := tsum_nonneg fun a ↦ by positivity
  rw [lp.norm_eq_tsum_rpow (htr.symm ▸ hp0), htr,
    ← ENNReal.ofReal_rpow_of_nonneg hs0 (one_div_nonneg.2 hp0.le),
    ENNReal.ofReal_tsum_of_nonneg (fun a ↦ by positivity) hs, lpNormE]
  congr 1
  exact tsum_congr fun a ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

/-- A family with finite `lpNormE` belongs to `ℓ^p`. -/
private theorem memℓp_of_lpNormE_lt_top {ι : Type*} (hp : 1 ≤ p) {u : ι → ℂ}
    (hu : lpNormE p u < ∞) : Memℓp u (ENNReal.ofReal p) := by
  have hp0 : 0 < p := by linarith
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  have hne : ∑' a, ‖u a‖ₑ ^ p ≠ ∞ := by
    intro htop
    rw [lpNormE, htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hu
    exact lt_irrefl _ hu
  refine (ENNReal.summable_toReal hne).congr fun a ↦ ?_
  rw [← ENNReal.toReal_rpow, toReal_eNorm]

/-- The data in `ℓ^p(Γ)` solved by a function of norm at most `n` form a closed set. -/
private theorem isClosed_setOf_solvable (hp : 1 ≤ p) {Γ : Set ℂ} (hΓ : Γ ⊆ disc)
    [Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ) :
    IsClosed {v : lp (fun _ : Γ ↦ ℂ) (ENNReal.ofReal p) | ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f disc ∧ bergmanNorm p α f ≤ n ∧
        ∀ a : Γ, normalized p α f a = v a} := by
  have heval : ∀ a : Γ, Continuous fun v : lp (fun _ : Γ ↦ ℂ) (ENNReal.ofReal p) ↦ v a :=
    fun a ↦
      (continuous_apply a).comp (lp.uniformContinuous_coe (p := ENNReal.ofReal p)).continuous
  refine isSeqClosed_iff_isClosed.1 fun u v hu huv ↦ ?_
  choose f hfd hfn hfu using hu
  obtain ⟨φ, g, hφ, hg, hpt, hgn⟩ :=
    exists_subseq_tendsto hp (ENNReal.natCast_ne_top n) hfd hfn
  refine ⟨g, hg, hgn, fun a ↦ ?_⟩
  have h1 : Tendsto (fun k ↦ normalized p α (f (φ k)) a) atTop (𝓝 (normalized p α g a)) :=
    (hpt a (hΓ a.property)).const_mul _
  have h2 : Tendsto (fun k ↦ u (φ k) a) atTop (𝓝 (v a)) :=
    ((heval a).tendsto v).comp (huv.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (hfu (φ k) a).symm)

/-- An interpolating sequence has a constant of interpolation (Baire's theorem). -/
theorem exists_interpolatesWith (hp : 1 ≤ p) {Γ : Set ℂ} (hΓ : Γ ⊆ disc)
    (h : IsInterpolating p α Γ) : ∃ M : ℝ≥0, InterpolatesWith p α Γ M := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  let Y := lp (fun _ : Γ ↦ ℂ) (ENNReal.ofReal p)
  have hY : ∀ v : Y, lpNormE p (fun a ↦ v a) = ENNReal.ofReal ‖v‖ := lpNormE_coe_lp hp
  let S : ℕ → Set Y := fun n ↦ {v | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧
    bergmanNorm p α f ≤ n ∧ ∀ a : Γ, normalized p α f a = v a}
  have hclosed : ∀ n, IsClosed (S n) := isClosed_setOf_solvable hp hΓ
  have hunion : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    obtain ⟨c, hc⟩ := exists_normalized_eq (p := p) (α := α) hΓ (fun a ↦ v a)
    have hfin : seqNorm p α Γ c < ∞ := by
      rw [seqNorm_eq_lpNormE hp hΓ, funext hc, hY]
      exact ENNReal.ofReal_lt_top
    obtain ⟨f, hf, hfv⟩ := h c hfin
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hf.2.ne
    refine mem_iUnion.2 ⟨n, f, hf.1, hn.le, fun a ↦ ?_⟩
    rw [← hc a]
    simp only [normalized, hfv a a.property]
  obtain ⟨n, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hunion
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u₀ hu₀
  refine ⟨(4 * n / r).toNNReal, fun c hc ↦ ?_⟩
  set u : Γ → ℂ := fun a ↦ normalized p α c a
  have hcu : seqNorm p α Γ c = lpNormE p u := seqNorm_eq_lpNormE hp hΓ c
  have hmem : Memℓp u (ENNReal.ofReal p) := memℓp_of_lpNormE_lt_top hp (hcu ▸ hc)
  let v : Y := ⟨u, hmem⟩
  have hcv : seqNorm p α Γ c = ENNReal.ofReal ‖v‖ := by rw [hcu, ← hY v]
  rcases eq_or_ne ‖v‖ 0 with hv0 | hv0
  · have hv : v = 0 := norm_eq_zero.1 hv0
    have hz : bergmanNorm p α (0 : ℂ → ℂ) = 0 := by simp [bergmanNorm]
    refine ⟨0, ⟨differentiableOn_const 0, by rw [hz]; exact ENNReal.zero_lt_top⟩, fun a ha ↦ ?_,
      by rw [hz]; exact zero_le⟩
    refine eq_of_normalized_eq (p := p) (α := α) (hΓ ha) ?_
    have : normalized p α c a = 0 := by
      change v ⟨a, ha⟩ = 0
      rw [hv]
      rfl
    rw [this]
    simp [normalized]
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) hv0.symm
  set t : ℝ := r / 2 / ‖v‖ with ht
  have ht0 : 0 < t := div_pos (half_pos hr) hvpos
  have hdn : ‖(t : ℂ) • v‖ = r / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hv0]
  have h1 : u₀ + (t : ℂ) • v ∈ S n := by
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hdn]
    exact half_lt_self hr
  obtain ⟨f₁, hf₁, hn₁, hu₁⟩ := h1
  obtain ⟨f₀, hf₀, hn₀, hu₀'⟩ := interior_subset hu₀
  set F : ℂ → ℂ := (t : ℂ)⁻¹ • (f₁ - f₀) with hF
  have hFd : DifferentiableOn ℂ F disc := (hf₁.sub hf₀).const_smul _
  have hFn : bergmanNorm p α F ≤ ENNReal.ofReal (4 * n / r) * seqNorm p α Γ c := by
    have hsub : bergmanNorm p α (f₁ - f₀) ≤ n + n :=
      (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 hp)).trans (add_le_add hn₁ hn₀)
    have hsm : bergmanNorm p α F = ‖(t : ℂ)⁻¹‖ₑ * bergmanNorm p α (f₁ - f₀) :=
      eLpNorm_const_smul _ _ _ _
    have he : ‖(t : ℂ)⁻¹‖ₑ = ENNReal.ofReal t⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h2n : (n : ℝ≥0∞) + n = ENNReal.ofReal (2 * n) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, two_mul]
    rw [hsm, he, hcv]
    refine (mul_le_mul_right hsub _).trans_eq ?_
    rw [h2n, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ht]
    field_simp
    ring
  refine ⟨F, ⟨hFd, hFn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc)⟩,
    fun a ha ↦ ?_, hFn⟩
  refine eq_of_normalized_eq (p := p) (α := α) (hΓ ha) ?_
  have h₁ := hu₁ ⟨a, ha⟩
  have h₀ := hu₀' ⟨a, ha⟩
  have hsum : (u₀ + (t : ℂ) • v) ⟨a, ha⟩ = u₀ ⟨a, ha⟩ + t * u ⟨a, ha⟩ := rfl
  rw [hsum] at h₁
  change normalized p α F a = u ⟨a, ha⟩
  have hlin : normalized p α F a =
      (t : ℂ)⁻¹ * (normalized p α f₁ a - normalized p α f₀ a) := by
    simp only [normalized, hF, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hlin, h₁, h₀, add_sub_cancel_left,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ht0.ne')]

/-! ### Separation -/

/-- **Proposition 6.3.** -/
theorem proposition6_3 (hp : 1 ≤ p) (hα : -1 < α) : ∃ K : ℝ, 0 < K ∧ ∀ Γ ⊆ disc, ∀ M : ℝ≥0,
    0 < M → InterpolatesWith p α Γ M → SeparatedBy (K / M) Γ := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨K₀, hK₀⟩ := lemma6_2 hp hα
  set K₁ : ℝ := max K₀ 1
  have hK₁0 : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / K₁, one_div_pos.2 hK₁0, fun Γ hΓ M hM h a ha b hb hab ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_normalized_eq (p := p) (α := α) hΓ
    (fun x : Γ ↦ if x = ⟨a, ha⟩ then 1 else 0)
  have hN : seqNorm p α Γ c = 1 := by
    rw [seqNorm_eq_lpNormE hp hΓ, funext hc, lpNormE, tsum_eq_single (⟨a, ha⟩ : Γ)]
    · simp
    · intro x hx
      simp [hx, hp0]
  obtain ⟨f, hf, hfc, hfn⟩ := h c (by rw [hN]; exact ENNReal.one_lt_top)
  rw [hN, mul_one] at hfn
  have hfa : normalized p α f a = 1 := by
    have := hc ⟨a, ha⟩
    rw [ite_eq_left rfl] at this
    rw [← this]
    simp only [normalized, hfc a ha]
  have hfb : normalized p α f b = 0 := by
    have := hc ⟨b, hb⟩
    rw [ite_eq_right fun h ↦ hab (congrArg Subtype.val h).symm] at this
    rw [← this]
    simp only [normalized, hfc b hb]
  have h1 := hK₀ f hf a (hΓ ha) b (hΓ hb)
  rw [hfa, hfb, sub_zero, norm_one] at h1
  have hρ : 0 ≤ rho a b := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 : (bergmanNorm p α f).toReal ≤ M := by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hfn
  have h3 : 1 ≤ K₁ * rho a b * M :=
    h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ) h2
      ENNReal.toReal_nonneg (mul_nonneg hK₁0.le hρ))
  have hM' : (0 : ℝ) < M := hM
  rw [div_div, div_le_iff₀ (mul_pos hK₁0 hM')]
  linarith

/-! ### Stability -/

/-- The perturbation estimate: the normalized values at the points of a separated sequence and at
nearby points differ by little in `ℓ^p`. -/
theorem exists_lpNormE_sub_le (hp : 1 ≤ p) (hα : -1 < α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ Γ ⊆ disc, SeparatedBy δ Γ → ∀ (e : ℂ → ℂ) (h : ℝ), 0 ≤ h → h ≤ δ / 4 →
      (∀ a ∈ Γ, e a ∈ disc ∧ rho a (e a) ≤ h) → ∀ f, DifferentiableOn ℂ f disc →
        lpNormE p (fun a : Γ ↦ normalized p α f a - normalized p α f (e a)) ≤
          ENNReal.ofReal (K * h) * bergmanNorm p α f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := exists_normalized_sub_rpow_le hp hα (r := δ / 2) (by linarith) (by linarith)
  set K : ℝ := (C : ℝ) ^ (1 / p) + 1 with hK
  refine ⟨K, by positivity, fun Γ hΓ hsep e h _ hh he f hf ↦ ?_⟩
  set D : Γ → Set ℂ := fun a ↦ {w ∈ disc | rho a w < δ / 2}
  have hDm : ∀ a, MeasurableSet (D a) := by
    intro a
    have : Measurable fun w : ℂ ↦ rho a w := by
      unfold rho
      fun_prop
    exact measurableSet_ball.inter (measurableSet_lt this measurable_const)
  have hDd : Pairwise (Function.onFun Disjoint D) := by
    intro a b hab
    refine Set.disjoint_left.2 fun w hwa hwb ↦ ?_
    have h1 := rho_le_add (hΓ a.property) (hΓ b.property) hwa.1
    rw [rho_comm w] at h1
    have h2 := hsep a a.property b b.property fun h ↦ hab (Subtype.ext h)
    linarith [hwa.2, hwb.2]
  have hsum : ∑' a : Γ, ∫⁻ w in D a, ‖f w‖ₑ ^ p ∂weight α ≤ bergmanNorm p α f ^ p := by
    rw [← lintegral_enorm_rpow_eq hp hf, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← lintegral_biUnion_finset (hDd.set_pairwise _) fun a _ ↦ hDm a]
    exact setLIntegral_le_lintegral _ _
  have hterm : ∀ a : Γ, ‖normalized p α f a - normalized p α f (e a)‖ₑ ^ p ≤
      C * ENNReal.ofReal h ^ p * ∫⁻ w in D a, ‖f w‖ₑ ^ p ∂weight α := by
    intro a
    have h1 := he a a.property
    refine (hC f hf a (hΓ a.property) (e a) h1.1 (by linarith [h1.2])).trans ?_
    gcongr
    exact h1.2
  have htot : ∑' a : Γ, ‖normalized p α f a - normalized p α f (e a)‖ₑ ^ p ≤
      C * (ENNReal.ofReal h * bergmanNorm p α f) ^ p := by
    refine (_root_.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc]
    gcongr
  have h' := ENNReal.rpow_le_rpow htot (one_div_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul _ p,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hp0.le), ← mul_assoc] at h'
  refine h'.trans (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow]
  exact ENNReal.ofReal_le_ofReal (by rw [hK]; linarith)

/-- Moving the points of a separated set by at most `h` loses at most `2h` of separation. -/
theorem SeparatedBy.sub_le_rho_map {δ h : ℝ} {Γ : Set ℂ} (hsep : SeparatedBy δ Γ)
    (hΓ : Γ ⊆ disc) {e : ℂ → ℂ} (he : ∀ a ∈ Γ, e a ∈ disc ∧ rho a (e a) ≤ h) {a b : ℂ}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) : δ - 2 * h ≤ rho (e a) (e b) := by
  have h1 := rho_le_add (hΓ ha) (hΓ hb) (he a ha).1
  have h2 := rho_le_add (he a ha).1 (hΓ hb) (he b hb).1
  rw [rho_comm (e b) b] at h2
  linarith [hsep a ha b hb hab, (he a ha).2, (he b hb).2]

/-- Moving the points of a separated set by less than half the separation is injective. -/
theorem SeparatedBy.injOn_map {δ h : ℝ} {Γ : Set ℂ} (hsep : SeparatedBy δ Γ)
    (hΓ : Γ ⊆ disc) {e : ℂ → ℂ} (he : ∀ a ∈ Γ, e a ∈ disc ∧ rho a (e a) ≤ h)
    (hh : 2 * h < δ) : InjOn e Γ := by
  intro a ha b hb hab
  by_contra hne
  have h1 := hsep.sub_le_rho_map hΓ he ha hb hne
  have h2 : rho (e b) (e b) = 0 := by simp [rho]
  rw [hab, h2] at h1
  linarith

/-- The norm of `ℓ^p` bounds each value. -/
private theorem enorm_le_lpNormE {ι : Type*} (hp : 1 ≤ p) (u : ι → ℂ) (a : ι) :
    ‖u a‖ₑ ≤ lpNormE p u := by
  have hp0 : 0 < p := by linarith
  have h := ENNReal.rpow_le_rpow (_root_.le_tsum (fun x ↦ ‖u x‖ₑ ^ p) a)
    (one_div_nonneg.2 hp0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h

/-- A constant of interpolation solves the data given by normalized values in `ℓ^p`. -/
private theorem InterpolatesWith.exists_normalized_solution (hp : 1 ≤ p) {Γ : Set ℂ}
    (hΓ : Γ ⊆ disc) {M : ℝ≥0} (hM : InterpolatesWith p α Γ M) {u : Γ → ℂ}
    (hu : lpNormE p u < ∞) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧
      (∀ a : Γ, normalized p α f a = u a) ∧ bergmanNorm p α f ≤ M * lpNormE p u := by
  obtain ⟨d, hd⟩ := exists_normalized_eq (p := p) (α := α) hΓ u
  have hdn : seqNorm p α Γ d = lpNormE p u := by
    rw [seqNorm_eq_lpNormE hp hΓ, funext hd]
  obtain ⟨f, hf, hfd, hfn⟩ := hM d (hdn ▸ hu)
  refine ⟨f, hf.1, fun a ↦ ?_, hdn ▸ hfn⟩
  rw [← hd a]
  simp only [normalized, hfd a a.property]

/-- A sequence bounded by a convergent geometric progression tends to zero. -/
private theorem tendsto_zero_of_enorm_le_geometric {x : ℕ → ℂ} {q N : ℝ≥0∞} (hq : q < 1)
    (hN : N ≠ ∞) (h : ∀ n, ‖x n‖ₑ ≤ q ^ n * N) : Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  have h5 : Tendsto (fun n ↦ q ^ n * N) atTop (𝓝 (0 * N)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hN)
  rw [zero_mul] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le) h

/-- The sum of the geometric series of the iteration, as a constant of interpolation. -/
private theorem mul_inv_one_sub_ofReal (M : ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (N : ℝ≥0∞) : M * N * (1 - ENNReal.ofReal t)⁻¹ = (Real.toNNReal (M / (1 - t)) : ℝ≥0∞) * N := by
  have h1 : 0 < 1 - t := by linarith
  change _ = ENNReal.ofReal (M / (1 - t)) * N
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ht0, div_eq_mul_inv,
    ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_inv_of_pos h1,
    ENNReal.ofReal_coe_nnreal]
  ring

/-- Auxiliary form of `lemma6_4`, for `δ ≤ 1` and `h ≤ δ / 4`. -/
private theorem lemma6_4_aux (hp : 1 ≤ p) (hα : -1 < α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
    ∀ Γ ⊆ disc, SeparatedBy δ Γ → ∀ M : ℝ≥0, InterpolatesWith p α Γ M → ∀ (e : ℂ → ℂ) (h : ℝ),
      0 ≤ h → h ≤ δ / 4 → M * K * h < 1 → (∀ a ∈ Γ, e a ∈ disc ∧ rho a (e a) ≤ h) →
        InterpolatesWith p α (e '' Γ) (Real.toNNReal (M / (1 - M * K * h))) := by
  obtain ⟨K, hK0, hK⟩ := exists_lpNormE_sub_le hp hα hδ hδ1
  refine ⟨K, hK0, fun Γ hΓ hsep M hM e h h0 hh hq he c hc ↦ ?_⟩
  have hinj : InjOn e Γ := hsep.injOn_map hΓ he (by linarith)
  have hΓ' : e '' Γ ⊆ disc := image_subset_iff.2 fun a ha ↦ (he a ha).1
  set β : Γ → ℂ := fun a ↦ normalized p α c (e a)
  set N : ℝ≥0∞ := seqNorm p α (e '' Γ) c with hN
  have hNβ : N = lpNormE p β := by
    rw [hN, seqNorm_eq_lpNormE hp hΓ', lpNormE, lpNormE,
      tsum_image (fun z ↦ ‖normalized p α c z‖ₑ ^ p) hinj]
  have hsolve : ∀ u : Γ → ℂ, ∃ f : ℂ → ℂ, lpNormE p u < ∞ → DifferentiableOn ℂ f disc ∧
      (∀ a : Γ, normalized p α f a = u a) ∧ bergmanNorm p α f ≤ M * lpNormE p u := by
    intro u
    by_cases hu : lpNormE p u < ∞
    swap
    · exact ⟨0, fun h ↦ absurd h hu⟩
    obtain ⟨f, hf⟩ := hM.exists_normalized_solution hp hΓ hu
    exact ⟨f, fun _ ↦ hf⟩
  choose F hF using hsolve
  let u : ℕ → Γ → ℂ := fun n ↦ Nat.rec β
    (fun _ v a ↦ normalized p α (F v) a - normalized p α (F v) (e a)) n
  have hu0 : u 0 = β := rfl
  have hus : ∀ n a, u (n + 1) a =
      normalized p α (F (u n)) a - normalized p α (F (u n)) (e a) := fun _ _ ↦ rfl
  set q : ℝ≥0∞ := M * ENNReal.ofReal (K * h) with hq'
  have hMK : (0 : ℝ) ≤ M * K * h := by positivity
  have hqr : q = ENNReal.ofReal (M * K * h) := by
    rw [hq', mul_assoc (M : ℝ), ENNReal.ofReal_mul (NNReal.coe_nonneg M),
      ENNReal.ofReal_coe_nnreal]
  have hq1 : q < 1 := by
    rw [hqr]
    exact ENNReal.ofReal_lt_one.2 hq
  have hdec : ∀ n, lpNormE p (u n) ≤ q ^ n * N := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul, hu0, hNβ]
    | succ n ih =>
      have hfin : lpNormE p (u n) < ∞ :=
        ih.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (hq1.trans ENNReal.one_lt_top)) hc)
      obtain ⟨hd, -, hn⟩ := hF (u n) hfin
      rw [funext (hus n)]
      refine (hK Γ hΓ hsep e h h0 hh he _ hd).trans ?_
      refine (mul_le_mul_right (hn.trans (mul_le_mul_right ih _)) _).trans_eq ?_
      rw [pow_succ, hq']
      ring
  have hfin : ∀ n, lpNormE p (u n) < ∞ := fun n ↦
    (hdec n).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (hq1.trans ENNReal.one_lt_top)) hc)
  have hFu := fun n ↦ hF (u n) (hfin n)
  set G : ℕ → ℂ → ℂ := fun n ↦ ∑ j ∈ Finset.range n, F (u j) with hG
  have hGd : ∀ n, DifferentiableOn ℂ (G n) disc := fun n ↦
    DifferentiableOn.sum fun j _ ↦ (hFu j).1
  have hGv : ∀ n (a : Γ), normalized p α (G n) (e a) = β a - u n a := by
    intro n a
    have hsumv : normalized p α (G n) (e a) =
        ∑ j ∈ Finset.range n, normalized p α (F (u j)) (e a) := by
      simp only [normalized, hG, Finset.sum_apply, Finset.mul_sum]
    have hstep : ∀ j, normalized p α (F (u j)) (e a) = u j a - u (j + 1) a := by
      intro j
      rw [hus j a, (hFu j).2.1 a]
      ring
    rw [hsumv, Finset.sum_congr rfl fun j _ ↦ hstep j,
      Finset.sum_range_sub' (fun j ↦ u j a), hu0]
  set B : ℝ≥0∞ := M * N * (1 - q)⁻¹ with hB
  have hBt : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hc.ne)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne')
  have hGn : ∀ n, bergmanNorm p α (G n) ≤ B := by
    intro n
    refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hp)).trans ?_
    have h1 : ∀ j ∈ Finset.range n, bergmanNorm p α (F (u j)) ≤ M * N * q ^ j := by
      intro j _
      refine ((hFu j).2.2.trans (mul_le_mul_right (hdec j) _)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, hB, ← ENNReal.tsum_geometric]
    exact mul_le_mul_right (_root_.sum_le_tsum _) _
  obtain ⟨φ, g, hφ, hg, hpt, hgn⟩ := exists_subseq_tendsto hp hBt hGd hGn
  have hBC : B = (Real.toNNReal (M / (1 - M * K * h)) : ℝ≥0∞) * N := by
    rw [hB, hqr]
    exact mul_inv_one_sub_ofReal M hMK hq N
  refine ⟨g, ⟨hg, hgn.trans_lt hBt.lt_top⟩, ?_, hBC ▸ hgn⟩
  rintro _ ⟨a, ha, rfl⟩
  refine eq_of_normalized_eq (p := p) (α := α) (he a ha).1 ?_
  have h1 : Tendsto (fun k ↦ normalized p α (G (φ k)) (e a)) atTop
      (𝓝 (normalized p α g (e a))) := (hpt _ (he a ha).1).const_mul _
  have h2 : Tendsto (fun n ↦ u n ⟨a, ha⟩) atTop (𝓝 0) :=
    tendsto_zero_of_enorm_le_geometric hq1 hc.ne fun n ↦
      (enorm_le_lpNormE hp (u n) ⟨a, ha⟩).trans (hdec n)
  have h6 : Tendsto (fun k ↦ normalized p α (G (φ k)) (e a)) atTop (𝓝 (β ⟨a, ha⟩ - 0)) :=
    (tendsto_const_nhds.sub (h2.comp hφ.tendsto_atTop)).congr fun k ↦ (hGv (φ k) ⟨a, ha⟩).symm
  rw [sub_zero] at h6
  exact tendsto_nhds_unique h1 h6

/-- `M ≥ c > 0` for a nonempty interpolating set. -/
theorem exists_pos_le (hp : 1 ≤ p) : ∃ c : ℝ, 0 < c ∧ ∀ Γ ⊆ disc, Γ.Nonempty →
    ∀ M : ℝ≥0, InterpolatesWith p α Γ M → c ≤ M := by
  classical
  obtain ⟨C, hC⟩ := exists_normalized_rpow_le hp (r := 1 / 2) (by norm_num) (by norm_num)
  have hp0 : 0 < p := by linarith
  refine ⟨((C + 1 : ℝ≥0) ^ (1 / p) : ℝ≥0)⁻¹, by positivity, fun Γ hΓ ⟨a, ha⟩ M hM ↦ ?_⟩
  have hA : 0 < 1 - ‖a‖ ^ 2 := by
    have := mem_ball_zero_iff.1 (hΓ ha)
    nlinarith [norm_nonneg a]
  set s := (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hA _
  let c : ℂ → ℂ := fun z ↦ if z = a then ((s⁻¹ : ℝ) : ℂ) else 0
  have hsum : seqNorm p α Γ c = 1 := by
    rw [seqNorm, tsum_eq_single ⟨a, ha⟩]
    · have : ‖c a‖ ^ p * (1 - ‖a‖ ^ 2) ^ (α + 2) = 1 := by
        simp only [c, ite_true, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hs0).le]
        rw [Real.inv_rpow hs0.le, hs, ← Real.rpow_mul hA.le, div_mul_cancel₀ _ hp0.ne',
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hA _).ne']
      simp only [this]; simp
    · rintro ⟨b, hb⟩ hne
      have : b ≠ a := fun h ↦ hne (Subtype.ext h)
      simp [c, this, Real.zero_rpow hp0.ne']
  obtain ⟨f, hf, hfa, hfn⟩ := hM c (by simp [hsum])
  rw [hsum, mul_one] at hfn
  have h1 := hC f hf.1 a (hΓ ha)
  have h2 : ‖normalized p α f a‖ₑ = 1 := by
    have : normalized p α f a = 1 := by
      rw [normalized, hfa a ha]
      simp only [c, ite_true, ← hs]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one]
    simp [this]
  rw [h2, ENNReal.one_rpow] at h1
  have h3 : ∫⁻ w in {w ∈ disc | rho a w < 1 / 2}, ‖f w‖ₑ ^ p ∂weight α ≤ (M : ℝ≥0∞) ^ p := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have h4 := ENNReal.rpow_le_rpow hfn hp0.le
    rwa [← lintegral_enorm_rpow_eq hp hf.1] at h4
  have h5 : (1 : ℝ≥0∞) ≤ ((C + 1) * M ^ p : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0.le]
    exact (h1.trans (mul_le_mul_right h3 _)).trans (mul_le_mul_left (by simp) _)
  have h6 : (1 : ℝ≥0) ≤ (C + 1) ^ (1 / p) * M := by
    have := NNReal.rpow_le_rpow (ENNReal.coe_le_coe.1 h5) (one_div_nonneg.2 hp0.le)
    rwa [NNReal.one_rpow, NNReal.mul_rpow, ← NNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      NNReal.rpow_one] at this
  have h7 : (0 : ℝ≥0) < (C + 1) ^ (1 / p) := by positivity
  have h8 := (inv_le_iff_one_le_mul₀' h7).2 h6
  exact_mod_cast h8

/-- **Lemma 6.4**, corrected: the constant `K` depends on the separation of `Γ`. -/
theorem lemma6_4 (hp : 1 ≤ p) (hα : -1 < α) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ Γ ⊆ disc, SeparatedBy δ Γ → ∀ M : ℝ≥0, InterpolatesWith p α Γ M → ∀ (e : ℂ → ℂ) (h : ℝ),
      0 ≤ h → M * K * h < 1 → (∀ a ∈ Γ, e a ∈ disc ∧ rho a (e a) ≤ h) →
        InterpolatesWith p α (e '' Γ) (Real.toNNReal (M / (1 - M * K * h))) := by
  obtain ⟨c, hc, hcM⟩ := exists_pos_le hp
  set d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  obtain ⟨K, hK, hKK⟩ := lemma6_4_aux hp hα hd (min_le_right δ 1)
  refine ⟨max K (4 / (c * d)), by positivity, fun Γ hΓ hs M hM e h h0 hh he ↦ ?_⟩
  rcases Γ.eq_empty_or_nonempty with rfl | hne
  · intro b _
    refine ⟨0, ⟨differentiableOn_const _, by simp [bergmanNorm]⟩, by simp, by simp [bergmanNorm]⟩
  have hcm := hcM Γ hΓ hne M hM
  have h1 : (M : ℝ) * K * h ≤ M * max K (4 / (c * d)) * h := by gcongr; exact le_max_left _ _
  have h2 : c * (4 / (c * d)) * h ≤ M * max K (4 / (c * d)) * h := by
    gcongr; exact le_max_right _ _
  have h3 : h ≤ d / 4 := by
    have : c * (4 / (c * d)) * h = h * 4 / d := by field_simp
    rw [this] at h2
    have := (div_lt_one hd).1 (h2.trans_lt hh)
    linarith
  have h4 := hKK Γ hΓ (hs.mono (min_le_left _ _)) M hM e h h0 h3 (h1.trans_lt hh) he
  intro b hb
  obtain ⟨f, hf, hfb, hfn⟩ := h4 b hb
  refine ⟨f, hf, hfb, hfn.trans (mul_le_mul_left ?_ _)⟩
  refine ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_)
  have : 0 < 1 - M * max K (4 / (c * d)) * h := by linarith
  gcongr

end Tesi.Bergman
