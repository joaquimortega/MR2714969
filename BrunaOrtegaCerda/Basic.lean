/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Defs

/-!
# Sanity lemmas for the statement-level definitions (M00)

See `blueprint/M00_Defs.md`.

* `bdist`: `closedBall x r ⊆ Ω` for `r < bdist Ω x`; explicit values on balls and on the disc.
  (Lipschitz continuity, positivity, comparability of `δ`: M05, `Domain/Distance.lean`.)
* `IsC2Domain`: balls (hence the disc) are `C²` domains.  (`IsC2Domain.isOpen`, `.isBounded`,
  `.ne_univ`: M05, `Domain/Balls.lean`.)
* `IsRadonOn`: `μ`-a.e. point lies in `Ω`, `σ`-finiteness on open sets, closed balls inside `Ω`
  have finite measure, restriction, sums.  `sigmaFinite_restrict`: a measure finite on the compact
  subsets of an open `Ω` (the hypothesis of the main statements, README §2.4) has `μ|_Ω`
  `σ`-finite.
* `ennreal_rpow_le_rpow_of_nonpos`: `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0`;
  `Harmonic.lintegral_Ioo_rpow`, `Harmonic.lintegral_Ioi_rpow`: `∫ t^s` over `(0, b)` and `(d, ∞)`
  (M03's statements, here so that module files can use them);
  `lintegral_rpow_le_measure_mul`: `(∫_S f)^p ≤ ν(S)^{p−1} ∫_S f^p`, `p ≥ 1` (M07's statement).
* Monotonicity in `λ` of `localMaximal` and `localPotential`, pointwise and integrated (shared by
  M06, M09, M13; moved from `Section32.lean`).
* Lower semicontinuity (hence measurability, for an arbitrary measure `μ`) of `rieszPotential`,
  `fracMaximal`, `localMaximal`, `localPotential`, via a Fatou-type lemma
  `lowerSemicontinuous_lintegral`.

## Implementation notes

* `IsRadonOn.sigmaFinite` and `sigmaFinite_restrict` both go through the new helper
  `sigmaFinite_of_null_compl` (a measure with `ν Ωᶜ = 0`, finite on compact subsets of the open
  `Ω`, is `σ`-finite), with the exhaustion of the blueprint.  The unused instance
  `[OpensMeasurableSpace E]` of `IsRadonOn.sigmaFinite` was dropped (approved change,
  NOTEBOOK I-04).
* New helpers `lowerSemicontinuous_measure_ball_mul` (`x ↦ μ(B(x, r)) * c`, `c ≠ ∞`) and
  `exists_lt_measure_ball_mul` (left-continuity step of `lowerSemicontinuous_localMaximal`).
* `lowerSemicontinuous_localPotential` is proved directly (no indicator-of-open-set lemma).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

/-! ## Powers in `ℝ≥0∞` -/

/-- `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0` (Mathlib has it only on `ℝ` and `ℝ≥0`).
Shared by M03, M06, M07, M10, M11 (this file is a `module`, so both plain and module files can
import it). -/
theorem ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg y (-z), ENNReal.rpow_neg x (-z)]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz))

namespace Harmonic

/-! The one-dimensional power integrals of M03 (namespace `BrOC.Harmonic`), here so that the
module files of M01 can use them too. -/

/-- `∫_0^b t^s dt = b^{s+1}/(s+1)` for `s > -1`, as a lower integral. -/
theorem lintegral_Ioo_rpow {b s : ℝ} (hb : 0 ≤ b) (hs : -1 < s) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (b ^ (s + 1) / (s + 1)) := by
  rcases hb.eq_or_lt with rfl | hb'
  · have hs1 : 0 < s + 1 := by linarith
    simp [Real.zero_rpow hs1.ne']
  · have hint : IntegrableOn (fun t : ℝ ↦ t ^ s) (Ioo 0 b) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hb').2 hs
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun t : ℝ ↦ t ^ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le s
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le hb'.le, integral_rpow (Or.inl hs),
      Real.zero_rpow (by linarith)]
    simp

/-- `∫_d^∞ t^s dt = d^{s+1}/(-(s+1))` for `d > 0` and `s < -1`, as a lower integral. -/
theorem lintegral_Ioi_rpow {d s : ℝ} (hd : 0 < d) (hs : s < -1) :
    ∫⁻ t in Ioi d, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (d ^ (s + 1) / -(s + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ s) (Ioi d) := integrableOn_Ioi_rpow_of_lt hs hd
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi d)] fun t : ℝ ↦ t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hd.trans ht).le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hs hd,
    neg_div, div_neg]

end Harmonic

/-- **Power-mean inequality** (Hölder with the constant function): for `p ≥ 1`,
`(∫_S f dν)^p ≤ ν(S)^{p−1} ∫_S f^p dν` (M07's statement; shared by M07, M09, M13–M15). -/
theorem lintegral_rpow_le_measure_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (S : Set α) {f : α → ℝ≥0∞} (hf : AEMeasurable f (ν.restrict S)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x in S, f x ∂ν) ^ p ≤ ν S ^ (p - 1) * ∫⁻ x in S, f x ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := ν.restrict S) (f := fun x => f x ^ p)
    (g := fun _ => (1 : ℝ≥0∞)) (hf.pow_const p) aemeasurable_const (p := 1/p) (q := 1 - 1/p)
    (by positivity) (by rw [sub_nonneg, div_le_one hp0]; exact hp) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  have e : ∀ x, (f x ^ p) ^ (1 / p) = f x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  simp only [e] at h
  have h2 := ENNReal.rpow_le_rpow h hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm] at h2
  have : (1 - 1 / p) * p = p - 1 := by field_simp
  rwa [this] at h2

section RadonOn

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A positive Borel measure on `Ω`: it does not charge the complement of `Ω` and it is finite on
the compact subsets of `Ω`.  (Not used in the main statements, which only assume local finiteness;
see `blueprint/README.md` §2.4.) -/
structure IsRadonOn (Ω : Set E) (μ : Measure E) : Prop where
  measure_compl : μ Ωᶜ = 0
  lt_top_of_isCompact : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞

end RadonOn

/-! ## The boundary distance `bdist` -/

section bdist

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {x : E} {r : ℝ}

/-- A closed ball of radius `r < δ(x)` around `x` lies in `Ω` (no hypothesis on `Ω`).
(The general facts on `bdist` — Lipschitz, positivity, comparability — are in M05,
`Domain/Distance.lean`.) -/
theorem closedBall_subset_of_lt_bdist (h : r < bdist Ω x) : closedBall x r ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have h1 : bdist Ω x ≤ dist x y := Metric.infDist_le_dist_of_mem hyΩ
  have h2 : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.1 hy
  linarith

end bdist

section bdistBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- The boundary distance in a ball: `δ(x) = r − |x − c|`. -/
theorem bdist_ball (c : E) {r : ℝ} {x : E} (hx : x ∈ ball c r) :
    bdist (ball c r) x = r - dist x c := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
  have hne : (ball c r)ᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E r
    exact ⟨c + v, by simp [mem_ball, dist_eq_norm, not_lt, hv.le]⟩
  apply le_antisymm
  · obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 ∧ x - c = dist x c • e := by
      by_cases hxc : x = c
      · obtain ⟨e, he⟩ := NormedSpace.sphere_nonempty (E := E) (x := (0 : E)) (r := 1) |>.2
          zero_le_one
        refine ⟨e, by simpa using he, by simp [hxc]⟩
      · refine ⟨‖x - c‖⁻¹ • (x - c), ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc))]
        · rw [smul_smul, dist_eq_norm, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc)),
            one_smul]
    obtain ⟨he1, he2⟩ := he
    have hy : c + r • e ∉ ball c r := by
      simp [mem_ball, dist_eq_norm, norm_smul, he1, abs_of_pos hr]
    refine (Metric.infDist_le_dist_of_mem hy).trans (le_of_eq ?_)
    have : x - (c + r • e) = (dist x c - r) • e := by
      rw [sub_smul, ← he2]; abel
    rw [dist_eq_norm, this, norm_smul, he1, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [mem_ball.1 hx])]
    ring
  · rw [bdist]
    refine (Metric.le_infDist hne).2 fun y hy => ?_
    have h1 : r ≤ dist y c := by simpa [mem_ball, not_lt] using hy
    have := dist_triangle y x c
    rw [dist_comm x y]
    linarith [dist_comm x y, dist_triangle_left y c x, dist_comm y x]

/-- The boundary distance in the unit ball: `δ(x) = 1 − ‖x‖`. -/
theorem bdist_ball_zero_one {x : E} (hx : x ∈ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) x = 1 - ‖x‖ := by
  simpa using bdist_ball (0 : E) hx

end bdistBall

/-- The boundary distance in the unit disc: `δ(z) = 1 − |z|`. -/
theorem bdist_disc {z : ℂ} (hz : z ∈ disc) : bdist disc z = 1 - ‖z‖ := by
  simpa using bdist_ball_zero_one (E := ℂ) hz

/-! ## `C²` domains -/

section C2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A ball is a `C²` domain, with defining function `ρ(x) = ‖x − c‖² − r²` (for `r ≤ 0` the ball
is empty, a `C²` domain with `ρ ≡ 1`). -/
theorem isC2Domain_ball (c : E) (r : ℝ) : IsC2Domain (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr]
    refine ⟨Bornology.isBounded_empty, fun _ => 1, contDiff_const, by ext x; simp, ?_⟩
    intro x hx
    simp at hx
  · have hρ : ∀ x : E, HasFDerivAt (fun x : E => ‖x - c‖ ^ 2 - r ^ 2)
        (2 • (innerSL ℝ (x - c))) x := fun x => by
      have := ((hasFDerivAt_id x).sub_const c).norm_sq.sub_const (r ^ 2)
      simpa using this
    refine ⟨Metric.isBounded_ball, fun x => ‖x - c‖ ^ 2 - r ^ 2, ?_, ?_, ?_⟩
    · exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
    · ext x
      simp only [mem_ball, dist_eq_norm, mem_ofPred_eq, sub_neg]
      exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
    · intro x hx h0
      have h1 := (hρ x).fderiv
      rw [h0] at h1
      have h2 := congrArg (fun L : E →L[ℝ] ℝ => L (x - c)) h1
      simp only [zero_apply, smul_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, nsmul_eq_mul] at h2
      have : x = c := sub_eq_zero.1 (norm_eq_zero.1
        (pow_eq_zero_iff two_ne_zero |>.1 (by push_cast at h2; linarith)))
      subst this
      simp at hx
      nlinarith

end C2

/-- The unit disc is a `C²` domain. -/
theorem isC2Domain_disc : IsC2Domain disc := by
  exact isC2Domain_ball 0 1

/-! ## Radon measures on `Ω` -/

section Radon

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω Ω' : Set E} {μ ν : Measure E}

theorem IsRadonOn.ae_mem (h : IsRadonOn Ω μ) : ∀ᵐ x ∂μ, x ∈ Ω := by
  rw [ae_iff]
  exact h.measure_compl

theorem isRadonOn_zero (Ω : Set E) : IsRadonOn Ω (0 : Measure E) := by
  exact ⟨by simp, fun K _ _ => by simp⟩

theorem IsRadonOn.add (hμ : IsRadonOn Ω μ) (hν : IsRadonOn Ω ν) : IsRadonOn Ω (μ + ν) := by
  refine ⟨by simp [hμ.measure_compl, hν.measure_compl], fun K hK hKΩ => ?_⟩
  rw [add_apply]
  exact ENNReal.add_lt_top.2 ⟨hμ.lt_top_of_isCompact K hK hKΩ, hν.lt_top_of_isCompact K hK hKΩ⟩

theorem IsRadonOn.smul (hμ : IsRadonOn Ω μ) (c : ℝ≥0) : IsRadonOn Ω ((c : ℝ≥0∞) • μ) := by
  refine ⟨by simp [hμ.measure_compl], fun K hK hKΩ => ?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hμ.lt_top_of_isCompact K hK hKΩ)

/-- Restriction of a Radon measure on `Ω` to a measurable subset `Ω' ⊆ Ω`. -/
theorem IsRadonOn.restrict (h : IsRadonOn Ω μ) (hΩ' : MeasurableSet Ω') (hsub : Ω' ⊆ Ω) :
    IsRadonOn Ω' (μ.restrict Ω') := by
  refine ⟨by rw [Measure.restrict_apply hΩ'.compl]; simp, fun K hK hKΩ => ?_⟩
  exact (Measure.restrict_apply_le _ _).trans_lt (h.lt_top_of_isCompact K hK (hKΩ.trans hsub))

theorem IsRadonOn.measure_closedBall_lt_top [ProperSpace E] (h : IsRadonOn Ω μ) {x : E} {r : ℝ}
    (hx : closedBall x r ⊆ Ω) : μ (closedBall x r) < ∞ := by
  exact h.lt_top_of_isCompact _ (isCompact_closedBall x r) hx

/-- A measure that does not charge the complement of an open set `Ω` of a proper space and is
finite on the compact subsets of `Ω` is `σ`-finite. -/
theorem sigmaFinite_of_null_compl [ProperSpace E] (hΩ : IsOpen Ω) {ν : Measure E}
    (h0 : ν Ωᶜ = 0) (hK : ∀ K : Set E, IsCompact K → K ⊆ Ω → ν K < ∞) : SigmaFinite ν := by
  by_cases hc : Ωᶜ = ∅
  · have hΩu : Ω = univ := by simpa using hc
    refine Measure.sigmaFinite_of_countable (S := range fun k : ℕ => closedBall (0 : E) k)
      (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact hK _ (isCompact_closedBall _ _) (hΩu ▸ subset_univ _)
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
      exact mem_sUnion.2 ⟨_, ⟨k, rfl⟩, mem_closedBall.2 hk.le⟩
  · have hne : Ωᶜ.Nonempty := ne_empty_iff_nonempty.1 hc
    let K : ℕ → Set E := fun k => closedBall (0 : E) k ∩ {x | ((k : ℝ) + 1)⁻¹ ≤ infDist x Ωᶜ}
    have hKc : ∀ k, IsCompact (K k) := fun k =>
      (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (continuous_infDist_pt _))
    have hKΩ : ∀ k, K k ⊆ Ω := by
      intro k x hx
      by_contra hxΩ
      have h1 : ((k : ℝ) + 1)⁻¹ ≤ infDist x Ωᶜ := hx.2
      have h2 : infDist x Ωᶜ = 0 := infDist_zero_of_mem (show x ∈ Ωᶜ from hxΩ)
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    refine Measure.sigmaFinite_of_countable (S := insert Ωᶜ (range K))
      ((countable_range _).insert _) ?_ ?_
    · rintro s (rfl | ⟨k, rfl⟩)
      · rw [h0]; exact ENNReal.zero_lt_top
      · exact hK _ (hKc k) (hKΩ k)
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ Ω
      · have hpos : 0 < infDist x Ωᶜ :=
          (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
        obtain ⟨k, hk⟩ := exists_nat_gt (max (dist x 0) (infDist x Ωᶜ)⁻¹)
        have hk1 : (infDist x Ωᶜ)⁻¹ < k := (le_max_right _ _).trans_lt hk
        refine mem_sUnion.2 ⟨K k, Or.inr ⟨k, rfl⟩, ?_, ?_⟩
        · exact mem_closedBall.2 ((le_max_left _ _).trans_lt hk).le
        · change ((k : ℝ) + 1)⁻¹ ≤ infDist x Ωᶜ
          rw [inv_le_comm₀ (by positivity) hpos]
          linarith
      · exact mem_sUnion.2 ⟨Ωᶜ, Or.inl rfl, hx⟩

/-- A Radon measure on an open subset of a proper space is `σ`-finite. -/
theorem IsRadonOn.sigmaFinite [ProperSpace E] (h : IsRadonOn Ω μ)
    (hΩ : IsOpen Ω) : SigmaFinite μ := by
  exact sigmaFinite_of_null_compl hΩ h.measure_compl h.lt_top_of_isCompact

/-- If `μ` is finite on the compact subsets of the open set `Ω` (of a proper space), then `μ|_Ω`
is `σ`-finite.  This is the form used with the local-finiteness hypothesis of the main statements
(README §2.4); shared by M06, M09, M10. -/
theorem sigmaFinite_restrict [ProperSpace E] [OpensMeasurableSpace E] (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) := by
  refine sigmaFinite_of_null_compl hΩo
    (by rw [Measure.restrict_apply hΩo.measurableSet.compl]; simp) fun K hK hKΩ => ?_
  exact (Measure.restrict_apply_le _ _).trans_lt (hμ K hK hKΩ)

end Radon

/-! ## Monotonicity of `μ*_λ` and `T_λ μ` in `λ` -/

section Mono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `μ*_λ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localMaximal_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localMaximal Ω lam μ x ≤ localMaximal Ω lam' μ x := by
  have : lam * bdist Ω x ≤ lam' * bdist Ω x :=
    mul_le_mul_of_nonneg_right h (Metric.infDist_nonneg)
  exact biSup_mono fun r hr => ⟨hr.1, hr.2.trans this⟩

/-- `T_λ μ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localPotential_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localPotential Ω lam μ x ≤ localPotential Ω lam' μ x := by
  have : lam * bdist Ω x ≤ lam' * bdist Ω x :=
    mul_le_mul_of_nonneg_right h (Metric.infDist_nonneg)
  exact lintegral_mono_set (Metric.ball_subset_ball this)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Integrated monotonicity of `μ*_λ` in `λ`: `∫_Ω (μ*_λ)^p ≤ ∫_Ω (μ*_{λ'})^p` for `λ ≤ λ'`. -/
theorem lintegral_localMaximal_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localMaximal Ω lam' μ x ^ p := by
  exact lintegral_mono fun x => ENNReal.rpow_le_rpow (localMaximal_mono Ω μ x h) hp

/-- Integrated monotonicity of `T_λ μ` in `λ`: `∫_Ω (T_λ μ)^p ≤ ∫_Ω (T_{λ'} μ)^p` for `λ ≤ λ'`. -/
theorem lintegral_localPotential_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam' μ x ^ p := by
  exact lintegral_mono fun x => ENNReal.rpow_le_rpow (localPotential_mono Ω μ x h) hp

end Mono

/-! ## Lower semicontinuity and measurability of the maximal functions and potentials -/

/-- **Fatou-type lemma.** If `x ↦ f x y` is lower semicontinuous for every `y` and every `f x` is
measurable, then `x ↦ ∫⁻ f x y dμ(y)` is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] (μ : Measure α) {f : X → α → ℝ≥0∞}
    (hf : ∀ y, LowerSemicontinuous fun x ↦ f x y) (hm : ∀ x, Measurable (f x)) :
    LowerSemicontinuous fun x ↦ ∫⁻ y, f x y ∂μ := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  calc ∫⁻ y, f x y ∂μ ≤ ∫⁻ y, liminf (fun x' => f x' y) (𝓝 x) ∂μ :=
        lintegral_mono fun y => lowerSemicontinuous_iff_le_liminf.1 (hf y) x
    _ ≤ _ := lintegral_liminf_le' fun x' => (hm x').aemeasurable

section Semicontinuity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `x ↦ μ(B(x, r))` is lower semicontinuous, for any measure `μ`. -/
theorem lowerSemicontinuous_measure_ball (μ : Measure E) (r : ℝ) :
    LowerSemicontinuous fun x ↦ μ (ball x r) := by
  have : (fun x ↦ μ (ball x r)) = fun x ↦ ∫⁻ y, (ball x r).indicator 1 y ∂μ := by
    ext x; rw [lintegral_indicator_one measurableSet_ball]
  rw [this]
  refine lowerSemicontinuous_lintegral μ (fun y => ?_)
    fun x => measurable_one.indicator measurableSet_ball
  have : (fun x ↦ (ball x r).indicator (1 : E → ℝ≥0∞) y) =
      {x | dist x y < r}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    ext x; simp [indicator, mem_ball, dist_comm]
  rw [this]
  exact (isOpen_lt (continuous_id.dist continuous_const)
    continuous_const).lowerSemicontinuous_indicator zero_le_one

/-- `x ↦ μ(B(x, r)) * c` is lower semicontinuous for `c ≠ ∞`. -/
theorem lowerSemicontinuous_measure_ball_mul (μ : Measure E) (r : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    LowerSemicontinuous fun x ↦ μ (ball x r) * c :=
  (ENNReal.continuous_mul_const hc).comp_lowerSemicontinuous
    (lowerSemicontinuous_measure_ball μ r) fun _ _ h => mul_le_mul_left h c

end Semicontinuity

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- Left-continuity step: if `a < μ(B(x, r₀)) · r₀^z` with `r₀ > 0`, then `a < μ(B(x, r₁)) · r₁^z`
for some `0 < r₁ < r₀`. -/
theorem exists_lt_measure_ball_mul {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (x : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (z : ℝ) {a : ℝ≥0∞}
    (ha : a < μ (ball x r₀) * ENNReal.ofReal r₀ ^ z) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r₀ ∧ a < μ (ball x r₁) * ENNReal.ofReal r₁ ^ z := by
  let s : ℕ → ℝ := fun k => r₀ * (1 - 1 / ((k : ℝ) + 1))
  have hs : Tendsto s atTop (𝓝 r₀) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    simpa [s] using (this.const_mul r₀)
  have hsm : Monotone s := by
    intro k l hkl
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    simp only [s]
    nlinarith
  have hslt : ∀ k, s k < r₀ := fun k => by
    simp only [s]
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    nlinarith
  have hU : (⋃ k, ball x (s k)) = ball x r₀ := by
    refine subset_antisymm (iUnion_subset fun k => ball_subset_ball (hslt k).le) fun y hy => ?_
    obtain ⟨k, hk⟩ := (hs.eventually (lt_mem_nhds (mem_ball.1 hy))).exists
    exact mem_iUnion.2 ⟨k, mem_ball.2 hk⟩
  have h1 : Tendsto (fun k => μ (ball x (s k))) atTop (𝓝 (μ (ball x r₀))) := by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop fun k l hkl => ball_subset_ball (hsm hkl)
  have h2 : Tendsto (fun k => ENNReal.ofReal (s k) ^ z) atTop (𝓝 (ENNReal.ofReal r₀ ^ z)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp
      (ENNReal.tendsto_ofReal hs)
  have hc0 : ENNReal.ofReal r₀ ^ z ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr₀) ENNReal.ofReal_ne_top).ne'
  have hct : ENNReal.ofReal r₀ ^ z ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hr₀).ne' ENNReal.ofReal_ne_top
  have h3 := ENNReal.Tendsto.mul h1 (Or.inr hct) h2 (Or.inl hc0)
  obtain ⟨k, hk, hk0⟩ := ((h3.eventually (lt_mem_nhds ha)).and
    (hs.eventually (lt_mem_nhds hr₀))).exists
  exact ⟨s k, hk0, hslt k, hk⟩

theorem lowerSemicontinuous_rieszPotential (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (rieszPotential α μ) := by
  refine lowerSemicontinuous_lintegral μ (fun y => ?_) fun x => ?_
  · exact (ENNReal.continuous_rpow_const.comp
      (continuous_id.edist continuous_const)).lowerSemicontinuous
  · exact (continuous_const.edist continuous_id).measurable.pow_const _

theorem measurable_rieszPotential (α : ℝ) (μ : Measure E) : Measurable (rieszPotential α μ) := by
  exact (lowerSemicontinuous_rieszPotential α μ).measurable

theorem lowerSemicontinuous_fracMaximal (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (fracMaximal α μ) := by
  refine lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun ht => ?_
  refine lowerSemicontinuous_measure_ball_mul μ t (ENNReal.rpow_ne_top_of_ne_zero ?_ ?_)
  · simpa using ht
  · simp

theorem measurable_fracMaximal (α : ℝ) (μ : Measure E) : Measurable (fracMaximal α μ) := by
  exact (lowerSemicontinuous_fracMaximal α μ).measurable

theorem lowerSemicontinuous_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localMaximal Ω lam μ) := by
  have hρ : Continuous fun x : E => lam * bdist Ω x :=
    continuous_const.mul (continuous_infDist_pt _)
  intro x₀ a ha
  simp only [localMaximal, lt_iSup_iff] at ha
  obtain ⟨r₀, hr₀, ha⟩ := ha
  obtain ⟨r₁, hr₁, hr₁₀, ha₁⟩ := exists_lt_measure_ball_mul μ x₀ hr₀.1
    (2 - (finrank ℝ E : ℝ)) ha
  have hc : ENNReal.ofReal r₁ ^ (2 - (finrank ℝ E : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hr₁).ne' ENNReal.ofReal_ne_top
  have h1 : ∀ᶠ x in 𝓝 x₀, r₁ < lam * bdist Ω x :=
    hρ.continuousAt.eventually (lt_mem_nhds (hr₁₀.trans_le hr₀.2))
  have h2 := lowerSemicontinuous_measure_ball_mul μ r₁ hc x₀ a ha₁
  filter_upwards [h1, h2] with x hx hx'
  refine lt_of_lt_of_le hx' ?_
  simp only [localMaximal]
  exact le_iSup₂_of_le r₁ ⟨hr₁, hx.le⟩ le_rfl

theorem measurable_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localMaximal Ω lam μ) := by
  exact (lowerSemicontinuous_localMaximal Ω lam μ).measurable

theorem lowerSemicontinuous_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localPotential Ω lam μ) := by
  have hρ : Continuous fun x : E => lam * bdist Ω x :=
    continuous_const.mul (continuous_infDist_pt _)
  have : localPotential Ω lam μ = fun x ↦ ∫⁻ y, (ball x (lam * bdist Ω x)).indicator
      (fun y ↦ edist x y ^ (2 - (finrank ℝ E : ℝ))) y ∂μ := by
    ext x; rw [localPotential, lintegral_indicator measurableSet_ball]
  rw [this]
  refine lowerSemicontinuous_lintegral μ (fun y => ?_) fun x => ?_
  · intro x₀ a ha
    by_cases hy : y ∈ ball x₀ (lam * bdist Ω x₀)
    · have hU : ∀ᶠ x in 𝓝 x₀, y ∈ ball x (lam * bdist Ω x) := by
        have : IsOpen {x : E | dist y x < lam * bdist Ω x} :=
          isOpen_lt (continuous_const.dist continuous_id) hρ
        exact this.mem_nhds (by simpa [mem_ball] using hy)
      have hc : Continuous fun x : E => edist x y ^ (2 - (finrank ℝ E : ℝ)) :=
        ENNReal.continuous_rpow_const.comp (continuous_id.edist continuous_const)
      have ha' : a < edist x₀ y ^ (2 - (finrank ℝ E : ℝ)) := by
        simpa [indicator, hy] using ha
      filter_upwards [hU, hc.continuousAt.eventually (lt_mem_nhds ha')] with x hx hx'
      simpa [indicator, hx] using hx'
    · simp [indicator, hy] at ha
  · exact ((continuous_const.edist continuous_id).measurable.pow_const _).indicator
      measurableSet_ball

theorem measurable_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localPotential Ω lam μ) := by
  exact (lowerSemicontinuous_localPotential Ω lam μ).measurable

end Potentials

/-! ## Closed subsets of the disc -/

/-- A closed subset of `𝔻` lies in a closed disc `|z| ≤ r < 1` (shared by M12, M13, M15). -/
theorem exists_subset_closedBall_of_subset_disc {K : Set ℂ} (hK : IsClosed K) (h : K ⊆ disc) :
    ∃ r : ℝ, r < 1 ∧ K ⊆ closedBall 0 r := by
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hK h
  exact ⟨r, hr, hKr.trans ball_subset_closedBall⟩

end BrOC
