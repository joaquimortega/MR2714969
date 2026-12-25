/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Fundamental

/-!
# Test functions and the weak Laplacian: API (M02)

See `blueprint/M02_WeakLaplacian.md` §1–§3.

**Convention.** `IsWeakLaplacian Ω u μ` pairs `u ΔΦ` with `∫ Φ dμ`, a Bochner integral, which is
`0` when `Φ` is not `μ`-integrable.  It is meaningful only for measures finite on the compact
subsets of `Ω` (for instance `IsWeakLaplacian Ω 0 (∞ • δ_a)` holds).  Every lemma that needs the
pairing to be a true integral carries the hypothesis
`hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (`IsRadonOn.lt_top_of_isCompact` provides it).

* Test functions: `C²` regularity, monotonicity in `Ω`, algebra, `Δ` of a test function,
  translates/reflections of compactly supported smooth kernels, cut-off functions, integrability.
* `IsWeakLaplacian`: restriction to subdomains, a.e. congruence in `u`, dependence on `μ|_Ω` only,
  sums, nonnegative multiples, differences (`Δ(u − v) = 0`), adding a weakly harmonic function.
* Smooth functions: Green's identity for test functions, `u ∈ C²(Ω)` with `Δu ≥ 0` solves
  `Δu = (Δu) dx` weakly, harmonic functions are weakly harmonic.
* Mollified solutions: `u * η_R` is smooth near `x` and `Δ(u * η_R)(x) = ∫ η_R(x − y) dμ(y)` when
  `B̄(x, R) ⊆ Ω`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Test functions -/

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω Ω' : Set E} {Φ Ψ : E → ℝ}

theorem IsTestFunction.contDiff (hΦ : IsTestFunction Ω Φ) {k : ℕ} : ContDiff ℝ k Φ :=
  hΦ.1.of_le (by exact_mod_cast le_top)

theorem IsTestFunction.hasCompactSupport (hΦ : IsTestFunction Ω Φ) : HasCompactSupport Φ :=
  hΦ.2.1

theorem IsTestFunction.tsupport_subset (hΦ : IsTestFunction Ω Φ) : tsupport Φ ⊆ Ω :=
  hΦ.2.2

theorem IsTestFunction.eq_zero_of_notMem {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {x : E}
    (hx : x ∉ Ω) :
    Φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hΦ.2.2 h')

theorem IsTestFunction.mono (hΦ : IsTestFunction Ω Φ) (h : Ω ⊆ Ω') : IsTestFunction Ω' Φ :=
  ⟨hΦ.1, hΦ.2.1, hΦ.2.2.trans h⟩

theorem IsTestFunction.add (hΦ : IsTestFunction Ω Φ) (hΨ : IsTestFunction Ω Ψ) :
    IsTestFunction Ω (fun x ↦ Φ x + Ψ x) :=
  ⟨hΦ.1.add hΨ.1, hΦ.2.1.add hΨ.2.1,
    (tsupport_add Φ Ψ).trans (union_subset hΦ.2.2 hΨ.2.2)⟩

theorem IsTestFunction.const_mul (hΦ : IsTestFunction Ω Φ) (c : ℝ) :
    IsTestFunction Ω (fun x ↦ c * Φ x) :=
  ⟨contDiff_const.mul hΦ.1, hΦ.2.1.mul_left, tsupport_mul_subset_right.trans hΦ.2.2⟩

/-- A smooth function times a test function is a test function. -/
theorem IsTestFunction.mul_left (hΦ : IsTestFunction Ω Φ) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsTestFunction Ω (fun x ↦ f x * Φ x) :=
  ⟨hf.mul hΦ.1, hΦ.2.1.mul_left, tsupport_mul_subset_right.trans hΦ.2.2⟩

/-- A test function on `Ω` is `μ`-integrable when `μ` is finite on the compact subsets of `Ω`. -/
theorem IsTestFunction.integrable [MeasurableSpace E] [OpensMeasurableSpace E]
    (hΦ : IsTestFunction Ω Φ) {μ : Measure E} (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) :
    Integrable Φ μ := by
  have hK : IsCompact (tsupport Φ) := hΦ.2.1
  have hfin : IsFiniteMeasure (μ.restrict (tsupport Φ)) :=
    isFiniteMeasure_restrict.2 (hμ _ hK hΦ.2.2).ne
  have hc : Continuous Φ := (hΦ.contDiff (k := 0)).continuous
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hΦ.2.1
  have h1 : IntegrableOn Φ (tsupport Φ) μ :=
    Integrable.of_bound (C := C) hc.aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by simpa using hC x)
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport Φ)).1 h1

variable [FiniteDimensional ℝ E]

/-- The Laplacian of a test function is a test function. -/
theorem IsTestFunction.laplacian (hΦ : IsTestFunction Ω Φ) : IsTestFunction Ω (Δ Φ) := by
  have h2 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 2 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rfl
  exact ⟨contDiff_laplacian (k := (⊤ : ℕ∞)) (h2 ▸ hΦ.1), hasCompactSupport_laplacian hΦ.2.1,
    (tsupport_laplacian_subset Φ).trans hΦ.2.2⟩

/-- A smooth kernel `ψ` with `tsupport ψ ⊆ B̄(0, R)`, centred at `x` and reflected,
`y ↦ ψ(x − y)`, is a test function on `Ω` when `B̄(x, R) ⊆ Ω`. -/
theorem isTestFunction_comp_sub_left {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R : ℝ}
    (hsupp : tsupport ψ ⊆ closedBall 0 R) {x : E} (hx : closedBall x R ⊆ Ω) :
    IsTestFunction Ω (fun y ↦ ψ (x - y)) := by
  have hsub : tsupport (fun y ↦ ψ (x - y)) ⊆ closedBall x R := by
    have h1 : tsupport (fun y ↦ ψ (x - y)) = (fun y ↦ x - y) ⁻¹' tsupport ψ :=
      tsupport_comp_eq_preimage ψ (Homeomorph.subLeft x)
    intro y hy
    have := hsupp (h1 ▸ hy)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  refine ⟨hψ.comp (contDiff_const.sub contDiff_id), ?_, hsub.trans hx⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R)
    ((subset_tsupport _).trans hsub)

/-- **Cut-off functions**: for `K ⊆ Ω` compact, `Ω` open, there is a test function on `Ω` with
values in `[0, 1]`, equal to `1` on `K`. -/
theorem exists_isTestFunction_eq_one (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ Φ : E → ℝ, IsTestFunction Ω Φ ∧ (∀ x, Φ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, Φ x = 1 := by
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨f, hf0, hrange, hfV, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    hV hK.isClosed hKV
  have hts : tsupport f = closure V := by rw [tsupport, hfV]
  have hc : HasCompactSupport f := (hts ▸ hVc : IsCompact (tsupport f))
  exact ⟨f, ⟨hf0, hc, hts ▸ hVΩ⟩, fun x ↦ hrange (mem_range_self x),
    fun x hx ↦ (hf1 x).1 hx⟩

end TestFunction

/-! ## The weak Laplacian -/

/-- `Ω_R = {x | B̄(x, R) ⊆ Ω}` is open when `Ω` is open. -/
theorem isOpen_setOf_closedBall_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) (R : ℝ) :
    IsOpen {x : E | closedBall x R ⊆ Ω} :=
  by
  rw [Metric.isOpen_iff]
  intro x hx
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨1, one_pos, fun y _ ↦ by simp [closedBall_eq_empty.2 hR]⟩
  · obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x R).exists_cthickening_subset_open hΩ hx
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [cthickening_closedBall hδ.le hR] at hsub
    refine subset_trans (closedBall_subset_closedBall' ?_) hsub
    rw [mem_ball] at hy
    linarith

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Set E} {u v : E → ℝ} {μ ν : Measure E}

theorem IsWeakLaplacian.locallyIntegrableOn (h : IsWeakLaplacian Ω u μ) :
    LocallyIntegrableOn u Ω :=
  h.1

theorem IsWeakLaplacian.integral_mul_laplacian (h : IsWeakLaplacian Ω u μ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) : ∫ x, u x * Δ Φ x = ∫ x, Φ x ∂μ :=
  h.2 Φ hΦ

/-- `u ΔΦ` is integrable for `u ∈ L¹_loc(Ω)` and a test function `Φ`. -/
theorem integrable_mul_laplacian_of_locallyIntegrableOn (hu : LocallyIntegrableOn u Ω)
    {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) : Integrable fun x ↦ u x * Δ Φ x :=
  integrable_mul_of_locallyIntegrableOn hu (hΦ.laplacian.contDiff (k := 0)).continuous
    hΦ.laplacian.2.1 hΦ.laplacian.2.2

theorem IsWeakLaplacian.mono (h : IsWeakLaplacian Ω u μ) (hΩ' : Ω' ⊆ Ω) :
    IsWeakLaplacian Ω' u μ :=
  ⟨h.1.mono_set hΩ', fun Φ hΦ ↦ h.2 Φ (hΦ.mono hΩ')⟩

/-- `IsWeakLaplacian` only sees `u` up to null sets of `Ω`. -/
theorem IsWeakLaplacian.congr_ae (h : IsWeakLaplacian Ω u μ) (huv : u =ᵐ[volume.restrict Ω] v) :
    IsWeakLaplacian Ω v μ :=
  by
  refine ⟨?_, fun Φ hΦ ↦ ?_⟩
  · intro x hx
    obtain ⟨t, ht, hti⟩ := h.1 x hx
    refine ⟨t ∩ Ω, inter_mem ht self_mem_nhdsWithin, ?_⟩
    exact (hti.mono_set inter_subset_left).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right huv)
  · rw [← h.2 Φ hΦ]
    apply integral_congr_ae
    have h1 : u =ᵐ[volume.restrict (tsupport Φ)] v :=
      ae_restrict_of_ae_restrict_of_subset hΦ.2.2 huv
    rw [Filter.EventuallyEq, ae_restrict_iff' (isClosed_tsupport Φ).measurableSet] at h1
    filter_upwards [h1] with x hx
    by_cases hxK : x ∈ tsupport Φ
    · rw [hx hxK]
    · simp [laplacian_eq_zero_of_notMem_tsupport hxK]

/-- `IsWeakLaplacian` only sees the restriction `μ|_Ω`. -/
theorem IsWeakLaplacian.congr_measure (h : IsWeakLaplacian Ω u μ)
    (hμν : μ.restrict Ω = ν.restrict Ω) : IsWeakLaplacian Ω u ν :=
  by
  refine ⟨h.1, fun Φ hΦ ↦ ?_⟩
  rw [h.2 Φ hΦ]
  have hz : ∀ x, x ∉ Ω → Φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hΦ.2.2 h')
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hz, hμν]

theorem isWeakLaplacian_zero_iff :
    IsWeakLaplacian Ω u 0 ↔
      LocallyIntegrableOn u Ω ∧ ∀ Φ, IsTestFunction Ω Φ → ∫ x, u x * Δ Φ x = 0 :=
  by
  unfold IsWeakLaplacian
  simp only [integral_zero_measure]

theorem IsWeakLaplacian.add (hu : IsWeakLaplacian Ω u μ) (hv : IsWeakLaplacian Ω v ν)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) (hν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ∞) :
    IsWeakLaplacian Ω (fun x ↦ u x + v x) (μ + ν) :=
  by
  refine ⟨hu.1.add hv.1, fun Φ hΦ ↦ ?_⟩
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_laplacian_of_locallyIntegrableOn hu.1 hΦ)
    (integrable_mul_laplacian_of_locallyIntegrableOn hv.1 hΦ), hu.2 Φ hΦ, hv.2 Φ hΦ,
    integral_add_measure (hΦ.integrable hμ) (hΦ.integrable hν)]

/-- Adding a weakly harmonic function does not change the Laplacian (no finiteness needed). -/
theorem IsWeakLaplacian.add_zero (hu : IsWeakLaplacian Ω u μ) (hv : IsWeakLaplacian Ω v 0) :
    IsWeakLaplacian Ω (fun x ↦ u x + v x) μ :=
  by
  refine ⟨hu.1.add hv.1, fun Φ hΦ ↦ ?_⟩
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_laplacian_of_locallyIntegrableOn hu.1 hΦ)
    (integrable_mul_laplacian_of_locallyIntegrableOn hv.1 hΦ), hu.2 Φ hΦ, hv.2 Φ hΦ,
    integral_zero_measure, _root_.add_zero]

theorem IsWeakLaplacian.const_mul (hu : IsWeakLaplacian Ω u μ) (c : ℝ≥0) :
    IsWeakLaplacian Ω (fun x ↦ (c : ℝ) * u x) ((c : ℝ≥0∞) • μ) :=
  by
  refine ⟨hu.1.smul (c : ℝ), fun Φ hΦ ↦ ?_⟩
  simp_rw [mul_assoc]
  rw [integral_const_mul, hu.2 Φ hΦ, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

/-- Two solutions of `Δu = μ` differ by a weakly harmonic function (no finiteness needed). -/
theorem IsWeakLaplacian.sub (hu : IsWeakLaplacian Ω u μ) (hv : IsWeakLaplacian Ω v μ) :
    IsWeakLaplacian Ω (fun x ↦ u x - v x) 0 :=
  by
  refine ⟨hu.1.sub hv.1, fun Φ hΦ ↦ ?_⟩
  simp_rw [sub_mul]
  rw [integral_sub (integrable_mul_laplacian_of_locallyIntegrableOn hu.1 hΦ)
    (integrable_mul_laplacian_of_locallyIntegrableOn hv.1 hΦ), hu.2 Φ hΦ, hv.2 Φ hΦ,
    sub_self, integral_zero_measure]

/-! ## Smooth functions -/

/-- Green's identity against a test function: `∫ u ΔΦ = ∫ Δu Φ` for `u ∈ C²(Ω)`, `Ω` open. -/
theorem integral_mul_laplacian_of_contDiffOn (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) : ∫ x, u x * Δ Φ x = ∫ x, Δ u x * Φ x :=
  integral_mul_laplacian_eq hΩ hu (hΦ.contDiff (k := 2)) hΦ.2.1 hΦ.2.2

/-- A `C²` function with `Δu ≥ 0` on an open set `Ω` solves `Δu = (Δu) dx` weakly on `Ω`. -/
theorem isWeakLaplacian_of_contDiffOn (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, 0 ≤ Δ u x) :
    IsWeakLaplacian Ω u (volume.withDensity (Ω.indicator fun x ↦ ENNReal.ofReal (Δ u x))) :=
  by
  classical
  set f : E → ℝ≥0∞ := Ω.indicator fun x ↦ ENNReal.ofReal (Δ u x) with hf
  have hcont := continuousOn_laplacian hΩ hu
  have hmeas : Measurable f := by
    rw [hf, ← Set.piecewise_eq_indicator]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).measurable_piecewise
      continuousOn_const hΩ.measurableSet
  refine ⟨hu.continuousOn.locallyIntegrableOn hΩ.measurableSet, fun Φ hΦ ↦ ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x ↦ ?_)]
  · rw [integral_mul_laplacian_of_contDiffOn hΩ hu hΦ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [hf, hx, ENNReal.toReal_ofReal (hΔ x hx)]
    · simp [hΦ.eq_zero_of_notMem hx]
  · simp only [hf, indicator]
    split_ifs <;> simp

/-- The measure `(Δu) dx` of the previous lemma is finite on the compact subsets of `Ω`. -/
theorem withDensity_laplacian_lt_top (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    volume.withDensity (Ω.indicator fun x ↦ ENNReal.ofReal (Δ u x)) K < ∞ :=
  by
  classical
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((continuousOn_laplacian hΩ hu).mono hKΩ)
  calc _ ≤ ∫⁻ x in K, Ω.indicator (fun x ↦ ENNReal.ofReal (Δ u x)) x :=
        (withDensity_apply _ hK.measurableSet).le
    _ ≤ ∫⁻ _ in K, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun x hx ↦ ?_
        simp only [indicator, hKΩ hx, ite_true]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hC x hx))
    _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- A harmonic function on an open set is weakly harmonic there. -/
theorem isWeakLaplacian_zero_of_harmonicOnNhd (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) :
    IsWeakLaplacian Ω u 0 :=
  by
  have hc2 := hu.contDiffOn
  rw [isWeakLaplacian_zero_iff]
  refine ⟨hc2.continuousOn.locallyIntegrableOn hΩ.measurableSet, fun Φ hΦ ↦ ?_⟩
  rw [integral_mul_laplacian_of_contDiffOn hΩ hc2 hΦ]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp [(hu x hx).2.self_of_nhds]
  · simp [hΦ.eq_zero_of_notMem hx]

/-- A `C²` weakly harmonic function on an open set is harmonic (`∫ Δu Φ = ∫ u ΔΦ = 0` for all
test functions, and `Δu` is continuous). -/
theorem harmonicOnNhd_of_isWeakLaplacian_zero (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (h : IsWeakLaplacian Ω u 0) : HarmonicOnNhd u Ω :=
  by
  have hcont := continuousOn_laplacian hΩ hu
  have hae : ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → Δ u x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hΩ.measurableSet) fun g hg hgc hgΩ ↦ ?_
    have hΦ : IsTestFunction Ω g := ⟨hg, hgc, hgΩ⟩
    have h1 := h.2 g hΦ
    rw [integral_zero_measure, integral_mul_laplacian_of_contDiffOn hΩ hu hΦ] at h1
    simpa [mul_comm] using h1
  have heq : EqOn (Δ u) 0 Ω :=
    Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' hΩ.measurableSet).2 hae) hΩ
      hcont continuousOn_const
  intro x hx
  exact ⟨hu.contDiffAt (hΩ.mem_nhds hx), Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) heq⟩

/-! ## Mollified solutions -/

/-- `Δ(u * η_R)(x) = ∫ η_R(x − y) dμ(y)` when `Δu = μ` weakly on the open set `Ω` and
`B̄(x, R) ⊆ Ω` (`u * η_R` is smooth near `x` by `contDiffAt_mollify`). -/
theorem IsWeakLaplacian.laplacian_mollify (hΩ : IsOpen Ω) (h : IsWeakLaplacian Ω u μ) {R : ℝ}
    (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    Δ (mollify R u) x = ∫ y, mollifier R (x - y) ∂μ :=
  by
  rw [BrOC.laplacian_mollify hΩ h.1 hR hx]
  have hΦ := isTestFunction_comp_sub_left (contDiff_mollifier R)
    (tsupport_mollifier_subset hR) hx
  have h1 := h.2 _ hΦ
  simp_rw [laplacian_comp_sub_left] at h1
  rw [← h1]
  simp_rw [mul_comm]

/-- The mollified solution: on `Ω_R = {x | B̄(x, R) ⊆ Ω}`, `u * η_R` is smooth and solves
`Δ(u * η_R) = (μ * η_R) dx` (here `μ ≥ 0`, so `μ * η_R ≥ 0`). -/
theorem IsWeakLaplacian.isWeakLaplacian_mollify (hΩ : IsOpen Ω) (h : IsWeakLaplacian Ω u μ)
    {R : ℝ} (hR : 0 < R) :
    IsWeakLaplacian {x | closedBall x R ⊆ Ω} (mollify R u)
      (volume.withDensity ({x | closedBall x R ⊆ Ω}.indicator
        fun x ↦ ENNReal.ofReal (∫ y, mollifier R (x - y) ∂μ))) :=
  by
  have hopen := isOpen_setOf_closedBall_subset hΩ R
  have hcd : ContDiffOn ℝ 2 (mollify R u) {x | closedBall x R ⊆ Ω} := fun x hx ↦
    (contDiffAt_mollify hΩ h.1 hR hx).contDiffWithinAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hnn : ∀ x ∈ {x | closedBall x R ⊆ Ω}, 0 ≤ Δ (mollify R u) x := fun x hx ↦ by
    rw [h.laplacian_mollify hΩ hR hx]
    exact integral_nonneg fun y ↦ mollifier_nonneg hR.le _
  have hfeq : ({x | closedBall x R ⊆ Ω}.indicator fun x ↦ ENNReal.ofReal (Δ (mollify R u) x)) =
      {x | closedBall x R ⊆ Ω}.indicator
        fun x ↦ ENNReal.ofReal (∫ y, mollifier R (x - y) ∂μ) :=
    Set.indicator_congr fun x hx ↦ by rw [h.laplacian_mollify hΩ hR hx]
  rw [← hfeq]
  exact isWeakLaplacian_of_contDiffOn hopen hcd hnn

end Weak

end BrOC
