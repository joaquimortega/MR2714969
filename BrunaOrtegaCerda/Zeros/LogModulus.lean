/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Jensen
import BrunaOrtegaCerda.WeakLaplacian
import OrtegaCerdaMultipliers.LogModulusWeak

/-!
# `Δ log |f| = 2π ∑ δ_{a_i}` and its converse on `𝔻` (M15, §5, p. 586)

See `blueprint/M15_Theorem51.md`, §3.  "If `Z = {a_n}` has no accumulation points in `𝔻` and
`μ = 2π ∑ δ_{a_n}`, the fact that a holomorphic `f` vanishes exactly at `Z` is equivalent to
`Δ log |f| = μ`."

* `zeroMeasure a = 2π ∑_i δ_{a_i}` and `zeroCount a z = #{i : a_i = z}`;
* `IsZeroSeqOf.isWeakLaplacian_log_norm`: `Δ log |f| = zeroMeasure a` weakly on `𝔻` if `a` is the
  zero sequence of `f` (local factorization `f = ∏ (z − u)^{d(u)} g` from Mathlib's
  `MeromorphicOn.extract_zeros_poles_log`, and `Δ log |z − u| = 2π δ_u`);
* `exists_isZeroSeqOf_log_norm_ae_eq`: conversely, if `Δv = zeroMeasure a` weakly on `𝔻`, then
  `v = log |g|` a.e. on `𝔻` for a holomorphic `g` with zero sequence `a` (Weyl's lemma on discs
  `|z| < r < 1`, a representative of `v` continuous off the points `a_i` glued from the local forms,
  and the vendored `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`).  This a.e. form (for `v`
  without a continuous representative) is the one Theorem 5.3 (M17) needs.

## Implementation notes

* `Zeros.exists_log_norm_ae_eq_ball` is derived from the stronger helper
  `Zeros.exists_log_norm_ae_eq_ball_aux`, which also says that the finite set `F` contains every
  `u ∈ D(0, R)` with `zeroCount a u ≠ 0` (needed in `isWeakLaplacian_log_norm` to identify
  `∫ χ dμ` with `2π ∑_{u ∈ F} n(u) χ(u)`).  The finiteness of the divisor support comes from
  `IsZeroSeqOf.finite_norm_le` instead of a separate zero-counting argument.
* `Zeros.exists_harmonicOnNhd_ae_eq`: the frozen hypothesis `hfin` was not used by the proof (the
  finite set `F` is given by `hF`); dropped (approved change, NOTEBOOK I-02).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian

noncomputable section

namespace BrOC

variable {ι : Type*}

/-- The measure `μ = 2π ∑_i δ_{a_i}` of §5. -/
def zeroMeasure (a : ι → ℂ) : Measure ℂ :=
  Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)

/-- The multiplicity `#{i : a_i = z}` of `z` in the sequence `a` (`0` if infinite). -/
def zeroCount (a : ι → ℂ) (z : ℂ) : ℕ :=
  {i | a i = z}.ncard

namespace Zeros

/-! ## §1 The measure `2π ∑ δ_{a_i}` -/

theorem zeroMeasure_apply (a : ι → ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    zeroMeasure a s = ENNReal.ofReal (2 * Real.pi) * ({i | a i ∈ s}.encard : ℝ≥0∞) := by
  have h1 : ∀ i, (ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)) s =
      ENNReal.ofReal (2 * Real.pi) * {i | a i ∈ s}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i := by
    intro i
    rw [smul_apply, Measure.dirac_apply' _ hs]
    by_cases h : a i ∈ s <;> simp [Set.indicator, h]
  rw [zeroMeasure, Measure.sum_apply _ hs]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ← tsum_subtype ({i | a i ∈ s}) (fun _ ↦ (1 : ℝ≥0∞)),
    ENNReal.tsum_set_one]

theorem lintegral_zeroMeasure (a : ι → ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(zeroMeasure a) = ENNReal.ofReal (2 * Real.pi) * ∑' i, g (a i) := by
  rw [zeroMeasure, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  congr 1
  ext i
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- `2π ∑ δ_{a_i}` is finite on compact subsets of `𝔻` when `a` has finitely many terms in each
disc `|z| ≤ r < 1`. -/
theorem zeroMeasure_lt_top {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → zeroMeasure a K < ∞ := by
  intro K hK hKd
  obtain ⟨r, hr, hKr⟩ := exists_subset_closedBall_of_subset_disc hK.isClosed hKd
  calc zeroMeasure a K ≤ zeroMeasure a (closedBall 0 r) := measure_mono hKr
    _ < ∞ := by
      rw [zeroMeasure_apply a measurableSet_closedBall]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [← ENat.toENNReal_top, ENat.toENNReal_lt]
      exact Set.Finite.encard_lt_top (by simpa using hfin r hr)

theorem zeroMeasure_compl_disc {a : ι → ℂ} (ha : ∀ i, a i ∈ disc) : zeroMeasure a discᶜ = 0 := by
  rw [zeroMeasure_apply a measurableSet_ball.compl, Set.eq_empty_of_forall_notMem
    (s := {i | a i ∈ discᶜ}) fun i hi ↦ hi (ha i)]
  simp

/-- `∫ Φ d(2π ∑ δ_{a_i}) = 2π ∑_{i ∈ F} Φ(a_i)` for a test function `Φ` on `𝔻` and any finite `F`
containing the indices with `a_i ∈ tsupport Φ` (`Φ` is integrable because only the finitely many
terms `i ∈ F` see it). -/
theorem integral_zeroMeasure_eq_sum {a : ι → ℂ} {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    {F : Finset ι} (hF : ∀ i, a i ∈ tsupport Φ → i ∈ F) :
    ∫ z, Φ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ i ∈ F, Φ (a i) := by
  have hzero : ∀ i ∉ F, Φ (a i) = 0 := fun i hi ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hi (hF i h)
  have hint : Integrable Φ (zeroMeasure a) := by
    refine ⟨(hΦ.contDiff (k := 0)).continuous.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_zeroMeasure, tsum_eq_sum (s := F)]
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun i _ ↦ eNorm_lt_top)
    · intro i hi
      simp [hzero i hi]
  rw [zeroMeasure, integral_sum_measure (by simpa [zeroMeasure] using hint)]
  have h1 : ∀ i, ∫ z, Φ z ∂(ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)) =
      2 * Real.pi * Φ (a i) := by
    intro i
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp_rw [h1]
  rw [tsum_eq_sum (s := F) (fun i hi ↦ by simp [hzero i hi]), Finset.mul_sum]

/-- `∫ Φ d(2π ∑ δ_{a_i}) = 2π ∑ᶠ_z #{i : a_i = z} Φ(z)` (the form of `OC.IsWeakLogModulus`). -/
theorem integral_zeroMeasure_eq_finsum {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) :
    ∫ z, Φ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ᶠ z, (zeroCount a z : ℝ) * Φ z := by
  obtain ⟨r, hr, hKr⟩ := exists_subset_closedBall_of_subset_disc (isClosed_tsupport _)
    hΦ.tsupport_subset
  have hfinK : {i | a i ∈ tsupport Φ}.Finite :=
    (hfin r hr).subset fun i hi ↦ by simpa using hKr hi
  classical
  set F := hfinK.toFinset with hFdef
  have hF : ∀ i, a i ∈ tsupport Φ → i ∈ F := fun i hi ↦ by simpa [hFdef] using hi
  rw [integral_zeroMeasure_eq_sum hΦ hF]
  congr 1
  rw [finsum_eq_sum_of_support_subset (s := F.image a)]
  · rw [Finset.sum_comp (fun z ↦ Φ z) a]
    refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hζ
    have hsub : {i | a i = a i₀} = ↑(F.filter fun i ↦ a i = a i₀) := by
      ext i
      have ha₀ : a i₀ ∈ tsupport Φ := by simpa [hFdef] using hi₀
      simp only [Set.mem_ofPred_eq, Finset.coe_filter]
      exact ⟨fun h ↦ ⟨hF i (h ▸ ha₀), h⟩, fun h ↦ h.2⟩
    rw [zeroCount, hsub, Set.ncard_coe_finset, nsmul_eq_mul]
  · intro ζ hζ
    rw [Function.mem_support] at hζ
    have h1 : Φ ζ ≠ 0 := right_ne_zero_of_mul hζ
    have h2 : zeroCount a ζ ≠ 0 := by
      intro h; simp [h] at hζ
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero h2
    have hi' : a i = ζ := hi
    exact Finset.mem_image.2 ⟨i, hF i (by rw [hi']; exact subset_tsupport _ h1), hi'⟩

/-- The points of a sequence with finitely many terms in each disc `|z| ≤ r < 1` form a Lebesgue
null set in `𝔻`. -/
theorem volume_range_inter_disc {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    volume (range a ∩ disc) = 0 := by
  have hsub : range a ∩ disc ⊆
      ⋃ m : ℕ, a '' {i | ‖a i‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (m + 1)} := by
    rintro z ⟨⟨i, rfl⟩, hz⟩
    have hz' : ‖a i‖ < 1 := by simpa using hz
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hz') (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine mem_iUnion.2 ⟨m, i, ?_, rfl⟩
    have : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (Nat.le_succ m)
    change ‖a i‖ ≤ _
    linarith
  refine measure_mono_null hsub (Set.Countable.measure_zero ?_ _)
  refine Set.countable_iUnion fun m ↦ (Set.Finite.image a (hfin _ ?_)).countable
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  linarith

/-! ## §2 `Δ log |f| = 2π ∑ δ_{a_i}` -/

/-- Local factorization, with the extra information that `F` contains all the zeros of `f` in
the ball (auxiliary form of `exists_log_norm_ae_eq_ball`). -/
theorem exists_log_norm_ae_eq_ball_aux {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) {R : ℝ}
    (hR : R < 1) :
    ∃ F : Finset ℂ, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) ∧
      (∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) R)),
        Real.log ‖f z‖ = ∑ u ∈ F, (zeroCount a u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖) ∧
      ∀ u ∈ ball (0 : ℂ) R, zeroCount a u ≠ 0 → u ∈ F := by
  rcases le_or_gt R 0 with hR0 | _
  · refine ⟨∅, fun _ ↦ 1, ?_, fun _ _ ↦ one_ne_zero, ?_, ?_⟩
    · simp [ball_eq_empty.2 hR0]
    · simp [ball_eq_empty.2 hR0]
    · simp [ball_eq_empty.2 hR0]
  set U : Set ℂ := ball 0 R
  have hUd : U ⊆ disc := ball_subset_ball hR.le
  have hfan : AnalyticOnNhd ℂ f U := hf.analyticOnNhd.mono hUd
  have h2 : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := fun u ↦ by
    rw [(hfan u u.2).meromorphicOrderAt_eq]
    simpa using hf.analyticOrderAt_ne_top (hUd u.2)
  have h3 : (MeromorphicOn.divisor f U).support.Finite := by
    refine ((hf.finite_norm_le R hR).image a).subset fun u hu ↦ ?_
    have huU : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain hu
    rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hfan huU] at hu
    have hne : analyticOrderAt f u ≠ 0 := fun h ↦ hu (by simp [h])
    have hne' : {i | a i = u}.encard ≠ 0 := by
      rw [← hf.2.2.2 u (hUd huU)]; exact hne
    obtain ⟨i, hi⟩ := Set.encard_ne_zero.1 hne'
    have hi' : a i = u := hi
    exact ⟨i, by rw [Set.mem_ofPred_eq, hi']; exact (mem_ball_zero_iff.1 huU).le, hi'⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := hfan.meromorphicOn.extract_zeros_poles h2 h3
  have hlog := MeromorphicOn.extract_zeros_poles_log hg2 hg3
  have hFmem : ∀ u ∈ U, zeroCount a u ≠ 0 → u ∈ h3.toFinset := by
    intro u huU hn
    rw [h3.mem_toFinset, Function.mem_support,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hfan huU, hf.2.2.2 u (hUd huU),
      (hf.finite_setOf_eq (hUd huU)).cast_ncard_eq.symm]
    simpa [zeroCount] using hn
  refine ⟨h3.toFinset, g, hg1, fun z hz ↦ hg2 ⟨z, hz⟩, ?_, hFmem⟩
  have hae : ∀ᵐ z ∂(volume.restrict U), Real.log ‖f z‖ =
      (∑ᶠ u, (fun z ↦ ((MeromorphicOn.divisor f U u : ℤ) : ℝ) * Real.log ‖z - u‖)) z +
        Real.log ‖g z‖ := by
    have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ))
      isOpen_ball.measurableSet hlog
    filter_upwards [this] with z hz
    simpa using hz
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz _
  rw [hz]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := h3.toFinset), Finset.sum_apply]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huU : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain
      (h3.mem_toFinset.1 hu)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfan huU, hf.2.2.2 u (hUd huU), zeroCount,
      (hf.finite_setOf_eq (hUd huU)).cast_ncard_eq.symm]
    simp
  · intro u hu
    rw [Finset.mem_coe, h3.mem_toFinset, Function.mem_support]
    intro h0
    apply hu
    ext x
    simp [h0]

/-- **Local factorization.** If `a` is the zero sequence of `f` and `R < 1`, then on `D(0, R)`,
`log |f| = ∑_{u ∈ F} #{i : a_i = u} log |z − u| + log |g|` a.e., with `F` finite and `g`
holomorphic and zero-free on `D(0, R)`. -/
theorem exists_log_norm_ae_eq_ball {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) {R : ℝ}
    (hR : R < 1) :
    ∃ F : Finset ℂ, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) R)),
        Real.log ‖f z‖ = ∑ u ∈ F, (zeroCount a u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖ := by
  obtain ⟨F, g, h1, h2, h3, -⟩ := exists_log_norm_ae_eq_ball_aux hf hR
  exact ⟨F, g, h1, h2, h3⟩

/-- The right-hand side of the local factorization is locally integrable on `U`. -/
theorem locallyIntegrableOn_factor {U : Set ℂ} (hU : IsOpen U) (F : Finset ℂ) (n : ℂ → ℕ)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, g z ≠ 0) :
    LocallyIntegrableOn (fun z ↦ ∑ u ∈ F, (n u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖) U := by
  have h1 : LocallyIntegrable (fun z ↦ ∑ u ∈ F, (n u : ℝ) * Real.log ‖z - u‖) :=
    locallyIntegrable_finsetSum F fun u _ ↦
      (OC.locallyIntegrable_log_norm_sub u).smul (n u : ℝ)
  have h2 : ContinuousOn (fun z ↦ Real.log ‖g z‖) U :=
    ContinuousOn.log hg.continuousOn.norm fun z hz ↦ norm_ne_zero_iff.2 (hne z hz)
  exact (h1.locallyIntegrableOn U).add (h2.locallyIntegrableOn hU.measurableSet)

end Zeros

/-- **`Δ log |f| = 2π ∑ δ_{a_i}`** weakly on `𝔻` when `a` is the zero sequence of `f`. -/
theorem IsZeroSeqOf.isWeakLaplacian_log_norm {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) :
    IsWeakLaplacian disc (fun z ↦ Real.log ‖f z‖) (zeroMeasure a) := by
  have hfin := hf.finite_norm_le
  refine ⟨?_, fun χ hχ ↦ ?_⟩
  · intro z₀ hz₀
    have hz : ‖z₀‖ < 1 := by simpa using hz₀
    obtain ⟨F, g, hg1, hg2, hae, -⟩ := Zeros.exists_log_norm_ae_eq_ball_aux hf
      (R := (1 + (1 + ‖z₀‖) / 2) / 2) (by linarith)
    have hloc := Zeros.locallyIntegrableOn_factor isOpen_ball F (zeroCount a) hg1 hg2
    have hsub : closedBall (0 : ℂ) ((1 + ‖z₀‖) / 2) ⊆ ball 0 ((1 + (1 + ‖z₀‖) / 2) / 2) :=
      closedBall_subset_ball (by linarith)
    have hint : IntegrableOn (fun z ↦ Real.log ‖f z‖) (closedBall 0 ((1 + ‖z₀‖) / 2)) :=
      (hloc.integrableOn_compact_subset hsub (isCompact_closedBall _ _)).congr_fun_ae
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with z hz using hz.symm)
    exact ⟨ball 0 ((1 + ‖z₀‖) / 2), mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (by simpa using (by linarith : ‖z₀‖ < (1 + ‖z₀‖) / 2))),
      hint.mono_set ball_subset_closedBall⟩
  · obtain ⟨r, hr, hKr⟩ := exists_subset_closedBall_of_subset_disc (isClosed_tsupport _)
      hχ.tsupport_subset
    have hrR : r < (1 + r) / 2 := by linarith
    have hsub : tsupport χ ⊆ ball 0 ((1 + r) / 2) := hKr.trans (closedBall_subset_ball hrR)
    obtain ⟨F, g, hg1, hg2, hae, hF⟩ := Zeros.exists_log_norm_ae_eq_ball_aux hf
      (R := (1 + r) / 2) (by linarith)
    have hΔc : Continuous (Δ χ) := (hχ.laplacian.contDiff (k := 0)).continuous
    have hΔcs : HasCompactSupport (Δ χ) := hχ.laplacian.hasCompactSupport
    have hΔs : tsupport (Δ χ) ⊆ ball 0 ((1 + r) / 2) :=
      (OC.tsupport_laplacian_subset χ).trans hsub
    have hlogint : ∀ u : ℂ, Integrable fun z ↦ Real.log ‖z - u‖ * Δ χ z := fun u ↦
      integrable_mul_of_locallyIntegrableOn (Ω := univ)
        ((OC.locallyIntegrable_log_norm_sub u).locallyIntegrableOn univ) hΔc hΔcs (subset_univ _)
    have hglog : ContinuousOn (fun z ↦ Real.log ‖g z‖) (ball 0 ((1 + r) / 2)) :=
      ContinuousOn.log hg1.continuousOn.norm fun z hz ↦ norm_ne_zero_iff.2 (hg2 z hz)
    have hgint : Integrable fun z ↦ Real.log ‖g z‖ * Δ χ z :=
      integrable_mul_of_locallyIntegrableOn (Ω := ball 0 ((1 + r) / 2))
        (hglog.locallyIntegrableOn isOpen_ball.measurableSet) hΔc hΔcs hΔs
    have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff (k := 2)
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖g z‖)
        (ball 0 ((1 + r) / 2)) := fun z hz ↦ (hg1 z hz).harmonicAt_log_norm (hg2 z hz)
    have h1 : ∫ z, Real.log ‖f z‖ * Δ χ z = ∫ z, (∑ u ∈ F, (zeroCount a u : ℝ) *
        (Real.log ‖z - u‖ * Δ χ z) + Real.log ‖g z‖ * Δ χ z) := by
      refine integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_ball] at hae
      filter_upwards [hae] with z hz
      by_cases hzU : z ∈ ball (0 : ℂ) ((1 + r) / 2)
      · rw [hz hzU, add_mul, Finset.sum_mul]
        simp_rw [mul_assoc]
      · have : Δ χ z = 0 := OC.laplacian_eq_zero_of_notMem_tsupport fun h ↦ hzU (hsub h)
        simp [this]
    rw [h1, integral_add (integrable_finsetSum _ fun u _ ↦ (hlogint u).const_mul _) hgint,
      integral_finsetSum _ fun u _ ↦ (hlogint u).const_mul _,
      OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd isOpen_ball hharm hχ2
        hχ.hasCompactSupport hsub, add_zero,
      Zeros.integral_zeroMeasure_eq_finsum hfin hχ,
      finsum_eq_sum_of_support_subset (s := F), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_const_mul, OC.integral_log_norm_sub_mul_laplacian hχ2 hχ.hasCompactSupport u]
      ring
    · intro u hu
      rw [Function.mem_support] at hu
      have h1 : χ u ≠ 0 := right_ne_zero_of_mul hu
      have h2 : zeroCount a u ≠ 0 := by
        intro h; simp [h] at hu
      exact hF u (hsub (subset_tsupport _ h1)) h2

namespace Zeros

/-! ## §3 The converse -/

/-- **Weyl on `|z| < r`.** On `D(0, r)`, `r < 1`, `v − ∑_{|a_i| ≤ r} log |z − a_i|` is a.e. a
harmonic function. -/
theorem exists_harmonicOnNhd_ae_eq {a : ι → ℂ}
    {v : ℂ → ℝ} (hv : IsWeakLaplacian disc v (zeroMeasure a)) {r : ℝ} (hr : r < 1) {F : Finset ι}
    (hF : ∀ i, i ∈ F ↔ ‖a i‖ ≤ r) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 r) ∧
      ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h z + ∑ i ∈ F, Real.log ‖z - a i‖ := by
  have hsubd : ball (0 : ℂ) r ⊆ disc := ball_subset_ball hr.le
  have hL : LocallyIntegrable fun z ↦ ∑ i ∈ F, Real.log ‖z - a i‖ :=
    locallyIntegrable_finsetSum F fun i _ ↦ OC.locallyIntegrable_log_norm_sub (a i)
  have hwloc : LocallyIntegrableOn (fun z ↦ v z - ∑ i ∈ F, Real.log ‖z - a i‖) (ball 0 r) :=
    (hv.1.mono_set hsubd).sub (hL.locallyIntegrableOn _)
  have hwΔ : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball 0 r →
      ∫ z, (v z - ∑ i ∈ F, Real.log ‖z - a i‖) * Laplacian.laplacian χ z = 0 := by
    intro χ hχ hc hs
    have hΦ : IsTestFunction disc χ := ⟨hχ, hc, hs.trans hsubd⟩
    have hΔc : Continuous (Δ χ) := (hΦ.laplacian.contDiff (k := 0)).continuous
    have hlogint : ∀ i, Integrable fun z ↦ Real.log ‖z - a i‖ * Δ χ z := fun i ↦
      integrable_mul_of_locallyIntegrableOn (Ω := univ)
        ((OC.locallyIntegrable_log_norm_sub (a i)).locallyIntegrableOn univ) hΔc
        hΦ.laplacian.hasCompactSupport (subset_univ _)
    have hvint := integrable_mul_laplacian_of_locallyIntegrableOn hv.1 hΦ
    have hFχ : ∀ i, a i ∈ tsupport χ → i ∈ F := fun i hi ↦
      (hF i).2 (mem_ball_zero_iff.1 (hs hi)).le
    have e1 : ∫ z, v z * Δ χ z = 2 * Real.pi * ∑ i ∈ F, χ (a i) := by
      rw [hv.2 χ hΦ, integral_zeroMeasure_eq_sum hΦ hFχ]
    have e2 : ∀ z, (v z - ∑ i ∈ F, Real.log ‖z - a i‖) * Δ χ z =
        v z * Δ χ z - ∑ i ∈ F, Real.log ‖z - a i‖ * Δ χ z := fun z ↦ by
      rw [sub_mul, Finset.sum_mul]
    simp_rw [e2]
    rw [integral_sub hvint (integrable_finsetSum _ fun i _ ↦ hlogint i), e1,
      integral_finsetSum _ fun i _ ↦ hlogint i]
    simp_rw [OC.integral_log_norm_sub_mul_laplacian (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc]
    rw [← Finset.mul_sum, sub_self]
  obtain ⟨h, hh, hae⟩ := OC.weylLaplacian (ball 0 r) isOpen_ball _ hwloc hwΔ
  refine ⟨h, hh, ?_⟩
  filter_upwards [hae] with z hz
  linarith

/-- `h + ∑_{i ∈ F} log |· − a_i|` is continuous on a set avoiding the points `a_i`, `i ∈ F`. -/
theorem continuousOn_add_sum_log {a : ι → ℂ} {h : ℂ → ℝ} {V : Set ℂ} (F : Finset ι)
    (hh : ContinuousOn h V) (hV : ∀ z ∈ V, ∀ i ∈ F, z ≠ a i) :
    ContinuousOn (fun z ↦ h z + ∑ i ∈ F, Real.log ‖z - a i‖) V :=
  hh.add (continuousOn_finsetSum F fun i hi z hz ↦
    (((continuousAt_id.sub continuousAt_const).norm).log
      (norm_ne_zero_iff.2 (sub_ne_zero.2 (hV z hz i hi)))).continuousWithinAt)

/-- Two local representatives `h + ∑ log |· − a_i|` of the same `v` agree off the points `a_i`. -/
theorem eqOn_harmonic_add_sum_log {a : ι → ℂ} {v h₁ h₂ : ℂ → ℝ} {r : ℝ} {F G : Finset ι}
    (hh₁ : InnerProductSpace.HarmonicOnNhd h₁ (ball 0 r))
    (hh₂ : InnerProductSpace.HarmonicOnNhd h₂ (ball 0 r))
    (hv₁ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖)
    (hv₂ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖) :
    EqOn (fun z ↦ h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖)
      (fun z ↦ h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖) (ball 0 r \ range a) := by
  classical
  set U : Set ℂ := ball 0 r \ ↑((F ∪ G).image a)
  have hUo : IsOpen U := isOpen_ball.sdiff (Finset.finite_toSet _).isClosed
  have hUav : ∀ z ∈ U, ∀ i ∈ F ∪ G, z ≠ a i := fun z hz i hi h ↦
    hz.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, h.symm⟩))
  have hc₁ := continuousOn_add_sum_log (a := a) F (hh₁.continuousOn.mono sdiff_subset)
    fun z hz i hi ↦ hUav z hz i (Finset.mem_union_left _ hi)
  have hc₂ := continuousOn_add_sum_log (a := a) G (hh₂.continuousOn.mono sdiff_subset)
    fun z hz i hi ↦ hUav z hz i (Finset.mem_union_right _ hi)
  have hae : (fun z ↦ h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖) =ᵐ[volume.restrict U]
      fun z ↦ h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hv₁,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hv₂] with z h1 h2
    rw [← h1, ← h2]
  have := Measure.eqOn_open_of_ae_eq hae hUo hc₁ hc₂
  intro z hz
  refine this ⟨hz.1, fun hzF ↦ hz.2 ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hzF)
  exact mem_range_self i

/-- Almost every point of `𝔻` is not a term of the sequence. -/
theorem ae_restrict_disc_notMem_range {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    ∀ᵐ z ∂(volume.restrict disc), z ∉ range a := by
  rw [ae_iff, show {z | ¬z ∉ range a} = range a by ext; simp,
    Measure.restrict_apply' (measurableSet_ball : MeasurableSet disc)]
  exact volume_range_inter_disc hfin

/-- For `ζ ∈ 𝔻`, `ζ` is a term of the sequence iff its multiplicity is positive. -/
theorem zeroCount_ne_zero_iff {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {ζ : ℂ}
    (hζ : ζ ∈ disc) : zeroCount a ζ ≠ 0 ↔ ζ ∈ range a := by
  have hfn : {i | a i = ζ}.Finite := (hfin ‖ζ‖ (by simpa using hζ)).subset fun i hi ↦ by
    have : a i = ζ := hi
    simp [this]
  rw [zeroCount, ← Nat.pos_iff_ne_zero, Set.ncard_pos hfn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi⟩

/-- Radii `1 − 2^{−(m+1)}` increasing to `1`. -/
theorem exists_radii : ∃ r : ℕ → ℝ, (∀ m, r m < 1) ∧ Monotone r ∧
    ∀ x : ℂ, ‖x‖ < 1 → ∃ m, ‖x‖ < r m := by
  refine ⟨fun m ↦ 1 - (2 : ℝ)⁻¹ ^ (m + 1), fun m ↦ ?_, fun m n hmn ↦ ?_, fun x hx ↦ ?_⟩
  · have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    linarith
  · have : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    change 1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 1)
    linarith
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hx) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    exact ⟨m, by linarith⟩

/-- **A representative of `v` continuous off the points `a_i`** (gluing the local representatives
of `exists_harmonicOnNhd_ae_eq`). -/
theorem exists_continuousOn_ae_eq {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {v : ℂ → ℝ} (hv : IsWeakLaplacian disc v (zeroMeasure a)) :
    ∃ w : ℂ → ℝ, w =ᵐ[volume.restrict disc] v ∧ ContinuousOn w (disc \ range a) := by
  classical
  obtain ⟨r, hr1, hrm, hrc⟩ := exists_radii
  have key : ∀ m, ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 (r m)) ∧
      ∀ᵐ z ∂(volume.restrict (ball 0 (r m))),
        v z = h z + ∑ i ∈ (hfin (r m) (hr1 m)).toFinset, Real.log ‖z - a i‖ := fun m ↦
    exists_harmonicOnNhd_ae_eq hv (hr1 m) fun i ↦ by simp
  choose h hh hae using key
  set F : ℕ → Finset ι := fun m ↦ (hfin (r m) (hr1 m)).toFinset with hFdef
  have hFm : ∀ m i, i ∈ F m ↔ ‖a i‖ ≤ r m := fun m i ↦ by simp [hFdef]
  have hex : ∀ z : ℂ, z ∈ disc → ∃ m, ‖z‖ < r m := fun z hz ↦ hrc z (by simpa using hz)
  set w : ℂ → ℝ := fun z ↦ if hz : z ∈ disc then
      h (Nat.find (hex z hz)) z + ∑ i ∈ F (Nat.find (hex z hz)), Real.log ‖z - a i‖ else v z
    with hw
  have step1 : ∀ z ∈ disc, z ∉ range a → ∀ m, ‖z‖ < r m →
      w z = h m z + ∑ i ∈ F m, Real.log ‖z - a i‖ := by
    intro z hz hza m hm
    simp only [hw, hz, ↓reduceDIte]
    have hk : ‖z‖ < r (Nat.find (hex z hz)) := Nat.find_spec (hex z hz)
    have hkm : Nat.find (hex z hz) ≤ m := Nat.find_min' _ hm
    have hsb : ball (0 : ℂ) (r (Nat.find (hex z hz))) ⊆ ball 0 (r m) :=
      ball_subset_ball (hrm hkm)
    exact eqOn_harmonic_add_sum_log (hh _) ((hh m).mono hsb) (hae _)
      (ae_restrict_of_ae_restrict_of_subset hsb (hae m)) ⟨mem_ball_zero_iff.2 hk, hza⟩
  refine ⟨w, ?_, ?_⟩
  · have hnull := ae_restrict_disc_notMem_range hfin
    have hd : disc = ⋃ m, ball (0 : ℂ) (r m) := by
      ext x
      simp only [mem_iUnion, mem_ball_zero_iff]
      exact ⟨fun hx ↦ hrc x hx, fun ⟨m, hm⟩ ↦ hm.trans (hr1 m)⟩
    rw [Filter.EventuallyEq, hd, ae_restrict_iUnion_iff]
    intro m
    have hsb : ball (0 : ℂ) (r m) ⊆ disc := ball_subset_ball (hr1 m).le
    filter_upwards [hae m, ae_restrict_of_ae_restrict_of_subset hsb hnull,
      ae_restrict_mem measurableSet_ball] with z h1 h2 h3
    rw [h1, step1 z (hsb h3) h2 m (mem_ball_zero_iff.1 h3)]
  · intro z hz
    have hza : z ∉ range a := hz.2
    set m := Nat.find (hex z hz.1) with hm
    have hzm : ‖z‖ < r m := Nat.find_spec (hex z hz.1)
    set V : Set ℂ := ball 0 (r m) \ ↑((F m).image a) with hV
    have hVo : IsOpen V := isOpen_ball.sdiff (Finset.finite_toSet _).isClosed
    have hzV : z ∈ V := ⟨mem_ball_zero_iff.2 hzm, fun hzF ↦ hza (by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hzF)
      exact mem_range_self i)⟩
    have hVa : ∀ y ∈ V, ∀ i ∈ F m, y ≠ a i := fun y hy i hi hyi ↦
      hy.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hyi.symm⟩))
    have hcont := continuousOn_add_sum_log (a := a) (F m)
      ((hh m).continuousOn.mono sdiff_subset) hVa
    have heq : w =ᶠ[𝓝 z] fun y ↦ h m y + ∑ i ∈ F m, Real.log ‖y - a i‖ := by
      filter_upwards [hVo.mem_nhds hzV] with y hy
      have hyd : y ∈ disc := ball_subset_ball (hr1 m).le hy.1
      have hya : y ∉ range a := by
        rintro ⟨i, rfl⟩
        exact hy.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i,
          (hFm m i).2 (mem_ball_zero_iff.1 hy.1).le, rfl⟩))
      exact step1 y hyd hya m (mem_ball_zero_iff.1 hy.1)
    exact ((hcont.continuousAt (hVo.mem_nhds hzV)).congr heq.symm).continuousWithinAt

end Zeros

/-- **The converse** (p. 586): if `Δv = 2π ∑ δ_{a_i}` weakly on `𝔻` (in particular
`v ∈ L¹_loc(𝔻)`), where `a_i ∈ 𝔻` has no accumulation point in `𝔻`, then `v = log |g|` a.e. on `𝔻`
for a holomorphic `g` whose zero sequence is `a`. -/
theorem exists_isZeroSeqOf_log_norm_ae_eq {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (zeroMeasure a)) :
    ∃ g : ℂ → ℂ, IsZeroSeqOf g a ∧ ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z := by
  obtain ⟨w, hw, hwc⟩ := Zeros.exists_continuousOn_ae_eq hfin hv
  have hv' : IsWeakLaplacian disc w (zeroMeasure a) := hv.congr_ae hw.symm
  have hsupp := fun ζ (hζ : ζ ∈ disc) ↦ Zeros.zeroCount_ne_zero_iff hfin hζ
  have hIWL : OC.IsWeakLogModulus disc (zeroCount a) w := by
    refine ⟨fun K hK hKc ↦ ?_, hv'.1, ?_, fun χ hχ hc hs ↦ ?_⟩
    · obtain ⟨r, hr, hKr⟩ := exists_subset_closedBall_of_subset_disc hKc.isClosed hK
      refine ((hfin r hr).image a).subset fun ζ hζ ↦ ?_
      obtain ⟨i, rfl⟩ := (hsupp ζ (hK hζ.1)).1 hζ.2
      exact ⟨i, by simpa using hKr hζ.1, rfl⟩
    · have : disc \ Function.support (zeroCount a) = disc \ range a := by
        ext ζ
        simp only [Set.mem_sdiff, Function.mem_support, not_not]
        refine and_congr_right fun hζ ↦ ?_
        have := hsupp ζ hζ
        tauto
      rw [this]
      exact hwc
    · have hΦ : IsTestFunction disc χ := ⟨hχ, hc, hs⟩
      rw [hv'.2 χ hΦ, Zeros.integral_zeroMeasure_eq_finsum hfin hΦ]
  obtain ⟨g, hg1, hg2, hg3⟩ := OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus (c := 0)
    (fun z hz ↦ ⟨(1 + ‖z‖) / 2, by simp at hz ⊢; linarith, fun y hy ↦ by
      simp at hz hy ⊢; linarith⟩) hIWL
  refine ⟨g, ⟨hg1.differentiableOn, ?_, ha, fun z hz ↦ ?_⟩, ?_⟩
  · have hfs := hIWL.finite_support (closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num))
      (isCompact_closedBall _ _)
    obtain ⟨z, hz⟩ := ((infinite_of_mem_nhds (0 : ℂ) (closedBall_mem_nhds 0 one_half_pos)).sdiff
      hfs).nonempty
    have hzd : z ∈ disc := closedBall_subset_ball (by norm_num) hz.1
    have hn : zeroCount a z = 0 := by
      by_contra hne
      exact hz.2 ⟨hz.1, hne⟩
    refine ⟨z, hzd, fun h0 ↦ ?_⟩
    have := hg2 z hzd hn
    rw [h0, norm_zero] at this
    exact (Real.exp_pos _).ne this
  · rw [hg3 z hz]
    have hfn : {i | a i = z}.Finite := (hfin ‖z‖ (by simpa using hz)).subset fun i hi ↦ by
      have : a i = z := hi
      simp [this]
    exact hfn.cast_ncard_eq
  · filter_upwards [hw, Zeros.ae_restrict_disc_notMem_range hfin,
      ae_restrict_mem measurableSet_ball] with z h1 h2 h3
    have hn : zeroCount a z = 0 := by
      by_contra hne
      exact h2 ((hsupp z h3).1 hne)
    rw [hg2 z h3 hn, Real.log_exp, h1]

end BrOC
