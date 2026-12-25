/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.WeakLaplacian

/-!
# The mean-value identity and inequality for `Δu = μ`; Weyl's lemma; Liouville (M02)

See `blueprint/M02_WeakLaplacian.md` §4–§7.  This replaces the pointwise Green decomposition of the
paper (§3.3, p. 576) by radial test functions (README §2.7).

* `twoRadiiKernel r R = ψ_{r,R} = Γ_R − Γ_r`: smooth, `≥ 0`, supported in `B̄(0, R)`,
  `Δψ_{r,R} = η_R − η_r`.
* For **every** `x` with `B̄(x, R) ⊆ Ω`: `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`; in
  particular `r ↦ u * η_r(x)` is nondecreasing.
* `meanValueKernel R = ψ_{0,R} = Γ_R − Γ` (`ℝ≥0∞`-valued, `= ∞` at `0`), and for a.e. `x`:
  `u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)` for all `R` with
  `B̄(x, R) ⊆ Ω` (Lebesgue differentiation and monotone convergence).
* Lower bounds of `ψ_{0,R}` on `B(0, τR)`, `τ < 1`: `≳ |z|^{2−n}` and `≳ ∫_{|z|}^{τR} s^{1−n} ds`
  (`= log(τR/|z|)` when `n = 2`); monotonicity in `R`; limits as `R → ∞`.
* The **mean-value inequality** a.e., in the two forms used later:
  `c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)` (§3.3) and
  `c ∫₀^{τR} μ(B(x,t)) t^{1−n} dt ≤ u * η_R(x) − u(x)` (condition (2) of §3.6).
* **Weyl's lemma** on `E`, the mean-value property of harmonic functions, and **Liouville**:
  a weakly harmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes a.e.

## Implementation notes

* `exists_le_meanValueKernel_lintegral`, case `z = 0`, `n = 1`: instead of the blueprint's double
  use of the master formula for `ψ_{r,R}(z')` with `0 < ‖z'‖ ≤ r`, we prove that `ψ_{r,R}` is
  maximal at the origin (`twoRadiiKernel_le_zero`: derivative in `t = ‖z‖²` is
  `(2σ_n)⁻¹ t^{−n/2} (∫_{B(0,√t)} η_R − ∫_{B(0,√t)} η_r) ≤ 0`), hence
  `meanValueKernel_le_zero`, and use the bound already proved for `z' ≠ 0`.
* `exists_le_meanValueKernel_rpow`: the substitution `s = ‖z‖σ` is replaced by the bound
  `s^{1−n} ≥ (λ‖z‖)^{1−n}` on `[‖z‖, λ‖z‖]`, `λ = τ'/τ`.
* New helpers: `IsWeakLaplacian.mollify_eq_mollify`, `tendsto_fundProfile_sq_atBot`,
  `twoRadiiKernel_le_zero`, `meanValueKernel_le_zero`, `monotone_integral_ball_mollifier`,
  `integral_le_fundSolReg_sub_fundSol`, `ofReal_mul_lintegral_rpow`,
  `ofReal_mul_lintegral_le_meanValueKernel_of_ne`, `apply_eq_zero_of_harmonicOnNhd_of_memLp`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Layer-cake identity (general normed space) -/

/-- **Layer-cake identity** (Tonelli):
`∫₀^ρ μ(B(x,t)) t^{1−n} dt = ∫_{B(x,ρ)} ∫_{|x−y|}^{ρ} s^{1−n} ds dμ(y)`
(for `n = 2` the inner integral is `log(ρ/|x − y|)`). -/
theorem lintegral_measure_ball_mul_rpow_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F] (μ : Measure F) [SFinite μ] (x : F) (ρ : ℝ) :
    ∫⁻ t in Ioo 0 ρ, μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ F : ℝ)) =
      ∫⁻ y in ball x ρ,
        (∫⁻ s in Ioo ‖x - y‖ ρ, ENNReal.ofReal s ^ (1 - (finrank ℝ F : ℝ))) ∂μ := by
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal t ^ (1 - (finrank ℝ F : ℝ))
  have hwm : Measurable w := ENNReal.measurable_ofReal.pow_const _
  set f : ℝ → F → ℝ≥0∞ := fun t y ↦ (ball x t).indicator (fun _ ↦ w t) y with hf
  have hS : MeasurableSet {p : ℝ × F | dist p.2 x < p.1} :=
    measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_snd)
      measurable_fst
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = {p : ℝ × F | dist p.2 x < p.1}.indicator (fun p ↦ w p.1) := by
      ext ⟨t, y⟩
      simp [hf, Set.indicator, mem_ball]
    rw [this]
    exact (hwm.comp measurable_fst).indicator hS
  have h1 : ∀ t, μ (ball x t) * w t = ∫⁻ y, f t y ∂μ := fun t ↦ by
    rw [hf, lintegral_indicator_const measurableSet_ball, mul_comm]
  calc ∫⁻ t in Ioo 0 ρ, μ (ball x t) * w t
      = ∫⁻ t in Ioo 0 ρ, ∫⁻ y, f t y ∂μ := lintegral_congr fun t ↦ h1 t
    _ = ∫⁻ y, ∫⁻ t in Ioo 0 ρ, f t y ∂volume ∂μ :=
        lintegral_lintegral_swap hfm.aemeasurable
    _ = ∫⁻ y, (ball x ρ).indicator
          (fun y ↦ (∫⁻ s in Ioo ‖x - y‖ ρ, w s)) y ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
        have e1 : ∀ t, f t y = (Ioi ‖x - y‖).indicator w t := fun t ↦ by
          simp only [hf, Set.indicator, mem_ball, mem_Ioi, dist_eq_norm, norm_sub_rev y x]
        simp_rw [e1]
        rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_comm, Ioo_inter_Ioi, max_eq_right hnn]
        by_cases hy : y ∈ ball x ρ
        · simp [hy]
        · have : ρ ≤ ‖x - y‖ := by
            simpa [mem_ball, dist_eq_norm, norm_sub_rev y x] using hy
          simp [hy, Ioo_eq_empty (not_lt.2 this)]
    _ = ∫⁻ y in ball x ρ, (∫⁻ s in Ioo ‖x - y‖ ρ, w s) ∂μ := by
        rw [lintegral_indicator measurableSet_ball]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The two-radii kernel `ψ_{r,R}` -/

/-- `ψ_{r,R} = Γ_R − Γ_r`, with `Δψ_{r,R} = η_R − η_r`. -/
def twoRadiiKernel (r R : ℝ) (z : E) : ℝ :=
  fundSolReg R z - fundSolReg r z

theorem contDiff_twoRadiiKernel (r R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (twoRadiiKernel (E := E) r R) :=
  (contDiff_fundSolReg R).sub (contDiff_fundSolReg r)

theorem laplacian_twoRadiiKernel [Nontrivial E] (r R : ℝ) (z : E) :
    Δ (twoRadiiKernel (E := E) r R) z = mollifier R z - mollifier r z := by
  have h : twoRadiiKernel (E := E) r R = fundSolReg R - fundSolReg r := rfl
  have h2 : ∀ ε : ℝ, ContDiffAt ℝ 2 (fundSolReg (E := E) ε) z := fun ε ↦
    (contDiff_fundSolReg ε).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  rw [h, (h2 R).laplacian_sub (h2 r), laplacian_fundSolReg, laplacian_fundSolReg]

theorem twoRadiiKernel_nonneg [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    0 ≤ twoRadiiKernel r R z :=
  sub_nonneg.2 (fundSolReg_mono hr hrR z)

theorem twoRadiiKernel_eq_zero [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {z : E}
    (hz : R ≤ ‖z‖) : twoRadiiKernel r R z = 0 := by
  unfold twoRadiiKernel
  rw [fundSolReg_eq_fundSol (hr.trans_le hrR) hz, fundSolReg_eq_fundSol hr (hrR.trans hz),
    sub_self]

theorem tsupport_twoRadiiKernel_subset [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    tsupport (twoRadiiKernel (E := E) r R) ⊆ closedBall 0 R := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  by_contra hzR
  rw [mem_closedBall, dist_zero_right, not_le] at hzR
  exact hz (twoRadiiKernel_eq_zero hr hrR hzR.le)

/-- `ψ_{r,R}` increases as `r` decreases. -/
theorem twoRadiiKernel_anti [Nontrivial E] {r r' R : ℝ} (hr' : 0 < r') (hr'r : r' ≤ r) (z : E) :
    twoRadiiKernel r R z ≤ twoRadiiKernel r' R z := by
  unfold twoRadiiKernel
  linarith [fundSolReg_mono hr' hr'r z]

/-- For `r ≤ ‖z‖`, `ψ_{r,R}(z) = Γ_R(z) − Γ(z)`. -/
theorem twoRadiiKernel_eq_of_le [Nontrivial E] {r R : ℝ} (hr : 0 < r) {z : E} (hz : r ≤ ‖z‖) :
    twoRadiiKernel r R z = fundSolReg R z - fundSol z := by
  unfold twoRadiiKernel
  rw [fundSolReg_eq_fundSol hr hz]

/-! ## The two-radii identity (every `x`) -/

variable {Ω : Set E} {u : E → ℝ} {μ : Measure E}

/-- **Mollified Green identity**: if `Δu = μ` weakly on `Ω`, `0 < r ≤ R` and `B̄(x, R) ⊆ Ω`,
then `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`, for every such `x`. -/
theorem IsWeakLaplacian.mollify_sub_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u μ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify R u x - mollify r u x = ∫ y, twoRadiiKernel r R (x - y) ∂μ := by
  have hΦ := isTestFunction_comp_sub_left (contDiff_twoRadiiKernel (E := E) r R)
    (tsupport_twoRadiiKernel_subset hr hrR) hx
  have h1 := h.2 _ hΦ
  simp_rw [laplacian_comp_sub_left, laplacian_twoRadiiKernel] at h1
  rw [← h1]
  have hR0 : 0 < R := hr.trans_le hrR
  have hu : IntegrableOn u (closedBall x R) :=
    h.1.integrableOn_compact_subset hx (isCompact_closedBall x R)
  have hu' : IntegrableOn u (closedBall x r) :=
    hu.mono_set (closedBall_subset_closedBall hrR)
  have i1 := integrable_mollifier_mul hR0 hu
  have i2 := integrable_mollifier_mul hr hu'
  simp_rw [mul_sub]
  rw [integral_sub ((i1.congr (ae_of_all _ fun y ↦ mul_comm _ _))) (i2.congr (ae_of_all _ fun y ↦
    mul_comm _ _))]
  simp only [mollify, mul_comm]

/-- The same identity in `ℝ≥0∞` (the kernel is nonnegative and `μ`-integrable). -/
theorem IsWeakLaplacian.ofReal_mollify_sub_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u μ)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {x : E}
    (hx : closedBall x R ⊆ Ω) :
    ENNReal.ofReal (mollify R u x - mollify r u x) =
      ∫⁻ y, ENNReal.ofReal (twoRadiiKernel r R (x - y)) ∂μ := by
  rw [h.mollify_sub_mollify hr hrR hx]
  have hΦ := isTestFunction_comp_sub_left (contDiff_twoRadiiKernel (E := E) r R)
    (tsupport_twoRadiiKernel_subset hr hrR) hx
  exact ofReal_integral_eq_lintegral_ofReal (hΦ.integrable hμ)
    (ae_of_all _ fun y ↦ twoRadiiKernel_nonneg hr hrR _)

/-- `r ↦ u * η_r(x)` is nondecreasing on `(0, R]` when `Δu = μ ≥ 0` and `B̄(x, R) ⊆ Ω`. -/
theorem IsWeakLaplacian.mollify_mono [Nontrivial E] (h : IsWeakLaplacian Ω u μ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify r u x ≤ mollify R u x := by
  have := h.mollify_sub_mollify hr hrR hx
  have h0 : 0 ≤ ∫ y, twoRadiiKernel r R (x - y) ∂μ :=
    integral_nonneg fun y ↦ twoRadiiKernel_nonneg hr hrR _
  linarith

/-- For a weakly harmonic `u`, `u * η_r(x) = u * η_R(x)` whenever `0 < r ≤ R` and `B̄(x, R) ⊆ Ω`. -/
theorem IsWeakLaplacian.mollify_eq_of_zero [Nontrivial E] (h : IsWeakLaplacian Ω u 0) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify r u x = mollify R u x := by
  have := h.mollify_sub_mollify hr hrR hx
  rw [integral_zero_measure] at this
  linarith

/-- For a weakly harmonic `u`, `u * η_a(x) = u * η_b(x)` whenever both closed balls `B̄(x, a)`,
`B̄(x, b)` lie in `Ω`. -/
theorem IsWeakLaplacian.mollify_eq_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u 0) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {x : E} (hxa : closedBall x a ⊆ Ω) (hxb : closedBall x b ⊆ Ω) :
    mollify a u x = mollify b u x := by
  rcases le_total a b with hab | hab
  · exact h.mollify_eq_of_zero ha hab hxb
  · exact (h.mollify_eq_of_zero hb hab hxa).symm

/-! ## The kernel `ψ_{0,R} = Γ_R − Γ` -/

/-- `ψ_{0,R} = sup_{0 < r ≤ R} ψ_{r,R} = lim_{r → 0⁺} ψ_{r,R}`, an `ℝ≥0∞`-valued kernel.  It equals
`Γ_R − Γ` off the origin (`meanValueKernel_of_ne`) and `∞` at the origin when `n ≥ 2`
(`meanValueKernel_zero`). -/
def meanValueKernel (R : ℝ) (z : E) : ℝ≥0∞ :=
  ⨆ r ∈ Ioc 0 R, ENNReal.ofReal (twoRadiiKernel r R z)

theorem ofReal_twoRadiiKernel_le_meanValueKernel {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    ENNReal.ofReal (twoRadiiKernel r R z) ≤ meanValueKernel R z :=
  le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 R) ↦ ENNReal.ofReal (twoRadiiKernel r R z)) r ⟨hr, hrR⟩

/-- The supremum defining `ψ_{0,R}` is attained along `r_k = R/(k+1)`. -/
theorem iSup_ofReal_twoRadiiKernel_eq [Nontrivial E] {R : ℝ} (hR : 0 < R) (z : E) :
    ⨆ k : ℕ, ENNReal.ofReal (twoRadiiKernel (R / (k + 1)) R z) = meanValueKernel R z := by
  apply le_antisymm
  · refine iSup_le fun k ↦ ofReal_twoRadiiKernel_le_meanValueKernel (by positivity) ?_ z
    exact div_le_self hR.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  · refine iSup₂_le fun r hr ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (R / r)
    refine le_iSup_of_le k (ENNReal.ofReal_le_ofReal (twoRadiiKernel_anti (by positivity) ?_ z))
    have h1 := (div_lt_iff₀ hr.1).1 hk
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hr.1]

/-- Value at the origin by continuity: if `a ≤ ψ_{r,R}(z)` whenever `0 < ‖z‖ ≤ r`, then
`a ≤ ψ_{r,R}(0)`. -/
theorem le_twoRadiiKernel_zero [Nontrivial E] {r R a : ℝ} (hr : 0 < r)
    (h : ∀ z : E, z ≠ 0 → ‖z‖ ≤ r → a ≤ twoRadiiKernel r R z) :
    a ≤ twoRadiiKernel r R (0 : E) := by
  have hc : Continuous (twoRadiiKernel (E := E) r R) := (contDiff_twoRadiiKernel r R).continuous
  refine ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[≠] (0 : E)) _) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : E) hr)]
    with z hz hz2
  exact h z hz (by simpa using hz2)

theorem meanValueKernel_of_ne [Nontrivial E] {R : ℝ} (hR : 0 < R) {z : E} (hz : z ≠ 0) :
    meanValueKernel R z = ENNReal.ofReal (fundSolReg R z - fundSol z) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
    unfold twoRadiiKernel
    linarith [fundSol_le_fundSolReg hr.1 hz]
  · have hr0 : 0 < min R ‖z‖ := lt_min hR (norm_pos_iff.2 hz)
    have := ofReal_twoRadiiKernel_le_meanValueKernel hr0 (min_le_left R ‖z‖) z
    rwa [twoRadiiKernel_eq_of_le hr0 (min_le_right _ _)] at this

/-- `G(r²) → −∞` as `r → 0⁺` for `n ≥ 2`. -/
theorem tendsto_fundProfile_sq_atBot (hn : 2 ≤ finrank ℝ E) :
    Tendsto (fun r : ℝ ↦ fundProfile E (r ^ 2)) (𝓝[>] 0) atBot := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hσ := sphereArea_pos (E := E)
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using pow_pos hr 2
  unfold fundProfile
  by_cases h2 : finrank ℝ E = 2
  · simp only [h2, ite_true]
    exact (Real.tendsto_log_nhdsGT_zero.comp hsq).atBot_div_const (by positivity)
  · simp only [h2, ite_false]
    have h3 : (2 : ℝ) < finrank ℝ E := by
      have : 3 ≤ finrank ℝ E := by omega
      exact_mod_cast this
    have h4 := (tendsto_rpow_neg_nhdsGT_zero (y := 1 - (finrank ℝ E : ℝ) / 2) (by linarith)).comp
      hsq
    exact (tendsto_neg_atTop_atBot.comp h4).atBot_div_const
      (mul_pos (by linarith) hσ)

theorem meanValueKernel_zero (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    meanValueKernel R (0 : E) = ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  refine ENNReal.eq_top_of_forall_nnreal_le fun b ↦ ?_
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ∈ Ioc 0 R ∧ fundProfile E (r ^ 2) ≤ fundSolReg R (0 : E) - b := by
    filter_upwards [Ioc_mem_nhdsGT hR,
      (tendsto_fundProfile_sq_atBot (E := E) hn).eventually_le_atBot _] with r h1 h2 using ⟨h1, h2⟩
  obtain ⟨r, ⟨hr1, hr2⟩, h⟩ := hev.exists
  refine le_trans ?_ (ofReal_twoRadiiKernel_le_meanValueKernel hr1 hr2 0)
  have h1 := fundSolReg_le (E := E) (x := 0) (ε := r) (by simp [hr1.le])
  have h2 : (b : ℝ) ≤ twoRadiiKernel r R (0 : E) := by
    unfold twoRadiiKernel
    linarith
  calc (b : ℝ≥0∞) = ENNReal.ofReal b := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

theorem meanValueKernel_eq_zero [Nontrivial E] {R : ℝ} {z : E} (hz : R ≤ ‖z‖) :
    meanValueKernel R z = 0 := by
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
  rw [twoRadiiKernel_eq_zero hr.1 hr.2 hz]
  simp

theorem measurable_meanValueKernel (R : ℝ) : Measurable (meanValueKernel (E := E) R) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_biSup fun r _ ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp (contDiff_twoRadiiKernel r R).continuous

/-- `ψ_{r,R}(z) ↑ ψ_{0,R}(z)` as `r ↓ 0`, for every `z` (including `z = 0`). -/
theorem tendsto_ofReal_twoRadiiKernel [Nontrivial E] {R : ℝ} (hR : 0 < R) (z : E) :
    Tendsto (fun r ↦ ENNReal.ofReal (twoRadiiKernel r R z)) (𝓝[>] 0)
      (𝓝 (meanValueKernel R z)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨r₀, h⟩ := lt_iSup_iff.1 hb
    obtain ⟨hr₀, hb'⟩ := lt_iSup_iff.1 h
    filter_upwards [Ioc_mem_nhdsGT hr₀.1] with r hr
    exact hb'.trans_le (ENNReal.ofReal_le_ofReal (twoRadiiKernel_anti hr.1 hr.2 z))
  · intro b hb
    filter_upwards [Ioc_mem_nhdsGT hR] with r hr
    exact lt_of_le_of_lt (ofReal_twoRadiiKernel_le_meanValueKernel hr.1 hr.2 z) hb

/-- `ψ_{0,R}` is nondecreasing in `R`. -/
theorem meanValueKernel_mono [Nontrivial E] {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') (z : E) :
    meanValueKernel R z ≤ meanValueKernel R' z := by
  refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ⟨hr.1, hr.2.trans hRR'⟩
    (ENNReal.ofReal_le_ofReal ?_)
  unfold twoRadiiKernel
  linarith [fundSolReg_mono hR hRR' z]

/-- `ψ_{r,R}` is maximal at the origin (it is radially nonincreasing: its derivative in
`t = ‖z‖²` is `(2σ_n)⁻¹ t^{−n/2} (∫_{B(0,√t)} η_R − ∫_{B(0,√t)} η_r) ≤ 0`). -/
theorem twoRadiiKernel_le_zero [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    twoRadiiKernel r R z ≤ twoRadiiKernel r R (0 : E) := by
  set H : ℝ → ℝ := fun t ↦ fundSolRegProfile E R t - fundSolRegProfile E r t with hH
  have hHc : ContDiff ℝ (⊤ : ℕ∞) H :=
    (contDiff_fundSolRegProfile R).sub (contDiff_fundSolRegProfile r)
  have hHd : Differentiable ℝ H := hHc.differentiable (by simp)
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)), deriv H t ≤ 0 := by
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    have hd : deriv H t = deriv (fundSolRegProfile E R) t - deriv (fundSolRegProfile E r) t :=
      deriv_sub ((contDiff_fundSolRegProfile (E := E) R).differentiable (by simp) t)
        ((contDiff_fundSolRegProfile (E := E) r).differentiable (by simp) t)
    rw [hd, deriv_fundSolRegProfile, deriv_fundSolRegProfile,
      radialAvg_mollifierProfile_eq R ht', radialAvg_mollifierProfile_eq r ht', ← mul_sub]
    refine mul_nonpos_of_nonneg_of_nonpos (by have := sphereArea_pos (E := E); positivity) ?_
    · have := integral_ball_mollifier_antitone (E := E) hr hrR √t
      linarith
  have hanti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hHc.continuous.continuousOn hHd.differentiableOn
      hderiv
  have h0 : twoRadiiKernel r R (0 : E) = H 0 := by simp [twoRadiiKernel, fundSolReg, hH]
  have hz : twoRadiiKernel r R z = H (‖z‖ ^ 2) := rfl
  rw [h0, hz]
  exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 (sq_nonneg _)) (sq_nonneg _)

/-- `ψ_{0,R}` is maximal at the origin. -/
theorem meanValueKernel_le_zero [Nontrivial E] (R : ℝ) (z : E) :
    meanValueKernel R z ≤ meanValueKernel R (0 : E) :=
  iSup₂_mono fun _ hr ↦ ENNReal.ofReal_le_ofReal (twoRadiiKernel_le_zero hr.1 hr.2 z)

/-- The ball mass `s ↦ ∫_{B(0,s)} η_R` is monotone. -/
theorem monotone_integral_ball_mollifier {R : ℝ} (hR : 0 < R) :
    Monotone fun s : ℝ ↦ ∫ y in ball (0 : E) s, mollifier R y := by
  intro s s' hss'
  have hint : Integrable (mollifier (E := E) R) :=
    (contDiff_mollifier R).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hR)
  exact setIntegral_mono_set hint.integrableOn (ae_of_all _ fun y ↦ mollifier_nonneg hR.le y)
    (ae_of_all _ (ball_subset_ball hss'))

/-- Real form of the lower bound for `Γ_R − Γ`: for `τ < 1`, `‖z‖ < τR`, `z ≠ 0`,
`σ⁻¹ (1 − m_1(τ)) ∫_{‖z‖}^{τR} s^{1−n} ds ≤ Γ_R(z) − Γ(z)`. -/
theorem integral_le_fundSolReg_sub_fundSol [Nontrivial E] {τ R : ℝ} (hτ : τ < 1) (hR : 0 < R)
    {z : E} (hz : z ≠ 0) (hzτ : ‖z‖ < τ * R) :
    (sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y) *
        ∫ s in ‖z‖..τ * R, s ^ (1 - (finrank ℝ E : ℝ)) ≤ fundSolReg R z - fundSol z := by
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hbR : τ * R ≤ R := by nlinarith
  set a := ‖z‖
  set b := τ * R with hbdef
  set p : ℝ := 1 - (finrank ℝ E : ℝ)
  set m : ℝ → ℝ := fun s ↦ ∫ y in ball (0 : E) s, mollifier R y with hm
  set f : ℝ → ℝ := fun s ↦ s ^ p * (1 - m s)
  have hmono : Monotone m := monotone_integral_ball_mollifier hR
  have hcont : ∀ u v : ℝ, 0 < u → u ≤ v → ContinuousOn (fun s : ℝ ↦ s ^ p) (uIcc u v) := by
    intro u v hu huv
    rw [uIcc_of_le huv]
    exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by
      have := hs.1
      exact (hu.trans_le this).ne')
  have hfi : ∀ u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable f volume u v := by
    intro u v hu huv
    have h1 : IntervalIntegrable (fun s ↦ 1 - m s) volume u v :=
      (Antitone.intervalIntegrable (fun s s' hss' ↦ by
        have := hmono hss'
        change 1 - m s' ≤ 1 - m s
        linarith))
    exact h1.continuousOn_mul (hcont u v hu huv)
  rw [fundSolReg_sub_fundSol_eq hR hz]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hfi a b ha hzτ.le)
    (hfi b R (ha.trans hzτ) hbR)
  have hnn : 0 ≤ ∫ s in b..R, f s := by
    refine intervalIntegral.integral_nonneg hbR fun s hs ↦ ?_
    refine mul_nonneg (Real.rpow_nonneg (by have := hs.1; linarith [ha.trans hzτ]) _) ?_
    have := integral_ball_mollifier_le_one (E := E) hR s
    simp only [hm]
    linarith
  have hlow : ((1 - ∫ y in ball (0 : E) τ, mollifier 1 y) * ∫ s in a..b, s ^ p) ≤
      ∫ s in a..b, f s := by
    rw [mul_comm, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hzτ.le ?_ (hfi a b ha hzτ.le) fun s hs ↦ ?_
    · exact ((hcont a b ha hzτ.le).intervalIntegrable).mul_const _
    · have hs0 : 0 < s := ha.trans_le hs.1
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs0.le _)
      have h1 : m s ≤ m b := hmono hs.2
      have h2 : m b = ∫ y in ball (0 : E) τ, mollifier 1 y := by
        simp only [hm, hbdef, mul_comm τ R]
        exact integral_ball_mollifier_scale hR τ
      linarith
  have hσ := sphereArea_pos (E := E)
  calc (sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y) * ∫ s in a..b, s ^ p
      = (sphereArea E)⁻¹ * ((1 - ∫ y in ball (0 : E) τ, mollifier 1 y) * ∫ s in a..b, s ^ p) := by
        ring
    _ ≤ (sphereArea E)⁻¹ * ∫ s in a..R, f s := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ.le)
        rw [← hsplit]
        linarith
    _ = _ := rfl

/-- Conversion of a power integral to `ℝ≥0∞`: for `0 < a ≤ b`, `c ≥ 0`,
`ofReal c * ∫⁻_{(a,b)} (ofReal s)^p = ofReal (c ∫_a^b s^p ds)`. -/
theorem ofReal_mul_lintegral_rpow {a b c p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal c * ∫⁻ s in Ioo a b, ENNReal.ofReal s ^ p =
      ENNReal.ofReal (c * ∫ s in a..b, s ^ p) := by
  have h1 : ∫⁻ s in Ioo a b, ENNReal.ofReal s ^ p = ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ p) :=
    setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      ENNReal.ofReal_rpow_of_pos (ha.trans hs.1)
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p) (Icc a b) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ha.trans_le hs.1).ne'
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioo a b) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      Real.rpow_nonneg (ha.trans hs.1).le _),
    ← ENNReal.ofReal_mul hc, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- The lower bound of `exists_le_meanValueKernel_lintegral` away from the origin. -/
theorem ofReal_mul_lintegral_le_meanValueKernel_of_ne [Nontrivial E] {τ R : ℝ} (hτ : τ < 1)
    (hR : 0 < R) {z : E} (hz : z ≠ 0) (hzτ : ‖z‖ < τ * R) :
    ENNReal.ofReal ((sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y)) *
        ∫⁻ s in Ioo ‖z‖ (τ * R), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) ≤
      meanValueKernel R z := by
  have hc : 0 ≤ (sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y) :=
    mul_nonneg (inv_nonneg.2 sphereArea_pos.le)
      (sub_nonneg.2 (integral_ball_mollifier_one_lt_one hτ).le)
  rw [ofReal_mul_lintegral_rpow (norm_pos_iff.2 hz) hzτ.le hc, meanValueKernel_of_ne hR hz]
  exact ENNReal.ofReal_le_ofReal (integral_le_fundSolReg_sub_fundSol hτ hR hz hzτ)

/-- Lower bound in the form of condition (2): for `τ < 1` there is `c > 0` with
`c ∫_{|z|}^{τR} s^{1−n} ds ≤ ψ_{0,R}(z)` for `|z| < τR` (for `n = 2` the integral is
`log(τR/|z|)`; for `z = 0` and `n ≥ 2` both sides are `∞`; for `τ ≤ 0` there is no such `z`). -/
theorem exists_le_meanValueKernel_lintegral [Nontrivial E] {τ : ℝ} (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ < τ * R →
      ENNReal.ofReal c * ∫⁻ s in Ioo ‖z‖ (τ * R), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) ≤
        meanValueKernel R z := by
  have hcpos : 0 < (sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y) :=
    mul_pos (inv_pos.2 sphereArea_pos) (sub_pos.2 (integral_ball_mollifier_one_lt_one hτ1))
  refine ⟨_, hcpos, fun R hR z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    have hτR : 0 < τ * R := by simpa using hz
    by_cases hn : 2 ≤ finrank ℝ E
    · rw [meanValueKernel_zero hn hR]
      exact le_top
    · have hn1 : finrank ℝ E = 1 := by
        have := Module.finrank_pos (R := ℝ) (M := E)
        omega
      have hexp : (1 - (finrank ℝ E : ℝ)) = 0 := by rw [hn1]; simp
      have hI : ∀ ρ : ℝ, ∫⁻ s in Ioo ρ (τ * R), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) =
          ENNReal.ofReal (τ * R - ρ) := fun ρ ↦ by
        rw [hexp]
        simp [Real.volume_Ioo]
      have key : ∀ ρ : ℝ, 0 < ρ → ρ < τ * R →
          ENNReal.ofReal ((sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y)) *
            ENNReal.ofReal (τ * R - ρ) ≤ meanValueKernel R (0 : E) := by
        intro ρ hρ hρτ
        obtain ⟨z', hz'⟩ := exists_norm_eq E hρ.le
        have hz'0 : z' ≠ 0 := by
          rintro rfl
          simp at hz'
          linarith
        have := ofReal_mul_lintegral_le_meanValueKernel_of_ne hτ1 hR hz'0 (by rwa [hz'])
        rw [hz', hI] at this
        exact this.trans (meanValueKernel_le_zero R z')
      rw [norm_zero, hI, sub_zero]
      refine le_of_tendsto (f := fun ρ : ℝ ↦ ENNReal.ofReal
        ((sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y)) *
          ENNReal.ofReal (τ * R - ρ)) ?_ ?_ (x := 𝓝[>] (0 : ℝ))
      · refine Tendsto.mono_left ?_ (nhdsWithin_le_nhds (a := (0 : ℝ)))
        have hcont : Continuous fun ρ : ℝ ↦ ENNReal.ofReal
            ((sphereArea E)⁻¹ * (1 - ∫ y in ball (0 : E) τ, mollifier 1 y)) *
              ENNReal.ofReal (τ * R - ρ) :=
          (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
            (ENNReal.continuous_ofReal.comp (by fun_prop))
        simpa using hcont.tendsto 0
      · filter_upwards [Ioo_mem_nhdsGT hτR] with ρ hρ using key ρ hρ.1 hρ.2
  · exact ofReal_mul_lintegral_le_meanValueKernel_of_ne hτ1 hR hz0 hz

/-- Lower bound in the form of §3.3: for `0 < τ < 1` there is `c > 0` with
`c |z|^{2−n} ≤ ψ_{0,R}(z)` for `|z| < τR` (`|z|^{2−n} = 1` when `n = 2`). -/
theorem exists_le_meanValueKernel_rpow [Nontrivial E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ < τ * R →
      ENNReal.ofReal c * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ)) ≤ meanValueKernel R z := by
  obtain ⟨c', hc', hcR⟩ := exists_le_meanValueKernel_lintegral (E := E) (τ := (1 + τ) / 2)
    (by linarith)
  set τ' : ℝ := (1 + τ) / 2 with hτ'
  set lam : ℝ := τ' / τ with hlam
  have hlam1 : 1 < lam := (one_lt_div hτ0).2 (by linarith)
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    exact_mod_cast this
  set p : ℝ := 1 - (finrank ℝ E : ℝ) with hp
  have hp0 : p ≤ 0 := by linarith
  have hlam0 : 0 < lam := by linarith
  refine ⟨c' * (lam ^ p * (lam - 1)), mul_pos hc' (mul_pos (Real.rpow_pos_of_pos hlam0 _)
    (by linarith)), fun R hR z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hn : 2 ≤ finrank ℝ E
    · rw [meanValueKernel_zero hn hR]
      exact le_top
    · have hn1' : finrank ℝ E = 1 := by
        have := Module.finrank_pos (R := ℝ) (M := E)
        omega
      simp [hn1']
  · have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
    set a := ‖z‖ with ha_def
    have hlt : lam * a ≤ τ' * R := by
      have : lam * a < lam * (τ * R) := mul_lt_mul_of_pos_left hz hlam0
      have h2 : lam * (τ * R) = τ' * R := by
        rw [hlam]
        field_simp
      linarith
    have hz' : a < τ' * R := by nlinarith
    refine le_trans ?_ (hcR R hR z hz')
    have hI : ENNReal.ofReal (lam * a) ^ p * ENNReal.ofReal (lam * a - a) ≤
        ∫⁻ s in Ioo a (τ' * R), ENNReal.ofReal s ^ p := by
      calc ENNReal.ofReal (lam * a) ^ p * ENNReal.ofReal (lam * a - a)
          = ∫⁻ _ in Ioo a (lam * a), ENNReal.ofReal (lam * a) ^ p := by
            rw [setLIntegral_const, Real.volume_Ioo]
        _ ≤ ∫⁻ s in Ioo a (lam * a), ENNReal.ofReal s ^ p :=
            setLIntegral_mono (ENNReal.measurable_ofReal.pow_const _) fun s hs ↦
              ennreal_rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hs.2.le) hp0
        _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right hlt)
    have hreal : c' * (lam ^ p * (lam - 1)) * a ^ (2 - (finrank ℝ E : ℝ)) =
        c' * ((lam * a) ^ p * (lam * a - a)) := by
      have e1 : a ^ (2 - (finrank ℝ E : ℝ)) = a ^ p * a := by
        rw [show (2 - (finrank ℝ E : ℝ)) = p + 1 by rw [hp]; ring, Real.rpow_add ha,
          Real.rpow_one]
      rw [e1, Real.mul_rpow hlam0.le ha.le]
      ring
    calc ENNReal.ofReal (c' * (lam ^ p * (lam - 1))) * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ))
        = ENNReal.ofReal (c' * ((lam * a) ^ p * (lam * a - a))) := by
          rw [← hreal, ← ofReal_norm, ← ha_def, ENNReal.ofReal_rpow_of_pos ha,
            ← ENNReal.ofReal_mul (mul_pos hc' (mul_pos (Real.rpow_pos_of_pos hlam0 _)
              (by linarith))).le]
      _ = ENNReal.ofReal c' * (ENNReal.ofReal (lam * a) ^ p * ENNReal.ofReal (lam * a - a)) := by
          rw [ENNReal.ofReal_mul hc'.le, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
            ENNReal.ofReal_rpow_of_pos (by positivity)]
      _ ≤ _ := by gcongr

/-- For `n ≥ 3`, `ψ_{0,R}(z) → −Γ(z) = |z|^{2−n}/((n − 2)σ_n)` as `R → ∞`. -/
theorem tendsto_meanValueKernel_atTop_of_three_le (hn : 3 ≤ finrank ℝ E) {z : E} (hz : z ≠ 0) :
    Tendsto (fun R ↦ meanValueKernel R z) atTop (𝓝 (ENNReal.ofReal (-fundSol z))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hn2 : finrank ℝ E ≠ 2 := by omega
  have hn : (2 : ℝ) < finrank ℝ E := by
    have : 3 ≤ finrank ℝ E := hn
    exact_mod_cast this
  have h1 : Tendsto (fun R : ℝ ↦ R ^ (2 - (finrank ℝ E : ℝ))) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := (finrank ℝ E : ℝ) - 2) (by linarith)
    simpa using this
  have h2 : Tendsto (fun R : ℝ ↦ fundSolReg (E := E) 1 (R⁻¹ • z)) atTop
      (𝓝 (fundSolReg (E := E) 1 0)) := by
    have hw : Tendsto (fun R : ℝ ↦ R⁻¹ • z) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const z
    exact ((contDiff_fundSolReg (E := E) 1).continuous.tendsto 0).comp hw
  have h3 : Tendsto (fun R : ℝ ↦ R ^ (2 - (finrank ℝ E : ℝ)) * fundSolReg (E := E) 1 (R⁻¹ • z) -
      fundSol z) atTop (𝓝 (-fundSol z)) := by
    simpa using (h1.mul h2).sub_const (fundSol z)
  have h4 : ∀ᶠ R in atTop, R ^ (2 - (finrank ℝ E : ℝ)) * fundSolReg (E := E) 1 (R⁻¹ • z) -
      fundSol z = fundSolReg R z - fundSol z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have e1 := fundSolReg_sub_fundSol_smul hR hz
    have e2 : fundSol (R⁻¹ • z) = (R⁻¹) ^ (2 - (finrank ℝ E : ℝ)) * fundSol z :=
      fundSol_smul_of_ne_two hn2 (inv_pos.2 hR) z
    have e3 : R ^ (2 - (finrank ℝ E : ℝ)) * (R⁻¹) ^ (2 - (finrank ℝ E : ℝ)) = 1 := by
      rw [← Real.mul_rpow hR.le (inv_nonneg.2 hR.le), mul_inv_cancel₀ hR.ne', Real.one_rpow]
    rw [e1, mul_sub, e2, ← mul_assoc, e3, one_mul]
  have h5 : Tendsto (fun R ↦ ENNReal.ofReal (fundSolReg R z - fundSol z)) atTop
      (𝓝 (ENNReal.ofReal (-fundSol z))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h3.congr' h4)
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (meanValueKernel_of_ne hR hz).symm

/-- For `n = 2`, `ψ_{0,R}(z) → ∞` as `R → ∞`. -/
theorem tendsto_meanValueKernel_atTop_of_eq_two (hn : finrank ℝ E = 2) (z : E) :
    Tendsto (fun R ↦ meanValueKernel R z) atTop (𝓝 ∞) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  by_cases hz : z = 0
  · subst hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (meanValueKernel_zero (by omega) hR).symm
  · obtain ⟨c, hc, hcR⟩ := exists_le_meanValueKernel_lintegral (E := E) (τ := 1 / 2) (by norm_num)
    have ha : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hexp : (1 - (finrank ℝ E : ℝ)) = -1 := by rw [hn]; norm_num
    have hlog : Tendsto (fun R : ℝ ↦ c * Real.log (1 / 2 * R / ‖z‖)) atTop atTop := by
      refine Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp ?_)
      exact (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const ha
    have hmono : ∀ᶠ R in atTop, ENNReal.ofReal (c * Real.log (1 / 2 * R / ‖z‖)) ≤
        meanValueKernel R z := by
      filter_upwards [eventually_gt_atTop (2 * ‖z‖)] with R hR
      have hR0 : 0 < R := by linarith
      have hzτ : ‖z‖ < 1 / 2 * R := by linarith
      refine le_trans ?_ (hcR R hR0 z hzτ)
      rw [ofReal_mul_lintegral_rpow ha hzτ.le hc.le, hexp]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      congr 1
      simp_rw [Real.rpow_neg_one]
      rw [integral_inv_of_pos ha (by linarith)]
    have h1 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (c * Real.log (1 / 2 * R / ‖z‖))) atTop
        (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp hlog
    exact tendsto_nhds_top_mono h1 hmono

/-! ## The a.e. mean-value identity -/

/-- **Mean-value identity.**  If `Δu = μ` weakly on `Ω` (`μ` finite on the compact subsets of
`Ω`), then for a.e. `x` and every `R > 0` with `B̄(x, R) ⊆ Ω`:
`u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)`.
(The exceptional set is the set of non-Lebesgue points of `u`; it does not depend on `R`.) -/
theorem IsWeakLaplacian.ae_mollify_sub_eq_lintegral [Nontrivial E] (h : IsWeakLaplacian Ω u μ)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) :
    ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
      u x ≤ mollify R u x ∧
        ∫⁻ y, meanValueKernel R (x - y) ∂μ = ENNReal.ofReal (mollify R u x - u x) := by
  have hae := ae_tendsto_mollify (E := E) isOpen_interior (h.1.mono_set interior_subset)
  filter_upwards [hae] with x hx R hR hxR
  have hxint : x ∈ interior Ω :=
    interior_maximal (ball_subset_closedBall.trans hxR) isOpen_ball (mem_ball_self hR)
  have hlim := hx hxint
  set r : ℕ → ℝ := fun k ↦ R / (k + 1) with hr
  have hr0 : ∀ k, 0 < r k := fun k ↦ by positivity
  have hrR : ∀ k, r k ≤ R := fun k ↦
    div_le_self hR.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hrt : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr0⟩
    have := (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 1)
    simpa [hr, Function.comp_def] using this
  have hseq : Tendsto (fun k ↦ mollify (r k) u x) atTop (𝓝 (u x)) := hlim.comp hrt
  have hmono : ∀ k, mollify (r k) u x ≤ mollify R u x := fun k ↦
    h.mollify_mono (hr0 k) (hrR k) hxR
  refine ⟨le_of_tendsto' hseq hmono, ?_⟩
  set F : ℕ → E → ℝ≥0∞ := fun k y ↦ ENNReal.ofReal (twoRadiiKernel (r k) R (x - y))
  have hFm : ∀ k, Measurable (F k) := fun k ↦
    (ENNReal.continuous_ofReal.comp ((contDiff_twoRadiiKernel (r k) R).continuous.comp
      (continuous_const.sub continuous_id))).measurable
  have hFmono : Monotone F := by
    refine monotone_nat_of_le_succ fun k y ↦ ENNReal.ofReal_le_ofReal ?_
    refine twoRadiiKernel_anti (hr0 (k + 1)) ?_ _
    simp only [hr]
    push_cast
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
  have hsup : ∀ y, ⨆ k, F k y = meanValueKernel R (x - y) := fun y ↦
    iSup_ofReal_twoRadiiKernel_eq hR (x - y)
  have h1 : ∫⁻ y, meanValueKernel R (x - y) ∂μ = ⨆ k, ∫⁻ y, F k y ∂μ := by
    simp_rw [← hsup]
    exact lintegral_iSup hFm hFmono
  have h2 : Tendsto (fun k ↦ ∫⁻ y, F k y ∂μ) atTop (𝓝 (∫⁻ y, meanValueKernel R (x - y) ∂μ)) := by
    rw [h1]
    exact tendsto_atTop_iSup fun a b hab ↦ lintegral_mono fun y ↦ hFmono hab y
  have h3 : Tendsto (fun k ↦ ∫⁻ y, F k y ∂μ) atTop
      (𝓝 (ENNReal.ofReal (mollify R u x - u x))) := by
    have : ∀ k, ∫⁻ y, F k y ∂μ = ENNReal.ofReal (mollify R u x - mollify (r k) u x) := fun k ↦
      (h.ofReal_mollify_sub_mollify hμ (hr0 k) (hrR k) hxR).symm
    simp_rw [this]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hseq)
  exact tendsto_nhds_unique h2 h3

/-- **Mean-value inequality**, §3.3 form: for `0 < τ < 1` there is `c > 0` (depending on `τ` and
`E`) such that, whenever `Δu = μ` weakly on `Ω`, for a.e. `x` and every `R > 0` with
`B̄(x, R) ⊆ Ω`: `c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)`. -/
theorem exists_ae_lintegral_edist_rpow_le [Nontrivial E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
        ENNReal.ofReal c * ∫⁻ y in ball x (τ * R), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ ≤
          ENNReal.ofReal (mollify R u x - u x) := by
  obtain ⟨c, hc, hcR⟩ := exists_le_meanValueKernel_rpow (E := E) hτ0 hτ1
  refine ⟨c, hc, fun Ω u μ h hμ ↦ ?_⟩
  filter_upwards [h.ae_mollify_sub_eq_lintegral hμ] with x hx R hR hxR
  rw [← (hx R hR hxR).2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono ((measurable_meanValueKernel R).comp
    (measurable_const.sub measurable_id)) fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  have hy' : ‖x - y‖ < τ * R := by
    simpa [mem_ball, dist_eq_norm, norm_sub_rev y x] using hy
  have := hcR R hR (x - y) hy'
  rwa [eDist_eq_eNorm_sub]

/-- **Mean-value inequality**, condition (2) form: for `τ < 1` there is `c > 0` such that,
whenever `Δu = μ` weakly on `Ω`, for a.e. `x` and every `R > 0` with `B̄(x, R) ⊆ Ω`:
`c ∫₀^{τR} μ(B(x,t)) t^{1−n} dt ≤ u * η_R(x) − u(x)` (the left side is `0` for `τ ≤ 0`). -/
theorem exists_ae_lintegral_measure_ball_le [Nontrivial E] {τ : ℝ} (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
        ENNReal.ofReal c *
            ∫⁻ t in Ioo 0 (τ * R), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (mollify R u x - u x) := by
  obtain ⟨c, hc, hcR⟩ := exists_le_meanValueKernel_lintegral (E := E) hτ1
  refine ⟨c, hc, fun Ω u μ h hμ ↦ ?_⟩
  filter_upwards [h.ae_mollify_sub_eq_lintegral hμ] with x hx R hR hxR
  rw [← (hx R hR hxR).2]
  set B := ball x (τ * R) with hB
  have hBsub : B ⊆ closedBall x R :=
    (ball_subset_ball (by nlinarith [hR] : τ * R ≤ R)).trans ball_subset_closedBall
  have hfin : μ (closedBall x R) < ∞ := hμ _ (isCompact_closedBall x R) hxR
  have hνfin : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBsub).trans_lt hfin⟩
  have step1 : ∫⁻ t in Ioo 0 (τ * R), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) =
      ∫⁻ t in Ioo 0 (τ * R),
        μ.restrict B (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 (ball_subset_ball ht.2.le)]
  rw [step1, lintegral_measure_ball_mul_rpow_eq (μ.restrict B) x (τ * R),
    Measure.restrict_restrict measurableSet_ball, inter_self,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono ((measurable_meanValueKernel R).comp
    (measurable_const.sub measurable_id)) fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  have hy' : ‖x - y‖ < τ * R := by
    simpa [hB, mem_ball, dist_eq_norm, norm_sub_rev y x] using hy
  exact hcR R hR (x - y) hy'

/-! ## Weyl's lemma, harmonic functions, Liouville -/

/-- **Weyl's lemma** on `E`: a weakly harmonic `u ∈ L¹_loc(Ω)` agrees a.e. on `Ω` with a smooth
harmonic function. -/
theorem IsWeakLaplacian.exists_harmonic_ae_eq [Nontrivial E] (hΩ : IsOpen Ω)
    (h : IsWeakLaplacian Ω u 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ HarmonicOnNhd v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  have hex : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ Ω := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose! r hr0 hrΩ using hex
  set v : E → ℝ := fun x ↦ mollify (r x) u x
  have hhalf : ∀ x₀ ∈ Ω, closedBall x₀ (r x₀ / 2) ⊆ Ω := fun x₀ hx₀ ↦
    (closedBall_subset_closedBall (half_le_self (hr0 x₀ hx₀).le)).trans (hrΩ x₀ hx₀)
  have hloc : ∀ x₀ ∈ Ω, v =ᶠ[𝓝 x₀] mollify (r x₀ / 2) u := by
    intro x₀ hx₀
    filter_upwards [ball_mem_nhds x₀ (half_pos (hr0 x₀ hx₀))] with x hx
    have hsub : closedBall x (r x₀ / 2) ⊆ closedBall x₀ (r x₀) := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_ball] at hx
      linarith
    have hxΩ : x ∈ Ω := hrΩ x₀ hx₀ (ball_subset_closedBall
      (ball_subset_ball (half_le_self (hr0 x₀ hx₀).le) hx))
    exact h.mollify_eq_mollify (hr0 x hxΩ) (half_pos (hr0 x₀ hx₀)) (hrΩ x hxΩ)
      (hsub.trans (hrΩ x₀ hx₀))
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) v Ω := fun x₀ hx₀ ↦
    ((contDiffAt_mollify hΩ h.1 (half_pos (hr0 x₀ hx₀)) (hhalf x₀ hx₀)).congr_of_eventuallyEq
      (hloc x₀ hx₀)).contDiffWithinAt
  have huv : u =ᵐ[volume.restrict Ω] v := by
    have hae := ae_tendsto_mollify hΩ h.1
    refine (ae_restrict_iff' hΩ.measurableSet).2 ?_
    filter_upwards [hae] with x hx hxΩ
    have hev : (fun r' ↦ mollify r' u x) =ᶠ[𝓝[>] 0] fun _ ↦ v x := by
      filter_upwards [Ioc_mem_nhdsGT (hr0 x hxΩ)] with r' hr'
      exact h.mollify_eq_mollify hr'.1 (hr0 x hxΩ) ((closedBall_subset_closedBall hr'.2).trans
        (hrΩ x hxΩ)) (hrΩ x hxΩ)
    exact tendsto_nhds_unique (hx hxΩ) (tendsto_const_nhds.congr' hev.symm)
  refine ⟨v, hcd, ?_, huv⟩
  exact harmonicOnNhd_of_isWeakLaplacian_zero hΩ (hcd.of_le (WithTop.coe_le_coe.2 le_top))
    (h.congr_ae huv)

/-- **Mean-value property** of harmonic functions: `v * η_R(x) = v(x)` when `B̄(x, R) ⊆ Ω`. -/
theorem mollify_eq_of_harmonicOnNhd [Nontrivial E] (hΩ : IsOpen Ω) {v : E → ℝ}
    (hv : HarmonicOnNhd v Ω) {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify R v x = v x := by
  have h := isWeakLaplacian_zero_of_harmonicOnNhd hΩ hv
  have hxΩ : x ∈ Ω := hx (mem_closedBall_self hR.le)
  have hc2 := hv.contDiffOn
  have hint : IntegrableOn v (closedBall x R) :=
    (hc2.continuousOn.mono hx).integrableOn_compact (isCompact_closedBall x R)
  have hlim := tendsto_mollify_of_continuousAt hR hint
    (hc2.continuousOn.continuousAt (hΩ.mem_nhds hxΩ))
  have hev : (fun r' ↦ mollify r' v x) =ᶠ[𝓝[>] 0] fun _ ↦ mollify R v x := by
    filter_upwards [Ioc_mem_nhdsGT hR] with r' hr'
    exact h.mollify_eq_of_zero hr'.1 hr'.2 hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim

/-- Core of Liouville's theorem: a harmonic `v ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes at every point. -/
theorem apply_eq_zero_of_harmonicOnNhd_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {v : E → ℝ} (hv : HarmonicOnNhd v univ) (hu : MemLp v p) (x : E) :
    v x = 0 := by
  have hev : (fun R ↦ mollify R v x) =ᶠ[atTop] fun _ ↦ v x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mollify_eq_of_harmonicOnNhd isOpen_univ hv hR (subset_univ _)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm)
    (tendsto_mollify_atTop_of_memLp hp1 hp hu x)

/-- **Liouville**: a weakly harmonic function on `E` in `L^p(E)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem IsWeakLaplacian.ae_eq_zero_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (h : IsWeakLaplacian univ u 0) (hu : MemLp u p) : u =ᵐ[volume] 0 := by
  obtain ⟨v, -, hv, huv⟩ := h.exists_harmonic_ae_eq isOpen_univ
  rw [Measure.restrict_univ] at huv
  have hvp : MemLp v p := hu.ae_eq huv
  have hv0 : v = 0 := funext fun x ↦ apply_eq_zero_of_harmonicOnNhd_of_memLp hp1 hp hv hvp x
  rw [hv0] at huv
  exact huv

/-- **Liouville** for harmonic functions: a harmonic `v ∈ L^p(E)`, `1 ≤ p < ∞`, is `0`. -/
theorem eq_zero_of_harmonicOnNhd_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {v : E → ℝ} (hv : HarmonicOnNhd v univ) (hu : MemLp v p) : v = 0 :=
  funext fun x ↦ apply_eq_zero_of_harmonicOnNhd_of_memLp hp1 hp hv hu x

end BrOC
