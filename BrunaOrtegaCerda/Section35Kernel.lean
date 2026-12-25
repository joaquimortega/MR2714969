/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Kernel
import BrunaOrtegaCerda.Section32

/-!
# §3.5: the cut-off, the approximate solution and its weak Laplacian (M09, first half)

See `Section35.lean` for the overview and `blueprint/M09_Section35.md` §2–§7.  This file (split off
from `Section35.lean` to respect the 1500-line limit) contains the cut-off `unitCut`, the ball
inclusions for the cut-off at the scale `τδ(y)`, the kernels `approxKernel`, `remKernel`,
`logKernel`, the localization, the Fubini integrability, and the weak identity
`ΔK(μ) = μ + R(μ)` (`integral_approxSol_mul_laplacian`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

/-! ## The cut-off `ψ` -/

section Cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cut-off `ψ(w) = radialCut(‖w‖²)` (the `Φ` of p. 579): smooth, `0 ≤ ψ ≤ 1`, `ψ = 1` on
`‖w‖ ≤ 1/2`, `ψ = 0` on `‖w‖ ≥ 1`. -/
def unitCut (w : E) : ℝ :=
  radialCut (‖w‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem contDiff_unitCut : ContDiff ℝ (⊤ : ℕ∞) (unitCut (E := E)) := by
  exact contDiff_radialCut.comp (contDiff_norm_sq ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_eq_one {w : E} (hw : ‖w‖ ≤ 1 / 2) : unitCut w = 1 := by
  unfold unitCut
  exact radialCut_of_le (by nlinarith [norm_nonneg w])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_eq_zero {w : E} (hw : 1 ≤ ‖w‖) : unitCut w = 0 := by
  unfold unitCut
  exact radialCut_of_ge (by nlinarith [norm_nonneg w])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_mem_Icc (w : E) : unitCut w ∈ Icc (0 : ℝ) 1 := by
  exact ⟨radialCut_nonneg _, radialCut_le_one _⟩

/-- `∇ψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1` (`ψ` is locally constant there). -/
theorem gradient_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    gradient unitCut w = 0 := by
  have hev : ∃ c : ℝ, (unitCut : E → ℝ) =ᶠ[𝓝 w] fun _ ↦ c := by
    rcases hw with hw | hw
    · refine ⟨1, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : E) (1 / 2) by simpa using hw)]
        with v hv
      exact unitCut_eq_one (by have := mem_ball_zero_iff.1 hv; linarith)
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
        (show w ∈ {v : E | 1 < ‖v‖} from hw)] with v hv
      exact unitCut_eq_zero (le_of_lt hv)
  obtain ⟨c, hc⟩ := hev
  unfold gradient
  rw [hc.fderiv_eq]
  simp

/-- `Δψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1`. -/
theorem laplacian_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    Δ (unitCut (E := E)) w = 0 := by
  have hev : ∃ c : ℝ, (unitCut : E → ℝ) =ᶠ[𝓝 w] fun _ ↦ c := by
    rcases hw with hw | hw
    · refine ⟨1, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : E) (1 / 2) by simpa using hw)]
        with v hv
      exact unitCut_eq_one (by have := mem_ball_zero_iff.1 hv; linarith)
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
        (show w ∈ {v : E | 1 < ‖v‖} from hw)] with v hv
      exact unitCut_eq_zero (le_of_lt hv)
  obtain ⟨c, hc⟩ := hev
  rw [(laplacian_congr_nhds hc).self_of_nhds]
  simp

theorem exists_unitCut_bound :
    ∃ C : ℝ, ∀ w : E, ‖gradient unitCut w‖ ≤ C ∧ |Δ (unitCut (E := E)) w| ≤ C := by
  have hg : Continuous fun w : E ↦ gradient unitCut w := by
    unfold gradient
    exact (toDual ℝ E).symm.continuous.comp (contDiff_unitCut.continuous_fderiv (by simp))
  have hl : Continuous fun w : E ↦ Δ (unitCut (E := E)) w :=
    (contDiff_laplacian (k := 0) (contDiff_unitCut.of_le (by simp))).continuous
  have hg0 : HasCompactSupport fun w : E ↦ gradient unitCut w := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun w hw ↦ ?_
    exact gradient_unitCut_eq_zero (Or.inr (by simpa using hw))
  have hl0 : HasCompactSupport fun w : E ↦ Δ (unitCut (E := E)) w := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun w hw ↦ ?_
    exact laplacian_unitCut_eq_zero (Or.inr (by simpa using hw))
  obtain ⟨C₁, h₁⟩ := hg.bounded_above_of_compact_support hg0
  obtain ⟨C₂, h₂⟩ := hl.bounded_above_of_compact_support hl0
  refine ⟨max C₁ C₂, fun w ↦ ⟨(h₁ w).trans (le_max_left _ _), ?_⟩⟩
  have := h₂ w
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_right _ _)

theorem continuous_gradient_unitCut : Continuous fun w : E ↦ gradient unitCut w := by
  unfold gradient
  exact (toDual ℝ E).symm.continuous.comp (contDiff_unitCut.continuous_fderiv (by simp))

theorem continuous_laplacian_unitCut : Continuous fun w : E ↦ Δ (unitCut (E := E)) w :=
  (contDiff_laplacian (k := 0) (contDiff_unitCut.of_le (by simp))).continuous

/-- Chain rule: `∇_x [ψ(s⁻¹(x − y))] = s⁻¹ ∇ψ(s⁻¹(x − y))`. -/
theorem gradient_unitCut_comp (s : ℝ) (y x : E) :
    gradient (fun x ↦ unitCut (s⁻¹ • (x - y))) x = s⁻¹ • gradient unitCut (s⁻¹ • (x - y)) := by
  unfold gradient
  have hd : DifferentiableAt ℝ unitCut (s⁻¹ • (x - y)) :=
    contDiff_unitCut.differentiable (by simp) _
  have h2 : HasFDerivAt (fun x ↦ unitCut (s⁻¹ • (x - y)))
      ((fderiv ℝ unitCut (s⁻¹ • (x - y))).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)) x := by
    exact hd.hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const y).const_smul s⁻¹)
  rw [h2.fderiv]
  have : (fderiv ℝ unitCut (s⁻¹ • (x - y))).comp (s⁻¹ • ContinuousLinearMap.id ℝ E) =
      s⁻¹ • fderiv ℝ unitCut (s⁻¹ • (x - y)) := by
    ext v; simp
  rw [this, map_smul]

/-- `Δ_x [ψ(s⁻¹(x − y))] = s⁻² Δψ(s⁻¹(x − y))`. -/
theorem laplacian_unitCut_comp (s : ℝ) (y x : E) :
    Δ (fun x ↦ unitCut (s⁻¹ • (x - y))) x = s⁻¹ ^ 2 * Δ (unitCut (E := E)) (s⁻¹ • (x - y)) := by
  have h1 := laplacian_comp_sub_right (fun w : E ↦ unitCut (s⁻¹ • w)) y x
  have h2 := laplacian_comp_smul (unitCut (E := E)) s⁻¹ (x - y)
  exact h1.trans h2

end Cut

/-! ## Ball inclusions for the cut-off at the scale `τδ(y)` -/

section Inclusions

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E}

/-- **Support step**: if `|x − y| ≤ τδ(y)`, `δ(y) > 0`, `τ < 1` and `τ/(1 − τ) < λ`, then
`y ∈ B(x, λδ(x))` and `δ(x) ≤ (1 + τ)δ(y)` (the hypothesis forces `τ ≥ 0`). -/
theorem mem_ball_of_dist_le_mul_bdist {τ lam : ℝ} (hτ1 : τ < 1)
    (hτlam : τ / (1 - τ) < lam) {x y : E} (hy : 0 < bdist Ω y) (h : dist x y ≤ τ * bdist Ω y) :
    y ∈ ball x (lam * bdist Ω x) ∧ bdist Ω x ≤ (1 + τ) * bdist Ω y := by
  have hτ0 : 0 ≤ τ := by
    by_contra hneg
    nlinarith [not_le.mp hneg, dist_nonneg (x := x) (y := y)]
  have h1 := bdist_le_bdist_add_dist Ω x y
  have h2 := bdist_le_bdist_add_dist Ω y x
  rw [dist_comm y x] at h2
  have hτ' : 0 < 1 - τ := by linarith
  have hx : (1 - τ) * bdist Ω y ≤ bdist Ω x := by nlinarith
  have hxpos : 0 < bdist Ω x := lt_of_lt_of_le (mul_pos hτ' hy) hx
  refine ⟨?_, by nlinarith⟩
  rw [mem_ball, dist_comm]
  have h3 : τ * bdist Ω y ≤ τ / (1 - τ) * bdist Ω x := by
    have : τ / (1 - τ) * bdist Ω x ≥ τ / (1 - τ) * ((1 - τ) * bdist Ω y) :=
      mul_le_mul_of_nonneg_left hx (div_nonneg hτ0 hτ'.le)
    calc τ * bdist Ω y = τ / (1 - τ) * ((1 - τ) * bdist Ω y) := by field_simp
      _ ≤ _ := this
  calc dist x y ≤ τ * bdist Ω y := h
    _ ≤ τ / (1 - τ) * bdist Ω x := h3
    _ < lam * bdist Ω x := mul_lt_mul_of_pos_right hτlam hxpos

/-- **The inclusion of the first step** (p. 580, with the cut-off at `τδ(y)`): if `τ < 1` and
`|x − y| < τδ(y)` (which forces `τ > 0`), then
`{y' : |x − y'| < τδ(y')} ⊆ B(y, 2τ/(1 − τ) · δ(y))`. -/
theorem setOf_dist_lt_subset_ball_of_dist_lt {τ : ℝ} (hτ1 : τ < 1) {x y : E}
    (h : dist x y < τ * bdist Ω y) :
    {y' | dist x y' < τ * bdist Ω y'} ⊆ ball y (2 * τ / (1 - τ) * bdist Ω y) := by
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hτδ : 0 < τ * bdist Ω y := lt_of_le_of_lt hd0 h
  have hδy : 0 < bdist Ω y := by
    rcases (bdist_nonneg Ω y).eq_or_lt with h0 | h0
    · rw [← h0] at hτδ; simp at hτδ
    · exact h0
  have hτ0 : 0 < τ := by
    by_contra hneg
    nlinarith [not_lt.mp hneg]
  have hτ' : 0 < 1 - τ := by linarith
  intro y' hy'
  have hy' : dist x y' < τ * bdist Ω y' := hy'
  rw [mem_ball, dist_comm y' y]
  have h1 := bdist_le_bdist_add_dist Ω x y'
  have h2 := bdist_le_bdist_add_dist Ω y x
  rw [dist_comm y x] at h2
  have hA : (1 - τ) * bdist Ω y' < (1 + τ) * bdist Ω y := by nlinarith
  have hB : dist y y' < τ * bdist Ω y + τ * bdist Ω y' := by
    calc dist y y' ≤ dist y x + dist x y' := dist_triangle _ _ _
      _ < _ := by rw [dist_comm y x]; linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hτ']
  have hC := mul_lt_mul_of_pos_right hB hτ'
  have hD := mul_lt_mul_of_pos_left hA hτ0
  nlinarith

end Inclusions

/-! ## §3.5: the approximate solution -/

section Approx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- `Γ_s(w) = Γ(w) − [n = 2] log s / 2π`; for `n = 2`, `Γ_s(w) = log(‖w‖/s)/2π` (`w ≠ 0`, `s > 0`).
It differs from `Γ` by a constant, so `ΔΓ_s = ΔΓ`. -/
def fundSolLoc (s : ℝ) (w : E) : ℝ :=
  fundSol w - if finrank ℝ E = 2 then Real.log s / (2 * Real.pi) else 0

/-- The kernel of the approximate solution: `ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y)`. -/
def approxKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ :=
  unitCut ((τ * bdist Ω y)⁻¹ • (x - y)) * fundSolLoc (τ * bdist Ω y) (x - y)

/-- The remainder kernel `r(x, y) = 2⟨∇_x ψ_s(x − y), ∇Γ(x − y)⟩ + Δ_x ψ_s(x − y) Γ_s(x − y)`,
`ψ_s = ψ(·/s)`, `s = τδ(y)` (p. 579, with `τδ(y)` in place of `τδ(x)`). -/
def remKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ :=
  2 * (τ * bdist Ω y)⁻¹ *
      inner ℝ (gradient unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) (gradient fundSol (x - y)) +
    (τ * bdist Ω y)⁻¹ ^ 2 * Δ (unitCut (E := E)) ((τ * bdist Ω y)⁻¹ • (x - y)) *
      fundSolLoc (τ * bdist Ω y) (x - y)

/-- The **approximate solution** `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`. -/
def approxSol (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y in Ω, approxKernel Ω τ x y ∂μ

/-- The remainder `R(μ)(x) = ∫_Ω r(x, y) dμ(y)`, so that `ΔK(μ) = μ + R(μ)`. -/
def approxRem (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y in Ω, remKernel Ω τ x y ∂μ

open Classical in
/-- `log₊(τδ(y)/|x − y|)`, with the value `∞` on the diagonal. -/
def logKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ≥0∞ :=
  if x = y then ∞ else ENNReal.ofReal (Real.log (τ * bdist Ω y / dist x y))

/-- The function `Ψ(x) = ∫_{|x − y| < τδ(y)} log(τδ(y)/|x − y|) dμ(y)` of p. 579 (cut-off at the
scale `τδ(y)`). -/
def logPotential (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in Ω, logKernel Ω τ x y ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For `n = 2`, `T_λ μ(x) = μ(B(x, λδ(x)))` (`|x − y|^0 = 1`). -/
theorem localPotential_eq_measure_ball (h2 : finrank ℝ E = 2) (Ω : Set E) (lam : ℝ)
    (μ : Measure E) (x : E) : localPotential Ω lam μ x = μ (ball x (lam * bdist Ω x)) := by
  simp [localPotential, h2]

/-- `∇_x [Γ_s(x − y)] = ∇Γ(x − y)` (`Γ_s − Γ` is constant). -/
theorem gradient_fundSolLoc_comp (s : ℝ) (y x : E) :
    gradient (fun x ↦ fundSolLoc s (x - y)) x = gradient fundSol (x - y) := by
  have : (fun x ↦ fundSolLoc s (x - y)) = fun x ↦ fundSol (x - y) -
      (if finrank ℝ E = 2 then Real.log s / (2 * Real.pi) else 0) := rfl
  unfold gradient
  rw [this, fderiv_sub_const, fderiv_comp_sub]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_bdist_prod [OpensMeasurableSpace E] (Ω : Set E) (τ : ℝ) :
    Measurable fun q : E × E ↦ τ * bdist Ω q.2 :=
  ((measurable_bdist Ω).comp measurable_snd).const_mul τ

theorem measurable_fundSolLoc_comp (Ω : Set E) (τ : ℝ) :
    Measurable fun q : E × E ↦ fundSolLoc (τ * bdist Ω q.2) (q.1 - q.2) := by
  unfold fundSolLoc
  refine (measurable_fundSol.comp (measurable_fst.sub measurable_snd)).sub ?_
  by_cases h : finrank ℝ E = 2
  · simp only [h, ↓reduceIte]
    exact (Real.measurable_log.comp (measurable_bdist_prod Ω τ)).div_const _
  · simp only [h, ↓reduceIte]
    exact measurable_const

theorem measurable_approxKernel (τ : ℝ) : Measurable (Function.uncurry (approxKernel Ω τ)) := by
  have hs := measurable_bdist_prod Ω τ
  have hw : Measurable fun q : E × E ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  have h1 : Measurable fun q : E × E ↦ unitCut ((τ * bdist Ω q.2)⁻¹ • (q.1 - q.2)) :=
    (contDiff_unitCut.continuous.measurable).comp (hs.inv.smul hw)
  exact h1.mul (measurable_fundSolLoc_comp Ω τ)

theorem measurable_remKernel (τ : ℝ) : Measurable (Function.uncurry (remKernel Ω τ)) := by
  have hs := measurable_bdist_prod Ω τ
  have hw : Measurable fun q : E × E ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  have ha : Measurable fun q : E × E ↦ (τ * bdist Ω q.2)⁻¹ • (q.1 - q.2) := hs.inv.smul hw
  have hg1 : Measurable fun q : E × E ↦ gradient unitCut ((τ * bdist Ω q.2)⁻¹ • (q.1 - q.2)) :=
    continuous_gradient_unitCut.measurable.comp ha
  have hl1 : Measurable fun q : E × E ↦
      Δ (unitCut (E := E)) ((τ * bdist Ω q.2)⁻¹ • (q.1 - q.2)) :=
    continuous_laplacian_unitCut.measurable.comp ha
  have hg2 : Measurable fun q : E × E ↦ gradient fundSol (q.1 - q.2) := by
    have : Measurable fun w : E ↦ gradient (fundSol (E := E)) w := by
      unfold gradient
      exact (toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ fundSol)
    exact this.comp hw
  have h1 : Measurable fun q : E × E ↦ 2 * (τ * bdist Ω q.2)⁻¹ *
      inner ℝ (gradient unitCut ((τ * bdist Ω q.2)⁻¹ • (q.1 - q.2)))
        (gradient fundSol (q.1 - q.2)) :=
    (hs.inv.const_mul 2).mul (hg1.inner hg2)
  have h2 := ((hs.inv.pow_const 2).mul hl1).mul (measurable_fundSolLoc_comp Ω τ)
  exact h1.add h2

theorem measurable_logKernel (τ : ℝ) : Measurable (Function.uncurry (logKernel Ω τ)) := by
  unfold logKernel
  refine Measurable.ite (isClosed_diagonal.measurableSet) measurable_const ?_
  refine ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ?_)
  exact (measurable_bdist_prod Ω τ).div (measurable_dist)

/-! ### Supports and the Laplacian of the kernel -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_inv_smul_sub {s : ℝ} (hs : 0 < s) (x y : E) : ‖s⁻¹ • (x - y)‖ = dist x y / s := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← dist_eq_norm]
  ring

theorem approxKernel_eq_zero {τ : ℝ} {x y : E} (hs : 0 < τ * bdist Ω y)
    (h : τ * bdist Ω y ≤ dist x y) : approxKernel Ω τ x y = 0 := by
  unfold approxKernel
  have : unitCut ((τ * bdist Ω y)⁻¹ • (x - y)) = 0 := by
    apply unitCut_eq_zero
    rw [norm_inv_smul_sub hs, le_div_iff₀ hs]
    linarith
  rw [this, zero_mul]

theorem remKernel_eq_zero {τ : ℝ} {x y : E} (hs : 0 < τ * bdist Ω y)
    (h : dist x y < τ * bdist Ω y / 2 ∨ τ * bdist Ω y < dist x y) : remKernel Ω τ x y = 0 := by
  have hv : ‖(τ * bdist Ω y)⁻¹ • (x - y)‖ < 1 / 2 ∨ 1 < ‖(τ * bdist Ω y)⁻¹ • (x - y)‖ := by
    rw [norm_inv_smul_sub hs]
    rcases h with h | h
    · left
      rw [div_lt_iff₀ hs]
      linarith
    · right
      rw [lt_div_iff₀ hs]
      linarith
  unfold remKernel
  rw [gradient_unitCut_eq_zero hv, laplacian_unitCut_eq_zero hv]
  simp

theorem eventuallyEq_compl_zero {s : ℝ} (hs : 0 < s) (y : E) :
    (fun x' ↦ (1 - unitCut (s⁻¹ • (x' - y))) * fundSolLoc s (x' - y)) =ᶠ[𝓝 y]
      fun _ ↦ (0 : ℝ) := by
  filter_upwards [ball_mem_nhds y (half_pos hs)] with x' hx'
  have : unitCut (s⁻¹ • (x' - y)) = 1 := by
    refine unitCut_eq_one ?_
    rw [norm_inv_smul_sub hs, div_le_iff₀ hs]
    have := mem_ball.1 hx'
    linarith
  simp [this]

/-- `(1 − ψ_s(x − y)) Γ_s(x − y)` is smooth in `x` (it vanishes near `x = y`). -/
theorem contDiff_approxKernel_compl {τ : ℝ} {y : E} (hs : 0 < τ * bdist Ω y) :
    ContDiff ℝ (⊤ : ℕ∞) fun x ↦
      (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxy : x = y
  · subst hxy
    exact contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_compl_zero hs x)
  · have hψ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x' ↦ unitCut ((τ * bdist Ω y)⁻¹ • (x' - y))) x :=
      (contDiff_unitCut.comp ((contDiff_id.sub contDiff_const).const_smul _)).contDiffAt
    have hΓ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x' ↦ fundSolLoc (τ * bdist Ω y) (x' - y)) x := by
      unfold fundSolLoc
      have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fundSol (E := E)) (x - y) :=
        contDiffOn_fundSol.contDiffAt (isOpen_compl_singleton.mem_nhds (sub_ne_zero.2 hxy))
      exact (h0.comp x (contDiff_id.sub contDiff_const).contDiffAt).sub contDiffAt_const
    exact (contDiffAt_const.sub hψ).mul hΓ

/-- `Δ_x [(1 − ψ_s(x − y)) Γ_s(x − y)] = −r(x, y)` (product rule, `ΔΓ = 0` off `0`). -/
theorem laplacian_approxKernel_compl {τ : ℝ} {y : E} (hs : 0 < τ * bdist Ω y) (x : E) :
    Δ (fun x ↦ (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y))
        x = -remKernel Ω τ x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [(laplacian_congr_nhds (eventuallyEq_compl_zero hs x)).self_of_nhds,
      remKernel_eq_zero hs (Or.inl (by rw [dist_self]; positivity))]
    simp
  · have hψ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x' ↦ unitCut ((τ * bdist Ω y)⁻¹ • (x' - y))) x :=
      (contDiff_unitCut.comp ((contDiff_id.sub contDiff_const).const_smul _)).contDiffAt
    have hΓ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x' ↦ fundSolLoc (τ * bdist Ω y) (x' - y)) x := by
      unfold fundSolLoc
      have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fundSol (E := E)) (x - y) :=
        contDiffOn_fundSol.contDiffAt (isOpen_compl_singleton.mem_nhds (sub_ne_zero.2 hxy))
      exact (h0.comp x (contDiff_id.sub contDiff_const).contDiffAt).sub contDiffAt_const
    have hf : ContDiffAt ℝ 2 (fun x' ↦ 1 - unitCut ((τ * bdist Ω y)⁻¹ • (x' - y))) x :=
      (contDiffAt_const.sub hψ).of_le (by simp)
    have hg : ContDiffAt ℝ 2 (fun x' ↦ fundSolLoc (τ * bdist Ω y) (x' - y)) x :=
      hΓ.of_le (by simp)
    have key := laplacian_mul hf hg
    have hΔg : Δ (fun x' ↦ fundSolLoc (τ * bdist Ω y) (x' - y)) x = 0 := by
      have h1 := laplacian_comp_sub_right (fundSolLoc (E := E) (τ * bdist Ω y)) y x
      have h2 : (fundSolLoc (E := E) (τ * bdist Ω y)) =
          fundSol - fun _ ↦ (if finrank ℝ E = 2 then Real.log (τ * bdist Ω y) / (2 * Real.pi)
            else 0) := rfl
      have h0 : ContDiffAt ℝ 2 (fundSol (E := E)) (x - y) :=
        (contDiffOn_fundSol.contDiffAt
          (isOpen_compl_singleton.mem_nhds (sub_ne_zero.2 hxy))).of_le (by simp)
      refine h1.trans ?_
      rw [h2, h0.laplacian_sub contDiffAt_const, laplacian_fundSol (sub_ne_zero.2 hxy)]
      simp
    have hgg := gradient_fundSolLoc_comp (E := E) (τ * bdist Ω y) y x
    have hgf : gradient (fun x' ↦ 1 - unitCut ((τ * bdist Ω y)⁻¹ • (x' - y))) x =
        -((τ * bdist Ω y)⁻¹ • gradient unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) := by
      rw [← gradient_unitCut_comp]
      unfold gradient
      rw [← map_neg]
      congr 1
      exact fderiv_const_sub 1 (f := fun x' ↦ unitCut ((τ * bdist Ω y)⁻¹ • (x' - y)))
    have hΔf : Δ (fun x' ↦ 1 - unitCut ((τ * bdist Ω y)⁻¹ • (x' - y))) x =
        -((τ * bdist Ω y)⁻¹ ^ 2 * Δ (unitCut (E := E)) ((τ * bdist Ω y)⁻¹ • (x - y))) := by
      have := (contDiffAt_const (c := (1 : ℝ))).laplacian_sub
        (hψ.of_le (by simp)) (x := x)
      refine this.trans ?_
      rw [laplacian_unitCut_comp]
      simp
    change Δ (fun x' ↦ (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x' - y))) *
      fundSolLoc (τ * bdist Ω y) (x' - y)) x = _
    rw [key, hΔg, hgg, hgf, hΔf, inner_neg_left, real_inner_smul_left]
    unfold remKernel
    ring

/-- **`Δ_x [ψ_s(x − y) Γ_s(x − y)] = δ_y + r(·, y)`** in the sense of distributions on `E`:
`∫ approxKernel(x, y) ΔΦ(x) dx = Φ(y) + ∫ r(x, y) Φ(x) dx` for `Φ ∈ C²_c(E)`. -/
theorem integral_approxKernel_mul_laplacian [Nontrivial E] {τ : ℝ} {y : E}
    (hs : 0 < τ * bdist Ω y) {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x, approxKernel Ω τ x y * Δ Φ x = Φ y + ∫ x, remKernel Ω τ x y * Φ x := by
  have hΔΦ : Continuous (Δ Φ) := (contDiff_laplacian (k := 0) (by simpa using hΦ)).continuous
  have hcs : HasCompactSupport (Δ Φ) := hasCompactSupport_laplacian hΦc
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ w : E, fundSolLoc (τ * bdist Ω y) w = fundSol w - c :=
    ⟨_, fun w ↦ rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : E → ℝ, F = fun x ↦
      (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y) :=
    ⟨_, rfl⟩
  have hFd : ContDiff ℝ (⊤ : ℕ∞) F := hF ▸ contDiff_approxKernel_compl hs
  have hΔF : ∀ x, Δ F x = -remKernel Ω τ x y := fun x ↦ hF ▸ laplacian_approxKernel_compl hs x
  have hdecomp : ∀ x, approxKernel Ω τ x y * Δ Φ x =
      fundSol (y - x) * Δ Φ x - c * Δ Φ x - F x * Δ Φ x := by
    intro x
    rw [← fundSol_sub_comm, hF]
    simp only [approxKernel, hc]
    ring
  have h1 : Integrable fun x ↦ fundSol (y - x) * Δ Φ x := by
    have hg : Continuous fun w ↦ Δ Φ (w + y) := hΔΦ.comp (continuous_id.add continuous_const)
    have hgc : HasCompactSupport fun w ↦ Δ Φ (w + y) :=
      hcs.comp_homeomorph (Homeomorph.addRight y)
    have := ((locallyIntegrable_fundSol (E := E)).integrable_smul_right_of_hasCompactSupport
      hg hgc).comp_sub_right y
    simpa [smul_eq_mul, fundSol_sub_comm] using this
  have h2 : Integrable fun x ↦ c * Δ Φ x := (hΔΦ.integrable_of_hasCompactSupport hcs).const_mul c
  have h3 : Integrable fun x ↦ F x * Δ Φ x :=
    (hFd.continuous.mul hΔΦ).integrable_of_hasCompactSupport hcs.mul_left
  have hΦ' : ContDiff ℝ 2 Φ := hΦ
  have hint0 : ∫ x, Δ Φ x = 0 := by
    have := integral_mul_laplacian_eq (E := E) isOpen_univ (f := fun _ ↦ (1 : ℝ))
      contDiffOn_const hΦ' hΦc (subset_univ _)
    simpa using this
  have hFint : ∫ x, F x * Δ Φ x = -∫ x, remKernel Ω τ x y * Φ x := by
    rw [integral_mul_laplacian_eq isOpen_univ (hFd.of_le (by simp)).contDiffOn hΦ' hΦc
      (subset_univ _)]
    simp only [hΔF, neg_mul]
    exact integral_neg _
  have : (fun x ↦ approxKernel Ω τ x y * Δ Φ x) =
      fun x ↦ fundSol (y - x) * Δ Φ x - c * Δ Φ x - F x * Δ Φ x := funext hdecomp
  rw [this, integral_sub (f := fun x ↦ fundSol (y - x) * Δ Φ x - c * Δ Φ x)
    (g := fun x ↦ F x * Δ Φ x) (h1.sub h2) h3, integral_sub h1 h2, hFint,
    integral_fundSol_mul_laplacian hΦ' hΦc y, integral_const_mul, hint0]
  ring

/-! ### Pointwise bounds of the kernels -/

/-- `|Γ_s(x − y)| ≤ K |x − y|^{2−n}` for `s/2 ≤ |x − y| ≤ s`, `n ≥ 2`, with
`K = ((n − 2)σ_n)⁻¹ + 1` (for `n = 2`: `|log(|x − y|/s)| ≤ log 2 ≤ 1`). -/
private theorem abs_fundSolLoc_sub_le (hn : 2 ≤ finrank ℝ E) {s : ℝ} (hs : 0 < s) {x y : E}
    (hρ : s / 2 ≤ dist x y) (hρs : dist x y ≤ s) :
    |fundSolLoc s (x - y)| ≤
      ((((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ + 1) * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := sphereArea_pos (E := E)
  have hρpos : 0 < dist x y := lt_of_lt_of_le (by positivity) hρ
  set ρ := dist x y
  have hnorm : ‖x - y‖ = ρ := (dist_eq_norm x y).symm
  set K : ℝ := (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ + 1 with hK
  have hK0 : 1 ≤ K := by
    have : 0 ≤ (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ := by
      have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
      apply inv_nonneg.2; apply mul_nonneg <;> linarith
    linarith
  by_cases h2 : finrank ℝ E = 2
  · have hlog : |Real.log (ρ / s)| ≤ Real.log 2 := by
      have h1 : ρ / s ≤ 1 := (div_le_one hs).2 hρs
      have h2' : 1 / 2 ≤ ρ / s := by rw [le_div_iff₀ hs]; linarith
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) h1)]
      have : Real.log (1 / 2) ≤ Real.log (ρ / s) := Real.log_le_log (by norm_num) h2'
      rw [one_div, Real.log_inv] at this
      linarith
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hexp : ρ ^ (2 - (finrank ℝ E : ℝ)) = 1 := by rw [h2]; norm_num
    rw [hexp, mul_one]
    simp only [fundSolLoc, h2, ↓reduceIte, fundSol_of_finrank_eq_two h2, ← dist_eq_norm]
    rw [← sub_div, ← Real.log_div hρpos.ne' hs.ne', abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_gt_three
    nlinarith [abs_nonneg (Real.log (ρ / s))]
  · have hne : finrank ℝ E ≠ 2 := h2
    have hn3 : (2 : ℝ) < finrank ℝ E := by
      have : 2 < finrank ℝ E := lt_of_le_of_ne hn (Ne.symm hne)
      exact_mod_cast this
    simp only [fundSolLoc, hne, ↓reduceIte, sub_zero, fundSol]
    rw [abs_div, abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_pos (by have : 0 < (finrank ℝ E : ℝ) - 2 := by linarith
                     positivity), hnorm]
    have : 0 ≤ ρ ^ (2 - (finrank ℝ E : ℝ)) := Real.rpow_nonneg hρpos.le _
    rw [div_eq_inv_mul]
    rw [hK]
    nlinarith

/-- `|r(x, y)| ≤ C s^{−2} |x − y|^{2−n}` for `|x − y| ≥ s/2`, `s = τδ(y) > 0` (`r = 0` for
`|x − y| > s`). -/
theorem exists_abs_remKernel_le (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (Ω : Set E) (τ : ℝ) (x y : E), 0 < τ * bdist Ω y →
      τ * bdist Ω y / 2 ≤ dist x y →
        |remKernel Ω τ x y| ≤ C * (τ * bdist Ω y)⁻¹ ^ 2 * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨Cψ₀, hCψ⟩ := exists_unitCut_bound (E := E)
  set Cψ := max Cψ₀ 0
  have hσ := sphereArea_pos (E := E)
  set K : ℝ := (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ + 1
  have hK0 : 1 ≤ K := by
    have : 0 ≤ (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ := by
      have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
      apply inv_nonneg.2; apply mul_nonneg <;> linarith
    linarith
  refine ⟨Cψ * (4 * (sphereArea E)⁻¹ + K), fun Ω τ x y hs hρ ↦ ?_⟩
  set s := τ * bdist Ω y
  have hρpos : 0 < dist x y := lt_of_lt_of_le (by positivity) hρ
  by_cases hρs : s < dist x y
  · rw [remKernel_eq_zero hs (Or.inr hρs)]
    simp only [abs_zero]
    have : 0 ≤ dist x y ^ (2 - (finrank ℝ E : ℝ)) := Real.rpow_nonneg dist_nonneg _
    have : 0 ≤ s⁻¹ ^ 2 := by positivity
    have : 0 ≤ 4 * (sphereArea E)⁻¹ + K := by positivity
    positivity
  · push Not at hρs
    have hw : x - y ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h, dist_self] at hρpos; exact lt_irrefl _ hρpos
    set ρ := dist x y
    have hnorm : ‖x - y‖ = ρ := (dist_eq_norm x y).symm
    -- bound on the gradient of Γ
    have hgΓ : ‖gradient (fundSol (E := E)) (x - y)‖ =
        (sphereArea E)⁻¹ * ρ ^ (1 - (finrank ℝ E : ℝ)) := by
      unfold gradient
      rw [LinearIsometryEquiv.norm_map, norm_fderiv_fundSol hw, hnorm]
    have hρ1 : ρ ^ (1 - (finrank ℝ E : ℝ)) ≤ 2 * s⁻¹ * ρ ^ (2 - (finrank ℝ E : ℝ)) := by
      have : ρ ^ (2 - (finrank ℝ E : ℝ)) = ρ * ρ ^ (1 - (finrank ℝ E : ℝ)) := by
        rw [show (2 - (finrank ℝ E : ℝ)) = 1 + (1 - (finrank ℝ E : ℝ)) by ring,
          Real.rpow_add hρpos, Real.rpow_one]
      have h2 : s⁻¹ * ρ ≥ 1 / 2 := by
        rw [ge_iff_le, ← sub_nonneg]
        have : s⁻¹ * ρ - 1 / 2 = s⁻¹ * (ρ - s / 2) := by field_simp
        rw [this]; exact mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ ρ ^ (1 - (finrank ℝ E : ℝ)) := Real.rpow_nonneg hρpos.le _
      rw [this]
      nlinarith
    have hΓs : |fundSolLoc s (x - y)| ≤ K * ρ ^ (2 - (finrank ℝ E : ℝ)) :=
      abs_fundSolLoc_sub_le hn hs hρ hρs
    -- assemble
    unfold remKernel
    have hgψ := (hCψ ((s⁻¹) • (x - y))).1
    have hΔψ := (hCψ ((s⁻¹) • (x - y))).2
    have hgψ' : ‖gradient (unitCut (E := E)) (s⁻¹ • (x - y))‖ ≤ Cψ :=
      hgψ.trans (le_max_left _ _)
    have hΔψ' : |Δ (unitCut (E := E)) (s⁻¹ • (x - y))| ≤ Cψ := hΔψ.trans (le_max_left _ _)
    set A := 2 * s⁻¹ * inner ℝ (gradient (unitCut (E := E)) (s⁻¹ • (x - y)))
      (gradient (fundSol (E := E)) (x - y)) with hA
    have hinner : |inner ℝ (gradient (unitCut (E := E)) (s⁻¹ • (x - y)))
        (gradient (fundSol (E := E)) (x - y))| ≤
        Cψ * ((sphereArea E)⁻¹ * ρ ^ (1 - (finrank ℝ E : ℝ))) := by
      calc _ ≤ ‖gradient (unitCut (E := E)) (s⁻¹ • (x - y))‖ *
              ‖gradient (fundSol (E := E)) (x - y)‖ := abs_real_inner_le_norm _ _
        _ ≤ _ := by rw [hgΓ]; gcongr
    have hs0 : 0 ≤ s⁻¹ := by positivity
    have hT1 : |A| ≤ 2 * s⁻¹ * (Cψ * ((sphereArea E)⁻¹ * ρ ^ (1 - (finrank ℝ E : ℝ)))) := by
      rw [hA, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_nonneg hs0]
      gcongr
    have hT2 : |s⁻¹ ^ 2 * Δ (unitCut (E := E)) (s⁻¹ • (x - y)) *
        fundSolLoc s (x - y)| ≤ s⁻¹ ^ 2 * (Cψ * (K * ρ ^ (2 - (finrank ℝ E : ℝ)))) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2)]
      rw [mul_assoc]
      gcongr
    calc |A + s⁻¹ ^ 2 * Δ (unitCut (E := E)) (s⁻¹ • (x - y)) * fundSolLoc s (x - y)|
        ≤ |A| + |s⁻¹ ^ 2 * Δ (unitCut (E := E)) (s⁻¹ • (x - y)) * fundSolLoc s (x - y)| :=
          abs_add_le _ _
      _ ≤ 2 * s⁻¹ * (Cψ * ((sphereArea E)⁻¹ * (2 * s⁻¹ * ρ ^ (2 - (finrank ℝ E : ℝ))))) +
          s⁻¹ ^ 2 * (Cψ * (K * ρ ^ (2 - (finrank ℝ E : ℝ)))) :=
        add_le_add (hT1.trans (by gcongr)) hT2
      _ = _ := by ring

/-- `n ≥ 3`: `|ψ_s(x − y) Γ(x − y)| ≤ |Γ(x − y)| = ((n − 2)σ_n)⁻¹ |x − y|^{2−n}`. -/
theorem abs_approxKernel_le_of_three_le (hn : 3 ≤ finrank ℝ E) (τ : ℝ) (x y : E) :
    |approxKernel Ω τ x y| ≤
      (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hne : finrank ℝ E ≠ 2 := by omega
  have hσ := sphereArea_pos (E := E)
  have hn' : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  unfold approxKernel
  rw [abs_mul]
  have hψ := unitCut_mem_Icc ((τ * bdist Ω y)⁻¹ • (x - y))
  have h1 : |unitCut ((τ * bdist Ω y)⁻¹ • (x - y))| ≤ 1 := by
    rw [abs_of_nonneg hψ.1]; exact hψ.2
  have h2 : |fundSolLoc (τ * bdist Ω y) (x - y)| =
      (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
    simp only [fundSolLoc, hne, ↓reduceIte, sub_zero, fundSol]
    rw [abs_div, abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (by positivity), dist_eq_norm]
    field_simp
  rw [h2]
  calc _ ≤ 1 * ((((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ *
      dist x y ^ (2 - (finrank ℝ E : ℝ))) :=
        mul_le_mul h1 le_rfl (by positivity) zero_le_one
    _ = _ := one_mul _

/-- `n = 2`: `|ψ_s(x − y) log(|x − y|/s)/2π| ≤ log₊(s/|x − y|)/2π`. -/
theorem abs_approxKernel_le_of_two (h2 : finrank ℝ E = 2) {τ : ℝ} {x y : E}
    (hs : 0 < τ * bdist Ω y) :
    ENNReal.ofReal |approxKernel Ω τ x y| ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * logKernel Ω τ x y := by
  have hσ : (0 : ℝ) < 2 * Real.pi := by positivity
  by_cases hxy : x = y
  · subst hxy
    have : logKernel Ω τ x x = ∞ := by simp [logKernel]
    rw [this, ENNReal.mul_top (by simp [Real.pi_pos]) ]
    exact le_top
  · have hρ : 0 < dist x y := dist_pos.2 hxy
    have hlk : logKernel Ω τ x y = ENNReal.ofReal (Real.log (τ * bdist Ω y / dist x y)) := by
      simp [logKernel, hxy]
    rw [hlk]
    by_cases hge : τ * bdist Ω y ≤ dist x y
    · rw [approxKernel_eq_zero hs hge]
      simp
    · push Not at hge
      have hlt : Real.log (τ * bdist Ω y / dist x y) > 0 :=
        Real.log_pos ((one_lt_div hρ).2 hge)
      have hψ := unitCut_mem_Icc ((τ * bdist Ω y)⁻¹ • (x - y))
      have hΓ : fundSolLoc (τ * bdist Ω y) (x - y) =
          -Real.log (τ * bdist Ω y / dist x y) / (2 * Real.pi) := by
        simp only [fundSolLoc, h2, ↓reduceIte]
        rw [fundSol_of_finrank_eq_two h2, ← dist_eq_norm,
          Real.log_div hs.ne' hρ.ne']
        ring
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold approxKernel
      rw [hΓ, abs_mul, abs_of_nonneg hψ.1, abs_div, abs_neg, abs_of_pos hlt,
        abs_of_pos hσ]
      calc _ ≤ 1 * (Real.log (τ * bdist Ω y / dist x y) / (2 * Real.pi)) :=
            mul_le_mul hψ.2 le_rfl (by positivity) zero_le_one
        _ = _ := by rw [one_mul]; field_simp

/-- **The polar integral** (`n = 2`): `∫ logKernel(x, y)^p dx = 2π Γ(p + 1) 2^{−p−1} (τδ(y))²`. -/
theorem lintegral_logKernel_rpow (h2 : finrank ℝ E = 2) {τ : ℝ} (hτ0 : 0 ≤ τ) (y : E) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ x, logKernel Ω τ x y ^ p =
      ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * (τ * bdist Ω y) ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hδ := bdist_nonneg Ω y
  have hs0 : 0 ≤ τ * bdist Ω y := mul_nonneg hτ0 hδ
  set s := τ * bdist Ω y with hsdef
  -- a.e. replace `logKernel` by the `ofReal log` expression
  have hae : ∀ᵐ x ∂(volume : Measure E), x ≠ y := by
    rw [ae_iff]
    simp
  have hcongr : ∫⁻ x, logKernel Ω τ x y ^ p =
      ∫⁻ x, ENNReal.ofReal (Real.log (s / ‖y - x‖)) ^ p := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp [logKernel, hx, dist_comm, dist_eq_norm, hsdef]
  rw [hcongr]
  have hsupp : Function.support (fun x : E ↦ ENNReal.ofReal (Real.log (s / ‖y - x‖)) ^ p) ⊆
      ball y s := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hnot
    apply hx
    have : Real.log (s / ‖y - x‖) ≤ 0 := by
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact Real.log_nonpos (by positivity) ((div_le_one (lt_of_lt_of_le h0 hnot)).2 hnot)
    rw [ENNReal.ofReal_of_nonpos this, ENNReal.zero_rpow_of_pos hp]
  rw [← setLIntegral_eq_of_support_subset hsupp, lintegral_ball_log_rpow y hs0 (by linarith),
    h2, sphereArea_of_finrank_eq_two h2]
  norm_num

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem enorm_le_ofReal_mul_edist_rpow {a c e : ℝ} {x y : E} (hc : 0 ≤ c)
    (hρ : 0 < dist x y) (h : |a| ≤ c * dist x y ^ e) :
    ‖a‖ₑ ≤ ENNReal.ofReal c * edist x y ^ e := by
  rw [Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal |a| ≤ ENNReal.ofReal (c * dist x y ^ e) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal c * edist x y ^ e := by
      rw [ENNReal.ofReal_mul hc, edist_dist, ENNReal.ofReal_rpow_of_pos hρ]

theorem lintegral_enorm_approxKernel_le [Nontrivial E] :
    ∃ C : ℝ, ∀ (Ω : Set E) (τ : ℝ) (y : E), 0 < τ * bdist Ω y →
      ∫⁻ x, ‖approxKernel Ω τ x y‖ₑ ≤ ENNReal.ofReal (C * (τ * bdist Ω y) ^ 2) := by
  by_cases h2 : finrank ℝ E = 2
  · refine ⟨1 / 4, fun Ω τ y hs => ?_⟩
    have hτ0 : 0 ≤ τ := by
      by_contra h
      nlinarith [not_le.mp h, bdist_nonneg Ω y]
    calc ∫⁻ x, ‖approxKernel Ω τ x y‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal (2 * Real.pi)⁻¹ * logKernel Ω τ x y ^ (1 : ℝ) := by
          refine lintegral_mono fun x => ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_one]
          exact abs_approxKernel_le_of_two h2 hs
      _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ x, logKernel Ω τ x y ^ (1 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 / 4 * (τ * bdist Ω y) ^ 2) := by
          rw [lintegral_logKernel_rpow h2 hτ0 y one_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
          field_simp
          norm_num
          ring
  · have hσ := sphereArea_pos (E := E)
    have hn3 : (finrank ℝ E : ℝ) - 2 ≠ 0 := by
      intro h; apply h2; exact_mod_cast (sub_eq_zero.1 h)
    have hc0 : 0 ≤ (|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ := by positivity
    refine ⟨(|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ * (sphereArea E / 2),
      fun Ω τ y hs => ?_⟩
    have habs : ∀ x : E, |approxKernel Ω τ x y| ≤
        (|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
      intro x
      unfold approxKernel
      rw [abs_mul]
      have hψ := unitCut_mem_Icc ((τ * bdist Ω y)⁻¹ • (x - y))
      have h1 : |unitCut ((τ * bdist Ω y)⁻¹ • (x - y))| ≤ 1 := by
        rw [abs_of_nonneg hψ.1]; exact hψ.2
      have h3 : |fundSolLoc (τ * bdist Ω y) (x - y)| =
          (|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
        simp only [fundSolLoc, h2, ↓reduceIte, sub_zero, fundSol]
        rw [abs_div, abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_mul,
          abs_of_pos hσ, dist_eq_norm]
        field_simp
      rw [h3]
      calc _ ≤ 1 * ((|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ *
          dist x y ^ (2 - (finrank ℝ E : ℝ))) :=
            mul_le_mul h1 le_rfl (by positivity) zero_le_one
        _ = _ := one_mul _
    have hsupp : Function.support (fun x ↦ ‖approxKernel Ω τ x y‖ₑ) ⊆
        ball y (τ * bdist Ω y) := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      rw [mem_ball, not_lt] at hnot
      apply hx
      simp [approxKernel_eq_zero hs hnot]
    rw [← setLIntegral_eq_of_support_subset hsupp]
    calc ∫⁻ x in ball y (τ * bdist Ω y), ‖approxKernel Ω τ x y‖ₑ
        ≤ ∫⁻ x in ball y (τ * bdist Ω y),
            ENNReal.ofReal (|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ *
              edist x y ^ (2 - (finrank ℝ E : ℝ)) := by
          refine setLIntegral_mono' measurableSet_ball fun x _ => ?_
          by_cases hxy : x = y
          · subst hxy
            have := habs x
            have h0 : (2 - (finrank ℝ E : ℝ)) ≠ 0 := by intro h; apply hn3; linarith
            simp only [dist_self, Real.zero_rpow h0, mul_zero] at this
            rw [Real.eNorm_eq_ofReal_abs, abs_nonpos_iff.1 this]
            simp
          · exact enorm_le_ofReal_mul_edist_rpow hc0 (dist_pos.2 hxy) (habs x)
      _ = ENNReal.ofReal (|(finrank ℝ E : ℝ) - 2| * sphereArea E)⁻¹ *
            ENNReal.ofReal (sphereArea E / 2 * (τ * bdist Ω y) ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_ball_edist_rpow_two_sub_gen y hs.le]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hc0]
          congr 1
          ring

theorem lintegral_enorm_remKernel_le (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (Ω : Set E) (τ : ℝ) (y : E), 0 < τ * bdist Ω y →
      ∫⁻ x, ‖remKernel Ω τ x y‖ₑ ≤ ENNReal.ofReal C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := sphereArea_pos (E := E)
  obtain ⟨Cr, hCr⟩ := exists_abs_remKernel_le (E := E) hn
  refine ⟨max Cr 0 * (2 * sphereArea E), fun Ω τ y hs => ?_⟩
  set s := τ * bdist Ω y
  calc ∫⁻ x, ‖remKernel Ω τ x y‖ₑ
      ≤ ∫⁻ x, (ball y (2 * s)).indicator (fun x ↦ ENNReal.ofReal (max Cr 0 * s⁻¹ ^ 2) *
        edist x y ^ (2 - (finrank ℝ E : ℝ))) x := by
        refine lintegral_mono fun x => ?_
        by_cases hz : dist x y < s / 2 ∨ s < dist x y
        · rw [remKernel_eq_zero hs hz]
          simp
        · push Not at hz
          have hmem : x ∈ ball y (2 * s) := by
            rw [mem_ball]; linarith [hz.1, hz.2]
          rw [indicator_of_mem hmem]
          have hρ : 0 < dist x y := lt_of_lt_of_le (by positivity) hz.1
          refine enorm_le_ofReal_mul_edist_rpow (by positivity) hρ ?_
          refine (hCr Ω τ x y hs hz.1).trans ?_
          have : 0 ≤ s⁻¹ ^ 2 * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by positivity
          nlinarith [le_max_left Cr 0]
    _ = ∫⁻ x in ball y (2 * s), ENNReal.ofReal (max Cr 0 * s⁻¹ ^ 2) *
          edist x y ^ (2 - (finrank ℝ E : ℝ)) := lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal (max Cr 0 * s⁻¹ ^ 2) *
          ENNReal.ofReal (sphereArea E / 2 * (2 * s) ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_ball_edist_rpow_two_sub hn y (by positivity)]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Localization**: the `y` whose cut-off ball `B̄(y, τδ(y))` meets a compact `K ⊆ Ω` lie in a
compact subset of `Ω` (`δ(y) ≥ min_K δ/(1 + τ)`). -/
theorem exists_isCompact_approx_support [Nontrivial E] (hΩ : IsC2Domain Ω) {τ : ℝ} (hτ0 : 0 ≤ τ)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧ ∀ y ∈ Ω, ∀ x ∈ K, dist x y ≤ τ * bdist Ω y → y ∈ L := by
  obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (continuous_bdist Ω).continuousOn
    (fun x hx => bdist_pos hΩ.isOpen hΩ.ne_univ (hKΩ hx))
  have hε : 0 < m / (1 + τ) := by positivity
  refine ⟨{y | m / (1 + τ) ≤ bdist Ω y}, isCompact_setOf_le_bdist hΩ.isBounded hε,
    setOf_le_bdist_subset hε, fun y _ x hx hd => ?_⟩
  change m / (1 + τ) ≤ bdist Ω y
  rw [div_le_iff₀ (by linarith)]
  have h1 := bdist_le_bdist_add_dist Ω y x
  rw [dist_comm y x] at h1
  have := hmle x hx
  nlinarith

/-- Integrability on `volume × μ|_Ω` from a uniform bound of the `x`-integrals and a compact
set `L ⊆ Ω` carrying the support in `y`. -/
theorem integrable_prod_of_local_bound (hΩo : IsOpen Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {G : E → E → ℝ}
    (hG : Measurable (Function.uncurry G)) {L : Set E} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hzero : ∀ y ∈ Ω, y ∉ L → ∀ x, G x y = 0)
    (hbound : ∀ y ∈ Ω, ∫⁻ x, ‖G x y‖ₑ ≤ B) :
    Integrable (fun q : E × E ↦ G q.1 q.2) (volume.prod (μ.restrict Ω)) := by
  have : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩo hμ
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hm : AEMeasurable (fun a : E × E ↦ ‖G a.1 a.2‖ₑ) (volume.prod (μ.restrict Ω)) :=
    hG.eNorm.aemeasurable
  rw [lintegral_prod_symm _ hm]
  calc ∫⁻ y, ∫⁻ x, ‖G x y‖ₑ ∂volume ∂(μ.restrict Ω)
      ≤ ∫⁻ y, L.indicator (fun _ ↦ B) y ∂(μ.restrict Ω) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hΩo.measurableSet] with y hy
        by_cases hyL : y ∈ L
        · rw [indicator_of_mem hyL]; exact hbound y hy
        · rw [indicator_of_notMem hyL]
          simp [hzero y hy hyL]
    _ = B * (μ.restrict Ω) L := by
        rw [lintegral_indicator hL.measurableSet]; simp
    _ < ∞ := by
        refine ENNReal.mul_lt_top hB.lt_top ?_
        exact (Measure.restrict_apply_le _ _).trans_lt (hμ L hL hLΩ)

/-- Fubini integrability for `K(μ)`: `(x, y) ↦ approxKernel(x, y) ΔΦ(x)` on `volume × μ|_Ω`. -/
theorem integrable_approxKernel_mul_laplacian [Nontrivial E] (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ approxKernel Ω τ q.1 q.2 * Δ Φ q.1) (volume.prod (μ.restrict Ω)) :=
  by
  obtain ⟨C₀, hC₀⟩ := lintegral_enorm_approxKernel_le (E := E)
  have hΔc : Continuous (Δ Φ) := (hΦ.laplacian.contDiff (k := 0)).continuous
  obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support hΦ.laplacian.2.1
  obtain ⟨L, hL, hLΩ, hLsupp⟩ := exists_isCompact_approx_support hΩ hτ0.le
    hΦ.hasCompactSupport hΦ.tsupport_subset
  refine integrable_prod_of_local_bound hΩ.isOpen hμ
    (G := fun x y ↦ approxKernel Ω τ x y * Δ Φ x) ?_ hL hLΩ
    (B := ENNReal.ofReal (max M 0 * (max C₀ 0 * (τ * diam Ω) ^ 2))) ENNReal.ofReal_ne_top
    ?_ ?_
  · exact (measurable_approxKernel τ).mul (hΔc.measurable.comp measurable_fst)
  · intro y hyΩ hyL x
    by_cases hx : x ∈ tsupport Φ
    · have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩ.isOpen hΩ.ne_univ hyΩ)
      have : ¬ dist x y ≤ τ * bdist Ω y := fun h ↦ hyL (hLsupp y hyΩ x hx h)
      rw [approxKernel_eq_zero hs (not_le.1 this).le, zero_mul]
    · rw [laplacian_eq_zero_of_notMem_tsupport hx, mul_zero]
  · intro y hyΩ
    have hδ := bdist_pos hΩ.isOpen hΩ.ne_univ hyΩ
    have hs : 0 < τ * bdist Ω y := mul_pos hτ0 hδ
    have hδD : bdist Ω y ≤ diam Ω := bdist_le_diam hΩ.isBounded y
    calc ∫⁻ x, ‖approxKernel Ω τ x y * Δ Φ x‖ₑ
        ≤ ∫⁻ x, ‖approxKernel Ω τ x y‖ₑ * ENNReal.ofReal (max M 0) := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_mul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left _ _))
      _ = (∫⁻ x, ‖approxKernel Ω τ x y‖ₑ) * ENNReal.ofReal (max M 0) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₀ * (τ * bdist Ω y) ^ 2) * ENNReal.ofReal (max M 0) := by
          gcongr
          exact hC₀ Ω τ y hs
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul' (le_max_right M 0)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (τ * bdist Ω y) ^ 2 ≤ (τ * diam Ω) ^ 2 := by
            gcongr
          have h2 : C₀ ≤ max C₀ 0 := le_max_left _ _
          have h3 : 0 ≤ max M 0 := le_max_right _ _
          have h4 : 0 ≤ (τ * bdist Ω y) ^ 2 := by positivity
          nlinarith [mul_le_mul h2 h1 h4 (le_max_right C₀ 0)]
      

/-- Fubini integrability for `R(μ)`: `(x, y) ↦ remKernel(x, y) Φ(x)` on `volume × μ|_Ω`. -/
theorem integrable_remKernel_mul (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ remKernel Ω τ q.1 q.2 * Φ q.1) (volume.prod (μ.restrict Ω)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C₀, hC₀⟩ := lintegral_enorm_remKernel_le (E := E) hn
  have hΦc : Continuous Φ := (hΦ.contDiff (k := 0)).continuous
  obtain ⟨M, hM⟩ := hΦc.bounded_above_of_compact_support hΦ.hasCompactSupport
  obtain ⟨L, hL, hLΩ, hLsupp⟩ := exists_isCompact_approx_support hΩ hτ0.le
    hΦ.hasCompactSupport hΦ.tsupport_subset
  refine integrable_prod_of_local_bound hΩ.isOpen hμ
    (G := fun x y ↦ remKernel Ω τ x y * Φ x) ?_ hL hLΩ
    (B := ENNReal.ofReal C₀ * ENNReal.ofReal (max M 0)) (by finiteness) ?_ ?_
  · exact (measurable_remKernel τ).mul (hΦc.measurable.comp measurable_fst)
  · intro y hyΩ hyL x
    by_cases hx : x ∈ tsupport Φ
    · have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩ.isOpen hΩ.ne_univ hyΩ)
      have : ¬ dist x y ≤ τ * bdist Ω y := fun h ↦ hyL (hLsupp y hyΩ x hx h)
      rw [remKernel_eq_zero hs (Or.inr (not_le.1 this)), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · intro y hyΩ
    have hs : 0 < τ * bdist Ω y := mul_pos hτ0 (bdist_pos hΩ.isOpen hΩ.ne_univ hyΩ)
    calc ∫⁻ x, ‖remKernel Ω τ x y * Φ x‖ₑ
        ≤ ∫⁻ x, ‖remKernel Ω τ x y‖ₑ * ENNReal.ofReal (max M 0) := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_mul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left _ _))
      _ = (∫⁻ x, ‖remKernel Ω τ x y‖ₑ) * ENNReal.ofReal (max M 0) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact hC₀ Ω τ y hs

/-- **`ΔK(μ) = μ + R(μ)`** weakly on `Ω` (p. 579), for `μ` finite on the compact subsets of `Ω`. -/
theorem integral_approxSol_mul_laplacian (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    ∫ x, approxSol Ω τ μ x * Δ Φ x = ∫ x, Φ x ∂μ + ∫ x in Ω, approxRem Ω τ μ x * Φ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΩo := hΩ.isOpen
  have : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩo hμ
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.contDiff
  have hI1 := integrable_approxKernel_mul_laplacian hΩ hμ hτ0 hΦ
  have hI2 := integrable_remKernel_mul hn hΩ hμ hτ0 hΦ
  have hs : ∀ y ∈ Ω, 0 < τ * bdist Ω y := fun y hy ↦
    mul_pos hτ0 (bdist_pos hΩo hΩ.ne_univ hy)
  have e1 : ∫ x, approxSol Ω τ μ x * Δ Φ x =
      ∫ y, ∫ x, approxKernel Ω τ x y * Δ Φ x ∂volume ∂(μ.restrict Ω) := by
    have h : ∀ x, approxSol Ω τ μ x * Δ Φ x =
        ∫ y, approxKernel Ω τ x y * Δ Φ x ∂(μ.restrict Ω) := fun x ↦ by
      unfold approxSol
      rw [integral_mul_const]
    simp_rw [h]
    exact integral_integral_swap (f := fun x y ↦ approxKernel Ω τ x y * Δ Φ x) hI1
  have e2 : ∫ y, ∫ x, approxKernel Ω τ x y * Δ Φ x ∂volume ∂(μ.restrict Ω) =
      ∫ y, (Φ y + ∫ x, remKernel Ω τ x y * Φ x) ∂(μ.restrict Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with y hy
    exact integral_approxKernel_mul_laplacian (hs y hy) hΦ2 hΦ.hasCompactSupport
  have hΦint : Integrable Φ (μ.restrict Ω) := (hΦ.integrable hμ).restrict
  have hrem : Integrable (fun y ↦ ∫ x, remKernel Ω τ x y * Φ x ∂volume) (μ.restrict Ω) :=
    hI2.integral_prod_right
  have e3 : ∫ y, ∫ x, remKernel Ω τ x y * Φ x ∂volume ∂(μ.restrict Ω) =
      ∫ x, approxRem Ω τ μ x * Φ x := by
    rw [← integral_integral_swap (f := fun x y ↦ remKernel Ω τ x y * Φ x) hI2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (∫ y, remKernel Ω τ x y * Φ x ∂(μ.restrict Ω)) = approxRem Ω τ μ x * Φ x
    unfold approxRem
    rw [integral_mul_const]
  have e4 : ∫ x in Ω, approxRem Ω τ μ x * Φ x = ∫ x, approxRem Ω τ μ x * Φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hΦ.eq_zero_of_notMem hx, mul_zero]
  have e5 : ∫ y, Φ y ∂(μ.restrict Ω) = ∫ x, Φ x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hΦ.eq_zero_of_notMem hx
  rw [e1, e2, integral_add hΦint hrem, e3, e4, e5]

end Approx

end BrOC
