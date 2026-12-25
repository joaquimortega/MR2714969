/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Mollifier

/-!
# The fundamental solution of `Δ` on `E` and its radial regularizations (M01)

See `blueprint/M01_Fundamental.md` §4–§6.

* `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ` solves `4t h' + 2n h = p` on all of `ℝ` and is smooth
  when `p` is (the radial ODE in the variable `t = ‖x‖²`; smoothness at `t = 0` is free).
* `fundSol` `= Γ`: `Γ(x) = log‖x‖ / σ₂` (`n = 2`, `σ₂ = 2π`) and `Γ(x) = −‖x‖^{2−n}/((n−2)σ_n)`
  (`n ≠ 2`); `Γ(0) = 0` (junk value).
* `fundSolReg ε` `= Γ_ε = G_ε(‖·‖²)` with `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n η_ε`: smooth,
  `ΔΓ_ε = η_ε`, `Γ_ε = Γ` off `B(0, ε)`, `Γ ≤ Γ_ε ≤ Γ(ε·)` on `B(0, ε)`, nondecreasing in `ε`, and
  the master formula `Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − ∫_{B(0,s)} η_ε) ds`.
* The representation formula `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` for `Φ ∈ C²_c(E)`.
* `‖D^k Γ(x)‖ ≤ C_k ‖x‖^{2−n−k}` for `k ≥ 1` (homogeneity and compactness of the sphere).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## The radial ODE `4t h' + 2n h = p` -/

/-- `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ`; for `t > 0` it equals
`½ t^{−n/2} ∫₀^{√t} s^{n−1} p(s²) ds`. -/
def radialAvg (n : ℕ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  2⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ (n - 1) * p (t * σ ^ 2)

theorem contDiff_radialAvg (n : ℕ) {p : ℝ → ℝ} {k : ℕ∞} (hp : ContDiff ℝ k p) :
    ContDiff ℝ k (radialAvg n p) := by
  unfold radialAvg
  have h : ContDiff ℝ k (fun x : ℝ × ℝ ↦ x.2 ^ (n - 1) * p (x.1 * x.2 ^ 2)) :=
    (contDiff_snd.pow _).mul (hp.comp (contDiff_fst.mul (contDiff_snd.pow 2)))
  exact contDiff_const.mul (h.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))

/-- Derivative of `radialAvg n p`: differentiation under the integral sign. -/
theorem hasDerivAt_radialAvg (n : ℕ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (t : ℝ) :
    HasDerivAt (radialAvg n p)
      (2⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ (n - 1) * (deriv p (t * σ ^ 2) * σ ^ 2)) t := by
  have hf : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ x.2 ^ (n - 1) * p (x.1 * x.2 ^ 2)) :=
    (contDiff_snd.pow _).mul (hp.comp (contDiff_fst.mul (contDiff_snd.pow 2)))
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (u := Set.univ)
    (a := 0) (b := 1) (x₀ := t) (f := fun x σ ↦ σ ^ (n - 1) * p (x * σ ^ 2)) Filter.univ_mem
    hf.contDiffOn
  have key : ∀ σ : ℝ, fderiv ℝ (fun x ↦ σ ^ (n - 1) * p (x * σ ^ 2)) t =
      (σ ^ (n - 1) * (deriv p (t * σ ^ 2) * σ ^ 2)) • (1 : ℝ →L[ℝ] ℝ) := by
    intro σ
    have h1 : HasDerivAt (fun x : ℝ ↦ x * σ ^ 2) (σ ^ 2) t := by
      simpa using (hasDerivAt_id t).mul_const (σ ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ σ ^ (n - 1) * p (x * σ ^ 2))
        (σ ^ (n - 1) * (deriv p (t * σ ^ 2) * σ ^ 2)) t :=
      (((hp.differentiable (by simp)) (t * σ ^ 2)).hasDerivAt.comp t h1).const_mul (σ ^ (n - 1))
    rw [h2.hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  simp_rw [key, intervalIntegral.integral_smul_const] at h
  have h3 := h.hasDerivAt
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one] at h3
  exact h3.const_mul 2⁻¹

/-- **The radial ODE**: `4t h'(t) + 2n h(t) = p(t)` for every `t ∈ ℝ`. -/
theorem radialAvg_ode {n : ℕ} (hn : 0 < n) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (t : ℝ) :
    4 * t * deriv (radialAvg n p) t + 2 * n * radialAvg n p t = p t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [(hasDerivAt_radialAvg (m + 1) hp t).deriv]
  have hpd : Differentiable ℝ p := hp.differentiable (by simp)
  have hu : ∀ σ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * σ ^ m) σ := fun σ _ ↦ by
    simpa using hasDerivAt_pow (m + 1) σ
  have hv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ p (t * x ^ 2))
      (deriv p (t * σ ^ 2) * (t * (2 * σ))) σ := fun σ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ t * x ^ 2) (t * (2 * σ)) σ := by
      simpa using ((hasDerivAt_pow 2 σ).const_mul t)
    exact (hpd (t * σ ^ 2)).hasDerivAt.comp σ h1
  have hcont : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (by apply Continuous.intervalIntegrable; fun_prop)
    (Continuous.intervalIntegrable
      ((hcont.comp (by fun_prop : Continuous fun x : ℝ ↦ t * x ^ 2)).mul
        (by fun_prop : Continuous fun x : ℝ ↦ t * (2 * x))) _ _)
  have e1 : ∀ σ : ℝ, σ ^ (m + 1) * (deriv p (t * σ ^ 2) * (t * (2 * σ))) =
      2 * t * (σ ^ (m + 1 - 1) * (deriv p (t * σ ^ 2) * σ ^ 2)) := fun σ ↦ by
    simp only [Nat.add_sub_cancel]; ring
  simp_rw [e1] at ibp
  rw [intervalIntegral.integral_const_mul, one_pow, one_pow, one_mul, zero_pow (by omega),
    zero_mul, sub_zero, mul_one] at ibp
  unfold radialAvg
  simp only [Nat.add_sub_cancel] at ibp ⊢
  push_cast at ibp ⊢
  have e2 : ∀ σ : ℝ, (↑m + 1) * σ ^ m * p (t * σ ^ 2) = (↑m + 1) * (σ ^ m * p (t * σ ^ 2)) :=
    fun σ ↦ by ring
  simp_rw [e2, intervalIntegral.integral_const_mul] at ibp
  linarith

theorem radialAvg_nonneg (n : ℕ) {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t) (t : ℝ) :
    0 ≤ radialAvg n p t := by
  unfold radialAvg
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun σ hσ ↦
    mul_nonneg (pow_nonneg hσ.1 _) (hp _))

/-- For `t > 0`: `radialAvg n p t = ½ (√t)^{−n} ∫₀^{√t} s^{n−1} p(s²) ds`. -/
theorem radialAvg_eq_of_pos {n : ℕ} (hn : 0 < n) (p : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    radialAvg n p t = 2⁻¹ * (√t ^ n)⁻¹ * ∫ s in (0 : ℝ)..√t, s ^ (n - 1) * p (s ^ 2) := by
  have hc : 0 < √t := Real.sqrt_pos.2 ht
  have e : ∀ σ : ℝ, σ ^ (n - 1) * p (t * σ ^ 2) =
      (√t ^ (n - 1))⁻¹ * ((√t * σ) ^ (n - 1) * p ((√t * σ) ^ 2)) := fun σ ↦ by
    have : (√t * σ) ^ 2 = t * σ ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
    rw [this, mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  unfold radialAvg
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ s ^ (n - 1) * p (s ^ 2)) hc.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  have : √t ^ n = √t ^ (n - 1) * √t := by
    rw [← pow_succ]; congr 1; omega
  rw [this, mul_inv]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The fundamental solution `Γ` -/

variable (E) in
/-- `Γ` as a function of `t = ‖x‖²`: `G(t) = log t / (2σ₂)` (`n = 2`),
`G(t) = −t^{1−n/2}/((n − 2)σ_n)` (`n ≠ 2`).  For `t > 0`, `G'(t) = t^{−n/2}/(2σ_n)`. -/
def fundProfile (t : ℝ) : ℝ :=
  if finrank ℝ E = 2 then Real.log t / (2 * sphereArea E)
  else -(t ^ (1 - (finrank ℝ E : ℝ) / 2)) / (((finrank ℝ E : ℝ) - 2) * sphereArea E)

/-- The **fundamental solution** of `Δ` on `E`: `Γ(x) = log ‖x‖ / σ₂` if `n = 2` (`σ₂ = 2π`),
`Γ(x) = −‖x‖^{2−n} / ((n − 2) σ_n)` otherwise (`n = finrank ℝ E`, `σ_n = sphereArea E`).
`ΔΓ = δ₀` in the sense of distributions (`integral_fundSol_mul_laplacian`); `Γ(0) = 0`. -/
def fundSol (x : E) : ℝ :=
  if finrank ℝ E = 2 then Real.log ‖x‖ / sphereArea E
  else -(‖x‖ ^ (2 - (finrank ℝ E : ℝ))) / (((finrank ℝ E : ℝ) - 2) * sphereArea E)

theorem fundSol_eq_fundProfile (x : E) : fundSol x = fundProfile E (‖x‖ ^ 2) := by
  unfold fundSol fundProfile
  split_ifs with h
  · rw [Real.log_pow]; push_cast; ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 3
    push_cast; ring

theorem hasDerivAt_fundProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fundProfile E) ((2 * sphereArea E)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2)) t := by
  by_cases h : finrank ℝ E = 2
  · have hf : fundProfile E = fun t ↦ Real.log t / (2 * sphereArea E) := by
      funext t; simp [fundProfile, h]
    have hn : (finrank ℝ E : ℝ) = 2 := by exact_mod_cast h
    rw [hf, hn]
    have := (Real.hasDerivAt_log ht.ne').div_const (2 * sphereArea E)
    convert this using 1
    have : (-(2 : ℝ) / 2) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]; ring
  · have hf : fundProfile E = fun t ↦
        -(t ^ (1 - (finrank ℝ E : ℝ) / 2)) / (((finrank ℝ E : ℝ) - 2) * sphereArea E) := by
      funext t; simp [fundProfile, h]
    have hn : (finrank ℝ E : ℝ) - 2 ≠ 0 := fun h' ↦
      h (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) = 2))
    rw [hf]
    have := (((Real.hasDerivAt_rpow_const (p := 1 - (finrank ℝ E : ℝ) / 2)
      (Or.inl ht.ne')).neg).div_const
      (((finrank ℝ E : ℝ) - 2) * sphereArea E))
    convert this using 1
    have e : (1 - (finrank ℝ E : ℝ) / 2 - 1) = -(finrank ℝ E : ℝ) / 2 := by ring
    rw [e]
    by_cases hs : sphereArea E = 0
    · simp [hs]
    · field_simp
      ring

theorem fundSol_of_finrank_eq_two (h : finrank ℝ E = 2) (x : E) :
    fundSol x = Real.log ‖x‖ / (2 * Real.pi) := by
  simp [fundSol, h, sphereArea_of_finrank_eq_two h]

theorem fundSol_neg (x : E) : fundSol (-x) = fundSol x := by
  simp [fundSol]

theorem fundSol_sub_comm (x y : E) : fundSol (x - y) = fundSol (y - x) := by
  rw [← neg_sub, fundSol_neg]

/-- Homogeneity, `n ≠ 2`: `Γ(c x) = c^{2−n} Γ(x)` for `c > 0`. -/
theorem fundSol_smul_of_ne_two (h : finrank ℝ E ≠ 2) {c : ℝ} (hc : 0 < c) (x : E) :
    fundSol (c • x) = c ^ (2 - (finrank ℝ E : ℝ)) * fundSol x := by
  unfold fundSol
  simp only [h, ↓reduceIte]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    Real.mul_rpow hc.le (norm_nonneg _)]
  ring

/-- Homogeneity, `n = 2`: `Γ(c x) = Γ(x) + log c / (2π)` for `c > 0`, `x ≠ 0`. -/
theorem fundSol_smul_of_eq_two (h : finrank ℝ E = 2) {c : ℝ} (hc : 0 < c) {x : E} (hx : x ≠ 0) :
    fundSol (c • x) = fundSol x + Real.log c / (2 * Real.pi) := by
  unfold fundSol
  simp only [h, ↓reduceIte]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    Real.log_mul hc.ne' (norm_ne_zero_iff.2 hx), sphereArea_of_finrank_eq_two h]
  ring

theorem contDiffAt_fundProfile {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ (⊤ : ℕ∞) (fundProfile E) t := by
  by_cases h : finrank ℝ E = 2
  · have hf : fundProfile E = fun t ↦ Real.log t / (2 * sphereArea E) := by
      funext t; simp [fundProfile, h]
    rw [hf]
    exact (Real.contDiffAt_log.2 ht.ne').div_const _
  · have hf : fundProfile E = fun t ↦
        -(t ^ (1 - (finrank ℝ E : ℝ) / 2)) / (((finrank ℝ E : ℝ) - 2) * sphereArea E) := by
      funext t; simp [fundProfile, h]
    rw [hf]
    exact ((Real.contDiffAt_rpow_const_of_ne ht.ne').neg).div_const _

theorem contDiffOn_fundSol : ContDiffOn ℝ (⊤ : ℕ∞) (fundSol (E := E)) {0}ᶜ := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hf : fundSol (E := E) = fun y ↦ fundProfile E (‖y‖ ^ 2) := funext fundSol_eq_fundProfile
  rw [hf]
  refine ContDiffAt.contDiffWithinAt ?_
  exact (contDiffAt_fundProfile (by positivity)).comp x (contDiff_norm_sq ℝ).contDiffAt

theorem laplacian_fundSol {x : E} (hx : x ≠ 0) : Δ (fundSol (E := E)) x = 0 := by
  have ht : 0 < ‖x‖ ^ 2 := by positivity
  have hf : fundSol (E := E) = fun y ↦ fundProfile E (‖y‖ ^ 2) := funext fundSol_eq_fundProfile
  have hev : deriv (fundProfile E) =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun s ↦ (2 * sphereArea E)⁻¹ * s ^ (-(finrank ℝ E : ℝ) / 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_fundProfile hs).deriv
  have hd2 : deriv (deriv (fundProfile E)) (‖x‖ ^ 2) =
      (2 * sphereArea E)⁻¹ *
        ((-(finrank ℝ E : ℝ) / 2) * (‖x‖ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2 - 1)) := by
    rw [hev.deriv_eq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _).deriv
  have hcd : ContDiffAt ℝ 2 (fundProfile E) (‖x‖ ^ 2) :=
    (contDiffAt_fundProfile ht).of_le (WithTop.coe_le_coe.2 le_top)
  rw [hf, laplacian_comp_normSq hcd, hd2, (hasDerivAt_fundProfile ht).deriv,
    Real.rpow_sub_one ht.ne']
  field_simp
  ring

theorem harmonicOnNhd_fundSol : HarmonicOnNhd (fundSol (E := E)) {0}ᶜ := by
  intro x hx
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  refine ⟨?_, ?_⟩
  · exact (((contDiffOn_fundSol).contDiffAt (hopen.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top))
  · filter_upwards [hopen.mem_nhds hx] with y hy using laplacian_fundSol hy

theorem locallyIntegrable_fundSol [Nontrivial E] : LocallyIntegrable (fundSol (E := E)) := by
  by_cases h : finrank ℝ E = 2
  · have hf : fundSol (E := E) = fun x ↦ (sphereArea E)⁻¹ • Real.log ‖x‖ := by
      funext x; simp [fundSol, h, div_eq_inv_mul]
    rw [hf]
    exact locallyIntegrable_log_norm.smul (𝕜 := ℝ) _
  · have hf : fundSol (E := E) = fun x ↦
        (-(((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹) • ‖x‖ ^ (-((finrank ℝ E : ℝ) - 2)) := by
      funext x
      simp only [fundSol, h, ↓reduceIte, smul_eq_mul, neg_sub]
      ring
    rw [hf]
    exact (locallyIntegrable_norm_rpow (by linarith : (finrank ℝ E : ℝ) - 2 < finrank ℝ E)).smul
      (𝕜 := ℝ) _

/-- `‖DΓ(x)‖ = ‖x‖^{1−n} / σ_n` for `x ≠ 0`. -/
theorem norm_fderiv_fundSol [Nontrivial E] {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ fundSol x‖ = (sphereArea E)⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ht : 0 < ‖x‖ ^ 2 := by positivity
  have hf : fundSol (E := E) = fun y ↦ fundProfile E (‖y‖ ^ 2) := funext fundSol_eq_fundProfile
  have hσ := sphereArea_pos (E := E)
  have h1 := (hasDerivAt_fundProfile (E := E) ht).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [hf]
  rw [show (fun y : E ↦ fundProfile E (‖y‖ ^ 2)) = fundProfile E ∘ fun x ↦ ‖x‖ ^ 2 from rfl,
    h1.fderiv]
  have e : (‖x‖ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) = ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxn.le]; congr 1; push_cast; ring
  rw [e, show (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x by rw [two_nsmul, two_smul],
    norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show (1 : ℝ) - finrank ℝ E = -(finrank ℝ E : ℝ) + 1 by ring, Real.rpow_add_one hxn.ne']
  field_simp

/-- Homogeneity of the derivatives of `Γ`: `‖D^kΓ(c y)‖ = c^{2−n−k} ‖D^kΓ(y)‖` for `k ≥ 1`,
`c > 0`, `y ≠ 0` (for `n = 2` the additive constant `log c / 2π` disappears since `k ≥ 1`). -/
theorem norm_iteratedFDeriv_fundSol_smul {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {y : E}
    (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ k fundSol (c • y)‖ =
      c ^ (2 - (finrank ℝ E : ℝ) - k) * ‖iteratedFDeriv ℝ k fundSol y‖ := by
  have hc0 : c ≠ 0 := hc.ne'
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hcy : c • y ≠ 0 := smul_ne_zero hc0 hy
  -- the linear equivalence `z ↦ c • z`
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc0)
  have hA : ∀ z, A z = c • z := fun z ↦ rfl
  have h1 := A.iteratedFDerivWithin_comp_right (fundSol (E := E)) hopen.uniqueDiffOn
    (x := y) (by simpa [hA] using hcy) k
  have hpre : A ⁻¹' ({0}ᶜ : Set E) = {0}ᶜ := by
    ext z; simp [hA, hc0]
  rw [hpre, iteratedFDerivWithin_of_isOpen k hopen (show y ∈ ({0}ᶜ : Set E) from hy),
    iteratedFDerivWithin_of_isOpen k hopen (show A y ∈ ({0}ᶜ : Set E) from hcy)] at h1
  -- the left-hand side by homogeneity
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, ∀ z : E, z ≠ 0 →
      fundSol (c • z) = c ^ (2 - (finrank ℝ E : ℝ)) * fundSol z + β := by
    by_cases h : finrank ℝ E = 2
    · refine ⟨Real.log c / (2 * Real.pi), fun z hz ↦ ?_⟩
      rw [fundSol_smul_of_eq_two h hc hz]
      simp [h]
    · exact ⟨0, fun z _ ↦ by simp [fundSol_smul_of_ne_two h hc]⟩
  have hfy : ContDiffAt ℝ k (fundSol (E := E)) y :=
    ((contDiffOn_fundSol.contDiffAt (hopen.mem_nhds hy)).of_le (by exact_mod_cast le_top))
  have hev : (fundSol ∘ A) =ᶠ[𝓝 y]
      fun z ↦ c ^ (2 - (finrank ℝ E : ℝ)) * fundSol z + β := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact hβ z hz
  have h2 : iteratedFDeriv ℝ k (fundSol ∘ A) y =
      c ^ (2 - (finrank ℝ E : ℝ)) • iteratedFDeriv ℝ k (fundSol (E := E)) y := by
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
    have e : (fun z : E ↦ c ^ (2 - (finrank ℝ E : ℝ)) * fundSol z + β) =
        (fun z ↦ c ^ (2 - (finrank ℝ E : ℝ)) • fundSol z) + fun _ ↦ β := by
      funext z; simp
    rw [e, iteratedFDeriv_add_apply (hfy.const_smul _) contDiffAt_const,
      iteratedFDeriv_const_smul_apply' hfy,
      iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.1 hk), Pi.zero_apply, add_zero]
  -- the right-hand side
  have h3 : (iteratedFDeriv ℝ k (fundSol (E := E)) (c • y)).compContinuousLinearMap
      (fun _ ↦ (A : E →L[ℝ] E)) = c ^ k • iteratedFDeriv ℝ k (fundSol (E := E)) (c • y) := by
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe,
      hA, smul_apply]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [h2, hA, h3] at h1
  have h4 := congrArg norm h1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at h4
  rw [Real.rpow_sub hc, Real.rpow_natCast]
  field_simp
  linarith

/-- **Derivative bounds**: for `k ≥ 1` there is `C_k` with `‖D^k Γ(x)‖ ≤ C_k ‖x‖^{2−n−k}`,
`x ≠ 0` (homogeneity of degree `2 − n − k` and compactness of the unit sphere). -/
theorem exists_norm_iteratedFDeriv_fundSol_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ k fundSol x‖ ≤ C * ‖x‖ ^ (2 - (finrank ℝ E : ℝ) - k) := by
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hcont : ContinuousOn (fun y : E ↦ ‖iteratedFDeriv ℝ k (fundSol (E := E)) y‖) {0}ᶜ := by
    have h := (contDiffOn_fundSol (E := E)).of_le (m := (k : WithTop ℕ∞))
      (by exact_mod_cast le_top) |>.continuousOn_iteratedFDerivWithin le_rfl hopen.uniqueDiffOn
    refine (h.congr fun y hy ↦ (iteratedFDerivWithin_of_isOpen k hopen hy).symm).norm
  have hsub : sphere (0 : E) 1 ⊆ {0}ᶜ := fun z hz ↦ by
    simp only [mem_sphere_iff_norm, sub_zero] at hz
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl; simp at hz
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨C, fun x hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hxn.ne']
  have h1 := norm_iteratedFDeriv_fundSol_smul (E := E) hk hxn (y := ‖x‖⁻¹ • x)
    (hsub hu)
  rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul] at h1
  rw [h1, mul_comm]
  have := hC _ hu
  simp only [norm_norm] at this
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-! ## Ball masses of the mollifier -/

/-- Scaling of the ball masses: `∫_{B(0, εr)} η_ε = ∫_{B(0, r)} η_1`. -/
theorem integral_ball_mollifier_scale {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x in ball (0 : E) (ε * r), mollifier ε x = ∫ x in ball (0 : E) r, mollifier 1 x := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have e : ∀ x : E, (ball (0 : E) (ε * r)).indicator (mollifier ε) x =
      (ε ^ finrank ℝ E)⁻¹ * (ball (0 : E) r).indicator (mollifier 1) (ε⁻¹ • x) := by
    intro x
    have hmem : x ∈ ball (0 : E) (ε * r) ↔ ε⁻¹ • x ∈ ball (0 : E) r := by
      simp only [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
      rw [inv_mul_lt_iff₀ hε]
    by_cases h : x ∈ ball (0 : E) (ε * r)
    · rw [indicator_of_mem h, indicator_of_mem (hmem.1 h), mollifier_eq_smul hε]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h (hmem.2 h')), mul_zero]
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume
    (fun x : E ↦ (ball (0 : E) r).indicator (mollifier 1) x) ε]
  rw [abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

theorem integral_ball_mollifier_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ ∫ x in ball (0 : E) r, mollifier ε x :=
  setIntegral_nonneg measurableSet_ball fun x _ ↦ mollifier_nonneg hε.le x

theorem integral_ball_mollifier_le_one {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x in ball (0 : E) r, mollifier ε x ≤ 1 := by
  rw [← integral_mollifier (E := E) hε]
  exact setIntegral_le_integral
    ((contDiff_mollifier ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hε))
    (Eventually.of_forall fun x ↦ mollifier_nonneg hε.le x)

theorem integral_ball_mollifier_of_le {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    ∫ x in ball (0 : E) r, mollifier ε x = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_mollifier hε]
  intro x hx
  apply mollifier_eq_zero hε
  simp only [mem_ball_zero_iff, not_lt] at hx
  linarith

/-- The ball mass is nonincreasing in the scale: `ε ≤ ε'` ⇒ `∫_{B(0,r)} η_{ε'} ≤ ∫_{B(0,r)} η_ε`. -/
theorem integral_ball_mollifier_antitone {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (r : ℝ) :
    ∫ x in ball (0 : E) r, mollifier ε' x ≤ ∫ x in ball (0 : E) r, mollifier ε x := by
  have hε' : 0 < ε' := hε.trans_le hεε'
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  · have h1 := integral_ball_mollifier_scale (E := E) hε' (r / ε')
    have h2 := integral_ball_mollifier_scale (E := E) hε (r / ε)
    rw [mul_div_cancel₀ _ hε'.ne'] at h1
    rw [mul_div_cancel₀ _ hε.ne'] at h2
    rw [h1, h2]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun x ↦ mollifier_nonneg zero_le_one x)
      (Eventually.of_forall (ball_subset_ball (div_le_div_of_nonneg_left hr.le hε hεε')))
    exact ((contDiff_mollifier (E := E) 1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier one_pos)).integrableOn

/-- `∫_{B(0,τ)} η_1 < 1` for `τ < 1` (`η_1 > 0` on the annulus `τ ≤ ‖x‖ < 1`). -/
theorem integral_ball_mollifier_one_lt_one [Nontrivial E] {τ : ℝ} (hτ : τ < 1) :
    ∫ x in ball (0 : E) τ, mollifier 1 x < 1 := by
  have hint : Integrable (mollifier (E := E) 1) :=
    (contDiff_mollifier (E := E) 1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier one_pos)
  have hsplit := integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := τ)) hint
  rw [integral_mollifier one_pos] at hsplit
  suffices h : 0 < ∫ x in (ball (0 : E) τ)ᶜ, mollifier 1 x by linarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦
    mollifier_nonneg zero_le_one x) hint.integrableOn]
  set τ₀ := max τ 0
  have hA : IsOpen {x : E | τ₀ < ‖x‖ ∧ ‖x‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := (τ₀ + 1) / 2) |>.2
    (by have := le_max_right τ 0; linarith)
  have hzn : ‖z‖ = (τ₀ + 1) / 2 := by simpa using hz
  have hτ₁ : τ₀ < 1 := max_lt hτ one_pos
  have hAne : ({x : E | τ₀ < ‖x‖ ∧ ‖x‖ < 1}).Nonempty :=
    ⟨z, (show τ₀ < ‖z‖ ∧ ‖z‖ < 1 by rw [hzn]; constructor <;> linarith)⟩
  refine (hA.measure_pos volume hAne).trans_le (measure_mono ?_)
  intro x hx
  refine ⟨?_, ?_⟩
  · exact (mollifier_pos one_pos hx.2).ne'
  · simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact (le_max_left τ 0).trans hx.1.le

/-- `radialAvg n h_ε` in terms of the ball mass: for `t > 0`,
`radialAvg n h_ε t = (2σ_n)⁻¹ t^{−n/2} ∫_{B(0,√t)} η_ε` (polar coordinates). -/
theorem radialAvg_mollifierProfile_eq [Nontrivial E] (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    radialAvg (finrank ℝ E) (mollifierProfile E ε) t =
      (2 * sphereArea E)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2) *
        ∫ x in ball (0 : E) √t, mollifier ε x := by
  have hn : 0 < finrank ℝ E := Module.finrank_pos
  have hσ := sphereArea_pos (E := E)
  have hs : 0 ≤ √t := Real.sqrt_nonneg t
  rw [radialAvg_eq_of_pos hn _ ht]
  -- polar coordinates
  have hpol : ∫ x in ball (0 : E) √t, mollifier ε x =
      sphereArea E * ∫ s in (0 : ℝ)..√t,
        s ^ (finrank ℝ E - 1) * mollifierProfile E ε (s ^ 2) := by
    rw [← integral_indicator measurableSet_ball]
    have e : ∀ x : E, (ball (0 : E) √t).indicator (mollifier ε) x =
        (Iio √t).indicator (fun s : ℝ ↦ mollifierProfile E ε (s ^ 2)) ‖x‖ := by
      intro x
      by_cases h : x ∈ ball (0 : E) √t
      · rw [indicator_of_mem h, indicator_of_mem (by simpa using h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]
    simp_rw [e]
    rw [integral_comp_norm]
    congr 1
    have e2 : ∀ r : ℝ, r ^ (finrank ℝ E - 1) *
        (Iio √t).indicator (fun s : ℝ ↦ mollifierProfile E ε (s ^ 2)) r =
        (Iio √t).indicator
          (fun r : ℝ ↦ r ^ (finrank ℝ E - 1) * mollifierProfile E ε (r ^ 2)) r := by
      intro r
      by_cases h : r ∈ Iio √t
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    simp_rw [e2]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  rw [hpol]
  have e3 : t ^ (-(finrank ℝ E : ℝ) / 2) = (√t ^ finrank ℝ E)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
    congr 1; ring
  rw [e3]
  field_simp

/-! ## The regularized fundamental solution `Γ_ε` -/

variable (E) in
/-- `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n h_ε`, `h_ε = mollifierProfile E ε`. -/
def fundSolRegProfile (ε t : ℝ) : ℝ :=
  fundProfile E (ε ^ 2) - ∫ τ in t..ε ^ 2, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ

/-- The **regularized fundamental solution** `Γ_ε(x) = G_ε(‖x‖²)`: smooth, `ΔΓ_ε = η_ε`,
`Γ_ε = Γ` outside `B(0, ε)`. -/
def fundSolReg (ε : ℝ) (x : E) : ℝ :=
  fundSolRegProfile E ε (‖x‖ ^ 2)

/-- A primitive of a smooth function is smooth. -/
theorem contDiff_primitive {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ ∫ x in a..u, F x) := by
  have hc : Continuous F := hF.continuous
  refine contDiff_infty_iff_deriv.2
    ⟨fun u ↦ (hc.integral_hasStrictDerivAt a u).hasDerivAt.differentiableAt, ?_⟩
  have : deriv (fun u ↦ ∫ x in a..u, F x) = F := funext fun u ↦ hc.deriv_integral F a u
  rw [this]; exact hF

theorem fundSolRegProfile_eq (ε t : ℝ) : fundSolRegProfile E ε t = fundProfile E (ε ^ 2) +
    ∫ τ in ε ^ 2..t, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ := by
  unfold fundSolRegProfile
  rw [intervalIntegral.integral_symm, sub_eq_add_neg, neg_neg]

theorem contDiff_fundSolRegProfile (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fundSolRegProfile E ε) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (radialAvg (finrank ℝ E) (mollifierProfile E ε)) :=
    contDiff_radialAvg _ (contDiff_mollifierProfile ε)
  have : fundSolRegProfile E ε = fun t ↦ fundProfile E (ε ^ 2) +
      ∫ τ in ε ^ 2..t, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ :=
    funext (fundSolRegProfile_eq ε)
  rw [this]
  exact contDiff_const.add (contDiff_primitive hF _)

theorem deriv_fundSolRegProfile (ε t : ℝ) :
    deriv (fundSolRegProfile E ε) t = radialAvg (finrank ℝ E) (mollifierProfile E ε) t := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (radialAvg (finrank ℝ E) (mollifierProfile E ε)) :=
    contDiff_radialAvg _ (contDiff_mollifierProfile ε)
  have : fundSolRegProfile E ε = fun t ↦ fundProfile E (ε ^ 2) +
      ∫ τ in ε ^ 2..t, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ :=
    funext (fundSolRegProfile_eq ε)
  rw [this, deriv_const_add]
  exact hF.continuous.deriv_integral _ _ _

theorem contDiff_fundSolReg (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fundSolReg (E := E) ε) :=
  (contDiff_fundSolRegProfile ε).comp (contDiff_norm_sq ℝ)

/-- `ΔΓ_ε = η_ε`. -/
theorem laplacian_fundSolReg [Nontrivial E] (ε : ℝ) (x : E) :
    Δ (fundSolReg (E := E) ε) x = mollifier ε x := by
  have hn : 0 < finrank ℝ E := Module.finrank_pos
  have hcd : ContDiffAt ℝ 2 (fundSolRegProfile E ε) (‖x‖ ^ 2) :=
    ((contDiff_fundSolRegProfile (E := E) ε).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hd : deriv (fundSolRegProfile E ε) =
      radialAvg (finrank ℝ E) (mollifierProfile E ε) := funext (deriv_fundSolRegProfile ε)
  have hp : ContDiff ℝ 1 (mollifierProfile E ε) :=
    (contDiff_mollifierProfile (E := E) ε).of_le (WithTop.coe_le_coe.2 le_top)
  have := radialAvg_ode hn hp (‖x‖ ^ 2)
  unfold fundSolReg
  rw [laplacian_comp_normSq hcd, hd]
  exact this

theorem fundSolReg_neg (ε : ℝ) (x : E) : fundSolReg ε (-x) = fundSolReg ε x := by
  simp [fundSolReg]

/-- **Master formula**: for `x ≠ 0`,
`Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − ∫_{B(0,s)} η_ε) ds`. -/
theorem fundSolReg_sub_fundSol_eq [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSolReg ε x - fundSol x =
      (sphereArea E)⁻¹ * ∫ s in ‖x‖..ε,
        s ^ (1 - (finrank ℝ E : ℝ)) * (1 - ∫ y in ball (0 : E) s, mollifier ε y) := by
  have hσ := sphereArea_pos (E := E)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ht : 0 < ‖x‖ ^ 2 := by positivity
  have hb : 0 < ε ^ 2 := by positivity
  set F := radialAvg (finrank ℝ E) (mollifierProfile E ε) with hFdef
  set Gd : ℝ → ℝ := fun τ ↦ (2 * sphereArea E)⁻¹ * τ ^ (-(finrank ℝ E : ℝ) / 2) with hGd
  have hsub : uIcc (‖x‖ ^ 2) (ε ^ 2) ⊆ Ioi 0 := fun τ hτ ↦ (lt_min ht hb).trans_le hτ.1
  have hsub' : uIcc ‖x‖ ε ⊆ Ioi 0 := fun τ hτ ↦ (lt_min hxn hε).trans_le hτ.1
  have hGdc : ContinuousOn Gd (Ioi 0) := continuousOn_const.mul fun τ hτ ↦
    (Real.continuousAt_rpow_const τ _ (Or.inl (ne_of_gt hτ))).continuousWithinAt
  have hFc : Continuous F :=
    (contDiff_radialAvg _ (contDiff_mollifierProfile (E := E) ε)).continuous
  have hGint : IntervalIntegrable Gd volume (‖x‖ ^ 2) (ε ^ 2) := (hGdc.mono hsub).intervalIntegrable
  have hFint : IntervalIntegrable F volume (‖x‖ ^ 2) (ε ^ 2) := hFc.intervalIntegrable _ _
  have hFTC : ∫ τ in ‖x‖ ^ 2..ε ^ 2, Gd τ = fundProfile E (ε ^ 2) - fundProfile E (‖x‖ ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hasDerivAt_fundProfile (hsub hτ))
      hGint
  have hdiff : fundSolReg ε x - fundSol x = ∫ τ in ‖x‖ ^ 2..ε ^ 2, (Gd τ - F τ) := by
    rw [intervalIntegral.integral_sub hGint hFint, hFTC, fundSol_eq_fundProfile]
    unfold fundSolReg fundSolRegProfile
    ring
  have hsubst := intervalIntegral.integral_comp_mul_deriv' (a := ‖x‖) (b := ε)
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s) (g := fun τ ↦ Gd τ - F τ)
    (fun s _ ↦ by simpa using hasDerivAt_pow 2 s) (by fun_prop)
    ((hGdc.mono (by rintro _ ⟨s, hs, rfl⟩; exact pow_pos (hsub' hs) 2)).sub hFc.continuousOn)
  have hpt : ∀ s ∈ uIcc ‖x‖ ε, ((fun τ ↦ Gd τ - F τ) ∘ fun s : ℝ ↦ s ^ 2) s * (2 * s) =
      (sphereArea E)⁻¹ * (s ^ (1 - (finrank ℝ E : ℝ)) *
        (1 - ∫ y in ball (0 : E) s, mollifier ε y)) := by
    intro s hs
    have hs0 : 0 < s := hsub' hs
    have e1 := radialAvg_mollifierProfile_eq (E := E) ε (pow_pos hs0 2)
    rw [Real.sqrt_sq hs0.le] at e1
    have e2 : (s ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) = s ^ (-(finrank ℝ E : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; push_cast; ring
    have e3 : s ^ (1 - (finrank ℝ E : ℝ)) = s ^ (-(finrank ℝ E : ℝ)) * s := by
      rw [show (1 : ℝ) - finrank ℝ E = -(finrank ℝ E : ℝ) + 1 by ring, Real.rpow_add_one hs0.ne']
    simp only [Function.comp_apply, hGd, hFdef]
    rw [e1, e2, e3]
    field_simp
  rw [hdiff, ← hsubst, intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]

/-- `Γ_ε = Γ` outside `B(0, ε)`. -/
theorem fundSolReg_eq_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ ‖x‖) :
    fundSolReg ε x = fundSol x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hε.trans_le hx).ne'
  have h := fundSolReg_sub_fundSol_eq hε hx0
  have hz : ∫ s in ‖x‖..ε, s ^ (1 - (finrank ℝ E : ℝ)) *
      (1 - ∫ y in ball (0 : E) s, mollifier ε y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    intro s hs
    have hs' : ε ≤ s := by have := hs.1; rwa [min_eq_right hx] at this
    simp only [integral_ball_mollifier_of_le hε hs', sub_self, mul_zero]
  rw [hz, mul_zero] at h
  linarith

/-- `Γ ≤ Γ_ε` (off the origin). -/
theorem fundSol_le_fundSolReg [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSol x ≤ fundSolReg ε x := by
  rcases le_or_gt ‖x‖ ε with h | h
  · have := fundSolReg_sub_fundSol_eq hε hx
    have hnn : 0 ≤ ∫ s in ‖x‖..ε, s ^ (1 - (finrank ℝ E : ℝ)) *
        (1 - ∫ y in ball (0 : E) s, mollifier ε y) :=
      intervalIntegral.integral_nonneg h fun s hs ↦ mul_nonneg
        (Real.rpow_nonneg ((norm_nonneg x).trans hs.1) _)
        (sub_nonneg.2 (integral_ball_mollifier_le_one hε s))
    have := mul_nonneg (inv_nonneg.2 (sphereArea_pos (E := E)).le) hnn
    linarith
  · exact (fundSolReg_eq_fundSol hε h.le).ge

/-- `Γ_ε ≤ G(ε²)` on `B̄(0, ε)`, `G(ε²)` being the value of `Γ` on the sphere of radius `ε`.
(Outside `B(0, ε)`, `Γ_ε = Γ ≥ G(ε²)`.  For `ε = 0` the hypothesis forces `x = 0` and both sides
are `G(0)`.) -/
theorem fundSolReg_le {ε : ℝ} {x : E} (hx : ‖x‖ ≤ ε) :
    fundSolReg ε x ≤ fundProfile E (ε ^ 2) := by
  have hε : 0 ≤ ε := (norm_nonneg x).trans hx
  have hp : ∀ t, 0 ≤ mollifierProfile E ε t := mollifierProfile_nonneg hε
  have h : 0 ≤ ∫ τ in ‖x‖ ^ 2..ε ^ 2, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ :=
    intervalIntegral.integral_nonneg (pow_le_pow_left₀ (norm_nonneg x) hx 2)
      fun τ _ ↦ radialAvg_nonneg _ hp τ
  unfold fundSolReg fundSolRegProfile
  linarith

/-- The integrand of the master formula is continuous on `(0, ∞)`: it equals
`σ_n (G' − F_ε)(s²) · 2s`. -/
theorem continuousOn_massIntegrand [Nontrivial E] (ε : ℝ) :
    ContinuousOn (fun s : ℝ ↦ s ^ (1 - (finrank ℝ E : ℝ)) *
      (1 - ∫ y in ball (0 : E) s, mollifier ε y)) (Ioi 0) := by
  have hσ := sphereArea_pos (E := E)
  have hGdc : ContinuousOn (fun τ : ℝ ↦ (2 * sphereArea E)⁻¹ * τ ^ (-(finrank ℝ E : ℝ) / 2))
      (Ioi 0) := continuousOn_const.mul fun τ hτ ↦
    (Real.continuousAt_rpow_const τ _ (Or.inl (ne_of_gt hτ))).continuousWithinAt
  have hFc : Continuous (radialAvg (finrank ℝ E) (mollifierProfile E ε)) :=
    (contDiff_radialAvg _ (contDiff_mollifierProfile (E := E) ε)).continuous
  have hc : ContinuousOn (fun s : ℝ ↦ sphereArea E * (((2 * sphereArea E)⁻¹ *
      (s ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) -
      radialAvg (finrank ℝ E) (mollifierProfile E ε) (s ^ 2)) * (2 * s))) (Ioi 0) := by
    refine continuousOn_const.mul (ContinuousOn.mul (ContinuousOn.sub ?_ ?_) (by fun_prop))
    · exact hGdc.comp (continuous_pow 2).continuousOn fun s hs ↦ pow_pos hs 2
    · exact (hFc.comp (continuous_pow 2)).continuousOn
  refine hc.congr fun s hs ↦ ?_
  have hs0 : 0 < s := hs
  have e1 := radialAvg_mollifierProfile_eq (E := E) ε (pow_pos hs0 2)
  rw [Real.sqrt_sq hs0.le] at e1
  have e2 : (s ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) = s ^ (-(finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; push_cast; ring
  have e3 : s ^ (1 - (finrank ℝ E : ℝ)) = s ^ (-(finrank ℝ E : ℝ)) * s := by
    rw [show (1 : ℝ) - finrank ℝ E = -(finrank ℝ E : ℝ) + 1 by ring, Real.rpow_add_one hs0.ne']
  simp only
  rw [e1, e2, e3]
  field_simp

/-- `Γ_ε` is nondecreasing in `ε`. -/
theorem fundSolReg_mono [Nontrivial E] {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (x : E) :
    fundSolReg ε x ≤ fundSolReg ε' x := by
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hσ := sphereArea_pos (E := E)
  -- the case `x ≠ 0`
  have main : ∀ x : E, x ≠ 0 → fundSolReg ε x ≤ fundSolReg ε' x := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    rcases le_or_gt ε ‖x‖ with h | h
    · rw [fundSolReg_eq_fundSol hε h]; exact fundSol_le_fundSolReg hε' hx
    · have h1 := fundSolReg_sub_fundSol_eq hε hx
      have h2 := fundSolReg_sub_fundSol_eq hε' hx
      set f : ℝ → ℝ → ℝ := fun e s ↦ s ^ (1 - (finrank ℝ E : ℝ)) *
        (1 - ∫ y in ball (0 : E) s, mollifier e y) with hf
      have hsub : ∀ a b : ℝ, 0 < a → 0 < b → ∀ e, IntervalIntegrable (f e) volume a b :=
        fun a b ha hb e ↦ ((continuousOn_massIntegrand (E := E) e).mono
          (fun s (hs : s ∈ uIcc a b) ↦ (lt_min ha hb).trans_le hs.1)).intervalIntegrable
      have h3 : ∫ s in ‖x‖..ε, f ε s = ∫ s in ‖x‖..ε', f ε s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := ε) (hsub _ _ hxn hε ε)
          (hsub _ _ hε hε' ε)]
        have : ∫ s in ε..ε', f ε s = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)),
            intervalIntegral.integral_zero]
          intro s hs
          have hs' : ε ≤ s := by have := hs.1; rwa [min_eq_left hεε'] at this
          simp only [hf, integral_ball_mollifier_of_le hε hs', sub_self, mul_zero]
        rw [this, add_zero]
      have h4 : ∫ s in ‖x‖..ε', f ε s ≤ ∫ s in ‖x‖..ε', f ε' s := by
        refine intervalIntegral.integral_mono_on (h.le.trans hεε') (hsub _ _ hxn hε' ε)
          (hsub _ _ hxn hε' ε') fun s hs ↦ ?_
        have hs0 : 0 ≤ s := hxn.le.trans hs.1
        exact mul_le_mul_of_nonneg_left
          (by linarith [integral_ball_mollifier_antitone (E := E) hε hεε' s])
          (Real.rpow_nonneg hs0 _)
      have h5 := mul_le_mul_of_nonneg_left (h3 ▸ h4) (inv_nonneg.2 hσ.le)
      linarith
  by_cases hx : x = 0
  · subst hx
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hlim : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e
    refine le_of_tendsto_of_tendsto'
      (((contDiff_fundSolReg (E := E) ε).continuous.tendsto 0).comp hlim)
      (((contDiff_fundSolReg (E := E) ε').continuous.tendsto 0).comp hlim) fun k ↦ ?_
    exact main _ (smul_ne_zero (by positivity) he)
  · exact main x hx

/-- Scaling of `Γ_ε − Γ`: `Γ_ε(x) − Γ(x) = ε^{2−n} (Γ_1(x/ε) − Γ(x/ε))`. -/
theorem fundSolReg_sub_fundSol_smul [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSolReg ε x - fundSol x =
      ε ^ (2 - (finrank ℝ E : ℝ)) * (fundSolReg 1 (ε⁻¹ • x) - fundSol (ε⁻¹ • x)) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy : ε⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hε0) hx
  have hyn : ‖ε⁻¹ • x‖ = ε⁻¹ * ‖x‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
  rw [fundSolReg_sub_fundSol_eq hε hx, fundSolReg_sub_fundSol_eq one_pos hy, hyn]
  set f : ℝ → ℝ → ℝ := fun e s ↦ s ^ (1 - (finrank ℝ E : ℝ)) *
    (1 - ∫ y in ball (0 : E) s, mollifier e y) with hf
  have hsub : uIcc (ε⁻¹ * ‖x‖) 1 ⊆ Ioi 0 := fun u hu ↦
    (lt_min (mul_pos (inv_pos.2 hε) hxn) one_pos).trans_le hu.1
  have h1 := intervalIntegral.integral_comp_mul_left (a := ε⁻¹ * ‖x‖) (b := 1) (f ε) hε0
  rw [← mul_assoc, mul_inv_cancel₀ hε0, one_mul, mul_one, smul_eq_mul] at h1
  have h2 : ∫ u in ε⁻¹ * ‖x‖..1, f ε (ε * u) =
      ε ^ (1 - (finrank ℝ E : ℝ)) * ∫ u in ε⁻¹ * ‖x‖..1, f 1 u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu0 : 0 < u := hsub hu
    simp only [hf]
    rw [Real.mul_rpow hε.le hu0.le, integral_ball_mollifier_scale hε u]
    ring
  have h3 : ∫ s in ‖x‖..ε, f ε s = ε * ∫ u in ε⁻¹ * ‖x‖..1, f ε (ε * u) := by
    rw [h1]; field_simp
  change (sphereArea E)⁻¹ * ∫ s in ‖x‖..ε, f ε s = _
  rw [h3, h2]
  have : ε * ε ^ (1 - (finrank ℝ E : ℝ)) = ε ^ (2 - (finrank ℝ E : ℝ)) := by
    rw [show (2 : ℝ) - finrank ℝ E = 1 + (1 - finrank ℝ E) by ring, Real.rpow_add hε,
      Real.rpow_one]
  rw [← this]
  ring

/-- `Γ_ε − Γ` is integrable: it vanishes off `B̄(0, ε)`, where `Γ` is integrable and `Γ_ε` is
continuous. -/
theorem integrable_fundSolReg_sub_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : E ↦ fundSolReg ε x - fundSol x := by
  have hint : IntegrableOn (fun x : E ↦ fundSolReg ε x - fundSol x) (closedBall 0 ε) :=
    ((contDiff_fundSolReg (E := E) ε).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ε)).sub
      (locallyIntegrable_fundSol.integrableOn_isCompact (isCompact_closedBall 0 ε))
  refine hint.integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  have : ε ≤ ‖x‖ := by simpa using le_of_lt (by simpa using hx)
  rw [fundSolReg_eq_fundSol hε this, sub_self]

/-- Real form of `lintegral_ball_edist_rpow` at the origin. -/
theorem integral_ball_norm_rpow [Nontrivial E] {r s : ℝ} (hr : 0 ≤ r) (hs : s < finrank ℝ E) :
    ∫ x in ball (0 : E) r, ‖x‖ ^ (-s) =
      sphereArea E / (finrank ℝ E - s) * r ^ ((finrank ℝ E : ℝ) - s) := by
  have hσ := sphereArea_pos (E := E)
  have hae : ∀ᵐ y : E ∂volume, y ≠ 0 := by
    simpa using (Set.countable_singleton (0 : E)).ae_notMem volume
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg y) _)
    (by exact (measurable_norm.pow_const _).aestronglyMeasurable)]
  have h1 : ∫⁻ y in ball (0 : E) r, ENNReal.ofReal (‖y‖ ^ (-s)) =
      ∫⁻ y in ball (0 : E) r, edist 0 y ^ (-s) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with y hy
    rw [edist_dist, dist_zero_left, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)]
  rw [h1, lintegral_ball_edist_rpow 0 hr hs, ENNReal.toReal_ofReal]
  have : 0 < (finrank ℝ E : ℝ) - s := by linarith
  positivity

/-- `∫_{B(0,r)} log (r / ‖x‖) = σ_n r^n / n²`. -/
theorem integral_ball_log [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball (0 : E) r, Real.log (r / ‖x‖) =
      sphereArea E / (finrank ℝ E : ℝ) ^ 2 * r ^ finrank ℝ E := by
  have hσ := sphereArea_pos (E := E)
  have hnn : ∀ᵐ y ∂(volume.restrict (ball (0 : E) r)), 0 ≤ Real.log (r / ‖y‖) := by
    rw [ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [mem_ball_zero_iff] at hy
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
    · rw [← h0]; simp
    · exact Real.log_nonneg ((one_le_div h0).2 hy.le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (by exact (measurable_const.div measurable_norm).log.aestronglyMeasurable)]
  have h1 := lintegral_ball_log_rpow (0 : E) hr (p := 1) (by norm_num)
  simp only [ENNReal.rpow_one, zero_sub, norm_neg] at h1
  rw [h1, ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.Gamma_two]

/-- `∫_{B(0,ε)} (G(ε²) − Γ) = ε² / (2n)`. -/
theorem integral_ball_fundProfile_sub_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball (0 : E) ε, (fundProfile E (ε ^ 2) - fundSol x) =
      ε ^ 2 / (2 * finrank ℝ E) := by
  have hσ := sphereArea_pos (E := E)
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  by_cases h2 : finrank ℝ E = 2
  · have hn2 : (finrank ℝ E : ℝ) = 2 := by exact_mod_cast h2
    have hae : ∀ᵐ y : E ∂volume, y ≠ 0 := by
      simpa using (Set.countable_singleton (0 : E)).ae_notMem volume
    have e : ∫ x in ball (0 : E) ε, (fundProfile E (ε ^ 2) - fundSol x) =
        ∫ x in ball (0 : E) ε, (sphereArea E)⁻¹ * Real.log (ε / ‖x‖) := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae] with y hy
      have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      simp only [fundProfile, fundSol, h2, ↓reduceIte, Real.log_div hε.ne' hy', Real.log_pow]
      push_cast
      ring
    rw [e, integral_const_mul, integral_ball_log hε.le, hn2]
    field_simp
    rw [h2]
  · have hn2 : (finrank ℝ E : ℝ) - 2 ≠ 0 := fun h' ↦
      h2 (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) = 2))
    have e : ∀ x : E, fundProfile E (ε ^ 2) - fundSol x =
        (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * (‖x‖ ^ (-((finrank ℝ E : ℝ) - 2)) -
          ε ^ (-((finrank ℝ E : ℝ) - 2))) := by
      intro x
      have e1 : (ε ^ 2) ^ (1 - (finrank ℝ E : ℝ) / 2) = ε ^ (-((finrank ℝ E : ℝ) - 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
      simp only [fundProfile, fundSol, h2, ↓reduceIte, e1]
      rw [show (2 : ℝ) - finrank ℝ E = -((finrank ℝ E : ℝ) - 2) by ring]
      field_simp
      ring
    simp_rw [e]
    have hs : ((finrank ℝ E : ℝ) - 2) < finrank ℝ E := by linarith
    have hint : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-((finrank ℝ E : ℝ) - 2))) (ball (0 : E) ε) :=
      (locallyIntegrable_norm_rpow hs).integrableOn_isCompact
        (isCompact_closedBall 0 ε) |>.mono_set ball_subset_closedBall
    rw [integral_const_mul, integral_sub hint (integrableOn_const measure_ball_lt_top.ne),
      integral_ball_norm_rpow hε.le hs, setIntegral_const, volume_real_ball_eq 0 hε.le]
    have e3 : ε ^ finrank ℝ E * ε ^ (-((finrank ℝ E : ℝ) - 2)) = ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hε]; norm_num
    have e4 : ε ^ ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - 2)) = ε ^ 2 := by
      rw [show (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - 2) = 2 by ring]; norm_num
    rw [e4, smul_eq_mul, show sphereArea E / finrank ℝ E * ε ^ finrank ℝ E *
      ε ^ (-((finrank ℝ E : ℝ) - 2)) = sphereArea E / finrank ℝ E * ε ^ 2 by rw [mul_assoc, e3]]
    field_simp
    ring

/-- `‖Γ_ε − Γ‖_{L¹} ≤ ε²` (the integrand vanishes off `B(0, ε)` and is at most `G(ε²) − Γ`
there, whose integral is `ε²/(2n)`). -/
theorem integral_abs_fundSolReg_sub_fundSol_le [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, |fundSolReg ε x - fundSol x| ≤ ε ^ 2 := by
  have hn : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hae : ∀ᵐ y : E ∂volume, y ≠ 0 := by
    simpa using (Set.countable_singleton (0 : E)).ae_notMem volume
  set h : E → ℝ := (ball (0 : E) ε).indicator (fun x ↦ fundProfile E (ε ^ 2) - fundSol x) with hh
  have hhint : Integrable h := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    exact (integrableOn_const measure_ball_lt_top.ne).sub
      (locallyIntegrable_fundSol.integrableOn_isCompact (isCompact_closedBall 0 ε)
        |>.mono_set ball_subset_closedBall)
  have h1 : ∫ x : E, |fundSolReg ε x - fundSol x| ≤ ∫ x, h x := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ abs_nonneg _) hhint ?_
    filter_upwards [hae] with x hx
    have h0 := fundSol_le_fundSolReg hε hx
    rw [abs_of_nonneg (by linarith)]
    by_cases hb : x ∈ ball (0 : E) ε
    · rw [hh, indicator_of_mem hb]
      have := fundSolReg_le (E := E) (le_of_lt (mem_ball_zero_iff.1 hb))
      linarith
    · rw [hh, indicator_of_notMem hb, fundSolReg_eq_fundSol hε (by simpa using hb)]
      simp
  have h2 : ∫ x, h x = ε ^ 2 / (2 * finrank ℝ E) := by
    rw [hh, integral_indicator measurableSet_ball]
    exact integral_ball_fundProfile_sub_fundSol hε
  have h3 : ε ^ 2 / (2 * finrank ℝ E) ≤ ε ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ε]
  linarith

/-! ## The representation formula -/

/-- `∫ Γ_ε(x − y) ΔΦ(y) dy = (Φ * η_ε)(x)` for `Φ ∈ C²_c` (Green's identity and `ΔΓ_ε = η_ε`). -/
theorem integral_fundSolReg_mul_laplacian [Nontrivial E] (ε : ℝ) {Φ : E → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) (x : E) :
    ∫ y, fundSolReg ε (x - y) * Δ Φ y = mollify ε Φ x := by
  have hf : ContDiffOn ℝ 2 (fun y : E ↦ fundSolReg ε (x - y)) univ :=
    (((contDiff_fundSolReg (E := E) ε).comp (contDiff_const.sub contDiff_id)).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffOn
  rw [integral_mul_laplacian_eq isOpen_univ hf hΦ hΦc (subset_univ _)]
  unfold mollify
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [laplacian_comp_sub_left (fundSolReg ε) x y, laplacian_fundSolReg]

/-- **Representation formula** `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` for `Φ ∈ C²_c(E)`. -/
theorem integral_fundSol_mul_laplacian [Nontrivial E] {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (x : E) :
    ∫ y, fundSol (x - y) * Δ Φ y = Φ x := by
  have hΔc : Continuous (Δ Φ) := (contDiff_laplacian (k := 0) (by simpa using hΦ)).continuous
  obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support (hasCompactSupport_laplacian hΦc)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set J := ∫ y, fundSol (x - y) * Δ Φ y with hJ
  have key : ∀ ε : ℝ, 0 < ε → |J - mollify ε Φ x| ≤ M * ε ^ 2 := by
    intro ε hε
    have hg := integrable_fundSolReg_sub_fundSol (E := E) hε
    have hh : Integrable (fun y : E ↦ fundSolReg ε (x - y) - fundSol (x - y)) :=
      hg.comp_sub_left x
    have hhΔ : Integrable (fun y : E ↦ (fundSolReg ε (x - y) - fundSol (x - y)) * Δ Φ y) :=
      hh.mul_bdd hΔc.aestronglyMeasurable (Eventually.of_forall hM)
    have ha : Integrable (fun y : E ↦ fundSolReg ε (x - y) * Δ Φ y) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact ((contDiff_fundSolReg (E := E) ε).continuous.comp
          (continuous_const.sub continuous_id)).mul hΔc
      · exact (hasCompactSupport_laplacian hΦc).mul_left
    have hsplit : J = (∫ y, fundSolReg ε (x - y) * Δ Φ y) -
        ∫ y, (fundSolReg ε (x - y) - fundSol (x - y)) * Δ Φ y := by
      rw [← integral_sub ha hhΔ, hJ]
      congr 1; funext y; ring
    rw [← integral_fundSolReg_mul_laplacian ε hΦ hΦc x, hsplit, sub_sub_cancel_left,
      abs_neg]
    have hb : Integrable (fun y : E ↦ M * |fundSolReg ε (x - y) - fundSol (x - y)|) :=
      hh.abs.const_mul M
    have h1 := norm_integral_le_of_norm_le hb (f := fun y : E ↦
      (fundSolReg ε (x - y) - fundSol (x - y)) * Δ Φ y) (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _))
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun z : E ↦ |fundSolReg ε z - fundSol z|) volume x] at h1
    have h2 := integral_abs_fundSolReg_sub_fundSol_le (E := E) hε
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
  have hlim : Tendsto (fun ε ↦ mollify ε Φ x) (𝓝[>] 0) (𝓝 (Φ x)) :=
    tendsto_mollify_of_continuousAt one_pos
      (hΦ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x 1))
      hΦ.continuous.continuousAt
  have hlim2 : Tendsto (fun ε ↦ mollify ε Φ x) (𝓝[>] 0) (𝓝 J) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (g := fun ε : ℝ ↦ M * ε ^ 2)
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.dist_eq, abs_sub_comm]
      exact key ε hε
    · have : Tendsto (fun ε : ℝ ↦ M * ε ^ 2) (𝓝 0) (𝓝 (M * 0 ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim2 hlim

end BrOC
