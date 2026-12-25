/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

/-!
# The Green function of the unit ball (M10)

See `blueprint/M10_Theorem35.md` §1.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

With `Γ = fundSol` (`ΔΓ = δ₀`, `Γ(x) = Γ̃(‖x‖²)`, `Γ̃ = fundProfile E`) and
`[x, y]² = ‖x − y‖² + (1 − ‖x‖²)(1 − ‖y‖²)` (which is `‖‖y‖ x − y/‖y‖‖²` for `y ≠ 0`, Kelvin
reflection), the Green function of `B = B(0, 1)` is
`G(x, y) = Γ̃(‖x − y‖²) − Γ̃([x, y]²)`; it is symmetric, `≤ 0` on `B̄ × B̄` off the diagonal, and
`Δ_x G(·, y) = δ_y` on `B` for `y ∈ B`.

* the reflected term `x ↦ Γ̃([x, y]²)` is harmonic on `B` (`harmonicOnNhd_ballGreenReg`);
* **representation** `∫ G(x, y) ΔΦ(x) dx = Φ(y)` for test functions on `B`
  (`integral_ballGreen_mul_laplacian`);
* **one formula for all `n`**: `−G(x, y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n} ds`
  (`ofReal_neg_ballGreen_eq`), from which:
  - far bound `|G(x, y)| ≤ (2/σ_n) δ(x)δ(y)|x − y|^{−n}` (`enorm_ballGreen_le_far`);
  - near bound `|G(x, y)| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` for `|x − y| < λδ(x)/2`
    (`exists_enorm_ballGreen_le_near`; this corrects the printed `n = 2` estimate, NOTEBOOK N10-1);
  - `∫_B |G(x, y)| dx ≤ 9/(2n)` (`lintegral_enorm_ballGreen_le`).

## Implementation notes

* `lintegral_Ioo_rpow_le_of_le_mul`: the hypothesis `0 ≤ r` is mathematically redundant (the proof
  only uses `r < ρ/2`); it is kept because the statement is frozen, and it is used (through
  `ρ > 0`) in the proof so that the unused-variable linter stays quiet.
* All other proofs follow the blueprint; the lemmas whose statements mention no measure use
  `omit … in` (rv9 F2).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[x, y]² = ‖x − y‖² + (1 − ‖x‖²)(1 − ‖y‖²)`. -/
def ballBracketSq (x y : E) : ℝ :=
  ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)

/-- The **Green function of the unit ball** (sign of `fundSol`: `Δ_x G(·, y) = δ_y`, `G ≤ 0`):
`G(x, y) = Γ̃(‖x − y‖²) − Γ̃([x, y]²)`.  On the diagonal it has a junk (finite) value. -/
def ballGreen (x y : E) : ℝ :=
  fundProfile E (‖x - y‖ ^ 2) - fundProfile E (ballBracketSq x y)

/-! ## Kelvin reflection and harmonicity of the regular part -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Kelvin reflection: `[x, y]² = ‖‖y‖ x − ‖y‖⁻¹ y‖²` for `y ≠ 0`. -/
theorem ballBracketSq_eq_norm_sq {y : E} (hy : y ≠ 0) (x : E) :
    ballBracketSq x y = ‖‖y‖ • x - ‖y‖⁻¹ • y‖ ^ 2 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  unfold ballBracketSq
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, real_inner_comm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), conj_trivial, norm_inv, mul_pow,
    inv_pow]
  field_simp
  ring

/-- `G(x, y) = Γ(x − y) − Γ̃([x, y]²)`. -/
theorem ballGreen_eq_fundSol_sub (x y : E) :
    ballGreen x y = fundSol (x - y) - fundProfile E (ballBracketSq x y) := by
  rw [fundSol_eq_fundProfile]
  rfl

/-- The regular part `x ↦ Γ̃([x, y]²)` is harmonic on `B` for `y ∈ B` (it is `Γ(‖y‖(x − y*))`,
`y* = y/‖y‖²` outside `B̄`, for `y ≠ 0`, and constant for `y = 0`). -/
theorem harmonicOnNhd_ballGreenReg {y : E} (hy : y ∈ ball (0 : E) 1) :
    HarmonicOnNhd (fun x ↦ fundProfile E (ballBracketSq x y)) (ball (0 : E) 1) := by
  by_cases hy0 : y = 0
  · subst hy0
    have : (fun x : E ↦ fundProfile E (ballBracketSq x 0)) = fun _ ↦ fundProfile E 1 := by
      funext x; simp [ballBracketSq]
    rw [this]
    exact harmonicOnNhd_const _
  · have hc : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hc1 : ‖y‖ < 1 := by simpa using hy
    set c := ‖y‖ with hcdef
    set a : E := c⁻¹ • y with ha
    have hh : (fun x : E ↦ fundProfile E (ballBracketSq x y)) = fun x ↦ fundSol (c • x - a) := by
      funext x
      rw [fundSol_eq_fundProfile, ballBracketSq_eq_norm_sq hy0]
    rw [hh]
    have hU : IsOpen {x : E | c • x - a ≠ 0} :=
      (isOpen_compl_singleton (x := (0 : E))).preimage (by fun_prop)
    have hBU : ∀ x ∈ ball (0 : E) 1, c • x - a ≠ 0 := by
      intro x hx h0
      have h1 : c • x = a := sub_eq_zero.1 h0
      have h2 : ‖c • x‖ = ‖a‖ := by rw [h1]
      rw [norm_smul, ha, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc,
        ← hcdef, inv_mul_cancel₀ hc.ne'] at h2
      have : ‖x‖ < 1 := by simpa using hx
      have h3 : c * ‖x‖ < 1 := by nlinarith
      linarith
    intro x hx
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) fundSol (c • x - a) :=
        contDiffOn_fundSol.contDiffAt (isOpen_compl_singleton.mem_nhds (hBU x hx))
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : E ↦ c • x - a) x := by fun_prop
      exact (h1.comp x h2).of_le (WithTop.coe_le_coe.2 le_top)
    · filter_upwards [hU.mem_nhds (hBU x hx)] with z hz
      have h1 := laplacian_comp_smul (fun w : E ↦ fundSol (w - a)) c z
      have h2 := laplacian_comp_sub_right (fundSol (E := E)) a (c • z)
      rw [h1, h2, laplacian_fundSol hz]
      simp

/-- **Representation formula** on the ball: `∫ G(x, y) ΔΦ(x) dx = Φ(y)` for a test function `Φ`
on `B` and `y ∈ B`. -/
theorem integral_ballGreen_mul_laplacian [Nontrivial E] {Φ : E → ℝ}
    (hΦ : IsTestFunction (ball (0 : E) 1) Φ) {y : E} (hy : y ∈ ball (0 : E) 1) :
    ∫ x, ballGreen x y * Δ Φ x = Φ y := by
  set h : E → ℝ := fun x ↦ fundProfile E (ballBracketSq x y) with hhdef
  have hΔc : Continuous (Δ Φ) := hΦ.laplacian.1.continuous
  have hΔk : HasCompactSupport (Δ Φ) := hΦ.laplacian.2.1
  have hΔs : tsupport (Δ Φ) ⊆ ball (0 : E) 1 := hΦ.laplacian.2.2
  have i1 : Integrable fun x : E ↦ fundSol (x - y) * Δ Φ x := by
    have := integrable_mul_of_locallyIntegrableOn (u := fundSol (E := E))
      (locallyIntegrable_fundSol.locallyIntegrableOn univ) (φ := fun z ↦ Δ Φ (z + y))
      (hΔc.comp (continuous_id.add continuous_const)) (hΔk.comp_homeomorph
        (Homeomorph.addRight y)) (subset_univ _)
    have := this.comp_sub_right y
    simpa [Function.comp_def] using this
  have hcont : ContinuousOn h (ball (0 : E) 1) :=
    (harmonicOnNhd_ballGreenReg hy).contDiffOn.continuousOn
  have i2 : Integrable fun x : E ↦ h x * Δ Φ x :=
    integrable_mul_of_locallyIntegrableOn (hcont.locallyIntegrableOn isOpen_ball.measurableSet)
      hΔc hΔk hΔs
  have e1 : ∫ x, ballGreen x y * Δ Φ x =
      (∫ x, fundSol (x - y) * Δ Φ x) - ∫ x, h x * Δ Φ x := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [ballGreen_eq_fundSol_sub, sub_mul, hhdef]
  have e2 : ∫ x, fundSol (x - y) * Δ Φ x = Φ y := by
    rw [← integral_fundSol_mul_laplacian hΦ.contDiff hΦ.hasCompactSupport y]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [fundSol_sub_comm]
  have e3 : ∫ x, h x * Δ Φ x = 0 := by
    have := (isWeakLaplacian_zero_of_harmonicOnNhd isOpen_ball
      (harmonicOnNhd_ballGreenReg hy)).2 Φ hΦ
    simpa using this
  rw [e1, e2, e3, sub_zero]

/-! ## The kernel identity and the estimates -/

private theorem hasDerivAt_fundProfile_sq {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ ↦ fundProfile E (s ^ 2))
      ((sphereArea E)⁻¹ * s ^ (1 - (finrank ℝ E : ℝ))) s := by
  have h := HasDerivAt.comp (h₂ := fundProfile E) (h := fun x : ℝ ↦ x ^ 2) s
    (hasDerivAt_fundProfile (E := E) (pow_pos hs 2)) (hasDerivAt_pow 2 s)
  refine h.congr_deriv ?_
  have e1 : (s ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) = s ^ (-(finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  have e2 : s ^ (1 - (finrank ℝ E : ℝ)) = s ^ (-(finrank ℝ E : ℝ)) * s := by
    rw [sub_eq_neg_add, Real.rpow_add hs, Real.rpow_one]
  rw [e1, e2]
  by_cases hσ : sphereArea E = 0
  · simp [hσ]
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp

/-- `Γ̃(b²) − Γ̃(a²) = σ_n⁻¹ ∫_a^b s^{1−n} ds` for `0 < a ≤ b` (`Γ̃'(t) = t^{−n/2}/(2σ_n)`). -/
theorem fundProfile_sq_sub_fundProfile_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    fundProfile E (b ^ 2) - fundProfile E (a ^ 2) =
      (sphereArea E)⁻¹ * ∫ s in a..b, s ^ (1 - (finrank ℝ E : ℝ)) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact lt_of_lt_of_le ha hx.1
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ fundProfile E (s ^ 2))
      ((sphereArea E)⁻¹ * x ^ (1 - (finrank ℝ E : ℝ))) x :=
    fun x hx ↦ hasDerivAt_fundProfile_sq (hpos x hx)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (sphereArea E)⁻¹ * s ^ (1 - (finrank ℝ E : ℝ)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ ?_)
    exact Or.inl (hpos x hx).ne'
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sq_le_ballBracketSq {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ^ 2 ≤ ballBracketSq x y := by
  unfold ballBracketSq
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  nlinarith [mul_nonneg h1 h2]

private theorem neg_ballGreen_eq_integral {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) :
    -ballGreen x y = (sphereArea E)⁻¹ *
      ∫ s in ‖x - y‖..√(ballBracketSq x y), s ^ (1 - (finrank ℝ E : ℝ)) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hb : ‖x - y‖ ≤ √(ballBracketSq x y) := Real.le_sqrt_of_sq_le (sq_le_ballBracketSq hx hy)
  rw [← fundProfile_sq_sub_fundProfile_sq hr hb,
    Real.sq_sqrt ((sq_nonneg _).trans (sq_le_ballBracketSq hx hy))]
  unfold ballGreen
  ring

/-- **The kernel identity**: for `x ≠ y` in `B̄`,
`−G(x, y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n} ds` (in `ℝ≥0∞`). -/
theorem ofReal_neg_ballGreen_eq {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ENNReal.ofReal (-ballGreen x y) =
      ENNReal.ofReal (sphereArea E)⁻¹ *
        ∫⁻ s in Ioo ‖x - y‖ √(ballBracketSq x y), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := nontrivial_of_ne x y hxy
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hb : ‖x - y‖ ≤ √(ballBracketSq x y) := Real.le_sqrt_of_sq_le (sq_le_ballBracketSq hx hy)
  rw [neg_ballGreen_eq_integral hx hy hxy, ENNReal.ofReal_mul (inv_nonneg.2 sphereArea_pos.le),
    intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  congr 1
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (1 - (finrank ℝ E : ℝ)))
      (Ioo ‖x - y‖ √(ballBracketSq x y)) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)
    exact Or.inl (lt_of_lt_of_le hr ht.1).ne'
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact (ENNReal.ofReal_rpow_of_pos (hr.trans hs.1)).symm
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
      Real.rpow_nonneg (hr.trans hs.1).le _)

/-- `G ≤ 0` on `B̄ × B̄` off the diagonal. -/
theorem ballGreen_nonpos {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ballGreen x y ≤ 0 := by
  have : Nontrivial E := nontrivial_of_ne x y hxy
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hb : ‖x - y‖ ≤ √(ballBracketSq x y) := Real.le_sqrt_of_sq_le (sq_le_ballBracketSq hx hy)
  have := neg_ballGreen_eq_integral hx hy hxy
  have h0 : 0 ≤ (sphereArea E)⁻¹ *
      ∫ s in ‖x - y‖..√(ballBracketSq x y), s ^ (1 - (finrank ℝ E : ℝ)) :=
    mul_nonneg (inv_nonneg.2 sphereArea_pos.le) (intervalIntegral.integral_nonneg hb fun s hs ↦
      Real.rpow_nonneg (hr.le.trans hs.1) _)
  linarith

/-- **Far bound**: `|G(x, y)| ≤ (2/σ_n)(1 − ‖x‖)(1 − ‖y‖)|x − y|^{−n}` for `x ≠ y` in `B̄`. -/
theorem enorm_ballGreen_le_far {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ‖ballGreen x y‖ₑ ≤
      ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖x‖) * ENNReal.ofReal (1 - ‖y‖) *
        edist x y ^ (-(finrank ℝ E : ℝ)) := by
  have : Nontrivial E := nontrivial_of_ne x y hxy
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hσ := sphereArea_pos (E := E)
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  set r := ‖x - y‖
  set b := √(ballBracketSq x y) with hbdef
  have hb : r ≤ b := Real.le_sqrt_of_sq_le (sq_le_ballBracketSq hx hy)
  have hb2 : b ^ 2 = r ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    rw [hbdef, Real.sq_sqrt ((sq_nonneg _).trans (sq_le_ballBracketSq hx hy))]
    rfl
  have hdx : 0 ≤ 1 - ‖x‖ := by linarith
  have hdy : 0 ≤ 1 - ‖y‖ := by linarith
  have hA : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ 4 * ((1 - ‖x‖) * (1 - ‖y‖)) := by
    have h1 : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [norm_nonneg x]
    have h2 : 1 - ‖y‖ ^ 2 ≤ 2 * (1 - ‖y‖) := by nlinarith [norm_nonneg y]
    have h4 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith [mul_le_mul h1 h2 h4 (mul_nonneg two_pos.le hdx)]
  have hbr : b - r ≤ 2 * ((1 - ‖x‖) * (1 - ‖y‖)) / r := by
    rw [le_div_iff₀ hr]
    nlinarith [sq_nonneg (b - r)]
  have hq : 1 - (finrank ℝ E : ℝ) ≤ 0 := by linarith
  have hint : ∫ s in r..b, s ^ (1 - (finrank ℝ E : ℝ)) ≤
      (b - r) * r ^ (1 - (finrank ℝ E : ℝ)) := by
    calc ∫ s in r..b, s ^ (1 - (finrank ℝ E : ℝ))
        ≤ ∫ _ in r..b, r ^ (1 - (finrank ℝ E : ℝ)) := by
          refine intervalIntegral.integral_mono_on hb ?_ intervalIntegrable_const
            fun s hs ↦ Real.rpow_le_rpow_of_nonpos hr hs.1 hq
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hb]
          exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦
            Or.inl (lt_of_lt_of_le hr ht.1).ne'
      _ = (b - r) * r ^ (1 - (finrank ℝ E : ℝ)) := by simp
  have hrn : r ^ (-(finrank ℝ E : ℝ)) = r ^ (1 - (finrank ℝ E : ℝ)) / r := by
    rw [← Real.rpow_sub_one hr.ne']
    congr 1
    ring
  have hpos : 0 ≤ r ^ (1 - (finrank ℝ E : ℝ)) := Real.rpow_nonneg hr.le _
  have hreal : -ballGreen x y ≤
      2 / sphereArea E * (1 - ‖x‖) * (1 - ‖y‖) * r ^ (-(finrank ℝ E : ℝ)) := by
    rw [neg_ballGreen_eq_integral hx hy hxy, hrn]
    calc (sphereArea E)⁻¹ * ∫ s in r..b, s ^ (1 - (finrank ℝ E : ℝ))
        ≤ (sphereArea E)⁻¹ * ((b - r) * r ^ (1 - (finrank ℝ E : ℝ))) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hσ.le)
      _ ≤ (sphereArea E)⁻¹ * (2 * ((1 - ‖x‖) * (1 - ‖y‖)) / r * r ^ (1 - (finrank ℝ E : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbr hpos) (inv_nonneg.2 hσ.le)
      _ = _ := by field_simp
  have hG : ‖ballGreen x y‖ₑ = ENNReal.ofReal (-ballGreen x y) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (ballGreen_nonpos hx hy hxy)]
  have hE : edist x y ^ (-(finrank ℝ E : ℝ)) = ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) := by
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hr]
  have h2σ : 0 ≤ 2 / sphereArea E := div_nonneg two_pos.le hσ.le
  rw [hG, hE, ← ENNReal.ofReal_mul h2σ, ← ENNReal.ofReal_mul (mul_nonneg h2σ hdx),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h2σ hdx) hdy)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- `∫₀^ρ s^q ds = ∞` for `q ≤ −1` and `ρ > 0`.  (The same fact with the integrand
`ENNReal.ofReal (s ^ q)` is M03's `BrOC.Harmonic.lintegral_Ioo_rpow_eq_top`, in a plain file that
this module cannot import; the two integrands agree on `Ioo 0 ρ` by
`ENNReal.ofReal_rpow_of_pos`.) -/
theorem lintegral_Ioo_zero_ofReal_rpow_eq_top {q : ℝ} (hq : q ≤ -1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal s ^ q = ∞ := by
  by_contra hne
  have h1 : ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal s ^ q = ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal (s ^ q) :=
    setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_rpow_of_pos hs.1
  rw [h1] at hne
  have hint := (lintegral_ofReal_ne_top_iff_integrable
    (f := fun s : ℝ ↦ s ^ q) (μ := volume.restrict (Ioo 0 ρ))
    ((measurable_id.pow_const q).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
      Real.rpow_nonneg hs.1.le _))).1 hne
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := q) hρ).1 hint
  linarith

/-- Splitting the kernel: for `q ≤ 0`, `0 ≤ r < ρ/2`, `1 ≤ K` and `b ≤ Kρ`,
`∫_r^b s^q ds ≤ (2K − 1) ∫_r^ρ s^q ds` (the piece `∫_ρ^{Kρ} ≤ (K − 1)ρ^{q+1}` is at most
`2(K − 1) ∫_{ρ/2}^ρ`). -/
theorem lintegral_Ioo_rpow_le_of_le_mul {q r ρ b K : ℝ} (hq : q ≤ 0) (hr : 0 ≤ r)
    (hrρ : r < ρ / 2) (hK : 1 ≤ K) (hb : b ≤ K * ρ) :
    ∫⁻ s in Ioo r b, ENNReal.ofReal s ^ q ≤
      ENNReal.ofReal (2 * K - 1) * ∫⁻ s in Ioo r ρ, ENNReal.ofReal s ^ q := by
  have hρ : 0 < ρ := by linarith [hr]
  set I := ∫⁻ s in Ioo r ρ, ENNReal.ofReal s ^ q
  have hsub : Ioo r b ⊆ Ioo r ρ ∪ Ico ρ (K * ρ) := by
    intro s hs
    by_cases h : s < ρ
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨not_lt.1 h, lt_of_lt_of_le hs.2 hb⟩
  have h1 : ∫⁻ s in Ioo r b, ENNReal.ofReal s ^ q ≤
      I + ∫⁻ s in Ico ρ (K * ρ), ENNReal.ofReal s ^ q :=
    (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
  have h2 : ∫⁻ s in Ico ρ (K * ρ), ENNReal.ofReal s ^ q ≤
      ENNReal.ofReal ρ ^ q * ENNReal.ofReal ((K - 1) * ρ) := by
    calc ∫⁻ s in Ico ρ (K * ρ), ENNReal.ofReal s ^ q
        ≤ ∫⁻ _ in Ico ρ (K * ρ), ENNReal.ofReal ρ ^ q :=
          setLIntegral_mono' measurableSet_Ico fun s hs ↦
            ennreal_rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hs.1) hq
      _ = ENNReal.ofReal ρ ^ q * ENNReal.ofReal ((K - 1) * ρ) := by
          rw [setLIntegral_const, Real.volume_Ico]
          congr 2
          ring
  have h3 : ENNReal.ofReal ρ ^ q * ENNReal.ofReal (ρ / 2) ≤ I := by
    calc ENNReal.ofReal ρ ^ q * ENNReal.ofReal (ρ / 2)
        = ∫⁻ _ in Ioo (ρ / 2) ρ, ENNReal.ofReal ρ ^ q := by
          rw [setLIntegral_const, Real.volume_Ioo]
          congr 2
          ring
      _ ≤ ∫⁻ s in Ioo (ρ / 2) ρ, ENNReal.ofReal s ^ q :=
          setLIntegral_mono' measurableSet_Ioo fun s hs ↦
            ennreal_rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hs.2.le) hq
      _ ≤ I := lintegral_mono_set (Ioo_subset_Ioo_left (by linarith [hρ, hrρ]))
  have h4 : ENNReal.ofReal ρ ^ q * ENNReal.ofReal ((K - 1) * ρ) ≤
      ENNReal.ofReal (2 * (K - 1)) * I := by
    have : ENNReal.ofReal ((K - 1) * ρ) =
        ENNReal.ofReal (2 * (K - 1)) * ENNReal.ofReal (ρ / 2) := by
      rw [← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    rw [this, mul_left_comm]
    exact mul_le_mul' le_rfl h3
  have h5 : ENNReal.ofReal (2 * K - 1) = 1 + ENNReal.ofReal (2 * (K - 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add one_pos.le (by linarith)]
    congr 1
    ring
  rw [h5, add_mul, one_mul]
  exact h1.trans (add_le_add le_rfl (h2.trans h4))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Near the diagonal `[x, y]` is comparable to `δ(x)`: if `‖x‖ < 1`, `0 < λ < 1` and
`‖x − y‖ < (λ/2)(1 − ‖x‖)`, then `[x, y] ≤ √(1/4 + 6/λ²) · λ(1 − ‖x‖)`. -/
theorem sqrt_ballBracketSq_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {x y : E} (hx : ‖x‖ < 1)
    (hxy : ‖x - y‖ < lam / 2 * (1 - ‖x‖)) :
    √(ballBracketSq x y) ≤ √(1 / 4 + 6 / lam ^ 2) * (lam * (1 - ‖x‖)) := by
  obtain ⟨hl0, hl1⟩ := hlam
  set d := 1 - ‖x‖
  have hd0 : 0 < d := by linarith
  set r := ‖x - y‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrd : r < d / 2 := by nlinarith
  have hyx : ‖y‖ ≤ ‖x‖ + r := by
    calc ‖y‖ = ‖x - (x - y)‖ := by simp
      _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
  have hy1 : ‖y‖ < 1 := by linarith
  have hyx' : ‖x‖ - r ≤ ‖y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have h1 : 1 - ‖x‖ ^ 2 ≤ 2 * d := by nlinarith [norm_nonneg x]
  have h2 : 1 - ‖y‖ ^ 2 ≤ 3 * d := by nlinarith [norm_nonneg y, hy1]
  have h2' : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h12 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ 2 * d * (3 * d) :=
    mul_le_mul h1 h2 h2' (by linarith)
  have hr2 : r ^ 2 ≤ (lam / 2 * d) ^ 2 := pow_le_pow_left₀ hr0 hxy.le 2
  have hb : ballBracketSq x y ≤ (1 / 4 + 6 / lam ^ 2) * (lam * d) ^ 2 := by
    have : (1 / 4 + 6 / lam ^ 2) * (lam * d) ^ 2 = lam ^ 2 * d ^ 2 / 4 + 6 * d ^ 2 := by
      field_simp
    rw [this]
    unfold ballBracketSq
    nlinarith
  calc √(ballBracketSq x y) ≤ √((1 / 4 + 6 / lam ^ 2) * (lam * d) ^ 2) := Real.sqrt_le_sqrt hb
    _ = √(1 / 4 + 6 / lam ^ 2) * (lam * d) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Near bound**: for `0 < λ < 1` there is `C > 0` with
`|G(x, y)| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` whenever `x ∈ B` and `|x − y| < (λ/2) δ(x)`
(including `y = x`, where the right side is `∞` since `n ≥ 2`). -/
theorem exists_enorm_ballGreen_le_near (hn : 2 ≤ finrank ℝ E) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball (0 : E) 1, ∀ y : E,
      ‖x - y‖ < lam / 2 * bdist (ball (0 : E) 1) x →
        ‖ballGreen x y‖ₑ ≤
          ENNReal.ofReal C * ∫⁻ s in Ioo ‖x - y‖ (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := sphereArea_pos (E := E)
  obtain ⟨hl0, hl1⟩ := hlam
  have hn1 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set K := √(1 / 4 + 6 / lam ^ 2) with hKdef
  have hK : 1 ≤ K := by
    rw [hKdef, Real.one_le_sqrt]
    have : 1 < 1 / lam ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have : 6 / lam ^ 2 = 6 * (1 / lam ^ 2) := by ring
    linarith
  refine ⟨(sphereArea E)⁻¹ * (2 * K - 1), mul_pos (inv_pos.2 hσ) (by linarith), ?_⟩
  intro x hx y hxy
  rw [bdist_ball_zero_one hx] at hxy ⊢
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hd0 : 0 < 1 - ‖x‖ := by linarith
  have hq : 1 - (finrank ℝ E : ℝ) ≤ 0 := by linarith
  by_cases hyx : y = x
  · subst hyx
    rw [sub_self, norm_zero, lintegral_Ioo_zero_ofReal_rpow_eq_top (by linarith)
      (mul_pos hl0 hd0), ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hσ) (by linarith))).ne'
  · have hlh : lam / 2 * (1 - ‖x‖) ≤ (1 - ‖x‖) := by nlinarith
    have hy1 : ‖y‖ ≤ 1 := by
      have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by simp
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
    have hG : ‖ballGreen x y‖ₑ = ENNReal.ofReal (sphereArea E)⁻¹ *
        ∫⁻ s in Ioo ‖x - y‖ √(ballBracketSq x y), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (ballGreen_nonpos hx1.le hy1 (Ne.symm hyx)),
        ofReal_neg_ballGreen_eq hx1.le hy1 (Ne.symm hyx)]
    have hb : √(ballBracketSq x y) ≤ K * (lam * (1 - ‖x‖)) :=
      sqrt_ballBracketSq_le ⟨hl0, hl1⟩ hx1 hxy
    have hsplit := lintegral_Ioo_rpow_le_of_le_mul hq (norm_nonneg (x - y))
      (by nlinarith : ‖x - y‖ < lam * (1 - ‖x‖) / 2) hK hb
    rw [hG]
    calc ENNReal.ofReal (sphereArea E)⁻¹ * ∫⁻ s in Ioo ‖x - y‖ √(ballBracketSq x y),
          ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ))
        ≤ ENNReal.ofReal (sphereArea E)⁻¹ * (ENNReal.ofReal (2 * K - 1) *
          ∫⁻ s in Ioo ‖x - y‖ (lam * (1 - ‖x‖)), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ))) :=
          mul_le_mul' le_rfl hsplit
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]

/-- **Uniform `L¹` bound in the first variable**: `∫_B |G(x, y)| dx ≤ 9/(2n)` for `y ∈ B`. -/
theorem lintegral_enorm_ballGreen_le [Nontrivial E] {y : E} (hy : y ∈ ball (0 : E) 1) :
    ∫⁻ x in ball (0 : E) 1, ‖ballGreen x y‖ₑ ≤ ENNReal.ofReal (9 / (2 * finrank ℝ E)) := by
  have hσ := sphereArea_pos (E := E)
  have hy1 : ‖y‖ < 1 := by simpa using hy
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hpt : ∀ x ∈ ball (0 : E) 1, x ≠ y → ‖ballGreen x y‖ₑ ≤ ENNReal.ofReal (sphereArea E)⁻¹ *
      ∫⁻ s in Ioo ‖y - x‖ 3, ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
    intro x hx hxy
    have hx1 : ‖x‖ < 1 := by simpa using hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (ballGreen_nonpos hx1.le hy1.le hxy),
      ofReal_neg_ballGreen_eq hx1.le hy1.le hxy, norm_sub_rev y x]
    refine mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo le_rfl ?_))
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have hr : ‖x - y‖ < 2 := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < 2 := by linarith
    have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have h3 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖),
        mul_nonneg h1 h2]
    unfold ballBracketSq
    nlinarith [norm_nonneg (x - y)]
  have hV : volume (ball (0 : E) 1) = ENNReal.ofReal (sphereArea E / finrank ℝ E) := by
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne]
    have := volume_real_ball_eq (E := E) 0 zero_le_one
    rw [Measure.real] at this
    rw [this, one_pow, mul_one]
  have hlayer : ∫⁻ t in Ioo (0 : ℝ) 3, volume (ball y t) *
      ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) = ENNReal.ofReal (sphereArea E / finrank ℝ E) *
        ENNReal.ofReal (9 / 2) := by
    have h1 : ∫⁻ t in Ioo (0 : ℝ) 3, volume (ball y t) *
        ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) =
        ∫⁻ t in Ioo (0 : ℝ) 3, ENNReal.ofReal (sphereArea E / finrank ℝ E) * ENNReal.ofReal t := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have key : ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) * ENNReal.ofReal t ^ finrank ℝ E =
          ENNReal.ofReal t := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _
          (ENNReal.ofReal_pos.2 ht.1).ne' ENNReal.ofReal_ne_top]
        simp
      rw [Measure.addHaar_ball_of_pos _ _ ht.1, hV, ENNReal.ofReal_pow ht.1.le]
      calc ENNReal.ofReal t ^ finrank ℝ E * ENNReal.ofReal (sphereArea E / finrank ℝ E) *
            ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ))
          = (ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) * ENNReal.ofReal t ^ finrank ℝ E) *
            ENNReal.ofReal (sphereArea E / finrank ℝ E) := by ring
        _ = _ := by rw [key, mul_comm]
    have h2 : ∫⁻ t in Ioo (0 : ℝ) 3, ENNReal.ofReal t = ENNReal.ofReal (9 / 2) := by
      have hint : IntegrableOn (fun t : ℝ ↦ t) (Ioo 0 3) :=
        (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht.1.le))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        integral_id]
      norm_num
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2]
  calc ∫⁻ x in ball (0 : E) 1, ‖ballGreen x y‖ₑ
      ≤ ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (sphereArea E)⁻¹ *
        ∫⁻ s in Ioo ‖y - x‖ 3, ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
        refine lintegral_mono_ae ?_
        have h1 : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), x ∈ ball (0 : E) 1 :=
          ae_restrict_mem measurableSet_ball
        have h2 : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), x ≠ y :=
          ae_restrict_of_ae ((Set.countable_singleton y).ae_notMem volume)
        filter_upwards [h1, h2] with x hx hxy using hpt x hx hxy
    _ = ENNReal.ofReal (sphereArea E)⁻¹ * ∫⁻ x in ball (0 : E) 1,
        ∫⁻ s in Ioo ‖y - x‖ 3, ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (sphereArea E)⁻¹ * ∫⁻ x in ball y 3,
        ∫⁻ s in Ioo ‖y - x‖ 3, ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
        refine mul_le_mul' le_rfl (lintegral_mono_set fun x hx ↦ ?_)
        have hx1 : ‖x‖ < 1 := by simpa using hx
        rw [mem_ball, dist_eq_norm]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ < 3 := by linarith
    _ = ENNReal.ofReal (sphereArea E)⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 3, volume (ball y t) *
        ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) := by
        rw [lintegral_measure_ball_mul_rpow_eq volume y 3]
    _ = ENNReal.ofReal (9 / (2 * finrank ℝ E)) := by
        rw [hlayer, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hσ.le) (div_nonneg hσ.le hn.le))]
        congr 1
        field_simp
    _ ≤ _ := le_rfl

/-- `G` is jointly measurable. -/
theorem measurable_ballGreen : Measurable (Function.uncurry (ballGreen (E := E))) := by
  have hf : Measurable (fundProfile E) := by
    by_cases h : finrank ℝ E = 2
    · change Measurable fun t : ℝ ↦ fundProfile E t
      simp only [fundProfile, h, ↓reduceIte]
      exact Real.measurable_log.div_const _
    · change Measurable fun t : ℝ ↦ fundProfile E t
      simp only [fundProfile, h, ↓reduceIte]
      exact ((measurable_id.pow_const _).neg).div_const _
  have h1 : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 := by fun_prop
  have h2 : Measurable fun p : E × E ↦ ballBracketSq p.1 p.2 := by
    unfold ballBracketSq
    fun_prop
  exact (hf.comp h1).sub (hf.comp h2)

end BrOC
