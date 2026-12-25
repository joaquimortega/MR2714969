/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Main
public import TesiOrtegaCerda.Chapter2.Bounded.LemmaK
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Slices

/-!
# Lemma 2.6: Rudin's theorem with bounds, for currents

`lemma2_6`: the current is regularised, `exists_solution_le` gives solutions of the regularised
equations, and Lemma K' gives the limit.
-/

public noncomputable section

open MeasureTheory Metric Set Filter AnalysisToolkit ProbabilityTheory
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff Distributions

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### The regularised currents -/

/-- The regularisation at scale `ε` of the potential `w`, dilated by the factor `l`. -/
private def regul (w : ℂ × ℂ → ℝ) (ε l : ℝ) (z : ℂ × ℂ) : ℝ :=
  smth ε ((ZB.bidisc : Set (ℂ × ℂ)).indicator w) (l • z)

private theorem integrable_indicator_bidisc {w : ℂ × ℂ → ℝ}
    (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) :
    Integrable ((ZB.bidisc : Set (ℂ × ℂ)).indicator w) :=
  (integrable_indicator_iff ZB.measurableSet_bidisc).2 hwi

private theorem contDiff_regul {w : ℂ × ℂ → ℝ} (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ)))
    {ε : ℝ} (hε : 0 < ε) (l : ℝ) : ContDiff ℝ ∞ (regul w ε l) :=
  (contDiff_smth hε (integrable_indicator_bidisc hwi)).comp (contDiff_id.const_smul l)

private theorem norm_smul_add_lt_one {ε l : ℝ} (hε : 0 < ε) (hl0 : 0 < l) (hl1 : l + 2 * ε = 1)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) : ‖l • z‖ + ε < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hl0.le]
  have := mul_le_of_le_one_right hl0.le hz
  linarith

private theorem leviCoeff_regul {Θ : ZB.ClosedPositiveCurrent} {w : ℂ × ℂ → ℝ}
    (hw : ZB.IsSolution Θ w) (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) {ε l : ℝ}
    (hε : 0 < ε) (j k : Fin 2) (z : ℂ × ℂ) (hz : ‖l • z‖ + ε < 1) :
    leviCoeff (regul w ε l) j k z = (l : ℂ) ^ 2 * Θ.coeff j k (bumpTest hε (l • z) hz) := by
  have hF := integrable_indicator_bidisc hwi
  have e : regul w ε l = fun z ↦ smth ε ((ZB.bidisc : Set (ℂ × ℂ)).indicator w) (l • z) := rfl
  rw [e, leviCoeff_comp_smul ((contDiff_smth hε hF).of_le (WithTop.coe_le_coe.2 le_top)),
    leviCoeff_smth_eq_coeff hw hwi hε]

private theorem continuous_leviCoeff_re {w : ℂ × ℂ → ℝ} (hws : ContDiff ℝ ∞ w) (j : Fin 2) :
    Continuous fun z ↦ (leviCoeff w j j z).re := by
  have hw2 : ContDiff ℝ 2 w := hws.of_le (WithTop.coe_le_coe.2 le_top)
  have h := continuous_lap₁_lap₂ hws
  fin_cases j
  · exact (h.1.div_const 4).congr fun z ↦ (leviCoeff_re_fst hw2.contDiffAt).symm
  · exact (h.2.div_const 4).congr fun z ↦ (leviCoeff_re_snd hw2.contDiffAt).symm

/-- The diagonal coefficients of the regularised current in terms of the slices. -/
private theorem leviCoeff_regul_diag {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) {w : ℂ × ℂ → ℝ} (hw : ZB.IsSolution Θ w)
    (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) {ε l : ℝ} (hε : 0 < ε) (hl0 : 0 < l)
    (hl1 : l + 2 * ε = 1) (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    (0 ≤ (leviCoeff (regul w ε l) 0 0 z).re ∧ 0 ≤ (leviCoeff (regul w ε l) 1 1 z).re) ∧
      ENNReal.ofReal (leviCoeff (regul w ε l) 0 0 z).re
        = ENNReal.ofReal (l ^ 2) * Q κ₁ ε (l • z.2) (l • z.1) ∧
      ENNReal.ofReal (leviCoeff (regul w ε l) 1 1 z).re
        = ENNReal.ofReal (l ^ 2) * Q κ₂ ε (l • z.1) (l • z.2) := by
  have hsm : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → ‖l • z‖ + ε < 1 := fun z hz ↦
    norm_smul_add_lt_one hε hl0 hl1 hz
  have hcomp : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → ‖(l • z).1‖ + ε < 1 ∧ ‖(l • z).2‖ + ε < 1 :=
    fun z hz ↦ ⟨lt_of_le_of_lt (add_le_add (norm_fst_le _) le_rfl) (hsm z hz),
      lt_of_le_of_lt (add_le_add (norm_snd_le _) le_rfl) (hsm z hz)⟩
  have h00 : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → (leviCoeff (regul w ε l) 0 0 z).re
      = l ^ 2 * (Q κ₁ ε (l • z.2) (l • z.1)).toReal := by
    intro z hz
    have h := integral_slice_eq hκ.left hε (hcomp z hz).2 (hcomp z hz).1
    have e : Θ.coeff 0 0 (bumpTest hε (l • z) (hsm z hz))
        = ((Q κ₁ ε (l • z.2) (l • z.1)).toReal : ℂ) := by
      rw [hκ.coeff_left]
      exact h
    rw [leviCoeff_regul hw hwi hε 0 0 z (hsm z hz), e, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h11 : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → (leviCoeff (regul w ε l) 1 1 z).re
      = l ^ 2 * (Q κ₂ ε (l • z.1) (l • z.2)).toReal := by
    intro z hz
    have h := integral_slice_eq hκ.right hε (hcomp z hz).1 (hcomp z hz).2
    have e : Θ.coeff 1 1 (bumpTest hε (l • z) (hsm z hz))
        = ((Q κ₂ ε (l • z.1) (l • z.2)).toReal : ℂ) := by
      rw [hκ.coeff_right]
      refine Eq.trans ?_ h
      refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun a ↦ ?_))
      change ((bump ε ((x, a) - l • z) : ℝ) : ℂ) = _
      simp only [bump, Prod.fst_sub, Prod.snd_sub, mul_comm]
    rw [leviCoeff_regul hw hwi hε 1 1 z (hsm z hz), e, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hQ₁ : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → Q κ₁ ε (l • z.2) (l • z.1) < (⊤ : ℝ≥0∞) := fun z hz ↦
    Q_lt_top hκ.left hε (hcomp z hz).2 (hcomp z hz).1
  have hQ₂ : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → Q κ₂ ε (l • z.1) (l • z.2) < (⊤ : ℝ≥0∞) := fun z hz ↦
    Q_lt_top hκ.right hε (hcomp z hz).1 (hcomp z hz).2
  have ho : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → ENNReal.ofReal (leviCoeff (regul w ε l) 0 0 z).re
      = ENNReal.ofReal (l ^ 2) * Q κ₁ ε (l • z.2) (l • z.1) := fun z hz ↦ by
    rw [h00 z hz, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hQ₁ z hz).ne]
  have ho' : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → ENNReal.ofReal (leviCoeff (regul w ε l) 1 1 z).re
      = ENNReal.ofReal (l ^ 2) * Q κ₂ ε (l • z.1) (l • z.2) := fun z hz ↦ by
    rw [h11 z hz, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hQ₂ z hz).ne]
  have hnn : ∀ (z : ℂ × ℂ), ‖z‖ ≤ 1 → 0 ≤ (leviCoeff (regul w ε l) 0 0 z).re ∧
      0 ≤ (leviCoeff (regul w ε l) 1 1 z).re := fun z hz ↦ by
    rw [h00 z hz, h11 z hz]
    exact ⟨mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg,
      mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg⟩
  exact ⟨hnn z hz, ho z hz, ho' z hz⟩

/-- The annulus `{ρ < |a| < 1}`. -/
private def annulus (ρ : ℝ) : Set ℂ := {a | ρ < ‖a‖ ∧ ‖a‖ < 1}

private theorem isOpen_annulus (ρ : ℝ) : IsOpen (annulus ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The off-diagonal coefficient of the regularised current vanishes on the torus. -/
private theorem leviCoeff_regul_torus {Θ : ZB.ClosedPositiveCurrent} {w : ℂ × ℂ → ℝ}
    (hw : ZB.IsSolution Θ w) (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) {ε l r ρ : ℝ}
    (hε : 0 < ε) (hl0 : 0 < l) (hl1 : l + 2 * ε = 1) (hrρ : r ≤ ρ)
    (hεb : ε ≤ (1 - ρ) / 40) (hvan : VanishesOn Θ (COC.corner r)) :
    ∀ z ∈ COC.torus 1 1, leviCoeff (regul w ε l) 0 1 z = 0 := by
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by rw [Prod.norm_def, hz.1, hz.2, max_self]
  rw [leviCoeff_regul hw hwi hε 0 1 z (norm_smul_add_lt_one hε hl0 hl1 hz1), hvan, mul_zero]
  refine (tsupport_comp_subset Complex.ofReal_zero
    (fun t ↦ bump ε (t - l • z))).trans ((tsupport_bump_subset hε _).trans ?_)
  intro t ht
  rw [mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at ht
  have key : ∀ a b : ℂ, ‖b‖ = 1 → ‖a - l • b‖ ≤ ε → r < ‖a‖ ∧ ‖a‖ < 1 := by
    intro a b hb h
    have hlb : ‖l • b‖ = l := by rw [norm_smul, Real.norm_of_nonneg hl0.le, hb, mul_one]
    have h1 := norm_le_norm_add_norm_sub' a (l • b)
    have h2 := norm_le_norm_add_norm_sub (a) (l • b)
    rw [hlb] at h1 h2
    have := hεb
    have := hε
    constructor <;> linarith
  have k1 := key t.1 z.1 hz.1 ht.1
  have k2 := key t.2 z.2 hz.2 ht.2
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

/-- The mollifying kernel centred at a point of the dilated circle has mass one in the disc. -/
private theorem setLIntegral_mollifierKernel_circle {ε l : ℝ} (hε : 0 < ε) (hl0 : 0 < l)
    (hl1 : l + 2 * ε = 1) {s : ℂ} (hs : ‖s‖ = 1) :
    ∫⁻ x in ZB.disc, ENNReal.ofReal (mollifierKernel ε (x - l • s)) = 1 := by
  have h0 : ∀ x ∉ ZB.disc, ENNReal.ofReal (mollifierKernel ε (x - l • s)) = 0 := by
    intro x hx
    have : ε ≤ ‖x - l • s‖ := by
      rw [ZB.disc, mem_ball_zero_iff, not_lt] at hx
      have h1 := norm_le_norm_add_norm_sub' x (l • s)
      rw [norm_smul, Real.norm_of_nonneg hl0.le, hs, mul_one] at h1
      linarith
    rw [mollifierKernel_eq_zero hε this, ENNReal.ofReal_zero]
  rw [setLIntegral_eq_of_support_subset
    (show Function.support (fun x ↦ ENNReal.ofReal (mollifierKernel ε (x - l • s))) ⊆ ZB.disc from
      fun x hx ↦ by_contra fun h ↦ hx (h0 x h))]
  have hi : Integrable fun x : ℂ ↦ mollifierKernel ε (x - l • s) :=
    ((continuous_mollifierKernel ε).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hε)).comp_sub_right _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ mollifierKernel_nonneg hε _),
    integral_mollifierKernel_sub hε, ENNReal.ofReal_one]

/-- Inside the disc, the mollifying kernel centred near the circle is supported in an annulus. -/
private theorem mem_annulus_of_mollifierKernel_ne_zero {ε l ρ : ℝ} (hε : 0 < ε) (hl0 : 0 < l)
    (hl1 : l + 2 * ε = 1) (hεb : ε ≤ (1 - ρ) / 40) {s x : ℂ} (hs : ‖s‖ = 1) (hx : x ∈ ZB.disc)
    (h : ENNReal.ofReal (mollifierKernel ε (x - l • s)) ≠ 0) : x ∈ annulus ρ := by
  refine ⟨?_, mem_ball_zero_iff.1 hx⟩
  have h1 : ‖x - l • s‖ < ε := by
    by_contra hc
    exact h (by rw [mollifierKernel_eq_zero hε (not_lt.1 hc), ENNReal.ofReal_zero])
  have h2 := norm_le_norm_add_norm_sub x (l • s)
  rw [norm_smul, Real.norm_of_nonneg hl0.le, hs, mul_one] at h2
  linarith

/-- The average of the sum of the masses of the two slices, against the mollifying kernels centred
at a point of the dilated torus. -/
private theorem lintegral_mollifierKernel_mass_le {κ₁ κ₂ : Kernel ℂ ℂ} {ε l ρ : ℝ} {M : ℝ≥0}
    (hε : 0 < ε) (hl0 : 0 < l) (hl1 : l + 2 * ε = 1) (hεb : ε ≤ (1 - ρ) / 40)
    (hprod : ∀ᵐ z ∂(volume.restrict (annulus ρ)).prod (volume.restrict (annulus ρ)),
      κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) {s t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    (∫⁻ x in ZB.disc, ENNReal.ofReal (mollifierKernel ε (x - l • t)) * κ₁ x ZB.disc)
      + ∫⁻ x in ZB.disc, ENNReal.ofReal (mollifierKernel ε (x - l • s)) * κ₂ x ZB.disc ≤ M := by
  have hAno : IsOpen (annulus ρ) := isOpen_annulus ρ
  set k : ℂ → ℂ → ℝ≥0∞ := fun s x ↦ ENNReal.ofReal (mollifierKernel ε (x - l • s))
  have hkm : ∀ s, Measurable (k s) := fun s ↦ ENNReal.measurable_ofReal.comp
    ((continuous_mollifierKernel ε).comp (continuous_id.sub continuous_const)).measurable
  have hk1 : ∀ s : ℂ, ‖s‖ = 1 → ∫⁻ x in ZB.disc, k s x = 1 := fun s hs ↦
    setLIntegral_mollifierKernel_circle hε hl0 hl1 hs
  have hk0 : ∀ s : ℂ, ‖s‖ = 1 → ∀ x ∈ ZB.disc, k s x ≠ 0 → x ∈ annulus ρ := fun s hs x hx h ↦
    mem_annulus_of_mollifierKernel_ne_zero hε hl0 hl1 hεb hs hx h
  change (∫⁻ x in ZB.disc, k t x * κ₁ x ZB.disc) + ∫⁻ x in ZB.disc, k s x * κ₂ x ZB.disc ≤ M
  have hm1 : Measurable fun x ↦ κ₁ x ZB.disc := κ₁.measurable_coe measurableSet_ball
  have e3 : ∫⁻ x in ZB.disc, k t x * κ₁ x ZB.disc = ∫⁻ x₁ in ZB.disc, ∫⁻ x₂ in ZB.disc,
      k s x₁ * (k t x₂ * κ₁ x₂ ZB.disc) := by
    have : ∀ x₁, ∫⁻ x₂ in ZB.disc, k s x₁ * (k t x₂ * κ₁ x₂ ZB.disc)
        = k s x₁ * ∫⁻ x₂ in ZB.disc, k t x₂ * κ₁ x₂ ZB.disc := fun x₁ ↦
      lintegral_const_mul _ ((hkm _).mul hm1)
    simp only [this]
    rw [lintegral_mul_const _ (hkm _), hk1 _ hs, one_mul]
  have e4 : ∫⁻ x in ZB.disc, k s x * κ₂ x ZB.disc = ∫⁻ x₁ in ZB.disc, ∫⁻ x₂ in ZB.disc,
      k s x₁ * (k t x₂ * κ₂ x₁ ZB.disc) := by
    refine lintegral_congr fun x₁ ↦ ?_
    have : ∀ x₂, k s x₁ * (k t x₂ * κ₂ x₁ ZB.disc)
        = k t x₂ * (k s x₁ * κ₂ x₁ ZB.disc) := fun x₂ ↦ mul_left_comm _ _ _
    simp only [this]
    rw [lintegral_mul_const _ (hkm _), hk1 _ ht, one_mul]
  have hF1 : Measurable fun p : ℂ × ℂ ↦ k s p.1 * (k t p.2 * κ₁ p.2 ZB.disc) :=
    ((hkm _).comp measurable_fst).mul
      (((hkm _).comp measurable_snd).mul (hm1.comp measurable_snd))
  rw [e3, e4, ← lintegral_add_left
    (Measurable.lintegral_prod_right' (ν := volume.restrict ZB.disc) hF1)]
  have hinner : ∀ᵐ x₁ ∂volume.restrict ZB.disc,
      (∫⁻ x₂ in ZB.disc, k s x₁ * (k t x₂ * κ₁ x₂ ZB.disc))
        + (∫⁻ x₂ in ZB.disc, k s x₁ * (k t x₂ * κ₂ x₁ ZB.disc))
        ≤ k s x₁ * M := by
    have hp : ∀ᵐ x₁ ∂volume, x₁ ∈ annulus ρ → ∀ᵐ x₂ ∂volume, x₂ ∈ annulus ρ →
        κ₁ x₂ ZB.disc + κ₂ x₁ ZB.disc ≤ M := by
      have h := Measure.ae_ae_of_ae_prod hprod
      rw [ae_restrict_iff' hAno.measurableSet] at h
      filter_upwards [h] with x₁ hx₁ hx
      exact (ae_restrict_iff' hAno.measurableSet).1 (hx₁ hx)
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem (measurableSet_ball
      (x := (0 : ℂ)) (ε := 1))] with x₁ hx₁ hxd
    rw [← lintegral_add_left (show Measurable fun x₂ ↦ k s x₁ * (k t x₂ * κ₁ x₂ ZB.disc) from
      ((hkm _).mul hm1).const_mul _)]
    by_cases h0 : k s x₁ = 0
    · simp [h0]
    have hx := hx₁ (hk0 _ hs _ hxd h0)
    calc ∫⁻ x₂ in ZB.disc, (k s x₁ * (k t x₂ * κ₁ x₂ ZB.disc)
          + k s x₁ * (k t x₂ * κ₂ x₁ ZB.disc))
        ≤ ∫⁻ x₂ in ZB.disc, k t x₂ * (k s x₁ * M) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem (measurableSet_ball
            (x := (0 : ℂ)) (ε := 1))] with x₂ hx₂ hxd₂
          by_cases h2 : k t x₂ = 0
          · simp [h2]
          have := mul_le_mul_right (hx₂ (hk0 _ ht _ hxd₂ h2)) (k s x₁ * k t x₂)
          calc k s x₁ * (k t x₂ * κ₁ x₂ ZB.disc) + k s x₁ * (k t x₂ * κ₂ x₁ ZB.disc)
              = k s x₁ * k t x₂ * (κ₁ x₂ ZB.disc + κ₂ x₁ ZB.disc) := by ring
            _ ≤ k s x₁ * k t x₂ * M := this
            _ = k t x₂ * (k s x₁ * M) := by ring
      _ = k s x₁ * M := by rw [lintegral_mul_const _ (hkm _), hk1 _ ht, one_mul]
  refine (lintegral_mono_ae hinner).trans_eq ?_
  rw [lintegral_mul_const _ (hkm _), hk1 _ hs, one_mul]

/-- The masses of the slices of the regularised current on the torus. -/
private theorem slice_mass_regul {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) {w : ℂ × ℂ → ℝ} (hw : ZB.IsSolution Θ w)
    (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) {ε l : ℝ} (hε : 0 < ε) (hl0 : 0 < l)
    (hl1 : l + 2 * ε = 1)
    {ρ : ℝ} {M : ℝ≥0} (hεb : ε ≤ (1 - ρ) / 40)
    (hprod : ∀ᵐ z ∂(volume.restrict (annulus ρ)).prod (volume.restrict (annulus ρ)),
      κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) :
    ∀ z ∈ COC.torus 1 1, (∫ ζ in ZB.disc, (leviCoeff (regul w ε l) 0 0 (ζ, z.2)).re)
      + ∫ ζ in ZB.disc, (leviCoeff (regul w ε l) 1 1 (z.1, ζ)).re ≤ M := by
  have hfacts := leviCoeff_regul_diag hκ hw hwi hε hl0 hl1
  have hnn := fun z hz ↦ (hfacts z hz).1
  have ho := fun z hz ↦ (hfacts z hz).2.1
  have ho' := fun z hz ↦ (hfacts z hz).2.2
  have hcont := continuous_leviCoeff_re (contDiff_regul hwi hε l)
  intro z hz
  have hmemd : ∀ (a b : ℂ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖(a, b)‖ ≤ 1 := fun a b ha hb ↦ by
    rw [Prod.norm_def]; exact max_le ha hb
  have hpos : ∀ (j : Fin 2) (i : ℂ → ℂ × ℂ), Continuous i →
      (∀ ζ ∈ ZB.disc, 0 ≤ (leviCoeff (regul w ε l) j j (i ζ)).re) →
      ENNReal.ofReal (∫ ζ in ZB.disc, (leviCoeff (regul w ε l) j j (i ζ)).re)
        = ∫⁻ ζ in ZB.disc, ENNReal.ofReal (leviCoeff (regul w ε l) j j (i ζ)).re := by
    intro j i hi h0
    refine ofReal_integral_eq_lintegral_ofReal ?_
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ h0))
    exact ((((hcont j).comp hi).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1))).mono_set ball_subset_closedBall
  have hd : ∀ ζ ∈ ZB.disc, ‖ζ‖ ≤ 1 := fun ζ h ↦ (mem_ball_zero_iff.1 h).le
  have m1 : ∀ ζ ∈ ZB.disc, ‖(ζ, z.2)‖ ≤ 1 := fun ζ h ↦ hmemd _ _ (hd ζ h) hz.2.le
  have m2 : ∀ ζ ∈ ZB.disc, ‖(z.1, ζ)‖ ≤ 1 := fun ζ h ↦ hmemd _ _ hz.1.le (hd ζ h)
  have n1 : 0 ≤ ∫ ζ in ZB.disc, (leviCoeff (regul w ε l) 0 0 (ζ, z.2)).re :=
    setIntegral_nonneg measurableSet_ball fun ζ h ↦ (hnn _ (m1 ζ h)).1
  have n2 : 0 ≤ ∫ ζ in ZB.disc, (leviCoeff (regul w ε l) 1 1 (z.1, ζ)).re :=
    setIntegral_nonneg measurableSet_ball fun ζ h ↦ (hnn _ (m2 ζ h)).2
  have e1 : ∫⁻ ζ in ZB.disc, ENNReal.ofReal (leviCoeff (regul w ε l) 0 0 (ζ, z.2)).re
      ≤ ∫⁻ x in ZB.disc, ENNReal.ofReal (mollifierKernel ε (x - l • z.2))
        * κ₁ x ZB.disc := by
    refine le_trans (le_of_eq ?_) (lintegral_Q_le hκ.left hε hl0 (l • z.2))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_ball fun ζ h ↦ ho _ (m1 ζ h)
  have e2 : ∫⁻ ζ in ZB.disc, ENNReal.ofReal (leviCoeff (regul w ε l) 1 1 (z.1, ζ)).re
      ≤ ∫⁻ x in ZB.disc, ENNReal.ofReal (mollifierKernel ε (x - l • z.1))
        * κ₂ x ZB.disc := by
    refine le_trans (le_of_eq ?_) (lintegral_Q_le hκ.right hε hl0 (l • z.1))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_ball fun ζ h ↦ ho' _ (m2 ζ h)
  have htot : ENNReal.ofReal ((∫ ζ in ZB.disc, (leviCoeff (regul w ε l) 0 0 (ζ, z.2)).re)
      + ∫ ζ in ZB.disc, (leviCoeff (regul w ε l) 1 1 (z.1, ζ)).re) ≤ (M : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add n1 n2, hpos 0 (fun ζ ↦ (ζ, z.2))
      (continuous_id.prodMk continuous_const) (fun ζ h ↦ (hnn _ (m1 ζ h)).1),
      hpos 1 (fun ζ ↦ (z.1, ζ)) (continuous_const.prodMk continuous_id)
        (fun ζ h ↦ (hnn _ (m2 ζ h)).2)]
    exact (add_le_add e1 e2).trans
      (lintegral_mollifierKernel_mass_le hε hl0 hl1 hεb hprod hz.1 hz.2)
  rw [← ENNReal.ofReal_coe_nnreal] at htot
  exact (ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).1 htot

/-- The Blaschke mass of the regularised current. -/
private theorem blaschke_regul {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) {w : ℂ × ℂ → ℝ} (hw : ZB.IsSolution Θ w)
    (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) {ε l : ℝ} (hε : 0 < ε) (hl0 : 0 < l)
    (hl1 : l + 2 * ε = 1)
    {A : ℝ≥0} (hl3 : (l ^ 3)⁻¹ ≤ 2)
    (hB : (∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ₁ w)
      + (∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ₂ w) ≤ A) :
    ∫ z in ball (0 : ℂ × ℂ) 1, (1 - ‖z‖) * ((leviCoeff (regul w ε l) 0 0 z).re
      + (leviCoeff (regul w ε l) 1 1 z).re) ≤ 2 * (A : ℝ) := by
  have hfacts := leviCoeff_regul_diag hκ hw hwi hε hl0 hl1
  have hnn := fun z hz ↦ (hfacts z hz).1
  have ho := fun z hz ↦ (hfacts z hz).2.1
  have ho' := fun z hz ↦ (hfacts z hz).2.2
  have hcont := continuous_leviCoeff_re (contDiff_regul hwi hε l)
  set B₁ := ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ₁ w
  set B₂ := ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ₂ w
  have hc : Continuous fun z : ℂ × ℂ ↦
      (1 - ‖z‖) * ((leviCoeff (regul w ε l) 0 0 z).re + (leviCoeff (regul w ε l) 1 1 z).re) :=
    (continuous_const.sub continuous_norm).mul ((hcont 0).add (hcont 1))
  have h0 : ∀ z ∈ ball (0 : ℂ × ℂ) 1,
      0 ≤ (1 - ‖z‖)
        * ((leviCoeff (regul w ε l) 0 0 z).re + (leviCoeff (regul w ε l) 1 1 z).re) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact mul_nonneg (by linarith) (add_nonneg (hnn z hz.le).1 (hnn z hz.le).2)
  have hint := (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ × ℂ) 1)
    (μ := volume)).mono_set ball_subset_closedBall
  have key : ENNReal.ofReal (∫ z in ball (0 : ℂ × ℂ) 1,
      (1 - ‖z‖) * ((leviCoeff (regul w ε l) 0 0 z).re + (leviCoeff (regul w ε l) 1 1 z).re))
      ≤ ENNReal.ofReal (2 * (A : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ h0))]
    have e : ∫⁻ z in ball (0 : ℂ × ℂ) 1, ENNReal.ofReal
          ((1 - ‖z‖) * ((leviCoeff (regul w ε l) 0 0 z).re + (leviCoeff (regul w ε l) 1 1 z).re))
        = ∫⁻ z in ball (0 : ℂ × ℂ) 1,
          (ENNReal.ofReal (1 - ‖z‖) * (ENNReal.ofReal (l ^ 2)
              * Q κ₁ ε (l • z.2) (l • z.1))
            + ENNReal.ofReal (1 - ‖z‖) * (ENNReal.ofReal (l ^ 2)
              * Q κ₂ ε (l • z.1) (l • z.2))) := by
      refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      rw [mem_ball_zero_iff] at hz
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (hnn z hz.le).1
        (hnn z hz.le).2, ho z hz.le, ho' z hz.le, mul_add]
    have hm1 : Measurable fun z : ℂ × ℂ ↦ ENNReal.ofReal (1 - ‖z‖)
        * ENNReal.ofReal (leviCoeff (regul w ε l) 0 0 z).re :=
      (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_norm)).mul
        (ENNReal.measurable_ofReal.comp (hcont 0).measurable)
    rw [e, lintegral_add_left' (hm1.aemeasurable.congr
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz ↦ by
        dsimp only
        rw [ho z (mem_ball_zero_iff.1 hz).le])))]
    have w1 := lintegral_weight_le hκ.left hε hl0 (l := l) (ε := ε)
      hl1
    have w2 : ∫⁻ z in ball (0 : ℂ × ℂ) 1, ENNReal.ofReal (1 - ‖z‖)
          * (ENNReal.ofReal (l ^ 2) * Q κ₂ ε (l • z.1) (l • z.2))
        ≤ ENNReal.ofReal (l ^ 3)⁻¹ * B₂ := by
      rw [setLIntegral_ball_comp_swap]
      refine le_trans (le_of_eq (lintegral_congr fun z ↦ ?_))
        (lintegral_weight_le hκ.right hε hl0 (l := l) (ε := ε)
          hl1)
      have : ‖z.swap‖ = ‖z‖ := by simp [Prod.norm_def, max_comm]
      simp only [this, Prod.fst_swap, Prod.snd_swap]
    refine (add_le_add w1 w2).trans ?_
    rw [← mul_add, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hl3)) hB
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two A.coe_nonneg)).1 key

/-- The `L¹` norm of a dilated regularisation. -/
private theorem integral_abs_smth_smul_le {F : ℂ × ℂ → ℝ} (hF : Integrable F) {ε l : ℝ}
    (hε : 0 < ε) (hl0 : 0 < l) (hl4 : (l ^ 4)⁻¹ ≤ 2) :
    ∫ z in ball (0 : ℂ × ℂ) 1, |smth ε F (l • z)| ≤ 2 * ∫ t, |F t| := by
  have hwi' : IntegrableOn (fun z ↦ smth ε F (l • z)) (ball (0 : ℂ × ℂ) 1) :=
    (((contDiff_smth hε hF).continuous.comp (continuous_id.const_smul l)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hI : 0 ≤ ∫ t, |F t| := integral_nonneg fun _ ↦ abs_nonneg _
  have key : ∫⁻ z in ball (0 : ℂ × ℂ) 1, ‖smth ε F (l • z)‖ₑ ≤ ENNReal.ofReal (2 * ∫ t, |F t|) := by
    have h1 : ∀ z, ‖smth ε F (l • z)‖ₑ ≤ ∫⁻ t, ‖F t‖ₑ * ENNReal.ofReal (bump ε (t - l • z)) := by
      intro z
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
      rw [eNorm_mul, Real.eNorm_of_nonneg (bump_nonneg hε _)]
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono h1).trans ?_)
    rw [lintegral_lintegral_swap]
    · have h2 : ∀ t, ∫⁻ z : ℂ × ℂ, ‖F t‖ₑ * ENNReal.ofReal (bump ε (t - l • z))
          ≤ ‖F t‖ₑ * 2 := by
        intro t
        rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_bump_sub_smul hε hl0]
        refine mul_le_mul_right ?_ _
        exact (ENNReal.ofReal_le_ofReal (hl4)).trans_eq (by simp)
      refine (lintegral_mono h2).trans_eq ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofNat_ne_top, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, mul_comm]
      congr 1
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hF]
      rfl
    · refine hF.aestronglyMeasurable.comp_snd.eNorm.mul ?_
      exact (ENNReal.measurable_ofReal.comp ((continuous_bump ε).comp
        (continuous_snd.sub (continuous_fst.const_smul l))).measurable).aemeasurable
  have h3 := ofReal_integral_norm_eq_lintegral_eNorm (hwi')
  rw [← h3] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hI)).1 key

/-! ### Global potential and limit -/

/-- Slices with bounded mass near the circle and finite Blaschke mass satisfy the condition of the
global potential. -/
private theorem lintegral_weight_slices_lt_top {κ : Kernel ℂ ℂ} (hk : ZB.IsSliceKernel κ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {M A : ℝ≥0}
    (hm : ∀ᵐ w ∂volume.restrict (annulus ρ), κ w ZB.disc ≤ M)
    (hb : (∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ w) ≤ A) :
    ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ 2) ∂κ w < (⊤ : ℝ≥0∞) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (4 / (1 - ρ))
  have hle : ∀ᵐ w ∂volume.restrict ZB.disc, ∫⁻ a, ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ 2) ∂κ w
      ≤ c * (∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ w) + M := by
    have hm' := (ae_restrict_iff' (isOpen_annulus ρ).measurableSet).1 hm
    filter_upwards [ae_restrict_of_ae hm', ae_restrict_mem (measurableSet_ball
      (x := (0 : ℂ)) (ε := 1))] with w hw hwd0
    have hwd : ‖w‖ < 1 := mem_ball_zero_iff.1 hwd0
    have hae : ∀ᵐ a ∂κ w, a ∈ ZB.disc := mem_ae_iff.2 (hk.measure_compl w)
    have hsq : ∀ a : ℂ, ‖a‖ < 1 → (1 - ‖a‖ ^ 2) ^ 2 ≤ 1 ∧ (1 - ‖a‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖a‖) := by
      intro a ha
      have h0 := norm_nonneg a
      have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
      refine ⟨pow_le_one₀ h1 (by nlinarith), ?_⟩
      have h2 : (1 - ‖a‖ ^ 2) ^ 2 = (1 - ‖a‖) ^ 2 * (1 + ‖a‖) ^ 2 := by ring
      have h3 : (1 + ‖a‖) ^ 2 ≤ 4 := by nlinarith
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 - ‖a‖))]
    by_cases hwρ : ρ < ‖w‖
    · refine le_add_of_le_right ?_
      refine le_trans ?_ (hw ⟨hwρ, hwd⟩)
      refine (lintegral_mono_ae (g := fun _ ↦ 1) (hae.mono fun a ha ↦ ?_)).trans_eq ?_
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hsq a (mem_ball_zero_iff.1 ha)).1
      · rw [lintegral_one, ← measure_inter_conull (s := univ) (hk.measure_compl w), univ_inter]
    · refine le_add_of_le_left ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with a ha0
      have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 ha0
      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_four (by linarith))]
      refine ENNReal.ofReal_le_ofReal ((hsq a ha).2.trans ?_)
      have hmin : (1 - ρ) * (1 - ‖a‖) ≤ min (1 - ‖a‖) (1 - ‖w‖) := by
        refine le_min (mul_le_of_le_one_left (by linarith) (by linarith)) ?_
        have h1 : (1 - ρ) * (1 - ‖a‖) ≤ 1 - ρ :=
          mul_le_of_le_one_right (by linarith) (by linarith [norm_nonneg a])
        linarith [not_lt.1 hwρ]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hb.trans_lt ENNReal.coe_lt_top), ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top⟩

/-- A locally uniform limit of real parts of holomorphic functions is weakly pluriharmonic. -/
private theorem integral_lim_re_mul_dz_dzbar_eq_zero {G : ℕ → ℂ × ℂ → ℂ} {h : ℂ × ℂ → ℝ}
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hunif : ∀ ρ < (1 : ℝ), TendstoUniformlyOn (fun n z ↦ (G n z).re) h atTop (closedBall 0 ρ))
    (j k : Fin 2) (ψ : 𝓓(ZB.bidisc, ℂ)) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : tsupport (ZB.dz j (ZB.dzbar k ψ)) ⊆ closedBall 0 ρ) :
    ∫ z, (h z : ℂ) * ZB.dz j (ZB.dzbar k ψ) z = 0 := by
  set D : ℂ × ℂ → ℂ := ZB.dz j (ZB.dzbar k ψ)
  have hDc : Continuous D := (ZB.testDz j (ZB.testDzbar k ψ)).continuous
  have hDs : HasCompactSupport D := (ZB.testDz j (ZB.testDzbar k ψ)).hasCompactSupport
  have hD0 : ∀ z ∉ closedBall (0 : ℂ × ℂ) ρ, D z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hc ↦ hz (hρ hc)
  have hDi : Integrable D := hDc.integrable_of_hasCompactSupport hDs
  have hprodi : ∀ f : ℂ × ℂ → ℝ, ContinuousOn f (closedBall 0 ρ) →
      Integrable fun z ↦ (f z : ℂ) * D z := fun f hf ↦
    (((Complex.continuous_ofReal.comp_continuousOn hf).mul
      hDc.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
      ).integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [hD0 z hz]
  have hGcont : ∀ n, ContinuousOn (fun z ↦ (G n z).re) (closedBall 0 ρ) := fun n ↦
    Complex.continuous_re.comp_continuousOn
      ((hG n).continuousOn.mono (closedBall_subset_ball hρ1))
  have hhc : ContinuousOn h (closedBall 0 ρ) :=
    (hunif ρ hρ1).continuousOn (Eventually.of_forall hGcont).frequently
  have htend : Tendsto (fun m ↦ ∫ z, ((G m z).re : ℂ) * D z) atTop
      (𝓝 (∫ z, (h z : ℂ) * D z)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set I : ℝ := ∫ z, ‖D z‖ with hI
    have : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
    have hη' : 0 < η / (I + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (hunif ρ hρ1) _ hη')
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm, ← integral_sub (hprodi _ (hGcont (m))) (hprodi _ hhc)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hDi.norm.const_mul (η / (I + 1)))
      (ae_of_all _ fun z ↦ ?_)) ?_
    · rw [← sub_mul, norm_mul]
      by_cases hz : z ∈ closedBall (0 : ℂ × ℂ) ρ
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm]
        exact (hN m hm z hz).le
      · rw [hD0 z hz, norm_zero, mul_zero, mul_zero]
    · rw [integral_const_mul, ← hI, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have hz : ∀ m, ∫ z, ((G m z).re : ℂ) * D z = 0 := fun m ↦
    integral_re_mul_dz_dzbar_eq_zero (hG (m)) j k ψ
  simp only [hz] at htend
  exact (tendsto_nhds_unique htend tendsto_const_nhds)

/-- The limit of the regularised solutions solves the equation. -/
private theorem coeff_eq_of_limit {Θ : ZB.ClosedPositiveCurrent} {w h : ℂ × ℂ → ℝ}
    (hw : ZB.IsSolution Θ w) (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ)))
    {G : ℕ → ℂ × ℂ → ℂ} (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hunif : ∀ ρ < (1 : ℝ), TendstoUniformlyOn (fun n z ↦ (G n z).re) h atTop (closedBall 0 ρ))
    (c : ℝ) (j k : Fin 2) (ψ : 𝓓(ZB.bidisc, ℂ)) :
    Θ.coeff j k ψ = ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), ((w z + h z - c : ℝ) : ℂ)
      * ZB.dz j (ZB.dzbar k ψ) z := by
  set F : ℂ × ℂ → ℝ := (ZB.bidisc : Set (ℂ × ℂ)).indicator w with hFdef
  have hF : Integrable F := integrable_indicator_bidisc hwi
  have hbid : (ZB.bidisc : Set (ℂ × ℂ)) = ball 0 1 := ball_eq_bidisc.symm
  have hhc : ∀ ρ' < (1 : ℝ), ContinuousOn h (closedBall 0 ρ') := fun ρ' hρ' ↦
    (hunif ρ' hρ').continuousOn (Eventually.of_forall (fun k ↦
      Complex.continuous_re.comp_continuousOn
        ((hG k).continuousOn.mono (closedBall_subset_ball hρ'))) |>.frequently)
  set D : ℂ × ℂ → ℂ := ZB.dz j (ZB.dzbar k ψ) with hD
  have hDc : Continuous D := (ZB.testDz j (ZB.testDzbar k ψ)).continuous
  have hDs : HasCompactSupport D := (ZB.testDz j (ZB.testDzbar k ψ)).hasCompactSupport
  have hDt : tsupport D ⊆ ball 0 1 :=
    hbid ▸ (ZB.testDz j (ZB.testDzbar k ψ)).tsupport_subset
  obtain ⟨ρ', ⟨-, hρ'1⟩, hρ'⟩ := exists_pos_lt_subset_ball one_pos
    hDs.isCompact.isClosed hDt
  have hρ'c : tsupport D ⊆ closedBall 0 ρ' := hρ'.trans ball_subset_closedBall
  have hD0 : ∀ z ∉ closedBall (0 : ℂ × ℂ) ρ', D z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hc ↦ hz (hρ'c hc)
  have hDi : Integrable D := hDc.integrable_of_hasCompactSupport hDs
  have hprodi : ∀ f : ℂ × ℂ → ℝ, ContinuousOn f (closedBall 0 ρ') →
      Integrable fun z ↦ (f z : ℂ) * D z := by
    intro f hf
    have h1 : IntegrableOn (fun z ↦ (f z : ℂ) * D z) (closedBall 0 ρ') :=
      ((Complex.continuous_ofReal.comp_continuousOn hf).mul
        hDc.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    exact h1.integrable_of_forall_notMem_eq_zero fun z hz ↦ by rw [hD0 z hz, mul_zero]
  have hh0 : ∫ z, (h z : ℂ) * D z = 0 :=
    integral_lim_re_mul_dz_dzbar_eq_zero hG hunif j k ψ hρ'1
      (hρ'.trans ball_subset_closedBall)
  have hone : ∫ z, D z = 0 := by
    have h1 := integral_re_mul_dz_dzbar_eq_zero (G := fun _ ↦ 1)
      (differentiableOn_const _) j k ψ
    simpa only [Complex.one_re, Complex.ofReal_one, one_mul, ← hD] using h1
  have hw1 : ∫ z, (w z : ℂ) * D z = Θ.coeff j k ψ := by
    rw [hw.coeff_eq j k ψ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [hbid] at hz
      rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hz (hDt hc), mul_zero]).symm
  have hwi2 : Integrable fun z ↦ (w z : ℂ) * D z := by
    have h1 : Integrable fun z ↦ (F z : ℂ) * D z := by
      obtain ⟨B, hB'⟩ := hDc.bounded_above_of_compact_support hDs
      exact hF.ofReal.mul_bdd (c := B) hDc.aestronglyMeasurable (ae_of_all _ hB')
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ (ZB.bidisc : Set (ℂ × ℂ))
    · simp only [hFdef, indicator_of_mem hz]
    · have : D z = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦ hz (hbid ▸ hDt hc)
      simp only [this, mul_zero]
  have hsplit : ∫ z, ((w z + h z - c : ℝ) : ℂ) * D z = Θ.coeff j k ψ := by
    have e : (fun z ↦ ((w z + h z - c : ℝ) : ℂ) * D z)
        = fun z ↦ (w z : ℂ) * D z + (h z : ℂ) * D z - (c : ℂ) * D z := by
      funext z
      simp only [Complex.ofReal_sub, Complex.ofReal_add]
      ring
    have i12 : Integrable fun z ↦ (w z : ℂ) * D z + (h z : ℂ) * D z :=
      hwi2.add (hprodi _ (hhc ρ' hρ'1))
    rw [e, integral_sub i12 (hDi.const_mul _), integral_add hwi2 (hprodi _ (hhc ρ' hρ'1)),
      integral_const_mul, hw1, hh0, hone, mul_zero, add_zero, sub_zero]
  rw [← hsplit]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    rw [hbid] at hz
    rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hz (hDt hc), mul_zero]).symm

/-! ### Lemma 2.6 -/

/-- The bound of the slice masses on a corner of the bidisc, as a bound on the product of two
annuli and on each annulus. -/
private theorem ae_mass_annulus {κ₁ κ₂ : Kernel ℂ ℂ} {r ρ : ℝ} {M : ℝ≥0} (hrρ : r ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hmass : ∀ᵐ z ∂volume.restrict (COC.corner r), κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) :
    (∀ᵐ z ∂(volume.restrict (annulus ρ)).prod (volume.restrict (annulus ρ)),
        κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) ∧
      (∀ᵐ w ∂volume.restrict (annulus ρ), κ₁ w ZB.disc ≤ M) ∧
        ∀ᵐ w ∂volume.restrict (annulus ρ), κ₂ w ZB.disc ≤ M := by
  have hAno : IsOpen (annulus ρ) := isOpen_annulus ρ
  have hAne : (annulus ρ).Nonempty := by
    refine ⟨(((ρ + 1) / 2 : ℝ) : ℂ), ?_⟩
    simp only [annulus, mem_ofPred_eq, Complex.norm_real]
    rw [Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have : (ae (volume.restrict (annulus ρ))).NeBot :=
    ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero]
      exact (hAno.measure_pos volume hAne).ne')
  have hprod : ∀ᵐ z ∂(volume.restrict (annulus ρ)).prod (volume.restrict (annulus ρ)),
      κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ae_restrict_of_ae_restrict_of_subset ?_ hmass
    rintro z ⟨h1, h2⟩
    exact ⟨hrρ.trans_lt h1.1, h1.2, hrρ.trans_lt h2.1, h2.2⟩
  refine ⟨hprod, ?_, ?_⟩
  · have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hprod)
    filter_upwards [h] with w hw
    obtain ⟨_, hz⟩ := hw.exists
    exact le_trans (le_self_add) hz
  · filter_upwards [Measure.ae_ae_of_ae_prod hprod] with w hw
    obtain ⟨_, hz⟩ := hw.exists
    exact le_trans (le_add_self) hz

/-- Fatou's lemma: an almost everywhere limit of functions with `L¹` norm at most `K` is almost
everywhere strongly measurable and has `L¹` norm at most `K`. -/
private theorem lintegral_enorm_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {u : α → ℝ} {K : ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hK : ∀ n, ∫ z, |f n z| ∂μ ≤ K)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun n ↦ f n z) atTop (𝓝 (u z))) :
    AEStronglyMeasurable u μ ∧ ∫⁻ z, ‖u z‖ₑ ∂μ ≤ ENNReal.ofReal K := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).aestronglyMeasurable) hlim, ?_⟩
  have h1 : ∫⁻ z, ‖u z‖ₑ ∂μ = ∫⁻ z, liminf (fun n ↦ ‖f n z‖ₑ) atTop ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with z hz
    exact hz.eNorm.liminf_eq.symm
  rw [h1]
  refine (lintegral_liminf_le' fun n ↦ (hf n).aestronglyMeasurable.eNorm).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
  exact (le_of_eq (ofReal_integral_norm_eq_lintegral_eNorm (hf n)).symm).trans
    (ENNReal.ofReal_le_ofReal (hK n))

/-- Lemma K' applied to the solutions of the regularised equations: a subsequence of `vₙ - c`
converges to a negative solution of the equation of `Θ`. -/
private theorem exists_solution_of_regul {Θ : ZB.ClosedPositiveCurrent} {w : ℂ × ℂ → ℝ}
    (hw : ZB.IsSolution Θ w) (hwi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) (hl0 : ∀ n, 0 < 1 - 2 * ε n)
    (hl4 : ∀ n, ((1 - 2 * ε n) ^ 4)⁻¹ ≤ 2) {c K : ℝ} (hc0 : 0 ≤ c)
    {v : ℕ → ℂ × ℂ → ℝ} {G : ℕ → ℂ × ℂ → ℂ} (hvc : ∀ n, ContinuousOn (v n) (closedBall 0 1))
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hvG : ∀ n, ∀ z ∈ ball (0 : ℂ × ℂ) 1, v n z = regul w (ε n) (1 - 2 * ε n) z + (G n z).re)
    (hvle : ∀ n, ∀ z ∈ ball (0 : ℂ × ℂ) 1, v n z ≤ c)
    (hvint : ∀ n, ∫ z in ball (0 : ℂ × ℂ) 1, (c - v n z) ≤ K) :
    ∃ u, ZB.IsSolution Θ u ∧ (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
      ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ ENNReal.ofReal K := by
  set F : ℂ × ℂ → ℝ := (ZB.bidisc : Set (ℂ × ℂ)).indicator w
  have hF : Integrable F := integrable_indicator_bidisc hwi
  set l : ℕ → ℝ := fun n ↦ 1 - 2 * ε n
  set wn : ℕ → ℂ × ℂ → ℝ := fun n ↦ regul w (ε n) (l n)
  have hws : ∀ n, ContDiff ℝ ∞ (wn n) := fun n ↦ contDiff_regul hwi (hε n) (l n)
  -- the `L¹` norms
  have hvi : ∀ n, IntegrableOn (v n) (ball 0 1) := fun n ↦
    ((hvc n).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hwi' : ∀ n, IntegrableOn (wn n) (ball 0 1) := fun n ↦
    ((hws n).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hwL : ∀ n, ∫ z in ball (0 : ℂ × ℂ) 1, |wn n z| ≤ 2 * ∫ t, |F t| := fun n ↦
    integral_abs_smth_smul_le hF (hε n) (hl0 n) (hl4 n)
  have hcv : ∀ n, ∫ z in ball (0 : ℂ × ℂ) 1, |v n z - c| ≤ K := by
    intro n
    have : ∫ z in ball (0 : ℂ × ℂ) 1, |v n z - c| = ∫ z in ball (0 : ℂ × ℂ) 1, (c - v n z) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hvle n z hz))]
    rw [this]
    exact hvint n
  -- Lemma K'
  set V : ℝ := volume.real (ball (0 : ℂ × ℂ) 1)
  have hre : ∀ n, EqOn (fun z ↦ (G n z).re) (fun z ↦ v n z - wn n z) (ball 0 1) := by
    intro n z hz
    have := hvG n z hz
    dsimp only
    linarith
  have hGi : ∀ n, IntegrableOn (fun z ↦ (G n z).re) (ball 0 1) := fun n ↦
    IntegrableOn.congr_fun (Integrable.sub (hvi n) (hwi' n)) (hre n).symm measurableSet_ball
  have hGK : ∀ n, ∫ t in ball (0 : ℂ × ℂ) 1, |(G n t).re| ≤ K + c * V + 2 * ∫ t, |F t| := by
    intro n
    have i1 : IntegrableOn (fun z ↦ |v n z - c|) (ball (0 : ℂ × ℂ) 1) :=
      (Integrable.sub (hvi n) (integrableOn_const measure_ball_lt_top.ne)).abs
    have i2 : IntegrableOn (fun _ : ℂ × ℂ ↦ c) (ball (0 : ℂ × ℂ) 1) :=
      integrableOn_const measure_ball_lt_top.ne
    have i3 : IntegrableOn (fun z ↦ |wn n z|) (ball (0 : ℂ × ℂ) 1) := Integrable.abs (hwi' n)
    have h : ∫ t in ball (0 : ℂ × ℂ) 1, |(G n t).re|
        ≤ ∫ t in ball (0 : ℂ × ℂ) 1, (|v n t - c| + c + |wn n t|) := by
      refine setIntegral_mono_on (Integrable.abs (hGi n)) ((i1.add i2).add i3)
        measurableSet_ball fun t ht ↦ ?_
      rw [show (G n t).re = v n t - wn n t from hre n ht,
        show v n t - wn n t = (v n t - c) + c + -wn n t by ring]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) (abs_neg _).le)
      rw [abs_of_nonneg hc0]
    have i12 : IntegrableOn (fun t ↦ |v n t - c| + c) (ball (0 : ℂ × ℂ) 1) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h.trans (add_le_add (add_le_add (hcv n) le_rfl) (hwL n))
  obtain ⟨φ, hφ, h, hunif⟩ := exists_subseq_tendstoUniformlyOn
    (F := fun n z ↦ (G n z).re)
    (fun n δ x hδ hx ↦ re_eq_integral_bump (hG n) hδ hx) hGi hGK
  -- the limit
  have hpt : ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun k ↦ (G (φ k) z).re) atTop (𝓝 (h z)) := by
    intro z hz
    exact (hunif ‖z‖ (mem_ball_zero_iff.1 hz)).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  set u : ℂ × ℂ → ℝ := fun z ↦ w z + h z - c
  have hlim : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) 1),
      Tendsto (fun k ↦ v (φ k) z - c) atTop (𝓝 (u z)) := by
    filter_upwards [ae_tendsto_smth hF hε hε0, ae_restrict_mem measurableSet_ball] with z hz hzb
    have hFz : F z = w z := indicator_of_mem (ball_eq_bidisc ▸ hzb) _
    rw [hFz] at hz
    have h1 := ((hz.comp hφ.tendsto_atTop).add (hpt z hzb)).sub_const c
    refine h1.congr fun k ↦ ?_
    rw [hvG (φ k) z hzb]
    rfl
  obtain ⟨hum, huK⟩ := lintegral_enorm_le_of_tendsto
    (μ := volume.restrict (ball (0 : ℂ × ℂ) 1)) (f := fun k z ↦ v (φ k) z - c)
    (fun k ↦ Integrable.sub (hvi (φ k)) (integrableOn_const measure_ball_lt_top.ne))
    (fun k ↦ hcv (φ k)) hlim
  have hui : IntegrableOn u (ball (0 : ℂ × ℂ) 1) :=
    ⟨hum, huK.trans_lt ENNReal.ofReal_lt_top⟩
  have hbid : (ZB.bidisc : Set (ℂ × ℂ)) = ball 0 1 := ball_eq_bidisc.symm
  refine ⟨u, ⟨?_, fun j k ψ ↦ ?_⟩, ?_, ?_⟩
  · rw [hbid]
    exact hui.locallyIntegrableOn
  · -- the equation
    exact coeff_eq_of_limit hw hwi (fun m ↦ hG (φ m)) hunif c j k ψ
  · rw [hbid]
    filter_upwards [hlim, ae_restrict_mem measurableSet_ball] with z hz hzb
    exact le_of_tendsto' hz fun k ↦ sub_nonpos.2 (hvle (φ k) z hzb)
  · rw [hbid]
    exact huK

/-- **Lemma 2.6**: Rudin's theorem with bounds, for currents. The constant is absolute. -/
theorem lemma2_6 : ∃ C : ℝ≥0, ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ) (r : ℝ)
    (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → r < 1 → VanishesOn Θ (COC.corner r) →
      (∀ᵐ z ∂volume.restrict (COC.corner r), κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) →
        blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
          (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
            ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A) := by
  refine ⟨12, fun Θ κ₁ κ₂ r M A hκ hr hvan hmass hA ↦ ?_⟩
  set ρ : ℝ := max r (1 / 2)
  have hρ1 : ρ < 1 := max_lt hr (by norm_num)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨hprod, h₁, h₂⟩ := ae_mass_annulus (le_max_left _ _) hρ0.le hρ1 hmass
  -- a global potential
  set B₁ := ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ₁ w
  set B₂ := ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ₂ w
  have hB : B₁ + B₂ ≤ A := by
    refine le_trans (add_le_add le_rfl (le_of_eq ?_)) hA
    refine lintegral_congr fun w ↦ lintegral_congr fun a ↦ ?_
    rw [min_comm]
  obtain ⟨w, hw, hwi⟩ := (ZB.theorem24 hκ).2 (ENNReal.add_lt_top.2
    ⟨lintegral_weight_slices_lt_top hκ.left hρ0.le hρ1 h₁ (le_self_add.trans hB),
      lintegral_weight_slices_lt_top hκ.right hρ0.le hρ1 h₂ (le_add_self.trans hB)⟩)
  -- the regularisations
  set ε : ℕ → ℝ := fun n ↦ (1 - ρ) / (40 * ((n : ℝ) + 1)) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ div_pos (by linarith) (by positivity)
  have hεb : ∀ n, ε n ≤ (1 - ρ) / 40 := fun n ↦ by
    refine div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h' := h.const_mul ((1 - ρ) / 40)
    rw [mul_zero] at h'
    refine h'.congr fun n ↦ ?_
    simp only [hεdef]
    field_simp
  set l : ℕ → ℝ := fun n ↦ 1 - 2 * ε n with hldef
  have hl : ∀ n, 39 / 40 ≤ l n := fun n ↦ by
    have := hεb n
    have : (1 : ℝ) / 2 ≤ ρ := le_max_right _ _
    simp only [hldef]; linarith
  have hl0 : ∀ n, 0 < l n := fun n ↦ lt_of_lt_of_le (by norm_num) (hl n)
  have hl3 : ∀ n, (l n ^ 3)⁻¹ ≤ 2 := fun n ↦ by
    refine inv_le_of_inv_le₀ two_pos ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (hl n) 3)
    norm_num
  have hl4 : ∀ n, (l n ^ 4)⁻¹ ≤ 2 := fun n ↦ by
    refine inv_le_of_inv_le₀ two_pos ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (hl n) 4)
    norm_num
  have hl1 : ∀ n, l n + 2 * ε n = 1 := fun n ↦ by simp only [hldef]; ring
  set wn : ℕ → ℂ × ℂ → ℝ := fun n ↦ regul w (ε n) (l n)
  have hws : ∀ n, ContDiff ℝ ∞ (wn n) := fun n ↦ contDiff_regul hwi (hε n) (l n)
  have hnn := fun n z hz ↦ (leviCoeff_regul_diag hκ hw hwi (hε n) (hl0 n) (hl1 n) z hz).1
  -- the solutions of the regularised equations
  have hsol := fun n ↦ exists_solution_le (hws n) (M := (M : ℝ)) (A := 2 * (A : ℝ))
    (fun z hz ↦ (hnn n z (mem_closedBall_zero_iff.1 hz)).1)
    (fun z hz ↦ (hnn n z (mem_closedBall_zero_iff.1 hz)).2)
    (leviCoeff_regul_torus hw hwi (hε n) (hl0 n) (hl1 n) (le_max_left _ _) (hεb n) hvan)
    (slice_mass_regul hκ hw hwi (hε n) (hl0 n) (hl1 n) (hεb n) hprod)
    (blaschke_regul hκ hw hwi (hε n) (hl0 n) (hl1 n) (hl3 n) hB)
  choose v G hvc hG hvG hvle hvint using hsol
  set c : ℝ := 2 * Real.log 2 / π * M
  have hc0 : 0 ≤ c := mul_nonneg (div_nonneg (mul_nonneg zero_le_two
    (Real.log_nonneg one_le_two)) Real.pi_pos.le) M.coe_nonneg
  set K : ℝ := (4 * π * Real.log 2 + π) * M + 4 * (2 * (A : ℝ)) with hK
  have hKC : K ≤ 12 * ((M : ℝ) + A) := by
    have h1 : 4 * π * Real.log 2 + π ≤ 12 := by
      have h2 := Real.pi_lt_d4
      have h3 := Real.log_two_lt_d9
      have h4 : π * Real.log 2 ≤ 3.1416 * 0.6931471808 :=
        mul_le_mul h2.le h3.le (Real.log_nonneg one_le_two) (by norm_num)
      nlinarith
    have := mul_le_mul_of_nonneg_right h1 M.coe_nonneg
    have := A.coe_nonneg
    rw [hK]; linarith
  obtain ⟨u, hu, huneg, huK⟩ := exists_solution_of_regul hw hwi hε hε0 hl0 hl4 hc0 hvc hG hvG
    hvle hvint
  refine ⟨u, hu, huneg, huK.trans ((ENNReal.ofReal_le_ofReal hKC).trans_eq ?_)⟩
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add M.coe_nonneg A.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  simp

end Tesi.Bounded

