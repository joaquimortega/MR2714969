/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Basic

/-!
# M03 (part 1): one-dimensional power integrals, layer cake, `L^p` duality

Blueprint: `blueprint/M03_Maximal.md`, §§1–3.

* `ENNReal`-valued integrals of `t ^ s` over `(0, b)` and `(d, ∞)`: `lintegral_Ioo_rpow_eq_top`
  here; `lintegral_Ioo_rpow` and `lintegral_Ioi_rpow` are in `Basic.lean` (M00, same namespace
  `BrOC.Harmonic`; shared with the module file `Foundations/Radial.lean`).  The antitonicity of
  `x ↦ x ^ z` on `ℝ≥0∞` for `z ≤ 0` is `BrOC.ennreal_rpow_le_rpow_of_nonpos` (M00, `Basic.lean`,
  shared with the module files of M07, M10, M11).
* The layer cake formula `∫ f^q = ∫₀^∞ q t^{q-1} μ{f > t} dt` for `ℝ≥0∞`-valued `f` (Mathlib has it
  only for real-valued `f`): `rpow_eq_lintegral_indicator`, `lintegral_rpow_eq_lintegral_meas_lt`.
* `L^p` duality for `ℝ≥0∞`-valued functions, in the form "a bound on all pairings bounds the norm"
  (`lintegral_rpow_le_of_forall_lintegral_mul_le`).

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC.Harmonic

/-! ## §1. `ENNReal` powers and one-dimensional power integrals -/

/-- `∫_0^b t^s dt = ∞` for `b > 0` and `s ≤ -1`.  (M10 has the same fact with the integrand
`ENNReal.ofReal t ^ s`: `BrOC.lintegral_Ioo_zero_ofReal_rpow_eq_top`, `Ball/Green.lean`.) -/
theorem lintegral_Ioo_rpow_eq_top {b s : ℝ} (hb : 0 < b) (hs : s ≤ -1) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) = ∞ := by
  by_contra hne
  have hlt : ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) < ∞ := lt_top_iff_ne_top.2 hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun t : ℝ ↦ t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le s
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ s) (Ioo 0 b) :=
    ⟨(measurable_id.pow_const s).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 hlt⟩
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hb).1 hint
  linarith

/-! ## §2. Layer cake for `ℝ≥0∞`-valued functions -/

/-- The weighted integral `∫_0^b q t^{q-1} dt = b^q`. -/
private theorem lintegral_Ioo_weight {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (q * t ^ (q - 1)) = ENNReal.ofReal (b ^ q) := by
  have h1 : ∀ t : ℝ, ENNReal.ofReal (q * t ^ (q - 1)) =
      ENNReal.ofReal q * ENNReal.ofReal (t ^ (q - 1)) := fun t ↦ ENNReal.ofReal_mul hq.le
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioo_rpow hb (by linarith : -1 < q - 1), ← ENNReal.ofReal_mul hq.le]
  congr 1
  rw [sub_add_cancel]
  field_simp

/-- The pointwise layer cake identity: `a ^ q = ∫_0^∞ q t^{q-1} 1_{t < a} dt` for `a : ℝ≥0∞`,
`q > 0` (both sides are `∞` when `a = ∞`). -/
theorem rpow_eq_lintegral_indicator {q : ℝ} (hq : 0 < q) (a : ℝ≥0∞) :
    a ^ q = ∫⁻ t in Ioi 0,
      {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t := by
  have hmeas : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  by_cases ha : a = ∞
  · subst ha
    rw [ENNReal.top_rpow_of_pos hq]
    symm
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hset : {t : ℝ | ENNReal.ofReal t < ∞} ∩ Ioi 0 = Ioi 0 := by
      ext t; simp
    rw [hset]
    calc (r : ℝ≥0∞) = ENNReal.ofReal (((r : ℝ) ^ (1 / q)) ^ q) := by
          rw [← Real.rpow_mul r.coe_nonneg, one_div_mul_cancel hq.ne', Real.rpow_one,
            ENNReal.ofReal_coe_nnreal]
      _ = ∫⁻ t in Ioo 0 ((r : ℝ) ^ (1 / q)), ENNReal.ofReal (q * t ^ (q - 1)) :=
          (lintegral_Ioo_weight hq (Real.rpow_nonneg r.coe_nonneg _)).symm
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  · have hset : {t : ℝ | ENNReal.ofReal t < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).2 h1, h2⟩
    rw [hset, lintegral_Ioo_weight hq ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le, ENNReal.ofReal_toReal ha]

/-- The truncated power integral `∫_0^∞ t^{q-1} 1_{t < b} dt = b^q / q` for `b : ℝ≥0∞`, `q > 0`
(a restatement of `rpow_eq_lintegral_indicator` with the constant `q` pulled out). -/
theorem lintegral_Ioi_indicator_rpow {q : ℝ} (hq : 0 < q) (b : ℝ≥0∞) :
    ∫⁻ t in Ioi 0,
        {t : ℝ | ENNReal.ofReal t < b}.indicator (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t =
      ENNReal.ofReal q⁻¹ * b ^ q := by
  have h1 := rpow_eq_lintegral_indicator hq b
  have h2 : ∀ t : ℝ, {t : ℝ | ENNReal.ofReal t < b}.indicator
        (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t =
      ENNReal.ofReal q * {t : ℝ | ENNReal.ofReal t < b}.indicator
        (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t := by
    intro t
    by_cases ht : t ∈ {t : ℝ | ENNReal.ofReal t < b}
    · rw [indicator_of_mem ht, indicator_of_mem ht, ENNReal.ofReal_mul hq.le]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  simp_rw [h2] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  rw [h1, ENNReal.ofReal_inv_of_pos hq, ENNReal.inv_mul_cancel_left
    (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top]

/-- The layer cake formula for an `ℝ≥0∞`-valued measurable function and the power `q > 0`:
`∫ f^q dμ = ∫_0^∞ q t^{q-1} μ{f > t} dt`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, f x ^ q ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (q * t ^ (q - 1)) * μ {x | ENNReal.ofReal t < f x} := by
  have hw : Measurable fun t : ℝ ↦ ENNReal.ofReal (q * t ^ (q - 1)) := by fun_prop
  have h1 : ∀ x, f x ^ q = ∫⁻ t in Ioi 0,
      {t : ℝ | ENNReal.ofReal t < f x}.indicator (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t :=
    fun x ↦ rpow_eq_lintegral_indicator hq (f x)
  simp_rw [h1]
  have hmeasS : MeasurableSet {z : α × ℝ | ENNReal.ofReal z.2 < f z.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  have hmeas : Measurable (Function.uncurry fun (x : α) (t : ℝ) ↦
      {t : ℝ | ENNReal.ofReal t < f x}.indicator
        (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t) := by
    have : (Function.uncurry fun (x : α) (t : ℝ) ↦
        {t : ℝ | ENNReal.ofReal t < f x}.indicator
          (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t) =
        {z : α × ℝ | ENNReal.ofReal z.2 < f z.1}.indicator
          (fun z ↦ ENNReal.ofReal (q * z.2 ^ (q - 1))) := by
      ext ⟨x, t⟩
      simp [Set.indicator_apply]
    rw [this]
    exact (hw.comp measurable_snd).indicator hmeasS
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hmt : MeasurableSet {x | ENNReal.ofReal t < f x} := measurableSet_lt measurable_const hf
  calc ∫⁻ x, {t : ℝ | ENNReal.ofReal t < f x}.indicator
        (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t ∂μ
      = ∫⁻ x, {x | ENNReal.ofReal t < f x}.indicator
          (fun _ ↦ ENNReal.ofReal (q * t ^ (q - 1))) x ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        simp [Set.indicator_apply]
    _ = _ := by rw [lintegral_indicator_const hmt]

/-! ## §3. `L^p` duality for `ℝ≥0∞`-valued functions -/

/-- The truncations `1_{S_k} min(h, k)` (`S_k = spanningSets μ k`) increase to `h`. -/
private theorem iSup_indicator_spanningSets_min {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (h : α → ℝ≥0∞) (x : α) :
    ⨆ k : ℕ, (spanningSets μ k).indicator (fun x ↦ min (h x) (k : ℝ≥0∞)) x = h x := by
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · by_cases hx : x ∈ spanningSets μ k
    · rw [indicator_of_mem hx]; exact min_le_left _ _
    · rw [indicator_of_notMem hx]; exact zero_le
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, x ∈ spanningSets μ k₀ := by
    have : x ∈ ⋃ k, spanningSets μ k := by rw [iUnion_spanningSets]; trivial
    exact Set.mem_iUnion.1 this
  have h1 : h x = ⨆ k : ℕ, min (h x) (k : ℝ≥0∞) := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]
    exact (inf_top_eq (h x)).symm
  rw [h1]
  refine iSup_le fun k ↦ ?_
  have hxm : x ∈ spanningSets μ (max k k₀) := monotone_spanningSets μ (le_max_right _ _) hk₀
  calc min (h x) (k : ℝ≥0∞) ≤ min (h x) ((max k k₀ : ℕ) : ℝ≥0∞) :=
        min_le_min le_rfl (by exact_mod_cast le_max_left _ _)
    _ = (spanningSets μ (max k k₀)).indicator (fun x ↦ min (h x) ((max k k₀ : ℕ) : ℝ≥0∞)) x :=
        by rw [indicator_of_mem hxm]
    _ ≤ _ := le_iSup (fun k : ℕ ↦
        (spanningSets μ k).indicator (fun x ↦ min (h x) (k : ℝ≥0∞)) x) _

/-- If `a < ∞` and `a ≤ K a^{1/q}` with `p⁻¹ + q⁻¹ = 1` (`p, q > 0`), then `a^{1/p} ≤ K`. -/
private theorem rpow_le_of_le_mul_rpow {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hinv : p⁻¹ + q⁻¹ = 1) {a K : ℝ≥0∞} (hfin : a < ∞) (hab : a ≤ K * a ^ (1 / q)) :
    a ^ (1 / p) ≤ K := by
  by_cases h0 : a = 0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  · have hne : a ≠ ∞ := hfin.ne
    have hsplit : a = a ^ (1 / p) * a ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ h0 hne, one_div, one_div, hinv, ENNReal.rpow_one]
    have hq0' : a ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hne).ne'
    have hqt : a ^ (1 / q) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hne).ne
    have hab' : a ^ (1 / p) * a ^ (1 / q) ≤ K * a ^ (1 / q) :=
      hsplit.symm.le.trans hab
    rw [mul_comm K, mul_comm (a ^ (1 / p))] at hab'
    exact (ENNReal.mul_le_mul_iff_right hq0' hqt).1 hab'

/-- `L^p` duality, the direction needed: if `∫ h g ≤ K ‖g‖_q` for every measurable `g ≥ 0` with
`‖g‖_q < ∞`, then `‖h‖_p ≤ K` (`1/p + 1/q = 1`).  No finiteness of `‖h‖_p` is assumed: the proof
tests against truncations of `h ^ (p - 1)`. -/
theorem lintegral_rpow_le_of_forall_lintegral_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p q : ℝ} (hpq : p.HolderConjugate q) {h : α → ℝ≥0∞}
    (hh : Measurable h) {K : ℝ≥0∞}
    (H : ∀ g : α → ℝ≥0∞, Measurable g → ∫⁻ x, g x ^ q ∂μ < ∞ →
      ∫⁻ x, h x * g x ∂μ ≤ K * (∫⁻ x, g x ^ q ∂μ) ^ (1 / q)) :
    (∫⁻ x, h x ^ p ∂μ) ^ (1 / p) ≤ K := by
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < q := hpq.symm.lt
  have hpm : (p - 1) * q = p := hpq.sub_one_mul_conj
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  set hk : ℕ → α → ℝ≥0∞ :=
    fun k x ↦ (spanningSets μ k).indicator (fun x ↦ min (h x) (k : ℝ≥0∞)) x with hkdef
  have hk_meas : ∀ k, Measurable (hk k) := fun k ↦
    (hh.min measurable_const).indicator (measurableSet_spanningSets μ k)
  have hk_le : ∀ k x, hk k x ≤ h x := by
    intro k x
    by_cases hx : x ∈ spanningSets μ k
    · simp only [hkdef, indicator_of_mem hx]; exact min_le_left _ _
    · simp only [hkdef, indicator_of_notMem hx]; exact zero_le
  have hk_mono : ∀ x, Monotone fun k ↦ hk k x := by
    intro x a b hab
    by_cases hx : x ∈ spanningSets μ a
    · have hxb : x ∈ spanningSets μ b := monotone_spanningSets μ hab hx
      simp only [hkdef, indicator_of_mem hx, indicator_of_mem hxb]
      exact min_le_min le_rfl (by exact_mod_cast hab)
    · simp only [hkdef, indicator_of_notMem hx]; exact zero_le
  have hk_sup : ∀ x, ⨆ k, hk k x = h x := iSup_indicator_spanningSets_min μ h
  have hrpow_iSup : ∀ (r : ℝ), 0 < r → ∀ u : ℕ → ℝ≥0∞, (⨆ k, u k) ^ r = ⨆ k, u k ^ r :=
    fun r hr u ↦ (ENNReal.orderIsoRpow r hr).map_iSup u
  set a : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x, hk k x ^ p ∂μ
  have ha_fin : ∀ k, a k < ∞ := by
    intro k
    have hle : ∀ x, hk k x ^ p ≤ (spanningSets μ k).indicator (fun _ ↦ (k : ℝ≥0∞) ^ p) x := by
      intro x
      by_cases hx : x ∈ spanningSets μ k
      · simp only [hkdef, indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      · simp only [hkdef, indicator_of_notMem hx]
        rw [ENNReal.zero_rpow_of_pos hp0]
    calc a k ≤ ∫⁻ x, (spanningSets μ k).indicator (fun _ ↦ (k : ℝ≥0∞) ^ p) x ∂μ :=
          lintegral_mono hle
      _ = (k : ℝ≥0∞) ^ p * μ (spanningSets μ k) :=
          lintegral_indicator_const (measurableSet_spanningSets μ k) _
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le (by simp))
          (measure_spanningSets_lt_top μ k)
  have ha_le : ∀ k, (a k) ^ (1 / p) ≤ K := by
    intro k
    set g : α → ℝ≥0∞ := fun x ↦ hk k x ^ (p - 1) with hg
    have hgm : Measurable g := (hk_meas k).pow_const _
    have hgq : ∀ x, g x ^ q = hk k x ^ p := by
      intro x
      simp only [hg]
      rw [← ENNReal.rpow_mul, hpm]
    have hgint : ∫⁻ x, g x ^ q ∂μ = a k := by simp_rw [hgq]; rfl
    have hlow : a k ≤ ∫⁻ x, h x * g x ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      have : hk k x ^ p = hk k x * hk k x ^ (p - 1) := by
        have := ENNReal.rpow_add_of_nonneg (x := hk k x) 1 (p - 1) zero_le_one
          (by linarith)
        rw [ENNReal.rpow_one] at this
        rw [← this]; congr 1; ring
      rw [this]
      exact mul_le_mul' (hk_le k x) le_rfl
    have hH := H g hgm (by rw [hgint]; exact ha_fin k)
    rw [hgint] at hH
    exact rpow_le_of_le_mul_rpow hp0 (by linarith) hinv (ha_fin k) (hlow.trans hH)
  have hint : ∫⁻ x, h x ^ p ∂μ = ⨆ k, a k := by
    have hpt : ∀ x, h x ^ p = ⨆ k, hk k x ^ p := by
      intro x
      conv_lhs => rw [← hk_sup x]
      exact hrpow_iSup p hp0 _
    simp_rw [hpt]
    rw [lintegral_iSup (fun k ↦ (hk_meas k).pow_const p)]
    intro i j hij x
    exact ENNReal.rpow_le_rpow (hk_mono x hij) hp0.le
  rw [hint, hrpow_iSup _ (by positivity)]
  exact iSup_le ha_le

end BrOC.Harmonic
