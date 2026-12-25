/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Operators.ForelliRudin
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Schur's lemma and the positive operators

* `lemma26`: Lemma 2.6 of the paper (Schur's test with a weight).
* `lintegral_bKer_rpow_le`: `g ↦ ∫ b(w, ·) g(w) dm(w)` is bounded on `Lᵖ(D)`, `1 ≤ p < ∞`.
* `lintegral_pKer_rpow_le`: `g ↦ ∫ |1 - w̄ ·|⁻² g(w) dm(w)` is bounded on `Lᵖ(D)`, `1 < p < ∞`.
* `lintegral_average_rpow_le`: averages over pseudohyperbolic discs are bounded on `Lᵖ(D)`.
* `lintegral_rpow_prod_fst_le`, `lintegral_rpow_prod_snd_le`: operators acting on one of two
  variables.
* `lintegral_le_of_le_average`, `lintegral_near_rpow_le`: the two abstract steps (sub-mean value
  plus Fubini; Hölder plus Fubini twice) in the estimates of potentials, pp. 113-116.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## Lemma 2.6 -/

/-- **Lemma 2.6** (Schur), for nonnegative `f`; that `T` is bounded on `Lᵖ` with norm at most `C`
follows from `|T f| ≤ T |f|`. The second hypothesis integrates `dμ(x)`, correcting a misprint of the
paper. -/
theorem lemma26 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    {h : X → ℝ≥0∞} (hh : Measurable h) (hh0 : ∀ x, h x ≠ 0) (hh1 : ∀ x, h x ≠ ∞)
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, K x y * h y ^ q ∂μ ≤ C * h x ^ q)
    (h₂ : ∀ᵐ y ∂μ, ∫⁻ x, K x y * h x ^ p ∂μ ≤ C * h y ^ p) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ p ∂μ ≤ C ^ p * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hKx : ∀ x, Measurable (K x) := fun x ↦ hK.comp measurable_prodMk_left
  have hKy : ∀ y, Measurable fun x ↦ K x y := fun y ↦ hK.comp measurable_prodMk_right
  have hhi : ∀ y, h y * (h y)⁻¹ = 1 := fun y ↦ ENNReal.mul_inv_cancel (hh0 y) (hh1 y)
  have hφ : AEMeasurable (fun y ↦ (f y * (h y)⁻¹) ^ p) μ :=
    (hf.mul hh.inv.aemeasurable).pow_const p
  -- Hölder's inequality for fixed `x`
  have step1 : ∀ᵐ x ∂μ, (∫⁻ y, K x y * f y ∂μ) ^ p ≤
      C ^ (p / q) * ∫⁻ y, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ := by
    filter_upwards [h₁] with x hx
    have e1 : ∫⁻ y, K x y * f y ∂μ =
        ∫⁻ y, ((fun y ↦ K x y ^ (1 / p) * (f y * (h y)⁻¹)) *
          fun y ↦ K x y ^ (1 / q) * h y) y ∂μ := by
      refine lintegral_congr fun y ↦ ?_
      have e : K x y ^ (1 / p) * K x y ^ (1 / q) = K x y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
      calc K x y * f y = (K x y ^ (1 / p) * K x y ^ (1 / q)) * f y * (h y * (h y)⁻¹) := by
            rw [e, hhi, mul_one]
        _ = _ := by simp only [Pi.mul_apply]; ring
    have e2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (f := fun y ↦ K x y ^ (1 / p) * (f y * (h y)⁻¹)) (g := fun y ↦ K x y ^ (1 / q) * h y)
      (((hKx x).pow_const _).aemeasurable.mul (hf.mul hh.inv.aemeasurable))
      (((hKx x).pow_const _).mul hh).aemeasurable
    rw [← e1] at e2
    have e3 : ∀ y, (K x y ^ (1 / p) * (f y * (h y)⁻¹)) ^ p = K x y * (f y * (h y)⁻¹) ^ p :=
      fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    have e4 : ∀ y, (K x y ^ (1 / q) * h y) ^ q = K x y * h y ^ q := fun y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    simp only [e3, e4] at e2
    calc (∫⁻ y, K x y * f y ∂μ) ^ p
        ≤ ((∫⁻ y, K x y * (f y * (h y)⁻¹) ^ p ∂μ) ^ (1 / p) * (C * h x ^ q) ^ (1 / q)) ^ p := by
          refine ENNReal.rpow_le_rpow (e2.trans ?_) hp0.le
          gcongr
      _ = C ^ (p / q) * (h x ^ p * ∫⁻ y, K x y * (f y * (h y)⁻¹) ^ p ∂μ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show 1 / q * p = p / q by ring, show q * (p / q) = p by field_simp]
          ring
      _ = _ := by
          have hm : AEMeasurable (fun y ↦ K x y * (f y * (h y)⁻¹) ^ p) μ :=
            (hKx x).aemeasurable.mul hφ
          rw [lintegral_const_mul'' _ hm]
  have hjoint : AEMeasurable (Function.uncurry fun x y ↦
      h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p)) (μ.prod μ) :=
    ((hh.comp measurable_fst).pow_const p).aemeasurable.mul (hK.aemeasurable.mul
      hφ.comp_snd)
  calc ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ p ∂μ
      ≤ ∫⁻ x, C ^ (p / q) * ∫⁻ y, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ ∂μ :=
        lintegral_mono_ae step1
    _ = C ^ (p / q) * ∫⁻ y, ∫⁻ x, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ ∂μ := by
        have hm : AEMeasurable (fun x ↦ ∫⁻ y, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ) μ :=
          hjoint.lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm, lintegral_lintegral_swap hjoint]
    _ ≤ C ^ (p / q) * ∫⁻ y, C * f y ^ p ∂μ := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [h₂] with y hy
        calc ∫⁻ x, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ
            = (∫⁻ x, K x y * h x ^ p ∂μ) * (f y * (h y)⁻¹) ^ p := by
              have hm : Measurable fun x ↦ K x y * h x ^ p := (hKy y).mul (hh.pow_const p)
              rw [← lintegral_mul_const _ hm]
              exact lintegral_congr fun x ↦ by ring
          _ ≤ C * h y ^ p * (f y * (h y)⁻¹) ^ p := by gcongr
          _ = C * f y ^ p := by
              rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                show h y * (f y * (h y)⁻¹) = f y * (h y * (h y)⁻¹) by ring, hhi, mul_one]
    _ = C ^ p * ∫⁻ x, f x ^ p ∂μ := by
        rw [lintegral_const_mul'' _ (hf.pow_const p), ← mul_assoc]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one C]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one]
        congr 1
        have := hpq.sub_one_mul_conj
        field_simp
        linarith

/-! ## Operators acting on one of two variables -/

/-- An operator bounded on `Lᵖ(μ)`, acting on the first variable, is bounded on `Lᵖ(μ × ν)`.
No measurability of the image is needed. -/
theorem lintegral_rpow_prod_fst_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {T : (X → ℝ≥0∞) → X → ℝ≥0∞} {p : ℝ}
    {C : ℝ≥0∞} (hT : ∀ g, AEMeasurable g μ → ∫⁻ x, T g x ^ p ∂μ ≤ C * ∫⁻ x, g x ^ p ∂μ)
    {G : X × Y → ℝ≥0∞} (hG : AEMeasurable G (μ.prod ν)) :
    ∫⁻ z, T (fun x ↦ G (x, z.2)) z.1 ^ p ∂μ.prod ν ≤ C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
  have hG' : AEMeasurable (fun z : Y × X ↦ G z.swap) (ν.prod μ) :=
    hG.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  calc _ = ∫⁻ z, T (fun x ↦ G (x, z.1)) z.2 ^ p ∂ν.prod μ :=
        (lintegral_prod_swap fun z ↦ T (fun x ↦ G (x, z.2)) z.1 ^ p).symm
    _ ≤ ∫⁻ y, ∫⁻ x, T (fun x ↦ G (x, y)) x ^ p ∂μ ∂ν := lintegral_prod_le _
    _ ≤ ∫⁻ y, C * ∫⁻ x, G (x, y) ^ p ∂μ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG'.prodMk_left] with y hy using hT _ hy
    _ = C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
        have hm : AEMeasurable (fun y ↦ ∫⁻ x, G (x, y) ^ p ∂μ) ν :=
          (hG'.pow_const p).lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm,
          lintegral_prod_symm _ (hG.pow_const p)]

/-- An operator bounded on `Lᵖ(ν)`, acting on the second variable, is bounded on `Lᵖ(μ × ν)`. -/
theorem lintegral_rpow_prod_snd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {T : (Y → ℝ≥0∞) → Y → ℝ≥0∞} {p : ℝ}
    {C : ℝ≥0∞} (hT : ∀ g, AEMeasurable g ν → ∫⁻ y, T g y ^ p ∂ν ≤ C * ∫⁻ y, g y ^ p ∂ν)
    {G : X × Y → ℝ≥0∞} (hG : AEMeasurable G (μ.prod ν)) :
    ∫⁻ z, T (fun y ↦ G (z.1, y)) z.2 ^ p ∂μ.prod ν ≤ C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
  calc _ ≤ ∫⁻ x, ∫⁻ y, T (fun y ↦ G (x, y)) y ^ p ∂ν ∂μ := lintegral_prod_le _
    _ ≤ ∫⁻ x, C * ∫⁻ y, G (x, y) ^ p ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG.prodMk_left] with x hx using hT _ hx
    _ = C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
        have hm : AEMeasurable (fun x ↦ ∫⁻ y, G (x, y) ^ p ∂ν) μ :=
          (hG.pow_const p).lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm,
          lintegral_prod _ (hG.pow_const p)]

/-! ## Two abstract estimates for potentials -/

/-- If `K(ζ)` is dominated by an average of `k` over the fibre `E_ζ`, then
`∫ K dμ ≤ C ∫ k(η) μ(E^η) dm(η)` (Fubini's theorem, p. 113). -/
theorem lintegral_le_of_le_average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {m : Measure Y} [SFinite μ] [SFinite m] {E : Set (X × Y)}
    (hE : MeasurableSet E) {K : X → ℝ≥0∞} {k : Y → ℝ≥0∞} (hk : Measurable k) {C : ℝ≥0∞}
    (h : ∀ᵐ ζ ∂μ, K ζ ≤ C * ∫⁻ η, E.indicator (fun x ↦ k x.2) (ζ, η) ∂m) :
    ∫⁻ ζ, K ζ ∂μ ≤ C * ∫⁻ η, k η * μ {ζ | (ζ, η) ∈ E} ∂m := by
  have hm : Measurable (E.indicator fun x : X × Y ↦ k x.2) :=
    (hk.comp measurable_snd).indicator hE
  calc _ ≤ ∫⁻ ζ, C * ∫⁻ η, E.indicator (fun x ↦ k x.2) (ζ, η) ∂m ∂μ := lintegral_mono_ae h
    _ = C * ∫⁻ η, ∫⁻ ζ, E.indicator (fun x ↦ k x.2) (ζ, η) ∂μ ∂m := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap]
        exact hm.aemeasurable
    _ = _ := by
        congr 1
        refine lintegral_congr fun η ↦ ?_
        have hS : MeasurableSet {ζ | (ζ, η) ∈ E} := measurable_prodMk_right hE
        rw [← lintegral_indicator_const hS]
        rfl

/-- One step of `lintegral_near_rpow_le`, for fixed `ζ`. -/
theorem lintegral_fiber_le {X : Type*} [MeasurableSpace X] {m : Measure X} {S : Set X}
    (hS : MeasurableSet S) {a b f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ≥0∞} (hab : ∀ z ∈ S, ∀ η ∈ S, a z ≤ b η)
    (h : ∫⁻ z in S, f z ∂m ≤ C * ∫⁻ η in S, g η ∂m) :
    ∫⁻ z in S, a z * f z ∂m ≤ C * ∫⁻ η in S, b η * g η ∂m := by
  set M := ⨅ η ∈ S, b η
  calc _ ≤ ∫⁻ z in S, M * f z ∂m := by
        refine setLIntegral_mono' hS fun z hz ↦ ?_
        gcongr
        exact le_iInf₂ fun η hη ↦ hab z hz η hη
    _ ≤ M * (C * ∫⁻ η in S, g η ∂m) := by rw [lintegral_const_mul _ hf]; gcongr
    _ = C * ∫⁻ η in S, M * g η ∂m := by rw [lintegral_const_mul _ hg]; ring
    _ ≤ _ := by
        gcongr 1
        refine setLIntegral_mono' hS fun η hη ↦ ?_
        gcongr
        exact iInf₂_le η hη

/-- The local part of a potential (Hölder's inequality, and Fubini's theorem twice; pp. 114-116).
`E'` and `E` are neighbourhoods of the diagonal, `E'` much smaller than `E`; `v` is a weight. -/
theorem lintegral_near_rpow_le {X : Type*} [MeasurableSpace X] {μ m : Measure X} [SFinite μ]
    [SFinite m] {E' E : Set (X × X)} (hE' : MeasurableSet E') (hE : MeasurableSet E)
    {L : X × X → ℝ≥0∞} (hL : Measurable L) {v : X → ℝ≥0∞} (hv : Measurable v) {p : ℝ}
    (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hsub : ∀ ζ z η, (ζ, z) ∈ E' → (ζ, η) ∈ E' → {x | (x, z) ∈ E'} ⊆ {x | (x, η) ∈ E})
    (hC : ∀ ζ, ∫⁻ z in {z | (ζ, z) ∈ E'}, (v z * L (ζ, z)) ^ p ∂m ≤
      C * ∫⁻ η in {η | (ζ, η) ∈ E'}, v η ^ p ∂m) :
    ∫⁻ z, (v z * ∫⁻ ζ in {ζ | (ζ, z) ∈ E'}, L (ζ, z) ∂μ) ^ p ∂m ≤
      C * ∫⁻ z, (v z * μ {x | (x, z) ∈ E}) ^ p ∂m := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  set a : X → ℝ≥0∞ := fun z ↦ μ {x | (x, z) ∈ E'} ^ (p - 1)
  set b : X → ℝ≥0∞ := fun z ↦ μ {x | (x, z) ∈ E} ^ (p - 1)
  have ha : Measurable a := (measurable_measure_prodMk_right hE').pow_const _
  have hb : Measurable b := (measurable_measure_prodMk_right hE).pow_const _
  set Φ : X × X → ℝ≥0∞ := E'.indicator fun x ↦ a x.2 * (v x.2 * L x) ^ p
  set Ψ : X × X → ℝ≥0∞ := E'.indicator fun x ↦ b x.2 * v x.2 ^ p
  have hΦm : Measurable Φ := Measurable.indicator (by fun_prop) hE'
  have hΨm : Measurable Ψ := Measurable.indicator (by fun_prop) hE'
  have hEz : ∀ z, MeasurableSet {ζ | (ζ, z) ∈ E'} := fun z ↦ measurable_prodMk_right hE'
  have hEζ : ∀ ζ, MeasurableSet {z | (ζ, z) ∈ E'} := fun ζ ↦ measurable_prodMk_left hE'
  have step1 : ∀ z, (v z * ∫⁻ ζ in {ζ | (ζ, z) ∈ E'}, L (ζ, z) ∂μ) ^ p ≤ ∫⁻ ζ, Φ (ζ, z) ∂μ := by
    intro z
    have hLz : Measurable fun ζ ↦ L (ζ, z) := hL.comp measurable_prodMk_right
    have e : ∀ ζ, Φ (ζ, z) = {ζ | (ζ, z) ∈ E'}.indicator
        (fun ζ ↦ a z * (v z * L (ζ, z)) ^ p) ζ := fun ζ ↦ rfl
    simp only [e]
    rw [lintegral_indicator (hEz z), lintegral_const_mul _ ((hLz.const_mul _).pow_const p),
      ← lintegral_const_mul _ hLz]
    refine (TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hp).trans_eq ?_
    rw [Measure.restrict_apply_univ]
  have step2 : ∀ ζ, ∫⁻ z, Φ (ζ, z) ∂m ≤ C * ∫⁻ η, Ψ (ζ, η) ∂m := by
    intro ζ
    have e1 : ∀ z, Φ (ζ, z) = {z | (ζ, z) ∈ E'}.indicator
        (fun z ↦ a z * (v z * L (ζ, z)) ^ p) z := fun z ↦ rfl
    have e2 : ∀ z, Ψ (ζ, z) = {z | (ζ, z) ∈ E'}.indicator (fun z ↦ b z * v z ^ p) z := fun z ↦ rfl
    simp only [e1, e2]
    rw [lintegral_indicator (hEζ ζ), lintegral_indicator (hEζ ζ)]
    exact lintegral_fiber_le (hEζ ζ)
      ((hv.mul (hL.comp measurable_prodMk_left)).pow_const p) (hv.pow_const p)
      (fun z hz η hη ↦ ENNReal.rpow_le_rpow (measure_mono (hsub ζ z η hz hη)) hp1) (hC ζ)
  have step3 : ∀ η, ∫⁻ ζ, Ψ (ζ, η) ∂μ ≤ (v η * μ {x | (x, η) ∈ E}) ^ p := by
    intro η
    have e : ∀ ζ, Ψ (ζ, η) = {ζ | (ζ, η) ∈ E'}.indicator (fun _ ↦ b η * v η ^ p) ζ := fun ζ ↦ rfl
    simp only [e]
    rw [lintegral_indicator_const (hEz η), ENNReal.mul_rpow_of_nonneg _ _ hp0]
    have h1 : μ {ζ | (ζ, η) ∈ E'} ≤ μ {ζ | (ζ, η) ∈ E} :=
      measure_mono fun x hx ↦ hsub x η η hx hx hx
    calc _ ≤ b η * v η ^ p * μ {ζ | (ζ, η) ∈ E} := by gcongr
      _ = v η ^ p * (μ {ζ | (ζ, η) ∈ E} ^ (p - 1) * μ {ζ | (ζ, η) ∈ E} ^ (1 : ℝ)) := by
          rw [ENNReal.rpow_one]; ring
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hp1 zero_le_one, sub_add_cancel]
  calc _ ≤ ∫⁻ z, ∫⁻ ζ, Φ (ζ, z) ∂μ ∂m := lintegral_mono step1
    _ = ∫⁻ ζ, ∫⁻ z, Φ (ζ, z) ∂m ∂μ :=
        lintegral_lintegral_swap (f := fun z ζ ↦ Φ (ζ, z))
          (hΦm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ ζ, C * ∫⁻ η, Ψ (ζ, η) ∂m ∂μ := lintegral_mono step2
    _ = C * ∫⁻ η, ∫⁻ ζ, Ψ (ζ, η) ∂μ ∂m := by
        rw [lintegral_const_mul _ hΨm.lintegral_prod_right',
          lintegral_lintegral_swap (f := fun ζ η ↦ Ψ (ζ, η)) hΨm.aemeasurable]
    _ ≤ _ := by gcongr with η; exact step3 η

/-! ## The kernels `b` and `|1 - ζ̄z|⁻²` -/

/-- The kernel `|1 - ζ̄z|⁻²` of the paper (p. 113). -/
@[expose] noncomputable def pKer (ζ z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / ‖1 - conj ζ * z‖ ^ 2)

@[fun_prop]
theorem measurable_norm_one_sub : Measurable fun x : ℂ × ℂ ↦ ‖1 - conj x.1 * x.2‖ :=
  (continuous_const.sub ((Complex.continuous_conj.comp continuous_fst).mul
    continuous_snd)).norm.measurable

@[fun_prop]
theorem measurable_rho : Measurable rho := continuous_rho.measurable

theorem measurable_bKer : Measurable (Function.uncurry bKer) :=
  ((measurable_rho.comp measurable_fst).div (measurable_norm_one_sub.pow_const 3)).ennreal_ofReal

theorem measurable_pKer : Measurable (Function.uncurry pKer) :=
  (measurable_const.div (measurable_norm_one_sub.pow_const 2)).ennreal_ofReal

theorem measurable_pKer_comp {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ pKer (f x) (g x) := by
  have h : Measurable fun x ↦ ‖1 - conj (f x) * g x‖ :=
    (measurable_const.sub ((Complex.continuous_conj.measurable.comp hf).mul hg)).norm
  simp only [pKer]
  exact (measurable_const.div (h.pow_const 2)).ennreal_ofReal

theorem measurable_bKer_comp {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ bKer (f x) (g x) := by
  have h : Measurable fun x ↦ ‖1 - conj (f x) * g x‖ :=
    (measurable_const.sub ((Complex.continuous_conj.measurable.comp hf).mul hg)).norm
  simp only [bKer]
  exact ((measurable_rho.comp hf).div (h.pow_const 3)).ennreal_ofReal

theorem pKer_comm (ζ z : ℂ) : pKer ζ z = pKer z ζ := by
  rw [pKer, Complex.norm_one_sub_conj_mul_comm, pKer]

/-- The estimate `lintegral_rho_rpow_div_le` for a natural exponent `n`, in the form used below. -/
theorem exists_lintegral_rho_div_le {α : ℝ} {n : ℕ} (hα : -1 < α) (hn : α + 2 < n) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ w in disc,
      ENNReal.ofReal (rho w ^ α / ‖1 - conj w * z‖ ^ n) ≤
        C * ENNReal.ofReal (rho z ^ (α + 2 - n)) := by
  obtain ⟨C, hC, h⟩ := lintegral_rho_rpow_div_le hα hn
  refine ⟨C.toNNReal, fun z hz ↦ ?_⟩
  have := h z hz
  simp only [Real.rpow_natCast] at this
  rwa [ENNReal.ofReal_mul hC.le] at this

theorem lintegral_bKer_row_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ w in disc, bKer w z * ENNReal.ofReal (rho w ^ (-s)) ≤
      C * ENNReal.ofReal (rho z ^ (-s)) := by
  obtain ⟨C, h⟩ := exists_lintegral_rho_div_le (α := 1 - s) (n := 3) (by linarith)
    (by push_cast; linarith)
  refine ⟨C, fun z hz ↦ (le_of_eq ?_).trans ((h z hz).trans (le_of_eq ?_))⟩
  · refine setLIntegral_congr_fun measurableSet_disc fun w hw ↦ ?_
    have hρ := rho_pos hw
    rw [bKer, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hρ, Real.rpow_neg hρ.le,
      Real.rpow_one]
    congr 1; ring
  · congr 3; push_cast; ring

theorem lintegral_bKer_col_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ≥0, ∀ w ∈ disc, ∫⁻ z in disc, bKer w z * ENNReal.ofReal (rho z ^ (-s)) ≤
      C * ENNReal.ofReal (rho w ^ (-s)) := by
  obtain ⟨C, h⟩ := exists_lintegral_rho_div_le (α := -s) (n := 3) (by linarith)
    (by push_cast; linarith)
  refine ⟨C, fun w hw ↦ ?_⟩
  have hρw := rho_pos hw
  calc _ = ∫⁻ z in disc, ENNReal.ofReal (rho w) *
        ENNReal.ofReal (rho z ^ (-s) / ‖1 - conj z * w‖ ^ 3) := by
        refine setLIntegral_congr_fun measurableSet_disc fun z hz ↦ ?_
        have := rho_pos hz
        rw [bKer, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hρw.le,
          Complex.norm_one_sub_conj_mul_comm z w]
        congr 1; ring
    _ ≤ ENNReal.ofReal (rho w) * (C * ENNReal.ofReal (rho w ^ (-s + 2 - (3 : ℕ)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h w hw
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul hρw.le]
        congr 2
        nth_rw 1 [← Real.rpow_one (rho w)]
        rw [← Real.rpow_add hρw]
        congr 1; push_cast; ring

theorem lintegral_pKer_row_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ w in disc, pKer w z * ENNReal.ofReal (rho w ^ (-s)) ≤
      C * ENNReal.ofReal (rho z ^ (-s)) := by
  obtain ⟨C, h⟩ := exists_lintegral_rho_div_le (α := -s) (n := 2) (by linarith)
    (by push_cast; linarith)
  refine ⟨C, fun z hz ↦ (le_of_eq ?_).trans ((h z hz).trans (le_of_eq ?_))⟩
  · refine setLIntegral_congr_fun measurableSet_disc fun w hw ↦ ?_
    have := rho_pos hw
    rw [pKer, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · congr 3; push_cast; ring

theorem lintegral_pKer_col_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ≥0, ∀ w ∈ disc, ∫⁻ z in disc, pKer w z * ENNReal.ofReal (rho z ^ (-s)) ≤
      C * ENNReal.ofReal (rho w ^ (-s)) := by
  obtain ⟨C, h⟩ := lintegral_pKer_row_le hs0 hs1
  exact ⟨C, fun w hw ↦ by simpa only [pKer_comm w] using h w hw⟩

/-! ## Boundedness on `Lᵖ(D)` -/

/-- Lemma 2.6 on the disc with the weight `h = (1 - |z|²)^(-1/(pq))`; the operator integrates in
the first variable of the kernel. -/
theorem exists_lintegral_rpow_le_of_schur {K : ℂ → ℂ → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    (hrow : ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ≥0, ∀ z ∈ disc,
      ∫⁻ w in disc, K w z * ENNReal.ofReal (rho w ^ (-s)) ≤ C * ENNReal.ofReal (rho z ^ (-s)))
    (hcol : ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ≥0, ∀ w ∈ disc,
      ∫⁻ z in disc, K w z * ENNReal.ofReal (rho z ^ (-s)) ≤ C * ENNReal.ofReal (rho w ^ (-s)))
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ w in disc, K w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p := by
  classical
  obtain ⟨q, hpq⟩ : ∃ q, p.HolderConjugate q := ⟨_, Real.HolderConjugate.conjExponent hp⟩
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  have hp1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hq1 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hpq.symm.lt
  obtain ⟨C₁, h₁⟩ := hrow (1 / p) (by positivity) hp1
  obtain ⟨C₂, h₂⟩ := hcol (1 / q) (by positivity) hq1
  set h : ℂ → ℝ≥0∞ := fun z ↦ if z ∈ disc then ENNReal.ofReal (rho z ^ (-(1 / (p * q)))) else 1
  have hhD : ∀ z ∈ disc, h z = ENNReal.ofReal (rho z ^ (-(1 / (p * q)))) :=
    fun z hz ↦ by simp [h, hz]
  have hpow : ∀ z ∈ disc, ∀ t s : ℝ, 0 ≤ t → t / (p * q) = s →
      h z ^ t = ENNReal.ofReal (rho z ^ (-s)) := by
    intro z hz t s ht hts
    have hρ := rho_pos hz
    rw [hhD z hz, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht, ← Real.rpow_mul hρ.le, ← hts]
    congr 2; ring
  have hq' : q / (p * q) = 1 / p := by field_simp
  have hp' : p / (p * q) = 1 / q := by field_simp
  have hmem := ae_restrict_mem (μ := (volume : Measure ℂ)) measurableSet_disc
  refine ⟨max C₁ C₂ ^ p, fun g hg ↦ ?_⟩
  rw [ENNReal.coe_rpow_of_nonneg _ hp0.le]
  refine lemma26 (K := fun z w ↦ K w z) (h := h) (hK.comp measurable_swap) hpq ?_ ?_ ?_ ?_ ?_ hg
  · exact Measurable.ite measurableSet_disc (by fun_prop) measurable_const
  · intro z
    by_cases hz : z ∈ disc
    · have := rho_pos hz
      rw [hhD z hz]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · simp [h, hz]
  · intro z
    by_cases hz : z ∈ disc
    · rw [hhD z hz]; exact ENNReal.ofReal_ne_top
    · simp [h, hz]
  · filter_upwards [hmem] with z hz
    rw [hpow z hz q _ hq0.le hq']
    calc _ = ∫⁻ w in disc, K w z * ENNReal.ofReal (rho w ^ (-(1 / p))) :=
          setLIntegral_congr_fun measurableSet_disc fun w hw ↦ by
            simp only [hpow w hw q _ hq0.le hq']
      _ ≤ _ := h₁ z hz
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · filter_upwards [hmem] with w hw
    rw [hpow w hw p _ hp0.le hp']
    calc _ = ∫⁻ z in disc, K w z * ENNReal.ofReal (rho z ^ (-(1 / q))) :=
          setLIntegral_congr_fun measurableSet_disc fun z hz ↦ by
            simp only [hpow z hz p _ hp0.le hp']
      _ ≤ _ := h₂ w hw
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The case `p = 1`: Fubini's theorem and the column bound. -/
theorem exists_lintegral_le_of_col {K : ℂ → ℂ → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {C : ℝ≥0} (hcol : ∀ w ∈ disc, ∫⁻ z in disc, K w z ≤ C) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict disc)) :
    ∫⁻ z in disc, ∫⁻ w in disc, K w z * g w ≤ C * ∫⁻ z in disc, g z := by
  have hm : AEMeasurable (Function.uncurry fun z w : ℂ ↦ K w z * g w)
      ((volume.restrict disc).prod (volume.restrict disc)) :=
    (hK.comp measurable_swap).aemeasurable.mul hg.comp_snd
  rw [lintegral_lintegral_swap hm, ← lintegral_const_mul'' _ hg]
  refine setLIntegral_mono_ae' measurableSet_disc (Filter.Eventually.of_forall fun w hw ↦ ?_)
  have hKw : Measurable (K w) := hK.comp measurable_prodMk_left
  rw [lintegral_mul_const _ hKw]
  gcongr
  exact hcol w hw

/-- `g ↦ ∫_D b(w, ·) g(w) dm(w)` is bounded on `Lᵖ(D)` for `1 ≤ p < ∞`; a.e. measurable `g`. -/
theorem lintegral_bKer_rpow_le' {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · obtain ⟨C, h⟩ := lintegral_bKer_col_le (s := 0) le_rfl one_pos
    simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
    exact ⟨C, fun g hg ↦ by
      simpa only [ENNReal.rpow_one] using exists_lintegral_le_of_col measurable_bKer h hg⟩
  · exact exists_lintegral_rpow_le_of_schur measurable_bKer
      (fun s h0 h1 ↦ lintegral_bKer_row_le h0 (by linarith))
      (fun s h0 h1 ↦ lintegral_bKer_col_le h0.le h1) hp

/-- `g ↦ ∫_D b(w, ·) g(w) dm(w)` is bounded on `Lᵖ(D)` for `1 ≤ p < ∞`. -/
theorem lintegral_bKer_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p := by
  obtain ⟨C, h⟩ := lintegral_bKer_rpow_le' hp
  exact ⟨C, fun g hg ↦ h g hg.aemeasurable⟩

/-- `g ↦ ∫_D |1 - w̄ ·|⁻² g(w) dm(w)` is bounded on `Lᵖ(D)` for `1 < p < ∞`. -/
theorem lintegral_pKer_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ w in disc, pKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p :=
  exists_lintegral_rpow_le_of_schur measurable_pKer (fun _ h0 h1 ↦ lintegral_pKer_row_le h0 h1)
    (fun _ h0 h1 ↦ lintegral_pKer_col_le h0 h1) hp

/-- Averages over the discs `D_z(r)` are bounded on `Lᵖ(D)`, `1 ≤ p < ∞`; a.e. measurable `g`. -/
theorem lintegral_average_rpow_le {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (ENNReal.ofReal ((rho z ^ 2)⁻¹) * ∫⁻ w in pdisc r z, g w) ^ p ≤
        C * ∫⁻ z in disc, g z ^ p := by
  -- the kernel is at most `C b(w, z)`, since `|1 - w̄z| ≤ 2 (1 - r²)⁻¹ ρ(w)` and `ρ(w) ≲ ρ(z)`
  obtain ⟨C, h⟩ := lintegral_bKer_rpow_le' hp
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  set B := 2 / (1 - r ^ 2) with hB
  have _ : 0 < B := by positivity
  set A : ℝ := (2 * B) ^ 2 * B ^ 3 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A.toNNReal ^ p * C, fun g hg ↦ ?_⟩
  have key : ∀ z ∈ disc, ENNReal.ofReal ((rho z ^ 2)⁻¹) * ∫⁻ w in pdisc r z, g w ≤
      ENNReal.ofReal A * ∫⁻ w in disc, bKer w z * g w := by
    intro z hz
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (pdisc_subset_disc r z))
    refine setLIntegral_mono' (measurableSet_pdisc r z) fun w hw ↦ ?_
    rw [← mul_assoc]
    gcongr
    have hρz := rho_pos hz
    have hρw := rho_pos hw.1
    have hN := norm_one_sub_pos hw.1 hz
    rw [bKer, ← ENNReal.ofReal_mul hA0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖1 - conj w * z‖ ≤ B * rho w := norm_one_sub_le_rho hr0.le hr1 hz hw
    have h2 : rho w ≤ 2 * B * rho z := (rho_le_of_mem_pdisc' hr0.le hr1 hz hw).trans_eq
      (by rw [hB]; ring)
    rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc ‖1 - conj w * z‖ ^ 3 ≤ (B * rho w) ^ 3 := by gcongr
      _ = B ^ 3 * rho w * rho w ^ 2 := by ring
      _ ≤ B ^ 3 * rho w * (2 * B * rho z) ^ 2 := by gcongr
      _ = _ := by rw [hA]; ring
  have hp0 : 0 ≤ p := by linarith
  calc _ ≤ ∫⁻ z in disc, (ENNReal.ofReal A * ∫⁻ w in disc, bKer w z * g w) ^ p :=
        setLIntegral_mono' measurableSet_disc fun z hz ↦ ENNReal.rpow_le_rpow (key z hz) hp0
    _ = ENNReal.ofReal A ^ p * ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal A ^ p * (C * ∫⁻ z in disc, g z ^ p) := by gcongr; exact h g hg
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0, mul_assoc]
        rfl

/-! ## The same operators on the bidisc -/

theorem restrict_bidisc : (volume.restrict (bidisc : Set (ℂ × ℂ)) : Measure (ℂ × ℂ)) =
    (volume.restrict disc).prod (volume.restrict disc) := by
  rw [coe_bidisc, Measure.prod_restrict]; rfl

/-- Averages in the first variable of functions on the bidisc. -/
theorem lintegral_average_rpow_le_fst {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, AEMeasurable G (volume.restrict bidisc) →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)),
        (ENNReal.ofReal ((rho z.1 ^ 2)⁻¹) * ∫⁻ w in pdisc r z.1, G (w, z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p := by
  obtain ⟨C, h⟩ := lintegral_average_rpow_le hp hr0 hr1
  refine ⟨C, fun G hG ↦ ?_⟩
  rw [restrict_bidisc] at hG ⊢
  exact lintegral_rpow_prod_fst_le
    (T := fun g z ↦ ENNReal.ofReal ((rho z ^ 2)⁻¹) * ∫⁻ w in pdisc r z, g w) h hG

/-- Averages in the second variable of functions on the bidisc. -/
theorem lintegral_average_rpow_le_snd {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, AEMeasurable G (volume.restrict bidisc) →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)),
        (ENNReal.ofReal ((rho z.2 ^ 2)⁻¹) * ∫⁻ w in pdisc r z.2, G (z.1, w)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p := by
  obtain ⟨C, h⟩ := lintegral_average_rpow_le hp hr0 hr1
  refine ⟨C, fun G hG ↦ ?_⟩
  rw [restrict_bidisc] at hG ⊢
  exact lintegral_rpow_prod_snd_le
    (T := fun g z ↦ ENNReal.ofReal ((rho z ^ 2)⁻¹) * ∫⁻ w in pdisc r z, g w) h hG

end ZB
