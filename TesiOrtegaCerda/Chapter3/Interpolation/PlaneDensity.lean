/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.Plane
import BeurlingDensity.Sufficiency
import BeurlingDensity.Regularization

/-!
# Interpolation in `F^p_φ` (chapter 3, Theorem 4.3)

A separated sequence which is thin with respect to `(2 / p) Δφ` has upper density smaller than the
critical one for the weight `φ / p`, so the sufficiency theorem of MR1655834 applies.

## Implementation notes

* CORRECTION: the space "`F²_φ`" in the statement of the thesis is `F^p_φ`.
* SIMPLIFICATION: the theorem holds for `1 ≤ p < ∞` (the thesis has `p ≥ 2`), and it is proved by
  a density computation; no smoothing is needed for the pointwise form.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

variable {φ g : ℂ → ℝ} {Γ : Set ℂ} {α p : ℝ}

/-! ### The norms of MR1655834 -/

lemma ofReal_norm_mul_exp_rpow (hp : 0 < p) (x : ℂ) (t : ℝ) :
    ENNReal.ofReal (‖x‖ * Real.exp (-(t / p))) ^ p
      = ENNReal.ofReal (‖x‖ ^ p * Real.exp (-t)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 3
  field_simp

lemma fockNorm_div (hp : 0 < p) {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : Continuous f) :
    BD.fockNorm (fun z ↦ φ z / p) (ENNReal.ofReal p) f = fockPow p φ f ^ (1 / p) := by
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-(φ z / p)) : ℂ)) volume :=
    (hf.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (hφ.div_const p).neg))).aestronglyMeasurable
  rw [BD.fockNorm, ite_eq_right ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le, fockPow]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm_mul_exp_rpow hp, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma seqNorm_div (hp : 0 < p) (φ : ℂ → ℝ) (Γ : Set ℂ) (c : ℂ → ℂ) :
    BD.seqNorm (fun z ↦ φ z / p) (ENNReal.ofReal p) Γ c = seqPow p φ Γ c ^ (1 / p) := by
  rw [BD.seqNorm, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, seqPow]
  congr 1
  exact tsum_congr fun a ↦ ofReal_norm_mul_exp_rpow hp _ _

lemma memFock_div (hp : 0 < p) {φ : ℂ → ℝ} (hφ : Continuous φ) (f : ℂ → ℂ) :
    BD.MemFock (fun z ↦ φ z / p) (ENNReal.ofReal p) f ↔ MemFock p φ f := by
  refine and_congr_right fun hf ↦ ?_
  rw [fockNorm_div hp hφ hf.continuous, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]

lemma isInterpolating_of_bd (hp : 0 < p) (hφ : Continuous φ)
    (h : BD.IsInterpolating (fun z ↦ φ z / p) (ENNReal.ofReal p) Γ) : IsInterpolating p φ Γ := by
  intro c hc
  obtain ⟨f, hf, hfc⟩ := h c (by
    rw [seqNorm_div hp, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]; exact hc)
  exact ⟨f, (memFock_div hp hφ f).1 hf, hfc⟩

/-! ### Bounded change of the weight -/

lemma ofReal_rpow_mul_exp_le {x a b K : ℝ} (hx : 0 ≤ x) (h : |a - b| ≤ K) :
    ENNReal.ofReal (x * Real.exp (-a))
      ≤ ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (x * Real.exp (-b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc x * Real.exp (-a) ≤ x * (Real.exp K * Real.exp (-b)) :=
        mul_le_mul_of_nonneg_left (BOC.exp_neg_le_of_abs_sub_le h) hx
    _ = Real.exp K * (x * Real.exp (-b)) := by ring

/-- Interpolation for `F^p_φ` does not change under a bounded change of the weight. -/
lemma isInterpolating_of_abs_sub_le {φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z, |φ z - φ' z| ≤ K)
    (h : IsInterpolating p φ' Γ) : IsInterpolating p φ Γ := by
  intro c hc
  have hK' : ∀ z, |φ' z - φ z| ≤ K := fun z ↦ by rw [abs_sub_comm]; exact hK z
  have h1 : seqPow p φ' Γ c ≤ ENNReal.ofReal (Real.exp K) * seqPow p φ Γ c := by
    rw [seqPow, seqPow, ← ENNReal.tsum_mul_left]
    exact CompleteLattice.summable.tsum_le_tsum (fun a ↦
      ofReal_rpow_mul_exp_le (Real.rpow_nonneg (norm_nonneg _) _) (hK' _)) CompleteLattice.summable
  obtain ⟨f, ⟨hf, hfn⟩, hfc⟩ := h c (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc))
  have h2 : fockPow p φ f ≤ ENNReal.ofReal (Real.exp K) * fockPow p φ' f := by
    rw [fockPow, fockPow, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z ↦
      ofReal_rpow_mul_exp_le (Real.rpow_nonneg (norm_nonneg _) _) (hK _)
  exact ⟨f, ⟨hf, h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfn)⟩, hfc⟩

/-! ### The density computation -/

/-- The number of discs `D(γ, r)`, `γ ∈ F ⊆ Γ`, containing a point is at most `n(z, r)`. -/
lemma sum_indicator_le_of_count_lt {r x : ℝ} (hr : 0 < r) {z : ℂ} (F : Finset ℂ) (hF : ↑F ⊆ Γ)
    (hz : count Γ r z < ENNReal.ofReal x) :
    (∑ γ ∈ F, (ball γ r).indicator (1 : ℂ → ℝ≥0∞) z) ≤ ENNReal.ofReal (r ^ 2 * x) := by
  classical
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 : (∑ γ ∈ F, (ball γ r).indicator (1 : ℂ → ℝ≥0∞) z)
      = ((F.filter fun γ ↦ z ∈ ball γ r).card : ℝ≥0∞) := by
    simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
  have h2 : ((F.filter fun γ ↦ z ∈ ball γ r : Finset ℂ) : Set ℂ) ⊆ Γ ∩ ball z r := by
    intro γ hγ
    rw [Finset.coe_filter] at hγ
    exact ⟨hF hγ.1, mem_ball_comm.1 hγ.2⟩
  have h3 : ((F.filter fun γ ↦ z ∈ ball γ r).card : ℝ≥0∞)
      ≤ ((Γ ∩ ball z r).encard : ℝ≥0∞) := by
    have := encard_le_encard h2
    rw [encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast ENat.toENNReal_mono this
  rw [count, ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hr2).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' hr2.le, mul_comm] at hz
  rw [h1]
  exact h3.trans hz.le

/-- Each point of `Γ` in `D(ζ, R - r)` carries a disc of radius `r` inside `D(ζ, R)`. -/
lemma card_le_of_thin {h : ℂ → ℝ} {r R : ℝ} (hr : 0 < r) (ζ : ℂ)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (h z))
    (hint : IntegrableOn h (ball ζ R)) (F : Finset ℂ) (hF : ↑F ⊆ Γ ∩ ball ζ (R - r)) :
    (F.card : ℝ) * Real.pi ≤ ∫ z in ball ζ R, h z := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hpos : ∀ᵐ z, 0 < h z := by
    filter_upwards [hthin] with z hz
    exact ENNReal.ofReal_pos.1 (zero_le.trans_lt hz)
  have hsub : ∀ γ ∈ F, ball γ r ⊆ ball ζ R := by
    intro γ hγ
    have := (hF hγ).2
    rw [mem_ball] at this
    exact ball_subset_ball' (by linarith)
  have hle : ∀ᵐ z, (∑ γ ∈ F, (ball γ r).indicator (1 : ℂ → ℝ≥0∞) z)
      ≤ ENNReal.ofReal (r ^ 2 * h z) := by
    filter_upwards [hthin] with z hz
    exact sum_indicator_le_of_count_lt hr F (hF.trans inter_subset_left) hz
  have hlin := lintegral_mono_ae (μ := volume.restrict (ball ζ R)) (ae_restrict_of_ae hle)
  have hL : (∫⁻ z in ball ζ R, ∑ γ ∈ F, (ball γ r).indicator (1 : ℂ → ℝ≥0∞) z)
      = ENNReal.ofReal (F.card * (Real.pi * r ^ 2)) := by
    rw [lintegral_finsetSum F fun γ _ ↦ measurable_one.indicator measurableSet_ball]
    have : ∀ γ ∈ F, (∫⁻ z in ball ζ R, (ball γ r).indicator (1 : ℂ → ℝ≥0∞) z)
        = ENNReal.ofReal (Real.pi * r ^ 2) := by
      intro γ hγ
      rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
        inter_eq_self_of_subset_left (hsub γ hγ), ← measureReal_ball_complex γ hr.le,
        ofReal_measureReal measure_ball_lt_top.ne]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hR : (∫⁻ z in ball ζ R, ENNReal.ofReal (r ^ 2 * h z))
      = ENNReal.ofReal (r ^ 2 * ∫ z in ball ζ R, h z) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
    filter_upwards [ae_restrict_of_ae hpos] with z hz
    exact mul_nonneg hr2.le hz.le
  rw [hL, hR] at hlin
  have h0 : 0 ≤ ∫ z in ball ζ R, h z :=
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_of_ae hpos] with z hz using hz.le)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr2.le h0)] at hlin
  exact le_of_mul_le_mul_left (by linarith) hr2

/-- The count of `Γ` in `D(ζ, R - r)` is bounded by the mass of `D(ζ, R)`. -/
lemma ncard_le_of_thin {h : ℂ → ℝ} {r R : ℝ} (hr : 0 < r) (ζ : ℂ)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (h z))
    (hint : IntegrableOn h (ball ζ R)) :
    (Γ ∩ ball ζ (R - r)).Finite ∧
      ((Γ ∩ ball ζ (R - r)).ncard : ℝ) * Real.pi ≤ ∫ z in ball ζ R, h z := by
  have hfin : (Γ ∩ ball ζ (R - r)).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ z in ball ζ R, h z) / Real.pi)
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have := card_le_of_thin hr ζ hthin hint F hF
    rw [hcard, ← le_div_iff₀ Real.pi_pos] at this
    linarith
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card _ hfin]
  exact card_le_of_thin hr ζ hthin hint _ (by rw [hfin.coe_toFinset])

/-- The mass of an annulus. -/
lemma setIntegral_ball_le_add {F : ℂ → ℝ} {M : ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z)
    (hM : ∀ z, F z ≤ M) (ζ : ℂ) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ z in ball ζ R, F z) ≤ (∫ z in ball ζ r, F z)
      + M * (Real.pi * R ^ 2 - Real.pi * r ^ 2) := by
  have hsub : ball ζ r ⊆ ball ζ R := ball_subset_ball h
  have hint := integrableOn_ball_of_bounded hF h0 hM ζ R
  have hdiff := setIntegral_sdiff (μ := volume) (f := F) measurableSet_ball hint hsub
  have : (∫ z in ball ζ R \ ball ζ r, F z) ≤ M * (Real.pi * R ^ 2 - Real.pi * r ^ 2) := by
    calc _ ≤ ∫ _ in ball ζ R \ ball ζ r, M :=
          setIntegral_mono_on (hint.mono_set sdiff_subset)
            (integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne))
            (measurableSet_ball.diff measurableSet_ball) fun w _ ↦ hM w
      _ = _ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_sdiff hsub measurableSet_ball
            measure_ball_lt_top.ne, measureReal_ball_complex ζ (hr.trans h),
            measureReal_ball_complex ζ hr, mul_comm]
  linarith

/-- The density quotient on one large disc. -/
lemma densityQuot_le_of_thin {a : ℂ → ℝ} {M' δ r R' : ℝ} (ha : Measurable a)
    (hap0 : ∀ z, 0 ≤ a z / p) (hle : ∀ z, a z / p ≤ M') (hM'0 : 0 < M') (hr : 0 < r) (hδ : 0 < δ)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (2 / p * a z - δ))
    (hge : ∀ᵐ z, δ / 2 ≤ a z / p)
    (hR' : max 1 (4 * M' * (2 * r + r ^ 2) / δ) ≤ R') (ζ : ℂ) :
    BD.densityQuot (volume.withDensity fun z ↦ ENNReal.ofReal (a z / p)) Γ R' ζ
      ≤ ENNReal.ofReal (2 / Real.pi - δ / (2 * M' * Real.pi)) := by
  set μ : Measure ℂ := volume.withDensity fun z ↦ ENNReal.ofReal (a z / p) with hμ
  have hint : ∀ ζ R, IntegrableOn (fun z ↦ a z / p) (ball ζ R) := fun ζ R ↦
    integrableOn_ball_of_bounded (ha.div_const p) hap0 hle ζ R
  set c : ℝ := δ / (2 * M' * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  have hR'1 : 1 ≤ R' := (le_max_left _ _).trans hR'
  have hR'0 : 0 < R' := one_pos.trans_le hR'1
  have hR'δ : 4 * M' * (2 * r + r ^ 2) ≤ R' * δ :=
    (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hR')
  set I : ℝ := ∫ z in ball ζ R', a z / p with hI
  set J : ℝ := ∫ z in ball ζ (R' + r), a z / p with hJ
  have hsmall := ncard_le_of_thin (h := fun z ↦ 2 * (a z / p) - δ) (R := R' + r) hr ζ
    (by
      filter_upwards [hthin] with z hz
      rwa [show 2 * (a z / p) - δ = 2 / p * a z - δ by ring])
    (((hint ζ _).const_mul 2).sub (integrableOn_const measure_ball_lt_top.ne))
  rw [add_sub_cancel_right, integral_sub ((hint ζ _).const_mul 2)
    (integrableOn_const measure_ball_lt_top.ne), integral_const_mul, setIntegral_const,
    smul_eq_mul, measureReal_ball_complex ζ (by positivity : (0 : ℝ) ≤ R' + r), ← hJ] at hsmall
  obtain ⟨hfin, hn⟩ := hsmall
  set n : ℕ := (Γ ∩ ball ζ R').ncard with hncard
  have hJI : J ≤ I + M' * (Real.pi * (R' + r) ^ 2 - Real.pi * R' ^ 2) :=
    setIntegral_ball_le_add (ha.div_const p) hap0 hle ζ hR'0.le (by linarith)
  have hIlow : δ / 2 * (Real.pi * R' ^ 2) ≤ I := by
    have := setIntegral_mono_ae (integrableOn_const (C := δ / 2) measure_ball_lt_top.ne)
      (hint ζ R') hge
    rwa [setIntegral_const, smul_eq_mul, measureReal_ball_complex ζ hR'0.le, mul_comm] at this
  have hIup : I ≤ M' * (Real.pi * R' ^ 2) := by
    have h := (setIntegral_ball_mem (ha.div_const p) hap0 hle ζ hR'0.le).2
    exact h
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hIlow
  have herr : 2 * M' * (2 * R' * r + r ^ 2) ≤ δ * R' ^ 2 / 2 := by
    have h1 : 2 * R' * r + r ^ 2 ≤ R' * (2 * r + r ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hR'1 (sq_nonneg r)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M'),
      mul_le_mul_of_nonneg_left hR'δ hR'0.le]
  have hnI : (n : ℝ) * Real.pi ≤ 2 * I - Real.pi * (δ * R' ^ 2 / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left herr Real.pi_pos.le,
      mul_nonneg (mul_nonneg hδ.le Real.pi_pos.le)
        (by positivity : (0 : ℝ) ≤ 2 * R' * r + r ^ 2)]
  have hcI : c * I ≤ δ * R' ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hIup hc0.le
    have heq : c * (M' * (Real.pi * R' ^ 2)) = δ * R' ^ 2 / 2 := by
      rw [hc]; field_simp
    linarith
  have hfinal : (n : ℝ) ≤ (2 / Real.pi - c) * I := by
    refine le_of_mul_le_mul_right ?_ Real.pi_pos
    have heq : (2 / Real.pi - c) * I * Real.pi = 2 * I - Real.pi * (c * I) := by
      field_simp
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hcI Real.pi_pos.le]
  have hμ' : μ (ball ζ R') = ENNReal.ofReal I := by
    rw [hμ, withDensity_apply _ measurableSet_ball, hI,
      ofReal_integral_eq_lintegral_ofReal (hint ζ R') (ae_of_all _ hap0)]
  have hcoef : 0 ≤ 2 / Real.pi - c :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg n).trans hfinal) hI0
  rw [BD.densityQuot, hμ', ← hfin.cast_ncard_eq, ← hncard]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hcoef, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- **The density lemma.** If `Δψ = a / p` with `a` bounded and `Γ` is thin with respect to
`(2 / p) a`, then the upper density of `Γ` is smaller than the critical one. -/
lemma upperDensity_lt_of_thin {a : ℂ → ℝ} {M δ r : ℝ} (ha : Measurable a) (ha0 : ∀ z, 0 ≤ a z)
    (haM : ∀ z, a z ≤ M) (hp : 0 < p) (hr : 0 < r) (hδ : 0 < δ)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (2 / p * a z - δ)) :
    BD.upperDensity (volume.withDensity fun z ↦ ENNReal.ofReal (a z / p)) Γ
      < BD.criticalDensity := by
  set μ : Measure ℂ := volume.withDensity fun z ↦ ENNReal.ofReal (a z / p)
  have hge : ∀ᵐ z, δ / 2 ≤ a z / p := by
    filter_upwards [hthin] with z hz
    have := ENNReal.ofReal_pos.1 (zero_le.trans_lt hz)
    have heq : 2 / p * a z = 2 * (a z / p) := by ring
    linarith
  set M' : ℝ := M / p
  have hle : ∀ z, a z / p ≤ M' := fun z ↦ div_le_div_of_nonneg_right (haM z) hp.le
  have hmM : δ / 2 ≤ M' := by
    obtain ⟨z, hz⟩ := hge.exists
    exact hz.trans (hle z)
  have hM'0 : 0 < M' := (half_pos hδ).trans_le hmM
  have hap0 : ∀ z, 0 ≤ a z / p := fun z ↦ div_nonneg (ha0 z) hp.le
  have key : ∀ R' ≥ max 1 (4 * M' * (2 * r + r ^ 2) / δ), ∀ ζ : ℂ,
      BD.densityQuot μ Γ R' ζ ≤ ENNReal.ofReal (2 / Real.pi - δ / (2 * M' * Real.pi)) :=
    fun R' hR' ζ ↦ densityQuot_le_of_thin ha hap0 hle hM'0 hr hδ hthin hge hR' ζ
  have hc0 : 0 < δ / (2 * M' * Real.pi) := by positivity
  have hup : BD.upperDensity μ Γ
      ≤ ENNReal.ofReal (2 / Real.pi - δ / (2 * M' * Real.pi)) := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (max 1 (4 * M' * (2 * r + r ^ 2) / δ))] with R' hR'
    exact iSup_le (key R' hR')
  refine hup.trans_lt ?_
  rw [BD.criticalDensity, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

/-- A thin sequence for `(2 / p) Δψ p` is interpolating for the weight `ψ` of MR1655834. -/
lemma bd_interpolating_of_thin {ψ a : ℂ → ℝ} {M δ r : ℝ} (hψ : Continuous ψ) (ha : Measurable a)
    (ha0 : ∀ z, 0 ≤ a z) (haM : ∀ z, a z ≤ M)
    (hweak : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ z, ψ z * BOC.lap χ z = ∫ z, a z / p * χ z)
    (hp : 1 ≤ p) (hΓ : BOC.IsSeparated Γ) (hr : 0 < r) (hδ : 0 < δ)
    (hthin : ∀ᵐ z, count Γ r z < ENNReal.ofReal (2 / p * a z - δ)) :
    BD.IsInterpolating ψ (ENNReal.ofReal p) Γ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hge : ∀ᵐ z, δ / 2 ≤ a z / p := by
    filter_upwards [hthin] with z hz
    have := ENNReal.ofReal_pos.1 (zero_le.trans_lt hz)
    have heq : 2 / p * a z = 2 * (a z / p) := by ring
    linarith
  have hle : ∀ z, a z / p ≤ M / p := fun z ↦ div_le_div_of_nonneg_right (haM z) hp0.le
  have hmM : δ / 2 ≤ M / p := by
    obtain ⟨z, hz⟩ := hge.exists
    exact hz.trans (hle z)
  set ρ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (a z / p) with hρ
  have hρm : Measurable ρ := (ha.div_const p).ennreal_ofReal
  have hmu : ∀ E : Set ℂ, MeasurableSet E →
      volume.withDensity ρ E ≤ ENNReal.ofReal (M / p) * volume E := by
    intro E hE
    rw [withDensity_apply _ hE, ← setLIntegral_const]
    exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z)
  have hw : BD.IsBoundedLapWeight ψ (volume.withDensity ρ) (δ / 2) (M / p) := by
    refine ⟨⟨hψ, ?_, fun χ hχ hc ↦ ?_⟩, half_pos hδ, hmM, fun E hE ↦ ?_, hmu⟩
    · refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
      exact (hmu _ measurableSet_ball).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    · have h : ∫ z, χ z ∂(volume.withDensity ρ) = ∫ z, a z / p * χ z := by
        rw [integral_withDensity_eq_integral_toReal_smul hρm
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          simp [hρ, ENNReal.toReal_ofReal (div_nonneg (ha0 w) hp0.le)])
      rw [h]
      exact hweak χ hχ hc
    · rw [withDensity_apply _ hE, ← setLIntegral_const]
      exact lintegral_mono_ae (ae_restrict_of_ae (by
        filter_upwards [hge] with z hz using ENNReal.ofReal_le_ofReal hz))
  exact BD.theorem2_sufficiency hw (ENNReal.one_le_ofReal.2 hp) hΓ
    (upperDensity_lt_of_thin ha ha0 haM hp0 hr hδ hthin)

/-! ### Theorem 4.3 -/

/-- **Theorem 4.3**, for every `1 ≤ p < ∞`: a uniformly separated sequence which is thin with
respect to `(2 / p) Δφ` is interpolating for `F^p_φ`. -/
theorem theorem4_3 (hφ : IsBoundedWeight φ g) (hp : 1 ≤ p) (hΓ : BOC.IsSeparated Γ)
    (h : IsThin (fun z ↦ 2 / p * g z) Γ) : IsInterpolating p φ Γ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨M, hM⟩ := hφ.bounded
  obtain ⟨r, hr, δ, hδ, hthin⟩ := h
  refine isInterpolating_of_bd hp0 hφ.continuous
    (bd_interpolating_of_thin (hφ.continuous.div_const p) hφ.measurable hφ.nonneg hM
      (fun χ hχ hc ↦ ?_) hp hΓ hr hδ hthin)
  simp only [div_mul_eq_mul_div, integral_div, hφ.laplacian_eq χ hχ hc]

lemma count_lt_ofReal {r x : ℝ} (hr : 0 < r) {z : ℂ} (hfin : (Γ ∩ ball z r).Finite)
    (h : ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 < x) : count Γ r z < ENNReal.ofReal x := by
  have h0 : (0 : ℝ) ≤ ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by positivity
  rw [count, ← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt h)).2 h

/-- Theorem 4.3 for the average of a `C²` weight over discs. -/
lemma interpolating_phiAvg {Φ : ℂ → ℝ} (hΦ : BOC.GoodWeight Φ) {M ρ δ : ℝ}
    (hM : ∀ z, BOC.lap Φ z ≤ M) (hp : 1 ≤ p) (hΓ : BOC.IsSeparated Γ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hthin : ∀ z, (Γ ∩ ball z ρ).Finite ∧
      ((Γ ∩ ball z ρ).ncard : ℝ) / ρ ^ 2 < BOC.avgLap Φ z ρ - δ) :
    IsInterpolating p (fun z ↦ p * ((1 / 2 : ℝ) * BOC.phiAvg Φ ρ z)) Γ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set Ψ := BOC.phiAvg Φ ρ with hΨ
  have hΨw : BOC.GoodWeight Ψ := BOC.goodWeight_phiAvg hΦ hρ
  set ψ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Ψ z with hψ
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_const.mul hΨw.contDiff
  have hlapψ : ∀ z, BD.paperLap ψ z = 1 / 2 * BOC.avgLap Φ z ρ := fun z ↦ by
    rw [BD.paperLap_eq_boc_lap, hψ, BOC.lap_const_mul _ hΨw.contDiff.contDiffAt,
      hΨ, BOC.lap_phiAvg hΦ.contDiff]
  have havg : ∀ z, δ < BOC.avgLap Φ z ρ ∧ BOC.avgLap Φ z ρ ≤ M := by
    intro z
    constructor
    · have h0 : (0 : ℝ) ≤ ((Γ ∩ ball z ρ).ncard : ℝ) / ρ ^ 2 := by positivity
      linarith [(hthin z).2]
    · rw [← BOC.lap_phiAvg hΦ.contDiff]
      have hb : BOC.lap Ψ z ≤ M := by
        rw [hΨ, BOC.lap_phiAvg hΦ.contDiff, BOC.avgLap, inv_mul_le_iff₀ (by positivity),
          mul_comm]
        have hc : Continuous (BOC.lap Φ) :=
          continuousOn_univ.mp (BOC.continuousOn_lap isOpen_univ hΦ.contDiff.contDiffOn)
        exact (setIntegral_ball_mem hc.measurable hΦ.lap_nonneg hM z hρ.le).2
      exact hb
  have hmM : δ / 2 ≤ M / 2 := by linarith [(havg 0).1, (havg 0).2]
  have hw := BD.isBoundedLapWeight_of_contDiff hψ2 (half_pos hδ) hmM (fun z ↦ by
    rw [hlapψ]; constructor <;> linarith [(havg z).1, (havg z).2])
  have hcont : Continuous (BD.paperLap ψ) := by
    have : BD.paperLap ψ = BOC.lap ψ := rfl
    rw [this]
    exact continuousOn_univ.mp (BOC.continuousOn_lap isOpen_univ hψ2.contDiffOn)
  have hpos : ∀ z, 0 ≤ BD.paperLap ψ z := fun z ↦ by
    rw [hlapψ]; linarith [(havg z).1]
  have hint : BD.IsInterpolating (fun z ↦ (p * ψ z) / p) (ENNReal.ofReal p) Γ := by
    have heq : (fun z ↦ (p * ψ z) / p) = ψ := by
      funext z; rw [mul_div_cancel_left₀ _ hp0.ne']
    rw [heq]
    refine bd_interpolating_of_thin (a := fun z ↦ p * BD.paperLap ψ z) (M := p * (M / 2))
      (δ := δ) (r := ρ) hψ2.continuous (hcont.measurable.const_mul p)
      (fun z ↦ mul_nonneg hp0.le (hpos z))
      (fun z ↦ mul_le_mul_of_nonneg_left (by rw [hlapψ]; linarith [(havg z).2]) hp0.le)
      (fun χ hχ hc ↦ ?_) hp hΓ hρ hδ (ae_of_all _ fun z ↦ ?_)
    · change ∫ z, ψ z * BD.paperLap χ z = _
      rw [hw.subharmonic.laplacian_eq χ hχ hc, integral_withDensity_eq_integral_toReal_smul
        hcont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        simp only [ENNReal.toReal_ofReal (hpos w), smul_eq_mul,
          mul_div_cancel_left₀ _ hp0.ne'])
    · refine count_lt_ofReal hρ (hthin z).1 ((hthin z).2.trans_eq ?_)
      rw [hlapψ]; field_simp
  exact isInterpolating_of_bd hp0 (continuous_const.mul hψ2.continuous) hint

lemma isBoundedWeight_const_mul (hφ : IsBoundedWeight φ g) {c : ℝ} (hc : 0 ≤ c) :
    IsBoundedWeight (fun z ↦ c * φ z) (fun z ↦ c * g z) := by
  obtain ⟨M, hM⟩ := hφ.bounded
  refine ⟨continuous_const.mul hφ.continuous, hφ.measurable.const_mul c,
    fun z ↦ mul_nonneg hc (hφ.nonneg z), ⟨c * M, fun z ↦ mul_le_mul_of_nonneg_left (hM z) hc⟩,
    fun χ hχ hcχ ↦ ?_⟩
  simp only [mul_assoc, integral_const_mul, hφ.laplacian_eq χ hχ hcχ]

/-- **Theorem 4.3** with the averaged condition of Theorem 2.4. -/
theorem theorem4_3_avg (hφ : IsBoundedWeight φ g) (hp : 1 ≤ p) (hΓ : BOC.IsSeparated Γ)
    (h : IsThinAvg (fun z ↦ 2 / p * g z) Γ) : IsInterpolating p φ Γ := by
  have : 0 < p := one_pos.trans_le hp
  have h2p : 0 < 2 / p := by positivity
  obtain ⟨Φ, K, hΦ, hK, ρ, hρ, δ, hδ, hthin⟩ :=
    exists_smooth_thinAvg (isBoundedWeight_const_mul hφ h2p.le) h
  obtain ⟨M, hM⟩ := hΦ.lap_bdd
  have hM' : ∀ z, |BOC.lap Φ z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hΦ.lap_nonneg z)]; exact hM z
  refine isInterpolating_of_abs_sub_le (K := p / 2 * (K + 128 * M * ρ ^ 2)) (fun z ↦ ?_)
    (interpolating_phiAvg hΦ hM hp hΓ hρ hδ hthin)
  have h1 : |2 / p * φ z - BOC.phiAvg Φ ρ z| ≤ K + 128 * M * ρ ^ 2 := by
    refine (abs_sub_le _ (Φ z) _).trans (add_le_add (hK z) ?_)
    rw [abs_sub_comm]
    exact BOC.abs_phiAvg_sub_le hΦ.contDiff hM' hρ z
  have heq : φ z - p * ((1 / 2 : ℝ) * BOC.phiAvg Φ ρ z)
      = p / 2 * (2 / p * φ z - BOC.phiAvg Φ ρ z) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < p / 2)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Tesi.Interpolation
