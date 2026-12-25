/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated

/-!
# M10 auxiliary: convolution of the pointwise inequality (10.4)

Pure measure-theoretic helpers for `BD.theorem2_necessity` (pp. 263–264): Tonelli bounds for
the convolution of the pointwise inequality (10.4) over a large disc, and the passage to
`upperDensity μ Γ < criticalDensity`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BD

section Basic

variable {μ : Measure ℂ} {M : ℝ}

/-- A measure bounded by a multiple of Lebesgue measure is finite on compact sets. -/
lemma isFiniteMeasureOnCompacts_of_le
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  refine lt_of_le_of_lt (measure_mono hR) (lt_of_le_of_lt (hμ _ measurableSet_ball) ?_)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- Upper bound `μ (B(w, s)) ≤ M π s²`. -/
lemma mu_ball_le (hM : 0 ≤ M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E) (w : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : μ (ball w s) ≤ ENNReal.ofReal (M * (Real.pi * s ^ 2)) := by
  refine (hμ _ measurableSet_ball).trans ?_
  rw [BOC.volume_ball_complex w hs, ENNReal.ofReal_mul hM]

/-- Lower bound `m π s² ≤ μ (B(w, s))`. -/
lemma mu_ball_ge {m : ℝ} (hm : 0 ≤ m)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ μ E) (w : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : ENNReal.ofReal (m * (Real.pi * s ^ 2)) ≤ μ (ball w s) := by
  refine le_trans ?_ (hμ _ measurableSet_ball)
  rw [BOC.volume_ball_complex w hs, ENNReal.ofReal_mul hm]

/-- `(w, s) ↦ μ (B(w, s))` is jointly measurable. -/
lemma measurable_mu_ball [SFinite μ] : Measurable (fun p : ℂ × ℝ ↦ μ (ball p.1 p.2)) := by
  have hU : IsOpen {x : (ℂ × ℝ) × ℂ | dist x.2 x.1.1 < x.1.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hmeas : Measurable fun x : (ℂ × ℝ) × ℂ ↦
      ({x : (ℂ × ℝ) × ℂ | dist x.2 x.1.1 < x.1.2}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
    measurable_const.indicator hU.measurableSet
  have := hmeas.lintegral_prod_right' (ν := μ)
  convert this using 2 with p
  rw [← lintegral_indicator_one (μ := μ) measurableSet_ball]
  congr 1

/-- Integral of `π s` over `(a, b)`. -/
lemma lintegral_pi_mul_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.pi * s) =
      ENNReal.ofReal (Real.pi * (b ^ 2 - a ^ 2) / 2) := by
  have hint : IntegrableOn (fun s : ℝ ↦ Real.pi * s) (Ioo a b) :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun s hs ↦ by
        simpa using mul_nonneg Real.pi_pos.le (ha.trans hs.1.le)))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Tonelli: `∫_{B(z,R)} μ(B(w,s)) dw ≤ π s² μ(B(z, R+s))`. -/
lemma lintegral_ball_mu_le [SFinite μ] (z : ℂ) {R s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ w in ball z R, μ (ball w s) ≤
      ENNReal.ofReal (Real.pi * s ^ 2) * μ (ball z (R + s)) := by
  have hmeas : Measurable (fun p : ℂ × ℂ ↦
      (ball p.1 s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) := by
    have : IsOpen {p : ℂ × ℂ | dist p.2 p.1 < s} := isOpen_lt (by fun_prop) (by fun_prop)
    exact measurable_const.indicator this.measurableSet
  have h1 : ∀ w : ℂ, μ (ball w s) = ∫⁻ ζ, (ball w s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ ∂μ :=
    fun w ↦ (lintegral_indicator_one measurableSet_ball).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap (μ := volume.restrict (ball z R)) (ν := μ)
    (f := fun w ζ ↦ (ball w s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ) hmeas.aemeasurable]
  have h2 : ∀ ζ : ℂ, ∫⁻ w in ball z R, (ball w s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ ≤
      (ball z (R + s)).indicator (fun _ ↦ ENNReal.ofReal (Real.pi * s ^ 2)) ζ := by
    intro ζ
    have : ∀ w : ℂ, (ball w s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ =
        (ball ζ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := by
      intro w; simp [Set.indicator, mem_ball, dist_comm]
    simp_rw [this]
    rw [lintegral_indicator_const measurableSet_ball, one_mul,
      Measure.restrict_apply measurableSet_ball]
    by_cases hζ : ζ ∈ ball z (R + s)
    · rw [Set.indicator_of_mem hζ, ← BOC.volume_ball_complex ζ hs]
      exact measure_mono inter_subset_left
    · rw [Set.indicator_of_notMem hζ]
      have : ball ζ s ∩ ball z R = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw ↦ hζ ?_
        rw [mem_ball]
        have h3 := dist_triangle ζ w z
        have h4 := dist_comm ζ w
        have h5 := hw.2
        have h6 := hw.1
        rw [mem_ball] at h5 h6
        linarith
      rw [this, measure_empty]
  calc _ ≤ ∫⁻ ζ, (ball z (R + s)).indicator (fun _ ↦ ENNReal.ofReal (Real.pi * s ^ 2)) ζ ∂μ :=
        lintegral_mono h2
    _ = _ := lintegral_indicator_const measurableSet_ball _

lemma ofReal_inv_mul_ofReal_sq {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (1 / s) * ENNReal.ofReal (Real.pi * s ^ 2) = ENNReal.ofReal (Real.pi * s) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Convolution of the right-hand side of (10.4): after integrating over `w ∈ B(z, R)`,
`∫₀^{r₀} μ(B(w,s))/s ds` contributes at most `(π r₀² / 2) μ(B(z, R + r₀))`. -/
lemma lintegral_conv_rhs [SFinite μ] [IsFiniteMeasureOnCompacts μ] (z : ℂ) {R r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) :
    ∫⁻ w in ball z R, ∫⁻ s in Ioo 0 r₀, ENNReal.ofReal (1 / s) * μ (ball w s) ≤
      ENNReal.ofReal (Real.pi * r₀ ^ 2 / 2) * μ (ball z (R + r₀)) := by
  have hmeas : Measurable (fun p : ℂ × ℝ ↦ ENNReal.ofReal (1 / p.2) * μ (ball p.1 p.2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_snd)).mul measurable_mu_ball
  rw [lintegral_lintegral_swap (μ := volume.restrict (ball z R)) (ν := volume.restrict (Ioo 0 r₀))
    (f := fun w s ↦ ENNReal.ofReal (1 / s) * μ (ball w s)) hmeas.aemeasurable]
  calc _ ≤ ∫⁻ s in Ioo 0 r₀, ENNReal.ofReal (Real.pi * s) * μ (ball z (R + r₀)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc _ ≤ ENNReal.ofReal (1 / s) * (ENNReal.ofReal (Real.pi * s ^ 2) *
                μ (ball z (R + r₀))) := by
              gcongr
              exact (lintegral_ball_mu_le z hs.1.le).trans (mul_le_mul' le_rfl (measure_mono
                (ball_subset_ball (by linarith [hs.2]))))
          _ = _ := by rw [← mul_assoc, ofReal_inv_mul_ofReal_sq hs.1]
    _ = _ := by
        rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne, lintegral_pi_mul_Ioo le_rfl hr₀]
        simp

/-- Convolution of the left-hand side of (10.4): each point `γ ∈ Γ ∩ B(z, R - r₀)` contributes
`∫₂^{r₀} π s ds = (π/2)(r₀² - 4)`. -/
lemma lintegral_conv_lhs (Γ : Set ℂ) (z : ℂ) {R r₀ : ℝ} (t : Finset ℂ)
    (ht : ∀ γ ∈ t, γ ∈ Γ ∧ γ ∈ ball z (R - r₀)) (hr₀ : 2 ≤ r₀) :
    ENNReal.ofReal (Real.pi * (r₀ ^ 2 - 2 ^ 2) / 2) * t.card ≤
      ∫⁻ w in ball z R, ∫⁻ s in Ioo 2 r₀,
        ENNReal.ofReal (1 / s) * ((Γ ∩ ball w s).encard : ℝ≥0∞) := by
  classical
  have hmeasγ : ∀ γ : ℂ, Measurable (fun p : ℂ × ℝ ↦
      (ball γ p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) := by
    intro γ
    have : IsOpen {p : ℂ × ℝ | dist p.1 γ < p.2} := isOpen_lt (by fun_prop) (by fun_prop)
    exact measurable_const.indicator this.measurableSet
  have hpt : ∀ w : ℂ, ∀ s : ℝ,
      ∑ γ ∈ t, (ball γ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ≤ ((Γ ∩ ball w s).encard : ℝ≥0∞) := by
    intro w s
    have h1 : ∑ γ ∈ t, (ball γ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w =
        ((t.filter fun γ ↦ w ∈ ball γ s).card : ℝ≥0∞) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp [Set.indicator]
    rw [h1]
    have h2 : (((t.filter fun γ ↦ w ∈ ball γ s) : Set ℂ)).encard ≤ (Γ ∩ ball w s).encard := by
      refine Set.encard_le_encard fun γ hγ ↦ ?_
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_ball] at hγ
      exact ⟨(ht γ hγ.1).1, by rw [mem_ball, dist_comm]; exact hγ.2⟩
    rw [Set.encard_coe_eq_coe_finsetCard] at h2
    exact_mod_cast ENat.toENNReal_le.mpr h2
  calc _ ≤ ∫⁻ w in ball z R, ∫⁻ s in Ioo 2 r₀,
          ENNReal.ofReal (1 / s) * ∑ γ ∈ t, (ball γ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := ?_
    _ ≤ _ := lintegral_mono fun w ↦ lintegral_mono fun s ↦ mul_le_mul' le_rfl (hpt w s)
  have hmeas : Measurable (fun p : ℂ × ℝ ↦ ENNReal.ofReal (1 / p.2) *
      ∑ γ ∈ t, (ball γ p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_snd)).mul
      (Finset.measurable_sum _ fun γ _ ↦ hmeasγ γ)
  rw [lintegral_lintegral_swap (μ := volume.restrict (ball z R)) (ν := volume.restrict (Ioo 2 r₀))
    (f := fun w s ↦ ENNReal.ofReal (1 / s) *
      ∑ γ ∈ t, (ball γ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) hmeas.aemeasurable]
  calc _ = ∫⁻ s in Ioo 2 r₀, ENNReal.ofReal (Real.pi * s) * t.card := by
        rw [lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _), lintegral_pi_mul_Ioo (by norm_num)
          hr₀]
    _ ≤ _ := ?_
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun γ _ ↦ (measurable_const.indicator measurableSet_ball)]
  have hγ : ∀ γ ∈ t, ∫⁻ w in ball z R, (ball γ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w =
      ENNReal.ofReal (Real.pi * s ^ 2) := by
    intro γ hγ
    rw [lintegral_indicator_const measurableSet_ball, one_mul, Measure.restrict_apply
      measurableSet_ball,
      inter_eq_self_of_subset_left (ball_subset_ball' ?_),
      BOC.volume_ball_complex γ (by linarith [hs.1])]
    have := (mem_ball.1 (ht γ hγ).2)
    linarith [hs.2]
  rw [Finset.sum_congr rfl hγ, Finset.sum_const, nsmul_eq_mul, mul_comm (t.card : ℝ≥0∞),
    ← mul_assoc, ofReal_inv_mul_ofReal_sq (by linarith [hs.1])]

/-- Integrability of `s ↦ μ(B(w, s)) / s` on `(0, r)`. -/
lemma integrableOn_mu_ball_div [IsFiniteMeasureOnCompacts μ] (hM : 0 ≤ M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E) (w : ℂ) (r : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (μ (ball w s)).toReal / s) (Ioo 0 r) := by
  have hmono : Monotone (fun s : ℝ ↦ (μ (ball w s)).toReal) := fun a b hab ↦
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hab))
  refine Measure.integrableOn_of_bounded (M := M * Real.pi * |r|) (by simp)
    ((hmono.measurable.div measurable_id).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_)
  have h1 : (μ (ball w s)).toReal ≤ M * (Real.pi * s ^ 2) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (mu_ball_le hM hμ w hs.1.le)).trans
      (ENNReal.toReal_ofReal (by have := hs.1; positivity)).le
  have hs0 := hs.1
  have hsr : s ≤ |r| := hs.2.le.trans (le_abs_self r)
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hs0]
  have : M * Real.pi * s ≤ M * Real.pi * |r| := by gcongr
  nlinarith [Real.pi_pos]

/-- Integrability of `s ↦ n_Γ(w, s) / s` on `(2, r)` for separated `Γ`. -/
lemma integrableOn_ncard_div {Γ : Set ℂ} (hΓ : IsSeparated Γ) (w : ℂ) (r : ℝ) :
    IntegrableOn (fun s : ℝ ↦ ((Γ ∩ ball w s).ncard : ℝ) / s) (Ioo 2 r) := by
  have hfin : ∀ s : ℝ, (Γ ∩ ball w s).Finite := fun s ↦ BOC.IsSeparated.finite_inter_ball hΓ w s
  have hmono : Monotone (fun s : ℝ ↦ ((Γ ∩ ball w s).ncard : ℝ)) := fun a b hab ↦ by
    change ((Γ ∩ ball w a).ncard : ℝ) ≤ ((Γ ∩ ball w b).ncard : ℝ)
    exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_right _ (ball_subset_ball hab)) (hfin b)
  refine Measure.integrableOn_of_bounded (M := ((Γ ∩ ball w r).ncard : ℝ)) (by simp)
    ((hmono.measurable.div measurable_id).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_)
  have hs2 := hs.1
  have h1 : ((Γ ∩ ball w s).ncard : ℝ) ≤ ((Γ ∩ ball w r).ncard : ℝ) := hmono hs.2.le
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
  nlinarith [(Nat.cast_nonneg ((Γ ∩ ball w s).ncard) : (0 : ℝ) ≤ _)]

/-- Conversion of the counting integral in (10.4) to a `lintegral`. -/
lemma ofReal_integral_ncard {Γ : Set ℂ} (hΓ : IsSeparated Γ) (w : ℂ) (r : ℝ) :
    ENNReal.ofReal (∫ s in Ioo 2 r, ((Γ ∩ ball w s).ncard : ℝ) / s) =
      ∫⁻ s in Ioo 2 r, ENNReal.ofReal (1 / s) * ((Γ ∩ ball w s).encard : ℝ≥0∞) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_ncard_div hΓ w r)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ by
      have := hs.1; positivity))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hfin : (Γ ∩ ball w s).Finite := BOC.IsSeparated.finite_inter_ball hΓ w s
  have : ((Γ ∩ ball w s).encard : ℝ≥0∞) = ((Γ ∩ ball w s).ncard : ℝ≥0∞) := by
    rw [← hfin.cast_ncard_eq]; simp
  rw [this, div_eq_mul_one_div, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    mul_comm]

/-- Conversion of the `μ`-integral in (10.4) to a `lintegral`. -/
lemma ofReal_integral_mu [IsFiniteMeasureOnCompacts μ] (hM : 0 ≤ M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E) (w : ℂ) (r : ℝ) :
    ENNReal.ofReal (∫ s in Ioo 0 r, (μ (ball w s)).toReal / s) =
      ∫⁻ s in Ioo 0 r, ENNReal.ofReal (1 / s) * μ (ball w s) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_mu_ball_div hM hμ w r)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ by
      have := hs.1; positivity))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [div_eq_mul_one_div, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]

/-- **Convolution step (10.7)** (pp. 263–264): if (10.4) holds at radius `r₀ ≥ 2` for every `w`,
then `(π/2)(r₀² - 4) n_Γ(z, R - r₀) + τ π R² ≤ r₀² μ(B(z, R + r₀))` for all `R ≥ r₀`. -/
theorem convolution_bound [SFinite μ] [IsFiniteMeasureOnCompacts μ] (hM : 0 ≤ M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E)
    {Γ : Set ℂ} (hΓ : IsSeparated Γ) (z : ℂ) {R r₀ τ : ℝ} (hr₀ : 2 ≤ r₀) (hR : r₀ ≤ R)
    (hτ : 0 ≤ τ)
    (H : ∀ w : ℂ, ∫ s in Ioo 2 r₀, ((Γ ∩ ball w s).ncard : ℝ) / s ≤
      2 / Real.pi * (∫ s in Ioo 0 r₀, (μ (ball w s)).toReal / s) - τ) :
    Real.pi / 2 * (r₀ ^ 2 - 4) * ((Γ ∩ ball z (R - r₀)).ncard : ℝ) + τ * (Real.pi * R ^ 2) ≤
      r₀ ^ 2 * (μ (ball z (R + r₀))).toReal := by
  have hr0 : 0 ≤ r₀ := by linarith
  -- (10.4) in `ℝ≥0∞`
  have H' : ∀ w : ℂ, (∫⁻ s in Ioo 2 r₀, ENNReal.ofReal (1 / s) *
        ((Γ ∩ ball w s).encard : ℝ≥0∞)) + ENNReal.ofReal τ ≤ ENNReal.ofReal (2 / Real.pi) *
        ∫⁻ s in Ioo 0 r₀, ENNReal.ofReal (1 / s) * μ (ball w s) := by
    intro w
    rw [← ofReal_integral_ncard hΓ, ← ofReal_integral_mu hM hμ,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ by
        have := hs.1; positivity) hτ]
    exact ENNReal.ofReal_le_ofReal (by linarith [H w])
  have hfin : (Γ ∩ ball z (R - r₀)).Finite := BOC.IsSeparated.finite_inter_ball hΓ z _
  have hlhs := lintegral_conv_lhs Γ z (R := R) (r₀ := r₀) hfin.toFinset
    (fun γ hγ ↦ by simpa using (hfin.mem_toFinset.1 hγ)) hr₀
  have hrhs := lintegral_conv_rhs (μ := μ) z (R := R) hr0
  have hint := lintegral_mono (μ := volume.restrict (ball z R)) H'
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const, BOC.volume_ball_complex z (by linarith)] at hint
  have hcard : (hfin.toFinset.card : ℝ≥0∞) = ((Γ ∩ ball z (R - r₀)).ncard : ℝ≥0∞) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  have key : ENNReal.ofReal (Real.pi * (r₀ ^ 2 - 2 ^ 2) / 2) *
        ((Γ ∩ ball z (R - r₀)).ncard : ℝ≥0∞) + ENNReal.ofReal τ * ENNReal.ofReal (Real.pi * R ^ 2) ≤
      ENNReal.ofReal (2 / Real.pi) * (ENNReal.ofReal (Real.pi * r₀ ^ 2 / 2) *
        μ (ball z (R + r₀))) := by
    rw [← hcard]
    exact (add_le_add hlhs le_rfl).trans (hint.trans (mul_le_mul' le_rfl hrhs))
  have hμfin : μ (ball z (R + r₀)) ≠ ⊤ := measure_ball_lt_top.ne
  have hx : 0 ≤ Real.pi * (r₀ ^ 2 - 2 ^ 2) / 2 := by
    have : (0 : ℝ) ≤ r₀ ^ 2 - 2 ^ 2 := by nlinarith
    positivity
  have eL : ENNReal.ofReal (Real.pi * (r₀ ^ 2 - 2 ^ 2) / 2) *
        ((Γ ∩ ball z (R - r₀)).ncard : ℝ≥0∞) +
      ENNReal.ofReal τ * ENNReal.ofReal (Real.pi * R ^ 2) =
      ENNReal.ofReal (Real.pi * (r₀ ^ 2 - 2 ^ 2) / 2 * ((Γ ∩ ball z (R - r₀)).ncard : ℝ) +
        τ * (Real.pi * R ^ 2)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx,
      ENNReal.ofReal_mul hτ, ENNReal.ofReal_natCast]
  rw [eL, ← ENNReal.ofReal_toReal hμfin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have e : 2 / Real.pi * (Real.pi * r₀ ^ 2 / 2 * (μ (ball z (R + r₀))).toReal) =
      r₀ ^ 2 * (μ (ball z (R + r₀))).toReal := by field_simp
  rw [e] at key
  nlinarith [key]

/-- Annulus estimate `μ(B(z, r + ρ)) ≤ μ(B(z, r)) + M π (2 r ρ + ρ²)`. -/
lemma mu_ball_add_le (hM : 0 ≤ M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E) (z : ℂ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    μ (ball z (r + ρ)) ≤ μ (ball z r) + ENNReal.ofReal (M * (Real.pi * (2 * r * ρ + ρ ^ 2))) := by
  have hsub : ball z r ⊆ ball z (r + ρ) := ball_subset_ball (by linarith)
  have hdiff : volume (ball z (r + ρ) \ ball z r) =
      ENNReal.ofReal (Real.pi * (2 * r * ρ + ρ ^ 2)) := by
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      BOC.volume_ball_complex z hr, BOC.volume_ball_complex z (by linarith),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  calc μ (ball z (r + ρ)) ≤ μ (ball z r) + μ (ball z (r + ρ) \ ball z r) :=
        (measure_mono (fun x hx ↦ by
          by_cases h : x ∈ ball z r
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩)).trans (measure_union_le _ _)
    _ ≤ _ := by
        gcongr
        refine (hμ _ (measurableSet_ball.diff measurableSet_ball)).trans ?_
        rw [hdiff, ENNReal.ofReal_mul hM]

/-- Pure algebra behind Step 3 of the proof (pp. 263–264). -/
lemma density_algebra {M τ r₀ r n μ' A π : ℝ} (hM : 0 < M) (hπ : 0 < π) (hr₀ : 2 < r₀)
    (hτ : 4 * M < τ) (hr : 0 < r) (hrR : 8 * M * r₀ ^ 3 / (τ - 4 * M) ≤ r)
    (hμ' : μ' ≤ M * (π * r ^ 2))
    (hA : A ≤ μ' + M * (π * (2 * r * (2 * r₀) + (2 * r₀) ^ 2)))
    (hconv : π / 2 * (r₀ ^ 2 - 4) * n + τ * (π * (r + r₀) ^ 2) ≤ r₀ ^ 2 * A) :
    n ≤ (2 / π - (τ - 4 * M) / (π * M * (r₀ ^ 2 - 4))) * μ' := by
  have ha : 0 < r₀ ^ 2 - 4 := by nlinarith
  have hc : 0 < τ - 4 * M := by linarith
  have hR : 8 * M * r₀ ^ 3 ≤ (τ - 4 * M) * r := by
    have := (div_le_iff₀ hc).1 hrR
    linarith
  have h1 : 0 < π * (r + r₀) ^ 2 := by positivity
  have h2 : r ^ 2 ≤ (r + r₀) ^ 2 := by nlinarith
  have h3 : 4 * μ' ≤ 4 * M * (π * (r + r₀) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hM.le hπ.le)]
  have h4 : 4 * M * π * r₀ ^ 3 * (r + r₀) ≤ (τ - 4 * M) / 2 * (π * (r + r₀) ^ 2) := by
    have : 8 * M * r₀ ^ 3 ≤ (τ - 4 * M) * (r + r₀) := by nlinarith [hr₀]
    nlinarith [mul_le_mul_of_nonneg_left this hπ.le, h1, sq_nonneg (r + r₀)]
  have h5 : (π / 2) * (r₀ ^ 2 - 4) * n ≤
      (r₀ ^ 2 - 4) * μ' - (τ - 4 * M) / 2 * (π * (r + r₀) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg r₀)]
  have h6 : μ' ≤ M * (π * (r + r₀) ^ 2) :=
    hμ'.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hM.le hπ.le)])
  have h7 : μ' / M ≤ π * (r + r₀) ^ 2 := by rw [div_le_iff₀ hM]; linarith [h6]
  have h8 : (π / 2) * (r₀ ^ 2 - 4) * n ≤ ((r₀ ^ 2 - 4) - (τ - 4 * M) / (2 * M)) * μ' := by
    have : (τ - 4 * M) / 2 * (μ' / M) ≤ (τ - 4 * M) / 2 * (π * (r + r₀) ^ 2) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    have e : (τ - 4 * M) / 2 * (μ' / M) = (τ - 4 * M) / (2 * M) * μ' := by field_simp
    nlinarith
  have e2 : (2 / π - (τ - 4 * M) / (π * M * (r₀ ^ 2 - 4))) * μ' =
      2 / (π * (r₀ ^ 2 - 4)) * (((r₀ ^ 2 - 4) - (τ - 4 * M) / (2 * M)) * μ') := by
    field_simp
  rw [e2]
  calc n = 2 / (π * (r₀ ^ 2 - 4)) * ((π / 2) * (r₀ ^ 2 - 4) * n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)

/-- **Pure measure-theoretic core of Theorem 2 (necessity)** (pp. 263–264, Steps 2–3): if `Γ` is
separated and the pointwise inequality (10.4) holds at some radius `r₀ > 2` with `τ > 4 M`, then
`D⁺(Γ) < 2/π`. -/
theorem upperDensity_lt_of_pointwise [SFinite μ] [IsFiniteMeasureOnCompacts μ] (hM : 0 < M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E)
    {Γ : Set ℂ} (hΓ : IsSeparated Γ) {r₀ τ : ℝ} (hr₀ : 2 < r₀) (hτ : 4 * M < τ)
    (H : ∀ w : ℂ, ∫ s in Ioo 2 r₀, ((Γ ∩ ball w s).ncard : ℝ) / s ≤
      2 / Real.pi * (∫ s in Ioo 0 r₀, (μ (ball w s)).toReal / s) - τ) :
    upperDensity μ Γ < criticalDensity := by
  have hpi := Real.pi_pos
  have ha : 0 < r₀ ^ 2 - 4 := by nlinarith
  set q : ℝ := 2 / Real.pi - (τ - 4 * M) / (Real.pi * M * (r₀ ^ 2 - 4))
  have hθ : 0 < (τ - 4 * M) / (Real.pi * M * (r₀ ^ 2 - 4)) := by positivity
  have hev : ∀ᶠ r : ℝ in atTop, ∀ z : ℂ, densityQuot μ Γ r z ≤ ENNReal.ofReal q := by
    filter_upwards [eventually_ge_atTop (max 1 (8 * M * r₀ ^ 3 / (τ - 4 * M)))] with r hr z
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr2 : 8 * M * r₀ ^ 3 / (τ - 4 * M) ≤ r := (le_max_right _ _).trans hr
    have hr0 : 0 < r := by linarith
    have hconv := convolution_bound hM.le hμ hΓ z (R := r + r₀) (r₀ := r₀) (τ := τ) hr₀.le
      (by linarith) (by linarith) H
    rw [add_sub_cancel_right, show r + r₀ + r₀ = r + 2 * r₀ by ring] at hconv
    have hA := mu_ball_add_le hM.le hμ z hr0.le (by linarith : 0 ≤ 2 * r₀)
    have hAr : (μ (ball z (r + 2 * r₀))).toReal ≤ (μ (ball z r)).toReal +
        M * (Real.pi * (2 * r * (2 * r₀) + (2 * r₀) ^ 2)) := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne,
        ENNReal.ofReal_ne_top⟩) hA
      rwa [ENNReal.toReal_add measure_ball_lt_top.ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at this
    have hμr : (μ (ball z r)).toReal ≤ M * (Real.pi * r ^ 2) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (mu_ball_le hM.le hμ z hr0.le)).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    have key := density_algebra (n := ((Γ ∩ ball z r).ncard : ℝ)) hM hpi hr₀ hτ hr0 hr2 hμr hAr
      hconv
    have hfin : (Γ ∩ ball z r).Finite := BOC.IsSeparated.finite_inter_ball hΓ z r
    have hcard : ((Γ ∩ ball z r).encard : ℝ≥0∞) = ENNReal.ofReal ((Γ ∩ ball z r).ncard : ℝ) := by
      rw [← hfin.cast_ncard_eq, ENNReal.ofReal_natCast]; simp
    unfold densityQuot
    refine ENNReal.div_le_of_le_mul ?_
    rw [hcard, ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := μ) (x := z) (r := r)).ne,
      ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal key
  have h1 : upperDensity μ Γ ≤ ENNReal.ofReal q := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with r hr
    exact iSup_le hr
  refine h1.trans_lt ?_
  unfold criticalDensity
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- `∫₀^r c s ds = c r² / 2`. -/
lemma setIntegral_const_mul_Ioo (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in Ioo 0 r, c * s = c * r ^ 2 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Derivation of (10.4) from the conclusion of `jensen_density_bound` with `ε = 1/r²`
(Step 1 of the proof of Theorem 2, p. 263, with the `+ log R` term restored). -/
theorem pointwise_of_jensen [IsFiniteMeasureOnCompacts μ] {m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hμ : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E)
    (hμm : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ μ E)
    {Γ : Set ℂ} {δ K : ℝ} (hδ : 0 < δ)
    (hJ : ∀ (R ε : ℝ), 4 ≤ R → 0 < ε → ε ≤ 1 / 2 → ∀ z : ℂ,
        ∫ s in Ioo 2 R, ((Γ ∩ ball z s).ncard : ℝ) / s ≤
          (1 - δ / R) * (2 / Real.pi) *
            (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s) +
          K * Real.log (1 / ε) + Real.log R)
    {r : ℝ} (hr : 4 ≤ r) (w : ℂ) :
    ∫ s in Ioo 2 r, ((Γ ∩ ball w s).ncard : ℝ) / s ≤
      2 / Real.pi * (∫ s in Ioo 0 r, (μ (ball w s)).toReal / s) -
        (δ * m * r - (2 * K + 1) * Real.log r - 1) := by
  have hr0 : 0 < r := by linarith
  have hε : (0 : ℝ) < 1 / r ^ 2 := by positivity
  have hε2 : 1 / r ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hJ' := hJ r (1 / r ^ 2) hr hε hε2 w
  set I : ℝ := ∫ s in Ioo 0 r, (μ (ball w s)).toReal / s with hI
  have hint1 := integrableOn_mu_ball_div hM hμ w r
  have hint2 : IntegrableOn (fun s : ℝ ↦ 1 / r ^ 2 * Real.pi * s) (Ioo 0 r) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsum : ∫ s in Ioo 0 r, ((μ (ball w s)).toReal + 1 / r ^ 2 * Real.pi * s ^ 2) / s =
      I + Real.pi / 2 := by
    have : ∫ s in Ioo 0 r, ((μ (ball w s)).toReal + 1 / r ^ 2 * Real.pi * s ^ 2) / s =
        ∫ s in Ioo 0 r, ((μ (ball w s)).toReal / s + 1 / r ^ 2 * Real.pi * s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have := hs.1
      field_simp
    rw [this, integral_add hint1 hint2, setIntegral_const_mul_Ioo _ hr0.le]
    congr 1
    field_simp
  have hlow : m * Real.pi * r ^ 2 / 2 ≤ I := by
    rw [← setIntegral_const_mul_Ioo (m * Real.pi) hr0.le]
    refine setIntegral_mono_on (((continuous_const.mul continuous_id).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self) hint1 measurableSet_Ioo fun s hs ↦ ?_
    have hs0 := hs.1
    have h1 := (ENNReal.toReal_mono measure_ball_lt_top.ne (mu_ball_ge hm.le hμm w hs0.le))
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    rw [le_div_iff₀ hs0]
    nlinarith
  have hlog : Real.log (1 / (1 / r ^ 2)) = 2 * Real.log r := by
    rw [one_div_one_div, Real.log_pow]; norm_num
  rw [hsum, hlog] at hJ'
  have hX : δ * m * r ≤ δ / r * (2 / Real.pi) * I := by
    have : δ / r * (2 / Real.pi) * (m * Real.pi * r ^ 2 / 2) = δ * m * r := by
      field_simp
    rw [← this]
    gcongr
  have hnn : 0 ≤ δ / r := by positivity
  have e : (1 - δ / r) * (2 / Real.pi) * (I + Real.pi / 2) =
      2 / Real.pi * I - δ / r * (2 / Real.pi) * I + (1 - δ / r) := by
    field_simp
  rw [e] at hJ'
  nlinarith

/-- `τ(r) = δ m r - (2K+1) log r - 1 → ∞`, so some `r₀ ≥ 4` has `τ(r₀) > 4 M`. -/
lemma exists_large_tau {δ m K M : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hK : 0 < K) :
    ∃ r₀ : ℝ, 4 ≤ r₀ ∧ 4 * M < δ * m * r₀ - (2 * K + 1) * Real.log r₀ - 1 := by
  have hc : 0 < δ * m / (2 * (2 * K + 1)) := by positivity
  have hlog := (Real.isLittleO_log_id_atTop.def hc)
  have hev : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 2 * (4 * M + 1) / (δ * m) < x ∧
      ‖Real.log x‖ ≤ δ * m / (2 * (2 * K + 1)) * ‖(id x)‖ :=
    (eventually_ge_atTop 4).and ((eventually_gt_atTop _).and hlog)
  obtain ⟨x, hx4, hxM, hxl⟩ := hev.exists
  refine ⟨x, hx4, ?_⟩
  have hx0 : 0 < x := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hx0] at hxl
  have h1 : (2 * K + 1) * Real.log x ≤ δ * m / 2 * x := by
    have := le_trans (le_abs_self _) hxl
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * K + 1)
    have e : (2 * K + 1) * (δ * m / (2 * (2 * K + 1)) * x) = δ * m / 2 * x := by field_simp
    linarith
  have h3 : 2 * (4 * M + 1) < δ * m * x := by
    have := (div_lt_iff₀ (by positivity)).1 hxM
    linarith
  nlinarith

end Basic

end BD
