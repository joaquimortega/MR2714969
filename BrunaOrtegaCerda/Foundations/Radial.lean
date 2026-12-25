/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Calculus

/-!
# Radial integrals on `E` (M01)

See `blueprint/M01_Fundamental.md` §2.

* `sphereArea E = σ_n = n · vol(B(0,1))` (`n = finrank ℝ E`), the area of the unit sphere;
  `σ₂ = 2π`.
* Polar coordinates for radial functions, Bochner and Lebesgue (`ℝ≥0∞`) versions, on `E`, on
  balls `B(x, r)` and on their complements.
* Standard integrals: `∫_{B(x,r)} |x − y|^{−s} dy = σ_n r^{n−s}/(n − s)` (`s < n`),
  `∫_{|x−y| ≥ r} |x − y|^{−s} dy = σ_n r^{n−s}/(s − n)` (`s > n`),
  `∫_{B(x,r)} log(r/|x − y|)^p dy = σ_n Γ(p+1) n^{−p−1} r^n` (`p > −1`).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- `σ_n = n · vol(B(0,1))`, the surface measure of the unit sphere of `E` (`n = finrank ℝ E`). -/
def sphereArea : ℝ :=
  finrank ℝ E * volume.real (ball (0 : E) 1)

theorem sphereArea_pos [Nontrivial E] : 0 < sphereArea E := by
  have h1 : (0:ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have h2 : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  exact mul_pos h1 h2

/-- In dimension two, `σ₂ = 2π`. -/
theorem sphereArea_of_finrank_eq_two (h : finrank ℝ E = 2) : sphereArea E = 2 * Real.pi := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hv := InnerProductSpace.volume_ball_of_dim_even (E := E) (k := 1) (by simp [h]) 0 1
  unfold sphereArea
  rw [Measure.real, hv, h]
  simp [Real.pi_pos.le]

/-- `vol(B(x, r)) = (σ_n / n) rⁿ`. -/
theorem volume_real_ball_eq [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = sphereArea E / finrank ℝ E * r ^ finrank ℝ E := by
  rw [Measure.real, Measure.addHaar_ball volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]
  have h1 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  unfold sphereArea
  simp only [Measure.real]
  field_simp

/-! ## Polar coordinates -/

/-- **Polar coordinates** (Bochner): `∫_E f(‖x‖) dx = σ_n ∫₀^∞ r^{n−1} f(r) dr`. -/
theorem integral_comp_norm [Nontrivial E] (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ = sphereArea E * ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * f r := by
  rw [integral_fun_norm_addHaar volume f]
  simp only [sphereArea, nsmul_eq_mul, smul_eq_mul]
  ring

/-- **Polar coordinates** (Lebesgue): `∫⁻_E f(‖x‖) dx = σ_n ∫⁻₀^∞ r^{n−1} f(r) dr`. -/
theorem lintegral_comp_norm [Nontrivial E] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f ‖x‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r := by
  set μ : Measure E := volume
  have h1 : ∫⁻ x : E, f ‖x‖ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x : E ↦ f ‖x‖),
      restrict_compl_singleton]
  have h2 : ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap Subtype.val) =
      ∫⁻ p, f (p.2 : ℝ) ∂μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1)) := by
    have := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
        f (p.2 : ℝ))
    simpa using this
  rw [h1, h2, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const]
  have h3 : μ.toSphere univ = ENNReal.ofReal (sphereArea E) := by
    rw [Measure.toSphere_apply_univ, sphereArea, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have h4 : ∫⁻ (y : ↑(Ioi (0 : ℝ))), f ↑y ∂Measure.volumeIoiPow (finrank ℝ E - 1) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r := by
    have hm : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (finrank ℝ E - 1)) := by
      fun_prop
    have hfm : Measurable fun r : Ioi (0 : ℝ) => f r := hf.comp measurable_subtypeVal
    rw [Measure.volumeIoiPow,
      lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable hfm.aemeasurable]
    rw [← lintegral_subtype_comap (μ := volume) measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r)]
    rfl
  rw [h3, h4, mul_comm]

/-- Polar coordinates on a ball centred at `x`. -/
theorem lintegral_ball_comp_norm_sub [Nontrivial E] (x : E) (r : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in ball x r, f ‖x - y‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s := by
  have h1 : ∫⁻ y in ball x r, f ‖x - y‖ = ∫⁻ y : E, (Iio r).indicator f ‖x - y‖ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    simp [indicator, mem_ball, dist_comm y x, dist_eq_norm]
  rw [h1, lintegral_sub_left_eq_self (fun z : E => (Iio r).indicator f ‖z‖) x,
    lintegral_comp_norm (hf.indicator measurableSet_Iio)]
  congr 1
  have h2 : ∀ s : ℝ, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * (Iio r).indicator f s =
      (Iio r).indicator (fun s => ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s) s := by
    intro s
    by_cases hs : s < r <;> simp [hs]
  simp_rw [h2]
  rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]

/-- Polar coordinates on the complement of a ball centred at `x`. -/
theorem lintegral_compl_ball_comp_norm_sub [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in (ball x r)ᶜ, f ‖x - y‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ s in Ici r, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s := by
  have h1 : ∫⁻ y in (ball x r)ᶜ, f ‖x - y‖ = ∫⁻ y : E, (Ici r).indicator f ‖x - y‖ := by
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_congr fun y => ?_
    simp [indicator, mem_ball, dist_comm y x, dist_eq_norm]
  rw [h1, lintegral_sub_left_eq_self (fun z : E => (Ici r).indicator f ‖z‖) x,
    lintegral_comp_norm (hf.indicator measurableSet_Ici)]
  congr 1
  have h2 : ∀ s : ℝ, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * (Ici r).indicator f s =
      (Ici r).indicator (fun s => ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s) s := by
    intro s
    by_cases hs : r ≤ s <;> simp [hs]
  simp_rw [h2]
  rw [setLIntegral_indicator measurableSet_Ici]
  refine setLIntegral_congr ?_
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [inter_eq_right.mpr (Ioi_subset_Ici_self (a := (0 : ℝ)))]
    exact Ioi_ae_eq_Ici
  · rw [inter_eq_left.mpr (Ici_subset_Ioi.mpr h)]

/-! ## Standard integrals -/

/-- `∫_r^∞ ρ^a dρ = −r^{a+1}/(a+1)` for `a < −1`, `r > 0` (from `Harmonic.lintegral_Ioi_rpow`). -/
private theorem lintegral_Ici_rpow {a r : ℝ} (ha : a < -1) (hr : 0 < r) :
    ∫⁻ ρ in Ici r, ENNReal.ofReal (ρ ^ a) = ENNReal.ofReal (-(r ^ (a + 1)) / (a + 1)) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, Harmonic.lintegral_Ioi_rpow hr ha, neg_div, div_neg]

private theorem ofReal_pow_mul_rpow {s ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal (ρ ^ (n - 1)) * ENNReal.ofReal ρ ^ (-s) =
      ENNReal.ofReal (ρ ^ ((n : ℝ) - 1 - s)) := by
  have e1 : ENNReal.ofReal ρ ^ (-s) = ENNReal.ofReal (ρ ^ (-s)) :=
    ENNReal.ofReal_rpow_of_pos hρ
  rw [e1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, Nat.cast_sub hn, ← Real.rpow_add hρ]
  congr 1
  push_cast
  ring

/-- `∫_{B(x,r)} |x − y|^{−s} dy = σ_n r^{n−s} / (n − s)` for `s < n`. -/
theorem lintegral_ball_edist_rpow [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 ≤ r)
    (hs : s < finrank ℝ E) :
    ∫⁻ y in ball x r, edist x y ^ (-s) =
      ENNReal.ofReal (sphereArea E / (finrank ℝ E - s) * r ^ ((finrank ℝ E : ℝ) - s)) := by
  have hn : 1 ≤ finrank ℝ E := Module.finrank_pos
  have h1 : ∀ y : E, edist x y ^ (-s) = (fun ρ : ℝ => ENNReal.ofReal ρ ^ (-s)) ‖x - y‖ := by
    intro y
    simp [edist_dist, dist_eq_norm]
  rw [show (fun y : E => edist x y ^ (-s)) = fun y => (fun ρ : ℝ => ENNReal.ofReal ρ ^ (-s)) ‖x - y‖
    from funext h1]
  rw [lintegral_ball_comp_norm_sub x r (f := fun ρ : ℝ => ENNReal.ofReal ρ ^ (-s)) (by fun_prop)]
  have h2 : ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (ρ ^ (finrank ℝ E - 1)) * ENNReal.ofReal ρ ^ (-s) =
      ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (ρ ^ ((finrank ℝ E : ℝ) - 1 - s)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ofReal_pow_mul_rpow hρ.1 _ hn
  rw [h2, Harmonic.lintegral_Ioo_rpow hr
    (by linarith [(by exact_mod_cast hs : s < (finrank ℝ E : ℝ))]),
    ← ENNReal.ofReal_mul sphereArea_pos.le]
  congr 1
  have : (finrank ℝ E : ℝ) - 1 - s + 1 = finrank ℝ E - s := by ring
  rw [this]
  ring

/-- `∫_{|x−y| ≥ r} |x − y|^{−s} dy = σ_n r^{n−s} / (s − n)` for `s > n`, `r > 0`. -/
theorem lintegral_compl_ball_edist_rpow [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 < r)
    (hs : (finrank ℝ E : ℝ) < s) :
    ∫⁻ y in (ball x r)ᶜ, edist x y ^ (-s) =
      ENNReal.ofReal (sphereArea E / (s - finrank ℝ E) * r ^ ((finrank ℝ E : ℝ) - s)) := by
  have hn : 1 ≤ finrank ℝ E := Module.finrank_pos
  have h1 : ∀ y : E, edist x y ^ (-s) = (fun ρ : ℝ => ENNReal.ofReal ρ ^ (-s)) ‖x - y‖ := by
    intro y
    simp [edist_dist, dist_eq_norm]
  rw [show (fun y : E => edist x y ^ (-s)) = fun y => (fun ρ : ℝ => ENNReal.ofReal ρ ^ (-s)) ‖x - y‖
    from funext h1]
  rw [lintegral_compl_ball_comp_norm_sub x hr.le (f := fun ρ : ℝ => ENNReal.ofReal ρ ^ (-s))
    (by fun_prop)]
  have h2 : ∫⁻ ρ in Ici r, ENNReal.ofReal (ρ ^ (finrank ℝ E - 1)) * ENNReal.ofReal ρ ^ (-s) =
      ∫⁻ ρ in Ici r, ENNReal.ofReal (ρ ^ ((finrank ℝ E : ℝ) - 1 - s)) :=
    setLIntegral_congr_fun measurableSet_Ici fun ρ hρ => ofReal_pow_mul_rpow (hr.trans_le hρ) _ hn
  rw [h2, lintegral_Ici_rpow (by linarith) hr, ← ENNReal.ofReal_mul sphereArea_pos.le]
  congr 1
  have : (finrank ℝ E : ℝ) - 1 - s + 1 = finrank ℝ E - s := by ring
  rw [this]
  have h3 : (finrank ℝ E : ℝ) - s ≠ 0 := by linarith
  have h4 : s - (finrank ℝ E : ℝ) ≠ 0 := by linarith
  field_simp
  ring


private theorem image_exp_neg_Ioi {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => r * Real.exp (-t)) '' Ioi 0 = Ioo 0 r := by
  ext ρ
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by positivity, ?_⟩
    have : Real.exp (-t) < 1 := by
      have := Real.exp_lt_exp.mpr (by linarith : -t < 0)
      simpa using this
    nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.log (r / ρ), Real.log_pos ((one_lt_div h0).mpr h1), ?_⟩
    rw [← Real.log_inv, Real.exp_log (by positivity)]
    field_simp

private theorem integrand_change {r p : ℝ} (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal |-(r * Real.exp (-t))| *
      (ENNReal.ofReal ((r * Real.exp (-t)) ^ (n - 1)) *
        ENNReal.ofReal (Real.log (r / (r * Real.exp (-t)))) ^ p) =
    ENNReal.ofReal (r ^ n * (t ^ p * Real.exp (-(n * t)))) := by
  have hlog : Real.log (r / (r * Real.exp (-t))) = t := by
    rw [show r / (r * Real.exp (-t)) = Real.exp t by
      rw [Real.exp_neg]; field_simp]
    exact Real.log_exp t
  have hpos : 0 < r * Real.exp (-t) := by positivity
  rw [hlog, abs_neg, abs_of_pos hpos, ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hpos.le]
  congr 1
  have : (r * Real.exp (-t)) ^ (n - 1) * (r * Real.exp (-t)) = r ^ n * Real.exp (-(n * t)) := by
    rw [← pow_succ, Nat.sub_add_cancel hn, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    ring
  calc _ = ((r * Real.exp (-t)) ^ (n - 1) * (r * Real.exp (-t))) * t ^ p := by ring
    _ = _ := by rw [this]; ring

/-- `∫_{B(x,r)} log(r/|x − y|)^p dy = σ_n Γ(p + 1) n^{−(p+1)} rⁿ` for `p > −1`. -/
theorem lintegral_ball_log_rpow [Nontrivial E] (x : E) {r p : ℝ} (hr : 0 ≤ r) (hp : -1 < p) :
    ∫⁻ y in ball x r, ENNReal.ofReal (Real.log (r / ‖x - y‖)) ^ p =
      ENNReal.ofReal (sphereArea E * Real.Gamma (p + 1) / (finrank ℝ E : ℝ) ^ (p + 1) *
        r ^ finrank ℝ E) := by
  have hn : 0 < finrank ℝ E := Module.finrank_pos
  rcases hr.eq_or_lt with h | hr
  · subst h
    simp [hn.ne']
  have h1 := lintegral_ball_comp_norm_sub x r
    (f := fun ρ : ℝ => ENNReal.ofReal (Real.log (r / ρ)) ^ p) (by fun_prop)
  rw [h1, ← image_exp_neg_Ioi hr, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun t => -(r * Real.exp (-t))) ?_ ?_]
  rotate_left
  · intro t _
    have := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul r
    simpa using this.hasDerivWithinAt
  · intro a _ b _ hab
    have := hab
    simp only [mul_eq_mul_left_iff, Real.exp_eq_exp, neg_inj] at this
    rcases this with h | h
    · exact h
    · exact absurd h hr.ne'
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => integrand_change hr _ hn ht)]
  have hint : IntegrableOn (fun t : ℝ => t ^ p * Real.exp (-(finrank ℝ E * t))) (Ioi 0) := by
    have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := finrank ℝ E)
      (by linarith) (by exact_mod_cast hn)
    simp only [add_sub_cancel_right] at key
    refine Integrable.of_integral_ne_zero (μ := volume.restrict (Ioi 0)) ?_
    rw [key]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)
    positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := finrank ℝ E)
    (by linarith) (by exact_mod_cast hn)
  simp only [add_sub_cancel_right] at key
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ t ^ p * Real.exp (-(finrank ℝ E * t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  simp_rw [ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, key,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← ENNReal.ofReal_mul sphereArea_pos.le]
  congr 1
  have h0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  rw [one_div, Real.inv_rpow h0.le]
  field_simp

/-- `y ↦ |x − y|^{−s}` is integrable on bounded sets for `s < n`: the locally integrable kernel
`‖·‖^{-s}`. -/
theorem locallyIntegrable_norm_rpow [Nontrivial E] {s : ℝ} (hs : s < finrank ℝ E) :
    LocallyIntegrable fun x : E ↦ ‖x‖ ^ (-s) := by
  have hint : ∀ k : ℝ, 0 ≤ k → IntegrableOn (fun x : E ↦ ‖x‖ ^ (-s)) (ball 0 k) := by
    intro k hk
    refine ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ x in ball (0 : E) k, ‖‖x‖ ^ (-s)‖ₑ < ∞ := by
      have h := lintegral_ball_edist_rpow (0 : E) hk hs
      have hae : ∀ᵐ y : E ∂(volume.restrict (ball (0 : E) k)), y ≠ 0 :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
      calc ∫⁻ x in ball (0 : E) k, ‖‖x‖ ^ (-s)‖ₑ = ∫⁻ y in ball (0 : E) k, edist 0 y ^ (-s) := by
            refine lintegral_congr_ae (hae.mono fun y hy => ?_)
            have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
            change ‖‖y‖ ^ (-s)‖ₑ = edist 0 y ^ (-s)
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hy'.le _),
              ← ENNReal.ofReal_rpow_of_pos hy']
            simp [edist_dist]
        _ < ∞ := by rw [h]; exact ENNReal.ofReal_lt_top
    exact hfin
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨k, hk⟩ := hK.isBounded.subset_ball (0 : E)
  exact (hint (max k 0) (le_max_right _ _)).mono_set (hk.trans (ball_subset_ball (le_max_left _ _)))

/-- `log ‖x‖` is locally integrable on `E`. -/
theorem locallyIntegrable_log_norm [Nontrivial E] : LocallyIntegrable fun x : E ↦ Real.log ‖x‖ := by
  have hn : (1 / 2 : ℝ) < finrank ℝ E := by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
    linarith
  have h1 : LocallyIntegrable (fun x : E ↦ ‖x‖ + (2 : ℝ) • ‖x‖ ^ (-(1 / 2 : ℝ))) :=
    continuous_norm.locallyIntegrable.add
      ((by simpa using locallyIntegrable_norm_rpow (E := E) (s := 1 / 2) hn :
        LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) volume).smul (2 : ℝ))
  refine h1.mono (Real.measurable_log.comp measurable_norm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x = 0
  · subst hx; simp
  have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnn : 0 ≤ ‖x‖ + (2 : ℝ) • ‖x‖ ^ (-(1 / 2 : ℝ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hA : Real.log ‖x‖ ≤ ‖x‖ := by linarith [Real.log_le_sub_one_of_pos hρ]
  have hB : -Real.log ‖x‖ ≤ 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hρ (-(1 / 2 : ℝ)))
    rw [Real.log_rpow hρ] at h1
    linarith
  rw [abs_le]
  constructor <;> simp only [smul_eq_mul] <;> nlinarith [Real.rpow_nonneg hρ.le (-(1 / 2 : ℝ))]

end BrOC
