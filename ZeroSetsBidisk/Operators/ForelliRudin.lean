/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Disc

/-!
# The Forelli–Rudin estimate in the disc

For `-1 < α` and `α + 2 < β`,
`∫_D (1 - |w|²)^α / |1 - w̄z|^β dm(w) ≤ C (1 - |z|²)^(α + 2 - β)`
([R, Prop. 1.4.10] in the paper, p. 108). The proof uses polar coordinates and splits the kernel
as a product of a function of the radius and a function of the angle, so that only integrals of
powers on half-lines are needed.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-- `∫_0^∞ u^α (δ + u)^(-a) du ≤ (1/(α+1) + 1/(a-α-1)) δ^(α+1-a)` for `-1 < α < a - 1`. -/
theorem lintegral_Ioi_rpow_mul_le {α a δ : ℝ} (hα : -1 < α) (ha : α + 1 < a) (hδ : 0 < δ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ α * (δ + u) ^ (-a)) ≤
      ENNReal.ofReal ((1 / (α + 1) + 1 / (a - α - 1)) * δ ^ (α + 1 - a)) := by
  have hα1 : 0 < α + 1 := by linarith
  have ha1 : 0 < a - α - 1 := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi hδ.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr ?_ + ?_
  · have hi : IntegrableOn (fun u : ℝ ↦ u ^ α * δ ^ (-a)) (Ioc 0 δ) :=
      ((intervalIntegral.intervalIntegrable_rpow' hα).1).mul_const _
    calc _ ≤ ∫⁻ u in Ioc 0 δ, ENNReal.ofReal (u ^ α * δ ^ (-a)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
          have := Real.rpow_nonneg hu.1.le α
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos hδ (by linarith [hu.1]) (by linarith)
      _ = ENNReal.ofReal (∫ u in Ioc 0 δ, u ^ α * δ ^ (-a)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have := hu.1
          change 0 ≤ u ^ α * δ ^ (-a)
          positivity
      _ = _ := by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hδ.le,
            integral_rpow (Or.inl hα), Real.zero_rpow hα1.ne', sub_zero,
            show α + 1 - a = (α + 1) + -a by ring, Real.rpow_add hδ (α + 1)]
          congr 1; ring
  · have hi := integrableOn_Ioi_rpow_of_lt (show α - a < -1 by linarith) hδ
    calc _ ≤ ∫⁻ u in Ioi δ, ENNReal.ofReal (u ^ (α - a)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
          have hu0 : 0 < u := hδ.trans hu
          rw [show α - a = α + -a by ring, Real.rpow_add hu0]
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith)
      _ = ENNReal.ofReal (∫ u in Ioi δ, u ^ (α - a)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact Real.rpow_nonneg (hδ.trans hu).le _
      _ = _ := by
          rw [integral_Ioi_rpow_of_lt (by linarith) hδ, show α - a + 1 = -(a - α - 1) by ring,
            show α + 1 - a = -(a - α - 1) by ring, neg_div_neg_eq]
          congr 1; ring

/-- The same for the function `θ ↦ (δ + |θ|)^(-b)` on the line. -/
theorem lintegral_abs_rpow_le {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) :
    ∫⁻ θ : ℝ, ENNReal.ofReal ((δ + |θ|) ^ (-b)) ≤
      ENNReal.ofReal (2 * (1 + 1 / (b - 1)) * δ ^ (1 - b)) := by
  have h := lintegral_Ioi_rpow_mul_le (α := 0) (a := b) (by norm_num) (by linarith) hδ
  simp only [Real.rpow_zero, one_mul, zero_add, sub_zero, div_one] at h
  have h1 : ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal ((δ + |θ|) ^ (-b)) =
      ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal ((δ + θ) ^ (-b)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ by simp only [abs_of_pos (mem_Ioi.1 hθ)]
  have h2 : ∫⁻ θ in Iic (0 : ℝ), ENNReal.ofReal ((δ + |θ|) ^ (-b)) =
      ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal ((δ + |θ|) ^ (-b)) := by
    rw [← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))),
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp
  have _ : 0 < b - 1 := by linarith
  rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl), h2, h1]
  refine (add_le_add h h).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Lower bound of the denominator in polar coordinates:
`(1 - s) + (1 - r) + |θ| ≤ 8π |1 - s r e^(-iθ)|`. -/
theorem add_abs_le_norm_one_sub {s r θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ Real.pi) :
    (1 - r) + (1 - s) + |θ| ≤ 8 * Real.pi *
      ‖1 - conj ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) * (r : ℂ)‖ := by
  set N := ‖1 - conj ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) * (r : ℂ)‖ with hN
  have hπ := Real.pi_gt_three
  have hN2 : N ^ 2 = (1 - s * r) ^ 2 + 2 * (s * r) * (1 - Real.cos θ) := by
    rw [hN, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    linear_combination (s * r) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hsr0 : 0 ≤ s * r := by positivity
  have hsr1 : s * r ≤ 1 := by nlinarith
  have hcos : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
    linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
  have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 := by rw [← sq_abs]; gcongr
  have key : (1 - s * r) ^ 2 + θ ^ 2 ≤ 8 * Real.pi ^ 2 * N ^ 2 := by
    rw [hN2]
    rcases le_total (1 / 2) (s * r) with h | h
    · have h1 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 2 * (s * r) * (1 - Real.cos θ) := by
        nlinarith [Real.cos_le_one θ]
      have h2 : 8 * Real.pi ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) = 16 * θ ^ 2 := by
        field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * Real.pi ^ 2 by positivity)
      have h4 : 1 * (1 - s * r) ^ 2 ≤ 8 * Real.pi ^ 2 * (1 - s * r) ^ 2 := by
        gcongr; nlinarith
      nlinarith [sq_nonneg θ]
    · have h1 : 0 ≤ 2 * (s * r) * (1 - Real.cos θ) := by
        have := Real.cos_le_one θ
        have : 0 ≤ 1 - Real.cos θ := by linarith
        positivity
      have h2 : 1 / 4 ≤ (1 - s * r) ^ 2 := by nlinarith
      nlinarith [sq_nonneg Real.pi]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : (1 - r) + (1 - s) ≤ 2 * (1 - s * r) := by nlinarith
  have h2 : ((1 - r) + (1 - s) + |θ|) ^ 2 ≤ (2 * (1 - s * r) + |θ|) ^ 2 := by
    gcongr
  have h3 : (2 * (1 - s * r) + |θ|) ^ 2 ≤ 8 * ((1 - s * r) ^ 2 + θ ^ 2) := by
    nlinarith [sq_nonneg (2 * (1 - s * r) - |θ|), sq_abs θ]
  nlinarith

/-- The integrand, in polar coordinates, is bounded by a product. -/
theorem rho_rpow_div_le_mul {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s r θ : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hθ : |θ| ≤ Real.pi) :
    s * (rho ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) ^ α /
      ‖1 - conj ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) * (r : ℂ)‖ ^ (a + b)) ≤
    2 ^ |α| * (8 * Real.pi) ^ (a + b) *
      ((1 - s) ^ α * ((1 - r) + (1 - s)) ^ (-a) * ((1 - r) + |θ|) ^ (-b)) := by
  have := Real.pi_pos
  have h1 := add_abs_le_norm_one_sub hs0.le hs1.le hr0 hr1.le hθ
  set w : ℂ := (s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) with hw
  set N := ‖1 - conj w * (r : ℂ)‖
  have hu : 0 < 1 - s := by linarith
  have _ : 0 < 1 - r := by linarith
  have hθ0 := abs_nonneg θ
  have hN : 0 < N := by
    by_contra h
    have : 8 * Real.pi * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  have hnw : ‖w‖ = s := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I, mul_one]
  have hρ : rho w = (1 - s) * (1 + s) := by rw [rho, hnw]; ring
  have h2 : rho w ^ α ≤ 2 ^ |α| * (1 - s) ^ α := by
    rw [hρ, Real.mul_rpow hu.le (by linarith), mul_comm]
    gcongr
    calc (1 + s) ^ α ≤ (1 + s) ^ |α| :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self α)
      _ ≤ 2 ^ |α| := Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg α)
  have h3 : (N ^ (a + b))⁻¹ ≤ (8 * Real.pi) ^ (a + b) *
      (((1 - r) + (1 - s)) ^ (-a) * ((1 - r) + |θ|) ^ (-b)) := by
    have e1 : ((1 - r) + (1 - s)) ^ a * ((1 - r) + |θ|) ^ b ≤ (8 * Real.pi) ^ (a + b) *
        N ^ (a + b) := by
      rw [← Real.mul_rpow (by positivity) hN.le]
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 (by positivity))
      rw [Real.rpow_add (by positivity)]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) ha)
        (Real.rpow_le_rpow (by positivity) (by linarith) hb) (by positivity) (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← mul_inv,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
    linarith
  have h0 : 0 ≤ rho w ^ α := Real.rpow_nonneg (by rw [hρ]; nlinarith) _
  calc s * (rho w ^ α / N ^ (a + b)) ≤ 1 * (rho w ^ α / N ^ (a + b)) := by gcongr
    _ = rho w ^ α * (N ^ (a + b))⁻¹ := by rw [one_mul, div_eq_mul_inv]
    _ ≤ (2 ^ |α| * (1 - s) ^ α) * ((8 * Real.pi) ^ (a + b) *
      (((1 - r) + (1 - s)) ^ (-a) * ((1 - r) + |θ|) ^ (-b))) := by gcongr
    _ = _ := by ring

/-- The estimate at a point `r ∈ [0, 1)`, in terms of `1 - r`. -/
theorem lintegral_rho_rpow_div_real_le {α a b : ℝ} (hα : -1 < α) (ha : α + 1 < a) (hb : 1 < b)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ w in disc, ENNReal.ofReal (rho w ^ α / ‖1 - conj w * (r : ℂ)‖ ^ (a + b)) ≤
      ENNReal.ofReal (2 ^ |α| * (8 * Real.pi) ^ (a + b) *
        (1 / (α + 1) + 1 / (a - α - 1)) * (2 * (1 + 1 / (b - 1))) *
        (1 - r) ^ (α + 2 - (a + b))) := by
  have hd : 0 < 1 - r := by linarith
  have _ : 0 < b - 1 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have ha1 : 0 < a - α - 1 := by linarith
  set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (u ^ α * ((1 - r) + u) ^ (-a))
  set G : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (((1 - r) + |θ|) ^ (-b))
  set A : ℝ := 2 ^ |α| * (8 * Real.pi) ^ (a + b)
  have hA : 0 ≤ A := by positivity
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := by fun_prop
  have hF' : Measurable fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator F (1 - s) :=
    (hF.indicator measurableSet_Ioi).comp (by fun_prop)
  calc _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        disc.indicator (fun w ↦ ENNReal.ofReal (rho w ^ α / ‖1 - conj w * (r : ℂ)‖ ^ (a + b)))
          (Complex.polarCoord.symm p) := by
        rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator measurableSet_disc]
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal A *
          ((Ioi (0 : ℝ)).indicator F (1 - p.1) * G p.2) := by
        refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp ↦ ?_
        rw [polarCoord_target] at hp
        have hp0 : 0 < p.1 := hp.1
        by_cases hp1 : p.1 < 1
        · have hm : Complex.polarCoord.symm p ∈ disc := by
            rw [mem_disc, Complex.norm_polarCoord_symm, abs_of_pos hp0]; exact hp1
          have hm' : 1 - p.1 ∈ Ioi (0 : ℝ) := by simpa using hp1
          rw [indicator_of_mem hm, indicator_of_mem hm', smul_eq_mul, ← ENNReal.ofReal_mul hp0.le,
            ← ENNReal.ofReal_mul (by have : 0 < 1 - p.1 := hm'; positivity),
            ← ENNReal.ofReal_mul hA, Complex.polarCoord_symm_apply]
          refine ENNReal.ofReal_le_ofReal ?_
          exact rho_rpow_div_le_mul (by linarith) (by linarith) hp0 hp1 hr0 hr1
            (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩)
        · have hm : Complex.polarCoord.symm p ∉ disc := by
            rw [mem_disc, Complex.norm_polarCoord_symm, abs_of_pos hp0]; exact hp1
          rw [indicator_of_notMem hm, smul_zero]
          exact zero_le
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal A * ((Ioi (0 : ℝ)).indicator F (1 - p.1) * G p.2) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal A * ((∫⁻ u in Ioi (0 : ℝ), F u) * ∫⁻ θ, G θ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
          lintegral_prod_mul hF'.aemeasurable hG.aemeasurable,
          lintegral_sub_left_eq_self (fun u ↦ (Ioi (0 : ℝ)).indicator F u) 1,
          lintegral_indicator measurableSet_Ioi]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal ((1 / (α + 1) + 1 / (a - α - 1)) *
          (1 - r) ^ (α + 1 - a)) * ENNReal.ofReal (2 * (1 + 1 / (b - 1)) * (1 - r) ^ (1 - b))) := by
        gcongr
        · exact lintegral_Ioi_rpow_mul_le hα ha hd
        · exact lintegral_abs_rpow_le hb hd
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA,
          show α + 2 - (a + b) = (α + 1 - a) + (1 - b) by ring, Real.rpow_add hd]
        congr 1; ring

/-- Invariance under rotations: the integral at `z` equals the integral at `|z|`. -/
theorem lintegral_disc_rotate (f : ℝ → ℝ → ℝ≥0∞) (z : ℂ) :
    ∫⁻ w in disc, f (rho w) ‖1 - conj w * z‖ =
      ∫⁻ w in disc, f (rho w) ‖1 - conj w * ((‖z‖ : ℝ) : ℂ)‖ := by
  obtain ⟨c, hc, hz⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ z = c * (‖z‖ : ℝ) := by
    refine ⟨Complex.exp (z.arg * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hcm : c ∈ Submonoid.unitSphere ℂ := by simp [Submonoid.unitSphere, hc]
  let e := rotation (⟨c, hcm⟩ : Circle)
  have he : ∀ w, e w = c * w := fun w ↦ rfl
  have hcc : conj c * c = 1 := by rw [Complex.conj_mul', hc]; simp
  have hpre : e ⁻¹' disc = disc := by ext w; simp [mem_disc, he, hc]
  rw [← (e.measurePreserving).setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding,
    hpre]
  refine lintegral_congr fun w ↦ ?_
  have h1 : rho (e w) = rho w := by simp [rho, he, hc]
  have h2 : conj (e w) * z = conj w * ((‖z‖ : ℝ) : ℂ) := by
    nth_rw 1 [hz]
    rw [he, map_mul]
    linear_combination (conj w * ((‖z‖ : ℝ) : ℂ)) * hcc
  rw [h1, h2]

/-- **The Forelli–Rudin estimate** ([R, Prop. 1.4.10], p. 108 of the paper):
`∫_D (1 - |w|²)^α / |1 - w̄z|^β dm(w) ≤ C (1 - |z|²)^(α + 2 - β)` if `α > -1` and `α + 2 < β`. -/
theorem lintegral_rho_rpow_div_le {α β : ℝ} (hα : -1 < α) (hβ : α + 2 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ disc, ∫⁻ w in disc,
      ENNReal.ofReal (rho w ^ α / ‖1 - conj w * z‖ ^ β) ≤
        ENNReal.ofReal (C * rho z ^ (α + 2 - β)) := by
  set κ := (β - α - 2) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hab : (α + 1 + κ) + (1 + κ) = β := by rw [hκ]; ring
  set C₀ : ℝ := 2 ^ |α| * (8 * Real.pi) ^ β *
        (1 / (α + 1) + 1 / ((α + 1 + κ) - α - 1)) * (2 * (1 + 1 / ((1 + κ) - 1))) with hC₀
  have hC0 : 0 < C₀ := by
    have h1 : 0 < α + 1 := by linarith
    have h2 : (α + 1 + κ) - α - 1 = κ := by ring
    have h3 : (1 + κ) - 1 = κ := by ring
    have := Real.pi_pos
    rw [hC₀, h2, h3]
    positivity
  refine ⟨C₀ * 2 ^ (β - α - 2), by positivity, fun z hz ↦ ?_⟩
  have hz' := mem_disc.1 hz
  have h := lintegral_rho_rpow_div_real_le (r := ‖z‖) hα (show α + 1 < α + 1 + κ by linarith)
    (show 1 < 1 + κ by linarith) (norm_nonneg z) hz'
  rw [hab] at h
  rw [lintegral_disc_rotate (fun x y ↦ ENNReal.ofReal (x ^ α / y ^ β)) z]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hC₀, mul_assoc C₀ (2 ^ (β - α - 2))]
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  have hρ := rho_pos hz
  have h1 : rho z / 2 ≤ 1 - ‖z‖ := by
    have : rho z = (1 - ‖z‖) * (1 + ‖z‖) := by unfold rho; ring
    nlinarith [norm_nonneg z]
  calc (1 - ‖z‖) ^ (α + 2 - β) ≤ (rho z / 2) ^ (α + 2 - β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = _ := by
        rw [Real.div_rpow hρ.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          mul_comm, show -(α + 2 - β) = β - α - 2 by ring]

end ZB
