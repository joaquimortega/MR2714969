/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.DiscNecessityStability
import TesiOrtegaCerda.Chapter3.Interpolation.DiscDensity
import FiniteRiemannSurfaces.Disc.SamplingAux

/-!
# Necessity in Theorem 3.2: from `L²` to the uniform norm (step E4)

A separated sequence with the lower sampling inequality in `F²_α` is a sampling set for the
uniform norm with the smaller weight `((α - ε) / 2) log (1 / (1 - |z|²))`.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Tesi.Interpolation

open Tesi.Bergman (disc rho normalized SeparatedBy mobius)

variable {α ε : ℝ} {z a b : ℂ}

/-- The pseudohyperbolic distance in terms of the hyperbolic one. -/
theorem rho_eq_tanh_dd (ha : a ∈ disc) (hb : b ∈ disc) :
    rho a b = Real.tanh (FRS.Disc.dd a b / 2) := by
  have h := FRS.Disc.norm_discInvolution_eq_tanh hb ha
  rw [FRS.Disc.dd_symm] at h
  rw [← h]
  exact (norm_div _ _).symm

theorem mobius_mem_disc (hz : z ∈ disc) (ha : a ∈ disc) : mobius z a ∈ disc :=
  AnalysisToolkit.mapsTo_discInvolution (mem_ball_zero_iff.1 hz) ha

theorem mobius_mobius_disc (hz : z ∈ disc) (ha : a ∈ disc) : mobius z (mobius z a) = a :=
  AnalysisToolkit.discInvolution_discInvolution (mem_ball_zero_iff.1 hz)
    (mem_ball_zero_iff.1 ha).le

/-- The automorphisms preserve the pseudohyperbolic distance. -/
theorem rho_mobius (hz : z ∈ disc) (ha : a ∈ disc) (hb : b ∈ disc) :
    rho (mobius z a) (mobius z b) = rho a b := by
  rw [rho_eq_tanh_dd (mobius_mem_disc hz ha) (mobius_mem_disc hz hb), rho_eq_tanh_dd ha hb]
  exact congrArg (fun d ↦ Real.tanh (d / 2)) (FRS.Disc.dd_map hz ha hb)

/-- The sum of `(1 - ρ(ζ,a)²)^{1+ε}` over a separated sequence is bounded uniformly in `ζ`. -/
theorem exists_tsum_rho_le {δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ Λ ⊆ disc, SeparatedBy δ Λ → ∀ ζ ∈ disc,
      ∑' a : Λ, ENNReal.ofReal ((1 - rho ζ a ^ 2) ^ (1 + ε)) ≤ ENNReal.ofReal S := by
  obtain ⟨C, hC⟩ := Tesi.Bergman.lemma6_5_sum hδ
  refine ⟨max (C * (1 + ε) / ε) 0, le_max_right _ _, fun Λ hΛ hsep ζ hζ ↦ ?_⟩
  have hinj : InjOn (mobius ζ) Λ := fun a ha b hb hab ↦ by
    rw [← mobius_mobius_disc hζ (hΛ ha), hab, mobius_mobius_disc hζ (hΛ hb)]
  have himg : mobius ζ '' Λ ⊆ disc :=
    image_subset_iff.2 fun a ha ↦ mobius_mem_disc hζ (hΛ ha)
  have hsep' : SeparatedBy δ (mobius ζ '' Λ) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [rho_mobius hζ (hΛ ha) (hΛ hb)]
    exact hsep a ha b hb fun h ↦ hab (h ▸ rfl)
  have h := hC _ himg hsep' ε hε
  rw [tsum_image (fun b ↦ ENNReal.ofReal ((1 - ‖b‖ ^ 2) ^ (1 + ε))) hinj] at h
  refine le_trans (le_of_eq (tsum_congr fun a ↦ ?_))
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  rw [show ‖mobius ζ (a : ℂ)‖ = rho ζ a from norm_div _ _]

/-- The modulus of `f e^{-φ}` for the radial weight. -/
theorem norm_wt_discWeight (κ : ℝ) (f : ℂ → ℂ) {w : ℂ} (hw : w ∈ disc) :
    ‖FRS.Disc.wt (discWeight κ) f w‖ = ‖f w‖ * (1 - ‖w‖ ^ 2) ^ κ := by
  have h := one_sub_norm_sq_pos' hw
  have e : Real.exp (-discWeight κ w) = (1 - ‖w‖ ^ 2) ^ κ := by
    rw [Real.rpow_def_of_pos h, discWeight, one_div, Real.log_inv, mul_neg, neg_neg, mul_comm]
  rw [FRS.Disc.wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, e]

/-- If `|f| (1 - |w|²)^{(α-ε)/2} ≤ M` in the disc, then the norm of `f g` in `F²_α` is at most
`M` times the norm of `g` in `B²_{ε-1}`. -/
private theorem sqNorm_mul_le {f g : ℂ → ℂ} {M : ℝ}
    (hf : ∀ w ∈ disc, ‖f w‖ * (1 - ‖w‖ ^ 2) ^ ((α - ε) / 2) ≤ M) :
    sqNorm α (fun w ↦ f w * g w) ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ w, ‖g w‖ₑ ^ (2 : ℝ) ∂Tesi.Bergman.weight (1 + ε - 2) := by
  rw [sqNorm, Tesi.Bergman.weight, Tesi.Bergman.weight,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
  have h := one_sub_norm_sq_pos' hw
  have hsq : ((1 - ‖w‖ ^ 2) ^ ((α - ε) / 2)) ^ 2 = (1 - ‖w‖ ^ 2) ^ (α - ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  have hsplit : (1 - ‖w‖ ^ 2) ^ (α - 1) =
      (1 - ‖w‖ ^ 2) ^ (α - ε) * (1 - ‖w‖ ^ 2) ^ (1 + ε - 2) := by
    rw [← Real.rpow_add h]
    ring_nf
  have key : (1 - ‖w‖ ^ 2) ^ (α - 1) * ‖f w * g w‖ ^ 2 ≤
      M ^ 2 * ((1 - ‖w‖ ^ 2) ^ (1 + ε - 2) * ‖g w‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h.le _))
      (hf w hw) 2
    rw [mul_pow, hsq] at h1
    have h2 : 0 ≤ (1 - ‖w‖ ^ 2) ^ (1 + ε - 2) * ‖g w‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg h.le _) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 h2)
    rw [hsplit, norm_mul]
    ring
  simp only [Pi.mul_apply, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal key

/-- The value of `f g` at a point, in the two factors. -/
private theorem sqVal_mul (f g : ℂ → ℂ) {w : ℂ} (hw : w ∈ disc) :
    sqVal α (fun w ↦ f w * g w) w = ENNReal.ofReal
      ((‖f w‖ * (1 - ‖w‖ ^ 2) ^ ((α - ε) / 2)) ^ 2 *
        (‖g w‖ * (1 - ‖w‖ ^ 2) ^ ((1 + ε) / 2)) ^ 2) := by
  have h := one_sub_norm_sq_pos' hw
  have e : (1 - ‖w‖ ^ 2) ^ ((α + 1) / 2) =
      (1 - ‖w‖ ^ 2) ^ ((α - ε) / 2) * (1 - ‖w‖ ^ 2) ^ ((1 + ε) / 2) := by
    rw [← Real.rpow_add h]
    ring_nf
  rw [sqVal_eq α _ hw, norm_mul, e]
  congr 1
  ring

/-- **Step E4**: a separated sequence with the lower inequality is a sampling set for the uniform
norm with the weight `((α - ε) / 2) log (1 / (1 - |z|²))`. -/
theorem exists_isSampW (α : ℝ) (hε : 0 < ε) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ K : ℝ≥0, ∀ Λ ⊆ disc, SeparatedBy δ Λ → LowerIneq α Λ A →
      FRS.Disc.IsSampW (discWeight ((α - ε) / 2)) Λ K := by
  obtain ⟨G, hG, hpeak⟩ := exists_peak (show 1 < 1 + ε by linarith)
  obtain ⟨S, hS0, hS⟩ := exists_tsum_rho_le hδ hε
  obtain ⟨C, hC⟩ := Tesi.Bergman.exists_enorm_normalized_le (α := α - 1) one_le_two
  set D : ℝ := (C : ℝ) ^ 2 * S / A with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨(max 1 (Real.sqrt D)).toNNReal, fun Λ hΛ hsep hlow f hf ↦ ?_⟩
  have hφ : ContinuousOn (discWeight ((α - ε) / 2)) disc := (contDiffOn_discWeight _).continuousOn
  obtain ⟨hfd, hfn⟩ := (FRS.Disc.memP_top_iff hφ).1 hf
  have hK0 : ((max 1 (Real.sqrt D)).toNNReal : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 (lt_max_of_lt_left one_pos)).ne'
  rcases eq_or_ne (FRS.Disc.nrm (discWeight ((α - ε) / 2)) Λ f) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top hK0]
    exact le_top
  set L := (FRS.Disc.nrm (discWeight ((α - ε) / 2)) Λ f).toReal with hL
  set M := (FRS.Disc.nrm (discWeight ((α - ε) / 2)) disc f).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hΛb : ∀ w ∈ Λ, ‖f w‖ * (1 - ‖w‖ ^ 2) ^ ((α - ε) / 2) ≤ L := fun w hw ↦ by
    rw [← norm_wt_discWeight _ f (hΛ hw)]
    exact FRS.Disc.norm_wt_le_toReal htop hw
  have hdb : ∀ w ∈ disc, ‖f w‖ * (1 - ‖w‖ ^ 2) ^ ((α - ε) / 2) ≤ M := fun w hw ↦ by
    rw [← norm_wt_discWeight _ f hw]
    exact FRS.Disc.norm_wt_le_toReal hfn.ne hw
  have hpt : ∀ ζ ∈ disc, ‖f ζ‖ * (1 - ‖ζ‖ ^ 2) ^ ((α - ε) / 2) ≤ Real.sqrt D * L := by
    intro ζ hζ
    obtain ⟨g, hg, hgn, hgv⟩ := hpeak ζ hζ
    set k : ℂ → ℂ := fun w ↦ f w * g w with hk
    have hkd : DifferentiableOn ℂ k disc := hfd.mul hg
    have hkn : sqNorm α k < ∞ :=
      (sqNorm_mul_le hdb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hgn.trans_lt hG.lt_top))
    have hsum : ∑' a : Λ, sqVal α k a ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal S := by
      refine le_trans ?_ (mul_le_mul_right (hS Λ hΛ hsep ζ hζ) _)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a ↦ ?_
      have had := hΛ a.property
      have h1 : 0 ≤ 1 - rho ζ a ^ 2 := by
        have h2 : rho ζ a < 1 := by
          rw [rho_eq_tanh_dd hζ had]
          exact Real.tanh_lt_one _
        have h3 : 0 ≤ rho ζ a := by
          rw [rho]
          positivity
        nlinarith
      rw [hk, sqVal_mul (ε := ε) f g had, hgv a had, ← ENNReal.ofReal_mul (sq_nonneg L)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (le_of_eq ?_) (sq_nonneg _) (sq_nonneg _))
      · exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (one_sub_norm_sq_pos' had).le _)) (hΛb a a.property) 2
      · rw [← Real.rpow_natCast, ← Real.rpow_mul h1, Nat.cast_ofNat,
          div_mul_cancel₀ _ (two_ne_zero' ℝ)]
    have hζζ : rho ζ ζ = 0 := by simp [rho]
    have hval : sqVal α k ζ =
        ENNReal.ofReal ((‖f ζ‖ * (1 - ‖ζ‖ ^ 2) ^ ((α - ε) / 2)) ^ 2) := by
      rw [hk, sqVal_mul (ε := ε) f g hζ, hgv ζ hζ, hζζ]
      norm_num
    have hpv : sqVal α k ζ ≤ (C : ℝ≥0∞) ^ 2 * sqNorm α k := by
      have h1 := ENNReal.rpow_le_rpow (hC k hkd ζ hζ) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← sqNorm_eq_bergmanNorm hkd,
        ENNReal.rpow_two, ENNReal.rpow_two] at h1
      rw [sqVal, ENNReal.rpow_two]
      exact h1
    have h2 : ENNReal.ofReal A * sqVal α k ζ ≤
        (C : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (L ^ 2) * ENNReal.ofReal S) := by
      refine (mul_le_mul_right hpv _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right ((hlow k hkd hkn).trans hsum) _
    rw [hval, ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul (sq_nonneg L),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow C.coe_nonneg,
      ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hL0)
    rw [mul_pow (Real.sqrt D), Real.sq_sqrt hD0, hD, div_mul_eq_mul_div, le_div_iff₀ hA]
    linarith
  have hfinal : FRS.Disc.nrm (discWeight ((α - ε) / 2)) disc f ≤
      ENNReal.ofReal (max 1 (Real.sqrt D) * L) := by
    refine FRS.Disc.nrm_le_ofReal fun w hw ↦ ?_
    rw [norm_wt_discWeight _ f hw]
    exact (hpt w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0)
  rwa [ENNReal.ofReal_mul (le_max_of_le_left zero_le_one), hL, ENNReal.ofReal_toReal htop]
    at hfinal

end Tesi.Interpolation
