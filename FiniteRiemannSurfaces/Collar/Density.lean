/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar.Localize

/-!
# The density of the surface near the ends (blueprint M04, step 3)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- For `t` close to `1` from below, `c (1 - t²)` is smaller than a given positive number. -/
theorem eventually_mul_one_sub_sq_lt (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), c * (1 - t ^ 2) < d := by
  have h : Tendsto (fun t : ℝ ↦ c * (1 - t ^ 2)) (𝓝 1) (𝓝 (c * (1 - 1 ^ 2))) :=
    Continuous.tendsto (by fun_prop) 1
  rw [one_pow, sub_self, mul_zero] at h
  exact eventually_nhdsWithin_of_eventually_nhds (h.eventually (eventually_lt_nhds hd))

/-- Schwarz-Pick at the origin: the derivative of a self-map of the unit disc is bounded. -/
private theorem norm_deriv_zero_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1)) : ‖deriv F 0‖ ≤ 1 - ‖F 0‖ ^ 2 := by
  have h0 : ‖F 0‖ < 1 := mem_ball_zero_iff.1 (hm (mem_ball_self one_pos))
  have hQ : 0 < 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  set a := F 0 with ha
  have hG : DifferentiableOn ℂ (discInvolution a ∘ F) (ball 0 1) :=
    (differentiableOn_discInvolution h0).comp hF hm
  have hG0 : (discInvolution a ∘ F) 0 = 0 := by
    rw [Function.comp_apply, ← ha, discInvolution_self]
  have hGm : MapsTo (discInvolution a ∘ F) (ball 0 1) (ball ((discInvolution a ∘ F) 0) 1) := by
    rw [hG0]
    exact (mapsTo_discInvolution h0).comp hm
  have h1 := Complex.norm_deriv_le_one_of_mapsTo_ball hG (hGm.mono_right ball_subset_closedBall)
    one_pos
  have hd : DifferentiableAt ℂ F 0 := hF.differentiableAt (ball_mem_nhds _ one_pos)
  have hda : DifferentiableAt ℂ (discInvolution a) (F 0) :=
    (differentiableOn_discInvolution h0).differentiableAt
      (isOpen_ball.mem_nhds (hm (mem_ball_self one_pos)))
  rw [deriv_comp 0 hda hd, ← ha, norm_mul, norm_deriv_discInvolution h0 h0,
    discInvolution_self, norm_zero] at h1
  norm_num at h1
  rwa [inv_mul_le_iff₀ hQ, mul_one] at h1

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A holomorphic map of the unit disc into the annulus of a collar gives a disc of the
surface. -/
theorem FiniteSurface.isDisc_symm_comp (i : Fin S.numEnds) {m : ℂ → ℂ}
    (hm : DifferentiableOn ℂ m (ball 0 1))
    (h : ∀ w ∈ ball (0 : ℂ) 1, S.inner i < ‖m w‖ ∧ ‖m w‖ < 1) :
    IsDisc S.carrier ((S.collar i).symm ∘ m) := by
  refine ⟨?_, fun w hw ↦ FiniteSurface.symm_mem_carrier (h w hw).1 (h w hw).2⟩
  exact ((contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
    one_ne_zero).comp (mdifferentiableOn_iff_differentiableOn.2 hm)
      fun w hw ↦ FiniteSurface.mem_collar_target (h w hw).1 (h w hw).2

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A Möbius transform of a disc of radius `s` stays in the annulus of the collar, if the centre
is close enough to the circle. -/
theorem FiniteSurface.moebius_mem_annulus (i : Fin S.numEnds) {a z : ℂ} {s : ℝ} (ha : ‖a‖ < 1)
    (hs : s < 1) (hz : ‖z‖ ≤ s)
    (hQ : (1 + s) / (1 - s) * (1 - ‖a‖ ^ 2) < 1 - S.inner i ^ 2) :
    S.inner i < ‖discInvolution a z‖ ∧ ‖discInvolution a z‖ < 1 := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt hs
  have hlt : ‖discInvolution a z‖ < 1 :=
    mem_ball_zero_iff.1 (mapsTo_discInvolution ha (mem_ball_zero_iff.2 hz1))
  have hp : pseudoHyperbolicExpr (discInvolution a z) a ≤ s := by
    rw [← norm_discInvolution, discInvolution_discInvolution ha hz1.le]
    exact hz
  have h := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le ha hlt hs hp
  refine ⟨?_, hlt⟩
  have hi := S.inner_pos i
  nlinarith [norm_nonneg (discInvolution a z)]

variable (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- **The density near an end** tends to the density of the disc. -/
theorem FiniteSurface.hypDensity_collar (i : Fin S.numEnds) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t,
      ENNReal.ofReal ((1 + ε)⁻¹ * (2 / (1 - ‖S.collar i x‖ ^ 2)))
          ≤ hypDensity S.carrier (S.collar i) x ∧
        hypDensity S.carrier (S.collar i) x
          ≤ ENNReal.ofReal ((1 + ε) * (2 / (1 - ‖S.collar i x‖ ^ 2))) := by
  have hi0 := S.inner_pos i
  have hi1 := S.inner_lt_one i
  set s := (1 + ε)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨B, -, δ, hδ, hloc⟩ := S.localize hH i hs1
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), S.inner i < t ∧ 1 * (1 - t ^ 2) < δ ∧
      (1 + s) / (1 - s) * (1 - t ^ 2) < 1 - S.inner i ^ 2 :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hi1)).and
      ((eventually_mul_one_sub_sq_lt 1 hδ).and
        (eventually_mul_one_sub_sq_lt _ (by nlinarith)))
  obtain ⟨t, ⟨ht1, htδ, htQ⟩, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [one_mul] at htδ
  refine ⟨t, ⟨ht1, ht2⟩, fun x hx ↦ ?_⟩
  set ζ := S.collar i x with hζ
  have hζ1 : ‖ζ‖ < 1 := hx.2.2
  have hQ0 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hQt : 1 - ‖ζ‖ ^ 2 < 1 - t ^ 2 := by
    have : t < ‖ζ‖ := hx.2.1
    nlinarith
  constructor
  · refine le_iInf₂ fun f hf ↦ le_iInf fun h0 ↦ ?_
    have h0s : f 0 ∈ (S.collar i).source := h0 ▸ hx.1
    have hsrc : ∀ w ∈ ball (0 : ℂ) 1, f ((s : ℂ) * w) ∈ (S.collar i).source := fun w hw ↦ by
      refine (hloc f hf h0s ?_ _ ?_).1
      · rw [h0, ← hζ]
        exact hQt.trans htδ
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_right hs0.le (mem_ball_zero_iff.1 hw).le
    obtain ⟨hd, hm⟩ := S.rescaled_disc hf hs0.le hs1.le hsrc
    have h1 := norm_deriv_zero_le hd hm
    simp only [mul_zero, h0, ← hζ] at h1
    have h2 : deriv (fun w ↦ S.collar i (f ((s : ℂ) * w))) 0
        = (s : ℂ) * deriv (S.collar i ∘ f) 0 := by
      have := deriv_comp_mul_left (s : ℂ) (S.collar i ∘ f) 0
      rw [mul_zero, smul_eq_mul] at this
      exact this
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le] at h1
    set D := ‖deriv (S.collar i ∘ f) 0‖ with hD
    rcases (norm_nonneg (deriv (S.collar i ∘ f) 0)).lt_or_eq with hD0 | hD0
    · rw [← hD] at hD0
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos hD0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hD0]
      have h3 : s * (2 / (1 - ‖ζ‖ ^ 2)) * D = 2 * (s * D / (1 - ‖ζ‖ ^ 2)) := by ring
      have h4 : s * D / (1 - ‖ζ‖ ^ 2) ≤ 1 := (div_le_one hQ0).2 h1
      linarith
    · rw [hD, ← hD0, ENNReal.ofReal_zero, ENNReal.div_zero (by norm_num)]
      exact le_top
  · set f : ℂ → X := (S.collar i).symm ∘ fun w ↦ discInvolution ζ ((s : ℂ) * w) with hf
    have hmem : ∀ w ∈ ball (0 : ℂ) 1, S.inner i < ‖discInvolution ζ ((s : ℂ) * w)‖ ∧
        ‖discInvolution ζ ((s : ℂ) * w)‖ < 1 := fun w hw ↦ by
      refine S.moebius_mem_annulus i hζ1 hs1 ?_ ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_right hs0.le (mem_ball_zero_iff.1 hw).le
      · have h1 : 0 ≤ (1 + s) / (1 - s) := div_nonneg (by linarith) (by linarith)
        exact (mul_le_mul_of_nonneg_left hQt.le h1).trans_lt htQ
    have hmd : DifferentiableOn ℂ (fun w ↦ discInvolution ζ ((s : ℂ) * w)) (ball 0 1) :=
      (differentiableOn_discInvolution hζ1).comp (differentiableOn_id.const_mul _)
        (mapsTo_ofReal_mul_ball hs0.le hs1.le)
    have hfd : IsDisc S.carrier f := S.isDisc_symm_comp i hmd hmem
    have h0 : f 0 = x := by
      simp [hf, hζ, (S.collar i).left_inv hx.1]
    have hder : ‖deriv (S.collar i ∘ f) 0‖ = s * (1 - ‖ζ‖ ^ 2) := by
      have h1 : S.collar i ∘ f =ᶠ[𝓝 0] fun w ↦ discInvolution ζ ((s : ℂ) * w) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
        exact (S.collar i).right_inv
          (FiniteSurface.mem_collar_target (hmem w hw).1 (hmem w hw).2)
      have h2 := deriv_comp_mul_left (s : ℂ) (discInvolution ζ) 0
      rw [mul_zero, smul_eq_mul] at h2
      rw [h1.deriv_eq, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        norm_deriv_discInvolution hζ1 (by simp), discInvolution_zero_right, norm_zero]
      ring
    have hpos : 0 < s * (1 - ‖ζ‖ ^ 2) := mul_pos hs0 hQ0
    refine (iInf₂_le f hfd).trans ((iInf_le _ h0).trans_eq ?_)
    rw [hder, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos hpos, hs]
    congr 1
    field_simp

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- Near an end, up to the circle, the density is comparable with the density of the disc. -/
theorem FiniteSurface.hypDensity_collar_global (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) : ∃ k ≥ (1 : ℝ), ∀ x ∈ S.funnel i t,
      ENNReal.ofReal (k⁻¹ * (2 / (1 - ‖S.collar i x‖ ^ 2)))
          ≤ hypDensity S.carrier (S.collar i) x ∧
        hypDensity S.carrier (S.collar i) x
          ≤ ENNReal.ofReal (k * (2 / (1 - ‖S.collar i x‖ ^ 2))) := by
  obtain ⟨t₁, ht₁, h₁⟩ := S.hypDensity_collar hH i one_pos
  have hL : IsCompact (S.band i t t₁) :=
    FiniteSurface.isCompact_band ht.1 (ht₁.2.trans (S.one_lt_inv_inner i))
  obtain ⟨a, ha, A, -, hb⟩ := exists_hypDensity_bounds S.isOpen_carrier hH (S.collar_mem i) hL
    (FiniteSurface.band_subset ht₁.2)
  have ht₁Q : 0 < 1 - t₁ ^ 2 := by
    have := (S.inner_pos i).trans ht₁.1
    nlinarith [ht₁.2]
  set k := max 2 (max (2 / (1 - t₁ ^ 2) / a) (A / 2))
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk0 : 0 < k := by linarith
  refine ⟨k, by linarith, fun x hx ↦ ?_⟩
  have hζ1 : ‖S.collar i x‖ < 1 := hx.2.2
  have hQ0 : 0 < 1 - ‖S.collar i x‖ ^ 2 := by nlinarith [norm_nonneg (S.collar i x)]
  have hQ1 : 1 - ‖S.collar i x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (S.collar i x)]
  have h2Q : 2 ≤ 2 / (1 - ‖S.collar i x‖ ^ 2) := by
    rw [le_div_iff₀ hQ0]
    linarith
  rcases lt_or_ge t₁ ‖S.collar i x‖ with h | h
  · obtain ⟨h1, h2⟩ := h₁ x ⟨hx.1, h, hζ1⟩
    rw [one_add_one_eq_two] at h1 h2
    constructor
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      exact mul_le_mul_of_nonneg_right (inv_anti₀ two_pos hk2) (by positivity)
    · exact h2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hk2 (by positivity)))
  · obtain ⟨h1, h2⟩ := hb x ⟨hx.1, hx.2.1.le, h⟩
    constructor
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      have h3 : 2 / (1 - ‖S.collar i x‖ ^ 2) ≤ 2 / (1 - t₁ ^ 2) := by
        refine div_le_div_of_nonneg_left two_pos.le ht₁Q ?_
        nlinarith [norm_nonneg (S.collar i x)]
      have h4 : 2 / (1 - t₁ ^ 2) / a ≤ k := (le_max_left _ _).trans (le_max_right _ _)
      rw [div_le_iff₀ ha] at h4
      rw [inv_mul_le_iff₀ hk0]
      exact h3.trans h4
    · refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : A / 2 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
      have h4 := mul_le_mul_of_nonneg_left h2Q hk0.le
      linarith

end Collar

end FRS
