/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar.Basic

/-!
# Localization of holomorphic discs near the boundary (blueprint M04, step 1)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Multiplication by `s ∈ [0, 1]` maps the unit disc into itself. -/
theorem mapsTo_ofReal_mul_ball {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    MapsTo (fun w : ℂ ↦ (s : ℂ) * w) (ball 0 1) (ball 0 1) := fun w hw ↦ by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  exact (mul_le_of_le_one_left (norm_nonneg w) hs1).trans_lt hw

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A disc of the surface that stays in a collar up to radius `s` gives a map of the unit disc
into itself after rescaling. -/
theorem FiniteSurface.rescaled_disc {i : Fin S.numEnds} {f : ℂ → X} (hf : IsDisc S.carrier f)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ w ∈ ball (0 : ℂ) 1, f ((s : ℂ) * w) ∈ (S.collar i).source) :
    DifferentiableOn ℂ (fun w ↦ S.collar i (f ((s : ℂ) * w))) (ball 0 1) ∧
      MapsTo (fun w ↦ S.collar i (f ((s : ℂ) * w))) (ball 0 1) (ball 0 1) := by
  have hm := mapsTo_ofReal_mul_ball hs hs1
  constructor
  · intro w hw
    have h1 := hf.differentiableAt_chart (S.collar_mem i) (hm hw) (h w hw)
    exact (h1.comp w (differentiableAt_id.const_mul (s : ℂ))).differentiableWithinAt
  · intro w hw
    rw [mem_ball_zero_iff]
    exact FiniteSurface.norm_lt_of_mem_carrier (h w hw) (hf.2 (hm hw))

variable (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

omit [IsManifold 𝓘(ℂ) 1 X] hc in
/-- One step of the localization: discs centred near the end `i` stay in the collar up to a
fixed radius. -/
private theorem FiniteSurface.localize_step (i : Fin S.numEnds) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ q > (0 : ℝ), ∀ f, IsDisc S.carrier f → f 0 ∈ (S.collar i).source →
      1 - ‖S.collar i (f 0)‖ ^ 2 < q → ∀ w : ℂ, ‖w‖ < σ → f w ∈ (S.collar i).source := by
  have hi0 := S.inner_pos i
  have hi1 := S.inner_lt_one i
  set t := (1 + S.inner i) / 2 with ht
  have ht1 : S.inner i < t := by rw [ht]; linarith
  have ht2 : t < 1 := by rw [ht]; linarith
  set N : Set X := {x ∈ (S.collar i).source | t < ‖S.collar i x‖}
  have hNo : IsOpen N :=
    (S.collar i).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
  have hΓ : IsCompact (S.band i 1 1) :=
    FiniteSurface.isCompact_band hi1 (S.one_lt_inv_inner i)
  have hloc : ∀ p ∈ S.band i 1 1, ∃ U ∈ 𝓝 p, ∃ σ ∈ Ioo (0 : ℝ) 1,
      ∀ f, IsDisc S.carrier f → f 0 ∈ U → MapsTo f (ball 0 σ) N := by
    intro p hp
    have hp1 : ‖S.collar i p‖ = 1 := le_antisymm hp.2.2 hp.2.1
    refine exists_mapsTo_of_isDisc hH (frontier_subset_closure ?_)
      (hNo.mem_nhds ⟨hp.1, hp1.symm ▸ ht2⟩)
    rw [S.frontier_eq]
    exact mem_iUnion.2 ⟨i, hp.1, hp1⟩
  choose! U hU σ hσ hdisc using hloc
  obtain ⟨F, hF, hcover⟩ := hΓ.elim_nhds_subcover (fun p ↦ interior (U p))
    fun p hp ↦ interior_mem_nhds.2 (hU p hp)
  set W : Set X := ⋃ p ∈ F, interior (U p)
  have hWo : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_interior
  obtain ⟨σ₀, hσ₀, hσle⟩ : ∃ σ₀ ∈ Ioo (0 : ℝ) 1, ∀ p ∈ F, σ₀ ≤ σ p := by
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 ∧ ∀ p ∈ F, x ≤ σ p :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)).and
        ((eventually_all_finset F).2 fun p hp ↦
          eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hσ p (hF p hp)).1))
    obtain ⟨x, hx, hx0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨x, ⟨hx0, hx.1⟩, hx.2⟩
  have hL : IsCompact (S.band i t 1 \ W) :=
    (FiniteSurface.isCompact_band ht1 (S.one_lt_inv_inner i)).diff hWo
  obtain ⟨t₂, ht₂1, ht₂t, ht₂⟩ : ∃ t₂ < 1, t < t₂ ∧ ∀ x ∈ S.band i t 1 \ W,
      ‖S.collar i x‖ < t₂ := by
    have hlt : ∀ x ∈ S.band i t 1 \ W, ‖S.collar i x‖ < 1 := fun x hx ↦ by
      refine lt_of_le_of_ne hx.1.2.2 fun h ↦ hx.2 ?_
      exact hcover ⟨hx.1.1, h.ge, h.le⟩
    have h : ∀ᶠ t₂ in 𝓝[<] (1 : ℝ), t < t₂ ∧ ∀ x ∈ S.band i t 1 \ W, ‖S.collar i x‖ < t₂ := by
      refine (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht2)).and ?_
      rcases (S.band i t 1 \ W).eq_empty_or_nonempty with he | he
      · simp [he]
      have hcont : ContinuousOn (fun x ↦ ‖S.collar i x‖) (S.band i t 1 \ W) :=
        ((S.collar i).continuousOn.mono fun _ (hx : _ ∈ S.band i t 1 \ W) ↦ hx.1.1).norm
      obtain ⟨y, hy, hmax⟩ := hL.exists_isMaxOn he hcont
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (hlt y hy))]
        with t₂ h x hx using (hmax hx).trans_lt h
    obtain ⟨t₂, h', h1⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨t₂, h1, h'.1, h'.2⟩
  refine ⟨σ₀, hσ₀, 1 - t₂ ^ 2, by nlinarith, fun f hf h0 hQ w hw ↦ ?_⟩
  have h01 : ‖S.collar i (f 0)‖ < 1 :=
    FiniteSurface.norm_lt_of_mem_carrier h0 (hf.2 (mem_ball_self one_pos))
  have h02 : t₂ < ‖S.collar i (f 0)‖ := by nlinarith [norm_nonneg (S.collar i (f 0))]
  have h0W : f 0 ∈ W := by
    by_contra h
    exact absurd (ht₂ (f 0) ⟨⟨h0, (ht₂t.trans h02).le, h01.le⟩, h⟩) (not_lt.2 h02.le)
  obtain ⟨p, hpF, hp⟩ := mem_iUnion₂.1 h0W
  have hm := hdisc p (hF p hpF) f hf (interior_subset hp)
  exact (hm (mem_ball_zero_iff.2 (hw.trans_le (hσle p hpF)))).1

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- The localization on a disc of fixed radius, with the factor `3`. -/
private theorem FiniteSurface.localize_three (i : Fin S.numEnds) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ q > (0 : ℝ), ∀ f, IsDisc S.carrier f → f 0 ∈ (S.collar i).source →
      1 - ‖S.collar i (f 0)‖ ^ 2 < q → ∀ w : ℂ, ‖w‖ ≤ σ → f w ∈ (S.collar i).source ∧
        1 - ‖S.collar i (f w)‖ ^ 2 ≤ 3 * (1 - ‖S.collar i (f 0)‖ ^ 2) := by
  obtain ⟨σ, hσ, q, hq, h⟩ := S.localize_step hH i
  have hσ0 : 0 < σ := hσ.1
  refine ⟨σ / 2, ⟨by linarith, by linarith [hσ.2]⟩, q, hq, fun f hf h0 hQ w hw ↦ ?_⟩
  have hsrc : ∀ z ∈ ball (0 : ℂ) 1, f ((σ : ℂ) * z) ∈ (S.collar i).source := fun z hz ↦ by
    refine h f hf h0 hQ _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    exact mul_lt_of_lt_one_right hσ0 (mem_ball_zero_iff.1 hz)
  obtain ⟨hd, hm⟩ := S.rescaled_disc hf hσ0.le hσ.2.le hsrc
  set z : ℂ := w / σ with hz
  have hz2 : ‖z‖ ≤ 1 / 2 := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
    linarith
  have hzm : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz2.trans_lt (by norm_num))
  have hzw : (σ : ℂ) * z = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.2 hσ0.ne')
  have hsp := pseudoHyperbolicExpr_map_le hd hm hzm (mem_ball_self one_pos)
  rw [pseudoHyperbolicExpr_zero_right] at hsp
  simp only [mul_zero, hzw] at hsp
  have hw0 := hsrc z hzm
  rw [hzw] at hw0
  refine ⟨hw0, ?_⟩
  have h1 := hm hzm
  have h2 := hm (mem_ball_self one_pos)
  rw [mem_ball_zero_iff] at h1 h2
  simp only [mul_zero, hzw] at h1 h2
  have h3 := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le h2 h1 (t := 1 / 2)
    (by norm_num) (hsp.trans hz2)
  norm_num at h3 ⊢
  exact h3

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] S hc hH in
/-- On the radius to `w ≠ 0` there is a point which is at most `k` steps of length `artanh σ`
from the origin and one step from `w`, if `w` is at most `k + 1` steps away. -/
private theorem exists_norm_lt_one_artanh_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (k : ℕ)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (hw : Real.artanh ‖w‖ ≤ (k + 1) * Real.artanh σ) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ Real.artanh ‖a‖ ≤ k * Real.artanh σ ∧
      pseudoHyperbolicExpr a w ≤ σ := by
  set τ := Real.artanh σ
  have hr0 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set u : ℂ := w / ‖w‖ with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self hr0.ne']
  have hwu : (‖w‖ : ℂ) * u = w :=
    mul_div_cancel₀ w (Complex.ofReal_ne_zero.2 hr0.ne')
  set L := Real.artanh ‖w‖
  have hL0 : 0 < L := Real.artanh_pos ⟨hr0, hw1⟩
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  set r := Real.tanh (k / (k + 1) * L) with hr
  have hrL : Real.artanh r = k / (k + 1) * L := Real.artanh_tanh _
  have hr0' : 0 ≤ r := by
    rw [hr, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  have hrw : r ≤ ‖w‖ := by
    have h1 : k / (k + 1) * L ≤ L := by
      refine mul_le_of_le_one_left hL0.le ?_
      rw [div_le_one hk1]
      linarith
    have h2 : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, Real.tanh_lt_one _⟩
    have h3' : ‖w‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hw1⟩
    rw [← Real.artanh_le_artanh_iff h2 h3', hrL]
    exact h1
  set a : ℂ := r * u with ha
  have han : ‖a‖ = r := by
    rw [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0', hu1, mul_one]
  have ha1 : ‖a‖ < 1 := han ▸ Real.tanh_lt_one _
  refine ⟨a, ha1, ?_, ?_⟩
  · rw [han, hrL, div_mul_eq_mul_div, div_le_iff₀ hk1]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpd : hyperbolicDist a w = L - Real.artanh r := by
    have := hyperbolicDist_radial hr0' hrw hw1 hu1
    rwa [hwu] at this
  have hLτ : hyperbolicDist a w ≤ τ := by
    rw [hpd, hrL, sub_le_iff_le_add, div_mul_eq_mul_div, ← sub_le_iff_le_add',
      le_div_iff₀ hk1]
    nlinarith
  have hmem := pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one ha1 hw1
  rw [← Real.artanh_le_artanh_iff hmem ⟨by linarith, hσ1⟩]
  rw [← hyperbolicDist_def]
  exact hLτ

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- **Localization.** A disc of the surface centred near the end `i` stays, up to radius `s`, in
the collar, and its distance to the circle grows at most by a constant factor. -/
theorem FiniteSurface.localize (i : Fin S.numEnds) {s : ℝ} (hs : s < 1) :
    ∃ B ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ f, IsDisc S.carrier f → f 0 ∈ (S.collar i).source →
      1 - ‖S.collar i (f 0)‖ ^ 2 < δ → ∀ w, ‖w‖ ≤ s → f w ∈ (S.collar i).source ∧
        1 - ‖S.collar i (f w)‖ ^ 2 ≤ B * (1 - ‖S.collar i (f 0)‖ ^ 2) := by
  obtain ⟨σ, hσ, q, hq, h⟩ := S.localize_three hH i
  set τ := Real.artanh σ
  have hτ0 : 0 < τ := Real.artanh_pos hσ
  have hQ0 : ∀ f, IsDisc S.carrier f → ∀ w ∈ ball (0 : ℂ) 1, f w ∈ (S.collar i).source →
      0 < 1 - ‖S.collar i (f w)‖ ^ 2 := fun f hf w hw hfw ↦ by
    have h1 := FiniteSurface.norm_lt_of_mem_carrier hfw (hf.2 hw)
    nlinarith [norm_nonneg (S.collar i (f w))]
  have key : ∀ k : ℕ, ∀ f, IsDisc S.carrier f → f 0 ∈ (S.collar i).source →
      3 ^ k * (1 - ‖S.collar i (f 0)‖ ^ 2) < q → ∀ w : ℂ, ‖w‖ < 1 → Real.artanh ‖w‖ ≤ k * τ →
      f w ∈ (S.collar i).source ∧
        1 - ‖S.collar i (f w)‖ ^ 2 ≤ 3 ^ k * (1 - ‖S.collar i (f 0)‖ ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro f _ h0 _ w hw1 hw
      have : w = 0 := by
        rw [Nat.cast_zero, zero_mul] at hw
        by_contra hne
        exact absurd (Real.artanh_pos ⟨norm_pos_iff.2 hne, hw1⟩) (not_lt.2 hw)
      simp [this, h0]
    | succ k ih =>
      intro f hf h0 hk w hw1 hw
      have hQ := hQ0 f hf 0 (mem_ball_self one_pos) h0
      have h3 : (1 : ℝ) ≤ 3 ^ (k + 1) := one_le_pow₀ (by norm_num)
      rcases eq_or_ne w 0 with rfl | hw0
      · exact ⟨h0, le_mul_of_one_le_left hQ.le h3⟩
      obtain ⟨a, ha1, haτ, haw⟩ :=
        exists_norm_lt_one_artanh_le hσ.1.le hσ.2 k hw0 hw1 (by exact_mod_cast hw)
      have hkq : 3 ^ k * (1 - ‖S.collar i (f 0)‖ ^ 2) < q := by
        refine lt_of_le_of_lt ?_ hk
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) k.le_succ) hQ.le
      obtain ⟨has, haQ⟩ := ih f hf h0 hkq a ha1 haτ
      set g := f ∘ discInvolution a with hg
      have hgd : IsDisc S.carrier g :=
        hf.comp (differentiableOn_discInvolution ha1) (mapsTo_discInvolution ha1)
      have hg0 : g 0 = f a := by simp [hg]
      set w' := discInvolution a w with hw'
      have hw'σ : ‖w'‖ ≤ σ := by
        rwa [hw', norm_discInvolution, pseudoHyperbolicExpr_comm]
      have hgQ : 1 - ‖S.collar i (g 0)‖ ^ 2 < q := by
        have : 3 ^ (k + 1) * (1 - ‖S.collar i (f 0)‖ ^ 2)
            = 3 * (3 ^ k * (1 - ‖S.collar i (f 0)‖ ^ 2)) := by ring
        have : 0 ≤ 3 ^ k * (1 - ‖S.collar i (f 0)‖ ^ 2) := mul_nonneg (by positivity) hQ.le
        rw [hg0]
        linarith
      obtain ⟨hs', hQ'⟩ := h g hgd (hg0 ▸ has) hgQ w' hw'σ
      have hgw : g w' = f w := by
        rw [hg, Function.comp_apply, hw', discInvolution_discInvolution ha1 hw1.le]
      rw [hgw] at hs' hQ'
      rw [hg0] at hQ'
      refine ⟨hs', hQ'.trans ?_⟩
      rw [pow_succ' (3 : ℝ) k]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Real.artanh (max s 0) / τ)
  refine ⟨3 ^ k, one_le_pow₀ (by norm_num), q / 3 ^ k, by positivity,
    fun f hf h0 hQ w hw ↦ ?_⟩
  have hm1 : max s 0 < 1 := max_lt hs one_pos
  have hws : ‖w‖ ≤ max s 0 := hw.trans (le_max_left _ _)
  refine key k f hf h0 ?_ w (hws.trans_lt hm1) ?_
  · rwa [lt_div_iff₀ (by positivity), mul_comm] at hQ
  · rw [div_le_iff₀ hτ0] at hk
    refine le_trans ?_ hk
    exact (Real.artanh_le_artanh_iff ⟨by linarith [norm_nonneg w], hws.trans_lt hm1⟩
      ⟨by linarith [le_max_right s 0], hm1⟩).2 hws

end Collar

end FRS
