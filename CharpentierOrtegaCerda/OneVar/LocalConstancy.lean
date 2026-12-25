/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.OneVar.Jensen

/-!
# M03 — Local constancy of the zero counts of slices

Blueprint `M03_OneVar.md`, §3.6.  The number of zeros of the slice `h(·, c)` in `D_ρ` is locally
constant in `(c, ρ)` near a point `(c₀, ρ₀)` such that `h(·, c₀)` has no zeros on `|w| = ρ₀`.

The proof does not use the argument principle (which would need the joint continuity of
`∂h/∂z₁`): the radius is moved across a zero-free annulus combinatorially
(`zeroCount_eq_of_forall_ne_zero`), and at a fixed pair of radii the zero count is
`(A₂(c) - A₁(c)) / log (ρ₂/ρ₁)` (Jensen on the annulus), where `A_i(c)` is the circle mean of
`log |h(·, c)|` over `|w| = ρ_i`, a continuous function of `c`.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- A point `w` with `| ‖w‖ - ρ | ≤ δ`, `δ < ρ`, is within `δ` of the circle of radius `ρ`. -/
theorem exists_near_sphere {w : ℂ} {ρ δ : ℝ} (hδ : δ < ρ) (hρ : 0 < ρ) (hw : |‖w‖ - ρ| ≤ δ) :
    ∃ w' : ℂ, ‖w'‖ = ρ ∧ ‖w - w'‖ ≤ δ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp only [norm_zero, zero_sub, abs_neg, abs_of_pos hρ] at hw
    linarith
  obtain ⟨h1, h2⟩ := norm_radial_mul hw0 (t := ρ) hρ.le
  exact ⟨_, h1, h2 ▸ hw⟩

/-- **Tube lemma** for the closed disc `{|w| ≤ ρ₀} × {c₀}` and the circle `{|w| = ρ₀} × {c₀}`. -/
theorem exists_tube {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hh : ContinuousOn h U)
    {c₀ : ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U)
    (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∃ δ > 0, δ < ρ₀ ∧ (∀ w c : ℂ, ‖w‖ ≤ ρ₀ + δ → ‖c - c₀‖ ≤ δ → (w, c) ∈ U) ∧
      ∀ w c : ℂ, ρ₀ - δ ≤ ‖w‖ → ‖w‖ ≤ ρ₀ + δ → ‖c - c₀‖ ≤ δ → h (w, c) ≠ 0 := by
  have hK₁ : IsCompact (closedBall (0 : ℂ) ρ₀ ×ˢ {c₀}) :=
    (isCompact_closedBall _ _).prod isCompact_singleton
  have hK₂ : IsCompact (sphere (0 : ℂ) ρ₀ ×ˢ {c₀}) :=
    (isCompact_sphere _ _).prod isCompact_singleton
  have hV : IsOpen (U ∩ h ⁻¹' {0}ᶜ) := hh.isOpen_inter_preimage hU isOpen_compl_singleton
  have hK₁U : closedBall (0 : ℂ) ρ₀ ×ˢ {c₀} ⊆ U := by
    rintro ⟨w, c⟩ ⟨hw, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact hsub w (by simpa using hw)
  have hK₂V : sphere (0 : ℂ) ρ₀ ×ˢ {c₀} ⊆ U ∩ h ⁻¹' {0}ᶜ := by
    rintro ⟨w, c⟩ ⟨hw, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨hsub w hw.le, hne w hw⟩
  obtain ⟨δ₁, hδ₁, hth₁⟩ := hK₁.exists_thickening_subset_open hU hK₁U
  obtain ⟨δ₂, hδ₂, hth₂⟩ := hK₂.exists_thickening_subset_open hV hK₂V
  have hm1 := (min_le_left (min δ₁ δ₂) ρ₀).trans (min_le_left δ₁ δ₂)
  have hm2 := (min_le_left (min δ₁ δ₂) ρ₀).trans (min_le_right δ₁ δ₂)
  have hm3 := min_le_right (min δ₁ δ₂) ρ₀
  refine ⟨min (min δ₁ δ₂) ρ₀ / 2, by positivity, by linarith, ?_, ?_⟩
  · intro w c hw hc
    apply hth₁
    rw [Metric.mem_thickening_iff]
    by_cases hwρ : ‖w‖ ≤ ρ₀
    · refine ⟨(w, c₀), ⟨by simpa using hwρ, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt (by linarith) (by linarith)
    · push Not at hwρ
      obtain ⟨w', h1, h2⟩ := exists_near_sphere (w := w) (ρ := ρ₀) (δ := min (min δ₁ δ₂) ρ₀ / 2)
        (by linarith) hρ₀ (by rw [abs_of_pos (by linarith)]; linarith)
      refine ⟨(w', c₀), ⟨by simpa using h1.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (by linarith) (by linarith)
  · intro w c hw1 hw2 hc
    have : (w, c) ∈ U ∩ h ⁻¹' {0}ᶜ := by
      apply hth₂
      rw [Metric.mem_thickening_iff]
      obtain ⟨w', h1, h2⟩ := exists_near_sphere (w := w) (ρ := ρ₀) (δ := min (min δ₁ δ₂) ρ₀ / 2)
        (by linarith) hρ₀ (abs_le.2 ⟨by linarith, by linarith⟩)
      refine ⟨(w', c₀), ⟨by simpa using h1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (by linarith) (by linarith)
    exact this.2

/-- Natural numbers whose casts are within `1` of each other are equal. -/
theorem nat_eq_of_abs_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  rw [abs_lt] at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h1
    linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h1
    linarith

/-- The zero count does not change when the radius moves inside a zero-free closed annulus. -/
theorem zeroCount_eq_of_mem_Icc {g : ℂ → ℂ} {ρ₁ ρ₂ ρ ρ₀ : ℝ}
    (hne : ∀ w : ℂ, ρ₁ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ → g w ≠ 0) (h1 : ρ₁ ≤ ρ) (h2 : ρ ≤ ρ₂)
    (h3 : ρ₁ ≤ ρ₀) (h4 : ρ₀ ≤ ρ₂) : zeroCount g ρ = zeroCount g ρ₀ := by
  rcases le_total ρ ρ₀ with h | h
  · exact (zeroCount_eq_of_forall_ne_zero h fun w hw hw' ↦
      hne w (h1.trans hw) (hw'.le.trans h4)).symm
  · exact zeroCount_eq_of_forall_ne_zero h fun w hw hw' ↦ hne w (h3.trans hw) (hw'.le.trans h2)

/-- Local constancy of the zero count for a positive radius. -/
theorem eventually_zeroCount_eq_of_pos {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (w, p.1)) p.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀ := by
  obtain ⟨δ, hδ, hδρ, hU2, hz⟩ := exists_tube hU hh.continuousOn hρ₀ hsub hne
  set ρ₁ := ρ₀ - δ
  set ρ₂ := ρ₀ + δ
  have hρ₁pos : 0 < ρ₁ := by linarith
  have hL : 0 < Real.log (ρ₂ / ρ₁) := Real.log_pos ((one_lt_div hρ₁pos).2 (by linarith))
  set A : ℝ → ℂ → ℝ := fun ρ c ↦ Real.circleAverage (fun w ↦ Real.log ‖h (w, c)‖) 0 ρ with hA
  set n : ℂ → ℝ := fun c ↦ (A ρ₂ c - A ρ₁ c) / Real.log (ρ₂ / ρ₁) with hn
  have hn_eq : ∀ c ∈ closedBall c₀ δ, n c = (zeroCount (fun w ↦ h (w, c)) ρ₀ : ℝ) := by
    intro c hc
    rw [mem_closedBall_iff_norm] at hc
    have hJ := circleAverage_log_norm_sub (g := fun w ↦ h (w, c)) hρ₁pos (by linarith : ρ₁ ≤ ρ₂)
      (isOpen_slice_fst hU c) (fun w hw ↦ hU2 w c (by simpa using hw) hc)
      (differentiableOn_slice_fst hh c) (fun w h1 h2 ↦ hz w c h1 h2 hc)
    have hc1 : zeroCount (fun w ↦ h (w, c)) ρ₁ = zeroCount (fun w ↦ h (w, c)) ρ₀ :=
      zeroCount_eq_of_mem_Icc (fun w h1 h2 ↦ hz w c h1 h2 hc) le_rfl (by linarith)
        (by linarith) (by linarith)
    simp only [hn, hA]
    rw [hJ, hc1]
    field_simp
  have hcont : ∀ ρ : ℝ, ρ₁ ≤ ρ → ρ ≤ ρ₂ →
      ContinuousOn (fun c ↦ A ρ c) (closedBall c₀ δ) := by
    intro ρ h1 h2
    have hρ : 0 < ρ := hρ₁pos.trans_le h1
    refine continuousOn_circleAverage_fst (u := fun z ↦ Real.log ‖h z‖) (r := ρ) ?_
    have hsubU : sphere (0 : ℂ) |ρ| ×ˢ closedBall c₀ δ ⊆ U := by
      rintro ⟨w, c⟩ ⟨hw, hc⟩
      rw [mem_sphere_zero_iff_norm, abs_of_pos hρ] at hw
      exact hU2 w c (by linarith) (mem_closedBall_iff_norm.1 hc)
    refine ContinuousOn.log (hh.continuousOn.mono hsubU).norm fun z hz ↦ ?_
    obtain ⟨hw, hc⟩ := hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos hρ] at hw
    exact norm_ne_zero_iff.2 (hz z.1 z.2 (by linarith) (by linarith) (mem_closedBall_iff_norm.1 hc))
  have hncont : ContinuousOn n (closedBall c₀ δ) :=
    ((hcont ρ₂ (by linarith) le_rfl).sub (hcont ρ₁ le_rfl (by linarith))).div_const _
  have hnat : ContinuousAt n c₀ := hncont.continuousAt (closedBall_mem_nhds c₀ hδ)
  have hev1 : ∀ᶠ c in 𝓝 c₀, |n c - n c₀| < 1 := by
    have := Metric.tendsto_nhds.1 hnat.tendsto 1 one_pos
    simpa [Real.dist_eq] using this
  have hev2 : ∀ᶠ c in 𝓝 c₀, c ∈ closedBall c₀ δ := closedBall_mem_nhds c₀ hδ
  have hev3 : ∀ᶠ p in 𝓝 (c₀, ρ₀), |n p.1 - n c₀| < 1 ∧ p.1 ∈ closedBall c₀ δ :=
    (continuous_fst.tendsto (c₀, ρ₀)).eventually (hev1.and hev2)
  have hev4 : ∀ᶠ p in 𝓝 (c₀, ρ₀), |p.2 - ρ₀| < δ :=
    (continuous_snd.tendsto (c₀, ρ₀)).eventually (Metric.eventually_nhds_iff.2
      ⟨δ, hδ, fun y hy ↦ by simpa [Real.dist_eq] using hy⟩)
  filter_upwards [hev3, hev4] with p hp3 hp4
  obtain ⟨hp3, hp3'⟩ := hp3
  have hp4' := abs_lt.1 hp4
  have hcc := mem_closedBall_iff_norm.1 hp3'
  rw [zeroCount_eq_of_mem_Icc (ρ := p.2) (ρ₀ := ρ₀) (fun w h1 h2 ↦ hz w p.1 h1 h2 hcc)
    (by linarith) (by linarith) (by linarith) (by linarith)]
  rw [hn_eq _ hp3', hn_eq c₀ (mem_closedBall_self hδ.le)] at hp3
  exact nat_eq_of_abs_sub_lt_one hp3

/-- **Local constancy of the zero count of a slice.**  Let `h` be holomorphic on an open set
`U ⊆ ℂ × ℂ`, `ρ₀ : ℝ`, and suppose the closed disc `{|w| ≤ ρ₀} × {c₀}` lies in `U` and `h` has
no zeros on the circle `{|w| = ρ₀} × {c₀}`.  Then for `(c, ρ)` close to `(c₀, ρ₀)`
the slice `h(·, c)` has as many zeros in `D_ρ` as `h(·, c₀)` in `D_{ρ₀}`. -/
theorem eventually_zeroCount_eq {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (w, p.1)) p.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀ := by
  rcases lt_trichotomy ρ₀ 0 with hρ₀ | rfl | hρ₀
  · have hev : ∀ᶠ p in 𝓝 (c₀, ρ₀), p.2 < 0 :=
      (continuous_snd.tendsto (c₀, ρ₀)).eventually (gt_mem_nhds hρ₀)
    filter_upwards [hev] with p hp
    rw [zeroCount_of_nonpos _ hp.le, zeroCount_of_nonpos _ hρ₀.le]
  · have h0 : (0, c₀) ∈ U := hsub 0 (by simp)
    have hne0 : h (0, c₀) ≠ 0 := hne 0 (by simp)
    have hev := (hh.continuousOn.continuousAt (hU.mem_nhds h0)).eventually_ne hne0
    obtain ⟨ε, hε, hεh⟩ := Metric.eventually_nhds_iff.1 hev
    have hev' : ∀ᶠ p in 𝓝 (c₀, (0 : ℝ)), dist p (c₀, 0) < ε := Metric.ball_mem_nhds _ hε
    filter_upwards [hev'] with p hp
    rw [zeroCount_of_nonpos _ le_rfl]
    refine zeroCount_eq_zero_of_forall_ne_zero fun w hw ↦ hεh ?_
    rw [Prod.dist_eq] at hp ⊢
    have hp1 := (max_lt_iff.1 hp)
    refine max_lt ?_ ?_
    · rw [dist_zero_right]
      have : dist p.2 (0 : ℝ) = |p.2| := by rw [Real.dist_eq, sub_zero]
      have : |p.2| = p.2 := abs_of_pos (hw.trans_le' (norm_nonneg w))
      linarith [hp1.2]
    · simpa using hp1.1
  · exact eventually_zeroCount_eq_of_pos hU hh hρ₀ hsub hne

/-- Local constancy of the zero count of the slices in the second variable. -/
theorem eventually_zeroCount_eq_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (c₀, w) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (c₀, w) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (p.1, w)) p.2 = zeroCount (fun w ↦ h (c₀, w)) ρ₀ :=
  eventually_zeroCount_eq (h := fun z ↦ h z.swap) (hU.preimage continuous_swap)
    (differentiableOn_comp_swap hh) hsub hne

end COC
