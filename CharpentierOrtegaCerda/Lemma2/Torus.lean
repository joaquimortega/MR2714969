/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma1
public import CharpentierOrtegaCerda.Lemma2.Jensen

/-!
# M06 — Lemma 2, torus means of `log |h|`

Tools on the torus means `torusAverage u r₁ r₂` (iterated circle averages) used in the proof of
Lemma 2 (blueprint `M06_Lemma2.md`, §4):

* the parametrization `torusParam r₁ r₂ : ℝ × ℝ → ℂ × ℂ` and Fubini
  (`torusAverage_swap_of_integrableOn`, `torusAverage_swap_of_continuous_param`);
* continuity of `log |h|` on a torus without zeros, hence integrability of the inner means;
* the two moves of the staircase: moving the second radius (`torusAverage_log_norm_sub_snd`,
  Jensen in the second variable for each fixed first variable) and the first radius
  (`torusAverage_log_norm_sub_fst`, by Fubini and symmetry), and their combination
  `torusAverage_log_norm_step` across a closed "rectangle" `S` without zeros;
* a radial neighbourhood of a torus without zeros (`exists_radial_nhds`);
* the comparison of torus means `torusAverage_log_norm_le` (monotonicity in each radius), valid
  also for tori through zeros of `h`, through a Tonelli argument
  (`integrableOn_log_norm_torusParam`).
-/

@[expose] public section

open Metric Set Filter Topology MeasureTheory Interval
open scoped Real

namespace COC

/-! ### Parametrization and Fubini -/

/-- The parametrization `(θ₁, θ₂) ↦ (r₁ e^{iθ₁}, r₂ e^{iθ₂})` of the torus `T_{r₁} × T_{r₂}`. -/
noncomputable def torusParam (r₁ r₂ : ℝ) (θ : ℝ × ℝ) : ℂ × ℂ :=
  (circleMap 0 r₁ θ.1, circleMap 0 r₂ θ.2)

theorem continuous_torusParam (r₁ r₂ : ℝ) : Continuous (torusParam r₁ r₂) := by
  unfold torusParam; fun_prop

theorem torusParam_mem_torus {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (θ : ℝ × ℝ) :
    torusParam r₁ r₂ θ ∈ torus r₁ r₂ :=
  ⟨by simp [torusParam, abs_of_nonneg h₁], by simp [torusParam, abs_of_nonneg h₂]⟩

/-- The torus mean as an iterated interval integral (unfolding `Real.circleAverage`). -/
theorem torusAverage_eq_intervalIntegral (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) :
    torusAverage u r₁ r₂ = (2 * π)⁻¹ * ∫ θ₁ in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ θ₂ in (0 : ℝ)..2 * π, u (torusParam r₁ r₂ (θ₁, θ₂)) := by
  simp only [torusAverage, Real.circleAverage_def, smul_eq_mul, torusParam]

/-- **Fubini for torus means.**  If `u ∘ torusParam r₁ r₂` is integrable on `(0, 2π]²`, the two
iterated means agree. -/
theorem torusAverage_swap_of_integrableOn {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : IntegrableOn (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁ := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have key := intervalIntegral_intervalIntegral_swap
    (F := fun θ₁ θ₂ ↦ u (circleMap 0 r₁ θ₁, circleMap 0 r₂ θ₂)) (a := 0) (b := 2 * π) (c := 0)
    (d := 2 * π) (by simpa [uIoc_of_le h2π, torusParam, Function.uncurry_def] using hu)
  simp only [torusAverage, Real.circleAverage_def, smul_eq_mul, Prod.swap_prod_mk,
    intervalIntegral.integral_const_mul]
  rw [key]

/-- Fubini for torus means when `u ∘ torusParam r₁ r₂` is continuous. -/
theorem torusAverage_swap_of_continuous_param {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : Continuous (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁ :=
  torusAverage_swap_of_integrableOn ((hu.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

/-- If `u` is continuous on the torus, the inner mean `w₁ ↦ ∫_{T_{r₂}} u(w₁, ·) dσ` is integrable
on the circle `T_{r₁}` (it is continuous there). -/
theorem circleIntegrable_circleAverage_of_continuous {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : Continuous (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))) :
    CircleIntegrable (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) 0 r₁ := by
  rw [circleIntegrable_def]
  apply Continuous.intervalIntegrable
  simp only [Real.circleAverage_def]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun θ₁ θ₂ ↦ u (torusParam r₁ r₂ (θ₁, θ₂))) hu 0 (2 * π)).const_smul ((2 * π)⁻¹ : ℝ)

/-- If `u ∘ torusParam r₁ r₂` is integrable on `(0, 2π]²`, the inner mean in the *first*
variable, `w₂ ↦ ∫_{T_{r₁}} u(·, w₂) dσ`, is integrable on the circle `T_{r₂}`. -/
theorem circleIntegrable_circleAverage_fst {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : IntegrableOn (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))) :
    CircleIntegrable (fun w₂ ↦ Real.circleAverage (fun w₁ ↦ u (w₁, w₂)) 0 r₁) 0 r₂ := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hvol : volume.restrict (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc 0 (2 * π)) = μ.prod μ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, hvol] at hu
  have := (hu.integral_prod_right).const_mul (2 * π)⁻¹
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π]
  refine this.congr (Eventually.of_forall fun θ₂ ↦ ?_)
  simp only [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2π, μ,
    torusParam]

/-- `log |h|` is continuous on a torus (inside the bidisc) on which `h` has no zeros. -/
theorem continuous_log_norm_torusParam {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1)
    (hne : ∀ z ∈ torus r₁ r₂, h z ≠ 0) :
    Continuous (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖) := by
  have hc : Continuous (fun θ ↦ h (torusParam r₁ r₂ θ)) :=
    hh.continuousOn.comp_continuous (continuous_torusParam _ _)
      (fun θ ↦ torus_subset_ball h₁' h₂' (torusParam_mem_torus h₁ h₂ θ))
  exact hc.norm.log (fun θ ↦ norm_ne_zero_iff.mpr (hne _ (torusParam_mem_torus h₁ h₂ θ)))

/-! ### The two moves of the staircase -/

/-- **Moving the second radius** (the term `B` of the paper, (4)).  If `h` has no zeros on
`{|z₁| = a, min b b' ≤ |z₂| ≤ max b b'}` and the slices `h(w₁, ·)`, `|w₁| = a`, have `N` zeros in
`D_b`, then the torus mean of `log |h|` changes by `N log (b'/b)`.  (Jensen on annuli in the second
variable for each fixed `w₁`, then average in `w₁`.) -/
theorem torusAverage_log_norm_sub_snd {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a b b' : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hb' : 0 ≤ b')
    (hb1' : b' < 1)
    (hne : ∀ z : ℂ × ℂ, ‖z.1‖ = a → min b b' ≤ ‖z.2‖ → ‖z.2‖ ≤ max b b' → h z ≠ 0) {N : ℕ}
    (hN : ∀ w₁ : ℂ, ‖w₁‖ = a → zeroCount (fun w ↦ h (w₁, w)) b = N) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a b' - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      N * Real.log (b' / b) := by
  have hpt : ∀ w₁ : ℂ, ‖w₁‖ = a →
      Real.circleAverage (fun w ↦ Real.log ‖h (w₁, w)‖) 0 b' =
        Real.circleAverage (fun w ↦ Real.log ‖h (w₁, w)‖) 0 b + N * Real.log (b' / b) := by
    intro w₁ hw₁
    have hg : DifferentiableOn ℂ (fun w ↦ h (w₁, w)) (ball 0 1) :=
      hh.comp ((differentiableOn_const w₁).prodMk differentiableOn_id) (fun w hw ↦ by
        simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt (hw₁ ▸ ha1) hw)
    have := circleAverage_log_norm_sub_of_nonneg hb hb' isOpen_ball
      (closedBall_subset_ball (max_lt hb1 hb1')) hg
      (fun w hw hw' ↦ hne (w₁, w) hw₁ hw hw')
    rw [hN w₁ hw₁] at this
    linarith
  have hT : ∀ z ∈ torus a b, h z ≠ 0 := fun z hz ↦
    hne z hz.1 (hz.2 ▸ min_le_left _ _) (hz.2 ▸ le_max_left _ _)
  have hint := circleIntegrable_circleAverage_of_continuous (u := fun z ↦ Real.log ‖h z‖)
    (continuous_log_norm_torusParam hh ha ha1 hb hb1 hT)
  have heq : torusAverage (fun z ↦ Real.log ‖h z‖) a b' =
      Real.circleAverage (fun w₁ ↦ Real.circleAverage (fun w ↦ Real.log ‖h (w₁, w)‖) 0 b +
        N * Real.log (b' / b)) 0 a := by
    unfold torusAverage
    apply Real.circleAverage_congr_sphere
    intro w₁ hw₁
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg ha] at hw₁
    exact hpt w₁ hw₁
  have hab : torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      Real.circleAverage (fun w₁ ↦ Real.circleAverage (fun w ↦ Real.log ‖h (w₁, w)‖) 0 b) 0 a :=
    rfl
  rw [heq, Real.circleAverage_fun_add hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hab]
  ring

/-- **Moving the first radius** (the term `A` of the paper, (5)).  If `h` has no zeros on
`{min a a' ≤ |z₁| ≤ max a a', |z₂| = b}` and the slices `h(·, w₂)`, `|w₂| = b`, have `M` zeros in
`D_{a'}` (the count at the *target* radius: this is how the paper's "just like before" is
justified, with the hypothesis at `t_{i+1}`), then the torus mean of `log |h|` changes by
`M log (a'/a)`.  (Fubini on the two tori and `torusAverage_log_norm_sub_snd` for
`h ∘ Prod.swap`.) -/
theorem torusAverage_log_norm_sub_fst {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a a' b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ha' : 0 ≤ a') (ha1' : a' < 1) (hb : 0 ≤ b)
    (hb1 : b < 1)
    (hne : ∀ z : ℂ × ℂ, min a a' ≤ ‖z.1‖ → ‖z.1‖ ≤ max a a' → ‖z.2‖ = b → h z ≠ 0) {M : ℕ}
    (hM : ∀ w₂ : ℂ, ‖w₂‖ = b → zeroCount (fun w ↦ h (w, w₂)) a' = M) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a' b - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      M * Real.log (a' / a) := by
  have hT : ∀ z ∈ torus a b, h z ≠ 0 := fun z hz ↦
    hne z (hz.1 ▸ min_le_left _ _) (hz.1 ▸ le_max_left _ _) hz.2
  have hT' : ∀ z ∈ torus a' b, h z ≠ 0 := fun z hz ↦
    hne z (hz.1 ▸ min_le_right _ _) (hz.1 ▸ le_max_right _ _) hz.2
  have e1 := torusAverage_swap_of_continuous_param (u := fun z ↦ Real.log ‖h z‖)
    (continuous_log_norm_torusParam hh ha' ha1' hb hb1 hT')
  have e2 := torusAverage_swap_of_continuous_param (u := fun z ↦ Real.log ‖h z‖)
    (continuous_log_norm_torusParam hh ha ha1 hb hb1 hT)
  have hcnt : ∀ w₂ : ℂ, ‖w₂‖ = b → zeroCount (fun w ↦ h (w, w₂)) a = M := fun w₂ hw₂ ↦ by
    rw [← hM w₂ hw₂]
    exact zeroCount_eq_of_forall_ne_zero_min_max (fun w hw hw' ↦ hne (w, w₂) hw hw' hw₂)
  have key := torusAverage_log_norm_sub_snd (h := fun z ↦ h z.swap)
    (differentiableOn_comp_swap_ball hh) hb hb1 ha ha1 ha' ha1'
    (fun z hz₁ hz₂ hz₃ ↦ hne z.swap hz₂ hz₃ hz₁) (N := M) hcnt
  rw [e1, e2]
  exact key

/-- **One step of the staircase** ((3)–(5) of the paper).  If `h` has no zeros on the closed
"rectangle" `S = {min a a' ≤ |z₁| ≤ max a a', min b b' ≤ |z₂| ≤ max b b'}`, the slices
`h(w₁, ·)`, `|w₁| = a`, have `N` zeros in `D_b` and the slices `h(·, w₂)`, `|w₂| = b'`, have `M`
zeros in `D_{a'}`, then `I(a', b') - I(a, b) = M log (a'/a) + N log (b'/b)`.  (Path
`(a, b) → (a, b') → (a', b')` through the corner torus `T_a × T_{b'}`.) -/
theorem torusAverage_log_norm_step {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a a' b b' : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ha' : 0 ≤ a') (ha1' : a' < 1) (hb : 0 ≤ b)
    (hb1 : b < 1) (hb' : 0 ≤ b') (hb1' : b' < 1)
    (hne : ∀ z : ℂ × ℂ, min a a' ≤ ‖z.1‖ → ‖z.1‖ ≤ max a a' → min b b' ≤ ‖z.2‖ →
      ‖z.2‖ ≤ max b b' → h z ≠ 0) {M N : ℕ}
    (hN : ∀ w₁ : ℂ, ‖w₁‖ = a → zeroCount (fun w ↦ h (w₁, w)) b = N)
    (hM : ∀ w₂ : ℂ, ‖w₂‖ = b' → zeroCount (fun w ↦ h (w, w₂)) a' = M) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a' b' - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      M * Real.log (a' / a) + N * Real.log (b' / b) := by
  have h1 := torusAverage_log_norm_sub_snd hh ha ha1 hb hb1 hb' hb1'
    (fun z hz₁ hz₂ hz₃ ↦ hne z (hz₁ ▸ min_le_left _ _) (hz₁ ▸ le_max_left _ _) hz₂ hz₃) hN
  have h2 := torusAverage_log_norm_sub_fst hh ha ha1 ha' ha1' hb' hb1'
    (fun z hz₁ hz₂ hz₃ ↦ hne z hz₁ hz₂ (hz₃ ▸ min_le_right _ _) (hz₃ ▸ le_max_right _ _)) hM
  linarith

/-! ### A radial neighbourhood of a torus without zeros -/

/-- Every `w` is at distance `| |w| - r |` from some point of the circle of radius `r ≥ 0`. -/
theorem exists_norm_eq_norm_sub_eq (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w' : ℂ, ‖w'‖ = r ∧ ‖w - w'‖ = |‖w‖ - r| := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨r, by simp [abs_of_nonneg hr], by simp [abs_of_nonneg hr]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨((r / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  · have : w - ((r / ‖w‖ : ℝ) : ℂ) * w = ((1 - r / ‖w‖ : ℝ) : ℂ) * w := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul,
      abs_of_pos hn]
    congr 1; field_simp

/-- **A radial neighbourhood without zeros.**  If `h` (holomorphic on the bidisc) has no zeros on
the torus `T_a × T_b` (`0 ≤ a, b < 1`), it has no zeros on the product of closed annuli
`{| |z₁| - a | ≤ δ, | |z₂| - b | ≤ δ}` for some `δ > 0`.  (Compactness of the torus,
`IsCompact.exists_thickening_subset_open`.) -/
theorem exists_radial_nhds {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hne : ∀ z ∈ torus a b, h z ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ × ℂ, |‖z.1‖ - a| ≤ δ → |‖z.2‖ - b| ≤ δ → h z ≠ 0 := by
  have hW : IsOpen (ball (0 : ℂ × ℂ) 1 ∩ h ⁻¹' {0}ᶜ) :=
    hh.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hT : torus a b ⊆ ball (0 : ℂ × ℂ) 1 ∩ h ⁻¹' {0}ᶜ := fun z hz ↦
    ⟨torus_subset_ball ha1 hb1 hz, hne z hz⟩
  obtain ⟨δ', hδ', hsub⟩ := (isCompact_torus a b).exists_thickening_subset_open hW hT
  refine ⟨δ' / 2, by positivity, fun z h1 h2 ↦ ?_⟩
  obtain ⟨w₁, hw₁, hd₁⟩ := exists_norm_eq_norm_sub_eq z.1 ha
  obtain ⟨w₂, hw₂, hd₂⟩ := exists_norm_eq_norm_sub_eq z.2 hb
  have hz : z ∈ thickening δ' (torus a b) := by
    rw [mem_thickening_iff]
    refine ⟨(w₁, w₂), ⟨hw₁, hw₂⟩, ?_⟩
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hd₁, hd₂]
    exact max_lt (by linarith) (by linarith)
  exact (hsub hz).2

/-! ### Monotonicity of torus means, also through zeros of `h` -/

/-- Slices of `log |h|` are integrable on circles inside the bidisc (Mathlib's
`MeromorphicOn.circleIntegrable_log_norm`; also when the slice vanishes identically, since
`Real.log 0 = 0`). -/
theorem circleIntegrable_log_norm_slice {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    CircleIntegrable (fun w ↦ Real.log ‖h (w₁, w)‖) 0 r := by
  have hg : DifferentiableOn ℂ (fun w ↦ h (w₁, w)) (ball 0 1) :=
    hh.comp ((differentiableOn_const w₁).prodMk differentiableOn_id) (fun w hw ↦ by
      simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt hw₁ hw)
  have hA := hg.analyticOnNhd isOpen_ball
  apply MeromorphicOn.circleIntegrable_log_norm
  exact (hA.mono (fun w hw ↦ by
    simp only [mem_sphere_zero_iff_norm, abs_of_nonneg hr] at hw
    simpa [hw] using hr1)).meromorphicOn

/-- The inner mean `θ₁ ↦ ∫_{T_{r₂}} log |h(r₁ e^{iθ₁}, ·)| dσ` is measurable (parametric integral
of a measurable function, `StronglyMeasurable.integral_prod_right'`). -/
theorem aestronglyMeasurable_circleAverage_log_norm {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂)
    (h₂' : r₂ < 1) :
    AEStronglyMeasurable
      (fun θ : ℝ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ, w₂)‖) 0 r₂)
      (volume.restrict (Ι 0 (2 * π))) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hc : Continuous (fun θ ↦ h (torusParam r₁ r₂ θ)) :=
    hh.continuousOn.comp_continuous (continuous_torusParam _ _)
      (fun θ ↦ torus_subset_ball h₁' h₂' (torusParam_mem_torus h₁ h₂ θ))
  have hFm : StronglyMeasurable (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖) :=
    (Real.measurable_log.comp hc.norm.measurable).stronglyMeasurable
  have := (hFm.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (2 * π)))).const_smul
    ((2 * π)⁻¹ : ℝ)
  refine this.aestronglyMeasurable.congr (Eventually.of_forall fun θ ↦ ?_)
  simp only [Real.circleAverage_def, intervalIntegral.integral_of_le h2π, torusParam,
    Pi.smul_apply]

/-- **Integrability of `log |h|` on a torus (Tonelli).**  If the inner mean
`w₁ ↦ ∫_{T_{r₂}} log |h(w₁, ·)| dσ` is integrable on `T_{r₁}`, then `log |h| ∘ torusParam r₁ r₂`
is integrable on `(0, 2π]²`.  (`log |h| ≤ K` on the torus, all slices are integrable, and
`integrable_prod_iff`.) -/
theorem integrableOn_log_norm_torusParam {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1)
    (hint : CircleIntegrable
      (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₂) 0 r₁) :
    IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖)
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π)) := by
  set F : ℝ × ℝ → ℝ := fun θ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖
  set μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hc : Continuous (fun θ ↦ h (torusParam r₁ r₂ θ)) :=
    hh.continuousOn.comp_continuous (continuous_torusParam _ _)
      (fun θ ↦ torus_subset_ball h₁' h₂' (torusParam_mem_torus h₁ h₂ θ))
  have hFm : StronglyMeasurable F :=
    (Real.measurable_log.comp hc.norm.measurable).stronglyMeasurable
  obtain ⟨K, hK⟩ := (isCompact_torus r₁ r₂).exists_bound_of_continuousOn
    (hh.continuousOn.mono (torus_subset_ball h₁' h₂'))
  have hFK : ∀ θ, F θ ≤ K := fun θ ↦
    (Real.log_le_self (norm_nonneg _)).trans (hK _ (torusParam_mem_torus h₁ h₂ θ))
  have hnorm : ∀ θ, ‖F θ‖ ≤ 2 * |K| - F θ := fun θ ↦ by
    have := hFK θ; rw [Real.norm_eq_abs]
    cases abs_cases (F θ) <;> cases abs_cases K <;> linarith
  have hvol : volume.restrict (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc 0 (2 * π)) = μ.prod μ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, hvol, integrable_prod_iff hFm.aestronglyMeasurable]
  have hslice : ∀ θ₁, Integrable (fun θ₂ ↦ F (θ₁, θ₂)) μ := fun θ₁ ↦ by
    have := circleIntegrable_log_norm_slice hh (w₁ := circleMap 0 r₁ θ₁)
      (by simp [abs_of_nonneg h₁, h₁']) h₂ h₂'
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π] at this
    exact this
  refine ⟨Eventually.of_forall hslice, ?_⟩
  have hout : Integrable (fun θ₁ ↦ ∫ θ₂, F (θ₁, θ₂) ∂μ) μ := by
    have := hint
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π] at this
    have heq : ∀ θ₁, ∫ θ₂, F (θ₁, θ₂) ∂μ = (2 * π) *
        Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ₁, w₂)‖) 0 r₂ := by
      intro θ₁
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
      rfl
    simp_rw [heq]; exact this.const_mul _
  refine Integrable.mono' ((integrable_const (2 * |K| * (2 * π))).sub hout)
    (hFm.norm.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun θ₁ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ θ₂, ‖F (θ₁, θ₂)‖ ∂μ ≤ ∫ θ₂, (2 * |K| - F (θ₁, θ₂)) ∂μ :=
        integral_mono (hslice θ₁).norm ((integrable_const _).sub (hslice θ₁)) (fun θ₂ ↦ hnorm _)
    _ = 2 * |K| * (2 * π) - ∫ θ₂, F (θ₁, θ₂) ∂μ := by
        rw [integral_sub (integrable_const _) (hslice θ₁), integral_const]
        simp [μ, h2π]; ring

/-- If `θ ↦ log ‖h (torusParam a b θ)‖` is continuous, the mean over the first circle of radius `a`
is circle-integrable in the second variable on the circle of radius `b`. -/
theorem circleIntegrable_circleAverage_log_norm_fst {h : ℂ × ℂ → ℂ} {a b : ℝ}
    (hcab : Continuous fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam a b θ)‖) :
    CircleIntegrable
      (fun w₂ ↦ Real.circleAverage (fun w₁ ↦ Real.log ‖h (w₁, w₂)‖) 0 a) 0 b := by
  have heqf : (fun θ : ℝ × ℝ ↦ (fun z ↦ Real.log ‖h z.swap‖) (torusParam b a θ)) =
        (fun θ ↦ Real.log ‖h (torusParam a b θ)‖) ∘ Prod.swap := by
    funext θ; simp only [torusParam, Function.comp_apply, Prod.swap_prod_mk, Prod.fst_swap,
      Prod.snd_swap]
  have hc' : Continuous (fun θ : ℝ × ℝ ↦ (fun z ↦ Real.log ‖h z.swap‖) (torusParam b a θ)) := by
    rw [heqf]; exact hcab.comp continuous_swap
  have := circleIntegrable_circleAverage_of_continuous (u := fun z ↦ Real.log ‖h z.swap‖)
      (r₁ := b) (r₂ := a) hc'
  simpa only [Prod.swap_prod_mk] using this

/-- **Monotonicity of torus means in each radius** ("by the subharmonicity", p. 333).  If
`0 < r₁ ≤ a < 1`, `0 < r₂ ≤ b < 1` and `h` has no zeros on `T_a × T_b`, then
`∫_{T_{r₁} × T_{r₂}} log |h| dσ ≤ max (∫_{T_a × T_b} log |h| dσ) 0`.  The torus `T_{r₁} × T_{r₂}`
may meet the zeros of `h`; the `max … 0` absorbs the case where the inner mean is not integrable
on `T_{r₁}` (then the Lean value of the left side is `0`). -/
theorem torusAverage_log_norm_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁a : r₁ ≤ a) (hr₂b : r₂ ≤ b) (ha1 : a < 1)
    (hb1 : b < 1) (hne : ∀ z ∈ torus a b, h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      max (torusAverage (fun z ↦ Real.log ‖h z‖) a b) 0 := by
  have hr₁1 : r₁ < 1 := hr₁a.trans_lt ha1
  have ha0 : 0 ≤ a := hr₁.le.trans hr₁a
  have hb0 : 0 ≤ b := hr₂.le.trans hr₂b
  by_cases hint₂ : CircleIntegrable
      (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₂) 0 r₁
  swap
  · have : torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ = 0 :=
      Real.circleAverage.integral_undef hint₂
    rw [this]; exact le_max_right _ _
  -- slices
  have hg₂ : ∀ w₁ : ℂ, ‖w₁‖ < 1 → DifferentiableOn ℂ (fun w ↦ h (w₁, w)) (ball 0 1) :=
    fun w₁ hw₁ ↦ hh.comp ((differentiableOn_const w₁).prodMk differentiableOn_id) (fun w hw ↦ by
      simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt hw₁ hw)
  have hg₁ : ∀ w₂ : ℂ, ‖w₂‖ < 1 → DifferentiableOn ℂ (fun w ↦ h (w, w₂)) (ball 0 1) :=
    fun w₂ hw₂ ↦ hh.comp (differentiableOn_id.prodMk (differentiableOn_const w₂)) (fun w hw ↦ by
      simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt hw hw₂)
  -- 2.1
  have s21 : ∀ w₁ ∈ sphere (0 : ℂ) |r₁|, Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₂ ≤
      Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 b := by
    intro w₁ hw₁
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr₁] at hw₁
    exact circleAverage_log_norm_mono isOpen_ball (hg₂ w₁ (hw₁ ▸ hr₁1)) hr₂ hr₂b
      (closedBall_subset_ball hb1)
  -- 2.2
  obtain ⟨K, hK⟩ := (isCompact_torus r₁ b).exists_bound_of_continuousOn
    (hh.continuousOn.mono (torus_subset_ball hr₁1 hb1))
  have s22 : ∀ w₁ ∈ sphere (0 : ℂ) |r₁|,
      Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 b ≤ K := by
    intro w₁ hw₁
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr₁] at hw₁
    apply Real.circleAverage_mono_on_of_le_circle
      (circleIntegrable_log_norm_slice hh (hw₁ ▸ hr₁1) hb0 hb1)
    intro w hw
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg hb0] at hw
    have := hK (w₁, w) ⟨hw₁, hw⟩
    exact (Real.log_le_self (norm_nonneg _)).trans this
  -- 2.3
  have hintb : CircleIntegrable
      (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 b) 0 r₁ := by
    rw [circleIntegrable_def] at hint₂ ⊢
    refine IntervalIntegrable.mono_fun' (hint₂.abs.add (intervalIntegrable_const (c := |K|)))
      (aestronglyMeasurable_circleAverage_log_norm hh hr₁.le hr₁1 hb0 hb1)
      (Eventually.of_forall fun θ ↦ ?_)
    have m := circleMap_mem_sphere' (0 : ℂ) r₁ θ
    have l1 := s21 _ m
    have l2 := s22 _ m
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · have := neg_abs_le (Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ, w₂)‖) 0 r₂)
      have := abs_nonneg K
      linarith
    · have := le_abs_self K
      have := abs_nonneg (Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ, w₂)‖) 0 r₂)
      linarith
  -- 2.4
  have s24 : torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁ b :=
    Real.circleAverage_mono hint₂ hintb s21
  -- 2.5
  have hF := integrableOn_log_norm_torusParam hh hr₁.le hr₁1 hb0 hb1 hintb
  have e25 : torusAverage (fun z ↦ Real.log ‖h z‖) r₁ b =
      Real.circleAverage
        (fun w₂ ↦ Real.circleAverage (fun w₁ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₁) 0 b := by
    rw [torusAverage_swap_of_integrableOn (u := fun z ↦ Real.log ‖h z‖) hF]
    simp only [torusAverage, Prod.swap_prod_mk]
  have hint' := circleIntegrable_circleAverage_fst (u := fun z ↦ Real.log ‖h z‖) hF
  -- 2.6
  have s26 : ∀ w₂ ∈ sphere (0 : ℂ) |b|, Real.circleAverage (fun w₁ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₁ ≤
      Real.circleAverage (fun w₁ ↦ Real.log ‖h (w₁, w₂)‖) 0 a := by
    intro w₂ hw₂
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg hb0] at hw₂
    exact circleAverage_log_norm_mono isOpen_ball (hg₁ w₂ (hw₂ ▸ hb1)) hr₁ hr₁a
      (closedBall_subset_ball ha1)
  -- 2.7
  have hcab := continuous_log_norm_torusParam hh ha0 ha1 hb0 hb1 hne
  have hinta := circleIntegrable_circleAverage_log_norm_fst hcab
  -- 2.8
  have e28 : torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      Real.circleAverage
        (fun w₂ ↦ Real.circleAverage (fun w₁ ↦ Real.log ‖h (w₁, w₂)‖) 0 a) 0 b := by
    rw [torusAverage_swap_of_continuous_param (u := fun z ↦ Real.log ‖h z‖) hcab]
    simp only [torusAverage, Prod.swap_prod_mk]
  have s28 := Real.circleAverage_mono hint' hinta s26
  calc torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤ torusAverage (fun z ↦ Real.log ‖h z‖) a b := by
        rw [e28]; rw [e25] at s24; exact s24.trans s28
    _ ≤ _ := le_max_left _ _

end COC
