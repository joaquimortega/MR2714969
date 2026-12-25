/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma1
public import CharpentierOrtegaCerda.Lemma2.Torus

/-!
# M06 — Lemma 2

Jensen's formula along the curve of tori (blueprint `M06_Lemma2.md`).

Write `I(t)` for the mean of `log |h|` over the torus `T_{η₁(t)} × T_{η₂(t)}` and
`F(t) = I(t) - M log η₁(t) - N log η₂(t)` (`jensenDefect`).  Identity (6) of the paper says that
`F` is constant on `[0, 1)`.  We prove that `F` is locally constant (one step of the staircase,
`torusAverage_log_norm_step`, between `t` and nearby `t'`, inside a radial neighbourhood of the
torus without zeros, `exists_radial_nhds`) and conclude by `IsPreconnected.induction₂` on
`[0, 1)`; this replaces the paper's fine partition `t₀ < t₁ < ⋯ < t_n = t`.  Lean's convention
`Real.log 0 = 0` is harmless: if `η₁` vanishes somewhere then `M = 0`
(`count_eq_zero_of_eta_fst_eq_zero`).

The bound on `I(t)` follows since `log η_i(t) ≤ 0`; the bound on the means over `T_r × T_r` uses
the monotonicity of torus means in each radius (`torusAverage_log_norm_le`).

## Main statements

* `COC.lemma2_jensen`: identity (6) (p. 333).
* `COC.lemma2`: Lemma 2 (p. 332), torus-mean form.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- `F(t) = I(t) - M log η₁(t) - N log η₂(t)`, where `I(t)` is the mean of `log |h|` over the
torus `T_{η₁(t)} × T_{η₂(t)}`.  Identity (6) says that `F` is constant. -/
noncomputable def jensenDefect (h : ℂ × ℂ → ℂ) (η₁ η₂ : ℝ → ℝ) (M N : ℕ) (t : ℝ) : ℝ :=
  torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) - M * Real.log (η₁ t) -
    N * Real.log (η₂ t)

/-- If `η₁` vanishes at some `s`, the first count is `0` (it is a zero count in an empty disc). -/
theorem count_eq_zero_of_eta_fst_eq_zero {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) {M : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h0 : η₁ s = 0) : M = 0 := by
  have hz : ((0 : ℂ), (η₂ s : ℂ)) ∈ torus (η₁ s) (η₂ s) :=
    ⟨by simp [h0], Complex.norm_of_nonneg (hη.mapsTo_snd hs).1⟩
  rw [← hM s hs _ hz, h0, zeroCount_of_nonpos _ le_rfl]

/-- If `η₂` vanishes at some `s`, the second count is `0`. -/
theorem count_eq_zero_of_eta_snd_eq_zero {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) {N : ℕ}
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h0 : η₂ s = 0) : N = 0 := by
  have hz : ((η₁ s : ℂ), (0 : ℂ)) ∈ torus (η₁ s) (η₂ s) :=
    ⟨Complex.norm_of_nonneg (hη.mapsTo_fst hs).1, by simp [h0]⟩
  rw [← hN s hs _ hz, h0, zeroCount_of_nonpos _ le_rfl]

/-- `M log (x/y) = M log x - M log y` when `x, y ≠ 0` or `M = 0`. -/
theorem natCast_mul_log_div {M : ℕ} {x y : ℝ} (h : (x ≠ 0 ∧ y ≠ 0) ∨ M = 0) :
    (M : ℝ) * Real.log (x / y) = M * Real.log x - M * Real.log y := by
  rcases h with ⟨hx, hy⟩ | rfl
  · rw [Real.log_div hx hy]; ring
  · simp

/-- **Local constancy of `F`.**  For `s ∈ [0, 1)` and `s' ∈ [0, 1)` close to `s`, the closed
rectangle between the radii of `T_s` and `T_{s'}` has no zeros of `h`
(`exists_radial_nhds`, continuity of `η`), and one step of the staircase
(`torusAverage_log_norm_step`, with `N` from the hypothesis at `s` and `M` from the hypothesis at
`s'`) gives `F(s') = F(s)`. -/
theorem eventually_jensenDefect_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ s' in 𝓝[Ico (0 : ℝ) 1] s, jensenDefect h η₁ η₂ M N s' = jensenDefect h η₁ η₂ M N s := by
  obtain ⟨ha, ha1⟩ := hη.mapsTo_fst hs
  obtain ⟨hb, hb1⟩ := hη.mapsTo_snd hs
  obtain ⟨δ, hδ, hδne⟩ := exists_radial_nhds hh ha ha1 hb hb1 (hE s hs)
  filter_upwards [self_mem_nhdsWithin, (hη.continuousOn_fst s hs).eventually
    (Metric.ball_mem_nhds _ hδ), (hη.continuousOn_snd s hs).eventually
    (Metric.ball_mem_nhds _ hδ)] with s' hs' h1 h2
  obtain ⟨ha', ha1'⟩ := hη.mapsTo_fst hs'
  obtain ⟨hb', hb1'⟩ := hη.mapsTo_snd hs'
  rw [Real.dist_eq] at h1 h2
  have hne : ∀ z : ℂ × ℂ, min (η₁ s) (η₁ s') ≤ ‖z.1‖ → ‖z.1‖ ≤ max (η₁ s) (η₁ s') →
      min (η₂ s) (η₂ s') ≤ ‖z.2‖ → ‖z.2‖ ≤ max (η₂ s) (η₂ s') → h z ≠ 0 := by
    intro z z1 z2 z3 z4
    apply hδne
    · rw [abs_le]; constructor <;>
        cases le_total (η₁ s) (η₁ s') <;> simp_all [abs_lt] <;> linarith
    · rw [abs_le]; constructor <;>
        cases le_total (η₂ s) (η₂ s') <;> simp_all [abs_lt] <;> linarith
  have hN' : ∀ w₁ : ℂ, ‖w₁‖ = η₁ s → zeroCount (fun w ↦ h (w₁, w)) (η₂ s) = N :=
    fun w₁ hw ↦ hN s hs (w₁, (η₂ s : ℂ)) ⟨hw, Complex.norm_of_nonneg hb⟩
  have hM' : ∀ w₂ : ℂ, ‖w₂‖ = η₂ s' → zeroCount (fun w ↦ h (w, w₂)) (η₁ s') = M :=
    fun w₂ hw ↦ hM s' hs' ((η₁ s' : ℂ), w₂) ⟨Complex.norm_of_nonneg ha', hw⟩
  have key := torusAverage_log_norm_step hh ha ha1 ha' ha1' hb hb1 hb' hb1' hne hN' hM'
  have c1 : (η₁ s' ≠ 0 ∧ η₁ s ≠ 0) ∨ M = 0 := by
    by_cases a : η₁ s' = 0
    · exact Or.inr (count_eq_zero_of_eta_fst_eq_zero hη hM hs' a)
    by_cases b : η₁ s = 0
    · exact Or.inr (count_eq_zero_of_eta_fst_eq_zero hη hM hs b)
    exact Or.inl ⟨a, b⟩
  have c2 : (η₂ s' ≠ 0 ∧ η₂ s ≠ 0) ∨ N = 0 := by
    by_cases a : η₂ s' = 0
    · exact Or.inr (count_eq_zero_of_eta_snd_eq_zero hη hN hs' a)
    by_cases b : η₂ s = 0
    · exact Or.inr (count_eq_zero_of_eta_snd_eq_zero hη hN hs b)
    exact Or.inl ⟨a, b⟩
  rw [natCast_mul_log_div c1, natCast_mul_log_div c2] at key
  unfold jensenDefect
  linarith

/-- **Identity (6), defect form**: `F` is constant on `[0, 1)` (`IsPreconnected.induction₂`).
No positivity of the radii is needed and `t < t₀` is allowed. -/
theorem jensenDefect_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    jensenDefect h η₁ η₂ M N t = jensenDefect h η₁ η₂ M N t₀ := by
  have hF := fun s hs ↦ eventually_jensenDefect_eq hh hη hE hM hN (s := s) hs
  exact isPreconnected_Ico.induction₂
    (fun x y ↦ jensenDefect h η₁ η₂ M N x = jensenDefect h η₁ η₂ M N y)
    (fun x hx ↦ (hF x hx).mono fun _ hy ↦ hy.symm) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    (fun _ _ _ _ h ↦ h.symm) ht ht₀

/-- **Lemma 2, identity (6)** (p. 333).  With the constant slice counts `M, N` of Lemma 1, the
means of `log |h|` over the tori of the curve satisfy
`I(t) - I(t₀) = M log (η₁(t)/η₁(t₀)) + N log (η₂(t)/η₂(t₀))`. -/
theorem lemma2_jensen {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) -
        torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t₀) (η₂ t₀) =
      M * Real.log (η₁ t / η₁ t₀) + N * Real.log (η₂ t / η₂ t₀) := by
  have hF := jensenDefect_eq hh hη hE hM hN ht₀ ht
  have h1 : (η₁ t ≠ 0 ∧ η₁ t₀ ≠ 0) ∨ M = 0 := by
    by_cases a : η₁ t = 0
    · exact Or.inr (count_eq_zero_of_eta_fst_eq_zero hη hM ht a)
    by_cases b : η₁ t₀ = 0
    · exact Or.inr (count_eq_zero_of_eta_fst_eq_zero hη hM ht₀ b)
    exact Or.inl ⟨a, b⟩
  have h2 : (η₂ t ≠ 0 ∧ η₂ t₀ ≠ 0) ∨ N = 0 := by
    by_cases a : η₂ t = 0
    · exact Or.inr (count_eq_zero_of_eta_snd_eq_zero hη hN ht a)
    by_cases b : η₂ t₀ = 0
    · exact Or.inr (count_eq_zero_of_eta_snd_eq_zero hη hN ht₀ b)
    exact Or.inl ⟨a, b⟩
  rw [natCast_mul_log_div h1, natCast_mul_log_div h2]
  unfold jensenDefect at hF
  linarith

/-- The conclusion of Lemma 1 restricted to the tori: constant counts `M`, `N` on every torus of
the curve. -/
theorem exists_counts_on_tori {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ,
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
        zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N := by
  obtain ⟨M, N, hMN⟩ := lemma1 hh hη hE
  refine ⟨M, N, fun t ht z hz ↦ ?_, fun t ht z hz ↦ ?_⟩
  · obtain ⟨U, -, hTU, -, hU⟩ := hMN t ht; exact (hU z (hTU hz)).1
  · obtain ⟨U, -, hTU, -, hU⟩ := hMN t ht; exact (hU z (hTU hz)).2

/-- For every `r < 1` some torus of the curve has both radii `≥ r` (since `η_i(t) → 1`). -/
theorem exists_le_eta {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) {r : ℝ} (hr : r < 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, r ≤ η₁ t ∧ r ≤ η₂ t := by
  obtain ⟨t, h1, h2, h3⟩ := ((hη.tendsto_fst.eventually (lt_mem_nhds hr)).and
    ((hη.tendsto_snd.eventually (lt_mem_nhds hr)).and (Ioo_mem_nhdsLT zero_lt_one))).exists
  exact ⟨t, Ioo_subset_Ico_self h3, h1.le, h2.le⟩

/-- **Lemma 2** (p. 332, torus-mean form).  The means of `log |h|` over the tori
`T_{η₁(t)} × T_{η₂(t)}` and over `T_r × T_r` are bounded above.  (The paper deduces from the
latter the Blaschke condition `∫ δ |θ| < ∞` by [Ch1]; that step is not formalized.) -/
theorem lemma2 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ C : ℝ, (∀ t ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) ≤ C) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) r r ≤ C := by
  obtain ⟨M, N, hM, hN⟩ := exists_counts_on_tori hh hη hE
  set C₀ := jensenDefect h η₁ η₂ M N 0
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.mpr zero_lt_one
  have hI : ∀ t ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) ≤ C₀ := by
    intro t ht
    have hF := jensenDefect_eq hh hη hE hM hN h0 ht
    obtain ⟨a0, a1⟩ := hη.mapsTo_fst ht
    obtain ⟨b0, b1⟩ := hη.mapsTo_snd ht
    have l1 : (M : ℝ) * Real.log (η₁ t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos a0 a1.le)
    have l2 : (N : ℝ) * Real.log (η₂ t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos b0 b1.le)
    unfold jensenDefect at hF
    simp only [C₀, jensenDefect]
    linarith
  refine ⟨max (max C₀ 0) (Real.log ‖h 0‖), fun t ht ↦ (hI t ht).trans
    ((le_max_left _ _).trans (le_max_left _ _)), fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have : torusAverage (fun z ↦ Real.log ‖h z‖) 0 0 = Real.log ‖h 0‖ := by
      simp [torusAverage, Prod.mk_zero_zero]
    rw [this]; exact le_max_right _ _
  · obtain ⟨t, ht, h1, h2⟩ := exists_le_eta hη hr.2
    refine (torusAverage_log_norm_le hh hr0 hr0 h1 h2 (hη.mapsTo_fst ht).2
      (hη.mapsTo_snd ht).2 (hE t ht)).trans ?_
    exact (max_le_max (hI t ht) le_rfl).trans (le_max_left _ _)

end COC
