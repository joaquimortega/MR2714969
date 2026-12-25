/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma2
public import CharpentierOrtegaCerda.Theorem1Prime

/-!
# M10 — Theorem 1

Theorem 1 from Lemmas 1, 2 and Theorem 1′; Remark 1 (blueprint `M10_Theorem1.md`).

* `COC.theorem1` (p. 328): choose `t_n → 1⁻` with `η_i(t_n) > 0` and apply `theorem1'` to the
  radii `r^i_n = η_i(t_n)`: (a) is the hypothesis, (b) holds with `M + N` from `lemma1`, (c) is the
  first half of `lemma2`.
* `COC.theorem1_of_corner` (Remark 1: Rudin's theorem in `D²`, without the lower bound near `T²`
  of `COC.rudin`): the curve `η₁ = η₂ = rudinRadius r`.
* `COC.chee` (Remark 1: Zarantonello–Chee for `n = 2`): the curve
  `η₁ = cheeRadius₁ r`, `η₂ = cheeRadius₂ r η`.

The helpers live in the namespace `COC.Theorem1` to avoid name clashes with other modules.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

namespace Theorem1

/-- A sequence of parameters `t_n ∈ [0, 1)`, `t_n → 1⁻`, with `η₁(t_n) > 0` and `η₂(t_n) > 0`. -/
theorem exists_seq_radii {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ico (0 : ℝ) 1 ∧ 0 < η₁ (t n) ∧ 0 < η₂ (t n)) ∧
      Tendsto t atTop (𝓝[<] 1) := by
  have h0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 ∧ 0 < η₁ t ∧ 0 < η₂ t :=
    h0.and
      ((hη.tendsto_fst.eventually_const_lt zero_lt_one).and
        (hη.tendsto_snd.eventually_const_lt zero_lt_one))
  obtain ⟨t, ht, hP⟩ := Filter.exists_seq_forall_of_frequently hev.frequently
  exact ⟨t, hP, ht⟩

/-- The radii of Remark 1 for Rudin varieties: `t ↦ (1 + r')/2 + (1 - r') t / 2`,
`r' = max r 0`; it maps `[0, 1)` onto `[(1 + r')/2, 1)`. -/
noncomputable def rudinRadius (r t : ℝ) : ℝ :=
  (1 + max r 0) / 2 + (1 - max r 0) * t / 2

theorem isRadiusCurve_rudinRadius {r : ℝ} (hr : r < 1) :
    IsRadiusCurve (rudinRadius r) (rudinRadius r) := by
  have hr' : max r 0 < 1 := max_lt hr one_pos
  have h0 : 0 ≤ max r 0 := le_max_right _ _
  have hc : Continuous (rudinRadius r) := by unfold rudinRadius; fun_prop
  have hm : MapsTo (rudinRadius r) (Ico 0 1) (Ico 0 1) := by
    intro t ht
    simp only [rudinRadius, mem_Ico] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  have ht : Tendsto (rudinRadius r) (𝓝[<] 1) (𝓝 1) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    convert this using 2
    simp only [rudinRadius]; ring
  exact ⟨hc.continuousOn, hc.continuousOn, hm, hm, ht, ht⟩

theorem avoidsTori_rudinRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) : AvoidsTori h (rudinRadius r) (rudinRadius r) := by
  intro t ht z hz
  apply hne
  have hr' : max r 0 < 1 := max_lt hr one_pos
  have hle : r ≤ max r 0 := le_max_left _ _
  have h1 : r < rudinRadius r t := by
    simp only [rudinRadius]; nlinarith [ht.1, ht.2]
  have h2 : rudinRadius r t < 1 := by
    simp only [rudinRadius]; nlinarith [ht.1, ht.2]
  simp only [corner, mem_ofPred_eq, hz.1, hz.2]
  exact ⟨h1, h2, h1, h2⟩

/-- The first radius of Remark 1 for Zarantonello–Chee varieties: `t ↦ r + (1 - r) t`; it maps
`[0, 1)` onto `[r, 1)`. -/
def cheeRadius₁ (r t : ℝ) : ℝ :=
  r + (1 - r) * t

/-- The second radius of Remark 1 for Zarantonello–Chee varieties:
`t ↦ max (t, (1 + η(r + (1 - r) t))/2)`.  The term `(1 + η)/2` lies strictly between the bound
`η(|z₁|)` of Zarantonello's condition and `1`; the `max` with `t` forces the limit `1`. -/
noncomputable def cheeRadius₂ (r : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  max t ((1 + η (cheeRadius₁ r t)) / 2)

theorem isRadiusCurve_cheeRadius {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {η : ℝ → ℝ}
    (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1)) :
    IsRadiusCurve (cheeRadius₁ r) (cheeRadius₂ r η) := by
  have hc1 : Continuous (cheeRadius₁ r) := by unfold cheeRadius₁; fun_prop
  have hm1 : MapsTo (cheeRadius₁ r) (Ico 0 1) (Ico r 1) := by
    intro t ht
    simp only [cheeRadius₁, mem_Ico] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  have hηlt : ∀ t ∈ Ico (0 : ℝ) 1, η (cheeRadius₁ r t) < 1 := fun t ht ↦ (hηm (hm1 ht)).2
  refine ⟨hc1.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.sup continuousOn_id (((continuousOn_const.add
      (hηc.comp hc1.continuousOn hm1))).div_const 2)
  · intro t ht
    have := hm1 ht
    exact ⟨hr0.trans this.1, this.2⟩
  · intro t ht
    simp only [cheeRadius₂, mem_Ico]
    have := hηlt t ht
    exact ⟨ht.1.trans (le_max_left _ _), max_lt ht.2 (by linarith)⟩
  · have := (hc1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    convert this using 2
    simp [cheeRadius₁]
  · have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun t ↦ le_max_left _ _) ?_
    · exact (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with t ht
      exact max_le ht.2.le (by linarith [hηlt t ht])

theorem avoidsTori_cheeRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1) {η : ℝ → ℝ}
    (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    AvoidsTori h (cheeRadius₁ r) (cheeRadius₂ r η) := by
  intro t ht z hz h0
  have hm1 : cheeRadius₁ r t ∈ Ico r 1 := by
    simp only [cheeRadius₁, mem_Ico]
    constructor <;> nlinarith [ht.1, ht.2]
  have hη := hηm hm1
  have h2 : (1 + η (cheeRadius₁ r t)) / 2 ≤ cheeRadius₂ r η t := le_max_right _ _
  have h2' : cheeRadius₂ r η t < 1 := max_lt ht.2 (by linarith [hη.2])
  have hball : z ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff, Prod.norm_def, hz.1, hz.2]
    exact max_lt hm1.2 h2'
  have := hE z hball h0 (hz.1 ▸ hm1.1) (by rw [hz.2]; linarith [hη.1])
  rw [hz.1, hz.2] at this
  linarith [hη.2]

end Theorem1

/-- **Theorem 1** (p. 328).  If the support of the divisor of `h` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, then it is the divisor of a bounded holomorphic function. -/
theorem theorem1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  obtain ⟨t, ht, htl⟩ := Theorem1.exists_seq_radii hη
  obtain ⟨M, N, hMN⟩ := lemma1 hh hη hE
  obtain ⟨C, hC, -⟩ := lemma2 hh hη hE
  obtain ⟨f, hf, hf1, hfh⟩ := theorem1' hh (r₁ := fun n ↦ η₁ (t n)) (r₂ := fun n ↦ η₂ (t n))
    (fun n ↦ ⟨(ht n).2.1.le, (hη.mapsTo_fst (ht n).1).2⟩)
    (fun n ↦ ⟨(ht n).2.2.le, (hη.mapsTo_snd (ht n).1).2⟩)
    (hη.tendsto_fst.comp htl) (hη.tendsto_snd.comp htl)
    (fun n ↦ hE (t n) (ht n).1)
    ⟨M + N, fun n z hz ↦ by
      obtain ⟨U, -, hTU, -, hU⟩ := hMN (t n) (ht n).1
      rw [(hU z (hTU hz)).1, (hU z (hTU hz)).2]⟩
    ⟨C, fun n ↦ hC (t n) (ht n).1⟩
  exact ⟨f, ⟨hf, 1, hf1⟩, hfh⟩

/-- **Rudin's theorem in the bidisc** (Remark 1 after Theorem 1, p. 328; [Ru1]), as a corollary of
Theorem 1: if `h` has no zeros on a corner `{r < |z₁| < 1, r < |z₂| < 1}`, the divisor of `h` is
the divisor of a bounded holomorphic function.  (`COC.rudin` adds a lower bound near `T²`.) -/
theorem theorem1_of_corner {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : r < 1) (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  exact theorem1 hh (Theorem1.isRadiusCurve_rudinRadius hr) (Theorem1.avoidsTori_rudinRadius hr hne)

/-- **Chee's theorem for `n = 2`** (Remark 1 after Theorem 1, p. 328): if the zero set of `h`
satisfies Zarantonello's condition `|z₂| ≤ η(|z₁|)` in `{|z₁| ≥ r, |z₂| ≥ r}`, then the divisor of
`h` is the divisor of a bounded holomorphic function. -/
theorem chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  exact theorem1 hh (Theorem1.isRadiusCurve_cheeRadius hr0 hr hηc hηm)
    (Theorem1.avoidsTori_cheeRadius hr hηm hE)

end COC

