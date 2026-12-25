/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Alexander.Gluing
public import CharpentierOrtegaCerda.Theorem1
public import CharpentierOrtegaCerda.SectionIII

/-!
# Theorem 2.3 of chapter 2

Let `F B = h A` be the factorization without common factors. On
`Δ_r = {r < |z₁| = |z₂| < 1}` the divisors of `F` and `h` coincide, hence `A` has no zeros there.
Theorem 1 of Charpentier and Ortega-Cerdà gives a bounded function `a = c A` with `c` without
zeros, and `f = a h = c F B`.

## Implementation notes

* SIMPLIFICATION: the thesis writes `X = X' + X''`, where `X'` contains the irreducible components
  of `X` which meet `Δ_r`. Here the irreducible components are replaced by the factorization
  without common factors.
-/

open Set Metric Filter Complex
open scoped Topology

public section

namespace Tesi.Alexander

variable {F h A B : ℂ × ℂ → ℂ}

/-- A point of `Δ_r` belongs to the bidisc. -/
private lemma mem_ball_of_norm_eq {p : ℂ × ℂ} (h2 : ‖p.1‖ = ‖p.2‖) (h3 : ‖p.1‖ < 1) :
    p ∈ ball (0 : ℂ × ℂ) 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt h3 (h2 ▸ h3)

/-- If the divisor of `F` is the one of `h` near a point of `Δ_r`, then `F ≢ 0`. -/
private lemma exists_ne_zero_of_sameDivisor (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {r : ℝ} (hr : r < 1)
    (hFh : ∀ p : ℂ × ℂ, r < ‖p.1‖ → ‖p.1‖ = ‖p.2‖ → ‖p.1‖ < 1 →
      ∃ V ∈ 𝓝 p, COC.SameDivisorOn F h V) :
    ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0 := by
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt hr one_pos)
  have ht0 : 0 < t := (le_max_right r 0).trans_lt ht
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  set p : ℂ × ℂ := (t, t)
  have h1 : ‖p.1‖ = t := hn
  have h2 : ‖p.1‖ = ‖p.2‖ := rfl
  have hp : p ∈ ball (0 : ℂ × ℂ) 1 := mem_ball_of_norm_eq h2 (h1 ▸ ht1)
  obtain ⟨V, hV, g, -, hg0, hgF⟩ :=
    hFh p (h1 ▸ (le_max_left r 0).trans_lt ht) h2 (h1 ▸ ht1)
  obtain ⟨z, hz, hzV, hzb⟩ := ((frequently_ne_zero hh hh0 hp).and_eventually
    (inter_mem hV (isOpen_ball.mem_nhds hp))).exists
  exact ⟨z, hzb, by rw [hgF z hzV]; exact mul_ne_zero (hg0 z hzV) hz⟩

/-- The denominator `A` of the factorization `F B = h A` has no zeros on `Δ_r`. -/
private lemma ne_zero_of_sameDivisor (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) (hA : DifferentiableOn ℂ A (ball 0 1))
    (hB : DifferentiableOn ℂ B (ball 0 1))
    (hAB : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z * B z = h z * A z) {p : ℂ × ℂ}
    (hp : p ∈ ball (0 : ℂ × ℂ) 1) (hiso : ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0)
    {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 p) (hFh : COC.SameDivisorOn F h V) : A p ≠ 0 := by
  intro hAp
  have hbn := isOpen_ball.mem_nhds hp
  obtain ⟨g, hg, hg0, hgF⟩ := hFh
  have hgB : ∀ᶠ z in 𝓝 p, g z * B z = A z := by
    obtain ⟨W, hWs, hWo, hpW⟩ := _root_.mem_nhds_iff.1 (inter_mem hV hbn)
    filter_upwards [hWo.mem_nhds hpW] with z hz
    have hzb := (hWs hz).2
    have ht1 : Tendsto (fun w ↦ g w * B w - A w) (𝓝 z) (𝓝 (g z * B z - A z)) := by
      have h1 := (hg.mono (fun w hw ↦ (hWs hw).1)).continuousOn.continuousAt (hWo.mem_nhds hz)
      have h2 := hB.continuousOn.continuousAt (isOpen_ball.mem_nhds hzb)
      have h3 := hA.continuousOn.continuousAt (isOpen_ball.mem_nhds hzb)
      exact ((h1.mul h2).sub h3).tendsto
    by_contra hne
    have hev := ht1.eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨w, hw0, hw1, hwW⟩ := ((frequently_ne_zero hh hh0 hzb).and_eventually
      (hev.and (hWo.mem_nhds hz))).exists
    refine hw1 (sub_eq_zero.2 (mul_left_cancel₀ hw0 ?_))
    rw [← hAB w (hWs hwW).2, hgF w (hWs hwW).1]; ring
  have hfr := TauCeti.frequently_nhdsNE_eq_zero_of_analyticAt (by simp)
    (COC.analyticOnNhd_of_differentiableOn isOpen_ball hA p hp) hAp
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := (hfr.and_eventually (hiso.and
    ((hgB.filter_mono nhdsWithin_le_nhds).and (nhdsWithin_le_nhds hV)))).exists
  rcases hz1 with h | h
  · exact h hz
  · rw [hz] at hz2
    exact (mul_ne_zero (hg0 z hz3) h) hz2

/-- **Theorem 2.3 of chapter 2**: let `h ≢ 0` be bounded and holomorphic in the bidisc, and suppose
that the divisor of `F` coincides with the one of `h` near each point of
`Δ_r = {r < |z₁| = |z₂| < 1}`. Then the divisor of `F` is contained in the divisor of a bounded
holomorphic function `f ≢ 0`. The hypothesis is the equality of the divisors, with multiplicities,
along `Δ_r`. -/
theorem theorem2_3 {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : COC.IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0)
    {r : ℝ} (hr : r < 1)
    (hFh : ∀ p : ℂ × ℂ, r < ‖p.1‖ → ‖p.1‖ = ‖p.2‖ → ‖p.1‖ < 1 →
      ∃ V ∈ 𝓝 p, COC.SameDivisorOn F h V) :
    ∃ f : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ COC.DivisorLEOn F f (ball 0 1) := by
  have hF0 := exists_ne_zero_of_sameDivisor hh.1 hh0 hr hFh
  obtain ⟨A, B, hA, hB, ⟨z₀, hz₀, hAz₀⟩, -, hAB, hiso⟩ :=
    exists_coprime_factorization hF hh.1 hF0 hh0
  have hne : ∀ p : ℂ × ℂ, r < ‖p.1‖ → ‖p.1‖ = ‖p.2‖ → ‖p.1‖ < 1 → A p ≠ 0 := by
    intro p h1 h2 h3
    have hp := mem_ball_of_norm_eq h2 h3
    obtain ⟨V, hV, hsame⟩ := hFh p h1 h2 h3
    exact ne_zero_of_sameDivisor hh.1 hh0 hA hB hAB hp (hiso p hp) hV hsame
  obtain ⟨a, ha, c, hc, hc0, hac⟩ := COC.theorem1 hA (COC.Theorem1.isRadiusCurve_rudinRadius hr)
    (η₂ := COC.Theorem1.rudinRadius r) (by
      intro t ht z hz
      have hr' : max r 0 < 1 := max_lt hr one_pos
      have hle : r ≤ max r 0 := le_max_left _ _
      have h1 : r < COC.Theorem1.rudinRadius r t := by
        simp only [COC.Theorem1.rudinRadius]; nlinarith [ht.1, ht.2]
      have h2 : COC.Theorem1.rudinRadius r t < 1 := by
        simp only [COC.Theorem1.rudinRadius]; nlinarith [ht.1, ht.2]
      exact hne z (hz.1 ▸ h1) (hz.1.trans hz.2.symm) (hz.1 ▸ h2))
  refine ⟨fun z ↦ a z * h z, ha.mul hh, COC.exists_mul_ne_zero_of_ne_zero ha.1 hh.1 hz₀
    (by rw [hac z₀ hz₀]; exact mul_ne_zero (hc0 z₀ hz₀) hAz₀) hh0,
    fun z ↦ c z * B z, hc.mul hB, fun z hz ↦ ?_⟩
  have := hAB z hz
  simp only [hac z hz]
  linear_combination -c z * this

end Tesi.Alexander
