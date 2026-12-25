/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma3

/-!
# M08 — Lemma 4 (divisor form)

Rudin's theorem with bounds, regularized situation (blueprint `M08_Lemma4.md`).

With `G` from `lemma3` and `E = exp G`: on `T²`, `log |H E| = Σ_a log |z₁ - a| + Σ_b log |z₂ - b|`
(zeros of the slices, all in `|a|, |b| ≤ s`), so `(1 - s)^M ≤ |H E| ≤ 2^M` there; the maximum
principle on the closed bidisc (`norm_le_of_forall_mem_torus`) gives `|H E| ≤ 2^M` on `D̄²`, and
`E(0) = exp(-∫_{T²} log |H| dσ)`.  The paper's `L¹` bound (ii) is replaced by this normalization.
-/

@[expose] public section

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- Slice factorization data used in `norm_mul_exp_bounds`: the monic polynomial of a slice, with
the bounds on the unit circle and the identity `log |P(w)| = Σ_a ord_a g · log |w - a|`. -/
theorem slice_bounds {g : ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 2 ^ zeroCount g 1 ∧ (1 - s) ^ zeroCount g 1 ≤ x ∧
      Real.log x = ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖ := by
  obtain ⟨P, hP, hroots, hmult, hdeg, -⟩ := exists_eq_polynomial_mul (hs.trans hR) hg hne
  have hs1 : ∀ a ∈ P.roots, ‖a‖ ≤ 1 := fun a ha ↦ (hroots a ha).trans hs.le
  have hlow := pow_sub_le_norm_eval hP hroots (by rw [hw]; exact hs.le : s ≤ ‖w‖)
  rw [hw] at hlow
  refine ⟨‖P.eval w‖, lt_of_lt_of_le (pow_pos (by linarith) _) hlow, ?_, ?_, ?_⟩
  · rw [hdeg 1 hs hR]; exact norm_eval_le_two_pow hP hs1 hw
  · rw [hdeg 1 hs hR]; exact hlow
  · exact log_norm_eval_eq_finsum hP hmult hroots (by rw [hw]; exact hs) (ρ := 1) hs hR.le

/-- The two-sided bound on `T²` for `H · exp G` when `G` satisfies the boundary identity of
`lemma3`: with `d = zeroCount (H(·, z₂)) 1 + zeroCount (H(z₁, ·)) 1`,
`(1 - s)^d ≤ |H(z) e^{G(z)}| ≤ 2^d`. -/
theorem norm_mul_exp_bounds {H G : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hG : ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
      (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
          Real.log ‖z.1 - a‖) +
        ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
          Real.log ‖z.2 - b‖)
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    ‖H z * exp (G z)‖ ≤
        2 ^ (zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1) ∧
      (1 - s) ^ (zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1) ≤
        ‖H z * exp (G z)‖ := by
  have hz1 : ‖z.1‖ = 1 := hz.1
  have hz2 : ‖z.2‖ = 1 := hz.2
  have hmaps1 : MapsTo (fun w : ℂ ↦ (w, z.2)) (ball 0 R) (ball 0 R) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢; rw [Prod.norm_def]; exact max_lt hw (by linarith)
  have hmaps2 : MapsTo (fun w : ℂ ↦ (z.1, w)) (ball 0 R) (ball 0 R) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢; rw [Prod.norm_def]; exact max_lt (by linarith) hw
  obtain ⟨x, hx0, hx2, hx1, hxl⟩ := slice_bounds (g := fun w ↦ H (w, z.2)) hR hs
    (hH.comp (differentiableOn_id.prodMk (differentiableOn_const _)) hmaps1)
    (fun w h1 h2 ↦ hne _ h1 h2 (by rw [hz2]; linarith) (by rw [hz2]; linarith)) hz1
  obtain ⟨y, hy0, hy2, hy1, hyl⟩ := slice_bounds (g := fun w ↦ H (z.1, w)) hR hs
    (hH.comp ((differentiableOn_const _).prodMk differentiableOn_id) hmaps2)
    (fun w h1 h2 ↦ hne _ (by rw [hz1]; linarith) (by rw [hz1]; linarith) h1 h2) hz2
  have hHz : H z ≠ 0 := hne z (by rw [hz1]; linarith) (by rw [hz1]; linarith)
    (by rw [hz2]; linarith) (by rw [hz2]; linarith)
  have hpos : 0 < ‖H z * exp (G z)‖ := norm_pos_iff.2 (mul_ne_zero hHz (exp_ne_zero _))
  have hlog : Real.log ‖H z * exp (G z)‖ = Real.log x + Real.log y := by
    rw [norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.2 hHz) (Real.exp_pos _).ne',
      Real.log_exp, hxl, hyl]
    linarith [hG z hz]
  have heq : ‖H z * exp (G z)‖ = x * y := by
    rw [← Real.exp_log hpos, hlog, Real.exp_add, Real.exp_log hx0, Real.exp_log hy0]
  rw [heq]
  exact ⟨mul_le_mul hx2 hy2 hy0.le (by positivity) |>.trans_eq (by rw [pow_add]),
    (by rw [pow_add]; exact mul_le_mul hx1 hy1 (by positivity) hx0.le)⟩

/-- Strong form of `lemma4` used in §2.3 and §3: `E` is holomorphic and zero-free on a
neighbourhood of `D̄²`, and `|H E|` is also bounded below on `T²` (the zeros of the slices lie in
`|w| ≤ s`). -/
theorem lemma4_strong {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs0 : 0 ≤ s) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ R' > 1, ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 R') ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) R', E z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus 1 1, (1 - s) ^ M ≤ ‖H z * E z‖) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ) := by
  obtain ⟨G, ⟨R₀, hR₀, hGd⟩, hG0, hGT⟩ := lemma3 hR hs hH hne
  refine ⟨min R R₀, lt_min hR hR₀, fun z ↦ exp (G z),
    (hGd.mono (ball_subset_ball (min_le_right _ _))).cexp, fun z _ ↦ exp_ne_zero _, ?_, ?_, ?_⟩
  · have hHE : DifferentiableOn ℂ (fun z ↦ H z * exp (G z)) (ball 0 (min R R₀)) :=
      (hH.mono (ball_subset_ball (min_le_left _ _))).mul
        (hGd.mono (ball_subset_ball (min_le_right _ _))).cexp
    intro z hz
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hz
    refine norm_le_of_forall_mem_torus isOpen_ball hHE (fun w h1 h2 ↦ ?_) (fun w hw ↦ ?_) hz.1 hz.2
    · rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (h1.trans_lt (lt_min hR hR₀)) (h2.trans_lt (lt_min hR hR₀))
    · exact ((norm_mul_exp_bounds hR hs hH hne hGT hw).1).trans
        (pow_le_pow_right₀ one_le_two (hM w hw))
  · intro z hz
    exact (pow_le_pow_of_le_one (by linarith) (by linarith) (hM z hz)).trans
      (norm_mul_exp_bounds hR hs hH hne hGT hz).2
  · simp only [hG0, ofReal_exp]

/-- **Lemma 4** (p. 341, divisor form, in the regularized situation of its proof).  If `H` is
holomorphic near `D̄²`, has no zeros near `T²` and its slice counts are at most `M` on `T²`, then
`H` times a holomorphic unit `E` is bounded by `2^M` on `D²` (`u = log |H E| - M log 2 ≤ 0`), with
`E(0) = exp(-∫_{T²} log |H| dσ)` (this normalization replaces the `L¹` bound (ii)). -/
theorem lemma4 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, E z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ) := by
  obtain ⟨R', hR', E, hE, hE0, hbound, -, hnorm⟩ :=
    lemma4_strong hR (le_max_right s 0) (max_lt hs one_pos) hH
      (fun z h₁ h₁' h₂ h₂' ↦ hne z ((le_max_left s 0).trans_lt h₁) h₁'
        ((le_max_left s 0).trans_lt h₂) h₂') hM
  have hsub : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 R' := ball_subset_ball hR'.le
  exact ⟨E, hE.mono hsub, fun z hz ↦ hE0 z (hsub hz),
    fun z hz ↦ hbound z (ball_subset_closedBall hz), hnorm⟩

end COC
