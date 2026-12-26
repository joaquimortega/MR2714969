/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Sheets

/-!
# Holomorphic quotients in a local model

If `g` is locally divisible by `D` at the points of a local model above the good set, and the zeros
of `D` stay away from the boundary in `w`, then `g = G D` with `G` holomorphic in a smaller box,
including above the zeros of `δ`: the quotient is bounded by the maximum principle in
`w`, and extends by Riemann's theorem.
-/

open Set Metric Filter
open scoped Topology

public section

namespace Tesi.Cousin

/-- Local quotients by a function which is not locally zero glue. -/
theorem exists_analyticOnNhd_eventuallyEq_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {W : Set F} (hW : IsOpen W) {g D : F → ℂ}
    (hD0 : ∀ q ∈ W, ∃ᶠ z in 𝓝 q, D z ≠ 0)
    (h : ∀ q ∈ W, ∃ k : F → ℂ, AnalyticAt ℂ k q ∧ g =ᶠ[𝓝 q] fun z ↦ k z * D z) :
    ∃ G : F → ℂ, AnalyticOnNhd ℂ G W ∧ ∀ q ∈ W, g =ᶠ[𝓝 q] fun z ↦ G z * D z := by
  choose! k hk heq using h
  have hH : ∀ q ∈ W, (fun z ↦ k z z) =ᶠ[𝓝 q] k q := fun q hq ↦ by
    filter_upwards [hW.mem_nhds hq, (heq q hq).eventually_nhds,
      (hk q hq).eventually_analyticAt] with z hz hzq hza
    refine eq_of_frequently_ne_zero (f := k z) (g := k q) (hk z hz).continuousAt
      hza.continuousAt (hD0 z hz) ?_
    filter_upwards [heq z hz, hzq] with t ht1 ht2 ht0
    exact mul_right_cancel₀ ht0 (ht1.symm.trans ht2)
  refine ⟨fun z ↦ k z z, fun q hq ↦ (hk q hq).congr (hH q hq).symm, fun q hq ↦ ?_⟩
  filter_upwards [heq q hq, hH q hq] with z h1 h2
  rw [h1, h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace LocalModel

variable {X : Set E} {p : E} {N : Set E} (L : LocalModel X p N)

/-- The smaller box on which the quotients extend. -/
noncomputable def smallBox : Set ((Fin L.n → ℂ) × ℂ) :=
  ball 0 (L.r / 2) ×ˢ ball (0 : ℂ) (3 * L.ρ / 4)

lemma isOpen_smallBox : IsOpen L.smallBox := isOpen_ball.prod isOpen_ball

lemma zero_mem_smallBox : (0 : (Fin L.n → ℂ) × ℂ) ∈ L.smallBox :=
  ⟨mem_ball_self (half_pos L.r_pos),
    mem_ball_self (by have := L.ρ_pos; positivity)⟩

lemma smallBox_subset : L.smallBox ⊆ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ :=
  prod_mono (ball_subset_ball (half_le_self L.r_pos.le))
    (ball_subset_ball (by linarith [L.ρ_pos]))

/-- A function which is analytic in the box and has its zeros in `|w| < ρ / 2` is not locally
zero. -/
lemma frequently_ne_zero_of_zeros {D : (Fin L.n → ℂ) × ℂ → ℂ}
    (hD : AnalyticOnNhd ℂ D (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ))
    (hD0 : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, D q = 0 → ‖q.2‖ < L.ρ / 2)
    {q : (Fin L.n → ℂ) × ℂ} (hq : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ) :
    ∃ᶠ z in 𝓝 q, D z ≠ 0 := by
  have hρ := L.ρ_pos
  have hs : AnalyticOnNhd ℂ (fun w ↦ D (q.1, w)) (ball 0 L.ρ) := fun w hw ↦
    (hD (q.1, w) ⟨hq.1, hw⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hfr : ∃ᶠ w in 𝓝 q.2, D (q.1, w) ≠ 0 := by
    intro hcon
    have h1 : ((3 * L.ρ / 4 : ℝ) : ℂ) ∈ ball (0 : ℂ) L.ρ := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
      linarith
    have h2 := hs.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      hq.2 (hcon.mono fun _ ↦ not_not.1) h1
    have h3 := hD0 (q.1, ((3 * L.ρ / 4 : ℝ) : ℂ)) ⟨hq.1, h1⟩ h2
    rw [Complex.norm_of_nonneg (by positivity)] at h3
    linarith
  have ht : Tendsto (fun w ↦ (q.1, w)) (𝓝 q.2) (𝓝 q) := (Continuous.prodMk_right q.1).tendsto _
  exact ht.frequently hfr

/-- The quotient is bounded in the small box above the good set. -/
private lemma exists_bound {g D G : (Fin L.n → ℂ) × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ))
    (hD : AnalyticOnNhd ℂ D (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ))
    (hD0 : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, D q = 0 → ‖q.2‖ < L.ρ / 2)
    (hG : AnalyticOnNhd ℂ G (L.good ×ˢ ball (0 : ℂ) L.ρ))
    (hGD : ∀ q ∈ L.good ×ˢ ball (0 : ℂ) L.ρ, g q = G q * D q) :
    ∃ M : ℝ, ∀ q ∈ L.smallBox, q.1 ∈ L.good → ‖G q‖ ≤ M := by
  have hρ := L.ρ_pos
  set σ : ℝ := 3 * L.ρ / 4
  have hσ : 0 < σ := by positivity
  set K : Set ((Fin L.n → ℂ) × ℂ) := closedBall 0 (L.r / 2) ×ˢ sphere 0 σ
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKb : K ⊆ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ :=
    prod_mono (closedBall_subset_ball (half_lt_self L.r_pos))
      (sphere_subset_closedBall.trans (closedBall_subset_ball (by simp only [σ]; linarith)))
  have hDK : ∀ q ∈ K, D q ≠ 0 := fun q hq h0 ↦ by
    have h1 := hD0 q (hKb hq) h0
    rw [mem_sphere_zero_iff_norm.1 hq.2] at h1
    simp only [σ] at h1
    linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun q ↦ g q / D q)
    ((hg.continuousOn.mono hKb).div (hD.continuousOn.mono hKb) hDK)
  refine ⟨M, fun q hq hqg ↦ ?_⟩
  have hsl : ∀ w ∈ closedBall (0 : ℂ) σ, AnalyticAt ℂ (fun w ↦ G (q.1, w)) w := fun w hw ↦
    (hG (q.1, w) ⟨hqg, closedBall_subset_ball (by simp only [σ]; linarith) hw⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w ↦ G (q.1, w))
    (U := ball (0 : ℂ) σ) isBounded_ball ⟨fun w hw ↦ ?_, ?_⟩ (fun w hw ↦ ?_)
    (subset_closure hq.2)
  · exact (hsl w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
  · rw [closure_ball _ hσ.ne']
    exact fun w hw ↦ (hsl w hw).continuousAt.continuousWithinAt
  · rw [frontier_ball _ hσ.ne'] at hw
    have hwK : (q.1, w) ∈ K := ⟨ball_subset_closedBall hq.1, hw⟩
    have h1 := hM _ hwK
    rw [hGD (q.1, w) ⟨hqg, (hKb hwK).2⟩, mul_div_cancel_right₀ _ (hDK _ hwK)] at h1
    exact h1

/-- **Holomorphic quotient in the small box.** -/
theorem exists_quotient {g D : (Fin L.n → ℂ) × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ))
    (hD : AnalyticOnNhd ℂ D (ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ))
    (hD0 : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, D q = 0 → ‖q.2‖ < L.ρ / 2)
    (hdiv : ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good → q.2 ∈ ball (0 : ℂ) L.ρ →
      ∃ k : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticAt ℂ k q ∧ g =ᶠ[𝓝 q] fun z ↦ k z * D z) :
    ∃ G : (Fin L.n → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ G L.smallBox ∧
      ∀ q ∈ L.smallBox, g q = G q * D q := by
  have hWb : L.good ×ˢ ball (0 : ℂ) L.ρ ⊆ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ :=
    prod_mono (fun x hx ↦ hx.1) Subset.rfl
  obtain ⟨G₀, hG₀, heq⟩ := exists_analyticOnNhd_eventuallyEq_mul
    (W := L.good ×ˢ ball (0 : ℂ) L.ρ) (L.isOpen_good.prod isOpen_ball)
    (fun q hq ↦ L.frequently_ne_zero_of_zeros hD hD0 (hWb hq))
    (fun q hq ↦ hdiv q hq.1 hq.2)
  have hGD : ∀ q ∈ L.good ×ˢ ball (0 : ℂ) L.ρ, g q = G₀ q * D q := fun q hq ↦
    (heq q hq).self_of_nhds
  obtain ⟨M, hM⟩ := L.exists_bound hg hD hD0 hG₀ hGD
  have hZ : ∀ q, q ∈ L.smallBox \ {t : (Fin L.n → ℂ) × ℂ | ∀ _ : Unit, L.δ t.1 = 0} →
      q ∈ L.smallBox ∧ q.1 ∈ L.good := fun q hq ↦
    ⟨hq.1, (L.smallBox_subset hq.1).1, fun h ↦ hq.2 fun _ ↦ h⟩
  obtain ⟨G, hG, hGe⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero
    (ι := Unit) (g := fun _ t ↦ L.δ t.1) (U := L.smallBox) (f := G₀) L.isOpen_smallBox
    (fun _ t ht ↦ show AnalyticAt ℂ (fun s : (Fin L.n → ℂ) × ℂ ↦ L.δ s.1) t from
      AnalyticAt.comp (f := Prod.fst) (L.analytic_δ t.1 (L.smallBox_subset ht).1) analyticAt_fst)
    (fun q hq ↦ (hG₀ q ⟨(hZ q hq).2, (L.smallBox_subset hq.1).2⟩).differentiableAt
      |>.differentiableWithinAt)
    (fun q hq ↦ ⟨L.smallBox, L.isOpen_smallBox.mem_nhds hq, M, by
      rintro _ ⟨t, ht, rfl⟩
      exact hM t (hZ t ht).1 (hZ t ht).2⟩)
  refine ⟨G, hG, fun q hq ↦ ?_⟩
  have hqb := L.smallBox_subset hq
  refine eq_of_frequently_ne_zero (f := g) (g := G * D) (φ := fun t ↦ L.δ t.1)
    (hg q hqb).continuousAt ((hG q hq).continuousAt.mul (hD q hqb).continuousAt) ?_ ?_
  · have ht : Tendsto (fun x ↦ (x, q.2)) (𝓝 q.1) (𝓝 q) := (Continuous.prodMk_left q.2).tendsto _
    exact ht.frequently (L.frequently_δ q.1 hqb.1)
  · filter_upwards [L.isOpen_smallBox.mem_nhds hq] with t ht htδ
    have htg : t.1 ∈ L.good := ⟨(L.smallBox_subset ht).1, htδ⟩
    rw [Pi.mul_apply, hGe ⟨ht, fun h ↦ htδ (h ())⟩]
    exact hGD t ⟨htg, (L.smallBox_subset ht).2⟩

end LocalModel

end Tesi.Cousin
