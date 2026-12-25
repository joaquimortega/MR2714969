/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer

/-!
# M13 — auxiliary lemmas for Theorem 1(a)

See `blueprint/M13_InterpolationPlane.md`.

* Finite sums over separated sets, and `lap` of finite sums.
* The singular part `∑_{w ∈ Γ} wFun a b (z − w)` of the interpolation weight: smoothness off `Γ`,
  Laplacian, sign, and the two-sided bounds (ii) of the paper.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Finite sums over separated sets -/

/-- A sum over a separated `Γ` whose nonzero terms all lie in `ball z R` is the finite sum over
`Γ ∩ ball z R`. -/
theorem IsSeparated.tsum_eq_sum_of_ne_zero {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} (hΓ : IsSeparated Γ) (g : ℂ → E) {z : ℂ} {R : ℝ}
    (hg : ∀ w ∈ Γ, g w ≠ 0 → w ∈ ball z R) :
    ∑' w : Γ, g w = ∑ w ∈ (hΓ.finite_inter_ball z R).toFinset, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := (hΓ.finite_inter_ball z R).toFinset)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      by_contra hne
      exact hw ⟨hwΓ, hg w hwΓ hne⟩
    · exact Set.indicator_of_notMem hwΓ _

/-- `|∑ f| ≤ card · C` when every term satisfies `|f i| ≤ C`. -/
theorem abs_finset_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {C : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ s.card * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i ↦ |f i|) C h
  simpa [nsmul_eq_mul] using this

/-- `lap` of a finite sum of `C²` functions. -/
theorem lap_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℝ) {z : ℂ}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) z) :
    lap (fun x ↦ ∑ i ∈ s, F i x) z = ∑ i ∈ s, lap (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := lap_const_mul 0 (φ := fun _ : ℂ ↦ (0 : ℝ)) (z := z) contDiffAt_const
    simpa using h
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) z := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [lap_add (hF i (Finset.mem_insert_self _ _)) (ContDiffAt.sum fun j hj ↦ hs j hj), ih hs]

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_sub_sq_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le u v
  have h0 := norm_nonneg (u - v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-! ## The singular part of the interpolation weight -/

section Weight

variable {a b : ℝ}

theorem support_wFun_sub_subset (ha : 0 < a) (hab : a < b) (w : ℂ) :
    Function.support (fun z ↦ wFun a b (z - w)) ⊆ Metric.ball w (Real.sqrt b) := by
  intro z hz
  rw [Metric.mem_ball]
  by_contra h
  apply hz
  apply wFun_eq_zero ha hab
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ ≤ ‖z - w‖ ^ 2 := by rw [← dist_eq_norm]; gcongr; exact not_lt.1 h

theorem contDiffAt_wFun_sub (ha : 0 < a) (hab : a < b) {z w : ℂ} (hzw : z ≠ w) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ wFun a b (x - w)) z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (wFun a b) (z - w) :=
    (contDiffOn_wFun ha hab).contDiffAt
      (isOpen_compl_singleton.mem_nhds (by simpa [sub_eq_zero] using hzw))
  exact h1.comp z (contDiffAt_id.sub contDiffAt_const)

theorem IsSeparated.contDiffOn_tsum_wFun {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a)
    (hab : a < b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ ∑' w : Γ, wFun a b (z - w)) Γᶜ := by
  refine hΓ.contDiffOn_tsum_of_support_subset_ball hΓ.isClosed.isOpen_compl
    (fun w z ↦ wFun a b (z - w)) (fun w _ ↦ support_wFun_sub_subset ha hab w) ?_
  intro w hw z hz
  refine (contDiffAt_wFun_sub ha hab ?_).contDiffWithinAt
  rintro rfl
  exact hz hw

theorem IsSeparated.lap_tsum_wFun {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : z ∉ Γ) :
    lap (fun x ↦ ∑' w : Γ, wFun a b (x - w)) z = -(Real.pi * kernelSum a b Γ z) := by
  rw [lap_congr (hΓ.eventually_tsum_eq_sum_of_support_subset_ball (fun w x ↦ wFun a b (x - w))
    (fun w _ ↦ support_wFun_sub_subset ha hab w) z)]
  have hne : ∀ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b + 1)).toFinset, z ≠ w := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rintro rfl
    exact hz hw.1
  rw [lap_finset_sum _ (fun w x ↦ wFun a b (x - w))
    fun w hw ↦ (contDiffAt_wFun_sub ha hab (hne w hw)).of_le (by simp)]
  rw [kernelSum, hΓ.tsum_eq_sum_of_support_subset_ball (fun w x ↦ kernel a b (x - w))
    (fun w _ ↦ support_kernel_sub_subset ha hab w) (mem_ball_self one_pos), Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [lap_comp_sub, lap_wFun ha hab (sub_ne_zero.2 (hne w hw))]
  ring

theorem tsum_wFun_sub_nonpos {Γ : Set ℂ} (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ∉ Γ) :
    ∑' w : Γ, wFun a b (z - w) ≤ 0 := by
  refine tsum_nonpos fun w ↦ wFun_nonpos ha hab ?_
  rw [sub_ne_zero]
  rintro rfl
  exact hz w.2

/-- Property 5 of the blueprint: away from `Γ` the singular part is bounded below. -/
theorem IsSeparated.exists_tsum_wFun_ge {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a)
    (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z, (∀ w ∈ Γ, η ≤ ‖z - w‖) → -C ≤ ∑' w : Γ, wFun a b (z - w) := by
  obtain ⟨CW, hCW⟩ := exists_wFun_ge ha hab hη
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b)
  refine ⟨N * |CW|, fun z hz ↦ ?_⟩
  have hsupp : ∀ w ∈ Γ, wFun a b (z - w) ≠ 0 → w ∈ ball z (Real.sqrt b) := by
    intro w _ hw
    have := support_wFun_sub_subset ha hab w hw
    rwa [mem_ball, dist_comm] at this
  rw [hΓ.tsum_eq_sum_of_ne_zero (fun w ↦ wFun a b (z - w)) hsupp]
  have hb := abs_finset_sum_le_card_mul (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset
    (fun w ↦ wFun a b (z - w)) (C := |CW|) ?_
  · have hc : ((hΓ.finite_inter_ball z (Real.sqrt b)).toFinset.card : ℝ) ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ (hΓ.finite_inter_ball z (Real.sqrt b))]
      exact_mod_cast hN z
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    linarith [neg_abs_le (∑ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset,
      wFun a b (z - w))]
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    have h1 := hCW (z - w) (hz w hw.1)
    have h2 := wFun_nonpos ha hab (z := z - w) (by
      intro h0; have := hz w hw.1; rw [h0, norm_zero] at this; linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

/-- Property 4 of the blueprint (the paper's (ii)): near `w₀ ∈ Γ` the singular part is
`log |z − w₀|²` up to a bounded error. -/
theorem IsSeparated.exists_abs_tsum_wFun_sub_log_le {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    (ha : 0 < a) (hab : a < b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ∃ C₁ : ℝ, ∀ w₀ ∈ Γ, ∀ z ∈ Metric.ball w₀ ε₀, z ≠ w₀ →
      |∑' w : Γ, wFun a b (z - w) - Real.log (‖z - w₀‖ ^ 2)| ≤ C₁ := by
  obtain ⟨CS, hCS⟩ := exists_abs_sFun_le ha hab (ε₀ ^ 2)
  obtain ⟨CW, hCW⟩ := exists_wFun_ge ha hab hε₀
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b + ε₀)
  refine ⟨CS + N * |CW|, fun w₀ hw₀ z hz _ ↦ ?_⟩
  have hsupp : ∀ w ∈ Γ, wFun a b (z - w) ≠ 0 → w ∈ ball z (Real.sqrt b + ε₀) := by
    intro w _ hw
    have := support_wFun_sub_subset ha hab w hw
    rw [mem_ball, dist_comm] at this
    rw [mem_ball]
    linarith
  set s := (hΓ.finite_inter_ball z (Real.sqrt b + ε₀)).toFinset with hs
  rw [hΓ.tsum_eq_sum_of_ne_zero (fun w ↦ wFun a b (z - w)) hsupp]
  have hzw₀ : dist z w₀ < ε₀ := hz
  have hw₀s : w₀ ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    refine ⟨hw₀, ?_⟩
    rw [mem_ball, dist_comm]
    linarith [Real.sqrt_nonneg b]
  rw [← Finset.add_sum_erase s _ hw₀s]
  have hown : wFun a b (z - w₀) = Real.log (‖z - w₀‖ ^ 2) + sFun a b (‖z - w₀‖ ^ 2) := rfl
  have hS : |sFun a b (‖z - w₀‖ ^ 2)| ≤ CS := by
    apply hCS
    refine ⟨by positivity, ?_⟩
    rw [← dist_eq_norm]
    gcongr
  have hrest := abs_finset_sum_le_card_mul (s.erase w₀) (fun w ↦ wFun a b (z - w))
    (C := |CW|) ?_
  · have hc : ((s.erase w₀).card : ℝ) ≤ N := by
      have h1 : (s.erase w₀).card ≤ s.card := Finset.card_erase_le
      have h2 : s.card ≤ N := by
        rw [hs, ← Set.ncard_eq_toFinset_card _ (hΓ.finite_inter_ball z (Real.sqrt b + ε₀))]
        exact hN z
      exact_mod_cast h1.trans h2
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    rw [hown]
    have e : Real.log (‖z - w₀‖ ^ 2) + sFun a b (‖z - w₀‖ ^ 2) +
        ∑ w ∈ s.erase w₀, wFun a b (z - w) - Real.log (‖z - w₀‖ ^ 2) =
        sFun a b (‖z - w₀‖ ^ 2) + ∑ w ∈ s.erase w₀, wFun a b (z - w) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · intro w hw
    rw [Finset.mem_erase] at hw
    obtain ⟨hww₀, hw⟩ := hw
    rw [hs, Set.Finite.mem_toFinset] at hw
    have hd := hsep w hw.1 w₀ hw₀ hww₀
    have hfar : ε₀ ≤ ‖z - w‖ := by
      rw [← dist_eq_norm]
      have := dist_triangle w z w₀
      rw [dist_comm w z] at this
      linarith
    have h1 := hCW (z - w) hfar
    have h2 := wFun_nonpos ha hab (z := z - w) (by
      intro h0; rw [h0, norm_zero] at hfar; linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

end Weight

/-! ## Gluing local interpolants -/

section Glue

/-- The glued interpolant `f = ∑_{w ∈ Γ} χ(z − w) c(w) e^{G_w(z)}`. -/
def glue (Γ : Set ℂ) (χc : ℂ → ℂ) (G : ℂ → ℂ → ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' w : Γ, χc (z - w) * (c w * Complex.exp (G w z))

variable {Γ : Set ℂ} {ε₀ : ℝ} {χc : ℂ → ℂ} {G : ℂ → ℂ → ℂ} {c : ℂ → ℂ}

/-- If `dist z w < r`, the other points of a `2ε₀`-separated `Γ` are at distance `> 2ε₀ − r`. -/
theorem lt_norm_sub_of_sep (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    {w w' : ℂ} (hw : w ∈ Γ) (hw' : w' ∈ Γ) (hne : w' ≠ w) {z : ℂ} {r : ℝ} (hz : dist z w < r) :
    2 * ε₀ - r < ‖z - w'‖ := by
  have hd := hsep w' hw' w hw hne
  rw [← dist_eq_norm]
  have := dist_triangle w' z w
  rw [dist_comm w' z] at this
  linarith

theorem glue_eq_of_mem_ball (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {w : ℂ} (hw : w ∈ Γ) {z : ℂ}
    (hz : z ∈ ball w ε₀) :
    glue Γ χc G c z = χc (z - w) * (c w * Complex.exp (G w z)) := by
  unfold glue
  rw [tsum_eq_single (⟨w, hw⟩ : Γ)]
  intro w' hw'
  have hne : (w' : ℂ) ≠ w := fun h ↦ hw' (Subtype.ext h)
  have := lt_norm_sub_of_sep hsep hw w'.2 hne hz
  rw [hχ0 _ (by linarith), zero_mul]

theorem glue_eventuallyEq_of_mem_ball (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {w : ℂ} (hw : w ∈ Γ) {z : ℂ}
    (hz : z ∈ ball w ε₀) :
    glue Γ χc G c =ᶠ[𝓝 z] fun y ↦ χc (y - w) * (c w * Complex.exp (G w y)) :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
    fun _ hy ↦ glue_eq_of_mem_ball hε₀ hsep hχ0 hw hy

theorem glue_eq_zero_of_far (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {z : ℂ}
    (hz : ∀ w ∈ Γ, 3 * ε₀ / 4 ≤ ‖z - w‖) : glue Γ χc G c z = 0 := by
  unfold glue
  refine (tsum_congr fun w ↦ ?_).trans tsum_zero
  rw [hχ0 _ (hz w w.2), zero_mul]

theorem glue_eventuallyEq_zero (hε₀ : 0 < ε₀) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    {z : ℂ} (hz : ∀ w ∈ Γ, ε₀ ≤ ‖z - w‖) : glue Γ χc G c =ᶠ[𝓝 z] fun _ ↦ 0 := by
  refine Filter.eventually_of_mem (ball_mem_nhds z (by positivity : 0 < ε₀ / 4))
    fun y hy ↦ glue_eq_zero_of_far hχ0 fun w hw ↦ ?_
  have h1 := hz w hw
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
  have h2 := norm_sub_le_norm_sub_add_norm_sub z y w
  linarith

/-- Each glued term is smooth. -/
theorem contDiff_glue_term (hε₀ : 0 < ε₀) (hχs : ContDiff ℝ (⊤ : ℕ∞) χc)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀)) (w : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ χc (y - w) * (c w * Complex.exp (G w y))) := by
  have hd : DifferentiableOn ℂ (fun y ↦ c w * Complex.exp (G w y)) (ball w ε₀) :=
    (differentiableOn_const (c w)).mul (hGd w).cexp
  have hon : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ χc (y - w) * (c w * Complex.exp (G w y)))
      (ball w ε₀) :=
    (hχs.comp (contDiff_id.sub contDiff_const)).contDiffOn.mul
      ((hd.contDiffOn isOpen_ball).restrict_scalars ℝ)
  refine contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball hon ?_
  refine (closure_minimal ?_ isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith : 3 * ε₀ / 4 < ε₀))
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  exact hy (by dsimp only; rw [hχ0 _ (not_le.1 h).le, zero_mul])

theorem support_glue_term_subset (hε₀ : 0 < ε₀) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (w : ℂ) :
    Function.support (fun y ↦ χc (y - w) * (c w * Complex.exp (G w y))) ⊆ ball w ε₀ := by
  intro y hy
  rw [mem_ball, dist_eq_norm]
  by_contra h
  exact hy (by dsimp only; rw [hχ0 _ (by linarith [not_lt.1 h]), zero_mul])

theorem contDiff_glue (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀)) :
    ContDiff ℝ (⊤ : ℕ∞) (glue Γ χc G c) := by
  have hΓ : IsSeparated Γ := ⟨2 * ε₀, by positivity, hsep⟩
  exact hΓ.contDiff_tsum_of_support_subset_ball (R := ε₀)
    (fun w y ↦ χc (y - w) * (c w * Complex.exp (G w y)))
    (fun w _ ↦ support_glue_term_subset hε₀ hχ0 w)
    (fun w _ ↦ contDiff_glue_term hε₀ hχs hχ0 hGd w)

theorem glue_apply_of_mem (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hG0 : ∀ w, G w w = 0) {w : ℂ} (hw : w ∈ Γ) : glue Γ χc G c w = c w := by
  rw [glue_eq_of_mem_ball hε₀ hsep hχ0 hw (mem_ball_self hε₀), sub_self,
    hχ1 0 (by rw [norm_zero]; positivity), hG0, Complex.exp_zero, mul_one, one_mul]

/-- Near `w ∈ Γ`, the glued function is the local interpolant `c(w) e^{G_w}`. -/
theorem glue_eventuallyEq_local (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ ball w (ε₀ / 2)) :
    glue Γ χc G c =ᶠ[𝓝 z] fun y ↦ c w * Complex.exp (G w y) := by
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ ?_
  have hy' : y ∈ ball w ε₀ := ball_subset_ball (by linarith) hy
  rw [glue_eq_of_mem_ball hε₀ hsep hχ0 hw hy', hχ1 _ (by rwa [← dist_eq_norm]), one_mul]

theorem differentiableOn_glue (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀)) {w : ℂ} (hw : w ∈ Γ) :
    DifferentiableOn ℂ (glue Γ χc G c) (ball w (ε₀ / 2)) := by
  intro z hz
  have hz' : z ∈ ball w ε₀ := ball_subset_ball (by linarith) hz
  have hd : DifferentiableAt ℂ (fun y ↦ c w * Complex.exp (G w y)) z :=
    (differentiableAt_const (c w)).mul
      ((hGd w).differentiableAt (isOpen_ball.mem_nhds hz')).cexp
  exact (hd.congr_of_eventuallyEq (glue_eventuallyEq_local hε₀ hsep hχ1 hχ0 hw hz))
    |>.differentiableWithinAt

/-- `∂̄f` is supported in the annuli `ε₀/2 ≤ |z − w| < ε₀`. -/
theorem dbar_glue_ne_zero (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀)) {z : ℂ}
    (hz : dbar (glue Γ χc G c) z ≠ 0) :
    ∃ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < ε₀ := by
  by_cases h : ∃ w ∈ Γ, ‖z - w‖ < ε₀
  · obtain ⟨w, hw, hzw⟩ := h
    refine ⟨w, hw, ?_, hzw⟩
    by_contra h2
    have hzb : z ∈ ball w (ε₀ / 2) := by rw [mem_ball, dist_eq_norm]; exact not_le.1 h2
    apply hz
    apply dbar_eq_zero_of_differentiableAt
    exact (differentiableOn_glue hε₀ hsep hχ1 hχ0 hGd hw).differentiableAt
      (isOpen_ball.mem_nhds hzb)
  · push Not at h
    exfalso
    apply hz
    rw [dbar_congr (glue_eventuallyEq_zero hε₀ hχ0 h)]
    exact dbar_eq_zero_of_differentiableAt (differentiableAt_const _)

/-- The basic pointwise estimate `|c e^{g}|² e^{-φ(z)} ≤ e^K |c|² e^{-φ(w)}` when
`|φ(z) − φ(w) − 2 Re g| ≤ K`. -/
theorem norm_mul_exp_sq_mul_exp_le {φ : ℂ → ℝ} {K : ℝ} {cw g z w : ℂ}
    (h : |φ z - φ w - 2 * g.re| ≤ K) :
    ‖cw * Complex.exp g‖ ^ 2 * Real.exp (-φ z) ≤
      Real.exp K * (‖cw‖ ^ 2 * Real.exp (-φ w)) := by
  have hexp : Real.exp g.re ^ 2 * Real.exp (-φ z) ≤ Real.exp K * Real.exp (-φ w) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  rw [norm_mul, Complex.norm_exp, mul_pow]
  calc ‖cw‖ ^ 2 * Real.exp g.re ^ 2 * Real.exp (-φ z)
      = ‖cw‖ ^ 2 * (Real.exp g.re ^ 2 * Real.exp (-φ z)) := by ring
    _ ≤ ‖cw‖ ^ 2 * (Real.exp K * Real.exp (-φ w)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp K * (‖cw‖ ^ 2 * Real.exp (-φ w)) := by ring

theorem glue_bound (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) (hχb : ∀ z, ‖χc z‖ ≤ 1) {φ : ℂ → ℝ} {K : ℝ}
    (hGb : ∀ w, ∀ z ∈ ball w ε₀, |φ z - φ w - 2 * (G w z).re| ≤ K)
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ ball w ε₀) :
    ‖glue Γ χc G c z‖ ^ 2 * Real.exp (-φ z) ≤
      Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) := by
  rw [glue_eq_of_mem_ball hε₀ hsep hχ0 hw hz, norm_mul, mul_pow]
  have h1 : ‖χc (z - w)‖ ^ 2 ≤ 1 := by
    have := hχb (z - w)
    have h0 := norm_nonneg (χc (z - w))
    nlinarith
  have h2 := norm_mul_exp_sq_mul_exp_le (cw := c w) (hGb w z hz)
  calc ‖χc (z - w)‖ ^ 2 * ‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)
      = ‖χc (z - w)‖ ^ 2 * (‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)) := by ring
    _ ≤ 1 * (‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := by rw [one_mul]; exact h2

theorem dbar_glue_eq (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀))
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ ball w ε₀) :
    dbar (glue Γ χc G c) z = dbar χc (z - w) * (c w * Complex.exp (G w z)) := by
  rw [dbar_congr (glue_eventuallyEq_of_mem_ball hε₀ hsep hχ0 hw hz)]
  have hd : DifferentiableAt ℂ (fun y ↦ c w * Complex.exp (G w y)) z :=
    (differentiableAt_const (c w)).mul
      ((hGd w).differentiableAt (isOpen_ball.mem_nhds hz)).cexp
  have hχd : DifferentiableAt ℝ (fun y ↦ χc (y - w)) z :=
    ((hχs.comp (contDiff_id.sub contDiff_const)).differentiable (by simp)) z
  rw [dbar_mul hχd (hd.restrictScalars ℝ), dbar_comp_sub, dbar_eq_zero_of_differentiableAt hd,
    mul_zero, add_zero]

theorem dbar_glue_bound (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {Cχ : ℝ}
    (hCχ : ∀ z, ‖dbar χc z‖ ≤ Cχ) {φ : ℂ → ℝ} {K : ℝ}
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀))
    (hGb : ∀ w, ∀ z ∈ ball w ε₀, |φ z - φ w - 2 * (G w z).re| ≤ K)
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ ball w ε₀) :
    ‖dbar (glue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z) ≤
      Cχ ^ 2 * Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) := by
  rw [dbar_glue_eq hε₀ hsep hχs hχ0 hGd hw hz, norm_mul, mul_pow]
  have h1 : ‖dbar χc (z - w)‖ ^ 2 ≤ Cχ ^ 2 := by
    have := hCχ (z - w)
    have h0 := norm_nonneg (dbar χc (z - w))
    nlinarith
  have h2 := norm_mul_exp_sq_mul_exp_le (cw := c w) (hGb w z hz)
  calc ‖dbar χc (z - w)‖ ^ 2 * ‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)
      = ‖dbar χc (z - w)‖ ^ 2 * (‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)) := by
        ring
    _ ≤ Cχ ^ 2 * (Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

end Glue

/-- Integrating a function bounded on each ball `ball w r` (`w ∈ Γ`) by `D A(w)` and
nonpositive off these balls. -/
theorem lintegral_le_of_forall_ball {Γ : Set ℂ} (hΓc : Γ.Countable) {r D : ℝ} (hr : 0 ≤ r)
    (hD : 0 ≤ D) (F A : ℂ → ℝ) (h0 : ∀ z, (∀ w ∈ Γ, z ∉ ball w r) → F z ≤ 0)
    (h1 : ∀ w ∈ Γ, ∀ z ∈ ball w r, F z ≤ D * A w) :
    ∫⁻ z, ENNReal.ofReal (F z) ≤
      ENNReal.ofReal (D * (Real.pi * r ^ 2)) * ∑' w : Γ, ENNReal.ofReal (A w) := by
  have := hΓc.to_subtype
  calc ∫⁻ z, ENNReal.ofReal (F z)
      ≤ ∫⁻ z, ∑' w : Γ, (ball (w : ℂ) r).indicator (fun _ ↦ ENNReal.ofReal (D * A w)) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : ∃ w ∈ Γ, z ∈ ball w r
        · obtain ⟨w, hw, hzw⟩ := hz
          refine le_trans ?_ (le_tsum _ (⟨w, hw⟩ : Γ))
          rw [indicator_of_mem hzw]
          exact ENNReal.ofReal_le_ofReal (h1 w hw z hzw)
        · push Not at hz
          rw [ENNReal.ofReal_of_nonpos (h0 z hz)]
          exact zero_le
    _ = ∑' w : Γ, ∫⁻ z, (ball (w : ℂ) r).indicator (fun _ ↦ ENNReal.ofReal (D * A w)) z := by
        rw [lintegral_tsum fun w ↦ (measurable_const.indicator measurableSet_ball).aemeasurable]
    _ = ∑' w : Γ, ENNReal.ofReal (D * (Real.pi * r ^ 2)) * ENNReal.ofReal (A w) := by
        refine tsum_congr fun w ↦ ?_
        rw [lintegral_indicator_const measurableSet_ball, volume_ball_complex _ hr,
          ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hD]
        ring
    _ = _ := ENNReal.tsum_mul_left

/-- The cut-off: `χ = 1` on `ball 0 (ε₀/2)`, `χ = 0` off `ball 0 (3ε₀/4)`, `|χ| ≤ 1`, and
`∂̄χ` bounded. -/
theorem exists_cutoff {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ χc : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) χc ∧ (∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) ∧
      (∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) ∧ (∀ z, ‖χc z‖ ≤ 1) ∧
      ∃ Cχ : ℝ, ∀ z, ‖dbar χc z‖ ≤ Cχ := by
  let χ : ContDiffBump (0 : ℂ) := ⟨ε₀ / 2, 3 * ε₀ / 4, by positivity, by linarith⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) (cplx χ) := contDiff_cplx χ.contDiff
  refine ⟨cplx χ, hs, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have : χ z = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; exact hz.le)
    simp [cplx, this]
  · intro z hz
    have : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
    simp [cplx, this]
  · intro z
    simp only [cplx, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  · exact (hasCompactSupport_dbar (hasCompactSupport_cplx χ.hasCompactSupport))
      |>.exists_bound_of_continuous (continuous_dbar (hs.of_le (by simp)))

/-! ## Solving `∂̄`, removability, and the entire interpolant -/

section Assemble

variable {Γ : Set ℂ} {ε₀ : ℝ}

/-- The input of Hörmander's theorem is finite: on the support of `∂̄f` the weight `ψ` is
comparable to `φ`. -/
theorem lintegral_dbar_div_le (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    {φ ψ : ℂ → ℝ} {C₂ δ : ℝ} (hδ : 0 < δ)
    (hC₂ : ∀ z, (∀ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖) → φ z - C₂ ≤ ψ z) {g : ℂ → ℂ}
    (hg : ∀ z, g z ≠ 0 → ∃ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < ε₀) :
    ∫⁻ z in Γᶜ, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / δ) ≤
      ENNReal.ofReal (Real.exp C₂ / δ) * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-φ z)) := by
  calc ∫⁻ z in Γᶜ, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / δ)
      ≤ ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / δ) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp C₂ / δ) *
          ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-φ z)) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases h0 : g z = 0
        · simp [h0]
        · obtain ⟨w, hw, h1, h2⟩ := hg z h0
          have hall : ∀ v ∈ Γ, ε₀ / 2 ≤ ‖z - v‖ := by
            intro v hv
            by_cases hvw : v = w
            · rw [hvw]; exact h1
            · have := lt_norm_sub_of_sep hsep hw hv hvw (z := z) (r := ε₀)
                (by rwa [dist_eq_norm])
              linarith
          have hle := hC₂ z hall
          have hexp : Real.exp (-ψ z) ≤ Real.exp C₂ * Real.exp (-φ z) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
          calc ‖g z‖ ^ 2 * Real.exp (-ψ z) / δ
              ≤ ‖g z‖ ^ 2 * (Real.exp C₂ * Real.exp (-φ z)) / δ := by gcongr
            _ = Real.exp C₂ / δ * (‖g z‖ ^ 2 * Real.exp (-φ z)) := by ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- From `|ψ − φ − log d| ≤ C₁` and `φ ≤ Φ`: `1/d ≤ e^{Φ + C₁} e^{-ψ}`. -/
theorem one_div_le_exp_mul_exp_neg {ψ φ d C₁ Φ : ℝ} (hd : 0 < d)
    (h : |ψ - φ - Real.log d| ≤ C₁) (hΦ : φ ≤ Φ) :
    1 / d ≤ Real.exp (Φ + C₁) * Real.exp (-ψ) := by
  have h1 : ψ - φ - C₁ ≤ Real.log d := by linarith [(abs_le.1 h).2]
  have h2 : Real.exp (ψ - φ - C₁) ≤ d := by
    calc Real.exp (ψ - φ - C₁) ≤ Real.exp (Real.log d) := Real.exp_le_exp.2 h1
      _ = d := Real.exp_log hd
  calc 1 / d ≤ 1 / Real.exp (ψ - φ - C₁) := one_div_le_one_div_of_le (Real.exp_pos _) h2
    _ = Real.exp (φ + C₁ - ψ) := by rw [one_div, ← Real.exp_neg]; ring_nf
    _ ≤ Real.exp (Φ + C₁ - ψ) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (Φ + C₁) * Real.exp (-ψ) := by rw [← Real.exp_add]; ring_nf

theorem ball_diff_singleton_subset_compl (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) {w : ℂ} (hw : w ∈ Γ) :
    ball w (ε₀ / 2) \ {w} ⊆ Γᶜ := by
  rintro z ⟨hz, hzw⟩ hzΓ
  have := hsep z hzΓ w hw hzw
  rw [mem_ball] at hz
  linarith

/-- Step 5: at each `w ∈ Γ`, `f − H` extends holomorphically across `w` with value `0`. -/
theorem exists_removable_at (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) {ψ φ : ℂ → ℝ} (hφc : Continuous φ)
    {C₁ : ℝ}
    (hψ4 : ∀ w ∈ Γ, ∀ z ∈ ball w ε₀, z ≠ w → |ψ z - φ z - Real.log (‖z - w‖ ^ 2)| ≤ C₁)
    {f U H : ℂ → ℂ} (hf : ∀ w ∈ Γ, DifferentiableOn ℂ f (ball w (ε₀ / 2)))
    (hH : DifferentiableOn ℂ H Γᶜ) (hae : ∀ᵐ z ∂(volume.restrict Γᶜ), f z - U z = H z)
    (hU : ∫⁻ z in Γᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) < ∞) {w : ℂ} (hw : w ∈ Γ) :
    ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (ball w (ε₀ / 2)) ∧ V w = 0 ∧
      ∀ z ∈ ball w (ε₀ / 2) \ {w}, V z = f z - H z := by
  have hsub := ball_diff_singleton_subset_compl hε₀ hsep hw
  obtain ⟨Φ, hΦ⟩ := (isCompact_closedBall w ε₀).exists_bound_of_continuousOn hφc.continuousOn
  set B := Real.exp (Φ + C₁)
  refine removable_of_lintegral_div_normSq (half_pos hε₀)
    (((hf w hw).mono sdiff_subset).sub (hH.mono hsub)) ?_
  have hs_meas : MeasurableSet (ball w (ε₀ / 2) \ {w}) :=
    measurableSet_ball.diff (measurableSet_singleton w)
  have hae' : ∀ᵐ z ∂(volume.restrict (ball w (ε₀ / 2) \ {w})),
      z ∈ ball w (ε₀ / 2) \ {w} ∧ f z - U z = H z :=
    (ae_restrict_mem hs_meas).and (ae_restrict_of_ae_restrict_of_subset hsub hae)
  calc ∫⁻ z in ball w (ε₀ / 2), ENNReal.ofReal (‖f z - H z‖ ^ 2 / ‖z - w‖ ^ 2)
      = ∫⁻ z in ball w (ε₀ / 2) \ {w}, ENNReal.ofReal (‖f z - H z‖ ^ 2 / ‖z - w‖ ^ 2) :=
        setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton w)).symm
    _ ≤ ∫⁻ z in ball w (ε₀ / 2) \ {w},
          ENNReal.ofReal B * ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
        refine lintegral_mono_ae (hae'.mono fun z hz ↦ ?_)
        obtain ⟨hz, hzU⟩ := hz
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        have hfH : f z - H z = U z := by rw [← hzU]; ring
        rw [hfH]
        have hzw : z ≠ w := hz.2
        have hz1 : z ∈ ball w ε₀ := ball_subset_ball (by linarith) hz.1
        have hd : 0 < ‖z - w‖ ^ 2 := by
          have : z - w ≠ 0 := sub_ne_zero.2 hzw
          positivity
        have hΦz : φ z ≤ Φ := by
          have := hΦ z (ball_subset_closedBall hz1)
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans this
        have key := one_div_le_exp_mul_exp_neg hd (hψ4 w hw z hz1 hzw) hΦz
        calc ‖U z‖ ^ 2 / ‖z - w‖ ^ 2 = ‖U z‖ ^ 2 * (1 / ‖z - w‖ ^ 2) := by ring
          _ ≤ ‖U z‖ ^ 2 * (B * Real.exp (-ψ z)) := mul_le_mul_of_nonneg_left key (by positivity)
          _ = B * (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by ring
    _ = ENNReal.ofReal B *
          ∫⁻ z in ball w (ε₀ / 2) \ {w}, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * ∫⁻ z in Γᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
        gcongr
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU

/-- Step 6: the function equal to `c` on `Γ` and to `H` off `Γ` is entire. -/
theorem exists_entire_of_removable (hΓc : IsClosed Γ) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) {ψ φ : ℂ → ℝ} (hφc : Continuous φ)
    {C₁ : ℝ}
    (hψ4 : ∀ w ∈ Γ, ∀ z ∈ ball w ε₀, z ≠ w → |ψ z - φ z - Real.log (‖z - w‖ ^ 2)| ≤ C₁)
    {f U H : ℂ → ℂ} (hf : ∀ w ∈ Γ, DifferentiableOn ℂ f (ball w (ε₀ / 2)))
    (hH : DifferentiableOn ℂ H Γᶜ) (hae : ∀ᵐ z ∂(volume.restrict Γᶜ), f z - U z = H z)
    (hU : ∫⁻ z in Γᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) < ∞) (c : ℂ → ℂ)
    (hfc : ∀ w ∈ Γ, f w = c w) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ w ∈ Γ, h w = c w) ∧ ∀ z ∉ Γ, h z = H z := by
  classical
  refine ⟨fun z ↦ if z ∈ Γ then c z else H z, ?_, fun w hw ↦ ite_eq_left hw,
    fun z hz ↦ ite_eq_right hz⟩
  intro z
  by_cases hz : z ∈ Γ
  · obtain ⟨V, hVd, hV0, hVeq⟩ :=
      exists_removable_at hε₀ hsep hφc hψ4 hf hH hae hU hz
    have hball : ball z (ε₀ / 2) ∈ 𝓝 z := ball_mem_nhds z (half_pos hε₀)
    have hd : DifferentiableAt ℂ (fun y ↦ f y - V y) z :=
      ((hf z hz).differentiableAt hball).sub (hVd.differentiableAt hball)
    refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem hball fun y hy ↦ ?_)
    dsimp only
    by_cases hyz : y = z
    · rw [hyz, ite_eq_left hz, hV0, sub_zero, hfc z hz]
    · have hyΓ : y ∉ Γ := ball_diff_singleton_subset_compl hε₀ hsep hz ⟨hy, hyz⟩
      rw [ite_eq_right hyΓ, hVeq y ⟨hy, hyz⟩]
      ring
  · have hopen : IsOpen Γᶜ := hΓc.isOpen_compl
    refine ((hH z hz).differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hopen.mem_nhds hz) fun y hy ↦ ite_eq_right hy

/-- Step 7: the norm of `h = f − U` (a.e.). -/
theorem fockNormSq_le_of_ae_eq (hΓ0 : volume Γ = 0) {φ ψ : ℂ → ℝ} (hφc : Continuous φ)
    (hψφ : ∀ z ∉ Γ, ψ z ≤ φ z) {f U H h : ℂ → ℂ} (hfc : Continuous f)
    (hae : ∀ᵐ z ∂(volume.restrict Γᶜ), f z - U z = H z) (hhH : ∀ z ∉ Γ, h z = H z) :
    fockNormSq φ h ≤
      2 * fockNormSq φ f + 2 * ∫⁻ z in Γᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
  have hcompl : ∀ᵐ z ∂volume, z ∈ Γᶜ := compl_mem_ae_iff.2 hΓ0
  have hrestr : volume.restrict Γᶜ = volume := Measure.restrict_eq_self_of_ae_mem hcompl
  rw [hrestr] at hae ⊢
  have hae2 : ∀ᵐ z ∂volume, z ∉ Γ ∧ h z = f z - U z :=
    (hae.and hcompl).mono fun z hz ↦ ⟨hz.2, by rw [hhH z hz.2, hz.1]⟩
  have hmeas : Measurable fun z ↦ 2 * ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z)) :=
    (ENNReal.continuous_ofReal.comp ((hfc.norm.pow 2).mul hφc.neg.rexp)).measurable.const_mul 2
  unfold fockNormSq
  calc ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
      ≤ ∫⁻ z, (2 * ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z)) +
          2 * ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z))) := by
        refine lintegral_mono_ae (hae2.mono fun z hz ↦ ?_)
        obtain ⟨hzΓ, hzh⟩ := hz
        rw [hzh]
        have hexp : Real.exp (-φ z) ≤ Real.exp (-ψ z) :=
          Real.exp_le_exp.2 (by linarith [hψφ z hzΓ])
        have hle : ‖f z - U z‖ ^ 2 * Real.exp (-φ z) ≤
            2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) + 2 * (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
          have h1 := norm_sub_sq_le (f z) (U z)
          have h2 : ‖U z‖ ^ 2 * Real.exp (-φ z) ≤ ‖U z‖ ^ 2 * Real.exp (-ψ z) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          nlinarith [Real.exp_pos (-φ z)]
        calc ENNReal.ofReal (‖f z - U z‖ ^ 2 * Real.exp (-φ z))
            ≤ ENNReal.ofReal (2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) +
                2 * (‖U z‖ ^ 2 * Real.exp (-ψ z))) := ENNReal.ofReal_le_ofReal hle
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
              simp
    _ = _ := by
        rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

end Assemble

end BOC
