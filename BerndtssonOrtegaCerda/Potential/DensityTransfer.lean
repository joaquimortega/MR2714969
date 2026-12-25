/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Potential.Radial

/-!
# M11 — From disc counts to smooth-kernel sums

See `blueprint/M11_DensityTransfer.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Locally finite sums over separated sets -/

section LocallyFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Near any `z₀`, a sum over a separated `Γ` of functions `F w` supported in `ball w R` is the
finite sum over `Γ ∩ ball z₀ (R + 1)`; this holds on all of `ball z₀ 1`. -/
theorem IsSeparated.tsum_eq_sum_of_support_subset_ball {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    {R : ℝ} (F : ℂ → ℂ → E) (hF : ∀ w ∈ Γ, Function.support (F w) ⊆ Metric.ball w R)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) :
    ∑' w : Γ, F w z = ∑ w ∈ (hΓ.finite_inter_ball z₀ (R + 1)).toFinset, F w z := by
  rw [tsum_subtype Γ (fun w ↦ F w z)]
  rw [tsum_eq_sum (s := (hΓ.finite_inter_ball z₀ (R + 1)).toFinset)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      by_contra hne
      have h1 := hF w hwΓ (Function.mem_support.2 hne)
      have h2 : ¬ dist w z₀ < R + 1 := fun h ↦ hw ⟨hwΓ, h⟩
      rw [Metric.mem_ball] at h1 hz
      have := dist_triangle w z z₀
      rw [dist_comm w z] at this
      linarith
    · exact Set.indicator_of_notMem hwΓ _

omit [NormedSpace ℝ E] in
/-- Local finiteness, filter form. -/
theorem IsSeparated.eventually_tsum_eq_sum_of_support_subset_ball {Γ : Set ℂ}
    (hΓ : IsSeparated Γ) {R : ℝ} (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, Function.support (F w) ⊆ Metric.ball w R) (z₀ : ℂ) :
    (fun z ↦ ∑' w : Γ, F w z) =ᶠ[𝓝 z₀]
      fun z ↦ ∑ w ∈ (hΓ.finite_inter_ball z₀ (R + 1)).toFinset, F w z :=
  Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ one_pos)
    fun _ hz ↦ hΓ.tsum_eq_sum_of_support_subset_ball F hF hz

/-- Smoothness at a point of a locally finite sum over a separated set. -/
theorem IsSeparated.contDiffAt_tsum_of_support_subset_ball {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    {R : ℝ} {n : WithTop ℕ∞} (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, Function.support (F w) ⊆ Metric.ball w R) {z₀ : ℂ}
    (hFd : ∀ w ∈ Γ, ContDiffAt ℝ n (F w) z₀) :
    ContDiffAt ℝ n (fun z ↦ ∑' w : Γ, F w z) z₀ := by
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (hΓ.eventually_tsum_eq_sum_of_support_subset_ball F hF z₀)
  refine ContDiffAt.sum fun w hw ↦ hFd w ?_
  rw [Set.Finite.mem_toFinset] at hw
  exact hw.1

/-- Smoothness on an open set of a locally finite sum over a separated set. -/
theorem IsSeparated.contDiffOn_tsum_of_support_subset_ball {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    {R : ℝ} {n : WithTop ℕ∞} {U : Set ℂ} (hU : IsOpen U) (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, Function.support (F w) ⊆ Metric.ball w R)
    (hFd : ∀ w ∈ Γ, ContDiffOn ℝ n (F w) U) :
    ContDiffOn ℝ n (fun z ↦ ∑' w : Γ, F w z) U := fun _ hz₀ ↦
  (hΓ.contDiffAt_tsum_of_support_subset_ball F hF
    fun w hw ↦ (hFd w hw).contDiffAt (hU.mem_nhds hz₀)).contDiffWithinAt

/-- A sum over a separated `Γ` of `C^n` functions `F w` supported in `ball w R` is `C^n`. -/
theorem IsSeparated.contDiff_tsum_of_support_subset_ball {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    {R : ℝ} {n : WithTop ℕ∞} (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, Function.support (F w) ⊆ Metric.ball w R)
    (hFd : ∀ w ∈ Γ, ContDiff ℝ n (F w)) :
    ContDiff ℝ n (fun z ↦ ∑' w : Γ, F w z) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    hΓ.contDiffAt_tsum_of_support_subset_ball F hF fun w hw ↦ (hFd w hw).contDiffAt

end LocallyFinite

/-! ## The kernel sum -/

theorem kernel_sub_eq_zero_of_le_dist {a b : ℝ} (ha : 0 < a) (hab : a < b) {z w : ℂ}
    (h : Real.sqrt b ≤ dist z w) : kernel a b (z - w) = 0 := by
  apply kernel_eq_zero hab
  rw [← dist_eq_norm]
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ ≤ dist z w ^ 2 := by gcongr

theorem support_kernel_sub_subset {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : ℂ) :
    Function.support (fun z ↦ kernel a b (z - w)) ⊆ Metric.ball w (Real.sqrt b) := by
  intro z hz
  rw [Metric.mem_ball]
  by_contra h
  exact hz (kernel_sub_eq_zero_of_le_dist ha hab (not_lt.1 h))

/-- `∑_{w ∈ Γ} ρ(z − w)`; a locally finite sum when `Γ` is separated. -/
def kernelSum (a b : ℝ) (Γ : Set ℂ) (z : ℂ) : ℝ := ∑' w : Γ, kernel a b (z - w)

theorem IsSeparated.kernelSum_eq_sum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    kernelSum a b Γ z =
      ∑ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset, kernel a b (z - w) := by
  unfold kernelSum
  rw [tsum_subtype Γ (fun w ↦ kernel a b (z - w))]
  rw [tsum_eq_sum (s := (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      apply kernel_sub_eq_zero_of_le_dist ha hab
      rw [dist_comm]
      exact not_lt.1 fun h ↦ hw ⟨hwΓ, h⟩
    · exact Set.indicator_of_notMem hwΓ _
theorem IsSeparated.contDiff_kernelSum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (kernelSum a b Γ) := by
  unfold kernelSum
  exact hΓ.contDiff_tsum_of_support_subset_ball (fun w z ↦ kernel a b (z - w))
    (fun w _ ↦ support_kernel_sub_subset ha hab w)
    fun w _ ↦ (contDiff_kernel a b).comp (contDiff_id.sub contDiff_const)
theorem kernelSum_nonneg (Γ : Set ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : ℂ) :
    0 ≤ kernelSum a b Γ z := by
  exact tsum_nonneg fun w ↦ kernel_nonneg ha hab _
theorem IsSeparated.kernelSum_le_ncard {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    kernelSum a b Γ z ≤ (Real.pi * a)⁻¹ * (Γ ∩ Metric.ball z (Real.sqrt b)).ncard := by
  rw [hΓ.kernelSum_eq_sum ha hab z,
    Set.ncard_eq_toFinset_card _ (hΓ.finite_inter_ball z (Real.sqrt b)), mul_comm,
    ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun w _ ↦ kernel_le ha hab _
theorem IsSeparated.ncard_le_kernelSum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    (Real.pi * b)⁻¹ * (Γ ∩ Metric.ball z (Real.sqrt a)).ncard ≤ kernelSum a b Γ z := by
  have hfa := hΓ.finite_inter_ball z (Real.sqrt a)
  have hsub : hfa.toFinset ⊆ (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset :=
    Set.Finite.toFinset_subset_toFinset.2
      (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (Real.sqrt_le_sqrt hab.le)))
  rw [hΓ.kernelSum_eq_sum ha hab z, Set.ncard_eq_toFinset_card _ hfa, mul_comm,
    ← nsmul_eq_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun w _ _ ↦ kernel_nonneg ha hab _)
  refine Finset.card_nsmul_le_sum _ _ _ fun w hw ↦ ?_
  rw [Set.Finite.mem_toFinset] at hw
  have hmem : z - w ∈ Metric.ball (0 : ℂ) (Real.sqrt a) := by
    rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    exact hw.2
  have := indicator_le_kernel ha hab (z - w)
  rwa [Set.indicator_of_mem hmem, Pi.one_apply, mul_one] at this
theorem IsSeparated.exists_kernelSum_bdd {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∃ C : ℝ, ∀ z, kernelSum a b Γ z ≤ C := by
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b)
  refine ⟨(Real.pi * a)⁻¹ * N, fun z ↦ (hΓ.kernelSum_le_ncard ha hab z).trans ?_⟩
  have hpa : 0 ≤ (Real.pi * a)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN z) hpa
theorem thin_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsSeparated Γ)
    (hM : ∀ z, lap φ z ≤ M) (h : IsThin φ Γ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧ ∀ z, Real.pi * kernelSum a b Γ z ≤ lap φ z - δ := by
  obtain ⟨r, hr, δ, hδ, h⟩ := h
  have hcount0 : 0 ≤ ((Γ ∩ Metric.ball (0 : ℂ) r).ncard : ℝ) / r ^ 2 := by positivity
  have hM0 : 0 < M := by linarith [(h 0).2, hM 0]
  set η : ℝ := δ / (2 * (M + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηM : η * M ≤ δ / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hr2 : 0 < r ^ 2 := by positivity
  have ha : 0 < r ^ 2 / (1 + η) := by positivity
  have hab : r ^ 2 / (1 + η) < r ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨r ^ 2 / (1 + η), r ^ 2, δ / 2, ha, hab, by positivity, fun z ↦ ?_⟩
  have hk := hΓ.kernelSum_le_ncard ha hab z
  rw [Real.sqrt_sq hr.le] at hk
  obtain ⟨-, hz⟩ := h z
  set n : ℝ := ((Γ ∩ Metric.ball z r).ncard : ℝ)
  have e : Real.pi * ((Real.pi * (r ^ 2 / (1 + η)))⁻¹ * n) = (1 + η) * (n / r ^ 2) := by
    field_simp
  have h1 : Real.pi * kernelSum (r ^ 2 / (1 + η)) (r ^ 2) Γ z ≤ (1 + η) * (n / r ^ 2) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have h2 : (1 + η) * (n / r ^ 2) ≤ (1 + η) * (lap φ z - δ) :=
    mul_le_mul_of_nonneg_left hz.le (by positivity)
  have h3 : η * (lap φ z - δ) ≤ η * M :=
    mul_le_mul_of_nonneg_left (by linarith [hM z]) hη0.le
  nlinarith
theorem dense_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsSeparated Γ)
    (hM : ∀ z, lap φ z ≤ M) (h0 : ∀ z, 0 ≤ lap φ z) (h : IsDenseFor φ Γ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧ ∀ z, lap φ z + δ ≤ Real.pi * kernelSum a b Γ z := by
  obtain ⟨r, hr, δ, hδ, h⟩ := h
  have hM0 : 0 ≤ M := (h0 0).trans (hM 0)
  set η : ℝ := δ / (2 * M + δ + 1)
  have hη0 : 0 < η := by positivity
  have hηeq : η * (2 * M + δ + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have hr2 : 0 < r ^ 2 := by positivity
  have hab : r ^ 2 < r ^ 2 * (1 + η) := by nlinarith
  refine ⟨r ^ 2, r ^ 2 * (1 + η), δ / 2, hr2, hab, by positivity, fun z ↦ ?_⟩
  have hk := hΓ.ncard_le_kernelSum hr2 hab z
  rw [Real.sqrt_sq hr.le] at hk
  have hz := (h z).resolve_left (hΓ.finite_inter_ball z r).not_infinite
  set n : ℝ := ((Γ ∩ Metric.ball z r).ncard : ℝ)
  have e : Real.pi * ((Real.pi * (r ^ 2 * (1 + η)))⁻¹ * n) = n / r ^ 2 / (1 + η) := by
    field_simp
  have h1 : n / r ^ 2 / (1 + η) ≤ Real.pi * kernelSum (r ^ 2) (r ^ 2 * (1 + η)) Γ z := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have h3 : η * (lap φ z + δ / 2) ≤ η * (M + δ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [hM z]) hη0.le
  have h2 : lap φ z + δ / 2 ≤ n / r ^ 2 / (1 + η) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact h2.trans h1

end BOC
