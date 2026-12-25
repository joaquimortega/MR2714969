/-
From PaperLib (https://github.com/google-deepmind/formal-papers, commit da9b15a), by The Formal
Papers Authors, Apache 2.0 license. Modified in this repository: see VENDORED.md.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.Basic
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor

import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Cartan--Thullen Theorem and Plane Domains

This module establishes the Cartan--Thullen boundary-distance and simultaneous polydisc
Taylor-convergence criteria for holomorphic convexity in complex normed spaces and $\mathbb{C}^n$,
and proves that every open subset of $\mathbb{C}$ or $\mathbb{C}^1$ is holomorphically convex.

## Main declarations

* `Complex.isHolomorphicallyConvex_iff_closure_holomorphicHull_subset`,
  `Complex.isHolomorphicallyConvex_iff_exists_pos_le_infDist`: closure and boundary-distance
  characterizations of holomorphic convexity in proper complex normed spaces.
* `Complex.isHolomorphicallyConvex_of_isOpen_complex`,
  `Complex.isHolomorphicallyConvex_of_isOpen_fin_one`: every open subset of $\mathbb{C}$ or
  $\mathbb{C}^1$ is holomorphically convex.
* `Complex.exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull`,
  `Complex.bddAbove_prod_pow_mul_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.summable_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.differentiableOn_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.eventuallyEq_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.cartan_thullen_simultaneous_taylor`: Cartan--Thullen simultaneous Cauchy--Taylor bounds
  and polydisc convergence across $\widehat{K}_{\mathcal{O}(\Omega)}$.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Plane Domains and Cartan--Thullen Criteria -/

section CartanThullen

/-- In a proper complex normed space `V` (in particular `ℂ` or `Fin n → ℂ`), an open set `Ω ⊆ V`
is holomorphically convex if and only if `closure (holomorphicHull Ω K) ⊆ Ω` for every compact
subset `K ⊆ Ω`. -/
theorem isHolomorphicallyConvex_iff_closure_holomorphicHull_subset
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    {Ω : Set V} (hΩ : IsOpen Ω) :
    IsHolomorphicallyConvex Ω ↔
      ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → closure (holomorphicHull Ω K) ⊆ Ω := by
  constructor
  · intro hconv K hKΩ hKc
    rw [(isHolomorphicallyConvex_iff.mp hconv hKΩ hKc).isClosed.closure_eq]
    exact holomorphicHull_subset Ω K
  · intro hcl
    refine isHolomorphicallyConvex_iff.mpr fun K hKΩ hKc ↦ ?_
    exact Metric.isCompact_of_isClosed_isBounded
      (isClosed_holomorphicHull_of_closure_subset hΩ (hcl hKΩ hKc))
      (isBounded_holomorphicHull Ω hKc.isBounded)

/-- Boundary-distance characterization of holomorphic convexity in a proper complex normed space
`V` (in particular `Fin n → ℂ` with the `ℓ^∞` distance `Metric.infDist z Ωᶜ`): a proper open subset
`Ω ≠ univ` is holomorphically convex if and only if for every nonempty compact subset `K ⊆ Ω` there
exists `δ > 0` such that `δ ≤ Metric.infDist z Ωᶜ` for all `z ∈ holomorphicHull Ω K`. -/
theorem isHolomorphicallyConvex_iff_exists_pos_le_infDist
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    {Ω : Set V} (hΩ : IsOpen Ω) (hne : Ω ≠ univ) :
    IsHolomorphicallyConvex Ω ↔
      ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → K.Nonempty →
        ∃ δ > 0, ∀ z ∈ holomorphicHull Ω K, δ ≤ infDist z Ωᶜ := by
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hne
  constructor
  · intro hconv K hKΩ hKc hKne
    obtain ⟨z₀, hz₀, hz₀_min⟩ := (isHolomorphicallyConvex_iff.mp hconv hKΩ hKc).exists_isMinOn
      (hKne.mono (subset_holomorphicHull hKΩ)) (continuous_infDist_pt Ωᶜ).continuousOn
    have hpos : 0 < infDist z₀ Ωᶜ :=
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp fun hz₀c ↦
        hz₀c (holomorphicHull_subset Ω K hz₀)
    exact ⟨infDist z₀ Ωᶜ, hpos, fun z hz ↦ hz₀_min hz⟩
  · intro hdist
    rw [isHolomorphicallyConvex_iff_closure_holomorphicHull_subset hΩ]
    intro K hKΩ hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [holomorphicHull_empty, closure_empty]
      exact empty_subset Ω
    · obtain ⟨δ, hδ_pos, hδ⟩ := hdist hKΩ hKc hKne
      intro z hz
      have hne_cl : (𝓝[holomorphicHull Ω K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
      have hle : δ ≤ infDist z Ωᶜ :=
        ge_of_tendsto ((continuous_infDist_pt Ωᶜ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall hδ)
      by_contra hzΩ
      linarith [infDist_zero_of_mem (mem_compl hzΩ)]

/-- **Every open subset of `ℂ` is holomorphically convex**, proved by testing rational poles
`z ↦ (z - p)⁻¹` for boundary/complement points `p ∈ ℂ \ Ω`. -/
theorem isHolomorphicallyConvex_of_isOpen_complex {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsHolomorphicallyConvex Ω := by
  rw [isHolomorphicallyConvex_iff_closure_holomorphicHull_subset hΩ]
  intro K hKΩ hKc
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [holomorphicHull_empty, closure_empty]
    exact empty_subset Ω
  · intro p hp
    by_contra hpΩ
    obtain ⟨w₀, hw₀K, hw₀_min⟩ :=
      hKc.exists_isMinOn hKne (continuous_id.sub continuous_const).norm.continuousOn
    set δ : ℝ := ‖w₀ - p‖
    have hδ_pos : 0 < δ := norm_sub_pos_iff.mpr fun heq ↦ hpΩ (heq ▸ hKΩ hw₀K)
    let f : ℂ → ℂ := fun z ↦ (z - p)⁻¹
    have hf : DifferentiableOn ℂ f Ω :=
      DifferentiableOn.fun_inv (differentiable_id.sub_const p).differentiableOn
        fun z hz hsub ↦ hpΩ (sub_eq_zero.mp hsub ▸ hz)
    have hbK : ∀ w ∈ K, ‖f w‖ ≤ δ⁻¹ := fun w hw ↦ by
      dsimp [f]; rw [norm_inv]; exact inv_anti₀ hδ_pos (hw₀_min hw)
    have hsep : ∀ z ∈ holomorphicHull Ω K, δ ≤ ‖z - p‖ := fun z hz ↦ by
      have hfz : ‖(z - p)⁻¹‖ ≤ δ⁻¹ := (mem_holomorphicHull_iff.mp hz).2 f hf δ⁻¹ hbK
      rw [norm_inv] at hfz
      have hzp_pos : 0 < ‖z - p‖ :=
        norm_sub_pos_iff.mpr fun heq ↦ hpΩ (heq ▸ holomorphicHull_subset Ω K hz)
      exact (inv_le_inv₀ hzp_pos hδ_pos).mp hfz
    obtain ⟨z, hzH, hzp_lt⟩ := Metric.mem_closure_iff.mp hp δ hδ_pos
    rw [dist_comm, dist_eq_norm] at hzp_lt
    exact (hsep z hzH).not_gt hzp_lt

/-- **Every open subset of `Fin 1 → ℂ` (`ℂ¹`) is holomorphically convex.** -/
theorem isHolomorphicallyConvex_of_isOpen_fin_one {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) :
    IsHolomorphicallyConvex Ω := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  rw [← isHolomorphicallyConvex_image_continuousLinearEquiv e]
  exact isHolomorphicallyConvex_of_isOpen_complex (e.toHomeomorph.isOpenMap Ω hΩ)

/-- **Cartan--Thullen simultaneous Cauchy--Taylor coefficient bound.** If `Ω ⊆ Fin n → ℂ` is open,
`K ⊆ Ω` is compact, `R : Fin n → ℝ` has `0 < R j` and `∏ j, closedBall (w j) (R j) ⊆ Ω` for every
`w ∈ K`, `z ∈ holomorphicHull Ω K`, and `f : (Fin n → ℂ) → ℂ` is complex differentiable on `Ω`,
then there exists `M ≥ 0` such that `(∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖ ≤ M` for
every multi-index `α : Fin n → ℕ`. -/
theorem exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    ∃ M ≥ 0, ∀ α : Fin n → ℕ, (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖ ≤ M := by
  let D₀ : Set (Fin n → ℂ) := univ.pi fun j ↦ closedBall (0 : ℂ) (R j)
  have hD₀_cpct : IsCompact D₀ := isCompact_univ_pi fun j ↦ isCompact_closedBall 0 (R j)
  let L : Set (Fin n → ℂ) := (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ p.1 + p.2) '' (K ×ˢ D₀)
  have hL_cpct : IsCompact L := (hKc.prod hD₀_cpct).image (continuous_fst.add continuous_snd)
  have hL_sub : L ⊆ Ω := by
    rintro _ ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
    refine hΔ w hw fun j _ ↦ ?_
    change w j + y j ∈ closedBall (w j) (R j)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa only [mem_closedBall, dist_zero_right] using hy j trivial
  obtain ⟨M₀, hM₀⟩ := hL_cpct.exists_bound_of_continuousOn (hf.continuousOn.mono hL_sub)
  let M : ℝ := max M₀ 0
  refine ⟨M, le_max_right M₀ 0, fun α ↦ ?_⟩
  have hdiff_c : DifferentiableOn ℂ (fun ζ ↦ holomorphicTaylorCoeff f ζ α) Ω :=
    differentiableOn_holomorphicTaylorCoeff hΩ hf α
  have hbK : ∀ w ∈ K, ‖holomorphicTaylorCoeff f w α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j := fun w hw ↦ by
    refine norm_holomorphicTaylorCoeff_le hΩ hf hR (hΔ w hw) (fun ζ hζ ↦ ?_) α
    refine (hM₀ ζ ⟨(w, ζ - w), ⟨hw, fun j _ ↦ ?_⟩, add_sub_cancel w ζ⟩).trans (le_max_left M₀ 0)
    change ζ j - w j ∈ closedBall (0 : ℂ) (R j)
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact sphere_subset_closedBall (hζ j trivial)
  have hcz : ‖holomorphicTaylorCoeff f z α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j :=
    (mem_holomorphicHull_iff.mp hz).2 _ hdiff_c _ hbK
  calc
    (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖
        ≤ (∏ j, R j ^ α j) * (M * ∏ j, (R j)⁻¹ ^ α j) :=
          mul_le_mul_of_nonneg_left hcz (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _)
    _ = M * ∏ j, (R j * (R j)⁻¹) ^ α j := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [mul_pow]
    _ = M := by
          rw [Finset.prod_eq_one fun j _ ↦ by rw [mul_inv_cancel₀ (hR j).ne', one_pow], mul_one]

/-- `BddAbove` form of the Cartan--Thullen simultaneous Cauchy--Taylor coefficient bound
$\sup_{\alpha \in \mathbb{N}^n} R^\alpha |c_\alpha(f, z)| < \infty$. -/
theorem bddAbove_prod_pow_mul_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    BddAbove (range fun α : Fin n → ℕ ↦ (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖) := by
  obtain ⟨M, _, hM⟩ :=
    exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf
  exact ⟨M, forall_mem_range.mpr hM⟩

private lemma exists_smul_bound_holomorphicTaylorCoeff
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    ∃ M : ℝ, ∀ α : Fin n → ℕ,
      ‖(∏ j, (R j : ℂ) ^ α j) • holomorphicTaylorCoeff f z α‖ ≤ M := by
  obtain ⟨M, _, hM⟩ :=
    exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf
  refine ⟨M, fun α ↦ ?_⟩
  simpa only [norm_smul, norm_prod, norm_pow, norm_real, Real.norm_of_nonneg (hR _).le] using hM α

/-- **Cartan--Thullen simultaneous absolute Taylor summability** throughout the open polydisc
`∏ j, ball (z j) (R j)` around any point `z ∈ holomorphicHull Ω K`. -/
theorem summable_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {u : Fin n → ℂ} (hu : u ∈ univ.pi fun j ↦ ball (z j) (R j)) :
    Summable fun α : Fin n → ℕ ↦ ‖(∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α‖ := by
  obtain ⟨M, hsmul_le⟩ := exists_smul_bound_holomorphicTaylorCoeff hΩ hKc hR hΔ hz hf
  refine summable_norm_monomial_of_norm_smul_le hsmul_le fun j ↦ ?_
  rw [norm_real, Real.norm_of_nonneg (hR j).le]
  simpa only [mem_ball, dist_eq_norm] using hu j trivial

/-- **Cartan--Thullen simultaneous Taylor analyticity** on `∏ j, ball (z j) (R j)` around any
`z ∈ holomorphicHull Ω K`. -/
theorem analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    AnalyticOnNhd ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) := by
  obtain ⟨M, hsmul_le⟩ := exists_smul_bound_holomorphicTaylorCoeff hΩ hKc hR hΔ hz hf
  have han₀ := analyticOnNhd_monomial_tsum_of_norm_smul_le hsmul_le
  intro u hu
  have hshift : u - z ∈ univ.pi fun j ↦ ball (0 : ℂ) ‖(R j : ℂ)‖ := fun j _ ↦ by
    rw [Pi.sub_apply, mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hR j).le]
    simpa only [mem_ball, dist_eq_norm] using hu j trivial
  have hsub_an : AnalyticAt ℂ (fun y : Fin n → ℂ ↦ y - z) u :=
    analyticAt_id.fun_sub analyticAt_const
  simpa only [Function.comp_def, Pi.sub_apply] using
    AnalyticAt.comp_of_eq (han₀ (u - z) hshift) hsub_an rfl

/-- **Cartan--Thullen simultaneous Taylor complex differentiability** on `∏ j, ball (z j) (R j)`. -/
theorem differentiableOn_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) :=
  (analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    hΩ hKc hR hΔ hz hf).differentiableOn

/-- **Local germ agreement** of the Taylor series at `z ∈ holomorphicHull Ω K` with `f`. -/
theorem eventuallyEq_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
      (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α) =ᶠ[𝓝 z] f := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z (holomorphicHull_subset Ω K hz)
  let ρ : Fin n → ℝ := fun _ ↦ ε / 2
  have hρ (j : Fin n) : 0 < ρ j := half_pos hε
  have hsub_ρ : (univ.pi fun j ↦ closedBall (z j) (ρ j)) ⊆ Ω := fun u hu ↦
    hball ((ball_pi z hε).symm ▸ fun j _ ↦
      (mem_closedBall.mp (hu j trivial)).trans_lt (half_lt_self hε))
  have hopen_ρ : IsOpen (univ.pi fun j ↦ ball (z j) (ρ j)) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  filter_upwards [hopen_ρ.mem_nhds fun j _ ↦ mem_ball_self (hρ j)] with u hu
  exact (hasSum_holomorphicTaylorCoeff hΩ hf hρ hsub_ρ hu).tsum_eq

/-- **Cartan--Thullen simultaneous Taylor convergence theorem** (combined statement): if
`Ω ⊆ Fin n → ℂ` is open, `K` is compact, `∏ j, closedBall (w j) (R j) ⊆ Ω` (`R j > 0`) for every
`w ∈ K`, `z ∈ holomorphicHull Ω K`, and `f : (Fin n → ℂ) → ℂ` is complex differentiable on `Ω`,
then `K ⊆ Ω`, the Cauchy--Taylor coefficients satisfy `(∏ j, R j ^ α j) * ‖c_α(f, z)‖ ≤ M`, and
the Taylor series at `z` converges absolutely and defines a complex differentiable (and
complex-analytic) function on `∏ j, ball (z j) (R j)` agreeing with `f` near `z`. -/
theorem cartan_thullen_simultaneous_taylor
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    K ⊆ Ω ∧
    (∃ M ≥ 0, ∀ α : Fin n → ℕ, (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖ ≤ M) ∧
    (∀ u ∈ univ.pi (fun j ↦ ball (z j) (R j)),
      Summable fun α : Fin n → ℕ ↦ ‖(∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α‖) ∧
    AnalyticOnNhd ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) ∧
    DifferentiableOn ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) ∧
    ((fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α) =ᶠ[𝓝 z] f) :=
  ⟨fun w hw ↦ hΔ w hw fun j _ ↦ mem_closedBall_self (hR j).le,
    exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf,
    fun _ hu ↦ summable_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf hu,
    analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf,
    differentiableOn_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf,
    eventuallyEq_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hz hf⟩

end CartanThullen

end Complex
