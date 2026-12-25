/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M20(a) — auxiliary lemmas for Theorem 5

See `blueprint/M20_Uniform.md`, §3.

* The weight `ψ_S = logPoleWeight ψ₀ S` attached to a finite `S ⊆ Γ`, with
  `ψ₀ = φ + ∑_{w ∈ S} sFun a b (|z - w|²)`: smoothness, Laplacian, and the bounds that are uniform
  in `S`.
* Taylor polynomials, harmonicity of `Re P`, and the twisted application of Theorem F.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## The weight `ψ_S` -/

section Weight

variable {a b : ℝ}

/-- The smooth part `ψ₀ = φ + ∑_{w ∈ S} sFun a b (|z − w|²)` of the weight `ψ_S`. -/
def t5Psi0Weight (φ : ℂ → ℝ) (a b : ℝ) (S : Finset ℂ) (z : ℂ) : ℝ :=
  φ z + ∑ w ∈ S, sFun a b (‖z - w‖ ^ 2)

/-- `ψ_S = φ + ∑_{w ∈ S} wFun a b (z − w)`, at every point (also at the poles). -/
theorem t5_logPoleWeight_eq (φ : ℂ → ℝ) (a b : ℝ) (S : Finset ℂ) (z : ℂ) :
    logPoleWeight (t5Psi0Weight φ a b S) S z = φ z + ∑ w ∈ S, wFun a b (z - w) := by
  simp only [logPoleWeight, t5Psi0Weight, wFun, wFn, sFun]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- `ψ_S` is the interpolation weight of Theorem 1(a) for the finite set `S`. -/
theorem t5_logPoleWeight_eq_interpWeight (φ : ℂ → ℝ) (a b : ℝ) (S : Finset ℂ) :
    logPoleWeight (t5Psi0Weight φ a b S) S = interpWeight φ ↑S a b := by
  funext z
  rw [t5_logPoleWeight_eq, interpWeight, Finset.tsum_subtype' S (fun w ↦ wFun a b (z - w))]

theorem t5_contDiff_sFun_sub (ha : 0 < a) (hab : a < b) (w : ℂ) :
    ContDiff ℝ 2 (fun x : ℂ ↦ sFun a b (‖x - w‖ ^ 2)) :=
  ((contDiff_sFun ha hab).of_le (by simp)).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

theorem t5_contDiff_psi0 {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (ha : 0 < a) (hab : a < b)
    (S : Finset ℂ) : ContDiff ℝ 2 (t5Psi0Weight φ a b S) :=
  hφ.add (ContDiff.sum fun w _ ↦ t5_contDiff_sFun_sub ha hab w)

theorem t5_lap_psi0 {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (ha : 0 < a) (hab : a < b)
    (S : Finset ℂ) (z : ℂ) :
    lap (t5Psi0Weight φ a b S) z = lap φ z - Real.pi * ∑ w ∈ S, kernel a b (z - w) := by
  change lap (fun x ↦ φ x + ∑ w ∈ S, sFun a b (‖x - w‖ ^ 2)) z = _
  rw [lap_add hφ.contDiffAt (ContDiff.sum fun w _ ↦ t5_contDiff_sFun_sub ha hab w).contDiffAt,
    lap_finset_sum S (fun w x ↦ sFun a b (‖x - w‖ ^ 2))
      fun w _ ↦ (t5_contDiff_sFun_sub ha hab w).contDiffAt,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h := lap_comp_sub (fun x ↦ sFun a b (‖x‖ ^ 2)) w z
  rw [h, lap_sFun_normSq ha hab]
  ring

/-- The finite kernel sum over `S ⊆ Γ` is at most the kernel sum over `Γ`. -/
theorem t5_sum_kernel_le {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) (z : ℂ) :
    ∑ w ∈ S, kernel a b (z - w) ≤ kernelSum a b Γ z := by
  classical
  rw [hΓ.kernelSum_eq_sum ha hab z]
  set T := (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset with hT
  calc ∑ w ∈ S, kernel a b (z - w) = ∑ w ∈ S ∩ T, kernel a b (z - w) := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun w hwS hwT ↦ ?_
        by_contra hne
        apply hwT
        rw [Finset.mem_inter, hT, Set.Finite.mem_toFinset]
        refine ⟨hwS, hS hwS, ?_⟩
        have := support_kernel_sub_subset ha hab w hne
        rwa [mem_ball, dist_comm] at this
    _ ≤ ∑ w ∈ T, kernel a b (z - w) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun w _ _ ↦ kernel_nonneg ha hab _

/-- `Δψ₀ ≥ δ` everywhere, uniformly in `S`. -/
theorem t5_lap_psi0_ge {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    (ha : 0 < a) (hab : a < b) {δ : ℝ} (hker : ∀ z, Real.pi * kernelSum a b Γ z ≤ lap φ z - δ)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) (z : ℂ) : δ ≤ lap (t5Psi0Weight φ a b S) z := by
  rw [t5_lap_psi0 hφ ha hab]
  have h1 := t5_sum_kernel_le hΓ ha hab hS z
  have h2 := hker z
  nlinarith [Real.pi_pos]

theorem t5_wFun_zero : wFun a b 0 = sFun a b 0 := by
  simp [wFun, wFn, sFun]

/-- The junk-value-proof upper bound `ψ_S ≤ φ + |sFun a b 0|`, valid at every point. -/
theorem t5_sum_wFun_le (ha : 0 < a) (hab : a < b) (S : Finset ℂ) (z : ℂ) :
    ∑ w ∈ S, wFun a b (z - w) ≤ |sFun a b 0| := by
  classical
  by_cases hz : z ∈ S
  · rw [← Finset.add_sum_erase S _ hz, sub_self, t5_wFun_zero]
    have : ∑ w ∈ S.erase z, wFun a b (z - w) ≤ 0 := Finset.sum_nonpos fun w hw ↦
      wFun_nonpos ha hab (sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm)
    linarith [le_abs_self (sFun a b 0)]
  · have : ∑ w ∈ S, wFun a b (z - w) ≤ 0 := Finset.sum_nonpos fun w hw ↦
      wFun_nonpos ha hab (sub_ne_zero.2 fun h ↦ hz (h ▸ hw))
    linarith [abs_nonneg (sFun a b 0)]

theorem t5_logPoleWeight_le (φ : ℂ → ℝ) (ha : 0 < a) (hab : a < b) (S : Finset ℂ) (z : ℂ) :
    logPoleWeight (t5Psi0Weight φ a b S) S z ≤ φ z + |sFun a b 0| := by
  rw [t5_logPoleWeight_eq]
  linarith [t5_sum_wFun_le ha hab S z]

/-- Off `Γ`, the finite sum over `S ⊆ Γ` dominates the full sum over `Γ` (all terms are `≤ 0`). -/
theorem t5_tsum_wFun_le_sum {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) {z : ℂ} (hz : z ∉ Γ) :
    ∑' w : Γ, wFun a b (z - w) ≤ ∑ w ∈ S, wFun a b (z - w) := by
  classical
  have hsupp : ∀ w ∈ Γ, wFun a b (z - w) ≠ 0 → w ∈ ball z (Real.sqrt b) := by
    intro w _ hw
    have := support_wFun_sub_subset ha hab w hw
    rwa [mem_ball, dist_comm] at this
  rw [hΓ.tsum_eq_sum_of_ne_zero (fun w ↦ wFun a b (z - w)) hsupp]
  set T := (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset with hT
  have hne : ∀ w ∈ Γ, z - w ≠ 0 := fun w hw h ↦ hz (sub_eq_zero.1 h ▸ hw)
  have hmemΓ : ∀ w ∈ T ∪ S, w ∈ Γ := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · rw [hT, Set.Finite.mem_toFinset] at h
      exact h.1
    · exact hS h
  calc ∑ w ∈ T, wFun a b (z - w) = ∑ w ∈ T ∪ S, wFun a b (z - w) := by
        refine Finset.sum_subset Finset.subset_union_left fun w hw hwT ↦ ?_
        by_contra hne0
        exact hwT (by
          rw [hT, Set.Finite.mem_toFinset]
          exact ⟨hmemΓ w hw, hsupp w (hmemΓ w hw) hne0⟩)
    _ ≤ ∑ w ∈ S, wFun a b (z - w) := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ -wFun a b (z - w))
          (Finset.subset_union_right (s₁ := T) (s₂ := S))
          (fun w hw _ ↦ neg_nonneg.2 (wFun_nonpos ha hab (hne w (hmemΓ w hw))))
        simp only [Finset.sum_neg_distrib] at h
        linarith

/-- On the annuli (away from `Γ`) the weight `ψ_S` is bounded below by `φ − C₂`, with the
constant `C₂` of the full sequence `Γ` (hence uniform in `S`). -/
theorem t5_logPoleWeight_ge {φ : ℂ → ℝ} {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a)
    (hab : a < b) {η C₂ : ℝ} (hη : 0 < η)
    (hC₂ : ∀ z, (∀ w ∈ Γ, η ≤ ‖z - w‖) → φ z - C₂ ≤ interpWeight φ Γ a b z)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) {z : ℂ} (hz : ∀ w ∈ Γ, η ≤ ‖z - w‖) :
    φ z - C₂ ≤ logPoleWeight (t5Psi0Weight φ a b S) S z := by
  have hzΓ : z ∉ Γ := fun h ↦ by have := hz z h; rw [sub_self, norm_zero] at this; linarith
  rw [t5_logPoleWeight_eq]
  have h1 := hC₂ z hz
  have h2 := t5_tsum_wFun_le_sum hΓ ha hab hS hzΓ
  rw [interpWeight] at h1
  linarith

end Weight

/-! ## Taylor polynomials and harmonic real parts -/

section Taylor

/-- A holomorphic function on `ball a 3` is uniformly approximated on `ball a 2` by a polynomial
(a partial sum of its Taylor series), which is entire. -/
theorem t5_exists_poly_approx {G : ℂ → ℂ} {a : ℂ} (hG : DifferentiableOn ℂ G (ball a 3)) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z ∈ ball a 2, ‖P z - G z‖ < 1 / 2 := by
  have hd : DifferentiableOn ℂ G (closedBall a ((5 / 2 : ℝ≥0) : ℝ)) :=
    hG.mono (closedBall_subset_ball (by norm_num))
  have hps := hd.hasFPowerSeriesOnBall (by norm_num)
  have hu := hps.tendstoUniformlyOn' (r' := 2) (ENNReal.coe_lt_coe.2 (by norm_num))
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu (1 / 2) (by norm_num)).exists
  refine ⟨fun y ↦ (cauchyPowerSeries G a (5 / 2)).partialSum n (y - a), ?_, fun z hz ↦ ?_⟩
  · simp only [FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    fun_prop
  · have := hn z (by simpa using hz)
    rwa [dist_comm, dist_eq_norm] at this

/-- The real part of an entire function is harmonic: `C²` with vanishing Laplacian. -/
theorem t5_harmonic_re {P : ℂ → ℂ} (hP : Differentiable ℂ P) (z : ℂ) :
    ContDiffAt ℝ 2 (fun x ↦ (P x).re) z ∧ lap (fun x ↦ (P x).re) z = 0 := by
  have h := (hP.analyticAt z).harmonicAt_re
  refine ⟨h.1, ?_⟩
  simp only [lap, h.2.eq_of_nhds, Pi.zero_apply, mul_zero]

theorem t5_contDiff_re {P : ℂ → ℂ} (hP : Differentiable ℂ P) :
    ContDiff ℝ 2 (fun x ↦ (P x).re) :=
  contDiff_iff_contDiffAt.2 fun z ↦ (t5_harmonic_re hP z).1

/-- Twisting `ψ₀` by `- 2 Re P` (`P` entire) does not change the Laplacian. -/
theorem t5_lap_sub_re {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) (z : ℂ) :
    lap (fun x ↦ ψ₀ x - 2 * (P x).re) z = lap ψ₀ z := by
  have e : (fun x ↦ ψ₀ x - 2 * (P x).re) = fun x ↦ ψ₀ x + (-2) * (P x).re := by
    funext x; ring
  have hre := t5_harmonic_re hP z
  rw [e, lap_add hψ₀.contDiffAt (contDiffAt_const.mul hre.1), lap_const_mul _ hre.1, hre.2]
  ring

end Taylor

/-! ## The uniform estimate (Step 2) -/

section Uniform

/-- The exponential bookkeeping of Step 2. -/
theorem t5_arith {x pr gr s φz φa K K₀ CB : ℝ} (hx : 0 ≤ x)
    (h : x * Real.exp (-pr) * Real.exp (-s / 2) ≤ CB) (hs : s ≤ φa + K + K₀ + 1)
    (hφ : φa + 2 * gr - K ≤ φz) (hp : pr ≤ gr + 1 / 2) :
    x * Real.exp (-φz / 2) ≤ CB * Real.exp (K + K₀ / 2 + 1) := by
  have hCB : 0 ≤ CB := le_trans (by positivity) h
  have e : x * Real.exp (-pr) * Real.exp (-s / 2) * Real.exp (pr + s / 2 - φz / 2) =
      x * Real.exp (-φz / 2) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [← e]
  calc _ ≤ CB * Real.exp (pr + s / 2 - φz / 2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ CB * Real.exp (K + K₀ / 2 + 1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCB

/-- A continuous function bounded a.e. is bounded everywhere. -/
theorem t5_le_of_ae_le {g : ℂ → ℝ} (hg : Continuous g) {C : ℝ} (h : ∀ᵐ z, g z ≤ C) :
    ∀ z, g z ≤ C := by
  have hopen : IsOpen {z | C < g z} := isOpen_lt continuous_const hg
  have hnull : volume {z | C < g z} = 0 := by
    rw [ae_iff] at h
    simpa only [not_le] using h
  have hempty := (hopen.measure_eq_zero_iff volume).1 hnull
  intro z
  by_contra hz
  have hmem : z ∈ {z | C < g z} := not_le.1 hz
  rw [hempty] at hmem
  exact hmem

/-- A property holding a.e. on every ball `ball a (1/2)` holds a.e. (countably many centres). -/
theorem t5_ae_of_forall_ball {p : ℂ → Prop} (h : ∀ a : ℂ, ∀ᵐ z, z ∈ ball a (1 / 2) → p z) :
    ∀ᵐ z, p z := by
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hall : ∀ᵐ z, ∀ a ∈ A, z ∈ ball a (1 / 2) → p z := (ae_ball_iff hAc).2 fun a _ ↦ h a
  filter_upwards [hall] with z hz
  obtain ⟨a, haA, hza⟩ := hAd.exists_dist_lt z (by norm_num : (0 : ℝ) < 1 / 2)
  exact hz a haA (by rwa [mem_ball])

/-- **Step 2 for one centre `a`** (the paper's harmonic replacement): Theorem F applied to the
twisted canonical solution `u e^{-P_a}` gives `|u| e^{-φ/2} ≲ B` a.e. on `ball a (1/2)`. -/
theorem t5_ae_bound_ball {δ CF : ℝ}
    (hCF : ∀ (ψ₀ : ℂ → ℝ) (S : Finset ℂ), ContDiff ℝ 2 ψ₀ → (∀ z, δ ≤ lap ψ₀ z) →
      ∀ (f u : ℂ → ℂ) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B) →
      IsCanonicalSol Set.univ (logPoleWeight ψ₀ S) u f →
      ∀ᵐ z, ‖u z‖ * Real.exp (-supBall (logPoleWeight ψ₀ S) 1 z / 2) ≤ CF * B)
    {φ : ℂ → ℝ} {a : ℂ} {K : ℝ} {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G (ball a 3))
    (hGb : ∀ z ∈ ball a 3, |φ z - φ a - 2 * (G z).re| ≤ K)
    {ψ₀ : ℂ → ℝ} {S : Finset ℂ} {K₀ B : ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) (hlap : ∀ z, δ ≤ lap ψ₀ z)
    (hle : ∀ z, logPoleWeight ψ₀ S z ≤ φ z + K₀) {g u : ℂ → ℂ} (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (hg : ∀ z, ‖g z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B)
    (hu : IsCanonicalSol univ (logPoleWeight ψ₀ S) u g) :
    ∀ᵐ z, z ∈ ball a (1 / 2) →
      ‖u z‖ * Real.exp (-φ z / 2) ≤ CF * B * Real.exp (K + K₀ / 2 + 1) := by
  obtain ⟨P, hP, hPG⟩ := t5_exists_poly_approx hGd
  have hre : ∀ z ∈ ball a 2, |(P z).re - (G z).re| < 1 / 2 := fun z hz ↦
    lt_of_le_of_lt (by rw [← sub_re]; exact abs_re_le_norm _) (hPG z hz)
  have hcan := hu.twist isOpen_univ hP.differentiableOn
  set ψ₀' : ℂ → ℝ := fun z ↦ ψ₀ z - 2 * (P z).re with hψ₀'
  have hw : logPoleWeight ψ₀' S = fun z ↦ logPoleWeight ψ₀ S z - 2 * (P z).re := by
    funext z
    simp only [logPoleWeight, hψ₀']
    ring
  rw [← hw] at hcan
  have hc2 : ContDiff ℝ 2 ψ₀' := hψ₀.sub (contDiff_const.mul (t5_contDiff_re hP))
  have hlap' : ∀ z, δ ≤ lap ψ₀' z := fun z ↦ by rw [hψ₀', t5_lap_sub_re hψ₀ hP]; exact hlap z
  have hg' : ∀ z, ‖g z * Complex.exp (-P z)‖ * Real.exp (-logPoleWeight ψ₀' S z / 2) ≤ B := by
    intro z
    have e : Real.exp (-(P z).re) * Real.exp (-(logPoleWeight ψ₀ S z - 2 * (P z).re) / 2) =
        Real.exp (-logPoleWeight ψ₀ S z / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hw, norm_mul, Complex.norm_exp, neg_re, mul_assoc, e]
    exact hg z
  have hPs : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ Complex.exp (-P z)) :=
    ((hP.neg.cexp).contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hae := hCF ψ₀' S hc2 hlap' _ _ B (hgs.mul hPs) (hgc.mul_right) hg' hcan
  filter_upwards [hae] with z hz hza
  have hza' : z ∈ ball a 3 := ball_subset_ball (by norm_num) hza
  have hza2 : z ∈ ball a 2 := ball_subset_ball (by norm_num) hza
  rw [norm_mul, Complex.norm_exp, neg_re] at hz
  refine t5_arith (norm_nonneg _) hz (φa := φ a) (K₀ := K₀) (gr := (G z).re) ?_ ?_ ?_
  · have : Nonempty (ball z 1) := ⟨⟨z, mem_ball_self one_pos⟩⟩
    refine ciSup_le fun ζ ↦ ?_
    have hζ2 : (ζ : ℂ) ∈ ball a 2 := by
      have h1 : dist (ζ : ℂ) z < 1 := ζ.2
      have h2 : dist z a < 1 / 2 := hza
      rw [mem_ball]
      linarith [dist_triangle (ζ : ℂ) z a]
    have hζ3 : (ζ : ℂ) ∈ ball a 3 := ball_subset_ball (by norm_num) hζ2
    rw [hw]
    have h1 := hle ζ
    have h2 := (abs_le.1 (hGb ζ hζ3)).2
    have h3 := (abs_lt.1 (hre ζ hζ2)).1
    dsimp only
    linarith
  · linarith [(abs_le.1 (hGb z hza')).1]
  · linarith [(abs_lt.1 (hre z hza2)).2]

/-- **Step 2** (uniform estimate): the constant depends only on `φ` and `δ`. -/
theorem t5_uniform_bound (hF : TheoremF) {φ : ℂ → ℝ} (hφ : GoodWeight φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (K₀ B : ℝ), ContDiff ℝ 2 ψ₀ →
      (∀ z, δ ≤ lap ψ₀ z) → (∀ z, logPoleWeight ψ₀ S z ≤ φ z + K₀) → ∀ g u : ℂ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      (∀ z, ‖g z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B) →
      IsCanonicalSol univ (logPoleWeight ψ₀ S) u g →
      ∀ᵐ z, ‖u z‖ * Real.exp (-φ z / 2) ≤ C * B * Real.exp (K₀ / 2) := by
  obtain ⟨CF, hCF⟩ := hF δ hδ
  obtain ⟨M, hM⟩ := abs_lap_le_of_goodWeight hφ
  choose G hGd _ hGb using fun a : ℂ ↦
    exists_local_holo_approx (φ := φ) (a := a) (R := 3) (R' := 4) (M := M) (by norm_num)
      (by norm_num) hφ.contDiff.contDiffOn (fun z _ ↦ hM z)
  refine ⟨CF * Real.exp (16 * M * 3 * 4 + 1),
    fun ψ₀ S K₀ B hψ₀ hlap hle g u hgs hgc hg hu ↦ ?_⟩
  refine t5_ae_of_forall_ball fun a ↦ ?_
  filter_upwards [t5_ae_bound_ball hCF (hGd a) (hGb a) hψ₀ hlap hle hgs hgc hg hu] with z hz hza
  refine (hz hza).trans (le_of_eq ?_)
  rw [show 16 * M * 3 * 4 + K₀ / 2 + 1 = (16 * M * 3 * 4 + 1) + K₀ / 2 by ring, Real.exp_add]
  ring

end Uniform

/-! ## Step 1: the glued interpolant and the canonical solution for a finite `S` -/

section Finite

theorem t5_contDiff_dbar_top {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dbar f) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ fderiv ℝ f z 1) := h.clm_apply contDiff_const
  have hI : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ fderiv ℝ f z I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.add (contDiff_const.mul hI))

/-- Unsquared version of `norm_mul_exp_sq_mul_exp_le`. -/
theorem t5_norm_mul_exp_le {φ : ℂ → ℝ} {K : ℝ} {cw g z w : ℂ}
    (h : |φ z - φ w - 2 * g.re| ≤ K) :
    ‖cw * Complex.exp g‖ * Real.exp (-φ z / 2) ≤
      Real.exp (K / 2) * (‖cw‖ * Real.exp (-φ w / 2)) := by
  rw [norm_mul, Complex.norm_exp, mul_assoc]
  have : Real.exp g.re * Real.exp (-φ z / 2) ≤ Real.exp (K / 2) * Real.exp (-φ w / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1])
  calc ‖cw‖ * (Real.exp g.re * Real.exp (-φ z / 2))
      ≤ ‖cw‖ * (Real.exp (K / 2) * Real.exp (-φ w / 2)) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

variable {Γ : Set ℂ} {ε₀ : ℝ} {χc : ℂ → ℂ} {G : ℂ → ℂ → ℂ} {c : ℂ → ℂ}

/-- Pointwise bound for the glued interpolant over a finite `S ⊆ Γ`. -/
theorem t5_glue_le (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) (hχb : ∀ z, ‖χc z‖ ≤ 1) {φ : ℂ → ℝ} {K D : ℝ}
    (hGb : ∀ w, ∀ z ∈ ball w ε₀, |φ z - φ w - 2 * (G w z).re| ≤ K) (hD : 0 ≤ D)
    (hc : ∀ w ∈ Γ, ‖c w‖ * Real.exp (-φ w / 2) ≤ D) {S : Finset ℂ} (hS : ↑S ⊆ Γ) (z : ℂ) :
    ‖glue ↑S χc G c z‖ * Real.exp (-φ z / 2) ≤ Real.exp (K / 2) * D := by
  have hsepS : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ dist v w :=
    fun v hv w hw ↦ hsep v (hS hv) w (hS hw)
  by_cases hz : ∃ w ∈ (↑S : Set ℂ), z ∈ ball w ε₀
  · obtain ⟨w, hw, hzw⟩ := hz
    rw [glue_eq_of_mem_ball hε₀ hsepS hχ0 hw hzw, norm_mul, mul_assoc]
    calc ‖χc (z - w)‖ * (‖c w * Complex.exp (G w z)‖ * Real.exp (-φ z / 2))
        ≤ 1 * (Real.exp (K / 2) * (‖c w‖ * Real.exp (-φ w / 2))) :=
          mul_le_mul (hχb _) (t5_norm_mul_exp_le (hGb w z hzw)) (by positivity) zero_le_one
      _ ≤ Real.exp (K / 2) * D := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hc w (hS hw)) (Real.exp_pos _).le
  · push Not at hz
    rw [glue_eq_zero_of_far hχ0 fun w hw ↦ ?_, norm_zero, zero_mul]
    · positivity
    · have := hz w hw
      rw [mem_ball, dist_eq_norm, not_lt] at this
      linarith

/-- Pointwise bound for `∂̄` of the glued interpolant against the weight `ψ_S`, uniform in `S`. -/
theorem t5_dbar_glue_le {a b : ℝ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    (hε₀ : 0 < ε₀) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) {φ : ℂ → ℝ} {C₂ : ℝ}
    (hC₂ : ∀ z, (∀ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖) → φ z - C₂ ≤ interpWeight φ Γ a b z)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {Cχ : ℝ} (hCχ : ∀ z, ‖dbar χc z‖ ≤ Cχ) {K D : ℝ}
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀))
    (hGb : ∀ w, ∀ z ∈ ball w ε₀, |φ z - φ w - 2 * (G w z).re| ≤ K) (hD : 0 ≤ D)
    (hc : ∀ w ∈ Γ, ‖c w‖ * Real.exp (-φ w / 2) ≤ D) {S : Finset ℂ} (hS : ↑S ⊆ Γ) (z : ℂ) :
    ‖dbar (glue ↑S χc G c) z‖ * Real.exp (-logPoleWeight (t5Psi0Weight φ a b S) S z / 2) ≤
      Cχ * Real.exp (K / 2) * D * Real.exp (C₂ / 2) := by
  have hsepS : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ dist v w :=
    fun v hv w hw ↦ hsep v (hS hv) w (hS hw)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  by_cases h0 : dbar (glue ↑S χc G c) z = 0
  · rw [h0, norm_zero, zero_mul]
    positivity
  obtain ⟨w, hw, h1, h2⟩ := dbar_glue_ne_zero hε₀ hsepS hχ1 hχ0 hGd h0
  have hzw : z ∈ ball w ε₀ := by rwa [mem_ball, dist_eq_norm]
  have hall : ∀ v ∈ Γ, ε₀ / 2 ≤ ‖z - v‖ := by
    intro v hv
    by_cases hvw : v = w
    · rw [hvw]; exact h1
    · have := lt_norm_sub_of_sep hsep (hS hw) hv hvw (z := z) (r := ε₀) hzw
      linarith
  have hψ := t5_logPoleWeight_ge hΓ ha hab (half_pos hε₀) hC₂ hS hall
  have hexp : Real.exp (-logPoleWeight (t5Psi0Weight φ a b S) S z / 2) ≤
      Real.exp (-φ z / 2) * Real.exp (C₂ / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [dbar_glue_eq hε₀ hsepS hχs hχ0 hGd hw hzw, norm_mul]
  calc ‖dbar χc (z - w)‖ * ‖c w * Complex.exp (G w z)‖ *
        Real.exp (-logPoleWeight (t5Psi0Weight φ a b S) S z / 2)
      ≤ Cχ * ‖c w * Complex.exp (G w z)‖ * (Real.exp (-φ z / 2) * Real.exp (C₂ / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hCχ _) (norm_nonneg _)) hexp (by positivity)
          (by positivity)
    _ = Cχ * (‖c w * Complex.exp (G w z)‖ * Real.exp (-φ z / 2)) * Real.exp (C₂ / 2) := by ring
    _ ≤ Cχ * (Real.exp (K / 2) * D) * Real.exp (C₂ / 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCχ0) (Real.exp_pos _).le
        exact (t5_norm_mul_exp_le (hGb w z hzw)).trans
          (mul_le_mul_of_nonneg_left (hc w (hS hw)) (Real.exp_pos _).le)
    _ = _ := by ring

/-- `∂̄` of the glued interpolant over a finite `S` vanishes outside a closed ball. -/
theorem t5_dbar_glue_support (hε₀ : 0 < ε₀) {S : Finset ℂ}
    (hsepS : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ dist v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w, DifferentiableOn ℂ (G w) (ball w ε₀)) {z : ℂ}
    (hz : dbar (glue ↑S χc G c) z ≠ 0) : z ∈ closedBall 0 (ε₀ + ∑ w ∈ S, ‖w‖) := by
  obtain ⟨w, hw, -, h2⟩ := dbar_glue_ne_zero hε₀ hsepS hχ1 hχ0 hGd hz
  have h3 : ‖w‖ ≤ ∑ v ∈ S, ‖v‖ := Finset.single_le_sum (fun v _ ↦ norm_nonneg v) hw
  rw [mem_closedBall, dist_zero_right]
  have := norm_le_norm_sub_add z w
  linarith

/-- Near a pole `w`, `e^{-ψ} ≳ |z − w|^{-2}`, so a function in `L²(e^{-ψ})` is `L²` against
`|z − w|^{-2}` (the calc of `exists_removable_at`). -/
theorem t5_lintegral_div_normSq_lt_top {Γ : Set ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) {ψ φ : ℂ → ℝ} (hφc : Continuous φ)
    {C₁ : ℝ}
    (hψ4 : ∀ w ∈ Γ, ∀ z ∈ ball w ε₀, z ≠ w → |ψ z - φ z - Real.log (‖z - w‖ ^ 2)| ≤ C₁)
    {U : ℂ → ℂ} (hU : ∫⁻ z in Γᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) < ∞)
    {w : ℂ} (hw : w ∈ Γ) :
    ∫⁻ z in ball w (ε₀ / 2), ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - w‖ ^ 2) < ∞ := by
  have hsub := ball_diff_singleton_subset_compl hε₀ hsep hw
  obtain ⟨Φ, hΦ⟩ := (isCompact_closedBall w ε₀).exists_bound_of_continuousOn hφc.continuousOn
  set B := Real.exp (Φ + C₁)
  have hs_meas : MeasurableSet (ball w (ε₀ / 2) \ {w}) :=
    measurableSet_ball.diff (measurableSet_singleton w)
  calc ∫⁻ z in ball w (ε₀ / 2), ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - w‖ ^ 2)
      = ∫⁻ z in ball w (ε₀ / 2) \ {w}, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - w‖ ^ 2) :=
        setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton w)).symm
    _ ≤ ∫⁻ z in ball w (ε₀ / 2) \ {w},
          ENNReal.ofReal B * ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
        refine setLIntegral_mono' hs_meas fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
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

/-- The Hörmander input is finite: `g` is bounded against `e^{-ψ/2}` and boundedly supported. -/
theorem t5_lintegral_dbar_lt_top {g : ℂ → ℂ} {ψ : ℂ → ℝ} {δ B R : ℝ} (hδ : 0 < δ)
    (hB : ∀ z, ‖g z‖ * Real.exp (-ψ z / 2) ≤ B) (hR : ∀ z, g z ≠ 0 → z ∈ closedBall (0 : ℂ) R)
    (s : Set ℂ) : ∫⁻ z in s, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / δ) < ∞ := by
  calc _ ≤ ∫⁻ z, (closedBall (0 : ℂ) R).indicator (fun _ ↦ ENNReal.ofReal (B ^ 2 / δ)) z := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z ↦ ?_)
        by_cases h0 : g z = 0
        · simp [h0]
        · rw [indicator_of_mem (hR z h0)]
          apply ENNReal.ofReal_le_ofReal
          have h2 : 0 ≤ ‖g z‖ * Real.exp (-ψ z / 2) := by positivity
          have h3 : ‖g z‖ ^ 2 * Real.exp (-ψ z) =
              (‖g z‖ * Real.exp (-ψ z / 2)) ^ 2 := by
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
            ring_nf
          rw [h3]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h2 (hB z) 2) hδ.le
    _ = ENNReal.ofReal (B ^ 2 / δ) * volume (closedBall (0 : ℂ) R) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- **Step 1 for a finite `S`**: Hörmander on `ℂ ∖ S`, extension across `S`, the canonical
solution `u_S`, and the entire function `H_S = f − u_S` interpolating `c` on `S`. -/
theorem t5_exists_H {φ : ℂ → ℝ} (hφ : GoodWeight φ) {a b δ ε₀ : ℝ} (ha : 0 < a) (hab : a < b)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) {S : Finset ℂ}
    (hsep : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ dist v w)
    (hlap : ∀ z, δ ≤ lap (t5Psi0Weight φ a b S) z) {f : ℂ → ℂ} (hfs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfd : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ f (ball w (ε₀ / 2))) {B R : ℝ}
    (hfB : ∀ z, ‖dbar f z‖ * Real.exp (-logPoleWeight (t5Psi0Weight φ a b S) S z / 2) ≤ B)
    (hfR : ∀ z, dbar f z ≠ 0 → z ∈ closedBall 0 R) (c : ℂ → ℂ)
    (hfc : ∀ w ∈ (↑S : Set ℂ), f w = c w) :
    ∃ u H : ℂ → ℂ, IsCanonicalSol univ (logPoleWeight (t5Psi0Weight φ a b S) S) u (dbar f) ∧
      Differentiable ℂ H ∧ (∀ w ∈ S, H w = c w) ∧ ∀ᵐ z, f z - u z = H z := by
  rw [t5_logPoleWeight_eq_interpWeight] at hfB ⊢
  set ψ := interpWeight φ ↑S a b with hψ_def
  have hSsep : IsSeparated (↑S : Set ℂ) := ⟨2 * ε₀, by positivity, hsep⟩
  obtain ⟨hψs, hψlap, -, ⟨C₁, hC₁⟩, -⟩ := interpWeight_spec hφ hSsep ha hab hε₀ hsep
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hf1 : ContDiff ℝ 1 f := hfs.of_le (by simp)
  have hSc : IsClosed (↑S : Set ℂ) := S.finite_toSet.isClosed
  have hΩ : IsOpen (↑S : Set ℂ)ᶜ := hSc.isOpen_compl
  have hnull : volume (↑S : Set ℂ) = 0 := S.finite_toSet.measure_zero _
  have hcompl : ∀ᵐ z ∂volume, z ∈ (↑S : Set ℂ)ᶜ := compl_mem_ae_iff.2 hnull
  have hrestr : volume.restrict (↑S : Set ℂ)ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem hcompl
  set K₀ := |sFun a b 0|
  have hle : ∀ z, ψ z ≤ φ z + K₀ := fun z ↦ by
    rw [hψ_def, ← t5_logPoleWeight_eq_interpWeight]
    exact t5_logPoleWeight_le φ ha hab S z
  -- Hörmander's input is finite: `∂̄f` is bounded against `e^{-ψ/2}` and boundedly supported.
  have hI : ∫⁻ z in (↑S : Set ℂ)ᶜ,
      ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-ψ z) / δ) < ∞ :=
    t5_lintegral_dbar_lt_top hδ hfB hfR _
  have hlapΩ : ∀ z ∈ (↑S : Set ℂ)ᶜ, δ ≤ lap ψ z := by
    intro z hz
    rw [hψlap z hz]
    have h1 := hlap z
    rw [t5_lap_psi0 hφ.contDiff ha hab] at h1
    rwa [kernelSum, Finset.tsum_subtype' S (fun w ↦ kernel a b (z - w))]
  obtain ⟨U, hU, hUsol⟩ := hormander (Λ := fun _ ↦ δ) hΩ hψs continuousOn_const
    (fun _ _ ↦ hδ) hlapΩ (continuous_dbar hf1).aestronglyMeasurable hI
  have hUfin : ∫⁻ z in (↑S : Set ℂ)ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) < ∞ :=
    hU.trans_lt hI
  have hUm : AEStronglyMeasurable U volume := by
    have := hUsol.1.aestronglyMeasurable
    rwa [hrestr] at this
  have hfinU : ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) < ∞ := by
    rwa [hrestr] at hUfin
  -- `U` is locally `L²` on all of `ℂ` (`e^{-ψ} ≥ e^{-(φ + K₀)}`).
  have hUloc : LocallyIntegrableOn U univ := by
    refine locallyIntegrableOn_of_lintegral_lt_top isOpen_univ
      (v := fun z ↦ Real.exp (-(φ z + K₀))) (hφc.add continuous_const).neg.rexp.continuousOn
      (fun z _ ↦ Real.exp_pos _) (by rwa [Measure.restrict_univ]) ?_
    rw [Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_) hfinU
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hle z])) (by positivity)
  -- Extension of the equation across `S`.
  have hUsol' : IsWeakDbarSol univ U (dbar f) := by
    refine IsWeakDbarSol.of_diff_finset isOpen_univ (S := S)
      (by rw [← compl_eq_univ_sdiff]; exact hUsol) hUloc
      ((continuous_dbar hf1).locallyIntegrable.locallyIntegrableOn _)
      fun s hs _ ↦ ⟨ε₀ / 2, half_pos hε₀, fun z hz ↦ ?_,
        t5_lintegral_div_normSq_lt_top hε₀ hsep hφc hC₁ hUfin hs⟩
    exact dbar_eq_zero_of_differentiableAt
      ((hfd s hs).differentiableAt (isOpen_ball.mem_nhds hz))
  have hψm : Measurable ψ := by
    rw [hψ_def, ← t5_logPoleWeight_eq_interpWeight]
    exact (t5_contDiff_psi0 hφ.contDiff ha hab S).continuous.measurable.add
      (Finset.measurable_sum S fun s _ ↦
        ((continuous_id.sub continuous_const).norm.pow 2).measurable.log)
  have hloc : ∀ Kc ⊆ (univ : Set ℂ), IsCompact Kc →
      ∃ c > 0, ∀ z ∈ Kc, c ≤ Real.exp (-ψ z) := by
    intro Kc _ hKc
    obtain ⟨Φ, hΦ⟩ := hKc.exists_bound_of_continuousOn hφc.continuousOn
    refine ⟨Real.exp (-(Φ + K₀)), Real.exp_pos _, fun z hz ↦ Real.exp_le_exp.2 ?_⟩
    have := hΦ z hz
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (φ z), hle z]
  -- The canonical solution.
  obtain ⟨u, hu, -⟩ := exists_canonicalSol isOpen_univ hψm hloc hUsol'
    (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
  have hufin : ∫⁻ z in (↑S : Set ℂ)ᶜ, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) < ∞ := by
    rw [hrestr]
    have := hu.2.2.1
    rwa [Measure.restrict_univ] at this
  -- `f − u` is entire (Weyl), and equals `c` on `S` (removability).
  have hfsol : IsWeakDbarSol univ f (dbar f) := isWeakDbarSol_of_contDiffOn isOpen_univ
    hf1.contDiffOn
  have h0 : IsWeakDbarSol univ (f - u) 0 :=
    (hfsol.sub hu.1).congr isOpen_univ (fun z _ ↦ by simp)
  obtain ⟨H₀, hH₀, hH₀ae⟩ := h0.exists_holomorphic isOpen_univ
  rw [Measure.restrict_univ] at hH₀ae
  have hae' : ∀ᵐ z ∂(volume.restrict (↑S : Set ℂ)ᶜ), f z - u z = H₀ z := by
    rw [hrestr]; exact hH₀ae
  obtain ⟨h, hhd, hhc, hhH⟩ := exists_entire_of_removable hSc hε₀ hsep hφc hC₁ hfd
    (hH₀.mono (subset_univ _)) hae' hufin c hfc
  refine ⟨u, h, hu, hhd, fun w hw ↦ hhc w hw, ?_⟩
  filter_upwards [hH₀ae, hcompl] with z hz hzS
  rw [hhH z hzS]
  exact hz

end Finite

/-! ## Steps 1–2 assembled, and the passage between squared and unsquared bounds -/

section Assemble

/-- **Steps 1–2**: for every finite `S ⊆ Γ` there is an entire `H_S` interpolating `c` on `S`, with
`|H_S| e^{-φ/2} ≤ C` for a constant `C` independent of `S`. -/
theorem t5_exists_finite (hF : TheoremF) {φ : ℂ → ℝ} (hφ : GoodWeight φ) {Γ : Set ℂ}
    (hΓ : IsSeparated Γ) (ht : IsThin φ Γ) {c : ℂ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ w ∈ Γ, ‖c w‖ * Real.exp (-φ w / 2) ≤ D) :
    ∃ C : ℝ, ∀ S : Finset ℂ, ↑S ⊆ Γ → ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      (∀ w ∈ S, H w = c w) ∧ ∀ z, ‖H z‖ * Real.exp (-φ z / 2) ≤ C := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  obtain ⟨a, b, δ, ha, hab, hδ, hker⟩ := thin_kernel hΓ hM ht
  obtain ⟨εs, hεs, hsepε⟩ := id hΓ
  set ε₀ : ℝ := min (εs / 2) (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w := fun v hv w hw hne ↦
    le_trans (by linarith [min_le_left (εs / 2) (1 / 2)]) (hsepε v hv w hw hne)
  -- All constants are chosen before `S`.
  obtain ⟨-, -, -, -, ⟨C₂, hC₂⟩⟩ := interpWeight_spec hφ hΓ ha hab hε₀ hsep
  choose G hGd hG0 hGb using fun w : ℂ ↦
    exists_local_holo_approx (φ := φ) (a := w) (R := ε₀) (R' := 2 * ε₀) (M := M) hε₀
      (by linarith) hφ.contDiff.contDiffOn
      (fun z _ ↦ by rw [abs_of_nonneg (hφ.lap_nonneg z)]; exact hM z)
  obtain ⟨χc, hχs, hχ1, hχ0, hχb, Cχ, hCχ⟩ := exists_cutoff hε₀
  obtain ⟨CU, hCU⟩ := t5_uniform_bound hF hφ hδ
  set K := 16 * M * ε₀ * (2 * ε₀)
  set B := Cχ * Real.exp (K / 2) * D * Real.exp (C₂ / 2)
  refine ⟨Real.exp (K / 2) * D + CU * B * Real.exp (|sFun a b 0| / 2), fun S hS ↦ ?_⟩
  have hsepS : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ dist v w :=
    fun v hv w hw ↦ hsep v (hS hv) w (hS hw)
  set f := glue ↑S χc G c
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_glue hε₀ hsepS hχs hχ0 hGd
  have hfB := t5_dbar_glue_le hΓ ha hab hε₀ hsep hC₂ hχs hχ1 hχ0 hCχ hGd hGb hD hc hS
  have hfR : ∀ z, dbar f z ≠ 0 → z ∈ closedBall 0 (ε₀ + ∑ w ∈ S, ‖w‖) :=
    fun z hz ↦ t5_dbar_glue_support hε₀ hsepS hχ1 hχ0 hGd hz
  obtain ⟨u, H, hu, hHd, hHc, hae⟩ := t5_exists_H hφ ha hab hδ hε₀ hsepS
    (t5_lap_psi0_ge hφ.contDiff hΓ ha hab hker hS) hfs
    (fun w hw ↦ differentiableOn_glue hε₀ hsepS hχ1 hχ0 hGd hw) hfB hfR c
    (fun w hw ↦ glue_apply_of_mem hε₀ hsepS hχ1 hχ0 hG0 hw)
  have hgc : HasCompactSupport (dbar f) :=
    HasCompactSupport.intro (isCompact_closedBall 0 _) fun z hz ↦ by
      by_contra h
      exact hz (hfR z h)
  have hub := hCU (t5Psi0Weight φ a b S) S |sFun a b 0| B (t5_contDiff_psi0 hφ.contDiff ha hab S)
    (t5_lap_psi0_ge hφ.contDiff hΓ ha hab hker hS) (t5_logPoleWeight_le φ ha hab S) (dbar f) u
    (t5_contDiff_dbar_top hfs) hgc hfB hu
  refine ⟨H, hHd, hHc, t5_le_of_ae_le ?_ ?_⟩
  · exact hHd.continuous.norm.mul (hφ.contDiff.continuous.neg.div_const 2).rexp
  · filter_upwards [hub, hae] with z h1 h2
    rw [← h2]
    have h3 := t5_glue_le hε₀ hsep hχ0 hχb hGb hD hc hS z
    calc ‖f z - u z‖ * Real.exp (-φ z / 2)
        ≤ (‖f z‖ + ‖u z‖) * Real.exp (-φ z / 2) :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
      _ = ‖f z‖ * Real.exp (-φ z / 2) + ‖u z‖ * Real.exp (-φ z / 2) := by ring
      _ ≤ _ := add_le_add h3 h1

theorem t5_le_sqrt_of_sq_le {x p A : ℝ} (hx : 0 ≤ x) (h : x ^ 2 * Real.exp (-p) ≤ A) :
    x * Real.exp (-p / 2) ≤ Real.sqrt A := by
  rw [Real.le_sqrt (by positivity) (le_trans (by positivity) h)]
  calc (x * Real.exp (-p / 2)) ^ 2 = x ^ 2 * Real.exp (-p) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        ring_nf
    _ ≤ A := h

theorem t5_le_mul_exp_of_mul_exp_le {x p C : ℝ} (h : x * Real.exp (-p / 2) ≤ C) :
    x ≤ C * Real.exp (p / 2) := by
  have e : x = x * Real.exp (-p / 2) * Real.exp (p / 2) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem t5_sq_mul_exp_le {x p C : ℝ} (hx : 0 ≤ x) (h : x ≤ C * Real.exp (p / 2)) :
    x ^ 2 * Real.exp (-p) ≤ C ^ 2 := by
  have h2 : x ^ 2 ≤ (C * Real.exp (p / 2)) ^ 2 := pow_le_pow_left₀ hx h 2
  have e : (C * Real.exp (p / 2)) ^ 2 * Real.exp (-p) = C ^ 2 := by
    rw [mul_pow, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, mul_one]
  calc x ^ 2 * Real.exp (-p) ≤ (C * Real.exp (p / 2)) ^ 2 * Real.exp (-p) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = C ^ 2 := e

end Assemble

end BOC
