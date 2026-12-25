/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Disc.Theorem3Interp
import BerndtssonOrtegaCerda.Disc.Theorem4

/-!
# M20(b)/M22 — auxiliary lemmas for Theorem 6

See `blueprint/M20_Uniform.md`, §4.  All names carry the prefix `t6_`.

Theorem G is available only for smooth weights, so the nodes are divided out with a finite
Blaschke product `B_S = ∏_{s ∈ S} φ_s`:

* elementary helpers (`‖x‖ e^{-ψ/2}` versus `‖x‖² e^{-ψ}`, a.e. bounds of continuous functions);
* the smooth weight `ψ₀ = φ + ∑_{w ∈ S} S_p(|φ_w|²)` (`δ ≤ Δ̃ψ₀ ≤ M`, uniformly in `S`) and the
  singular weight `ψ_S = ψ₀ + log |B_S|² = logPoleWeightDisc ψ₀ S` (`ψ_S ≤ φ` off `S`, and a lower
  bound uniform in `S` away from `S`);
* the local harmonic replacement `P_a` (a Taylor polynomial of `G_a ∘ φ_a`, composed with `φ_a`),
  with constants uniform in all weights with `|Δ̃ψ| ≤ M`;
* the uniform estimate obtained from Theorem G applied to the twisted canonical solutions;
* the finite step: the canonical solution `W` of `∂̄W = ∂̄f_S / B_S` for `ψ₀`, and
  `H_S = f_S − B_S W`, which interpolates on `S` with `|B_S W| e^{-φ/2} ≤ |W| e^{-ψ₀/2}`;
* the normal-family limit.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Elementary helpers -/

theorem t6_mul_exp_half_sq (x ψ : ℝ) : (x * Real.exp (-ψ / 2)) ^ 2 = x ^ 2 * Real.exp (-ψ) := by
  rw [mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

theorem t6_mul_exp_half_le_of_sq_le {x ψ A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : x ^ 2 * Real.exp (-ψ) ≤ A ^ 2) : x * Real.exp (-ψ / 2) ≤ A := by
  rw [← t6_mul_exp_half_sq] at h
  exact (pow_le_pow_iff_left₀ (by positivity) hA two_ne_zero).1 h

theorem t6_sq_le_of_mul_exp_half_le {x ψ A : ℝ} (hx : 0 ≤ x)
    (h : x * Real.exp (-ψ / 2) ≤ A) : x ^ 2 * Real.exp (-ψ) ≤ A ^ 2 := by
  rw [← t6_mul_exp_half_sq]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- A function continuous on an open set `U` and bounded a.e. on `U` is bounded everywhere on
`U`. -/
theorem t6_le_of_ae_le_on {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ} (hF : ContinuousOn F U)
    {A : ℝ} (h : ∀ᵐ z ∂(volume.restrict U), F z ≤ A) : ∀ z ∈ U, F z ≤ A := by
  intro z₀ hz₀
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (U ∩ F ⁻¹' Ioi A) := hF.isOpen_inter_preimage hU isOpen_Ioi
  have hne := hopen.measure_ne_zero volume ⟨z₀, hz₀, hlt⟩
  apply hne
  rw [ae_restrict_iff' hU.measurableSet] at h
  rw [← nonpos_iff_eq_zero]
  calc volume (U ∩ F ⁻¹' Ioi A) ≤ volume {z | ¬(z ∈ U → F z ≤ A)} := by
        refine measure_mono fun z hz ↦ ?_
        simp only [mem_ofPred_eq, not_imp, not_le]
        exact ⟨hz.1, hz.2⟩
    _ = 0 := ae_iff.1 h

/-- A function continuous on `𝔻` and bounded a.e. on `𝔻` is bounded everywhere on `𝔻`. -/
theorem t6_le_of_ae_le {F : ℂ → ℝ} (hF : ContinuousOn F 𝔻) {A : ℝ}
    (h : ∀ᵐ z ∂(volume.restrict 𝔻), F z ≤ A) : ∀ z ∈ 𝔻, F z ≤ A :=
  t6_le_of_ae_le_on isOpen_ball hF h

/-- Covering by countably many pseudo-hyperbolic discs: a property holding a.e. on each
`Δ_ρ(a, r)`, `a ∈ 𝔻`, holds a.e. on `𝔻`. -/
theorem t6_ae_of_forall_pseudoBall {Q : ℂ → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ a ∈ 𝔻, ∀ᵐ z ∂(volume.restrict 𝔻), pseudoHyp a z < r → Q z) :
    ∀ᵐ z ∂(volume.restrict 𝔻), Q z := by
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hall : ∀ᵐ z ∂(volume.restrict 𝔻), ∀ a ∈ A ∩ 𝔻, pseudoHyp a z < r → Q z :=
    (ae_ball_iff (hAc.mono inter_subset_left)).2 fun a ha ↦ h a ha.2
  filter_upwards [hall, ae_restrict_mem measurableSet_ball] with z hz hzD
  obtain ⟨a, ⟨haD, haz⟩, haA⟩ := hAd.inter_open_nonempty _ (t3a_isOpen_pseudoBall hzD r)
    ⟨z, hzD, by rw [pseudoHyp_self]; exact hr⟩
  exact hz a ⟨haA, haD⟩ (by rw [pseudoHyp_comm]; exact haz)

/-! ## The weight `ψ_S` -/

section Weight

variable {p : ℝ → ℝ} {b : ℝ}

/-- The smooth part `ψ₀ = φ + ∑_{w ∈ S} S_p(|φ_w|²)` of the weight `ψ_S`. -/
def t6Psi0 (φ : ℂ → ℝ) (p : ℝ → ℝ) (b : ℝ) (S : Finset ℂ) (z : ℂ) : ℝ :=
  φ z + ∑ w ∈ S, sFn p b (‖mobius w z‖ ^ 2)

theorem t6_weight_eq_sum (φ : ℂ → ℝ) (p : ℝ → ℝ) (b : ℝ) (S : Finset ℂ) (z : ℂ) :
    t3aWeight φ ↑S p b z = φ z + ∑ w ∈ S, wFn p b (mobius w z) := by
  simp only [t3aWeight]
  rw [Finset.tsum_subtype' S (fun w ↦ wFn p b (mobius w z))]

/-- `ψ_S = logPoleWeightDisc ψ₀ S` is the weight `t3aWeight φ S` of Theorem 3(a). -/
theorem t6_logPoleWeightDisc_eq (φ : ℂ → ℝ) (p : ℝ → ℝ) (b : ℝ) (S : Finset ℂ) :
    logPoleWeightDisc (t6Psi0 φ p b S) S = t3aWeight φ ↑S p b := by
  funext z
  rw [t6_weight_eq_sum]
  simp only [logPoleWeightDisc, t6Psi0, wFn, Finset.sum_add_distrib]
  ring

theorem t6_contDiff_sFn_normSq (hp : IsProfile p b) :
    ContDiff ℝ 2 (fun y : ℂ ↦ sFn p b (‖y‖ ^ 2)) :=
  (hp.contDiff_sFn.comp (contDiff_norm_sq ℝ)).of_le (by simp)

theorem t6_contDiffOn_psi0 (hp : IsProfile p b) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ 𝔻) : ContDiffOn ℝ 2 (t6Psi0 φ p b S) 𝔻 := by
  intro z hz
  refine (hφ z hz).add (ContDiffAt.contDiffWithinAt ?_)
  exact ContDiffAt.sum fun w hw ↦
    (t6_contDiff_sFn_normSq hp).contDiffAt.comp z (contDiffAt_mobius (hS hw) hz)

theorem t6_invLap_psi0 (hp : IsProfile p b) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (t6Psi0 φ p b S) z =
      invLap φ z - ∑ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2) := by
  have hterm : ∀ w ∈ S, ContDiffAt ℝ 2 (fun y ↦ sFn p b (‖mobius w y‖ ^ 2)) z := fun w hw ↦
    (t6_contDiff_sFn_normSq hp).contDiffAt.comp z (contDiffAt_mobius (hS hw) hz)
  have hφz : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (isOpen_ball.mem_nhds hz)
  have hsum : ContDiffAt ℝ 2 (fun y ↦ ∑ w ∈ S, sFn p b (‖mobius w y‖ ^ 2)) z :=
    ContDiffAt.sum hterm
  unfold invLap
  rw [show t6Psi0 φ p b S = fun y ↦ φ y + ∑ w ∈ S, sFn p b (‖mobius w y‖ ^ 2) from rfl,
    lap_add hφz hsum, lap_finset_sum S (fun w y ↦ sFn p b (‖mobius w y‖ ^ 2)) hterm, mul_add,
    Finset.mul_sum]
  have h : ∀ w ∈ S, (1 - ‖z‖ ^ 2) ^ 2 * lap (fun y ↦ sFn p b (‖mobius w y‖ ^ 2)) z =
      -((1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2)) := by
    intro w hw
    have := invLap_sFn_comp_mobius hp (hS hw) hz
    unfold invLap at this
    rw [this]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  ring

theorem t6_sum_discKernel_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ Γ) {z : ℂ} (hz : z ∈ 𝔻) :
    ∑ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * discProfile t₁ t₂ t₃ t₄ (‖mobius w z‖ ^ 2) ≤
      discKernelSum t₁ t₂ t₃ t₄ Γ z := by
  classical
  have hterm : ∀ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * discProfile t₁ t₂ t₃ t₄ (‖mobius w z‖ ^ 2) =
      discKernel t₁ t₂ t₃ t₄ (mobius z w) := by
    intro w hw
    have hlt := pseudoHyp_lt_one hz (hΓ.1 (hS hw))
    rw [t3a_discKernel_eq hlt]
    have e : ‖mobius z w‖ = ‖mobius w z‖ := pseudoHyp_comm z w
    rw [e]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_subtype_of_mem
    (fun w ↦ discKernel t₁ t₂ t₃ t₄ (mobius z w)) (p := (· ∈ Γ)) fun w hw ↦ hS hw]
  exact (summable_discKernel_comp_mobius hΓ h₃₄ (by linarith) h₄ hz).sum_le_tsum _
    fun w _ ↦ discKernel_nonneg h₁ h₁₂ h₂₃ h₃₄ h₄ _

theorem t6_measurable_psi0 {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {φ : ℂ → ℝ}
    (hφm : Measurable φ) (S : Finset ℂ) : Measurable (t6Psi0 φ p b S) := by
  change Measurable fun z ↦ φ z + ∑ w ∈ S, sFn p b (‖mobius w z‖ ^ 2)
  refine hφm.add (Finset.measurable_sum S fun w _ ↦ ?_)
  have hm : Measurable (mobius w) := by unfold mobius; fun_prop
  exact hp.contDiff_sFn.continuous.measurable.comp (hm.norm.pow_const 2)

/-- The invariant Laplacian of `ψ₀` keeps the margin `δ` (the sum over `S` is at most the sum over
`Γ`). -/
theorem t6_invLap_psi0_ge {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {t₁ t₂ t₃ t₄ δ : ℝ}
    (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    (hker : ∀ z ∈ 𝔻, discKernelSum t₁ t₂ t₃ t₄ Γ z ≤ invLap φ z - δ)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ Γ) {z : ℂ} (hz : z ∈ 𝔻) :
    δ ≤ invLap (t6Psi0 φ (discProfile t₁ t₂ t₃ t₄) t₄ S) z := by
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  rw [t6_invLap_psi0 hp hφ (hS.trans hΓ.1) hz]
  linarith [t6_sum_discKernel_le hΓ h₁ h₁₂ h₂₃ h₃₄ h₄ hS hz, hker z hz]

theorem t6_lap_ge_of_invLap_ge {ψ : ℂ → ℝ} {δ : ℝ} {z : ℂ} (hz : z ∈ 𝔻)
    (h : δ ≤ invLap ψ z) : δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ lap ψ z := by
  have hz2 := one_sub_normSq_pos hz
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h

/-- Lower bound for `η = min((1 - |z|) Δψ₀, 1/(1 - |z|))`. -/
theorem t6_eta_ge {δ L : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ 𝔻)
    (hL : δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ L) :
    min (δ / 4) 1 / (1 - ‖z‖) ≤ min ((1 - ‖z‖) * L) (1 / (1 - ‖z‖)) := by
  have hr := norm_lt_one_of_mem_disc hz
  have hr0 := norm_nonneg z
  set r := ‖z‖
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  refine le_min ?_ ?_
  · calc min (δ / 4) 1 / (1 - r) ≤ δ / 4 / (1 - r) := by gcongr; exact min_le_left _ _
      _ = (1 - r) * (δ / (4 * (1 - r) ^ 2)) := by field_simp
      _ ≤ (1 - r) * (δ / (1 - r ^ 2) ^ 2) := by
          gcongr
          have : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
          nlinarith
      _ ≤ (1 - r) * L := by gcongr
  · gcongr; exact min_le_right _ _

/-- Away from `S`, the singular part `∑_{w ∈ S} wFn(φ_w)` is bounded below uniformly in `S ⊆ Γ`. -/
theorem t6_exists_sum_wFn_ge (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ Γ → ∀ z ∈ 𝔻, (∀ w ∈ S, η ≤ pseudoHyp w z) →
      -C ≤ ∑ w ∈ S, wFn p b (mobius w z) := by
  classical
  obtain ⟨CW, hCW⟩ := hp.exists_wFn_ge hη
  have hR1 := t3a_sqrt_lt_one hb1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hR1
  refine ⟨N * |CW|, fun S hS z hz hfar ↦ ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ pseudoHyp z w < Real.sqrt b)]
  have h0 : ∑ w ∈ S with ¬pseudoHyp z w < Real.sqrt b, wFn p b (mobius w z) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Finset.mem_filter, not_lt] at hw
    apply hp.wFn_eq_zero
    have h1 : Real.sqrt b ≤ ‖mobius w z‖ := by
      have := hw.2
      rw [pseudoHyp_comm] at this
      exact this
    calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hp.pos.le).symm
      _ ≤ ‖mobius w z‖ ^ 2 := by gcongr
  rw [h0, add_zero]
  set T := S.filter fun w ↦ pseudoHyp z w < Real.sqrt b with hT
  have hcard : (T.card : ℝ) ≤ N := by
    have hsub : (↑T : Set ℂ) ⊆ {w ∈ Γ | pseudoHyp z w < Real.sqrt b} := by
      intro w hw
      rw [hT, Finset.coe_filter] at hw
      exact ⟨hS hw.1, hw.2⟩
    have := Set.ncard_le_ncard hsub (hΓ.finite_pseudoBall hR1 z hz)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this.trans (hN z hz)
  have hlow : ∀ w ∈ T, -|CW| ≤ wFn p b (mobius w z) := by
    intro w hw
    have := hCW (mobius w z) (hfar w (Finset.mem_filter.1 hw).1)
    linarith [le_abs_self CW]
  have := Finset.card_nsmul_le_sum T (fun w ↦ wFn p b (mobius w z)) _ hlow
  rw [nsmul_eq_mul] at this
  have hCW0 := abs_nonneg CW
  nlinarith

end Weight

/-! ## Harmonic replacement: the polynomials `P_a` -/

/-- A function holomorphic on `B(0, 7/8)` is within `1/2` of an entire function (a Taylor
polynomial) on `B(0, 5/8)`. -/
theorem t6_exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (7 / 8))) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ y ∈ ball (0 : ℂ) (5 / 8), ‖T y - g y‖ < 1 / 2 := by
  have hR : (0 : ℝ≥0) < 3 / 4 := by norm_num
  have hcb : DifferentiableOn ℂ g (closedBall (0 : ℂ) ((3 / 4 : ℝ≥0) : ℝ)) :=
    hg.mono (closedBall_subset_ball (by norm_num))
  have hps := hcb.hasFPowerSeriesOnBall hR
  have hu := hps.tendstoUniformlyOn (r' := 5 / 8) (by
    rw [ENNReal.coe_lt_coe]
    rw [← NNReal.coe_lt_coe]
    norm_num)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu (1 / 2) (by norm_num)).exists
  set q := cauchyPowerSeries g 0 ((3 / 4 : ℝ≥0) : ℝ)
  refine ⟨fun y ↦ q.partialSum n y, ?_, fun y hy ↦ ?_⟩
  · have e : (fun y ↦ q.partialSum n y) = fun y ↦ ∑ k ∈ Finset.range n, y ^ k • q.coeff k := by
      funext y
      simp [FormalMultilinearSeries.partialSum]
    rw [e]
    fun_prop
  · have := hn y (by simpa using hy)
    rw [dist_eq_norm, zero_add] at this
    rw [norm_sub_rev]
    exact this

/-- `disc_local_holo_approx` with a constant depending only on the bound `M` for `|Δ̃φ|` and on
`s` (not on `φ`). -/
theorem t6_disc_local_holo_approx (M : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ φ : ℂ → ℝ, ContDiffOn ℝ 2 φ 𝔻 → (∀ z ∈ 𝔻, |invLap φ z| ≤ M) →
      ∀ w ∈ 𝔻, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < s} ∧ G w = 0 ∧
        ∀ z ∈ 𝔻, pseudoHyp w z < s → |φ z - φ w - 2 * (G z).re| ≤ C := by
  set R' : ℝ := (1 + s) / 2 with hR'_def
  have hsR' : s < R' := by rw [hR'_def]; linarith
  have hR'1 : R' < 1 := by rw [hR'_def]; linarith
  have hR'2 : 0 < 1 - R' ^ 2 := by nlinarith
  set M' : ℝ := M / (1 - R' ^ 2) ^ 2 with hM'_def
  refine ⟨16 * M' * s * R', fun φ hφ hM w hw ↦ ?_⟩
  have hball : ball (0 : ℂ) R' ⊆ 𝔻 := ball_subset_ball hR'1.le
  have hmobC : ContDiffOn ℝ 2 (mobius w) (ball (0 : ℂ) R') := fun z hz ↦
    (contDiffAt_mobius hw (hball hz)).contDiffWithinAt
  have hu : ContDiffOn ℝ 2 (φ ∘ mobius w) (ball (0 : ℂ) R') :=
    hφ.comp hmobC fun z hz ↦ mobius_mem_disc hw (hball hz)
  have hMu : ∀ z ∈ ball (0 : ℂ) R', |lap (φ ∘ mobius w) z| ≤ M' := by
    intro z hz
    have hzD := hball hz
    have hmz := mobius_mem_disc hw hzD
    have hinv := invLap_comp_mobius hw hzD (hφ.contDiffAt (isOpen_ball.mem_nhds hmz))
    unfold invLap at hinv
    have hz1 : ‖z‖ < R' := by simpa using hz
    have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_normSq_pos hzD
    have hle : 1 - R' ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have heq : lap (φ ∘ mobius w) z = invLap φ (mobius w z) / (1 - ‖z‖ ^ 2) ^ 2 := by
      rw [invLap, ← hinv]; field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 - ‖z‖ ^ 2) ^ 2), hM'_def]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hmz)
    calc |invLap φ (mobius w z)| / (1 - ‖z‖ ^ 2) ^ 2 ≤ M / (1 - ‖z‖ ^ 2) ^ 2 := by
          gcongr; exact hM _ hmz
      _ ≤ M / (1 - R' ^ 2) ^ 2 := by gcongr
  obtain ⟨G, hGd, hG0, hGb⟩ := exists_local_holo_approx (a := 0) hs hsR' hu hMu
  refine ⟨G ∘ mobius w, ?_, ?_, ?_⟩
  · refine hGd.comp ((differentiableOn_mobius hw).mono (sep_subset _ _)) ?_
    rintro z ⟨-, hz⟩
    simpa [pseudoHyp] using hz
  · simp [mobius_self, hG0]
  · intro z hz hzs
    have h := hGb (mobius w z) (by simpa [pseudoHyp] using hzs)
    simpa [Function.comp, mobius_mobius hw hz, mobius_zero] using h

/-- **Harmonic replacement** (blueprint §4, step 2): for each centre `a ∈ 𝔻` there is a function
`P_a = T ∘ φ_a` holomorphic on `𝔻` (with `T` a polynomial) such that `ψ - ψ(a) - 2 Re P_a` is
bounded on `Δ_ρ(a, 5/8)`, uniformly in `a` and in all weights `ψ` with `|Δ̃ψ| ≤ M`. -/
theorem t6_exists_P (M : ℝ) :
    ∃ K : ℝ, ∀ ψ : ℂ → ℝ, ContDiffOn ℝ 2 ψ 𝔻 → (∀ z ∈ 𝔻, |invLap ψ z| ≤ M) →
      ∀ a ∈ 𝔻, ∃ P : ℂ → ℂ, DifferentiableOn ℂ P 𝔻 ∧
        ∀ z ∈ 𝔻, pseudoHyp a z < 5 / 8 → |ψ z - ψ a - 2 * (P z).re| ≤ K := by
  obtain ⟨C, hC⟩ := t6_disc_local_holo_approx M (s := 7 / 8) (by norm_num) (by norm_num)
  refine ⟨C + 1, fun ψ hψ hM a ha ↦ ?_⟩
  obtain ⟨G, hGd, -, hGb⟩ := hC ψ hψ hM a ha
  have hball : ball (0 : ℂ) (7 / 8) ⊆ 𝔻 := ball_subset_ball (by norm_num)
  have hg : DifferentiableOn ℂ (fun y ↦ G (mobius a y)) (ball (0 : ℂ) (7 / 8)) := by
    refine hGd.comp ((differentiableOn_mobius ha).mono hball) fun y hy ↦ ?_
    have hyD := hball hy
    refine ⟨mobius_mem_disc ha hyD, ?_⟩
    change ‖mobius a (mobius a y)‖ < 7 / 8
    rw [mobius_mobius ha hyD]
    simpa using hy
  obtain ⟨T, hTd, hT⟩ := t6_exists_poly_approx hg
  refine ⟨fun z ↦ T (mobius a z), hTd.comp_differentiableOn (differentiableOn_mobius ha),
    fun z hz hza ↦ ?_⟩
  have hy : mobius a z ∈ ball (0 : ℂ) (5 / 8) := by
    rw [mem_ball, dist_zero_right]
    exact hza
  have h1 := hT _ hy
  rw [mobius_mobius ha hz] at h1
  have h2 := hGb z hz (by linarith)
  have h3 : |(T (mobius a z)).re - (G z).re| ≤ 1 / 2 := by
    rw [← sub_re]
    exact (abs_re_le_norm _).trans h1.le
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ## The uniform estimate from Theorem G -/

theorem t6_isCanonicalSol_congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} {u f f' : ℂ → ℂ}
    (h : IsCanonicalSol Ω ψ u f) (hf : EqOn f f' Ω) : IsCanonicalSol Ω ψ u f' :=
  ⟨h.1.congr hΩ hf, h.2⟩

theorem t6_contDiffOn_re {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P 𝔻) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ (P z).re) 𝔻 :=
  reCLM.contDiff.comp_contDiffOn ((hP.contDiffOn isOpen_ball).restrict_scalars ℝ)

theorem t6_lap_sub_re {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiffOn ℝ 2 ψ₀ 𝔻) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    lap (fun w ↦ ψ₀ w - 2 * (P w).re) z = lap ψ₀ z := by
  have hn := isOpen_ball.mem_nhds hz
  have hre : ContDiffAt ℝ 2 (fun w ↦ (P w).re) z :=
    ((t6_contDiffOn_re hP).contDiffAt hn).of_le (by simp)
  have hre2 : ContDiffAt ℝ 2 (fun w ↦ 2 * (P w).re) z := contDiffAt_const.mul hre
  rw [lap_sub (hψ₀.contDiffAt hn) hre2, lap_const_mul 2 hre]
  have hh := (hP.analyticAt hn).harmonicAt_re
  have h0 : lap (fun w ↦ (P w).re) z = 0 := by
    unfold lap
    rw [hh.2.self_of_nhds]
    simp
  rw [h0]
  ring

/-- Applying Theorem G to the twisted canonical solutions `u e^{-P_a}` (blueprint §4, step 2):
for a smooth strictly subharmonic weight `ψ` having harmonic replacements `P_a` with error `K`,
the canonical solution satisfies `|u| e^{-ψ/2} ≤ C B` a.e., with `C` depending only on `K`. -/
theorem t6_ae_bound (hG : TheoremG) (K : ℝ) :
    ∃ C : ℝ, ∀ ψ : ℂ → ℝ, ContDiffOn ℝ 2 ψ 𝔻 → (∀ z ∈ 𝔻, 0 < lap ψ z) →
      (∀ a ∈ 𝔻, ∃ P : ℂ → ℂ, DifferentiableOn ℂ P 𝔻 ∧
        ∀ z ∈ 𝔻, pseudoHyp a z < 5 / 8 → |ψ z - ψ a - 2 * (P z).re| ≤ K) →
      ∀ (g u : ℂ → ℂ) (B : ℝ) (L : Set ℂ), ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 → IsCompact L → L ⊆ 𝔻 →
      (∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L) →
      (∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ z / 2) ≤
        B * min ((1 - ‖z‖) * lap ψ z) (1 / (1 - ‖z‖))) →
      IsCanonicalSol 𝔻 ψ u g →
      ∀ᵐ z ∂(volume.restrict 𝔻), ‖u z‖ * Real.exp (-ψ z / 2) ≤ C * B := by
  obtain ⟨CG, hCG⟩ := hG
  refine ⟨CG * Real.exp K, fun ψ hψ hlap hP g u B L hg hL hLD hgL hprem hcan ↦ ?_⟩
  refine t6_ae_of_forall_pseudoBall (r := 1 / 8) (by norm_num) fun a ha ↦ ?_
  obtain ⟨P, hPd, hPb⟩ := hP a ha
  set ψ₁ : ℂ → ℝ := fun z ↦ ψ z - 2 * (P z).re with hψ₁_def
  have hcan' : IsCanonicalSol 𝔻 ψ₁ (fun z ↦ u z * Complex.exp (-P z))
      (fun z ↦ g z * Complex.exp (-P z)) := hcan.twist isOpen_ball hPd
  set F : ℂ → ℂ := 𝔻.indicator (fun z ↦ g z * Complex.exp (-P z)) with hF_def
  have hFeq : EqOn (fun z ↦ g z * Complex.exp (-P z)) F 𝔻 := fun z hz ↦
    (indicator_of_mem hz (fun z ↦ g z * Complex.exp (-P z))).symm
  have hcanF := t6_isCanonicalSol_congr isOpen_ball hcan' hFeq
  have hψ₁ : ContDiffOn ℝ 2 ψ₁ 𝔻 :=
    hψ.sub (contDiffOn_const.mul ((t6_contDiffOn_re hPd).of_le (by simp)))
  have hlap₁ : ∀ z ∈ 𝔻, lap ψ₁ z = lap ψ z := fun z hz ↦ t6_lap_sub_re hψ hPd hz
  -- smoothness and support of the twisted data
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ Complex.exp (-P z)) 𝔻 :=
    (((hPd.contDiffOn isOpen_ball).restrict_scalars ℝ).neg).cexp
  have hsupp : Function.support F ⊆ L := by
    intro z hz
    rw [hF_def, support_indicator] at hz
    refine hgL z hz.1 fun h0 ↦ hz.2 ?_
    simp [h0]
  have htL : tsupport F ⊆ L := closure_minimal hsupp hL.isClosed
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball ((hg.mul hexp).congr fun z hz ↦
      (hFeq hz).symm) (htL.trans hLD)
  have hFc : HasCompactSupport F := hL.of_isClosed_subset (isClosed_tsupport _) htL
  have hprem₁ : ∀ z ∈ 𝔻, ‖F z‖ * Real.exp (-ψ₁ z / 2) ≤
      B * min ((1 - ‖z‖) * lap ψ₁ z) (1 / (1 - ‖z‖)) := by
    intro z hz
    rw [hlap₁ z hz, ← hFeq hz]
    have e : ‖g z * Complex.exp (-P z)‖ * Real.exp (-ψ₁ z / 2) =
        ‖g z‖ * Real.exp (-ψ z / 2) := by
      rw [hψ₁_def, norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    exact hprem z hz
  have hGa := hCG ψ₁ hψ₁ (fun z hz ↦ (hlap₁ z hz) ▸ hlap z hz) F _ B hFs hFc
    (htL.trans hLD) hprem₁ hcanF
  filter_upwards [hGa, ae_restrict_mem measurableSet_ball] with z hz hzD hza
  set s := supPseudo ψ₁ z with hs_def
  have hsup : s ≤ ψ a + K := by
    rw [hs_def]
    unfold supPseudo
    have : Nonempty {ζ : ℂ // ζ ∈ 𝔻 ∧ pseudoHyp z ζ < 1 / 2} :=
      ⟨⟨z, hzD, by rw [pseudoHyp_self]; norm_num⟩⟩
    refine ciSup_le fun ζ ↦ ?_
    have hζD := ζ.2.1
    have hzζ := ζ.2.2
    have haζ : pseudoHyp a ζ < 5 / 8 := by
      have := pseudoHyp_triangle ha hzD hζD
      linarith
    have h2 := hPb ζ hζD haζ
    rw [abs_le] at h2
    simp only [hψ₁_def]
    linarith [h2.1]
  have hPz := hPb z hzD (by linarith)
  rw [abs_le] at hPz
  have hE : (P z).re + s / 2 - ψ z / 2 ≤ K := by linarith [hPz.1]
  have hX0 : 0 ≤ ‖u z * Complex.exp (-P z)‖ * Real.exp (-s / 2) := by positivity
  have heq : ‖u z‖ * Real.exp (-ψ z / 2) =
      (‖u z * Complex.exp (-P z)‖ * Real.exp (-s / 2)) *
        Real.exp ((P z).re + s / 2 - ψ z / 2) := by
    rw [norm_mul, Complex.norm_exp, neg_re, mul_assoc, mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  calc (‖u z * Complex.exp (-P z)‖ * Real.exp (-s / 2)) * Real.exp ((P z).re + s / 2 - ψ z / 2)
      ≤ (CG * B) * Real.exp K :=
        mul_le_mul hz (Real.exp_le_exp.2 hE) (by positivity) (hX0.trans hz)
    _ = CG * Real.exp K * B := by ring

/-! ## The glued interpolant `f_S` -/

section Glue

variable {Γ : Set ℂ} {ε₀ : ℝ} {χc : ℂ → ℂ} {G : ℂ → ℂ → ℂ} {c : ℂ → ℂ}

theorem t6_contDiffAt_mobius_top {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mobius a) z :=
  ((Complex.analyticAt_iff_eventually_differentiableAt.2
    (eventually_differentiableAt_mobius ha hz)).contDiffAt).restrict_scalars ℝ

/-- The glued interpolant is smooth on `𝔻`. -/
theorem t6_contDiffOn_glue (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (t3aGlue Γ χc G c) 𝔻 := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : ∃ w ∈ Γ, pseudoHyp w z < ε₀
  · obtain ⟨w, hw, hzw⟩ := h
    have hwD := hΓD hw
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ χc (mobius w y)) z :=
      hχs.contDiffAt.comp z (t6_contDiffAt_mobius_top hwD hz)
    have hd : DifferentiableOn ℂ (fun y ↦ c w * Complex.exp (G w y))
        {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
      (differentiableOn_const (c w)).mul (hGd w hw).cexp
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ c w * Complex.exp (G w y)) z :=
      ((hd.contDiffOn (t3a_isOpen_pseudoBall hwD ε₀)).contDiffAt
        (t3a_pseudoBall_mem_nhds hwD hz hzw)).restrict_scalars ℝ
    exact (h1.mul h2).congr_of_eventuallyEq (t3a_glue_eventuallyEq_of_mem hΓD hsep hχ0 hw hz hzw)
  · push Not at h
    exact contDiffAt_const.congr_of_eventuallyEq (t3a_glue_eventuallyEq_zero hΓD hε₀ hχ0 hz h)

theorem t6_contDiffOn_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) : ContDiffOn ℝ (⊤ : ℕ∞) (dbar f) Ω := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ fderiv ℝ f z) Ω :=
    hf.fderiv_of_isOpen hΩ (by exact_mod_cast le_top)
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ fderiv ℝ f z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ fderiv ℝ f z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))

/-- A finite union of closed pseudo-hyperbolic discs is a compact subset of `𝔻`. -/
theorem t6_exists_compact {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ 𝔻) {s : ℝ} (hs1 : s < 1) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ 𝔻 ∧ ∀ z ∈ 𝔻, ∀ w ∈ S, pseudoHyp w z < s → z ∈ L := by
  refine ⟨⋃ w ∈ S, mobius w '' closedBall 0 s, S.isCompact_biUnion fun w hw ↦ ?_, ?_, ?_⟩
  · exact (isCompact_closedBall 0 s).image_of_continuousOn
      ((differentiableOn_mobius (hS hw)).continuousOn.mono (closedBall_subset_ball hs1))
  · intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨w, hw, y, hy, rfl⟩ := hz
    exact mobius_mem_disc (hS hw) (closedBall_subset_ball hs1 hy)
  · intro z hz w hw hzw
    simp only [mem_iUnion]
    refine ⟨w, hw, mobius w z, ?_, mobius_mobius (hS hw) hz⟩
    rw [mem_closedBall, dist_zero_right]
    exact hzw.le

theorem t6_sep_mono {S : Finset ℂ} (hSΓ : (↑S : Set ℂ) ⊆ Γ)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) :
    ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ pseudoHyp v w :=
  fun v hv w hw ↦ hsep v (hSΓ hv) w (hSΓ hw)

/-- Uniform bound for the glued interpolant: `|f_S| e^{-φ/2} ≤ e^{K/2} D`. -/
theorem t6_glue_bound (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) (hχb : ∀ z, ‖χc z‖ ≤ 1) {φ : ℂ → ℝ} {K : ℝ}
    (hGb : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2)
    {z : ℂ} (hz : z ∈ 𝔻) :
    ‖t3aGlue Γ χc G c z‖ * Real.exp (-φ z / 2) ≤ Real.exp (K / 2) * D := by
  by_cases h : ∃ w ∈ Γ, pseudoHyp w z < ε₀
  · obtain ⟨w, hw, hzw⟩ := h
    refine t6_mul_exp_half_le_of_sq_le (norm_nonneg _) (by positivity) ?_
    refine (t3a_glue_bound hΓD hsep hχ0 hχb hGb hw hz hzw).trans ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    have : (↑(2 : ℕ) : ℝ) * (K / 2) = K := by push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hD w hw) (Real.exp_pos K).le
  · push Not at h
    rw [t3a_glue_eq_zero_of_far hχ0 fun w hw ↦ by linarith [h w hw], norm_zero, zero_mul]
    positivity

/-- **Premise of Theorem G** (blueprint §4, step 1): `|∂̄f_S| e^{-ψ_S/2} ≲ D / (1 - |z|²)`,
uniformly in `S ⊆ Γ`. -/
theorem t6_dbar_glue_bound (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) {S : Finset ℂ}
    (hSΓ : (↑S : Set ℂ) ⊆ Γ) (hε₀ : 0 < ε₀)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {Cχ : ℝ}
    (hCχ : ∀ z, ‖dbar χc z‖ ≤ Cχ) {φ : ℂ → ℝ} {K : ℝ}
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀})
    (hGb : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K)
    {p : ℝ → ℝ} {b C₂ : ℝ}
    (hC₂ : ∀ z ∈ 𝔻, (∀ w ∈ S, ε₀ / 2 ≤ pseudoHyp w z) → -C₂ ≤ ∑ w ∈ S, wFn p b (mobius w z))
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2)
    {z : ℂ} (hz : z ∈ 𝔻) :
    ‖dbar (t3aGlue ↑S χc G c) z‖ * Real.exp (-t3aWeight φ ↑S p b z / 2) ≤
      Cχ * Real.exp ((K + C₂) / 2) * D / (1 - ‖z‖ ^ 2) := by
  have hz2 := one_sub_normSq_pos hz
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hSD : (↑S : Set ℂ) ⊆ 𝔻 := hSΓ.trans hΓD
  have hsepS := t6_sep_mono hSΓ hsep
  have hGdS : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    fun w hw ↦ hGd w (hSΓ hw)
  have hGbS : ∀ w ∈ (↑S : Set ℂ), ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ →
      |φ z - φ w - 2 * (G w z).re| ≤ K := fun w hw ↦ hGb w (hSΓ hw)
  by_cases h0 : dbar (t3aGlue ↑S χc G c) z = 0
  · rw [h0, norm_zero, zero_mul]
    positivity
  obtain ⟨w, hw, hw1, hw2⟩ := t3a_dbar_glue_ne_zero hSD hε₀ hsepS hχ1 hχ0 hGdS hz h0
  have hall : ∀ v ∈ S, ε₀ / 2 ≤ pseudoHyp v z := by
    intro v hv
    by_cases hvw : v = w
    · rw [hvw]; exact hw1
    · have := t3a_lt_pseudoHyp_of_sep hSD hsepS hw hv hvw hz hw2
      linarith
  have hψ : φ z - C₂ ≤ t3aWeight φ ↑S p b z := by
    rw [t6_weight_eq_sum]
    linarith [hC₂ z hz hall]
  have hb := t3a_dbar_glue_bound hSD hsepS hχs hχ0 hCχ hGdS hGbS hw hz hw2 (c := c) (φ := φ)
  refine t6_mul_exp_half_le_of_sq_le (norm_nonneg _) (by positivity) ?_
  have hexp : Real.exp (-t3aWeight φ ↑S p b z) ≤ Real.exp C₂ * Real.exp (-φ z) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e : (Cχ * Real.exp ((K + C₂) / 2) * D / (1 - ‖z‖ ^ 2)) ^ 2 =
      Real.exp C₂ * (Cχ ^ 2 * Real.exp K * D ^ 2 / (1 - ‖z‖ ^ 2) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul]
    have : (↑(2 : ℕ) : ℝ) * ((K + C₂) / 2) = K + C₂ := by push_cast; ring
    rw [this, Real.exp_add]
    ring
  rw [e]
  calc ‖dbar (t3aGlue ↑S χc G c) z‖ ^ 2 * Real.exp (-t3aWeight φ ↑S p b z)
      ≤ ‖dbar (t3aGlue ↑S χc G c) z‖ ^ 2 * (Real.exp C₂ * Real.exp (-φ z)) := by gcongr
    _ = Real.exp C₂ * (‖dbar (t3aGlue ↑S χc G c) z‖ ^ 2 * Real.exp (-φ z)) := by ring
    _ ≤ Real.exp C₂ * (Cχ ^ 2 * Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) /
          (1 - ‖z‖ ^ 2) ^ 2) := by gcongr
    _ ≤ Real.exp C₂ * (Cχ ^ 2 * Real.exp K * D ^ 2 / (1 - ‖z‖ ^ 2) ^ 2) := by
        gcongr
        exact hD w (hSΓ hw)

end Glue

/-! ## Dividing out the nodes: the finite Blaschke product -/

section Blaschke

variable {S : Finset ℂ}

/-- The finite Blaschke product `B_S(z) = ∏_{s ∈ S} φ_s(z)`. -/
def t6Blaschke (S : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ s ∈ S, mobius s z

theorem t6_differentiableOn_blaschke (hS : (↑S : Set ℂ) ⊆ 𝔻) :
    DifferentiableOn ℂ (t6Blaschke S) 𝔻 :=
  DifferentiableOn.fun_finsetProd fun _ hs ↦ differentiableOn_mobius (hS hs)

theorem t6_blaschke_eq_zero {s : ℂ} (hs : s ∈ S) : t6Blaschke S s = 0 :=
  Finset.prod_eq_zero hs (mobius_self s)

theorem t6_blaschke_ne_zero (hS : (↑S : Set ℂ) ⊆ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) (hzS : z ∉ S) :
    t6Blaschke S z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hs ↦ t3a_mobius_ne_zero (hS hs) hz fun h ↦ hzS (h ▸ hs)

/-- `|B_S| e^{ψ₀/2} = e^{ψ_S/2}` off `S`, with `ψ_S = ψ₀ + ∑_{s ∈ S} log |φ_s|²`. -/
theorem t6_norm_blaschke_mul_exp (hS : (↑S : Set ℂ) ⊆ 𝔻) (ψ₀ : ℂ → ℝ) {z : ℂ} (hz : z ∈ 𝔻)
    (hzS : z ∉ S) :
    ‖t6Blaschke S z‖ * Real.exp (ψ₀ z / 2) = Real.exp (logPoleWeightDisc ψ₀ S z / 2) := by
  unfold logPoleWeightDisc t6Blaschke
  rw [norm_prod, add_div, Real.exp_add, Finset.sum_div, Real.exp_sum, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hpos : 0 < ‖mobius s z‖ :=
    norm_pos_iff.2 (t3a_mobius_ne_zero (hS hs) hz fun h ↦ hzS (h ▸ hs))
  rw [Real.log_pow]
  push_cast
  rw [show 2 * Real.log ‖mobius s z‖ / 2 = Real.log ‖mobius s z‖ by ring, Real.exp_log hpos]

/-- Dividing a smooth function vanishing near `S` by `B_S` keeps it smooth on `𝔻`. -/
theorem t6_contDiffOn_div_blaschke (hS : (↑S : Set ℂ) ⊆ 𝔻) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f 𝔻) (hf0 : ∀ s ∈ S, ∀ᶠ z in 𝓝 s, f z = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ f z / t6Blaschke S z) 𝔻 := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hzS : z ∈ S
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((hf0 z hzS).mono fun y hy ↦ by simp [hy])
  · have hB : ContDiffAt ℝ (⊤ : ℕ∞) (t6Blaschke S) z :=
      (((t6_differentiableOn_blaschke hS).contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    have hBi := hB.inv (t6_blaschke_ne_zero hS hz hzS)
    exact ((hf.contDiffAt (isOpen_ball.mem_nhds hz)).mul hBi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])

end Blaschke

/-! ## Weak solutions: products with holomorphic functions, values at the nodes -/

/-- Multiplying a weak solution of `∂̄u = f` by a holomorphic `E` gives a weak solution of
`∂̄(uE) = fE`. -/
theorem t6_isWeakDbarSol_mul_holo {Ω : Set ℂ} (hΩ : IsOpen Ω) {u f E : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u f) (hEd : DifferentiableOn ℂ E Ω) :
    IsWeakDbarSol Ω (fun z ↦ u z * E z) (fun z ↦ f z * E z) := by
  have hEc : ContinuousOn E Ω := hEd.continuousOn
  have hEs : ContDiffOn ℝ (⊤ : ℕ∞) E Ω :=
    (hEd.contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hΩ).restrict_scalars ℝ
  refine ⟨h.1.mul_continuousOn hEc hΩ.isLocallyClosed,
    h.2.1.mul_continuousOn hEc hΩ.isLocallyClosed, fun α hα hc hs ↦ ?_⟩
  set β : ℂ → ℂ := fun z ↦ E z * α z with hβdef
  have hβs : tsupport β ⊆ tsupport α := tsupport_mul_subset_right
  have hβ : ContDiff ℝ (⊤ : ℕ∞) β :=
    contDiff_of_contDiffOn_of_tsupport_subset hΩ (hEs.mul hα.contDiffOn) (hβs.trans hs)
  have hβc : HasCompactSupport β := hc.mul_left
  have key := h.2.2 β hβ hβc (hβs.trans hs)
  have hdβ : ∀ z, dbar β z = E z * dbar α z := by
    intro z
    by_cases hz : z ∈ Ω
    · have h1 : DifferentiableAt ℂ E z := hEd.differentiableAt (hΩ.mem_nhds hz)
      have h2 : DifferentiableAt ℝ α z := (hα.differentiable (by simp)) z
      rw [hβdef, dbar_mul (h1.restrictScalars ℝ) h2, dbar_eq_zero_of_differentiableAt h1]
      ring
    · have hzα : z ∉ tsupport α := fun h' ↦ hz (hs h')
      rw [dbar_eq_zero_of_notMem_tsupport hzα,
        dbar_eq_zero_of_notMem_tsupport (fun h' ↦ hzα (hβs h'))]
      ring
  calc ∫ z, u z * E z * dbar α z = ∫ z, u z * dbar β z := by
        congr 1; ext z; rw [hdβ]; ring
    _ = -∫ z, f z * β z := key
    _ = -∫ z, f z * E z * α z := by
        congr 2; ext z; simp only [hβdef]; ring

/-- **Value at a node** (blueprint §4, step 6): if `W` is weakly holomorphic near `s`, `B(s) = 0`
and `f − W B = H` a.e. near `s` with `f, B, H` continuous, then `H(s) = f(s)`. -/
theorem t6_eq_at_node {s : ℂ} {r : ℝ} (hr : 0 < r) {W f Bl H : ℂ → ℂ}
    (hW : IsWeakDbarSol (ball s r) W 0) (hf : ContinuousOn f (ball s r))
    (hBl : ContinuousOn Bl (ball s r)) (hBs : Bl s = 0) (hH : ContinuousOn H (ball s r))
    (hae : ∀ᵐ z ∂(volume.restrict (ball s r)), f z - W z * Bl z = H z) : H s = f s := by
  obtain ⟨V, hVd, hVae⟩ := hW.exists_holomorphic isOpen_ball
  have hcont : ContinuousOn (fun z ↦ ‖H z - (f z - V z * Bl z)‖) (ball s r) :=
    (hH.sub (hf.sub (hVd.continuousOn.mul hBl))).norm
  have h0 := t6_le_of_ae_le_on isOpen_ball hcont (A := 0) (by
    filter_upwards [hae, hVae] with z h1 h2
    rw [← h1, ← h2]
    simp)
  have := h0 s (mem_ball_self hr)
  rw [hBs, mul_zero, sub_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- `∫_𝔻 |g|² e^{-ψ} (1 - |z|²) < ∞` for `g` supported in a compact subset of `𝔻` with
`|g| e^{-ψ/2} ≤ A / (1 - |z|²)`. -/
theorem t6_lintegral_lt_top {ψ : ℂ → ℝ} {g : ℂ → ℂ} {A : ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hLD : L ⊆ 𝔻) (hgL : ∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L)
    (hgb : ∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ z / 2) ≤ A / (1 - ‖z‖ ^ 2)) :
    ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞ := by
  have hcL : ContinuousOn (fun z : ℂ ↦ 1 / (1 - ‖z‖ ^ 2)) L :=
    continuousOn_const.div (continuous_const.sub (continuous_norm.pow 2)).continuousOn
      fun z hz ↦ (one_sub_normSq_pos (hLD hz)).ne'
  obtain ⟨R, hR⟩ := hL.exists_bound_of_continuousOn hcL
  set R' := max R 0
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
    (g := fun _ ↦ ENNReal.ofReal (A ^ 2 * R')) fun z hz ↦ ?_) ?_
  · apply ENNReal.ofReal_le_ofReal
    have hz2 := one_sub_normSq_pos hz
    by_cases h0 : g z = 0
    · rw [h0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hzL := hgL z hz h0
      have h1 := t6_sq_le_of_mul_exp_half_le (norm_nonneg _) (hgb z hz)
      have h2 : 1 / (1 - ‖z‖ ^ 2) ≤ R' := by
        have := hR z hzL
        rw [Real.norm_eq_abs] at this
        exact (le_abs_self _).trans (this.trans (le_max_left _ _))
      calc ‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)
          ≤ (A / (1 - ‖z‖ ^ 2)) ^ 2 * (1 - ‖z‖ ^ 2) := by gcongr
        _ = A ^ 2 * (1 / (1 - ‖z‖ ^ 2)) := by field_simp
        _ ≤ A ^ 2 * R' := by gcongr
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-! ## The finite step -/

/-- Properties of the glued interpolant `f_S`. -/
theorem t6_glue_props {S : Finset ℂ} {ε₀ : ℝ} {χc : ℂ → ℂ} {G : ℂ → ℂ → ℂ} (c : ℂ → ℂ)
    (hSD : (↑S : Set ℂ) ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsepS : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGdS : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀})
    (hG0S : ∀ w ∈ (↑S : Set ℂ), G w w = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (t3aGlue (↑S) χc G c) 𝔻 ∧
      (∀ w ∈ S, t3aGlue (↑S) χc G c w = c w) ∧
      (∀ w ∈ (↑S : Set ℂ),
        DifferentiableOn ℂ (t3aGlue (↑S) χc G c) {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2}) ∧
      ∀ s ∈ S, ∀ᶠ z in 𝓝 s, dbar (t3aGlue (↑S) χc G c) z = 0 := by
  refine ⟨t6_contDiffOn_glue hSD hε₀ hsepS hχs hχ0 hGdS,
    fun w hw ↦ t3a_glue_apply_of_mem hSD hε₀ hsepS hχ1 hχ0 hG0S hw,
    fun w hw ↦ t3a_differentiableOn_glue hSD hε₀ hsepS hχ1 hχ0 hGdS hw, fun s hs ↦ ?_⟩
  have hsD := hSD hs
  exact Filter.eventually_of_mem
    (t3a_pseudoBall_mem_nhds hsD hsD (by rw [pseudoHyp_self]; positivity)) fun y hy ↦
      dbar_eq_zero_of_differentiableAt
        ((t3a_differentiableOn_glue hSD hε₀ hsepS hχ1 hχ0 hGdS hs).differentiableAt
          (t3a_pseudoBall_mem_nhds hsD hy.1 hy.2))

/-- The data `g = ∂̄f / B_S`: smooth, and supported in a compact subset of `𝔻`. -/
theorem t6_g_props {S : Finset ℂ} {ε₀ : ℝ} {χc : ℂ → ℂ} {G : ℂ → ℂ → ℂ} {c : ℂ → ℂ}
    (hSD : (↑S : Set ℂ) ⊆ 𝔻) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsepS : ∀ v ∈ (↑S : Set ℂ), ∀ w ∈ (↑S : Set ℂ), v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGdS : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀})
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (t3aGlue (↑S) χc G c) 𝔻)
    (hdf0 : ∀ s ∈ S, ∀ᶠ z in 𝓝 s, dbar (t3aGlue (↑S) χc G c) z = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ dbar (t3aGlue (↑S) χc G c) z / t6Blaschke S z) 𝔻 ∧
      ∃ L : Set ℂ, IsCompact L ∧ L ⊆ 𝔻 ∧ ∀ z ∈ 𝔻,
        dbar (t3aGlue (↑S) χc G c) z / t6Blaschke S z ≠ 0 → z ∈ L := by
  refine ⟨t6_contDiffOn_div_blaschke hSD (t6_contDiffOn_dbar isOpen_ball hfs) hdf0, ?_⟩
  obtain ⟨L, hL, hLD, hLmem⟩ := t6_exists_compact hSD hε₀1
  refine ⟨L, hL, hLD, fun z hz h0 ↦ ?_⟩
  have h0' : dbar (t3aGlue (↑S) χc G c) z ≠ 0 := fun h ↦ h0 (by simp [h])
  obtain ⟨w, hw, -, hw2⟩ := t3a_dbar_glue_ne_zero hSD hε₀ hsepS hχ1 hχ0 hGdS hz h0'
  exact hLmem z hz w hw hw2

/-- The bound `invLap ψ₀ ≤ M` for the weight `ψ₀ = φ - ∑ s ∈ S, S_p ∘ φ_s`. -/
theorem t6_invLap_psi0_le {φ : ℂ → ℝ} {p : ℝ → ℝ} {t₄ M : ℝ} {S : Finset ℂ}
    (hp : IsProfile p t₄) (hφ : ContDiffOn ℝ 2 φ 𝔻) (hSD : (↑S : Set ℂ) ⊆ 𝔻)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (t6Psi0 φ p t₄ S) z ≤ M := by
  rw [t6_invLap_psi0 hp hφ hSD hz]
  have : 0 ≤ ∑ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (sq_nonneg _) (hp.nonneg _)
  linarith [hM z hz]

/-- The canonical solution of the `∂̄`-problem on the disc for the smooth weight `ψ₀`. -/
theorem t6_canonical_W {δ A : ℝ} {ψ₀ : ℂ → ℝ} {g : ℂ → ℂ} {L : Set ℂ} (hδ : 0 < δ)
    (hψ₀s : ContDiffOn ℝ 2 ψ₀ 𝔻) (hψ₀inv : ∀ z ∈ 𝔻, δ ≤ invLap ψ₀ z)
    (hψ₀m : Measurable ψ₀) (hgs : ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻) (hL : IsCompact L) (hLD : L ⊆ 𝔻)
    (hgL : ∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L)
    (hgb : ∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤ A / (1 - ‖z‖ ^ 2)) :
    ∃ W : ℂ → ℂ, IsCanonicalSol 𝔻 ψ₀ W g := by
  have hI := t6_lintegral_lt_top hL hLD hgL hgb
  obtain ⟨U, hU, hUsol⟩ := ohsawa_on isOpen_ball subset_rfl hδ hψ₀s hψ₀inv
    (hgs.continuousOn.aestronglyMeasurable measurableSet_ball) hI
  have hUfin' : ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ₀ z) / (1 - ‖z‖ ^ 2)) < ∞ :=
    hU.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
  have hUfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ₀ z)) < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun z hz ↦
      ENNReal.ofReal_le_ofReal ?_) hUfin'
    have hz2 := one_sub_normSq_pos hz
    have hz21 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [le_div_iff₀ hz2]
    exact mul_le_of_le_one_right (by positivity) hz21
  have hloc : ∀ Q ⊆ 𝔻, IsCompact Q → ∃ c > 0, ∀ z ∈ Q, c ≤ Real.exp (-ψ₀ z) := by
    intro Q hQD hQ
    obtain ⟨Φ, hΦ⟩ := hQ.exists_bound_of_continuousOn (hψ₀s.continuousOn.mono hQD)
    refine ⟨Real.exp (-Φ), Real.exp_pos _, fun z hz ↦ Real.exp_le_exp.2 ?_⟩
    have := hΦ z hz
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (ψ₀ z)]
  obtain ⟨W, hW, -⟩ := exists_canonicalSol isOpen_ball hψ₀m hloc hUsol
    hUsol.1.aestronglyMeasurable hUfin
  exact ⟨W, hW⟩

/-- The premise of Theorem G from the bound of `g` against `e^{-ψ₀/2}`. -/
theorem t6_premG {δ X u L : ℝ} {z : ℂ} (hδ : 0 < δ) (hz : z ∈ 𝔻)
    (hL : δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ L) (hX : 0 ≤ X) (hu : u ≤ X / (1 - ‖z‖ ^ 2)) :
    u ≤ (X / min (δ / 4) 1) * min ((1 - ‖z‖) * L) (1 / (1 - ‖z‖)) := by
  have hη := t6_eta_ge hδ hz hL
  have hr := norm_lt_one_of_mem_disc hz
  have hr2 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  calc u ≤ X / (1 - ‖z‖ ^ 2) := hu
    _ ≤ X / (1 - ‖z‖) := by gcongr
    _ = (X / min (δ / 4) 1) * (min (δ / 4) 1 / (1 - ‖z‖)) := by field_simp
    _ ≤ (X / min (δ / 4) 1) * min ((1 - ‖z‖) * L) (1 / (1 - ‖z‖)) := by gcongr

/-- `f - W B_S` is holomorphic if `W` solves `∂̄W = ∂̄f / B_S`. -/
theorem t6_exists_holo_diff {S : Finset ℂ} {f W g : ℂ → ℂ} (hSD : (↑S : Set ℂ) ⊆ 𝔻)
    (hg : ∀ z, g z = dbar f z / t6Blaschke S z) (hW : IsWeakDbarSol 𝔻 W g)
    (hBd : DifferentiableOn ℂ (t6Blaschke S) 𝔻) (hf1 : ContDiffOn ℝ 1 f 𝔻)
    (hdf0 : ∀ s ∈ S, ∀ᶠ z in 𝓝 s, dbar f z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H 𝔻 ∧
      ∀ᵐ z ∂(volume.restrict 𝔻), f z - W z * t6Blaschke S z = H z := by
  have hBW : IsWeakDbarSol 𝔻 (fun z ↦ W z * t6Blaschke S z) (dbar f) :=
    (t6_isWeakDbarSol_mul_holo isOpen_ball hW hBd).congr isOpen_ball fun z hz ↦ by
      change g z * t6Blaschke S z = dbar f z
      by_cases hzS : z ∈ S
      · rw [t6_blaschke_eq_zero hzS, mul_zero]
        exact ((hdf0 z hzS).self_of_nhds).symm
      · rw [hg z]
        exact div_mul_cancel₀ _ (t6_blaschke_ne_zero hSD hz hzS)
  have hsol0 : IsWeakDbarSol 𝔻 (fun z ↦ f z - W z * t6Blaschke S z) 0 :=
    ((isWeakDbarSol_of_contDiffOn isOpen_ball hf1).sub hBW).congr isOpen_ball fun z _ ↦ by simp
  exact hsol0.exists_holomorphic isOpen_ball


/-- The set of nodes of a subset of a disc-separated set is disc-separated. -/
theorem IsDiskSeparated.mono {Γ Γ' : Set ℂ} (hΓ : IsDiskSeparated Γ) (h : Γ' ⊆ Γ) :
    IsDiskSeparated Γ' :=
  ⟨h.trans hΓ.1, hΓ.2.imp fun _ he ↦ ⟨he.1, fun a ha b hb ↦ he.2 a (h ha) b (h hb)⟩⟩

/-- A separation constant `ε₀ < 1` for the pseudo-hyperbolic distance of a disc-separated set. -/
theorem t6_exists_eps {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w := by
  obtain ⟨-, εs, hεs, hsepε⟩ := hΓ
  refine ⟨min (εs / 2) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun v hv w hw hne ↦ ?_⟩
  exact le_trans (by linarith [min_le_left (εs / 2) (1 / 2)]) (hsepε v hv w hw hne)

/-- Choice of the local holomorphic approximants along `Γ`. -/
theorem t6_exists_local_G {φ : ℂ → ℝ} {Γ : Set ℂ} {ε₀ K : ℝ} (hΓD : Γ ⊆ 𝔻)
    (hK : ∀ w ∈ 𝔻, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < ε₀} ∧ G w = 0 ∧
      ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G z).re| ≤ K) :
    ∃ G : ℂ → ℂ → ℂ, (∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀}) ∧
      (∀ w ∈ Γ, G w w = 0) ∧
      ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K := by
  have hK' : ∀ w : ℂ, ∃ G : ℂ → ℂ, w ∈ 𝔻 →
      DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < ε₀} ∧ G w = 0 ∧
        ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G z).re| ≤ K := by
    intro w
    by_cases hw : w ∈ 𝔻
    · obtain ⟨G, hG⟩ := hK w hw
      exact ⟨G, fun _ ↦ hG⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose G hGs using hK'
  exact ⟨G, fun w hw ↦ (hGs w (hΓD hw)).1, fun w hw ↦ (hGs w (hΓD hw)).2.1,
    fun w hw ↦ (hGs w (hΓD hw)).2.2⟩

/-- `|g| e^{-ψ₀/2}` for `g = ∂̄f / B_S`, from the bound on `∂̄f` against `e^{-ψ/2}`. -/
theorem t6_norm_g_bound {S : Finset ℂ} {f Bl : ℂ → ℂ} {ψ₀ ψ : ℂ → ℝ} {z : ℂ} {X : ℝ}
    (hBS : z ∈ S → Bl z = 0)
    (hBe : z ∉ S → ‖Bl z‖ * Real.exp (ψ₀ z / 2) = Real.exp (ψ z / 2))
    (hdb : ‖dbar f z‖ * Real.exp (-ψ z / 2) ≤ X) (hX : 0 ≤ X) :
    ‖dbar f z / Bl z‖ * Real.exp (-ψ₀ z / 2) ≤ X := by
  by_cases hzS : z ∈ S
  · rw [hBS hzS, div_zero, norm_zero, zero_mul]
    exact hX
  · have h1 := hBe hzS
    have hB : ‖Bl z‖ = Real.exp (ψ z / 2) * Real.exp (-ψ₀ z / 2) := by
      rw [← h1, mul_assoc, ← Real.exp_add, show ψ₀ z / 2 + -ψ₀ z / 2 = 0 by ring,
        Real.exp_zero, mul_one]
    have e : ‖dbar f z / Bl z‖ * Real.exp (-ψ₀ z / 2) = ‖dbar f z‖ * Real.exp (-ψ z / 2) := by
      calc ‖dbar f z / Bl z‖ * Real.exp (-ψ₀ z / 2)
          = ‖dbar f z‖ / (Real.exp (ψ z / 2) * Real.exp (-ψ₀ z / 2)) *
              Real.exp (-ψ₀ z / 2) := by
            simp only [norm_div, hB]
        _ = ‖dbar f z‖ / Real.exp (ψ z / 2) := by field_simp
        _ = ‖dbar f z‖ * Real.exp (-ψ z / 2) := by
            rw [neg_div, Real.exp_neg, div_eq_mul_inv]
    rw [e]
    exact hdb

/-- The interpolant `H = f - W B_S` takes the value `f s` at the nodes `s ∈ S`. -/
theorem t6_interp_at_nodes {S : Finset ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hSD : (↑S : Set ℂ) ⊆ 𝔻)
    {f W Bl H g : ℂ → ℂ} (hg : ∀ z, g z = dbar f z / Bl z) (hW : IsWeakDbarSol 𝔻 W g)
    (hf1 : ContDiffOn ℝ 1 f 𝔻) (hBd : DifferentiableOn ℂ Bl 𝔻)
    (hfd : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ f {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2})
    (hBS : ∀ s ∈ S, Bl s = 0) (hHd : DifferentiableOn ℂ H 𝔻)
    (hHae : ∀ᵐ z ∂(volume.restrict 𝔻), f z - W z * Bl z = H z) : ∀ s ∈ S, H s = f s := by
  intro s hs
  have hsD := hSD hs
  have hs2 := one_sub_normSq_pos hsD
  set r : ℝ := ε₀ / 2 * (1 - ‖s‖ ^ 2) / 2
  have hr : 0 < r := by positivity
  have hsubP : ball s r ⊆ {z ∈ 𝔻 | pseudoHyp s z < ε₀ / 2} :=
    ball_subset_pseudoBall hsD (half_pos hε₀) (by linarith)
  have hsub : ball s r ⊆ 𝔻 := fun z hz ↦ (hsubP hz).1
  have hW0 : IsWeakDbarSol (ball s r) W 0 := (hW.mono hsub).congr isOpen_ball fun z hz ↦ by
    have hz' := hsubP hz
    have h0 : dbar f z = 0 := dbar_eq_zero_of_differentiableAt
      ((hfd s hs).differentiableAt (t3a_pseudoBall_mem_nhds hsD hz'.1 hz'.2))
    simp [hg, h0]
  exact t6_eq_at_node hr hW0 (hf1.continuousOn.mono hsub) (hBd.continuousOn.mono hsub)
    (hBS s hs) (hHd.continuousOn.mono hsub) (ae_restrict_of_ae_restrict_of_subset hsub hHae)

/-- The final bound `|H| e^{-φ/2} ≤ e^{K/2} D + A` for `H = f - W B_S`. -/
theorem t6_bound_of_ae {φ ψ₀ ψ : ℂ → ℝ} {S : Finset ℂ} {K D A : ℝ} {f W Bl H : ℂ → ℂ}
    (hφc : ContinuousOn φ 𝔻) (hHd : DifferentiableOn ℂ H 𝔻)
    (hHae : ∀ᵐ z ∂(volume.restrict 𝔻), f z - W z * Bl z = H z)
    (hae : ∀ᵐ z ∂(volume.restrict 𝔻), ‖W z‖ * Real.exp (-ψ₀ z / 2) ≤ A)
    (hfb : ∀ z ∈ 𝔻, ‖f z‖ * Real.exp (-φ z / 2) ≤ Real.exp (K / 2) * D)
    (hBe : ∀ z ∈ 𝔻, z ∉ (↑S : Set ℂ) →
      ‖Bl z‖ * Real.exp (ψ₀ z / 2) = Real.exp (ψ z / 2))
    (hψφ : ∀ z ∈ 𝔻, z ∉ (↑S : Set ℂ) → ψ z ≤ φ z) :
    ∀ z ∈ 𝔻, ‖H z‖ * Real.exp (-φ z / 2) ≤ Real.exp (K / 2) * D + A := by
  have hcont : ContinuousOn (fun z ↦ ‖H z‖ * Real.exp (-φ z / 2)) 𝔻 :=
    hHd.continuousOn.norm.mul (hφc.neg.div_const 2).rexp
  refine t6_le_of_ae_le hcont ?_
  have hnotS : ∀ᵐ z ∂(volume.restrict 𝔻), z ∉ (↑S : Set ℂ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (S.measure_zero volume))
  filter_upwards [hae, hHae, hnotS, ae_restrict_mem measurableSet_ball] with z hz1 hz2 hzS hzD
  rw [← hz2]
  have hWB : ‖W z * Bl z‖ * Real.exp (-φ z / 2) ≤ ‖W z‖ * Real.exp (-ψ₀ z / 2) := by
    have h1 := hBe z hzD hzS
    have h2 := hψφ z hzD hzS
    have hx : Real.exp (-ψ₀ z / 2) * Real.exp (ψ₀ z / 2) = 1 := by
      rw [← Real.exp_add, show -ψ₀ z / 2 + ψ₀ z / 2 = 0 by ring, Real.exp_zero]
    have e : ‖W z * Bl z‖ * Real.exp (-φ z / 2) = ‖W z‖ * Real.exp (-ψ₀ z / 2) *
        (‖Bl z‖ * Real.exp (ψ₀ z / 2) * Real.exp (-φ z / 2)) := by
      rw [norm_mul]
      linear_combination (-(‖W z‖ * ‖Bl z‖ * Real.exp (-φ z / 2))) * hx
    rw [e, h1]
    have h3 : Real.exp (ψ z / 2) * Real.exp (-φ z / 2) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    exact mul_le_of_le_one_right (by positivity) h3
  calc ‖f z - W z * Bl z‖ * Real.exp (-φ z / 2)
      ≤ ‖f z‖ * Real.exp (-φ z / 2) + ‖W z * Bl z‖ * Real.exp (-φ z / 2) := by
        rw [← add_mul]
        gcongr
        exact norm_sub_le _ _
    _ ≤ Real.exp (K / 2) * D + A := add_le_add (hfb z hzD) (hWB.trans hz1)


/-- **Finite step** (blueprint §4, with the nodes divided out by a Blaschke product): for every
finite `S ⊆ Γ` there is a function holomorphic on `𝔻`, interpolating `c` on `S`, with
`|h| e^{-φ/2} ≤ C D` on `𝔻`, where `C` does not depend on `S` (nor on `c`). Assumes the pointwise
thinness condition and a measurable weight. -/
theorem t6_finite_step (hG : TheoremG) {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) (hφm : Measurable φ)
    {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (ht : IsDiskThin φ Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ → ℂ) (D : ℝ), 0 ≤ D →
      (∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2) →
      ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ Γ → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
        (∀ w ∈ S, h w = c w) ∧ ∀ z ∈ 𝔻, ‖h z‖ * Real.exp (-φ z / 2) ≤ C * D := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  obtain ⟨t₁, t₂, t₃, t₄, δ, h₁, h₁₂, h₂₃, h₃₄, h₄, hδ, hker⟩ := disc_thin_kernel hΓ hM ht
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  have hΓD : Γ ⊆ 𝔻 := hΓ.1
  obtain ⟨ε₀, hε₀, hε₀1, hsep⟩ := t6_exists_eps hΓ
  -- local holomorphic data and cut-off
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    have h0 : 0 ≤ invLap φ z := mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz)
    rw [abs_of_nonneg h0]
    exact hM z hz
  obtain ⟨K, hK⟩ := disc_local_holo_approx hφ.contDiffOn hM' hε₀ hε₀1
  obtain ⟨G, hGd, hG0, hGb⟩ := t6_exists_local_G hΓD hK
  obtain ⟨χc, hχs, hχ1, hχ0, hχb, Cχ, hCχ⟩ := exists_cutoff hε₀
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  -- uniform constants
  obtain ⟨C₂, hC₂⟩ := t6_exists_sum_wFn_ge hp h₄ hΓ (half_pos hε₀)
  obtain ⟨KP, hKP⟩ := t6_exists_P M
  obtain ⟨CA, hCA⟩ := t6_ae_bound hG KP
  set p := discProfile t₁ t₂ t₃ t₄
  set m : ℝ := min (δ / 4) 1
  set Bc : ℝ := Cχ * Real.exp ((K + C₂) / 2)
  refine ⟨Real.exp (K / 2) + |CA| * (Bc / m), by positivity, fun c D hD0 hD S hSΓ ↦ ?_⟩
  -- the finite set `S`
  have hSD : (↑S : Set ℂ) ⊆ 𝔻 := hSΓ.trans hΓD
  have hsepS := t6_sep_mono hSΓ hsep
  have hSsep : IsDiskSeparated (↑S : Set ℂ) := hΓ.mono hSΓ
  have hGdS : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    fun w hw ↦ hGd w (hSΓ hw)
  have hGbS : ∀ w ∈ (↑S : Set ℂ), ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ →
      |φ z - φ w - 2 * (G w z).re| ≤ K := fun w hw ↦ hGb w (hSΓ hw)
  have hDS : ∀ w ∈ (↑S : Set ℂ), ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2 := fun w hw ↦ hD w (hSΓ hw)
  -- the glued interpolant
  set f := t3aGlue (↑S) χc G c
  obtain ⟨hfs, hfc, hfd, hdf0⟩ := t6_glue_props c hSD hε₀ hsepS hχs hχ1 hχ0 hGdS
    (fun w hw ↦ hG0 w (hSΓ hw))
  have hf1 : ContDiffOn ℝ 1 f 𝔻 := hfs.of_le (by exact_mod_cast le_top)
  -- the weights: `ψ₀` smooth, `ψ = ψ₀ + log |B_S|²` with poles
  set ψ₀ := t6Psi0 φ p t₄ S
  set ψ := t3aWeight φ ↑S p t₄
  have hψeq : logPoleWeightDisc ψ₀ S = ψ := t6_logPoleWeightDisc_eq φ p t₄ S
  obtain ⟨-, -, hψφ, -, -⟩ := t3a_weight_spec hφ.contDiffOn hSsep hp h₄ hε₀ hε₀1 hsepS
  have hψ₀s : ContDiffOn ℝ 2 ψ₀ 𝔻 := t6_contDiffOn_psi0 hp hφ.contDiffOn hSD
  have hψ₀inv : ∀ z ∈ 𝔻, δ ≤ invLap ψ₀ z := fun z hz ↦
    t6_invLap_psi0_ge hφ.contDiffOn hΓ h₁ h₁₂ h₂₃ h₃₄ h₄ hker hSΓ hz
  have hψ₀M : ∀ z ∈ 𝔻, |invLap ψ₀ z| ≤ M := fun z hz ↦ by
    rw [abs_of_nonneg (hδ.le.trans (hψ₀inv z hz))]
    exact t6_invLap_psi0_le hp hφ.contDiffOn hSD hM hz
  have hψ₀lap : ∀ z ∈ 𝔻, δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ lap ψ₀ z := fun z hz ↦
    t6_lap_ge_of_invLap_ge hz (hψ₀inv z hz)
  have hψ₀lap0 : ∀ z ∈ 𝔻, 0 < lap ψ₀ z := fun z hz ↦
    lt_of_lt_of_le (div_pos hδ (pow_pos (one_sub_normSq_pos hz) 2)) (hψ₀lap z hz)
  -- the Blaschke product
  set Bl := t6Blaschke S
  have hBd : DifferentiableOn ℂ Bl 𝔻 := t6_differentiableOn_blaschke hSD
  have hBe : ∀ z ∈ 𝔻, z ∉ S → ‖Bl z‖ * Real.exp (ψ₀ z / 2) = Real.exp (ψ z / 2) :=
    fun z hz hzS ↦ by rw [← hψeq]; exact t6_norm_blaschke_mul_exp hSD ψ₀ hz hzS
  -- the data `g = ∂̄f / B_S`: smooth, compactly supported in `𝔻`
  set g : ℂ → ℂ := fun z ↦ dbar f z / Bl z
  obtain ⟨hgs, L, hL, hLD, hgL⟩ : ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 ∧ ∃ L : Set ℂ, IsCompact L ∧
      L ⊆ 𝔻 ∧ ∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L :=
    t6_g_props hSD hε₀ hε₀1 hsepS hχ1 hχ0 hGdS hfs hdf0
  have hdb : ∀ z ∈ 𝔻, ‖dbar f z‖ * Real.exp (-ψ z / 2) ≤ Bc * D / (1 - ‖z‖ ^ 2) :=
    fun z hz ↦ t6_dbar_glue_bound hΓD hsep hSΓ hε₀ hχs hχ1 hχ0 hCχ hGd hGb (hC₂ S hSΓ) hD0 hD hz
  have hgb : ∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤ Bc * D / (1 - ‖z‖ ^ 2) := fun z hz ↦
    t6_norm_g_bound (fun hzS ↦ t6_blaschke_eq_zero hzS) (hBe z hz) (hdb z hz)
      (div_nonneg (by positivity) (one_sub_normSq_pos hz).le)
  -- Ohsawa on `𝔻` for the smooth weight `ψ₀`, then the canonical solution `W`
  obtain ⟨W, hW⟩ := t6_canonical_W hδ hψ₀s hψ₀inv (t6_measurable_psi0 hp hφm S) hgs hL hLD hgL hgb
  -- Theorem G: `|W| e^{-ψ₀/2} ≲ D` a.e.
  have hpremG : ∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤
      (Bc * D / m) * min ((1 - ‖z‖) * lap ψ₀ z) (1 / (1 - ‖z‖)) := fun z hz ↦
    t6_premG hδ hz (hψ₀lap z hz) (by positivity) (hgb z hz)
  have hae := hCA ψ₀ hψ₀s hψ₀lap0 (hKP ψ₀ hψ₀s hψ₀M) g W (Bc * D / m) L hgs hL hLD hgL
    hpremG hW
  -- `f − W B_S` is holomorphic
  obtain ⟨H, hHd, hHae⟩ := t6_exists_holo_diff hSD (fun z ↦ rfl) hW.1 hBd hf1 hdf0
  -- interpolation: `H = c` on `S`
  have hHc : ∀ s ∈ S, H s = c s := fun s hs ↦ by
    rw [← hfc s hs]
    exact t6_interp_at_nodes hε₀ hε₀1 hSD (fun z ↦ rfl) hW.1 hf1 hBd hfd
      (fun s hs ↦ t6_blaschke_eq_zero hs) hHd hHae s hs
  -- the bound
  have hb := t6_bound_of_ae (S := S) (A := |CA| * (Bc * D / m)) hφ.contDiffOn.continuousOn hHd
    hHae (hae.mono fun z hz ↦ hz.trans
      (mul_le_mul_of_nonneg_right (le_abs_self CA) (by positivity)))
    (fun z hz ↦ t6_glue_bound hSD hε₀ hsepS hχ0 hχb hGbS hD0 hDS hz (c := c)) hBe
    fun z hz hzS ↦ hψφ z ⟨hz, hzS⟩
  refine ⟨H, hHd, hHc, fun z hz ↦ (hb z hz).trans_eq ?_⟩
  ring

/-! ## The normal-family limit -/

/-- **Theorem 6 under the pointwise thinness hypothesis** (and for a measurable weight): the
interpolants of the finite steps have a holomorphic cluster point along `Finset Γ` (Montel). -/
theorem t6_isDiskBFInterpolating_of_thin (hG : TheoremG) {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ)
    (hφm : Measurable φ) {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (ht : IsDiskThin φ Γ) :
    IsDiskBFInterpolating φ Γ := by
  obtain ⟨C, -, hC⟩ := t6_finite_step hG hφ hφm hΓ ht
  rintro c ⟨C₀, hC₀⟩
  set D := Real.sqrt (max C₀ 0) with hD_def
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD : ∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2 := fun w hw ↦ by
    rw [hD_def, Real.sq_sqrt (le_max_right _ _)]
    exact (hC₀ w hw).trans (le_max_left _ _)
  have hfam : ∀ T : Finset Γ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
      (∀ w ∈ T, h w = c w) ∧ ∀ z ∈ 𝔻, ‖h z‖ * Real.exp (-φ z / 2) ≤ C * D := by
    intro T
    have hsub : (↑(T.map (Function.Embedding.subtype (· ∈ Γ))) : Set ℂ) ⊆ Γ := by
      intro z hz
      rw [Finset.coe_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact w.2
    obtain ⟨h, h1, h2, h3⟩ := hC c D hD0 hD _ hsub
    exact ⟨h, h1, fun w hw ↦ h2 w (Finset.mem_map_of_mem _ hw), h3⟩
  choose F hFd hFc hFb using hfam
  set Mf : ℂ → ℝ := fun z ↦ C * D * Real.exp (φ z / 2) with hMf_def
  have hMc : ContinuousOn Mf 𝔻 :=
    continuousOn_const.mul (hφ.contDiffOn.continuousOn.div_const 2).rexp
  have hsplit : ∀ x : ℝ, ∀ z, x = x * Real.exp (-φ z / 2) * Real.exp (φ z / 2) := by
    intro x z
    rw [mul_assoc, ← Real.exp_add]
    have : -φ z / 2 + φ z / 2 = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hFM : ∀ T, ∀ z ∈ 𝔻, ‖F T z‖ ≤ Mf z := fun T z hz ↦ by
    rw [hsplit ‖F T z‖ z]
    exact mul_le_mul_of_nonneg_right (hFb T z hz) (Real.exp_pos _).le
  obtain ⟨H, hHd, hHM, hHclus⟩ :=
    exists_holomorphic_clusterPt (l := (atTop : Filter (Finset Γ))) isOpen_ball hFd hMc hFM
  refine ⟨H, ⟨hHd, (C * D) ^ 2, fun z hz ↦ ?_⟩, fun w hw ↦ ?_⟩
  · refine t6_sq_le_of_mul_exp_half_le (norm_nonneg _) ?_
    calc ‖H z‖ * Real.exp (-φ z / 2) ≤ Mf z * Real.exp (-φ z / 2) :=
          mul_le_mul_of_nonneg_right (hHM z hz) (Real.exp_pos _).le
      _ = C * D := by
          rw [hMf_def]
          dsimp only
          rw [mul_assoc, ← Real.exp_add]
          have : φ z / 2 + -φ z / 2 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  · by_contra hne
    have hpos : 0 < ‖c w - H w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hev : ∀ᶠ T in (atTop : Filter (Finset Γ)), F T w = c w :=
      (eventually_ge_atTop {⟨w, hw⟩}).mono fun T hT ↦
        hFc T ⟨w, hw⟩ (hT (Finset.mem_singleton_self _))
    obtain ⟨T, hT1, hT2⟩ := ((hHclus w (hΓ.1 hw) _ hpos).and_eventually hev).exists
    rw [hT2] at hT1
    exact lt_irrefl _ hT1

end BOC
