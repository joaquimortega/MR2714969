/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.SymmetricSolution
public import TesiOrtegaCerda.Chapter2.Growth.MaximumPrinciple

/-!
# Proposition 3.2

The kernel conditions give a solution `u` of `i∂∂̄u = Θ` with `u ≤ C log (e / δ)`.

## Implementation notes, Part D

* NOTEBOOK. The right-hand sides of the three conditions are `C log (e / (1 - |z|²))`; the
  thesis prints `log (1 - |z|)`, which is negative.
* NOTEBOOK. The statement holds for every real `α` (the thesis asks for some `α > 0`): the
  conditions for `α` imply those for any integer `n ≥ max 1 α`, because `ρ(ζ) ≤ 2 |1 - ζ̄ z|`
  and `0 < ρ ≤ 1` (`kernelCondition_of_le`).
* NOTEBOOK. The conclusion holds almost everywhere (`GrowthBound`).
* SIMPLIFICATION. For `|z₁| ≥ |z₂|` only the maximum principle in `z₂` is used, on the circle
  `|w| = |z₁|`.
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ENNReal NNReal Topology ComplexConjugate Distributions Real

namespace Tesi.Growth

variable {Θ : ZB.ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-- `ρ` is positive on the disc. -/
theorem rho_pos_of_mem {z : ℂ} (hz : z ∈ ZB.disc) : 0 < ZB.rho z := by
  have := mem_ball_zero_iff.1 hz
  unfold ZB.rho; nlinarith [norm_nonneg z]

/-- `ρ ≤ 1`. -/
theorem rho_le_one (z : ℂ) : ZB.rho z ≤ 1 := by
  unfold ZB.rho; nlinarith [norm_nonneg z]

/-- `ρ(ζ) ≤ 2 |1 - ζ̄ z|` for `ζ ∈ D` and `|z| ≤ 1`. -/
theorem rho_le_two_mul {ζ z : ℂ} (hζ : ζ ∈ ZB.disc) (hz : ‖z‖ ≤ 1) :
    ZB.rho ζ ≤ 2 * ‖1 - conj ζ * z‖ := by
  have h1 := mem_ball_zero_iff.1 hζ
  have h3 : 1 - ‖ζ‖ ≤ ‖1 - conj ζ * z‖ := by
    have := norm_sub_norm_le 1 (conj ζ * z)
    rw [norm_one, norm_mul, RCLike.norm_conj] at this
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  unfold ZB.rho; nlinarith [norm_nonneg ζ]

/-- `|1 - ζ̄ z| > 0` for `ζ ∈ D` and `|z| ≤ 1`. -/
theorem norm_one_sub_pos {ζ z : ℂ} (hζ : ζ ∈ ZB.disc) (hz : ‖z‖ ≤ 1) :
    0 < ‖1 - conj ζ * z‖ := by
  linarith [rho_le_two_mul hζ hz, rho_pos_of_mem hζ]

/-- The kernel conditions for `α` imply those for every larger exponent. -/
theorem kernelCondition_of_le {α β : ℝ} (hαβ : α ≤ β) (hH : ZB.IsDensity Θ σ H) {C : ℝ}
    (h : KernelCondition α σ H C) : ∃ C', KernelCondition β σ H C' := by
  have hσ : ∀ᵐ ζ ∂σ, ζ ∈ (ZB.bidisc : Set (ℂ × ℂ)) := ae_iff.2 hH.measure_compl
  set A : ℝ := 2 ^ (β - α)
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (by linarith)
  have key : ∀ ζ ∈ ZB.disc, ∀ z ∈ ZB.disc, 0 < ‖1 - conj ζ * z‖ ∧
      (ZB.rho ζ / ‖1 - conj ζ * z‖) ^ (β - α) ≤ A := by
    intro ζ hζ z hz
    have h2 := (mem_ball_zero_iff.1 hz).le
    have h4 := norm_one_sub_pos hζ h2
    refine ⟨h4, Real.rpow_le_rpow (div_nonneg (rho_pos_of_mem hζ).le h4.le) ?_ (by linarith)⟩
    rw [div_le_iff₀ h4]
    exact rho_le_two_mul hζ h2
  have key1 : ∀ x y s : ℝ, 0 < x → 0 < y → x ^ (β + s) / y ^ (β + 2) =
      x ^ (α + s) / y ^ (α + 2) * (x / y) ^ (β - α) := by
    intro x y s hx hy
    rw [Real.div_rpow hx.le hy.le, div_mul_div_comm, ← Real.rpow_add hx, ← Real.rpow_add hy]
    ring_nf
  have key2 : ∀ ζ ∈ ZB.disc, ZB.rho ζ ^ β ≤ ZB.rho ζ ^ α * A := by
    intro ζ hζ
    have r := rho_pos_of_mem hζ
    have e : ZB.rho ζ ^ β = ZB.rho ζ ^ α * ZB.rho ζ ^ (β - α) := by
      rw [← Real.rpow_add r]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_one r.le (rho_le_one ζ) (by linarith)).trans hA) (by positivity)
  have fin : ∀ {F G : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} {t : ℝ},
      (∀ ζ ∈ ZB.bidisc, F ζ ≤ A * A * G ζ) →
      ∫⁻ ζ, ENNReal.ofReal (G ζ) * ‖w ζ‖ₑ ∂σ ≤ ENNReal.ofReal (C * t) →
      ∫⁻ ζ, ENNReal.ofReal (F ζ) * ‖w ζ‖ₑ ∂σ ≤ ENNReal.ofReal (A * A * C * t) := by
    intro F G w t hF hG
    calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (A * A) * (ENNReal.ofReal (G ζ) * ‖w ζ‖ₑ) ∂σ := by
          refine lintegral_mono_ae (hσ.mono fun ζ hζ ↦ ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hF ζ hζ)) _
      _ = ENNReal.ofReal (A * A) * ∫⁻ ζ, ENNReal.ofReal (G ζ) * ‖w ζ‖ₑ ∂σ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          rw [show A * A * C * t = A * A * (C * t) by ring,
            ENNReal.ofReal_mul (p := A * A) (by positivity)]
          exact mul_le_mul_right hG _
  refine ⟨A * A * C, fun z hz he ↦ fin (fun ζ hζ ↦ ?_) (h.mixed z hz he),
    fun z hz ↦ fin (fun ζ hζ ↦ ?_) (h.left z hz), fun z hz ↦ fin (fun ζ hζ ↦ ?_) (h.right z hz)⟩
  · obtain ⟨a1, b1⟩ := key _ hζ.1 _ hz.1
    obtain ⟨a2, b2⟩ := key _ hζ.2 _ hz.2
    have r1 := rho_pos_of_mem hζ.1
    have r2 := rho_pos_of_mem hζ.2
    rw [key1 _ _ _ r1 a1, key1 _ _ _ r2 a2, mul_mul_mul_comm, mul_comm (A * A)]
    gcongr
  · obtain ⟨a1, b1⟩ := key _ hζ.1 _ hz
    have r1 := rho_pos_of_mem hζ.1
    have r2 := rho_pos_of_mem hζ.2
    have r3 := key2 _ hζ.2
    rw [key1 _ _ _ r1 a1]
    refine (mul_le_mul_of_nonneg_left r3 (by positivity)).trans (le_of_eq_of_le
      (show _ = (ZB.rho ζ.1 ^ (α + 2) / ‖1 - conj ζ.1 * z‖ ^ (α + 2) * ZB.rho ζ.2 ^ α) *
        ((ZB.rho ζ.1 / ‖1 - conj ζ.1 * z‖) ^ (β - α) * A) by ring) ?_)
    rw [mul_comm (A * A)]
    gcongr
  · obtain ⟨a1, b1⟩ := key _ hζ.2 _ hz
    have r1 := rho_pos_of_mem hζ.2
    have r2 := rho_pos_of_mem hζ.1
    have r3 := key2 _ hζ.1
    rw [key1 _ _ _ r1 a1]
    refine (mul_le_mul_of_nonneg_left r3 (by positivity)).trans (le_of_eq_of_le
      (show _ = (ZB.rho ζ.2 ^ (α + 2) / ‖1 - conj ζ.2 * z‖ ^ (α + 2) * ZB.rho ζ.1 ^ α) *
        ((ZB.rho ζ.2 / ‖1 - conj ζ.2 * z‖) ^ (β - α) * A) by ring) ?_)
    rw [mul_comm (A * A)]
    gcongr

/-- The bound of the regularisations of `u` at the points with `|w₁| = |w₂|`. -/
private lemma mollify_le_of_norm_eq {u : ℂ × ℂ → ℝ} (hul : LocallyIntegrableOn u ZB.bidisc)
    (hs : SliceSubharmonic u) (hs' : SliceSubharmonic (u ∘ Prod.swap)) {n : ℕ} {C₁ : ℝ}
    (h₁ : KernelCondition n σ H C₁) {E : ℝ≥0}
    (hav : ∀ z ∈ ZB.bidisc, ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖u w‖ₑ ≤
      E * volume (halfDisc z.1 ×ˢ halfDisc z.2) *
        (mixedIntegral n σ H z + leftIntegral n σ H z.1 + rightIntegral n σ H z.2))
    {w : ℂ × ℂ} (hw1 : ‖w.1‖ < 1) (hw2 : ‖w.2‖ = ‖w.1‖) {η : ℝ} (hη : 0 < η)
    (hη8 : η ≤ (1 - ‖w.1‖) / 8) :
    mollify η u w ≤ 4096 * (E : ℝ) * (3 * max C₁ 0) * Real.log (Real.exp 1 / ZB.rho w.1) := by
  set D : ℝ := max C₁ 0
  set M : ℝ := 4096 * (E : ℝ) * (3 * D)
  have : 0 ≤ D := le_max_right _ _
  have : 0 ≤ M := by positivity
  have hlog : ∀ r : ℝ, 0 < r → r ≤ 1 → 1 ≤ Real.log (Real.exp 1 / r) := by
    intro r hr hr1
    rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp]
    linarith [Real.log_nonpos hr.le hr1]
  set R : ℝ := ‖w.1‖ with hR
  have : 0 ≤ R := norm_nonneg _
  set η₀ : ℝ := (1 - R) / 8 with hη₀
  have hη₀0 : 0 < η₀ := by rw [hη₀]; linarith
  have hwn : ‖w‖ = R := by rw [Prod.norm_def, hw2, ← hR, max_self]
  have hw : w ∈ ZB.bidisc :=
    ⟨mem_ball_zero_iff.2 hw1, mem_ball_zero_iff.2 (hw2.trans_lt hw1)⟩
  refine (mollify_mono hul hs hs' hη hη8 (by rw [hwn, hη₀]; linarith)).trans ?_
  set L : ℝ := Real.log (Real.exp 1 / ZB.rho w.1)
  have hr1 : ZB.rho w.1 = ZB.rho w.2 := by rw [ZB.rho, ZB.rho, hw2]
  have hL0 : 0 ≤ L := zero_le_one.trans (hlog _ (rho_pos_of_mem hw.1) (rho_le_one _))
  have hle : ENNReal.ofReal (C₁ * L) ≤ ENNReal.ofReal (D * L) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
  have h3 : mixedIntegral n σ H w + leftIntegral n σ H w.1 + rightIntegral n σ H w.2 ≤
      ENNReal.ofReal (3 * D * L) := by
    rw [show 3 * D * L = D * L + D * L + D * L by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (add_le_add ((h₁.mixed w hw hw2.symm).trans hle)
      ((h₁.left _ hw.1).trans hle)) ((h₁.right _ hw.2).trans ?_)
    rwa [← hr1]
  have hsub : closedBall w η₀ ⊆ halfDisc w.1 ×ˢ halfDisc w.2 := by
    intro v hv
    rw [← Prod.mk.eta (p := w), ← closedBall_prod_same] at hv
    have : η₀ < (1 - R) / 2 := by rw [hη₀]; linarith
    refine ⟨closedBall_subset_ball ?_ hv.1, closedBall_subset_ball ?_ hv.2⟩
    · rwa [← hR]
    · rwa [hw2]
  have hvol : volume (halfDisc w.1 ×ˢ halfDisc w.2) =
      ENNReal.ofReal (π * ((1 - R) / 2) ^ 2) ^ 2 := by
    have e : ∀ z : ℂ, ‖z‖ = R → volume (halfDisc z) = ENNReal.ofReal (π * ((1 - R) / 2) ^ 2) := by
      intro z hz
      rw [halfDisc, Complex.volume_ball, hz, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm,
        ENNReal.ofReal_pow (by linarith)]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
    rw [Measure.volume_eq_prod, Measure.prod_prod, e _ hR.symm, e _ hw2]
    exact (sq (ENNReal.ofReal (π * ((1 - R) / 2) ^ 2))).symm
  have key := (ofReal_mollify_le (u := u) hη₀0 hsub).trans
    (mul_le_mul_right ((hav w hw).trans (mul_le_mul_right h3 _)) _)
  rw [hvol] at key
  have hnum : ENNReal.ofReal (4 / (π * η₀ ^ 2)) ^ 2 *
      (E * ENNReal.ofReal (π * ((1 - R) / 2) ^ 2) ^ 2 * ENNReal.ofReal (3 * D * L)) =
      ENNReal.ofReal (M * L) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := E), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1R : (1 - R) ≠ 0 := by linarith
    have := Real.pi_ne_zero
    simp only [M, hη₀]
    field_simp
    ring
  rw [hnum] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- **Proposition 3.2**, for every real exponent `α` (the thesis asks for some `α > 0`). -/
theorem proposition3_2 (hH : ZB.IsDensity Θ σ H) {α C : ℝ}
    (h : KernelCondition α σ H C) : ∃ u, ZB.IsSolution Θ u ∧ GrowthBound u := by
  set n : ℕ := ⌈α⌉₊
  have hαn : α ≤ n := Nat.le_ceil α
  obtain ⟨C₁, h₁⟩ := kernelCondition_of_le hαn hH h
  obtain ⟨E, hE⟩ := exists_solution_average_le n
  have h0 : (0 : ℂ) ∈ ZB.disc := mem_ball_self one_pos
  obtain ⟨u, hu, hav⟩ := hE Θ σ H hH ((h₁.left 0 h0).trans_lt ENNReal.ofReal_lt_top)
    ((h₁.right 0 h0).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨u, hu, ?_⟩
  obtain ⟨hs, hs'⟩ := sliceSubharmonic_of_isSolution hu
  have hul := hu.locallyIntegrableOn
  set D : ℝ := max C₁ 0
  set M : ℝ := 4096 * (E : ℝ) * (3 * D)
  have : 0 ≤ D := le_max_right _ _
  have : 0 ≤ M := by positivity
  have equal : ∀ w : ℂ × ℂ, ‖w.1‖ < 1 → ‖w.2‖ = ‖w.1‖ → ∀ η, 0 < η → η ≤ (1 - ‖w.1‖) / 8 →
      mollify η u w ≤ M * Real.log (Real.exp 1 / ZB.rho w.1) :=
    fun w hw1 hw2 η hη hη8 ↦ mollify_le_of_norm_eq hul hs hs' h₁ hav hw1 hw2 hη hη8
  refine ⟨M, ?_⟩
  filter_upwards [ae_tendsto_mollify hul, ae_restrict_mem ZB.bidisc.isOpen.measurableSet]
    with z hz hzb
  have z1 := mem_ball_zero_iff.1 hzb.1
  have z2 := mem_ball_zero_iff.1 hzb.2
  set R : ℝ := max ‖z.1‖ ‖z.2‖
  have hR1 : R < 1 := max_lt z1 z2
  have hR0 : 0 ≤ R := le_max_of_le_left (norm_nonneg _)
  -- `δ(z) = ρ` of the larger modulus
  have hmono : ∀ a b : ℂ, ‖b‖ ≤ ‖a‖ → ZB.rho a ≤ ZB.rho b := fun a b hab ↦ by
    unfold ZB.rho; nlinarith [norm_nonneg b]
  refine le_of_tendsto hz ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 - R) / 8 by linarith)] with η hη
  have hη0 := hη.1
  have hη8 := hη.2.le
  rcases le_total ‖z.2‖ ‖z.1‖ with hc | hc
  · have hRe : R = ‖z.1‖ := max_eq_left hc
    have hd : deltaTop z = ZB.rho z.1 := min_eq_left (hmono _ _ hc)
    rw [hd]
    rcases hR0.eq_or_lt with h00 | hR00
    · have e1 : ‖z.1‖ = 0 := by rw [← hRe, ← h00]
      have e2 : ‖z.2‖ = 0 := le_antisymm (e1 ▸ hc) (norm_nonneg _)
      exact equal z z1 (by rw [e1, e2]) η hη0 (by rwa [← hRe])
    refine mollify_le_of_sphere hul hs' hη0 (a := z.1) (by rw [← hRe]; linarith) (R := R)
      hR00 (by linarith) (fun x hx ↦ ?_) z.2 (mem_closedBall_zero_iff.2 (le_max_right _ _))
    rw [mem_sphere_zero_iff_norm] at hx
    exact equal (z.1, x) z1 (hx.trans hRe) η hη0 (by rwa [← hRe])
  · have hRe : R = ‖z.2‖ := max_eq_right hc
    have hd : deltaTop z = ZB.rho z.2 := min_eq_right (hmono _ _ hc)
    rw [hd]
    have hswap : ∀ v : ℂ × ℂ, mollify η (u ∘ Prod.swap) v = mollify η u v.swap :=
      mollify_swap η u
    rcases hR0.eq_or_lt with h00 | hR00
    · have e2 : ‖z.2‖ = 0 := by rw [← hRe, ← h00]
      have e1 : ‖z.1‖ = 0 := le_antisymm (e2 ▸ hc) (norm_nonneg _)
      have := equal z z1 (by rw [e1, e2]) η hη0 (by rw [e1, ← e2, ← hRe]; exact hη8)
      rwa [show ZB.rho z.1 = ZB.rho z.2 by rw [ZB.rho, ZB.rho, e1, e2]] at this
    have hsw : SliceSubharmonic ((u ∘ Prod.swap) ∘ Prod.swap) := by
      rwa [show (u ∘ Prod.swap) ∘ Prod.swap = u from funext fun v ↦ by simp]
    have := mollify_le_of_sphere (locallyIntegrableOn_swap hul) hsw hη0 (a := z.2)
      (by rw [← hRe]; linarith) (R := R) hR00 (by linarith)
      (M := M * Real.log (Real.exp 1 / ZB.rho z.2)) (fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm] at hx
        rw [hswap]
        have h := equal (x, z.2) (show ‖x‖ < 1 by rwa [hx]) (hRe.symm.trans hx.symm) η hη0
          (by rwa [hx])
        rwa [show ZB.rho x = ZB.rho z.2 by rw [ZB.rho, ZB.rho, hx, hRe]] at h)
      z.1 (mem_closedBall_zero_iff.2 (le_max_left _ _))
    rwa [hswap] at this

end Tesi.Growth
