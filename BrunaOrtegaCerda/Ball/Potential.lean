/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Ball.Green
public import BrunaOrtegaCerda.Ball.Carleson

/-!
# The Green potential on the unit ball: sufficiency in Theorem 3.5 (M10)

See `blueprint/M10_Theorem35.md` §3.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

If `δ dμ` is Carleson on `B = B(0, 1)` and condition (2) holds for some `0 < λ < 1`, then the
Green potential `G[μ](x) = ∫_B G(x, y) dμ(y)` is bounded on `B` and solves `Δ G[μ] = μ` weakly.

* near part (`|x − y| < (λ/2)δ(x)`): the near bound of `G` and the layer-cake identity turn
  `∫ |G(x, ·)| dμ` into the left side of (2) (`exists_lintegral_ball_enorm_ballGreen_le`);
* far part: the far bound of `G` and condition (3) at `λ/2`, which follows from the Carleson
  property (`exists_lintegral_compl_ball_enorm_ballGreen_le`);
* integrability of `(x, y) ↦ G(x, y) ΔΦ(x)` on `dx × μ|_B` (`integrable_ballGreen_mul_laplacian`)
  and Fubini give `∫ G[μ] ΔΦ = ∫ Φ dμ` (`isWeakLaplacian_ballGreenPotential`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Green potential** of `μ` on the unit ball: `G[μ](x) = ∫_B G(x, y) dμ(y)`. -/
def ballGreenPotential (μ : Measure E) (x : E) : ℝ :=
  ∫ y in ball (0 : E) 1, ballGreen x y ∂μ

/-- **Near part**: for `0 < λ < 1` there is `C` with
`∫_{B(x, (λ/2)δ(x))} |G(x, y)| dμ(y) ≤ C ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt` for `x ∈ B`. -/
theorem exists_lintegral_ball_enorm_ballGreen_le (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball x (lam / 2 * bdist (ball (0 : E) 1) x), ‖ballGreen x y‖ₑ ∂μ ≤
        ENNReal.ofReal C *
          ∫⁻ t in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
            μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, -, hC⟩ := exists_enorm_ballGreen_le_near hn hlam
  refine ⟨C, fun x hx ↦ ?_⟩
  obtain ⟨hl0, hl1⟩ := hlam
  set d := bdist (ball (0 : E) 1) x
  have hd0 : 0 < d := bdist_pos isOpen_ball (by
    obtain ⟨z, hz⟩ := exists_norm_eq E (zero_le_two : (0 : ℝ) ≤ 2)
    intro h
    have : z ∈ ball (0 : E) 1 := h ▸ mem_univ z
    rw [mem_ball_zero_iff, hz] at this
    linarith) hx
  have hρd : lam * d < d := by nlinarith
  have hsubB : closedBall x (lam * d) ⊆ ball (0 : E) 1 := closedBall_subset_of_lt_bdist hρd
  have : IsFiniteMeasure (μ.restrict (ball x (lam * d))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (hμ _ (isCompact_closedBall _ _) hsubB)
  have hnear : ∀ y ∈ ball x (lam / 2 * d), ‖ballGreen x y‖ₑ ≤ ENNReal.ofReal C *
      ∫⁻ s in Ioo ‖x - y‖ (lam * d), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
    intro y hy
    refine hC x hx y ?_
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    exact hy
  have hlayer := lintegral_measure_ball_mul_rpow_eq (μ.restrict (ball x (lam * d))) x (lam * d)
  rw [Measure.restrict_restrict measurableSet_ball, inter_self] at hlayer
  have hlayer' : ∫⁻ t in Ioo 0 (lam * d), μ (ball x t) *
      ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) =
      ∫⁻ y in ball x (lam * d), (∫⁻ s in Ioo ‖x - y‖ (lam * d),
        ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ))) ∂μ := by
    rw [← hlayer]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Measure.restrict_apply measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball ht.2.le)]
  calc ∫⁻ y in ball x (lam / 2 * d), ‖ballGreen x y‖ₑ ∂μ
      ≤ ∫⁻ y in ball x (lam / 2 * d), ENNReal.ofReal C *
        (∫⁻ s in Ioo ‖x - y‖ (lam * d), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ))) ∂μ :=
        setLIntegral_mono' measurableSet_ball hnear
    _ = ENNReal.ofReal C * ∫⁻ y in ball x (lam / 2 * d),
        (∫⁻ s in Ioo ‖x - y‖ (lam * d), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ∫⁻ y in ball x (lam * d),
        (∫⁻ s in Ioo ‖x - y‖ (lam * d), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ))) ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono_set (ball_subset_ball (by nlinarith)))
    _ = _ := by rw [hlayer']

/-- **Far part**: if `δ dμ` is Carleson on `B` and `0 < λ < 1`, there is `C` with
`∫_{B ∖ B(x, (λ/2)δ(x))} |G(x, y)| dμ(y) ≤ C` for `x ∈ B`. -/
theorem exists_lintegral_compl_ball_enorm_ballGreen_le [Nontrivial E] {μ : Measure E}
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x),
        ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨hl0, hl1⟩ := hlam
  have hlam2 : lam / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨C₃, hC₃⟩ := cond3_of_isCarlesonOn hcarl hlam2
  have hσ := sphereArea_pos (E := E)
  have h2σ : 0 ≤ 2 / sphereArea E := div_nonneg two_pos.le hσ.le
  refine ⟨2 / sphereArea E * max C₃ 0, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hd0 : 0 < bdist (ball (0 : E) 1) x := by rw [bdist_ball_zero_one hx]; linarith
  calc ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x), ‖ballGreen x y‖ₑ ∂μ
      ≤ ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x),
        ENNReal.ofReal (2 / sphereArea E) * (ENNReal.ofReal (bdist (ball (0 : E) 1) x) *
          ENNReal.ofReal (bdist (ball (0 : E) 1) y) * edist x y ^ (-(finrank ℝ E : ℝ))) ∂μ := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
        have hy1 : ‖y‖ < 1 := by simpa using hy.1
        have hxy : x ≠ y := by
          rintro rfl
          apply hy.2
          exact mem_ball_self (by positivity)
        have := enorm_ballGreen_le_far hx1.le hy1.le hxy
        rw [bdist_ball_zero_one hx, bdist_ball_zero_one hy.1]
        calc ‖ballGreen x y‖ₑ ≤ _ := this
          _ = _ := by ring
    _ = ENNReal.ofReal (2 / sphereArea E) *
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal C₃ := mul_le_mul' le_rfl (hC₃ x hx)
    _ ≤ ENNReal.ofReal (2 / sphereArea E * max C₃ 0) := by
        rw [← ENNReal.ofReal_mul h2σ]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) h2σ)

/-- **The Green potential is bounded**: under Carleson and (2),
`∫_B |G(x, y)| dμ(y) ≤ C` for all `x ∈ B`. -/
theorem exists_lintegral_enorm_ballGreen_le (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    (h2 : ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ r in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
        μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C₂, hC₂⟩ := h2
  obtain ⟨C_n, hC_n⟩ := exists_lintegral_ball_enorm_ballGreen_le hn hμ hlam
  obtain ⟨C_f, hC_f⟩ := exists_lintegral_compl_ball_enorm_ballGreen_le hcarl hlam
  refine ⟨max C_n 0 * max C₂ 0 + max C_f 0, fun x hx ↦ ?_⟩
  have hsub : ball (0 : E) 1 ⊆ ball x (lam / 2 * bdist (ball (0 : E) 1) x) ∪
      (ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x)) := by
    intro y hy
    by_cases h : y ∈ ball x (lam / 2 * bdist (ball (0 : E) 1) x)
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  calc ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ
      ≤ ∫⁻ y in ball x (lam / 2 * bdist (ball (0 : E) 1) x) ∪
        (ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x)), ‖ballGreen x y‖ₑ ∂μ :=
        lintegral_mono_set hsub
    _ ≤ ∫⁻ y in ball x (lam / 2 * bdist (ball (0 : E) 1) x), ‖ballGreen x y‖ₑ ∂μ +
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x),
          ‖ballGreen x y‖ₑ ∂μ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal C_n * ENNReal.ofReal C₂ + ENNReal.ofReal C_f :=
        add_le_add ((hC_n x hx).trans (mul_le_mul' le_rfl (hC₂ x hx))) (hC_f x hx)
    _ ≤ ENNReal.ofReal (max C_n 0) * ENNReal.ofReal (max C₂ 0) + ENNReal.ofReal (max C_f 0) :=
        add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (le_max_right _ _),
          ← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (le_max_right _ _))
            (le_max_right _ _)]

/-- Away from the support of a test function: for `η > 0` and `1 − η < ‖y‖ ≤ 1`,
`∫_{B̄(0, 1 − 2η)} |G(x, y)| dx ≤ |B̄₁| (2/σ_n) η^{−n} (1 − ‖y‖)` (far bound with
`|x − y| ≥ η`). -/
theorem lintegral_closedBall_enorm_ballGreen_le {η : ℝ} (hη : 0 < η) {y : E} (hy1 : ‖y‖ ≤ 1)
    (hyη : 1 - η < ‖y‖) :
    ∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ ≤
      volume (closedBall (0 : E) 1) * ENNReal.ofReal (2 / sphereArea E) *
        ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) * ENNReal.ofReal (1 - ‖y‖) := by
  by_cases hη : 1 - 2 * η < 0
  · rw [closedBall_eq_empty.2 hη]
    simp
  · rw [not_lt] at hη
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hyη
      linarith
    have : Nontrivial E := nontrivial_of_ne y 0 hy0
    have hconst : ∀ x ∈ closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ ≤
        ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖y‖) *
          ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      have hxy : x ≠ y := by
        rintro rfl
        linarith
      have hfar := enorm_ballGreen_le_far (by linarith) hy1 hxy
      have hdist : ENNReal.ofReal η ≤ edist x y := by
        rw [edist_dist, dist_eq_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      have h1 : ENNReal.ofReal (1 - ‖x‖) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg x])
      have h2 := ennreal_rpow_le_rpow_of_nonpos hdist (neg_nonpos.2 (Nat.cast_nonneg (finrank ℝ E)))
      calc ‖ballGreen x y‖ₑ ≤ _ := hfar
        _ = ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖x‖) *
            ENNReal.ofReal (1 - ‖y‖) * edist x y ^ (-(finrank ℝ E : ℝ)) := rfl
        _ ≤ ENNReal.ofReal (2 / sphereArea E) * 1 * ENNReal.ofReal (1 - ‖y‖) *
            ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h1) le_rfl) h2
        _ = _ := by ring
    calc ∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ
        ≤ ∫⁻ _ in closedBall (0 : E) (1 - 2 * η), ENNReal.ofReal (2 / sphereArea E) *
          ENNReal.ofReal (1 - ‖y‖) * ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) :=
          setLIntegral_mono' measurableSet_closedBall hconst
      _ = ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖y‖) *
          ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) * volume (closedBall (0 : E) (1 - 2 * η)) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖y‖) *
          ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) * volume (closedBall (0 : E) 1) :=
          mul_le_mul' le_rfl (measure_mono (closedBall_subset_closedBall (by linarith)))
      _ = _ := by ring

/-- The `y`-integral behind `integrable_ballGreen_mul_laplacian`: for `η > 0`,
`∫_B ∫_{B̄(0, 1 − 2η)} |G(x, y)| dx dμ(y) < ∞` (split at `|y| = 1 − η`: there `μ` is finite and
`∫ |G(·, y)| ≤ 9/(2n)`; near `∂B`, `∫_{B̄(0, 1 − 2η)} |G(·, y)| ≲ δ(y)` and `δ dμ` is Carleson). -/
private theorem lintegral_lintegral_enorm_ballGreen_lt_top [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {η : ℝ} (hη : 0 < η) :
    ∫⁻ y in ball (0 : E) 1, (∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ) ∂μ < ∞ := by
  set F : E → ℝ≥0∞ := fun y ↦ ∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ
  have hA₁B : closedBall (0 : E) (1 - η) ⊆ ball (0 : E) 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff]
    linarith
  have hsub : ball (0 : E) 1 ⊆ closedBall (0 : E) (1 - η) ∪
      (ball (0 : E) 1 \ closedBall (0 : E) (1 - η)) := by
    intro y hy
    by_cases h : y ∈ closedBall (0 : E) (1 - η)
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have h1 : ∫⁻ y in closedBall (0 : E) (1 - η), F y ∂μ < ∞ := by
    calc ∫⁻ y in closedBall (0 : E) (1 - η), F y ∂μ
        ≤ ∫⁻ _ in closedBall (0 : E) (1 - η), ENNReal.ofReal (9 / (2 * finrank ℝ E)) ∂μ := by
          refine setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_
          have hyB := hA₁B hy
          refine le_trans (lintegral_mono_set ?_) (lintegral_enorm_ballGreen_le hyB)
          intro x hx
          rw [mem_closedBall_zero_iff] at hx
          rw [mem_ball_zero_iff]
          linarith
      _ = ENNReal.ofReal (9 / (2 * finrank ℝ E)) * μ (closedBall (0 : E) (1 - η)) :=
          setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (hμ _ (isCompact_closedBall _ _) hA₁B)
  have h2 : ∫⁻ y in ball (0 : E) 1 \ closedBall (0 : E) (1 - η), F y ∂μ < ∞ := by
    set c : ℝ≥0∞ := volume (closedBall (0 : E) 1) * ENNReal.ofReal (2 / sphereArea E) *
      ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) with hc
    have hcfin : c ≠ ∞ := by
      rw [hc, ENNReal.ofReal_rpow_of_pos hη]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_closedBall_lt_top.ne)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    calc ∫⁻ y in ball (0 : E) 1 \ closedBall (0 : E) (1 - η), F y ∂μ
        ≤ ∫⁻ y in ball (0 : E) 1 \ closedBall (0 : E) (1 - η),
            c * ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ := by
          refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_closedBall)
            fun y hy ↦ ?_
          have hy1 : ‖y‖ < 1 := by simpa using hy.1
          have hy2 : 1 - η < ‖y‖ := by
            have := hy.2
            rw [mem_closedBall_zero_iff, not_le] at this
            exact this
          rw [bdist_ball_zero_one hy.1]
          exact lintegral_closedBall_enorm_ballGreen_le hη hy1.le hy2
      _ = c * ∫⁻ y in ball (0 : E) 1 \ closedBall (0 : E) (1 - η),
            ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ := lintegral_const_mul' _ _ hcfin
      _ ≤ c * ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ :=
          mul_le_mul' le_rfl (lintegral_mono_set sdiff_subset)
      _ < ∞ := ENNReal.mul_lt_top hcfin.lt_top (lintegral_bdist_lt_top_of_isCarlesonOn hcarl)
  calc ∫⁻ y in ball (0 : E) 1, F y ∂μ
      ≤ ∫⁻ y in closedBall (0 : E) (1 - η) ∪ (ball (0 : E) 1 \ closedBall (0 : E) (1 - η)),
          F y ∂μ := lintegral_mono_set hsub
    _ ≤ _ + _ := lintegral_union_le _ _ _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨h1, h2⟩

/-- **Integrability for Fubini**: if `δ dμ` is Carleson and `μ` is finite on the compact subsets
of `B`, then `(x, y) ↦ G(x, y) ΔΦ(x)` is integrable for `dx × μ|_B`, for every test function `Φ`
on `B` (split `y` into `|y| ≤ 1 − η`, where `μ` is finite and `∫|G(·, y)| ≤ 9/(2n)`, and
`|y| > 1 − η`, where `|G(x, y)| ≲ δ(y)` on `supp Φ ⊆ B̄(0, 1 − 2η)`). -/
theorem integrable_ballGreen_mul_laplacian [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {Φ : E → ℝ} (hΦ : IsTestFunction (ball (0 : E) 1) Φ) :
    Integrable (Function.uncurry fun x y ↦ ballGreen x y * Δ Φ x)
      (volume.prod (μ.restrict (ball (0 : E) 1))) := by
  have : SigmaFinite (μ.restrict (ball (0 : E) 1)) := sigmaFinite_restrict isOpen_ball hμ
  have hΔc : Continuous (Δ Φ) := hΦ.laplacian.1.continuous
  have hΔk : HasCompactSupport (Δ Φ) := hΦ.laplacian.2.1
  obtain ⟨r', hr', hKr'⟩ :=
    exists_pos_lt_subset_ball one_pos (isClosed_tsupport Φ) hΦ.tsupport_subset
  obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support hΔk
  set η := (1 - r') / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith [hr'.2]
  have hr'eq : 1 - 2 * η = r' := by rw [hηdef]; ring
  have hΔzero : ∀ x, x ∉ closedBall (0 : E) (1 - 2 * η) → Δ Φ x = 0 := by
    intro x hx
    refine laplacian_eq_zero_of_notMem_tsupport fun hxK ↦ hx ?_
    rw [hr'eq]
    exact ball_subset_closedBall (hKr' hxK)
  set F : E → ℝ≥0∞ := fun y ↦ ∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ
  have hmeas : Measurable (Function.uncurry fun x y ↦ ballGreen x y * Δ Φ x) :=
    measurable_ballGreen.mul (hΔc.measurable.comp measurable_fst)
  have hFfin := lintegral_lintegral_enorm_ballGreen_lt_top hμ hcarl hη
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  calc ∫⁻ y, ∫⁻ x, ‖ballGreen x y * Δ Φ x‖ₑ ∂volume ∂(μ.restrict (ball (0 : E) 1))
      ≤ ∫⁻ y, ENNReal.ofReal M * F y ∂(μ.restrict (ball (0 : E) 1)) := by
        refine lintegral_mono fun y ↦ ?_
        calc ∫⁻ x, ‖ballGreen x y * Δ Φ x‖ₑ
            ≤ ∫⁻ x, (closedBall (0 : E) (1 - 2 * η)).indicator
                (fun x ↦ ENNReal.ofReal M * ‖ballGreen x y‖ₑ) x := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ closedBall (0 : E) (1 - 2 * η)
              · rw [indicator_of_mem hx, eNorm_mul, mul_comm]
                refine mul_le_mul' ?_ le_rfl
                rw [Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (by simpa using hM x)
              · rw [indicator_of_notMem hx, hΔzero x hx]
                simp
          _ = ENNReal.ofReal M * F y := by
              rw [lintegral_indicator measurableSet_closedBall,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal M * ∫⁻ y in ball (0 : E) 1, F y ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFfin

/-- **The Green potential solves `Δ G[μ] = μ`** on `B`, and it is bounded there, provided
`δ dμ` is Carleson and `x ↦ ∫_B |G(x, ·)| dμ` is bounded on `B`. -/
theorem isWeakLaplacian_ballGreenPotential [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {C : ℝ} (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    (∀ x ∈ ball (0 : E) 1, ‖ballGreenPotential μ x‖ₑ ≤ ENNReal.ofReal C) ∧
      IsWeakLaplacian (ball (0 : E) 1) (ballGreenPotential μ) μ := by
  have : SigmaFinite (μ.restrict (ball (0 : E) 1)) := sigmaFinite_restrict isOpen_ball hμ
  have hbound : ∀ x ∈ ball (0 : E) 1, ‖ballGreenPotential μ x‖ₑ ≤ ENNReal.ofReal C := fun x hx ↦
    (eNorm_integral_le_lintegral_eNorm _).trans (hC x hx)
  refine ⟨hbound, ?_, ?_⟩
  · have hsm : StronglyMeasurable (ballGreenPotential μ) :=
      StronglyMeasurable.integral_prod_right (f := fun x y ↦ ballGreen x y)
        (ν := μ.restrict (ball (0 : E) 1)) measurable_ballGreen.stronglyMeasurable
    have hb : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), ‖ballGreenPotential μ x‖ ≤ max C 0 := by
      refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
      have h1 := hbound x hx
      rw [← ofReal_norm] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1
        (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    exact (IntegrableOn.of_bound measure_ball_lt_top hsm.aestronglyMeasurable _
      hb).locallyIntegrableOn
  · intro Φ hΦ
    have hint := integrable_ballGreen_mul_laplacian hμ hcarl hΦ
    calc ∫ x, ballGreenPotential μ x * Δ Φ x
        = ∫ x, (∫ y, ballGreen x y * Δ Φ x ∂(μ.restrict (ball (0 : E) 1))) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only
          rw [integral_mul_const]
          rfl
      _ = ∫ y, (∫ x, ballGreen x y * Δ Φ x) ∂(μ.restrict (ball (0 : E) 1)) :=
          integral_integral_swap (f := fun x y ↦ ballGreen x y * Δ Φ x) hint
      _ = ∫ y, Φ y ∂(μ.restrict (ball (0 : E) 1)) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          exact integral_ballGreen_mul_laplacian hΦ hy
      _ = ∫ y, Φ y ∂μ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hΦ.eq_zero_of_notMem hy

end BrOC
