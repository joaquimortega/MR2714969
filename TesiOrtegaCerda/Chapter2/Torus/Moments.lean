/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Torus.Corner

/-!
# M22: the moments of a function on an annulus, and Hankel determinants

The moments `∮ ζ ^ k F(ζ) dζ`, `k ≥ 0`, of a function holomorphic on `r < |ζ| < 1` vanish
exactly when `F` extends to the disc. A linear relation between the columns of the Hankel matrix
of a sequence is detected by the determinants of order `N + 1`.

Blueprint `M22_RudinDn.md`; this is part of C2 of `reviews/rv5_M21_M22.md`.
-/

@[expose] public section

open Metric Set Filter Topology Complex Polynomial
open scoped Real

namespace Tesi.Torus

variable {r : ℝ}

/-- The `k`-th moment of `F` on the circle `|ζ| = ρ`, that is, `(2πi)⁻¹ ∮ ζ ^ k F(ζ) dζ`. -/
noncomputable def moment (F : ℂ → ℂ) (ρ : ℝ) (k : ℕ) : ℂ :=
  Real.circleAverage (fun ζ ↦ ζ ^ (k + 1) * F ζ) 0 ρ

theorem moment_eq_of_annulus {F : ℂ → ℂ} (hr : 0 ≤ r) (hF : DifferentiableOn ℂ F (COC.annulus r 1))
    {ρ ρ' : ℝ} (h1 : r < ρ) (h1' : ρ < 1) (h2 : r < ρ') (h2' : ρ' < 1) (k : ℕ) :
    moment F ρ k = moment F ρ' k :=
  COC.circleAverage_eq_of_annulus hr h1 h1' h2 h2' ((differentiableOn_id.pow (k + 1)).mul hF)

theorem moment_eq_zero_of_ball {F G : ℂ → ℂ} {R ρ : ℝ} (hG : DifferentiableOn ℂ G (ball 0 R))
    (hρ : 0 ≤ ρ) (hρR : ρ < R) (h : EqOn F G (sphere 0 ρ)) (k : ℕ) : moment F ρ k = 0 := by
  have hd : DifferentiableOn ℂ (fun ζ ↦ ζ ^ (k + 1) * G ζ) (ball 0 R) :=
    (differentiableOn_id.pow (k + 1)).mul hG
  have h1 : DiffContOnCl ℂ (fun ζ ↦ ζ ^ (k + 1) * G ζ) (ball 0 |ρ|) := by
    rw [abs_of_nonneg hρ]
    exact ⟨hd.mono (ball_subset_ball hρR.le), hd.continuousOn.mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρR))⟩
  have h2 := h1.circleAverage
  rw [zero_pow k.succ_ne_zero, zero_mul] at h2
  rw [moment]
  refine Eq.trans ?_ h2
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  rw [abs_of_nonneg hρ] at hζ
  simp only [h hζ]

theorem moment_polynomial_mul {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ContinuousOn F (sphere 0 ρ)) {A : ℂ[X]} {N : ℕ} (hA : A.natDegree ≤ N) (k : ℕ) :
    moment (fun ζ ↦ A.eval ζ * F ζ) ρ k
      = ∑ b ∈ Finset.range (N + 1), A.coeff b * moment F ρ (k + b) := by
  have e : (fun ζ ↦ ζ ^ (k + 1) * (A.eval ζ * F ζ))
      = fun ζ ↦ ∑ b ∈ Finset.range (N + 1), A.coeff b • (ζ ^ (k + b + 1) * F ζ) := by
    funext ζ
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hA), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rw [moment, e, Real.circleAverage_fun_sum]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Real.circleAverage_fun_smul, smul_eq_mul, moment]
  · intro b _
    refine ContinuousOn.circleIntegrable hρ ?_
    fun_prop

/-- If all the moments vanish, the negative part of the Laurent series is zero. -/
theorem lminus_eq_zero_of_moment {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (sphere 0 ρ)) (h : ∀ k, moment F ρ k = 0) {w : ℂ} (hw : ρ < ‖w‖) :
    COC.lminus ρ F w = 0 := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hρ.trans hw)
  have hne : ∀ ζ ∈ sphere (0 : ℂ) ρ, w - ζ ≠ 0 := by
    intro ζ hζ h0
    rw [sub_eq_zero.1 h0, mem_sphere_zero_iff_norm.1 hζ] at hw
    exact lt_irrefl _ hw
  set K : ℂ → ℂ := fun ζ ↦ ζ / (w - ζ) * F ζ with hK
  have hKc : ContinuousOn K (sphere 0 ρ) :=
    (continuousOn_id.div (continuousOn_const.sub continuousOn_id) hne).mul hF
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hKc
  have hint : ∀ G : ℂ → ℂ, ContinuousOn G (sphere 0 ρ) → CircleIntegrable G 0 ρ :=
    fun G hG ↦ hG.circleIntegrable hρ.le
  have hrem : ∀ M : ℕ, COC.lminus ρ F w = Real.circleAverage (fun ζ ↦ (ζ / w) ^ M * K ζ) 0 ρ := by
    intro M
    induction M with
    | zero =>
      unfold COC.lminus
      simp [hK]
    | succ M ih =>
      have e : EqOn (fun ζ ↦ (ζ / w) ^ M * K ζ)
          (fun ζ ↦ (w ^ (M + 1))⁻¹ • (ζ ^ (M + 1) * F ζ) + (ζ / w) ^ (M + 1) * K ζ)
          (sphere 0 |ρ|) := by
        intro ζ hζ
        rw [abs_of_pos hρ] at hζ
        have := hne ζ hζ
        simp only [hK, smul_eq_mul, div_pow]
        field_simp
        ring
      rw [ih, Real.circleAverage_congr_sphere e, Real.circleAverage_fun_add,
        Real.circleAverage_fun_smul, ← moment, h M, smul_zero, zero_add]
      · exact hint _ (by fun_prop)
      · exact hint _ (((continuousOn_id.div_const w).pow _).mul hKc)
  have hle : ∀ M : ℕ, ‖COC.lminus ρ F w‖ ≤ (ρ / ‖w‖) ^ M * C := by
    intro M
    have hc : ContinuousOn (fun ζ ↦ (ζ / w) ^ M * K ζ) (sphere 0 ρ) :=
      ((continuousOn_id.div_const w).pow _).mul hKc
    rw [hrem M]
    refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
    refine Real.circleAverage_mono_on_of_le_circle (hint _ hc).norm fun ζ hζ ↦ ?_
    rw [abs_of_pos hρ] at hζ
    rw [norm_mul, norm_pow, norm_div, mem_sphere_zero_iff_norm.1 hζ]
    exact mul_le_mul_of_nonneg_left (hC ζ hζ) (by positivity)
  have hlim : Tendsto (fun M : ℕ ↦ (ρ / ‖w‖) ^ M * C) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ / ‖w‖) (by positivity)
      ((div_lt_one (hρ.trans hw)).2 hw)).mul_const C
    rwa [zero_mul] at this
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)

/-- A function on the annulus whose moments vanish extends to the disc. -/
theorem exists_extension_of_moment {F : ℂ → ℂ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hF : DifferentiableOn ℂ F (COC.annulus r 1)) {s : ℝ} (hs : r < s) (hs1 : s < 1)
    (h : ∀ k, moment F s k = 0) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧ EqOn E F (COC.annulus r 1) := by
  refine ⟨extPlus r F, ?_, fun w hw ↦ ?_⟩
  · exact differentiableOn_extPlus (E := ℂ) (Φ := fun _ ↦ F) (w := id) isOpen_ball hr hr1
      (hF.comp differentiableOn_snd fun p hp ↦ hp.2) differentiableOn_id
      fun x hx ↦ mem_ball_zero_iff.1 hx
  · set ρ : ℝ := (r + ‖w‖) / 2 with hρ
    have h1 : r < ρ := by linarith [hw.1]
    have h2 : ρ < ‖w‖ := by linarith [hw.1]
    have h3 : ρ < 1 := h2.trans hw.2
    have h0 : COC.lminus ρ F w = 0 := by
      refine lminus_eq_zero_of_moment (hr.trans_lt h1)
        (hF.continuousOn.mono (COC.sphere_subset_annulus h1 h3)) (fun k ↦ ?_) h2
      rw [moment_eq_of_annulus hr hF h1 h3 hs hs1, h k]
    have := extPlus_add_lminus hr hF h1 h2 hw.2
    rwa [h0, add_zero] at this

/-- A relation between the columns of the Hankel matrix of `c` gives the vanishing of all the
determinants of order `N + 1` in these columns, and conversely. -/
theorem exists_relation_iff_det_eq_zero (c : ℕ → ℂ) (N : ℕ) :
    (∃ α : Fin (N + 1) → ℂ, α ≠ 0 ∧ ∀ k : ℕ, ∑ b, α b * c (k + b) = 0) ↔
      ∀ i : Fin (N + 1) → ℕ, (Matrix.of fun a b : Fin (N + 1) ↦ c (i a + b)).det = 0 := by
  constructor
  · rintro ⟨α, hα, h⟩ i
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α, hα, funext fun a ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h (i a)]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  · intro h
    set v : ℕ → (Fin (N + 1) → ℂ) := fun k b ↦ c (k + b)
    have hlt : Submodule.span ℂ (range v) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun htop ↦ ?_
      obtain ⟨t, htv, htspan, htli⟩ := exists_linearIndependent ℂ (range v)
      rw [htop] at htspan
      let B : Module.Basis t ℂ (Fin (N + 1) → ℂ) := Module.Basis.mk htli (by
        rw [Subtype.range_coe]
        exact htspan.ge)
      have := Module.Finite.finite_basis B
      have := Fintype.ofFinite t
      have hcard : Fintype.card t = N + 1 := by
        rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
      let e : Fin (N + 1) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
      choose i hi using fun a ↦ htv (e a).property
      have hli : LinearIndependent ℂ (Matrix.of fun a b : Fin (N + 1) ↦ c (i a + b)).row := by
        have e' : (Matrix.of fun a b : Fin (N + 1) ↦ c (i a + b)).row
            = (fun x : t ↦ (x : Fin (N + 1) → ℂ)) ∘ e :=
          funext fun a ↦ hi a
        rw [e']
        exact htli.comp e e.injective
      have hunit := Matrix.linearIndependent_row_iff_isUnit.1 hli
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero (h i)
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    refine ⟨fun b ↦ φ (Pi.single b 1), fun h0 ↦ hφ0 ?_, fun k ↦ ?_⟩
    · exact (Pi.basisFun ℂ (Fin (N + 1))).ext fun b ↦ by simpa using congrFun h0 b
    · have h1 : φ (v k) = 0 := by
        have : φ (v k) ∈ Submodule.map φ (Submodule.span ℂ (range v)) :=
          Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self k))
        rwa [hφ, Submodule.mem_bot] at this
      rw [← h1]
      conv_rhs => rw [pi_eq_sum_univ' (v k), map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

end Tesi.Torus
