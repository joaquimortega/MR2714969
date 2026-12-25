/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.CompactwiseLimits.Lemma3Aux

/-!
# M06 — Lemma 3, unit-sphere step for `p = ∞`

The analogue of `Lemma3Finite` for `𝓕^{∞,0}_ψ`: if `f ∈ 𝓕^{∞,0}_ψ` has `‖f‖ = 1` and `Λ` is a
compactwise limit of translates `Γ - a_j`, then `‖f|Λ‖_{ψ,∞} ≥ ε`. Otherwise a `∂̄`-correction of
the cut-off `χ f` gives `g ∈ 𝓕^∞_{φ_j}` of norm `≥ 1/2` with small restriction to `Γ - a_j`.
Here all norms are suprema, so the estimates are pointwise.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- For `f ∈ 𝓕^{∞,0}_ψ` of norm `1` and `ε > 0` there are `R > 3` and `z₀` with
`|f(z₀)| e^{-ψ(z₀)} > 3/4` (`ε ≤ 1/4`),, `|z₀| < R - 1` and `|f| e^{-ψ} ≤ ε` for `|z| ≥ R - 1`. -/
private lemma exists_radius_top {ψ : ℂ → ℝ} {f : ℂ → ℂ} (hf : MemFockZero ψ f)
    (hf_one : fockNorm ψ ∞ f = 1) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ (R : ℝ) (z₀ : ℂ), 3 < R ∧ ‖z₀‖ < R - 1 ∧ 3 / 4 < ‖f z₀‖ * Real.exp (-ψ z₀) ∧
      ∀ z, R - 1 ≤ ‖z‖ → ‖f z‖ * Real.exp (-ψ z) ≤ ε := by
  obtain ⟨K, hK, hK_bd⟩ := (hasBasis_cocompact.tendsto_left_iff.mp hf.2) (Metric.ball 0 ε)
    (Metric.ball_mem_nhds 0 hε)
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0
  have hR₀ : ∀ z : ℂ, R₀ < ‖z‖ → ‖f z‖ * Real.exp (-ψ z) < ε := fun z hz ↦ by
    have hzK : z ∈ Kᶜ := fun hmem ↦ by
      have := mem_closedBall_zero_iff.mp (hKR₀ hmem)
      linarith
    have h1 := mem_ball_zero_iff.mp (hK_bd hzK)
    rwa [Real.norm_of_nonneg (by positivity)] at h1
  have h34_lt : ENNReal.ofReal (3 / 4) < fockNorm ψ ∞ f := by
    rw [hf_one, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  simp only [fockNorm, ↓reduceIte] at h34_lt
  obtain ⟨z₀, hz₀_lt_e⟩ := lt_iSup_iff.mp h34_lt
  have hz₀ : 3 / 4 < ‖f z₀‖ * Real.exp (-ψ z₀) := by
    by_contra hle
    push Not at hle
    exact hz₀_lt_e.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hz₀_lt : ‖z₀‖ ≤ R₀ := by
    by_contra hgt
    have := hR₀ z₀ (not_le.mp hgt)
    linarith
  refine ⟨max R₀ 3 + 2, z₀, by linarith [le_max_right R₀ 3], ?_, hz₀, fun z hz ↦ ?_⟩
  · linarith [le_max_left R₀ 3]
  · exact (hR₀ z (by linarith [le_max_left R₀ 3])).le

/-- Pointwise bound for `f ∂̄χ e^{-φ'}` (`p = ∞`). -/
private lemma norm_dbar_term_top_le {φ' ψ : ℂ → ℝ} {f : ℂ → ℂ} {R Cχ ε : ℝ} {χ : ℂ → ℝ}
    (hχ : IsCutoff R Cχ χ) (hCχ : 0 < Cχ) (hε : 0 ≤ ε)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 1), Real.exp (-φ' z) ≤ 4 / 3 * Real.exp (-ψ z))
    (hfar : ∀ z, R - 1 ≤ ‖z‖ → ‖f z‖ * Real.exp (-ψ z) ≤ ε) (z : ℂ) :
    ‖(f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)‖ₑ ≤ ENNReal.ofReal (2 * Cχ * ε) := by
  obtain ⟨-, -, -, -, hdχ_in, hdχ_out, hdχ_bd⟩ := hχ
  by_cases hz_in : ‖z‖ < R - 1
  · rw [show dbar (BOC.cplx χ) z = 0 from hdχ_in z hz_in]; simp
  · by_cases hz_out : R < ‖z‖
    · rw [show dbar (BOC.cplx χ) z = 0 from hdχ_out z hz_out]; simp
    · push Not at hz_in hz_out
      have hzD : z ∈ closedBall (0 : ℂ) (R + 1) := by
        rw [mem_closedBall, dist_zero_right]; linarith
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc ‖f z‖ * ‖dbar (BOC.cplx χ) z‖ * Real.exp (-φ' z)
          ≤ ‖f z‖ * Cχ * ((4 / 3) * Real.exp (-ψ z)) := by
            gcongr
            · exact hdχ_bd z
            · exact hφψ z hzD
        _ = Cχ * (4 / 3) * (‖f z‖ * Real.exp (-ψ z)) := by ring
        _ ≤ Cχ * (4 / 3) * ε := by gcongr; exact hfar z hz_in
        _ ≤ 2 * Cχ * ε := by
            have : 0 ≤ Cχ * ε := mul_nonneg hCχ.le hε
            nlinarith

/-- The `∂̄`-corrected function for `p = ∞`: `g = χ f - ũ` is entire with
`|ũ| e^{-φ'} ≤ 2 C_A C_χ ε` pointwise. -/
private lemma exists_correction_top {φ' ψ : ℂ → ℝ} {C_A Cχ ε R : ℝ} (hCA : 0 < C_A)
    (hCχ : 0 < Cχ) (hε : 0 ≤ ε) (hφ'c : Continuous φ') (hA : DbarSolvable φ' ∞ C_A)
    {χ : ℂ → ℝ} (hχ : IsCutoff R Cχ χ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 1), Real.exp (-φ' z) ≤ 4 / 3 * Real.exp (-ψ z))
    (hfar : ∀ z, R - 1 ≤ ‖z‖ → ‖f z‖ * Real.exp (-ψ z) ≤ ε) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, ‖(χ z : ℂ) * f z - g z‖ * Real.exp (-φ' z) ≤ 2 * C_A * Cχ * ε := by
  have hF_aesm : AEStronglyMeasurable
      (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) volume :=
    ((hf.continuous.mul (continuous_dbar_cplx hχ.1)).mul
      (Complex.continuous_ofReal.comp hφ'c.neg.rexp)).aestronglyMeasurable
  have hF_norm : eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) ∞
      volume ≤ ENNReal.ofReal (2 * Cχ * ε) := by
    rw [eLpNorm_exponent_top hF_aesm, eLpNormEssSup_eq_essSup_eNorm]
    exact essSup_le_of_ae_le _
      (ae_of_all _ (norm_dbar_term_top_le hχ hCχ hε hφψ hfar))
  obtain ⟨g, hg, hnorm⟩ :=
    exists_dbar_correction hA hχ.1 hf (hF_norm.trans_lt ENNReal.ofReal_lt_top)
  have hnorm_le : eLpNorm (fun z ↦ ((χ z : ℂ) * f z - g z) * (Real.exp (-φ' z) : ℂ)) ∞ volume ≤
      ENNReal.ofReal (2 * C_A * Cχ * ε) := by
    refine hnorm.trans ?_
    calc ENNReal.ofReal C_A *
          eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) ∞ volume
        ≤ ENNReal.ofReal C_A * ENNReal.ofReal (2 * Cχ * ε) := by gcongr
      _ = ENNReal.ofReal (2 * C_A * Cχ * ε) := by
          rw [← ENNReal.ofReal_mul hCA.le]; congr 1; ring
  have hc : Continuous fun w ↦ ((χ w : ℂ) * f w - g w) * (Real.exp (-φ' w) : ℂ) :=
    (((Complex.continuous_ofReal.comp hχ.1.continuous).mul hf.continuous).sub hg.continuous).mul
      (continuous_ofReal.comp hφ'c.neg.rexp)
  refine ⟨g, hg, fun z ↦ ?_⟩
  have hpt := pointwise_le_of_eLpNorm_infty_le hc (by positivity) hnorm_le z
  simpa only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpt

/-- The corrected function lies in `𝓕^∞_{φ'}`, with `|g| e^{-φ'} ≤ 4/3 + K`. -/
private lemma memFock_top_of_correction {φ' ψ : ℂ → ℝ} {R Cχ K : ℝ} {χ : ℂ → ℝ}
    (hχ : IsCutoff R Cχ χ) {f g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hf_le1 : ∀ z, ‖f z‖ * Real.exp (-ψ z) ≤ 1)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 1), Real.exp (-φ' z) ≤ 4 / 3 * Real.exp (-ψ z))
    (hũ : ∀ z, ‖(χ z : ℂ) * f z - g z‖ * Real.exp (-φ' z) ≤ K) : MemFock φ' ∞ g := by
  refine ⟨hg, ?_⟩
  obtain ⟨-, hχ01, -, hχ0, -⟩ := hχ
  simp only [fockNorm, ↓reduceIte]
  refine (iSup_le (a := ENNReal.ofReal (4 / 3 + K)) fun z ↦
    ENNReal.ofReal_le_ofReal ?_).trans_lt ENNReal.ofReal_lt_top
  have hh_le : ‖(χ z : ℂ) * f z‖ * Real.exp (-φ' z) ≤ 4 / 3 := by
    by_cases hzR : R ≤ ‖z‖
    · rw [hχ0 z hzR]; norm_num
    · have hzD : z ∈ closedBall (0 : ℂ) (R + 1) := by
        rw [mem_closedBall, dist_zero_right]; linarith [not_le.mp hzR]
      have hχ_le1 : |χ z| ≤ 1 := by rw [abs_of_nonneg (hχ01 z).1]; exact (hχ01 z).2
      calc ‖(χ z : ℂ) * f z‖ * Real.exp (-φ' z)
          = |χ z| * (‖f z‖ * Real.exp (-φ' z)) := by
            simp [Real.norm_eq_abs, mul_assoc]
        _ ≤ 1 * (‖f z‖ * ((4 / 3) * Real.exp (-ψ z))) := by gcongr; exact hφψ z hzD
        _ = 4 / 3 * (‖f z‖ * Real.exp (-ψ z)) := by ring
        _ ≤ 4 / 3 * 1 := by gcongr; exact hf_le1 z
        _ = 4 / 3 := mul_one _
  calc ‖g z‖ * Real.exp (-φ' z)
      = ‖(χ z : ℂ) * f z - ((χ z : ℂ) * f z - g z)‖ * Real.exp (-φ' z) := by
        rw [sub_sub_cancel]
    _ ≤ (‖(χ z : ℂ) * f z‖ + ‖(χ z : ℂ) * f z - g z‖) * Real.exp (-φ' z) := by
        gcongr; exact norm_sub_le _ _
    _ = ‖(χ z : ℂ) * f z‖ * Real.exp (-φ' z) + ‖(χ z : ℂ) * f z - g z‖ * Real.exp (-φ' z) :=
        add_mul _ _ _
    _ ≤ 4 / 3 + K := add_le_add hh_le (hũ z)

/-- Lower bound `‖g‖_{φ',∞} ≥ 1/2` from the value at the point `z₀` where `f` is large. -/
private lemma fockNorm_low_top {φ' : ℂ → ℝ} {z₀ : ℂ} {f g ũ : ℂ → ℂ}
    (hg : g z₀ = f z₀ - ũ z₀) (hf_ge : 9 / 16 ≤ ‖f z₀‖ * Real.exp (-φ' z₀))
    (hu : ‖ũ z₀‖ * Real.exp (-φ' z₀) ≤ 1 / 16) :
    ENNReal.ofReal (1 / 2) ≤ fockNorm φ' ∞ g := by
  simp only [fockNorm, ↓reduceIte]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_iSup (fun w ↦ ENNReal.ofReal (‖g w‖ * Real.exp (-φ' w))) z₀)
  have hnorm_sub : ‖f z₀‖ - ‖ũ z₀‖ ≤ ‖g z₀‖ := by
    rw [hg]
    exact norm_sub_norm_le _ _
  calc (1 / 2 : ℝ) ≤ 9 / 16 - 1 / 16 := by norm_num
    _ ≤ ‖f z₀‖ * Real.exp (-φ' z₀) - ‖ũ z₀‖ * Real.exp (-φ' z₀) := by linarith
    _ = (‖f z₀‖ - ‖ũ z₀‖) * Real.exp (-φ' z₀) := by ring
    _ ≤ ‖g z₀‖ * Real.exp (-φ' z₀) := by gcongr

/-- Pointwise bound `|g| e^{-φ'} ≤ 3ε + K` on `Q`, using that `Q` is Fréchet-close to `Λ` on
`closedBall 0 (R+1)` and `‖f|Λ‖ < ε`. -/
private lemma seqNorm_top_le {φ' ψ : ℂ → ℝ} {Q Λ : Set ℂ} {R Cχ K ε ρ ρ₀ : ℝ} {χ : ℂ → ℝ}
    (hχ : IsCutoff R Cχ χ) {f g : ℂ → ℂ} (hε : 0 < ε)
    (hlt : seqNorm ψ ∞ Λ f < ENNReal.ofReal ε)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 1), Real.exp (-φ' z) ≤ 4 / 3 * Real.exp (-ψ z))
    (hũ : ∀ z, ‖(χ z : ℂ) * f z - g z‖ * Real.exp (-φ' z) ≤ K)
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ ρ₀) (hρ2 : ρ ≤ 1 / 2)
    (hfr : frechetDist ((Q ∩ closedBall 0 (R + 1)) ∪ frontier (closedBall 0 (R + 1)))
      ((Λ ∩ closedBall 0 (R + 1)) ∪ frontier (closedBall 0 (R + 1))) < ENNReal.ofReal ρ)
    (huc : ∀ x ∈ closedBall (0 : ℂ) (R + 1), ∀ y ∈ closedBall (0 : ℂ) (R + 1), dist x y < ρ₀ →
      dist (‖f x‖ * Real.exp (-ψ x)) (‖f y‖ * Real.exp (-ψ y)) < ε) :
    seqNorm φ' ∞ Q g ≤ ENNReal.ofReal (3 * ε + K) := by
  obtain ⟨-, hχ01, -, hχ0, -⟩ := hχ
  simp only [seqNorm, ↓reduceIte]
  refine iSup₂_le fun γ hγQ ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hγR : R ≤ ‖γ‖
  · have := hũ γ
    rw [hχ0 γ hγR] at this
    simpa using this.trans (by linarith)
  · push Not at hγR
    have hγD : γ ∈ closedBall (0 : ℂ) (R + 1) := by rw [mem_closedBall, dist_zero_right]; linarith
    have hinf : infEDist γ ((Λ ∩ closedBall 0 (R + 1)) ∪ frontier (closedBall 0 (R + 1))) <
        ENNReal.ofReal ρ :=
      (infEDist_le_frechetDist_of_mem (Or.inl ⟨hγQ, hγD⟩)).trans_lt hfr
    obtain ⟨w, hw, hdw⟩ := (infEDist_lt_ofReal_iff hρ_pos).mp hinf
    rcases hw with ⟨hwΛ, hwD⟩ | hwf
    · have hosc := huc γ hγD w hwD (hdw.trans_le hρ1)
      have hw_le : ‖f w‖ * Real.exp (-ψ w) ≤ ε := by
        have h1 : ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w)) ≤ ENNReal.ofReal ε := by
          refine le_trans ?_ hlt.le
          simp only [seqNorm, ↓reduceIte]
          exact le_iSup₂ (f := fun l _ ↦ ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l))) w hwΛ
        rwa [ENNReal.ofReal_le_ofReal_iff hε.le] at h1
      have hfγ_le : ‖f γ‖ * Real.exp (-ψ γ) ≤ 2 * ε := by
        have h1 : ‖f γ‖ * Real.exp (-ψ γ) - ‖f w‖ * Real.exp (-ψ w) ≤ ε :=
          (abs_lt.mp hosc).2.le
        linarith
      have hχ_le1 : |χ γ| ≤ 1 := by rw [abs_of_nonneg (hχ01 γ).1]; exact (hχ01 γ).2
      have hhγ : ‖(χ γ : ℂ) * f γ‖ * Real.exp (-φ' γ) ≤ 3 * ε := by
        calc ‖(χ γ : ℂ) * f γ‖ * Real.exp (-φ' γ)
            = |χ γ| * (‖f γ‖ * Real.exp (-φ' γ)) := by simp [Real.norm_eq_abs, mul_assoc]
          _ ≤ 1 * (‖f γ‖ * ((4 / 3) * Real.exp (-ψ γ))) := by gcongr; exact hφψ γ hγD
          _ = (4 / 3) * (‖f γ‖ * Real.exp (-ψ γ)) := by ring
          _ ≤ (4 / 3) * (2 * ε) := by gcongr
          _ ≤ 3 * ε := by linarith
      calc ‖g γ‖ * Real.exp (-φ' γ)
          = ‖(χ γ : ℂ) * f γ - ((χ γ : ℂ) * f γ - g γ)‖ * Real.exp (-φ' γ) := by
            rw [sub_sub_cancel]
        _ ≤ (‖(χ γ : ℂ) * f γ‖ + ‖(χ γ : ℂ) * f γ - g γ‖) * Real.exp (-φ' γ) := by
            gcongr; exact norm_sub_le _ _
        _ = ‖(χ γ : ℂ) * f γ‖ * Real.exp (-φ' γ) +
              ‖(χ γ : ℂ) * f γ - g γ‖ * Real.exp (-φ' γ) := add_mul _ _ _
        _ ≤ 3 * ε + K := add_le_add hhγ (hũ γ)
    · exfalso
      rw [frontier_closedBall' 0 (R + 1), mem_sphere_iff_norm, sub_zero] at hwf
      have htri : R + 1 ≤ ‖γ‖ + dist γ w := by
        rw [← hwf]; simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w γ
      linarith

/-- **Unit-sphere step of Lemma 3 for `p = ∞`:** there is `ε > 0` such that every
`f ∈ 𝓕^{∞,0}_ψ` with `‖f‖ = 1` satisfies `‖f|Λ‖_{ψ,∞} ≥ ε`, when `Γ` is a sampling set for the
translated weights `φ_{a_j}` and `Γ - a_j ⇀ Λ`, `φ_{a_j} → ψ`. -/
lemma lemma3_top_unit {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {a : ℕ → ℂ} {Γ : Set ℂ}
    {C₀ : ℝ≥0} (hC₀ : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) ∞ g →
      fockNorm (phiTrans μ (a j)) ∞ g ≤ C₀ * seqNorm (phiTrans μ (a j)) ∞ ((· - a j) '' Γ) g)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℂ → ℂ, MemFockZero ψ f → fockNorm ψ ∞ f = 1 →
      ENNReal.ofReal ε ≤ seqNorm ψ ∞ Λ f := by
  obtain ⟨C_A, hCA_pos, hA⟩ := exists_dbarSolvable hφ.hm hφ.hmM
  obtain ⟨B₀, hB₀, hderiv_β0⟩ := cutProfile_deriv_bounds
  set C_χ : ℝ := max B₀ 1
  have hCχ_pos : 0 < C_χ := by positivity
  have hderiv : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ C_χ := fun s ↦
    (abs_le.mpr ⟨(hderiv_β0 s).1, (hderiv_β0 s).2.trans hB₀⟩).trans (le_max_left _ _)
  set ε : ℝ := min (1 / 4) (min (1 / (32 * C_A * C_χ))
    (1 / (4 * ((C₀ : ℝ) + 1) * (3 + 2 * C_A * C_χ))))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun f hf hf_one ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεA : 32 * C_A * C_χ * ε ≤ 1 :=
    mul_le_one_of_le_one_div (by positivity) ((min_le_right _ _).trans (min_le_left _ _))
  have hεC : ((C₀ : ℝ) + 1) * (3 + 2 * C_A * C_χ) * ε ≤ 1 / 4 := by
    have := mul_le_one_of_le_one_div (ε := ε) (A := 4 * ((C₀ : ℝ) + 1) * (3 + 2 * C_A * C_χ))
      (by positivity) ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hφ_conv
  have hψc : Continuous ψ := hψ.subharmonic.continuous
  obtain ⟨R, z₀, hR3, hz₀_ball, hz₀, hfar⟩ := exists_radius_top hf hf_one hε hε4
  have hf_cont : Continuous (fun z : ℂ ↦ ‖f z‖ * Real.exp (-ψ z)) :=
    hf.1.1.continuous.norm.mul hψc.neg.rexp
  obtain ⟨ρ₀, hρ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous hf_cont.continuousOn)
    ε hε
  set ρ : ℝ := min ρ₀ (1 / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₀ (by norm_num)
  obtain ⟨j, hj_phi, hj_frechet⟩ := exists_index_phi_frechet (r₁ := R + 1) (r₂ := R + 1)
    hΓ_conv hφ_conv (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)) hρ_pos
  have hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 1),
      3 / 4 * Real.exp (-ψ z) ≤ Real.exp (-phiTrans μ (a j) z) ∧
        Real.exp (-phiTrans μ (a j) z) ≤ 4 / 3 * Real.exp (-ψ z) := fun z hz ↦
    exp_neg_comparison (by norm_num) (by norm_num) (hj_phi z hz)
  have hφ'c := (phiTrans_isBoundedLapWeight hφ (a j)).subharmonic.continuous
  obtain ⟨χ, hχ⟩ : ∃ χ, IsCutoff R C_χ χ := ⟨_, isCutoff_radial (by linarith) hCχ_pos.le hderiv⟩
  obtain ⟨g, hg_diff, hũ⟩ := exists_correction_top hCA_pos hCχ_pos hε.le hφ'c
    (hA _ _ (phiTrans_isBoundedLapWeight hφ (a j)) ∞ le_top) hχ hf.1.1
    (fun z hz ↦ (hφψ z hz).2) hfar
  have hg_mem := memFock_top_of_correction hχ hg_diff (norm_mul_exp_le_one_of_fockNorm_one hf_one)
    (fun z hz ↦ (hφψ z hz).2) hũ
  have hg_seq := seqNorm_top_le hχ hε hlt (fun z hz ↦ (hφψ z hz).2) hũ hρ_pos (min_le_left _ _)
    (min_le_right _ _) hj_frechet huc
  have hz₀D : z₀ ∈ closedBall (0 : ℂ) (R + 1) := by
    rw [mem_closedBall, dist_zero_right]; linarith
  have hχ1 : χ z₀ = 1 := hχ.2.2.1 z₀ hz₀_ball.le
  have hf_ge : 9 / 16 ≤ ‖f z₀‖ * Real.exp (-phiTrans μ (a j) z₀) := by
    have h1 := mul_le_mul_of_nonneg_left (hφψ z₀ hz₀D).1 (norm_nonneg (f z₀))
    linarith
  have hg_low := fockNorm_low_top (z₀ := z₀) (f := f) (g := g)
    (ũ := fun z ↦ (χ z : ℂ) * f z - g z) (by simp only [hχ1]; simp) hf_ge
    ((hũ z₀).trans (by nlinarith [hεA, mul_pos hCA_pos hCχ_pos]))
  have hcontra : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (1 / 2) ≤ fockNorm (phiTrans μ (a j)) ∞ g := hg_low
      _ ≤ C₀ * seqNorm (phiTrans μ (a j)) ∞ ((· - a j) '' Γ) g := hC₀ j g hg_mem
      _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * ENNReal.ofReal ((3 + 2 * C_A * C_χ) * ε) := by
          gcongr
          · rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · refine hg_seq.trans (ENNReal.ofReal_le_ofReal ?_)
            nlinarith
      _ = ENNReal.ofReal (((C₀ : ℝ) + 1) * (3 + 2 * C_A * C_χ) * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hεC
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontra
  linarith

end BD
