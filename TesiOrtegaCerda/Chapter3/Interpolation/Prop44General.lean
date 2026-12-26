/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import BerndtssonOrtegaCerda.Uniform.Canonical
import TesiOrtegaCerda.Chapter3.Interpolation.Prop44Radius
import TesiOrtegaCerda.Chapter3.Interpolation.WeightDefs
import TesiOrtegaCerda.Chapter3.SubharmonicPlane

/-!
# Proposition 4.4 for every subharmonic weight

Blueprint `M50_GeneralData.md`, part A. The weight is regularized by convolution. The solutions for
the regularized weights differ by entire functions; Montel's theorem and Fatou's lemma give the
solution for the original weight.
-/

open MeasureTheory Metric Set Filter Topology BOC Complex
open AnalysisToolkit (mollifierKernel mollifierKernel_nonneg integral_mollifierKernel_sub)
open AnalysisToolkit (mollifierKernel_eq_zero)
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

variable {ψ : ℂ → EReal}

/-! ### The supremum of the weight -/

/-- `sup_{|ζ - z| < r} ψ(ζ)`. -/
private def supDisc (ψ : ℂ → EReal) (r : ℝ) (z : ℂ) : EReal := ⨆ ζ ∈ ball z r, ψ ζ

private lemma supDisc_ne_top (hψ : Chapter2.IsSubharmonicOn univ ψ) (r : ℝ) (z : ℂ) :
    supDisc ψ r z ≠ ⊤ := by
  obtain ⟨M, hM⟩ := Chapter3.exists_le_closedBall hψ (‖z‖ + r)
  refine ne_top_of_le_ne_top (EReal.coe_ne_top M) (iSup₂_le fun ζ hζ ↦ hM ζ ?_)
  exact closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm])
    (ball_subset_closedBall hζ)

private lemma supDisc_ne_bot (hψ : Chapter2.IsSubharmonicOn univ ψ) (hne : ∃ z, ψ z ≠ ⊥) {r : ℝ}
    (hr : 0 < r) (z : ℂ) : supDisc ψ r z ≠ ⊥ := by
  obtain ⟨ζ, hζ, hζb⟩ : ∃ ζ ∈ ball z r, ψ ζ ≠ ⊥ := by
    by_contra! h
    have h1 : ball z r ⊆ {ζ | ¬ ψ ζ ≠ ⊥} := fun ζ hζ ↦ not_not.2 (h ζ hζ)
    exact (measure_ball_pos volume z hr).ne'
      (measure_mono_null h1 (Chapter3.ae_ne_bot hψ hne))
  exact ne_bot_of_le_ne_bot hζb (le_iSup₂ (f := fun ζ (_ : ζ ∈ ball z r) ↦ ψ ζ) ζ hζ)

private lemma toReal_le_supDisc (hψ : Chapter2.IsSubharmonicOn univ ψ) {r : ℝ} {z ζ : ℂ}
    (hζ : ζ ∈ ball z r) (hb : ψ ζ ≠ ⊥) : (ψ ζ).toReal ≤ (supDisc ψ r z).toReal :=
  EReal.toReal_le_toReal (le_iSup₂ (f := fun ζ (_ : ζ ∈ ball z r) ↦ ψ ζ) ζ hζ) hb
    (supDisc_ne_top hψ r z)

private lemma measurable_supDisc (ψ : ℂ → EReal) (r : ℝ) : Measurable (supDisc ψ r) := by
  refine LowerSemicontinuous.measurable fun z a ha ↦ ?_
  obtain ⟨ζ, hζ⟩ := lt_iSup_iff.1 ha
  obtain ⟨hζb, hζa⟩ := lt_iSup_iff.1 hζ
  have h : ∀ᶠ z' in 𝓝 z, z' ∈ ball ζ r := isOpen_ball.mem_nhds (mem_ball_comm.1 hζb)
  filter_upwards [h] with z' hz'
  exact hζa.trans_le
    (le_iSup₂ (f := fun ζ (_ : ζ ∈ ball z' r) ↦ ψ ζ) ζ (mem_ball_comm.1 hz'))

private lemma exists_supDisc_le (hψ : Chapter2.IsSubharmonicOn univ ψ) (hne : ∃ z, ψ z ≠ ⊥)
    {r : ℝ} (hr : 0 < r) (R : ℝ) : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) R, (supDisc ψ r z).toReal ≤ M := by
  obtain ⟨M, hM⟩ := Chapter3.exists_le_closedBall hψ (R + r)
  refine ⟨M, fun z hz ↦ ?_⟩
  refine (EReal.toReal_le_toReal (iSup₂_le fun ζ hζ ↦ hM ζ ?_) (supDisc_ne_bot hψ hne hr z)
    (EReal.coe_ne_top M)).trans_eq (EReal.toReal_coe M)
  rw [mem_closedBall_zero_iff]
  rw [mem_ball_zero_iff] at hz
  rw [mem_ball, dist_eq_norm] at hζ
  have := norm_add_le (ζ - z) z
  rw [sub_add_cancel] at this
  linarith

/-- The supremum of a mollification over a disc of radius `r / 2`. -/
private lemma supBall_moll_le (hψ : Chapter2.IsSubharmonicOn univ ψ) (hne : ∃ z, ψ z ≠ ⊥)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r / 2) (z : ℂ) :
    supBall (Chapter3.moll (fun w ↦ (ψ w).toReal) s) (r / 2) z ≤ (supDisc ψ r z).toReal := by
  have : Nonempty (ball z (r / 2)) := ⟨⟨z, mem_ball_self (by positivity)⟩⟩
  refine ciSup_le fun ζ ↦ ?_
  have hζ := mem_ball.1 ζ.property
  have hint := Chapter3.integrable_kernel_mul hψ hne hs ζ
  have hk : Integrable fun w ↦ mollifierKernel s (w - ζ) := by
    by_contra h
    have := integral_mollifierKernel_sub hs (ζ : ℂ)
    rw [integral_undef h] at this
    exact zero_ne_one this
  rw [Chapter3.moll_eq_integral_kernel_mul]
  refine (integral_mono_ae hint (hk.mul_const (supDisc ψ r z).toReal) ?_).trans_eq ?_
  · filter_upwards [Chapter3.ae_ne_bot hψ hne] with w hw
    by_cases hws : w ∈ ball (ζ : ℂ) s
    · refine mul_le_mul_of_nonneg_left (toReal_le_supDisc hψ ?_ hw) (mollifierKernel_nonneg hs _)
      rw [mem_ball] at hws ⊢
      linarith [dist_triangle w ζ z]
    · rw [mem_ball, dist_eq_norm, not_lt] at hws
      simp [mollifierKernel_eq_zero hs hws]
  · rw [integral_mul_const, integral_mollifierKernel_sub hs, one_mul]

/-! ### Local bounds and the limit -/

private lemma sq_le_one_add_rpow {p : ℝ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · have := pow_le_one₀ (n := 2) hx h
    linarith [Real.rpow_nonneg hx p]
  · have : x ^ (2 : ℝ) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le h hp
    rw [Real.rpow_two] at this
    linarith

/-- The bound of `∫ |u|^p` on a disc by the weighted integral. -/
private lemma lintegral_ball_le {p : ℝ} (hp : 0 ≤ p) {S : ℂ → ℝ} {R M : ℝ}
    (hS : ∀ z ∈ ball (0 : ℂ) R, S z ≤ M) (u : ℂ → ℂ) :
    ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖u z‖ ^ p) ≤ ENNReal.ofReal (Real.exp (p / 2 * M)) *
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * S z)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)).trans
    (setLIntegral_le_lintegral (ball (0 : ℂ) R) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ Real.exp (p / 2 * M) * Real.exp (-(p / 2) * S z) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [hS z hz]
  calc ‖u z‖ ^ p = ‖u z‖ ^ p * 1 := (mul_one _).symm
    _ ≤ ‖u z‖ ^ p * (Real.exp (p / 2 * M) * Real.exp (-(p / 2) * S z)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (norm_nonneg _) p)
    _ = _ := by ring

/-- A sequence of entire functions that is bounded in `L²` on every disc is locally bounded. -/
private lemma isLocallyBoundedOn_of_lintegral {h : ℕ → ℂ → ℂ} (hh : ∀ n, Differentiable ℂ (h n))
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ n,
      ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖h n z‖ ^ 2) ≤ ENNReal.ofReal B) :
    TauCeti.IsLocallyBoundedOn h univ := by
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hb (R + 1)
  refine ⟨Real.sqrt (max B 0), fun n z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  have h1 := norm_sq_le_lintegral_ball (a := z) one_pos (hh n).differentiableOn
  have h2 : ball z 1 ⊆ ball (0 : ℂ) (R + 1) := ball_subset_ball' (by
    have := mem_closedBall.1 (hR hz)
    linarith)
  have h3 := (h1.trans (lintegral_mono_set h2)).trans (hB n)
  have h4 : Real.pi * 1 ^ 2 * ‖h n z‖ ^ 2 ≤ max B 0 :=
    (ENNReal.ofReal_le_ofReal_iff (le_max_right B 0)).1
      (h3.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))
  nlinarith [Real.pi_gt_three, sq_nonneg ‖h n z‖]

/-- The solutions of `∂̄u = f` with a uniform weighted bound have a limit with the same bound. -/
private lemma exists_limit_solution {p : ℝ} (hp : 2 ≤ p) {S : ℂ → ℝ} (hSm : Measurable S)
    (hSb : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) R, S z ≤ M) {f : ℂ → ℂ} {u : ℕ → ℂ → ℂ}
    (hu : ∀ n, IsWeakDbarSol univ (u n) f) {J : ℝ≥0∞} (hJ : J ≠ ∞)
    (hI : ∀ n, ∫⁻ z, ENNReal.ofReal (‖u n z‖ ^ p * Real.exp (-(p / 2) * S z)) ≤ J) :
    ∃ v : ℂ → ℂ, IsWeakDbarSol univ v f ∧
      ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ p * Real.exp (-(p / 2) * S z)) ≤ J := by
  have hp0 : 0 ≤ p := by linarith
  have hum : ∀ n, AEStronglyMeasurable (u n) volume := fun n ↦ by
    simpa using (hu n).1.aestronglyMeasurable
  -- the differences are entire
  have hdiff : ∀ n, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ᵐ z, u n z - u 0 z = H z := fun n ↦ by
    have h := (hu n).sub (hu 0)
    rw [sub_self] at h
    obtain ⟨H, hH, hHu⟩ := h.exists_holomorphic isOpen_univ
    exact ⟨H, differentiableOn_univ.1 hH, by simpa using hHu⟩
  choose h hh hhu using hdiff
  have hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n,
      ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖h n z‖ ^ 2) ≤ ENNReal.ofReal B := by
    intro R
    obtain ⟨M, hM⟩ := hSb R
    set A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (p / 2 * M)) * J
    have hA : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ
    set T : ℝ≥0∞ := 4 * volume (ball (0 : ℂ) R) + 2 * A + 2 * A
    have hT : T ≠ ∞ := by
      simp only [T, ne_eq, ENNReal.add_eq_top, not_or]
      exact ⟨⟨ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne,
        ENNReal.mul_ne_top (by norm_num) hA⟩, ENNReal.mul_ne_top (by norm_num) hA⟩
    refine ⟨T.toReal, fun n ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hT]
    have hb := fun k ↦ (lintegral_ball_le hp0 hM (u k)).trans (mul_le_mul_right (hI k) _)
    have hpt : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), ENNReal.ofReal (‖h n z‖ ^ 2) ≤
        4 + 2 * ENNReal.ofReal (‖u n z‖ ^ p) + 2 * ENNReal.ofReal (‖u 0 z‖ ^ p) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hhu n] with z hz
      have e : (4 : ℝ≥0∞) + 2 * ENNReal.ofReal (‖u n z‖ ^ p) + 2 * ENNReal.ofReal (‖u 0 z‖ ^ p) =
          ENNReal.ofReal (4 + 2 * ‖u n z‖ ^ p + 2 * ‖u 0 z‖ ^ p) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul zero_le_two]
        norm_num
      rw [e, ← hz]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := norm_sub_le (u n z) (u 0 z)
      have h2 := sq_le_one_add_rpow hp (norm_nonneg (u n z))
      have h3 := sq_le_one_add_rpow hp (norm_nonneg (u 0 z))
      nlinarith [norm_nonneg (u n z - u 0 z), sq_nonneg (‖u n z‖ - ‖u 0 z‖)]
    refine (lintegral_mono_ae hpt).trans ?_
    have hm : ∀ k, AEMeasurable (fun z ↦ 2 * ENNReal.ofReal (‖u k z‖ ^ p))
        (volume.restrict (ball (0 : ℂ) R)) := fun k ↦
      (((hum k).restrict.norm.aemeasurable.pow_const p).ennreal_ofReal).const_mul 2
    rw [lintegral_add_right' _ (hm 0), lintegral_add_right' _ (hm n), setLIntegral_const,
      lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_right (hb n) _)) (mul_le_mul_right (hb 0) _)
  obtain ⟨φ, g, -, hg, hlim⟩ := TauCeti.montel isOpen_univ (fun n ↦ (hh n).differentiableOn)
    (isLocallyBoundedOn_of_lintegral hh hbd)
  have hpt : ∀ z, Tendsto (fun n ↦ h (φ n) z) atTop (𝓝 (g z)) := fun z ↦
    hlim.tendsto_at (mem_univ z)
  -- the limit
  have hgs : IsWeakDbarSol univ (fun z ↦ -g z) 0 := by
    have hd : DifferentiableOn ℂ (fun z ↦ -g z) univ := hg.neg
    have h1 := isWeakDbarSol_of_contDiffOn isOpen_univ
      ((hd.contDiffOn isOpen_univ (n := 1)).restrict_scalars ℝ)
    refine h1.congr isOpen_univ fun z _ ↦ ?_
    have h2 := ((hd z (mem_univ z)).differentiableAt
      univ_mem).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [dbar, h2.fderiv]
    simp only [Pi.zero_apply]
    change (1 / 2 : ℂ) * ((1 : ℂ) • _ + I * (I • _)) = 0
    simp only [smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * deriv (fun z ↦ -g z) z * I_mul_I
  refine ⟨u 0 - fun z ↦ -g z, by simpa using (hu 0).sub hgs, ?_⟩
  have hae : ∀ᵐ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 ((u 0 - fun z ↦ -g z) z)) := by
    filter_upwards [ae_all_iff.2 hhu] with z hz
    have := (hpt z).const_add (u 0 z)
    refine (this.congr fun n ↦ ?_).trans_eq (by simp)
    rw [← hz (φ n)]
    ring
  have hmeas : ∀ n, AEMeasurable (fun z ↦
      ENNReal.ofReal (‖u (φ n) z‖ ^ p * Real.exp (-(p / 2) * S z))) volume := fun n ↦
    (((hum _).norm.aemeasurable.pow_const p).mul
      (hSm.const_mul _).exp.aemeasurable).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (‖(u 0 - fun z ↦ -g z) z‖ ^ p * Real.exp (-(p / 2) * S z))
      = ∫⁻ z, liminf (fun n ↦
          ENNReal.ofReal (‖u (φ n) z‖ ^ p * Real.exp (-(p / 2) * S z))) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with z hz
        refine (Tendsto.liminf_eq ?_).symm
        exact ENNReal.tendsto_ofReal (((hz.norm.rpow_const (Or.inr hp0))).mul_const _)
    _ ≤ liminf (fun n ↦ ∫⁻ z,
          ENNReal.ofReal (‖u (φ n) z‖ ^ p * Real.exp (-(p / 2) * S z))) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ J := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hI _)

/-! ### The theorem -/

/-- **Proposition 4.4**, for every subharmonic weight. If `ψ ≢ -∞` is subharmonic in `ℂ`,
`Δψ ≥ δ > 0` as a distribution, `2 ≤ p < ∞` and `r > 0`, then `∂̄u = f` has a solution with
`∫ |u|^p e^{-p ψ̃ / 2} ≤ C ∫ |f|^p e^{-p ψ / 2}`, `ψ̃(z) = sup_{|ζ - z| < r} ψ(ζ)`; the constant `C`
depends only on `p`, `δ` and `r`. -/
theorem proposition4_4_subharmonic {p : ℝ} (hp : 2 ≤ p) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ ψ : ℂ → EReal, Chapter2.IsSubharmonicOn univ ψ → (∃ z, ψ z ≠ ⊥) → HasLapGE ψ δ →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f →
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * (ψ z).toReal)) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * (⨆ ζ ∈ ball z r, ψ ζ).toReal)) ≤
            ENNReal.ofReal C *
              ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * (ψ z).toReal)) := by
  obtain ⟨C, hC⟩ := proposition4_4_radius hp hδ (half_pos hr)
  have hp0 : 0 ≤ p / 2 := by linarith
  refine ⟨C, fun ψ hψ hne hlap f hf hfin ↦ ?_⟩
  have hloc := Chapter3.locallyIntegrable_toReal hψ hne
  set s : ℕ → ℝ := fun n ↦ r / 2 / (n + 1)
  have hs : ∀ n, 0 < s n := fun n ↦ by positivity
  have hsr : ∀ n, s n ≤ r / 2 := fun n ↦
    div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  have hle : ∀ n, ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p *
      Real.exp (-(p / 2) * Chapter3.moll (fun w ↦ (ψ w).toReal) (s n) z)) ≤
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * (ψ z).toReal)) := fun n ↦ by
    refine lintegral_mono_ae ?_
    filter_upwards [Chapter3.ae_ne_bot hψ hne] with z hz
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.rpow_nonneg (norm_nonneg _) p))
    linarith [mul_le_mul_of_nonneg_left (Chapter3.le_moll hψ hne (hs n) hz) hp0]
  have hsol := fun n ↦ hC (Chapter3.moll (fun w ↦ (ψ w).toReal) (s n))
    ((Chapter3.contDiff_moll_of_locallyIntegrable hloc (hs n)).of_le (WithTop.coe_le_coe.2 le_top))
    (Chapter3.le_lap_moll_of_locallyIntegrable hloc hlap (hs n)) f hf ((hle n).trans_lt hfin)
  choose u hu huI using hsol
  refine exists_limit_solution hp (S := fun z ↦ (supDisc ψ r z).toReal)
    (measurable_supDisc ψ r).ereal_toReal (exists_supDisc_le hψ hne hr) hu
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) fun n ↦ ?_
  refine le_trans (lintegral_mono fun z ↦ ?_) ((huI n).trans (mul_le_mul_right (hle n) _))
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (Real.rpow_nonneg (norm_nonneg _) p))
  linarith [mul_le_mul_of_nonneg_left (supBall_moll_le hψ hne hr (hs n) (hsr n) z) hp0]

end Tesi.Interpolation
