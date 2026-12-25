/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.Polar

/-!
# Subharmonic functions of the disc with values in `[-∞, ∞)`

The definition used in Theorem 2.8 of chapter 2 of the thesis, and its basic consequences: the
sub-mean value inequality over discs, local integrability when the function is not identically `-∞`.
-/

public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Tesi.Chapter2

/-- `u : Ω → [-∞, ∞)` is **subharmonic** on `Ω ⊆ ℂ`: it is upper semicontinuous and, for every
closed disc contained in `Ω`, its value at the centre is at most its mean over the circle. The mean
is that of `M - u ≥ 0`, for any upper bound `M` of `u` on the circle; it may be infinite. -/
structure IsSubharmonicOn (Ω : Set ℂ) (u : ℂ → EReal) : Prop where
  upperSemicontinuousOn : UpperSemicontinuousOn u Ω
  lt_top : ∀ z ∈ Ω, u z < ⊤
  submean : ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z r ⊆ Ω → ∀ M : ℝ,
    (∀ w ∈ sphere z r, u w ≤ M) →
      ∫⁻ t in Ioc 0 (2 * Real.pi), ((M : EReal) - u (circleMap z r t)).toENNReal ≤
        ENNReal.ofReal (2 * Real.pi) * ((M : EReal) - u z).toENNReal

namespace Gauss

variable {u : ℂ → EReal}

/-- The function `u` in the disc and `-∞` outside. -/
def extend (u : ℂ → EReal) (w : ℂ) : EReal := if ‖w‖ < 1 then u w else ⊥

/-- In the disc `extend u` is `u`. -/
lemma extend_of_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : extend u w = u w :=
  ite_eq_left (mem_ball_zero_iff.1 hw)

/-- The function `M - v`, where `v` is `u` in the disc and `-∞` outside. -/
def defect (u : ℂ → EReal) (M : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ((M : EReal) - extend u w).toENNReal

/-- The negative part of `u`, infinite outside the disc. -/
def negPart (u : ℂ → EReal) (w : ℂ) : ℝ≥0∞ :=
  (-extend u w).toENNReal

/-- In the disc the defect is `M - u`. -/
lemma defect_of_mem {M : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    defect u M w = ((M : EReal) - u w).toENNReal := by
  rw [defect, extend_of_mem hw]

/-- The extension of a subharmonic function by `-∞` is measurable. -/
lemma measurable_extension (hu : IsSubharmonicOn (ball 0 1) u) :
    Measurable (extend u) := by
  refine measurable_of_Iio fun a ↦ ?_
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ u ⁻¹' Iio a) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hza⟩
    have h := hu.upperSemicontinuousOn z hz a hza
    rw [isOpen_ball.nhdsWithin_eq hz] at h
    exact inter_mem (isOpen_ball.mem_nhds hz) h
  by_cases ha : (⊥ : EReal) < a
  · have : extend u ⁻¹' Iio a = (ball (0 : ℂ) 1 ∩ u ⁻¹' Iio a) ∪ (ball (0 : ℂ) 1)ᶜ := by
      ext w
      by_cases hw : ‖w‖ < 1 <;> simp [extend, hw, ha]
    rw [this]
    exact hopen.measurableSet.union measurableSet_ball.compl
  · rw [not_bot_lt_iff.1 ha, Iio_bot, preimage_empty]
    exact MeasurableSet.empty

/-- The defect is measurable. -/
lemma measurable_defect (hu : IsSubharmonicOn (ball 0 1) u) (M : ℝ) :
    Measurable (defect u M) := by
  have h := measurable_extension hu
  unfold defect
  fun_prop

/-- The negative part is measurable. -/
lemma measurable_negPart (hu : IsSubharmonicOn (ball 0 1) u) : Measurable (negPart u) := by
  have h := measurable_extension hu
  unfold negPart
  fun_prop

/-- On a smaller disc `u` is bounded from above, by a nonnegative constant. -/
lemma exists_bound (hu : IsSubharmonicOn (ball 0 1) u) {R : ℝ} (hR : R < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR
  have key : ∃ M : ℝ, ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M := by
    refine (isCompact_closedBall (0 : ℂ) R).induction_on
      (p := fun s ↦ ∃ M : ℝ, ∀ w ∈ s, u w ≤ M) ⟨0, by simp⟩
      (fun s t hst ⟨M, hM⟩ ↦ ⟨M, fun w hw ↦ hM w (hst hw)⟩) ?_ ?_
    · rintro s t ⟨M, hM⟩ ⟨N, hN⟩
      refine ⟨max M N, ?_⟩
      rintro w (hw | hw)
      · exact (hM w hw).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
      · exact (hN w hw).trans (EReal.coe_le_coe_iff.2 (le_max_right _ _))
    · intro z hz
      obtain ⟨M, hzM, -⟩ := EReal.lt_iff_exists_real_btwn.1 (hu.lt_top z (hsub hz))
      refine ⟨{w | u w < M}, ?_, M, fun w hw ↦ le_of_lt hw⟩
      exact nhdsWithin_mono z hsub (hu.upperSemicontinuousOn z (hsub hz) _ hzM)
  obtain ⟨M, hM⟩ := key
  exact ⟨max M 0, le_max_right _ _, fun w hw ↦
    (hM w hw).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))⟩

/-- The negative part is at most the defect, for `M ≥ 0`. -/
lemma negPart_le_defect {M : ℝ} (hM : 0 ≤ M) (w : ℂ) : negPart u w ≤ defect u M w := by
  refine EReal.toENNReal_le_toENNReal ?_
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_left (EReal.coe_nonneg.2 hM)

/-- The defect is at most the negative part plus `M`. -/
lemma defect_le_negPart_add (M : ℝ) (w : ℂ) :
    defect u M w ≤ negPart u w + ENNReal.ofReal M := by
  unfold defect negPart
  rw [sub_eq_add_neg, add_comm]
  refine EReal.toENNReal_add_le.trans_eq ?_
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top M), EReal.toReal_coe]

/-- The value of `u`, as a real number, in terms of the defect. -/
lemma toReal_eq_of_defect_ne_top {M : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hle : u w ≤ M)
    (h : defect u M w ≠ ∞) : (u w).toReal = M - (defect u M w).toReal := by
  rw [defect_of_mem hw] at h ⊢
  induction hx : u w using EReal.rec with
  | bot => simp [hx] at h
  | top => simp [hx] at hle
  | coe x =>
    rw [hx, EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_sub, EReal.toReal_coe, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toReal_coe, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
    ring

/-- The defect is lower semicontinuous in the disc. -/
lemma lowerSemicontinuousOn_defect (hu : IsSubharmonicOn (ball 0 1) u) (M : ℝ) :
    LowerSemicontinuousOn (defect u M) (ball 0 1) := by
  have hg : Continuous fun x : EReal ↦ ((M : EReal) - x).toENNReal := by
    refine EReal.continuous_toENNReal.comp (continuous_iff_continuousAt.2 fun x ↦ ?_)
    have h : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((M : EReal), -x) :=
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top M)) (Or.inl (EReal.coe_ne_bot M))
    exact h.comp (f := fun y : EReal ↦ ((M : EReal), -y))
      (continuousAt_const.prodMk continuous_neg.continuousAt)
  have hanti : Antitone fun x : EReal ↦ ((M : EReal) - x).toENNReal := fun a b hab ↦
    EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hab)
  have h := hg.comp_upperSemicontinuousOn_antitone hu.upperSemicontinuousOn hanti
  intro z hz a ha
  rw [defect_of_mem hz] at ha
  filter_upwards [h z hz a ha, self_mem_nhdsWithin] with w hw hw'
  rwa [defect_of_mem hw']

/-- The sub-mean value inequality on a circle, for the defect. -/
lemma lintegral_circle_defect_le (hu : IsSubharmonicOn (ball 0 1) u) {M R : ℝ} (hR : R < 1)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : closedBall z r ⊆ closedBall 0 R) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), defect u M (circleMap z r t) ≤
      ENNReal.ofReal (2 * Real.pi) * defect u M z := by
  have hsub : closedBall z r ⊆ ball (0 : ℂ) 1 := hz.trans (closedBall_subset_ball hR)
  have h := hu.submean z r hr hsub M fun w hw ↦ hM w (hz (sphere_subset_closedBall hw))
  rw [defect_of_mem (hsub (mem_closedBall_self hr.le))]
  refine le_of_eq_of_le (lintegral_congr fun t ↦ ?_) h
  rw [defect_of_mem (hsub (circleMap_mem_closedBall z hr.le t))]

/-- The sub-mean value inequality for a radial weight. -/
lemma lintegral_radial_defect_le (hu : IsSubharmonicOn (ball 0 1) u) {M R : ℝ} (hR : R < 1)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M) {z : ℂ} {ε : ℝ}
    (hz : closedBall z ε ⊆ closedBall 0 R) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ w in ball z ε, k ‖w - z‖ * defect u M w ≤
      (∫⁻ w in ball z ε, k ‖w - z‖) * defect u M z := by
  have hmd := measurable_defect hu M
  rw [AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap z ε (by fun_prop),
    AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap z ε (by fun_prop),
    ← lintegral_mul_const'' _ (Measurable.aemeasurable ?_)]
  swap
  · refine ENNReal.measurable_ofReal.mul (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ k ‖circleMap z p.1 p.2 - z‖) (hk.comp ?_))
    unfold circleMap
    fun_prop
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hk' : ∀ t, k ‖circleMap z s t - z‖ = k s := fun t ↦ by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs.1]
  simp_rw [hk']
  have h : AEMeasurable (fun t ↦ defect u M (circleMap z s t))
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    unfold circleMap
    fun_prop
  rw [lintegral_const_mul'' _ h, setLIntegral_const, Real.volume_Ioc, sub_zero,
    mul_assoc (ENNReal.ofReal s), mul_assoc (k s)]
  gcongr
  exact lintegral_circle_defect_le hu hR hM hs.1
    ((closedBall_subset_closedBall hs.2.le).trans hz)

/-- The sub-mean value inequality over a disc, for the defect. -/
lemma lintegral_ball_defect_le (hu : IsSubharmonicOn (ball 0 1) u) {M R : ℝ} (hR : R < 1)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M) {z : ℂ} {ε : ℝ}
    (hz : closedBall z ε ⊆ closedBall 0 R) :
    ∫⁻ w in ball z ε, defect u M w ≤ volume (ball z ε) * defect u M z := by
  simpa using lintegral_radial_defect_le hu hR hM hz (k := fun _ ↦ 1) measurable_const

/-- A point where `u` is finite has a disc on which the negative part of `u` is integrable. -/
lemma lintegral_negPart_ball_lt_top (hu : IsSubharmonicOn (ball 0 1) u) {R : ℝ} (hR : R < 1)
    {z : ℂ} {ε : ℝ} (hz : closedBall z ε ⊆ closedBall 0 R) (hfin : negPart u z < ∞) :
    ∫⁻ w in ball z ε, negPart u w < ∞ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hu hR
  refine lt_of_le_of_lt (lintegral_mono fun w ↦ negPart_le_defect hM0 w) ?_
  refine lt_of_le_of_lt (lintegral_ball_defect_le hu hR hM hz) ?_
  exact ENNReal.mul_lt_top measure_ball_lt_top ((defect_le_negPart_add M z).trans_lt
    (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩))

/-- If `u ≢ -∞`, the negative part of `u` is integrable near every point of the disc. -/
lemma exists_lintegral_negPart_lt_top (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ r > 0, ∫⁻ w in ball z r, negPart u w < ∞ := by
  set S : Set ℂ := {z | ∃ r > 0, ∫⁻ w in ball z r, negPart u w < ∞}
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, h⟩
    refine ⟨r / 2, half_pos hr, fun y hy ↦ ⟨r / 2, half_pos hr, ?_⟩⟩
    refine lt_of_le_of_lt (lintegral_mono_set (ball_subset_ball' ?_)) h
    rw [mem_ball] at hy
    linarith
  -- a disc on which `u` is finite at the centre
  have hstep : ∀ x y : ℂ, ∀ ρ : ℝ, 0 < ρ → ‖x‖ + 3 * ρ < 1 → dist y x < ρ → negPart u y < ∞ →
      x ∈ S := by
    intro x y ρ hρ hx hy hfin
    refine ⟨ρ, hρ, ?_⟩
    have hsub : closedBall y (2 * ρ) ⊆ closedBall 0 (‖x‖ + 3 * ρ) := by
      refine closedBall_subset_closedBall' ?_
      have := dist_triangle y x 0
      rw [dist_zero_right x] at this
      linarith
    refine lt_of_le_of_lt (lintegral_mono_set (ball_subset_ball' ?_))
      (lintegral_negPart_ball_lt_top hu hx hsub hfin)
    rw [dist_comm]
    linarith
  have hρ : ∀ x ∈ ball (0 : ℂ) 1, ∃ ρ : ℝ, 0 < ρ ∧ ‖x‖ + 3 * ρ < 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    exact ⟨(1 - ‖x‖) / 4, by linarith, by linarith⟩
  have hsub : ball (0 : ℂ) 1 ⊆ S := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hSopen ?_ ?_
    · obtain ⟨z₀, hz₀, hne₀⟩ := hne
      obtain ⟨ρ, hρ0, hρ1⟩ := hρ z₀ hz₀
      refine ⟨z₀, hz₀, hstep z₀ z₀ ρ hρ0 hρ1 (by simpa using hρ0) ?_⟩
      rw [negPart, extend_of_mem hz₀, lt_top_iff_ne_top, Ne,
        EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff]
      exact hne₀
    · rintro x ⟨hxS, hx⟩
      obtain ⟨ρ, hρ0, hρ1⟩ := hρ x hx
      obtain ⟨y, ⟨r, hr, hy⟩, hxy⟩ := Metric.mem_closure_iff.1 hxS (ρ / 2) (half_pos hρ0)
      have hlt : 0 < min r (ρ / 2) := lt_min hr (half_pos hρ0)
      have hae : ∀ᵐ w ∂volume.restrict (ball y (min r (ρ / 2))), negPart u w < ∞ :=
        ae_lt_top (measurable_negPart hu)
          (lt_of_le_of_lt (lintegral_mono_set (ball_subset_ball (min_le_left _ _))) hy).ne
      have : (ae (volume.restrict (ball y (min r (ρ / 2))))).NeBot := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero]
        exact (measure_ball_pos volume y hlt).ne'
      obtain ⟨w, hw, hwm⟩ := (hae.and (ae_restrict_mem measurableSet_ball)).exists
      refine hstep x w ρ hρ0 hρ1 ?_ hw
      have h1 := dist_triangle w y x
      rw [mem_ball] at hwm
      rw [dist_comm] at hxy
      linarith [min_le_right r (ρ / 2)]
  exact hsub hz

/-- If `u ≢ -∞`, the negative part of `u` is integrable on the compact subsets of the disc. -/
lemma lintegral_negPart_lt_top (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ ball 0 1) :
    ∫⁻ w in K, negPart u w < ∞ := by
  refine hK.induction_on (p := fun s ↦ ∫⁻ w in s, negPart u w < ∞) (by simp)
    (fun s t hst h ↦ (lintegral_mono_set hst).trans_lt h)
    (fun s t hs ht ↦ (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩)) ?_
  intro x hx
  obtain ⟨r, hr, h⟩ := exists_lintegral_negPart_lt_top hu hne (hKb hx)
  exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), h⟩

/-- If `u ≢ -∞` then `u ≠ -∞` almost everywhere in the disc. -/
lemma ae_ne_bot (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) :
    ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), u w ≠ ⊥ := by
  have h : ∀ᵐ w, w ∈ ball (0 : ℂ) 1 → negPart u w < ∞ := by
    have h1 : ∀ n : ℕ, ∀ᵐ w, w ∈ closedBall (0 : ℂ) (1 - 1 / (n + 1)) → negPart u w < ∞ := by
      intro n
      have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
      exact (ae_restrict_iff' measurableSet_closedBall).1 (ae_lt_top (measurable_negPart hu)
        (lintegral_negPart_lt_top hu hne (isCompact_closedBall _ _)
          (closedBall_subset_ball (by linarith))).ne)
    filter_upwards [ae_all_iff.2 h1] with w hw hwb
    rw [mem_ball_zero_iff] at hwb
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hwb)
    exact hw n (mem_closedBall_zero_iff.2 (by linarith))
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [h] with w hw hwb hbot
  have := hw hwb
  rw [negPart, extend_of_mem hwb, hbot] at this
  simp at this

/-- If `u ≢ -∞`, then `u` is locally integrable on the disc. -/
lemma locallyIntegrableOn_toReal (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) :
    LocallyIntegrableOn (fun w ↦ (u w).toReal) (ball 0 1) := by
  rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
  intro K hKb hK
  obtain ⟨R, hR, hKR⟩ : ∃ R < 1, K ⊆ closedBall (0 : ℂ) R :=
    exists_lt_subset_ball hK.isClosed hKb |>.imp fun R h ↦
      ⟨h.1, h.2.trans ball_subset_closedBall⟩
  obtain ⟨M, -, hM⟩ := exists_bound hu hR
  have hfin : ∫⁻ w in K, defect u M w ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun w ↦ defect_le_negPart_add M w) ?_)
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    exact ENNReal.add_lt_top.2 ⟨lintegral_negPart_lt_top hu hne hK hKb,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  have hint : IntegrableOn (fun w ↦ M - (defect u M w).toReal) K :=
    (integrableOn_const hK.measure_lt_top.ne).sub
      (integrable_toReal_of_lintegral_ne_top (measurable_defect hu M).aemeasurable hfin)
  refine hint.congr ?_
  filter_upwards [ae_lt_top (measurable_defect hu M) hfin,
    ae_restrict_mem hK.measurableSet] with w hw hwK
  exact (toReal_eq_of_defect_ne_top (hKb hwK) (hM w (hKR hwK)) hw.ne).symm

end Gauss

end Tesi.Chapter2
