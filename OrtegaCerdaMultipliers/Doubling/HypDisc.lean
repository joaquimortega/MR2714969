/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaMultipliers.Doubling.Plane
public import OrtegaCerdaMultipliers.Foundations.HyperbolicExtra

/-!
# M03 (Doubling) — The disc with the hyperbolic metric

See `blueprint/M03_Doubling.md` §2.3.  All proofs are complete; `BallGeometry HDisc` uses the radial
distance formula `hypDist_radial` of M01.
The metric-space instance on `HDisc` is fully proved (its topology is definitionally
the subspace topology), from the M01 lemmas `hypDist_self`, `hypDist_comm`, `hypDist_triangle`,
`hypDist_eq_zero_iff`, `hypBall_subset_ball`, `isOpen_hypBall`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OC

/-- The unit disc as a type, to be equipped with the hyperbolic distance `hypDist`. -/
def HDisc : Type := {z : ℂ // z ∈ 𝔻}

namespace HDisc

instance : TopologicalSpace HDisc := inferInstanceAs (TopologicalSpace {z : ℂ // z ∈ 𝔻})

/-- Hyperbolic distance and the subspace topology are compatible. -/
theorem isOpen_iff_hypDist (s : Set HDisc) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : HDisc, hypDist x.val y.val < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨U, hU, hUs⟩ := isOpen_induced_iff.1 hs
    have hxU : x.val ∈ U := by rw [← hUs] at hx; exact hx
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x.val hxU
    have hε : 0 < min 1 (δ / 18) := lt_min one_pos (by positivity)
    refine ⟨min 1 (δ / 18), hε, fun y hy ↦ ?_⟩
    have hy' : y.val ∈ hypBall x.val (min 1 (δ / 18)) := ⟨y.property, hy⟩
    have hyb := hypBall_subset_ball x.property hε (min_le_left _ _) hy'
    have hx1 : ‖x.val‖ < 1 := mem_ball_zero_iff.1 x.property
    have hle : 18 * min 1 (δ / 18) * (1 - ‖x.val‖) ≤ δ := by
      have h2 : 1 - ‖x.val‖ ≤ 1 := by linarith [norm_nonneg x.val]
      calc 18 * min 1 (δ / 18) * (1 - ‖x.val‖) ≤ 18 * (δ / 18) * 1 := by
            gcongr
            exact min_le_right _ _
        _ = δ := by ring
    have hyU : y.val ∈ U := hδU (Metric.ball_subset_ball hle hyb)
    rw [← hUs]
    exact hyU
  · intro h
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    obtain ⟨ε, hε, hεs⟩ := h x hx
    exact mem_nhds_iff.2 ⟨{y : HDisc | y.val ∈ hypBall x.val ε},
      fun y hy ↦ hεs y (mem_hypBall.1 hy).2,
      isOpen_induced_iff.2 ⟨hypBall x.val ε, isOpen_hypBall x.val ε, rfl⟩,
        self_mem_hypBall x.property hε⟩

/-- The hyperbolic metric on `HDisc`; its topology is (definitionally) the subspace topology. -/
instance : MetricSpace HDisc :=
  MetricSpace.ofDistTopology (fun a b : HDisc ↦ hypDist a.val b.val)
    (fun a ↦ hypDist_self a.val) (fun a b ↦ hypDist_comm a.val b.val)
    (fun a b c ↦ hypDist_triangle a.property b.property c.property) isOpen_iff_hypDist
    (fun a b h ↦ Subtype.ext ((hypDist_eq_zero_iff a.property b.property).1 h))

instance : MeasurableSpace HDisc := inferInstanceAs (MeasurableSpace {z : ℂ // z ∈ 𝔻})
instance : BorelSpace HDisc := inferInstanceAs (BorelSpace {z : ℂ // z ∈ 𝔻})
instance : SecondCountableTopology HDisc :=
  inferInstanceAs (SecondCountableTopology {z : ℂ // z ∈ 𝔻})

/-- The point of `ℂ`. -/
def val (z : HDisc) : ℂ := Subtype.val z

/-- A point of `𝔻` as a point of `HDisc`. -/
def mk (z : ℂ) (hz : z ∈ 𝔻) : HDisc := ⟨z, hz⟩

theorem dist_eq (a b : HDisc) : dist a b = hypDist a.val b.val := rfl

theorem val_mem (a : HDisc) : a.val ∈ 𝔻 := a.property

theorem measurableEmbedding_val : MeasurableEmbedding val :=
  show MeasurableEmbedding (Subtype.val : {z : ℂ // z ∈ 𝔻} → ℂ) from
    MeasurableEmbedding.subtypeVal measurableSet_ball

theorem image_ball (a : HDisc) (r : ℝ) : val '' ball a r = hypBall a.val r := by
  ext w
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : hypDist b.val a.val < r := hb
    exact ⟨b.property, by rw [hypDist_comm]; exact hb'⟩
  · rintro ⟨hw, hlt⟩
    refine ⟨mk w hw, ?_, rfl⟩
    change hypDist w a.val < r
    rw [hypDist_comm]
    exact hlt

theorem tanh_le_tanh_of_le {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [← Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩
    ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩, Real.artanh_tanh, Real.artanh_tanh]
  exact h

/-- `HDisc` has midpoints at every distance (`BallGeometry.exists_between`). -/
private theorem exists_between_hdisc (x y : HDisc) (s : ℝ) (hs : 0 ≤ s) (hsd : s ≤ dist x y) :
    ∃ m : HDisc, dist x m ≤ s ∧ dist m y ≤ dist x y - s := by
  have hx : x.val ∈ 𝔻 := x.property
  have hy : y.val ∈ 𝔻 := y.property
  have hd : dist x y = hypDist x.val y.val := rfl
  rw [hd] at hsd ⊢
  set w := mobius x.val y.val with hwdef
  have hw : w ∈ 𝔻 := mobius_mem_disc hx hy
  have hdw : hypDist 0 w = hypDist x.val y.val := by
    have := hypDist_mobius hx hx hy
    rw [mobius_self] at this
    exact this
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set d := hypDist x.val y.val
  have hwd : ‖w‖ = Real.tanh d := by
    rw [← hdw, hypDist_zero_left, Real.tanh_artanh ⟨by linarith [norm_nonneg w], hw1⟩]
  by_cases hw0 : w = 0
  · have hd0 : d = 0 := by rw [← hdw, hw0, hypDist_self]
    have hs0 : s = 0 := le_antisymm (hsd.trans hd0.le) hs
    refine ⟨x, ?_, ?_⟩
    · change hypDist x.val x.val ≤ s
      rw [hypDist_self, hs0]
    · change hypDist x.val y.val ≤ d - s
      rw [hs0, sub_zero]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hwc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn.ne'
    set u : ℂ := w / (‖w‖ : ℂ) with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self hwn.ne']
    have hwu : w = ((Real.tanh d : ℝ) : ℂ) * u := by
      rw [hudef, ← hwd]
      field_simp
    set a := Real.tanh s with hadef
    have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg hs
    have hab : a ≤ Real.tanh d := tanh_le_tanh_of_le hsd
    have hb1 : Real.tanh d < 1 := Real.tanh_lt_one d
    set m₀ : ℂ := (a : ℂ) * u with hm₀def
    have hm₀n : ‖m₀‖ = a := by
      rw [hm₀def, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, hu, mul_one]
    have hm₀ : m₀ ∈ 𝔻 := by
      rw [mem_ball_zero_iff, hm₀n]
      exact lt_of_le_of_lt hab hb1
    have h0m₀ : hypDist 0 m₀ = s := by
      rw [hypDist_zero_left, hm₀n, hadef, Real.artanh_tanh]
    have hm₀w : hypDist m₀ w = d - s := by
      rw [hm₀def, hwu, hypDist_radial ha0 hab hb1 hu, Real.artanh_tanh, hadef, Real.artanh_tanh]
    have hm : mobius x.val m₀ ∈ 𝔻 := mobius_mem_disc hx hm₀
    refine ⟨mk (mobius x.val m₀) hm, le_of_eq ?_, le_of_eq ?_⟩
    · change hypDist x.val (mobius x.val m₀) = s
      have := hypDist_mobius hx (mem_ball_self one_pos : (0 : ℂ) ∈ 𝔻) hm₀
      rw [mobius_zero] at this
      rw [this, h0m₀]
    · change hypDist (mobius x.val m₀) y.val = d - s
      have := hypDist_mobius hx hm₀ hw
      rw [hwdef, mobius_mobius hx hy] at this
      rw [this, ← hwdef, hm₀w]

/-- `HDisc` is unbounded (`BallGeometry.exists_far`). -/
private theorem exists_far_hdisc (x : HDisc) (r : ℝ) : ∃ y : HDisc, r ≤ dist x y := by
  have hx : x.val ∈ 𝔻 := x.property
  set t := Real.tanh (max (r + hypDist 0 x.val) 0) with htdef
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg (le_max_right _ _)
  have htD : (t : ℂ) ∈ 𝔻 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact Real.tanh_lt_one _
  refine ⟨mk t htD, ?_⟩
  change r ≤ hypDist x.val t
  have h1 : hypDist 0 (t : ℂ) = max (r + hypDist 0 x.val) 0 := by
    rw [hypDist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht0, htdef, Real.artanh_tanh]
  have h2 := hypDist_triangle (mem_ball_self one_pos : (0 : ℂ) ∈ 𝔻) hx htD
  linarith [le_max_left (r + hypDist 0 x.val) 0]

/-- Balls of `HDisc` are uniformly covered by boundedly many small balls
(`BallGeometry.covering`). -/
private theorem covering_hdisc (R ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ x : HDisc,
    ∃ s : Finset HDisc, s.card ≤ K ∧ ball x R ⊆ ⋃ y ∈ s, ball y ε := by
  classical
  by_cases hR : R ≤ 0
  · refine ⟨0, fun x ↦ ⟨∅, by simp, ?_⟩⟩
    rw [ball_eq_empty.2 hR]
    exact empty_subset _
  rw [not_le] at hR
  have hK : IsCompact (closedBall (0 : ℂ) (Real.tanh R)) := isCompact_closedBall _ _
  have hsub : closedBall (0 : ℂ) (Real.tanh R) ⊆ ⋃ b : HDisc, hypBall b.val ε := by
    intro z hz
    have hzD : z ∈ 𝔻 := by
      rw [mem_closedBall_zero_iff] at hz
      exact mem_ball_zero_iff.2 (hz.trans_lt (Real.tanh_lt_one R))
    exact mem_iUnion.2 ⟨mk z hzD, self_mem_hypBall hzD hε⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun b : HDisc ↦ hypBall b.val ε)
    (fun b ↦ isOpen_hypBall _ _) hsub
  refine ⟨T.card, fun x ↦ ?_⟩
  have hx : x.val ∈ 𝔻 := x.property
  let φ : HDisc → HDisc := fun b ↦ mk (mobius x.val b.val) (mobius_mem_disc hx b.property)
  refine ⟨T.image φ, Finset.card_image_le, ?_⟩
  intro z hz
  have hzD : z.val ∈ 𝔻 := z.property
  set z' := mobius x.val z.val with hz'def
  have hz'D : z' ∈ 𝔻 := mobius_mem_disc hx hzD
  have hdz : hypDist 0 z' < R := by
    have h1 : hypDist z.val x.val < R := hz
    rw [hypDist_comm] at h1
    have := hypDist_mobius hx hx hzD
    rw [mobius_self] at this
    rw [hz'def, this]
    exact h1
  have hz'n : ‖z'‖ ≤ Real.tanh R := by
    have := (hypDist_lt_iff (mem_ball_self one_pos : (0 : ℂ) ∈ 𝔻) hz'D R).1 hdz
    rw [pseudoHyp_zero_left] at this
    exact this.le
  have hz'mem : z' ∈ closedBall (0 : ℂ) (Real.tanh R) := mem_closedBall_zero_iff.2 hz'n
  obtain ⟨b, hbT, hb⟩ := mem_iUnion₂.1 (hT hz'mem)
  refine mem_iUnion₂.2 ⟨φ b, Finset.mem_image_of_mem φ hbT, ?_⟩
  change hypDist z.val (mobius x.val b.val) < ε
  have hzz : mobius x.val z' = z.val := mobius_mobius hx hzD
  rw [← hzz, hypDist_mobius hx hz'D (val_mem b), hypDist_comm]
  exact hb.2

instance : BallGeometry HDisc where
  exists_between := exists_between_hdisc
  exists_far := exists_far_hdisc
  covering := covering_hdisc

instance : TopologicalSpace.SeparableSpace HDisc := inferInstance

end HDisc

/-- The pull-back of `μ` to `HDisc`. -/
def discPull (μ : Measure ℂ) : Measure HDisc := μ.comap HDisc.val

theorem discPull_apply (μ : Measure ℂ) (s : Set HDisc) : discPull μ s = μ (HDisc.val '' s) :=
  HDisc.measurableEmbedding_val.comap_apply μ s

theorem discPull_ball (μ : Measure ℂ) (a : HDisc) (r : ℝ) :
    discPull μ (ball a r) = μ (hypBall a.val r) := by
  rw [discPull_apply, HDisc.image_ball]

theorem isLocallyDoublingDisc_iff (μ : Measure ℂ) :
    IsLocallyDoublingDisc μ ↔ IsLocDoublingM (discPull μ) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x r hr h2r ↦ ?_⟩
    rw [discPull_ball, discPull_ball]
    exact hC x.val x.property r hr h2r
  · rintro ⟨C, hC⟩
    refine ⟨C, fun z hz r hr h2r ↦ ?_⟩
    have := hC (HDisc.mk z hz) r hr h2r
    rwa [discPull_ball, discPull_ball] at this

theorem massRadiusDisc_eq (μ : Measure ℂ) (a : HDisc) :
    massRadiusDisc μ a.val = massRadiusM (discPull μ) a := by
  simp only [massRadiusDisc, massRadiusM, discPull_ball]

/-- Euclidean porosity implies hyperbolic porosity. -/
theorem IsPorous.preimage_hDisc {E : Set ℂ} (hE : IsPorous E) :
    IsPorous (HDisc.val ⁻¹' E) := by
  obtain ⟨κ, s₀, hκ, hs₀, hpor⟩ := hE
  refine ⟨min κ 1 / 400, min 1 s₀, by positivity, lt_min one_pos hs₀, fun y hy s hs hss ↦ ?_⟩
  have hyD : y.val ∈ 𝔻 := y.property
  have hyE : y.val ∈ E := hy
  have hy1 : ‖y.val‖ < 1 := mem_ball_zero_iff.1 hyD
  have hδ0 : 0 < 1 - ‖y.val‖ := by linarith
  have hs1 : s ≤ 1 := hss.trans (min_le_left _ _)
  have hss₀ : s ≤ s₀ := hss.trans (min_le_right _ _)
  set e := s * (1 - ‖y.val‖) / 20 with hedef
  have hsδ : 0 < s * (1 - ‖y.val‖) := mul_pos hs hδ0
  have he : 0 < e := by positivity
  have hsδ' : s * (1 - ‖y.val‖) ≤ 1 - ‖y.val‖ := by nlinarith
  have hes : e ≤ s := by
    rw [hedef, div_le_iff₀ (by norm_num)]
    nlinarith [norm_nonneg y.val]
  obtain ⟨y', hyy', hy'E⟩ := hpor y.val hyE e he (hes.trans hss₀)
  have hy'ball : y' ∈ ball y.val (s * (1 - ‖y.val‖) / 10) := by
    rw [mem_ball, dist_comm]
    have : e < s * (1 - ‖y.val‖) / 10 := by rw [hedef]; linarith
    linarith
  have hy'hyp : y' ∈ hypBall y.val s := ball_subset_hypBall hyD hs hs1 hy'ball
  refine ⟨HDisc.mk y' hy'hyp.1, hy'hyp.2.le, fun e' he' ↦ ?_⟩
  have he'E : e'.val ∈ E := he'
  change min κ 1 / 400 * s ≤ hypDist y' e'.val
  by_contra hcon
  rw [not_le] at hcon
  have hmin1 : min κ 1 ≤ 1 := min_le_right _ _
  have hmin : min κ 1 ≤ κ := min_le_left _ _
  have hκs : 0 < min κ 1 / 400 * s := by positivity
  have hκs1 : min κ 1 / 400 * s ≤ 1 := by
    have h := mul_le_mul hmin1 hs1 hs.le zero_le_one
    nlinarith
  have hmem : e'.val ∈ hypBall y' (min κ 1 / 400 * s) := ⟨e'.property, hcon⟩
  have hball := hypBall_subset_ball hy'hyp.1 hκs hκs1 hmem
  rw [mem_ball, dist_comm] at hball
  have hy'1 : 0 ≤ 1 - ‖y'‖ := by linarith [mem_ball_zero_iff.1 hy'hyp.1]
  have hnorm : 1 - ‖y'‖ ≤ 21 / 20 * (1 - ‖y.val‖) := by
    have h1 := norm_sub_norm_le y.val y'
    have h2 : ‖y.val - y'‖ ≤ e := by rw [← dist_eq_norm]; exact hyy'
    linarith
  have h1 := hy'E e'.val he'E
  have h2 : 18 * (min κ 1 / 400 * s) * (1 - ‖y'‖) ≤
      18 * (κ / 400 * s) * (21 / 20 * (1 - ‖y.val‖)) := by
    apply mul_le_mul _ hnorm hy'1 (by positivity)
    have : min κ 1 / 400 * s ≤ κ / 400 * s := by gcongr
    linarith
  have h3 : 18 * (κ / 400 * s) * (21 / 20 * (1 - ‖y.val‖)) < κ * e := by
    rw [hedef]
    have := mul_pos hκ hsδ
    nlinarith
  linarith

end OC
