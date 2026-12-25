/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Harmonic.Maximal

/-!
# M03 (part 3): tents, Carleson function, Carleson embedding, the `A`–`C` estimate of [CMS, §6]

Blueprint: `blueprint/M03_Maximal.md`, §§6–9.

The upper half-space `ℝⁿ⁺¹₊` is modelled by `E × ℝ` (points `(y, t)`; only `t > 0` matters).

* `cone x = {(y, t) : |x − y| < t}`, `tent U = {(y, t) : t > 0, B(y, t) ⊆ U}`.
* `carlesonFn ν x = sup_{B ∋ x} ν(tent B) / |B|` (the function `C(ν̃)` of the paper, with the tent
  over `B` in place of the Carleson window `Q(B)`).
* `nontangential F x = sup_{(y,t) ∈ cone x} F(y, t)`; `ballAverage g (y, t) = avg_{B(y,t)} g`.
* `coneIntegral ν x = ∫_{cone x} t^{-n} dν(y, t)` (the function `A(ν̃)` of the paper).
* Tent estimate `ν(tent U) ≤ 5ⁿ ∫_U C(ν)` (`measure_tent_le`, Vitali), Carleson embedding
  `∫_{t>0} F dν ≤ 5ⁿ ∫ C(ν) · N F` (`lintegral_le_carlesonFn_mul_nontangential`).
* **The `A`–`C` estimate** (the direction of [CMS, §6] used in Theorem 2.1 and Lemma 3.2),
  localized: if `ν` lives on `tent U`, then `‖A(ν)‖_{L^p(E)} ≲ ‖C(ν)‖_{L^p(U)}`, `1 < p < ∞`
  (`lintegral_coneIntegral_rpow_le`).

All names live in the namespace `BrOC.Harmonic`.

## Implementation notes

* New helper `weight_mul_lintegral_eq` (private) for `lintegral_coneIntegral_mul`; new public helper
  `volume_ball_five_mul` in `Maximal.lean`; private helpers `lintegral_Ioo_weight` (LayerCake) and
  `lintegral_Ioi_weight_ite` (Maximal).
* `exists_disjoint_volume_biUnion_le`: the hypothesis `hr` (positivity of radii) is used only to get
  nonempty balls and `|B(c,5r)| = 5ⁿ|B(c,r)|`; Mathlib's Vitali lemma needs only `r ≤ R`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC.Harmonic

/-! ## §6. Cones, tents and the associated maximal functions -/

section Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- The cone `Γ(x) = {(y, t) : |x − y| < t}` with vertex `x`. -/
def cone (x : E) : Set (E × ℝ) :=
  {p | dist x p.1 < p.2}

/-- The tent `T̂(U) = {(y, t) : t > 0, B(y, t) ⊆ U}` over `U ⊆ E`. -/
def tent (U : Set E) : Set (E × ℝ) :=
  {p | 0 < p.2 ∧ ball p.1 p.2 ⊆ U}

/-- The nontangential maximal function `N F(x) = sup_{(y,t) ∈ Γ(x)} F(y, t)`. -/
def nontangential (F : E × ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (p : E × ℝ) (_ : p ∈ cone x), F p

theorem mem_cone_iff_mem_ball {x : E} {p : E × ℝ} : p ∈ cone x ↔ x ∈ ball p.1 p.2 :=
  Iff.rfl

theorem tent_subset_pos (U : Set E) : tent U ⊆ {p : E × ℝ | 0 < p.2} :=
  fun _ hp ↦ hp.1

theorem tent_mono {U V : Set E} (h : U ⊆ V) : tent U ⊆ tent V :=
  fun _ hp ↦ ⟨hp.1, hp.2.trans h⟩

/-- `N F` is lower semicontinuous: it is the supremum over `p` of the indicators of the open balls
`B(p.1, p.2)` times the constants `F p`. -/
theorem lowerSemicontinuous_nontangential (F : E × ℝ → ℝ≥0∞) :
    LowerSemicontinuous (nontangential F) := by
  have : nontangential F = fun x ↦ ⨆ p : E × ℝ, (ball p.1 p.2).indicator (fun _ ↦ F p) x := by
    funext x
    unfold nontangential
    congr 1; funext p
    by_cases hx : x ∈ ball p.1 p.2
    · have hx' : p ∈ cone x := hx
      simp [hx, hx']
    · have hx' : p ∉ cone x := hx
      simp [hx, hx']
  rw [this]
  exact lowerSemicontinuous_iSup fun p ↦
    isOpen_ball.lowerSemicontinuous_indicator zero_le

end Metric

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_cone (x : E) : MeasurableSet (cone x) :=
  (isOpen_lt (continuous_const.dist continuous_fst) continuous_snd).measurableSet

/-- Every tent is measurable: `tent U = {t > 0} ∩ ⋂_{z ∉ U} {t ≤ |z − y|}`, and the intersection is
closed. -/
theorem measurableSet_tent (U : Set E) : MeasurableSet (tent U) := by
  have : tent U = {p : E × ℝ | 0 < p.2} ∩ ⋂ z ∈ Uᶜ, {p : E × ℝ | p.2 ≤ dist z p.1} := by
    ext p
    simp only [tent, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h z hz
      by_contra hlt
      exact hz (h (not_le.1 hlt))
    · intro h z hz
      by_contra hzU
      exact absurd (h z hzU) (not_le.2 hz)
  rw [this]
  exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isClosed_biInter fun z _ ↦
      isClosed_le continuous_snd (continuous_const.dist continuous_fst)).measurableSet

theorem measurable_nontangential (F : E × ℝ → ℝ≥0∞) : Measurable (nontangential F) :=
  (lowerSemicontinuous_nontangential F).measurable

end Measurability

/-- The tent over a ball lies in the Carleson window: `T̂(B(c, r)) ⊆ B(c, r) × (0, r]`
(`2t = diam B(y, t) ≤ diam B(c, r) ≤ 2r`). -/
theorem tent_ball_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (c : E) (r : ℝ) : tent (ball c r) ⊆ ball c r ×ˢ Ioc 0 r := by
  intro p hp
  have hmem : p.1 ∈ ball c r := hp.2 (mem_ball_self hp.1)
  refine ⟨hmem, hp.1, ?_⟩
  have hr : 0 ≤ r := (pos_of_mem_ball hmem).le
  have h1 := Metric.diam_ball_eq p.1 hp.1.le
  have h2 : diam (ball p.1 p.2) ≤ diam (ball c r) := Metric.diam_mono hp.2 isBounded_ball
  have h3 := Metric.diam_ball (x := c) hr
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Carleson function `C(ν)(x) = sup_{B ∋ x} ν(T̂(B)) / |B|` (balls `B` of `E`). -/
def carlesonFn (ν : Measure (E × ℝ)) : E → ℝ≥0∞ :=
  ballMaximal fun c r ↦ ν (tent (ball c r))

/-- The average of `g` over the ball `B(y, t)`, as a function of `(y, t)`
(it is `0` for `t ≤ 0`, where the ball is empty). -/
def ballAverage (g : E → ℝ≥0∞) (p : E × ℝ) : ℝ≥0∞ :=
  (∫⁻ y in ball p.1 p.2, g y) / volume (ball p.1 p.2)

/-- The cone integral `A(ν)(x) = ∫_{Γ(x)} t^{-n} dν(y, t)`. -/
def coneIntegral (ν : Measure (E × ℝ)) (x : E) : ℝ≥0∞ :=
  ∫⁻ p in cone x, ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) ∂ν

theorem measurable_carlesonFn (ν : Measure (E × ℝ)) : Measurable (carlesonFn ν) :=
  measurable_ballMaximal _

/-- A ball `B ∋ x` gives `ν(T̂(B)) ≤ |B| · C(ν)(x)`. -/
theorem measure_tent_ball_le (ν : Measure (E × ℝ)) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    ν (tent (ball c r)) ≤ volume (ball c r) * carlesonFn ν x := by
  have h := le_ballMaximal (fun c r ↦ ν (tent (ball c r))) hx
  have hpos : volume (ball c r) ≠ 0 := (measure_ball_pos volume c (pos_of_mem_ball hx)).ne'
  rw [mul_comm]
  exact (ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl measure_ball_lt_top.ne)).1 h

theorem measurable_ballAverage {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable (ballAverage g) := by
  have key : ∀ {h : E → ℝ≥0∞}, Measurable h →
      Measurable fun p : E × ℝ ↦ ∫⁻ y in ball p.1 p.2, h y := by
    intro h hh
    have hopen : IsOpen {z : (E × ℝ) × E | dist z.2 z.1.1 < z.1.2} :=
      isOpen_lt (continuous_snd.dist (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst)
    have hf : Measurable fun z : (E × ℝ) × E ↦
        {z : (E × ℝ) × E | dist z.2 z.1.1 < z.1.2}.indicator (fun z ↦ h z.2) z :=
      (hh.comp measurable_snd).indicator hopen.measurableSet
    have := hf.lintegral_prod_right' (ν := (volume : Measure E))
    convert this using 2 with p
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ ball p.1 p.2
    · simp [hy, mem_ball.1 hy]
    · simp [hy, mem_ball.not.1 hy]
  have hvol : Measurable fun p : E × ℝ ↦ volume (ball p.1 p.2) := by
    have := key (h := fun _ ↦ 1) measurable_const
    simpa using this
  exact (key hg).div hvol

/-- The nontangential maximal function of the ball averages is at most the (uncentered)
Hardy–Littlewood maximal function: `(y, t) ∈ Γ(x)` means `x ∈ B(y, t)`. -/
theorem nontangential_ballAverage_le (g : E → ℝ≥0∞) (x : E) :
    nontangential (ballAverage g) x ≤ hlMaximal g x := by
  refine iSup₂_le fun p hp ↦ ?_
  exact le_hlMaximal g (mem_cone_iff_mem_ball.1 hp)

theorem measurable_coneIntegral (ν : Measure (E × ℝ)) [SFinite ν] :
    Measurable (coneIntegral ν) := by
  have hm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).pow_const _
  have hopen : IsOpen {z : E × (E × ℝ) | dist z.1 z.2.1 < z.2.2} :=
    isOpen_lt (continuous_fst.dist (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  have hf : Measurable fun z : E × (E × ℝ) ↦
      {z : E × (E × ℝ) | dist z.1 z.2.1 < z.2.2}.indicator
        (fun z ↦ ENNReal.ofReal z.2.2 ^ (-(finrank ℝ E : ℝ))) z :=
    (hm.comp measurable_snd).indicator hopen.measurableSet
  have := hf.lintegral_prod_right' (ν := ν)
  convert this using 2 with x
  unfold coneIntegral
  rw [← lintegral_indicator (measurableSet_cone x)]
  refine lintegral_congr fun p ↦ ?_
  simp [Set.indicator_apply, cone]

omit [FiniteDimensional ℝ E] in
/-- The cone integral of a product measure `μ ⊗ w(t) dt|_s`: for each `y`, the `t`-integral runs
over `{t ∈ s : t > |x − y|}`. -/
theorem coneIntegral_prod_withDensity (μ : Measure E) (s : Set ℝ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (x : E) :
    coneIntegral (μ.prod ((volume.restrict s).withDensity w)) x =
      ∫⁻ y, (∫⁻ t in Ioi (dist x y) ∩ s, w t * ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) ∂μ := by
  have hm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).pow_const _
  unfold coneIntegral
  rw [← lintegral_indicator (measurableSet_cone x),
    lintegral_prod _ ((hm.indicator (measurableSet_cone x)).aemeasurable)]
  congr 1
  ext y
  have hm2 : Measurable fun t : ℝ ↦ (Ioi (dist x y)).indicator
      (fun t ↦ ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) t :=
    ((ENNReal.measurable_ofReal).pow_const _).indicator measurableSet_Ioi
  have : (fun t : ℝ ↦ (cone x).indicator
      (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) (y, t)) =
      fun t ↦ (Ioi (dist x y)).indicator (fun t ↦ ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) t := by
    ext t
    simp [Set.indicator_apply, cone]
  rw [this, lintegral_withDensity_eq_lintegral_mul _ hw hm2]
  simp only [Pi.mul_apply]
  rw [← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  congr 1
  ext t
  simp only [indicator]
  split_ifs <;> simp

/-! ## §7. The tent estimate -/

/-- One ball: `ν(T̂(5B)) ≤ 5ⁿ ∫_B C(ν)` (both sides vanish if `r ≤ 0`). -/
theorem measure_tent_five_le (ν : Measure (E × ℝ)) (c : E) (r : ℝ) :
    ν (tent (ball c (5 * r))) ≤ 5 ^ finrank ℝ E * ∫⁻ x in ball c r, carlesonFn ν x := by
  by_cases hr : 0 < r
  swap
  · have h1 : ball c (5 * r) = ∅ := ball_eq_empty.2 (by linarith [not_lt.1 hr])
    have h2 : tent (∅ : Set E) = ∅ :=
      eq_empty_of_forall_notMem fun p hp ↦ hp.2 (mem_ball_self hp.1)
    rw [h1, h2]
    simp
  set B := ball c r
  have hv0 : volume B ≠ 0 := (measure_ball_pos volume c hr).ne'
  have hvt : volume B ≠ ∞ := measure_ball_lt_top.ne
  have h5t : (5 : ℝ≥0∞) ^ finrank ℝ E ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hpt : ∀ x ∈ B, ν (tent (ball c (5 * r))) ≤ 5 ^ finrank ℝ E * volume B * carlesonFn ν x := by
    intro x hx
    have hx' : x ∈ ball c (5 * r) := ball_subset_ball (by linarith) hx
    have := measure_tent_ball_le ν hx'
    rwa [volume_ball_five_mul c hr] at this
  have h1 : ν (tent (ball c (5 * r))) * volume B ≤
      (5 ^ finrank ℝ E * ∫⁻ x in B, carlesonFn ν x) * volume B :=
    calc ν (tent (ball c (5 * r))) * volume B = ∫⁻ _ in B, ν (tent (ball c (5 * r))) :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ x in B, 5 ^ finrank ℝ E * volume B * carlesonFn ν x :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = 5 ^ finrank ℝ E * volume B * ∫⁻ x in B, carlesonFn ν x :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top h5t hvt)
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_left hv0 hvt).1 h1

/-- The tent estimate for the points of bounded height (Vitali covering lemma). -/
theorem measure_tent_le_of_le (ν : Measure (E × ℝ)) (U : Set E) (R : ℝ) :
    ν {p | p ∈ tent U ∧ p.2 ≤ R} ≤ 5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x := by
  set t : Set (E × ℝ) := {p | p ∈ tent U ∧ p.2 ≤ R}
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    t Prod.fst Prod.snd R (fun a ha ↦ ha.2) 5 (by norm_num)
  have hu : u.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun i hi ↦ nonempty_ball.2 (hut hi).1.1)
  have hsub : t ⊆ ⋃ b ∈ u, tent (ball b.1 (5 * b.2)) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    exact mem_iUnion₂.2 ⟨b, hb, ha.1.1, hab⟩
  have hU : (⋃ b ∈ u, ball b.1 b.2) ⊆ U :=
    iUnion₂_subset fun b hb ↦ (hut hb).1.2
  calc ν t ≤ ν (⋃ b ∈ u, tent (ball b.1 (5 * b.2))) := measure_mono hsub
    _ ≤ ∑' b : u, ν (tent (ball b.1.1 (5 * b.1.2))) := measure_biUnion_le ν hu _
    _ ≤ ∑' b : u, 5 ^ finrank ℝ E * ∫⁻ x in ball b.1.1 b.1.2, carlesonFn ν x :=
        tsum_le_tsum fun b ↦ measure_tent_five_le ν _ _
    _ = 5 ^ finrank ℝ E * ∑' b : u, ∫⁻ x in ball b.1.1 b.1.2, carlesonFn ν x :=
        ENNReal.tsum_mul_left
    _ = 5 ^ finrank ℝ E * ∫⁻ x in ⋃ b ∈ u, ball b.1 b.2, carlesonFn ν x := by
        rw [lintegral_biUnion hu (fun _ _ ↦ measurableSet_ball) hdisj]
    _ ≤ _ := by gcongr

/-- **The tent estimate**: `ν(T̂(U)) ≤ 5ⁿ ∫_U C(ν)` for every `U ⊆ E` (no openness, boundedness or
measurability of `U` is needed). -/
theorem measure_tent_le (ν : Measure (E × ℝ)) (U : Set E) :
    ν (tent U) ≤ 5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x := by
  have h1 : tent U = ⋃ k : ℕ, {p | p ∈ tent U ∧ p.2 ≤ (k : ℝ)} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq]
    obtain ⟨k, hk⟩ := exists_nat_ge p.2
    exact ⟨fun hp ↦ ⟨k, hp, hk⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  have hmono : Monotone fun k : ℕ ↦ {p : E × ℝ | p ∈ tent U ∧ p.2 ≤ (k : ℝ)} :=
    fun a b hab p hp ↦ ⟨hp.1, hp.2.trans (by exact_mod_cast hab)⟩
  rw [h1, hmono.measure_iUnion]
  exact iSup_le fun k ↦ measure_tent_le_of_le ν U k

/-! ## §8. The Carleson embedding -/

/-- **Carleson embedding**: `∫_{t > 0} F dν ≤ 5ⁿ ∫ C(ν) · N F` for measurable `F ≥ 0`
(layer cake and `{F ≥ s} ∩ {t > 0} ⊆ T̂({N F ≥ s})`). -/
theorem lintegral_le_carlesonFn_mul_nontangential (ν : Measure (E × ℝ)) {F : E × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p in {p : E × ℝ | 0 < p.2}, F p ∂ν ≤
      5 ^ finrank ℝ E * ∫⁻ x, carlesonFn ν x * nontangential F x := by
  have h5t : (5 : ℝ≥0∞) ^ finrank ℝ E ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hN := measurable_nontangential F
  have hC := measurable_carlesonFn ν
  set W : Measure E := volume.withDensity (carlesonFn ν) with hW
  have hstep : ∀ s : ℝ, (ν.restrict {p : E × ℝ | 0 < p.2}) {p | ENNReal.ofReal s ≤ F p} ≤
      5 ^ finrank ℝ E * W {x | ENNReal.ofReal s ≤ nontangential F x} := by
    intro s
    have hmeasS : MeasurableSet {x | ENNReal.ofReal s ≤ nontangential F x} :=
      measurableSet_le measurable_const hN
    rw [Measure.restrict_apply (measurableSet_le measurable_const hF), hW,
      withDensity_apply _ hmeasS]
    refine le_trans (measure_mono ?_) (measure_tent_le ν _)
    intro p hp
    refine ⟨hp.2, fun z hz ↦ ?_⟩
    have hpz : p ∈ cone z := hz
    exact hp.1.trans (le_iSup₂ (f := fun p (_ : p ∈ cone z) ↦ F p) p hpz)
  calc ∫⁻ p in {p : E × ℝ | 0 < p.2}, F p ∂ν
      = ∫⁻ s in Ioi 0, (ν.restrict {p : E × ℝ | 0 < p.2}) {p | ENNReal.ofReal s ≤ F p} :=
        lintegral_eq_lintegral_measure_ofReal_le _ hF.aemeasurable
    _ ≤ ∫⁻ s in Ioi 0, 5 ^ finrank ℝ E * W {x | ENNReal.ofReal s ≤ nontangential F x} :=
        lintegral_mono hstep
    _ = 5 ^ finrank ℝ E * ∫⁻ s in Ioi 0, W {x | ENNReal.ofReal s ≤ nontangential F x} :=
        lintegral_const_mul' _ _ h5t
    _ = 5 ^ finrank ℝ E * ∫⁻ x, nontangential F x ∂W := by
        rw [lintegral_eq_lintegral_measure_ofReal_le W hN.aemeasurable]
    _ = _ := by
        rw [hW, lintegral_withDensity_eq_lintegral_mul volume hC hN]
        rfl

/-! ## §9. The `A`–`C` estimate -/

/-- The weight against the integral over a ball: `t^{-n} ∫_{B(y,t)} g = |B(0,1)| avg_{B(y,t)} g`. -/
private theorem weight_mul_lintegral_eq (g : E → ℝ≥0∞) (p : E × ℝ) :
    ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) * ∫⁻ x in ball p.1 p.2, g x =
      volume (ball (0 : E) 1) * ballAverage g p := by
  by_cases hp : 0 < p.2
  · set G := ∫⁻ x in ball p.1 p.2, g x
    set ω := volume (ball (0 : E) 1)
    set a := ENNReal.ofReal (p.2 ^ finrank ℝ E) with ha
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
    have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
    have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
    have hw : ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) = a⁻¹ := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ha, ENNReal.ofReal_pow hp.le]
    have hv : volume (ball p.1 p.2) = a * ω := Measure.addHaar_ball_of_pos _ _ hp
    unfold ballAverage
    rw [hw, hv, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
    calc a⁻¹ * G = a⁻¹ * G * (ω * ω⁻¹) := by rw [ENNReal.mul_inv_cancel hω0 hωt, mul_one]
      _ = _ := by ring
  · have : ball p.1 p.2 = ∅ := ball_eq_empty.2 (not_lt.1 hp)
    simp [ballAverage, this]

/-- Pairing the cone integral with `g` (Tonelli): `∫ A(ν) g = |B(0,1)| ∫ avg_{B(y,t)} g dν(y,t)`. -/
theorem lintegral_coneIntegral_mul (ν : Measure (E × ℝ)) [SFinite ν] {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, coneIntegral ν x * g x = volume (ball (0 : E) 1) * ∫⁻ p, ballAverage g p ∂ν := by
  have hm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).pow_const _
  have hA : ∀ x, coneIntegral ν x =
      ∫⁻ p, (cone x).indicator (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) p ∂ν :=
    fun x ↦ by unfold coneIntegral; rw [lintegral_indicator (measurableSet_cone x)]
  have hopen : IsOpen {z : E × (E × ℝ) | dist z.1 z.2.1 < z.2.2} :=
    isOpen_lt (continuous_fst.dist (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  have hjoint : Measurable (Function.uncurry fun (x : E) (p : E × ℝ) ↦
      (cone x).indicator (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) p * g x) := by
    have : (Function.uncurry fun (x : E) (p : E × ℝ) ↦
        (cone x).indicator (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) p * g x) =
        fun z : E × (E × ℝ) ↦ {z : E × (E × ℝ) | dist z.1 z.2.1 < z.2.2}.indicator
          (fun z ↦ ENNReal.ofReal z.2.2 ^ (-(finrank ℝ E : ℝ))) z * g z.1 := by
      ext ⟨x, p⟩
      simp [Set.indicator_apply, cone]
    rw [this]
    exact ((hm.comp measurable_snd).indicator hopen.measurableSet).mul (hg.comp measurable_fst)
  calc ∫⁻ x, coneIntegral ν x * g x
      = ∫⁻ x, ∫⁻ p, (cone x).indicator
          (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) p * g x ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [hA x, lintegral_mul_const _ (hm.indicator (measurableSet_cone x))]
    _ = ∫⁻ p, ∫⁻ x, (cone x).indicator
          (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) p * g x ∂volume ∂ν :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ p, volume (ball (0 : E) 1) * ballAverage g p ∂ν := by
        refine lintegral_congr fun p ↦ ?_
        rw [← weight_mul_lintegral_eq g p, ← lintegral_const_mul _ hg,
          ← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ ball p.1 p.2
        · have hx' : x ∈ ball p.1 p.2 := hx
          simp [hx, show p ∈ cone x from hx']
        · simp [hx, show p ∉ cone x from hx]
    _ = _ := lintegral_const_mul' _ _ measure_ball_lt_top.ne

/-- The pairing bound behind the `A`–`C` estimate: if `ν` lives on the tent over `U`, then
`∫ A(ν) g ≤ |B(0,1)| 5ⁿ ∫_U C(ν) · M g`. -/
theorem lintegral_coneIntegral_mul_le (ν : Measure (E × ℝ)) [SFinite ν] {U : Set E}
    (hU : ν (tent U)ᶜ = 0) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, coneIntegral ν x * g x ≤
      volume (ball (0 : E) 1) * 5 ^ finrank ℝ E *
        ∫⁻ x in U, carlesonFn ν x * hlMaximal g x := by
  set F' : E × ℝ → ℝ≥0∞ := (tent U).indicator (ballAverage g)
  have hF'm : Measurable F' := (measurable_ballAverage hg).indicator (measurableSet_tent U)
  have h1 : ∫⁻ p, ballAverage g p ∂ν = ∫⁻ p, F' p ∂ν := by
    have hae : ∀ᵐ p ∂ν, p ∈ tent U := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hU] with p hp
      exact not_not.1 hp
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with p hp
    simp [F', hp]
  have hsupp : Function.support F' ⊆ {p : E × ℝ | 0 < p.2} :=
    (Set.support_indicator_subset).trans (tent_subset_pos U)
  have h2 : ∫⁻ p, F' p ∂ν = ∫⁻ p in {p : E × ℝ | 0 < p.2}, F' p ∂ν :=
    (setLIntegral_eq_of_support_subset hsupp).symm
  have h4 : ∀ x, nontangential F' x ≤ U.indicator (hlMaximal g) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      refine le_trans (iSup₂_mono fun p _ ↦ ?_) (nontangential_ballAverage_le g x)
      exact Set.indicator_le_self _ _ p
    · rw [indicator_of_notMem hx]
      refine iSup₂_le fun p hp ↦ ?_
      have : p ∉ tent U := fun hpt ↦ hx (hpt.2 (mem_cone_iff_mem_ball.1 hp))
      simp [F', this]
  have h5 : ∫⁻ x, carlesonFn ν x * nontangential F' x ≤
      ∫⁻ x in U, carlesonFn ν x * hlMaximal g x := by
    calc ∫⁻ x, carlesonFn ν x * nontangential F' x
        ≤ ∫⁻ x, carlesonFn ν x * U.indicator (hlMaximal g) x := by gcongr with x; exact h4 x
      _ = ∫⁻ x, U.indicator (fun x ↦ carlesonFn ν x * hlMaximal g x) x := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ U <;> simp [hx]
      _ = ∫⁻ x in U, U.indicator (fun x ↦ carlesonFn ν x * hlMaximal g x) x :=
          (setLIntegral_eq_of_support_subset Set.support_indicator_subset).symm
      _ ≤ _ := lintegral_mono fun x ↦ Set.indicator_le_self _ _ x
  calc ∫⁻ x, coneIntegral ν x * g x
      = volume (ball (0 : E) 1) * ∫⁻ p in {p : E × ℝ | 0 < p.2}, F' p ∂ν := by
        rw [lintegral_coneIntegral_mul ν hg, h1, h2]
    _ ≤ volume (ball (0 : E) 1) *
          (5 ^ finrank ℝ E * ∫⁻ x, carlesonFn ν x * nontangential F' x) := by
        gcongr
        exact lintegral_le_carlesonFn_mul_nontangential ν hF'm
    _ ≤ volume (ball (0 : E) 1) *
          (5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x * hlMaximal g x) := by
        gcongr
    _ = _ := by ring

/-- **The `A`–`C` estimate** ([CMS, §6], the direction used in the paper, localized to `U`): for
`1 < p < ∞` there is `C` such that for every s-finite `ν` on `E × ℝ` living on the tent over `U`,
`∫_E A(ν)^p ≤ C ∫_U C(ν)^p`. -/
theorem lintegral_coneIntegral_rpow_le [Nontrivial E] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E × ℝ)) [SFinite ν] (U : Set E), ν (tent U)ᶜ = 0 →
      ∫⁻ x, coneIntegral ν x ^ p ≤ ENNReal.ofReal C * ∫⁻ x in U, carlesonFn ν x ^ p := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := by linarith
  set n := finrank ℝ E
  set ω := volume (ball (0 : E) 1)
  have hωpos : 0 < ω.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  set Aq : ℝ := 2 ^ q * 5 ^ n * q / (q - 1)
  have hAqpos : 0 < Aq := by
    have : 0 < q - 1 := by linarith
    positivity
  refine ⟨(ω.toReal * 5 ^ n) ^ p * Aq ^ (p / q), by positivity, ?_⟩
  intro ν _ U hU
  set I := ∫⁻ x in U, carlesonFn ν x ^ p
  set K : ℝ≥0∞ := ω * 5 ^ n * ENNReal.ofReal Aq ^ (1 / q) * I ^ (1 / p) with hK
  have hH : ∀ g : E → ℝ≥0∞, Measurable g → ∫⁻ x, g x ^ q < ∞ →
      ∫⁻ x, coneIntegral ν x * g x ≤ K * (∫⁻ x, g x ^ q) ^ (1 / q) := by
    intro g hg _
    have hMq : ∫⁻ x, hlMaximal g x ^ q ≤ ENNReal.ofReal Aq * ∫⁻ x, g x ^ q :=
      lintegral_hlMaximal_rpow_le hq hg
    calc ∫⁻ x, coneIntegral ν x * g x
        ≤ ω * 5 ^ n * ∫⁻ x in U, carlesonFn ν x * hlMaximal g x :=
          lintegral_coneIntegral_mul_le ν hU hg
      _ ≤ ω * 5 ^ n * ((∫⁻ x in U, carlesonFn ν x ^ p) ^ (1 / p) *
            (∫⁻ x in U, hlMaximal g x ^ q) ^ (1 / q)) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq (measurable_carlesonFn ν).aemeasurable
            (measurable_hlMaximal g).aemeasurable
      _ ≤ ω * 5 ^ n * (I ^ (1 / p) *
            (ENNReal.ofReal Aq ^ (1 / q) * (∫⁻ x, g x ^ q) ^ (1 / q))) := by
          gcongr
          calc (∫⁻ x in U, hlMaximal g x ^ q) ^ (1 / q)
              ≤ (∫⁻ x, hlMaximal g x ^ q) ^ (1 / q) :=
                ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
            _ ≤ (ENNReal.ofReal Aq * ∫⁻ x, g x ^ q) ^ (1 / q) :=
                ENNReal.rpow_le_rpow hMq (by positivity)
            _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = K * (∫⁻ x, g x ^ q) ^ (1 / q) := by rw [hK]; ring
  have hdual := lintegral_rpow_le_of_forall_lintegral_mul_le hpq (μ := volume)
    (measurable_coneIntegral ν) hH
  have hKp : ∫⁻ x, coneIntegral ν x ^ p ≤ K ^ p := by
    calc ∫⁻ x, coneIntegral ν x ^ p = ((∫⁻ x, coneIntegral ν x ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
      _ ≤ K ^ p := ENNReal.rpow_le_rpow hdual hp0.le
  refine hKp.trans (le_of_eq ?_)
  have h5 : (5 : ℝ≥0∞) ^ n = ENNReal.ofReal (5 ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  have e1 : (ω * 5 ^ n : ℝ≥0∞) = ENNReal.ofReal (ω.toReal * 5 ^ n) := by
    rw [ENNReal.ofReal_mul hωpos.le, ENNReal.ofReal_toReal hωt, ← h5]
  have e2 : (ENNReal.ofReal Aq ^ (1 / q)) ^ p = ENNReal.ofReal (Aq ^ (p / q)) := by
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hAqpos.le (by positivity)]
    congr 2
    ring
  have e3 : (I ^ (1 / p)) ^ p = I := by
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  rw [hK, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, e2, e3, e1,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← ENNReal.ofReal_mul (by positivity)]

end BrOC.Harmonic
