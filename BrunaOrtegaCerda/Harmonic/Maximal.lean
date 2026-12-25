/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Harmonic.LayerCake

/-!
# M03 (part 2): the uncentered Hardy–Littlewood maximal theorem on `E`

Blueprint: `blueprint/M03_Maximal.md`, §§4–5.

* `ballMaximal φ x = sup_{B(c, r) ∋ x} φ(c, r) / |B(c, r)|`, the uncentered maximal operator of a
  ball function; it is lower semicontinuous, hence measurable.
* `hlMaximal g = ballMaximal (∫_{B(c,r)} g)`, the uncentered Hardy–Littlewood maximal function of
  `g : E → ℝ≥0∞`.
* Weak type `(1, 1)` with constant `5ⁿ` (Vitali covering lemma, no measurability of `g` needed):
  `mul_volume_lt_hlMaximal_le`.
* Strong type `(q, q)`, `1 < q < ∞`, with constant `2^q 5ⁿ q / (q - 1)`, by the layer cake formula
  (no interpolation theorem): `lintegral_hlMaximal_rpow_le`.

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC.Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## §4. The uncentered maximal operator of a ball function -/

/-- The uncentered maximal operator of a ball function `φ`:
`ballMaximal φ x = sup { φ(c, r) / |B(c, r)| : x ∈ B(c, r) }`. -/
def ballMaximal (φ : E → ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (c : E) (r : ℝ) (_ : x ∈ ball c r), φ c r / volume (ball c r)

/-- The uncentered Hardy–Littlewood maximal function of `g : E → ℝ≥0∞`:
`M g(x) = sup_{B ∋ x} |B|⁻¹ ∫_B g`. -/
def hlMaximal (g : E → ℝ≥0∞) : E → ℝ≥0∞ :=
  ballMaximal fun c r ↦ ∫⁻ y in ball c r, g y

/-- Each ball containing `x` gives a lower bound for `ballMaximal φ x`. -/
theorem le_ballMaximal (φ : E → ℝ → ℝ≥0∞) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    φ c r / volume (ball c r) ≤ ballMaximal φ x :=
  le_iSup₂_of_le c r (le_iSup_of_le hx le_rfl)

/-- `ballMaximal φ` is lower semicontinuous: it is a supremum of the lower semicontinuous
functions `(ball c r).indicator (fun _ ↦ φ c r / |B(c, r)|)`. -/
theorem lowerSemicontinuous_ballMaximal (φ : E → ℝ → ℝ≥0∞) :
    LowerSemicontinuous (ballMaximal φ) := by
  have : ballMaximal φ = fun x ↦ ⨆ (c : E) (r : ℝ),
      (ball c r).indicator (fun _ ↦ φ c r / volume (ball c r)) x := by
    funext x
    unfold ballMaximal
    congr 1; funext c
    congr 1; funext r
    by_cases hx : x ∈ ball c r
    · simp [hx]
    · simp [hx]
  rw [this]
  exact lowerSemicontinuous_iSup fun c ↦ lowerSemicontinuous_iSup fun r ↦
    isOpen_ball.lowerSemicontinuous_indicator zero_le

theorem measurable_ballMaximal (φ : E → ℝ → ℝ≥0∞) : Measurable (ballMaximal φ) :=
  (lowerSemicontinuous_ballMaximal φ).measurable

theorem measurable_hlMaximal (g : E → ℝ≥0∞) : Measurable (hlMaximal g) :=
  measurable_ballMaximal _

/-- The average of `g` over a ball containing `x` is at most `M g(x)`. -/
theorem le_hlMaximal (g : E → ℝ≥0∞) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    (∫⁻ y in ball c r, g y) / volume (ball c r) ≤ hlMaximal g x :=
  le_ballMaximal (fun c r ↦ ∫⁻ y in ball c r, g y) hx

/-- Subadditivity: `M (g₁ + g₂) ≤ M g₁ + M g₂`. -/
theorem hlMaximal_add_le {g₁ : E → ℝ≥0∞} (hg₁ : Measurable g₁) (g₂ : E → ℝ≥0∞) (x : E) :
    hlMaximal (g₁ + g₂) x ≤ hlMaximal g₁ x + hlMaximal g₂ x := by
  unfold hlMaximal ballMaximal
  refine iSup₂_le fun c r ↦ iSup_le fun hx ↦ ?_
  have h1 : ∫⁻ y in ball c r, (g₁ + g₂) y =
      (∫⁻ y in ball c r, g₁ y) + ∫⁻ y in ball c r, g₂ y := lintegral_add_left hg₁ _
  simp only
  rw [h1, ENNReal.add_div]
  exact add_le_add (le_ballMaximal (fun c r ↦ ∫⁻ y in ball c r, g₁ y) hx)
    (le_ballMaximal (fun c r ↦ ∫⁻ y in ball c r, g₂ y) hx)

/-- A pointwise bound passes to the maximal function: `g ≤ s` implies `M g ≤ s`. -/
theorem hlMaximal_le_of_le {g : E → ℝ≥0∞} {s : ℝ≥0∞} (hg : ∀ y, g y ≤ s) (x : E) :
    hlMaximal g x ≤ s := by
  unfold hlMaximal ballMaximal
  refine iSup₂_le fun c r ↦ iSup_le fun _ ↦ ?_
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in ball c r, g y ≤ ∫⁻ _ in ball c r, s := lintegral_mono hg
    _ = s * volume (ball c r) := setLIntegral_const _ _

/-! ## §5. The maximal theorem -/

/-- Volume of the dilated ball: `|B(c, 5r)| = 5ⁿ |B(c, r)|` for `r > 0`. -/
theorem volume_ball_five_mul (c : E) {r : ℝ} (hr : 0 < r) :
    volume (ball c (5 * r)) = 5 ^ finrank ℝ E * volume (ball c r) := by
  rw [Measure.addHaar_ball_of_pos _ c (by positivity), Measure.addHaar_ball_of_pos _ c hr,
    mul_pow, ENNReal.ofReal_mul (by positivity), ← mul_assoc, ENNReal.ofReal_pow (by norm_num)]
  simp

/-- The Vitali covering lemma in measure form: a family of balls with bounded radii has a countable
disjoint subfamily whose total volume is at least `5⁻ⁿ` times the volume of the union. -/
theorem exists_disjoint_volume_biUnion_le {ι : Type*} (t : Set ι) (c : ι → E) (r : ι → ℝ)
    (R : ℝ) (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i ↦ ball (c i) (r i)) ∧
      volume (⋃ i ∈ t, ball (c i) (r i)) ≤
        5 ^ finrank ℝ E * ∑' i : u, volume (ball (c i) (r i)) := by
  obtain ⟨u, hut, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t c r R hR 5 (by norm_num)
  have hu : u.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun i hi ↦ nonempty_ball.2 (hr i (hut hi)))
  refine ⟨u, hut, hu, hdisj, ?_⟩
  calc volume (⋃ i ∈ t, ball (c i) (r i)) ≤ volume (⋃ b ∈ u, ball (c b) (5 * r b)) := by
        refine measure_mono (iUnion₂_subset fun a ha ↦ ?_)
        obtain ⟨b, hb, hab⟩ := hcov a ha
        exact hab.trans (subset_iUnion₂_of_subset b hb subset_rfl)
    _ ≤ ∑' b : u, volume (ball (c b) (5 * r b)) := measure_biUnion_le volume hu _
    _ = ∑' b : u, 5 ^ finrank ℝ E * volume (ball (c b) (r b)) :=
        tsum_congr fun b ↦ volume_ball_five_mul _ (hr b (hut b.2))
    _ = _ := ENNReal.tsum_mul_left

/-- **Weak type `(1, 1)`** of the uncentered maximal function, by the Vitali covering lemma:
`s · |{M g > s}| ≤ 5ⁿ ∫ g`. -/
theorem mul_volume_lt_hlMaximal_le [Nontrivial E] (g : E → ℝ≥0∞) (s : ℝ≥0∞) :
    s * volume {x | s < hlMaximal g x} ≤ 5 ^ finrank ℝ E * ∫⁻ y, g y := by
  set I := ∫⁻ y, g y
  have h5 : (5 : ℝ≥0∞) ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases hstop : s = ∞
  · have : {x | s < hlMaximal g x} = ∅ := by ext x; simp [hstop]
    simp [this]
  by_cases hItop : I = ∞
  · rw [hItop, ENNReal.mul_top h5]; exact le_top
  set S := {x | s < hlMaximal g x}
  have hex : ∀ x ∈ S, ∃ c r, x ∈ ball c r ∧ s < (∫⁻ y in ball c r, g y) / volume (ball c r) := by
    intro x hx
    simp only [S, hlMaximal, ballMaximal, mem_ofPred_eq, lt_iSup_iff] at hx
    obtain ⟨c, r, hxb, h⟩ := hx
    exact ⟨c, r, hxb, h⟩
  choose! cc rr hxmem hlt using hex
  have hpos : ∀ x ∈ S, 0 < rr x := fun x hx ↦ pos_of_mem_ball (hxmem x hx)
  have hvpos : ∀ x ∈ S, 0 < volume (ball (cc x) (rr x)) :=
    fun x hx ↦ measure_ball_pos volume _ (hpos x hx)
  have hvfin : ∀ x ∈ S, volume (ball (cc x) (rr x)) ≠ ∞ :=
    fun x _ ↦ (measure_ball_lt_top).ne
  have hle : ∀ x ∈ S, s * volume (ball (cc x) (rr x)) ≤ ∫⁻ y in ball (cc x) (rr x), g y := by
    intro x hx
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (hvpos x hx).ne') (Or.inl (hvfin x hx))).1
      (hlt x hx)).le
  have hleI : ∀ x ∈ S, s * volume (ball (cc x) (rr x)) ≤ I :=
    fun x hx ↦ (hle x hx).trans (setLIntegral_le_lintegral _ _)
  -- radii are bounded
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  set J := I / s
  have hJt : J ≠ ∞ := ENNReal.div_ne_top hItop hs0
  have hbound : ∃ R : ℝ, ∀ x ∈ S, rr x ≤ R := by
    refine ⟨max 1 (J / ω).toReal, fun x hx ↦ ?_⟩
    have h1 : volume (ball (cc x) (rr x)) ≤ J :=
      ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hstop) |>.2
        (by rw [mul_comm]; exact hleI x hx)
    rw [Measure.addHaar_ball_of_pos _ _ (hpos x hx)] at h1
    have h2 : ENNReal.ofReal (rr x ^ finrank ℝ E) ≤ J / ω :=
      (ENNReal.le_div_iff_mul_le (Or.inl hω0) (Or.inl hωt)).2 h1
    have h3 : rr x ^ finrank ℝ E ≤ (J / ω).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hJt hω0)).1 h2
    by_cases h4 : 1 ≤ rr x
    · exact (le_self_pow₀ h4 (Module.finrank_pos (R := ℝ) (M := E)).ne').trans h3
        |>.trans (le_max_right _ _)
    · exact (not_le.1 h4).le.trans (le_max_left _ _)
  obtain ⟨R, hR⟩ := hbound
  obtain ⟨u, hut, hu, hdisj, hvit⟩ := exists_disjoint_volume_biUnion_le S cc rr R hpos hR
  have hSsub : S ⊆ ⋃ i ∈ S, ball (cc i) (rr i) :=
    fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, hxmem x hx⟩
  have hterm : ∀ b : u, volume (ball (cc b) (rr b)) ≤ s⁻¹ * ∫⁻ y in ball (cc b) (rr b), g y := by
    intro b
    exact (ENNReal.mul_le_iff_le_inv hs0 hstop).1 (hle b (hut b.2))
  have hsum : ∑' b : u, volume (ball (cc b) (rr b)) ≤ s⁻¹ * I := by
    calc ∑' b : u, volume (ball (cc b) (rr b))
        ≤ ∑' b : u, s⁻¹ * ∫⁻ y in ball (cc b) (rr b), g y := tsum_le_tsum hterm
      _ = s⁻¹ * ∑' b : u, ∫⁻ y in ball (cc b) (rr b), g y := ENNReal.tsum_mul_left
      _ = s⁻¹ * ∫⁻ y in ⋃ b ∈ u, ball (cc b) (rr b), g y := by
          rw [lintegral_biUnion hu (fun _ _ ↦ measurableSet_ball) hdisj]
      _ ≤ s⁻¹ * I := by gcongr; exact setLIntegral_le_lintegral _ _
  have hvolS : volume S ≤ 5 ^ finrank ℝ E * (s⁻¹ * I) :=
    (measure_mono hSsub).trans (hvit.trans (by gcongr))
  calc s * volume S ≤ s * (5 ^ finrank ℝ E * (s⁻¹ * I)) := by gcongr
    _ = 5 ^ finrank ℝ E * ((s * s⁻¹) * I) := by ring
    _ = 5 ^ finrank ℝ E * I := by rw [ENNReal.mul_inv_cancel hs0 hstop, one_mul]

/-- The splitting step of the Marcinkiewicz argument: the level set `{M g > s}` is controlled by
the part of `g` above `s / 2`. -/
theorem mul_volume_lt_hlMaximal_le_indicator [Nontrivial E] {g : E → ℝ≥0∞} (hg : Measurable g)
    (s : ℝ) :
    ENNReal.ofReal s * volume {x | ENNReal.ofReal s < hlMaximal g x} ≤
      2 * 5 ^ finrank ℝ E * ∫⁻ y, {y | ENNReal.ofReal s < 2 * g y}.indicator g y := by
  by_cases hs : s ≤ 0
  · simp [ENNReal.ofReal_of_nonpos hs]
  push Not at hs
  set σ := ENNReal.ofReal s
  have hσt : σ ≠ ∞ := ENNReal.ofReal_ne_top
  set A := {y | σ < 2 * g y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.mul hg)
  set g₁ := A.indicator g
  set g₂ := Aᶜ.indicator g
  have hg₁ : Measurable g₁ := hg.indicator hA
  have hsplit : g = g₁ + g₂ := (Set.indicator_self_add_compl A g).symm
  have h2 : ∀ y, g₂ y ≤ σ / 2 := by
    intro y
    by_cases hy : y ∈ Aᶜ
    · simp only [g₂, indicator_of_mem hy]
      have h3 : ¬ σ < 2 * g y := hy
      push Not at h3
      exact (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2
        (by rwa [mul_comm])
    · simp [g₂, indicator_of_notMem hy]
  have hM2 : ∀ x, hlMaximal g x ≤ hlMaximal g₁ x + σ / 2 := by
    intro x
    calc hlMaximal g x = hlMaximal (g₁ + g₂) x := by rw [← hsplit]
      _ ≤ hlMaximal g₁ x + hlMaximal g₂ x := hlMaximal_add_le hg₁ g₂ x
      _ ≤ _ := add_le_add le_rfl (hlMaximal_le_of_le h2 x)
  have hsub : {x | σ < hlMaximal g x} ⊆ {x | σ / 2 < hlMaximal g₁ x} := by
    intro x hx
    have h3 : σ < hlMaximal g₁ x + σ / 2 := lt_of_lt_of_le hx (hM2 x)
    have h4 := ENNReal.sub_lt_of_lt_add ENNReal.half_le_self h3
    rwa [ENNReal.sub_half hσt] at h4
  have hweak := mul_volume_lt_hlMaximal_le g₁ (σ / 2)
  have h22 : σ = 2 * (σ / 2) := by
    rw [mul_comm]; exact (ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  calc σ * volume {x | σ < hlMaximal g x}
      ≤ σ * volume {x | σ / 2 < hlMaximal g₁ x} := by gcongr
    _ = 2 * (σ / 2 * volume {x | σ / 2 < hlMaximal g₁ x}) := by rw [← mul_assoc, ← h22]
    _ ≤ 2 * (5 ^ finrank ℝ E * ∫⁻ y, g₁ y) := by gcongr
    _ = 2 * 5 ^ finrank ℝ E * ∫⁻ y, g₁ y := by rw [mul_assoc]

/-- The one-dimensional computation behind the strong type estimate. -/
private theorem lintegral_Ioi_weight_ite {q : ℝ} (hq : 1 < q) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 2)) *
        (if ENNReal.ofReal t < 2 * a then a else 0) =
      ENNReal.ofReal q * (ENNReal.ofReal (q - 1)⁻¹ * 2 ^ (q - 1)) * a ^ q := by
  have hq0 : 0 < q := by linarith
  have hmeas : MeasurableSet {t : ℝ | ENNReal.ofReal t < 2 * a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have h1 : ∀ t : ℝ, ENNReal.ofReal (q * t ^ (q - 2)) *
        (if ENNReal.ofReal t < 2 * a then a else 0) =
      a * (ENNReal.ofReal q * {t : ℝ | ENNReal.ofReal t < 2 * a}.indicator
        (fun t ↦ ENNReal.ofReal (t ^ (q - 1 - 1))) t) := by
    intro t
    have : q - 1 - 1 = q - 2 := by ring
    rw [this, ENNReal.ofReal_mul hq0.le]
    by_cases ht : ENNReal.ofReal t < 2 * a
    · simp only [ht, ite_true,
      indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t < 2 * a} from ht)]
      ring
    · simp only [ht, ite_false, indicator_of_notMem
        (show t ∉ {t : ℝ | ENNReal.ofReal t < 2 * a} from ht)]
      simp
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ ↦
      ENNReal.ofReal q * {t : ℝ | ENNReal.ofReal t < 2 * a}.indicator
        (fun t ↦ ENNReal.ofReal (t ^ (q - 1 - 1))) t),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioi_indicator_rpow (by linarith : 0 < q - 1) (2 * a),
    ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q - 1)]
  have : a ^ q = a * a ^ (q - 1) := by
    have := ENNReal.rpow_add_of_nonneg (x := a) 1 (q - 1) zero_le_one (by linarith)
    rw [ENNReal.rpow_one] at this
    rw [← this]; congr 1; ring
  rw [this]
  ring

/-- **The Hardy–Littlewood maximal theorem** in `L^q(E)`, `1 < q < ∞`:
`∫ (M g)^q ≤ 2^q 5ⁿ q/(q - 1) ∫ g^q`. -/
theorem lintegral_hlMaximal_rpow_le [Nontrivial E] {q : ℝ} (hq : 1 < q) {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, hlMaximal g x ^ q ≤
      ENNReal.ofReal (2 ^ q * 5 ^ finrank ℝ E * q / (q - 1)) * ∫⁻ x, g x ^ q := by
  have hq0 : 0 < q := by linarith
  rw [lintegral_rpow_eq_lintegral_meas_lt (measurable_hlMaximal g) hq0]
  set Φ : ℝ → E → ℝ≥0∞ := fun t y ↦ {y | ENNReal.ofReal t < 2 * g y}.indicator g y
  have hΦ' : ∀ t y, Φ t y = if ENNReal.ofReal t < 2 * g y then g y else 0 := by
    intro t y; simp [Φ, Set.indicator_apply]
  have hmS : MeasurableSet {z : ℝ × E | ENNReal.ofReal z.1 < 2 * g z.2} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      (measurable_const.mul (hg.comp measurable_snd))
  have hΦm : Measurable (Function.uncurry Φ) := by
    have : Function.uncurry Φ =
        {z : ℝ × E | ENNReal.ofReal z.1 < 2 * g z.2}.indicator (fun z ↦ g z.2) := by
      ext ⟨t, y⟩; simp [Φ, Set.indicator_apply]
    rw [this]
    exact (hg.comp measurable_snd).indicator hmS
  have hΦt : ∀ t, Measurable (Φ t) := fun t ↦ hΦm.comp measurable_prodMk_left
  have hw : Measurable fun t : ℝ ↦ ENNReal.ofReal (q * t ^ (q - 2)) := by fun_prop
  have hstep : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 1)) *
        volume {x | ENNReal.ofReal t < hlMaximal g x} ≤
      ENNReal.ofReal (q * t ^ (q - 2)) * (2 * 5 ^ finrank ℝ E * ∫⁻ y, Φ t y) := by
    intro t ht
    have ht0 : 0 < t := ht
    have e : t ^ (q - 1) = t ^ (q - 2) * t := by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    have : ENNReal.ofReal (q * t ^ (q - 1)) =
        ENNReal.ofReal (q * t ^ (q - 2)) * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul (by positivity), e, mul_assoc]
    rw [this, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact mul_volume_lt_hlMaximal_le_indicator hg t
  have hc : (2 : ℝ≥0∞) * 5 ^ finrank ℝ E *
      (ENNReal.ofReal q * (ENNReal.ofReal (q - 1)⁻¹ * 2 ^ (q - 1))) =
      ENNReal.ofReal (2 ^ q * 5 ^ finrank ℝ E * q / (q - 1)) := by
    have hr : (2 : ℝ) ^ q * 5 ^ finrank ℝ E * q / (q - 1) =
        2 * 5 ^ finrank ℝ E * (q * ((q - 1)⁻¹ * 2 ^ (q - 1))) := by
      have : (q - 1) ≠ 0 := by linarith
      rw [Real.rpow_sub_one two_ne_zero]
      field_simp
    have h2 : ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) = 2 ^ (q - 1) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]; simp
    have h5 : ENNReal.ofReal ((5 : ℝ) ^ finrank ℝ E) = 5 ^ finrank ℝ E := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), h2, h5]
    simp
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (q * t ^ (q - 1)) *
          volume {x | ENNReal.ofReal t < hlMaximal g x}
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (q * t ^ (q - 2)) *
          (2 * 5 ^ finrank ℝ E * ∫⁻ y, Φ t y) := setLIntegral_mono' measurableSet_Ioi hstep
    _ = 2 * 5 ^ finrank ℝ E * ∫⁻ t in Ioi 0, ∫⁻ y, ENNReal.ofReal (q * t ^ (q - 2)) * Φ t y := by
        have h5 : (2 : ℝ≥0∞) * 5 ^ finrank ℝ E ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        rw [← lintegral_const_mul' _ _ h5]
        refine lintegral_congr fun t ↦ ?_
        rw [lintegral_const_mul _ (hΦt t), mul_left_comm]
    _ = 2 * 5 ^ finrank ℝ E * ∫⁻ y, ∫⁻ t in Ioi 0, ENNReal.ofReal (q * t ^ (q - 2)) * Φ t y := by
        rw [lintegral_lintegral_swap ((hw.comp measurable_fst).mul hΦm).aemeasurable]
    _ = 2 * 5 ^ finrank ℝ E * ∫⁻ y, ENNReal.ofReal q * (ENNReal.ofReal (q - 1)⁻¹ * 2 ^ (q - 1)) *
          g y ^ q := by
        congr 1
        refine lintegral_congr fun y ↦ ?_
        simp_rw [hΦ']
        exact lintegral_Ioi_weight_ite hq (g y)
    _ = _ := by
        have hne : ENNReal.ofReal q * (ENNReal.ofReal (q - 1)⁻¹ * (2 : ℝ≥0∞) ^ (q - 1)) ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top))
        rw [lintegral_const_mul' _ _ hne, ← hc]
        ring

end BrOC.Harmonic
