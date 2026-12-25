/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

/-!
# The Kobayashi distance: discs, chains and first properties (blueprint M03, 1-3, 5, 12)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Disc
variable {V : Set X} {f : ℂ → X} {p q : X}

/-- A holomorphic disc composed with a holomorphic self-map of the unit disc is a disc. -/
theorem IsDisc.comp (hf : IsDisc V f) {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m (ball 0 1))
    (hm' : MapsTo m (ball 0 1) (ball 0 1)) : IsDisc V (f ∘ m) :=
  ⟨hf.1.comp (mdifferentiableOn_iff_differentiableOn.2 hm) hm', hf.2.comp hm'⟩

/-- The distance along discs is at most the distance of the two parameters of a disc. -/
theorem discDist_le (hf : IsDisc V f) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hb : b ∈ ball (0 : ℂ) 1) :
    discDist V (f a) (f b) ≤ ENNReal.ofReal (2 * hyperbolicDist a b) := by
  rw [hyperbolicDist_comm, hyperbolicDist_def, pseudoHyperbolicExpr_eq_norm_div_norm,
    norm_sub_rev]
  exact iInf₂_le_of_le f hf <| iInf₂_le_of_le a ha <| iInf₂_le_of_le b hb <|
    iInf₂_le_of_le rfl rfl le_rfl

/-- If the distance along discs is small, one disc with parameters `0` and `t` realizes it. -/
theorem exists_isDisc_of_discDist_lt {c : ℝ} (h : discDist V p q < ENNReal.ofReal c) :
    ∃ f, ∃ t ∈ Ico (0 : ℝ) 1, IsDisc V f ∧ f 0 = p ∧ f t = q ∧ 2 * Real.artanh t < c := by
  simp only [discDist, iInf_lt_iff] at h
  obtain ⟨f, hf, a, ha, b, hb, rfl, rfl, h⟩ := h
  rw [mem_ball_zero_iff] at ha hb
  have hρ : ‖a - b‖ / ‖1 - conj a * b‖ = ‖discInvolution a b‖ := by
    rw [norm_discInvolution, pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
  set t := ‖discInvolution a b‖ with ht
  have ht1 : t < 1 := by
    rw [ht, norm_discInvolution]
    exact pseudoHyperbolicExpr_lt_one_of_norm_lt_one hb ha
  have ht0 : 0 ≤ t := norm_nonneg _
  obtain ⟨u, hu, htu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * t = discInvolution a b := by
    rcases ht0.eq_or_lt with h0 | h0
    · refine ⟨1, by simp, ?_⟩
      rw [← h0, norm_eq_zero.1 (ht.symm.trans h0.symm)]
      simp
    · refine ⟨discInvolution a b / t, ?_, div_mul_cancel₀ _ (by exact_mod_cast h0.ne')⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0, ← ht, div_self h0.ne']
  have hm : MapsTo (fun w ↦ u * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa [hu] using hw
  refine ⟨f ∘ discInvolution a ∘ fun w ↦ u * w, t, ⟨ht0, ht1⟩, ?_, by simp, ?_, ?_⟩
  · exact hf.comp ((differentiableOn_discInvolution ha).comp (by fun_prop) hm)
      ((mapsTo_discInvolution ha).comp hm)
  · simp only [Function.comp_apply, htu, discInvolution_discInvolution ha hb.le]
  · rw [hρ] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg zero_le_two (Real.artanh_nonneg ht0))).1 h

/-- The distance along one disc is symmetric. -/
theorem discDist_comm : discDist V p q = discDist V q p := by
  suffices h : ∀ p q : X, discDist V p q ≤ discDist V q p from le_antisymm (h p q) (h q p)
  intro p q
  conv_rhs => rw [discDist]
  simp only [le_iInf_iff]
  rintro f hf a ha b hb rfl rfl
  refine (discDist_le hf hb ha).trans_eq ?_
  rw [hyperbolicDist_def, pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]

/-- The chain distance is at most the distance along one disc. -/
theorem hypEDist_le_discDist : hypEDist V p q ≤ discDist V p q := by
  refine iInf_le_of_le 1 <| iInf_le_of_le (fun i ↦ if i = 0 then p else q) <|
    iInf₂_le_of_le rfl rfl ?_
  simp

/-- The distance between two values of a disc. -/
theorem hypEDist_le_of_isDisc (hf : IsDisc V f) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hb : b ∈ ball (0 : ℂ) 1) :
    hypEDist V (f a) (f b) ≤ ENNReal.ofReal (2 * hyperbolicDist a b) :=
  hypEDist_le_discDist.trans (discDist_le hf ha hb)

/-- A small distance is realized by a finite chain of discs. -/
theorem exists_chain {c : ℝ} (h : hypEDist V p q < ENNReal.ofReal c) :
    ∃ (n : ℕ) (x : ℕ → X) (f : ℕ → ℂ → X) (t : ℕ → ℝ), x 0 = p ∧ x n = q ∧
      (∀ i < n, IsDisc V (f i) ∧ t i ∈ Ico (0 : ℝ) 1 ∧ f i 0 = x i ∧ f i (t i) = x (i + 1)) ∧
      ∑ i ∈ Finset.range n, 2 * Real.artanh (t i) < c := by
  simp only [hypEDist, iInf_lt_iff] at h
  obtain ⟨n, x, h0, hn, h⟩ := h
  have htop : ∀ i ∈ Finset.range n, discDist V (x i) (x (i + 1)) ≠ ∞ := fun i hi ↦
    ((Finset.single_le_sum (f := fun j ↦ discDist V (x j) (x (j + 1)))
      (fun _ _ ↦ zero_le) hi).trans_lt (h.trans ENNReal.ofReal_lt_top)).ne
  set d : ℕ → ℝ := fun i ↦ (discDist V (x i) (x (i + 1))).toReal with hd
  have hsum : ∑ i ∈ Finset.range n, d i < c := by
    rw [hd, ← ENNReal.toReal_sum htop]
    exact ENNReal.toReal_lt_of_lt_ofReal h
  set η := (c - ∑ i ∈ Finset.range n, d i) / (n + 1) with hη
  have hη0 : 0 < η := div_pos (sub_pos.2 hsum) (by positivity)
  have key : ∀ i, ∃ (f : ℂ → X) (t : ℝ), i < n → IsDisc V f ∧ t ∈ Ico (0 : ℝ) 1 ∧ f 0 = x i ∧
      f t = x (i + 1) ∧ 2 * Real.artanh t < d i + η := by
    intro i
    by_cases hi : i < n
    · have : discDist V (x i) (x (i + 1)) < ENNReal.ofReal (d i + η) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη0.le,
          ENNReal.ofReal_toReal (htop i (Finset.mem_range.2 hi))]
        exact ENNReal.lt_add_right (htop i (Finset.mem_range.2 hi))
          (ENNReal.ofReal_pos.2 hη0).ne'
      obtain ⟨f, t, ht, hf, h1, h2, h3⟩ := exists_isDisc_of_discDist_lt this
      exact ⟨f, t, fun _ ↦ ⟨hf, ht, h1, h2, h3⟩⟩
    · exact ⟨fun _ ↦ p, 0, fun h ↦ (hi h).elim⟩
  choose f t hft using key
  refine ⟨n, x, f, t, h0, hn, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hft i hi
    exact ⟨h1, h2, h3, h4⟩
  calc ∑ i ∈ Finset.range n, 2 * Real.artanh (t i)
      ≤ ∑ i ∈ Finset.range n, (d i + η) :=
        Finset.sum_le_sum fun i hi ↦ (hft i (Finset.mem_range.1 hi)).2.2.2.2.le
    _ = ∑ i ∈ Finset.range n, d i + n * η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ < ∑ i ∈ Finset.range n, d i + (n + 1) * η := by gcongr; linarith
    _ = c := by rw [hη]; field_simp; ring

end Disc

section Metric
variable [IsManifold 𝓘(ℂ) 1 X] {V W : Set X} {p q z w : X}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The distance is symmetric. -/
theorem hypEDist_comm : hypEDist V p q = hypEDist V q p := by
  suffices h : ∀ p q : X, hypEDist V p q ≤ hypEDist V q p from le_antisymm (h p q) (h q p)
  intro p q
  conv_rhs => rw [hypEDist]
  simp only [le_iInf_iff]
  intro n x h0 hn
  refine iInf_le_of_le n <| iInf_le_of_le (fun i ↦ x (n - i)) <|
    iInf₂_le_of_le (by simpa using hn) (by simpa using h0) ?_
  rw [← Finset.sum_range_reflect (fun i ↦ discDist V (x i) (x (i + 1))) n]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).le
  rw [Finset.mem_range] at hi
  have e1 : n - 1 - i = n - (i + 1) := by lia
  have e2 : n - (i + 1) + 1 = n - i := by lia
  simp only [e1, e2]
  exact discDist_comm

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The distance from a point to itself vanishes, even outside `V`. -/
theorem hypEDist_self (p : X) : hypEDist V p p = 0 := by
  exact nonpos_iff_eq_zero.1 <| iInf_le_of_le 0 <| iInf_le_of_le (fun _ ↦ p) <|
    iInf₂_le_of_le rfl rfl (by simp)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The triangle inequality. -/
theorem hypEDist_triangle (p q w : X) :
    hypEDist V p w ≤ hypEDist V p q + hypEDist V q w := by
  conv_rhs => rw [hypEDist, hypEDist]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro m y g0 gm n x h0 hn
  set x' : ℕ → X := fun i ↦ if i ≤ n then x i else y (i - n) with hx'
  have hy : ∀ i, x' (n + i) = y i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hx', hn, g0]
    · simp [hx', show ¬n + i ≤ n by lia]
  refine iInf_le_of_le (n + m) <| iInf_le_of_le x' <|
    iInf₂_le_of_le (by simp [hx', h0]) (by rw [hy, gm]) ?_
  rw [Finset.sum_range_add]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
    (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc, hy, hy]))
  rw [Finset.mem_range] at hi
  simp [hx', hi.le, Nat.succ_le_of_lt hi]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A finite positive distance forces both points to lie in `V`. -/
theorem mem_of_hypEDist_ne_top (h : hypEDist V p q ≠ ∞) (hpq : p ≠ q) : p ∈ V ∧ q ∈ V := by
  have h' : hypEDist V p q < ENNReal.ofReal ((hypEDist V p q).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal h]
    exact ENNReal.lt_add_right h (by simp)
  obtain ⟨n, x, f, t, rfl, rfl, hc, -⟩ := exists_chain h'
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ hpq (by rw [hn])
  constructor
  · obtain ⟨hf, -, h0, -⟩ := hc 0 hn
    exact h0 ▸ hf.2 (mem_ball_self one_pos)
  · obtain ⟨hf, ht, -, h1⟩ := hc (n - 1) (by lia)
    rw [Nat.sub_add_cancel hn] at h1
    refine h1 ▸ hf.2 ?_
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Holomorphic maps do not increase the distance. -/
theorem hypEDist_map_le {Y : Type} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {V' : Set Y} {F : X → Y}
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V) (hm : MapsTo F V V') :
    hypEDist V' (F p) (F q) ≤ hypEDist V p q := by
  conv_rhs => rw [hypEDist]
  simp only [le_iInf_iff]
  intro n x h0 hn
  refine iInf_le_of_le n <| iInf_le_of_le (F ∘ x) <|
    iInf₂_le_of_le (by simp [h0]) (by simp [hn]) <| Finset.sum_le_sum fun i _ ↦ ?_
  conv_rhs => rw [discDist]
  simp only [le_iInf_iff]
  intro f hf a ha b hb h1 h2
  have hf' : IsDisc V' (F ∘ f) := ⟨hF.comp hf.1 hf.2, hm.comp hf.2⟩
  refine (le_of_eq (by simp [h1, h2])).trans ((discDist_le hf' ha hb).trans_eq ?_)
  rw [hyperbolicDist_comm, hyperbolicDist_def, pseudoHyperbolicExpr_eq_norm_div_norm,
    norm_sub_rev]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A biholomorphism preserves the distance and the hyperbolic discs. -/
theorem hypEDist_eq_of_inverse {Y : Type} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {V' : Set Y}
    {F : X → Y} {G : Y → X} (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V)
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G V')
    (hm : MapsTo F V V') (hm' : MapsTo G V' V) (hGF : LeftInvOn G F V) (hFG : LeftInvOn F G V')
    (hp : p ∈ V) (hq : q ∈ V) (r : ℝ) :
    hypEDist V' (F p) (F q) = hypEDist V p q ∧ F '' hypDisc V p r = hypDisc V' (F p) r := by
  have key : ∀ w ∈ V, hypEDist V' (F p) (F w) = hypEDist V p w := fun w hw ↦ by
    refine le_antisymm (hypEDist_map_le hF hm) ?_
    -- the same inequality for the inverse map, in the other order of the two surfaces
    have : hypEDist V (G (F p)) (G (F w)) ≤ hypEDist V' (F p) (F w) := by
      conv_rhs => rw [hypEDist]
      simp only [le_iInf_iff]
      intro n x h0 hn
      refine iInf_le_of_le n <| iInf_le_of_le (G ∘ x) <|
        iInf₂_le_of_le (by simp [h0]) (by simp [hn]) <| Finset.sum_le_sum fun i _ ↦ ?_
      conv_rhs => rw [discDist]
      simp only [le_iInf_iff]
      intro f hf a ha b hb h1 h2
      have hf' : IsDisc V (G ∘ f) := ⟨hG.comp hf.1 hf.2, hm'.comp hf.2⟩
      refine (le_of_eq (by simp [h1, h2])).trans ((discDist_le hf' ha hb).trans_eq ?_)
      rw [hyperbolicDist_comm, hyperbolicDist_def, pseudoHyperbolicExpr_eq_norm_div_norm,
        norm_sub_rev]
    rwa [hGF hp, hGF hw] at this
  refine ⟨key q hq, Subset.antisymm ?_ fun w' hw' ↦ ?_⟩
  · rintro _ ⟨w, ⟨hw, hd⟩, rfl⟩
    exact ⟨hm hw, (key w hw).trans_lt hd⟩
  · refine ⟨G w', ⟨hm' hw'.1, ?_⟩, hFG hw'.1⟩
    rw [← key _ (hm' hw'.1), hFG hw'.1]
    exact hw'.2

end Metric

section Chart
variable [IsManifold 𝓘(ℂ) 1 X] {V : Set X} {e e' : OpenPartialHomeomorph X ℂ} {x : X}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A disc composed with a chart is differentiable at a parameter sent into the chart. -/
theorem IsDisc.differentiableAt_chart {f : ℂ → X} (hf : IsDisc V f) (he : e ∈ charts X) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hfa : f a ∈ e.source) : DifferentiableAt ℂ (e ∘ f) a := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  exact (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mdifferentiableAt
    (e.open_source.mem_nhds hfa)).comp a (hf.1.mdifferentiableAt (isOpen_ball.mem_nhds ha))

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A disc is continuous at the points of the unit disc. -/
theorem IsDisc.continuousAt {f : ℂ → X} (hf : IsDisc V f) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousAt f a := hf.1.continuousOn.continuousAt (isOpen_ball.mem_nhds ha)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- Around a point of a chart there is a round disc of the chart inside a given neighbourhood. -/
theorem exists_ball_chart (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) {O : Set X}
    (hO : O ∈ 𝓝 x) : ∃ ρ > (0 : ℝ), ∀ ζ ∈ ball (e x) ρ, ζ ∈ e.target ∧ e.symm ζ ∈ O := by
  have h : ∀ᶠ ζ in 𝓝 (e x), ζ ∈ e.target ∧ e.symm ζ ∈ O := by
    refine Eventually.and (e.open_target.mem_nhds (e.map_source hx)) ?_
    exact (e.tendsto_symm hx).eventually hO
  exact Metric.eventually_nhds_iff_ball.1 h

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The disc obtained from a round disc in a chart. -/
theorem isDisc_chart (he : e ∈ charts X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ ζ ∈ ball c r, ζ ∈ e.target ∧ e.symm ζ ∈ V) :
    IsDisc V fun w ↦ e.symm (c + r * w) := by
  have hm : MapsTo (fun w : ℂ ↦ c + r * w) (ball 0 1) (ball c r) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  refine ⟨?_, fun w hw ↦ (h _ (hm hw)).2⟩
  have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero
  have h2 : DifferentiableOn ℂ (fun w : ℂ ↦ c + r * w) (ball 0 1) := by fun_prop
  exact h1.comp (mdifferentiableOn_iff_differentiableOn.2 h2) fun w hw ↦ (h _ (hm hw)).1

/-- Every point of `V` has an open neighbourhood in `V` at finite distance from it. -/
private theorem exists_nhds_hypEDist_ne_top (hV : IsOpen V) (hx : x ∈ V) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, hypEDist V x y ≠ ∞ := by
  set e := chartAt ℂ x with he
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨ρ, hρ, h⟩ := exists_ball_chart e hxe (hV.mem_nhds hx)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) ρ, e.isOpen_inter_preimage isOpen_ball,
    ⟨hxe, mem_ball_self hρ⟩, fun y hy ↦ ?_⟩
  have hf : IsDisc V fun w ↦ e.symm (e x + ρ * w) :=
    isDisc_chart (he ▸ IsManifold.chart_mem_maximalAtlas x) hρ h
  have hb : (e y - e x) / ρ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      div_lt_one hρ, ← dist_eq_norm]
    exact hy.2
  have := hypEDist_le_of_isDisc hf (mem_ball_self one_pos) hb
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  simp only [mul_zero, add_zero, mul_div_cancel₀ _ hρ', add_sub_cancel, e.left_inv hxe,
    e.left_inv hy.1] at this
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

/-- In a connected open set all distances are finite. -/
theorem hypEDist_ne_top {p q : X} (hV : IsOpen V) (hc : IsPreconnected V) (hp : p ∈ V)
    (hq : q ∈ V) : hypEDist V p q ≠ ∞ := by
  choose O hO hxO hfin using fun x : V ↦ exists_nhds_hypEDist_ne_top hV x.property
  set A := ⋃ x : {x : V // hypEDist V p x ≠ ∞}, O x.val
  set B := ⋃ x : {x : V // hypEDist V p x = ∞}, O x.val
  have htri : ∀ a b : X, hypEDist V p a ≠ ∞ → hypEDist V a b ≠ ∞ → hypEDist V p b ≠ ∞ :=
    fun a b h1 h2 ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (hypEDist_triangle p a b)
  have hAfin : ∀ y ∈ A, hypEDist V p y ≠ ∞ := fun y hy ↦ by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact htri _ _ x.property (hfin _ _ hx)
  have hBtop : ∀ y ∈ B, hypEDist V p y = ∞ := fun y hy ↦ by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    by_contra h
    exact htri _ _ h (hypEDist_comm (V := V) ▸ hfin _ _ hx) x.property
  have hsub : V ⊆ A := by
    refine hc.subset_left_of_subset_union (v := B) (isOpen_iUnion fun x ↦ hO _)
      (isOpen_iUnion fun x ↦ hO _) (disjoint_left.2 fun y h1 h2 ↦ hAfin y h1 (hBtop y h2))
      (fun y hy ↦ ?_) ⟨p, hp, ?_⟩
    · by_cases h : hypEDist V p y = ∞
      · exact Or.inr (mem_iUnion.2 ⟨⟨⟨y, hy⟩, h⟩, hxO _⟩)
      · exact Or.inl (mem_iUnion.2 ⟨⟨⟨y, hy⟩, h⟩, hxO _⟩)
    · refine mem_iUnion.2 ⟨⟨⟨p, hp⟩, ?_⟩, hxO _⟩
      simp [hypEDist_self]
  exact hAfin q (hsub hq)

end Chart

end FRS
