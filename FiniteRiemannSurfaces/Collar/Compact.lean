/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar.Distance

/-!
# Completeness, global comparisons and uniform discs (blueprint M04, steps 5-7)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The elementary comparison of the pseudohyperbolic and the Euclidean distance in a smaller
disc. -/
private theorem norm_sub_le_two_mul_hyperbolicDist {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖a - b‖ ≤ 2 * hyperbolicDist a b := by
  have hmem := pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one ha hb
  have h1 : pseudoHyperbolicExpr a b ≤ hyperbolicDist a b := by
    rw [hyperbolicDist_def]
    exact Real.self_le_artanh (pseudoHyperbolicExpr_nonneg a b) hmem.2
  have hne : 1 - conj b * a ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le hb
  have h2 : ‖1 - conj b * a‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h3 : ‖a - b‖ = pseudoHyperbolicExpr a b * ‖1 - conj b * a‖ := by
    rw [pseudoHyperbolicExpr_eq_norm_div_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]
  rw [h3]
  have h4 := pseudoHyperbolicExpr_nonneg a b
  nlinarith [norm_nonneg (1 - conj b * a)]

/-- In a disc of radius `r < 1` the hyperbolic distance is bounded by the Euclidean one. -/
private theorem hyperbolicDist_le_mul_norm_sub {a b : ℂ} {r : ℝ} (hr : r < 1) (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r) : hyperbolicDist a b ≤ 4 / (1 - r ^ 2) ^ 3 * ‖a - b‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg a).trans ha
  have ha1 : ‖a‖ < 1 := ha.trans_lt hr
  have hb1 : ‖b‖ < 1 := hb.trans_lt hr
  have hmem := pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one ha1 hb1
  set p := pseudoHyperbolicExpr a b with hp
  have hp0 : 0 ≤ p := pseudoHyperbolicExpr_nonneg a b
  have hne : 1 - conj b * a ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha1.le hb1
  set q := 1 - r ^ 2 with hq
  have hq0 : 0 < q := by rw [hq]; nlinarith
  have hD0 : 0 < ‖1 - conj b * a‖ := norm_pos_iff.2 hne
  have hD1 : q ≤ ‖1 - conj b * a‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, Complex.norm_conj, hq, sq]
    exact sub_le_sub_left (mul_le_mul hb ha (norm_nonneg _) hr0) 1
  have hD2 : ‖1 - conj b * a‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h1 : p ≤ ‖a - b‖ / q := by
    rw [hp, pseudoHyperbolicExpr_eq_norm_div_norm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hq0 hD1
  have h2 : q ^ 2 / 4 ≤ 1 - p ^ 2 := by
    rw [hp, one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero hne]
    have h3 : q ≤ 1 - ‖a‖ ^ 2 := by
      rw [hq]
      exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) 1
    have h4 : q ≤ 1 - ‖b‖ ^ 2 := by
      rw [hq]
      exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) 1
    have h5 : ‖1 - conj b * a‖ ^ 2 ≤ 4 := by nlinarith
    rw [sq q]
    exact div_le_div₀ (mul_nonneg (hq0.le.trans h3) (hq0.le.trans h4))
      (mul_le_mul h3 h4 hq0.le (hq0.le.trans h3)) (by positivity) h5
  have : 0 < 1 - p ^ 2 := lt_of_lt_of_le (by positivity) h2
  have h7 : hyperbolicDist a b ≤ p / (1 - p ^ 2) := by
    rw [hyperbolicDist_def, ← hp]
    exact Real.artanh_le_self_div_one_sub_sq hp0 hmem.2
  refine h7.trans ?_
  have h8 : p / (1 - p ^ 2) ≤ (‖a - b‖ / q) / (q ^ 2 / 4) :=
    div_le_div₀ (by positivity) h1 (by positivity) h2
  refine h8.trans_eq ?_
  field_simp

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)
  (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- **Completeness.** Hyperbolic discs of bounded radius around the points of a compact set lie
in a common compact subset of the surface. -/
theorem FiniteSurface.exists_isCompact_iUnion_hypDisc {K : Set X} (hK : IsCompact K)
    (hKS : K ⊆ S.carrier) (R : ℝ) :
    ∃ K' ⊆ S.carrier, IsCompact K' ∧ ∀ z ∈ K, hypDisc S.carrier z R ⊆ K' := by
  obtain ⟨a, ha1, -, -⟩ := exists_lt_one_forall_lt (fun i ↦ S.inner_lt_one i) zero_lt_one
  obtain ⟨t₀, ht₀, hKt⟩ := S.exists_subset_core hK hKS ha1
  have hR' : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  choose t ht h using fun i ↦ S.hypEDist_collar hH i hR' one_pos ht₀.2
  obtain ⟨s, hs1, -, hs⟩ := exists_lt_one_forall_lt (fun i ↦ (ht i).2) zero_lt_one
  refine ⟨S.core s, sdiff_subset,
    S.isCompact_core hc hs1, fun z hz w hw ↦ ?_⟩
  refine ⟨hw.1, fun hwf ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hwf
  have hwz : hypEDist S.carrier w z < ENNReal.ofReal (max R 1) := by
    rw [hypEDist_comm]
    exact hw.2.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have h1 := ((h i w (FiniteSurface.funnel_anti (hs i).le hi)).1 z hwz).1
  exact (hKt hz).2 (mem_iUnion.2 ⟨i, h1⟩)

/-- Closed hyperbolic balls are compact. -/
theorem FiniteSurface.isCompact_closedBall {z : X} (hz : z ∈ S.carrier) (R : ℝ) :
    IsCompact {w ∈ S.carrier | hypEDist S.carrier z w ≤ ENNReal.ofReal R} := by
  have hR : (0 : ℝ) < max R 0 + 1 := by positivity
  obtain ⟨K, hKS, hK, h⟩ := S.exists_isCompact_iUnion_hypDisc hc hH (isCompact_singleton (x := z))
    (singleton_subset_iff.2 hz) (max R 0 + 1)
  have heq : {w ∈ S.carrier | hypEDist S.carrier z w ≤ ENNReal.ofReal R}
      = K ∩ hypEDist S.carrier z ⁻¹' Iic (ENNReal.ofReal R) := by
    ext w
    refine ⟨fun hw ↦ ⟨h z rfl ⟨hw.1, hw.2.trans_lt ?_⟩, hw.2⟩, fun hw ↦ ⟨hKS hw.1, hw.2⟩⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 ((le_max_left _ _).trans_lt (lt_add_one _))
  rw [heq]
  refine hK.of_isClosed_subset ?_ inter_subset_left
  exact ((continuousOn_hypEDist S.isOpen_carrier hH z).mono hKS).preimage_isClosed_of_isClosed
    hK.isClosed isClosed_Iic

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Comparison of the distance with that of the disc in a whole funnel, for close points, and a
lower bound for distant points. -/
theorem FiniteSurface.hypEDist_funnel (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ c > (0 : ℝ), ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel i t,
      ENNReal.ofReal (min 1 (c * hyperbolicDist (S.collar i x) (S.collar i y)))
          ≤ hypEDist S.carrier x y ∧
        (hyperbolicDist (S.collar i x) (S.collar i y) ≤ c → hypEDist S.carrier x y
          ≤ ENNReal.ofReal (c⁻¹ * hyperbolicDist (S.collar i x) (S.collar i y))) := by
  obtain ⟨t₁, ht₁, h₁⟩ := S.hypEDist_collar hH i two_pos one_pos ht.2
  set L := S.band i t t₁
  have hL : IsCompact L :=
    FiniteSurface.isCompact_band ht.1 (ht₁.2.trans (S.one_lt_inv_inner i))
  have hLS : L ⊆ S.carrier ∩ (S.collar i).source := FiniteSurface.band_subset ht₁.2
  obtain ⟨a, ha, A, hA, δ, hδ, hcomp⟩ :=
    exists_uniform_comparison S.isOpen_carrier hH (S.collar_mem i) hL hLS
  obtain ⟨K, hKS, hK, hKd⟩ :=
    S.exists_isCompact_iUnion_hypDisc hc hH hL (hLS.trans inter_subset_left) 1
  obtain ⟨b, hb1, hb⟩ := S.exists_band_bound hK hKS i
  set r := max b t₁
  have hr1 : r < 1 := max_lt hb1 ht₁.2
  have hr0 : 0 ≤ r := le_max_of_le_right ((S.inner_pos i).trans ht₁.1).le
  set C := 4 / (1 - r ^ 2) ^ 3
  have hC0 : 0 < C := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  set β₀ := C * 2
  have hβ₀0 : 0 < β₀ := by positivity
  set c := min (min 1 (1 / 4)) (min (min (a / C) (δ / β₀)) (min (δ / 4) (1 / (2 * A))))
  have hc0 : 0 < c := by
    refine lt_min (lt_min one_pos (by norm_num)) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
    all_goals positivity
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc4 : c ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hca : c ≤ a / C := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcδ : c ≤ δ / β₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcδ4 : c ≤ δ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcA : c ≤ 1 / (2 * A) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hc0, fun x hx y hy ↦ ?_⟩
  set β := hyperbolicDist (S.collar i x) (S.collar i y) with hβ
  have hβ0 : 0 ≤ β := hyperbolicDist_nonneg _ _
  have : 0 < c⁻¹ := inv_pos.2 hc0
  -- the lower bound is trivial for large distances
  have htriv : ENNReal.ofReal (min 1 (c * β)) ≤ 1 := ENNReal.ofReal_le_one.2 (min_le_left _ _)
  rcases lt_or_ge t₁ ‖S.collar i x‖ with hxt | hxt
  · have h := h₁ x ⟨hx.1, hxt, hx.2.2⟩
    constructor
    · rcases le_or_gt 1 (hypEDist S.carrier x y) with hd | hd
      · exact htriv.trans hd
      have h2 := (h.1 y (hd.trans_le (by simp))).2
      rw [one_add_one_eq_two, ENNReal.ofReal_mul two_pos.le] at h2
      have h3 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 two_pos).ne'
        ENNReal.ofReal_ne_top).1 h2
      refine (ENNReal.ofReal_le_ofReal ?_).trans h3
      exact (min_le_right _ _).trans (mul_le_of_le_one_left hβ0 hc1)
    · intro hβc
      have h2 : 2 * β < 2 := by linarith
      have h3 := (h.2 _ hy.2.2 h2).2
      rw [(S.collar i).left_inv hy.1] at h3
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      have h4 : 4 ≤ c⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hc0]
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hβ0
      rw [← hβ]
      linarith
  · have hxL : x ∈ L := ⟨hx.1, hx.2.1.le, hxt⟩
    have hxr : ‖S.collar i x‖ ≤ r := hxt.trans (le_max_right _ _)
    constructor
    · rcases le_or_gt 1 (hypEDist S.carrier x y) with hd | hd
      · exact htriv.trans hd
      have hyK : y ∈ K :=
        hKd x hxL ⟨FiniteSurface.funnel_subset_carrier t hy, by rwa [ENNReal.ofReal_one]⟩
      have hyr : ‖S.collar i y‖ ≤ r := (hb y hyK hy.1).trans (le_max_left _ _)
      have hβC : β ≤ C * ‖S.collar i x - S.collar i y‖ :=
        hyperbolicDist_le_mul_norm_sub hr1 hxr hyr
      rcases lt_or_ge (hypEDist S.carrier x y) (ENNReal.ofReal δ) with hdδ | hdδ
      · refine (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)).trans
          ((hcomp x hxL).2 y hdδ).2
        calc c * β ≤ a / C * (C * ‖S.collar i x - S.collar i y‖) :=
              mul_le_mul hca hβC hβ0 (by positivity)
          _ = _ := by field_simp
      · refine (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)).trans hdδ
        have h2 : β ≤ β₀ := by
          refine hβC.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
          refine (norm_sub_le _ _).trans ?_
          linarith
        calc c * β ≤ δ / β₀ * β₀ := mul_le_mul hcδ h2 hβ0 (by positivity)
          _ = δ := div_mul_cancel₀ δ hβ₀0.ne'
    · intro hβc
      have h2 : ‖S.collar i x - S.collar i y‖ ≤ 2 * β :=
        norm_sub_le_two_mul_hyperbolicDist hx.2.2 hy.2.2
      have h3 : ‖S.collar i x - S.collar i y‖ < δ := by linarith
      refine (((hcomp x hxL).1 y hy.1 h3).2).trans (ENNReal.ofReal_le_ofReal ?_)
      have h4 : 2 * A ≤ c⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hc0, ← one_div]
        exact hcA
      calc A * ‖S.collar i x - S.collar i y‖ ≤ A * (2 * β) :=
            mul_le_mul_of_nonneg_left h2 hA.le
        _ = 2 * A * β := by ring
        _ ≤ c⁻¹ * β := mul_le_mul_of_nonneg_right h4 hβ0

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- Two different funnels are at positive distance. -/
theorem FiniteSurface.hypEDist_ends {i j : Fin S.numEnds} (hij : i ≠ j) {t t' : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ c > (0 : ℝ), ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel j t',
      ENNReal.ofReal c ≤ hypEDist S.carrier x y := by
  obtain ⟨t₁, ht₁, h₁⟩ := S.hypEDist_collar hH i one_pos one_pos ht.2
  have hL : IsCompact (S.band i t t₁) :=
    FiniteSurface.isCompact_band ht.1 (ht₁.2.trans (S.one_lt_inv_inner i))
  obtain ⟨a, -, A, -, δ, hδ, hcomp⟩ := exists_uniform_comparison S.isOpen_carrier hH
    (S.collar_mem i) hL (FiniteSurface.band_subset ht₁.2)
  refine ⟨min 1 δ, lt_min one_pos hδ, fun x hx y hy ↦ le_of_not_gt fun hd ↦ ?_⟩
  have hyi : y ∉ (S.collar i).source := fun h ↦
    disjoint_left.1 (S.disjoint_collar hij) h hy.1
  rcases lt_or_ge t₁ ‖S.collar i x‖ with hxt | hxt
  · have h := (h₁ x ⟨hx.1, hxt, hx.2.2⟩).1 y
      (hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    exact hyi h.1.1
  · have h := (hcomp x ⟨hx.1, hx.2.1.le, hxt⟩).2 y
      (hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    exact hyi h.1.2

/-- There is a holomorphic disc at `p` that covers the hyperbolic disc of radius `r` around
`p`, with the constant `B`. -/
private def HasDiscAt (V : Set X) (r B : ℝ) (p : X) : Prop :=
  ∃ h : ℂ → X, IsDisc V h ∧ InjOn h (ball 0 1) ∧ h 0 = p ∧
    ∀ q, hypEDist V p q < ENNReal.ofReal r →
      ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B * (hypEDist V p q).toReal

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH in
/-- `HasDiscAt` is preserved when the radius decreases and the constant increases. -/
private theorem HasDiscAt.mono {V : Set X} {r r' B B' : ℝ} {p : X} (h : HasDiscAt V r B p)
    (hr : r' ≤ r) (hB : B ≤ B') : HasDiscAt V r' B' p := by
  obtain ⟨f, hf, hi, h0, hq⟩ := h
  refine ⟨f, hf, hi, h0, fun q hd ↦ ?_⟩
  obtain ⟨b, h1, h2, h3⟩ := hq q (hd.trans_le (ENNReal.ofReal_le_ofReal hr))
  exact ⟨b, h1, h2, h3.trans (mul_le_mul_of_nonneg_right hB ENNReal.toReal_nonneg)⟩

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- The uniform discs near an end. -/
private theorem FiniteSurface.discs_end (i : Fin S.numEnds) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ p ∈ S.funnel i t, HasDiscAt S.carrier (1 / 8) 2 p := by
  obtain ⟨t₁, ht₁, h₁⟩ := S.hypEDist_collar hH i one_pos one_pos zero_lt_one
  have hi0 := S.inner_pos i
  have hi1 := S.inner_lt_one i
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t₁ < t ∧ 3 * (1 - t ^ 2) < 1 - S.inner i ^ 2 :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht₁.2)).and
      (eventually_mul_one_sub_sq_lt 3 (by nlinarith))
  obtain ⟨t, ⟨htt, htQ⟩, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨t, ⟨ht₁.1.trans htt, ht2⟩, fun p hp ↦ ?_⟩
  set ζ := S.collar i p with hζ
  have hζ1 : ‖ζ‖ < 1 := hp.2.2
  have hQt : 1 - ‖ζ‖ ^ 2 ≤ 1 - t ^ 2 := by
    have : t < ‖ζ‖ := hp.2.1
    nlinarith [hi0.trans (ht₁.1.trans htt)]
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  set m : ℂ → ℂ := fun b ↦ discInvolution ζ (((1 / 2 : ℝ) : ℂ) * b) with hm
  have hmb : ∀ b ∈ ball (0 : ℂ) 1, ‖((1 / 2 : ℝ) : ℂ) * b‖ ≤ 1 / 2 := fun b hb ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h12]
    exact mul_le_of_le_one_right h12 (mem_ball_zero_iff.1 hb).le
  have hmem : ∀ b ∈ ball (0 : ℂ) 1, S.inner i < ‖m b‖ ∧ ‖m b‖ < 1 := fun b hb ↦ by
    refine S.moebius_mem_annulus i hζ1 (s := 1 / 2) (by norm_num) (hmb b hb) ?_
    norm_num
    linarith
  have hmd : DifferentiableOn ℂ m (ball 0 1) :=
    (differentiableOn_discInvolution hζ1).comp (differentiableOn_id.const_mul _)
      (mapsTo_ofReal_mul_ball h12 (by norm_num))
  refine ⟨(S.collar i).symm ∘ m, S.isDisc_symm_comp i hmd hmem, ?_, ?_, fun q hq ↦ ?_⟩
  · intro b hb b' hb' h
    have h1 : m b = m b' := by
      have h2 := congrArg (S.collar i) h
      simp only [Function.comp_apply] at h2
      rwa [(S.collar i).right_inv (FiniteSurface.mem_collar_target (hmem b hb).1 (hmem b hb).2),
        (S.collar i).right_inv
          (FiniteSurface.mem_collar_target (hmem b' hb').1 (hmem b' hb').2)] at h2
    have h3 := congrArg (discInvolution ζ) h1
    rw [hm] at h3
    simp only at h3
    rw [discInvolution_discInvolution hζ1 ((hmb b hb).trans (by norm_num)),
      discInvolution_discInvolution hζ1 ((hmb b' hb').trans (by norm_num))] at h3
    exact mul_left_cancel₀ (by norm_num) h3
  · simp [hm, hζ, (S.collar i).left_inv hp.1]
  · have hfun := (h₁ p (FiniteSurface.funnel_anti htt.le hp)).1 q
      (hq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num)))
    set d := hypEDist S.carrier p q
    have hdtop : d ≠ ∞ := ne_top_of_lt hq
    have hd8 : d.toReal < 1 / 8 := by
      have h := (ENNReal.toReal_lt_toReal hdtop ENNReal.ofReal_ne_top).2 hq
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    have hζ' : ‖S.collar i q‖ < 1 := hfun.1.2.2
    have hβ : hyperbolicDist ζ (S.collar i q) ≤ d.toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdtop) hfun.2
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg two_pos.le (hyperbolicDist_nonneg _ _)),
        ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + 1 by norm_num)] at h
      linarith
    have hmemq := pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hζ1 hζ'
    have hpβ : pseudoHyperbolicExpr ζ (S.collar i q) ≤ d.toReal :=
      (Real.self_le_artanh (pseudoHyperbolicExpr_nonneg _ _) hmemq.2).trans
        (by rwa [← hyperbolicDist_def])
    set c := discInvolution ζ (S.collar i q) with hcdef
    have hcn : ‖c‖ ≤ d.toReal := by
      rwa [hcdef, norm_discInvolution, pseudoHyperbolicExpr_comm]
    have h2c : ‖2 * c‖ = 2 * ‖c‖ := by rw [norm_mul, Complex.norm_two]
    refine ⟨2 * c, ?_, by linarith, by linarith⟩
    have h1 : ((1 / 2 : ℝ) : ℂ) * (2 * c) = c := by
      push_cast
      ring
    rw [Function.comp_apply, hm]
    simp only
    rw [h1, hcdef, discInvolution_discInvolution hζ1 hζ'.le, (S.collar i).left_inv hfun.1.1]

omit hc in
/-- The uniform discs near a point of the surface. -/
private theorem FiniteSurface.discs_local {p : X} (hp : p ∈ S.carrier) :
    ∃ N ∈ 𝓝 p, ∃ r > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ x ∈ N, HasDiscAt S.carrier r B x := by
  set e := chartAt ℂ p
  have hec : e ∈ charts X := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  have hW : e.target ∩ e.symm ⁻¹' S.carrier ∈ 𝓝 (e p) := by
    refine (e.isOpen_inter_preimage_symm S.isOpen_carrier).mem_nhds ⟨e.map_source hpe, ?_⟩
    rwa [mem_preimage, e.left_inv hpe]
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 hW
  set ρ₁ := ρ / 3 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  set L := e.symm '' closedBall (e p) ρ₁
  have hsub : closedBall (e p) ρ₁ ⊆ closedBall (e p) ρ :=
    closedBall_subset_closedBall (by linarith)
  have hLc : IsCompact L := (ProperSpace.isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (hsub.trans (hball.trans inter_subset_left)))
  have hLS : L ⊆ S.carrier ∩ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hball (hsub hz)
    exact ⟨h.2, e.map_target h.1⟩
  obtain ⟨a, ha, A, -, δ, hδ, hcomp⟩ :=
    exists_uniform_comparison S.isOpen_carrier hH hec hLc hLS
  have hLnhds : L ∈ 𝓝 p := by
    have h : e.source ∩ e ⁻¹' ball (e p) ρ₁ ∈ 𝓝 p :=
      inter_mem (e.open_source.mem_nhds hpe)
        ((e.continuousAt hpe).preimage_mem_nhds (ball_mem_nhds _ hρ₁0))
    refine mem_of_superset h fun x hx ↦ ?_
    exact ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  refine ⟨L, hLnhds, min δ (a * ρ₁ / 2), lt_min hδ (by positivity), max 1 (1 / (a * ρ₁)),
    le_max_left _ _, fun x hx ↦ ?_⟩
  have hxLS := hLS hx
  have hxp : dist (e x) (e p) ≤ ρ₁ := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [e.right_inv (hball (hsub hz)).1]
    exact hz
  have hmaps : ∀ b ∈ ball (0 : ℂ) 1, e x + (ρ₁ : ℂ) * b ∈ closedBall (e p) ρ := fun b hb ↦ by
    rw [mem_closedBall]
    refine (dist_triangle _ (e x) _).trans ?_
    have h1 : dist (e x + (ρ₁ : ℂ) * b) (e x) ≤ ρ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ₁0.le]
      exact mul_le_of_le_one_right hρ₁0.le (mem_ball_zero_iff.1 hb).le
    linarith
  set f : ℂ → X := fun b ↦ e.symm (e x + (ρ₁ : ℂ) * b) with hf
  have hfd : IsDisc S.carrier f := by
    refine ⟨?_, fun b hb ↦ (hball (hmaps b hb)).2⟩
    have h1 : DifferentiableOn ℂ (fun b : ℂ ↦ e x + (ρ₁ : ℂ) * b) (ball 0 1) :=
      (differentiableOn_id.const_mul _).const_add _
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hec).mdifferentiableOn one_ne_zero).comp
      (mdifferentiableOn_iff_differentiableOn.2 h1) fun b hb ↦ (hball (hmaps b hb)).1
  refine ⟨f, hfd, ?_, ?_, fun q hq ↦ ?_⟩
  · intro b hb b' hb' h
    have h1 := congrArg e h
    simp only [hf] at h1
    rw [e.right_inv (hball (hmaps b hb)).1, e.right_inv (hball (hmaps b' hb')).1] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ₁0.ne') (add_left_cancel h1)
  · simp [hf, e.left_inv hxLS.2]
  · have hq' := (hcomp x hx).2 q (hq.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    set d := hypEDist S.carrier x q
    have hdtop : d ≠ ∞ := ne_top_of_lt hq
    have hdr : d.toReal < a * ρ₁ / 2 := by
      have h := (ENNReal.toReal_lt_toReal hdtop ENNReal.ofReal_ne_top).2 hq
      rw [ENNReal.toReal_ofReal (le_min hδ.le (by positivity))] at h
      exact h.trans_le (min_le_right _ _)
    have had : a * ‖e x - e q‖ ≤ d.toReal := by
      have h := ENNReal.toReal_mono hdtop hq'.2
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    set b : ℂ := (e q - e x) / ρ₁ with hb
    have hbn : ‖b‖ = ‖e x - e q‖ / ρ₁ := by
      rw [hb, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le, norm_sub_rev]
    have hb1 : ‖b‖ ≤ 1 / (a * ρ₁) * d.toReal := by
      rw [hbn, one_div, inv_mul_eq_div, div_le_div_iff₀ hρ₁0 (by positivity)]
      have h := mul_le_mul_of_nonneg_right had hρ₁0.le
      linarith
    refine ⟨b, ?_, ?_, hb1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩
    · have h1 : (ρ₁ : ℂ) * b = e q - e x :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ₁0.ne')
      simp only [hf, h1, add_sub_cancel]
      exact e.left_inv hq'.1.2
    · refine hb1.trans ?_
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith

/-- **Uniform discs.** At every point there is an injective holomorphic disc that covers a
hyperbolic disc of fixed radius, with a linear bound for the preimage. -/
theorem FiniteSurface.exists_uniform_discs :
    ∃ r₁ ∈ Ioc (0 : ℝ) 1, ∃ B ≥ (1 : ℝ), ∀ p ∈ S.carrier, ∃ h : ℂ → X, IsDisc S.carrier h ∧
      InjOn h (ball 0 1) ∧ h 0 = p ∧ ∀ q, hypEDist S.carrier p q < ENNReal.ofReal r₁ →
        ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B * (hypEDist S.carrier p q).toReal := by
  choose t ht h using fun i ↦ S.discs_end hH i
  obtain ⟨s, hs1, -, hs⟩ := exists_lt_one_forall_lt (fun i ↦ (ht i).2) zero_lt_one
  have hcore : IsCompact (S.core s) :=
    S.isCompact_core hc hs1
  obtain ⟨r, hr, B, hB, hcomp⟩ : ∃ r > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ x ∈ S.core s, HasDiscAt S.carrier r B x := by
    refine hcore.induction_on (p := fun N ↦ ∃ r > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ x ∈ N, HasDiscAt S.carrier r B x) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 1, le_rfl, by simp⟩
    · rintro N N' hNN ⟨r, hr, B, hB, h⟩
      exact ⟨r, hr, B, hB, fun x hx ↦ h x (hNN hx)⟩
    · rintro N N' ⟨r, hr, B, hB, h⟩ ⟨r', hr', B', -, h'⟩
      refine ⟨min r r', lt_min hr hr', max B B', le_max_of_le_left hB, fun x hx ↦ ?_⟩
      rcases hx with hx | hx
      · exact (h x hx).mono (min_le_left _ _) (le_max_left _ _)
      · exact (h' x hx).mono (min_le_right _ _) (le_max_right _ _)
    · intro p hp
      obtain ⟨N, hN, h⟩ := S.discs_local hH hp.1
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩
  refine ⟨min r (1 / 8), ⟨lt_min hr (by norm_num), (min_le_right _ _).trans (by norm_num)⟩,
    max B 2, le_max_of_le_left hB, fun p hp ↦ ?_⟩
  by_cases hpc : p ∈ S.core s
  · exact (hcomp p hpc).mono (min_le_left _ _) (le_max_left _ _)
  have hpf : p ∈ ⋃ i, S.funnel i s := by
    by_contra h'
    exact hpc ⟨hp, h'⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hpf
  exact (h i p (FiniteSurface.funnel_anti (hs i).le hi)).mono (min_le_right _ _)
    (le_max_right _ _)

end Collar

end FRS
