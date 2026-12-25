/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Balls

/-!
# M05 — Integrability of `δ^{−s}` near the boundary

See `blueprint/M05_Domains.md`, §4.

For a domain with the uniform two-sided ball condition (in particular a bounded `C²` domain) and
`0 ≤ s < 1`,
`∫_{B(x, r) ∩ Ω} δ(y)^{−s} dy ≤ C r^{n−s}` for all `x ∈ E`, `r > 0`.
This is the estimate behind the Schur test with weights `δ^{−a}` used for Theorem 3.4 (M08); the
paper uses instead tubular coordinates and Hardy's inequality (p. 580).

Route: a packing argument (`HasUniformBalls.card_le_of_separated`: a `t`-separated subset of
`∂Ω ∩ B̄(x₀, r)` has `≲ (r/t)^{n−1}` points, because the disjoint balls `B(ξ − (kt/4)ν, t/8)`,
`1 ≤ k ≤ 4r/t`, along the inner normal segments fill `B(x₀, 3r)`), the tube estimate
`|{y ∈ B(x₀, r) ∩ Ω : δ(y) ≤ t}| ≲ t r^{n−1}`, and a dyadic decomposition in the values of `δ`.
Two dyadic corollaries (`lintegral_compl_ball_le_of_ball`, `lintegral_ball_le_of_ball`) give
the tail and kernel integrals used in the Schur test.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

/-- A finite maximal `t`-separated subset of a compact set: its points are pairwise at distance
`≥ t` and the balls of radius `2t` around them cover the set. -/
theorem exists_finset_separated_cover {X : Type*} [MetricSpace X] {S : Set X} (hS : IsCompact S)
    {t : ℝ} (ht : 0 < t) :
    ∃ F : Finset X, ↑F ⊆ S ∧ (F : Set X).Pairwise (fun a b ↦ t ≤ dist a b) ∧
      S ⊆ ⋃ ξ ∈ F, ball ξ (2 * t) := by
  classical
  obtain ⟨T, hTS, hTfin, hTcov⟩ := finite_cover_balls_of_compact hS ht
  set 𝒢 : Finset (Finset X) := hTfin.toFinset.powerset.filter
    (fun G : Finset X ↦ (G : Set X).Pairwise (fun a b ↦ t ≤ dist a b)) with h𝒢def
  have h𝒢 : 𝒢.Nonempty := ⟨∅, by simp [h𝒢def]⟩
  obtain ⟨F, hF𝒢, hFmax⟩ := Finset.exists_max_image 𝒢 Finset.card h𝒢
  simp only [h𝒢def, Finset.mem_filter, Finset.mem_powerset] at hF𝒢
  obtain ⟨hFT, hFsep⟩ := hF𝒢
  have hFT' : ∀ ξ ∈ F, ξ ∈ T := fun ξ hξ ↦ hTfin.mem_toFinset.1 (hFT hξ)
  have hmax : ∀ η ∈ T, ∃ ξ ∈ F, dist η ξ < t := by
    intro η hη
    by_contra hcon
    push Not at hcon
    have hηF : η ∉ F := fun h ↦ by
      have := hcon η h
      simp at this
      linarith
    have hmem : insert η F ∈ 𝒢 := by
      simp only [h𝒢def, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hTfin.mem_toFinset.2 hη
        · exact hFT ha
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hFsep, fun b hb _ ↦ ⟨hcon b hb, ?_⟩⟩
        rw [dist_comm]
        exact hcon b hb
    have := hFmax _ hmem
    rw [Finset.card_insert_of_notMem hηF] at this
    omega
  refine ⟨F, fun ξ hξ ↦ hTS (hFT' ξ hξ), hFsep, fun y hy ↦ ?_⟩
  have := hTcov hy
  simp only [mem_iUnion] at this ⊢
  obtain ⟨η, hη, hyη⟩ := this
  obtain ⟨ξ, hξ, hηξ⟩ := hmax η hη
  refine ⟨ξ, hξ, ?_⟩
  rw [mem_ball] at hyη ⊢
  have := dist_triangle y η ξ
  linarith

/-! ### Dyadic pointwise bounds and geometric sums -/

/-- Dyadic bound for small values: if `0 < d ≤ r` and `κ ≥ 0`, then
`d^{−κ} ≤ ∑ₖ (2^{−(k+1)} r)^{−κ} 1_{d ≤ 2^{−k} r}`. -/
theorem ofReal_rpow_neg_le_tsum_Iic {κ r d : ℝ} (hκ : 0 ≤ κ) (hd : 0 < d) (hdr : d ≤ r) :
    ENNReal.ofReal d ^ (-κ) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-κ)) *
        (Set.Iic ((2 : ℝ)⁻¹ ^ k * r)).indicator (1 : ℝ → ℝ≥0∞) d := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := d / r) (y := (2 : ℝ)⁻¹)
    (div_pos hd (hd.trans_le hdr)) ((div_le_one (hd.trans_le hdr)).2 hdr) (by norm_num)
    (by norm_num)
  have hr : 0 < r := hd.trans_le hdr
  rw [lt_div_iff₀ hr] at hk1
  rw [div_le_iff₀ hr] at hk2
  have hpos : 0 < (2 : ℝ)⁻¹ ^ (k + 1) * r := by positivity
  have hle : ENNReal.ofReal d ^ (-κ) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-κ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hd]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hk1.le (by linarith))
  refine hle.trans ?_
  refine le_trans ?_ (le_tsum _ k)
  rw [Set.indicator_of_mem (by simpa [mul_comm] using hk2), Pi.one_apply, mul_one]

/-- Dyadic bound for large values: if `0 < ρ ≤ d` and `γ ≥ 0`, then
`d^{−γ} ≤ ∑ₖ (2^k ρ)^{−γ} 1_{d < 2^{k+1} ρ}`. -/
theorem ofReal_rpow_neg_le_tsum_Iio {γ ρ d : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hρd : ρ ≤ d) :
    ENNReal.ofReal d ^ (-γ) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-γ)) *
        (Set.Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) d := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := d / ρ) (y := (2 : ℝ))
    ((one_le_div hρ).2 hρd) (by norm_num)
  rw [le_div_iff₀ hρ] at hk1
  rw [div_lt_iff₀ hρ] at hk2
  have hpos : 0 < (2 : ℝ) ^ k * ρ := by positivity
  have hd : 0 < d := hρ.trans_le hρd
  have hle : ENNReal.ofReal d ^ (-γ) ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-γ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hd]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hk1 (by linarith))
  refine hle.trans ?_
  refine le_trans ?_ (le_tsum _ k)
  rw [Set.indicator_of_mem (by simpa [mul_comm] using hk2), Pi.one_apply, mul_one]

/-- The geometric series in `ℝ≥0∞`: `∑ₖ A qᵏ = A/(1 − q)` for `A ≥ 0`, `0 ≤ q < 1`. -/
theorem tsum_ofReal_mul_geometric {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ENNReal.ofReal (A * q ^ k) = ENNReal.ofReal (A / (1 - q)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hA (pow_nonneg hq0 k))
    ((summable_geometric_of_lt_one hq0 hq1).mul_left A), tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- Balls on inner normal segments of different boundary points: if `y` lies in
`B(ξ − hν, ε)` and in `B(ξ' − h'ν', ε)` (normals with interior balls of radius `R`,
`ε ≤ h, h' ≤ R/4`), then `|ξ − ξ'| < 4ε`. -/
theorem HasUniformBalls.dist_lt_of_mem_ball_sub_smul {R : ℝ} (hΩo : IsOpen Ω)
    (hb : HasUniformBalls Ω R) {ξ ξ' ν ν' y : E} {h h' ε : ℝ} (hξ : ξ ∈ frontier Ω)
    (hξ' : ξ' ∈ frontier Ω) (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hin : ball (ξ - R • ν) R ⊆ Ω)
    (hin' : ball (ξ' - R • ν') R ⊆ Ω) (hεh : ε ≤ h) (hεh' : ε ≤ h') (hhR : h ≤ R / 4)
    (hh'R : h' ≤ R / 4) (hy : y ∈ ball (ξ - h • ν) ε) (hy' : y ∈ ball (ξ' - h' • ν') ε) :
    dist ξ ξ' < 4 * ε := by
  have hne : Ω ≠ univ := fun h ↦ by rw [h, frontier_univ] at hξ; exact hξ
  have key : ∀ {ξ ν : E} {h : ℝ}, ξ ∈ frontier Ω → ‖ν‖ = 1 → ball (ξ - R • ν) R ⊆ Ω →
      ε ≤ h → h ≤ R / 4 → y ∈ ball (ξ - h • ν) ε →
      y ∈ Ω ∧ ∀ a ∈ frontier Ω, dist y a = bdist Ω y → dist a ξ < 2 * ε := by
    intro ξ ν h hξ hν hin hεh hhR hy
    have hε : 0 < ε := lt_of_le_of_lt dist_nonneg (mem_ball.1 hy)
    have hR : 0 < R := by linarith
    have hδw := bdist_sub_smul hΩo hξ hν hin (by linarith) (by linarith : h ≤ R)
    have hdw : dist (ξ - h • ν) ξ = bdist Ω (ξ - h • ν) := by
      rw [hδw, dist_eq_norm, show ξ - h • ν - ξ = -(h • ν) by abel, norm_neg, norm_smul, hν,
        Real.norm_of_nonneg (by linarith), mul_one]
    have hyw : dist y (ξ - h • ν) < ε := mem_ball.1 hy
    have hyΩ : y ∈ Ω := by
      have := ball_subset_of_le_one (Ω := Ω) (le_refl 1) (ξ - h • ν)
      rw [one_mul, hδw] at this
      exact this (ball_subset_ball hεh hy)
    refine ⟨hyΩ, fun a ha hya ↦ ?_⟩
    have hδy : bdist Ω y ≤ R / 2 := by
      have := bdist_le_bdist_add_dist Ω (ξ - h • ν) y
      rw [dist_comm] at this
      linarith
    have := hb.dist_le_two_mul hΩo hR ha hξ hya hdw hδy (by rw [hδw]; linarith)
    linarith
  obtain ⟨hyΩ, h1⟩ := key hξ hν hin hεh hhR hy
  obtain ⟨-, h2⟩ := key hξ' hν' hin' hεh' hh'R hy'
  obtain ⟨a, ha, hya⟩ := exists_mem_frontier_dist_eq_bdist hne hyΩ
  have := dist_triangle ξ a ξ'
  rw [dist_comm ξ a] at this
  linarith [h1 a ha hya, h2 a ha hya]

/-- Numerical core of the packing estimate. -/
private theorem card_aux (c K u t : ℝ) (m : ℕ) (ht : 0 < t) (hu : 1 ≤ u) (hK : 3 * u ≤ K)
    (hc : 0 ≤ c) (h : c * K * (t / 8) ^ (m + 1) ≤ (3 * (u * t)) ^ (m + 1)) :
    c ≤ 24 ^ (m + 1) * u ^ m := by
  have hu0 : 0 < u := by linarith
  have e1 : (3 * (u * t)) ^ (m + 1) = 3 ^ (m + 1) * u ^ (m + 1) * t ^ (m + 1) := by ring
  have e2 : (t / 8) ^ (m + 1) = t ^ (m + 1) / 8 ^ (m + 1) := div_pow _ _ _
  have e3 : (24 : ℝ) ^ (m + 1) = 3 ^ (m + 1) * 8 ^ (m + 1) := by
    rw [← mul_pow]; norm_num
  rw [e1, e2] at h
  have htp : 0 < t ^ (m + 1) := by positivity
  have h8 : 0 < (8 : ℝ) ^ (m + 1) := by positivity
  have h2 : c * K ≤ 24 ^ (m + 1) * u ^ (m + 1) := by
    rw [e3]
    have : c * K * t ^ (m + 1) ≤ 3 ^ (m + 1) * 8 ^ (m + 1) * u ^ (m + 1) * t ^ (m + 1) := by
      have := mul_le_mul_of_nonneg_left h h8.le
      calc c * K * t ^ (m + 1) = 8 ^ (m + 1) * (c * K * (t ^ (m + 1) / 8 ^ (m + 1))) := by
            field_simp
        _ ≤ _ := this
        _ = _ := by ring
    exact le_of_mul_le_mul_right this htp
  have h3 : c * (3 * u) ≤ 24 ^ (m + 1) * u ^ (m + 1) := (mul_le_mul_of_nonneg_left hK hc).trans h2
  have h4 : 3 * c * u ≤ 24 ^ (m + 1) * u ^ m * u := by
    calc 3 * c * u = c * (3 * u) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 hu0
  have : 0 ≤ (24 : ℝ) ^ (m + 1) * u ^ m := by positivity
  linarith

/-- **Packing.** Under the uniform ball condition with radius `R`, if `0 < t ≤ r ≤ R/4`, a
`t`-separated finite subset of `∂Ω ∩ B̄(x₀, r)` has at most `24ⁿ (r/t)^{n−1}` points. -/
theorem HasUniformBalls.card_le_of_separated [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω)
    (hb : HasUniformBalls Ω R) {x₀ : E} {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R / 4)
    {F : Finset E} (hF : ↑F ⊆ frontier Ω ∩ closedBall x₀ r)
    (hsep : (F : Set E).Pairwise fun a b ↦ t ≤ dist a b) :
    (F.card : ℝ) ≤ 24 ^ finrank ℝ E * (r / t) ^ (finrank ℝ E - 1) := by
  classical
  have hr0 : 0 < r := ht.trans_le htr
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by
    have : 0 < finrank ℝ E := Module.finrank_pos
    omega⟩
  have hb' := hb
  choose! ν hν using hb'
  set K := ⌊4 * r / t⌋₊ with hK
  set hh : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * t / 4 with hhdef
  have hKle : (K : ℝ) ≤ 4 * r / t := Nat.floor_le (by positivity)
  have hKge : 3 * (r / t) ≤ K := by
    have h0 := Nat.lt_floor_add_one (4 * r / t)
    have h1 : 1 ≤ r / t := (one_le_div ht).2 htr
    have h2 : 4 * r / t = 4 * (r / t) := by ring
    rw [← hK] at h0
    linarith
  have hhk : ∀ k ∈ Finset.range K, t / 8 ≤ hh k ∧ hh k ≤ r := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hk
    refine ⟨?_, ?_⟩
    · simp only [hhdef]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · calc hh k ≤ (4 * r / t) * t / 4 := by
            simp only [hhdef]
            gcongr
            exact hk'.trans hKle
        _ = r := by field_simp
  have hdist_c : ∀ ξ ∈ F, ∀ k : ℕ, dist (ξ - hh k • ν ξ) ξ = hh k := by
    intro ξ hξ k
    have hk : 0 ≤ hh k := by simp only [hhdef]; positivity
    rw [dist_eq_norm, show ξ - hh k • ν ξ - ξ = -(hh k • ν ξ) by abel, norm_neg, norm_smul,
      (hν ξ (hF hξ).1).1, Real.norm_of_nonneg hk, mul_one]
  have hsub : ∀ p ∈ F ×ˢ Finset.range K,
      ball (p.1 - hh p.2 • ν p.1) (t / 8) ⊆ ball x₀ (3 * r) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    refine ball_subset_ball' ?_
    have h1 := hdist_c p.1 hp1 p.2
    have h2 := hhk p.2 hp2
    have h3 := mem_closedBall.1 (hF hp1).2
    have h4 := dist_triangle (p.1 - hh p.2 • ν p.1) p.1 x₀
    linarith
  have hdisj : ((F ×ˢ Finset.range K : Finset (E × ℕ)) : Set (E × ℕ)).PairwiseDisjoint
      fun p ↦ ball (p.1 - hh p.2 • ν p.1) (t / 8) := by
    intro p hp q hq hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    change Disjoint _ _
    by_cases hξ : p.1 = q.1
    · have hk : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hξ h)
      apply ball_disjoint_ball
      have e : p.1 - hh p.2 • ν p.1 - (q.1 - hh q.2 • ν q.1) = (hh q.2 - hh p.2) • ν p.1 := by
        rw [← hξ]; module
      rw [dist_eq_norm, e, norm_smul, (hν p.1 (hF hp.1).1).1, mul_one, Real.norm_eq_abs]
      simp only [hhdef]
      rcases lt_or_gt_of_ne hk with h | h
      · have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast h
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
      · have : (q.2 : ℝ) + 1 ≤ p.2 := by exact_mod_cast h
        rw [abs_of_nonpos (by nlinarith)]
        nlinarith
    · rw [Set.disjoint_left]
      intro y hy hy'
      have h1 := hhk p.2 (Finset.mem_range.2 hp.2)
      have h2 := hhk q.2 (Finset.mem_range.2 hq.2)
      have hpf := hν p.1 (hF hp.1).1
      have hqf := hν q.1 (hF hq.1).1
      have hlt := hb.dist_lt_of_mem_ball_sub_smul hΩo (hF hp.1).1 (hF hq.1).1 hpf.1 hqf.1
        hpf.2.1 hqf.2.1 h1.1 h2.1 (h1.2.trans hrR) (h2.2.trans hrR) hy hy'
      have := hsep (Finset.mem_coe.2 hp.1) (Finset.mem_coe.2 hq.1) hξ
      linarith
  have hcard := card_mul_pow_le_of_pairwiseDisjoint (E := E) (I := F ×ˢ Finset.range K)
    (c := fun p : E × ℕ ↦ p.1 - hh p.2 • ν p.1) (r := fun _ ↦ t / 8) (y := x₀) (ρ := t / 8)
    (P := 3 * r) (by positivity) (by positivity) (fun _ _ ↦ le_rfl) hdisj hsub
  rw [Finset.card_product, Finset.card_range, hm] at hcard
  push_cast at hcard
  have h3r : 3 * r = 3 * ((r / t) * t) := by field_simp
  rw [h3r] at hcard
  have h1 : 1 ≤ r / t := (one_le_div ht).2 htr
  rw [hm, Nat.add_sub_cancel]
  exact card_aux _ _ _ t m ht h1 hKge (Nat.cast_nonneg _) hcard

variable [MeasurableSpace E] [BorelSpace E]

/-- Numerical core of the tube estimate. -/
private theorem tube_aux (c V t r : ℝ) (m : ℕ) (ht : 0 < t) (hr : 0 ≤ r) (hV : 0 ≤ V)
    (h : c ≤ 24 ^ (m + 1) * (2 * r / t) ^ m) :
    c * ((3 * t) ^ (m + 1) * V) ≤ 144 ^ (m + 1) * V * t * r ^ m := by
  have e : (2 * r / t) ^ m * t ^ (m + 1) = 2 ^ m * r ^ m * t := by
    rw [div_pow, mul_pow, pow_succ]; field_simp
  have h1 : c * ((3 * t) ^ (m + 1) * V) ≤
      24 ^ (m + 1) * (2 * r / t) ^ m * ((3 * t) ^ (m + 1) * V) := by
    gcongr
  have h2 : (24 : ℝ) ^ (m + 1) * (2 * r / t) ^ m * ((3 * t) ^ (m + 1) * V) =
      24 ^ (m + 1) * 3 ^ (m + 1) * (2 ^ m * r ^ m * t) * V := by
    rw [← e]; ring
  have h3 : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (144 : ℝ) ^ (m + 1) = 24 ^ (m + 1) * 3 ^ (m + 1) * 2 ^ (m + 1) := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [h2] at h1
  refine h1.trans ?_
  rw [h4]
  have : 0 ≤ (24 : ℝ) ^ (m + 1) * 3 ^ (m + 1) * (r ^ m * t * V) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 this]


/-- **Tube estimate.** `|{y ∈ B(x₀, r) ∩ Ω : δ(y) ≤ t}| ≤ C t r^{n−1}` for `0 < t ≤ r ≤ R/8`. -/
theorem HasUniformBalls.volume_tube_le [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    (hb : HasUniformBalls Ω R) :
    ∃ C : ℝ, ∀ (x₀ : E) (r t : ℝ), 0 < t → t ≤ r → r ≤ R / 8 →
      volume (ball x₀ r ∩ {y | y ∈ Ω ∧ bdist Ω y ≤ t}) ≤
        ENNReal.ofReal (C * t * r ^ (finrank ℝ E - 1)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by
    have : 0 < finrank ℝ E := Module.finrank_pos
    omega⟩
  have hVt : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨144 ^ finrank ℝ E * (volume (ball (0 : E) 1)).toReal, fun x₀ r t ht htr hrR ↦ ?_⟩
  have hr0 : 0 < r := ht.trans_le htr
  have hS : IsCompact (frontier Ω ∩ closedBall x₀ (2 * r)) :=
    (isCompact_closedBall x₀ (2 * r)).inter_left isClosed_frontier
  obtain ⟨F, hFS, hFsep, hFcov⟩ := exists_finset_separated_cover hS ht
  have hincl : ball x₀ r ∩ {y | y ∈ Ω ∧ bdist Ω y ≤ t} ⊆ ⋃ ξ ∈ F, ball ξ (3 * t) := by
    rintro y ⟨hy1, hyΩ, hyt⟩
    obtain ⟨a, ha, hya⟩ := exists_mem_frontier_dist_eq_bdist hne hyΩ
    have hax : a ∈ frontier Ω ∩ closedBall x₀ (2 * r) := by
      refine ⟨ha, ?_⟩
      rw [mem_closedBall]
      have := dist_triangle a y x₀
      rw [dist_comm a y] at this
      linarith [mem_ball.1 hy1]
    have := hFcov hax
    simp only [mem_iUnion] at this ⊢
    obtain ⟨ξ, hξ, haξ⟩ := this
    refine ⟨ξ, hξ, ?_⟩
    rw [mem_ball] at haξ ⊢
    have := dist_triangle y a ξ
    linarith
  have hcard := hb.card_le_of_separated hΩo (x₀ := x₀) (r := 2 * r) (t := t) ht (by linarith)
    (by linarith) hFS hFsep
  rw [hm, Nat.add_sub_cancel] at hcard
  have hvol : volume (ball x₀ r ∩ {y | y ∈ Ω ∧ bdist Ω y ≤ t}) ≤
      F.card * (ENNReal.ofReal ((3 * t) ^ (m + 1)) * volume (ball (0 : E) 1)) := by
    calc _ ≤ volume (⋃ ξ ∈ F, ball ξ (3 * t)) := measure_mono hincl
      _ ≤ ∑ ξ ∈ F, volume (ball ξ (3 * t)) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ F, ENNReal.ofReal ((3 * t) ^ (m + 1)) * volume (ball (0 : E) 1) := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [Measure.addHaar_ball_of_pos volume ξ (by positivity), hm]
      _ = _ := by simp
  refine hvol.trans ?_
  set Vr := (volume (ball (0 : E) 1)).toReal with hVr
  rw [← ENNReal.ofReal_toReal hVt, ← hVr, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hm, Nat.add_sub_cancel]
  exact tube_aux _ Vr _ _ _ ht hr0.le (ENNReal.toReal_nonneg) hcard

/-- `((2⁻¹)^j)^(-s) = (2^s)^j`. -/
private theorem inv_two_pow_rpow_neg (s : ℝ) (j : ℕ) :
    ((2 : ℝ)⁻¹ ^ j) ^ (-s) = ((2 : ℝ) ^ s) ^ j := by
  rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- The arithmetic of one dyadic shell. -/
private theorem dyadic_identity (s r C : ℝ) (hr : 0 < r) (m k : ℕ) :
    ((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s) * (C * (2 : ℝ)⁻¹ ^ k * r * r ^ m) =
      2 ^ s * C * r ^ (((m + 1 : ℕ) : ℝ) - s) * ((2 : ℝ)⁻¹ * 2 ^ s) ^ k := by
  rw [Real.mul_rpow (by positivity) hr.le, inv_two_pow_rpow_neg, sub_eq_add_neg,
    Real.rpow_add hr, Real.rpow_natCast, mul_pow, pow_succ, pow_succ]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise dyadic bound behind `lintegral_bdist_rpow_neg_le_of_le`: for `y ∈ Ω`, `r > 0`,
`δ(y)^{−s} ≤ r^{−s} + ∑_k (2^{−k−1} r)^{−s} 1_{δ ≤ 2^{−k} r}(y)`. -/
private theorem ofReal_bdist_rpow_neg_le_tsum (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {s r : ℝ}
    (hs0 : 0 ≤ s) (hr : 0 < r) {y : E} (hy : y ∈ Ω) :
    ENNReal.ofReal (bdist Ω y) ^ (-s) ≤ ENNReal.ofReal (r ^ (-s)) +
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s)) *
        {z | bdist Ω z ≤ (2 : ℝ)⁻¹ ^ k * r}.indicator (1 : E → ℝ≥0∞) y := by
  have hδ := bdist_pos hΩo hne hy
  rcases lt_or_ge r (bdist Ω y) with h | h
  · refine le_add_right ?_
    rw [ENNReal.ofReal_rpow_of_pos hδ]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr h.le (by linarith))
  · refine le_add_left ?_
    refine (ofReal_rpow_neg_le_tsum_Iic hs0 hδ h).trans (le_of_eq ?_)
    exact tsum_congr fun k ↦ by
      simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_ofPred_eq, Pi.one_apply]

/-- One dyadic shell in `lintegral_bdist_rpow_neg_le_of_le`: the tube estimate `hC₀` gives
`∫_{B(x₀, r) ∩ Ω} (2^{−k−1} r)^{−s} 1_{δ ≤ 2^{−k} r} ≤ 2^s C₀⁺ r^{n−s} q^k` with `q = 2^{s−1}`. -/
private theorem lintegral_dyadic_shell_le [Nontrivial E] {R C₀ : ℝ}
    (hC₀ : ∀ (x₀ : E) (r t : ℝ), 0 < t → t ≤ r → r ≤ R / 8 →
      volume (ball x₀ r ∩ {y | y ∈ Ω ∧ bdist Ω y ≤ t}) ≤
        ENNReal.ofReal (C₀ * t * r ^ (finrank ℝ E - 1)))
    (s : ℝ) {x₀ : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 8) (k : ℕ) :
    ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s)) *
        {z | bdist Ω z ≤ (2 : ℝ)⁻¹ ^ k * r}.indicator (1 : E → ℝ≥0∞) y ≤
      ENNReal.ofReal (2 ^ s * max C₀ 0 * r ^ ((finrank ℝ E : ℝ) - s) *
        ((2 : ℝ)⁻¹ * (2 : ℝ) ^ s) ^ k) := by
  set C₀' := max C₀ 0
  have hmeas : ∀ c : ℝ, MeasurableSet {z | bdist Ω z ≤ c} := fun c ↦
    measurableSet_le (measurable_bdist Ω) measurable_const
  have hc : 0 < (2 : ℝ)⁻¹ ^ k * r := by positivity
  have hck : (2 : ℝ)⁻¹ ^ k * r ≤ r := by
    have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  rw [lintegral_const_mul _ (measurable_one.indicator (hmeas _)),
    lintegral_indicator_one (hmeas _), Measure.restrict_apply (hmeas _)]
  have hv : volume ({z | bdist Ω z ≤ (2 : ℝ)⁻¹ ^ k * r} ∩ (ball x₀ r ∩ Ω)) ≤
      ENNReal.ofReal (C₀' * (2 : ℝ)⁻¹ ^ k * r * r ^ (finrank ℝ E - 1)) := by
    refine (measure_mono ?_).trans ((hC₀ x₀ r _ hc hck hrR).trans ?_)
    · rintro y ⟨h1, h2, h3⟩
      exact ⟨h2, h3, h1⟩
    · refine ENNReal.ofReal_le_ofReal ?_
      have e : C₀' * (2 : ℝ)⁻¹ ^ k * r * r ^ (finrank ℝ E - 1) =
          C₀' * ((2 : ℝ)⁻¹ ^ k * r) * r ^ (finrank ℝ E - 1) := by ring
      rw [e]
      have : C₀ ≤ C₀' := le_max_left _ _
      gcongr
  calc ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s)) *
        volume ({z | bdist Ω z ≤ (2 : ℝ)⁻¹ ^ k * r} ∩ (ball x₀ r ∩ Ω))
      ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s)) *
        ENNReal.ofReal (C₀' * (2 : ℝ)⁻¹ ^ k * r * r ^ (finrank ℝ E - 1)) := by gcongr
    _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s) *
        (C₀' * (2 : ℝ)⁻¹ ^ k * r * r ^ (finrank ℝ E - 1))) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by
      congr 1
      have := dyadic_identity s r C₀' hr (finrank ℝ E - 1) k
      rw [this]
      have h1 : finrank ℝ E - 1 + 1 = finrank ℝ E := by
        have : 0 < finrank ℝ E := Module.finrank_pos
        omega
      rw [h1]

/-- Boundary integrability on small balls (`r ≤ R/8`), from the tube estimate by a dyadic
decomposition in the values of `δ`. -/
theorem HasUniformBalls.lintegral_bdist_rpow_neg_le_of_le [Nontrivial E] {R : ℝ}
    (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hb : HasUniformBalls Ω R) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r → r ≤ R / 8 →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hb.volume_tube_le hΩo hne
  have hVt : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  set Vr := (volume (ball (0 : E) 1)).toReal with hVr
  set C₀' := max C₀ 0
  set q : ℝ := (2 : ℝ)⁻¹ * (2 : ℝ) ^ s with hq
  have h2s : (2 : ℝ) ^ s < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hs1
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; linarith
  refine ⟨Vr + 2 ^ s * C₀' / (1 - q), fun x₀ r hr hrR ↦ ?_⟩
  have hA : MeasurableSet (ball x₀ r ∩ Ω) := measurableSet_ball.inter hΩo.measurableSet
  have hmeas : ∀ c : ℝ, MeasurableSet {z | bdist Ω z ≤ c} := fun c ↦
    measurableSet_le (measurable_bdist Ω) measurable_const
  have hfirst : ENNReal.ofReal (r ^ (-s)) * volume (ball x₀ r ∩ Ω) ≤
      ENNReal.ofReal (Vr * r ^ ((finrank ℝ E : ℝ) - s)) := by
    calc ENNReal.ofReal (r ^ (-s)) * volume (ball x₀ r ∩ Ω)
        ≤ ENNReal.ofReal (r ^ (-s)) *
          (ENNReal.ofReal (r ^ finrank ℝ E) * ENNReal.ofReal Vr) := by
          rw [hVr, ENNReal.ofReal_toReal hVt, ← Measure.addHaar_ball_of_pos volume x₀ hr]
          gcongr
          exact inter_subset_left
      _ = ENNReal.ofReal (r ^ (-s) * (r ^ finrank ℝ E * Vr)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1
          rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_natCast]
          ring
  calc ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s)
      ≤ ∫⁻ y in ball x₀ r ∩ Ω, (ENNReal.ofReal (r ^ (-s)) +
        ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s)) *
          {z | bdist Ω z ≤ (2 : ℝ)⁻¹ ^ k * r}.indicator (1 : E → ℝ≥0∞) y) :=
        setLIntegral_mono' hA fun y hy ↦ ofReal_bdist_rpow_neg_le_tsum hΩo hne hs0 hr hy.2
    _ = ENNReal.ofReal (r ^ (-s)) * volume (ball x₀ r ∩ Ω) + ∑' k : ℕ, ∫⁻ y in ball x₀ r ∩ Ω,
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-s)) *
            {z | bdist Ω z ≤ (2 : ℝ)⁻¹ ^ k * r}.indicator (1 : E → ℝ≥0∞) y := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_tsum fun k ↦ ((measurable_one.indicator (hmeas _)).const_mul _).aemeasurable]
    _ ≤ ENNReal.ofReal (Vr * r ^ ((finrank ℝ E : ℝ) - s)) +
          ∑' k : ℕ, ENNReal.ofReal (2 ^ s * C₀' * r ^ ((finrank ℝ E : ℝ) - s) * q ^ k) :=
        add_le_add hfirst (tsum_le_tsum (lintegral_dyadic_shell_le hC₀ s hr hrR))
    _ = ENNReal.ofReal (Vr * r ^ ((finrank ℝ E : ℝ) - s)) +
          ENNReal.ofReal (2 ^ s * C₀' * r ^ ((finrank ℝ E : ℝ) - s) / (1 - q)) := by
        rw [tsum_ofReal_mul_geometric (by positivity) hq0.le hq1]
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity)
          (by have : 0 < 1 - q := by linarith
              positivity)]
        congr 1
        ring

/-- **Boundary integrability** under the uniform ball condition: for `0 ≤ s < 1`,
`∫_{B(x₀, r) ∩ Ω} δ^{−s} ≤ C r^{n−s}` for all `x₀ ∈ E`, `r > 0`. -/
theorem HasUniformBalls.lintegral_bdist_rpow_neg_le [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hR : 0 < R) (hb : HasUniformBalls Ω R) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  classical
  have hne : Ω ≠ univ := fun h ↦ by
    rw [h] at hΩb
    exact NormedSpace.unbounded_univ ℝ E hΩb
  obtain ⟨C₁, hC₁⟩ := hb.lintegral_bdist_rpow_neg_le_of_le hΩo hne hs0 hs1
  set C₁' := max C₁ 0
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  have hr₁ : 0 < R / 8 := by linarith
  obtain ⟨T, -, hTfin, hTcov⟩ := finite_cover_balls_of_compact hΩb.isCompact_closure hr₁
  have : Fintype T := hTfin.fintype
  have hn : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hexp : 0 ≤ (finrank ℝ E : ℝ) - s := by linarith
  have hint : ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
      (Fintype.card T : ℝ≥0∞) * ENNReal.ofReal (C₁' * (R / 8) ^ ((finrank ℝ E : ℝ) - s)) := by
    calc ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω y) ^ (-s)
        ≤ ∫⁻ y in ⋃ c : T, ball (c : E) (R / 8) ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) := by
          refine lintegral_mono_set fun y hy ↦ ?_
          have := hTcov (subset_closure hy)
          simp only [mem_iUnion] at this ⊢
          obtain ⟨c, hc, hyc⟩ := this
          exact ⟨⟨c, hc⟩, hyc, hy⟩
      _ ≤ ∑' c : T, ∫⁻ y in ball (c : E) (R / 8) ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) :=
          lintegral_iUnion_le _ _
      _ = ∑ c : T, ∫⁻ y in ball (c : E) (R / 8) ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) :=
          tsum_fintype _
      _ ≤ ∑ _ : T, ENNReal.ofReal (C₁' * (R / 8) ^ ((finrank ℝ E : ℝ) - s)) := by
          refine Finset.sum_le_sum fun c _ ↦ (hC₁ c (R / 8) hr₁ le_rfl).trans ?_
          exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
      _ = _ := by simp
  refine ⟨C₁' * max 1 (Fintype.card T : ℝ), fun x₀ r hr ↦ ?_⟩
  rcases le_or_gt r (R / 8) with h | h
  · refine (hC₁ x₀ r hr h).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ r ^ ((finrank ℝ E : ℝ) - s) := by positivity
    have h1 : 1 ≤ max 1 (Fintype.card T : ℝ) := le_max_left _ _
    have h2 : C₁ ≤ C₁' := le_max_left _ _
    nlinarith [mul_nonneg hC₁'0 this]
  · calc ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s)
        ≤ ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) :=
          lintegral_mono_set inter_subset_right
      _ ≤ _ := hint
      _ = ENNReal.ofReal ((Fintype.card T : ℝ) * (C₁' * (R / 8) ^ ((finrank ℝ E : ℝ) - s))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (R / 8) ^ ((finrank ℝ E : ℝ) - s) ≤ r ^ ((finrank ℝ E : ℝ) - s) :=
            Real.rpow_le_rpow hr₁.le h.le hexp
          have h2 : (Fintype.card T : ℝ) ≤ max 1 (Fintype.card T : ℝ) := le_max_right _ _
          calc (Fintype.card T : ℝ) * (C₁' * (R / 8) ^ ((finrank ℝ E : ℝ) - s))
              = C₁' * (Fintype.card T : ℝ) * (R / 8) ^ ((finrank ℝ E : ℝ) - s) := by ring
            _ ≤ C₁' * max 1 (Fintype.card T : ℝ) * r ^ ((finrank ℝ E : ℝ) - s) := by
                gcongr

/-- **Boundary integrability for `C²` domains**: for `0 ≤ s < 1` there is `C` with
`∫_{B(x₀, r) ∩ Ω} δ(y)^{−s} dy ≤ C r^{n−s}` for all `x₀ ∈ E`, `r > 0`. -/
theorem IsC2Domain.lintegral_bdist_rpow_neg_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  obtain ⟨R, hR, hb⟩ := hΩ.exists_hasUniformBalls
  exact hb.lintegral_bdist_rpow_neg_le hΩ.isOpen hΩ.isBounded hR hs0 hs1

/-! ### Dyadic consequences (tail and kernel integrals for the Schur test) -/

/-- `(2^k)^z = (2^z)^k`. -/
private theorem two_pow_rpow (k : ℕ) (z : ℝ) : ((2 : ℝ) ^ k) ^ z = ((2 : ℝ) ^ z) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- The arithmetic of one dyadic shell in the tail integral. -/
private theorem tail_identity (a β ρ C : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    ((2 : ℝ) ^ k * ρ) ^ (-(a + β)) * (C * ((2 : ℝ) ^ (k + 1) * ρ) ^ a) =
      C * 2 ^ a * ρ ^ (-β) * ((2 : ℝ) ^ (-β)) ^ k := by
  have h1 : (2 : ℝ) ^ (-(a + β)) * 2 ^ a = 2 ^ (-β) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h2 : ρ ^ (-(a + β)) * ρ ^ a = ρ ^ (-β) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  rw [Real.mul_rpow (by positivity) hρ.le, Real.mul_rpow (by positivity) hρ.le, two_pow_rpow,
    two_pow_rpow, pow_succ]
  calc _ = (C * 2 ^ a) * (ρ ^ (-(a + β)) * ρ ^ a) *
        (((2 : ℝ) ^ (-(a + β))) ^ k * ((2 : ℝ) ^ a) ^ k) := by ring
    _ = _ := by rw [← mul_pow, h1, h2]

/-- **Tail integral.** If `∫_{B(x, r) ∩ A} w ≤ C r^a` for all balls, `β > 0` and `a + β > 0`, then
`∫_{A ∖ B(x, ρ)} |x − y|^{−(a+β)} w(y) dy ≤ C' ρ^{−β}`. -/
theorem lintegral_compl_ball_le_of_ball {A : Set E} {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict A)) {C a β : ℝ} (hβ : 0 < β) (haβ : 0 < a + β)
    (hball : ∀ (x : E) (r : ℝ), 0 < r → ∫⁻ y in ball x r ∩ A, w y ≤ ENNReal.ofReal (C * r ^ a)) :
    ∃ C' : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in A \ ball x ρ, edist x y ^ (-(a + β)) * w y ≤ ENNReal.ofReal (C' * ρ ^ (-β)) := by
  classical
  set Cp := max C 0
  set q : ℝ := (2 : ℝ) ^ (-β)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨Cp * 2 ^ a / (1 - q), fun x ρ hρ ↦ ?_⟩
  have hpt : ∀ y, (ball x ρ)ᶜ.indicator (fun y ↦ edist x y ^ (-(a + β)) * w y) y ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
        (ball x ((2 : ℝ) ^ (k + 1) * ρ)).indicator w y := by
    intro y
    by_cases hy : y ∈ ball x ρ
    · rw [Set.indicator_of_notMem (by simpa using hy)]
      exact zero_le
    · rw [Set.indicator_of_mem (by simpa using hy)]
      have hd : ρ ≤ dist x y := by
        rw [mem_ball, dist_comm, not_lt] at hy
        exact hy
      have h1 := ofReal_rpow_neg_le_tsum_Iio (γ := a + β) (by linarith) hρ hd
      rw [edist_dist]
      calc ENNReal.ofReal (dist x y) ^ (-(a + β)) * w y
          ≤ (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
            (Set.Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y)) * w y := by
            gcongr
        _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
            (ball x ((2 : ℝ) ^ (k + 1) * ρ)).indicator w y := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun k ↦ ?_
            rw [mul_assoc]
            congr 1
            by_cases h : y ∈ ball x ((2 : ℝ) ^ (k + 1) * ρ)
            · have h' : dist x y ∈ Set.Iio ((2 : ℝ) ^ (k + 1) * ρ) := by
                rw [mem_ball, dist_comm] at h
                exact h
              rw [Set.indicator_of_mem h, Set.indicator_of_mem h', Pi.one_apply, one_mul]
            · have h' : dist x y ∉ Set.Iio ((2 : ℝ) ^ (k + 1) * ρ) := by
                rw [mem_ball, dist_comm] at h
                exact h
              rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', zero_mul]
  have hmeasind : ∀ c : ℝ, AEMeasurable ((ball x c).indicator w) (volume.restrict A) :=
    fun c ↦ hw.indicator measurableSet_ball
  have e1 : ∫⁻ y in A \ ball x ρ, edist x y ^ (-(a + β)) * w y =
      ∫⁻ y in A, (ball x ρ)ᶜ.indicator (fun y ↦ edist x y ^ (-(a + β)) * w y) y := by
    rw [lintegral_indicator measurableSet_ball.compl,
      Measure.restrict_restrict measurableSet_ball.compl, Set.sdiff_eq, Set.inter_comm]
  have e2 : ∀ c : ℝ, ∫⁻ y in A, (ball x c).indicator w y = ∫⁻ y in ball x c ∩ A, w y := fun c ↦ by
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
      ∫⁻ y in ball x ((2 : ℝ) ^ (k + 1) * ρ) ∩ A, w y ≤
      ENNReal.ofReal (Cp * 2 ^ a * ρ ^ (-β) * q ^ k) := by
    intro k
    have hc : 0 < (2 : ℝ) ^ (k + 1) * ρ := by positivity
    calc ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
          ∫⁻ y in ball x ((2 : ℝ) ^ (k + 1) * ρ) ∩ A, w y
        ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
          ENNReal.ofReal (Cp * ((2 : ℝ) ^ (k + 1) * ρ) ^ a) := by
          gcongr
          refine (hball x _ hc).trans (ENNReal.ofReal_le_ofReal ?_)
          have : 0 ≤ ((2 : ℝ) ^ (k + 1) * ρ) ^ a := by positivity
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β)) *
          (Cp * ((2 : ℝ) ^ (k + 1) * ρ) ^ a)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = _ := by rw [tail_identity a β ρ Cp hρ k]
  calc ∫⁻ y in A \ ball x ρ, edist x y ^ (-(a + β)) * w y
      = ∫⁻ y in A, (ball x ρ)ᶜ.indicator (fun y ↦ edist x y ^ (-(a + β)) * w y) y := e1
    _ ≤ ∫⁻ y in A, ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
          (ball x ((2 : ℝ) ^ (k + 1) * ρ)).indicator w y := lintegral_mono hpt
    _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-(a + β))) *
          ∫⁻ y in ball x ((2 : ℝ) ^ (k + 1) * ρ) ∩ A, w y := by
        rw [lintegral_tsum fun k ↦ (hmeasind _).const_mul _]
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul'' _ (hmeasind _), e2]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Cp * 2 ^ a * ρ ^ (-β) * q ^ k) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (Cp * 2 ^ a * ρ ^ (-β) / (1 - q)) :=
        tsum_ofReal_mul_geometric (by positivity) hq0.le hq1
    _ = _ := by congr 1; ring

/-- The arithmetic of one dyadic shell in the kernel integral. -/
private theorem kernel_identity (a κ ρ C : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    ((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ) * (C * (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ^ a) =
      C * 2 ^ (a + κ) * ρ ^ (a - κ) * ((2 : ℝ) ^ (κ - a)) ^ k := by
  have h1 : (2 : ℝ) ^ κ * 2 ^ a = 2 ^ (a + κ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h2 : (2 : ℝ) ^ κ * 2 ^ (-a) = 2 ^ (κ - a) := by
    rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
  have h3 : ρ ^ (-κ) * ρ ^ a = ρ ^ (a - κ) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  have h4 : ((2 : ℝ)⁻¹ ^ k) ^ a = ((2 : ℝ) ^ (-a)) ^ k := by
    have := inv_two_pow_rpow_neg (-a) k
    rwa [neg_neg] at this
  rw [Real.mul_rpow (by positivity) hρ.le, inv_two_pow_rpow_neg,
    Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hρ.le, h4, pow_succ]
  calc _ = (C * (2 ^ κ * 2 ^ a)) * (ρ ^ (-κ) * ρ ^ a) *
        (((2 : ℝ) ^ κ) ^ k * ((2 : ℝ) ^ (-a)) ^ k) := by ring
    _ = _ := by rw [← mul_pow, h2, h1, h3]

/-- **Kernel integral on a ball.** If `∫_{B(x, r) ∩ A} w ≤ C r^a` for all balls and `0 ≤ κ < a`,
then `∫_{B(x, ρ) ∩ A} |x − y|^{−κ} w(y) dy ≤ C' ρ^{a−κ}`. -/
theorem lintegral_ball_le_of_ball [Nontrivial E] {A : Set E} {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict A)) {C a κ : ℝ} (hκ : 0 ≤ κ) (hκa : κ < a)
    (hball : ∀ (x : E) (r : ℝ), 0 < r → ∫⁻ y in ball x r ∩ A, w y ≤ ENNReal.ofReal (C * r ^ a)) :
    ∃ C' : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in ball x ρ ∩ A, edist x y ^ (-κ) * w y ≤ ENNReal.ofReal (C' * ρ ^ (a - κ)) := by
  classical
  set Cp := max C 0
  set q : ℝ := (2 : ℝ) ^ (κ - a)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨Cp * 2 ^ (a + κ) / (1 - q), fun x ρ hρ ↦ ?_⟩
  have hpt : ∀ y, y ≠ x → (ball x ρ).indicator (fun y ↦ edist x y ^ (-κ) * w y) y ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
        (ball x (2 * ((2 : ℝ)⁻¹ ^ k * ρ))).indicator w y := by
    intro y hyx
    by_cases hy : y ∈ ball x ρ
    · rw [Set.indicator_of_mem hy]
      have hd : dist x y ≤ ρ := by
        rw [mem_ball, dist_comm] at hy
        exact hy.le
      have hd0 : 0 < dist x y := dist_pos.2 hyx.symm
      have h1 := ofReal_rpow_neg_le_tsum_Iic (κ := κ) (r := ρ) hκ hd0 hd
      rw [edist_dist]
      calc ENNReal.ofReal (dist x y) ^ (-κ) * w y
          ≤ (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
            (Set.Iic ((2 : ℝ)⁻¹ ^ k * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y)) * w y := by
            gcongr
        _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
            ((Set.Iic ((2 : ℝ)⁻¹ ^ k * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) * w y) := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun k ↦ mul_assoc _ _ _
        _ ≤ _ := by
            refine tsum_le_tsum fun k ↦ ?_
            gcongr
            by_cases h : dist x y ≤ (2 : ℝ)⁻¹ ^ k * ρ
            · have h' : y ∈ ball x (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) := by
                rw [mem_ball, dist_comm]
                have : 0 < (2 : ℝ)⁻¹ ^ k * ρ := by positivity
                linarith
              rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_mem h', Pi.one_apply,
                one_mul]
            · rw [Set.indicator_of_notMem (by simpa using h), zero_mul]
              exact zero_le
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  have hmeasind : ∀ c : ℝ, AEMeasurable ((ball x c).indicator w) (volume.restrict A) :=
    fun c ↦ hw.indicator measurableSet_ball
  have e1 : ∫⁻ y in ball x ρ ∩ A, edist x y ^ (-κ) * w y =
      ∫⁻ y in A, (ball x ρ).indicator (fun y ↦ edist x y ^ (-κ) * w y) y := by
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
  have e2 : ∀ c : ℝ, ∫⁻ y in A, (ball x c).indicator w y = ∫⁻ y in ball x c ∩ A, w y := fun c ↦ by
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
  have hae : ∀ᵐ y ∂(volume.restrict A), y ≠ x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(Set.countable_singleton x).ae_notMem volume] with y hy
    simpa using hy
  have hterm : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
      ∫⁻ y in ball x (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ∩ A, w y ≤
      ENNReal.ofReal (Cp * 2 ^ (a + κ) * ρ ^ (a - κ) * q ^ k) := by
    intro k
    have hc : 0 < 2 * ((2 : ℝ)⁻¹ ^ k * ρ) := by positivity
    calc ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
          ∫⁻ y in ball x (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ∩ A, w y
        ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
          ENNReal.ofReal (Cp * (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ^ a) := by
          gcongr
          refine (hball x _ hc).trans (ENNReal.ofReal_le_ofReal ?_)
          have : 0 ≤ (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ^ a := by positivity
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ) *
          (Cp * (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ^ a)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = _ := by rw [kernel_identity a κ ρ Cp hρ k]
  calc ∫⁻ y in ball x ρ ∩ A, edist x y ^ (-κ) * w y
      = ∫⁻ y in A, (ball x ρ).indicator (fun y ↦ edist x y ^ (-κ) * w y) y := e1
    _ ≤ ∫⁻ y in A, ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
          (ball x (2 * ((2 : ℝ)⁻¹ ^ k * ρ))).indicator w y := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with y hy using hpt y hy
    _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ) ^ (-κ)) *
          ∫⁻ y in ball x (2 * ((2 : ℝ)⁻¹ ^ k * ρ)) ∩ A, w y := by
        rw [lintegral_tsum fun k ↦ (hmeasind _).const_mul _]
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul'' _ (hmeasind _), e2]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Cp * 2 ^ (a + κ) * ρ ^ (a - κ) * q ^ k) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (Cp * 2 ^ (a + κ) * ρ ^ (a - κ) / (1 - q)) :=
        tsum_ofReal_mul_geometric (by positivity) hq0.le hq1
    _ = _ := by congr 1; ring

/-- Tail integral with the weight `δ^{−s}` (`0 ≤ s < 1`, `β > 0`):
`∫_{Ω ∖ B(x, ρ)} |x − y|^{−n−β} δ(y)^{−s} dy ≤ C ρ^{−β−s}`. -/
theorem IsC2Domain.lintegral_compl_ball_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s β : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 < β) :
    ∃ C : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in Ω \ ball x ρ,
          edist x y ^ (-((finrank ℝ E : ℝ) + β)) * ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * ρ ^ (-(β + s))) := by
  obtain ⟨C₀, hC₀⟩ := hΩ.lintegral_bdist_rpow_neg_le hs0 hs1
  have hn : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  obtain ⟨C', hC'⟩ := lintegral_compl_ball_le_of_ball (A := Ω)
    (w := fun y ↦ ENNReal.ofReal (bdist Ω y) ^ (-s))
    (((measurable_bdist Ω).ennreal_ofReal.pow_const (-s)).aemeasurable) (C := C₀)
    (a := (finrank ℝ E : ℝ) - s) (β := β + s) (by linarith) (by linarith) hC₀
  refine ⟨C', fun x ρ hρ ↦ ?_⟩
  have h := hC' x ρ hρ
  have e1 : -(((finrank ℝ E : ℝ) - s) + (β + s)) = -((finrank ℝ E : ℝ) + β) := by ring
  rwa [e1] at h

/-- Kernel integral with the weight `δ^{−s}` (`0 ≤ s < 1`, `s < γ ≤ n`):
`∫_{B(x, ρ) ∩ Ω} |x − y|^{γ−n} δ(y)^{−s} dy ≤ C ρ^{γ−s}`. -/
theorem IsC2Domain.lintegral_ball_edist_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s γ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hsγ : s < γ) (hγn : γ ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in ball x ρ ∩ Ω,
          edist x y ^ (γ - finrank ℝ E) * ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * ρ ^ (γ - s)) := by
  obtain ⟨C₀, hC₀⟩ := hΩ.lintegral_bdist_rpow_neg_le hs0 hs1
  obtain ⟨C', hC'⟩ := lintegral_ball_le_of_ball (A := Ω)
    (w := fun y ↦ ENNReal.ofReal (bdist Ω y) ^ (-s))
    (((measurable_bdist Ω).ennreal_ofReal.pow_const (-s)).aemeasurable) (C := C₀)
    (a := (finrank ℝ E : ℝ) - s) (κ := (finrank ℝ E : ℝ) - γ) (by linarith) (by linarith) hC₀
  refine ⟨C', fun x ρ hρ ↦ ?_⟩
  have h := hC' x ρ hρ
  have e1 : -((finrank ℝ E : ℝ) - γ) = γ - finrank ℝ E := by ring
  have e2 : ((finrank ℝ E : ℝ) - s) - ((finrank ℝ E : ℝ) - γ) = γ - s := by ring
  rwa [e1, e2] at h

end BrOC
