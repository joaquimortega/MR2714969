/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaMultipliers.Theorem2

/-!
# Separated nodes on circles in the disc (blueprint M07, part C)

In every cell we put twelve nodes on a circle around the barycentre of the cell. The radii are
chosen greedily so that all the nodes are uniformly separated in the hyperbolic metric.
-/

@[expose] public section

open Set Metric Complex OC
open scoped ComplexConjugate

namespace FRS.Disc

/-- The `l`-th of twelve equally spaced points on the circle of centre `b` and Euclidean radius
`τ (1 - ‖b‖²)`. -/
noncomputable def circleNode (b : ℂ) (τ : ℝ) (l : ℕ) : ℂ :=
  b + (τ * (1 - ‖b‖ ^ 2) : ℝ) * exp (2 * Real.pi * I / (12 : ℕ)) ^ l

/-- The sum of the twelve nodes is twelve times the centre. -/
theorem sum_circleNode (b : ℂ) (τ : ℝ) : ∑ l ∈ Finset.range 12, circleNode b τ l = 12 * b := by
  have h := (isPrimitiveRoot_exp 12 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [circleNode, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h, mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

/-- The powers of the twelfth root of unity as exponentials. -/
private theorem root_eq_exp (l : ℕ) :
    exp (2 * Real.pi * I / (12 : ℕ)) ^ l = exp (I * (2 * Real.pi * l / 12 : ℝ)) := by
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The twelfth roots of unity have modulus one. -/
private theorem norm_root (l : ℕ) : ‖exp (2 * Real.pi * I / (12 : ℕ)) ^ l‖ = 1 := by
  rw [root_eq_exp, mul_comm, norm_exp_ofReal_mul_I]

/-- The distance from a node to the centre of the circle. -/
theorem norm_circleNode_sub {b : ℂ} (hb : b ∈ 𝔻) {τ : ℝ} (hτ : 0 ≤ τ) (l : ℕ) :
    ‖circleNode b τ l - b‖ = τ * (1 - ‖b‖ ^ 2) := by
  have := one_sub_normSq_pos hb
  rw [circleNode, add_sub_cancel_left, norm_mul, norm_root, mul_one, norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- A node lies in the disc, hyperbolically close to the centre of the circle. -/
theorem circleNode_mem {b : ℂ} (hb : b ∈ 𝔻) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 6) (l : ℕ) :
    circleNode b τ l ∈ 𝔻 ∧ hypDist b (circleNode b τ l) ≤ 6 * τ :=
  mem_disc_and_hypDist_le hb hτ0 hτ (norm_circleNode_sub hb hτ0 l).le

/-- A lower bound for the sines of the multiples of `π / 12`. -/
private theorem one_sixth_le_sin {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 11) :
    1 / 6 ≤ Real.sin (Real.pi * j / 12) := by
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ 6 → 1 / 6 ≤ Real.sin (Real.pi * m / 12) := by
    intro m hm1 hm6
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm6' : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
    have h := Real.mul_le_sin (x := Real.pi * m / 12) (by positivity)
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * m / 12) = m / 6 := by
      field_simp
      ring
    linarith
  by_cases h : j ≤ 6
  · exact key j h1 h
  · have := key (12 - j) (by lia) (by lia)
    rw [Nat.cast_sub (by lia)] at this
    rwa [show Real.pi * (((12 : ℕ) : ℝ) - j) / 12 = Real.pi - Real.pi * j / 12 by
      push_cast; ring, Real.sin_pi_sub] at this

/-- Distinct twelfth roots of unity are at distance at least `1 / 3`. -/
private theorem one_third_le_norm_root_sub {l k : ℕ} (hkl : k < l) (hl : l < 12) :
    1 / 3 ≤ ‖exp (2 * Real.pi * I / (12 : ℕ)) ^ l - exp (2 * Real.pi * I / (12 : ℕ)) ^ k‖ := by
  obtain ⟨j, rfl⟩ : ∃ j, l = k + j := ⟨l - k, by lia⟩
  rw [pow_add, ← mul_sub_one, norm_mul, norm_root, one_mul, root_eq_exp,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * j / 12 / 2 = Real.pi * j / 12 by ring]
  have := one_sixth_le_sin (j := j) (by lia) (by lia)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Two different nodes of one circle are Euclidean separated. -/
theorem le_norm_circleNode_sub_circleNode {b : ℂ} (hb : b ∈ 𝔻) {τ : ℝ} (hτ : 0 ≤ τ) {l k : ℕ}
    (hl : l < 12) (hk : k < 12) (hlk : l ≠ k) :
    τ / 3 * (1 - ‖b‖ ^ 2) ≤ ‖circleNode b τ l - circleNode b τ k‖ := by
  have hE := one_sub_normSq_pos hb
  have h3 : 1 / 3 ≤
      ‖exp (2 * Real.pi * I / (12 : ℕ)) ^ l - exp (2 * Real.pi * I / (12 : ℕ)) ^ k‖ := by
    rcases lt_or_gt_of_ne hlk with h | h
    · rw [norm_sub_rev]
      exact one_third_le_norm_root_sub h hk
    · exact one_third_le_norm_root_sub h hl
  rw [circleNode, circleNode, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc τ / 3 * (1 - ‖b‖ ^ 2) = τ * (1 - ‖b‖ ^ 2) * (1 / 3) := by ring
    _ ≤ _ := by gcongr

/-- A Euclidean separation at the scale `1 - ‖b‖²` near `b` gives a hyperbolic separation. -/
theorem le_hypDist_of_le_norm_sub {b w w' : ℂ} (hw : w ∈ 𝔻) (hw' : w' ∈ 𝔻) (hb : b ∈ 𝔻)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 6) (hwb : ‖w - b‖ ≤ 1 / 6 * (1 - ‖b‖ ^ 2))
    (hd : κ * (1 - ‖b‖ ^ 2) ≤ ‖w - w'‖) : 2 / 3 * κ ≤ hypDist w w' := by
  have hE := one_sub_normSq_pos hb
  have hw1 := norm_lt_one_of_mem_disc hw
  have hb1 := norm_lt_one_of_mem_disc hb
  refine le_trans ?_ (le_artanh_self (pseudoHyp_nonneg w w') (pseudoHyp_lt_one hw hw'))
  have hden := norm_one_sub_conj_mul_pos hw hw'
  set E := 1 - ‖b‖ ^ 2
  set D := ‖w - w'‖
  have hD0 : 0 ≤ D := norm_nonneg _
  have hwE : 1 - ‖w‖ ^ 2 ≤ 4 / 3 * E := by
    have h1 : ‖b‖ - ‖w‖ ≤ 1 / 6 * E :=
      (norm_sub_norm_le b w).trans (by rwa [norm_sub_rev])
    have h2 : ‖b‖ ^ 2 - ‖w‖ ^ 2 ≤ 2 * (1 / 6 * E) := by
      rcases le_total ‖b‖ ‖w‖ with h | h
      · nlinarith [norm_nonneg b, norm_nonneg w]
      · nlinarith [norm_nonneg b, norm_nonneg w, mul_le_mul_of_nonneg_left
          (by linarith : ‖b‖ + ‖w‖ ≤ 2) (sub_nonneg.2 h)]
    linarith
  have hle : ‖1 - conj w * w'‖ ≤ 4 / 3 * E + D := by
    have e : 1 - conj w * w' = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) + conj w * (w - w') := by
      rw [← one_sub_conj_mul_self w]
      ring
    have h0 : (0 : ℝ) ≤ 1 - ‖w‖ ^ 2 := (one_sub_normSq_pos hw).le
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg h0, norm_mul, Complex.norm_conj]
    exact add_le_add hwE (mul_le_of_le_one_left hD0 hw1.le)
  rw [pseudoHyp, le_div_iff₀ hden]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hκ hD0, mul_le_mul_of_nonneg_left hκ
    (mul_nonneg hκ0 hE.le)]

/-- Among `N > #W` values spaced by `s`, one is at distance at least `s / 2` from all of `W`. -/
private theorem exists_far_value {W : Finset ℝ} {N : ℕ} (hN : W.card < N) (a : ℝ) {s : ℝ}
    (hs : 0 < s) : ∃ k < N, ∀ x ∈ W, s / 2 ≤ |x - (a + k * s)| := by
  by_contra h
  push Not at h
  choose! x hxW hx using h
  have hinj : Set.InjOn x (Finset.range N) := by
    intro k hk k' hk' e
    rw [Finset.coe_range, mem_Iio] at hk hk'
    have h1 := abs_lt.1 (hx k hk)
    have h2 := abs_lt.1 (hx k' hk')
    rw [e] at h1
    have h3 : ((k : ℝ) - k') * s < 1 * s := by linarith [h1.1, h2.2]
    have h4 : (-1) * s < ((k : ℝ) - k') * s := by linarith [h1.2, h2.1]
    have h5 := lt_of_mul_lt_mul_right h3 hs.le
    have h6 := lt_of_mul_lt_mul_right h4 hs.le
    have h7 : (k : ℝ) < ((k' + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h8 : (k' : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h7
    have := Nat.cast_lt.1 h8
    lia
  have := Finset.card_le_card_of_injOn x (s := Finset.range N) (t := W)
    (fun k hk ↦ hxW k (Finset.mem_range.1 hk)) hinj
  rw [Finset.card_range] at this
  lia

/-- Recursive choice of a sequence, each term depending on the previous ones. -/
private theorem exists_seq_of_forall_prefix {α : Type} (Q : ∀ i : ℕ, (Fin i → α) → α → Prop)
    (h : ∀ i prev, ∃ t, Q i prev t) : ∃ f : ℕ → α, ∀ i, Q i (fun j ↦ f j) (f i) := by
  let F : ∀ i : ℕ, (∀ j < i, α) → α := fun i prev ↦ (h i fun j ↦ prev j j.isLt).choose
  refine ⟨Nat.lt_wfRel.wf.fix F, fun i ↦ ?_⟩
  rw [Nat.lt_wfRel.wf.fix_eq F i]
  exact (h i _).choose_spec

/-- Radii for the circles of nodes such that all the nodes are uniformly separated. Here `c i` is
the centre of the cell `i`, `b i` the centre of its circle, and every cell has at most `n` near
cells. -/
theorem exists_separated_circleNodes {n : ℕ} (hn : 1 ≤ n) {c b : ℕ → ℂ} (hc : ∀ i, c i ∈ 𝔻)
    (hb : ∀ i, b i ∈ 𝔻) {K M : ℝ} (hcb : ∀ i, hypDist (c i) (b i) ≤ K) (hM : 2 * K + 3 ≤ M)
    (hnear : ∀ i, ∀ s : Finset ℕ, (∀ j ∈ s, j ≠ i ∧ hypDist (c i) (c j) < M) → s.card ≤ n) :
    ∃ τ : ℕ → ℝ, (∀ i, 1 / 12 ≤ τ i ∧ τ i ≤ 1 / 6) ∧ ∀ i j, ∀ l < 12, ∀ k < 12,
      (i, l) ≠ (j, k) → 1 / (36 * (12 * n + 1)) ≤
        hypDist (circleNode (b i) (τ i) l) (circleNode (b j) (τ j) k) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := 1 / (12 * (12 * n + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 156 := by
    rw [hs]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ : 1 / (36 * (12 * (n : ℝ) + 1)) = s / 3 := by
    rw [hs]
    field_simp
    ring
  rw [hδ]
  -- the greedy choice
  obtain ⟨τ, hτ⟩ := exists_seq_of_forall_prefix
    (fun i (prev : Fin i → ℝ) t ↦ (1 / 12 ≤ t ∧ t ≤ 1 / 6) ∧
      ∀ j : Fin i, hypDist (c i) (c j) < M → ∀ l < 12,
        s / 2 ≤ |‖circleNode (b j) (prev j) l - b i‖ / (1 - ‖b i‖ ^ 2) - t|) (by
    intro i prev
    classical
    set J : Finset (Fin i) := {j | hypDist (c i) (c j) < M}
    have hJc : J.card ≤ n := by
      rw [← Finset.card_image_of_injective J Fin.val_injective]
      refine hnear i _ fun j hj ↦ ?_
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hj
      exact ⟨j'.isLt.ne, (Finset.mem_filter.1 hj').2⟩
    set W : Finset ℝ := (J ×ˢ Finset.range 12).image
      fun p ↦ ‖circleNode (b p.1) (prev p.1) p.2 - b i‖ / (1 - ‖b i‖ ^ 2)
    have hWc : W.card < 12 * n + 1 := by
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_range, mul_comm]
      exact Nat.mul_le_mul_left _ hJc
    obtain ⟨k, hk, hfar⟩ := exists_far_value hWc (1 / 12) hs0
    have hks : (k : ℝ) * s ≤ 1 / 12 := by
      have : (k : ℝ) ≤ 12 * n + 1 := by exact_mod_cast hk.le
      refine (mul_le_mul_of_nonneg_right this hs0.le).trans_eq ?_
      rw [hs]
      field_simp
    have hks0 : 0 ≤ (k : ℝ) * s := by positivity
    refine ⟨1 / 12 + k * s, ⟨by linarith, by linarith⟩, fun j hj l hl ↦ hfar _ ?_⟩
    exact Finset.mem_image.2 ⟨(j, l), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, Finset.mem_range.2 hl⟩, rfl⟩)
  have hτ0 : ∀ i, 0 ≤ τ i := fun i ↦ le_trans (by norm_num) (hτ i).1.1
  have hmem : ∀ i l, circleNode (b i) (τ i) l ∈ 𝔻 := fun i l ↦
    (circleNode_mem (hb i) (hτ0 i) (hτ i).1.2 l).1
  have hclose : ∀ i l, ‖circleNode (b i) (τ i) l - b i‖ ≤ 1 / 6 * (1 - ‖b i‖ ^ 2) := by
    intro i l
    rw [norm_circleNode_sub (hb i) (hτ0 i)]
    exact mul_le_mul_of_nonneg_right (hτ i).1.2 (one_sub_normSq_pos (hb i)).le
  refine ⟨τ, fun i ↦ (hτ i).1, ?_⟩
  -- the separation, first for `j ≤ i`
  have main : ∀ i j, j ≤ i → ∀ l < 12, ∀ k < 12, (i, l) ≠ (j, k) →
      s / 3 ≤ hypDist (circleNode (b i) (τ i) l) (circleNode (b j) (τ j) k) := by
    intro i j hji l hl k hk hne
    have hE := one_sub_normSq_pos (hb i)
    rcases hji.eq_or_lt with rfl | hji
    · have hlk : l ≠ k := fun h ↦ hne (by rw [h])
      have h := le_hypDist_of_le_norm_sub (hmem j l) (hmem j k) (hb j) (κ := 1 / 36)
        (by norm_num) (by norm_num) (hclose j l) (by
          refine le_trans ?_ (le_norm_circleNode_sub_circleNode (hb j) (hτ0 j) hl hk hlk)
          exact mul_le_mul_of_nonneg_right (by linarith [(hτ j).1.1]) hE.le)
      linarith
    by_cases hM' : hypDist (c i) (c j) < M
    · have h1 := (hτ i).2 ⟨j, hji⟩ hM' k hk
      have h2 : s / 2 * (1 - ‖b i‖ ^ 2) ≤
          ‖circleNode (b i) (τ i) l - circleNode (b j) (τ j) k‖ := by
        set w' := circleNode (b j) (τ j) k
        have e : ‖w' - b i‖ / (1 - ‖b i‖ ^ 2) - τ i =
            (‖w' - b i‖ - ‖circleNode (b i) (τ i) l - b i‖) / (1 - ‖b i‖ ^ 2) := by
          rw [norm_circleNode_sub (hb i) (hτ0 i)]
          field_simp
        rw [e, abs_div, abs_of_pos hE, le_div_iff₀ hE] at h1
        refine h1.trans ((abs_norm_sub_norm_le _ _).trans_eq ?_)
        rw [sub_sub_sub_cancel_right, norm_sub_rev]
      have := le_hypDist_of_le_norm_sub (hmem i l) (hmem j k) (hb i) (κ := s / 2)
        (by positivity) (by linarith) (hclose i l) h2
      linarith
    · have hnode : ∀ i l, hypDist (c i) (circleNode (b i) (τ i) l) ≤ K + 1 := by
        intro i l
        have h1 := hypDist_triangle (hc i) (hb i) (hmem i l)
        have h2 := (circleNode_mem (hb i) (hτ0 i) (hτ i).1.2 l).2
        linarith [hcb i, (hτ i).1.2]
      have h1 := hypDist_triangle (hc i) (hmem i l) (hc j)
      have h2 := hypDist_triangle (hmem i l) (hmem j k) (hc j)
      rw [hypDist_comm (circleNode (b j) (τ j) k)] at h2
      linarith [hnode i l, hnode j k, not_lt.1 hM']
  intro i j l hl k hk hne
  rcases le_total j i with h | h
  · exact main i j h l hl k hk hne
  · rw [hypDist_comm]
    exact main j i h k hk l hl hne.symm

end FRS.Disc
