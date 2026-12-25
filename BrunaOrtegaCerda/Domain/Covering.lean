/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Distance

/-!
# M05 — Besicovitch families of the balls `B(x, τδ(x))` and bounded overlap

See `blueprint/M05_Domains.md`, §5 (paper p. 576).

The family `{B(x, τδ(x)) : x ∈ Ω}` covers `Ω`.  By the topological Besicovitch covering theorem
(`Besicovitch.exist_disjoint_covering_families`) there are finitely many subfamilies, each made of
pairwise disjoint balls, still covering `Ω` (`BesicovitchFamilies`).  Inside one disjoint family the
enlarged balls `B(x, κτδ(x))` (`κτ < 1`) overlap at most `((κ+1)(1+κτ)/(1−κτ))ⁿ` times
(`tsum_indicator_ball_le`): if `y ∈ B(x, κτδ(x))` then `δ(x) ≃ δ(y)`, and the disjoint balls
`B(x, τδ(x))` have volume `≃ δ(y)ⁿ` and lie in `B(y, (κ+1)τ/(1−κτ) · δ(y))`.  Combined:
`BesicovitchFamilies.lintegral_le_of_forall_ball` turns a local estimate on every `B(x, τδ(x))`
into a global estimate on `Ω` (the argument of p. 576 with `κ = 3`).
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {τ : ℝ}

/-- Finitely many families of pairwise disjoint balls `B(x, τδ(x))`, `x ∈ Ω`, whose union covers
`Ω` (the conclusion of Besicovitch's covering lemma, p. 576). -/
structure BesicovitchFamilies (Ω : Set E) (τ : ℝ) where
  /-- The number of families. -/
  N : ℕ
  /-- The centers of the balls of the `i`-th family. -/
  centers : Fin N → Set E
  centers_subset : ∀ i, centers i ⊆ Ω
  countable : ∀ i, (centers i).Countable
  pairwiseDisjoint : ∀ i, (centers i).PairwiseDisjoint fun x ↦ closedBall x (τ * bdist Ω x)
  cover : Ω ⊆ ⋃ i, ⋃ x ∈ centers i, ball x (τ * bdist Ω x)

theorem BesicovitchFamilies.pairwiseDisjoint_ball (B : BesicovitchFamilies Ω τ) (i : Fin B.N) :
    (B.centers i).PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x) := by
  exact (B.pairwiseDisjoint i).mono fun x ↦ ball_subset_closedBall

section FiniteDimensional

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Besicovitch families exist** for every bounded open set (`τ > 0`). -/
theorem exists_besicovitchFamilies [Nontrivial E] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hτ : 0 < τ) : Nonempty (BesicovitchFamilies Ω τ) := by
  have hne : Ω ≠ univ := fun h ↦ by
    rw [h] at hΩb
    exact NormedSpace.unbounded_univ ℝ E hΩb
  let q : Besicovitch.BallPackage Ω E :=
    { c := Subtype.val
      r := fun x ↦ τ * bdist Ω x
      rpos := fun x ↦ mul_pos hτ (bdist_pos hΩo hne x.2)
      r_bound := τ * diam Ω
      r_le := fun x ↦ mul_le_mul_of_nonneg_left (bdist_le_diam hΩb x) hτ.le }
  obtain ⟨N, τ₀, hτ₀, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  obtain ⟨s, hs, hcov⟩ := Besicovitch.exist_disjoint_covering_families hτ₀ hN q
  refine ⟨⟨N, fun i ↦ Subtype.val '' s i, fun i ↦ Subtype.coe_image_subset _ _, ?_, ?_, ?_⟩⟩
  · intro i
    have hd : (s i).PairwiseDisjoint ((fun x : E ↦ ball x (τ * bdist Ω x)) ∘ Subtype.val) := by
      intro a ha b hb hab
      exact (hs i ha hb hab).mono ball_subset_closedBall ball_subset_closedBall
    have hd' : (Subtype.val '' s i).PairwiseDisjoint fun x : E ↦ ball x (τ * bdist Ω x) :=
      (Subtype.val_injective.injOn.pairwiseDisjoint_image).2 hd
    refine (hd'.countable_of_isOpen (fun x _ ↦ isOpen_ball) fun x hx ↦ ?_)
    obtain ⟨⟨x, hx'⟩, -, rfl⟩ := hx
    exact nonempty_ball.2 (mul_pos hτ (bdist_pos hΩo hne hx'))
  · intro i
    exact (Subtype.val_injective.injOn.pairwiseDisjoint_image).2 (hs i)
  · intro x hx
    have := hcov ⟨⟨x, hx⟩, rfl⟩
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, j, hj, hxj⟩ := this
    exact ⟨i, j.1, ⟨j, hj, rfl⟩, hxj⟩

/-- **Bounded overlap.** If the balls `B(x, τδ(x))`, `x ∈ S`, are pairwise disjoint (`τ > 0`) and
`κτ < 1`, every point lies in at most `((κ+1)(1+κτ)/(1−κτ))ⁿ` of the balls `B(x, κτδ(x))`. -/
theorem tsum_indicator_ball_le {κ : ℝ} (hτ : 0 < τ) (hκτ : κ * τ < 1) {S : Set E}
    (hS : S.PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x)) (y : E) :
    ∑' x : S, (ball (x : E) (κ * τ * bdist Ω x)).indicator (1 : E → ℝ≥0∞) y ≤
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ ?_
  set T' := T.filter fun x : S ↦ y ∈ ball (x : E) (κ * τ * bdist Ω x) with hT'
  have hsum : ∑ x ∈ T, (ball (x : E) (κ * τ * bdist Ω x)).indicator (1 : E → ℝ≥0∞) y =
      (T'.card : ℝ≥0∞) := by
    rw [hT', Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : y ∈ ball (x : E) (κ * τ * bdist Ω x) <;> simp [h]
  rw [hsum]
  rcases T'.eq_empty_or_nonempty with he | ⟨x₁, hx₁⟩
  · rw [he]; simp
  have hmem : ∀ x ∈ T', dist y x < κ * τ * bdist Ω x := fun x hx ↦
    mem_ball.1 (Finset.mem_filter.1 hx).2
  have hcomp : ∀ x ∈ T', (1 - κ * τ) * bdist Ω (x : E) ≤ bdist Ω y ∧
      bdist Ω y ≤ (1 + κ * τ) * bdist Ω (x : E) := fun x hx ↦
    bdist_comparable (Ω := Ω) (x := (x : E)) (y := y) (τ := κ * τ)
      (by rw [dist_comm]; exact (hmem x hx).le)
  have h1 := hmem x₁ hx₁
  have h2 := bdist_nonneg Ω (x₁ : E)
  have hd0 := dist_nonneg (x := y) (y := (x₁ : E))
  have hkτ : 0 < κ * τ * bdist Ω (x₁ : E) := by linarith
  have hδx : 0 < bdist Ω (x₁ : E) := by
    rcases h2.lt_or_eq with h | h
    · exact h
    · rw [← h] at hkτ; simp at hkτ
  have hkτ0 : 0 < κ * τ := by
    by_contra hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h2]
  have hκ0 : 0 < κ := by
    by_contra hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hτ.le]
  have hk1 : 0 < 1 - κ * τ := by linarith
  have hk2 : 0 < 1 + κ * τ := by linarith
  have hδy : 0 < bdist Ω y := by
    have := (hcomp x₁ hx₁).1
    nlinarith
  set ρ := τ * bdist Ω y / (1 + κ * τ) with hρ
  set P := (κ + 1) * τ * bdist Ω y / (1 - κ * τ) with hP
  have hρ0 : 0 < ρ := by positivity
  have hP0 : 0 ≤ P := by positivity
  have key : (T'.card : ℝ) * ρ ^ finrank ℝ E ≤ P ^ finrank ℝ E := by
    refine card_mul_pow_le_of_pairwiseDisjoint (c := fun x : S ↦ (x : E)) (y := y)
      (r := fun x : S ↦ τ * bdist Ω (x : E)) hρ0 hP0 ?_ ?_ ?_
    · intro x hx
      have := (hcomp x hx).2
      rw [hρ, div_le_iff₀ hk2]
      nlinarith [bdist_nonneg Ω (x : E)]
    · intro a _ b _ hab
      exact hS a.2 b.2 (fun h ↦ hab (Subtype.ext h))
    · intro x hx w hw
      rw [mem_ball] at hw ⊢
      have h1 := (hcomp x hx).1
      have h2 := hmem x hx
      have h3 := dist_triangle w (x : E) y
      rw [dist_comm (x : E) y] at h3
      have h4 : (κ + 1) * τ * bdist Ω (x : E) ≤ P := by
        rw [hP, le_div_iff₀ hk1]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (κ + 1) * τ)
        nlinarith
      nlinarith
  have hn : (T'.card : ℝ) ≤ (P / ρ) ^ finrank ℝ E := by
    rw [div_pow, le_div_iff₀ (pow_pos hρ0 _)]
    exact key
  have hPρ : P / ρ = (κ + 1) * (1 + κ * τ) / (1 - κ * τ) := by
    rw [hP, hρ]; field_simp
  rw [hPρ] at hn
  calc (T'.card : ℝ≥0∞) = ENNReal.ofReal (T'.card : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hn

variable [MeasurableSpace E] [BorelSpace E]

/-- Integrated form of the bounded overlap:
`∑_{x ∈ S} ∫_{B(x, κτδ(x))} F ≤ ((κ+1)(1+κτ)/(1−κτ))ⁿ ∫_Ω F` (any `F`: only superadditivity of
`∫⁻` over finite sums is used). -/
theorem tsum_lintegral_ball_le {κ : ℝ} (hτ : 0 < τ) (hκτ : κ * τ < 1) {S : Set E}
    (hS : S.PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x)) (F : E → ℝ≥0∞) :
    ∑' x : S, ∫⁻ y in ball (x : E) (κ * τ * bdist Ω x), F y ≤
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) * ∫⁻ y in Ω, F y := by
  classical
  have hsub : ∀ x : S, ball (x : E) (κ * τ * bdist Ω x) ⊆ Ω := fun x ↦
    ball_subset_of_le_one hκτ.le (x : E)
  have hI : ∀ x : S, ∫⁻ y in ball (x : E) (κ * τ * bdist Ω x), F y =
      ∫⁻ y in Ω, (ball (x : E) (κ * τ * bdist Ω x)).indicator F y := by
    intro x
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.2 (hsub x)]
  simp_rw [hI]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ ?_
  have hsup : ∀ T : Finset S, ∑ x ∈ T, ∫⁻ y in Ω, (ball (x : E) (κ * τ * bdist Ω x)).indicator F y
      ≤ ∫⁻ y in Ω, ∑ x ∈ T, (ball (x : E) (κ * τ * bdist Ω x)).indicator F y := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add_right ih _).trans (le_lintegral_add _ _)
  refine (hsup T).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  have : ∑ x ∈ T, (ball (x : E) (κ * τ * bdist Ω x)).indicator F y =
      (∑ x ∈ T, (ball (x : E) (κ * τ * bdist Ω x)).indicator (1 : E → ℝ≥0∞) y) * F y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : y ∈ ball (x : E) (κ * τ * bdist Ω x) <;> simp [h]
  rw [this]
  exact mul_le_mul_left ((sum_le_tsum T).trans
    (tsum_indicator_ball_le hτ hκτ hS y)) _

/-- The covering inequality `∫_Ω F ≤ ∑ᵢ ∑_{x ∈ 𝓑ᵢ} ∫_{B(x, τδ(x))} F` (any `F`). -/
theorem BesicovitchFamilies.lintegral_le (B : BesicovitchFamilies Ω τ) (F : E → ℝ≥0∞) :
    ∫⁻ y in Ω, F y ≤ ∑ i, ∑' x : B.centers i, ∫⁻ y in ball (x : E) (τ * bdist Ω x), F y := by
  calc ∫⁻ y in Ω, F y ≤ ∫⁻ y in ⋃ i, ⋃ x ∈ B.centers i, ball x (τ * bdist Ω x), F y :=
        lintegral_mono_set B.cover
    _ ≤ ∑' i, ∫⁻ y in ⋃ x ∈ B.centers i, ball x (τ * bdist Ω x), F y := lintegral_iUnion_le _ _
    _ = ∑ i, ∫⁻ y in ⋃ x ∈ B.centers i, ball x (τ * bdist Ω x), F y := tsum_fintype _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := (B.countable i).to_subtype
      rw [Set.biUnion_eq_iUnion]
      exact lintegral_iUnion_le _ _

/-- **Local-to-global** (the argument of p. 576). If `∫_{B(x, τδ(x))} F ≤ C ∫_{B(x, κτδ(x))} G`
for every `x ∈ Ω` (`τ > 0`, `κτ < 1`), then
`∫_Ω F ≤ N · C · ((κ+1)(1+κτ)/(1−κτ))ⁿ ∫_Ω G` (no measurability of `F`, `G` needed). -/
theorem BesicovitchFamilies.lintegral_le_of_forall_ball (B : BesicovitchFamilies Ω τ) {κ : ℝ}
    (hτ : 0 < τ) (hκτ : κ * τ < 1) {F G : E → ℝ≥0∞} {C : ℝ≥0∞}
    (hloc : ∀ x ∈ Ω, ∫⁻ y in ball x (τ * bdist Ω x), F y ≤
      C * ∫⁻ y in ball x (κ * τ * bdist Ω x), G y) :
    ∫⁻ y in Ω, F y ≤ B.N * C *
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) * ∫⁻ y in Ω, G y := by
  classical
  calc ∫⁻ y in Ω, F y ≤ ∑ i, ∑' x : B.centers i, ∫⁻ y in ball (x : E) (τ * bdist Ω x), F y :=
        B.lintegral_le F
    _ ≤ ∑ i, ∑' x : B.centers i, C * ∫⁻ y in ball (x : E) (κ * τ * bdist Ω x), G y := by
      refine Finset.sum_le_sum fun i _ ↦ tsum_le_tsum fun x ↦ ?_
      exact hloc x (B.centers_subset i x.2)
    _ = ∑ i, C * ∑' x : B.centers i, ∫⁻ y in ball (x : E) (κ * τ * bdist Ω x), G y := by
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑ _ : Fin B.N, C * (ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E)
          * ∫⁻ y in Ω, G y) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_right ?_ _
      exact tsum_lintegral_ball_le hτ hκτ (B.pairwiseDisjoint_ball i) G
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end FiniteDimensional

end BrOC
