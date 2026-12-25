/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs

/-!
# `Ȟ²(Ω, ℤ) = 0` for contractible sets

A contractible set `Ω`, and in particular a convex set, has `Ȟ²(Ω, ℤ) = 0` (section C of
`blueprint/M41_CousinGeneral.md`). From a homotopy `Φ` from a constant map to the identity one gets
a refinement `(N_x)` of the given cover and, by a prism operator summed over a dyadic subdivision
of the time interval, a cochain whose coboundary is the given cocycle.
-/

open Set Topology Filter

public section

namespace Tesi.Cousin

universe u

section Prism

variable {X ι : Type u} [TopologicalSpace X] (Φ : ℝ → X → X) (U : ι → Set X)
  (c : ι → ι → ι → X → ℤ)

/-- `Φ` maps the `j`-th dyadic interval of level `M`, times `N`, into `U (α j)`. -/
private def Subdivides (M : ℕ) (α : ℕ → ι) (N : Set X) : Prop :=
  ∀ j : ℕ, j < 2 ^ M → ∀ t ∈ Icc ((j : ℝ) / 2 ^ M) ((j + 1) / 2 ^ M), ∀ z ∈ N, Φ t z ∈ U (α j)

/-- The `j`-th term of the prism operator. -/
private noncomputable def prismTerm (M : ℕ) (α β : ℕ → ι) (z : X) (j : ℕ) : ℤ :=
  c (α (j - 1)) (α j) (β j) (Φ ((j : ℝ) / 2 ^ M) z) -
    c (α (j - 1)) (β (j - 1)) (β j) (Φ ((j : ℝ) / 2 ^ M) z)

/-- The prism operator at level `M`. -/
private noncomputable def prismSum (M : ℕ) (α β : ℕ → ι) (z : X) : ℤ :=
  ∑ j ∈ Finset.range (2 ^ M), prismTerm Φ c M α β z j

variable {Φ U c}

omit [TopologicalSpace X] in
private lemma Subdivides.mem_left {M : ℕ} {α : ℕ → ι} {N : Set X} (h : Subdivides Φ U M α N)
    {j : ℕ} (hj : j < 2 ^ M) {z : X} (hz : z ∈ N) : Φ ((j : ℝ) / 2 ^ M) z ∈ U (α j) :=
  h j hj _ ⟨le_rfl, by gcongr; linarith⟩ z hz

omit [TopologicalSpace X] in
private lemma Subdivides.mem_right {M : ℕ} {α : ℕ → ι} {N : Set X} (h : Subdivides Φ U M α N)
    {j : ℕ} (hj : j < 2 ^ M) {z : X} (hz : z ∈ N) :
    Φ (((j : ℝ) + 1) / 2 ^ M) z ∈ U (α j) :=
  h j hj _ ⟨by gcongr; linarith, le_rfl⟩ z hz

omit [TopologicalSpace X] in
private lemma Subdivides.mem_prev {M : ℕ} {α : ℕ → ι} {N : Set X} (h : Subdivides Φ U M α N)
    {j : ℕ} (hj : j < 2 ^ M) {z : X} (hz : z ∈ N) :
    Φ ((j : ℝ) / 2 ^ M) z ∈ U (α (j - 1)) := by
  rcases j with _ | k
  · exact h.mem_left hj hz
  · simpa using h.mem_right (j := k) (by omega) hz

omit [TopologicalSpace X] in
private lemma Subdivides.refine {M : ℕ} {α : ℕ → ι} {N : Set X} (h : Subdivides Φ U M α N)
    (k : ℕ) : Subdivides Φ U (M + k) (fun j ↦ α (j / 2 ^ k)) N := by
  intro j (hj : j < 2 ^ (M + k)) t ht z hz
  have hq : j / 2 ^ k < 2 ^ M := Nat.div_lt_of_lt_mul (by rwa [← pow_add, add_comm])
  have h1 : j / 2 ^ k * 2 ^ k ≤ j := Nat.div_mul_le_self _ _
  have h2 : j + 1 ≤ (j / 2 ^ k + 1) * 2 ^ k := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _)
    (by positivity)
  refine h _ hq t ⟨le_trans ?_ ht.1, le_trans ht.2 ?_⟩ z hz
  · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have : ((j / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ j := by exact_mod_cast h1
    nlinarith [pow_pos (two_pos (α := ℝ)) M]
  · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have : (j : ℝ) + 1 ≤ (((j / 2 ^ k : ℕ) : ℝ) + 1) * 2 ^ k := by exact_mod_cast h2
    nlinarith [pow_pos (two_pos (α := ℝ)) M]

private lemma sum_range_two_mul (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

omit [TopologicalSpace X] in
private lemma prismSum_succ
    (h1 : ∀ i j p, p ∈ U i → p ∈ U j → c i i j p = 0)
    (h2 : ∀ i j p, p ∈ U i → p ∈ U j → c i j j p = 0)
    {M : ℕ} {α β : ℕ → ι} {z : X}
    (hα : Subdivides Φ U M α {z}) (hβ : Subdivides Φ U M β {z}) :
    prismSum Φ c (M + 1) (fun j ↦ α (j / 2)) (fun j ↦ β (j / 2)) z = prismSum Φ c M α β z := by
  rw [prismSum, prismSum, pow_succ', sum_range_two_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have he : ((2 * i : ℕ) : ℝ) / 2 ^ (M + 1) = (i : ℝ) / 2 ^ M := by
    rw [pow_succ']; push_cast; field_simp
  have ho : ((2 * i + 1 : ℕ) : ℝ) / 2 ^ (M + 1) ∈
      Icc ((i : ℝ) / 2 ^ M) ((i + 1) / 2 ^ M) := by
    have h : ((2 * i + 1 : ℕ) : ℝ) / 2 ^ (M + 1) = ((i : ℝ) + 1 / 2) / 2 ^ M := by
      rw [pow_succ']; push_cast; field_simp
    rw [h]
    constructor <;> gcongr <;> linarith
  have e1 : (2 * i - 1) / 2 = i - 1 := by omega
  have e2 : 2 * i / 2 = i := by omega
  have e3 : (2 * i + 1) / 2 = i := by omega
  have e4 : 2 * i + 1 - 1 = 2 * i := by omega
  have hodd : prismTerm Φ c (M + 1) (fun j ↦ α (j / 2)) (fun j ↦ β (j / 2)) z (2 * i + 1)
      = 0 := by
    have hpα := hα i hi _ ho z rfl
    have hpβ := hβ i hi _ ho z rfl
    simp only [prismTerm, e2, e3, e4]
    rw [h1 _ _ _ hpα hpβ, h2 _ _ _ hpα hpβ, sub_zero]
  rw [hodd, add_zero]
  simp only [prismTerm, e1, e2, he]

omit [TopologicalSpace X] in
private lemma prismSum_refine
    (h1 : ∀ i j p, p ∈ U i → p ∈ U j → c i i j p = 0)
    (h2 : ∀ i j p, p ∈ U i → p ∈ U j → c i j j p = 0)
    {M : ℕ} {α β : ℕ → ι} {z : X}
    (hα : Subdivides Φ U M α {z}) (hβ : Subdivides Φ U M β {z}) (k : ℕ) :
    prismSum Φ c (M + k) (fun j ↦ α (j / 2 ^ k)) (fun j ↦ β (j / 2 ^ k)) z
      = prismSum Φ c M α β z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ γ : ℕ → ι,
        (fun j ↦ γ (j / 2 ^ (k + 1))) = fun j ↦ (fun i ↦ γ (i / 2 ^ k)) (j / 2) := by
      intro γ; funext j; rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [e α, e β, ← add_assoc, ← ih]
    exact prismSum_succ h1 h2 (hα.refine k) (hβ.refine k)

omit [TopologicalSpace X] in
/-- The algebraic identity of the prism operator. -/
private lemma prismTerm_coboundary
    (hcoc : ∀ i j k l p, p ∈ U i → p ∈ U j → p ∈ U k → p ∈ U l →
      c j k l p - c i k l p + c i j l p - c i j k p = 0)
    {M : ℕ} {α β γ : ℕ → ι} {N : Set X} (hα : Subdivides Φ U M α N)
    (hβ : Subdivides Φ U M β N) (hγ : Subdivides Φ U M γ N) {z : X} (hz : z ∈ N)
    {j : ℕ} (hj : j < 2 ^ M) :
    prismTerm Φ c M β γ z j - prismTerm Φ c M α γ z j + prismTerm Φ c M α β z j =
      c (α j) (β j) (γ j) (Φ ((j : ℝ) / 2 ^ M) z) -
        c (α (j - 1)) (β (j - 1)) (γ (j - 1)) (Φ ((j : ℝ) / 2 ^ M) z) := by
  have a := hα.mem_prev hj hz
  have a' := hα.mem_left hj hz
  have b := hβ.mem_prev hj hz
  have b' := hβ.mem_left hj hz
  have g := hγ.mem_prev hj hz
  have g' := hγ.mem_left hj hz
  have q1 := hcoc _ _ _ _ _ a a' b' g'
  have q2 := hcoc _ _ _ _ _ a b b' g'
  have q3 := hcoc _ _ _ _ _ a b g g'
  simp only [prismTerm]
  linarith

/-- An integer cocycle is constant along a dyadic interval. -/
private lemma cocycle_const (hΦ : Continuous fun q : ℝ × X ↦ Φ q.1 q.2)
    (hc : ∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k))
    {M : ℕ} {α β γ : ℕ → ι} {N : Set X} (hα : Subdivides Φ U M α N)
    (hβ : Subdivides Φ U M β N) (hγ : Subdivides Φ U M γ N) {z : X} (hz : z ∈ N)
    {j : ℕ} (hj : j < 2 ^ M) :
    c (α j) (β j) (γ j) (Φ (((j : ℝ) + 1) / 2 ^ M) z) =
      c (α j) (β j) (γ j) (Φ ((j : ℝ) / 2 ^ M) z) := by
  have hle : (j : ℝ) / 2 ^ M ≤ (j + 1) / 2 ^ M := by gcongr; linarith
  have hpath : Continuous fun t ↦ Φ t z := hΦ.comp (continuous_id.prodMk continuous_const)
  have hcont : ContinuousOn (fun t ↦ c (α j) (β j) (γ j) (Φ t z))
      (Icc ((j : ℝ) / 2 ^ M) ((j + 1) / 2 ^ M)) :=
    (hc _ _ _).comp hpath.continuousOn fun t ht ↦
      ⟨⟨hα j hj t ht z hz, hβ j hj t ht z hz⟩, hγ j hj t ht z hz⟩
  exact isPreconnected_Icc.constant hcont (right_mem_Icc.2 hle) (left_mem_Icc.2 hle)

/-- Telescoping: the coboundary of the prism operator. -/
private lemma prismSum_coboundary (hΦ : Continuous fun q : ℝ × X ↦ Φ q.1 q.2)
    (hc : ∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k))
    (hcoc : ∀ i j k l p, p ∈ U i → p ∈ U j → p ∈ U k → p ∈ U l →
      c j k l p - c i k l p + c i j l p - c i j k p = 0)
    {M : ℕ} {α β γ : ℕ → ι} {N : Set X} (hα : Subdivides Φ U M α N)
    (hβ : Subdivides Φ U M β N) (hγ : Subdivides Φ U M γ N) {z : X} (hz : z ∈ N) :
    prismSum Φ c M β γ z - prismSum Φ c M α γ z + prismSum Φ c M α β z =
      c (α (2 ^ M - 1)) (β (2 ^ M - 1)) (γ (2 ^ M - 1)) (Φ 1 z) -
        c (α 0) (β 0) (γ 0) (Φ 0 z) := by
  set C : ℕ → ℝ → ℤ := fun j t ↦ c (α j) (β j) (γ j) (Φ t z)
  have hsum : ∀ n : ℕ, n < 2 ^ M → ∑ j ∈ Finset.range (n + 1),
      (C j ((j : ℝ) / 2 ^ M) - C (j - 1) ((j : ℝ) / 2 ^ M)) =
        C n ((n : ℝ) / 2 ^ M) - C 0 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : n < 2 ^ M := by omega
      have hcst : C n (((n + 1 : ℕ) : ℝ) / 2 ^ M) = C n ((n : ℝ) / 2 ^ M) := by
        rw [Nat.cast_succ]
        exact cocycle_const hΦ hc hα hβ hγ hz hn'
      rw [Finset.sum_range_succ, ih hn', Nat.add_sub_cancel, hcst]
      ring
  have hpos : 0 < 2 ^ M := by positivity
  have hlast : C (2 ^ M - 1) 1 = C (2 ^ M - 1) (((2 ^ M - 1 : ℕ) : ℝ) / 2 ^ M) := by
    have h : (((2 ^ M - 1 : ℕ) : ℝ) + 1) / 2 ^ M = 1 := by
      rw [Nat.cast_sub hpos]; push_cast; field_simp; ring
    have := cocycle_const hΦ hc hα hβ hγ hz (j := 2 ^ M - 1) (by omega)
    rwa [h] at this
  have key := hsum (2 ^ M - 1) (by omega)
  rw [Nat.sub_add_cancel hpos, ← hlast] at key
  change _ = C (2 ^ M - 1) 1 - C 0 0
  rw [← key]
  simp only [prismSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj ↦
    prismTerm_coboundary hcoc hα hβ hγ hz (Finset.mem_range.1 hj)

private lemma continuousOn_prismSum (hΦ : Continuous fun q : ℝ × X ↦ Φ q.1 q.2)
    (hc : ∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k))
    {M : ℕ} {α β : ℕ → ι} {N : Set X} (hα : Subdivides Φ U M α N)
    (hβ : Subdivides Φ U M β N) : ContinuousOn (prismSum Φ c M α β) N := by
  refine continuousOn_finsetSum _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hΦj : Continuous (Φ ((j : ℝ) / 2 ^ M)) := hΦ.comp (continuous_const.prodMk continuous_id)
  refine ContinuousOn.sub ?_ ?_
  · exact (hc _ _ _).comp hΦj.continuousOn fun z hz ↦
      ⟨⟨hα.mem_prev hj hz, hα.mem_left hj hz⟩, hβ.mem_left hj hz⟩
  · exact (hc _ _ _).comp hΦj.continuousOn fun z hz ↦
      ⟨⟨hα.mem_prev hj hz, hβ.mem_prev hj hz⟩, hβ.mem_left hj hz⟩

/-- Every point has a neighbourhood on which the homotopy can be subdivided. -/
private lemma exists_subdivides [Nonempty ι] (hΦ : Continuous fun q : ℝ × X ↦ Φ q.1 q.2)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (x : X) :
    ∃ (m : ℕ) (N : Set X) (a : ℕ → ι), IsOpen N ∧ x ∈ N ∧ Subdivides Φ U m a N := by
  have hpath : Continuous fun t ↦ Φ t x := hΦ.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun i ↦ (fun t ↦ Φ t x) ⁻¹' U i) isCompact_Icc (fun i ↦ (hU i).preimage hpath)
    (by rw [← preimage_iUnion, hcov, preimage_univ]; exact subset_univ _)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hj : ∀ j : ℕ, ∃ i, j < 2 ^ m → ∀ᶠ z in 𝓝 x,
      ∀ t ∈ Icc ((j : ℝ) / 2 ^ m) ((j + 1) / 2 ^ m), Φ t z ∈ U i := by
    intro j
    by_cases hj : j < 2 ^ m
    swap
    · exact ⟨Classical.arbitrary ι, fun h ↦ absurd h hj⟩
    have hj1 : (j : ℝ) / 2 ^ m ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
      exact_mod_cast hj.le
    obtain ⟨i, hi⟩ := hball _ hj1
    refine ⟨i, fun _ ↦ isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_⟩
    have htx : Φ t x ∈ U i := by
      refine hi ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      have h2 := ht.2
      rw [add_div, ← one_div_pow] at h2
      linarith
    exact (hΦ.comp continuous_swap).continuousAt.preimage_mem_nhds ((hU i).mem_nhds htx)
  choose a ha using hj
  have hall : ∀ᶠ z in 𝓝 x, ∀ j ∈ Finset.range (2 ^ m),
      ∀ t ∈ Icc ((j : ℝ) / 2 ^ m) ((j + 1) / 2 ^ m), Φ t z ∈ U (a j) :=
    (Finset.eventually_all _).2 fun j hj ↦ ha j (Finset.mem_range.1 hj)
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hall
  exact ⟨m, N, a, hNo, hxN, fun j hj t ht z hz ↦ hN z hz j (Finset.mem_range.2 hj) t ht⟩

end Prism

/-- The refinement and the cochain, for a normalized cocycle. -/
private lemma exists_coboundary_normalized {X ι : Type u} [TopologicalSpace X]
    {Φ : ℝ → X → X} (hΦ : Continuous fun q : ℝ × X ↦ Φ q.1 q.2) {x₀ : X}
    (hΦ0 : ∀ z, Φ 0 z = x₀) (hΦ1 : ∀ z, Φ 1 z = z)
    {U : ι → Set X} {c : ι → ι → ι → X → ℤ} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hc : ∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k))
    (hcoc : ∀ i j k l p, p ∈ U i → p ∈ U j → p ∈ U k → p ∈ U l →
      c j k l p - c i k l p + c i j l p - c i j k p = 0)
    (h1 : ∀ i j p, p ∈ U i → p ∈ U j → c i i j p = 0)
    (h2 : ∀ i j p, p ∈ U i → p ∈ U j → c i j j p = 0) :
    ∃ (N : X → Set X) (τ : X → ι) (b : X → X → X → ℤ), (∀ x, IsOpen (N x)) ∧ (∀ x, x ∈ N x) ∧
      (∀ x, N x ⊆ U (τ x)) ∧ (∀ x y, ContinuousOn (b x y) (N x ∩ N y)) ∧
      ∀ x y w, ∀ z ∈ N x ∩ N y ∩ N w,
        c (τ x) (τ y) (τ w) z = b y w z - b x w z + b x y z := by
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov ▸ mem_univ x₀)
  have : Nonempty ι := ⟨i₀⟩
  choose m N a hNo hxN hsub using exists_subdivides hΦ hU hcov
  set α : X → ℕ → ℕ → ι := fun x M j ↦ a x (j / 2 ^ (M - m x)) with hα
  have hgood : ∀ x M, m x ≤ M → Subdivides Φ U M (α x M) (N x) := by
    intro x M hM
    have := (hsub x).refine (M - m x)
    rwa [Nat.add_sub_cancel' hM] at this
  have hlast : ∀ x M, m x ≤ M → α x M (2 ^ M - 1) = a x (2 ^ m x - 1) := by
    intro x M hM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    simp only [hα, Nat.add_sub_cancel_left]
    congr 1
    have hk : 0 < 2 ^ k := by positivity
    have hm : 0 < 2 ^ m x := by positivity
    apply Nat.div_eq_of_lt_le
    · rw [pow_add, Nat.sub_mul, one_mul]; omega
    · rw [Nat.sub_add_cancel hm, pow_add]
      have := Nat.mul_pos hm hk
      omega
  have hfirst : ∀ x M, α x M 0 = a x 0 := fun x M ↦ by simp [hα]
  set B : ℕ → X → X → X → ℤ := fun M x y ↦ prismSum Φ c M (α x M) (α y M) with hB
  have hstable : ∀ x y M, max (m x) (m y) ≤ M → ∀ z ∈ N x ∩ N y,
      B M x y z = B (max (m x) (m y)) x y z := by
    intro x y M hM z hz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    set n := max (m x) (m y)
    have e : ∀ w, m w ≤ n → α w (n + k) = fun j ↦ α w n (j / 2 ^ k) := by
      intro w hw
      funext j
      simp only [hα]
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.sub_add_comm hw, add_comm k]
    simp only [hB]
    rw [e x (le_max_left _ _), e y (le_max_right _ _)]
    exact prismSum_refine h1 h2
      (fun j hj t ht w hw ↦ hgood x n (le_max_left _ _) j hj t ht w (hw ▸ hz.1))
      (fun j hj t ht w hw ↦ hgood y n (le_max_right _ _) j hj t ht w (hw ▸ hz.2)) k
  set σ : X → ι := fun x ↦ a x 0
  set τ : X → ι := fun x ↦ a x (2 ^ m x - 1)
  have hNτ : ∀ x, N x ⊆ U (τ x) := by
    intro x z hz
    have hm : 0 < 2 ^ m x := by positivity
    have h := (hsub x).mem_right (j := 2 ^ m x - 1) (by omega) hz
    have e : (((2 ^ m x - 1 : ℕ) : ℝ) + 1) / 2 ^ m x = 1 := by
      rw [Nat.cast_sub hm]; push_cast; field_simp; ring
    rwa [e, hΦ1] at h
  have hx₀ : ∀ x, x₀ ∈ U (σ x) := by
    intro x
    have h := (hsub x).mem_left (j := 0) (by positivity) (hxN x)
    rwa [Nat.cast_zero, zero_div, hΦ0] at h
  refine ⟨N, τ, fun x y z ↦ B (max (m x) (m y)) x y z + c i₀ (σ x) (σ y) x₀,
    hNo, hxN, hNτ, fun x y ↦ ?_, fun x y w z hz ↦ ?_⟩
  · refine ContinuousOn.add ?_ continuousOn_const
    exact continuousOn_prismSum hΦ hc
      ((fun j hj t ht z hz ↦ hgood x _ (le_max_left _ _) j hj t ht z hz.1))
      (fun j hj t ht z hz ↦ hgood y _ (le_max_right _ _) j hj t ht z hz.2)
  obtain ⟨⟨hzx, hzy⟩, hzw⟩ := hz
  set M := max (m x) (max (m y) (m w))
  have mx : m x ≤ M := le_max_left _ _
  have my : m y ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have mw : m w ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have key := prismSum_coboundary (N := N x ∩ N y ∩ N w) hΦ hc hcoc
    (fun j hj t ht v hv ↦ hgood x M mx j hj t ht v hv.1.1)
    (fun j hj t ht v hv ↦ hgood y M my j hj t ht v hv.1.2)
    (fun j hj t ht v hv ↦ hgood w M mw j hj t ht v hv.2) (z := z) ⟨⟨hzx, hzy⟩, hzw⟩
  rw [hlast x M mx, hlast y M my, hlast w M mw, hfirst, hfirst, hfirst, hΦ0, hΦ1] at key
  change B M y w z - B M x w z + B M x y z = c (τ x) (τ y) (τ w) z -
    c (σ x) (σ y) (σ w) x₀ at key
  rw [hstable y w M (max_le my mw) z ⟨hzy, hzw⟩, hstable x w M (max_le mx mw) z ⟨hzx, hzw⟩,
    hstable x y M (max_le mx my) z ⟨hzx, hzy⟩] at key
  have q := hcoc _ _ _ _ x₀ hi₀ (hx₀ x) (hx₀ y) (hx₀ w)
  linarith

/-- The refinement and the cochain on a contractible space. -/
private lemma exists_coboundary {X ι : Type u} [TopologicalSpace X] [ContractibleSpace X]
    {U : ι → Set X} {c : ι → ι → ι → X → ℤ} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hc : ∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k))
    (hcoc : ∀ i j k l p, p ∈ U i → p ∈ U j → p ∈ U k → p ∈ U l →
      c j k l p - c i k l p + c i j l p - c i j k p = 0) :
    ∃ (N : X → Set X) (τ : X → ι) (b : X → X → X → ℤ), (∀ x, IsOpen (N x)) ∧ (∀ x, x ∈ N x) ∧
      (∀ x, N x ⊆ U (τ x)) ∧ (∀ x y, ContinuousOn (b x y) (N x ∩ N y)) ∧
      ∀ x y w, ∀ z ∈ N x ∩ N y ∩ N w,
        c (τ x) (τ y) (τ w) z = b y w z - b x w z + b x y z := by
  obtain ⟨x₀, hx₀⟩ := id_nullhomotopic X
  obtain ⟨F⟩ := hx₀.symm
  set Φ : ℝ → X → X := fun t x ↦ F (projIcc 0 1 zero_le_one t, x) with hΦdef
  have hΦ : Continuous fun q : ℝ × X ↦ Φ q.1 q.2 :=
    F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hΦ0 : ∀ z, Φ 0 z = x₀ := fun z ↦ by simp [hΦdef]
  have hΦ1 : ∀ z, Φ 1 z = z := fun z ↦ by simp [hΦdef]
  -- the normalized cocycle
  set c' : ι → ι → ι → X → ℤ := fun i j k p ↦ c i j k p - c j j j p with hc'
  have hdiag : ∀ j, ContinuousOn (c j j j) (U j) := fun j ↦ by simpa using hc j j j
  have h1 : ∀ i j p, p ∈ U i → p ∈ U j → c' i i j p = 0 := by
    intro i j p hi hj
    have := hcoc i i i j p hi hi hi hj
    simp only [hc']
    omega
  have h2 : ∀ i j p, p ∈ U i → p ∈ U j → c' i j j p = 0 := by
    intro i j p hi hj
    have := hcoc i j j j p hi hj hj hj
    simp only [hc']
    omega
  obtain ⟨N, τ, b, hNo, hxN, hNτ, hb, heq⟩ := exists_coboundary_normalized (c := c') hΦ hΦ0 hΦ1
    hU hcov
    (fun i j k ↦ (hc i j k).sub ((hdiag j).mono fun p hp ↦ hp.1.2))
    (fun i j k l p hi hj hk hl ↦ by
      have := hcoc i j k l p hi hj hk hl
      simp only [hc']
      omega)
    h1 h2
  refine ⟨N, τ, fun x y z ↦ b x y z + c (τ y) (τ y) (τ y) z, hNo, hxN, hNτ,
    fun x y ↦ ?_, fun x y w z hz ↦ ?_⟩
  · exact (hb x y).add ((hdiag _).mono fun p hp ↦ hNτ y hp.2)
  · have := heq x y w z hz
    simp only [hc'] at this ⊢
    omega

/-- `H²(Ω, ℤ) = 0` if `Ω` is contractible. -/
theorem cechH2Zero_of_contractibleSpace {E : Type u} [NormedAddCommGroup E]
    {Ω : Set E} [ContractibleSpace Ω] : CechH2Zero Ω := by
  intro ι U c hU hcov hc hcoc
  have hΩ : IsOpen Ω := hcov ▸ isOpen_iUnion hU
  have hcov' : ⋃ i, (Subtype.val ⁻¹' U i : Set Ω) = univ := by
    rw [← preimage_iUnion, hcov, Subtype.coe_preimage_self]
  obtain ⟨N, τ, b, hNo, hxN, hNτ, hb, heq⟩ := exists_coboundary
    (U := fun i ↦ (Subtype.val ⁻¹' U i : Set Ω)) (c := fun i j k z ↦ c i j k z)
    (fun i ↦ (hU i).preimage continuous_subtypeVal) hcov'
    (fun i j k ↦ (hc i j k).comp continuous_subtypeVal.continuousOn fun _ h ↦ h)
    (fun i j k l p hi hj hk hl ↦ hcoc i j k l p ⟨⟨⟨hi, hj⟩, hk⟩, hl⟩)
  set b' : Ω → Ω → E → ℤ := fun x y ↦ Function.extend Subtype.val (b x y) 0
  have hext : ∀ x y (z : Ω), b' x y z = b x y z := fun x y z ↦
    Subtype.val_injective.extend_apply _ _ z
  refine ⟨Ω, fun x ↦ Subtype.val '' N x, τ, b', fun x ↦ hΩ.isOpenMap_subtypeVal _ (hNo x),
    ?_, fun x ↦ image_subset_iff.2 (hNτ x), fun x y ↦ ?_, ?_⟩
  · refine Subset.antisymm (iUnion_subset fun x ↦ Subtype.coe_image_subset _ _) fun z hz ↦ ?_
    exact mem_iUnion.2 ⟨⟨z, hz⟩, _, hxN _, rfl⟩
  · rw [← image_inter Subtype.val_injective, IsInducing.subtypeVal.continuousOn_image_iff]
    exact (hb x y).congr fun z _ ↦ hext x y z
  · rintro x y w _ ⟨⟨⟨z, hzx, rfl⟩, hy⟩, hw⟩
    rw [Subtype.val_injective.mem_set_image] at hy hw
    rw [hext, hext, hext]
    exact heq x y w z ⟨⟨hzx, hy⟩, hw⟩

/-- `H²(Ω, ℤ) = 0` if `Ω` is convex, for example a ball or a polydisc. -/
theorem cechH2Zero_of_convex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hc : Convex ℝ Ω) : CechH2Zero Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · intro ι U c _ _ _ _
    exact ⟨PEmpty, fun a ↦ a.elim, fun a ↦ a.elim, fun a ↦ a.elim, fun a ↦ a.elim,
      iUnion_of_empty _, fun a ↦ a.elim, fun a ↦ a.elim, fun a ↦ a.elim⟩
  · have := hc.contractibleSpace hne
    exact cechH2Zero_of_contractibleSpace

end Tesi.Cousin
