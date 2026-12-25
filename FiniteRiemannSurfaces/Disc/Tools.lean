/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs
public import FiniteRiemannSurfaces.Disc.Nodes
public import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma

/-!
# Multipliers and the equation `∂̄u = g` in the disc (blueprint M07)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

open OC (𝔻)

/-- The hyperbolic distances of the two libraries agree. -/
private theorem hypDist_eq_hyperbolicDist (z w : ℂ) :
    OC.hypDist z w = TauCeti.hyperbolicDist z w := by
  have h : ‖1 - conj w * z‖ = ‖1 - conj z * w‖ := by
    rw [← Complex.norm_conj (1 - conj w * z), map_sub, map_one, map_mul, Complex.conj_conj,
      mul_comm]
  rw [TauCeti.hyperbolicDist_def, OC.hypDist, OC.pseudoHyp,
    TauCeti.pseudoHyperbolicExpr_def, norm_div, h]

/-- The hyperbolic areas of the two libraries agree. -/
private theorem hypArea_eq_hyperbolicArea : OC.hypArea = hyperbolicArea := rfl

/-- A weight in the sense of the toolkit is one in the sense of `OC`. -/
private theorem toOCWeight {ψ : ℂ → ℝ} {μ : Measure ℂ} (h : IsSubharmonicWeight (ball 0 1) ψ μ) :
    OC.IsSubharmonicWeight 𝔻 ψ μ :=
  ⟨h.continuousOn, h.measure_lt_top, h.measure_compl, h.integral_mul_laplacian⟩

/-- If `μ ≤ b' · hypArea` then the mass radius of `lapNorm μ` is bounded from below by
`arsinh √(2 / b')`. -/
private theorem arsinh_le_massRadiusDisc_lapNorm {μ : Measure ℂ} {b' r₀ : ℝ} (hb'0 : 0 < b')
    (hup : μ ≤ ENNReal.ofReal b' • OC.hypArea) (hr₀ : 0 < r₀)
    (hmass : ∀ z ∈ 𝔻, 1 ≤ OC.lapNorm μ (OC.hypBall z r₀)) {z : ℂ} (hz : z ∈ 𝔻) :
    Real.arsinh (Real.sqrt (2 / b')) ≤ OC.massRadiusDisc (OC.lapNorm μ) z := by
  refine le_csInf ⟨r₀, hr₀, hmass z hz⟩ fun r ⟨hr, h1⟩ ↦ ?_
  have h2 : OC.lapNorm μ (OC.hypBall z r) ≤ ENNReal.ofReal (b' / 2 * Real.sinh r ^ 2) := by
    have h3 := hup (OC.hypBall z r)
    rw [smul_apply, OC.hypArea_hypBall hz hr.le, smul_eq_mul,
      ← ENNReal.ofReal_mul hb'0.le] at h3
    rw [OC.lapNorm, smul_apply, smul_eq_mul]
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h4 := ENNReal.one_le_ofReal.1 (h1.trans h2)
  have h5 : Real.sqrt (2 / b') ≤ Real.sinh r := by
    rw [Real.sqrt_le_left (Real.sinh_nonneg_iff.2 hr.le), div_le_iff₀ hb'0]
    linarith
  simpa using Real.arsinh_le_arsinh.2 h5

/-- If points of one colour are at distance at least `M / r` times the sum of their radii, and
the radii are at least `r`, then at most `n` other points are within distance `M` of a point,
where `n` is the number of colours. -/
private theorem card_le_of_separated_coloring {n : ℕ} {c : ℕ → ℂ} (hc : ∀ i, c i ∈ 𝔻)
    {ρ : ℂ → ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (hρ : ∀ z ∈ 𝔻, r ≤ ρ z) (col : ℕ → Fin n)
    (hcolor : ∀ i j, i ≠ j → col i = col j → M / r * (ρ (c i) + ρ (c j)) ≤ OC.hypDist (c i) (c j))
    (i : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≠ i ∧ OC.hypDist (c i) (c j) < M) : s.card ≤ n := by
  have hinj : Set.InjOn col s := by
    intro j hj j' hj' e
    by_contra hne
    have h1 := hcolor j j' hne e
    have h2 := OC.hypDist_triangle (hc j) (hc i) (hc j')
    rw [OC.hypDist_comm (c j) (c i)] at h2
    have h3 : M / r * (r + r) ≤ M / r * (ρ (c j) + ρ (c j')) :=
      mul_le_mul_of_nonneg_left (add_le_add (hρ _ (hc j)) (hρ _ (hc j'))) (by positivity)
    have h4 : M / r * (r + r) = M + M := by field_simp
    linarith [(hs j hj).2, (hs j' hj').2]
  have := Finset.card_le_card_of_injOn col (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) hinj
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- Twelve points on a small circle about the barycentre of each cell of mass twelve form a
system of nodes: they lie near the centre of the cell and have the same two first moments as the
cell. -/
private theorem isNodes_circleNode {ν : Measure ℂ} {A r : ℝ} {R : ℕ → Set ℂ} {c β : ℕ → ℂ}
    {τ : ℕ → ℝ} (hr : 0 < r) (hρ : ∀ z ∈ 𝔻, r ≤ OC.massRadiusDisc ν z) (hc : ∀ i, c i ∈ 𝔻)
    (hmass : ∀ i, ν (R i) = 12) (hβ : ∀ i, β i = (12 : ℂ)⁻¹ * ∫ ζ in R i, ζ ∂ν)
    (hβD : ∀ i, β i ∈ 𝔻) (hcβ : ∀ i, OC.hypDist (c i) (β i) ≤ A * OC.massRadiusDisc ν (c i))
    (hτ0 : ∀ i, 0 ≤ τ i) (hτ : ∀ i, τ i ≤ 1 / 6) :
    OC.IsNodes 𝔻 OC.hypDist (OC.massRadiusDisc ν) ν 12 (A + 1 / r) R c (fun _ ↦ 2)
      fun i ↦ (Multiset.range 12).map (Disc.circleNode (β i) (τ i)) := by
  have hmem : ∀ i l, Disc.circleNode (β i) (τ i) l ∈ 𝔻 ∧
      OC.hypDist (β i) (Disc.circleNode (β i) (τ i) l) ≤ 1 := fun i l ↦ by
    have h := Disc.circleNode_mem (hβD i) (hτ0 i) (hτ i) l
    exact ⟨h.1, h.2.trans (by linarith [hτ i])⟩
  refine ⟨fun i ↦ by simp, fun i w hw ↦ ?_, fun i w hw ↦ ?_, fun i j hj ↦ ?_⟩
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hw
    exact (hmem i l).1
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hw
    have h1 := OC.hypDist_triangle (hc i) (hβD i) (hmem i l).1
    have h2 : 1 ≤ 1 / r * OC.massRadiusDisc ν (c i) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr, one_mul]
      exact hρ _ (hc i)
    rw [add_mul]
    linarith [hcβ i, (hmem i l).2]
  · have hsum : (((Multiset.range 12).map (Disc.circleNode (β i) (τ i))).map (· ^ j)).sum =
        ∑ l ∈ Finset.range 12, Disc.circleNode (β i) (τ i) l ^ j := by
      rw [Multiset.map_map]
      rfl
    rw [hsum]
    have hj' : j = 0 ∨ j = 1 := by lia
    rcases hj' with rfl | rfl
    · have hreal : ν.real (R i) = 12 := by simp [Measure.real, hmass]
      simp [hreal]
    · simp only [pow_one]
      rw [Disc.sum_circleNode, hβ, mul_inv_cancel_left₀ (by norm_num)]

/-- A holomorphic function whose zeros are the nodes of a uniformly separated family, with the
multiplicity of the nodes, has simple and uniformly separated zeros. -/
private theorem simple_separated_zeros {h : ℂ → ℂ} {node : ℕ → ℕ → ℂ} {N : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hmem : ∀ i l, node i l ∈ 𝔻)
    (hsep : ∀ i j, ∀ l < N, ∀ k < N, (i, l) ≠ (j, k) → δ ≤ OC.hypDist (node i l) (node j k))
    (hzero : ∀ w ∈ 𝔻, h w = 0 → ∃ i, w ∈ (Multiset.range N).map (node i))
    (hord : ∀ w ∈ 𝔻, analyticOrderAt h w =
      OC.nodeCount (fun i ↦ (Multiset.range N).map (node i)) w) :
    (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → analyticOrderAt h w = 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, h w = 0 → h w' = 0 → w ≠ w' →
        δ ≤ TauCeti.hyperbolicDist w w' := by
  have hinj : ∀ i j, ∀ l < N, ∀ k < N, node i l = node j k → i = j ∧ l = k := by
    intro i j l hl k hk e
    by_contra hne
    have h1 := hsep i j l hl k hk (by rwa [Ne, Prod.mk.injEq])
    rw [e, (OC.hypDist_eq_zero_iff (hmem j k) (hmem j k)).2 rfl] at h1
    linarith
  have hnode : ∀ w ∈ 𝔻, h w = 0 → ∃ i, ∃ l < N, node i l = w := fun w hw h0 ↦ by
    obtain ⟨i, hi⟩ := hzero w hw h0
    obtain ⟨l, hl, e⟩ := Multiset.mem_map.1 hi
    exact ⟨i, l, Multiset.mem_range.1 hl, e⟩
  refine ⟨fun w hw h0 ↦ ?_, fun w hw w' hw' h0 h0' hne ↦ ?_⟩
  · obtain ⟨i, l, hl, rfl⟩ := hnode w hw h0
    have hnd : ((Multiset.range N).map (node i)).Nodup :=
      (Multiset.nodup_range N).map_on fun x hx y hy e ↦
        (hinj i i x (Multiset.mem_range.1 hx) y (Multiset.mem_range.1 hy) e).2
    have hcount : OC.nodeCount (fun i ↦ (Multiset.range N).map (node i)) (node i l) = 1 := by
      rw [OC.nodeCount, finsum_eq_single _ i]
      · exact Multiset.count_eq_one_of_mem hnd
          (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 hl))
      · intro j hj
        refine Multiset.count_eq_zero.2 fun hm ↦ ?_
        obtain ⟨k, hk, e⟩ := Multiset.mem_map.1 hm
        exact hj (hinj j i k (Multiset.mem_range.1 hk) l hl e).1
    rw [hord _ hw, hcount, Nat.cast_one]
  · obtain ⟨i, l, hl, rfl⟩ := hnode w hw h0
    obtain ⟨j, k, hk, rfl⟩ := hnode w' hw' h0'
    rw [← hypDist_eq_hyperbolicDist]
    refine hsep i j l hl k hk fun e ↦ hne ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl

/-- **Multiplier with separated zeros** (M07, C6). For a weight on the disc whose Laplacian is
comparable to the hyperbolic area there is a holomorphic `h` with `|h| ≤ C e^ψ`, comparable to
`e^ψ` away from its zeros, which are simple and uniformly separated. -/
theorem exists_multiplier_disc {a b : ℝ} (ha : 0 < a) :
    ∃ (δ C : ℝ) (c : ℝ → ℝ), 0 < δ ∧ 0 < C ∧ (∀ ε > 0, 0 < c ε) ∧
      ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
        ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ C * Real.exp (ψ z)) ∧
          (∀ ε > 0, ∀ z ∈ ball (0 : ℂ) 1,
            (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → ε ≤ TauCeti.hyperbolicDist z w) →
              c ε * Real.exp (ψ z) ≤ ‖h z‖) ∧
          (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → analyticOrderAt h w = 1) ∧
          ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, h w = 0 → h w' = 0 → w ≠ w' →
            δ ≤ TauCeti.hyperbolicDist w w' := by
  -- constants, depending only on `a` and `b`
  set b' := max b 1
  have hb'0 : 0 < b' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Cd : ℝ≥0 := b'.toNNReal * 16 / a.toNNReal
  set R₀ : ℝ := (2 * ⌈1 / (a * Real.pi)⌉₊ + 1) * 1
  have hR₀ : 0 < R₀ := by positivity
  set ρu : ℝ := 15 * R₀
  have hρu : 0 < ρu := by positivity
  set ρl : ℝ := Real.arsinh (Real.sqrt (2 / b'))
  have hρl : 0 < ρl := Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (by positivity))
  obtain ⟨η, A, hη, hA, hpart⟩ := OC.lemma4_disc_quant Cd ρu 12 (by norm_num)
  set K := A * ρu
  set M := 2 * K + 3
  have hM : 0 < M := by positivity
  set L := M / ρl
  obtain ⟨n₀, hcol⟩ := OC.exists_separated_coloring_disc Cd ρu η A L
  set n := n₀ + 1
  set B := A + 1 / ρl
  have hB : 0 ≤ B := by positivity
  obtain ⟨N, C, -, hC1, hmult⟩ :=
    OC.multiplier_of_nodes_disc Cd R₀ η A B (ρl / 2) 12 hη hA hB (by positivity) (by norm_num)
  obtain ⟨C₁, -, hcl⟩ := OC.claim1_disc_quant Cd R₀ 0
  have hC0 : (0 : ℝ≥0) < C := lt_of_lt_of_le one_pos hC1
  refine ⟨1 / (36 * (12 * n + 1)), (C : ℝ) ^ 2, fun ε ↦ (C : ℝ)⁻¹ * (ε / R₀) ^ N,
    by positivity, by positivity, fun ε hε ↦ by positivity, fun ψ μ hψ hlow hup ↦ ?_⟩
  have hup' : μ ≤ ENNReal.ofReal b' • OC.hypArea := by
    refine hup.trans (Measure.le_iff.2 fun s _ ↦ ?_)
    rw [smul_apply, smul_apply, hypArea_eq_hyperbolicArea]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  have hcls : OC.MeasClassDisc μ Cd R₀ := OC.measClassDisc_of_le_hypArea ha hlow hup'
  have hν : OC.MeasClassDisc (OC.lapNorm μ) Cd ρu := hcls.lapNorm
  set ν := OC.lapNorm μ
  -- bounds for the mass radius of `ν`
  have hρup : ∀ z ∈ 𝔻, OC.massRadiusDisc ν z ≤ ρu := fun z hz ↦
    OC.massRadiusDisc_le hρu (fun w hw ↦ (hν.mass w hw).le) hz
  have hρlow : ∀ z ∈ 𝔻, ρl ≤ OC.massRadiusDisc ν z := fun z hz ↦
    arsinh_le_massRadiusDisc_lapNorm hb'0 hup' hρu (fun w hw ↦ (hν.mass w hw).le) hz
  -- the cells, their barycentres, and the nodes
  obtain ⟨R, hR⟩ := hpart ν hν
  obtain ⟨c, hc⟩ := hR.exists_cells
  have hcD : ∀ i, c i ∈ 𝔻 := hc.center_mem'
  have hmass : ∀ i, ν (R i) = 12 := fun i ↦ by rw [hc.measure_eq]; norm_num
  have hcell : ∀ i, ∀ w ∈ R i, OC.hypDist (c i) w ≤ A * OC.massRadiusDisc ν (c i) := hc.subset
  set β : ℕ → ℂ := fun i ↦ (12 : ℂ)⁻¹ * ∫ ζ in R i, ζ ∂ν
  have hbary : ∀ i, β i ∈ 𝔻 ∧ OC.hypDist (c i) (β i) ≤ A * OC.massRadiusDisc ν (c i) :=
    fun i ↦ OC.barycentre_mem (hcD i) (hc.measurableSet i) (hc.subset_univ i) (hcell i)
      (hmass i)
  have hK : ∀ i, OC.hypDist (c i) (β i) ≤ K := fun i ↦
    (hbary i).2.trans (mul_le_mul_of_nonneg_left (hρup _ (hcD i)) hA.le)
  obtain ⟨col, hcolor⟩ := hcol ν 12 R c hν hc
  have hnear : ∀ i, ∀ s : Finset ℕ, (∀ j ∈ s, j ≠ i ∧ OC.hypDist (c i) (c j) < M) →
      s.card ≤ n := fun i s hs ↦
    (card_le_of_separated_coloring hcD hρl hM hρlow col hcolor i s hs).trans (Nat.le_succ n₀)
  obtain ⟨τ, hτ, hsep⟩ := Disc.exists_separated_circleNodes (n := n) (by lia) hcD
    (fun i ↦ (hbary i).1) hK le_rfl hnear
  set δ : ℝ := 1 / (36 * (12 * n + 1))
  have hδ0 : 0 < δ := by positivity
  set node : ℕ → ℕ → ℂ := fun i l ↦ Disc.circleNode (β i) (τ i) l
  have hτ0 : ∀ i, 0 ≤ τ i := fun i ↦ le_trans (by norm_num) (hτ i).1
  have hmem : ∀ i l, node i l ∈ 𝔻 := fun i l ↦
    (Disc.circleNode_mem (hbary i).1 (hτ0 i) (hτ i).2 l).1
  set Λ : ℕ → Multiset ℂ := fun i ↦ (Multiset.range 12).map (node i)
  have hnodes : OC.IsNodes 𝔻 OC.hypDist (OC.massRadiusDisc ν) ν 12 B R c (fun _ ↦ 2) Λ :=
    isNodes_circleNode hρl hρlow hcD hmass (fun _ ↦ rfl) (fun i ↦ (hbary i).1)
      (fun i ↦ (hbary i).2) hτ0 fun i ↦ (hτ i).2
  obtain ⟨h, hhol, hzero, hord, hbd⟩ := hmult ψ μ ⟨toOCWeight hψ, hcls⟩ R c (fun _ ↦ 2) Λ hc
    hnodes (fun _ ↦ le_rfl) (fun i hi ↦ absurd (hρlow _ (hcD i)) (by
      rw [not_le]
      exact lt_of_le_of_lt hi (by linarith)))
  have hρμ : ∀ z ∈ 𝔻, 0 < OC.massRadiusDisc μ z ∧ OC.massRadiusDisc μ z ≤ R₀ := fun z hz ↦
    ⟨(hcl μ hcls z hz z hz).1, (hcl μ hcls z hz z hz).2.1⟩
  obtain ⟨hsimple, hapart⟩ := simple_separated_zeros hδ0 hmem hsep
    (fun w hw h0 ↦ (hzero w hw).1 h0) hord
  refine ⟨h, hhol, fun z hz ↦ ?_, fun ε hε z hz hfar ↦ ?_, hsimple, hapart⟩
  · exact OC.Prop2.upper_of_bounds (hbd z hz).2.1 (hbd z hz).2.2
  · have hD : ENNReal.ofReal (ε / R₀ * OC.massRadiusDisc μ z) ≤
        OC.hypDistSet z {w | w ∈ 𝔻 ∧ h w = 0} := by
      refine le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ ((hfar w hw.1 hw.2).trans_eq (hypDist_eq_hyperbolicDist z w).symm)
      rw [div_mul_eq_mul_div, div_le_iff₀ hR₀]
      exact mul_le_mul_of_nonneg_left (hρμ z hz).2 hε.le
    exact OC.Prop2.lower_of_bounds (hρμ z hz).1 (by positivity) hC0 (norm_nonneg _) hD
      (hbd z hz).1

/-- **Finitely many multipliers** (M07, D1): at every point of the disc one of them is
comparable to `e^ψ`. -/
theorem exists_multipliers_disc {a b : ℝ} (ha : 0 < a) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧
      ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
        ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
        ∃ h : Fin n → ℂ → ℂ, (∀ j, DifferentiableOn ℂ (h j) (ball 0 1)) ∧
          (∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖h j z‖ ≤ C * Real.exp (ψ z)) ∧
          ∀ z ∈ ball (0 : ℂ) 1, ∃ j, C⁻¹ * Real.exp (ψ z) ≤ ‖h j z‖ := by
  obtain ⟨n, ε, C, -, hC, hall⟩ := OC.prop2_disc_unif (a := a) (b := b) ha
  refine ⟨n, C, hC, fun ψ μ hψ hlow hup ↦ ?_⟩
  obtain ⟨h, hh, hcov, hupper, hlower⟩ := hall ψ μ (toOCWeight hψ) hlow hup
  refine ⟨h, hh, hupper, fun z hz ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov z hz
  exact ⟨j, hlower j z hz hj⟩

/-- M07, D2 for smooth data and all exponents. -/
theorem dbar_smooth_disc {a b : ℝ} (ha : 0 < a) (m₁ : Measure ℂ)
    (hm : m₁ = (volume.restrict (ball 0 1)).withDensity
      fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2))) :
    ∃ C : ℝ≥0, ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
      ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
      ∀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1) →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ g z * ((1 - ‖z‖ ^ 2) * Real.exp (-ψ z) : ℝ)) p m₁ < ⊤) →
        ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, dbar u z = g z) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (fun z ↦ u z * (Real.exp (-ψ z) : ℝ)) p m₁ ≤
            C * eLpNorm (fun z ↦ g z * ((1 - ‖z‖ ^ 2) * Real.exp (-ψ z) : ℝ)) p m₁ := by
  subst hm
  obtain ⟨C, hC⟩ := OC.theorem2_uniform (b.toNNReal * 16 / a.toNNReal)
    ((2 * ⌈1 / (a * Real.pi)⌉₊ + 1) * 1) (by positivity)
  refine ⟨C, fun ψ μ hψ hlow hup g hg hfin ↦ ?_⟩
  have hcls := OC.measClassDisc_of_le_hypArea (b := b) ha hlow hup
  obtain ⟨u₀, hu₀w, hbound⟩ := hC ψ μ (toOCWeight hψ) hcls.doubling hcls.mass g
    (hg.continuousOn.aestronglyMeasurable measurableSet_ball) hfin
  have hu₀ : IsWeakDbarSol (ball 0 1) u₀ g := hu₀w
  obtain ⟨v, hv, hdv⟩ := isOpen_ball.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq
    (n := (⊤ : ℕ∞)) (by exact_mod_cast le_top) hg
  have hdv' : ∀ z ∈ ball (0 : ℂ) 1, dbar v z = g z := fun z hz ↦ by
    rw [dbar_eq_conjWirtingerDeriv, hdv z hz]
  have hv1 : ContDiffOn ℝ 1 v (ball 0 1) := hv.of_le (by exact_mod_cast le_top)
  have hwv := isWeakDbarSol_of_contDiffOn isOpen_ball hv1
  obtain ⟨H, hH, hae⟩ : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      (u₀ - v) =ᵐ[volume.restrict (ball 0 1)] H := by
    refine exists_differentiableOn_ae_eq_of_integral_mul_dbar_eq_zero isOpen_ball
      (hu₀.1.sub hwv.1) fun α hα hc hs ↦ ?_
    have h1 := hu₀.2.2 α hα hc hs
    have h2 := hwv.2.2 α hα hc hs
    have e : ∫ z, dbar v z * α z = ∫ z, g z * α z := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp only [hdv' z hz]
      · simp only [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h)), mul_zero]
    have hint : ∀ w : ℂ → ℂ, LocallyIntegrableOn w (ball 0 1) →
        Integrable (fun z ↦ w z * dbar α z) := fun w hw ↦
      integrable_mul_of_locallyIntegrableOn hw (continuous_dbar (hα.of_le (by
        exact_mod_cast le_top))) (hasCompactSupport_dbar hc) ((tsupport_dbar_subset α).trans hs)
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (hint u₀ hu₀.1) (hint v hwv.1), h1, h2, e, sub_self]
  have hHs : ContDiffOn ℝ (⊤ : ℕ∞) H (ball 0 1) :=
    ((hH.contDiffOn isOpen_ball (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ)
  refine ⟨v + H, hv.add hHs, fun z hz ↦ ?_, fun p hp ↦ ?_⟩
  · have hdv1 : DifferentiableAt ℝ v z :=
      (hv1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hdH : DifferentiableAt ℂ H z := hH.differentiableAt (isOpen_ball.mem_nhds hz)
    change dbar (fun w ↦ v w + H w) z = g z
    rw [dbar_add hdv1 (hdH.restrictScalars ℝ), hdv' z hz,
      (differentiableAt_iff_dbar_eq_zero (hdH.restrictScalars ℝ)).1 hdH, add_zero]
  · refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (hbound p hp)
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [hae] with z hz
    rw [Pi.sub_apply] at hz
    rw [Pi.add_apply, ← hz, add_sub_cancel]

/-- M07, D2: smooth solutions of `∂̄u = g` with a sup estimate. -/
theorem dbar_sup_disc {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
        ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
        ∀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1) → ∀ B : ℝ, 0 ≤ B →
          (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ * (1 - ‖z‖ ^ 2) ≤ B * Real.exp (ψ z)) →
          ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, dbar u z = g z) ∧
            ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ C * B * Real.exp (ψ z) := by
  obtain ⟨C, hC⟩ := dbar_smooth_disc (a := a) (b := b) ha _ rfl
  refine ⟨C + 1, by positivity, fun ψ μ hψ hlow hup g hg B hB hgB ↦ ?_⟩
  set m₁ : Measure ℂ := (volume.restrict (ball 0 1)).withDensity
    fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2))
  set F : ℂ → ℂ := fun z ↦ g z * ((1 - ‖z‖ ^ 2) * Real.exp (-ψ z) : ℝ)
  have hac : m₁ ≪ volume.restrict (ball (0 : ℂ) 1) := withDensity_absolutelyContinuous _ _
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (ball 0 1) → ∀ w : ℂ → ℝ,
      ContinuousOn w (ball 0 1) → AEStronglyMeasurable (fun z ↦ f z * (w z : ℂ)) m₁ :=
    fun f hf w hw ↦ ((hf.mul (Complex.continuous_ofReal.comp_continuousOn
      hw)).aestronglyMeasurable measurableSet_ball).mono_ac hac
  have hexp : ContinuousOn (fun z ↦ Real.exp (-ψ z)) (ball (0 : ℂ) 1) :=
    Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg
  have hF : eLpNorm F ∞ m₁ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top (hcont g hg.continuousOn
      (fun z ↦ (1 - ‖z‖ ^ 2) * Real.exp (-ψ z))
      ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul hexp))]
    refine eLpNormEssSup_le_of_ae_bound (hac.ae_le ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hE : 0 < 1 - ‖z‖ ^ 2 := OC.one_sub_normSq_pos hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hgB z hz
  obtain ⟨u, hu, hdu, hest⟩ := hC ψ μ hψ hlow hup g hg
    ⟨∞, le_top, hF.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨u, hu, hdu, fun z hz ↦ ?_⟩
  have h1 := (hest ∞ le_top).trans (mul_le_mul_right hF _)
  rw [eLpNorm_exponent_top (hcont u hu.continuousOn _ hexp)] at h1
  have h2 : ∀ᵐ z ∂m₁, ‖u z‖ * Real.exp (-ψ z) ≤ C * B := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z ↦ u z * (Real.exp (-ψ z) : ℂ)) (μ := m₁)]
      with w hw
    have h3 := hw.trans h1
    rwa [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hac' : volume.restrict (ball (0 : ℂ) 1) ≪ m₁ := by
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact (by fun_prop : Measurable
        fun z : ℂ ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2))).aemeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      have : 0 < 1 - ‖w‖ ^ 2 := OC.one_sub_normSq_pos hw
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
  have hle : ‖u z‖ * Real.exp (-ψ z) ≤ C * B := by
    by_contra hlt
    rw [not_le] at hlt
    have hopen := (hu.continuousOn.norm.mul hexp).isOpen_inter_preimage isOpen_ball
      (isOpen_Ioi (a := (C : ℝ) * B))
    have h4 : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) 1)), ‖u w‖ * Real.exp (-ψ w) ≤ C * B :=
      hac'.ae_le h2
    rw [ae_restrict_iff' measurableSet_ball] at h4
    refine (hopen.measure_pos volume ⟨z, hz, hlt⟩).ne'
      (measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 h4))
    exact fun h ↦ absurd (h hw.1) (not_le.2 hw.2)
  calc ‖u z‖ = ‖u z‖ * Real.exp (-ψ z) * Real.exp (ψ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ C * B * Real.exp (ψ z) := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ ≤ (C + 1) * B * Real.exp (ψ z) := by gcongr; simp


end FRS
