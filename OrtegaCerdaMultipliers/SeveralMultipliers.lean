/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaMultipliers.Multiplier.Theorem4

/-!
# M09 (SeveralMultipliers) — Proposition 2: several multipliers with disjoint exceptional sets

See `blueprint/M09_SeveralMultipliers.md`.  **Status: complete**, relying on the upstream
interface (M03: `claim1_*_quant`, `measure_*_massRadius_quant`, `massRadius*_lapNorm_quant`,
`MeasClass*.lapNorm`; M05: `lemma4_*_quant`; M08: `IsMassPartition.exists_cells`,
`exists_nodes_*`, `multiplier_of_nodes_*`; M01: `hypArea_hypBall`).  The comparator statements
`prop2_disc`, `prop2_plane` (verbatim from `comparator/statements.lean`, which now contain the
Theorem-4 bounds for each multiplier) and the forms `prop2_*_full` consumed by M11/M12 are proved
from `prop2_*_quant`.

Proof outline (blueprint §3): greedy colouring of the bounded-degree conflict graph of the cells
(`exists_coloring_nat`; the degree bound counts disjoint cells of mass `N ≥ 1` inside a ball of
radius `≃ ρ(c_i)`, `Prop2.sepColoring_generic`); for each colour, the M08 multiplier with the
alternative nodes on the cells of that colour and their neighbours (`colorSel`); the key
separation lemma `nodes_far_of_color_*` (`Prop2.nodesFar_generic`, one proof for both
geometries); the two-sided bound on the good set from `Thm4Bounds*`.  Helpers live in `OC.Prop2`.

Reconciliation: the former `prop2_*_strong` coincide with the comparator `prop2_*` (up to the order
of the existential binders) and are dropped; the former weak `prop2_*` are corollaries of
`prop2_*_full`.  `exists_measurable_partition` is moved here from M11.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OC

namespace Prop2

/-- A free colour for vertex `i`, given the colours `g` of the earlier vertices. -/
theorem exists_free_colour (adj : ℕ → ℕ → Prop) (D : ℕ) (hdeg : ∀ i, {j | adj i j}.encard ≤ D)
    (i : ℕ) (g : ℕ → Fin (D + 1)) :
    ∃ c : Fin (D + 1), ∀ j < i, adj i j → g j ≠ c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((Finset.range i).filter (adj i ·)).image g) (t := Finset.univ) (by
      refine (Finset.card_image_le).trans_lt ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : (((Finset.range i).filter (adj i ·) : Finset ℕ) : Set ℕ).encard ≤ D :=
        (Set.encard_le_encard fun j hj ↦ by simpa using (Finset.mem_filter.1 hj).2).trans (hdeg i)
      rw [Set.encard_coe_eq_coe_finsetCard] at h1
      exact Nat.lt_succ_of_le (by exact_mod_cast h1))
  refine ⟨c, fun j hj hadj hgc ↦ hc ?_⟩
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hadj⟩, hgc⟩

/-- The greedy colouring. -/
def greedy (adj : ℕ → ℕ → Prop) (D : ℕ) (hdeg : ∀ i, {j | adj i j}.encard ≤ D) :
    ℕ → Fin (D + 1) :=
  Nat.strongRec fun i prev ↦ Classical.choose
    (exists_free_colour adj D hdeg i fun j ↦ if h : j < i then prev j h else 0)

theorem greedy_spec (adj : ℕ → ℕ → Prop) (D : ℕ) (hdeg : ∀ i, {j | adj i j}.encard ≤ D)
    (i : ℕ) : ∀ j < i, adj i j → greedy adj D hdeg j ≠ greedy adj D hdeg i := by
  intro j hj hadj
  have hspec := Classical.choose_spec (exists_free_colour adj D hdeg i
    fun j ↦ if j < i then greedy adj D hdeg j else 0) j hj hadj
  simp only [hj, ↓reduceIte] at hspec
  convert hspec using 1
  rw [greedy, Nat.strongRec_eq]
  rfl

end Prop2

/-- Greedy colouring of a symmetric graph on `ℕ` of degree `≤ D`. -/
theorem exists_coloring_nat (adj : ℕ → ℕ → Prop) (hsymm : ∀ i j, adj i j → adj j i) (D : ℕ)
    (hdeg : ∀ i, {j | adj i j}.encard ≤ D) :
    ∃ col : ℕ → Fin (D + 1), ∀ i j, i ≠ j → adj i j → col i ≠ col j := by
  refine ⟨Prop2.greedy adj D hdeg, fun i j hij hadj ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact Prop2.greedy_spec adj D hdeg j i h (hsymm i j hadj)
  · exact (Prop2.greedy_spec adj D hdeg i j h hadj).symm

namespace Prop2

/-- Bounded degree from a uniform bound on finite neighbourhoods. -/
theorem encard_le_of_finset {S : Set ℕ} {D : ℕ}
    (h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ S → F.card ≤ D) : S.encard ≤ D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have htf : t.Finite := Set.finite_of_encard_eq_coe htc
  have hF := h htf.toFinset (by simpa using hts)
  have : (htf.toFinset.card : ℕ∞) = D + 1 := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, htc]
  have : htf.toFinset.card = D + 1 := by exact_mod_cast this
  omega

/-- Generic separated colouring. -/
theorem sepColoring_generic {Ω : Set ℂ} {d : ℂ → ℂ → ℝ} {ρ : ℂ → ℝ} {ν : Measure ℂ} {N : ℕ}
    {A L CL : ℝ} {R : ℕ → Set ℂ} {c : ℕ → ℂ} (Cm : ℝ≥0)
    (hRm : ∀ i, MeasurableSet (R i)) (hdisj : Pairwise (Function.onFun Disjoint R))
    (hRN : ∀ i, ν (R i) = N) (hN : 1 ≤ N) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hsymm : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x)
    (htri : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z)
    (hcl : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ (2 * L) * max (ρ x) (ρ y) → ρ x ≤ CL * ρ y)
    (hRΩ : ∀ i, R i ⊆ Ω) (hcR : ∀ i, c i ∈ R i) (hsub : ∀ i, ∀ w ∈ R i, d (c i) w ≤ A * ρ (c i))
    (hmass : ∀ i, ν {w | w ∈ Ω ∧ d (c i) w < (L + (L + A) * CL) * ρ (c i)} ≤ Cm) :
    ∃ col : ℕ → Fin (⌊(Cm : ℝ)⌋₊ + 1), ∀ i j, i ≠ j → col i = col j →
      L * (ρ (c i) + ρ (c j)) ≤ d (c i) (c j) := by
  classical
  have hcΩ : ∀ k, c k ∈ Ω := fun k ↦ hRΩ k (hcR k)
  set adj : ℕ → ℕ → Prop := fun i j ↦ i ≠ j ∧ d (c i) (c j) < L * (ρ (c i) + ρ (c j))
  have hsymm' : ∀ i j, adj i j → adj j i := fun i j ⟨hij, h⟩ ↦
    ⟨hij.symm, by rw [hsymm _ (hcΩ j) _ (hcΩ i), add_comm]; exact h⟩
  have hdeg : ∀ i, {j | adj i j}.encard ≤ ⌊(Cm : ℝ)⌋₊ := by
    intro i
    apply encard_le_of_finset
    intro F hF
    have hsubF : (⋃ j ∈ F, R j) ⊆
        {w | w ∈ Ω ∧ d (c i) w < (L + (L + A) * CL) * ρ (c i)} := by
      intro w hw
      simp only [mem_iUnion] at hw
      obtain ⟨j, hjF, hwj⟩ := hw
      obtain ⟨-, hij⟩ := hF hjF
      have hji : ρ (c j) ≤ CL * ρ (c i) := by
        apply hcl _ (hcΩ j) _ (hcΩ i)
        rw [hsymm _ (hcΩ j) _ (hcΩ i)]
        have h1 : L * ρ (c i) ≤ L * max (ρ (c j)) (ρ (c i)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hL
        have h2 : L * ρ (c j) ≤ L * max (ρ (c j)) (ρ (c i)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hL
        linarith only [hij, h1, h2]
      refine ⟨hRΩ j hwj, ?_⟩
      have h1 := htri _ (hcΩ i) _ (hcΩ j) _ (hRΩ j hwj)
      have h2 := hsub j w hwj
      have h3 : (L + A) * ρ (c j) ≤ (L + A) * (CL * ρ (c i)) :=
        mul_le_mul_of_nonneg_left hji (by linarith)
      linarith only [h1, h2, h3, hij]
    have hmeas := (measure_mono hsubF).trans (hmass i)
    rw [measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk) (fun j _ ↦ hRm j)] at hmeas
    simp only [hRN, Finset.sum_const, nsmul_eq_mul] at hmeas
    have : ((F.card : ℝ≥0) : ℝ≥0∞) ≤ Cm := by
      refine le_trans ?_ hmeas
      rw [ENNReal.coe_natCast]
      calc (F.card : ℝ≥0∞) = F.card * 1 := (mul_one _).symm
        _ ≤ F.card * N := by gcongr; exact_mod_cast hN
    rw [ENNReal.coe_le_coe] at this
    exact Nat.le_floor (by exact_mod_cast this)
  obtain ⟨col, hcol⟩ := exists_coloring_nat adj hsymm' _ hdeg
  refine ⟨col, fun i j hij hcij ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hcol i j hij ⟨hij, hlt⟩ hcij

end Prop2

namespace Prop2

/-- Cells of a measure in the class have positive mass (plane). -/
theorem one_le_N_plane {ν : Measure ℂ} {Cd : ℝ≥0} {R₀ : ℝ} {N : ℕ} {η A : ℝ} {R : ℕ → Set ℂ}
    {c : ℕ → ℂ} (hν : MeasClassPlane ν Cd R₀)
    (hC : IsCells univ dist (massRadius ν) ν N η A R c) : 1 ≤ N := by
  by_contra h
  have hN0 : N = 0 := by omega
  have h1 := hν.mass 0
  have h2 : ν univ = 0 := by
    rw [← hC.iUnion_eq]
    exact measure_iUnion_null fun i ↦ by rw [hC.measure_eq, hN0]; simp
  rw [measure_mono_null (subset_univ _) h2] at h1
  simp at h1

/-- Cells of a measure in the class have positive mass (disc). -/
theorem one_le_N_disc {ν : Measure ℂ} {Cd : ℝ≥0} {R₀ : ℝ} {N : ℕ} {η A : ℝ} {R : ℕ → Set ℂ}
    {c : ℕ → ℂ} (hν : MeasClassDisc ν Cd R₀)
    (hC : IsCells 𝔻 hypDist (massRadiusDisc ν) ν N η A R c) : 1 ≤ N := by
  by_contra h
  have hN0 : N = 0 := by omega
  have h1 := hν.mass 0 (mem_ball_self one_pos)
  have h2 : ν 𝔻 = 0 := by
    rw [← hC.iUnion_eq]
    exact measure_iUnion_null fun i ↦ by rw [hC.measure_eq, hN0]; simp
  rw [measure_mono_null (hypBall_subset_disc 0 R₀) h2] at h1
  simp at h1

end Prop2

/-- Separated colouring of the cells (plane): same colour ⟹ `L`-separated centres. -/
theorem exists_separated_coloring_plane (Cd : ℝ≥0) (R₀ η A L : ℝ) :
    ∃ n : ℕ, ∀ (ν : Measure ℂ) (N : ℕ) (R : ℕ → Set ℂ) (c : ℕ → ℂ),
      MeasClassPlane ν Cd R₀ → IsCells univ dist (massRadius ν) ν N η A R c →
      ∃ col : ℕ → Fin n, ∀ i j, i ≠ j → col i = col j →
        L * (massRadius ν (c i) + massRadius ν (c j)) ≤ dist (c i) (c j) := by
  set L' := max L 0
  set A' := max A 0
  obtain ⟨CL, -, hcl⟩ := claim1_plane_quant Cd R₀ (2 * L')
  obtain ⟨Cm, hCm⟩ := measure_ball_massRadius_quant Cd R₀ (L' + (L' + A') * CL)
  refine ⟨⌊(Cm : ℝ)⌋₊ + 1, fun ν N R c hν hC ↦ ?_⟩
  have hρ : ∀ x, 0 < massRadius ν x := fun x ↦ (hcl ν hν x x).1
  obtain ⟨col, hcol⟩ := Prop2.sepColoring_generic (Ω := univ) (d := dist) (ρ := massRadius ν)
    (L := L') (A := A') (CL := CL) Cm hC.measurableSet hC.pairwise_disjoint hC.measure_eq
    (Prop2.one_le_N_plane hν hC) (le_max_right _ _) (le_max_right _ _)
    (fun x _ y _ ↦ dist_comm x y) (fun x _ y _ z _ ↦ dist_triangle x y z)
    (fun x _ y _ ↦ (hcl ν hν x y).2.2) (fun _ ↦ subset_univ _) hC.center_mem
    (fun i w hw ↦ (hC.subset i w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ _).le))
    (fun i ↦ by
      convert hCm ν hν (c i) using 2
      ext w
      simp [mem_ball, dist_comm])
  refine ⟨col, fun i j hij hcij ↦ le_trans ?_ (hcol i j hij hcij)⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (hρ _).le (hρ _).le)

/-- Separated colouring of the cells (disc). -/
theorem exists_separated_coloring_disc (Cd : ℝ≥0) (R₀ η A L : ℝ) :
    ∃ n : ℕ, ∀ (ν : Measure ℂ) (N : ℕ) (R : ℕ → Set ℂ) (c : ℕ → ℂ),
      MeasClassDisc ν Cd R₀ → IsCells 𝔻 hypDist (massRadiusDisc ν) ν N η A R c →
      ∃ col : ℕ → Fin n, ∀ i j, i ≠ j → col i = col j →
        L * (massRadiusDisc ν (c i) + massRadiusDisc ν (c j)) ≤ hypDist (c i) (c j) := by
  set L' := max L 0
  set A' := max A 0
  obtain ⟨CL, -, hcl⟩ := claim1_disc_quant Cd R₀ (2 * L')
  obtain ⟨Cm, hCm⟩ := measure_hypBall_massRadius_quant Cd R₀ (L' + (L' + A') * CL)
  refine ⟨⌊(Cm : ℝ)⌋₊ + 1, fun ν N R c hν hC ↦ ?_⟩
  have hRΩ : ∀ i, R i ⊆ 𝔻 := fun i ↦ hC.iUnion_eq ▸ subset_iUnion R i
  have hcD : ∀ i, c i ∈ 𝔻 := fun i ↦ hRΩ i (hC.center_mem i)
  have hρ : ∀ x ∈ 𝔻, 0 < massRadiusDisc ν x := fun x hx ↦ (hcl ν hν x hx x hx).1
  obtain ⟨col, hcol⟩ := Prop2.sepColoring_generic (Ω := 𝔻) (d := hypDist)
    (ρ := massRadiusDisc ν) (L := L') (A := A') (CL := CL) Cm hC.measurableSet
    hC.pairwise_disjoint hC.measure_eq (Prop2.one_le_N_disc hν hC) (le_max_right _ _)
    (le_max_right _ _) (fun x _ y _ ↦ hypDist_comm x y)
    (fun x hx y hy z hz ↦ hypDist_triangle hx hy hz)
    (fun x hx y hy ↦ (hcl ν hν x hx y hy).2.2) hRΩ hC.center_mem
    (fun i w hw ↦ (hC.subset i w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ _ (hcD i)).le))
    (fun i ↦ hCm ν hν (c i) (hcD i))
  refine ⟨col, fun i j hij hcij ↦ le_trans ?_ (hcol i j hij hcij)⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg (hρ _ (hcD i)).le (hρ _ (hcD j)).le)

/-- The selection for colour `l`: cells of colour `l` and their `K`-neighbours. -/
def colorSel (d : ℂ → ℂ → ℝ) (ρ : ℂ → ℝ) (R : ℕ → Set ℂ) (c : ℕ → ℂ) {n : ℕ}
    (col : ℕ → Fin n) (K : ℝ) (l : Fin n) (j : ℕ) : Prop :=
  ∃ k, col k = l ∧ (j = k ∨ ∃ z ∈ R k, d z (c j) < K * ρ (c j))

namespace Prop2

/-- The constant `P = C1 (Bl+2) C2 CA` of `nodesFar_generic` dominates each of its factors. -/
theorem nodesFar_const_bounds {Bl C1 C2 CA : ℝ} (hBl : 0 ≤ Bl) (hC1 : 1 ≤ C1) (hCA : 1 ≤ CA)
    (hC2 : 1 ≤ C2) :
    0 < C1 * (Bl + 2) * C2 * CA ∧ C1 ≤ C1 * (Bl + 2) * C2 * CA ∧
      Bl + 2 ≤ C1 * (Bl + 2) * C2 * CA ∧ C2 * CA ≤ C1 * (Bl + 2) * C2 * CA ∧
      CA ≤ C1 * (Bl + 2) * C2 * CA := by
  set P := C1 * (Bl + 2) * C2 * CA with hP
  have hC2CA : 1 ≤ C2 * CA := one_le_mul_of_one_le_of_one_le hC2 hCA
  have hP0 : 0 < P := by positivity
  have hPC1 : C1 ≤ P := by
    have : 1 ≤ (Bl + 2) * C2 * CA := by nlinarith
    calc C1 = C1 * 1 := (mul_one _).symm
      _ ≤ C1 * ((Bl + 2) * C2 * CA) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = P := by rw [hP]; ring
  have hPBl : Bl + 2 ≤ P := by
    have : 1 ≤ C1 * C2 * CA := by nlinarith
    calc Bl + 2 = (Bl + 2) * 1 := (mul_one _).symm
      _ ≤ (Bl + 2) * (C1 * C2 * CA) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = P := by rw [hP]; ring
  have hPC : C2 * CA ≤ P := by
    have : 1 ≤ C1 * (Bl + 2) := by nlinarith
    calc C2 * CA = 1 * (C2 * CA) := (one_mul _).symm
      _ ≤ (C1 * (Bl + 2)) * (C2 * CA) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = P := by rw [hP]; ring
  exact ⟨hP0, hPC1, hPBl, hPC, le_trans (by nlinarith) hPC⟩

/-- Separation when the cell `j` is not selected: `ρ z ≤ P d(z, w)`. -/
theorem nodesFar_unselected {Ω : Set ℂ} {d : ℂ → ℂ → ℝ} {ρ : ℂ → ℝ} {z y w : ℂ}
    {Bl C1 P : ℝ} (hBl : 0 ≤ Bl) (hC1 : 1 ≤ C1) (hPC1 : C1 ≤ P) (hPBl : Bl + 2 ≤ P)
    (hsymm : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x)
    (htri : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z)
    (hcl1 : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ 1 * max (ρ x) (ρ y) → ρ x ≤ C1 * ρ y)
    (hzΩ : z ∈ Ω) (hyΩ : y ∈ Ω) (hwΩ : w ∈ Ω) (hρz : 0 < ρ z) (hρy : 0 < ρ y)
    (hzy : (Bl + 2) * ρ y ≤ d z y) (hyw : d y w ≤ Bl * ρ y) : ρ z ≤ P * d z w := by
  have htr' := htri z hzΩ w hwΩ y hyΩ
  rw [hsymm w hwΩ y hyΩ] at htr'
  have hdzw : 2 * ρ y ≤ d z w := by linarith
  have h0 : 0 ≤ d z w := le_trans (by linarith : (0 : ℝ) ≤ 2 * ρ y) hdzw
  by_cases hcase : d z y ≤ 1 * max (ρ z) (ρ y)
  · have := hcl1 z hzΩ y hyΩ hcase
    calc ρ z ≤ C1 * ρ y := this
      _ ≤ C1 * d z w := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ P * d z w := mul_le_mul_of_nonneg_right hPC1 h0
  · push Not at hcase
    have hlt : ρ z < d z y := lt_of_le_of_lt (by simp) hcase
    have h1 : Bl * ((Bl + 2) * ρ y) ≤ Bl * d z y := mul_le_mul_of_nonneg_left hzy hBl
    have h3 : (Bl + 2) * (d z y - Bl * ρ y) ≤ (Bl + 2) * d z w :=
      mul_le_mul_of_nonneg_left (by linarith only [htr', hyw]) (by linarith only [hBl])
    have h2 : 2 * ρ z ≤ (Bl + 2) * d z w := by linarith only [h1, h3, hlt]
    calc ρ z ≤ (Bl + 2) * d z w := by linarith only [h2, hρz]
      _ ≤ P * d z w := mul_le_mul_of_nonneg_right hPBl h0

/-- Separation when `j` is a neighbour of the cell `k` containing `z`. -/
theorem nodesFar_neighbour {Ω : Set ℂ} {d : ℂ → ℂ → ℝ} {ρ : ℂ → ℝ} {z z' ck cj w : ℂ}
    {A Bl Bk C2 CA P : ℝ} (hA : 0 ≤ A) (hBl : 0 ≤ Bl) (hBk2 : 2 * A * C2 + Bl + 3 ≤ Bk)
    (hC2 : 1 ≤ C2) (hCA : 1 ≤ CA) (hPC : C2 * CA ≤ P)
    (hsymm : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x)
    (htri : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z)
    (hzΩ : z ∈ Ω) (hz'Ω : z' ∈ Ω) (hckΩ : ck ∈ Ω) (hcjΩ : cj ∈ Ω) (hwΩ : w ∈ Ω)
    (hρj : 0 < ρ cj)
    (hcl2 : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ (A + Bl + 2) * max (ρ x) (ρ y) → ρ x ≤ C2 * ρ y)
    (hdzk : d z ck ≤ A * ρ ck) (hdz'k : d ck z' ≤ A * ρ ck) (hzi : ρ z ≤ CA * ρ ck)
    (hz'j : d z' cj < (Bl + 2) * ρ cj) (hwlo : Bk * ρ cj ≤ d cj w) : ρ z ≤ P * d z w := by
  have hC2CA : 1 ≤ C2 * CA := one_le_mul_of_one_le_of_one_le hC2 hCA
  have hdij : d ck cj ≤ (A + Bl + 2) * max (ρ ck) (ρ cj) := by
    have h1 := htri ck hckΩ z' hz'Ω cj hcjΩ
    have h3 : A * ρ ck ≤ A * max (ρ ck) (ρ cj) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hA
    have h4 : (Bl + 2) * ρ cj ≤ (Bl + 2) * max (ρ ck) (ρ cj) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    linarith
  have hkj : ρ ck ≤ C2 * ρ cj := hcl2 _ hckΩ _ hcjΩ hdij
  have hdzj : d z cj ≤ (2 * A * C2 + Bl + 2) * ρ cj := by
    have h1 := htri z hzΩ ck hckΩ cj hcjΩ
    have h1' := htri ck hckΩ z' hz'Ω cj hcjΩ
    have h3 : A * ρ ck ≤ A * (C2 * ρ cj) := mul_le_mul_of_nonneg_left hkj hA
    linarith
  have hjw : ρ cj ≤ d z w := by
    have h1 := htri cj hcjΩ z hzΩ w hwΩ
    rw [hsymm _ hcjΩ _ hzΩ] at h1
    have h2 : (2 * A * C2 + Bl + 3) * ρ cj ≤ Bk * ρ cj :=
      mul_le_mul_of_nonneg_right hBk2 hρj.le
    linarith
  have h0 : 0 ≤ d z w := hρj.le.trans hjw
  calc ρ z ≤ CA * ρ ck := hzi
    _ ≤ CA * (C2 * ρ cj) := mul_le_mul_of_nonneg_left hkj (by linarith)
    _ = (C2 * CA) * ρ cj := by ring
    _ ≤ (C2 * CA) * d z w := mul_le_mul_of_nonneg_left hjw (by linarith)
    _ ≤ P * d z w := mul_le_mul_of_nonneg_right hPC h0

/-- A node of a selected cell `j` lies within `L' ρ(c k)` of the centre `c k` of the cell
through which `j` was selected. -/
theorem nodesFar_kw {Ω : Set ℂ} {d : ℂ → ℂ → ℝ} {ρ : ℂ → ℝ} {ck cj w : ℂ}
    {A Bl Bk' C2 : ℝ} (hA : 0 ≤ A) (hBl : 0 ≤ Bl) (hC2 : 1 ≤ C2)
    (hsymm : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x)
    (htri : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z)
    (hcl2 : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ (A + Bl + 2) * max (ρ x) (ρ y) → ρ x ≤ C2 * ρ y)
    (hckΩ : ck ∈ Ω) (hcjΩ : cj ∈ Ω) (hwΩ : w ∈ Ω) (hρj : 0 < ρ cj)
    (hjk : cj = ck ∨ ∃ z' ∈ Ω, d ck z' ≤ A * ρ ck ∧ d z' cj < (Bl + 2) * ρ cj)
    (hwhi : d cj w ≤ Bk' * ρ cj) :
    d ck w ≤ (A + (Bl + 2 + max Bk' 0) * C2) * ρ ck := by
  have hBk'0 : 0 ≤ max Bk' 0 := le_max_right _ _
  rcases hjk with rfl | ⟨z', hz'Ω, hz', hz'j⟩
  · have h1 : Bk' * ρ cj ≤ max Bk' 0 * ρ cj :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hρj.le
    have h2 : max Bk' 0 ≤ A + (Bl + 2 + max Bk' 0) * C2 := by
      have : max Bk' 0 ≤ max Bk' 0 * C2 := le_mul_of_one_le_right hBk'0 hC2
      nlinarith
    nlinarith
  · have hdkj : d cj ck ≤ (A + Bl + 2) * max (ρ cj) (ρ ck) := by
      rw [hsymm _ hcjΩ _ hckΩ]
      have h1 := htri ck hckΩ z' hz'Ω cj hcjΩ
      have h3 : A * ρ ck ≤ A * max (ρ cj) (ρ ck) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hA
      have h4 : (Bl + 2) * ρ cj ≤ (Bl + 2) * max (ρ cj) (ρ ck) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      linarith
    have hjk' : ρ cj ≤ C2 * ρ ck := hcl2 _ hcjΩ _ hckΩ hdkj
    have h1 := htri ck hckΩ cj hcjΩ w hwΩ
    have h1' := htri ck hckΩ z' hz'Ω cj hcjΩ
    have h3 : Bk' * ρ cj ≤ max Bk' 0 * ρ cj :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hρj.le
    have h4 : (Bl + 2 + max Bk' 0) * ρ cj ≤ (Bl + 2 + max Bk' 0) * (C2 * ρ ck) :=
      mul_le_mul_of_nonneg_left hjk' (by linarith)
    linarith

theorem nodesFar_generic {Ω : Set ℂ} {d : ℂ → ℂ → ℝ} {ρ : ℂ → ℝ} {R : ℕ → Set ℂ} {c : ℕ → ℂ}
    {n : ℕ} {col : ℕ → Fin n} {l : Fin n} {Λ : ℕ → Multiset ℂ}
    {A Bl Bk Bk' L C1 CA C2 : ℝ}
    (hA : 0 ≤ A) (hBl : 0 ≤ Bl) (hC1 : 1 ≤ C1) (hCA : 1 ≤ CA) (hC2 : 1 ≤ C2)
    (hBk1 : A + 1 ≤ Bk) (hBk2 : 2 * A * C2 + Bl + 3 ≤ Bk)
    (hL1 : A + 1 ≤ L) (hL2 : A + (Bl + 2 + max Bk' 0) * C2 ≤ L)
    (hsymm : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x)
    (htri : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z)
    (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (hcl1 : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ 1 * max (ρ x) (ρ y) → ρ x ≤ C1 * ρ y)
    (hclA : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ A * max (ρ x) (ρ y) → ρ x ≤ CA * ρ y)
    (hcl2 : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ (A + Bl + 2) * max (ρ x) (ρ y) → ρ x ≤ C2 * ρ y)
    (hRΩ : ∀ i, R i ⊆ Ω) (hcR : ∀ i, c i ∈ R i) (hsub : ∀ i, ∀ w ∈ R i, d (c i) w ≤ A * ρ (c i))
    (hΛΩ : ∀ j, ∀ w ∈ Λ j, w ∈ Ω)
    (hsep : ∀ i j, i ≠ j → col i = col j → L * (ρ (c i) + ρ (c j)) ≤ d (c i) (c j))
    (hns : ∀ j, ¬ colorSel d ρ R c col (Bl + 2) l j → ∀ w ∈ Λ j, d (c j) w ≤ Bl * ρ (c j))
    (hs : ∀ j, colorSel d ρ R c col (Bl + 2) l j →
      ∀ w ∈ Λ j, Bk * ρ (c j) ≤ d (c j) w ∧ d (c j) w ≤ Bk' * ρ (c j)) :
    ∀ i, col i = l → ∀ z ∈ R i, ∀ j, ∀ w ∈ Λ j,
      (C1 * (Bl + 2) * C2 * CA)⁻¹ * ρ z ≤ d z w := by
  intro i hi z hz j w hw
  have hcΩ : ∀ k, c k ∈ Ω := fun k ↦ hRΩ k (hcR k)
  have hzΩ : z ∈ Ω := hRΩ i hz
  have hwΩ : w ∈ Ω := hΛΩ j w hw
  obtain ⟨hP0, hPC1, hPBl, hPC, hPA⟩ := nodesFar_const_bounds hBl hC1 hCA hC2
  set P := C1 * (Bl + 2) * C2 * CA
  have hρz := hρ z hzΩ
  have hρi := hρ (c i) (hcΩ i)
  have hρj := hρ (c j) (hcΩ j)
  -- it suffices to show `ρ z ≤ P * d z w`
  suffices hsuff : ρ z ≤ P * d z w by
    rw [inv_mul_le_iff₀ hP0]; exact hsuff
  -- `ρ z ≤ CA ρ_i`
  have hdzi : d z (c i) ≤ A * ρ (c i) := by
    rw [hsymm _ hzΩ _ (hcΩ i)]; exact hsub i z hz
  have hzi : ρ z ≤ CA * ρ (c i) :=
    hclA z hzΩ (c i) (hcΩ i) (hdzi.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hA))
  -- generic conclusion from `ρ_i ≤ d z w`
  have hfromi : ρ (c i) ≤ d z w → ρ z ≤ P * d z w := fun h ↦ by
    have : 0 ≤ d z w := hρi.le.trans h
    calc ρ z ≤ CA * ρ (c i) := hzi
      _ ≤ CA * d z w := mul_le_mul_of_nonneg_left h (by linarith)
      _ ≤ P * d z w := mul_le_mul_of_nonneg_right hPA this
  by_cases hsel : colorSel d ρ R c col (Bl + 2) l j
  · obtain ⟨hwlo, hwhi⟩ := hs j hsel w hw
    obtain ⟨k, hk, hjk⟩ := hsel
    by_cases hki : k = i
    · subst hki
      rcases hjk with rfl | ⟨z', hz', hz'j⟩
      · -- Case 2: `j = i`
        apply hfromi
        have h1 := htri (c j) (hcΩ j) z hzΩ w hwΩ
        have h2 := hsub j z hz
        nlinarith
      · -- Case 3: `j` is a neighbour of `i`
        exact nodesFar_neighbour hA hBl hBk2 hC2 hCA hPC hsymm htri hzΩ (hRΩ k hz') (hcΩ k)
          (hcΩ j) hwΩ hρj hcl2 hdzi (hsub k z' hz') hzi hz'j hwlo
    · -- Case 4: `j` selected through another cell `k` of colour `l`
      apply hfromi
      have hρk := hρ (c k) (hcΩ k)
      have hsepik := hsep i k (Ne.symm hki) (hi.trans hk.symm)
      have hkw := nodesFar_kw hA hBl hC2 hsymm htri hcl2 (hcΩ k) (hcΩ j) hwΩ hρj
        (by
          rcases hjk with rfl | ⟨z', hz', hz'j⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨z', hRΩ k hz', hsub k z' hz', hz'j⟩) hwhi
      have h1 := htri (c i) (hcΩ i) z hzΩ (c k) (hcΩ k)
      have h2 := htri z hzΩ w hwΩ (c k) (hcΩ k)
      rw [hsymm w hwΩ (c k) (hcΩ k)] at h2
      have h3 := hsub i z hz
      have h4 : (A + 1) * ρ (c i) ≤ L * ρ (c i) := mul_le_mul_of_nonneg_right hL1 hρi.le
      have h5 : (A + (Bl + 2 + max Bk' 0) * C2) * ρ (c k) ≤ L * ρ (c k) :=
        mul_le_mul_of_nonneg_right hL2 hρk.le
      linarith
  · -- Case 1: `j` not selected
    have hnot : ¬ (j = i ∨ ∃ z' ∈ R i, d z' (c j) < (Bl + 2) * ρ (c j)) :=
      fun h ↦ hsel ⟨i, hi, h⟩
    push Not at hnot
    exact nodesFar_unselected hBl hC1 hPC1 hPBl hsymm htri hcl1 hzΩ (hcΩ j) hwΩ hρz hρj
      (hnot.2 z hz) (hns j hsel w hw)

end Prop2

/-- Key separation lemma (plane): for `z` in a cell of colour `l`, every node of the colour-`l`
configuration is at distance `≥ c₅ ρ(z)`.  `Bl`: spread of the ordinary nodes; selected cells
carry nodes in the annulus `[Bk, Bk'] · ρ(c j)`. -/
theorem nodes_far_of_color_plane (Cd : ℝ≥0) (R₀ η A Bl : ℝ) (hA : 0 < A)
    (hBl : 0 ≤ Bl) :
    ∃ Bk₀ : ℝ, ∀ Bk Bk' : ℝ, Bk₀ ≤ Bk → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ c₅ : ℝ, 0 < c₅ ∧
      ∀ (ν : Measure ℂ) (N : ℕ) (R : ℕ → Set ℂ) (c : ℕ → ℂ) {n : ℕ} (col : ℕ → Fin n)
        (l : Fin n) (Λ : ℕ → Multiset ℂ),
      MeasClassPlane ν Cd R₀ → IsCells univ dist (massRadius ν) ν N η A R c →
      (∀ i j, i ≠ j → col i = col j →
        L * (massRadius ν (c i) + massRadius ν (c j)) ≤ dist (c i) (c j)) →
      (∀ j, ¬ colorSel dist (massRadius ν) R c col (Bl + 2) l j →
        ∀ w ∈ Λ j, dist (c j) w ≤ Bl * massRadius ν (c j)) →
      (∀ j, colorSel dist (massRadius ν) R c col (Bl + 2) l j →
        ∀ w ∈ Λ j, Bk * massRadius ν (c j) ≤ dist (c j) w ∧
          dist (c j) w ≤ Bk' * massRadius ν (c j)) →
      ∀ i, col i = l → ∀ z ∈ R i, ∀ j, ∀ w ∈ Λ j, c₅ * massRadius ν z ≤ dist z w := by
  obtain ⟨C1, hC1, hcl1⟩ := claim1_plane_quant Cd R₀ 1
  obtain ⟨CA, hCA, hclA⟩ := claim1_plane_quant Cd R₀ A
  obtain ⟨C2, hC2, hcl2⟩ := claim1_plane_quant Cd R₀ (A + Bl + 2)
  refine ⟨max (A + 1) (2 * A * C2 + Bl + 3), fun Bk Bk' hBk ↦
    ⟨max (A + 1) (A + (Bl + 2 + max Bk' 0) * C2), fun L hL ↦
      ⟨(C1 * (Bl + 2) * C2 * CA)⁻¹, by positivity, ?_⟩⟩⟩
  intro ν N R c n col l Λ hν hC hsep hns hs
  exact Prop2.nodesFar_generic (Ω := univ) hA.le hBl hC1 hCA hC2 (le_of_max_le_left hBk)
    (le_of_max_le_right hBk) (le_of_max_le_left hL) (le_of_max_le_right hL)
    (fun x _ y _ ↦ dist_comm x y) (fun x _ y _ z _ ↦ dist_triangle x y z)
    (fun x _ ↦ (hcl1 ν hν x x).1) (fun x _ y _ ↦ (hcl1 ν hν x y).2.2)
    (fun x _ y _ ↦ (hclA ν hν x y).2.2) (fun x _ y _ ↦ (hcl2 ν hν x y).2.2)
    (fun _ ↦ subset_univ _) hC.center_mem hC.subset (fun _ _ _ ↦ mem_univ _) hsep hns hs

/-- Key separation lemma (disc). -/
theorem nodes_far_of_color_disc (Cd : ℝ≥0) (R₀ η A Bl : ℝ) (hA : 0 < A)
    (hBl : 0 ≤ Bl) :
    ∃ Bk₀ : ℝ, ∀ Bk Bk' : ℝ, Bk₀ ≤ Bk → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ c₅ : ℝ, 0 < c₅ ∧
      ∀ (ν : Measure ℂ) (N : ℕ) (R : ℕ → Set ℂ) (c : ℕ → ℂ) {n : ℕ} (col : ℕ → Fin n)
        (l : Fin n) (Λ : ℕ → Multiset ℂ),
      MeasClassDisc ν Cd R₀ → IsCells 𝔻 hypDist (massRadiusDisc ν) ν N η A R c →
      (∀ j, ∀ w ∈ Λ j, w ∈ 𝔻) →
      (∀ i j, i ≠ j → col i = col j →
        L * (massRadiusDisc ν (c i) + massRadiusDisc ν (c j)) ≤ hypDist (c i) (c j)) →
      (∀ j, ¬ colorSel hypDist (massRadiusDisc ν) R c col (Bl + 2) l j →
        ∀ w ∈ Λ j, hypDist (c j) w ≤ Bl * massRadiusDisc ν (c j)) →
      (∀ j, colorSel hypDist (massRadiusDisc ν) R c col (Bl + 2) l j →
        ∀ w ∈ Λ j, Bk * massRadiusDisc ν (c j) ≤ hypDist (c j) w ∧
          hypDist (c j) w ≤ Bk' * massRadiusDisc ν (c j)) →
      ∀ i, col i = l → ∀ z ∈ R i, ∀ j, ∀ w ∈ Λ j, c₅ * massRadiusDisc ν z ≤ hypDist z w := by
  obtain ⟨C1, hC1, hcl1⟩ := claim1_disc_quant Cd R₀ 1
  obtain ⟨CA, hCA, hclA⟩ := claim1_disc_quant Cd R₀ A
  obtain ⟨C2, hC2, hcl2⟩ := claim1_disc_quant Cd R₀ (A + Bl + 2)
  refine ⟨max (A + 1) (2 * A * C2 + Bl + 3), fun Bk Bk' hBk ↦
    ⟨max (A + 1) (A + (Bl + 2 + max Bk' 0) * C2), fun L hL ↦
      ⟨(C1 * (Bl + 2) * C2 * CA)⁻¹, by positivity, ?_⟩⟩⟩
  intro ν N R c n col l Λ hν hC hΛ hsep hns hs
  exact Prop2.nodesFar_generic (Ω := 𝔻) hA.le hBl hC1 hCA hC2 (le_of_max_le_left hBk)
    (le_of_max_le_right hBk) (le_of_max_le_left hL) (le_of_max_le_right hL)
    (fun x _ y _ ↦ hypDist_comm x y) (fun x hx y hy z hz ↦ hypDist_triangle hx hy hz)
    (fun x hx ↦ (hcl1 ν hν x hx x hx).1) (fun x hx y hy ↦ (hcl1 ν hν x hx y hy).2.2)
    (fun x hx y hy ↦ (hclA ν hν x hx y hy).2.2) (fun x hx y hy ↦ (hcl2 ν hν x hx y hy).2.2)
    (fun i ↦ hC.iUnion_eq ▸ subset_iUnion R i) hC.center_mem hC.subset hΛ hsep hns hs

namespace Prop2

theorem thm4BoundsPlane_mono {ψ : ℂ → ℝ} {μ : Measure ℂ} {h : ℂ → ℂ} {M : ℕ} {C C' : ℝ≥0}
    (hC : 0 < C) (hCC' : C ≤ C') (hb : Thm4BoundsPlane ψ μ h M C) :
    Thm4BoundsPlane ψ μ h M C' := by
  intro z
  obtain ⟨h1, h2, h3⟩ := hb z
  have hc : (C : ℝ≥0∞) ≤ C' := ENNReal.coe_le_coe.2 hCC'
  have hc' : ((C'⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ((C⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (inv_anti₀ hC hCC')
  exact ⟨le_trans (by gcongr) h1, h2.trans (by gcongr), h3.trans (by gcongr)⟩

theorem thm4BoundsDisc_mono {ψ : ℂ → ℝ} {μ : Measure ℂ} {h : ℂ → ℂ} {M : ℕ} {C C' : ℝ≥0}
    (hC : 0 < C) (hCC' : C ≤ C') (hb : Thm4BoundsDisc ψ μ h M C) :
    Thm4BoundsDisc ψ μ h M C' := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hb z hz
  have hc : (C : ℝ≥0∞) ≤ C' := ENNReal.coe_le_coe.2 hCC'
  have hc' : ((C'⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ((C⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (inv_anti₀ hC hCC')
  exact ⟨le_trans (by gcongr) h1, h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- Upper bound `|h| ≤ C² e^ψ` from the Theorem-4 upper bound and the Remark `d ≤ C ρ`. -/
theorem upper_of_bounds {D : ℝ≥0∞} {ρ x ψ : ℝ} {C : ℝ≥0}
    (h1 : ENNReal.ofReal (x * Real.exp (-ψ)) ≤ C * (D / ENNReal.ofReal ρ))
    (h2 : D ≤ C * ENNReal.ofReal ρ) : x ≤ (C : ℝ) ^ 2 * Real.exp ψ := by
  have h3 : D / ENNReal.ofReal ρ ≤ C := ENNReal.div_le_of_le_mul h2
  have h4 : ENNReal.ofReal (x * Real.exp (-ψ)) ≤ ENNReal.ofReal ((C : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow C.coe_nonneg, ENNReal.ofReal_coe_nnreal, sq]
    exact h1.trans (by gcongr)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  calc x = x * Real.exp (-ψ) * Real.exp ψ := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (C : ℝ) ^ 2 * Real.exp ψ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos ψ).le

/-- Lower bound `C⁻¹ c₆^M e^ψ ≤ |h|` from the Theorem-4 lower bound and `d ≥ c₆ ρ`. -/
theorem lower_of_bounds {D : ℝ≥0∞} {ρ c₆ x ψ : ℝ} {C : ℝ≥0} {M : ℕ} (hρ : 0 < ρ)
    (hc₆ : 0 ≤ c₆) (hC : 0 < C) (hx : 0 ≤ x) (hD : ENNReal.ofReal (c₆ * ρ) ≤ D)
    (h1 : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * (D / ENNReal.ofReal ρ) ^ M ≤
      ENNReal.ofReal (x * Real.exp (-ψ))) :
    (C : ℝ)⁻¹ * c₆ ^ M * Real.exp ψ ≤ x := by
  have h2 : ENNReal.ofReal c₆ ≤ D / ENNReal.ofReal ρ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hρ)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hc₆]
    exact hD
  have hC' : (0 : ℝ) < C := hC
  have h3 : ENNReal.ofReal ((C : ℝ)⁻¹ * c₆ ^ M) ≤ ENNReal.ofReal (x * Real.exp (-ψ)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc₆,
      ENNReal.ofReal_inv_of_pos hC', ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_inv hC.ne']
    exact le_trans (by gcongr) h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  calc (C : ℝ)⁻¹ * c₆ ^ M * Real.exp ψ ≤ x * Real.exp (-ψ) * Real.exp ψ :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos ψ).le
    _ = x := by rw [mul_assoc, ← Real.exp_add]; simp

theorem nodeSet_countable (Λ : ℕ → Multiset ℂ) : (nodeSet Λ).Countable := by
  have : nodeSet Λ = ⋃ i, ((Λ i).toFinset : Set ℂ) := by ext w; simp [nodeSet]
  rw [this]
  exact countable_iUnion fun i ↦ (Λ i).toFinset.countable_toSet

theorem exists_mem_disc_notMem_nodeSet (Λ : ℕ → Multiset ℂ) : ∃ z ∈ 𝔻, z ∉ nodeSet Λ := by
  by_contra h
  push Not at h
  have h0 : volume (nodeSet Λ) = 0 := (nodeSet_countable Λ).measure_zero volume
  exact (measure_ball_pos volume (0 : ℂ) one_pos).ne' (measure_mono_null h h0)

/-- Constants of the good-set bounds: `C_P = max(C², C c₆^{-M})`. -/
theorem constP_spec {C : ℝ≥0} (hC : 1 ≤ C) {c₆ : ℝ} (M : ℕ) (hc₆ : 0 < c₆) :
    C ≤ Real.toNNReal (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M)) ∧
    (C : ℝ) ^ 2 ≤ (Real.toNNReal (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M)) : ℝ) ∧
    ((Real.toNNReal (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M)) : ℝ))⁻¹ ≤ (C : ℝ)⁻¹ * c₆ ^ M := by
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCP : ((Real.toNNReal (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M)) : ℝ)) =
      max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M) := Real.coe_toNNReal _ (le_max_of_le_left (sq_nonneg _))
  have hCC2 : (C : ℝ) ≤ C ^ 2 := by nlinarith [hC1]
  refine ⟨?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, hCP]; exact le_max_of_le_left hCC2
  · rw [hCP]; exact le_max_left _ _
  · rw [hCP]
    have hpos : 0 < (C : ℝ)⁻¹ * c₆ ^ M := by positivity
    calc (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M))⁻¹ ≤ ((C : ℝ)⁻¹ * c₆ ^ M)⁻¹⁻¹ := by
          apply inv_anti₀ (inv_pos.2 hpos)
          rw [mul_inv, inv_inv, ← inv_pow]
          exact le_max_right _ _
      _ = (C : ℝ)⁻¹ * c₆ ^ M := inv_inv _

/-- Radii compare off the nodes of a colour: from `c₅ ρ(z) ≤ D` and the comparability of radii
of nearby points, `ρ(w) ≤ max (C1 / c₅) 1 · D`. -/
theorem radius_le_mul_dist {a b D C1 c₅ : ℝ} (hc₅ : 0 < c₅) (hC1 : 0 ≤ C1) (hD0 : 0 ≤ D)
    (h5 : c₅ * b ≤ D) (hcl : D ≤ 1 * max a b → a ≤ C1 * b) : a ≤ max (C1 / c₅) 1 * D := by
  by_cases hcase : D ≤ 1 * max a b
  · have h6 := hcl hcase
    have h7 : C1 * b ≤ C1 / c₅ * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₅]
      nlinarith
    calc a ≤ C1 / c₅ * D := h6.trans h7
      _ ≤ max (C1 / c₅) 1 * D := mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  · push Not at hcase
    calc a ≤ D := (le_max_left _ _).trans (by simpa using hcase.le)
      _ ≤ max (C1 / c₅) 1 * D := le_mul_of_one_le_left hD0 (le_max_right _ _)

/-- Good points keep a definite distance from the zeros: `ε ρ(a) ≤ D` and comparability of radii
give `min (ε / C1) 1 · ρ(b) ≤ D`. -/
theorem const_mul_radius_le {a b D ε C1 : ℝ} (hb : 0 < b) (hε : 0 < ε) (hC1 : 1 ≤ C1)
    (hεa : ε * a ≤ D) (hcl : D ≤ 1 * max b a → b ≤ C1 * a) : min (ε / C1) 1 * b ≤ D := by
  by_cases hcase : D ≤ 1 * max b a
  · have h6 := hcl hcase
    have h7 : ε * b ≤ C1 * D := by
      nlinarith [mul_le_mul_of_nonneg_left h6 hε.le,
        mul_le_mul_of_nonneg_left hεa (by linarith : 0 ≤ C1)]
    calc min (ε / C1) 1 * b ≤ ε / C1 * b := mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
      _ ≤ D := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  · push Not at hcase
    calc min (ε / C1) 1 * b ≤ 1 * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
      _ ≤ D := by
          rw [one_mul]; exact (le_max_left _ _).trans (by simpa using hcase.le)

end Prop2

/-- **Proposition 2, quantitative, full form (plane).** -/
theorem prop2_plane_quant (Cd : ℝ≥0) (R₀ : ℝ) :
    ∃ (n M : ℕ) (C : ℝ≥0) (ε : ℝ), 1 ≤ M ∧ 1 ≤ C ∧ 0 < ε ∧ ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ),
      WeightClassPlane ψ μ Cd R₀ →
      ∃ h : Fin n → ℂ → ℂ, (∀ i, Differentiable ℂ (h i)) ∧ (∀ i, ∃ z₀, h i z₀ ≠ 0) ∧
        (∀ i, Thm4BoundsPlane ψ μ (h i) M C) ∧
        (∀ z : ℂ, ∃ i, ∀ w, h i w = 0 → ε * massRadius μ w ≤ dist z w) ∧
        (∀ i, ∀ z : ℂ, (∀ w, h i w = 0 → ε * massRadius μ w ≤ dist z w) →
          (C : ℝ)⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ ∧ ‖h i z‖ ≤ C * Real.exp (ψ z)) ∧
        (∀ i, ∀ z : ℂ, ‖h i z‖ ≤ C * Real.exp (ψ z)) := by
  classical
  -- constants, all depending only on `(Cd, R₀)`
  obtain ⟨a, A, ha, hA, hpart⟩ := lemma4_plane_quant Cd (15 * R₀) 12 (by norm_num)
  obtain ⟨Bk₀, hfar⟩ := nodes_far_of_color_plane Cd (15 * R₀) a A (6 * A) hA (by positivity)
  set B := max Bk₀ 0 / A with hB_def
  have hB : 0 ≤ B := div_nonneg (le_max_right _ _) hA.le
  have hBA : Bk₀ ≤ B * A := by
    rw [hB_def, div_mul_cancel₀ _ hA.ne']; exact le_max_left _ _
  obtain ⟨L₀, hL₀⟩ := hfar (B * A) ((B + 12) * A) hBA
  obtain ⟨c₅, hc₅, hfarL⟩ := hL₀ L₀ le_rfl
  obtain ⟨n, hcolor⟩ := exists_separated_coloring_plane Cd (15 * R₀) a A L₀
  obtain ⟨M, C, hM, hC, hmult⟩ :=
    multiplier_of_nodes_plane Cd R₀ a A ((B + 12) * A) 12 ha hA (by positivity)
      (by norm_num)
  obtain ⟨C1, hC1, hcl1⟩ := claim1_plane_quant Cd (15 * R₀) 1
  obtain ⟨C1', hC1', hcl1'⟩ := claim1_plane_quant Cd R₀ 1
  obtain ⟨Cρ, -, hρν⟩ := massRadius_lapNorm_quant Cd R₀
  set K := max (C1 / c₅) 1
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε := K⁻¹ with hε_def
  have hε : 0 < ε := inv_pos.2 hK0
  set c₆ := min (ε / C1') 1
  have hc₆ : 0 < c₆ := lt_min (div_pos hε (by linarith)) one_pos
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  obtain ⟨hCCP, hC2CP, hCPinv⟩ := Prop2.constP_spec hC M hc₆
  set CP : ℝ≥0 := Real.toNNReal (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M))
  refine ⟨n, M, CP, ε, hM, hC.trans hCCP, hε, fun ψ μ hw ↦ ?_⟩
  -- the cells of `ν = Δψ/2π`, their colouring, and the multipliers
  set ν := lapNorm μ
  have hν : MeasClassPlane ν Cd (15 * R₀) := hw.meas.lapNorm
  obtain ⟨R, hR⟩ := hpart ν hν
  obtain ⟨c, hc⟩ := hR.exists_cells
  obtain ⟨col, hcol⟩ := hcolor ν 12 R c hν hc
  have hl : ∀ l : Fin n, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∃ z₀, g z₀ ≠ 0) ∧
      Thm4BoundsPlane ψ μ g M C ∧ ∀ i, col i = l → ∀ z ∈ R i, ∀ w, g w = 0 →
        c₅ * massRadius ν z ≤ dist z w := by
    intro l
    let sel : ℕ → Bool := fun j ↦
      decide (colorSel dist (massRadius ν) R c col (6 * A + 2) l j)
    obtain ⟨Λ, hΛ, hfalse, htrue⟩ := exists_nodes_plane hc hA.le B hB sel
    obtain ⟨g, hgd, hzero, -, hb⟩ := hmult ψ μ hw R c (fun _ ↦ 3) Λ hc hΛ (fun _ ↦ le_rfl)
    have hfar' := hfarL ν 12 R c col l Λ hν hc hcol
      (fun j hj w hw ↦ hfalse j (by simp [sel, hj]) w hw)
      (fun j hj w hw ↦ ⟨htrue j (by simp [sel, hj]) w hw, hΛ.near j w hw⟩)
    obtain ⟨z₀, -, hz₀n⟩ := Prop2.exists_mem_disc_notMem_nodeSet Λ
    refine ⟨g, hgd, ⟨z₀, fun h0 ↦ hz₀n ((hzero z₀).1 h0)⟩, hb, ?_⟩
    intro i hi z hz w hw0
    obtain ⟨j, hj⟩ := (hzero w).1 hw0
    exact hfar' i hi z hz j w hj
  choose h hhd hh0 hhb hhfar using hl
  have hupper : ∀ l, ∀ z, ‖h l z‖ ≤ (C : ℝ) ^ 2 * Real.exp (ψ z) := fun l z ↦
    Prop2.upper_of_bounds (hhb l z).2.1 (hhb l z).2.2
  refine ⟨h, hhd, hh0, fun l ↦ Prop2.thm4BoundsPlane_mono hC0 hCCP (hhb l), ?_, ?_, ?_⟩
  · -- every point is good for the colour of its cell
    intro z
    have hz : z ∈ ⋃ i, R i := by rw [hc.iUnion_eq]; exact mem_univ z
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    refine ⟨col k, fun w hw0 ↦ ?_⟩
    have h5 := hhfar (col k) k rfl z hk w hw0
    have hd0 : 0 ≤ dist z w := dist_nonneg
    have hρw : massRadius μ w ≤ massRadius ν w := (hρν μ hw.meas w).1
    have hKd : massRadius ν w ≤ K * dist z w :=
      Prop2.radius_le_mul_dist hc₅ (by linarith) hd0 h5 fun h ↦
        (hcl1 ν hν w z).2.2 (by rwa [dist_comm])
    calc ε * massRadius μ w ≤ ε * (K * dist z w) :=
          mul_le_mul_of_nonneg_left (hρw.trans hKd) hε.le
      _ = dist z w := by rw [hε_def, ← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]
  · -- the two-sided bound on the good set
    intro l z hgood
    have hρz : 0 < massRadius μ z := (hcl1' μ hw.meas z z).1
    have hD : ENNReal.ofReal (c₆ * massRadius μ z) ≤ edistSet z {w | h l w = 0} := by
      refine le_iInf₂ fun w hw0 ↦ ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Prop2.const_mul_radius_le hρz hε (by linarith)
        (hgood w hw0) fun h ↦ (hcl1' μ hw.meas z w).2.2 h)
    have hlow := Prop2.lower_of_bounds hρz hc₆.le hC0 (norm_nonneg _) hD (hhb l z).1
    refine ⟨le_trans ?_ hlow, (hupper l z).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hCPinv (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right hC2CP (Real.exp_pos _).le
  · intro l z
    exact (hupper l z).trans (mul_le_mul_of_nonneg_right hC2CP (Real.exp_pos _).le)

/-- **Proposition 2, quantitative, full form (disc).** -/
theorem prop2_disc_quant (Cd : ℝ≥0) (R₀ : ℝ) :
    ∃ (n M : ℕ) (C : ℝ≥0) (ε : ℝ), 1 ≤ M ∧ 1 ≤ C ∧ 0 < ε ∧ ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ),
      WeightClassDisc ψ μ Cd R₀ →
      ∃ h : Fin n → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (h i) 𝔻) ∧ (∀ i, ∃ z₀ ∈ 𝔻, h i z₀ ≠ 0) ∧
        (∀ i, Thm4BoundsDisc ψ μ (h i) M C) ∧
        (∀ z ∈ 𝔻, ∃ i, ∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) ∧
        (∀ i, ∀ z ∈ 𝔻, (∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) →
          (C : ℝ)⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ ∧ ‖h i z‖ ≤ C * Real.exp (ψ z)) ∧
        (∀ i, ∀ z ∈ 𝔻, ‖h i z‖ ≤ C * Real.exp (ψ z)) := by
  classical
  -- constants, all depending only on `(Cd, R₀)`
  obtain ⟨a, A, ha, hA, hpart⟩ := lemma4_disc_quant Cd (15 * R₀) 12 (by norm_num)
  obtain ⟨Bl, hBl, hnodes⟩ := exists_nodes_disc A hA
  obtain ⟨Bk₀, hfar⟩ := nodes_far_of_color_disc Cd (15 * R₀) a A Bl hA hBl
  set B := max Bk₀ 0 / A with hB_def
  have hB : 0 ≤ B := div_nonneg (le_max_right _ _) hA.le
  have hBA : Bk₀ ≤ B * A := by
    rw [hB_def, div_mul_cancel₀ _ hA.ne']; exact le_max_left _ _
  obtain ⟨ρ₀, B', hρ₀, hB', hnodesB⟩ := hnodes B hB
  obtain ⟨L₀, hL₀⟩ := hfar (B * A) B' hBA
  obtain ⟨c₅, hc₅, hfarL⟩ := hL₀ L₀ le_rfl
  obtain ⟨n, hcolor⟩ := exists_separated_coloring_disc Cd (15 * R₀) a A L₀
  obtain ⟨M, C, hM, hC, hmult⟩ :=
    multiplier_of_nodes_disc Cd R₀ a A B' ρ₀ 12 ha hA hB' hρ₀ (by norm_num)
  obtain ⟨C1, hC1, hcl1⟩ := claim1_disc_quant Cd (15 * R₀) 1
  obtain ⟨C1', hC1', hcl1'⟩ := claim1_disc_quant Cd R₀ 1
  obtain ⟨Cρ, -, hρν⟩ := massRadiusDisc_lapNorm_quant Cd R₀
  set K := max (C1 / c₅) 1
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε := K⁻¹ with hε_def
  have hε : 0 < ε := inv_pos.2 hK0
  set c₆ := min (ε / C1') 1
  have hc₆ : 0 < c₆ := lt_min (div_pos hε (by linarith)) one_pos
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  obtain ⟨hCCP, hC2CP, hCPinv⟩ := Prop2.constP_spec hC M hc₆
  set CP : ℝ≥0 := Real.toNNReal (max ((C : ℝ) ^ 2) (C * c₆⁻¹ ^ M))
  refine ⟨n, M, CP, ε, hM, hC.trans hCCP, hε, fun ψ μ hw ↦ ?_⟩
  -- the cells of `ν = Δψ/2π`, their colouring, and the multipliers
  set ν := lapNorm μ
  have hν : MeasClassDisc ν Cd (15 * R₀) := hw.meas.lapNorm
  obtain ⟨R, hR⟩ := hpart ν hν
  obtain ⟨c, hc⟩ := hR.exists_cells
  obtain ⟨col, hcol⟩ := hcolor ν 12 R c hν hc
  have hRΩ : ∀ i, R i ⊆ 𝔻 := fun i ↦ hc.iUnion_eq ▸ subset_iUnion R i
  have hcD : ∀ i, c i ∈ 𝔻 := fun i ↦ hRΩ i (hc.center_mem i)
  have hρpos : ∀ i, 0 < massRadiusDisc ν (c i) := fun i ↦ (hcl1 ν hν _ (hcD i) _ (hcD i)).1
  have hl : ∀ l : Fin n, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g 𝔻 ∧ (∃ z₀ ∈ 𝔻, g z₀ ≠ 0) ∧
      Thm4BoundsDisc ψ μ g M C ∧ ∀ i, col i = l → ∀ z ∈ R i, ∀ w ∈ 𝔻, g w = 0 →
        c₅ * massRadiusDisc ν z ≤ hypDist z w := by
    intro l
    let sel : ℕ → Bool := fun j ↦
      decide (colorSel hypDist (massRadiusDisc ν) R c col (Bl + 2) l j)
    obtain ⟨m, Λ, hΛ, hm2, hm3, hfalse, htrue⟩ := hnodesB ν a R c hc hρpos sel
    obtain ⟨g, hgd, hzero, -, hb⟩ := hmult ψ μ hw R c m Λ hc hΛ hm2 hm3
    have hfar' := hfarL ν 12 R c col l Λ hν hc hΛ.mem hcol
      (fun j hj w hw ↦ hfalse j (by simp [sel, hj]) w hw)
      (fun j hj w hw ↦ ⟨htrue j (by simp [sel, hj]) w hw, hΛ.near j w hw⟩)
    obtain ⟨z₀, hz₀, hz₀n⟩ := Prop2.exists_mem_disc_notMem_nodeSet Λ
    refine ⟨g, hgd, ⟨z₀, hz₀, fun h0 ↦ hz₀n ((hzero z₀ hz₀).1 h0)⟩, hb, ?_⟩
    intro i hi z hz w hwD hw0
    obtain ⟨j, hj⟩ := (hzero w hwD).1 hw0
    exact hfar' i hi z hz j w hj
  choose h hhd hh0 hhb hhfar using hl
  have hupper : ∀ l, ∀ z ∈ 𝔻, ‖h l z‖ ≤ (C : ℝ) ^ 2 * Real.exp (ψ z) := fun l z hz ↦
    Prop2.upper_of_bounds (hhb l z hz).2.1 (hhb l z hz).2.2
  refine ⟨h, hhd, hh0, fun l ↦ Prop2.thm4BoundsDisc_mono hC0 hCCP (hhb l), ?_, ?_, ?_⟩
  · -- every point is good for the colour of its cell
    intro z hz
    rw [← hc.iUnion_eq] at hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    have hzD := hRΩ k hk
    refine ⟨col k, fun w hwD hw0 ↦ ?_⟩
    have h5 := hhfar (col k) k rfl z hk w hwD hw0
    have hd0 : 0 ≤ hypDist z w := hypDist_nonneg z w
    have hρw : massRadiusDisc μ w ≤ massRadiusDisc ν w := (hρν μ hw.meas w hwD).1
    have hKd : massRadiusDisc ν w ≤ K * hypDist z w :=
      Prop2.radius_le_mul_dist hc₅ (by linarith) hd0 h5 fun h ↦
        (hcl1 ν hν w hwD z hzD).2.2 (by rwa [hypDist_comm])
    calc ε * massRadiusDisc μ w ≤ ε * (K * hypDist z w) :=
          mul_le_mul_of_nonneg_left (hρw.trans hKd) hε.le
      _ = hypDist z w := by rw [hε_def, ← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]
  · -- the two-sided bound on the good set
    intro l z hz hgood
    have hρz : 0 < massRadiusDisc μ z := (hcl1' μ hw.meas z hz z hz).1
    have hD : ENNReal.ofReal (c₆ * massRadiusDisc μ z) ≤
        hypDistSet z {w | w ∈ 𝔻 ∧ h l w = 0} := by
      refine le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hwD, hw0⟩ := hw
      exact Prop2.const_mul_radius_le hρz hε (by linarith) (hgood w hwD hw0) fun h ↦
        (hcl1' μ hw.meas z hz w hwD).2.2 h
    have hlow := Prop2.lower_of_bounds hρz hc₆.le hC0 (norm_nonneg _) hD (hhb l z hz).1
    refine ⟨le_trans ?_ hlow, (hupper l z hz).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hCPinv (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right hC2CP (Real.exp_pos _).le
  · intro l z hz
    exact (hupper l z hz).trans (mul_le_mul_of_nonneg_right hC2CP (Real.exp_pos _).le)

/-- **Proposition 2 (disc)** (paper, p. 369): finitely many multipliers `h₁, …, h_n`, each
satisfying the conclusion of Theorem 4, whose exceptional sets
`E_{h_i} = ⋃_{λ ∈ Z(h_i)} D(λ, ε ρ(λ))` have empty intersection; outside `E_{h_i}`,
`|h_i| ≃ e^ψ` (the remark after Theorem 4). -/
theorem prop2_disc (ψ : ℂ → ℝ) (μ : Measure ℂ) (hψ : IsSubharmonicWeight 𝔻 ψ μ)
    (hd : IsLocallyDoublingDisc μ) (hm : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ 𝔻, 1 < μ (hypBall z R)) :
    ∃ (n : ℕ) (h : Fin n → ℂ → ℂ) (M : ℕ) (ε : ℝ) (C : ℝ≥0), 0 < ε ∧ 0 < C ∧
      (∀ i, DifferentiableOn ℂ (h i) 𝔻 ∧ (∃ z₀ ∈ 𝔻, h i z₀ ≠ 0) ∧ ∀ z ∈ 𝔻,
        C⁻¹ * (hypDistSet z {w | w ∈ 𝔻 ∧ h i w = 0} /
            ENNReal.ofReal (massRadiusDisc μ z)) ^ M ≤
          ENNReal.ofReal (‖h i z‖ * Real.exp (-ψ z)) ∧
        ENNReal.ofReal (‖h i z‖ * Real.exp (-ψ z)) ≤
          C * (hypDistSet z {w | w ∈ 𝔻 ∧ h i w = 0} / ENNReal.ofReal (massRadiusDisc μ z))) ∧
      (∀ z ∈ 𝔻, ∃ i, ∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) ∧
      ∀ i, ∀ z ∈ 𝔻, (∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) →
        (C : ℝ)⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ ∧ ‖h i z‖ ≤ C * Real.exp (ψ z) := by
  obtain ⟨R, -, hmR⟩ := hm
  obtain ⟨Cd, hCd⟩ := hd
  have hw : WeightClassDisc ψ μ Cd R :=
    ⟨hψ, ⟨fun z hz r hr h2 ↦ hCd z hz r hr h2, hmR, fun K hK hKc ↦ hψ.finite_of_compact K hK hKc⟩⟩
  obtain ⟨n, M, C, ε, -, hC, hε, hall⟩ := prop2_disc_quant Cd R
  obtain ⟨h, hh, hz₀, hb, hcov, hgood, -⟩ := hall ψ μ hw
  exact ⟨n, h, M, ε, C, hε, zero_lt_one.trans_le hC,
    fun i ↦ ⟨hh i, hz₀ i, fun z hz ↦ ⟨(hb i z hz).1, (hb i z hz).2.1⟩⟩, hcov, hgood⟩

/-- **Proposition 2 (plane)** (paper, p. 369). -/
theorem prop2_plane (ψ : ℂ → ℝ) (μ : Measure ℂ) (hψ : IsSubharmonicWeight univ ψ μ)
    (hd : IsLocallyDoubling μ) (hm : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 1 < μ (ball z R)) :
    ∃ (n : ℕ) (h : Fin n → ℂ → ℂ) (M : ℕ) (ε : ℝ) (C : ℝ≥0), 0 < ε ∧ 0 < C ∧
      (∀ i, Differentiable ℂ (h i) ∧ (∃ z₀, h i z₀ ≠ 0) ∧ ∀ z : ℂ,
        C⁻¹ * (edistSet z {w | h i w = 0} / ENNReal.ofReal (massRadius μ z)) ^ M ≤
          ENNReal.ofReal (‖h i z‖ * Real.exp (-ψ z)) ∧
        ENNReal.ofReal (‖h i z‖ * Real.exp (-ψ z)) ≤
          C * (edistSet z {w | h i w = 0} / ENNReal.ofReal (massRadius μ z))) ∧
      (∀ z : ℂ, ∃ i, ∀ w, h i w = 0 → ε * massRadius μ w ≤ dist z w) ∧
      ∀ i, ∀ z : ℂ, (∀ w, h i w = 0 → ε * massRadius μ w ≤ dist z w) →
        (C : ℝ)⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ ∧ ‖h i z‖ ≤ C * Real.exp (ψ z) := by
  obtain ⟨R, -, hmR⟩ := hm
  obtain ⟨Cd, hCd⟩ := hd
  have hw : WeightClassPlane ψ μ Cd R :=
    ⟨hψ, ⟨fun z r hr h2 ↦ hCd z r hr h2, hmR,
      fun K hKc ↦ hψ.finite_of_compact K (subset_univ K) hKc⟩⟩
  obtain ⟨n, M, C, ε, -, hC, hε, hall⟩ := prop2_plane_quant Cd R
  obtain ⟨h, hh, hz₀, hb, hcov, hgood, -⟩ := hall ψ μ hw
  exact ⟨n, h, M, ε, C, hε, zero_lt_one.trans_le hC,
    fun i ↦ ⟨hh i, hz₀ i, fun z ↦ ⟨(hb i z).1, (hb i z).2.1⟩⟩, hcov, hgood⟩

/-- M11's required form (disc). -/
theorem prop2_disc_full (ψ : ℂ → ℝ) (μ : Measure ℂ) (hψ : IsSubharmonicWeight 𝔻 ψ μ)
    (hd : IsLocallyDoublingDisc μ) (hm : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ 𝔻, 1 < μ (hypBall z R)) :
    ∃ (n : ℕ) (h : Fin n → ℂ → ℂ) (ε : ℝ) (C : ℝ), 0 < ε ∧ 0 < C ∧
      (∀ i, DifferentiableOn ℂ (h i) 𝔻) ∧
      (∀ z ∈ 𝔻, ∃ i, ∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) ∧
      (∀ i, ∀ z ∈ 𝔻, ‖h i z‖ ≤ C * Real.exp (ψ z)) ∧
      ∀ i, ∀ z ∈ 𝔻, (∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) →
        C⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ := by
  obtain ⟨R, -, hmR⟩ := hm
  obtain ⟨Cd, hCd⟩ := hd
  have hw : WeightClassDisc ψ μ Cd R :=
    ⟨hψ, ⟨fun z hz r hr h2 ↦ hCd z hz r hr h2, hmR, fun K hK hKc ↦ hψ.finite_of_compact K hK hKc⟩⟩
  obtain ⟨n, M, C, ε, -, hC, hε, hall⟩ := prop2_disc_quant Cd R
  obtain ⟨h, hh, -, -, hcov, hgood, hup⟩ := hall ψ μ hw
  have hC0 : (0 : ℝ) < C := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  exact ⟨n, h, ε, C, hε, hC0, hh, hcov, hup, fun i z hz hg ↦ (hgood i z hz hg).1⟩

/-- M12's required form (plane). -/
theorem prop2_plane_full (ψ : ℂ → ℝ) (μ : Measure ℂ) (hψ : IsSubharmonicWeight univ ψ μ)
    (hd : IsLocallyDoubling μ) (hm : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 1 < μ (ball z R)) :
    ∃ (n : ℕ) (h : Fin n → ℂ → ℂ) (ε : ℝ) (C : ℝ), 0 < ε ∧ 0 < C ∧
      (∀ i, Differentiable ℂ (h i)) ∧
      (∀ z : ℂ, ∃ i, ∀ w, h i w = 0 → ε * massRadius μ w ≤ dist z w) ∧
      (∀ i, ∀ z, ‖h i z‖ ≤ C * Real.exp (ψ z)) ∧
      ∀ i, ∀ z : ℂ, (∀ w, h i w = 0 → ε * massRadius μ w ≤ dist z w) →
        C⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ := by
  obtain ⟨R, -, hmR⟩ := hm
  obtain ⟨Cd, hCd⟩ := hd
  have hw : WeightClassPlane ψ μ Cd R :=
    ⟨hψ, ⟨fun z r hr h2 ↦ hCd z r hr h2, hmR,
      fun K hKc ↦ hψ.finite_of_compact K (subset_univ K) hKc⟩⟩
  obtain ⟨n, M, C, ε, -, hC, hε, hall⟩ := prop2_plane_quant Cd R
  obtain ⟨h, hh, -, -, hcov, hgood, hup⟩ := hall ψ μ hw
  have hC0 : (0 : ℝ) < C := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  exact ⟨n, h, ε, C, hε, hC0, hh, hcov, hup, fun i z hg ↦ (hgood i z hg).1⟩

/-- A finite cover by measurable sets refines to a measurable partition (moved here from M11, so
that both M11 and M12 can use it without M12 importing M11). -/
theorem exists_measurable_partition {X : Type*} [MeasurableSpace X] {n : ℕ} {S : Set X}
    (hS : MeasurableSet S) (G : Fin n → Set X) (hG : ∀ i, MeasurableSet (G i))
    (hcov : ∀ z ∈ S, ∃ i, z ∈ G i) :
    ∃ Ω : Fin n → Set X, (∀ i, MeasurableSet (Ω i)) ∧ (∀ i, Ω i ⊆ G i ∩ S) ∧
      ∀ z ∈ S, ∃! i, z ∈ Ω i := by
  classical
  refine ⟨fun i ↦ (G i ∩ S) \ ⋃ j, ⋃ (_ : j < i), G j, fun i ↦ ?_, fun i ↦ sdiff_subset, ?_⟩
  · exact ((hG i).inter hS).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hG j)
  · intro z hz
    obtain ⟨i₀, hi₀⟩ := hcov z hz
    have hne : (Finset.univ.filter fun i ↦ z ∈ G i).Nonempty := ⟨i₀, by simp [hi₀]⟩
    set i := (Finset.univ.filter fun i ↦ z ∈ G i).min' hne
    have hiG : z ∈ G i := by
      have := Finset.min'_mem _ hne
      simpa using this
    have hmin : ∀ j, z ∈ G j → i ≤ j := fun j hj ↦ Finset.min'_le _ _ (by simp [hj])
    refine ⟨i, ⟨⟨hiG, hz⟩, ?_⟩, ?_⟩
    · simp only [mem_iUnion, not_exists]
      exact fun j hji hj ↦ absurd (hmin j hj) (not_le.2 hji)
    · rintro j ⟨⟨hjG, -⟩, hj⟩
      simp only [mem_iUnion, not_exists] at hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hiG (hj i h)
      · exact h.symm
      · exact absurd (hmin j hjG) (not_le.2 h)

namespace Prop2

/-- The good set of a multiplier in `𝔻` is measurable (copied from `Theorem2.lean`, which
imports this file). -/
theorem measurableSet_goodSet_disc (Z : Set ℂ) (ρ : ℂ → ℝ) (ε : ℝ) :
    MeasurableSet {z | z ∈ 𝔻 ∧ ∀ w ∈ Z, w ∈ 𝔻 → ε * ρ w ≤ hypDist z w} := by
  have hU : IsOpen (⋃ w ∈ Z ∩ 𝔻, 𝔻 ∩ pseudoHyp w ⁻¹' Iio (Real.tanh (ε * ρ w))) :=
    isOpen_biUnion fun w hw ↦
      (continuousOn_pseudoHyp hw.2).isOpen_inter_preimage isOpen_ball isOpen_Iio
  have heq : {z | z ∈ 𝔻 ∧ ∀ w ∈ Z, w ∈ 𝔻 → ε * ρ w ≤ hypDist z w} =
      𝔻 \ ⋃ w ∈ Z ∩ 𝔻, 𝔻 ∩ pseudoHyp w ⁻¹' Iio (Real.tanh (ε * ρ w)) := by
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, mem_iUnion, mem_inter_iff, mem_preimage, mem_Iio,
      exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, fun w ⟨hwZ, hwD⟩ _ hlt ↦ ?_⟩
      rw [pseudoHyp_comm, ← hypDist_lt_iff hz hwD] at hlt
      exact absurd (h w hwZ hwD) (not_le.2 hlt)
    · rintro ⟨hz, h⟩
      refine ⟨hz, fun w hwZ hwD ↦ not_lt.1 fun hlt ↦ h w ⟨hwZ, hwD⟩ hz ?_⟩
      rw [pseudoHyp_comm, ← hypDist_lt_iff hz hwD]
      exact hlt
  rw [heq]
  exact measurableSet_ball.diff hU.measurableSet

/-- The good set of a multiplier in `ℂ` is closed, hence measurable. -/
theorem measurableSet_goodSet_plane (Z : Set ℂ) (ρ : ℂ → ℝ) (ε : ℝ) :
    MeasurableSet {z | ∀ w ∈ Z, ε * ρ w ≤ dist z w} := by
  have : {z | ∀ w ∈ Z, ε * ρ w ≤ dist z w} = ⋂ w ∈ Z, {z | ε * ρ w ≤ dist z w} := by
    ext z; simp
  rw [this]
  exact (isClosed_biInter fun w _ ↦
    isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet

/-- From the good-set cover to a measurable partition. -/
theorem partition_of_cover {n : ℕ} {S : Set ℂ} (hS : MeasurableSet S) (G : Fin n → Set ℂ)
    (hG : ∀ i, MeasurableSet (G i)) (hcov : ∀ z ∈ S, ∃ i, z ∈ G i) :
    ∃ Ω : Fin n → Set ℂ, (∀ i, MeasurableSet (Ω i)) ∧ (∀ i, Ω i ⊆ G i ∩ S) ∧
      Pairwise (Function.onFun Disjoint Ω) ∧ (⋃ i, Ω i) = S := by
  obtain ⟨Ω, hΩm, hΩG, hΩu⟩ := exists_measurable_partition hS G hG hcov
  refine ⟨Ω, hΩm, hΩG, fun i j hij ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    exact hij ((hΩu z (hΩG i hzi).2).unique hzi hzj)
  · apply Subset.antisymm
    · exact iUnion_subset fun i ↦ (hΩG i).trans inter_subset_right
    · intro z hz
      obtain ⟨i, hi, -⟩ := hΩu z hz
      exact mem_iUnion.2 ⟨i, hi⟩

theorem cosh_le_two_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Real.cosh r ≤ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := r) (by rw [abs_of_nonneg hr0]; exact hr1)
  have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [Real.cosh_eq]
  have h3 := (abs_le.1 h1).2
  nlinarith

/-- `hypArea` is locally doubling with constant `16` (copied from `Theorem2.lean`). -/
theorem isLocallyDoublingDiscWith_hypArea : IsLocallyDoublingDiscWith hypArea 16 := by
  intro z hz s hs h2s
  rw [hypArea_hypBall hz (by linarith), hypArea_hypBall hz hs.le, Real.sinh_two_mul]
  have hc := cosh_le_two_of_le_one hs.le (by linarith)
  have hc0 := Real.cosh_pos s
  have : Real.pi * (2 * Real.sinh s * Real.cosh s) ^ 2 ≤ 16 * (Real.pi * Real.sinh s ^ 2) := by
    have : (2 * Real.sinh s * Real.cosh s) ^ 2 = 4 * Real.sinh s ^ 2 * Real.cosh s ^ 2 := by ring
    rw [this]
    have hcs : Real.cosh s ^ 2 ≤ 4 := by nlinarith
    have := sq_nonneg (Real.sinh s)
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg this.le (sq_nonneg (Real.sinh s)))]
  calc ENNReal.ofReal (Real.pi * (2 * Real.sinh s * Real.cosh s) ^ 2)
      ≤ ENNReal.ofReal (16 * (Real.pi * Real.sinh s ^ 2)) := ENNReal.ofReal_le_ofReal this
    _ = ((16 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.pi * Real.sinh s ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- Transfer of local doubling along `a • μ ≤ ν ≤ b • μ` (copied from `Theorem2.lean`). -/
theorem isLocallyDoublingDiscWith_of_le_of_le {μ ν : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsLocallyDoublingDiscWith μ Cd) {a b : ℝ≥0} (ha : a ≠ 0)
    (h₁ : (a : ℝ≥0∞) • μ ≤ ν) (h₂ : ν ≤ (b : ℝ≥0∞) • μ) :
    IsLocallyDoublingDiscWith ν (b * Cd / a) := by
  intro z hz s hs h2s
  calc ν (hypBall z (2 * s)) ≤ b * μ (hypBall z (2 * s)) := h₂ _
    _ ≤ b * (Cd * μ (hypBall z s)) := by gcongr; exact hμ z hz s hs h2s
    _ = ((b * Cd / a : ℝ≥0) : ℝ≥0∞) * (a * μ (hypBall z s)) := by
        symm
        rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_cancel₀ _ ha, ENNReal.coe_mul, mul_assoc]
    _ ≤ ((b * Cd / a : ℝ≥0) : ℝ≥0∞) * ν (hypBall z s) := by gcongr; exact h₁ _

/-- `hypArea` is finite on compact subsets of `𝔻` (copied from `Theorem2.lean`). -/
theorem hypArea_lt_top_of_isCompact {K : Set ℂ} (hK : K ⊆ 𝔻) (hKc : IsCompact K) :
    hypArea K < ∞ := by
  obtain ⟨r', hr'1, hKr'⟩ := exists_lt_subset_ball hKc.isClosed hK
  calc hypArea K ≤ hypArea (ball 0 r') := measure_mono hKr'
    _ = ∫⁻ z in ball 0 r' ∩ 𝔻, ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by
        rw [hypArea, withDensity_apply _ measurableSet_ball, Measure.restrict_restrict
          measurableSet_ball]
    _ ≤ ∫⁻ _ in ball 0 r' ∩ 𝔻, ENNReal.ofReal ((1 - r' ^ 2)⁻¹ ^ 2) := by
        apply setLIntegral_mono measurable_const
        intro z hz
        apply ENNReal.ofReal_le_ofReal
        have hz' : ‖z‖ < r' := by simpa using hz.1
        have hz0 := norm_nonneg z
        have h1 : 0 < 1 - r' ^ 2 := by nlinarith
        have h2 : 1 - r' ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
        have h3 : 0 ≤ (1 - ‖z‖ ^ 2)⁻¹ := inv_nonneg.2 (by linarith)
        gcongr
    _ = ENNReal.ofReal ((1 - r' ^ 2)⁻¹ ^ 2) * volume (ball 0 r' ∩ 𝔻) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)

/-- Class membership of hyperbolic-area-comparable measures (used for `prop2_disc_unif`). -/
theorem measClassDisc_of_hypArea {a b : ℝ} (ha : 0 < a) :
    ∃ (Cd : ℝ≥0) (R₀ : ℝ), 0 < R₀ ∧ ∀ μ : Measure ℂ, μ 𝔻ᶜ = 0 →
      ENNReal.ofReal a • hypArea ≤ μ → μ ≤ ENNReal.ofReal b • hypArea →
      MeasClassDisc μ Cd R₀ := by
  have hapi : 0 < a * Real.pi := mul_pos ha Real.pi_pos
  set R₀ := 1 + (a * Real.pi)⁻¹ with hR₀_def
  have hR₀1 : 1 ≤ R₀ := by have := inv_pos.2 hapi; linarith
  have ha0 : Real.toNNReal a ≠ 0 := by simpa using ha
  refine ⟨Real.toNNReal b * 16 / Real.toNNReal a, R₀, by linarith, fun μ _ h₁ h₂ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact isLocallyDoublingDiscWith_of_le_of_le isLocallyDoublingDiscWith_hypArea
      ha0 h₁ h₂
  · intro z hz
    have hsinh : R₀ ≤ Real.sinh R₀ := Real.self_le_sinh_iff.2 (by linarith)
    have hkey : 1 < a * (Real.pi * Real.sinh R₀ ^ 2) := by
      have h1 : R₀ ≤ Real.sinh R₀ ^ 2 := by nlinarith
      have h2 : a * Real.pi * R₀ = a * Real.pi + 1 := by
        rw [hR₀_def, mul_add, mul_one, mul_inv_cancel₀ hapi.ne']
      have h3 : a * Real.pi * R₀ ≤ a * Real.pi * Real.sinh R₀ ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hapi.le
      nlinarith
    calc (1 : ℝ≥0∞) < ENNReal.ofReal (a * (Real.pi * Real.sinh R₀ ^ 2)) := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hkey
      _ = (ENNReal.ofReal a • hypArea) (hypBall z R₀) := by
          rw [smul_apply, hypArea_hypBall hz (by linarith), smul_eq_mul,
            ENNReal.ofReal_mul ha.le]
      _ ≤ μ (hypBall z R₀) := h₁ _
  · intro K hK hKc
    calc μ K ≤ (ENNReal.ofReal b • hypArea) K := h₂ K
      _ = ENNReal.ofReal b * hypArea K := by rw [smul_apply, smul_eq_mul]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hypArea_lt_top_of_isCompact hK hKc)

end Prop2

/-- The partition form used by M11 (disc). -/
theorem prop2_disc_partition (ψ : ℂ → ℝ) (μ : Measure ℂ) (hψ : IsSubharmonicWeight 𝔻 ψ μ)
    (hd : IsLocallyDoublingDisc μ) (hm : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ 𝔻, 1 < μ (hypBall z R)) :
    ∃ (n : ℕ) (h : Fin n → ℂ → ℂ) (Ω : Fin n → Set ℂ) (C : ℝ), 0 < C ∧
      (∀ i, DifferentiableOn ℂ (h i) 𝔻) ∧ (∀ i, MeasurableSet (Ω i)) ∧
      Pairwise (Function.onFun Disjoint Ω) ∧ (⋃ i, Ω i) = 𝔻 ∧
      (∀ i, ∀ z ∈ Ω i, h i z ≠ 0 ∧ C⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖) ∧
      (∀ i, ∀ z ∈ 𝔻, ‖h i z‖ ≤ C * Real.exp (ψ z)) := by
  obtain ⟨R, -, hmR⟩ := hm
  obtain ⟨Cd, hCd⟩ := hd
  have hw : WeightClassDisc ψ μ Cd R :=
    ⟨hψ, ⟨fun z hz r hr h2 ↦ hCd z hz r hr h2, hmR, fun K hK hKc ↦ hψ.finite_of_compact K hK hKc⟩⟩
  obtain ⟨n, M, C, ε, -, hC, -, hall⟩ := prop2_disc_quant Cd R
  obtain ⟨h, hh, -, -, hcov, hgood, hup⟩ := hall ψ μ hw
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos (by exact_mod_cast hC)
  obtain ⟨Ω, hΩm, hΩG, hdisj, hU⟩ := Prop2.partition_of_cover measurableSet_ball
    (fun i ↦ {z | z ∈ 𝔻 ∧ ∀ w ∈ {w | h i w = 0}, w ∈ 𝔻 → ε * massRadiusDisc μ w ≤ hypDist z w})
    (fun i ↦ Prop2.measurableSet_goodSet_disc _ _ _) (fun z hz ↦ by
      obtain ⟨i, hi⟩ := hcov z hz
      exact ⟨i, hz, fun w hw0 hwD ↦ hi w hwD hw0⟩)
  refine ⟨n, h, Ω, C, hC0, hh, hΩm, hdisj, hU, fun i z hz ↦ ?_, hup⟩
  obtain ⟨⟨hzD, hzG⟩, -⟩ := hΩG i hz
  have hl := (hgood i z hzD (fun w hwD hw0 ↦ hzG w hw0 hwD)).1
  refine ⟨fun h0 ↦ ?_, hl⟩
  rw [h0, norm_zero] at hl
  have : 0 < (C : ℝ)⁻¹ * Real.exp (ψ z) := by positivity
  linarith

/-- The partition form used by M12 (plane). -/
theorem prop2_plane_partition (ψ : ℂ → ℝ) (μ : Measure ℂ) (hψ : IsSubharmonicWeight univ ψ μ)
    (hd : IsLocallyDoubling μ) (hm : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 1 < μ (ball z R)) :
    ∃ (n : ℕ) (h : Fin n → ℂ → ℂ) (Ω : Fin n → Set ℂ) (C : ℝ), 0 < C ∧
      (∀ i, Differentiable ℂ (h i)) ∧ (∀ i, MeasurableSet (Ω i)) ∧
      Pairwise (Function.onFun Disjoint Ω) ∧ (⋃ i, Ω i) = univ ∧
      (∀ i, ∀ z ∈ Ω i, h i z ≠ 0 ∧ C⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖) ∧
      (∀ i z, ‖h i z‖ ≤ C * Real.exp (ψ z)) := by
  obtain ⟨R, -, hmR⟩ := hm
  obtain ⟨Cd, hCd⟩ := hd
  have hw : WeightClassPlane ψ μ Cd R :=
    ⟨hψ, ⟨fun z r hr h2 ↦ hCd z r hr h2, hmR,
      fun K hKc ↦ hψ.finite_of_compact K (subset_univ K) hKc⟩⟩
  obtain ⟨n, M, C, ε, -, hC, -, hall⟩ := prop2_plane_quant Cd R
  obtain ⟨h, hh, -, -, hcov, hgood, hup⟩ := hall ψ μ hw
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos (by exact_mod_cast hC)
  obtain ⟨Ω, hΩm, hΩG, hdisj, hU⟩ := Prop2.partition_of_cover MeasurableSet.univ
    (fun i ↦ {z | ∀ w ∈ {w | h i w = 0}, ε * massRadius μ w ≤ dist z w})
    (fun i ↦ Prop2.measurableSet_goodSet_plane _ _ _) (fun z _ ↦ by
      obtain ⟨i, hi⟩ := hcov z
      exact ⟨i, fun w hw0 ↦ hi w hw0⟩)
  refine ⟨n, h, Ω, C, hC0, hh, hΩm, hdisj, hU, fun i z hz ↦ ?_, hup⟩
  obtain ⟨hzG, -⟩ := hΩG i hz
  have hl := (hgood i z (fun w hw0 ↦ hzG w hw0)).1
  refine ⟨fun h0 ↦ ?_, hl⟩
  rw [h0, norm_zero] at hl
  have : 0 < (C : ℝ)⁻¹ * Real.exp (ψ z) := by positivity
  linarith

/-- Uniform version for BOC (M11 §8.3): constants depend only on `a ≤ b`. -/
theorem prop2_disc_unif {a b : ℝ} (ha : 0 < a) :
    ∃ (n : ℕ) (ε C : ℝ), 0 < ε ∧ 0 < C ∧ ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ),
      IsSubharmonicWeight 𝔻 ψ μ → ENNReal.ofReal a • hypArea ≤ μ →
      μ ≤ ENNReal.ofReal b • hypArea →
      ∃ h : Fin n → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (h i) 𝔻) ∧
        (∀ z ∈ 𝔻, ∃ i, ∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) ∧
        (∀ i, ∀ z ∈ 𝔻, ‖h i z‖ ≤ C * Real.exp (ψ z)) ∧
        ∀ i, ∀ z ∈ 𝔻, (∀ w ∈ 𝔻, h i w = 0 → ε * massRadiusDisc μ w ≤ hypDist z w) →
          C⁻¹ * Real.exp (ψ z) ≤ ‖h i z‖ := by
  obtain ⟨Cd, R₀, -, hcl⟩ := Prop2.measClassDisc_of_hypArea ha
  obtain ⟨n, M, C, ε, -, hC, hε, hall⟩ := prop2_disc_quant Cd R₀
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos (by exact_mod_cast hC)
  refine ⟨n, ε, C, hε, hC0, fun ψ μ hψ h₁ h₂ ↦ ?_⟩
  obtain ⟨h, hh, -, -, hcov, hgood, hup⟩ := hall ψ μ ⟨hψ, hcl μ hψ.carried h₁ h₂⟩
  exact ⟨h, hh, hcov, hup, fun i z hz hg ↦ (hgood i z hz hg).1⟩

end OC
