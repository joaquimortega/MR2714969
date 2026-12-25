/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.InterpNecessity.JensenAux

/-!
# Test functions for `BD.jensen_density_bound` (M10, Step 2)

Given an interpolating sequence `Γ`, a point `z` and `ε ∈ (0, 1/2]`, we construct (Case 1: `z` is
close to a point of `Γ`; Case 2: it is not) an entire function `f` with `f z = exp (φ z)`,
`‖f‖_{φ+ε|·-z|², p} ≤ C ε^{-1/2}`, and `#(Γ ∩ B(z, s+δ)) ≤ #{zeros of f in B(z,s)} + 1`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Move `w` radially towards `z` by the distance `d`. -/
def radShift (z : ℂ) (d : ℝ) (w : ℂ) : ℂ := w - ((d / ‖w - z‖ : ℝ) : ℂ) * (w - z)

lemma radShift_dist {z γ : ℂ} {d : ℝ} (hd : 0 ≤ d) (hdist : d ≤ ‖γ - z‖) :
    dist (radShift z d γ) γ = d ∧ dist (radShift z d γ) z = ‖γ - z‖ - d :=
  radial_shift_dist_eq hd hdist

/-- Interpolation with a norm bound from the interpolation constant. -/
lemma exists_interp_with_norm {φ : ℂ → ℝ} {p : ℝ≥0∞} {Γ' : Set ℂ} {C : ℝ≥0}
    (hC : interpConst φ p Γ' ≤ C) (a : ℂ → ℂ) (ha : seqNorm φ p Γ' a < ∞) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ', f γ = a γ) ∧
      fockNorm φ p f ≤ ((C : ℝ≥0∞) + 1) * seqNorm φ p Γ' a := by
  have hlt : interpConst φ p Γ' < (C : ℝ≥0∞) + 1 :=
    hC.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero)
  obtain ⟨M, hM, hMlt⟩ := sInf_lt_iff.mp hlt
  obtain ⟨f, hf, hfa, hfn⟩ := hM a ha
  exact ⟨f, hf, hfa, hfn.trans (mul_le_mul_left hMlt.le _)⟩

/-- **Case 2** of Step 2: every point of `Γ` is at distance `≥ 2δ` from `z`. -/
lemma case2_test_function {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    {δ6 : ℝ} {C₀ : ℝ≥0}
    (he : ∀ e : Γ → ℂ, (∀ γ : Γ, dist (e γ) γ < δ6) →
      Function.Injective e ∧ IsInterpolating φ p (Set.range e) ∧
        interpConst φ p (Set.range e) ≤ C₀)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hηδ : 4 * δ ≤ η) (hδ6 : δ < δ6)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) :
    ∃ K : ℝ≥0, ∀ z : ℂ, (∀ γ ∈ Γ, 2 * δ ≤ dist z γ) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ f : ℂ → ℂ, MemFock (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ∧ f z = Real.exp (φ z) ∧
        fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ≤
          K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) ∧
        ∀ s : ℝ, (Γ ∩ ball z (s + δ)).ncard ≤ {w | w ∈ ball z s ∧ f w = 0}.ncard := by
  obtain ⟨K, -, h7⟩ := lemma7_function_uniform hφ hp (η := η / 2) (δ := δ) (by positivity) hδ C₀
  refine ⟨K, fun z hz ε hε hε1 ↦ ?_⟩
  have hnorm : ∀ γ ∈ Γ, 2 * δ ≤ ‖γ - z‖ := fun γ hγ ↦ by
    rw [← dist_eq_norm, dist_comm]; exact hz γ hγ
  have hd : ∀ γ : Γ, dist (radShift z δ γ) γ = δ ∧ dist (radShift z δ γ) z = ‖(γ : ℂ) - z‖ - δ :=
    fun γ ↦ radShift_dist hδ.le (by linarith [hnorm γ γ.2])
  obtain ⟨hinj, -, hC⟩ := he (fun γ ↦ radShift z δ γ) (fun γ ↦ by rw [(hd γ).1]; exact hδ6)
  have hsep' : ∀ a ∈ Set.range (fun γ : Γ ↦ radShift z δ γ), ∀ b ∈ Set.range
      (fun γ : Γ ↦ radShift z δ γ), a ≠ b → η / 2 ≤ dist a b := by
    rintro _ ⟨γ1, rfl⟩ _ ⟨γ2, rfl⟩ hne
    have h12 : (γ1 : ℂ) ≠ γ2 := fun h ↦ hne (congrArg (fun w ↦ radShift z δ w) h)
    have h1 := hsep γ1 γ1.2 γ2 γ2.2 h12
    have := dist_triangle4 (γ1 : ℂ) (radShift z δ γ1) (radShift z δ γ2) γ2
    have e1 : dist (γ1 : ℂ) (radShift z δ γ1) = δ := by rw [dist_comm]; exact (hd γ1).1
    rw [e1, (hd γ2).1] at this
    linarith
  obtain ⟨f, hf, hfz, hfΓ, hfn⟩ := h7 _ hsep' hC z (by
    rintro _ ⟨γ, rfl⟩
    rw [dist_comm, (hd γ).2]; linarith [hnorm γ γ.2]) ε hε hε1
  refine ⟨f, hf, hfz, hfn, fun s ↦ ?_⟩
  have hfz0 : f z ≠ 0 := by rw [hfz]; exact_mod_cast (Real.exp_pos _).ne'
  refine Set.ncard_le_ncard_of_injOn (radShift z δ) (fun γ hγ ↦ ⟨?_, ?_⟩) ?_
    (zeros_finite hf.1 hfz0 s)
  · have h := (hd ⟨γ, hγ.1⟩).2
    rw [mem_ball, h]
    have := hγ.2; rw [mem_ball, dist_eq_norm] at this
    linarith
  · exact hfΓ _ ⟨⟨γ, hγ.1⟩, rfl⟩
  · intro γ1 hγ1 γ2 hγ2 h
    exact congrArg Subtype.val (hinj (a₁ := ⟨γ1, hγ1.1⟩) (a₂ := ⟨γ2, hγ2.1⟩) h)

/-- **Case 1** of Step 2: `z` is within `2δ` of a (unique) point `γ0` of `Γ`; `γ0` is moved to
`z` and the other points are moved radially by `2δ`. -/
lemma case1_test_function {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    {δ6 : ℝ} {C₀ : ℝ≥0}
    (he : ∀ e : Γ → ℂ, (∀ γ : Γ, dist (e γ) γ < δ6) →
      Function.Injective e ∧ IsInterpolating φ p (Set.range e) ∧
        interpConst φ p (Set.range e) ≤ C₀)
    {η δ : ℝ} (hδ : 0 < δ) (hηδ : 4 * δ ≤ η) (hδ6 : 2 * δ < δ6)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b)
    {z γ0 : ℂ} (hγ0 : γ0 ∈ Γ) (hz : dist z γ0 < 2 * δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, MemFock (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ∧ f z = Real.exp (φ z) ∧
      fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ≤ (C₀ : ℝ≥0∞) + 1 ∧
      ∀ s : ℝ, (Γ ∩ ball z (s + δ)).ncard ≤ {w | w ∈ ball z s ∧ f w = 0}.ncard + 1 := by
  classical
  set e0 : ℂ → ℂ := fun w ↦ if w = γ0 then z else radShift z (2 * δ) w with he0
  have hnorm : ∀ γ ∈ Γ, γ ≠ γ0 → 2 * δ ≤ ‖γ - z‖ := fun γ hγ hne ↦ by
    have h1 := hsep γ hγ γ0 hγ0 hne
    have h2 := dist_triangle γ z γ0
    have h3 : dist γ z = ‖γ - z‖ := dist_eq_norm _ _
    linarith
  have hd : ∀ γ : Γ, dist (e0 γ) γ < δ6 := fun γ ↦ by
    by_cases h : (γ : ℂ) = γ0
    · simp only [he0, h, ite_true]; rw [dist_comm] at hz ⊢; linarith
    · simp only [he0, h, ite_false]
      rw [(radShift_dist (by linarith) (hnorm γ γ.2 h)).1]; exact hδ6
  obtain ⟨hinj, -, hC⟩ := he (fun γ ↦ e0 γ) hd
  have hz' : z ∈ Set.range (fun γ : Γ ↦ e0 γ) := ⟨⟨γ0, hγ0⟩, by simp [he0]⟩
  obtain ⟨f, hf, hfa, hfn⟩ := exists_interp_with_norm hC
    (fun w ↦ if w = z then (Real.exp (φ z) : ℂ) else 0)
    (by rw [seqNorm_single_exp_eq hp hz']; exact ENNReal.one_lt_top)
  rw [seqNorm_single_exp_eq hp hz', mul_one] at hfn
  have hφc : Continuous φ := hφ.subharmonic.continuous
  have hle := fockNorm_add_quadratic_le hφc z hε.le p f hf.1.continuous
  have hfz : f z = Real.exp (φ z) := by rw [hfa z hz']; simp
  have hzero : ∀ γ ∈ Γ, γ ≠ γ0 → f (e0 γ) = 0 := fun γ hγ hne ↦ by
    rw [hfa _ ⟨⟨γ, hγ⟩, rfl⟩]
    have : e0 γ ≠ z := fun h ↦ hne (congrArg Subtype.val
      (hinj (a₁ := ⟨γ, hγ⟩) (a₂ := ⟨γ0, hγ0⟩) (by simpa [he0] using h)))
    simp [this]
  refine ⟨f, ⟨hf.1, (hle.trans_lt hf.2)⟩, hfz, hle.trans hfn, fun s ↦ ?_⟩
  have hfz0 : f z ≠ 0 := by rw [hfz]; exact_mod_cast (Real.exp_pos _).ne'
  have hZ := zeros_finite hf.1 hfz0 s
  set A := Γ ∩ ball z (s + δ)
  have hmaps : Set.MapsTo e0 (A \ {γ0}) {w | w ∈ ball z s ∧ f w = 0} := by
    intro γ hγ
    have hne : γ ≠ γ0 := hγ.2
    refine ⟨?_, hzero γ hγ.1.1 hne⟩
    have h := (radShift_dist (z := z) (γ := γ) (d := 2 * δ) (by linarith)
      (hnorm γ hγ.1.1 hne)).2
    have : e0 γ = radShift z (2 * δ) γ := by simp [he0, hne]
    rw [this, mem_ball, h]
    have := hγ.1.2; rw [mem_ball, dist_eq_norm] at this
    linarith
  have hinjOn : Set.InjOn e0 (A \ {γ0}) := fun γ1 h1 γ2 h2 h ↦
    congrArg Subtype.val (hinj (a₁ := ⟨γ1, h1.1.1⟩) (a₂ := ⟨γ2, h2.1.1⟩) h)
  have hfin : (A \ {γ0}).Finite := Set.Finite.of_injOn hmaps hinjOn hZ
  calc A.ncard ≤ (insert γ0 (A \ {γ0})).ncard :=
        Set.ncard_le_ncard (fun x hx ↦ by
          by_cases h : x = γ0
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩) (hfin.insert _)
    _ ≤ (A \ {γ0}).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ _ := by
        have := Set.ncard_le_ncard_of_injOn e0 hmaps hinjOn hZ
        omega

/-- **Step 1–2 of (6.1):** fixed `δ` and `C_*`, and for every `(z, ε)` a test function `f`. -/
lemma exists_test_function {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    ∃ δ Cs : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < Cs ∧ ∀ (z : ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ f : ℂ → ℂ, MemFock (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ∧ f z = Real.exp (φ z) ∧
        (fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f).toReal ≤ Cs * ε ^ (-(1 / 2 : ℝ)) ∧
        ∀ s : ℝ, (Γ ∩ ball z (s + δ)).ncard ≤ {w | w ∈ ball z s ∧ f w = 0}.ncard + 1 := by
  obtain ⟨η, hη, hsep⟩ := prop3 hφ hp hI
  obtain ⟨δ6, C₀, hδ6, -, he⟩ := lemma6 hφ hp hI
  set δ1 : ℝ := min 1 (min δ6 η)
  have hδ1pos : 0 < δ1 := lt_min one_pos (lt_min hδ6 hη)
  have hδ1η : δ1 ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hδ1δ6 : δ1 ≤ δ6 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1one : δ1 ≤ 1 := min_le_left _ _
  set δ : ℝ := δ1 / 4 with hδdef
  have hδ : 0 < δ := div_pos hδ1pos (by norm_num)
  obtain ⟨K, hK2⟩ := case2_test_function hφ hp he hη hδ (by linarith) (by linarith) hsep
  refine ⟨δ, max ((C₀ : ℝ) + 1) K, hδ, by linarith, lt_max_of_lt_left (by positivity),
    fun z ε hε hε2 ↦ ?_⟩
  have hεp : 1 ≤ ε ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε (by linarith) (by norm_num)
  have hpos : 0 ≤ max ((C₀ : ℝ) + 1) K * ε ^ (-(1 / 2 : ℝ)) :=
    by positivity
  suffices hmain : ∃ f : ℂ → ℂ, MemFock (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ∧
      f z = Real.exp (φ z) ∧ fockNorm (fun w ↦ φ w + ε * ‖w - z‖ ^ 2) p f ≤
        ENNReal.ofReal (max ((C₀ : ℝ) + 1) K * ε ^ (-(1 / 2 : ℝ))) ∧
      ∀ s : ℝ, (Γ ∩ ball z (s + δ)).ncard ≤ {w | w ∈ ball z s ∧ f w = 0}.ncard + 1 by
    obtain ⟨f, hf, hfz, hfn, hcnt⟩ := hmain
    exact ⟨f, hf, hfz, ENNReal.toReal_le_of_le_ofReal hpos hfn, hcnt⟩
  by_cases h : ∃ γ0 ∈ Γ, dist z γ0 < 2 * δ
  · obtain ⟨γ0, hγ0, hz⟩ := h
    obtain ⟨f, hf, hfz, hfn, hcnt⟩ := case1_test_function hφ hp he hδ (by linarith)
      (by linarith) hsep hγ0 hz hε
    refine ⟨f, hf, hfz, hfn.trans ?_, hcnt⟩
    have : (C₀ : ℝ≥0∞) + 1 = ENNReal.ofReal ((C₀ : ℝ) + 1) := by
      rw [ENNReal.ofReal_add C₀.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_one]
    rw [this]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (C₀ : ℝ) + 1 ≤ max ((C₀ : ℝ) + 1) K := le_max_left _ _
      _ = max ((C₀ : ℝ) + 1) K * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hεp (by positivity)
  · push Not at h
    obtain ⟨f, hf, hfz, hfn, hcnt⟩ := hK2 z h ε hε (by linarith)
    refine ⟨f, hf, hfz, hfn.trans ?_, fun s ↦ (hcnt s).trans (Nat.le_succ _)⟩
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end BD
