/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.Defs
import TesiOrtegaCerda.Chapter3.Bergman.Theorem61
import TesiOrtegaCerda.Chapter3.Bergman.Stability

/-!
# Necessity in Theorem 3.2: separation and stability (steps E1 to E3)

The weighted space of the disc `F²_α` is the Bergman space `B²_{α-1}`. A sequence which satisfies
the upper sampling inequality is a finite union of separated sequences, and the lower inequality
is stable under small perturbations of the points.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Interpolation

open Tesi.Bergman (disc rho normalized SeparatedBy)

variable {α : ℝ} {f : ℂ → ℂ} {Λ : Set ℂ}

/-- The integral `∫ |f|² (1 - |z|²)^{α-1} dm` over the disc. -/
noncomputable def sqNorm (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Tesi.Bergman.weight (α - 1)

/-- The term `|f(a)|² (1 - |a|²)^{α+1}` of the sum over a sequence. -/
noncomputable def sqVal (α : ℝ) (f : ℂ → ℂ) (a : ℂ) : ℝ≥0∞ :=
  ‖normalized 2 (α - 1) f a‖ₑ ^ (2 : ℝ)

/-- The lower sampling inequality with constant `A`. -/
def LowerIneq (α : ℝ) (Λ : Set ℂ) (A : ℝ) : Prop :=
  ∀ f, DifferentiableOn ℂ f disc → sqNorm α f < ∞ →
    ENNReal.ofReal A * sqNorm α f ≤ ∑' a : Λ, sqVal α f a

theorem one_sub_norm_sq_pos' {z : ℂ} (hz : z ∈ disc) : 0 < 1 - ‖z‖ ^ 2 := by
  have := mem_ball_zero_iff.1 hz
  nlinarith [norm_nonneg z]

/-! ### The norms of `F²_α` -/

theorem bergmanNormSq_discWeight (α : ℝ) (f : ℂ → ℂ) :
    BOC.bergmanNormSq (discWeight α) f = sqNorm α f := by
  rw [sqNorm, Tesi.Bergman.weight, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have h := one_sub_norm_sq_pos' hz
  have e : Real.exp (-discWeight α z) / (1 - ‖z‖ ^ 2) = (1 - ‖z‖ ^ 2) ^ (α - 1) := by
    rw [Real.rpow_sub_one h.ne', Real.rpow_def_of_pos h, discWeight, one_div, Real.log_inv,
      mul_neg, neg_neg, mul_comm]
  simp only [Pi.mul_apply]
  rw [mul_div_assoc, e, mul_comm (‖f z‖ ^ 2), ENNReal.ofReal_mul (Real.rpow_nonneg h.le _),
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

theorem diskSeqNormSq_discWeight (α : ℝ) (hΛ : Λ ⊆ disc) (c : ℂ → ℂ) :
    BOC.diskSeqNormSq (discWeight α) Λ c = ∑' a : Λ, sqVal α c a := by
  refine tsum_congr fun a ↦ ?_
  have ha := hΛ a.property
  have h := one_sub_norm_sq_pos' ha
  rw [sqVal, Tesi.Bergman.enorm_normalized_rpow one_le_two ha, Real.rpow_two]
  have e : Real.exp (-discWeight α a) * (1 - ‖(a : ℂ)‖ ^ 2) =
      (1 - ‖(a : ℂ)‖ ^ 2) ^ (α - 1 + 2) := by
    rw [show α - 1 + 2 = α + 1 by ring, Real.rpow_add_one h.ne', Real.rpow_def_of_pos h,
      discWeight, one_div, Real.log_inv, mul_neg, neg_neg, mul_comm α]
  rw [mul_assoc, e]

theorem sqNorm_eq_bergmanNorm (hf : DifferentiableOn ℂ f disc) :
    sqNorm α f = Tesi.Bergman.bergmanNorm 2 (α - 1) f ^ (2 : ℝ) :=
  Tesi.Bergman.lintegral_enorm_rpow_eq one_le_two hf

theorem sqVal_eq (α : ℝ) (f : ℂ → ℂ) {a : ℂ} (ha : a ∈ disc) :
    sqVal α f a = ENNReal.ofReal ((‖f a‖ * (1 - ‖a‖ ^ 2) ^ ((α + 1) / 2)) ^ 2) := by
  have h := one_sub_norm_sq_pos' ha
  rw [sqVal, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two, normalized, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h.le _), mul_comm,
    show (α - 1 + 2) / 2 = (α + 1) / 2 by ring]

/-! ### Peak functions -/

/-- For `β > 1` and each point `ζ` there is a holomorphic function `g` with
`|g(w)| (1 - |w|²)^{β/2} = (1 - ρ(ζ,w)²)^{β/2}`, with norm in `B²_{β-2}` independent of `ζ`. -/
theorem exists_peak {β : ℝ} (hβ : 1 < β) : ∃ G : ℝ≥0∞, G ≠ ∞ ∧ ∀ ζ ∈ disc,
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disc ∧
      ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂Tesi.Bergman.weight (β - 2) ≤ G ∧
      ∀ w ∈ disc, ‖g w‖ * (1 - ‖w‖ ^ 2) ^ (β / 2) = (1 - rho ζ w ^ 2) ^ (β / 2) := by
  have hb : -1 < β - 2 := by linarith
  have : IsFiniteMeasure (Tesi.Bergman.weight (β - 2)) :=
    ⟨Tesi.Bergman.weight_univ_lt_top hb⟩
  have h1 : MemLp (fun _ : ℂ ↦ (1 : ℂ)) (ENNReal.ofReal 2) (Tesi.Bergman.weight (β - 2)) :=
    memLp_const 1
  have hone : Tesi.Bergman.MemBergman 2 (β - 2) (fun _ ↦ 1) :=
    ⟨differentiableOn_const 1, h1.eLpNorm_lt_top⟩
  refine ⟨Tesi.Bergman.bergmanNorm 2 (β - 2) (fun _ ↦ 1) ^ (2 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg zero_le_two hone.2.ne, fun ζ hζ ↦ ?_⟩
  obtain ⟨g, hg, hgn, hgv⟩ := Tesi.Bergman.exists_transform one_le_two hζ hone
  refine ⟨g, hg.1, ?_, fun w hw ↦ ?_⟩
  · rw [Tesi.Bergman.lintegral_enorm_rpow_eq one_le_two hg.1, hgn]
  have h := hgv w hw
  have hm : ‖Tesi.Bergman.mobius ζ w‖ = rho ζ w := norm_div _ _
  have hs : (β - 2 + 2) / 2 = β / 2 := by ring
  have hw0 := one_sub_norm_sq_pos' hw
  have hm1 : 0 ≤ 1 - rho ζ w ^ 2 := by
    have : rho ζ w < 1 := by
      rw [Tesi.Bergman.rho_eq_pseudoHyperbolicExpr]
      exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (mem_ball_zero_iff.1 hζ)
        (mem_ball_zero_iff.1 hw)
    have h0 : 0 ≤ rho ζ w := by
      rw [rho]
      positivity
    nlinarith
  rw [normalized, normalized, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hs, hm,
    Real.norm_of_nonneg (Real.rpow_nonneg hw0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hm1 _), norm_one, mul_one] at h
  rw [mul_comm, h]

/-! ### E1: finite union of separated sequences -/

/-- The upper inequality bounds the number of points in the discs `ρ(ζ, ·) ≤ 1/2`. -/
theorem exists_card_le (hα : 0 < α) {Γ : Set ℂ} (hΓ : Γ ⊆ disc) (B : ℝ≥0)
    (hB : ∀ f, DifferentiableOn ℂ f disc → sqNorm α f < ∞ →
      ∑' a : Γ, sqVal α f a ≤ B * sqNorm α f) :
    ∃ n : ℕ, ∀ ζ ∈ disc, ∀ s : Finset ℂ, (∀ a ∈ s, a ∈ Γ ∧ rho ζ a ≤ 1 / 2) → s.card ≤ n := by
  obtain ⟨G, hG, hpeak⟩ := exists_peak (show 1 < α + 1 by linarith)
  set c : ℝ := (3 / 4) ^ (α + 1) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hfin : (B : ℝ≥0∞) * G ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hG
  refine ⟨⌊((B : ℝ≥0∞) * G).toReal / c⌋₊, fun ζ hζ s hs ↦ Nat.le_floor ?_⟩
  obtain ⟨g, hg, hgn, hgv⟩ := hpeak ζ hζ
  rw [show α + 1 - 2 = α - 1 by ring] at hgn
  have hlow : ∀ a ∈ s, ENNReal.ofReal c ≤ sqVal α g a := by
    intro a ha
    have had := hΓ (hs a ha).1
    rw [sqVal_eq α g had, hgv a had]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ rho ζ a := by
      rw [rho]
      positivity
    have h1 : 3 / 4 ≤ 1 - rho ζ a ^ 2 := by nlinarith [(hs a ha).2]
    have h2 : 0 ≤ 1 - rho ζ a ^ 2 := by linarith
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2, Nat.cast_ofNat,
      div_mul_cancel₀ _ (two_ne_zero' ℝ), hc]
    exact Real.rpow_le_rpow (by norm_num) h1 (by linarith)
  have hsum : (s.card : ℝ≥0∞) * ENNReal.ofReal c ≤ B * G := by
    classical
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal c = ∑ _a ∈ s, ENNReal.ofReal c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ s, sqVal α g a := Finset.sum_le_sum hlow
      _ = ∑' a : (s : Set ℂ), sqVal α g a := (Finset.tsum_subtype' s _).symm
      _ ≤ ∑' a : Γ, sqVal α g a :=
          tsum_mono_subtype _ fun a ha ↦ (hs a ha).1
      _ ≤ B * sqNorm α g := hB g hg (hgn.trans_lt hG.lt_top)
      _ ≤ B * G := mul_le_mul_right hgn _
  have h := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc0.le] at h
  exact (le_div_iff₀ hc0).2 h

/-- A maximal subset of `Λ` with mutual pseudohyperbolic distances at least `h`. -/
theorem exists_maximal_sep (Λ : Set ℂ) {h : ℝ} (hh : 0 < h) :
    ∃ M ⊆ Λ, SeparatedBy h M ∧ ∀ a ∈ Λ, ∃ b ∈ M, rho a b < h := by
  obtain ⟨M, hM⟩ : ∃ M, Maximal (· ∈ {S : Set ℂ | S ⊆ Λ ∧ SeparatedBy h S}) M := by
    refine zorn_subset _ fun t ht hc ↦ ⟨⋃₀ t, ⟨sUnion_subset fun s hs ↦ (ht hs).1, ?_⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro a ⟨s, hs, ha⟩ b ⟨s', hs', hb⟩ hab
    rcases hc.total hs hs' with hss | hss
    · exact (ht hs').2 a (hss ha) b hb hab
    · exact (ht hs).2 a ha b (hss hb) hab
  refine ⟨M, hM.1.1, hM.1.2, fun a ha ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have haM : a ∉ M := fun haM ↦ by
    have := hcon a haM
    simp [rho] at this
    linarith
  have hins : insert a M ∈ {S : Set ℂ | S ⊆ Λ ∧ SeparatedBy h S} := by
    refine ⟨insert_subset ha hM.1.1, ?_⟩
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact absurd rfl hxy
    · exact hcon y hy
    · rw [Tesi.Bergman.rho_comm]
      exact hcon x hx
    · exact hM.1.2 x hx y hy hxy
  exact haM (hM.2 hins (subset_insert a M) (mem_insert a M))

/-- `k` disjoint separated subsets, each maximal in what the previous ones leave. -/
private theorem exists_layers (Γ : Set ℂ) (k : ℕ) :
    ∃ G : Fin k → Set ℂ, (∀ i, G i ⊆ Γ ∧ SeparatedBy (1 / 2) (G i)) ∧
      Pairwise (Function.onFun Disjoint G) ∧
      ∀ a ∈ Γ, (∀ i, a ∉ G i) → ∀ i, ∃ b ∈ G i, rho a b < 1 / 2 := by
  induction k with
  | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ _ i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨G, hG, hdisj, hmax⟩ := ih
    obtain ⟨M, hMsub, hMsep, hMmax⟩ :=
      exists_maximal_sep (Γ \ ⋃ i, G i) (h := 1 / 2) (by norm_num)
    have hMdisj : ∀ i, Disjoint (G i) M := fun i ↦
      Set.disjoint_left.2 fun x hx hxM ↦ (hMsub hxM).2 (mem_iUnion.2 ⟨i, hx⟩)
    refine ⟨Fin.snoc G M, fun i ↦ ?_, fun i j hij ↦ ?_, fun a ha hnot i ↦ ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact ⟨hMsub.trans sdiff_subset, hMsep⟩
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact hG i
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          rw [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hMdisj j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
          exact hMdisj i
        | cast j =>
          rw [Function.onFun, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdisj fun h ↦ hij (congrArg Fin.castSucc h)
    · have hnot' : ∀ i, a ∉ G i := fun i ↦ by simpa only [Fin.snoc_castSucc] using hnot i.castSucc
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact hMmax a ⟨ha, fun h ↦ (mem_iUnion.1 h).elim hnot'⟩
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact hmax a ha hnot' i

/-- A set with at most `n` points in each disc `ρ(ζ, ·) ≤ 1/2` is the union of `n` separated
sets. -/
theorem exists_sep_pieces {Γ : Set ℂ} (hΓ : Γ ⊆ disc) {n : ℕ}
    (hn : ∀ ζ ∈ disc, ∀ s : Finset ℂ, (∀ a ∈ s, a ∈ Γ ∧ rho ζ a ≤ 1 / 2) → s.card ≤ n) :
    ∃ G : Fin n → Set ℂ, (∀ i, G i ⊆ Γ ∧ SeparatedBy (1 / 2) (G i)) ∧ Γ = ⋃ i, G i := by
  classical
  obtain ⟨G, hG, hdisj, hmax⟩ := exists_layers Γ n
  refine ⟨G, hG, Subset.antisymm (fun a ha ↦ ?_) (iUnion_subset fun i ↦ (hG i).1)⟩
  by_contra hcon
  have hnot : ∀ i, a ∉ G i := fun i hi ↦ hcon (mem_iUnion.2 ⟨i, hi⟩)
  choose b hb hbρ using hmax a ha hnot
  have hinj : Function.Injective b := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hb i) (hij ▸ hb j)
  have ha' : a ∉ Finset.univ.image b := by
    rw [Finset.mem_image]
    rintro ⟨i, -, h⟩
    exact hnot i (h ▸ hb i)
  have hcard := hn a (hΓ ha) (insert a (Finset.univ.image b)) fun x hx ↦ by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨ha, by simp [rho]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(hG i).1 (hb i), (hbρ i).le⟩
  rw [Finset.card_insert_of_notMem ha', Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-! ### E2, E3: stability of the lower inequality -/

/-- The perturbation estimate for a finite union of `n` separated sets. -/
theorem exists_sum_sqVal_sub_le (hα : 0 < α) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : Fin n → Set ℂ),
    (∀ i, G i ⊆ disc ∧ SeparatedBy (1 / 2) (G i)) → ∀ Λ ⊆ ⋃ i, G i,
    ∀ (e : ℂ → ℂ) (h : ℝ), 0 ≤ h → h ≤ 1 / 8 → (∀ a ∈ Λ, e a ∈ disc ∧ rho a (e a) ≤ h) →
    ∀ f, DifferentiableOn ℂ f disc →
      ∑' a : Λ, ‖normalized 2 (α - 1) f a - normalized 2 (α - 1) f (e a)‖ₑ ^ (2 : ℝ) ≤
        n * ENNReal.ofReal ((K * h) ^ 2) * sqNorm α f := by
  obtain ⟨K, hK0, hK⟩ := Tesi.Bergman.exists_lpNormE_sub_le one_le_two
    (show -1 < α - 1 by linarith) (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨K, hK0, fun n G hG Λ hΛ e h hh0 hh he f hf ↦ ?_⟩
  set F : ℂ → ℝ≥0∞ := fun a ↦
    ‖normalized 2 (α - 1) f a - normalized 2 (α - 1) f (e a)‖ₑ ^ (2 : ℝ)
  have hpiece : ∀ i, ∑' a : (Λ ∩ G i : Set ℂ), F a ≤
      ENNReal.ofReal ((K * h) ^ 2) * sqNorm α f := by
    intro i
    have h1 := hK (Λ ∩ G i) (inter_subset_right.trans (hG i).1)
      (fun a ha b hb hab ↦ (hG i).2 a ha.2 b hb.2 hab) e h hh0 (by linarith)
      (fun a ha ↦ he a ha.1) f hf
    have h2 := ENNReal.rpow_le_rpow h1 zero_le_two
    rw [Tesi.Bergman.lpNormE, ← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ),
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← sqNorm_eq_bergmanNorm hf,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK0.le hh0) zero_le_two, Real.rpow_two] at h2
    exact h2
  have hcover : Λ ⊆ ⋃ i, Λ ∩ G i := fun a ha ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hΛ ha)
    exact mem_iUnion.2 ⟨i, ha, hi⟩
  calc ∑' a : Λ, F a ≤ ∑' a : (⋃ i, Λ ∩ G i), F a := tsum_mono_subtype F hcover
    _ ≤ ∑ i, ∑' a : (Λ ∩ G i : Set ℂ), F a := tsum_iUnion_le F _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal ((K * h) ^ 2) * sqNorm α f :=
        Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = n * ENNReal.ofReal ((K * h) ^ 2) * sqNorm α f := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Step E3**: the lower inequality survives a small perturbation of the points, with a quarter
of the constant. -/
theorem exists_stability (hα : 0 < α) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : Fin n → Set ℂ),
    (∀ i, G i ⊆ disc ∧ SeparatedBy (1 / 2) (G i)) → ∀ Λ ⊆ ⋃ i, G i,
    ∀ A : ℝ, LowerIneq α Λ A → ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 8 →
    n * (K * h) ^ 2 ≤ A / 4 → ∀ e : ℂ → ℂ, (∀ a ∈ Λ, e a ∈ disc ∧ rho a (e a) ≤ h) →
    ∀ f, DifferentiableOn ℂ f disc → sqNorm α f < ∞ →
      ENNReal.ofReal (A / 4) * sqNorm α f ≤ ∑' a : Λ, sqVal α f (e a) := by
  obtain ⟨K, hK0, hK⟩ := exists_sum_sqVal_sub_le hα
  refine ⟨K, hK0, fun n G hG Λ hΛ A hlow h hh0 hh hsmall e he f hf hfin ↦ ?_⟩
  set X := ∑' a : Λ, sqVal α f (e a)
  set D := ∑' a : Λ, ‖normalized 2 (α - 1) f a - normalized 2 (α - 1) f (e a)‖ₑ ^ (2 : ℝ)
  set N := sqNorm α f
  have hD : D ≤ ENNReal.ofReal (A / 4) * N := by
    refine (hK n G hG Λ hΛ e h hh0 hh he f hf).trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal hsmall
  have hsplit : ∑' a : Λ, sqVal α f a ≤ 2 * X + 2 * D := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun a ↦ ?_
    set x := normalized 2 (α - 1) f a
    set y := normalized 2 (α - 1) f (e a)
    have h1 : ‖x‖ₑ ≤ ‖y‖ₑ + ‖x - y‖ₑ := by
      have := eNorm_add_le y (x - y)
      rwa [add_sub_cancel] at this
    refine (ENNReal.rpow_le_rpow h1 zero_le_two).trans ?_
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans_eq ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, mul_add]
    rfl
  have h4 : ENNReal.ofReal A = 4 * ENNReal.ofReal (A / 4) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
      mul_div_cancel₀ _ (four_ne_zero' ℝ)]
  set Q := ENNReal.ofReal (A / 4) * N with hQ
  have hQt : Q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have h5 : 2 * Q + 2 * Q ≤ 2 * X + 2 * Q := by
    calc 2 * Q + 2 * Q = ENNReal.ofReal A * N := by
          rw [h4, hQ]
          ring
      _ ≤ 2 * X + 2 * D := (hlow f hf hfin).trans hsplit
      _ ≤ 2 * X + 2 * Q := by gcongr
  have h6 : 2 * Q ≤ 2 * X :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hQt)).1 h5
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h6

end Tesi.Interpolation
