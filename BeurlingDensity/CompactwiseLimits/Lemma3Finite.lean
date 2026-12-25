/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.CompactwiseLimits.Lemma3Aux

/-!
# M06 — Lemma 3, unit-sphere step for `1 ≤ p < ∞`

The core of Lemma 3 (pp. 255–256) for finite `p`: if `f ∈ 𝓕^p_ψ` has `‖f‖ = 1` and `Λ` is a
compactwise limit of translates `Γ - a_j`, then `‖f|Λ‖_{ψ,p} ≥ ε` for a constant `ε` independent of
`f`. Otherwise one builds, by solving a `∂̄`-problem, a function `g ∈ 𝓕^p_{φ_j}` of norm `≥ 1/2`
with small restriction to `Γ - a_j`, contradicting the sampling property of `Γ`.

The proof is split into: elementary `ℓ^q` lemmas, the tail estimate, the inner (`β₁`), shell
(`β₂`) and far (`β₃`) estimates of `‖g|Γ_j‖`, and the final assembly `lemma3_finite_unit`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Elementary `ℓ^q` and real-variable lemmas -/

/-- `ℓ^q` triangle-type inequality for pointwise bounds `u ≤ 2 (v + w)` on a finite index set. -/
lemma lp_sum_le_two_mul_add {ι : Type*} (S : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    (u v w : ι → ℝ≥0∞) (h : ∀ i ∈ S, u i ≤ ENNReal.ofReal 2 * (v i + w i)) :
    (∑ i ∈ S, u i ^ q) ^ (1 / q) ≤
      ENNReal.ofReal 2 * ((∑ i ∈ S, v i ^ q) ^ (1 / q) + (∑ i ∈ S, w i ^ q) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have h1 : (∑ i ∈ S, u i ^ q) ^ (1 / q) ≤
      (∑ i ∈ S, (ENNReal.ofReal 2 * (v i + w i)) ^ q) ^ (1 / q) :=
    ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦
      ENNReal.rpow_le_rpow (h i hi) hq0.le) (by positivity)
  have h2 : (∑ i ∈ S, (ENNReal.ofReal 2 * (v i + w i)) ^ q) ^ (1 / q) =
      ENNReal.ofReal 2 * (∑ i ∈ S, (v i + w i) ^ q) ^ (1 / q) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← Finset.mul_sum,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  exact h1.trans (h2.trans_le (by gcongr; exact ENNReal.Lp_add_le _ _ _ hq))

/-- A finite `ℓ^q` sum over an injective image inside `Λ` is bounded by `‖f|Λ‖_{ψ,p}`. -/
lemma finset_sum_rpow_le_seqNorm {ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp' : p ≠ ∞) (hq : 0 < p.toReal)
    {Λ : Set ℂ} (f : ℂ → ℂ) (S : Finset ℂ) (b : ℂ → ℂ) (hbΛ : ∀ γ ∈ S, b γ ∈ Λ)
    (hinj : Set.InjOn b S) :
    (∑ γ ∈ S, ENNReal.ofReal (‖f (b γ)‖ * Real.exp (-ψ (b γ))) ^ p.toReal) ^ (1 / p.toReal) ≤
      seqNorm ψ p Λ f := by
  simp only [seqNorm, hp', ↓reduceIte]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  let emb : S → Λ := fun γ ↦ ⟨b γ.1, hbΛ γ.1 γ.2⟩
  have hemb : Function.Injective emb := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  calc (∑ γ ∈ S, ENNReal.ofReal (‖f (b γ)‖ * Real.exp (-ψ (b γ))) ^ p.toReal)
      = ∑ γ : S, ENNReal.ofReal (‖f (emb γ)‖ * Real.exp (-ψ (emb γ))) ^ p.toReal := by
        rw [← Finset.sum_coe_sort S]
    _ = ∑' γ : S, ENNReal.ofReal (‖f (emb γ)‖ * Real.exp (-ψ (emb γ))) ^ p.toReal :=
        (tsum_fintype _).symm
    _ ≤ ∑' l : Λ, ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l)) ^ p.toReal :=
        tsum_comp_le_tsum_of_injective hemb
          (fun l : Λ ↦ ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l)) ^ p.toReal)

/-- A constant `ε/(N+1)` summed over at most `N` indices has `ℓ^q` norm at most `ε`. -/
lemma card_rpow_const_le {ι : Type*} (S : Finset ι) {N : ℕ} (hcard : S.card ≤ N) {q ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 < ε) :
    (∑ _γ ∈ S, ENNReal.ofReal (ε / (N + 1 : ℝ)) ^ q) ^ (1 / q) ≤ ENNReal.ofReal ε := by
  have hq0 : 0 < q := by linarith
  rw [Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hq0.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard_rpow : (S.card : ℝ) ^ (1 / q) ≤ (N + 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos S.card with hc0 | hc_pos
    · rw [hc0, Nat.cast_zero, Real.zero_rpow (by positivity)]; positivity
    · have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hc_pos
      have h2 := Real.rpow_le_self_of_one_le h1 (div_le_one_of_le₀ hq hq0.le)
      have h3 : (S.card : ℝ) ≤ N := by exact_mod_cast hcard
      linarith
  calc (S.card : ℝ) ^ (1 / q) * (ε / (N + 1 : ℝ))
      ≤ (N + 1 : ℝ) * (ε / (N + 1 : ℝ)) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Real-variable estimate: from `s ≤ 2t` and `x t ≤ y + e` get
`x s ≤ 2 (y + e)` in `ℝ≥0∞`. -/
lemma ofReal_mul_le_two_mul_add {x s t y e : ℝ} (hs : s ≤ 2 * t) (hx : 0 ≤ x)
    (hxt : x * t ≤ y + e) (hy : 0 ≤ y) (he : 0 ≤ e) :
    ENNReal.ofReal (x * s) ≤ ENNReal.ofReal 2 * (ENNReal.ofReal y + ENNReal.ofReal e) := by
  rw [← ENNReal.ofReal_add hy he, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc x * s ≤ x * (2 * t) := by gcongr
    _ = 2 * (x * t) := by ring
    _ ≤ 2 * (y + e) := by gcongr

/-- Existence of an injective map from the points of `Q` in `closedBall 0 (R-2)` to `Λ ∩ D'`
moving points by less than `ρ`, from Fréchet closeness of `Q` and `Λ` on `D' = closedBall 0 (R-1)`
(`2ρ < δ₀`, `ρ ≤ 1/2`, `Q` is `δ₀`-separated). -/
lemma exists_injective_close_map {Q Λ : Set ℂ} {R ρ δ₀ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : 2 * ρ < δ₀) (hρ1 : ρ ≤ 1 / 2)
    (hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ₀ ≤ dist u v)
    (hfr : frechetDist ((Q ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1)))
      ((Λ ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1))) < ENNReal.ofReal ρ)
    {A : Set ℂ} (hAQ : A ⊆ Q) (hAR : ∀ γ ∈ A, ‖γ‖ ≤ R - 2) :
    ∃ lam : A → ℂ, Function.Injective lam ∧
      (∀ γ : A, lam γ ∈ Λ ∩ closedBall (0 : ℂ) (R - 1)) ∧ ∀ γ : A, dist (γ : ℂ) (lam γ) < ρ := by
  have hlam_ex : ∀ γ : A, ∃ w ∈ Λ ∩ closedBall (0 : ℂ) (R - 1), dist (γ : ℂ) w < ρ :=
    fun ⟨γ, hγ⟩ ↦ by
    have hγD' : γ ∈ closedBall (0 : ℂ) (R - 1) :=
      mem_closedBall_zero_iff.mpr (by linarith [hAR γ hγ])
    have hinf : infEDist γ ((Λ ∩ closedBall (0 : ℂ) (R - 1)) ∪ frontier (closedBall 0 (R - 1))) <
        ENNReal.ofReal ρ :=
      (infEDist_le_frechetDist_of_mem (Or.inl ⟨hAQ hγ, hγD'⟩)).trans_lt hfr
    obtain ⟨w, hw, hdw⟩ := (infEDist_lt_ofReal_iff hρ_pos).mp hinf
    rcases hw with hwΛ | hwf
    · exact ⟨w, hwΛ, hdw⟩
    · exfalso
      rw [frontier_closedBall' 0 (R - 1), mem_sphere_iff_norm, sub_zero] at hwf
      have htri : R - 1 ≤ ‖γ‖ + dist γ w := by
        rw [← hwf]; simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w γ
      linarith [hAR γ hγ]
  choose lam hlam_mem hlam_dist using hlam_ex
  refine ⟨lam, ?_, hlam_mem, hlam_dist⟩
  intro γ₁ γ₂ heq
  by_contra hne
  have hne' : (γ₁ : ℂ) ≠ (γ₂ : ℂ) := fun he ↦ hne (Subtype.ext he)
  have hsep12 := hQsep γ₁.1 (hAQ γ₁.2) γ₂.1 (hAQ γ₂.2) hne'
  have htri : dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (γ₁ : ℂ) (lam γ₁) + dist (γ₂ : ℂ) (lam γ₂) := by
    have h2 : dist (lam γ₁) (γ₂ : ℂ) = dist (γ₂ : ℂ) (lam γ₂) := by rw [heq, dist_comm]
    calc dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (γ₁ : ℂ) (lam γ₁) + dist (lam γ₁) (γ₂ : ℂ) :=
          dist_triangle _ _ _
      _ = dist (γ₁ : ℂ) (lam γ₁) + dist (γ₂ : ℂ) (lam γ₂) := by rw [h2]
  linarith [hlam_dist γ₁, hlam_dist γ₂]

/-! ### The three estimates of `‖g|Γ_j‖` -/

/-- The local Plancherel–Pólya inequality (`plancherel_polya_local`) with constant `C`. -/
private def LocalPP (M δ : ℝ) (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
    ∀ (Γ : Set ℂ), (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (⋃ γ ∈ Γ, ball γ 1) →
        seqNorm φ p Γ f ≤ C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
          (volume.restrict (⋃ γ ∈ Γ, ball γ 1))

/-- Local Plancherel–Pólya with a real constant `C_loc ≥ C_loc₀`. -/
private lemma seqNorm_le_of_local {φ' : ℂ → ℝ} {ν : Measure ℂ} {m M δ₀ C_loc : ℝ} {p : ℝ≥0∞}
    {C_loc₀ : ℝ≥0} (hφ' : IsBoundedLapWeight φ' ν m M) (hloc : LocalPP M δ₀ p C_loc₀)
    (hC : (C_loc₀ : ℝ) ≤ C_loc) {β : Set ℂ} (hsep : ∀ u ∈ β, ∀ v ∈ β, u ≠ v → δ₀ ≤ dist u v)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (⋃ γ ∈ β, ball γ 1)) :
    seqNorm φ' p β u ≤ ENNReal.ofReal C_loc * eLpNorm (fun z ↦ u z * (Real.exp (-φ' z) : ℂ)) p
      (volume.restrict (⋃ γ ∈ β, ball γ 1)) :=
  (hloc φ' ν m hφ' β hsep u hu).trans (by
    gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hC)

/-- Local Plancherel–Pólya combined with a global `L^p` bound on `u e^{-φ'}`. -/
private lemma seqNorm_le_of_local_bound {φ' : ℂ → ℝ} {ν : Measure ℂ} {m M δ₀ C_loc K : ℝ}
    {p : ℝ≥0∞} {C_loc₀ : ℝ≥0} (hφ' : IsBoundedLapWeight φ' ν m M)
    (hloc : LocalPP M δ₀ p C_loc₀) (hC : (C_loc₀ : ℝ) ≤ C_loc) (hCpos : 0 < C_loc) {β : Set ℂ}
    (hsep : ∀ u ∈ β, ∀ v ∈ β, u ≠ v → δ₀ ≤ dist u v) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (⋃ γ ∈ β, ball γ 1))
    (hK : eLpNorm (fun z ↦ u z * (Real.exp (-φ' z) : ℂ)) p volume ≤ ENNReal.ofReal K) :
    seqNorm φ' p β u ≤ ENNReal.ofReal (C_loc * K) := by
  calc seqNorm φ' p β u
      ≤ ENNReal.ofReal C_loc * eLpNorm (fun z ↦ u z * (Real.exp (-φ' z) : ℂ)) p
          (volume.restrict (⋃ γ ∈ β, ball γ 1)) := seqNorm_le_of_local hφ' hloc hC hsep hu
    _ ≤ ENNReal.ofReal C_loc * ENNReal.ofReal K := by
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hK
    _ = ENNReal.ofReal (C_loc * K) := (ENNReal.ofReal_mul hCpos.le).symm

/-- Inner estimate: `‖f|β‖_{φ',p} ≤ 4ε` for `β = {γ ∈ Q | ‖γ‖ ≤ R - 2}`, where `Q` is a
`δ₀`-separated set Fréchet-close to `Λ` on `closedBall 0 (R-1)`, `φ' ≲ ψ` there and
`‖f|Λ‖_{ψ,p} < ε`. -/
private lemma seqNorm_inner_f_le {φ' ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Q Λ : Set ℂ} {δ₀ R ρ₀ ρ ε : ℝ} (hδ₀ : 0 < δ₀)
    (hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ₀ ≤ dist u v) {f : ℂ → ℂ} (hε : 0 < ε)
    (hlt : seqNorm ψ p Λ f < ENNReal.ofReal ε)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ ρ₀) (hρ2 : ρ ≤ δ₀ / 3) (hρ3 : ρ ≤ 1 / 2)
    (hfr : frechetDist ((Q ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1)))
      ((Λ ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1))) < ENNReal.ofReal ρ)
    (huc : ∀ x ∈ closedBall (0 : ℂ) (R - 1), ∀ y ∈ closedBall (0 : ℂ) (R - 1), dist x y < ρ₀ →
      dist (‖f x‖ * Real.exp (-ψ x)) (‖f y‖ * Real.exp (-ψ y)) <
        ε / (⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊ + 1 : ℝ)) :
    seqNorm φ' p {γ ∈ Q | ‖γ‖ ≤ R - 2} f ≤ ENNReal.ofReal (4 * ε) := by
  classical
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  set β₁ : Set ℂ := {γ ∈ Q | ‖γ‖ ≤ R - 2}
  set N_R : ℕ := ⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊
  have hβ₁_sub : β₁ ⊆ Q ∩ ball (0 : ℂ) (R - 1) := fun γ hγ ↦
    ⟨hγ.1, mem_ball_zero_iff.mpr (by linarith [hγ.2])⟩
  have hfin_Q := BOC.finite_inter_ball_of_sep hδ₀ hQsep 0 (R - 1)
  have hβ₁_fin : β₁.Finite := hfin_Q.subset hβ₁_sub
  have hcard_le : hβ₁_fin.toFinset.card ≤ N_R := by
    rw [← Set.ncard_coe_finset, hβ₁_fin.coe_toFinset]
    exact (Set.ncard_le_ncard hβ₁_sub hfin_Q).trans
      (BOC.ncard_inter_ball_le_of_sep hδ₀ hQsep 0 (R - 1))
  obtain ⟨lam, hlam_inj, hlam_mem, hlam_dist⟩ := exists_injective_close_map hρ_pos
    (by linarith) hρ3 hQsep hfr (A := β₁) (fun γ hγ ↦ hγ.1) (fun γ hγ ↦ hγ.2)
  let b_map : ℂ → ℂ := fun γ ↦ if hγ : γ ∈ β₁ then lam ⟨γ, hγ⟩ else 0
  have hb_eq : ∀ γ (hγ : γ ∈ β₁), b_map γ = lam ⟨γ, hγ⟩ := fun γ hγ ↦ by simp [b_map, hγ]
  have hpt_f : ∀ γ ∈ hβ₁_fin.toFinset,
      ENNReal.ofReal (‖f γ‖ * Real.exp (-φ' γ)) ≤
        ENNReal.ofReal 2 * (ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) +
          ENNReal.ofReal (ε / (N_R + 1 : ℝ))) := fun γ hγ ↦ by
    have hγβ₁ : γ ∈ β₁ := hβ₁_fin.mem_toFinset.mp hγ
    have hγD' : γ ∈ closedBall (0 : ℂ) (R - 1) :=
      mem_closedBall_zero_iff.mpr (by linarith [hγβ₁.2])
    have hγR3 : γ ∈ closedBall (0 : ℂ) (R + 3) :=
      closedBall_subset_closedBall (by linarith) hγD'
    have hosc : |‖f γ‖ * Real.exp (-ψ γ) - ‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))| ≤
        ε / (N_R + 1 : ℝ) := by
      rw [hb_eq γ hγβ₁]
      exact (huc γ hγD' _ (hlam_mem ⟨γ, hγβ₁⟩).2
        ((hlam_dist ⟨γ, hγβ₁⟩).trans_le hρ1)).le
    exact ofReal_mul_le_two_mul_add (t := Real.exp (-ψ γ))
      (by linarith [hφψ γ hγR3, Real.exp_pos (-ψ γ)])
      (norm_nonneg _) (by linarith [(abs_le.mp hosc).2]) (by positivity) (by positivity)
  have hterm1 : (∑ γ ∈ hβ₁_fin.toFinset,
      ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal ε :=
    (finset_sum_rpow_le_seqNorm hp' hq0 f hβ₁_fin.toFinset b_map (fun γ hγ ↦ by
        have hγβ₁ := hβ₁_fin.mem_toFinset.mp hγ
        rw [hb_eq γ hγβ₁]; exact (hlam_mem ⟨γ, hγβ₁⟩).1)
      (fun x hx y hy hxy ↦ by
        have hxβ₁ := hβ₁_fin.mem_toFinset.mp (Finset.mem_coe.mp hx)
        have hyβ₁ := hβ₁_fin.mem_toFinset.mp (Finset.mem_coe.mp hy)
        rw [hb_eq x hxβ₁, hb_eq y hyβ₁] at hxy
        exact congrArg Subtype.val (hlam_inj hxy))).trans hlt.le
  simp only [seqNorm, hp', ↓reduceIte]
  rw [tsum_subtype_eq_sum_of_finite hβ₁_fin
    (fun γ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ' γ)) ^ q)]
  refine (lp_sum_le_two_mul_add _ hq _ _ _ hpt_f).trans ?_
  calc ENNReal.ofReal 2 * ((∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q) ^ (1 / q) +
        (∑ _γ ∈ hβ₁_fin.toFinset, ENNReal.ofReal (ε / (N_R + 1 : ℝ)) ^ q) ^ (1 / q))
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ε + ENNReal.ofReal ε) := by
        gcongr
        exact card_rpow_const_le _ hcard_le hq hε
    _ = ENNReal.ofReal (4 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- Inner estimate for `g`: `‖g|β₁‖ ≤ 4ε + C_loc K`, from `g = f - ũ` on `closedBall 0 (R-1)`. -/
private lemma seqNorm_inner_le {φ' ψ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ' : IsBoundedLapWeight φ' ν m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Q Λ : Set ℂ}
    {δ₀ R ρ₀ ρ ε C_loc K : ℝ} (hδ₀ : 0 < δ₀) {C_loc₀ : ℝ≥0} (hloc : LocalPP M δ₀ p C_loc₀)
    (hC : (C_loc₀ : ℝ) ≤ C_loc) (hCpos : 0 < C_loc) (hK : 0 ≤ K)
    (hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ₀ ≤ dist u v) {f g ũ : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hε : 0 < ε)
    (hlt : seqNorm ψ p Λ f < ENNReal.ofReal ε)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ ρ₀) (hρ2 : ρ ≤ δ₀ / 3) (hρ3 : ρ ≤ 1 / 2)
    (hfr : frechetDist ((Q ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1)))
      ((Λ ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1))) < ENNReal.ofReal ρ)
    (huc : ∀ x ∈ closedBall (0 : ℂ) (R - 1), ∀ y ∈ closedBall (0 : ℂ) (R - 1), dist x y < ρ₀ →
      dist (‖f x‖ * Real.exp (-ψ x)) (‖f y‖ * Real.exp (-ψ y)) <
        ε / (⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊ + 1 : ℝ))
    (hũ_eq : ∀ z, ‖z‖ ≤ R - 1 → ũ z = f z - g z)
    (hũ : eLpNorm (fun z ↦ ũ z * (Real.exp (-φ' z) : ℂ)) p volume ≤ ENNReal.ofReal K) :
    seqNorm φ' p {γ ∈ Q | ‖γ‖ ≤ R - 2} g ≤ ENNReal.ofReal (4 * ε + C_loc * K) := by
  set β₁ : Set ℂ := {γ ∈ Q | ‖γ‖ ≤ R - 2}
  have hβ₁_fin : β₁.Finite := (BOC.finite_inter_ball_of_sep hδ₀ hQsep 0 (R - 1)).subset
    fun γ hγ ↦ ⟨hγ.1, mem_ball_zero_iff.mpr (by linarith [hγ.2])⟩
  have hU₁ : (⋃ γ ∈ β₁, ball γ 1) ⊆ ball (0 : ℂ) (R - 1) := by
    refine iUnion₂_subset fun γ hγ z hz ↦ ?_
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖γ‖ + ‖z - γ‖ := norm_le_norm_add_norm_sub' _ _
    linarith [hγ.2]
  have hu_diff : DifferentiableOn ℂ ũ (⋃ γ ∈ β₁, ball γ 1) :=
    (hf.sub hg).differentiableOn.congr fun z hz ↦
      hũ_eq z (mem_ball_zero_iff.mp (hU₁ hz)).le
  have hβ₁_u := seqNorm_le_of_local_bound hφ' hloc hC hCpos (β := β₁)
    (fun u hu v hv ↦ hQsep u hu.1 v hv.1) hu_diff hũ
  have hβ₁_f := seqNorm_inner_f_le hp hp' hδ₀ hQsep hε hlt hφψ hρ_pos hρ1 hρ2 hρ3 hfr huc
    (φ' := φ')
  have heq_s : seqNorm φ' p β₁ g = seqNorm φ' p β₁ (fun z ↦ f z - ũ z) := by
    simp only [seqNorm, hp', ↓reduceIte]
    congr 1
    refine tsum_congr fun ⟨γ, hγ⟩ ↦ ?_
    rw [hũ_eq γ (by linarith [hγ.2])]
    ring_nf
  calc seqNorm φ' p β₁ g = seqNorm φ' p β₁ (fun z ↦ f z - ũ z) := heq_s
    _ ≤ seqNorm φ' p β₁ f + seqNorm φ' p β₁ ũ := seqNorm_sub_le_finset hp hp' hβ₁_fin f ũ
    _ ≤ ENNReal.ofReal (4 * ε) + ENNReal.ofReal (C_loc * K) := add_le_add hβ₁_f hβ₁_u
    _ = ENNReal.ofReal (4 * ε + C_loc * K) := by
        rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCpos.le hK)]

/-- Far estimate for `g`: `‖g|β₃‖ ≤ C_loc K`, since `g = -ũ` on `|z| ≥ R`. -/
private lemma seqNorm_far_le {φ' : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ' : IsBoundedLapWeight φ' ν m M) {p : ℝ≥0∞} (hp' : p ≠ ∞) {Q : Set ℂ}
    {δ₀ R C_loc K : ℝ} {C_loc₀ : ℝ≥0} (hloc : LocalPP M δ₀ p C_loc₀)
    (hC : (C_loc₀ : ℝ) ≤ C_loc) (hCpos : 0 < C_loc)
    (hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ₀ ≤ dist u v) {g ũ : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hũ_eq : ∀ z, R ≤ ‖z‖ → ũ z = -g z)
    (hũ : eLpNorm (fun z ↦ ũ z * (Real.exp (-φ' z) : ℂ)) p volume ≤ ENNReal.ofReal K) :
    seqNorm φ' p {γ ∈ Q | R + 1 ≤ ‖γ‖} g ≤ ENNReal.ofReal (C_loc * K) := by
  set β₃ : Set ℂ := {γ ∈ Q | R + 1 ≤ ‖γ‖}
  have hU₃ : (⋃ γ ∈ β₃, ball γ 1) ⊆ {z : ℂ | R < ‖z‖} := by
    refine iUnion₂_subset fun γ hγ z hz ↦ ?_
    rw [mem_ball, dist_eq_norm] at hz
    have htri : ‖γ‖ ≤ ‖z‖ + ‖z - γ‖ := by
      rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' γ z
    have hγR : R + 1 ≤ ‖γ‖ := hγ.2
    change R < ‖z‖
    linarith
  have hu_diff : DifferentiableOn ℂ ũ (⋃ γ ∈ β₃, ball γ 1) :=
    hg.neg.differentiableOn.congr fun z hz ↦ hũ_eq z (le_of_lt (hU₃ hz))
  have hseq_eq : seqNorm φ' p β₃ g = seqNorm φ' p β₃ ũ := by
    simp only [seqNorm, hp', ↓reduceIte]
    congr 1
    refine tsum_congr fun ⟨γ, hγ⟩ ↦ ?_
    rw [hũ_eq γ (by linarith [hγ.2]), norm_neg]
  rw [hseq_eq]
  exact seqNorm_le_of_local_bound hφ' hloc hC hCpos (β := β₃)
    (fun u hu v hv ↦ hQsep u hu.1 v hv.1) hu_diff hũ

/-- On a measurable `U ⊆ {R-3 ≤ |z| ≤ R+3}`: `‖χ f e^{-φ'}‖_{L^p(U)} ≤ 2ε`, given the tail bound
on `f` and `φ' ≲ ψ`. -/
private lemma eLpNorm_cutoff_mul_le {φ' ψ : ℂ → ℝ} {p : ℝ≥0∞} {R ε : ℝ} {χ : ℂ → ℝ}
    {f : ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U) (hφ'c : Continuous φ')
    (hf : Differentiable ℂ f) (hχc : Continuous χ) (hχ : ∀ z, χ z ∈ Set.Icc (0 : ℝ) 1)
    (hU1 : U ⊆ (ball (0 : ℂ) (R - 3))ᶜ) (hU2 : U ⊆ closedBall (0 : ℂ) (R + 3))
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hout : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε) :
    eLpNorm (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) p (volume.restrict U) ≤
      ENNReal.ofReal (2 * ε) := by
  have hh_pt : ∀ᵐ z ∂(volume.restrict U),
      ‖(χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)‖ₑ ≤
        ‖(2 : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))‖ₑ := by
    filter_upwards [ae_restrict_mem hU] with z hz
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hphi_le : Real.exp (-φ' z) ≤ 2 * Real.exp (-ψ z) := by
      linarith [hφψ z (hU2 hz), Real.exp_pos (-ψ z)]
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_ofNat]
    have hχ_le1 : |χ z| ≤ 1 := by
      rw [abs_of_nonneg (hχ z).1]; exact (hχ z).2
    calc |χ z| * ‖f z‖ * Real.exp (-φ' z)
        ≤ 1 * ‖f z‖ * (2 * Real.exp (-ψ z)) := by gcongr
      _ = 2 * (‖f z‖ * Real.exp (-ψ z)) := by ring
  have hh_meas : AEStronglyMeasurable (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ))
      (volume.restrict U) :=
    (((Complex.continuous_ofReal.comp hχc).mul hf.continuous).mul
      (Complex.continuous_ofReal.comp hφ'c.neg.rexp)).aestronglyMeasurable
  have h1 := eLpNorm_mono_eNorm_ae (p := p) hh_meas hh_pt
  have hsm : (fun z ↦ (2 : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))) =
      (2 : ℂ) • (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) := by ext z; simp [smul_eq_mul]
  rw [hsm, eLpNorm_const_smul] at h1
  have h2_e : ‖(2 : ℂ)‖ₑ = ENNReal.ofReal 2 := by rw [← ofReal_norm]; norm_num
  rw [h2_e] at h1
  calc eLpNorm (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) p (volume.restrict U)
      ≤ ENNReal.ofReal 2 * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
          (volume.restrict U) := h1
    _ ≤ ENNReal.ofReal 2 * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
          (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) := by gcongr
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (2 * ε) := (ENNReal.ofReal_mul (by norm_num)).symm

/-- Shell estimate for `g = χ f - ũ`: `‖g|β₂‖ ≤ C_loc (2ε + K)` for `β₂` in the annulus
`R - 2 < |z| < R + 1`, given the tail bound `‖f‖_{L^p(|z| ≥ R-3)} ≤ ε` and `‖ũ‖ ≤ K`. -/
private lemma seqNorm_shell_le {φ' ψ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ' : IsBoundedLapWeight φ' ν m M) (hφ'c : Continuous φ') {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Q : Set ℂ} {δ₀ R ε K C_loc : ℝ} {C_loc₀ : ℝ≥0} (hloc : LocalPP M δ₀ p C_loc₀)
    (hC : (C_loc₀ : ℝ) ≤ C_loc) (hCpos : 0 < C_loc) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ₀ ≤ dist u v) {f g ũ : ℂ → ℂ} {χ : ℂ → ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hχc : Continuous χ)
    (hχ : ∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) (hgχ : ∀ z, g z = (χ z : ℂ) * f z - ũ z)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hout : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε)
    (hũ : eLpNorm (fun z ↦ ũ z * (Real.exp (-φ' z) : ℂ)) p volume ≤ ENNReal.ofReal K) :
    seqNorm φ' p {γ ∈ Q | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1} g ≤
      ENNReal.ofReal (C_loc * (2 * ε + K)) := by
  set β₂ : Set ℂ := {γ ∈ Q | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1}
  set U₂ : Set ℂ := ⋃ γ ∈ β₂, ball γ 1
  have hU₂_sub1 : U₂ ⊆ (ball (0 : ℂ) (R - 3))ᶜ := by
    refine iUnion₂_subset fun γ hγ z hz ↦ ?_
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
    have htri : ‖γ‖ ≤ ‖z‖ + ‖z - γ‖ := by
      rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' γ z
    linarith [hγ.2.1]
  have hU₂_sub2 : U₂ ⊆ closedBall (0 : ℂ) (R + 3) := by
    refine iUnion₂_subset fun γ hγ z hz ↦ ?_
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖γ‖ + ‖z - γ‖ := norm_le_norm_add_norm_sub' _ _
    linarith [hγ.2.2]
  have hh_lp := eLpNorm_cutoff_mul_le (p := p) (ψ := ψ) (R := R) (ε := ε)
    (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet hφ'c hf hχc hχ hU₂_sub1 hU₂_sub2 hφψ hout
  have hu_lp : eLpNorm (fun z ↦ (-ũ z) * (Real.exp (-φ' z) : ℂ)) p (volume.restrict U₂) ≤
      ENNReal.ofReal K := by
    have heq_neg : (fun z ↦ (-ũ z) * (Real.exp (-φ' z) : ℂ)) =
        -(fun z ↦ ũ z * (Real.exp (-φ' z) : ℂ)) := by
      ext z; simp only [Pi.neg_apply, neg_mul]
    rw [heq_neg, eLpNorm_neg]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hũ
  have heq_g : (fun z ↦ g z * (Real.exp (-φ' z) : ℂ)) =
      (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) +
        (fun z ↦ (-ũ z) * (Real.exp (-φ' z) : ℂ)) := by
    ext z; simp only [Pi.add_apply, hgχ z]; ring
  calc seqNorm φ' p β₂ g
      ≤ ENNReal.ofReal C_loc * eLpNorm (fun z ↦ g z * (Real.exp (-φ' z) : ℂ)) p
          (volume.restrict U₂) :=
        seqNorm_le_of_local hφ' hloc hC (β := β₂) (fun u hu v hv ↦ hQsep u hu.1 v hv.1)
          hg.differentiableOn
    _ ≤ ENNReal.ofReal C_loc * (ENNReal.ofReal (2 * ε) + ENNReal.ofReal K) := by
        gcongr
        rw [heq_g]
        exact (eLpNorm_add_le hp).trans (add_le_add hh_lp hu_lp)
    _ = ENNReal.ofReal (C_loc * (2 * ε + K)) := by
        rw [← ENNReal.ofReal_add (by positivity) hK, ← ENNReal.ofReal_mul hCpos.le]

/-! ### Tail estimate -/

/-- A measurable `Ff` of total integral `1` has, for every `0 < t ≤ 1`, a radius `R > 4` with
`∫_{|z|<R-3} Ff > 1 - t` and `∫_{|z|≥R-3} Ff < t`. -/
private lemma exists_radius_lintegral {Ff : ℂ → ℝ≥0∞} (hFf : Measurable Ff)
    (htot : ∫⁻ z, Ff z = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ R : ℝ, 4 < R ∧ ENNReal.ofReal (1 - t) < ∫⁻ z in ball (0 : ℂ) (R - 3), Ff z ∧
      (∫⁻ z in (ball (0 : ℂ) (R - 3))ᶜ, Ff z) < ENNReal.ofReal t := by
  have hFf_sup : (⨆ n : ℕ, ∫⁻ z in ball (0 : ℂ) n, Ff z) = 1 := by
    have heq : (fun z ↦ ⨆ n : ℕ, (ball (0 : ℂ) n).indicator Ff z) = Ff := by
      ext z
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ z) (le_iSup_of_le N ?_)
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hN)]
    have hmono : Monotone fun n : ℕ ↦ (ball (0 : ℂ) n).indicator Ff := fun m n hmn z ↦
      indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hmn))
        (fun _ ↦ bot_le) z
    simp_rw [← lintegral_indicator measurableSet_ball]
    rw [← lintegral_iSup (fun _ ↦ hFf.indicator measurableSet_ball) hmono, heq, htot]
  have hlt1 : ENNReal.ofReal (1 - t) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    linarith
  obtain ⟨N₀, hN₀⟩ := lt_iSup_iff.mp (hlt1.trans_eq hFf_sup.symm)
  have hR4 : 4 < max (N₀ : ℝ) 4 + 4 := by linarith [le_max_right (N₀ : ℝ) 4]
  refine ⟨max (N₀ : ℝ) 4 + 4, hR4, ?_⟩
  have hball_int : ENNReal.ofReal (1 - t) < ∫⁻ z in ball (0 : ℂ) (max (N₀ : ℝ) 4 + 4 - 3), Ff z :=
    hN₀.trans_le (lintegral_mono_set (ball_subset_ball (by linarith [le_max_left (N₀ : ℝ) 4])))
  refine ⟨hball_int, ?_⟩
  have hsplit : (∫⁻ z in ball (0 : ℂ) (max (N₀ : ℝ) 4 + 4 - 3), Ff z) +
      (∫⁻ z in (ball (0 : ℂ) (max (N₀ : ℝ) 4 + 4 - 3))ᶜ, Ff z) = 1 := by
    rw [← lintegral_add_compl Ff (measurableSet_ball (x := (0 : ℂ))
      (ε := max (N₀ : ℝ) 4 + 4 - 3))] at htot
    exact htot
  by_contra hge
  push Not at hge
  have hsum_eq : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) ht.le, sub_add_cancel, ENNReal.ofReal_one]
  exact lt_irrefl (1 : ℝ≥0∞) (calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - t) + ENNReal.ofReal t :=
        hsum_eq.symm
    _ < _ := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hball_int hge
    _ = 1 := hsplit)

/-- Tail estimate for a normalized `f ∈ 𝓕^p_ψ` (`p < ∞`): for `0 < ε ≤ 1` there is `R > 4` with
`‖f‖_{L^p_ψ(|z| ≥ R-3)} ≤ ε` and `‖f‖_{L^p_ψ(|z| < R-1)} ≥ 1 - ε`. -/
private lemma exists_radius_tail {ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hψ : Continuous ψ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf_one : fockNorm ψ p f = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ R : ℝ, 4 < R ∧
      eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
        (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal (1 - ε) ≤ eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
        (volume.restrict (ball (0 : ℂ) (R - 1))) := by
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hFf_aesm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) volume :=
    (hf.continuous.mul (Complex.continuous_ofReal.comp hψ.neg.rexp)).aestronglyMeasurable
  have hFf_meas : Measurable (fun z ↦ ‖f z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ q) :=
    ((continuous_eNorm.comp (hf.continuous.mul
      (continuous_ofReal.comp hψ.neg.rexp))).measurable).pow_const q
  have hFf_tot : ∫⁻ z, ‖f z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ q = 1 := by
    have h1 := hf_one
    simp only [fockNorm, hp', ↓reduceIte] at h1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFf_aesm] at h1
    have hpow := congrArg (· ^ q) h1
    rw [one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
    exact hpow
  have hεq_le : ε ^ q ≤ 1 := Real.rpow_le_one hε.le hε1 hq0.le
  obtain ⟨R, hR4, hball_int, hout_lt⟩ := exists_radius_lintegral hFf_meas hFf_tot
    (Real.rpow_pos_of_pos hε q) hεq_le
  refine ⟨R, hR4, ?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFf_aesm.restrict]
    have hpow := ENNReal.rpow_le_rpow hout_lt.le (one_div_nonneg.mpr hq0.le)
    rwa [← ENNReal.ofReal_rpow_of_nonneg hε.le hq0.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hpow
  · have hsub1 : ball (0 : ℂ) (R - 3) ⊆ ball (0 : ℂ) (R - 1) := ball_subset_ball (by linarith)
    have h1 := (hball_int.le).trans (lintegral_mono_set hsub1)
    have hpow := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hq0.le)
    have h1m : 0 ≤ 1 - ε ^ q := sub_nonneg.mpr hεq_le
    rw [ENNReal.ofReal_rpow_of_nonneg h1m (one_div_nonneg.mpr hq0.le)] at hpow
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFf_aesm.restrict]
    exact (ENNReal.ofReal_le_ofReal (rpow_sub_one_le_one_sub_rpow hε.le hε1 hq)).trans hpow

/-! ### The `∂̄`-correction for `p < ∞` -/

/-- Pointwise bound for `f ∂̄χ e^{-φ'}`: supported in the annulus `R - 1 ≤ |z| ≤ R`, where it is
dominated by the tail of `f e^{-ψ}`. -/
private lemma norm_dbar_term_le {φ' ψ : ℂ → ℝ} {f : ℂ → ℂ} {R Cχ : ℝ} {χ : ℂ → ℝ}
    (hχ : IsCutoff R Cχ χ) (hCχ : 0 < Cχ)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (z : ℂ) :
    ‖(f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)‖ₑ ≤
      ‖((Cχ * (8 / 7) : ℝ) : ℂ) *
        ((ball (0 : ℂ) (R - 3))ᶜ.indicator (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) z)‖ₑ := by
  obtain ⟨-, -, -, -, hdχ_in, hdχ_out, hdχ_bd⟩ := hχ
  by_cases hz_in : ‖z‖ < R - 1
  · rw [show dbar (BOC.cplx χ) z = 0 from hdχ_in z hz_in]
    simp
  · by_cases hz_out : R < ‖z‖
    · rw [show dbar (BOC.cplx χ) z = 0 from hdχ_out z hz_out]
      simp
    · push Not at hz_in hz_out
      have hzR3 : z ∈ (ball (0 : ℂ) (R - 3))ᶜ := by
        simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt]; linarith
      have hz_ball : z ∈ closedBall (0 : ℂ) (R + 3) := by
        rw [mem_closedBall, dist_zero_right]; linarith
      rw [indicator_of_mem hzR3, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos hCχ, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
      calc ‖f z‖ * ‖dbar (BOC.cplx χ) z‖ * Real.exp (-φ' z)
          ≤ ‖f z‖ * Cχ * ((8 / 7) * Real.exp (-ψ z)) := by
            gcongr
            · exact hdχ_bd z
            · exact hφψ z hz_ball
        _ = Cχ * (8 / 7) * (‖f z‖ * Real.exp (-ψ z)) := by ring

/-- `L^p` bound for the `∂̄`-datum `f ∂̄χ e^{-φ'}`. -/
private lemma eLpNorm_dbar_term_le {φ' ψ : ℂ → ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ} {R Cχ ε : ℝ}
    {χ : ℂ → ℝ} (hχ : IsCutoff R Cχ χ) (hCχ : 0 < Cχ) (hε : 0 ≤ ε) (hf : Differentiable ℂ f)
    (hφ'c : Continuous φ')
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hout : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε) :
    eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) p volume ≤
      ENNReal.ofReal (2 * Cχ * ε) := by
  have hF_phi_aesm : AEStronglyMeasurable
      (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) volume :=
    ((hf.continuous.mul (continuous_dbar_cplx hχ.1)).mul
      (Complex.continuous_ofReal.comp hφ'c.neg.rexp)).aestronglyMeasurable
  have h1 := eLpNorm_mono_eNorm_ae (p := p) hF_phi_aesm
    (ae_of_all _ (norm_dbar_term_le (f := f) hχ hCχ hφψ))
  have hsm : (fun z ↦ ((Cχ * (8 / 7) : ℝ) : ℂ) *
      ((ball (0 : ℂ) (R - 3))ᶜ.indicator (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) z)) =
      ((Cχ * (8 / 7) : ℝ) : ℂ) •
        ((ball (0 : ℂ) (R - 3))ᶜ.indicator (fun w ↦ f w * (Real.exp (-ψ w) : ℂ))) := by
    ext z; simp [smul_eq_mul]
  rw [hsm, eLpNorm_const_smul,
    eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_ball (x := (0 : ℂ)) (ε := R - 3)).compl.nullMeasurableSet] at h1
  have hnorm_c : ‖((Cχ * (8 / 7) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (Cχ * (8 / 7)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_c] at h1
  calc eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) p volume
      ≤ ENNReal.ofReal (Cχ * (8 / 7)) * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
          (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) := h1
    _ ≤ ENNReal.ofReal (Cχ * (8 / 7)) * ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (Cχ * (8 / 7) * ε) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * Cχ * ε) := ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ Cχ * ε := mul_nonneg hCχ.le hε
        nlinarith)

/-- The corrected function `g = χ f - ũ` lies in `𝓕^p_{φ'}` (`1 ≤ p`): `χ f` has compact support
and `ũ e^{-φ'}` is in `L^p`. -/
lemma memFock_of_correction {φ' : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hφ'c : Continuous φ')
    {R Cχ : ℝ} {χ : ℂ → ℝ} (hχ : IsCutoff R Cχ χ) {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g)
    (hũ : eLpNorm (fun z ↦ ((χ z : ℂ) * f z - g z) * (Real.exp (-φ' z) : ℂ)) p volume < ∞) :
    MemFock φ' p g := by
  refine ⟨hg, ?_⟩
  obtain ⟨hχ_cd, -, -, hχ_zero, -⟩ := hχ
  have hhc : Continuous (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) :=
    ((Complex.continuous_ofReal.comp hχ_cd.continuous).mul hf.continuous).mul
      (continuous_ofReal.comp hφ'c.neg.rexp)
  have hh_supp : HasCompactSupport (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ ?_
    by_contra hzR
    rw [mem_closedBall, dist_zero_right, not_le] at hzR
    rw [Function.mem_support] at hz
    rw [show χ z = 0 from hχ_zero z hzR.le] at hz
    simp at hz
  have hh_memLp : MemLp (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) p volume :=
    hhc.memLp_of_hasCompactSupport hh_supp
  have hh_int := hh_memLp.eLpNorm_lt_top
  have heq : (fun z ↦ g z * (Real.exp (-φ' z) : ℂ)) =
      (fun z ↦ (χ z : ℂ) * f z * (Real.exp (-φ' z) : ℂ)) -
        (fun z ↦ ((χ z : ℂ) * f z - g z) * (Real.exp (-φ' z) : ℂ)) := by
    ext z; simp only [Pi.sub_apply]; ring
  simp only [fockNorm, hp', ↓reduceIte]
  rw [heq]
  exact (eLpNorm_sub_le hp).trans_lt (ENNReal.add_lt_top.mpr ⟨hh_int, hũ⟩)

/-- The `∂̄`-corrected function `g = χ f - ũ` for `p < ∞`: `g ∈ 𝓕^p_{φ'}` and
`‖ũ e^{-φ'}‖_{L^p} ≤ 2 C_A C_χ ε`. -/
private lemma exists_correction_finite {φ' ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {C_A Cχ ε R : ℝ} (hCA : 0 < C_A) (hCχ : 0 < Cχ) (hε : 0 ≤ ε) (hφ'c : Continuous φ')
    (hA : DbarSolvable φ' p C_A) {χ : ℂ → ℝ} (hχ : IsCutoff R Cχ χ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hout : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ MemFock φ' p g ∧
      eLpNorm (fun z ↦ ((χ z : ℂ) * f z - g z) * (Real.exp (-φ' z) : ℂ)) p volume ≤
        ENNReal.ofReal (2 * C_A * Cχ * ε) := by
  have hF := eLpNorm_dbar_term_le hχ hCχ hε hf hφ'c hφψ hout
  obtain ⟨g, hg, hnorm⟩ := exists_dbar_correction hA hχ.1 hf (hF.trans_lt ENNReal.ofReal_lt_top)
  have hũ : eLpNorm (fun z ↦ ((χ z : ℂ) * f z - g z) * (Real.exp (-φ' z) : ℂ)) p volume ≤
      ENNReal.ofReal (2 * C_A * Cχ * ε) := by
    refine hnorm.trans ?_
    calc ENNReal.ofReal C_A *
          eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) p volume
        ≤ ENNReal.ofReal C_A * ENNReal.ofReal (2 * Cχ * ε) := by gcongr
      _ = ENNReal.ofReal (2 * C_A * Cχ * ε) := by
          rw [← ENNReal.ofReal_mul hCA.le]; congr 1; ring
  exact ⟨g, hg, memFock_of_correction hp hp' hφ'c hχ hf hg (hũ.trans_lt ENNReal.ofReal_lt_top),
    hũ⟩

/-- Lower bound `‖g‖_{φ',p} ≥ 1/2` for the corrected function: `g = f - ũ` on `|z| < R - 1`,
where `f` carries mass `≥ 1 - ε` and `φ' ≳ ψ`, while `‖ũ‖ ≤ K`. -/
private lemma fockNorm_low_of_correction {φ' ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {R ε K : ℝ} (hψc : Continuous ψ) {f g ũ : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), 7 / 8 * Real.exp (-ψ z) ≤ Real.exp (-φ' z))
    (hin : ENNReal.ofReal (1 - ε) ≤ eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 1))))
    (hũ_eq : ∀ z ∈ ball (0 : ℂ) (R - 1), ũ z = f z - g z)
    (hũ : eLpNorm (fun z ↦ ũ z * (Real.exp (-φ' z) : ℂ)) p volume ≤ ENNReal.ofReal K)
    (hK : 0 ≤ K) (hKε : 1 / 2 + K ≤ 7 / 8 * (1 - ε)) :
    ENNReal.ofReal (1 / 2) ≤ fockNorm φ' p g := by
  have htri_lp : eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
        (volume.restrict (ball (0 : ℂ) (R - 1))) ≤
      fockNorm φ' p g + ENNReal.ofReal K := by
    have hcongr : EqOn (fun z ↦ f z * (Real.exp (-φ' z) : ℂ))
        ((fun z ↦ g z * (Real.exp (-φ' z) : ℂ)) + (fun z ↦ ũ z * (Real.exp (-φ' z) : ℂ)))
        (ball (0 : ℂ) (R - 1)) := fun z hz ↦ by
      simp only [Pi.add_apply, hũ_eq z hz]; ring
    have h1 := eLpNorm_congr_ae (p := p)
      (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball hcongr)
    rw [h1]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · simp only [fockNorm, hp', ↓reduceIte]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hũ
  have hlow_f : ENNReal.ofReal (7 / 8 * (1 - ε)) ≤
      eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
        (volume.restrict (ball (0 : ℂ) (R - 1))) := by
    have hpt_f : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) (R - 1))),
        ‖((7 / 8 : ℝ) : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))‖ₑ ≤
          ‖f z * (Real.exp (-φ' z) : ℂ)‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz_ball : z ∈ closedBall (0 : ℂ) (R + 3) := by
        rw [mem_ball, dist_zero_right] at hz
        rw [mem_closedBall, dist_zero_right]; linarith
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      norm_num
      calc (7 / 8 : ℝ) * (‖f z‖ * Real.exp (-ψ z))
          = ‖f z‖ * ((7 / 8 : ℝ) * Real.exp (-ψ z)) := by ring
        _ ≤ ‖f z‖ * Real.exp (-φ' z) := by gcongr; exact hφψ z hz_ball
    have hf_meas : AEStronglyMeasurable
        (fun z ↦ ((7 / 8 : ℝ) : ℂ) * (f z * (Real.exp (-ψ z) : ℂ)))
        (volume.restrict (ball (0 : ℂ) (R - 1))) :=
      (continuous_const.mul (hf.continuous.mul
        (Complex.continuous_ofReal.comp hψc.neg.rexp))).aestronglyMeasurable
    have h2 := eLpNorm_mono_eNorm_ae (p := p) hf_meas hpt_f
    have hsm : (fun z ↦ ((7 / 8 : ℝ) : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))) =
        ((7 / 8 : ℝ) : ℂ) • (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) := by
      ext z; simp [smul_eq_mul]
    rw [hsm, eLpNorm_const_smul] at h2
    have h78_e : ‖((7 / 8 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (7 / 8) := by
      rw [← ofReal_norm, Complex.norm_real]; norm_num
    rw [h78_e] at h2
    calc ENNReal.ofReal (7 / 8 * (1 - ε))
        = ENNReal.ofReal (7 / 8) * ENNReal.ofReal (1 - ε) := ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal (7 / 8) * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
            (volume.restrict (ball (0 : ℂ) (R - 1))) := by gcongr
      _ ≤ _ := h2
  have hdiff_le : ENNReal.ofReal (1 / 2) + ENNReal.ofReal K ≤ ENNReal.ofReal (7 / 8 * (1 - ε)) := by
    rw [← ENNReal.ofReal_add (by norm_num) hK]
    exact ENNReal.ofReal_le_ofReal hKε
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    (hdiff_le.trans (hlow_f.trans htri_lp))

/-! ### Assembly -/

/-- `‖g|Q‖` is bounded by the sum of the bounds on the inner, shell and far pieces of `Q`. -/
private lemma seqNorm_le_of_three_pieces {φ' : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Q : Set ℂ} {R : ℝ} {g : ℂ → ℂ} {b₁ b₂ b₃ : ℝ≥0∞}
    (h₁ : seqNorm φ' p {γ ∈ Q | ‖γ‖ ≤ R - 2} g ≤ b₁)
    (h₂ : seqNorm φ' p {γ ∈ Q | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1} g ≤ b₂)
    (h₃ : seqNorm φ' p {γ ∈ Q | R + 1 ≤ ‖γ‖} g ≤ b₃) :
    seqNorm φ' p Q g ≤ b₁ + b₂ + b₃ := by
  have hQ_eq : Q = ({γ ∈ Q | ‖γ‖ ≤ R - 2} ∪ {γ ∈ Q | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1}) ∪
      {γ ∈ Q | R + 1 ≤ ‖γ‖} := by
    ext γ
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · intro hγ
      rcases le_or_gt ‖γ‖ (R - 2) with h1 | h1
      · exact Or.inl (Or.inl ⟨hγ, h1⟩)
      · rcases lt_or_ge ‖γ‖ (R + 1) with h2 | h2
        · exact Or.inl (Or.inr ⟨hγ, h1, h2⟩)
        · exact Or.inr ⟨hγ, h2⟩
    · rintro ((⟨hγ, _⟩ | ⟨hγ, _⟩) | ⟨hγ, _⟩) <;> exact hγ
  calc seqNorm φ' p Q g = seqNorm φ' p (({γ ∈ Q | ‖γ‖ ≤ R - 2} ∪
          {γ ∈ Q | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1}) ∪ {γ ∈ Q | R + 1 ≤ ‖γ‖}) g :=
        congrArg (fun S ↦ seqNorm φ' p S g) hQ_eq
    _ ≤ _ + seqNorm φ' p {γ ∈ Q | R + 1 ≤ ‖γ‖} g := seqNorm_union_le hp hp' _ _ _
    _ ≤ (seqNorm φ' p {γ ∈ Q | ‖γ‖ ≤ R - 2} g +
          seqNorm φ' p {γ ∈ Q | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1} g) +
        seqNorm φ' p {γ ∈ Q | R + 1 ≤ ‖γ‖} g := by
        gcongr; exact seqNorm_union_le hp hp' _ _ _
    _ ≤ b₁ + b₂ + b₃ := by gcongr

/-- The core of the finite-`p` argument at a fixed stage `j`: a normalized `f ∈ 𝓕^p_ψ` with small
restriction `‖f|Λ‖ < ε` yields `g ∈ 𝓕^p_{φ'}` with `‖g‖ ≥ 1/2` and `‖g|Q‖ ≲ ε`, where `Q = Γ - a_j`
and `φ' = φ_{a_j}`. -/
private lemma exists_small_sampled_function {φ' ψ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ' : IsBoundedLapWeight φ' ν m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {C_A C_loc Cχ ε R ρ₀ ρ δ₀ : ℝ} {C_loc₀ : ℝ≥0} (hCA : 0 < C_A) (hCχ : 0 < Cχ)
    (hCloc : 0 < C_loc) (hC : (C_loc₀ : ℝ) ≤ C_loc) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hε8 : 16 * C_A * Cχ * ε ≤ 1) (hδ₀ : 0 < δ₀) (hA : DbarSolvable φ' p C_A)
    (hloc : LocalPP M δ₀ p C_loc₀) (hderiv : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ Cχ)
    (hR : 4 < R) {Q Λ : Set ℂ} (hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ₀ ≤ dist u v)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hψc : Continuous ψ)
    (hlt : seqNorm ψ p Λ f < ENNReal.ofReal ε)
    (hout : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε)
    (hin : ENNReal.ofReal (1 - ε) ≤ eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 1))))
    (hφψ : ∀ z ∈ closedBall (0 : ℂ) (R + 3), 7 / 8 * Real.exp (-ψ z) ≤ Real.exp (-φ' z) ∧
      Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z))
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ ρ₀) (hρ2 : ρ ≤ δ₀ / 3) (hρ3 : ρ ≤ 1 / 2)
    (hfr : frechetDist ((Q ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1)))
      ((Λ ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1))) < ENNReal.ofReal ρ)
    (huc : ∀ x ∈ closedBall (0 : ℂ) (R - 1), ∀ y ∈ closedBall (0 : ℂ) (R - 1), dist x y < ρ₀ →
      dist (‖f x‖ * Real.exp (-ψ x)) (‖f y‖ * Real.exp (-ψ y)) <
        ε / (⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊ + 1 : ℝ)) :
    ∃ g : ℂ → ℂ, MemFock φ' p g ∧ ENNReal.ofReal (1 / 2) ≤ fockNorm φ' p g ∧
      seqNorm φ' p Q g ≤ ENNReal.ofReal ((4 + C_loc * (2 + 6 * C_A * Cχ)) * ε) := by
  have hφ'c : Continuous φ' := hφ'.subharmonic.continuous
  obtain ⟨χ, hχ⟩ : ∃ χ, IsCutoff R Cχ χ := ⟨_, isCutoff_radial (by linarith) hCχ.le hderiv⟩
  have hφup : ∀ z ∈ closedBall (0 : ℂ) (R + 3), Real.exp (-φ' z) ≤ 8 / 7 * Real.exp (-ψ z) :=
    fun z hz ↦ (hφψ z hz).2
  obtain ⟨g, hg_diff, hg_mem, hũ⟩ := exists_correction_finite hp hp' hCA hCχ hε.le hφ'c hA hχ hf
    hφup hout
  obtain ⟨hχcd, hχ01, hχ1, hχ0, -⟩ := hχ
  set K : ℝ := 2 * C_A * Cχ * ε
  have hK : 0 ≤ K := by positivity
  set ũ : ℂ → ℂ := fun z ↦ (χ z : ℂ) * f z - g z with hũdef
  have hũ_in : ∀ z, ‖z‖ ≤ R - 1 → ũ z = f z - g z := fun z hz ↦ by
    simp only [hũdef, hχ1 z hz]; simp
  have hũ_out : ∀ z, R ≤ ‖z‖ → ũ z = -g z := fun z hz ↦ by
    simp only [hũdef, hχ0 z hz]; simp
  have hgχ : ∀ z, g z = (χ z : ℂ) * f z - ũ z := fun z ↦ by simp [hũdef]
  have h1 := seqNorm_inner_le hφ' hp hp' hδ₀ hloc hC hCloc hK hQsep hf hg_diff hε hlt hφup
    hρ_pos hρ1 hρ2 hρ3 hfr huc hũ_in hũ
  have h2 := seqNorm_shell_le hφ' hφ'c hp hloc hC hCloc hε.le hK hQsep hf hg_diff
    hχcd.continuous hχ01 hgχ hφup hout hũ
  have h3 := seqNorm_far_le hφ' hp' hloc hC hCloc hQsep hg_diff hũ_out hũ
  have hlow := fockNorm_low_of_correction hp hp' hψc hf (fun z hz ↦ (hφψ z hz).1) hin
    (fun z hz ↦ hũ_in z (mem_ball_zero_iff.mp hz).le) hũ hK (by nlinarith)
  refine ⟨g, hg_mem, hlow, (seqNorm_le_of_three_pieces hp hp' h1 h2 h3).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Unit-sphere step of Lemma 3 for `1 ≤ p < ∞`:** there is `ε > 0` such that every `f ∈ 𝓕^p_ψ`
with `‖f‖ = 1` satisfies `‖f|Λ‖_{ψ,p} ≥ ε`, when `Γ` is a uniformly separated sampling set for
the translated weights `φ_{a_j}` and `Γ - a_j ⇀ Λ`, `φ_{a_j} → ψ`. -/
lemma lemma3_finite_unit {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {a : ℕ → ℂ}
    {Γ : Set ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hsep : ∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v → δ₀ ≤ dist u v)
    {C₀ : ℝ≥0} (hC₀ : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) p g →
      fockNorm (phiTrans μ (a j)) p g ≤ C₀ * seqNorm (phiTrans μ (a j)) p ((· - a j) '' Γ) g)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℂ → ℂ, MemFock ψ p f → fockNorm ψ p f = 1 →
      ENNReal.ofReal ε ≤ seqNorm ψ p Λ f := by
  classical
  obtain ⟨C_A, hCA_pos, hA⟩ := exists_dbarSolvable hφ.hm hφ.hmM
  obtain ⟨C_loc₀, hloc⟩ := plancherel_polya_local M δ₀ (hφ.hm.trans_le hφ.hmM) hδ₀ hp hp'
  obtain ⟨B₀, hB₀, hderiv_β0⟩ := cutProfile_deriv_bounds
  set C_loc : ℝ := max (C_loc₀ : ℝ) 1
  set C_χ : ℝ := max B₀ 1
  have hCloc_pos : 0 < C_loc := by positivity
  have hCχ_pos : 0 < C_χ := by positivity
  have hderiv : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ C_χ := fun s ↦
    (abs_le.mpr ⟨(hderiv_β0 s).1, (hderiv_β0 s).2.trans hB₀⟩).trans (le_max_left _ _)
  set ε : ℝ := min (1 / 4) (min (1 / (16 * C_A * C_χ))
      (1 / (4 * ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A * C_χ)))))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun f hf hf_one ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεA : 16 * C_A * C_χ * ε ≤ 1 :=
    mul_le_one_of_le_one_div (by positivity) ((min_le_right _ _).trans (min_le_left _ _))
  have hεC : ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A * C_χ)) * ε ≤ 1 / 4 := by
    have := mul_le_one_of_le_one_div (ε := ε)
      (A := 4 * ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A * C_χ))) (by positivity)
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hφ_conv
  have hψc : Continuous ψ := hψ.subharmonic.continuous
  obtain ⟨R, hR4, hout, hin⟩ := exists_radius_tail hp hp' hψc hf.1 hf_one hε (by linarith)
  have hf_cont : Continuous (fun z : ℂ ↦ ‖f z‖ * Real.exp (-ψ z)) :=
    hf.1.continuous.norm.mul hψc.neg.rexp
  obtain ⟨ρ₀, hρ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (R - 1)).uniformContinuousOn_of_continuous hf_cont.continuousOn)
    (ε / (⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊ + 1 : ℝ)) (by positivity)
  set ρ : ℝ := min ρ₀ (min (δ₀ / 3) (1 / 2))
  have hρ_pos : 0 < ρ := lt_min hρ₀ (lt_min (by positivity) (by norm_num))
  obtain ⟨j, hj_phi, hj_frechet⟩ := exists_index_phi_frechet (r₁ := R + 3) (r₂ := R - 1)
    hΓ_conv hφ_conv (Real.log_pos (by norm_num : (1 : ℝ) < 8 / 7)) hρ_pos
  have hΓj_sep : ∀ u ∈ (· - a j) '' Γ, ∀ v ∈ (· - a j) '' Γ, u ≠ v → δ₀ ≤ dist u v := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (by rw [h])
    simpa [dist_sub_right] using hsep u hu v hv huv'
  obtain ⟨g, hg_mem, hg_low, hg_seq⟩ := exists_small_sampled_function
    (phiTrans_isBoundedLapWeight hφ (a j)) hp hp' hCA_pos hCχ_pos hCloc_pos (le_max_left _ _)
    hε hε4 hεA hδ₀ (hA _ _ (phiTrans_isBoundedLapWeight hφ (a j)) p hp) hloc hderiv hR4
    hΓj_sep hf.1 hψc hlt hout hin
    (fun z hz ↦ exp_neg_comparison (by norm_num) (by norm_num) (hj_phi z hz)) hρ_pos
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hj_frechet huc
  have hcontra : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (1 / 2) ≤ fockNorm (phiTrans μ (a j)) p g := hg_low
      _ ≤ C₀ * seqNorm (phiTrans μ (a j)) p ((· - a j) '' Γ) g := hC₀ j g hg_mem
      _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) *
            ENNReal.ofReal ((4 + C_loc * (2 + 6 * C_A * C_χ)) * ε) :=
          mul_le_mul' (by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)) hg_seq
      _ = ENNReal.ofReal (((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A * C_χ)) * ε) := by
          rw [← ENNReal.ofReal_mul (add_nonneg C₀.coe_nonneg zero_le_one)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hεC
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontra
  linarith

end BD
