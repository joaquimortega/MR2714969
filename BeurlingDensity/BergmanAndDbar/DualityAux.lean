/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux

/-!
# M03 auxiliary: `c₀`/`ℓ¹` duality

Riesz representation on `c₀(Γ)` for discrete `Γ` and the `ℓ¹` reproducing formula for
`𝓕^{∞,0}_φ`-sampling sets.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

noncomputable section

namespace BD

lemma memFockZero_add {φ : ℂ → ℝ} {f g : ℂ → ℂ}
    (hf : MemFockZero φ f) (hg : MemFockZero φ g) :
    MemFockZero φ (fun z ↦ f z + g z) := by
  refine ⟨memFock_add le_top hf.1 hg.1, ?_⟩
  have hlim : Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z) + ‖g z‖ * Real.exp (-φ z))
      (cocompact ℂ) (𝓝 0) := by simpa only [add_zero] using hf.2.add hg.2
  refine squeeze_zero (fun z ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun z ↦ ?_) hlim
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le

lemma memFockZero_smul {φ : ℂ → ℝ} (c : ℂ) {f : ℂ → ℂ} (hf : MemFockZero φ f) :
    MemFockZero φ (fun z ↦ c * f z) := by
  refine ⟨memFock_smul c hf.1, ?_⟩
  rw [show (fun z ↦ ‖c * f z‖ * Real.exp (-φ z)) = fun z ↦ ‖c‖ * (‖f z‖ * Real.exp (-φ z)) from
    funext fun z ↦ by rw [norm_mul, mul_assoc]]
  simpa only [mul_zero] using hf.2.const_mul ‖c‖

/-- The `ℂ`-submodule of entire functions `f` with `MemFockZero φ f` (finite weighted sup norm and
vanishing weighted values at infinity). -/
def memFockZeroSubmodule (φ : ℂ → ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | MemFockZero φ f}
  zero_mem' := ⟨⟨differentiable_const 0, by simp [fockNorm]⟩, by simp⟩
  add_mem' hf hg := memFockZero_add hf hg
  smul_mem' c _ hf := memFockZero_smul c hf

/-- The linear map sending `f` in the zero-Fock space to its weighted restriction
`γ ↦ f γ e^{-φ γ}` on a locally finite set `Γ`, as an element of `C₀(Γ, ℂ)`. -/
def memFockZeroToC0 (φ : ℂ → ℝ) {Γ : Set ℂ} [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite) :
    memFockZeroSubmodule φ →ₗ[ℂ] C₀(Γ, ℂ) where
  toFun f :=
    { toFun := fun γ ↦ f.1 γ * (Real.exp (-φ γ) : ℂ)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Metric.tendsto_nhds]
        intro τ hτ
        rw [Filter.eventually_cofinite]
        obtain ⟨K, hK, hK_bd⟩ := (hasBasis_cocompact.tendsto_left_iff.mp f.2.2) (Metric.ball 0 τ)
          (Metric.ball_mem_nhds 0 hτ)
        obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
        have hsub : {γ : Γ | ¬dist (f.1 γ * (Real.exp (-φ γ) : ℂ)) 0 < τ} ⊆
            (Subtype.val : Γ → ℂ) ⁻¹' (Γ ∩ ball 0 R) := by
          intro γ hγ
          simp only [Set.mem_ofPred_eq, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, not_lt] at hγ
          refine ⟨γ.2, hKR ?_⟩
          by_contra hnK
          have hlt := hK_bd hnK
          simp only [mem_ball_zero_iff, Real.norm_of_nonneg
            (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at hlt
          linarith
        exact ((hfin R).preimage Subtype.coe_injective.injOn).subset hsub }
  map_add' _ _ := by ext γ; simp [add_mul]
  map_smul' _ _ := by ext γ; simp [mul_assoc]

lemma c0_finset_sum_apply {α : Type*} [TopologicalSpace α]
    (e : α → C₀(α, ℂ)) (F : Finset α) (c : α → ℂ) (γ' : α) :
    (∑ γ ∈ F, c γ • e γ) γ' = ∑ γ ∈ F, c γ * e γ γ' := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert γ F hγ ih =>
    simp only [Finset.sum_insert hγ]
    change (c γ • e γ) γ' + (∑ x ∈ F, c x • e x) γ' = c γ * e γ γ' + ∑ x ∈ F, c x * e x γ'
    rw [ih]; rfl

lemma riesz_c0_discrete (α : Type*) [TopologicalSpace α] [DiscreteTopology α]
    (Λ : StrongDual ℂ C₀(α, ℂ)) {C : ℝ≥0} (hΛ : ‖Λ‖ ≤ (C : ℝ)) :
    ∃ g : α → ℂ, (∑' a : α, ENNReal.ofReal ‖g a‖) ≤ C ∧
      Summable (fun a : α ↦ ‖g a‖) ∧ ∀ a : C₀(α, ℂ), Λ a = ∑' x : α, g x * a x := by
  classical
  let e : α → C₀(α, ℂ) := fun γ ↦
    { toFun := fun γ' ↦ if γ' = γ then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Metric.tendsto_nhds]
        intro τ hτ
        rw [Filter.eventually_cofinite]
        refine (Set.finite_singleton γ).subset fun γ' hγ' ↦ ?_
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        simp only [Set.mem_ofPred_eq, dist_zero_right, hne, ↓reduceIte, norm_zero, not_lt] at hγ'
        linarith }
  let g : α → ℂ := fun γ ↦ Λ (e γ)
  have hg_sum : (∑' γ : α, ENNReal.ofReal ‖g γ‖) ≤ C := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    let u_F : C₀(α, ℂ) := ∑ γ ∈ F, (if g γ = 0 then 0 else conj (g γ) / ‖g γ‖) • e γ
    have hu_F_norm : ‖u_F‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le zero_le_one]
      intro γ'; change ‖u_F γ'‖ ≤ 1; rw [c0_finset_sum_apply]
      by_cases hγ' : γ' ∈ F
      · rw [Finset.sum_eq_single γ' (fun γ _ hne ↦ by simp [e, hne.symm]) (fun h ↦ absurd hγ' h)]
        change ‖(if g γ' = 0 then 0 else conj (g γ') / ‖g γ'‖) * (if γ' = γ' then 1 else 0)‖ ≤ 1
        simp only [↓reduceIte, mul_one]; split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      · rw [Finset.sum_eq_zero fun γ hγ ↦ by
          have hne : γ' ≠ γ := fun h ↦ hγ' (h ▸ hγ)
          simp [e, hne], norm_zero]; exact zero_le_one
    have hΛ_u : Λ u_F = ∑ γ ∈ F, (‖g γ‖ : ℂ) := by
      dsimp only [u_F]; rw [map_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      change (if g γ = 0 then 0 else conj (g γ) / ‖g γ‖) * g γ = (‖g γ‖ : ℂ)
      split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    have hsum_le : ∑ γ ∈ F, ‖g γ‖ ≤ C := calc
      ∑ γ ∈ F, ‖g γ‖ = (Λ u_F).re := by rw [hΛ_u, Complex.re_sum]; simp
      _ ≤ ‖Λ u_F‖ := Complex.re_le_norm _
      _ ≤ ‖Λ‖ * ‖u_F‖ := Λ.le_opNorm _
      _ ≤ (C : ℝ) * 1 := mul_le_mul hΛ hu_F_norm (norm_nonneg _) C.coe_nonneg
      _ = C := mul_one _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hsum_le).trans_eq ENNReal.ofReal_coe_nnreal
  have hg_summ_norm : Summable (fun γ : α ↦ ‖g γ‖) :=
    (ENNReal.summable_toReal (hg_sum.trans_lt ENNReal.coe_lt_top).ne).congr
      fun γ ↦ ENNReal.toReal_ofReal (norm_nonneg _)
  refine ⟨g, hg_sum, hg_summ_norm, fun a ↦ ?_⟩
  have ha_sum : Summable (fun γ : α ↦ g γ * a γ) := by
    refine Summable.of_norm_bounded (hg_summ_norm.mul_left ‖a‖) fun γ ↦ ?_
    rw [norm_mul, mul_comm ‖a‖]
    exact mul_le_mul_of_nonneg_left
      ((BoundedContinuousFunction.norm_coe_le_norm a.toBCF γ).trans_eq
        ZeroAtInftyContinuousMap.norm_toBCF_eq_norm) (norm_nonneg _)
  have hpart_lim : Tendsto (fun F : Finset α ↦ ∑ γ ∈ F, a γ • e γ) atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfin_big : {γ : α | ε / 2 ≤ ‖a γ‖}.Finite := by
      have h0 := zero_at_infty a
      rw [Filter.cocompact_eq_cofinite, Metric.tendsto_nhds] at h0
      exact (Filter.eventually_cofinite.mp (h0 (ε / 2) (half_pos hε))).subset fun γ hγ ↦ by
        simpa [dist_zero_right] using hγ
    refine ⟨hfin_big.toFinset, fun F hF ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    have hle_half : ‖(a - ∑ γ ∈ F, a γ • e γ).toBCF‖ ≤ ε / 2 := by
      rw [BoundedContinuousFunction.norm_le (half_pos hε).le]
      intro γ'; change ‖a γ' - (∑ γ ∈ F, a γ • e γ) γ'‖ ≤ ε / 2
      rw [c0_finset_sum_apply]
      by_cases hγ' : γ' ∈ F
      · rw [Finset.sum_eq_single γ' (fun γ _ hne ↦ by simp [e, hne.symm]) (fun h ↦ absurd hγ' h)]
        change ‖a γ' - a γ' * (if γ' = γ' then 1 else 0)‖ ≤ ε / 2
        simp [(half_pos hε).le]
      · rw [Finset.sum_eq_zero fun γ hγ ↦ by
          have hne : γ' ≠ γ := fun h ↦ hγ' (h ▸ hγ)
          simp [e, hne], sub_zero]
        by_contra hlt; rw [not_le] at hlt
        exact hγ' (hF (hfin_big.mem_toFinset.mpr hlt.le))
    exact hle_half.trans_lt (half_lt_self hε)
  have hΛ_lim' : Tendsto (fun F : Finset α ↦ ∑ γ ∈ F, g γ * a γ) atTop (𝓝 (Λ a)) :=
    ((Λ.continuous.tendsto a).comp hpart_lim).congr fun F ↦ by
      simp only [Function.comp_def, map_sum, map_smul, smul_eq_mul, g]
      exact Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _
  exact tendsto_nhds_unique hΛ_lim' ha_sum.hasSum

/-- Evaluation `f ↦ f(z) e^{-φ(z)}` as a linear functional on `𝓕^{∞,0}_φ`. -/
def memFockZeroEval (φ : ℂ → ℝ) (z : ℂ) : memFockZeroSubmodule φ →ₗ[ℂ] ℂ where
  toFun f := f.1 z * (Real.exp (-φ z) : ℂ)
  map_add' _ _ := by simp [add_mul]
  map_smul' _ _ := by simp [mul_assoc]

lemma norm_memFockZeroEval {φ : ℂ → ℝ} (z : ℂ) (f : memFockZeroSubmodule φ) :
    ‖memFockZeroEval φ z f‖ = ‖f.1 z‖ * Real.exp (-φ z) := by
  change ‖f.1 z * (Real.exp (-φ z) : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The sampling inequality gives `ker R ≤ ker eval`. -/
lemma memFockZeroToC0_ker_le {φ : ℂ → ℝ} {Γ : Set ℂ}
    [TopologicalSpace Γ] [DiscreteTopology Γ] (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f)
    (z : ℂ) :
    LinearMap.ker (memFockZeroToC0 φ hfin) ≤ LinearMap.ker (memFockZeroEval φ z) := by
  intro f hf; rw [LinearMap.mem_ker] at hf ⊢
  have hd_seq : seqNorm φ ∞ Γ f.1 = 0 := by
    simp only [seqNorm, ↓reduceIte]; rw [← bot_eq_zero]
    refine le_bot_iff.mp (iSup₂_le fun γ hγ ↦ ?_)
    have h0 : memFockZeroToC0 φ hfin f ⟨γ, hγ⟩ = 0 := by rw [hf]; rfl
    have h0' : f.1 γ = 0 := mul_eq_zero.mp h0 |>.resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    simp [h0']
  have hd_norm := hS f.1 f.2; rw [hd_seq, mul_zero] at hd_norm
  have hz_le : ENNReal.ofReal (‖f.1 z‖ * Real.exp (-φ z)) ≤ 0 :=
    (le_iSup (fun w ↦ ENNReal.ofReal (‖f.1 w‖ * Real.exp (-φ w))) z).trans hd_norm
  have hz0 : ‖f.1 z‖ * Real.exp (-φ z) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hz_le bot_le))
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  have hfz0 : f.1 z = 0 :=
    norm_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_right (Real.exp_pos _).ne')
  change f.1 z * (Real.exp (-φ z) : ℂ) = 0; rw [hfz0, zero_mul]

/-- Boundedness of the evaluation functional with respect to the `c₀`-norm. -/
lemma norm_memFockZeroEval_le {φ : ℂ → ℝ} {Γ : Set ℂ}
    [TopologicalSpace Γ] [DiscreteTopology Γ] (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f)
    (z : ℂ) (f : memFockZeroSubmodule φ) :
    ‖memFockZeroEval φ z f‖ ≤ (C : ℝ) * ‖memFockZeroToC0 φ hfin f‖ := by
  have hseq_le : seqNorm φ ∞ Γ f.1 ≤ ENNReal.ofReal ‖memFockZeroToC0 φ hfin f‖ := by
    simp only [seqNorm, ↓reduceIte]
    refine iSup₂_le fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖f.1 γ‖ * Real.exp (-φ γ) = ‖(memFockZeroToC0 φ hfin f) ⟨γ, hγ⟩‖ := by
      change ‖f.1 γ‖ * Real.exp (-φ γ) = ‖f.1 γ * (Real.exp (-φ γ) : ℂ)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h1]
    exact (BoundedContinuousFunction.norm_coe_le_norm (memFockZeroToC0 φ hfin f).toBCF
      ⟨γ, hγ⟩).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
  have hmain := (le_iSup (fun w ↦ ENNReal.ofReal (‖f.1 w‖ * Real.exp (-φ w))) z).trans
    ((hS f.1 f.2).trans (mul_le_mul_of_nonneg_left hseq_le zero_le))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  rwa [norm_memFockZeroEval]

/-- Abstract Hahn–Banach: if `e` is controlled by `‖R ·‖` then it factors through a functional of
norm `≤ C` on the target of `R`. -/
lemma exists_functional_factor {E V : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (R : E →ₗ[ℂ] V) (e : E →ₗ[ℂ] ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hker : LinearMap.ker R ≤ LinearMap.ker e) (hbd : ∀ x, ‖e x‖ ≤ C * ‖R x‖) :
    ∃ Λ : V →L[ℂ] ℂ, ‖Λ‖ ≤ C ∧ ∀ x, Λ (R x) = e x := by
  let Λ₀ : LinearMap.range R →ₗ[ℂ] ℂ :=
    (LinearMap.ker R).liftQ e hker ∘ₗ R.quotKerEquivRange.symm.toLinearMap
  have hΛ₀_eq : ∀ x : E, Λ₀ ⟨R x, LinearMap.mem_range_self R x⟩ = e x := fun x ↦ by
    simp only [Λ₀, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hΛ₀_bd : ∀ v : LinearMap.range R, ‖Λ₀ v‖ ≤ C * ‖v‖ := by
    rintro ⟨_, x, rfl⟩; rw [hΛ₀_eq x]; exact hbd x
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ :=
    exists_extension_norm_eq (LinearMap.range R) (Λ₀.mkContinuous C hΛ₀_bd)
  refine ⟨Λ, hΛ_norm.symm ▸ LinearMap.mkContinuous_norm_le _ hC _, fun x ↦ ?_⟩
  have hv := hΛ_ext ⟨R x, LinearMap.mem_range_self R x⟩
  simp only [LinearMap.mkContinuous_apply, hΛ₀_eq] at hv
  exact hv

/-- Hahn–Banach: a norm-`≤ C` functional on `c₀(Γ)` extending the evaluation. -/
lemma exists_c0_functional {φ : ℂ → ℝ} {Γ : Set ℂ}
    [TopologicalSpace Γ] [DiscreteTopology Γ] (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f)
    (z : ℂ) :
    ∃ Λ : C₀(Γ, ℂ) →L[ℂ] ℂ, ‖Λ‖ ≤ (C : ℝ) ∧
      ∀ f : memFockZeroSubmodule φ, Λ (memFockZeroToC0 φ hfin f) = memFockZeroEval φ z f :=
  exists_functional_factor (memFockZeroToC0 φ hfin) (memFockZeroEval φ z) C C.coe_nonneg
    (memFockZeroToC0_ker_le hfin hS z) (norm_memFockZeroEval_le hfin hS z)

lemma exists_l1_reproducing_zero {φ : ℂ → ℝ} {Γ : Set ℂ}
    [TopologicalSpace Γ] [DiscreteTopology Γ] (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f)
    (z : ℂ) :
    ∃ g : Γ → ℂ, (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ C ∧ Summable (fun γ : Γ ↦ ‖g γ‖) ∧
      ∀ f : ℂ → ℂ, MemFockZero φ f →
        f z * (Real.exp (-φ z) : ℂ) = ∑' γ : Γ, g γ * f γ * (Real.exp (-φ γ) : ℂ) := by
  obtain ⟨Λ, hΛ_op, hΛ_eq⟩ := exists_c0_functional hfin hS z
  obtain ⟨g, hg_sum, hg_summ_norm, hΛ_eq_tsum⟩ := riesz_c0_discrete Γ Λ hΛ_op
  refine ⟨g, hg_sum, hg_summ_norm, fun f hf ↦ ?_⟩
  have h1 : f z * (Real.exp (-φ z) : ℂ) = Λ (memFockZeroToC0 φ hfin ⟨f, hf⟩) :=
    (hΛ_eq ⟨f, hf⟩).symm
  rw [h1, hΛ_eq_tsum (memFockZeroToC0 φ hfin ⟨f, hf⟩)]
  refine tsum_congr fun γ ↦ ?_
  change g γ * (f γ * (Real.exp (-φ γ) : ℂ)) = g γ * f γ * (Real.exp (-φ γ) : ℂ)
  ring

end BD
