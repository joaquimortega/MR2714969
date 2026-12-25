/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Translations.WeakLimitAux

/-!
# M05 `L¹` extension of test-function functionals (`BeurlingDensity.Translations.L1FunctionalAux`)

A functional `Λ` on smooth compactly supported test functions which is additive, homogeneous and
satisfies `|Λ χ| ≤ M ∫ |χ|` (and `m ∫ χ ≤ Λ χ ≤ M ∫ χ` for `χ ≥ 0`) extends uniquely to a
functional `L1Ext Λ` on `L¹(ℂ)` with the same properties (`IsL1Functional`).  Integration against
a measure `ν` with `m vol ≤ ν ≤ M vol` is another example of such a functional.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Elementary `L¹` estimates -/

/-- A smooth compactly supported function is integrable. -/
lemma integrable_of_smooth_compact {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) : Integrable χ volume :=
  hχ.continuous.integrable_of_hasCompactSupport hχc

/-- `|∫ f - ∫ g| ≤ ∫ |f - g|`. -/
lemma abs_integral_sub_le_integral_abs_sub {f g : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : |(∫ z, f z) - ∫ z, g z| ≤ ∫ z, |f z - g z| := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs

/-- `|∫ |f| - ∫ |g|| ≤ ∫ |f - g|`. -/
lemma abs_integral_abs_sub_le {f g : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : abs ((∫ z, |f z|) - ∫ z, |g z|) ≤ ∫ z, |f z - g z| := by
  rw [← integral_sub hf.abs hg.abs]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hf.abs.sub hg.abs).abs (hf.sub hg).abs fun z ↦ abs_abs_sub_abs_le_abs_sub _ _)

/-- Triangle inequality in `L¹`: `∫ |g - h| ≤ ∫ |f - g| + ∫ |f - h|`. -/
lemma integral_abs_sub_le_add {f g h : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hh : Integrable h volume) :
    ∫ z, |g z - h z| ≤ (∫ z, |f z - g z|) + ∫ z, |f z - h z| := by
  have h1 : Integrable (fun z ↦ |f z - g z|) volume := (hf.sub hg).abs
  have h2 : Integrable (fun z ↦ |f z - h z|) volume := (hf.sub hh).abs
  rw [← integral_add h1 h2]
  refine integral_mono (hg.sub hh).abs (h1.add h2) fun z ↦ ?_
  calc |g z - h z| = |(f z - h z) - (f z - g z)| := by rw [show (f z - h z) - (f z - g z) =
          g z - h z by ring]
    _ ≤ |f z - h z| + |f z - g z| := abs_sub _ _
    _ = |f z - g z| + |f z - h z| := add_comm _ _

/-- `∫ |(f + g) - (a + b)| ≤ ∫ |f - a| + ∫ |g - b|`. -/
lemma integral_abs_add_sub_add_le {f g a b : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (ha : Integrable a volume) (hb : Integrable b volume) :
    ∫ z, |f z + g z - (a z + b z)| ≤ (∫ z, |f z - a z|) + ∫ z, |g z - b z| := by
  have h1 : Integrable (fun z ↦ |f z - a z|) volume := (hf.sub ha).abs
  have h2 : Integrable (fun z ↦ |g z - b z|) volume := (hg.sub hb).abs
  rw [← integral_add h1 h2]
  refine integral_mono ((hf.add hg).sub (ha.add hb)).abs (h1.add h2) fun z ↦ ?_
  calc |f z + g z - (a z + b z)| = |(f z - a z) + (g z - b z)| := by ring_nf
    _ ≤ |f z - a z| + |g z - b z| := abs_add_le _ _

/-- `∫ |c f - c a| = |c| ∫ |f - a|`. -/
lemma integral_abs_const_mul_sub (c : ℝ) (f a : ℂ → ℝ) :
    ∫ z, |c * f z - c * a z| = |c| * ∫ z, |f z - a z| := by
  simp_rw [← mul_sub, abs_mul]
  exact integral_const_mul _ _

/-- A sequence with `|L - u n| < 1/(n+1)` tends to `L`. -/
lemma tendsto_of_abs_sub_lt_inv {u : ℕ → ℝ} {L : ℝ}
    (h : ∀ n, |L - u n| < 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (h n).le

/-- A nonnegative sequence with `u n < 1/(n+1)` tends to `0`. -/
lemma tendsto_zero_of_lt_inv {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ n, u n < 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 0) :=
  squeeze_zero h0 (fun n ↦ (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- `M a < ε` once `0 ≤ a < ε / (M + 1)`. -/
lemma mul_lt_of_lt_div_succ {M a ε : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (h : a < ε / (M + 1)) :
    M * a < ε := by
  have hM1 : 0 < M + 1 := by linarith
  calc M * a ≤ (M + 1) * a := by nlinarith
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left h hM1
    _ = ε := mul_div_cancel₀ _ hM1.ne'

/-! ### Smooth approximation -/

/-- A smooth compactly supported function within `1/(n+1)` of `f` in `L¹`. -/
def smoothApprox {f : ℂ → ℝ} (hf : Integrable f volume) (n : ℕ) : ℂ → ℝ :=
  Classical.choose (exists_smooth_compact_L1_close hf (by positivity : (0 : ℝ) < 1 / (n + 1)))

lemma smoothApprox_spec {f : ℂ → ℝ} (hf : Integrable f volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothApprox hf n) ∧ HasCompactSupport (smoothApprox hf n) ∧
      ∫ z, |f z - smoothApprox hf n z| < 1 / (n + 1 : ℝ) :=
  Classical.choose_spec
    (exists_smooth_compact_L1_close hf (by positivity : (0 : ℝ) < 1 / (n + 1)))

lemma integrable_smoothApprox {f : ℂ → ℝ} (hf : Integrable f volume) (n : ℕ) :
    Integrable (smoothApprox hf n) volume :=
  integrable_of_smooth_compact (smoothApprox_spec hf n).1 (smoothApprox_spec hf n).2.1

lemma tendsto_integral_abs_smoothApprox {f : ℂ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n ↦ ∫ z, |f z - smoothApprox hf n z|) atTop (𝓝 0) :=
  tendsto_zero_of_lt_inv (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    fun n ↦ (smoothApprox_spec hf n).2.2

/-! ### Functionals on test functions -/

/-- A functional `Λ` on test functions (smooth, compactly supported) which is linear and satisfies
`|Λ χ| ≤ M ∫ |χ|` and `m ∫ χ ≤ Λ χ ≤ M ∫ χ` for `χ ≥ 0`. -/
structure IsTestFunctional (m M : ℝ) (Λ : (ℂ → ℝ) → ℝ) : Prop where
  hm : 0 ≤ m
  hM : 0 ≤ M
  add : ∀ {χ₁ χ₂ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ₁ → HasCompactSupport χ₁ →
    ContDiff ℝ (⊤ : ℕ∞) χ₂ → HasCompactSupport χ₂ → Λ (χ₁ + χ₂) = Λ χ₁ + Λ χ₂
  smul : ∀ (c : ℝ) {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    Λ (fun z ↦ c * χ z) = c * Λ χ
  bound : ∀ {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    |Λ χ| ≤ M * ∫ z, |χ z|
  pos_bounds : ∀ {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ z, 0 ≤ χ z) →
    m * (∫ z, χ z) ≤ Λ χ ∧ Λ χ ≤ M * ∫ z, χ z

/-- A functional `L` on `L¹(ℂ)` which is linear and satisfies `|L f| ≤ M ∫ |f|` and
`m ∫ f ≤ L f ≤ M ∫ f` for `f ≥ 0`. -/
structure IsL1Functional (m M : ℝ) (L : (ℂ → ℝ) → ℝ) : Prop where
  hm : 0 ≤ m
  hM : 0 ≤ M
  add : ∀ {f g : ℂ → ℝ}, Integrable f volume → Integrable g volume → L (f + g) = L f + L g
  smul : ∀ (c : ℝ) {f : ℂ → ℝ}, Integrable f volume → L (fun z ↦ c * f z) = c * L f
  bound : ∀ {f : ℂ → ℝ}, Integrable f volume → |L f| ≤ M * ∫ z, |f z|
  pos_bounds : ∀ {f : ℂ → ℝ}, Integrable f volume → (∀ z, 0 ≤ f z) →
    m * (∫ z, f z) ≤ L f ∧ L f ≤ M * ∫ z, f z

section TestFunctional

variable {m M : ℝ} {Λ : (ℂ → ℝ) → ℝ}

/-- Two test functions `L¹`-close to `f` have functional values differing by at most
`M (‖f - χ‖₁ + ‖f - χ'‖₁)`. -/
lemma IsTestFunctional.abs_sub_le (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) {χ χ' : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχ' : ContDiff ℝ (⊤ : ℕ∞) χ') (hχc' : HasCompactSupport χ') :
    |Λ χ - Λ χ'| ≤ M * ((∫ z, |f z - χ z|) + ∫ z, |f z - χ' z|) := by
  have hsub : Λ χ - Λ χ' = Λ (fun z ↦ χ z - χ' z) := by
    have h1 : (fun z ↦ χ z - χ' z) + χ' = χ := by ext z; simp
    have h_add := hΛ.add (hχ.sub hχ') (hχc.sub hχc') hχ' hχc'
    rw [h1] at h_add
    linarith
  rw [hsub]
  refine (hΛ.bound (hχ.sub hχ') (hχc.sub hχc')).trans ?_
  have := hΛ.hM
  gcongr
  exact integral_abs_sub_le_add hf (integrable_of_smooth_compact hχ hχc)
    (integrable_of_smooth_compact hχ' hχc')

/-- If `χ n → f` in `L¹` then `Λ (χ n)` is Cauchy. -/
lemma IsTestFunctional.cauchySeq_of_tendsto_L1 (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) {χ : ℕ → ℂ → ℝ} (hcd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n))
    (hcs : ∀ n, HasCompactSupport (χ n))
    (hlim : Tendsto (fun n ↦ ∫ z, |f z - χ n z|) atTop (𝓝 0)) :
    CauchySeq (fun n ↦ Λ (χ n)) := by
  have hM := hΛ.hM
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * (M + 1)) by positivity)))
  refine ⟨N, fun p hp q hq ↦ ?_⟩
  have hp' := hN p hp
  have hq' := hN q hq
  rw [Real.dist_eq]
  refine (hΛ.abs_sub_le hf (hcd p) (hcs p) (hcd q) (hcs q)).trans_lt
    (mul_lt_of_lt_div_succ hM (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)) ?_)
  have heq : ε / (2 * (M + 1)) + ε / (2 * (M + 1)) = ε / (M + 1) := by field_simp; ring
  linarith

/-- If `χ n → f` and `χ' n → f` in `L¹` then `Λ (χ n) - Λ (χ' n) → 0`. -/
lemma IsTestFunctional.tendsto_sub_of_tendsto_L1 (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) {χ χ' : ℕ → ℂ → ℝ} (hcd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n))
    (hcs : ∀ n, HasCompactSupport (χ n)) (hcd' : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ' n))
    (hcs' : ∀ n, HasCompactSupport (χ' n))
    (hlim : Tendsto (fun n ↦ ∫ z, |f z - χ n z|) atTop (𝓝 0))
    (hlim' : Tendsto (fun n ↦ ∫ z, |f z - χ' n z|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Λ (χ n) - Λ (χ' n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hlim.add hlim').const_mul M)
  rw [Real.norm_eq_abs]
  exact hΛ.abs_sub_le hf (hcd n) (hcs n) (hcd' n) (hcs' n)

end TestFunctional

/-! ### The `L¹` extension -/

/-- The extension of `Λ` to `L¹`: the limit of `Λ` along the chosen smooth approximants. -/
def L1Ext (Λ : (ℂ → ℝ) → ℝ) (f : ℂ → ℝ) : ℝ := by
  classical
  exact if hf : Integrable f volume then limUnder atTop (fun n ↦ Λ (smoothApprox hf n)) else 0

section Extension

variable {m M : ℝ} {Λ : (ℂ → ℝ) → ℝ}

lemma IsTestFunctional.tendsto_smoothApprox (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) :
    Tendsto (fun n ↦ Λ (smoothApprox hf n)) atTop (𝓝 (L1Ext Λ f)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hΛ.cauchySeq_of_tendsto_L1 hf
    (fun n ↦ (smoothApprox_spec hf n).1) (fun n ↦ (smoothApprox_spec hf n).2.1)
    (tendsto_integral_abs_smoothApprox hf))
  have hlim : L1Ext Λ f = L := by
    simp only [L1Ext, hf, ↓reduceDIte]
    exact hL.limUnder_eq
  rwa [hlim]

/-- If `χ n → f` in `L¹` with test functions `χ n`, then `Λ (χ n) → L1Ext Λ f`. -/
lemma IsTestFunctional.tendsto_L1Ext (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) {χ : ℕ → ℂ → ℝ} (hcd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n))
    (hcs : ∀ n, HasCompactSupport (χ n))
    (hlim : Tendsto (fun n ↦ ∫ z, |f z - χ n z|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Λ (χ n)) atTop (𝓝 (L1Ext Λ f)) := by
  have hdiff := hΛ.tendsto_sub_of_tendsto_L1 hf hcd hcs (fun n ↦ (smoothApprox_spec hf n).1)
    (fun n ↦ (smoothApprox_spec hf n).2.1) hlim (tendsto_integral_abs_smoothApprox hf)
  simpa using hdiff.add (hΛ.tendsto_smoothApprox hf)

lemma IsTestFunctional.L1Ext_eq (hΛ : IsTestFunctional m M Λ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) : L1Ext Λ χ = Λ χ :=
  tendsto_nhds_unique (hΛ.tendsto_L1Ext (integrable_of_smooth_compact hχ hχc)
    (fun _ ↦ hχ) (fun _ ↦ hχc) (by simp)) tendsto_const_nhds

lemma IsTestFunctional.L1Ext_add (hΛ : IsTestFunctional m M Λ) {f g : ℂ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    L1Ext Λ (f + g) = L1Ext Λ f + L1Ext Λ g := by
  have hlim : Tendsto (fun n ↦ ∫ z, |(f + g) z - (smoothApprox hf n z + smoothApprox hg n z)|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ integral_abs_add_sub_add_le hf hg (integrable_smoothApprox hf n)
        (integrable_smoothApprox hg n))
      (by simpa using ((tendsto_integral_abs_smoothApprox hf).add
        (tendsto_integral_abs_smoothApprox hg)))
  have h12 := hΛ.tendsto_L1Ext (hf.add hg)
    (χ := fun n z ↦ smoothApprox hf n z + smoothApprox hg n z)
    (fun n ↦ (smoothApprox_spec hf n).1.add (smoothApprox_spec hg n).1)
    (fun n ↦ (smoothApprox_spec hf n).2.1.add (smoothApprox_spec hg n).2.1) hlim
  refine tendsto_nhds_unique (h12.congr fun n ↦ ?_)
    ((hΛ.tendsto_smoothApprox hf).add (hΛ.tendsto_smoothApprox hg))
  exact hΛ.add (smoothApprox_spec hf n).1 (smoothApprox_spec hf n).2.1
    (smoothApprox_spec hg n).1 (smoothApprox_spec hg n).2.1

lemma IsTestFunctional.L1Ext_smul (hΛ : IsTestFunctional m M Λ) (c : ℝ) {f : ℂ → ℝ}
    (hf : Integrable f volume) : L1Ext Λ (fun z ↦ c * f z) = c * L1Ext Λ f := by
  have hlim : Tendsto (fun n ↦ ∫ z, |c * f z - c * smoothApprox hf n z|) atTop (𝓝 0) := by
    simp_rw [integral_abs_const_mul_sub]
    simpa using (tendsto_integral_abs_smoothApprox hf).const_mul |c|
  have hc := hΛ.tendsto_L1Ext (hf.const_mul c) (χ := fun n z ↦ c * smoothApprox hf n z)
    (fun n ↦ contDiff_const.mul (smoothApprox_spec hf n).1)
    (fun n ↦ (smoothApprox_spec hf n).2.1.mul_left) hlim
  refine tendsto_nhds_unique (hc.congr fun n ↦ ?_) ((hΛ.tendsto_smoothApprox hf).const_mul c)
  exact hΛ.smul c (smoothApprox_spec hf n).1 (smoothApprox_spec hf n).2.1

lemma IsTestFunctional.L1Ext_bound (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) : |L1Ext Λ f| ≤ M * ∫ z, |f z| := by
  have h2 : Tendsto (fun n ↦ M * ∫ z, |smoothApprox hf n z|) atTop (𝓝 (M * ∫ z, |f z|)) :=
    Tendsto.const_mul M (tendsto_of_abs_sub_lt_inv fun n ↦
      (abs_integral_abs_sub_le hf (integrable_smoothApprox hf n)).trans_lt
        (smoothApprox_spec hf n).2.2)
  exact le_of_tendsto_of_tendsto (hΛ.tendsto_smoothApprox hf).abs h2
    (Eventually.of_forall fun n ↦
      hΛ.bound (smoothApprox_spec hf n).1 (smoothApprox_spec hf n).2.1)

lemma IsTestFunctional.L1Ext_pos_bounds (hΛ : IsTestFunctional m M Λ) {f : ℂ → ℝ}
    (hf : Integrable f volume) (hf0 : ∀ z, 0 ≤ f z) :
    m * (∫ z, f z) ≤ L1Ext Λ f ∧ L1Ext Λ f ≤ M * ∫ z, f z := by
  choose χ hχd hχc hχ0 hχl using fun n : ℕ ↦
    exists_smooth_compact_nonneg_L1_close hf hf0 (by positivity : (0 : ℝ) < 1 / (n + 1))
  have h1 := hΛ.tendsto_L1Ext hf hχd hχc
    (tendsto_zero_of_lt_inv (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hχl)
  have h2 : Tendsto (fun n ↦ ∫ z, χ n z) atTop (𝓝 (∫ z, f z)) :=
    tendsto_of_abs_sub_lt_inv fun n ↦
      (abs_integral_sub_le_integral_abs_sub hf
        (integrable_of_smooth_compact (hχd n) (hχc n))).trans_lt (hχl n)
  exact ⟨le_of_tendsto_of_tendsto (h2.const_mul m) h1 (Eventually.of_forall fun n ↦
      (hΛ.pos_bounds (hχd n) (hχc n) (hχ0 n)).1),
    le_of_tendsto_of_tendsto h1 (h2.const_mul M) (Eventually.of_forall fun n ↦
      (hΛ.pos_bounds (hχd n) (hχc n) (hχ0 n)).2)⟩

/-- The `L¹` extension of a functional on test functions is an `L¹` functional. -/
lemma IsTestFunctional.isL1Functional_L1Ext (hΛ : IsTestFunctional m M Λ) :
    IsL1Functional m M (L1Ext Λ) where
  hm := hΛ.hm
  hM := hΛ.hM
  add := hΛ.L1Ext_add
  smul := hΛ.L1Ext_smul
  bound := hΛ.L1Ext_bound
  pos_bounds := hΛ.L1Ext_pos_bounds

end Extension

/-! ### Properties of `L¹` functionals -/

section L1Functional

variable {m M : ℝ} {L : (ℂ → ℝ) → ℝ}

lemma IsL1Functional.sub (hL : IsL1Functional m M L) {f g : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : L (f - g) = L f - L g := by
  have h := hL.add (hf.sub hg) hg
  rw [sub_add_cancel] at h
  linarith

lemma IsL1Functional.map_zero (hL : IsL1Functional m M L) : L (fun _ ↦ (0 : ℝ)) = 0 := by
  simpa using hL.smul 0 (integrable_zero ℂ ℝ volume)

lemma IsL1Functional.mono (hL : IsL1Functional m M L) {f g : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hfg : ∀ z, f z ≤ g z) : L f ≤ L g := by
  have h := (hL.pos_bounds (hg.sub hf) (fun z ↦ sub_nonneg.mpr (hfg z))).1
  have h0 : 0 ≤ m * ∫ z, (g - f) z :=
    mul_nonneg hL.hm (integral_nonneg fun z ↦ sub_nonneg.mpr (hfg z))
  rw [hL.sub hg hf] at h
  linarith

/-- `L` is continuous along `L¹` convergence. -/
lemma IsL1Functional.tendsto_of_tendsto_L1 (hL : IsL1Functional m M L) {ι : Type*}
    {p : Filter ι} {F : ι → ℂ → ℝ} {f : ℂ → ℝ} (hFi : ∀ i, Integrable (F i) volume)
    (hf : Integrable f volume) (hlim : Tendsto (fun i ↦ ∫ z, |F i z - f z|) p (𝓝 0)) :
    Tendsto (fun i ↦ L (F i)) p (𝓝 (L f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hlim.const_mul M)
  rw [Real.norm_eq_abs, ← hL.sub (hFi i) hf]
  exact hL.bound ((hFi i).sub hf)

lemma IsL1Functional.congr_ae (hL : IsL1Functional m M L) {f g : ℂ → ℝ}
    (hf : Integrable f volume) (hfg : f =ᵐ[volume] g) : L f = L g := by
  have hg := hf.congr hfg
  have h0 : ∫ z, |(g - f) z| = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hfg] with z hz
    simp [hz]
  have h := hL.bound (hg.sub hf)
  rw [hL.sub hg hf, h0, mul_zero] at h
  linarith [abs_nonpos_iff.mp h]

/-- `L` is `M`-Lipschitz on `L¹(ℂ)`. -/
lemma IsL1Functional.abs_sub_le_mul_dist (hL : IsL1Functional m M L) (g g' : ℂ →₁[volume] ℝ) :
    |L g' - L g| ≤ M * dist g' g := by
  have hint : Integrable (⇑(g' - g)) volume := L1.integrable_coeFn _
  have hae : (⇑(g' - g) : ℂ → ℝ) =ᵐ[volume] (⇑g' - ⇑g) := Lp.coeFn_sub g' g
  have h1 : L g' - L g = L ⇑(g' - g) := by
    rw [hL.congr_ae hint hae, hL.sub (L1.integrable_coeFn g') (L1.integrable_coeFn g)]
  have h2 := hL.bound hint
  rw [dist_eq_norm, L1.norm_eq_integral_norm, h1]
  simpa only [Real.norm_eq_abs] using h2

lemma IsL1Functional.continuous_L1 (hL : IsL1Functional m M L) :
    Continuous fun g : ℂ →₁[volume] ℝ ↦ L g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨M, hL.hM⟩) fun g g' ↦ by
    rw [Real.dist_eq]; exact hL.abs_sub_le_mul_dist g' g).continuous

end L1Functional

/-! ### Integration against a measure squeezed between multiples of Lebesgue measure -/

/-- `m ∫ f ≤ ∫ f dν ≤ M ∫ f` for `f ≥ 0` integrable, if `m vol ≤ ν ≤ M vol`. -/
lemma integral_pos_bounds_of_le_smul {ν : Measure ℂ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hlow : ENNReal.ofReal m • volume ≤ ν) (hup : ν ≤ ENNReal.ofReal M • volume) {f : ℂ → ℝ}
    (hf : Integrable f volume) (hf0 : ∀ z, 0 ≤ f z) :
    m * (∫ z, f z) ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ M * ∫ z, f z := by
  have hfν : Integrable f ν := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hup
  constructor
  · have h := integral_mono_measure hlow (ae_of_all _ hf0) hfν
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul] at h
  · have h := integral_mono_measure hup (ae_of_all _ hf0)
      (hf.smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at h

/-- Integration against a measure `ν` with `m vol ≤ ν ≤ M vol` is an `L¹` functional. -/
lemma isL1Functional_integral {ν : Measure ℂ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hlow : ENNReal.ofReal m • volume ≤ ν) (hup : ν ≤ ENNReal.ofReal M • volume) :
    IsL1Functional m M (fun f ↦ ∫ z, f z ∂ν) where
  hm := hm
  hM := hM
  add := fun hf hg ↦ integral_add ((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hup)
    ((hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hup)
  smul := fun c _ _ ↦ integral_const_mul c _
  bound := fun hf ↦
    abs_integral_le_integral_abs.trans
      (integral_pos_bounds_of_le_smul hm hM hlow hup hf.abs fun _ ↦ abs_nonneg _).2
  pos_bounds := fun hf hf0 ↦ integral_pos_bounds_of_le_smul hm hM hlow hup hf hf0

end BD
