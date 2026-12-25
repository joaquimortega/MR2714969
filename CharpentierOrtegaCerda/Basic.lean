/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# M00 — Basic API for the statement-level definitions

Elementary lemmas about the definitions of `CharpentierOrtegaCerda/Defs.lean` that several modules
need (blueprint `M00_Defs.md`, §4):

* the sup norm of `ℂ × ℂ`: balls are products of discs;
* tori and corners: closedness, compactness, inclusions;
* slices of a holomorphic function of two variables are holomorphic;
* `IsBoundedHolomorphicOn`, `SameDivisorOn`, `DivisorLEOn`: monotonicity, equivalence relation,
  products, zero sets, slice zero counts;
* `zeroCount`: empty discs, change of radius across a zero-free annulus, congruence, units;
* `torusAverage`: constants, radius `0`, congruence, monotonicity and linearity for continuous
  integrands, symmetry, the mean value property for `log |g|` with `g` zero-free.

The one-variable analytic results (factorization, Jensen, argument principle, local constancy of
zero counts, monotonicity of circle means) are in `CharpentierOrtegaCerda/OneVar/`.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-! ### The sup norm on `ℂ × ℂ` -/

theorem mem_ball_zero_iff_prod {z : ℂ × ℂ} {R : ℝ} :
    z ∈ ball (0 : ℂ × ℂ) R ↔ ‖z.1‖ < R ∧ ‖z.2‖ < R := by
  simp [Prod.norm_def]

theorem mem_closedBall_zero_iff_prod {z : ℂ × ℂ} {R : ℝ} :
    z ∈ closedBall (0 : ℂ × ℂ) R ↔ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  simp [Prod.norm_def]

theorem ball_zero_eq_prod (R : ℝ) : ball (0 : ℂ × ℂ) R = ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R := by
  rw [ball_prod_same]; rfl

/-! ### Tori and corners -/

theorem mem_torus {z : ℂ × ℂ} {r₁ r₂ : ℝ} : z ∈ torus r₁ r₂ ↔ ‖z.1‖ = r₁ ∧ ‖z.2‖ = r₂ :=
  Iff.rfl

theorem torus_eq_prod (r₁ r₂ : ℝ) : torus r₁ r₂ = sphere (0 : ℂ) r₁ ×ˢ sphere (0 : ℂ) r₂ := by
  ext z; simp [mem_torus]

theorem isCompact_torus (r₁ r₂ : ℝ) : IsCompact (torus r₁ r₂) := by
  rw [torus_eq_prod]; exact (isCompact_sphere 0 r₁).prod (isCompact_sphere 0 r₂)

theorem isClosed_torus (r₁ r₂ : ℝ) : IsClosed (torus r₁ r₂) :=
  (isCompact_torus r₁ r₂).isClosed

theorem torus_nonempty {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) : (torus r₁ r₂).Nonempty :=
  ⟨((r₁ : ℂ), (r₂ : ℂ)), by simp [mem_torus, abs_of_nonneg h₁, abs_of_nonneg h₂]⟩

theorem torus_subset_ball {r₁ r₂ R : ℝ} (h₁ : r₁ < R) (h₂ : r₂ < R) :
    torus r₁ r₂ ⊆ ball (0 : ℂ × ℂ) R := fun _ hz ↦
  mem_ball_zero_iff_prod.2 ⟨hz.1 ▸ h₁, hz.2 ▸ h₂⟩

theorem torus_subset_closedBall {r₁ r₂ R : ℝ} (h₁ : r₁ ≤ R) (h₂ : r₂ ≤ R) :
    torus r₁ r₂ ⊆ closedBall (0 : ℂ × ℂ) R := fun _ hz ↦
  mem_closedBall_zero_iff_prod.2 ⟨hz.1 ▸ h₁, hz.2 ▸ h₂⟩

theorem preimage_swap_torus (r₁ r₂ : ℝ) : Prod.swap ⁻¹' torus r₁ r₂ = torus r₂ r₁ := by
  ext z; simp [mem_torus, and_comm]

theorem isOpen_corner (r : ℝ) : IsOpen (corner r) := by
  have h1 : Continuous fun z : ℂ × ℂ ↦ ‖z.1‖ := continuous_norm.comp continuous_fst
  have h2 : Continuous fun z : ℂ × ℂ ↦ ‖z.2‖ := continuous_norm.comp continuous_snd
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

theorem corner_subset_ball (r : ℝ) : corner r ⊆ ball (0 : ℂ × ℂ) 1 := fun _ hz ↦
  mem_ball_zero_iff_prod.2 ⟨hz.2.1, hz.2.2.2⟩

theorem corner_anti {r r' : ℝ} (h : r ≤ r') : corner r' ⊆ corner r := fun _ hz ↦
  ⟨h.trans_lt hz.1, hz.2.1, h.trans_lt hz.2.2.1, hz.2.2.2⟩

theorem torus_subset_corner {r r₁ r₂ : ℝ} (h₁ : r < r₁) (h₁' : r₁ < 1) (h₂ : r < r₂)
    (h₂' : r₂ < 1) : torus r₁ r₂ ⊆ corner r := fun _ hz ↦
  ⟨hz.1 ▸ h₁, hz.1 ▸ h₁', hz.2 ▸ h₂, hz.2 ▸ h₂'⟩

/-! ### Slices and the coordinate swap -/

theorem isOpen_slice_fst {U : Set (ℂ × ℂ)} (hU : IsOpen U) (c : ℂ) :
    IsOpen {w : ℂ | (w, c) ∈ U} :=
  hU.preimage (continuous_id.prodMk continuous_const)

theorem isOpen_slice_snd {U : Set (ℂ × ℂ)} (hU : IsOpen U) (c : ℂ) :
    IsOpen {w : ℂ | (c, w) ∈ U} :=
  hU.preimage (continuous_const.prodMk continuous_id)

/-- The slice `w ↦ h (w, c)` of a holomorphic function is holomorphic. -/
theorem differentiableOn_slice_fst {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ h (w, c)) {w : ℂ | (w, c) ∈ U} :=
  hh.comp (differentiable_id.prodMk (differentiable_const c)).differentiableOn fun _ hw ↦ hw

/-- The slice `w ↦ h (c, w)` of a holomorphic function is holomorphic. -/
theorem differentiableOn_slice_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ h (c, w)) {w : ℂ | (c, w) ∈ U} :=
  hh.comp ((differentiable_const c).prodMk differentiable_id).differentiableOn fun _ hw ↦ hw

/-- Exchanging the variables preserves holomorphy (used to deduce the statements about the second
variable from those about the first one). -/
theorem differentiableOn_comp_swap {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ h z.swap) (Prod.swap ⁻¹' U) :=
  hh.comp (differentiable_snd.prodMk differentiable_fst).differentiableOn fun _ hz ↦ hz

theorem preimage_swap_ball (R : ℝ) : Prod.swap ⁻¹' ball (0 : ℂ × ℂ) R = ball 0 R := by
  ext z
  simp only [mem_preimage, mem_ball_zero_iff_prod, Prod.fst_swap, Prod.snd_swap, and_comm]

/-! ### Bounded holomorphic functions -/

theorem IsBoundedHolomorphicOn.differentiableOn {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : IsBoundedHolomorphicOn f U) : DifferentiableOn ℂ f U :=
  hf.1

theorem IsBoundedHolomorphicOn.mono {f : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)}
    (hf : IsBoundedHolomorphicOn f U) (hVU : V ⊆ U) : IsBoundedHolomorphicOn f V :=
  ⟨hf.1.mono hVU, hf.2.imp fun _ hC z hz ↦ hC z (hVU hz)⟩

theorem isBoundedHolomorphicOn_of_norm_le {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} {C : ℝ}
    (hf : DifferentiableOn ℂ f U) (hC : ∀ z ∈ U, ‖f z‖ ≤ C) : IsBoundedHolomorphicOn f U :=
  ⟨hf, C, hC⟩

theorem IsBoundedHolomorphicOn.mul {f g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : IsBoundedHolomorphicOn f U) (hg : IsBoundedHolomorphicOn g U) :
    IsBoundedHolomorphicOn (fun z ↦ f z * g z) U := by
  obtain ⟨hf, C₁, h₁⟩ := hf
  obtain ⟨hg, C₂, h₂⟩ := hg
  refine ⟨hf.mul hg, max C₁ 0 * max C₂ 0, fun z hz ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((h₁ z hz).trans (le_max_left _ _)) ((h₂ z hz).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-! ### Divisors -/

theorem SameDivisorOn.refl (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : SameDivisorOn f f U :=
  ⟨fun _ ↦ 1, differentiableOn_const 1, fun _ _ ↦ one_ne_zero, fun _ _ ↦ (one_mul _).symm⟩

theorem SameDivisorOn.of_eqOn {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hfh : EqOn f h U) :
    SameDivisorOn f h U :=
  ⟨fun _ ↦ 1, differentiableOn_const 1, fun _ _ ↦ one_ne_zero, fun z hz ↦ by simp [hfh hz]⟩

theorem SameDivisorOn.symm {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hfh : SameDivisorOn f h U) :
    SameDivisorOn h f U := by
  obtain ⟨g, hg, hg0, hfg⟩ := hfh
  refine ⟨fun z ↦ (g z)⁻¹, hg.inv hg0, fun z hz ↦ inv_ne_zero (hg0 z hz), fun z hz ↦ ?_⟩
  rw [hfg z hz, ← mul_assoc, inv_mul_cancel₀ (hg0 z hz), one_mul]

theorem SameDivisorOn.trans {f h k : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hfh : SameDivisorOn f h U)
    (hhk : SameDivisorOn h k U) : SameDivisorOn f k U := by
  obtain ⟨g₁, hg₁, hg₁0, h₁⟩ := hfh
  obtain ⟨g₂, hg₂, hg₂0, h₂⟩ := hhk
  refine ⟨fun z ↦ g₁ z * g₂ z, hg₁.mul hg₂, fun z hz ↦ mul_ne_zero (hg₁0 z hz) (hg₂0 z hz),
    fun z hz ↦ ?_⟩
  rw [h₁ z hz, h₂ z hz, mul_assoc]

theorem SameDivisorOn.mono {f h : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)} (hfh : SameDivisorOn f h U)
    (hVU : V ⊆ U) : SameDivisorOn f h V := by
  obtain ⟨g, hg, hg0, hfg⟩ := hfh
  exact ⟨g, hg.mono hVU, fun z hz ↦ hg0 z (hVU hz), fun z hz ↦ hfg z (hVU hz)⟩

theorem SameDivisorOn.mul {f₁ f₂ h₁ h₂ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (h₁₁ : SameDivisorOn f₁ h₁ U) (h₂₂ : SameDivisorOn f₂ h₂ U) :
    SameDivisorOn (fun z ↦ f₁ z * f₂ z) (fun z ↦ h₁ z * h₂ z) U := by
  obtain ⟨g₁, hg₁, hg₁0, h₁⟩ := h₁₁
  obtain ⟨g₂, hg₂, hg₂0, h₂⟩ := h₂₂
  refine ⟨fun z ↦ g₁ z * g₂ z, hg₁.mul hg₂, fun z hz ↦ mul_ne_zero (hg₁0 z hz) (hg₂0 z hz),
    fun z hz ↦ ?_⟩
  beta_reduce
  rw [h₁ z hz, h₂ z hz]
  ring

/-- Multiplying by a holomorphic unit does not change the divisor. -/
theorem SameDivisorOn.unit_mul {f h g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) (hfh : SameDivisorOn f h U) :
    SameDivisorOn (fun z ↦ g z * f z) h U := by
  obtain ⟨g₀, hg₀, hg₀0, hfg⟩ := hfh
  refine ⟨fun z ↦ g z * g₀ z, hg.mul hg₀, fun z hz ↦ mul_ne_zero (hg0 z hz) (hg₀0 z hz),
    fun z hz ↦ ?_⟩
  beta_reduce
  rw [hfg z hz, mul_assoc]

theorem SameDivisorOn.differentiableOn {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hfh : SameDivisorOn f h U) (hh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ f U := by
  obtain ⟨g, hg, -, hfg⟩ := hfh
  exact (hg.mul hh).congr hfg

/-- Same divisor implies same zero set (`Supp E`). -/
theorem SameDivisorOn.eq_zero_iff {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hfh : SameDivisorOn f h U) {z : ℂ × ℂ} (hz : z ∈ U) : f z = 0 ↔ h z = 0 := by
  obtain ⟨g, -, hg0, hfg⟩ := hfh
  rw [hfg z hz, mul_eq_zero, or_iff_right (hg0 z hz)]

theorem SameDivisorOn.divisorLEOn {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hfh : SameDivisorOn f h U) : DivisorLEOn h f U := by
  obtain ⟨g, hg, -, hfg⟩ := hfh
  exact ⟨g, hg, hfg⟩

theorem DivisorLEOn.refl (h : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : DivisorLEOn h h U :=
  (SameDivisorOn.refl h U).divisorLEOn

theorem DivisorLEOn.trans {h f k : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hhf : DivisorLEOn h f U)
    (hfk : DivisorLEOn f k U) : DivisorLEOn h k U := by
  obtain ⟨g₁, hg₁, h₁⟩ := hhf
  obtain ⟨g₂, hg₂, h₂⟩ := hfk
  refine ⟨fun z ↦ g₂ z * g₁ z, hg₂.mul hg₁, fun z hz ↦ ?_⟩
  rw [h₂ z hz, h₁ z hz, mul_assoc]

theorem DivisorLEOn.mono {h f : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)} (hhf : DivisorLEOn h f U)
    (hVU : V ⊆ U) : DivisorLEOn h f V := by
  obtain ⟨g, hg, hfg⟩ := hhf
  exact ⟨g, hg.mono hVU, fun z hz ↦ hfg z (hVU hz)⟩

/-! ### Zero counts -/

theorem zeroCount_of_nonpos (g : ℂ → ℂ) {ρ : ℝ} (hρ : ρ ≤ 0) : zeroCount g ρ = 0 := by
  simp [zeroCount, ball_eq_empty.2 hρ]

theorem analyticOrderNatAt_eq_zero_of_ne_zero {g : ℂ → ℂ} {a : ℂ} (ha : g a ≠ 0) :
    analyticOrderNatAt g a = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr ha)]

/-- The divisor of an analytic function is its order of vanishing. -/
theorem divisor_apply_eq_analyticOrderNatAt {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U)
    {a : ℂ} (ha : a ∈ U) :
    MeromorphicOn.divisor g U a = (analyticOrderNatAt g a : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg ha]
  unfold analyticOrderNatAt
  cases h : analyticOrderAt g a using ENat.recTopCoe <;> simp

/-- **Change of radius.**  If `g` has no zeros in the annulus `ρ ≤ |w| < ρ'`, the discs of radii
`ρ` and `ρ'` contain the same zeros.  (No analyticity is needed: `analyticOrderNatAt` vanishes at
points where `g ≠ 0`.) -/
theorem zeroCount_eq_of_forall_ne_zero {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρρ' : ρ ≤ ρ')
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ < ρ' → g w ≠ 0) : zeroCount g ρ' = zeroCount g ρ := by
  unfold zeroCount
  refine finsum_mem_inter_support_eq' _ _ _ fun a ha ↦ ?_
  have ha0 : g a = 0 := by
    by_contra h
    exact ha (analyticOrderNatAt_eq_zero_of_ne_zero h)
  simp only [mem_ball, dist_zero_right]
  constructor
  · intro h; by_contra h'; exact hne a (not_lt.1 h') h ha0
  · intro h; linarith

theorem zeroCount_eq_zero_of_forall_ne_zero {g : ℂ → ℂ} {ρ : ℝ}
    (hne : ∀ w : ℂ, ‖w‖ < ρ → g w ≠ 0) : zeroCount g ρ = 0 := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact zeroCount_of_nonpos g hρ
  · rw [zeroCount_eq_of_forall_ne_zero hρ.le fun w _ hw ↦ hne w hw, zeroCount_of_nonpos g le_rfl]

/-- The zero count only depends on the values of `g` in the disc. -/
theorem zeroCount_congr {g g' : ℂ → ℂ} {ρ : ℝ} (hgg' : ∀ w : ℂ, ‖w‖ < ρ → g w = g' w) :
    zeroCount g ρ = zeroCount g' ρ := by
  unfold zeroCount
  refine finsum_mem_congr rfl fun a ha ↦ ?_
  have : g =ᶠ[𝓝 a] g' := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ha)
    fun w hw ↦ hgg' w (by simpa using hw)
  simp [analyticOrderNatAt, analyticOrderAt_congr this]

/-- Multiplying by a holomorphic unit does not change the zero count. -/
theorem zeroCount_mul_unit {g e : ℂ → ℂ} {ρ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (he : DifferentiableOn ℂ e (ball 0 ρ)) (he0 : ∀ w ∈ ball (0 : ℂ) ρ, e w ≠ 0) :
    zeroCount (fun w ↦ e w * g w) ρ = zeroCount g ρ := by
  unfold zeroCount
  refine finsum_mem_congr rfl fun a ha ↦ ?_
  have hea := he.analyticOnNhd isOpen_ball a ha
  have hga := hg.analyticOnNhd isOpen_ball a ha
  have h := analyticOrderAt_mul hea hga
  have h0 : analyticOrderAt e a = 0 := hea.analyticOrderAt_eq_zero.2 (he0 a ha)
  simp only [analyticOrderNatAt]
  rw [show (fun w ↦ e w * g w) = e * g from rfl, h, h0, zero_add]

/-- Functions with the same divisor have slices with the same zero counts. -/
theorem SameDivisorOn.zeroCount_slice_fst {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) (hfh : SameDivisorOn f h U) {c : ℂ} {ρ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ < ρ → (w, c) ∈ U) :
    zeroCount (fun w ↦ f (w, c)) ρ = zeroCount (fun w ↦ h (w, c)) ρ := by
  obtain ⟨g, hg, hg0, hfg⟩ := hfh
  have hball : ball (0 : ℂ) ρ ⊆ {w : ℂ | (w, c) ∈ U} := fun w hw ↦
    hsub w (by simpa using hw)
  rw [zeroCount_congr (g' := fun w ↦ g (w, c) * h (w, c)) fun w hw ↦ hfg _ (hsub w hw)]
  exact zeroCount_mul_unit ((differentiableOn_slice_fst hh c).mono hball)
    ((differentiableOn_slice_fst hg c).mono hball) fun w hw ↦ hg0 _ (hball hw)

/-! ### Torus means -/

theorem torusAverage_const (a r₁ r₂ : ℝ) : torusAverage (fun _ ↦ a) r₁ r₂ = a := by
  simp [torusAverage, Real.circleAverage_const]

theorem torusAverage_zero_left (u : ℂ × ℂ → ℝ) (r₂ : ℝ) :
    torusAverage u 0 r₂ = Real.circleAverage (fun w ↦ u (0, w)) 0 r₂ := by
  simp [torusAverage]

theorem torusAverage_zero_right (u : ℂ × ℂ → ℝ) (r₁ : ℝ) :
    torusAverage u r₁ 0 = Real.circleAverage (fun w ↦ u (w, 0)) 0 r₁ := by
  simp [torusAverage]

theorem torusAverage_abs_radius (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) :
    torusAverage u |r₁| |r₂| = torusAverage u r₁ r₂ := by
  simp [torusAverage]

/-- The torus mean only depends on the values on the torus `T_{|r₁|} × T_{|r₂|}`. -/
theorem torusAverage_congr {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (huv : EqOn u v (torus |r₁| |r₂|)) :
    torusAverage u r₁ r₂ = torusAverage v r₁ r₂ := by
  unfold torusAverage
  refine Real.circleAverage_congr_sphere fun w₁ hw₁ ↦ ?_
  refine Real.circleAverage_congr_sphere fun w₂ hw₂ ↦ huv ?_
  simp only [mem_sphere_zero_iff_norm] at hw₁ hw₂
  exact ⟨hw₁, hw₂⟩

/-- Continuity of a circle mean with respect to a parameter (first-variable circles). -/
theorem continuousOn_circleAverage_fst {u : ℂ × ℂ → ℝ} {K : Set ℂ} {r : ℝ}
    (hu : ContinuousOn u (sphere (0 : ℂ) |r| ×ˢ K)) :
    ContinuousOn (fun c ↦ Real.circleAverage (fun w ↦ u (w, c)) 0 r) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ p : K × ℝ, (circleMap 0 r p.2, (p.1 : ℂ)) ∈ sphere (0 : ℂ) |r| ×ˢ K :=
    fun p ↦ ⟨by simp, p.1.2⟩
  have hc : Continuous (fun p : K × ℝ ↦ u (circleMap 0 r p.2, (p.1 : ℂ))) :=
    hu.comp_continuous (by fun_prop) hmem
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun (c : K) (θ : ℝ) ↦ u (circleMap 0 r θ, (c : ℂ))) hc 0
    (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹

/-- Continuity of a circle mean with respect to a parameter (second-variable circles). -/
theorem continuousOn_circleAverage_snd {u : ℂ × ℂ → ℝ} {K : Set ℂ} {r : ℝ}
    (hu : ContinuousOn u (K ×ˢ sphere (0 : ℂ) |r|)) :
    ContinuousOn (fun c ↦ Real.circleAverage (fun w ↦ u (c, w)) 0 r) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ p : K × ℝ, ((p.1 : ℂ), circleMap 0 r p.2) ∈ K ×ˢ sphere (0 : ℂ) |r| :=
    fun p ↦ ⟨p.1.2, by simp⟩
  have hc : Continuous (fun p : K × ℝ ↦ u ((p.1 : ℂ), circleMap 0 r p.2)) :=
    hu.comp_continuous (by fun_prop) hmem
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun (c : K) (θ : ℝ) ↦ u ((c : ℂ), circleMap 0 r θ)) hc 0
    (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹

/-- The inner circle mean of a function continuous on a torus is continuous on the outer circle. -/
theorem continuousOn_inner_circleAverage {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hu : ContinuousOn u (torus r₁ r₂)) :
    ContinuousOn (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) (sphere 0 |r₁|) := by
  refine continuousOn_circleAverage_snd (hu.mono ?_)
  rw [torus_eq_prod, abs_of_nonneg hr₁, abs_of_nonneg hr₂]

/-- The inner circle mean of a function continuous on a torus is circle integrable. -/
theorem circleIntegrable_inner_circleAverage {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hu : ContinuousOn u (torus r₁ r₂)) :
    CircleIntegrable (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) 0 r₁ :=
  (continuousOn_inner_circleAverage hr₁ hr₂ hu).circleIntegrable'

/-- A function continuous on a torus has continuous slices, hence circle integrable ones. -/
theorem circleIntegrable_slice_snd {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hu : ContinuousOn u (torus r₁ r₂)) {w₁ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) |r₁|) :
    CircleIntegrable (fun w₂ ↦ u (w₁, w₂)) 0 r₂ := by
  refine ContinuousOn.circleIntegrable hr₂ ?_
  refine (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun w₂ hw₂ ↦ ?_)
  rw [abs_of_nonneg hr₁] at hw₁
  exact ⟨by simpa using hw₁, by simpa using hw₂⟩

theorem torusAverage_mono {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) (hv : ContinuousOn v (torus r₁ r₂))
    (huv : ∀ z ∈ torus r₁ r₂, u z ≤ v z) : torusAverage u r₁ r₂ ≤ torusAverage v r₁ r₂ := by
  unfold torusAverage
  refine Real.circleAverage_mono (circleIntegrable_inner_circleAverage hr₁ hr₂ hu)
    (circleIntegrable_inner_circleAverage hr₁ hr₂ hv) fun w₁ hw₁ ↦ ?_
  refine Real.circleAverage_mono (circleIntegrable_slice_snd hr₁ hr₂ hu hw₁)
    (circleIntegrable_slice_snd hr₁ hr₂ hv hw₁) fun w₂ hw₂ ↦ huv _ ?_
  rw [abs_of_nonneg hr₁] at hw₁
  rw [abs_of_nonneg hr₂] at hw₂
  exact ⟨by simpa using hw₁, by simpa using hw₂⟩

theorem torusAverage_le_of_forall_le {u : ℂ × ℂ → ℝ} {r₁ r₂ C : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hu : ContinuousOn u (torus r₁ r₂)) (huC : ∀ z ∈ torus r₁ r₂, u z ≤ C) :
    torusAverage u r₁ r₂ ≤ C := by
  simpa [torusAverage_const] using
    torusAverage_mono hr₁ hr₂ hu continuousOn_const huC

theorem torusAverage_add {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) (hv : ContinuousOn v (torus r₁ r₂)) :
    torusAverage (fun z ↦ u z + v z) r₁ r₂ = torusAverage u r₁ r₂ + torusAverage v r₁ r₂ := by
  unfold torusAverage
  have h1 := circleIntegrable_inner_circleAverage hr₁ hr₂ hu
  have h2 := circleIntegrable_inner_circleAverage hr₁ hr₂ hv
  rw [← Real.circleAverage_add h1 h2]
  refine Real.circleAverage_congr_sphere fun w₁ hw₁ ↦ ?_
  exact Real.circleAverage_add (circleIntegrable_slice_snd hr₁ hr₂ hu hw₁)
    (circleIntegrable_slice_snd hr₁ hr₂ hv hw₁)

theorem torusAverage_sub {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) (hv : ContinuousOn v (torus r₁ r₂)) :
    torusAverage (fun z ↦ u z - v z) r₁ r₂ = torusAverage u r₁ r₂ - torusAverage v r₁ r₂ := by
  unfold torusAverage
  have h1 := circleIntegrable_inner_circleAverage hr₁ hr₂ hu
  have h2 := circleIntegrable_inner_circleAverage hr₁ hr₂ hv
  rw [← Real.circleAverage_sub h1 h2]
  refine Real.circleAverage_congr_sphere fun w₁ hw₁ ↦ ?_
  exact Real.circleAverage_sub (circleIntegrable_slice_snd hr₁ hr₂ hu hw₁)
    (circleIntegrable_slice_snd hr₁ hr₂ hv hw₁)

/-- **Mean value property of `log |g|`** for `g` holomorphic and zero-free on a neighbourhood of a
closed polydisc (`log |g|` is pluriharmonic). -/
theorem torusAverage_log_norm_of_ne_zero {g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → z ∈ U)
    (hne : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → g z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖g z‖) r₁ r₂ = Real.log ‖g 0‖ := by
  unfold torusAverage
  have hinner : ∀ w₁ : ℂ, ‖w₁‖ = r₁ →
      Real.circleAverage (fun w₂ ↦ Real.log ‖g (w₁, w₂)‖) 0 r₂ = Real.log ‖g (w₁, 0)‖ := by
    intro w₁ hw₁
    have hopen := isOpen_slice_snd hU w₁
    have hcl : closedBall (0 : ℂ) |r₂| ⊆ {w : ℂ | (w₁, w) ∈ U} := fun w hw ↦ by
      rw [abs_of_nonneg hr₂] at hw
      exact hsub (w₁, w) hw₁.le (by simpa using hw)
    refine AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
      (((differentiableOn_slice_snd hg w₁).analyticOnNhd hopen).mono hcl) fun w hw ↦ ?_
    rw [abs_of_nonneg hr₂] at hw
    exact hne (w₁, w) hw₁.le (by simpa using hw)
  rw [Real.circleAverage_congr_sphere (f₂ := fun w₁ ↦ Real.log ‖g (w₁, 0)‖) fun w₁ hw₁ ↦
    hinner w₁ (by simpa [abs_of_nonneg hr₁] using hw₁)]
  have hopen := isOpen_slice_fst hU (0 : ℂ)
  have hcl : closedBall (0 : ℂ) |r₁| ⊆ {w : ℂ | (w, (0 : ℂ)) ∈ U} := fun w hw ↦ by
    rw [abs_of_nonneg hr₁] at hw
    exact hsub (w, 0) (by simpa using hw) (by simpa using hr₂)
  exact AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
    (((differentiableOn_slice_fst hg 0).analyticOnNhd hopen).mono hcl) fun w hw ↦ by
      rw [abs_of_nonneg hr₁] at hw
      exact hne (w, 0) (by simpa using hw) (by simpa using hr₂)

end COC
