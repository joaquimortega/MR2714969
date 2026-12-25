/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma4

/-!
# M09 — Theorem 1′ (divisor form)

Dilation and limit (§2.3, p. 345; blueprint `M09_Theorem1Prime.md`).

For every `n` the dilated function `h_n(w) = h(r¹_n w₁, r²_n w₂)` is holomorphic on a polydisc
`D_R × D_R`, `R > 1`, and has no zeros on a product of annuli around `T²` (compactness of the torus
`T_{r¹_n} × T_{r²_n}`); its slice counts on `T²` are those of `h` on `T_{r¹_n} × T_{r²_n}` and its
torus mean over `T²` is the mean of `log |h|` over `T_{r¹_n} × T_{r²_n}`.  `lemma4_strong` gives a
unit `E_n`; rescaled back, `e_n(z) = E_n(z₁/r¹_n, z₂/r²_n)` is a unit on `D_{r¹_n} × D_{r²_n}` with
`|h e_n| ≤ 2^M` and `log |e_n(0)| ≥ -A`.  The maximum principle on the tori `T_{r¹_m} × T_{r²_m}`
(where `|h| ≥ c_m > 0`) and Harnack's inequality give two-sided bounds for `e_n` on every ball
`ball 0 (min r¹_m r²_m)`, `n` large; Montel's theorem along an ultrafilter finer than `atTop`
gives a holomorphic limit `g`, zero-free by the lower bound, with `|h g| ≤ 2^M`.  Then
`f = 2^{-M} g h`.

## Main statements

* `COC.theorem1'`: Theorem 1′, divisor form (statement frozen; see `blueprint/README.md` §4),
  reduced to `COC.theorem1'_of_pos` (radii in `(0, 1)`) by dropping finitely many radii.
* `COC.Theorem1Prime.exists_unit_polydisc`: Lemma 4 (strong form) on a polydisc
  `D_{ρ₁} × D_{ρ₂}`, by dilation (reusable in §3, module M11).
* `COC.Theorem1Prime.exists_tendsto_of_eventually_bounded`: Montel + gluing on `D²`.
* `COC.Theorem1Prime.exists_limit_unit`: the limit unit of §2.3.

The helpers live in the namespace `COC.Theorem1Prime` to avoid name clashes with helpers of
other modules written in parallel; they can be moved (e.g. to `Polydisc.lean`) later.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

namespace Theorem1Prime

/-! ### Polydiscs, tori, dilations -/

/-- The open polydisc `D_{ρ₁} × D_{ρ₂}`. -/
noncomputable def polydisc (ρ₁ ρ₂ : ℝ) : Set (ℂ × ℂ) :=
  ball (0 : ℂ) ρ₁ ×ˢ ball (0 : ℂ) ρ₂

@[simp]
theorem mem_polydisc {ρ₁ ρ₂ : ℝ} {z : ℂ × ℂ} :
    z ∈ polydisc ρ₁ ρ₂ ↔ ‖z.1‖ < ρ₁ ∧ ‖z.2‖ < ρ₂ := by
  simp [polydisc]

theorem isOpen_polydisc (ρ₁ ρ₂ : ℝ) : IsOpen (polydisc ρ₁ ρ₂) := by
  exact isOpen_ball.prod isOpen_ball

/-- The dilation `(w₁, w₂) ↦ (ρ₁ w₁, ρ₂ w₂)`. -/
noncomputable def dilate (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2)

@[simp]
theorem dilate_apply (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) :
    dilate ρ₁ ρ₂ w = ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2) := by
  rfl

theorem differentiable_dilate (ρ₁ ρ₂ : ℝ) : Differentiable ℂ (dilate ρ₁ ρ₂) := by
  unfold dilate; fun_prop

theorem dilate_dilate_inv {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (z : ℂ × ℂ) :
    dilate ρ₁ ρ₂ (dilate ρ₁⁻¹ ρ₂⁻¹ z) = z := by
  have h₁ : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast hρ₁
  have h₂ : (ρ₂ : ℂ) ≠ 0 := by exact_mod_cast hρ₂
  ext <;> simp [dilate, h₁, h₂]

/-- A continuous function without zeros on a compact set is bounded below there by a positive
constant. -/
theorem exists_pos_le_norm {h : ℂ × ℂ → ℂ} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hc : ContinuousOn h K) (hne : ∀ z ∈ K, h z ≠ 0) : ∃ c > 0, ∀ z ∈ K, c ≤ ‖h z‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne hc.norm
  exact ⟨‖h x‖, norm_pos_iff.2 (hne x hx), fun z hz ↦ hmin hz⟩

/-! ### A zero-free product of annuli around `T²` -/

/-- A point whose coordinates have moduli `δ`-close to `1` is `δ`-close to `T²` (sup norm): the
nearest point is `(z₁/|z₁|, z₂/|z₂|)`. -/
theorem mem_thickening_torus_one {δ : ℝ} {z : ℂ × ℂ} (h₁ : |‖z.1‖ - 1| < δ)
    (h₂ : |‖z.2‖ - 1| < δ) : z ∈ thickening δ (torus 1 1) := by
  have key : ∀ w : ℂ, ∃ u : ℂ, ‖u‖ = 1 ∧ ‖w - u‖ = |‖w‖ - 1| := by
    intro w
    by_cases hw : w = 0
    · exact ⟨1, by simp, by simp [hw]⟩
    · have hn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
      have hn' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      refine ⟨w / (‖w‖ : ℂ), by simp [hn], ?_⟩
      have : w - w / (‖w‖ : ℂ) = w * (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
      field_simp
  obtain ⟨u₁, hu₁, hd₁⟩ := key z.1
  obtain ⟨u₂, hu₂, hd₂⟩ := key z.2
  rw [mem_thickening_iff]
  refine ⟨(u₁, u₂), ?_, ?_⟩
  · simp [torus, hu₁, hu₂]
  · rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hd₁, hd₂]
    exact max_lt h₁ h₂

/-- If `H` is continuous on `D_{R₀} × D_{R₀}` (`R₀ > 1`) and has no zeros on `T²`, then it has no
zeros on a product of annuli `{s < |z_i| < R}` with `0 ≤ s < 1 < R ≤ R₀`.  (With `δ` from
`IsCompact.exists_thickening_subset_open`: `s = 1 - δ'`, `R = 1 + δ'`,
`δ' = min (min δ (R₀ - 1)) (1/2)`.) -/
theorem exists_annuli_ne_zero {H : ℂ × ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hH : ContinuousOn H (ball 0 R₀)) (hT : ∀ z ∈ torus 1 1, H z ≠ 0) :
    ∃ s R : ℝ, 0 ≤ s ∧ s < 1 ∧ 1 < R ∧ R ≤ R₀ ∧
      ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0 := by
  have hopen : IsOpen (ball (0 : ℂ × ℂ) R₀ ∩ H ⁻¹' {0}ᶜ) :=
    hH.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hsub : torus 1 1 ⊆ ball (0 : ℂ × ℂ) R₀ ∩ H ⁻¹' {0}ᶜ := fun z hz ↦
    ⟨torus_subset_ball hR₀ hR₀ hz, hT z hz⟩
  obtain ⟨δ, hδ, hth⟩ := (isCompact_torus 1 1).exists_thickening_subset_open hopen hsub
  set δ' := min (min δ (R₀ - 1)) (1 / 2)
  have hδ'0 : 0 < δ' := lt_min (lt_min hδ (by linarith)) (by norm_num)
  have hδ'1 : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'2 : δ' ≤ R₀ - 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'3 : δ' ≤ 1 / 2 := min_le_right _ _
  refine ⟨1 - δ', 1 + δ', by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro z h1 h1' h2 h2'
  exact (hth (mem_thickening_torus_one (δ := δ)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith))).2

/-! ### Rescaling of zero counts and torus means -/

/-- The order of vanishing is invariant under the dilation `w ↦ c w`, `c ≠ 0`. -/
theorem analyticOrderNatAt_comp_mul {g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun w ↦ g (c * w)) a = analyticOrderNatAt g (c * a) := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ c * w) a := by fun_prop
  have h2 : deriv (fun w : ℂ ↦ c * w) a ≠ 0 := by simpa using hc
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := g) h1 h2
  simp only [analyticOrderNatAt]
  exact congrArg ENat.toNat this

/-- The zeros of `w ↦ g(c w)` in `D_ρ` are those of `g` in `D_{cρ}` (`c > 0`). -/
theorem zeroCount_comp_mul {g : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    zeroCount (fun w ↦ g ((c : ℂ) * w)) ρ = zeroCount g (c * ρ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold zeroCount
  refine finsum_mem_eq_of_bijOn (fun w ↦ (c : ℂ) * w) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc] at hw ⊢
      exact mul_lt_mul_of_pos_left hw hc
    · intro x _ y _ hxy
      exact mul_left_cancel₀ hc' hxy
    · intro w hw
      refine ⟨w / c, ?_, ?_⟩
      · simp only [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc] at hw ⊢
        rwa [div_lt_iff₀ hc, mul_comm]
      · simp only; field_simp
  · intro x _
    exact analyticOrderNatAt_comp_mul hc' x

/-- The mean of `u ∘ dilate ρ₁ ρ₂` over `T²` is the mean of `u` over `T_{ρ₁} × T_{ρ₂}`. -/
theorem torusAverage_comp_dilate (u : ℂ × ℂ → ℝ) (ρ₁ ρ₂ : ℝ) :
    torusAverage (fun z ↦ u (dilate ρ₁ ρ₂ z)) 1 1 = torusAverage u ρ₁ ρ₂ := by
  unfold torusAverage
  rw [Real.circleAverage_eq_circleAverage_zero_one (R := ρ₁)]
  congr 1
  ext w₁
  rw [Real.circleAverage_eq_circleAverage_zero_one (R := ρ₂)]
  simp [dilate]

/-! ### Lemma 4 on a polydisc -/

/-- The dilation `h ∘ dilate ρ₁ ρ₂` of a holomorphic function on `D²` is holomorphic on
`D_R × D_R` when `R ρ_i ≤ 1`. -/
theorem differentiableOn_comp_dilate {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1) :
    DifferentiableOn ℂ (fun w ↦ h (dilate ρ₁ ρ₂ w)) (ball 0 R) := by
  refine hh.comp (differentiable_dilate ρ₁ ρ₂).differentiableOn ?_
  intro w hw
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
  rw [mem_ball_zero_iff, Prod.norm_def, dilate_apply, max_lt_iff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁, abs_of_pos hρ₂]
  constructor <;> nlinarith [norm_nonneg w.1, norm_nonneg w.2]

/-- **Lemma 4 on a polydisc** (strong form, by dilation).  Let `0 < ρ_i`, `0 ≤ s < 1 < R`,
`R ρ_i ≤ 1`, and suppose that the dilation `w ↦ h(ρ₁ w₁, ρ₂ w₂)` has no zeros on the product of
annuli `{s < |w_i| < R}` and that the slice counts of `h` on `T_{ρ₁} × T_{ρ₂}` are at most `M`.
Then there is a holomorphic unit `e` on a neighbourhood `D_{R' ρ₁} × D_{R' ρ₂}` of the closed
polydisc with `|h e| ≤ 2^M` on the closed polydisc, `|h e| ≥ (1 - s)^M` on `T_{ρ₁} × T_{ρ₂}` and
`log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`.  (`e = E ∘ dilate ρ₁⁻¹ ρ₂⁻¹`, `E` from
`lemma4_strong` applied to `h ∘ dilate ρ₁ ρ₂`.) -/
theorem exists_unit_polydisc {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ s R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hs0 : 0 ≤ s) (hs : s < 1) (hR : 1 < R)
    (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1)
    (hne : ∀ w : ℂ × ℂ, s < ‖w.1‖ → ‖w.1‖ < R → s < ‖w.2‖ → ‖w.2‖ < R →
      h (dilate ρ₁ ρ₂ w) ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ R' > 1, ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc (R' * ρ₁) (R' * ρ₂)) ∧
      (∀ z ∈ polydisc (R' * ρ₁) (R' * ρ₂), e z ≠ 0) ∧
      (∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → ‖h z * e z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus ρ₁ ρ₂, (1 - s) ^ M ≤ ‖h z * e z‖) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  set H : ℂ × ℂ → ℂ := fun w ↦ h (dilate ρ₁ ρ₂ w) with hHdef
  have hH : DifferentiableOn ℂ H (ball 0 R) := differentiableOn_comp_dilate hh hρ₁ hρ₂ hRρ₁ hRρ₂
  have hnorm1 : ∀ w : ℂ, ‖(ρ₁ : ℂ) * w‖ = ρ₁ * ‖w‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁]
  have hnorm2 : ∀ w : ℂ, ‖(ρ₂ : ℂ) * w‖ = ρ₂ * ‖w‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₂]
  have hHM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M := by
    intro z hz
    have h1 : zeroCount (fun w ↦ H (w, z.2)) 1 =
        zeroCount (fun v ↦ h (v, (ρ₂ : ℂ) * z.2)) ρ₁ := by
      simpa [hHdef] using zeroCount_comp_mul (g := fun v ↦ h (v, (ρ₂ : ℂ) * z.2)) hρ₁ 1
    have h2 : zeroCount (fun w ↦ H (z.1, w)) 1 =
        zeroCount (fun v ↦ h ((ρ₁ : ℂ) * z.1, v)) ρ₂ := by
      simpa [hHdef] using zeroCount_comp_mul (g := fun v ↦ h ((ρ₁ : ℂ) * z.1, v)) hρ₂ 1
    rw [h1, h2]
    have hmem : ((ρ₁ : ℂ) * z.1, (ρ₂ : ℂ) * z.2) ∈ torus ρ₁ ρ₂ := by
      simp only [torus, mem_ofPred_eq, hnorm1, hnorm2, hz.1, hz.2, mul_one]
      exact ⟨trivial, trivial⟩
    exact hM ((ρ₁ : ℂ) * z.1, (ρ₂ : ℂ) * z.2) hmem
  obtain ⟨R', hR', E, hE, hE0, hEb, hEl, hE0v⟩ := lemma4_strong hR hs0 hs hH hne hHM
  have hinv : ∀ z : ℂ × ℂ, H (dilate ρ₁⁻¹ ρ₂⁻¹ z) = h z := fun z ↦ by
    simp only [hHdef, dilate_dilate_inv hρ₁.ne' hρ₂.ne']
  set e : ℂ × ℂ → ℂ := fun z ↦ E (dilate ρ₁⁻¹ ρ₂⁻¹ z) with hedef
  have hmaps : ∀ z ∈ polydisc (R' * ρ₁) (R' * ρ₂), dilate ρ₁⁻¹ ρ₂⁻¹ z ∈ ball (0 : ℂ × ℂ) R' := by
    intro z hz
    rw [mem_polydisc] at hz
    rw [mem_ball_zero_iff, Prod.norm_def, dilate_apply, max_lt_iff]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₁,
      abs_of_pos hρ₂]
    constructor
    · rw [inv_mul_lt_iff₀ hρ₁]; linarith
    · rw [inv_mul_lt_iff₀ hρ₂]; linarith
  refine ⟨R', hR', e, ?_, fun z hz ↦ hE0 _ (hmaps z hz), ?_, ?_, ?_⟩
  · exact hE.comp (differentiable_dilate _ _).differentiableOn hmaps
  · intro z hz₁ hz₂
    rw [← hinv z]
    apply hEb
    rw [mem_closedBall_zero_iff, Prod.norm_def, dilate_apply, max_le_iff]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₁,
      abs_of_pos hρ₂]
    exact ⟨by rw [inv_mul_le_iff₀ hρ₁]; linarith, by rw [inv_mul_le_iff₀ hρ₂]; linarith⟩
  · intro z hz
    rw [← hinv z]
    apply hEl
    simp only [torus, mem_ofPred_eq, dilate_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hρ₁, abs_of_pos hρ₂, hz.1, hz.2]
    exact ⟨inv_mul_cancel₀ hρ₁.ne', inv_mul_cancel₀ hρ₂.ne'⟩
  · have : dilate ρ₁⁻¹ ρ₂⁻¹ 0 = 0 := by simp [dilate]
    simp only [hedef, this, hE0v, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp, hHdef]
    rw [torusAverage_comp_dilate (fun z ↦ Real.log ‖h z‖)]

/-- **One step of §2.3.**  If `h` has no zeros on the torus `T_{ρ₁} × T_{ρ₂}` (`0 < ρ_i < 1`) and
its slice counts there are at most `M`, there is a holomorphic unit `e` on `D_{ρ₁} × D_{ρ₂}` with
`|h e| ≤ 2^M` and `log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`. -/
theorem exists_unit_of_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (hρ₂ : ρ₂ ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ z ∈ torus ρ₁ ρ₂, h z ≠ 0) {M : ℕ}
    (hb : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc ρ₁ ρ₂) ∧
      (∀ z ∈ polydisc ρ₁ ρ₂, e z ≠ 0) ∧ (∀ z ∈ polydisc ρ₁ ρ₂, ‖h z * e z‖ ≤ 2 ^ M) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  obtain ⟨h₁0, h₁1⟩ := hρ₁
  obtain ⟨h₂0, h₂1⟩ := hρ₂
  set R₀ := min ρ₁⁻¹ ρ₂⁻¹
  have hR₀1 : 1 < R₀ := lt_min (one_lt_inv₀ h₁0 |>.2 h₁1) (one_lt_inv₀ h₂0 |>.2 h₂1)
  have hR₀ρ₁ : R₀ * ρ₁ ≤ 1 := by
    calc R₀ * ρ₁ ≤ ρ₁⁻¹ * ρ₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) h₁0.le
      _ = 1 := inv_mul_cancel₀ h₁0.ne'
  have hR₀ρ₂ : R₀ * ρ₂ ≤ 1 := by
    calc R₀ * ρ₂ ≤ ρ₂⁻¹ * ρ₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) h₂0.le
      _ = 1 := inv_mul_cancel₀ h₂0.ne'
  have hT : ∀ w ∈ torus 1 1, h (dilate ρ₁ ρ₂ w) ≠ 0 := by
    intro w hw
    apply ha
    simp only [torus, mem_ofPred_eq] at hw ⊢
    simp [hw.1, hw.2, abs_of_pos h₁0, abs_of_pos h₂0]
  obtain ⟨s, R, hs0, hs1, hR1, hRR₀, hne⟩ := exists_annuli_ne_zero hR₀1
    (differentiableOn_comp_dilate hh h₁0 h₂0 hR₀ρ₁ hR₀ρ₂).continuousOn hT
  have hRρ₁ : R * ρ₁ ≤ 1 := (mul_le_mul_of_nonneg_right hRR₀ h₁0.le).trans hR₀ρ₁
  have hRρ₂ : R * ρ₂ ≤ 1 := (mul_le_mul_of_nonneg_right hRR₀ h₂0.le).trans hR₀ρ₂
  obtain ⟨R', hR', e, he, he0, hbd, -, hlog⟩ :=
    exists_unit_polydisc hh h₁0 h₂0 hs0 hs1 hR1 hRρ₁ hRρ₂ hne hb
  have hsub : polydisc ρ₁ ρ₂ ⊆ polydisc (R' * ρ₁) (R' * ρ₂) := by
    intro z hz
    rw [mem_polydisc] at hz ⊢
    exact ⟨hz.1.trans (lt_mul_left h₁0 hR'), hz.2.trans (lt_mul_left h₂0 hR')⟩
  exact ⟨e, he.mono hsub, fun z hz ↦ he0 z (hsub hz),
    fun z hz ↦ hbd z (mem_polydisc.1 hz).1.le (mem_polydisc.1 hz).2.le, hlog⟩

/-! ### Two-sided local bounds -/

/-- **Upper bound** (maximum principle on a torus where `|h| ≥ c`): if `|h e| ≤ C` on `U` and
`|h| ≥ c > 0` on `T_{ρ₁} × T_{ρ₂}`, then `|e| ≤ C / c` on the closed polydisc. -/
theorem norm_le_div_of_forall_mem_torus {h e : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (he : DifferentiableOn ℂ e U) {ρ₁ ρ₂ c C : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → z ∈ U) (hc : 0 < c)
    (hhc : ∀ z ∈ torus ρ₁ ρ₂, c ≤ ‖h z‖) (hC : ∀ z ∈ torus ρ₁ ρ₂, ‖h z * e z‖ ≤ C) {z : ℂ × ℂ}
    (hz₁ : ‖z.1‖ ≤ ρ₁) (hz₂ : ‖z.2‖ ≤ ρ₂) : ‖e z‖ ≤ C / c := by
  refine norm_le_of_forall_mem_torus hU he hsub (fun w hw ↦ ?_) hz₁ hz₂
  rw [le_div_iff₀ hc]
  calc ‖e w‖ * c ≤ ‖e w‖ * ‖h w‖ := mul_le_mul_of_nonneg_left (hhc w hw) (norm_nonneg _)
    _ = ‖h w * e w‖ := by rw [norm_mul, mul_comm]
    _ ≤ C := hC w hw

/-- **Lower bound** (Harnack): a holomorphic unit `e` on `D_R × D_R` with `|e| ≤ B` and
`log |e(0)| ≥ -A` satisfies `|e(z)| ≥ exp(log B - ((R + |z|)/(R - |z|))² (log B + A))`. -/
theorem exp_le_norm_of_harnack {e : ℂ × ℂ → ℂ} {R B A : ℝ}
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖e z‖ ≤ B) (hA : -A ≤ Real.log ‖e 0‖) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) R) :
    Real.exp (Real.log B - ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B + A)) ≤ ‖e z‖ := by
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have hlog : ∀ w ∈ ball (0 : ℂ × ℂ) R, Real.log ‖e w‖ ≤ Real.log B := fun w hw ↦
    Real.log_le_log (norm_pos_iff.2 (he0 w hw)) (hB w hw)
  have H := harnack_log_norm (norm_nonneg z) hzR he he0 hlog (mem_closedBall_zero_iff.2 le_rfl)
  have hK : 0 ≤ ((R + ‖z‖) / (R - ‖z‖)) ^ 2 := sq_nonneg _
  have H2 : ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B - Real.log ‖e 0‖) ≤
      ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B + A) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 (he0 z hz))]
  linarith

/-! ### The limit -/

/-- **Montel and gluing.**  Let `R_m → 1` and let `e_n` be holomorphic and bounded by `B_m` on
`ball 0 R_m` for `n ≥ N_m`.  Along an ultrafilter `𝒰 ≤ atTop`, `e_n` converges pointwise on `D²`
to a holomorphic function.  (Montel on each `ball 0 R_m` for the family `e_{max n N_m}`; the
limits agree with `z ↦ limUnder 𝒰 (e · z)`.) -/
theorem exists_tendsto_of_eventually_bounded (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {e : ℕ → ℂ × ℂ → ℂ} {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 1)) {N : ℕ → ℕ} {B : ℕ → ℝ}
    (he : ∀ m n, N m ≤ n → DifferentiableOn ℂ (e n) (ball 0 (R m)))
    (hB : ∀ m n, N m ≤ n → ∀ z ∈ ball (0 : ℂ × ℂ) (R m), ‖e n z‖ ≤ B m) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  -- Montel on each ball
  have hM : ∀ m, ∃ gm : ℂ × ℂ → ℂ, DifferentiableOn ℂ gm (ball 0 (R m)) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) (R m), Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (gm z)) := by
    intro m
    obtain ⟨gm, hgm, -, hlim⟩ := exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_ball
      (F := fun n ↦ e (max n (N m))) (fun n ↦ he m _ (le_max_right _ _))
      (M := fun _ ↦ B m) continuousOn_const (fun n z hz ↦ hB m _ (le_max_right _ _) z hz)
    refine ⟨gm, hgm, fun z hz ↦ ?_⟩
    refine (hlim.tendsto_at hz).congr' ?_
    have : ∀ᶠ n in (atTop : Filter ℕ), e (max n (N m)) z = e n z := by
      filter_upwards [eventually_ge_atTop (N m)] with n hn
      rw [max_eq_left hn]
    exact h𝒰 this
  choose gm hgm hgml using hM
  have hex : ∀ z ∈ ball (0 : ℂ × ℂ) 1, ∃ m, z ∈ ball (0 : ℂ × ℂ) (R m) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨m, hm⟩ := (hR.eventually_const_lt hz).exists
    exact ⟨m, mem_ball_zero_iff.2 hm⟩
  let g : ℂ × ℂ → ℂ := fun z ↦ limUnder (𝒰 : Filter ℕ) (fun n ↦ e n z)
  have hg : ∀ m, ∀ z ∈ ball (0 : ℂ × ℂ) (R m), g z = gm m z :=
    fun m z hz ↦ (hgml m z hz).limUnder_eq
  refine ⟨g, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hex z hz
    have : DifferentiableOn ℂ g (ball 0 (R m)) := (hgm m).congr (hg m)
    exact (this.differentiableAt (isOpen_ball.mem_nhds hm)).differentiableWithinAt
  · obtain ⟨m, hm⟩ := hex z hz
    rw [hg m z hm]
    exact hgml m z hm

/-- **The limit unit of §2.3.**  Under (a) and the conclusions of `exists_unit_of_torus` for every
`n` (`|h e_n| ≤ B`, with `B = 2^M`, and `log |e_n(0)| ≥ -A`, from (c)), the units `e_n` converge
pointwise along any ultrafilter `𝒰 ≤ atTop` to a holomorphic unit `g` on `D²` with `|h g| ≤ B`.
(Also the interface for §3, module M11: pointwise convergence lets further bounds pass to `g`.) -/
theorem exists_limit_unit (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ n, r₁ n < 1)
    (hr₂ : ∀ n, r₂ n < 1) (hr₁1 : Tendsto r₁ atTop (𝓝 1))
    (hr₂1 : Tendsto r₂ atTop (𝓝 1)) (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0) {B A : ℝ}
    {e : ℕ → ℂ × ℂ → ℂ} (he : ∀ n, DifferentiableOn ℂ (e n) (polydisc (r₁ n) (r₂ n)))
    (he0 : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), e n z ≠ 0)
    (hbd : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), ‖h z * e n z‖ ≤ B)
    (hA : ∀ n, -A ≤ Real.log ‖e n 0‖) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖h z * g z‖ ≤ B) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  -- B1: lower bounds of |h| on the tori
  have hc : ∀ m, ∃ c > 0, ∀ z ∈ torus (r₁ m) (r₂ m), c ≤ ‖h z‖ := fun m ↦
    exists_pos_le_norm (isCompact_torus _ _)
      (hh.continuousOn.mono (torus_subset_ball (hr₁ m) (hr₂ m))) (ha m)
  choose c hc0 hc using hc
  -- B2: indices
  have hN : ∀ m, ∃ N, ∀ n, N ≤ n → r₁ m < r₁ n ∧ r₂ m < r₂ n := fun m ↦
    eventually_atTop.1 ((hr₁1.eventually_const_lt (hr₁ m)).and
      (hr₂1.eventually_const_lt (hr₂ m)))
  choose N hN using hN
  set R : ℕ → ℝ := fun m ↦ min (r₁ m) (r₂ m)
  have hsubR : ∀ m n, N m ≤ n → ball (0 : ℂ × ℂ) (R m) ⊆ polydisc (r₁ n) (r₂ n) := by
    intro m n hn z hz
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff] at hz
    exact mem_polydisc.2 ⟨hz.1.1.trans (hN m n hn).1, hz.2.2.trans (hN m n hn).2⟩
  -- B3: upper bound
  have hup : ∀ m n, N m ≤ n → ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ m → ‖z.2‖ ≤ r₂ m →
      ‖e n z‖ ≤ B / c m := by
    intro m n hn z hz₁ hz₂
    exact norm_le_div_of_forall_mem_torus (isOpen_polydisc _ _) (he n)
      (fun w hw₁ hw₂ ↦ mem_polydisc.2 ⟨hw₁.trans_lt (hN m n hn).1,
        hw₂.trans_lt (hN m n hn).2⟩) (hc0 m) (hc m)
      (fun w hw ↦ hbd n w (mem_polydisc.2 ⟨hw.1.trans_lt (hN m n hn).1,
        hw.2.trans_lt (hN m n hn).2⟩)) hz₁ hz₂
  have hupR : ∀ m n, N m ≤ n → ∀ z ∈ ball (0 : ℂ × ℂ) (R m), ‖e n z‖ ≤ B / c m := by
    intro m n hn z hz
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff] at hz
    exact hup m n hn z hz.1.1.le hz.2.2.le
  have hR1 : Tendsto R atTop (𝓝 1) := by simpa using hr₁1.min hr₂1
  obtain ⟨g, hg, hgl⟩ := exists_tendsto_of_eventually_bounded 𝒰 h𝒰 hR1 (N := N)
    (fun m n hn ↦ (he n).mono (hsubR m n hn)) hupR
  have hex : ∀ z ∈ ball (0 : ℂ × ℂ) 1, ∃ m, z ∈ ball (0 : ℂ × ℂ) (R m) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨m, hm⟩ := (hR1.eventually_const_lt hz).exists
    exact ⟨m, mem_ball_zero_iff.2 hm⟩
  refine ⟨g, hg, fun z hz ↦ ?_, fun z hz ↦ ?_, hgl⟩
  · obtain ⟨m, hm⟩ := hex z hz
    have hlow : ∀ᶠ n in (𝒰 : Filter ℕ), Real.exp (Real.log (B / c m) -
        ((R m + ‖z‖) / (R m - ‖z‖)) ^ 2 * (Real.log (B / c m) + A)) ≤ ‖e n z‖ := by
      refine h𝒰 ?_
      filter_upwards [eventually_ge_atTop (N m)] with n hn
      exact exp_le_norm_of_harnack ((he n).mono (hsubR m n hn))
        (fun w hw ↦ he0 n w (hsubR m n hn hw)) (hupR m n hn) (hA n) hm
    have := ge_of_tendsto (hgl z hz).norm hlow
    exact norm_pos_iff.1 ((Real.exp_pos _).trans_le this)
  · obtain ⟨m, hm⟩ := hex z hz
    refine le_of_tendsto ((hgl z hz).const_mul (h z)).norm (h𝒰 ?_)
    filter_upwards [eventually_ge_atTop (N m)] with n hn
    exact hbd n z (hsubR m n hn hm)

end Theorem1Prime

/-- **Theorem 1′** (p. 334, divisor form).  (a) `h` has no zeros on the tori `T_{r₁ n} × T_{r₂ n}`;
(b) the slice counts on these tori are bounded by `M`; (c) the means of `log |h|` over these tori
are bounded above.  Then there is a negative solution `u = log |f|` of `i∂∂̄u = θ_h`: `|f| ≤ 1` and
`f` defines the divisor of `h`. -/
theorem theorem1'_of_pos {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨A, hA⟩ := hc
  choose e he he0 hbd hlog using fun n ↦
    Theorem1Prime.exists_unit_of_torus hh (hr₁ n) (hr₂ n) (ha n) (hM n)
  obtain ⟨g, hg, hg0, hgb, -⟩ :=
    Theorem1Prime.exists_limit_unit (Ultrafilter.of atTop) (Ultrafilter.of_le _) hh
      (fun n ↦ (hr₁ n).2) (fun n ↦ (hr₂ n).2) hr₁1
      hr₂1 ha he he0 hbd (A := A) (fun n ↦ by rw [hlog n]; linarith [hA n])
  refine ⟨fun z ↦ ((2 : ℂ) ^ M)⁻¹ * g z * h z, (differentiableOn_const _).mul hg |>.mul hh,
    fun z hz ↦ ?_, ⟨fun z ↦ ((2 : ℂ) ^ M)⁻¹ * g z, (differentiableOn_const _).mul hg,
      fun z hz ↦ mul_ne_zero (by simp) (hg0 z hz), fun z _ ↦ rfl⟩⟩
  have := hgb z hz
  change ‖((2 : ℂ) ^ M)⁻¹ * g z * h z‖ ≤ 1
  rw [mul_assoc, norm_mul, norm_inv, norm_pow, Complex.norm_two, mul_comm (g z)]
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact this

/-- **Theorem 1′**, with `r^i_n ∈ [0, 1)` as in the paper (finitely many `r^i_n` vanish). -/
theorem theorem1' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ico (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ico (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hr₁1.eventually_const_lt zero_lt_one).and
    (hr₂1.eventually_const_lt zero_lt_one))
  obtain ⟨M, hM⟩ := hb
  obtain ⟨A, hA⟩ := hc
  exact theorem1'_of_pos hh (r₁ := fun n ↦ r₁ (n + N)) (r₂ := fun n ↦ r₂ (n + N))
    (fun n ↦ ⟨(hN _ (Nat.le_add_left _ _)).1, (hr₁ _).2⟩)
    (fun n ↦ ⟨(hN _ (Nat.le_add_left _ _)).2, (hr₂ _).2⟩)
    (hr₁1.comp (tendsto_add_atTop_nat N)) (hr₂1.comp (tendsto_add_atTop_nat N))
    (fun n ↦ ha _) ⟨M, fun n ↦ hM _⟩ ⟨A, fun n ↦ hA _⟩

end COC
