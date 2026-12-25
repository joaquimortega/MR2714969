/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.NonstrictDensity

/-!
# M11 auxiliary lemmas: reduction of `1 ≤ p < ∞` sampling to `p = ∞` sampling

Helper lemmas for `BD.theorem1_necessity` (p. 264): sampling sets are uniqueness sets, a
sampling set for a bounded-Laplacian weight has at least three points, division of an entire
function vanishing at three points by `(z - a)(z - b)(z - c)`, and membership of the quotient in
`𝓕^p_ψ` (this is where three points are needed: `3p > 2`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Dividing out a simple zero: if `g` is entire and `g a = 0` then `g z = (z - a) * h z`
with `h` entire, and `h` vanishes wherever `g` does away from `a`. -/
theorem exists_div_sub {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a : ℂ} (ha : g a = 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, g z = (z - a) * h z) ∧
      ∀ w, w ≠ a → g w = 0 → h w = 0 := by
  refine ⟨dslope g a, ?_, fun z ↦ ?_, fun w hw hgw ↦ ?_⟩
  · rw [← differentiableOn_univ]
    exact (differentiableOn_dslope (Filter.univ_mem)).2 hg.differentiableOn
  · have := sub_smul_dslope g a z
    simpa [ha, smul_eq_mul] using this.symm
  · have := sub_smul_dslope g a w
    rw [smul_eq_mul, hgw, ha, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw)

/-- Dividing an entire function vanishing at three distinct points by `(z - a)(z - b)(z - c)`. -/
theorem exists_div_three {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b c : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : f a = 0) (hb : f b = 0) (hc : f c = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) * (z - b) * (z - c) * g z := by
  obtain ⟨h1, hd1, he1, hz1⟩ := exists_div_sub hf ha
  have hb1 : h1 b = 0 := hz1 b hab.symm hb
  have hc1 : h1 c = 0 := hz1 c hac.symm hc
  obtain ⟨h2, hd2, he2, hz2⟩ := exists_div_sub hd1 hb1
  have hc2 : h2 c = 0 := hz2 c hbc.symm hc1
  obtain ⟨h3, hd3, he3, _⟩ := exists_div_sub hd2 hc2
  refine ⟨h3, hd3, fun z ↦ ?_⟩
  rw [he1 z, he2 z, he3 z]
  ring

/-- Functions with decay `(1 + |z|²)^(-3/2)` lie in `L^p(ℂ)` for `1 ≤ p < ∞` (as `3p > 2`). -/
theorem memLp_of_decay {G : ℂ → ℂ} (hG : AEStronglyMeasurable G volume) {K : ℝ}
    (hK : ∀ z, ‖G z‖ ≤ K * ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) : MemLp G p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp' hp
    simpa using this
  have hmeasW : AEStronglyMeasurable (fun z : ℂ ↦ ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) volume :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  have hint : Integrable (fun z : ℂ ↦
      ‖((1 : ℝ) + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)‖ ^ p.toReal) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
      (r := 3 * p.toReal) (by rw [Complex.finrank_real_complex]; push_cast; linarith)
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    have hpos : 0 ≤ (1 : ℝ) + ‖z‖ ^ 2 := by positivity
    beta_reduce
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul hpos]
    congr 1
    ring
  have hW := (integrable_norm_rpow_iff hmeasW hp0 hp').1 hint
  refine (hW.const_mul K).mono hG (Eventually.of_forall fun z ↦ ?_)
  have hnn : 0 ≤ ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) := by positivity
  refine (hK z).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (le_abs_self K) hnn

/-- Elementary bound `(1 + x²)^(3/2) ≤ (2x)³` for `x ≥ 1`. -/
theorem one_add_sq_rpow_le {x : ℝ} (hx : 1 ≤ x) :
    ((1 : ℝ) + x ^ 2) ^ ((3 : ℝ) / 2) ≤ 8 * x ^ 3 := by
  have h1 : (1 : ℝ) + x ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
  calc ((1 : ℝ) + x ^ 2) ^ ((3 : ℝ) / 2) ≤ ((2 * x) ^ 2) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = (2 * x) ^ 3 := by
        rw [← Real.rpow_natCast (2 * x) 2, ← Real.rpow_mul (by positivity)]
        have h : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h, Real.rpow_natCast]
    _ = 8 * x ^ 3 := by ring

/-- If `f ∈ 𝓕^∞_ψ` equals `(z - a)(z - b)(z - c) g`, then `|g| e^{-ψ}` has decay
`(1 + |z|²)^(-3/2)`. -/
theorem exists_decay_bound {ψ : ℂ → ℝ} (hψ : Continuous ψ) {f g : ℂ → ℂ} {a b c : ℂ}
    (hf : MemFock ψ ∞ f) (hg : Continuous g)
    (hfg : ∀ z, f z = (z - a) * (z - b) * (z - c) * g z) :
    ∃ K : ℝ, ∀ z : ℂ,
      ‖g z * (Real.exp (-ψ z) : ℂ)‖ ≤ K * ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
  set N : ℝ := (fockNorm ψ ∞ f).toReal
  have hfN : ∀ z, ‖f z‖ * Real.exp (-ψ z) ≤ N := fun z ↦ by
    have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) ≤ fockNorm ψ ∞ f := by
      simp only [fockNorm, ↓reduceIte]
      exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z))) z
    exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 h1
  set R : ℝ := 1 + ‖a‖ + ‖b‖ + ‖c‖
  have hR1 : 1 ≤ R := by
    have := norm_nonneg a
    have := norm_nonneg b
    have := norm_nonneg c
    linarith
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
    (f := fun z ↦ g z * (Real.exp (-ψ z) : ℂ)) (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp; linarith))
  set T : ℝ := ((1 : ℝ) + (2 * R) ^ 2) ^ ((3 : ℝ) / 2)
  have hQpos : ∀ z : ℂ, 0 < ((1 : ℝ) + ‖z‖ ^ 2) ^ ((3 : ℝ) / 2) := fun z ↦ by positivity
  have hW : ∀ z : ℂ, ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) =
      (((1 : ℝ) + ‖z‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ := fun z ↦ by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  refine ⟨max (64 * N) (B * T), fun z ↦ ?_⟩
  rw [hW z]
  set Q := ((1 : ℝ) + ‖z‖ ^ 2) ^ ((3 : ℝ) / 2)
  have key : ‖g z * (Real.exp (-ψ z) : ℂ)‖ * Q ≤ max (64 * N) (B * T) := by
    by_cases hz : ‖z‖ ≤ 2 * R
    · have h1 := hB z (by simpa using hz)
      have hQT : Q ≤ T := Real.rpow_le_rpow (by positivity)
        (by gcongr) (by norm_num)
      exact (mul_le_mul h1 hQT (hQpos z).le hB0).trans (le_max_right _ _)
    · replace hz := not_le.1 hz
      have hz1 : 1 ≤ ‖z‖ := by linarith
      have hQ8 : Q ≤ 8 * ‖z‖ ^ 3 := one_add_sq_rpow_le hz1
      have hlow : ∀ w : ℂ, ‖w‖ ≤ R → ‖z‖ / 2 ≤ ‖z - w‖ := fun w hw ↦ by
        have := norm_sub_norm_le z w
        linarith
      have hA := hlow a (by linarith [norm_nonneg b, norm_nonneg c])
      have hBb := hlow b (by linarith [norm_nonneg a, norm_nonneg c])
      have hC := hlow c (by linarith [norm_nonneg a, norm_nonneg b])
      have hprod : ‖z‖ ^ 3 ≤ 8 * (‖z - a‖ * ‖z - b‖ * ‖z - c‖) := by
        have : (‖z‖ / 2) * (‖z‖ / 2) * (‖z‖ / 2) ≤ ‖z - a‖ * ‖z - b‖ * ‖z - c‖ := by
          gcongr
        nlinarith
      have hnorm : ‖g z * (Real.exp (-ψ z) : ℂ)‖ = ‖g z‖ * Real.exp (-ψ z) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hH0 : 0 ≤ ‖g z * (Real.exp (-ψ z) : ℂ)‖ := norm_nonneg _
      have hfz : ‖f z‖ = ‖z - a‖ * ‖z - b‖ * ‖z - c‖ * ‖g z‖ := by
        rw [hfg z]; simp
      calc ‖g z * (Real.exp (-ψ z) : ℂ)‖ * Q
          ≤ ‖g z * (Real.exp (-ψ z) : ℂ)‖ * (8 * ‖z‖ ^ 3) := by gcongr
        _ ≤ ‖g z * (Real.exp (-ψ z) : ℂ)‖ * (64 * (‖z - a‖ * ‖z - b‖ * ‖z - c‖)) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hH0
        _ = 64 * (‖f z‖ * Real.exp (-ψ z)) := by rw [hnorm, hfz]; ring
        _ ≤ 64 * N := by gcongr; exact hfN z
        _ ≤ _ := le_max_left _ _
  rw [← div_eq_mul_inv, le_div_iff₀ (hQpos z)]
  exact key

/-- Dividing `f ∈ 𝓕^∞_ψ` by `(z - a)(z - b)(z - c)` gives an element of `𝓕^p_ψ`, `1 ≤ p < ∞`. -/
theorem memFock_of_div_three {ψ : ℂ → ℝ} (hψ : Continuous ψ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {f g : ℂ → ℂ} {a b c : ℂ} (hf : MemFock ψ ∞ f) (hg : Differentiable ℂ g)
    (hfg : ∀ z, f z = (z - a) * (z - b) * (z - c) * g z) : MemFock ψ p g := by
  refine ⟨hg, ?_⟩
  obtain ⟨K, hK⟩ := exists_decay_bound hψ hf hg.continuous hfg
  have hmem := memLp_of_decay (G := fun z ↦ g z * (Real.exp (-ψ z) : ℂ))
    ((hg.continuous.mul (by fun_prop)).aestronglyMeasurable) hK hp hp'
  simpa [fockNorm, hp'] using hmem.eLpNorm_lt_top

/-- A set with at most two points has lower density `0` for a weight with `Δφ ≥ m > 0`. -/
theorem lowerDensity_eq_zero_of_encard_le {ψ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hψ : IsBoundedLapWeight ψ ν m M) {Λ : Set ℂ} (h : Λ.encard ≤ 2) :
    lowerDensity ν Λ = 0 := by
  refine le_antisymm ?_ bot_le
  have hm : ENNReal.ofReal m ≠ 0 := by simp [hψ.hm]
  have hπ : (NNReal.pi : ℝ≥0∞) ≠ 0 := by
    intro h
    have h0 : NNReal.pi = 0 := by exact_mod_cast h
    have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h0
    simp at this
  have hx : Tendsto (fun r : ℝ ↦ ENNReal.ofReal m * (ENNReal.ofReal r ^ 2 * NNReal.pi)) atTop
      (𝓝 ∞) := by
    have h0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop
    have h1 := ENNReal.Tendsto.mul h0 (Or.inl (by simp)) h0 (Or.inl (by simp))
    have h2 := ENNReal.Tendsto.mul h1 (Or.inl (by simp)) tendsto_const_nhds (Or.inl hπ)
    have h3 := ENNReal.Tendsto.mul tendsto_const_nhds (Or.inl hm) h2
      (Or.inl (by rw [ENNReal.top_mul' ]; simp [hπ]))
    simpa [pow_two, ENNReal.top_mul hπ, ENNReal.mul_top hm] using h3
  have hlim : Tendsto (fun r : ℝ ↦ 2 / (ENNReal.ofReal m * (ENNReal.ofReal r ^ 2 *
      NNReal.pi))) atTop (𝓝 0) := by
    have h1 := tendsto_inv_iff.2 hx
    have h2 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2 : ℝ≥0∞))) (Or.inr (by simp)) h1
      (Or.inr (by simp))
    simpa [div_eq_mul_inv] using h2
  calc lowerDensity ν Λ
      ≤ liminf (fun r : ℝ ↦ densityQuot ν Λ r 0) atTop :=
        liminf_le_liminf (Eventually.of_forall fun r ↦ iInf_le _ 0)
    _ ≤ liminf (fun r : ℝ ↦ 2 / (ENNReal.ofReal m * (ENNReal.ofReal r ^ 2 *
        NNReal.pi))) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun r ↦ ?_)
        have hc : ((Λ ∩ ball 0 r).encard : ℝ≥0∞) ≤ 2 := by
          have := (encard_le_encard (inter_subset_left (s := Λ) (t := ball 0 r))).trans h
          exact_mod_cast this
        have hv : ENNReal.ofReal m * (ENNReal.ofReal r ^ 2 * NNReal.pi) ≤ ν (ball 0 r) := by
          have := hψ.measure_ge (ball 0 r) measurableSet_ball
          simpa [Complex.volume_ball] using this
        exact ENNReal.div_le_div hc hv
    _ = 0 := hlim.liminf_eq

/-- A uniformly separated sampling set `Λ` for `𝓕^p_ψ` (`1 ≤ p < ∞`) from which single points
can be removed (hypothesis `hdiff`, supplied by `isSampling_diff_singleton`) is a uniqueness set
for `𝓕^∞_ψ`: remove three points, divide, and use that `3p > 2`. -/
theorem isUniquenessSet_top_of_isSampling {ψ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hψ : IsBoundedLapWeight ψ ν m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Λ : Set ℂ}
    (hsep : IsSeparated Λ) (hS : IsSampling ψ p Λ)
    (hdiff : ∀ Γ : Set ℂ, IsSampling ψ p Γ → ∀ γ₀ : ℂ, IsSampling ψ p (Γ \ {γ₀})) :
    IsUniquenessSet ψ ∞ Λ := by
  have hlow := corollary2 hψ hp hsep hS
  have h3 : 2 < Λ.encard := by
    by_contra hle
    have h0 := lowerDensity_eq_zero_of_encard_le hψ (not_lt.1 hle)
    rw [h0] at hlow
    have : criticalDensity ≠ 0 := by
      simp only [criticalDensity, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    exact this (le_antisymm hlow bot_le)
  have h3' : (3 : ℕ∞) ≤ Λ.encard := by
    have := Order.add_one_le_of_lt h3
    rwa [show (2 : ℕ∞) + 1 = 3 by norm_num] at this
  obtain ⟨T, hTΛ, hT⟩ := exists_subset_encard_eq (s := Λ) (k := 3) h3'
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.1 hT
  have ha : a ∈ Λ := hTΛ (by simp)
  have hb : b ∈ Λ := hTΛ (by simp)
  have hc : c ∈ Λ := hTΛ (by simp)
  have hS3 := hdiff _ (hdiff _ (hdiff _ hS a) b) c
  have hU := isUniquenessSet_of_isSampling hp hp' hS3
  intro f hf hvan
  obtain ⟨g, hg, hfg⟩ := exists_div_three hf.1 hab hac hbc (hvan a ha) (hvan b hb) (hvan c hc)
  have hgm := memFock_of_div_three hψ.subharmonic.continuous hp hp' hf hg hfg
  have hg0 : g = 0 := by
    refine hU g hgm fun γ hγ ↦ ?_
    simp only [Set.mem_sdiff, mem_singleton_iff] at hγ
    obtain ⟨⟨⟨hγΛ, hγa⟩, hγb⟩, hγc⟩ := hγ
    have h0 := hvan γ hγΛ
    rw [hfg γ] at h0
    have : (γ - a) * (γ - b) * (γ - c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hγa) (sub_ne_zero.2 hγb)) (sub_ne_zero.2 hγc)
    exact (mul_eq_zero.1 h0).resolve_left this
  funext z
  rw [hfg z, hg0]
  simp

end BD
