/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.OneVar
public import CharpentierOrtegaCerda.Examples.LocalL2
public import CharpentierOrtegaCerda.Examples.Blaschke
public import CharpentierOrtegaCerda.Examples.Bergman
public import CharpentierOrtegaCerda.Examples.Amar
public import CharpentierOrtegaCerda.Examples.Lens

/-!
# M12 — Examples of the introduction

Finite-area example (pp. 328–329) and Amar's example (Remark 2 after Theorem 3, pp. 330–331);
blueprint `M12_Examples.md`.

* The **Blaschke condition** for bounded holomorphic functions in the disc (`summable_blaschke`,
  with multiplicities; `summable_one_sub_norm_of_injective`, for distinct zeros), from Mathlib's
  Jensen formula.
* **Finite-area example**: no bounded holomorphic function on `D²` has zero set exactly
  `⋃ᵢ {z₁ + z₂ = 2aᵢ}` when `Σ (1 - |aᵢ|) = ∞` (`finiteArea_example`); restrict to the diagonal.
  Optional: two-sided bounds `√3 ε^{3/2} ≤ |D ∩ D(2a, 1)| ≤ 8 ε^{3/2}`, `ε = 1 - |a|`, for the
  planar lens whose area is half the area of `{z₁ + z₂ = 2a} ∩ D²`.
* **Amar's example**: the Bergman estimate, the bound `|k| ≤ 16 ‖f‖_{L²(D)}` for
  `k(z) = f((z₁ + z₂²)/2) (z₂² - z₁)²`, the zero set and divisor relations of `k` and
  `g(z) = f((z₁ + z₂²)/2)`, and the non-existence of a bounded `h` with `Z(h) = Z(g)` (set level
  and divisor level).  The existence of `f ∈ L²(D) ∩ H(D)` with non-Blaschke zeros is a
  hypothesis, not formalized.
* The infinite-area example (p. 329, [Ga, Thm 6.6]) is not formalized.

The `L²(D)` norm is that of Lebesgue measure on `ℂ`: `‖f‖²_{L²(D)} = ∫⁻_{D} |f|²`; statements
take an upper bound `L ≥ 0` of `‖f‖_{L²(D)}` (no junk values).
-/

@[expose] public section

open Metric Set Filter Topology MeasureTheory

namespace COC

/-! ### The Blaschke condition in the disc -/

/-- **Blaschke condition** (with multiplicities).  The zeros `a` of a bounded holomorphic function
`g` on the unit disc, counted with multiplicity, satisfy `Σ (1 - |a|) < ∞`.  (No hypothesis
`g ≢ 0` is needed: if `g ≡ 0` every `analyticOrderNatAt g a` is `0`.) -/
theorem summable_blaschke {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : ℝ}
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) :
    Summable (fun a : ball (0 : ℂ) 1 ↦ (analyticOrderNatAt g a : ℝ) * (1 - ‖(a : ℂ)‖)) :=
  summable_order_mul (hg.analyticOnNhd isOpen_ball) (fun w hw ↦ (hC w hw).trans (le_max_left _ _))
    (le_max_right _ _)

/-- **Blaschke condition** for distinct zeros: if `g` is bounded, holomorphic and not identically
zero on the unit disc and vanishes at the distinct points `x i` of the disc, then
`Σ (1 - |x i|) < ∞`. -/
theorem summable_one_sub_norm_of_injective {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {C : ℝ} (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hne : ∃ w ∈ ball (0 : ℂ) 1, g w ≠ 0)
    {x : ℕ → ℂ} (hx : Function.Injective x) (hxD : ∀ i, x i ∈ ball (0 : ℂ) 1)
    (hx0 : ∀ i, g (x i) = 0) :
    Summable (fun i ↦ 1 - ‖x i‖) := by
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.analyticOnNhd isOpen_ball
  obtain ⟨w, hw, hgw⟩ := hne
  have hfin : ∀ a ∈ ball (0 : ℂ) 1, analyticOrderAt g a ≠ ⊤ := fun a ha ↦
    hga.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected hw ha
      ((hga w hw).analyticOrderAt_eq_zero.2 hgw ▸ ENat.zero_ne_top)
  have hord : ∀ i, 1 ≤ analyticOrderNatAt g (x i) := fun i ↦ by
    have h0 : analyticOrderAt g (x i) ≠ 0 := fun h ↦
      ((hga _ (hxD i)).analyticOrderAt_eq_zero.1 h) (hx0 i)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin _ (hxD i))
    rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd hn.symm (by simpa using h0)
    · exact h
  have hsum := (summable_blaschke hg hC).comp_injective
    (i := fun i : ℕ ↦ (⟨x i, hxD i⟩ : ball (0 : ℂ) 1))
    (fun i j h ↦ hx (congrArg Subtype.val h))
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hsum
  · exact sub_nonneg.2 (mem_ball_zero_iff.1 (hxD i)).le
  · have h1 : 0 ≤ 1 - ‖x i‖ := sub_nonneg.2 (mem_ball_zero_iff.1 (hxD i)).le
    have := hord i
    simp only [Function.comp_apply]
    exact le_mul_of_one_le_left h1 (by exact_mod_cast this)

/-! ### The finite-area example (pp. 328–329) -/

/-- Core of the finite-area example: a bounded holomorphic function on `D²` vanishing at the points
`(aᵢ, aᵢ)` of the lines `z₁ + z₂ = 2aᵢ`, with `aᵢ` distinct and `Σ (1 - |aᵢ|) = ∞`, vanishes on the
whole diagonal. -/
theorem finiteArea_core {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) {f : ℂ × ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn f (ball 0 1)) (hE : ∀ i, f (a i, a i) = 0) :
    ∀ w ∈ ball (0 : ℂ) 1, f (w, w) = 0 := by
  obtain ⟨hfd, C, hC⟩ := hf
  have hmap : MapsTo (fun w : ℂ ↦ (w, w)) (ball 0 1) (ball (0 : ℂ × ℂ) 1) := fun w hw ↦ by
    simpa [mem_ball_zero_iff, Prod.norm_def] using hw
  have hG : DifferentiableOn ℂ (fun w : ℂ ↦ f (w, w)) (ball 0 1) :=
    hfd.comp (differentiable_id.prodMk differentiable_id).differentiableOn hmap
  by_contra hcon
  push Not at hcon
  exact hdiv (summable_one_sub_norm_of_injective hG (C := C) (fun w hw ↦ hC _ (hmap hw)) hcon
    hinj (fun i ↦ mem_ball_zero_iff.2 (ha i)) hE)

/-- **The finite-area example** (pp. 328–329).  If the `aᵢ ∈ D` are distinct and
`Σ (1 - |aᵢ|) = ∞`, no bounded holomorphic function on `D²` has zero set exactly
`E = ⋃ᵢ {z₁ + z₂ = 2aᵢ} ∩ D²`. -/
theorem finiteArea_example {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} =
        ⋃ i, {z ∈ ball (0 : ℂ × ℂ) 1 | z.1 + z.2 = 2 * a i} := by
  rintro ⟨f, hf, hZ⟩
  have hmem : ∀ i, ((a i, a i) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 1 := fun i ↦ by
    simpa [mem_ball_zero_iff, Prod.norm_def] using ha i
  have hE : ∀ i, f (a i, a i) = 0 := fun i ↦ by
    have : ((a i, a i) : ℂ × ℂ) ∈ {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} := by
      rw [hZ]
      exact mem_iUnion.2 ⟨i, hmem i, by simp [two_mul]⟩
    exact this.2
  have hcore := finiteArea_core ha hinj hdiv hf hE
  have hrange : ∀ w ∈ ball (0 : ℂ) 1, w ∈ range a := fun w hw ↦ by
    have hwm : ((w, w) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 1 := by
      simpa [mem_ball_zero_iff, Prod.norm_def] using hw
    have : ((w, w) : ℂ × ℂ) ∈ {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} := ⟨hwm, hcore w hw⟩
    rw [hZ] at this
    obtain ⟨i, -, hi⟩ := mem_iUnion.1 this
    exact ⟨i, by
      have : w + w = 2 * a i := hi
      have h2 : (2 : ℂ) * w = 2 * a i := by rw [← this]; ring
      exact (mul_left_cancel₀ two_ne_zero h2).symm⟩
  obtain ⟨w, hw1, hw2⟩ := ((Set.countable_range a).dense_compl ℝ).inter_open_nonempty (ball 0 1)
    isOpen_ball ⟨0, mem_ball_self one_pos⟩
  exact hw2 (hrange w hw1)

/-- The finite-area example needs `Z(f) = E` (or `f(z, z) ≢ 0`), not just "`f` vanishes on `E`":
for `f ∈ L²(D) ∩ H(D)`, `F(z) = f((z₁ + z₂)/2) (z₁ - z₂)²` satisfies `|F| ≤ 16 ‖f‖_{L²(D)}` on `D²`
and vanishes on `{z₁ + z₂ = 2a}` for every zero `a` of `f` (Amar's mechanism; if the zeros of `f`
are not Blaschke, `F ≢ 0` is a bounded function vanishing on such an `E`, and `F(z, z) ≡ 0`). -/
theorem finiteArea_vanishing {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2)) :
    (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2‖ ≤ 16 * L) ∧
      ∀ a : ℂ, f a = 0 → ∀ z : ℂ × ℂ, z.1 + z.2 = 2 * a →
        f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2 = 0 := by
  have hz : ∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := fun z hz ↦ by
    simpa [mem_ball_zero_iff, Prod.norm_def] using hz
  refine ⟨fun z hzb ↦ ?_, fun a ha z hz ↦ ?_⟩
  · exact norm_mul_sq_sub_le hf hL0 hL (hz z hzb).1 (hz z hzb).2
  · have : (z.1 + z.2) / 2 = a := by rw [hz]; ring
    rw [this, ha, zero_mul]

/-- (Optional.)  Upper bound for the planar lens `D ∩ D(2a, 1)`, `|a| < 1`.  The piece
`{z₁ + z₂ = 2a} ∩ D²` of a complex line is the image of `{v : |a + v| < 1, |a - v| < 1}`, a
translate of this lens by `-a`, under `v ↦ (a + v, a - v)`, which multiplies areas by `2`. -/
theorem volume_ball_inter_ball_le {a : ℂ} (ha : ‖a‖ < 1) :
    volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) ≤ 8 * (1 - ‖a‖) ^ (3 / 2 : ℝ) := by
  exact volume_real_lens_le ha

/-- (Optional.)  Lower bound for the planar lens `D ∩ D(2a, 1)`, `|a| < 1`. -/
theorem le_volume_ball_inter_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Real.sqrt 3 * (1 - ‖a‖) ^ (3 / 2 : ℝ) ≤ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) := by
  exact le_volume_real_lens ha

/-- (Optional.)  "`E` has finite area": if `Σ (1 - |aᵢ|)^{3/2} < ∞`, the areas of the lenses are
summable. -/
theorem summable_volume_ball_inter_ball {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hsum : Summable (fun i ↦ (1 - ‖a i‖) ^ (3 / 2 : ℝ))) :
    Summable (fun i ↦ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a i) 1)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ measureReal_nonneg) (fun i ↦ ?_)
    (hsum.mul_left 8)
  exact volume_ball_inter_ball_le (ha i)

/-! ### Amar's example (Remark 2 after Theorem 3, pp. 330–331) -/

/-- **Bergman's estimate** ([Ru2, Thm 7.2.5]; p. 330): for `f` holomorphic on `D` with
`‖f‖_{L²(D)} ≤ L`, `|f(z)| ≤ 4 L (1 - |z|²)⁻¹`.  (From
`π (1 - |z|)² |f(z)|² ≤ ∫_{D(z, 1-|z|)} |f|²`; the sharp constant is `π^{-1/2}`.) -/
theorem bergman_estimate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 4 * L / (1 - ‖z‖ ^ 2) := by
  exact bergman_bound hf hL0 hL hz

/-- Amar's example: `|k(z)| ≤ 16 ‖f‖_{L²(D)}` on `D²` for `k(z) = f((z₁ + z₂²)/2) (z₂² - z₁)²`
(p. 330; `|z₂² - z₁|² ≤ 4 (1 - |(z₁ + z₂²)/2|²)` by the parallelogram law). -/
theorem amar_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    ‖f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2‖ ≤ 16 * L := by
  have h1 : ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := by simpa [mem_ball_zero_iff, Prod.norm_def] using hz
  have h2 : ‖z.2 ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1.2 two_ne_zero
  have := norm_mul_sq_sub_le hf hL0 hL h2 h1.1
  rwa [add_comm (z.2 ^ 2) z.1] at this

/-- Amar's example: for `f ∈ L²(D) ∩ H(D)`, `k` is a bounded holomorphic function on `D²`. -/
theorem amar_isBoundedHolomorphicOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hL2 : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≠ ⊤) :
    IsBoundedHolomorphicOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (ball 0 1) := by
  have hmaps : MapsTo (fun z : ℂ × ℂ ↦ (z.1 + z.2 ^ 2) / 2) (ball 0 1) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      have h1 : ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := by simpa [mem_ball_zero_iff, Prod.norm_def] using hz
      have h2 : ‖z.2 ^ 2‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1.2 two_ne_zero
      have := norm_midpoint_lt_one h1.1 h2
      exact mem_ball_zero_iff.2 this
  have hd : DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (ball 0 1) := by
    refine DifferentiableOn.mul (hf.comp (by fun_prop) hmaps) (by fun_prop)
  refine ⟨hd, Real.sqrt (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2)).toReal * 16,
    fun z hz ↦ ?_⟩
  set I := ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2)
  have hL : I ≤ ENNReal.ofReal (Real.sqrt I.toReal ^ 2) := by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hL2]
  have := amar_norm_le hf (Real.sqrt_nonneg _) hL hz
  linarith

/-- Amar's example: `Z(k) = V ∪ {z₂² = z₁}` as sets, `V = Z(g)`. -/
theorem amar_zeroSet (f : ℂ → ℂ) :
    {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2 = 0} =
      {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0} ∪
        {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 = z.1} := by
  ext z
  simp only [mem_ofPred_eq, mem_union, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, sub_eq_zero]
  tauto

/-- Amar's example: `V ⊂ Z(k)` with multiplicities (`div g ≤ div k`). -/
theorem amar_divisorLE (f : ℂ → ℂ) :
    DivisorLEOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2))
      (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1) := by
  exact ⟨fun z ↦ (z.2 ^ 2 - z.1) ^ 2, by fun_prop, fun z _ ↦ mul_comm _ _⟩

/-- Amar's example: `div k = div g` outside `{z₂² = z₁}`. -/
theorem amar_sameDivisorOn (f : ℂ → ℂ) :
    SameDivisorOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} := by
  refine ⟨fun z ↦ (z.2 ^ 2 - z.1) ^ 2, by fun_prop, fun z hz ↦ ?_, fun z _ ↦ mul_comm _ _⟩
  exact pow_ne_zero 2 (sub_ne_zero.2 hz.2)

/-- Amar's example: `Δ_r = {r < |z₁| = |z₂| < 1}` (`r ≥ 0`) does not meet `{z₂² = z₁}`, so
`div g` and `div k` agree on a neighbourhood of `Δ_r` (the hypothesis of Theorem 3). -/
theorem amar_Delta_subset {r : ℝ} (hr : 0 ≤ r) :
    {z ∈ ball (0 : ℂ × ℂ) 1 | r < ‖z.1‖ ∧ ‖z.1‖ = ‖z.2‖} ⊆
      {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} := by
  rintro z ⟨hz, hr1, hr2⟩
  refine ⟨hz, fun h ↦ ?_⟩
  have h2 : ‖z.2‖ < 1 := (by simpa [mem_ball_zero_iff, Prod.norm_def] using hz : _ ∧ _).2
  have h3 : ‖z.2‖ ^ 2 = ‖z.1‖ := by rw [← norm_pow, h]
  nlinarith [norm_nonneg z.2]

/-- Amar's example, **set level** (p. 330): if `f ≢ 0` vanishes at distinct points `aᵢ ∈ D` with
`Σ (1 - |aᵢ|) = ∞`, no bounded holomorphic `h` on `D²` has `Z(h) = Z(g)`, `g = f((z₁ + z₂²)/2)`.
(`H(ξ) = h(ξ², ξ)` is bounded on `D` and vanishes at `±√aᵢ`.) -/
theorem amar_not_zeroSet {f : ℂ → ℂ} (hf0 : ∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) {a : ℕ → ℂ}
    (hinj : Function.Injective a) (haD : ∀ i, a i ∈ ball (0 : ℂ) 1) (ha0 : ∀ i, f (a i) = 0)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} =
        {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0} := by
  rintro ⟨h, hh, hZ⟩
  obtain ⟨hHd, C, hHC⟩ := restrict_curve hh
  have hiff : ∀ ξ ∈ ball (0 : ℂ) 1, h (ξ ^ 2, ξ) = 0 ↔ f (ξ ^ 2) = 0 := fun ξ hξ ↦ by
    have := Set.ext_iff.1 hZ (ξ ^ 2, ξ)
    simp only [mem_ofPred_eq, mapsTo_sq_id hξ, true_and] at this
    rw [this, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨w₀, hw₀, hfw₀⟩ := hf0
  have hxD : ∀ i, csq (a i) ∈ ball (0 : ℂ) 1 := fun i ↦
    mem_ball_zero_iff.2 (norm_csq_lt_one (mem_ball_zero_iff.1 (haD i)))
  have hsum := summable_one_sub_norm_of_injective hHd hHC
    ⟨csq w₀, mem_ball_zero_iff.2 (norm_csq_lt_one (mem_ball_zero_iff.1 hw₀)), by
      intro h0
      rw [hiff _ (mem_ball_zero_iff.2 (norm_csq_lt_one (mem_ball_zero_iff.1 hw₀))),
        csq_sq] at h0
      exact hfw₀ h0⟩
    (fun i j hij ↦ hinj (calc a i = csq (a i) ^ 2 := (csq_sq _).symm
      _ = csq (a j) ^ 2 := by rw [hij]
      _ = a j := csq_sq _))
    hxD (fun i ↦ (hiff _ (hxD i)).2 (by rw [csq_sq]; exact ha0 i))
  refine hdiv (Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hsum.mul_left 2))
  · exact sub_nonneg.2 (mem_ball_zero_iff.1 (haD i)).le
  · exact one_sub_norm_le_two_mul_csq _ (mem_ball_zero_iff.1 (haD i))

/-- Amar's example, **divisor level**: if the zeros of `f ∈ H(D)`, counted with multiplicity, do
not satisfy the Blaschke condition, the divisor of `g = f((z₁ + z₂²)/2)` is not the divisor of a
bounded holomorphic function on `D²`. -/
theorem amar_not_divisor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hB : ¬ Summable (fun a : ball (0 : ℂ) 1 ↦
      (analyticOrderNatAt f a : ℝ) * (1 - ‖(a : ℂ)‖))) :
    ¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
      SameDivisorOn h (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) (ball 0 1) := by
  rintro ⟨h, hh, u, hud, hu0, hhu⟩
  obtain ⟨hHd, C, hHC⟩ := restrict_curve hh
  have hUd : DifferentiableOn ℂ (fun ξ : ℂ ↦ u (ξ ^ 2, ξ)) (ball 0 1) :=
    hud.comp (by fun_prop) mapsTo_sq_id
  have hHf : ∀ ξ ∈ ball (0 : ℂ) 1, h (ξ ^ 2, ξ) = u (ξ ^ 2, ξ) * f (ξ ^ 2) := fun ξ hξ ↦ by
    have := hhu (ξ ^ 2, ξ) (mapsTo_sq_id hξ)
    dsimp only at this
    rw [show (ξ ^ 2 + ξ ^ 2) / 2 = ξ ^ 2 by ring] at this
    exact this
  have hfa := hf.analyticOnNhd isOpen_ball
  have hUa := hUd.analyticOnNhd isOpen_ball
  have hHa := hHd.analyticOnNhd isOpen_ball
  have hcsq : ∀ a ∈ ball (0 : ℂ) 1, csq a ∈ ball (0 : ℂ) 1 := fun a ha ↦
    mem_ball_zero_iff.2 (norm_csq_lt_one (mem_ball_zero_iff.1 ha))
  by_cases hz : ∀ ζ ∈ ball (0 : ℂ) 1, h (ζ ^ 2, ζ) = 0
  · refine hB ?_
    have hf0 : ∀ a ∈ ball (0 : ℂ) 1, f a = 0 := fun a ha ↦ by
      have h1 := hz _ (hcsq a ha)
      rw [hHf _ (hcsq a ha)] at h1
      have := (mul_eq_zero.1 h1).resolve_left (hu0 _ (mapsTo_sq_id (hcsq a ha)))
      rwa [csq_sq] at this
    have : ∀ a : ball (0 : ℂ) 1, (analyticOrderNatAt f a : ℝ) * (1 - ‖(a : ℂ)‖) = 0 := fun a ↦ by
      have : analyticOrderAt f a = ⊤ := analyticOrderAt_eq_top.2
        (by filter_upwards [isOpen_ball.mem_nhds a.2] with w hw using hf0 w hw)
      simp [analyticOrderNatAt, this]
    simp only [this]
    exact summable_zero
  · push Not at hz
    obtain ⟨ζ₀, hζ₀, hne⟩ := hz
    have hfin : ∀ ζ ∈ ball (0 : ℂ) 1, analyticOrderAt (fun ξ : ℂ ↦ h (ξ ^ 2, ξ)) ζ ≠ ⊤ :=
      fun ζ hζ ↦ hHa.analyticOrderAt_ne_top_of_isPreconnected
        (convex_ball (0 : ℂ) 1).isPreconnected hζ₀ hζ
        ((hHa ζ₀ hζ₀).analyticOrderAt_eq_zero.2 hne ▸ ENat.zero_ne_top)
    let ι : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 := fun a ↦ ⟨csq a, hcsq a a.2⟩
    have hι : Function.Injective ι := fun a b hab ↦
      Subtype.ext (csq_injective (congrArg Subtype.val hab))
    have hsum := ((summable_blaschke hHd hHC).comp_injective hι).mul_left 2
    refine hB (Summable.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_) hsum)
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (mem_ball_zero_iff.1 a.2).le)
    · have hle := analyticOrderAt_le_of_eq_mul hfa hUa (fun ξ hξ ↦ hu0 _ (mapsTo_sq_id hξ))
        hHf (hcsq a a.2)
      rw [csq_sq] at hle
      have hn : analyticOrderNatAt f a ≤ analyticOrderNatAt (fun ξ : ℂ ↦ h (ξ ^ 2, ξ)) (csq a) :=
        ENat.toNat_le_toNat hle (hfin _ (hcsq a a.2))
      have h1 := one_sub_norm_le_two_mul_csq a (mem_ball_zero_iff.1 a.2)
      have h2 : 0 ≤ 1 - ‖(a : ℂ)‖ := sub_nonneg.2 (mem_ball_zero_iff.1 a.2).le
      simp only [Function.comp_apply, ι]
      calc (analyticOrderNatAt f a : ℝ) * (1 - ‖(a : ℂ)‖)
          ≤ (analyticOrderNatAt (fun ξ : ℂ ↦ h (ξ ^ 2, ξ)) (csq a) : ℝ) *
              (2 * (1 - ‖csq a‖)) :=
            mul_le_mul (by exact_mod_cast hn) h1 h2 (Nat.cast_nonneg _)
        _ = _ := by ring

end COC
