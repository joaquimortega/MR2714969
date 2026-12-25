/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Theorem51

/-!
# Theorem 5.2: random zeros (M16, §§5.1–5.2, pp. 588–589)

See `blueprint/M16_Theorem52.md`.

* `BrOC.theorem5_2`: if the radii `r_n` satisfy (7) and the arguments `θ_n` are independent and
  uniform on `[0, 2π]`, then almost surely `r_n e^{iθ_n}` is the zero sequence of some `f ∈ 𝒜_p(𝔻)`.
* `BrOC.radialCondition_iff_exists_memA`, `BrOC.radialCondition_iff_exists_memB` (end of §5.1,
  p. 588): (7) is the exact condition on the radii of a zero sequence of `𝒜_p` (or `ℬ_p`).

Route (blueprint §0): the counts `n_{kj}(w)` are sums over the finite set of indices `n` with
`r_n` in the `k`-th annulus of independent indicators of probability exactly `2^{−k}`; a
moment-generating-function bound gives `E n_{kj}^p ≤ C_p (1 + (2^{−k} N_k)^p)`, so
`E Σ_k 2^{−2k} Σ_j n_{kj}^p ≤ C_p (2 + Σ_k 2^{−(p+1)k} N_k^p) < ∞`, and Theorem 5.1 (`theorem5_1_A`,
M15) applies almost surely.  The M15 facts used by the proofs (`theorem5_1_A`, `theorem5_1_W`,
`MemA.memB`, `MemB.memW`, `IsZeroSeqOf.finite_norm_le`) are listed in the blueprint ("Depends on").

## Implementation notes

* `dyadicCount_polarSeq_eq_sum` (new helper): `n_{kj}` as a sum of indicators over `F`; used for
  the a.e.-measurability in `aemeasurable_dyadicCount` and `lintegral_dyadicTerm_le`.
* `lintegral_rpow_sum_le`: only `m ≥ 0` and `m ≤ max 1 m` are used; `m ≤ #s` is not needed.
-/

open MeasureTheory Metric Set Filter Complex ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace RandomZeros

/-! ## The random sequence and the angular sets -/

/-- The sequence `n ↦ r_n e^{i φ_n}`. -/
def polarSeq (r φ : ℕ → ℝ) (n : ℕ) : ℂ :=
  (r n : ℂ) * exp (φ n * I)

/-- The angular part of the dyadic region `T_{kj}`: the reals `θ` whose representative modulo
`2π` in `(0, 2π]` lies in `((j − 1) 2^{1−k} π, j 2^{1−k} π]`. -/
def arcSet (k j : ℕ) : Set ℝ :=
  {θ | toIocMod Real.two_pi_pos 0 θ ∈
    Ioc (((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi) ((j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)}

/-- `toIocMod` is measurable (it is `b ↦ b + ⌊(a + p − b)/p⌋ p`). -/
theorem measurable_toIocMod {p : ℝ} (hp : 0 < p) (a : ℝ) : Measurable (toIocMod hp a) := by
  have h : toIocMod hp a = fun b ↦ b + (⌊(a + p - b) / p⌋ : ℝ) * p := by
    funext b
    rw [← self_sub_toIocDiv_zsmul, toIocDiv_eq_neg_floor, zsmul_eq_mul]
    push_cast; ring
  rw [h]
  fun_prop

theorem measurableSet_arcSet (k j : ℕ) : MeasurableSet (arcSet k j) := by
  exact measurableSet_Ioc.preimage (measurable_toIocMod _ 0)

/-- For `ρ > 0`, the argument in `(0, 2π]` of `ρ e^{iθ}` is `θ` reduced modulo `2π` into
`(0, 2π]`. -/
theorem arg02pi_ofReal_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    arg02pi ((ρ : ℂ) * exp (θ * I)) = toIocMod Real.two_pi_pos 0 θ := by
  unfold arg02pi
  rw [Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I, toIocMod_toIocMod]

/-- `ρ e^{iθ} ∈ T_{kj}` iff `ρ` is in the `k`-th annulus and `θ` in the `j`-th arc. -/
theorem ofReal_mul_exp_mem_dyadicRegion_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) (k j : ℕ) :
    (ρ : ℂ) * exp (θ * I) ∈ dyadicRegion k j ↔ (ρ : ℂ) ∈ dyadicAnnulus k ∧ θ ∈ arcSet k j := by
  have hn : ‖(ρ : ℂ) * exp (θ * I)‖ = ‖(ρ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rcases hρ.eq_or_lt with h0 | hpos
  · have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hz : ‖(ρ : ℂ)‖ = 0 := by rw [← h0]; simp
    simp only [dyadicRegion, dyadicAnnulus, mem_ofPred_eq, hn, hz]
    constructor
    · rintro ⟨h, -⟩; linarith
    · rintro ⟨h, -⟩; linarith
  · simp only [dyadicRegion, dyadicAnnulus, arcSet, mem_ofPred_eq, hn, arg02pi_ofReal_mul_exp hpos,
      mem_Ioc]
    tauto

/-- `|[0, 2π] ∩ arc_{kj}| = 2π · 2^{−k}` for `1 ≤ j ≤ 2^k` (the arc is `((j−1)h, jh]` up to the
point `0`, which is identified with `2π`). -/
theorem volume_Icc_inter_arcSet {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ 2 ^ k) :
    volume (Icc 0 (2 * Real.pi) ∩ arcSet k j) = ENNReal.ofReal (2 * Real.pi * (2 : ℝ)⁻¹ ^ k) := by
  set q : ℝ := (2 : ℝ)⁻¹ ^ k with hq
  have hqpos : 0 < q := by positivity
  have hqk : q * 2 ^ k = 1 := by
    rw [hq, ← mul_pow]; norm_num
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk' : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast hjk
  have hpi := Real.pi_pos
  have ha : 0 ≤ ((j : ℝ) - 1) * (2 * q) * Real.pi := by
    have : 0 ≤ (j : ℝ) - 1 := by linarith
    positivity
  have hb : (j : ℝ) * (2 * q) * Real.pi ≤ 2 * Real.pi := by
    have : (j : ℝ) * q ≤ 1 := by nlinarith
    nlinarith
  have hI : Ioc (((j : ℝ) - 1) * (2 * q) * Real.pi) ((j : ℝ) * (2 * q) * Real.pi) ⊆
      Icc 0 (2 * Real.pi) ∩ arcSet k j := by
    intro θ hθ
    have h0 : 0 < θ := lt_of_le_of_lt ha hθ.1
    have h2 : θ ≤ 2 * Real.pi := hθ.2.trans hb
    refine ⟨⟨h0.le, h2⟩, ?_⟩
    have : toIocMod Real.two_pi_pos 0 θ = θ :=
      toIocMod_eq_self _ |>.2 ⟨by simpa using h0, by simpa using h2⟩
    simp only [arcSet, mem_ofPred_eq, this]
    exact hθ
  have hII : Icc 0 (2 * Real.pi) ∩ arcSet k j ⊆
      Ioc (((j : ℝ) - 1) * (2 * q) * Real.pi) ((j : ℝ) * (2 * q) * Real.pi) ∪ {0} := by
    rintro θ ⟨⟨h0, h2⟩, hθ⟩
    rcases h0.eq_or_lt with rfl | h0'
    · exact Or.inr rfl
    · left
      have : toIocMod Real.two_pi_pos 0 θ = θ :=
        toIocMod_eq_self _ |>.2 ⟨by simpa using h0', by simpa using h2⟩
      simp only [arcSet, mem_ofPred_eq, this] at hθ
      exact hθ
  have hvol : volume (Ioc (((j : ℝ) - 1) * (2 * q) * Real.pi)
      ((j : ℝ) * (2 * q) * Real.pi)) = ENNReal.ofReal (2 * Real.pi * q) := by
    rw [Real.volume_Ioc]; congr 1; ring
  apply le_antisymm
  · calc _ ≤ volume (Ioc (((j : ℝ) - 1) * (2 * q) * Real.pi) ((j : ℝ) * (2 * q) * Real.pi) ∪
          {0}) := measure_mono hII
      _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        simp [hvol]
  · rw [← hvol]; exact measure_mono hI

/-- **`P(θ ∈ arc_{kj}) = 2^{−k}` exactly** for `θ` uniform on `[0, 2π]`, `1 ≤ j ≤ 2^k`. -/
theorem measure_preimage_arcSet {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {θ : Ω' → ℝ}
    (hθ : MeasureTheory.pdf.IsUniform θ (Icc 0 (2 * Real.pi)) P) {k j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ 2 ^ k) : P (θ ⁻¹' arcSet k j) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [hθ.measure_preimage (measurableSet_arcSet k j), volume_Icc_inter_arcSet hj1 hjk,
    Real.volume_Icc, sub_zero]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simpa using hpos
  rw [ENNReal.ofReal_mul hpos.le, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel h1 ENNReal.ofReal_ne_top, one_mul, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-! ## The moment bound -/

/-- `y^p ≤ (1 + ⌈p⌉!) e^y` for `y ≥ 0`, `p ≥ 0`. -/
theorem rpow_le_mul_exp {p : ℝ} (hp : 0 ≤ p) {y : ℝ} (hy : 0 ≤ y) :
    y ^ p ≤ (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp y := by
  have hf : (0 : ℝ) < (⌈p⌉₊).factorial := by exact_mod_cast Nat.factorial_pos _
  have he := Real.exp_pos y
  rcases le_total y 1 with h | h
  · have h1 : y ^ p ≤ 1 := Real.rpow_le_one hy h hp
    have h2 : 1 ≤ Real.exp y := Real.one_le_exp hy
    nlinarith
  · have h1 : y ^ p ≤ y ^ ((⌈p⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil p)
    rw [Real.rpow_natCast] at h1
    have h2 := Real.pow_div_factorial_le_exp y hy ⌈p⌉₊
    rw [div_le_iff₀ hf] at h2
    nlinarith

/-- The moment generating function of a `{0, 1}`-valued random variable `X`:
`E e^{tX} = 1 + E X (e^t − 1) ≤ exp(E X (e^t − 1))`. -/
theorem mgf_le_of_zero_or_one {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω' → ℝ} (hX : AEMeasurable X P)
    (h01 : ∀ w, X w = 0 ∨ X w = 1) (t : ℝ) :
    mgf X P t ≤ Real.exp ((∫ w, X w ∂P) * (Real.exp t - 1)) := by
  have hpt : ∀ w, Real.exp (t * X w) = 1 + X w * (Real.exp t - 1) := by
    intro w
    rcases h01 w with h | h <;> simp [h]
  have hint : Integrable X P := by
    refine Integrable.of_mem_Icc 0 1 hX (ae_of_all _ fun w ↦ ?_)
    rcases h01 w with h | h <;> simp [h]
  have : mgf X P t = 1 + (∫ w, X w ∂P) * (Real.exp t - 1) := by
    unfold mgf
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.mul_const _), integral_const,
      integral_mul_const]
    simp
  rw [this, add_comm]
  exact Real.add_one_le_exp _

/-- The moment generating function of a sum of independent `{0, 1}`-valued random variables:
`E e^{t Σ X_i} = Π E e^{t X_i} ≤ exp(m (e^t − 1))`, `m = Σ E X_i`. -/
theorem mgf_sum_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {ι : Type*}
    {X : ι → Ω' → ℝ} (hind : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (h01 : ∀ i w, X i w = 0 ∨ X i w = 1) (s : Finset ι) (t : ℝ) :
    mgf (fun w ↦ ∑ i ∈ s, X i w) P t ≤
      Real.exp ((∑ i ∈ s, ∫ w, X i w ∂P) * (Real.exp t - 1)) := by
  have := hind.isProbabilityMeasure
  have h1 : (fun w ↦ ∑ i ∈ s, X i w) = ∑ i ∈ s, X i := by
    funext w; simp [Finset.sum_apply]
  rw [h1, hind.mgf_sum₀ hmeas s, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) fun i _ ↦ ?_
  exact mgf_le_of_zero_or_one (hmeas i) (h01 i) t

/-- **Moment bound for sums of independent indicators** (replaces "`E(n^p) ≲ Σ_{l=1}^p m^l`" of
p. 588, which is meaningless for non-integer `p`, NOTEBOOK N16-1): if `X_i` are independent
`{0, 1}`-valued random variables and `m = Σ_{i ∈ s} E X_i`, then for `p ≥ 0`
`E (Σ_{i ∈ s} X_i)^p ≤ (1 + ⌈p⌉!) e² (1 + m^p)`. -/
theorem lintegral_rpow_sum_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {ι : Type*} {X : ι → Ω' → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (h01 : ∀ i w, X i w = 0 ∨ X i w = 1) (s : Finset ι) :
    ∫⁻ w, ENNReal.ofReal ((∑ i ∈ s, X i w) ^ p) ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2 *
        (1 + (∑ i ∈ s, ∫ w, X i w ∂P) ^ p)) := by
  have := hind.isProbabilityMeasure
  obtain ⟨S, hS⟩ : ∃ S : Ω' → ℝ, ∀ w, S w = ∑ i ∈ s, X i w := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ i ∈ s, ∫ w, X i w ∂P := ⟨_, rfl⟩
  simp only [← hS, ← hm]
  have hX0 : ∀ i w, 0 ≤ X i w := fun i w ↦ by rcases h01 i w with h | h <;> simp [h]
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun i _ ↦ integral_nonneg (hX0 i)
  have hS0 : ∀ w, 0 ≤ S w := fun w ↦ hS w ▸ Finset.sum_nonneg fun i _ ↦ hX0 i w
  have hSle : ∀ w, S w ≤ s.card := fun w ↦ by
    rw [hS]
    calc ∑ i ∈ s, X i w ≤ ∑ _ ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by rcases h01 i w with h | h <;> simp [h]
      _ = s.card := by simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max 1 m := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ le_max_left _ _
  have hMpos : 0 < M := by linarith
  have hmM : m ≤ M := hM ▸ le_max_right _ _
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = M⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ inv_pos.2 hMpos
  have hl1 : l ≤ 1 := hl ▸ inv_le_one_of_one_le₀ hM1
  have hSm : AEMeasurable S P := by
    have : S = fun w ↦ ∑ i ∈ s, X i w := funext hS
    rw [this]
    exact Finset.aemeasurable_fun_sum s fun i _ ↦ hmeas i
  have hpt : ∀ w, S w ^ p ≤ M ^ p * ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp (l * S w)) := by
    intro w
    have h1 := rpow_le_mul_exp hp (mul_nonneg hl0.le (hS0 w))
    have h2 : S w ^ p = M ^ p * (l * S w) ^ p := by
      rw [Real.mul_rpow hl0.le (hS0 w), ← mul_assoc, ← Real.mul_rpow hMpos.le hl0.le, hl,
        mul_inv_cancel₀ hMpos.ne', Real.one_rpow, one_mul]
    rw [h2]
    have := Real.rpow_nonneg hMpos.le p
    gcongr
  have hmgf : ∫ w, Real.exp (l * S w) ∂P ≤ Real.exp 2 := by
    have h := mgf_sum_le hind hmeas h01 s l
    rw [← hm] at h
    have h' : ∫ w, Real.exp (l * S w) ∂P ≤ Real.exp (m * (Real.exp l - 1)) := by
      refine le_trans (le_of_eq ?_) h
      unfold mgf
      simp only [hS]
    refine h'.trans (Real.exp_le_exp.2 ?_)
    have hb := Real.exp_bound (x := l) (by rw [abs_of_pos hl0]; exact hl1) (n := 1) one_pos
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, abs_of_pos hl0, pow_one, Nat.succ_eq_add_one,
      mul_one] at hb
    have h2 : Real.exp l - 1 ≤ 2 * l := by
      have := (abs_le.1 hb).2
      norm_num at this
      linarith
    have h3 : m * l ≤ 1 := by
      rw [hl, ← div_eq_mul_inv, div_le_one hMpos]; exact hmM
    nlinarith
  have hMp : M ^ p ≤ 1 + m ^ p := by
    have := Real.rpow_nonneg hm0 p
    rcases le_total m 1 with h | h
    · rw [hM, max_eq_left h, Real.one_rpow]; linarith
    · rw [hM, max_eq_right h]; linarith
  have hint : Integrable (fun w ↦ Real.exp (l * S w)) P := by
    refine Integrable.of_bound (C := Real.exp s.card) ?_ ?_
    · exact (Real.measurable_exp.comp_aemeasurable (hSm.const_mul l)).aestronglyMeasurable
    · refine ae_of_all _ fun w ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      nlinarith [hSle w, hS0 w]
  calc ∫⁻ w, ENNReal.ofReal (S w ^ p) ∂P
      ≤ ∫⁻ w, ENNReal.ofReal (M ^ p * (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp (l * S w)) ∂P :=
        lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (by have := hpt w; linarith)
    _ = ENNReal.ofReal (∫ w, M ^ p * (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp (l * S w) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_of_all _ fun w ↦ by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        calc M ^ p * (1 + ((⌈p⌉₊).factorial : ℝ)) * ∫ w, Real.exp (l * S w) ∂P
            ≤ M ^ p * (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2 := by gcongr
          _ ≤ (1 + m ^ p) * (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2 := by gcongr
          _ = _ := by ring

/-! ## The dyadic counts of the random sequence -/

/-- The indices whose radius lies in a fixed dyadic annulus form a finite set. -/
theorem finite_setOf_mem_dyadicAnnulus {r : ℕ → ℝ} (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (k : ℕ) : {n | (r n : ℂ) ∈ dyadicAnnulus k}.Finite := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  refine (hfin (1 - (2 : ℝ)⁻¹ ^ (k + 1)) (by linarith)).subset ?_
  intro n hn
  have h := hn.2
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- `N_k` of the radii is the cardinality of the index set of the `k`-th annulus. -/
theorem annulusCount_eq_card {r : ℕ → ℝ} {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    annulusCount (fun n ↦ (r n : ℂ)) k = (F.card : ℝ≥0∞) := by
  have h : {n | (r n : ℂ) ∈ dyadicAnnulus k} = ↑F := by
    ext n; rw [mem_ofPred_eq, Finset.mem_coe, hF]
  unfold annulusCount
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  simp

open Classical in
/-- `n_{kj}` of `r_n e^{iφ_n}` counts the indices of the `k`-th annulus whose angle lies in the
`j`-th arc. -/
theorem dyadicCount_polarSeq_eq_card {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) (φ : ℕ → ℝ) (j : ℕ) :
    dyadicCount (polarSeq r φ) k j = ((F.filter fun n ↦ φ n ∈ arcSet k j).card : ℝ≥0∞) := by
  have h : {n | polarSeq r φ n ∈ dyadicRegion k j} =
      ↑(F.filter fun n ↦ φ n ∈ arcSet k j) := by
    ext n
    simp only [mem_ofPred_eq, Finset.coe_filter, hF]
    exact ofReal_mul_exp_mem_dyadicRegion_iff (hr0 n) (φ n) k j
  unfold dyadicCount
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  simp

open Classical in
/-- `n_{kj}` of `r_n e^{iφ_n}` as a sum of indicators over the `k`-th annulus. -/
theorem dyadicCount_polarSeq_eq_sum {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) (φ : ℕ → ℝ) (j : ℕ) :
    dyadicCount (polarSeq r φ) k j =
      ∑ n ∈ F, (arcSet k j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (φ n) := by
  rw [dyadicCount_polarSeq_eq_card hr0 hF, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Set.indicator_apply]

/-- `w ↦ n_{kj}(w)` is a.e.-measurable. -/
theorem aemeasurable_dyadicCount {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) {θ : ℕ → Ω' → ℝ}
    (hθ : ∀ n, AEMeasurable (θ n) P) (k j : ℕ) :
    AEMeasurable (fun w ↦ dyadicCount (polarSeq r fun n ↦ θ n w) k j) P := by
  have hF : ∀ n, n ∈ (finite_setOf_mem_dyadicAnnulus hfin k).toFinset ↔
      (r n : ℂ) ∈ dyadicAnnulus k := fun n ↦ Set.Finite.mem_toFinset _
  simp_rw [dyadicCount_polarSeq_eq_sum hr0 hF]
  exact Finset.aemeasurable_fun_sum _ fun n _ ↦
    ((measurable_const.indicator (measurableSet_arcSet k j)).comp_aemeasurable (hθ n))

/-- **`E n_{kj}^p ≤ C_p (1 + (2^{−k} N_k)^p)`** (`n_{kj}` has law `B(N_k, 2^{−k})`, p. 588). -/
theorem lintegral_dyadicCount_rpow_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ 2 ^ k) {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    ∫⁻ w, dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        (1 + ((2 : ℝ≥0∞)⁻¹ ^ k * F.card) ^ p) := by
  classical
  have hg : Measurable ((arcSet k j).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_arcSet k j)
  have hind' : iIndepFun (fun n w ↦ (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w)) P :=
    hind.comp (fun _ ↦ (arcSet k j).indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ hg)
  have hmeas : ∀ n, AEMeasurable (fun w ↦ (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w)) P :=
    fun n ↦ hg.comp_aemeasurable (hunif n).aemeasurable
  have h01 : ∀ n w, (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w) = 0 ∨
      (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w) = 1 := by
    intro n w; by_cases h : θ n w ∈ arcSet k j <;> simp [h]
  have hmean : ∀ n, ∫ w, (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w) ∂P = (2 : ℝ)⁻¹ ^ k := by
    intro n
    rw [← integral_map (hunif n).aemeasurable hg.aestronglyMeasurable,
      show ((arcSet k j).indicator fun _ ↦ (1 : ℝ)) = (arcSet k j).indicator 1 from rfl,
      integral_indicator_one (measurableSet_arcSet k j), Measure.real,
      Measure.map_apply_of_aemeasurable (hunif n).aemeasurable (measurableSet_arcSet k j),
      measure_preimage_arcSet (hunif n) hj1 hjk, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp
  have key := lintegral_rpow_sum_le hp hind' hmeas h01 F
  have hsum : ∀ w, dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p = ENNReal.ofReal
      ((∑ n ∈ F, (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w)) ^ p) := by
    intro w
    have h0 : 0 ≤ ∑ n ∈ F, (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) (θ n w) :=
      Finset.sum_nonneg fun n _ ↦ by by_cases h : θ n w ∈ arcSet k j <;> simp [h]
    rw [← ENNReal.ofReal_rpow_of_nonneg h0 hp, dyadicCount_polarSeq_eq_card hr0 hF]
    congr 1
    rw [← ENNReal.ofReal_natCast, Finset.natCast_card_filter]
    simp [Set.indicator_apply]
  simp_rw [hsum]
  simp_rw [hmean, Finset.sum_const, nsmul_eq_mul] at key
  refine key.trans (le_of_eq ?_)
  have hm0 : (0 : ℝ) ≤ F.card * (2 : ℝ)⁻¹ ^ k := by positivity
  have hC : (0 : ℝ) ≤ (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2 := by positivity
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hm0 p),
    ENNReal.ofReal_one, ← ENNReal.ofReal_rpow_of_nonneg hm0 hp,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp [mul_comm]

/-- One generation: `E[2^{−2k} Σ_j n_{kj}^p] ≤ C_p (2^{−k} + 2^{−(p+1)k} N_k^p)`. -/
theorem lintegral_dyadicTerm_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) (k : ℕ)
    {F : Finset ℕ} (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    ∫⁻ w, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        ((2 : ℝ≥0∞)⁻¹ ^ k + ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * (F.card : ℝ≥0∞) ^ p) := by
  have hmeas : ∀ j, AEMeasurable (fun w ↦ dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p) P := by
    intro j
    have : AEMeasurable (fun w ↦ dyadicCount (polarSeq r fun n ↦ θ n w) k j) P := by
      simp_rw [dyadicCount_polarSeq_eq_sum hr0 hF]
      exact Finset.aemeasurable_fun_sum _ fun n _ ↦
        (measurable_const.indicator (measurableSet_arcSet k j)).comp_aemeasurable
          (hunif n).aemeasurable
    exact this.pow_const p
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun j _ ↦ hmeas j),
    lintegral_finsetSum' _ fun j _ ↦ hmeas j]
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = (2 : ℝ≥0∞)⁻¹ ^ k := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by
    rw [hq]; exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hqt : q ≠ ⊤ := by
    rw [hq]; exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
  have hq1 : q * 2 ^ k = 1 := by
    rw [hq, ← ENNReal.inv_pow]
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * 2 ^ k = q := by
    rw [two_mul, pow_add, mul_assoc, ← hq, hq1, mul_one]
  rw [← hq]
  calc (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫⁻ w, dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P
      ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ _j ∈ Finset.Icc 1 (2 ^ k),
        ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
          (1 + (q * (F.card : ℝ≥0∞)) ^ p) := by
        gcongr with j hj
        rw [Finset.mem_Icc] at hj
        have := lintegral_dyadicCount_rpow_le hp hr0 hind hunif hj.1 hj.2 hF
        rwa [← hq] at this
    _ = _ := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        push_cast
        rw [← mul_assoc, h2, ENNReal.mul_rpow_of_nonneg _ _ hp,
          ENNReal.rpow_add _ _ hq0 hqt, ENNReal.rpow_one]
        ring

/-- **`E X < ∞`** for `X(w) = Σ_k 2^{−2k} Σ_j n_{kj}(w)^p` (proof of Theorem 5.2, p. 588). -/
theorem lintegral_dyadicSum_lt_top {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∫⁻ w, ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P < ∞ := by
  have hF : ∀ k n, n ∈ (finite_setOf_mem_dyadicAnnulus hfin k).toFinset ↔
      (r n : ℂ) ∈ dyadicAnnulus k := fun k n ↦ Set.Finite.mem_toFinset _
  have hmeasY : ∀ k, AEMeasurable (fun w ↦ (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p) P :=
    fun k ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (aemeasurable_dyadicCount hr0 hfin (fun n ↦ (hunif n).aemeasurable) k j).pow_const p
      ).const_mul _
  have e : ∀ k, annulusCount (fun n ↦ (r n : ℂ)) k =
      ((finite_setOf_mem_dyadicAnnulus hfin k).toFinset.card : ℝ≥0∞) :=
    fun k ↦ annulusCount_eq_card (hF k)
  unfold RadialCondition at h7
  simp_rw [e] at h7
  rw [lintegral_tsum hmeasY]
  calc ∑' k : ℕ, ∫⁻ w, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P
      ≤ ∑' k : ℕ, ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        ((2 : ℝ≥0∞)⁻¹ ^ k + ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) *
          ((finite_setOf_mem_dyadicAnnulus hfin k).toFinset.card : ℝ≥0∞) ^ p) :=
        tsum_le_tsum fun k ↦ lintegral_dyadicTerm_le hp hr0 hind hunif k (hF k)
    _ = ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k + ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) *
          ((finite_setOf_mem_dyadicAnnulus hfin k).toFinset.card : ℝ≥0∞) ^ p) := by
        rw [← tsum_add, ENNReal.tsum_mul_left]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, h7⟩)
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.ofNat_lt_top

/-- Almost surely the random sequence satisfies the dyadic condition (6). -/
theorem ae_dyadicCondition {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, DyadicCondition p (polarSeq r fun n ↦ θ n w) := by
  have hmeasY : ∀ k, AEMeasurable (fun w ↦ (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p) P :=
    fun k ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (aemeasurable_dyadicCount hr0 hfin (fun n ↦ (hunif n).aemeasurable) k j).pow_const p
      ).const_mul _
  have := ae_lt_top' (AEMeasurable.tsum hmeasY)
    (lintegral_dyadicSum_lt_top hp hr0 hfin h7 hind hunif).ne
  exact this

/-- The random sequence lies in `𝔻`. -/
theorem polarSeq_mem_disc {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1) (φ : ℕ → ℝ)
    (n : ℕ) : polarSeq r φ n ∈ disc := by
  have h : ‖polarSeq r φ n‖ = r n := by
    unfold polarSeq
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hr0 n)]
  rw [disc, mem_ball_zero_iff, h]
  exact hr1 n

/-- The random sequence has no accumulation point in `𝔻` (hypothesis `hfin` of
`theorem5_1_A`). -/
theorem finite_norm_polarSeq_le {r : ℕ → ℝ} (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (φ : ℕ → ℝ) :
    ∀ s < 1, {n | ‖polarSeq r φ n‖ ≤ s}.Finite := by
  intro s hs
  refine (hfin s hs).subset fun n hn ↦ ?_
  have h : ‖polarSeq r φ n‖ = |r n| := by
    unfold polarSeq
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc r n ≤ |r n| := le_abs_self _
    _ = ‖polarSeq r φ n‖ := h.symm
    _ ≤ s := hn

end RandomZeros

open RandomZeros in
/-- **Theorem 5.2** (p. 588). Let `r_n ∈ [0, 1)` be radii with no accumulation point in `[0, 1)`
satisfying (7), and let `θ_n` be independent random variables, uniformly distributed on
`[0, 2π]`. Then almost surely `Z(w) = (r_n e^{iθ_n(w)})_n` is the zero sequence of a function of
`𝒜_p(𝔻)`.  (The paper's "increasing" is not needed.  No `[IsProbabilityMeasure P]` is assumed:
it follows from `hind`.) -/
theorem theorem5_2 {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) (h7 : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemA p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  filter_upwards [ae_dyadicCondition hp0 hr0 hfin h7 hind hunif] with w hw
  exact (theorem5_1_A hp (polarSeq r fun n ↦ θ n w) (polarSeq_mem_disc hr0 hr1 _)
    (finite_norm_polarSeq_le hfin _)).2 hw

/-! ## (7) is the exact condition on the radii (end of §5.1, p. 588) -/

namespace RandomZeros

/-- (7) only depends on the moduli of the points. -/
theorem radialCondition_congr_norm {ι : Type*} {p : ℝ} {a b : ι → ℂ}
    (h : ∀ i, ‖a i‖ = ‖b i‖) : RadialCondition p a ↔ RadialCondition p b := by
  have h' : ∀ k, {i | a i ∈ dyadicAnnulus k} = {i | b i ∈ dyadicAnnulus k} := by
    intro k; ext i; simp only [dyadicAnnulus, mem_ofPred_eq, h]
  have : annulusCount a = annulusCount b := by
    funext k; unfold annulusCount; rw [h' k]
  unfold RadialCondition
  rw [this]

/-- The uniform probability on `[0, 2π]`. -/
def uniformAngle : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc 0 (2 * Real.pi))

instance isProbabilityMeasure_uniformAngle : IsProbabilityMeasure uniformAngle := by
  unfold uniformAngle
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc, sub_zero, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

/-- The coordinates of `(ℕ → ℝ, ⊗ uniformAngle)` are independent. -/
theorem iIndepFun_eval_infinitePi :
    iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) (Measure.infinitePi fun _ : ℕ ↦ uniformAngle) := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformAngle) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)

/-- The coordinates of `(ℕ → ℝ, ⊗ uniformAngle)` are uniform on `[0, 2π]`. -/
theorem isUniform_eval_infinitePi (n : ℕ) :
    MeasureTheory.pdf.IsUniform (fun ω : ℕ → ℝ ↦ ω n) (Icc 0 (2 * Real.pi))
      (Measure.infinitePi fun _ : ℕ ↦ uniformAngle) := by
  exact ⟨(measurable_pi_apply n).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformAngle) n⟩

/-- Sufficiency of (7) for the radii, from `theorem5_2` on the product space. -/
theorem exists_memA_of_radialCondition {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by
  have hP : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ uniformAngle) := inferInstance
  have h := theorem5_2 (Measure.infinitePi fun _ : ℕ ↦ uniformAngle) hp r hr0 hr1 hfin h7
    (fun n ω ↦ ω n) iIndepFun_eval_infinitePi isUniform_eval_infinitePi
  have : (ae (Measure.infinitePi fun _ : ℕ ↦ uniformAngle)).NeBot := ae_neBot.2 hP.ne_zero
  obtain ⟨ω, f, hf⟩ := h.exists
  refine ⟨fun n ↦ (r n : ℂ) * Complex.exp (ω n * Complex.I), fun n ↦ ?_, f, hf⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hr0 n)]

end RandomZeros

/-- **(7) is the necessary and sufficient condition on the radii for `𝒜_p`** (p. 588): there are
points `a_n` with `|a_n| = r_n` forming the zero sequence of some `f ∈ 𝒜_p(𝔻)` iff the radii
satisfy (7). -/
theorem radialCondition_iff_exists_memA {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by
  refine ⟨RandomZeros.exists_memA_of_radialCondition hp r hr0 hr1 hfin, ?_⟩
  rintro ⟨a, ha, f, hfA, hf⟩
  have hW := (hfA.memB).memW hp
  have h := (theorem5_1_W hp a hf.2.2.1 hf.finite_norm_le).1 ⟨f, hW, hf⟩
  exact (RandomZeros.radialCondition_congr_norm (b := fun n ↦ (r n : ℂ))
    (fun n ↦ by rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr0 n)])).1 h

/-- **(7) is the necessary and sufficient condition on the radii for `ℬ_p`** (p. 588). -/
theorem radialCondition_iff_exists_memB {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a, ha, f, hfA, hf⟩ := RandomZeros.exists_memA_of_radialCondition hp r hr0 hr1 hfin h
    exact ⟨a, ha, f, hfA.memB, hf⟩
  · rintro ⟨a, ha, f, hfB, hf⟩
    have hW := hfB.memW hp
    have h := (theorem5_1_W hp a hf.2.2.1 hf.finite_norm_le).1 ⟨f, hW, hf⟩
    exact (RandomZeros.radialCondition_congr_norm (b := fun n ↦ (r n : ℂ))
      (fun n ↦ by rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr0 n)])).1 h

end BrOC
