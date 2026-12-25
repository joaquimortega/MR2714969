/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Defs

/-!
# A bounded holomorphic function whose derivative is not integrable

The function of the example of chapter 2, §3 (the thesis quotes Rudin). It is the Rudin–Shapiro
series with the decreasing coefficients `a_k = 1 / (k + 1)`:
`P₀ = 0`, `B₀ = 1`, `P_{k+1} = P_k + a_k z^{2^k} B_k`, `B_{k+1} = z^{2^k} B_k - a_k P_k`,
and `g = lim P_k / 3`.

## Implementation notes, Part E

* NOTEBOOK: the thesis only quotes the existence of such a function. The construction used here is
  self-contained: `|P_k|² + |B_k|² ≤ 4` on the disc, the Taylor coefficient of `lim P_k` of order
  `2^{k+1} - 1` is `a_k`, and the Cauchy estimate for `g'` on circles gives `∫ |g'| = ∞` because
  `∑ a_k = ∞`.
-/

public section

open MeasureTheory Metric Set Filter Polynomial
open scoped ENNReal NNReal Topology Real

namespace Tesi.Growth

namespace RudinShapiro

/-- The coefficients `a_k = 1 / (k + 1)`. -/
private noncomputable def a (k : ℕ) : ℝ := 1 / (k + 1)

/-- The pairs `(P_k, B_k)`. -/
private noncomputable def rs : ℕ → ℂ[X] × ℂ[X]
  | 0 => (0, 1)
  | k + 1 => ((rs k).1 + C (a k : ℂ) * X ^ (2 ^ k) * (rs k).2,
      X ^ (2 ^ k) * (rs k).2 - C (a k : ℂ) * (rs k).1)

private noncomputable def term (k : ℕ) : ℂ[X] := C (a k : ℂ) * X ^ (2 ^ k) * (rs k).2

private lemma rs_fst_eq_sum (K : ℕ) : (rs K).1 = ∑ k ∈ Finset.range K, term k := by
  induction K with
  | zero => simp [rs]
  | succ K ih => rw [Finset.sum_range_succ, ← ih]; rfl

private lemma parallelogram (p b : ℂ) (c : ℝ) :
    ‖p + c * b‖ ^ 2 + ‖b - c * p‖ ^ 2 = (1 + c ^ 2) * (‖p‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

private lemma sq_add_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖(rs (k + 1)).1.eval z‖ ^ 2 + ‖(rs (k + 1)).2.eval z‖ ^ 2 ≤ 4 * (k + 1) / (k + 2) := by
  have step : ∀ n, ‖(rs (n + 1)).1.eval z‖ ^ 2 + ‖(rs (n + 1)).2.eval z‖ ^ 2 ≤
      (1 + a n ^ 2) * (‖(rs n).1.eval z‖ ^ 2 + ‖(rs n).2.eval z‖ ^ 2) := by
    intro n
    have h1 : (rs (n + 1)).1.eval z =
        (rs n).1.eval z + (a n : ℂ) * (z ^ (2 ^ n) * (rs n).2.eval z) := by
      simp [rs, mul_assoc]
    have h2 : (rs (n + 1)).2.eval z =
        z ^ (2 ^ n) * (rs n).2.eval z - (a n : ℂ) * (rs n).1.eval z := by simp [rs]
    rw [h1, h2, parallelogram]
    gcongr
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  induction k with
  | zero =>
    refine (step 0).trans ?_
    norm_num [rs, a]
  | succ k ih =>
    refine (step (k + 1)).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    have hm : (0 : ℝ) < k + 2 := by positivity
    have e : (1 : ℝ) + a (k + 1) ^ 2 = ((k + 2) ^ 2 + 1) / (k + 2) ^ 2 := by
      have : ((k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
      rw [a, this]; field_simp
    have e' : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    rw [e, e', div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (((k : ℝ) + 2) ^ 2 + 1) * ((k + 1) * (k + 3)) ≤ (k + 2) ^ 4 := by
      nlinarith [sq_nonneg ((k : ℝ) + 2)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm.le)]

private lemma norm_snd_le {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) : ‖(rs k).2.eval z‖ ≤ 2 := by
  cases k with
  | zero => simp [rs]
  | succ k =>
    have h := sq_add_sq_le hz k
    have h4 : (4 : ℝ) * (k + 1) / (k + 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg ‖(rs (k + 1)).1.eval z‖, norm_nonneg ((rs (k + 1)).2.eval z)]

private lemma norm_fst_le {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) : ‖(rs k).1.eval z‖ ≤ 2 := by
  cases k with
  | zero => simp [rs]
  | succ k =>
    have h := sq_add_sq_le hz k
    have h4 : (4 : ℝ) * (k + 1) / (k + 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg ‖(rs (k + 1)).2.eval z‖, norm_nonneg ((rs (k + 1)).1.eval z)]

private lemma norm_term_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ 1) (k : ℕ) :
    ‖(term k).eval z‖ ≤ 2 * r ^ k := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hz
  have ha : ‖(a k : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, a, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : ‖z‖ ^ (2 ^ k) ≤ r ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_of_le_one hr0 hr Nat.lt_two_pow_self.le)
  simp only [term, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
  calc ‖(a k : ℂ)‖ * ‖z‖ ^ 2 ^ k * ‖(rs k).2.eval z‖ ≤ 1 * r ^ k * 2 := by
        gcongr
        exact norm_snd_le (hz.trans hr) k
    _ = 2 * r ^ k := by ring

/-- The limit of the polynomials `P_k`. -/
private noncomputable def f (z : ℂ) : ℂ := ∑' k, (term k).eval z

private lemma tendsto_f :
    TendstoLocallyUniformlyOn (fun K z ↦ (rs K).1.eval z) f atTop (ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK hKc
  obtain ⟨r, hr, hKr⟩ : ∃ r ∈ Ico (0 : ℝ) 1, K ⊆ closedBall 0 r := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp, by simp [h]⟩
    obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨‖x‖, ⟨norm_nonneg _, by simpa using hK hx⟩, fun y hy ↦ by simpa using hmax hy⟩
  have := tendstoUniformlyOn_tsum_nat (f := fun k z ↦ (term k).eval z) (s := K)
    ((summable_geometric_of_lt_one hr.1 hr.2).mul_left 2)
    (fun k z hz ↦ norm_term_le (by simpa using hKr hz) hr.2.le k)
  refine this.congr (.of_forall fun n z _ ↦ ?_)
  simp [rs_fst_eq_sum, eval_finsetSum]

private lemma differentiableOn_f : DifferentiableOn ℂ f (ball 0 1) :=
  tendsto_f.differentiableOn (.of_forall fun _ ↦ (Polynomial.differentiable _).differentiableOn)
    isOpen_ball

private lemma norm_f_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ 2 :=
  le_of_tendsto (tendsto_f.tendsto_at hz).norm
    (.of_forall fun K ↦ norm_fst_le (mem_ball_zero_iff.1 hz).le K)

private lemma coeff_rs (k : ℕ) :
    (∀ n, 2 ^ k ≤ n → (rs k).1.coeff n = 0) ∧ (∀ n, 2 ^ k ≤ n → (rs k).2.coeff n = 0) ∧
      (rs k).2.coeff (2 ^ k - 1) = 1 := by
  induction k with
  | zero =>
    refine ⟨fun n _ ↦ by simp [rs], fun n hn ↦ ?_, by simp [rs]⟩
    have : n ≠ 0 := by simp at hn; lia
    simp [rs, coeff_one, this]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; lia
    have hpos : 0 < 2 ^ k := by positivity
    have key : ∀ n, (X ^ (2 ^ k) * (rs k).2).coeff n =
        if 2 ^ k ≤ n then (rs k).2.coeff (n - 2 ^ k) else 0 := fun n ↦ coeff_X_pow_mul' _ _ _
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
    · simp only [rs, coeff_add, mul_assoc, coeff_C_mul, key]
      rw [h1 n (by lia), ite_eq_left (by lia), h2 _ (by lia)]; simp
    · simp only [rs, coeff_sub, coeff_C_mul, key]
      rw [h1 n (by lia), ite_eq_left (by lia), h2 _ (by lia)]; simp
    · simp only [rs, coeff_sub, coeff_C_mul, key]
      rw [h1 _ (by lia), ite_eq_left (by lia),
        show 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 by lia, h3]; simp

private lemma coeff_fst {k K : ℕ} (h : k < K) : (rs K).1.coeff (2 ^ (k + 1) - 1) = a k := by
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; lia
  have hpos : 0 < 2 ^ k := by positivity
  induction K, Nat.succ_le_of_lt h using Nat.le_induction with
  | base =>
    obtain ⟨h1, -, h3⟩ := coeff_rs k
    simp only [rs, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rw [h1 _ (by lia), ite_eq_left (by lia), show 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 by lia, h3]
    simp
  | succ K hK ih =>
    have hlt : 2 ^ (k + 1) - 1 < 2 ^ K := by
      have : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right two_pos hK
      lia
    have := ih (by lia)
    simp only [rs, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rw [this, ite_eq_right (by lia)]; simp

private lemma iteratedDeriv_poly (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z ↦ p.eval z) 0 = n.factorial * p.coeff n := by
  have : iteratedDeriv n (fun z ↦ p.eval z) = fun z ↦ (derivative^[n] p).eval z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact Polynomial.deriv _
  rw [this]
  simp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

private lemma tendsto_iteratedDeriv (n : ℕ) :
    TendstoLocallyUniformlyOn (fun K ↦ iteratedDeriv n fun z ↦ (rs K).1.eval z)
      (iteratedDeriv n f) atTop (ball 0 1) := by
  induction n with
  | zero => simpa using tendsto_f
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    refine ih.deriv (.of_forall fun K ↦ ?_) isOpen_ball
    exact ((Polynomial.differentiable _).contDiff.differentiable_iteratedDeriv n
      (WithTop.coe_lt_top _)).differentiableOn

private lemma iteratedDeriv_f (k : ℕ) :
    iteratedDeriv (2 ^ (k + 1) - 1) f 0 = (2 ^ (k + 1) - 1).factorial * a k := by
  refine tendsto_nhds_unique ((tendsto_iteratedDeriv _).tendsto_at (mem_ball_self one_pos)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with K hK
  rw [iteratedDeriv_poly, coeff_fst hK]

/-- The Cauchy estimate for `f'` on the circle of radius `r`. -/
private lemma circle_bound {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    2 * π * ((2 ^ (k + 1) - 1 : ℕ) * a k) * r ^ (2 ^ (k + 1) - 2) ≤
      ∫ θ in (0)..(2 * π), ‖deriv f (circleMap 0 r θ)‖ := by
  set m := 2 ^ (k + 1) - 2
  have hN : 2 ^ (k + 1) - 1 = m + 1 := by
    have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by lia) 2
    lia
  have hd : DifferentiableOn ℂ (deriv f) (ball 0 1) := differentiableOn_f.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball (by exact_mod_cast hr1)
  have h1 := (hd.mono hsub).hasFPowerSeriesOnBall hr0
  have h2 := h1.factorial_smul (1 : ℂ) m
  have h3 := norm_cauchyPowerSeries_le (deriv f) 0 r m
  have h4 : ‖(m.factorial : ℂ) * cauchyPowerSeries (deriv f) 0 r m (fun _ ↦ 1)‖ =
      m.factorial * ((m + 1 : ℕ) * a k) := by
    have e : (m.factorial : ℂ) * cauchyPowerSeries (deriv f) 0 r m (fun _ ↦ 1) =
        iteratedDeriv (m + 1) f 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv, ← nsmul_eq_mul]
      exact h2
    rw [e, ← hN, iteratedDeriv_f, hN, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (by unfold a; positivity), Nat.factorial_succ]
    push_cast; ring
  rw [norm_mul, Complex.norm_natCast] at h4
  have h5 : ((m + 1 : ℕ) : ℝ) * a k ≤ ‖cauchyPowerSeries (deriv f) 0 r m‖ := by
    have h6 := (cauchyPowerSeries (deriv f) 0 r m).le_opNorm (fun _ ↦ (1 : ℂ))
    simp only [norm_one, Finset.prod_const_one, mul_one] at h6
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    exact (le_of_mul_le_mul_left (h4.symm.le.trans
      (mul_le_mul_of_nonneg_left h6 hf.le)) hf)
  have h7 := h5.trans h3
  rw [NNReal.abs_eq, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h7
  rw [hN]
  linarith

/-- The radii `I_k = [1 - 2^{-k-1}, 1 - 2^{-k-2})`. -/
private noncomputable def I (k : ℕ) : Set ℝ := Ico (1 - (1 / 2) ^ (k + 1)) (1 - (1 / 2) ^ (k + 2))

private lemma I_disjoint : Pairwise (Function.onFun Disjoint I) := by
  have h : Monotone fun k : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (k + 1) := fun i j hij ↦ by
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.add_le_add_right hij 1)
    dsimp only
    linarith
  exact h.pairwise_disjoint_on_Ico_succ

private lemma circle_lower (k : ℕ) {r : ℝ} (hr : r ∈ I k) :
    ENNReal.ofReal (π * a k * 2 ^ (k + 1) / 4) ≤
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ‖deriv f (circleMap 0 r θ)‖ₑ := by
  set L : ℕ := 2 ^ (k + 1) with hL
  have hL2 : 2 ≤ L := Nat.le_self_pow (by lia) 2
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLinv : (1 / 2 : ℝ) ^ (k + 1) = 1 / L := by rw [div_pow, one_pow, hL]; push_cast; rfl
  have hr1 : r < 1 := hr.2.trans_le (by
    have : (0 : ℝ) ≤ (1 / 2) ^ (k + 2) := by positivity
    linarith)
  have hrlow : 1 - 1 / (L : ℝ) ≤ r := hLinv ▸ hr.1
  have hhalf : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hLr
  have hr0 : 0 < r := by linarith
  have hrL : 1 / 4 ≤ r ^ L := by
    have hb : ∀ n : ℕ, 2 * n = L → (1 : ℝ) / 2 ≤ (1 - 1 / L) ^ n := by
      intro n hn
      have h := one_add_mul_le_pow (a := -(1 / (L : ℝ))) (by linarith) n
      have e : (n : ℝ) * -(1 / L) = -(1 / 2) := by
        have : (L : ℝ) = 2 * n := by exact_mod_cast hn.symm
        have hn0 : (n : ℝ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at this; linarith
        rw [this]; field_simp
      rw [e, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
      linarith
    have h2 : 2 * 2 ^ k = L := by rw [hL, pow_succ']
    have h3 := hb _ h2
    calc (1 : ℝ) / 4 = (1 / 2) ^ 2 := by norm_num
      _ ≤ ((1 - 1 / L) ^ (2 ^ k)) ^ 2 := by gcongr
      _ = (1 - 1 / L) ^ L := by rw [← pow_mul, mul_comm, h2]
      _ ≤ r ^ L := by gcongr; linarith
  have hcb := circle_bound (r := ⟨r, hr0.le⟩) hr0 hr1 k
  replace hcb : 2 * π * ((2 ^ (k + 1) - 1 : ℕ) * a k) * r ^ (2 ^ (k + 1) - 2) ≤
      ∫ θ in (0)..(2 * π), ‖deriv f (circleMap 0 r θ)‖ := hcb
  rw [← hL] at hcb
  have hc : ContinuousOn (fun θ ↦ ‖deriv f (circleMap 0 r θ)‖) univ := by
    refine ((differentiableOn_f.deriv isOpen_ball).continuousOn.comp
      (continuous_circleMap 0 r).continuousOn fun θ _ ↦ ?_).norm
    simpa [abs_of_pos hr0] using hr1
  rw [continuousOn_univ] at hc
  have hper : Function.Periodic (fun θ ↦ ‖deriv f (circleMap 0 r θ)‖) (2 * π) :=
    (periodic_circleMap 0 r).comp fun w ↦ ‖deriv f w‖
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hcb
  have hint : IntegrableOn (fun θ ↦ ‖deriv f (circleMap 0 r θ)‖) (Ioo (-π) π) :=
    (hc.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  have he : ∫⁻ θ in Ioo (-π) π, ‖deriv f (circleMap 0 r θ)‖ₑ =
      ENNReal.ofReal (∫ θ in Ioo (-π) π, ‖deriv f (circleMap 0 r θ)‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
    simp [ofReal_norm]
  rw [he, ← ENNReal.ofReal_mul hr0.le]
  refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ r * _).trans (mul_le_mul_of_nonneg_left hcb hr0.le))
  have ha : 0 ≤ a k := by unfold a; positivity
  have hN : (L : ℝ) / 2 ≤ (L - 1 : ℕ) := by
    rw [Nat.cast_sub (by lia)]; push_cast; linarith
  have hpow : r * r ^ (L - 2) = r ^ (L - 1) := by
    rw [← pow_succ', show L - 2 + 1 = L - 1 by lia]
  have hpow' : 1 / 4 ≤ r ^ (L - 1) :=
    hrL.trans (pow_le_pow_of_le_one hr0.le hr1.le (by lia))
  have e : (L : ℝ) = 2 ^ (k + 1) := by rw [hL]; push_cast; rfl
  calc π * a k * 2 ^ (k + 1) / 4 = 2 * π * ((L : ℝ) / 2 * a k) * (1 / 4) := by rw [← e]; ring
    _ ≤ 2 * π * ((L - 1 : ℕ) * a k) * r ^ (L - 1) := by gcongr
    _ = r * (2 * π * ((L - 1 : ℕ) * a k) * r ^ (L - 2)) := by rw [← hpow]; ring

private lemma lintegral_deriv_f : ∫⁻ w in ball (0 : ℂ) 1, ‖deriv f w‖ₑ = ∞ := by
  set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator fun w ↦ ‖deriv f w‖ₑ with hF
  have hFm : Measurable F := (measurable_deriv f).eNorm.indicator measurableSet_ball
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := fun p ↦ by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  set G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal p.1 * F (circleMap 0 p.1 p.2) with hG
  have hGm : Measurable G := by
    refine measurable_fst.ennreal_ofReal.mul (hFm.comp ?_)
    unfold circleMap
    fun_prop
  have h1 : ∫⁻ w in ball (0 : ℂ) 1, ‖deriv f w‖ₑ = ∫⁻ p in polarCoord.target, G p := by
    rw [← lintegral_indicator measurableSet_ball, ← hF,
      ← Complex.lintegral_comp_polarCoord_symm F]
    simp [hG, hsymm, smul_eq_mul]
  have hIpos : ∀ k, ∀ r ∈ I k, 0 < r ∧ r < 1 := by
    intro k r hr
    have h2 : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by lia)
    have h3 : (0 : ℝ) < (1 / 2) ^ (k + 2) := by positivity
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h2 : ∀ k, ENNReal.ofReal (π / 8 * a k) ≤ ∫⁻ p in I k ×ˢ Ioo (-π) π, G p := by
    intro k
    rw [Measure.volume_eq_prod, setLIntegral_prod G hGm.aemeasurable]
    have h3 : ∀ r ∈ I k, ENNReal.ofReal (π * a k * 2 ^ (k + 1) / 4) ≤
        ∫⁻ θ in Ioo (-π) π, G (r, θ) := by
      intro r hr
      obtain ⟨hr0, hr1⟩ := hIpos k r hr
      have h4 : ∀ θ, G (r, θ) = ENNReal.ofReal r * ‖deriv f (circleMap 0 r θ)‖ₑ := by
        intro θ
        have : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by simpa [abs_of_pos hr0] using hr1
        simp only [hG, hF, indicator_of_mem this]
      simp only [h4]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact circle_lower k hr
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' (by exact measurableSet_Ico) h3)
    have hvol : (1 - (1 / 2 : ℝ) ^ (k + 2)) - (1 - (1 / 2) ^ (k + 1)) = (1 / 2) ^ (k + 2) := by
      ring
    rw [setLIntegral_const, I, Real.volume_Ico, hvol,
      ← ENNReal.ofReal_mul (by unfold a; positivity)]
    congr 1
    have e : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 2) = 1 / 2 := by
      rw [pow_succ (1 / 2 : ℝ) (k + 1), ← mul_assoc, ← mul_pow]; norm_num
    linear_combination (-(π * a k / 4)) * e
  have h5 : ∑' k, ENNReal.ofReal (π / 8 * a k) = ∞ := by
    by_contra h
    have h6 := ENNReal.summable_toReal h
    have h7 : Summable fun k : ℕ ↦ π / 8 * a k := by
      refine h6.congr fun k ↦ ENNReal.toReal_ofReal ?_
      unfold a; positivity
    have h8 := h7.mul_left (8 / π)
    have h9 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      refine h8.congr fun k ↦ ?_
      rw [a]; field_simp
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa using h9
  have h10 : ∑' k, ∫⁻ p in I k ×ˢ Ioo (-π) π, G p ≤ ∫⁻ p in polarCoord.target, G p := by
    rw [← lintegral_iUnion (s := fun k ↦ I k ×ˢ Ioo (-π) π)]
    · refine lintegral_mono_set (iUnion_subset fun k p hp ↦ ?_)
      rw [polarCoord_target]
      exact ⟨(hIpos k p.1 hp.1).1, hp.2⟩
    · exact fun k ↦ (by exact measurableSet_Ico : MeasurableSet (I k)).prod measurableSet_Ioo
    · exact fun i j hij ↦ Disjoint.set_prod_left (I_disjoint hij) _ _
  rw [h1, eq_top_iff, ← h5]
  exact (tsum_le_tsum h2).trans h10

end RudinShapiro

open RudinShapiro in
/-- **The function of the example of §3** (Rudin): a bounded holomorphic function whose derivative
is not integrable. -/
theorem exists_not_integrable_deriv : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g ZB.disc ∧
    MapsTo g ZB.disc ZB.disc ∧ ∫⁻ w in ZB.disc, ‖deriv g w‖ₑ = ∞ := by
  refine ⟨fun z ↦ (1 / 3 : ℂ) * f z, differentiableOn_f.const_mul _, fun z hz ↦ ?_, ?_⟩
  · have h : ‖f z‖ ≤ 2 := norm_f_le hz
    have h3 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    rw [ZB.disc, mem_ball_zero_iff, norm_mul, h3]
    linarith
  · have : ∀ w, ‖deriv (fun z ↦ (1 / 3 : ℂ) * f z) w‖ₑ = ‖(1 / 3 : ℂ)‖ₑ * ‖deriv f w‖ₑ := by
      intro w
      rw [deriv_const_mul_field, eNorm_mul]
    simp only [this]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, ZB.disc, lintegral_deriv_f,
      ENNReal.mul_top (by simp)]

end Tesi.Growth
