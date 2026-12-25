/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M03 — Unified Delin–Berndtsson `∂̄`-engine, Theorems A & B, Bergman projection, and duality

From `BOC.hormander`, we prove the Delin–Berndtsson exponential-decay estimate for `L²`-minimal
solutions of `∂̄u = g` with compactly supported `g`, and derive:
1. **Theorem B** (Christ [4], p. 251): existence and off-diagonal exponential decay of the Bergman
   kernel `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ) - ε|z - ζ|}`, uniform in `m, M`, plus the diagonal lower
   bound `K(z, z) ≥ c e^{2φ(z)}` and uniform peak functions in `𝓕^p_φ` for all `1 ≤ p ≤ ∞`.
2. **Theorem A** (Christ [4], p. 251): weighted `L^p` `∂̄`-estimate `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ}‖_p`
   for all `1 ≤ p ≤ ∞`, uniform in `m, M` (via unit-square partition + local Cauchy transform +
   Delin–Berndtsson).
3. **Corollaries of Theorem B** (pp. 251–252): boundedness and reproducing property of the Bergman
   projection `P_φ : L^p_φ → 𝓕^p_φ` (`1 ≤ p ≤ ∞`), the Hahn–Banach `ℓ¹` reproducing formula, and
   the equivalence `IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ`.

See `blueprint/M03_BergmanAndDbar.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Private weighted `L²` and `L^p` infrastructure -/

lemma aeStronglyMeasurable_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {u : ℂ → ℂ}
    (hu : AEStronglyMeasurable u volume) (c : ℝ) :
    AEStronglyMeasurable (fun z ↦ u z * (Real.exp (c * φ z) : ℂ)) volume :=
  hu.mul (Complex.continuous_ofReal.comp (hφ.const_mul c).rexp).aestronglyMeasurable

lemma eNorm_mul_exp_sq {u : ℂ → ℂ} {φ : ℂ → ℝ} (z : ℂ) :
    ‖u z * (Real.exp (-φ z) : ℂ)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, ← Real.exp_natCast_mul]
  ring_nf

lemma eLpNorm_two_sq_eq_lintegral {φ : ℂ → ℝ} (hφ : Continuous φ) {u : ℂ → ℂ}
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume ^ 2 =
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  have hm := aeStronglyMeasurable_mul_exp hφ hu (-1)
  have hm' : AEStronglyMeasurable (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) volume := by
    simpa only [neg_one_mul] using hm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm']
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  exact eNorm_mul_exp_sq z

lemma memLp_two_mul_exp_iff {φ : ℂ → ℝ} (hφ : Continuous φ) {u : ℂ → ℂ}
    (hu : AEStronglyMeasurable u volume) :
    MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume ↔
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← eLpNorm_two_sq_eq_lintegral hφ hu]
  refine ⟨fun h ↦ ENNReal.pow_lt_top h, fun h ↦ ?_⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop] at h
  exact lt_irrefl ∞ h

lemma memFock_add {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : ℂ → ℂ} (hf : MemFock φ p f) (hg : MemFock φ p g) :
    MemFock φ p (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hf2 := hf.2
  have hg2 := hg.2
  by_cases hp_inf : p = ∞
  · simp only [fockNorm, hp_inf, ↓reduceIte] at hf2 hg2 ⊢
    refine (iSup_le fun z ↦ ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨hf2, hg2⟩)
    calc ENNReal.ofReal (‖f z + g z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal ((‖f z‖ + ‖g z‖) * Real.exp (-φ z)) := by
          gcongr; exact norm_add_le _ _
      _ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) + ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) := by
          rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ (⨆ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) +
            ⨆ w, ENNReal.ofReal (‖g w‖ * Real.exp (-φ w)) :=
          add_le_add (le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) z)
            (le_iSup (fun w ↦ ENNReal.ofReal (‖g w‖ * Real.exp (-φ w))) z)
  · simp only [fockNorm, hp_inf, ↓reduceIte] at hf2 hg2 ⊢
    have heq : (fun z ↦ (f z + g z) * (Real.exp (-φ z) : ℂ)) =
        (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) + (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [add_mul]
    rw [heq]
    exact (eLpNorm_add_le hp).trans_lt (ENNReal.add_lt_top.mpr ⟨hf2, hg2⟩)

lemma memFock_smul {φ : ℂ → ℝ} {p : ℝ≥0∞} (c : ℂ)
    {f : ℂ → ℂ} (hf : MemFock φ p f) : MemFock φ p (fun z ↦ c * f z) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  have hf2 := hf.2
  by_cases hp_inf : p = ∞
  · simp only [fockNorm, hp_inf, ↓reduceIte] at hf2 ⊢
    calc (⨆ z, ENNReal.ofReal (‖c * f z‖ * Real.exp (-φ z)))
        = ENNReal.ofReal ‖c‖ * ⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
          rw [ENNReal.mul_iSup]
          congr 1; ext z
          rw [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg c)]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2
  · simp only [fockNorm, hp_inf, ↓reduceIte] at hf2 ⊢
    have heq : (fun z ↦ c * f z * (Real.exp (-φ z) : ℂ)) =
        c • (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [mul_assoc]
    rw [heq, eLpNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf2

/-- The subspace of `L²(ℂ)` of (classes of) functions `f` with `MemFock φ 2 f`, i.e. the
weighted Fock space realised inside `L²` via `f ↦ f e^{-φ}`. -/
def fockSubspace (φ : ℂ → ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℂ)) where
  carrier := {x | ∃ f : ℂ → ℂ, MemFock φ 2 f ∧
    ∀ᵐ z ∂volume, (x : ℂ → ℂ) z = f z * (Real.exp (-φ z) : ℂ)}
  zero_mem' := ⟨0, ⟨differentiable_const 0, by simp [fockNorm]⟩,
    (Lp.coeFn_zero ℂ 2 volume).mono fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩
    refine ⟨fun z ↦ f z + g z, memFock_add one_le_two hf hg, ?_⟩
    filter_upwards [Lp.coeFn_add x y, hfx, hgy] with z hz hzx hzy
    simp only [Pi.add_apply, hzx, hzy, add_mul] at hz ⊢
    exact hz
  smul_mem' := by
    rintro c x ⟨f, hf, hfx⟩
    refine ⟨fun z ↦ c * f z, memFock_smul c hf, ?_⟩
    filter_upwards [Lp.coeFn_smul c x, hfx] with z hz hzx
    simp only [Pi.smul_apply, smul_eq_mul, hzx] at hz ⊢
    rw [hz]; ring

/-- The successive differences `fs 0, fs 1 - fs 0, fs 2 - fs 1, …` of a sequence of functions. -/
private def diffSeq (fs : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fs 0
  | k + 1 => fun z ↦ fs (k + 1) z - fs k z

/-- The partial sums of `diffSeq fs` telescope to `fs`. -/
private lemma sum_diffSeq (fs : ℕ → ℂ → ℂ) (z : ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), diffSeq fs i z = fs m z := by
  induction m with
  | zero => simp [diffSeq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp [diffSeq]

/-- The differences of a sequence in the Fock space are in the Fock space. -/
private lemma memFock_diffSeq {φ : ℂ → ℝ} {fs : ℕ → ℂ → ℂ} (hfs : ∀ k, MemFock φ 2 (fs k))
    (k : ℕ) : MemFock φ 2 (diffSeq fs k) := by
  cases k with
  | zero => exact hfs 0
  | succ k =>
    simpa only [diffSeq, sub_eq_add_neg] using memFock_add one_le_two (hfs (k + 1))
      (by simpa using memFock_smul (-1 : ℂ) (hfs k))

/-- If `σ k` is represented by `fs k` and `dist (σ k) y < 2^{-(k+2)}`, then the Fock norm of the
`(k+1)`-st difference is at most `2^{-(k+1)}`. -/
private lemma fockNorm_diffSeq_le {φ : ℂ → ℝ} {σ : ℕ → Lp ℂ 2 volume} {y : Lp ℂ 2 volume}
    {fs : ℕ → ℂ → ℂ}
    (hσ_ae : ∀ k, ∀ᵐ z ∂volume, (σ k : ℂ → ℂ) z = fs k z * (Real.exp (-φ z) : ℂ))
    (hσ_dist : ∀ k, dist (σ k) y < (1 / 2 : ℝ) ^ (k + 2)) (k : ℕ) :
    fockNorm φ 2 (diffSeq fs (k + 1)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  have h1 : fockNorm φ 2 (diffSeq fs (k + 1)) = ENNReal.ofReal ‖σ (k + 1) - σ k‖ := by
    have hae : (fun z ↦ diffSeq fs (k + 1) z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
        ((σ (k + 1) - σ k : Lp ℂ 2 volume) : ℂ → ℂ) := by
      filter_upwards [Lp.coeFn_sub (σ (k + 1)) (σ k), hσ_ae (k + 1), hσ_ae k]
        with z hz h1 h2
      simp only [diffSeq, Pi.sub_apply, h1, h2] at hz ⊢
      rw [hz]; ring
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
    rw [eLpNorm_congr_ae hae, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  have hdist : ‖σ (k + 1) - σ k‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    calc ‖σ (k + 1) - σ k‖ = dist (σ (k + 1)) (σ k) := (dist_eq_norm _ _).symm
      _ ≤ dist (σ (k + 1)) y + dist y (σ k) := dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 2) := by
          rw [dist_comm y (σ k)]; exact add_lt_add (hσ_dist (k + 1)) (hσ_dist k)
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by ring_nf; linarith [show (0 : ℝ) < (1 / 2) ^ k by positivity]
  exact h1.trans_le (ENNReal.ofReal_le_ofReal hdist.le)

/-- The geometric series `∑_{k ≥ 0} 2^{-(k+n+1)}` equals `2^{-n}` in `ℝ≥0∞`. -/
private lemma tsum_ofReal_half_pow_add (n : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + n + 1)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  calc ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + n + 1))
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext k
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← pow_add, add_comm (n + 1) k, add_assoc]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * 2 := by
        have hg : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = 2 := by
          have heq : (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) =
              fun k ↦ (1 / 2 : ℝ≥0∞) ^ k := by
            ext k; rw [ENNReal.ofReal_pow (by positivity)]; simp
          rw [heq, ENNReal.tsum_geometric]; norm_num
        rw [hg]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by positivity), pow_succ, mul_assoc]
        have h2 : ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 := by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]
          norm_num
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        rw [h2, mul_one, ENNReal.ofReal_pow (by positivity)]

/-- Tail estimate for the Fock norms of the differences. -/
private lemma tsum_fockNorm_diffSeq_tail_le {φ : ℂ → ℝ} {fs : ℕ → ℂ → ℂ}
    (hgs_norm : ∀ k, fockNorm φ 2 (diffSeq fs (k + 1)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)))
    (n : ℕ) :
    (∑' k : ℕ, fockNorm φ 2 (diffSeq fs (k + (n + 1)))) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
  calc ∑' k : ℕ, fockNorm φ 2 (diffSeq fs (k + (n + 1)))
      ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + n + 1)) :=
        tsum_le_tsum fun k ↦ hgs_norm (k + n)
    _ = _ := tsum_ofReal_half_pow_add n

/-- The Fock norms of the differences are summable. -/
private lemma tsum_fockNorm_diffSeq_lt_top {φ : ℂ → ℝ} {fs : ℕ → ℂ → ℂ}
    (hfs : ∀ k, MemFock φ 2 (fs k))
    (htail_bound : ∀ n : ℕ, (∑' k : ℕ, fockNorm φ 2 (diffSeq fs (k + (n + 1)))) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :
    (∑' k, fockNorm φ 2 (diffSeq fs k)) < ∞ := by
  have hle : (∑' k, fockNorm φ 2 (diffSeq fs k)) ≤
      fockNorm φ 2 (diffSeq fs 0) + ENNReal.ofReal 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    cases N with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have hpart : (∑ i ∈ Finset.range m, fockNorm φ 2 (diffSeq fs (i + 1))) ≤
          ∑' k, fockNorm φ 2 (diffSeq fs (k + 1)) :=
        Summable.sum_le_tsum (Finset.range m) (fun _ _ ↦ zero_le) CompleteLattice.summable
      rw [add_comm]
      exact add_le_add le_rfl (hpart.trans (by simpa using htail_bound 0))
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨(hfs 0).2, ENNReal.ofReal_lt_top⟩)

/-- Pointwise summability of a series of Fock functions with summable Fock norms. -/
private lemma summable_diffSeq_apply {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {gs : ℕ → ℂ → ℂ} (hgs_mem : ∀ k, MemFock φ 2 (gs k))
    (hsum_gs : (∑' k, fockNorm φ 2 (gs k)) < ∞) (z : ℂ) : Summable (fun k ↦ gs k z) := by
  obtain ⟨C₀, hC₀, hpt⟩ := lemma1_pointwise M (hφ.hm.trans_le hφ.hmM)
  have hsr : Summable fun k ↦ (fockNorm φ 2 (gs k)).toReal :=
    ENNReal.summable_toReal hsum_gs.ne
  refine Summable.of_norm_bounded (hsr.mul_left (C₀ * Real.exp (φ z))) fun k ↦ ?_
  have hk := hpt φ μ m hφ 2 one_le_two (gs k) (hgs_mem k) z
  rw [← ENNReal.ofReal_toReal (hgs_mem k).2.ne, ← ENNReal.ofReal_mul hC₀.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hk
  calc ‖gs k z‖ = (‖gs k z‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (C₀ * (fockNorm φ 2 (gs k)).toReal) * Real.exp (φ z) := by gcongr
    _ = C₀ * Real.exp (φ z) * (fockNorm φ 2 (gs k)).toReal := by ring

/-- Elementary: `2^{-(n+2)} ≤ 1/(n+1)`. -/
private lemma half_pow_add_two_le (n : ℕ) : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / ((n : ℝ) + 1) := by
  have hn1 : (n : ℝ) + 1 ≤ 2 ^ (n + 2) := by
    have : n + 1 ≤ 2 ^ (n + 2) := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        calc k + 1 + 1 = (k + 1) + 1 := rfl
          _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := by omega
          _ = 2 ^ (k + 3) := by ring
    exact_mod_cast this
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hn1

/-- A sequence with `dist (σ k) y < 2^{-(k+2)}` converges to `y`. -/
private lemma tendsto_of_dist_lt_half_pow {E : Type*} [PseudoMetricSpace E] {σ : ℕ → E} {y : E}
    (hσ_dist : ∀ k, dist (σ k) y < (1 / 2 : ℝ) ^ (k + 2)) : Tendsto σ atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hσ_dist n).trans_le ?_⟩
  have h2 : (1 / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact (half_pow_add_two_le n).trans (h2.trans hN.le)

/-- The tail identity `F - fs n = ∑_{k} gs (k + n + 1)` for `F = ∑ gs`. -/
private lemma tsum_diffSeq_sub_eq (fs : ℕ → ℂ → ℂ)
    (hsumm : ∀ z, Summable (fun k ↦ diffSeq fs k z)) (n : ℕ) :
    (fun z ↦ (∑' k, diffSeq fs k z) - fs n z) = fun z ↦ ∑' k, diffSeq fs (k + (n + 1)) z := by
  ext z
  have hsp := (hsumm z).sum_add_tsum_nat_add (n + 1)
  rw [sum_diffSeq] at hsp
  exact eq_sub_of_add_eq' hsp |>.symm

/-- The `L²` classes `σ n` converge to the class of `F = ∑ gs`, where `gs = diffSeq fs`. -/
private lemma tendsto_of_diffSeq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {σ : ℕ → Lp ℂ 2 volume} {fs : ℕ → ℂ → ℂ}
    (hσ_ae : ∀ k, ∀ᵐ z ∂volume, (σ k : ℂ → ℂ) z = fs k z * (Real.exp (-φ z) : ℂ))
    (hgs_mem : ∀ k, MemFock φ 2 (diffSeq fs k))
    (htail_bound : ∀ n : ℕ, (∑' k : ℕ, fockNorm φ 2 (diffSeq fs (k + (n + 1)))) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
    (hsum_gs : (∑' k, fockNorm φ 2 (diffSeq fs k)) < ∞)
    (hF_lp : MemLp (fun z ↦ (∑' k, diffSeq fs k z) * (Real.exp (-φ z) : ℂ)) 2 volume) :
    Tendsto σ atTop (𝓝 hF_lp.toLp) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htail_sum : (∑' k, fockNorm φ 2 (diffSeq fs (k + (n + 1)))) < ∞ :=
    (htail_bound n).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, hR_norm, _⟩ := fock_tsum_memFock hφ one_le_two
    (fun k ↦ hgs_mem (k + (n + 1))) htail_sum
  have hdiff_eq := tsum_diffSeq_sub_eq fs (summable_diffSeq_apply hφ hgs_mem hsum_gs) n
  have hae : ((hF_lp.toLp - σ n : Lp ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ ((∑' k, diffSeq fs k z) - fs n z) * (Real.exp (-φ z) : ℂ) := by
    filter_upwards [Lp.coeFn_sub hF_lp.toLp (σ n), hF_lp.coeFn_toLp, hσ_ae n] with z hz h1 h2
    rw [Pi.sub_apply] at hz
    rw [hz, h1, h2]; ring
  have hdist_eq : dist (σ n) hF_lp.toLp =
      (fockNorm φ 2 (fun z ↦ (∑' k, diffSeq fs k z) - fs n z)).toReal := by
    rw [dist_comm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae]
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  rw [hdist_eq, hdiff_eq]
  have hpow_le : (1 / 2 : ℝ) ^ n < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hn).trans_lt hN
  have hle_tail : fockNorm φ 2 (fun z ↦ ∑' k, diffSeq fs (k + (n + 1)) z) < ENNReal.ofReal ε :=
    hR_norm.trans_lt ((htail_bound n).trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hpow_le))
  have hne : fockNorm φ 2 (fun z ↦ ∑' k, diffSeq fs (k + (n + 1)) z) ≠ ∞ :=
    (hle_tail.trans ENNReal.ofReal_lt_top).ne
  rwa [← ENNReal.ofReal_lt_ofReal_iff hε, ENNReal.ofReal_toReal hne]

lemma isClosed_fockSubspace {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    IsClosed (fockSubspace φ).carrier := by
  have hφc := hφ.subharmonic.continuous
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  rw [Metric.mem_closure_iff] at hy
  have hseq : ∃ σ : ℕ → Lp ℂ 2 volume,
      (∀ k, σ k ∈ fockSubspace φ) ∧
      (∀ k, dist (σ k) y < (1 / 2 : ℝ) ^ (k + 2)) := by
    choose σ hσ using fun k : ℕ ↦ hy ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
    exact ⟨σ, fun k ↦ (hσ k).1, fun k ↦ by simpa [dist_comm] using (hσ k).2⟩
  obtain ⟨σ, hσ_mem, hσ_dist⟩ := hseq
  choose fs hfs hσ_ae using hσ_mem
  have hgs_mem := memFock_diffSeq hfs
  have htail_bound := tsum_fockNorm_diffSeq_tail_le (fockNorm_diffSeq_le hσ_ae hσ_dist)
  have hsum_gs := tsum_fockNorm_diffSeq_lt_top hfs htail_bound
  obtain ⟨hF_mem, _, _⟩ := fock_tsum_memFock hφ one_le_two hgs_mem hsum_gs
  let F : ℂ → ℂ := fun z ↦ ∑' k, diffSeq fs k z
  have hF_lp : MemLp (fun z ↦ F z * (Real.exp (-φ z) : ℂ)) 2 volume := by
    rw [memLp_two_mul_exp_iff hφc hF_mem.1.continuous.aestronglyMeasurable,
      ← eLpNorm_two_sq_eq_lintegral hφc hF_mem.1.continuous.aestronglyMeasurable]
    exact ENNReal.pow_lt_top (by simpa [fockNorm] using hF_mem.2)
  have hyF_mem : hF_lp.toLp ∈ fockSubspace φ := ⟨F, hF_mem, hF_lp.coeFn_toLp⟩
  have htend := tendsto_of_diffSeq hφ hσ_ae hgs_mem htail_bound hsum_gs hF_lp
  rwa [tendsto_nhds_unique (tendsto_of_dist_lt_half_pow hσ_dist) htend]

lemma isWeakDbarSol_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsWeakDbarSol univ f 0 := by
  have h1 : ContDiffOn ℝ 1 f univ := ((hf.contDiff (n := 1)).restrict_scalars ℝ).contDiffOn
  refine (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ h1).congr isOpen_univ fun z _ ↦ ?_
  exact BOC.dbar_eq_zero_of_differentiableAt (hf z)

lemma isWeakDbarSol_add {Ω : Set ℂ} {u₁ u₂ g₁ g₂ : ℂ → ℂ}
    (h₁ : IsWeakDbarSol Ω u₁ g₁) (h₂ : IsWeakDbarSol Ω u₂ g₂) :
    IsWeakDbarSol Ω (u₁ + u₂) (g₁ + g₂) := by
  have h₁' := (isWeakDbarSol_iff_boc Ω u₁ g₁).mp h₁
  have h₂' := (isWeakDbarSol_iff_boc Ω u₂ g₂).mp h₂
  have hneg : BOC.IsWeakDbarSol Ω (-u₂) (-g₂) := by
    refine ⟨h₂'.1.neg, h₂'.2.1.neg, fun α hα hc hs ↦ ?_⟩
    simp only [Pi.neg_apply, neg_mul, integral_neg, h₂'.2.2 α hα hc hs]
  exact (isWeakDbarSol_iff_boc Ω (u₁ + u₂) (g₁ + g₂)).mpr
    (by simpa only [sub_neg_eq_add] using h₁'.sub hneg)

private lemma hasDerivAt_exp_antideriv {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t / a + 1 / a ^ 2) * Real.exp (-a * t))
      (s * Real.exp (-a * s)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / a + 1 / a ^ 2)) (-(1 / a)) s :=
    (((hasDerivAt_id' s).div_const a).add_const (1 / a ^ 2)).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * s) * -a) s :=
    ((hasDerivAt_id' s).const_mul (-a)).exp.congr_deriv (by ring)
  convert h1.mul h2 using 1
  field_simp [ha.ne']
  ring

private lemma tendsto_exp_antideriv {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ -(t / a + 1 / a ^ 2) * Real.exp (-a * t)) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ -(t / a + 1 / a ^ 2) * Real.exp (-a * t)) =
      fun t ↦ -(1 / a ^ 2) * ((a * t) * Real.exp (-(a * t))) -
        (1 / a ^ 2) * Real.exp (-(a * t)) := by
    ext t; field_simp [ha.ne']; ring
  rw [heq]
  have hmul : Tendsto (fun t : ℝ ↦ a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  have h1 : Tendsto (fun t : ℝ ↦ (a * t) * Real.exp (-(a * t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(a * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simpa only [mul_zero, sub_zero] using
    (h1.const_mul (-(1 / a ^ 2))).sub (h2.const_mul (1 / a ^ 2))

lemma lintegral_exp_neg_mul_dist (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-a * dist w z)) =
      ENNReal.ofReal (2 * Real.pi / a ^ 2) := by
  have hF : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-a * s))) := by fun_prop
  have hpolar : ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-a * dist w z)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-a * s)) := by
    have h := BOC.lintegral_comp_norm_sub z hF
    simp only [dist_eq_norm]
    rw [h]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [← ENNReal.ofReal_mul hs.le]
  rw [hpolar]
  let P : ℝ → ℝ := fun t ↦ -(t / a + 1 / a ^ 2) * Real.exp (-a * t)
  have hint_eq : ∀ n : ℕ, ∫⁻ s in Ioo (0 : ℝ) n, ENNReal.ofReal (s * Real.exp (-a * s)) =
      ENNReal.ofReal (P n - P 0) := fun n ↦ by
    have hc : Continuous (fun s : ℝ ↦ s * Real.exp (-a * s)) :=
      continuous_id.mul (continuous_const.mul continuous_id).rexp
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦
        mul_nonneg hs.1.le (Real.exp_pos _).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_exp_antideriv ha s) (hc.intervalIntegrable _ _)]
  have hsup : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-a * s)) =
      ⨆ n : ℕ, ∫⁻ s in Ioo (0 : ℝ) n, ENNReal.ofReal (s * Real.exp (-a * s)) := by
    let gI : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Ioo (0 : ℝ) n).indicator fun s ↦ ENNReal.ofReal (s * Real.exp (-a * s))
    rw [← lintegral_indicator measurableSet_Ioi]
    have hpt : ∀ s, (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (t * Real.exp (-a * t))) s =
        ⨆ n : ℕ, gI n s := fun s ↦ by
      by_cases hs : 0 < s
      · obtain ⟨n, hn⟩ := exists_nat_gt s
        have hle : ENNReal.ofReal (s * Real.exp (-a * s)) ≤ ⨆ k : ℕ, gI k s :=
          le_iSup_of_le n (by simp [gI, hs, hn])
        have hge : (⨆ k : ℕ, gI k s) ≤ ENNReal.ofReal (s * Real.exp (-a * s)) :=
          iSup_le fun k ↦ by by_cases hk : s ∈ Ioo (0 : ℝ) k <;> simp [gI, hk]
        simpa [hs] using le_antisymm hle hge
      · simp [gI, hs]
    rw [lintegral_congr hpt, lintegral_iSup']
    · exact iSup_congr fun n ↦
        lintegral_indicator measurableSet_Ioo (fun s ↦ ENNReal.ofReal (s * Real.exp (-a * s)))
    · exact fun n ↦ (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).indicator
        measurableSet_Ioo |>.aemeasurable
    · exact ae_of_all _ fun s n m hnm ↦ by
        by_cases hn : s ∈ Ioo (0 : ℝ) n
        · have hm : s ∈ Ioo (0 : ℝ) m := ⟨hn.1, hn.2.trans_le (Nat.cast_le.mpr hnm)⟩
          simp [gI, hn, hm]
        · simp [gI, hn]
  have htend_P : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (P n - P 0)) atTop
      (𝓝 (ENNReal.ofReal (1 / a ^ 2))) := by
    have hP0 : 0 - P 0 = 1 / a ^ 2 := by simp [P]
    rw [← hP0]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_exp_antideriv ha).comp tendsto_natCast_atTop_atTop).sub_const (P 0))
  have hmono_P : Monotone (fun n : ℕ ↦ ∫⁻ s in Ioo (0 : ℝ) n,
      ENNReal.ofReal (s * Real.exp (-a * s))) :=
    fun m n hmn ↦ lintegral_mono_set (Ioo_subset_Ioo_right (Nat.cast_le.mpr hmn))
  have heq_Ioi : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-a * s)) =
      ENNReal.ofReal (1 / a ^ 2) := by
    rw [hsup]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_P) (htend_P.congr fun n ↦ (hint_eq n).symm)
  rw [heq_Ioi, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-! ### Delin–Berndtsson exponential decay for canonical `∂̄`-solutions -/

lemma cutProfile_deriv_bounds :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ s : ℝ, -B₀ ≤ deriv (BOC.cutProfile 0 1) s ∧
      deriv (BOC.cutProfile 0 1) s ≤ 0 := by
  have hβ_cd : ContDiff ℝ (⊤ : ℕ∞) (BOC.cutProfile 0 1) := BOC.contDiff_cutProfile 0 1
  obtain ⟨B₀', hB₀'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hβ_cd.continuous_deriv (by simp)).continuousOn
  refine ⟨max B₀' 0, le_max_right _ _, fun s ↦
    ⟨?_, (BOC.antitone_cutProfile zero_lt_one).deriv_nonpos⟩⟩
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hev : BOC.cutProfile 0 1 =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with t ht
      exact BOC.cutProfile_of_le zero_lt_one (mem_Iio.mp ht).le
    rw [hev.deriv_eq, deriv_const]
    linarith [le_max_right B₀' 0]
  · rcases le_or_gt s 1 with hs1 | hs1
    · have h1 := hB₀' s ⟨hs0, hs1⟩
      rw [Real.norm_eq_abs] at h1
      linarith [(abs_le.mp h1).1, le_max_left B₀' 0]
    · have hev : BOC.cutProfile 0 1 =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs1] with t ht
        exact BOC.cutProfile_of_ge zero_lt_one (mem_Ioi.mp ht).le
      rw [hev.deriv_eq, deriv_const]
      linarith [le_max_right B₀' 0]

private def radialChi (N : ℕ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, BOC.cutProfile 0 1 (τ - N)

private def radialProfile (N : ℕ) (t : ℝ) : ℝ :=
  radialChi N (Real.sqrt (1 + t))

private def radialTrunc (ζ₀ : ℂ) (N : ℕ) (z : ℂ) : ℝ :=
  radialProfile N (‖z - ζ₀‖ ^ 2)

private lemma contDiff_radialChi (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialChi N) :=
  BOC.contDiff_integral_of_contDiff
    ((BOC.contDiff_cutProfile 0 1).comp (contDiff_id.sub contDiff_const)) 0

private lemma radialChi_mono {N M : ℕ} (hNM : N ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    radialChi N s ≤ radialChi M s := by
  have hc : ∀ k : ℕ, Continuous fun τ : ℝ ↦ BOC.cutProfile 0 1 (τ - k) := fun k ↦
    (BOC.contDiff_cutProfile 0 1).continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_mono_on hs ((hc N).intervalIntegrable _ _)
    ((hc M).intervalIntegrable _ _) fun τ _ ↦ BOC.antitone_cutProfile zero_lt_one (by gcongr)

private lemma radialChi_eq_self {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    radialChi N s = s := by
  have h1 : ∫ τ in (0 : ℝ)..s, BOC.cutProfile 0 1 (τ - N) = ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hs0] at hτ
      exact BOC.cutProfile_of_le zero_lt_one (by linarith [hτ.2])
  simpa [radialChi] using h1

private lemma sqrtOneAdd_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u ↦ Real.sqrt (1 + u)) (1 / (2 * Real.sqrt (1 + t))) t :=
  ((Real.hasDerivAt_sqrt (by linarith : (1 + t) ≠ 0)).comp t
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by ring)

private lemma sqrtOneAdd_hasDerivAt_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (deriv fun u ↦ Real.sqrt (1 + u)) (-(1 / (4 * (1 + t) * Real.sqrt (1 + t)))) t := by
  have hev : deriv (fun u ↦ Real.sqrt (1 + u)) =ᶠ[𝓝 t] fun u ↦ (2 * Real.sqrt (1 + u))⁻¹ := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with u hu
    have hu0 : (1 + u) ≠ 0 := by linarith [mem_Ioi.mp hu]
    have hs : HasDerivAt (fun w ↦ Real.sqrt (1 + w)) (1 / (2 * Real.sqrt (1 + u))) u :=
      ((Real.hasDerivAt_sqrt hu0).comp u
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u))).congr_deriv (by ring)
    rw [hs.deriv]; ring
  have h1 : HasDerivAt (fun u ↦ (2 * Real.sqrt (1 + u))⁻¹)
      (-(2 * (1 / (2 * Real.sqrt (1 + t)))) / (2 * Real.sqrt (1 + t)) ^ 2) t := by
    have hs : HasDerivAt (fun w ↦ 2 * Real.sqrt (1 + w)) (2 * (1 / (2 * Real.sqrt (1 + t)))) t :=
      (sqrtOneAdd_hasDerivAt ht).const_mul 2
    exact hs.inv (by positivity)
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hFp : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  field_simp [hFp.ne']
  nlinarith [hsq]

private lemma radialChi_hasDerivAt (N : ℕ) (s : ℝ) :
    HasDerivAt (radialChi N) (BOC.cutProfile 0 1 (s - N)) s :=
  (((BOC.contDiff_cutProfile 0 1).continuous.comp
    (continuous_id.sub continuous_const)).integral_hasStrictDerivAt 0 s).hasDerivAt

private lemma radialProfile_hasDerivAt (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (radialProfile N)
      (BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) / (2 * Real.sqrt (1 + t))) t :=
  ((radialChi_hasDerivAt N (Real.sqrt (1 + t))).comp t
    (sqrtOneAdd_hasDerivAt ht)).congr_deriv (by ring)

private lemma radialProfile_second_deriv_alg {a b r t : ℝ} (hr : 0 < r) (hsq : r ^ 2 = 1 + t) :
    b * (1 / (2 * r)) * (2 * r)⁻¹ + a * -(1 / (4 * (1 + t) * r)) =
      b / (4 * (1 + t)) - a / (4 * (1 + t) * r) := by
  rw [← hsq]
  field_simp [hr.ne']
  ring

private lemma radialProfile_derivs (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (radialProfile N)
      (BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) / (2 * Real.sqrt (1 + t))) t ∧
    deriv (deriv (radialProfile N)) t =
      deriv (BOC.cutProfile 0 1) (Real.sqrt (1 + t) - N) / (4 * (1 + t)) -
      BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) / (4 * (1 + t) * Real.sqrt (1 + t)) := by
  refine ⟨radialProfile_hasDerivAt N ht, ?_⟩
  have hev : deriv (radialProfile N) =ᶠ[𝓝 t]
      ((BOC.cutProfile 0 1 ∘ fun x ↦ Real.sqrt (1 + x) - (N : ℝ)) *
        deriv (fun u ↦ Real.sqrt (1 + u))) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with u hu
    have hu0 : (1 + u) ≠ 0 := by linarith [mem_Ioi.mp hu]
    have hdF : HasDerivAt (fun w ↦ Real.sqrt (1 + w)) (1 / (2 * Real.sqrt (1 + u))) u :=
      ((Real.hasDerivAt_sqrt hu0).comp u
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u))).congr_deriv (by ring)
    have hdG : HasDerivAt (radialProfile N)
        (BOC.cutProfile 0 1 (Real.sqrt (1 + u) - N) * (1 / (2 * Real.sqrt (1 + u)))) u :=
      (radialChi_hasDerivAt N (Real.sqrt (1 + u))).comp u hdF
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [hdG.deriv, hdF.deriv]
  have hβ_diff : Differentiable ℝ (BOC.cutProfile 0 1) :=
    (BOC.contDiff_cutProfile 0 1).differentiable (by simp)
  have hβF := ((hβ_diff (Real.sqrt (1 + t) - N)).hasDerivAt).comp t
    ((sqrtOneAdd_hasDerivAt ht).sub_const (N : ℝ))
  have hprod := hβF.mul (sqrtOneAdd_hasDerivAt_deriv ht)
  rw [hev.deriv_eq, hprod.deriv, (sqrtOneAdd_hasDerivAt ht).deriv]
  have hFp : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  simpa [div_eq_mul_inv] using radialProfile_second_deriv_alg hFp hsq

/-- The shifted cutoff profile `τ ↦ β(τ - N)` is smooth. -/
private lemma contDiff_cutProfile_sub (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ BOC.cutProfile 0 1 (τ - N)) :=
  (BOC.contDiff_cutProfile 0 1).comp (contDiff_id.sub contDiff_const)

/-- The radial profile `t ↦ χ_N(√(1+t))` is smooth on `t ≥ 0`. -/
private lemma radialProfile_contDiffAt (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (radialProfile N) t :=
  (contDiff_radialChi N).contDiffAt.comp t
    ((Real.contDiffAt_sqrt (by linarith)).comp t (contDiffAt_const.add contDiffAt_id))

/-- The radial truncation `ρ_N` is smooth. -/
private lemma contDiff_radialTrunc (ζ₀ : ℂ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialTrunc ζ₀ N) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (radialProfile_contDiffAt N (sq_nonneg ‖z - ζ₀‖)).comp z
    ((contDiff_norm_sq ℝ).contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const))

/-- The radial truncation satisfies `0 ≤ ρ_N ≤ N + 1`. -/
private lemma radialTrunc_bounds (ζ₀ : ℂ) (N : ℕ) (z : ℂ) :
    0 ≤ radialTrunc ζ₀ N z ∧ radialTrunc ζ₀ N z ≤ N + 1 := by
  have hβN_cd := contDiff_cutProfile_sub N
  set s := Real.sqrt (1 + ‖z - ζ₀‖ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨intervalIntegral.integral_nonneg hs fun τ _ ↦ (BOC.cutProfile_mem_Icc 0 1 _).1, ?_⟩
  rcases le_or_gt s (N + 1) with hle | hgt
  · calc radialChi N s
        ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs (hβN_cd.continuous.intervalIntegrable _ _)
            intervalIntegrable_const fun τ _ ↦ (BOC.cutProfile_mem_Icc 0 1 _).2
      _ = s := by simp
      _ ≤ N + 1 := hle
  · change radialChi N s ≤ N + 1
    unfold radialChi
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (N + 1 : ℝ))
        (hβN_cd.continuous.intervalIntegrable _ _) (hβN_cd.continuous.intervalIntegrable _ _)]
    have h0 : ∫ τ in (N + 1 : ℝ)..s, BOC.cutProfile 0 1 (τ - N) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro τ hτ
        rw [uIcc_of_le hgt.le] at hτ
        exact BOC.cutProfile_of_ge zero_lt_one (by linarith [hτ.1])
    rw [h0, add_zero]
    calc ∫ τ in (0 : ℝ)..(N + 1 : ℝ), BOC.cutProfile 0 1 (τ - N)
        ≤ ∫ _ in (0 : ℝ)..(N + 1 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by positivity)
            (hβN_cd.continuous.intervalIntegrable _ _) intervalIntegrable_const
            fun τ _ ↦ (BOC.cutProfile_mem_Icc 0 1 _).2
      _ = N + 1 := by simp

/-- The radial truncation is dominated by `√(1 + ‖z - ζ₀‖²)`. -/
private lemma radialTrunc_le_sqrt (ζ₀ : ℂ) (N : ℕ) (z : ℂ) :
    radialTrunc ζ₀ N z ≤ Real.sqrt (1 + ‖z - ζ₀‖ ^ 2) := by
  have hβN_cd := contDiff_cutProfile_sub N
  have hs : 0 ≤ Real.sqrt (1 + ‖z - ζ₀‖ ^ 2) := Real.sqrt_nonneg _
  calc radialChi N (Real.sqrt (1 + ‖z - ζ₀‖ ^ 2))
      ≤ ∫ _ in (0 : ℝ)..Real.sqrt (1 + ‖z - ζ₀‖ ^ 2), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hs (hβN_cd.continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun τ _ ↦ (BOC.cutProfile_mem_Icc 0 1 _).2
    _ = Real.sqrt (1 + ‖z - ζ₀‖ ^ 2) := by simp

/-- The radial truncation has `‖∂̄ ρ_N‖ ≤ 1/2`. -/
private lemma dbar_radialTrunc_le (ζ₀ : ℂ) (N : ℕ) (z : ℂ) :
    ‖dbar (BOC.cplx (radialTrunc ζ₀ N)) z‖ ≤ 1 / 2 := by
  have hcomp : BOC.cplx (radialTrunc ζ₀ N) =
      fun w ↦ BOC.cplx (fun u ↦ radialProfile N (‖u‖ ^ 2)) (w - ζ₀) := rfl
  have hd := (radialProfile_derivs N (sq_nonneg ‖z - ζ₀‖)).1
  rw [dbar_eq_boc_dbar, hcomp, BOC.dbar_comp_sub,
    BOC.dbar_cplx_comp_normSq hd.differentiableAt, hd.deriv, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  set t := ‖z - ζ₀‖ ^ 2
  have hFp : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by positivity)
  have hβ_mem := BOC.cutProfile_mem_Icc 0 1 (Real.sqrt (1 + t) - N)
  rw [abs_of_nonneg (div_nonneg hβ_mem.1 (by positivity))]
  have hle_F : ‖z - ζ₀‖ ≤ Real.sqrt (1 + t) := by
    rw [← Real.sqrt_sq (norm_nonneg (z - ζ₀))]
    exact Real.sqrt_le_sqrt (by linarith)
  calc BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) / (2 * Real.sqrt (1 + t)) * ‖z - ζ₀‖
      ≤ 1 / (2 * Real.sqrt (1 + t)) * Real.sqrt (1 + t) := by
        gcongr; exact hβ_mem.2
    _ = 1 / 2 := by field_simp [hFp.ne']

/-- The radial truncation has `Δ ρ_N ≥ -B₀/4`, given the derivative bounds on the cutoff profile. -/
private lemma lap_radialTrunc_ge (ζ₀ : ℂ) (B₀ : ℝ)
    (hderiv_β : ∀ s : ℝ, -B₀ ≤ deriv (BOC.cutProfile 0 1) s ∧
      deriv (BOC.cutProfile 0 1) s ≤ 0) (N : ℕ) (z : ℂ) :
    -B₀ / 4 ≤ paperLap (radialTrunc ζ₀ N) z := by
  have hcomp : radialTrunc ζ₀ N = fun w ↦ (fun u ↦ radialProfile N (‖u‖ ^ 2)) (w - ζ₀) := rfl
  obtain ⟨hd1, hd2⟩ := radialProfile_derivs N (sq_nonneg ‖z - ζ₀‖)
  rw [paperLap_eq_boc_lap, hcomp, BOC.lap_comp_sub (fun u ↦ radialProfile N (‖u‖ ^ 2)) ζ₀ z,
    BOC.lap_comp_normSq ((radialProfile_contDiffAt N (sq_nonneg _)).of_le (by simp)), hd1.deriv,
    hd2]
  set t := ‖z - ζ₀‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hFp : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by positivity)
  have hβ_mem := BOC.cutProfile_mem_Icc 0 1 (Real.sqrt (1 + t) - N)
  have hdb := hderiv_β (Real.sqrt (1 + t) - N)
  have hterm1 : 0 ≤ BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) / (2 * Real.sqrt (1 + t)) +
      t * (-(BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) /
        (4 * (1 + t) * Real.sqrt (1 + t)))) := by
    have h1 : BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) / (2 * Real.sqrt (1 + t)) +
        t * (-(BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) /
          (4 * (1 + t) * Real.sqrt (1 + t)))) =
        BOC.cutProfile 0 1 (Real.sqrt (1 + t) - N) * (2 + t) /
          (4 * (1 + t) * Real.sqrt (1 + t)) := by
      field_simp [hFp.ne']; ring
    rw [h1]
    exact div_nonneg (mul_nonneg hβ_mem.1 (by positivity)) (by positivity)
  have hterm2 : -B₀ / 4 ≤
      t * (deriv (BOC.cutProfile 0 1) (Real.sqrt (1 + t) - N) / (4 * (1 + t))) := by
    have h1 : t * (deriv (BOC.cutProfile 0 1) (Real.sqrt (1 + t) - N) / (4 * (1 + t))) =
        deriv (BOC.cutProfile 0 1) (Real.sqrt (1 + t) - N) * (t / (4 * (1 + t))) := by ring
    rw [h1]
    have ht1 : t / (4 * (1 + t)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    nlinarith [hdb.1, hdb.2, show 0 ≤ t / (4 * (1 + t)) by positivity]
  linarith

private lemma radial_trunc_props (ζ₀ : ℂ) (B₀ : ℝ)
    (hderiv_β : ∀ s : ℝ, -B₀ ≤ deriv (BOC.cutProfile 0 1) s ∧
      deriv (BOC.cutProfile 0 1) s ≤ 0) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialTrunc ζ₀ N) ∧
    (∀ z, 0 ≤ radialTrunc ζ₀ N z ∧ radialTrunc ζ₀ N z ≤ N + 1) ∧
    (∀ z, radialTrunc ζ₀ N z ≤ Real.sqrt (1 + ‖z - ζ₀‖ ^ 2)) ∧
    (∀ z, ‖dbar (BOC.cplx (radialTrunc ζ₀ N)) z‖ ≤ 1 / 2) ∧
    (∀ z, -B₀ / 4 ≤ paperLap (radialTrunc ζ₀ N) z) :=
  ⟨contDiff_radialTrunc ζ₀ N, radialTrunc_bounds ζ₀ N, radialTrunc_le_sqrt ζ₀ N,
    dbar_radialTrunc_le ζ₀ N, lap_radialTrunc_ge ζ₀ B₀ hderiv_β N⟩

private lemma lintegral_mul_exp_lt_top {f : ℂ → ℂ} {φ χ : ℂ → ℝ} {M₀ : ℝ}
    (hf : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞)
    (hχ : ∀ z, χ z ≤ M₀) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z + χ z)) < ∞ := by
  have hpt : ∀ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z + χ z)) ≤
      ENNReal.ofReal (Real.exp M₀) * ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_add]
    have hle := Real.exp_le_exp.mpr (hχ z)
    calc ‖f z‖ ^ 2 * (Real.exp (-2 * φ z) * Real.exp (χ z))
        ≤ ‖f z‖ ^ 2 * (Real.exp (-2 * φ z) * Real.exp M₀) := by gcongr
      _ = Real.exp M₀ * (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) := by ring
  calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z + χ z))
      ≤ ENNReal.ofReal (Real.exp M₀) *
          ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) :=
        (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- The function `z ↦ e^{2ερ(z)}` is smooth when `ρ` is. -/
private lemma contDiff_exp_two_mul {ε : ℝ} {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (Real.exp (2 * ε * ρ z) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hρ_cd))

/-- Chain rule for `∂̄ e^{2ερ} = 2ε (∂̄ ρ) e^{2ερ}`. -/
private lemma dbar_exp_two_mul {ε : ℝ} {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (z : ℂ) :
    dbar (fun w ↦ (Real.exp (2 * ε * ρ w) : ℂ)) z =
      2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (Real.exp (2 * ε * ρ z) : ℂ) := by
  have h1 : (fun w ↦ (Real.exp (2 * ε * ρ w) : ℂ)) =
      fun w ↦ Complex.exp ((2 * ε : ℂ) * BOC.cplx ρ w) := by
    ext w; rw [BOC.cplx, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h1, dbar_eq_boc_dbar, BOC.dbar_cexp, BOC.dbar_const_mul]
  · simp only [BOC.cplx, ← dbar_eq_boc_dbar]
    rw [show (2 : ℂ) * ↑ε * ↑(ρ z) = ↑(2 * ε * ρ z) by push_cast; ring, ← Complex.ofReal_exp]
    ring
  · exact (BOC.contDiffAt_cplx hρ_cd.contDiffAt).differentiableAt (by simp)
  · exact (contDiff_const.mul (BOC.contDiff_cplx hρ_cd)).differentiable (by simp) z

/-- The coefficient `z ↦ 2ε (∂̄ ρ)(z) e^{2ερ(z)}` is continuous. -/
private lemma continuous_dbar_mul_exp {ε : ℝ} {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    Continuous fun z ↦ 2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (Real.exp (2 * ε * ρ z) : ℂ) := by
  have hd : Continuous fun z ↦ dbar (BOC.cplx ρ) z := by
    simp_rw [dbar_eq_boc_dbar]
    exact continuousOn_univ.mp
      (BOC.continuousOn_dbar isOpen_univ ((BOC.contDiff_cplx hρ_cd).contDiffOn.of_le (by simp)))
  exact (continuous_const.mul hd).mul (contDiff_exp_two_mul hρ_cd).continuous

/-- Local integrability of the right-hand side `g e^{2ερ} + 2ε (∂̄ρ) (u e^{2ερ})` of the twisted
`∂̄`-equation. -/
private lemma locallyIntegrableOn_twisted_rhs {ε : ℝ} {ρ : ℂ → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) {g u : ℂ → ℂ} (hu_sol : IsWeakDbarSol univ u g) :
    LocallyIntegrableOn (fun z ↦ g z * (Real.exp (2 * ε * ρ z) : ℂ) +
      2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (u z * (Real.exp (2 * ε * ρ z) : ℂ))) univ := by
  have hExp_cd := contDiff_exp_two_mul (ε := ε) hρ_cd
  have h1 : LocallyIntegrableOn (fun z ↦ g z * (Real.exp (2 * ε * ρ z) : ℂ)) univ :=
    LocallyIntegrableOn.mul_continuousOn hu_sol.2.1 hExp_cd.continuous.continuousOn
      isClosed_univ.isLocallyClosed
  have h2 : LocallyIntegrableOn (fun z ↦ 2 * (ε : ℂ) * dbar (BOC.cplx ρ) z *
      (u z * (Real.exp (2 * ε * ρ z) : ℂ))) univ := by
    have heq : (fun z ↦ 2 * (ε : ℂ) * dbar (BOC.cplx ρ) z *
        (u z * (Real.exp (2 * ε * ρ z) : ℂ))) =
        fun z ↦ u z * (2 * (ε : ℂ) * dbar (BOC.cplx ρ) z *
          (Real.exp (2 * ε * ρ z) : ℂ)) := by ext z; ring
    rw [heq]
    exact LocallyIntegrableOn.mul_continuousOn hu_sol.1
      (continuous_dbar_mul_exp hρ_cd).continuousOn isClosed_univ.isLocallyClosed
  exact h1.add h2

/-- If `∂̄ u = g` weakly, then `∂̄ (u e^{2ερ}) = g e^{2ερ} + 2ε (∂̄ρ) (u e^{2ερ})` weakly. -/
private lemma isWeakDbarSol_mul_exp {ε : ℝ} {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    {g u : ℂ → ℂ} (hu_sol : IsWeakDbarSol univ u g) :
    IsWeakDbarSol univ (fun z ↦ u z * (Real.exp (2 * ε * ρ z) : ℂ))
      (fun z ↦ g z * (Real.exp (2 * ε * ρ z) : ℂ) +
        2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (u z * (Real.exp (2 * ε * ρ z) : ℂ))) := by
  have hExp_cd := contDiff_exp_two_mul (ε := ε) hρ_cd
  have hc1 := continuous_dbar_mul_exp (ε := ε) hρ_cd
  have hv_loc : LocallyIntegrableOn (fun z ↦ u z * (Real.exp (2 * ε * ρ z) : ℂ)) univ :=
    LocallyIntegrableOn.mul_continuousOn hu_sol.1 hExp_cd.continuous.continuousOn
      isClosed_univ.isLocallyClosed
  refine ⟨hv_loc, locallyIntegrableOn_twisted_rhs hρ_cd hu_sol, fun α hα hαc _ ↦ ?_⟩
  let v : ℂ → ℂ := fun z ↦ u z * (Real.exp (2 * ε * ρ z) : ℂ)
  let αt : ℂ → ℂ := fun z ↦ (Real.exp (2 * ε * ρ z) : ℂ) * α z
  have hweak := hu_sol.2.2 αt (hExp_cd.mul hα) hαc.mul_left (subset_univ _)
  have hd_αt : ∀ z, dbar αt z = (Real.exp (2 * ε * ρ z) : ℂ) * dbar α z +
      2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (Real.exp (2 * ε * ρ z) : ℂ) * α z := fun z ↦ by
    rw [dbar_eq_boc_dbar, BOC.dbar_mul (hExp_cd.differentiable (by simp) z)
      (hα.differentiable (by simp) z), ← dbar_eq_boc_dbar, ← dbar_eq_boc_dbar,
      dbar_exp_two_mul hρ_cd z]
    ring
  have hα1 := BOC.contDiff_one_of_top hα
  have hi_v : Integrable fun z ↦ v z * dbar α z :=
    BOC.integrable_mul_dbar_of_locallyIntegrableOn hv_loc hα1 hαc (subset_univ _)
  have hi_u2 : Integrable fun z ↦
      u z * (2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (Real.exp (2 * ε * ρ z) : ℂ) * α z) :=
    BOC.integrable_mul_of_locallyIntegrableOn hu_sol.1 (hc1.mul hα1.continuous)
      hαc.mul_left (tsupport_mul_subset_right.trans (subset_univ _))
  have hi_g : Integrable fun z ↦ (g z * (Real.exp (2 * ε * ρ z) : ℂ)) * α z :=
    BOC.integrable_mul_of_locallyIntegrableOn
      (LocallyIntegrableOn.mul_continuousOn hu_sol.2.1 hExp_cd.continuous.continuousOn
        isClosed_univ.isLocallyClosed)
      hα1.continuous hαc (subset_univ _)
  have hi_u2' : Integrable fun z ↦ (2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * v z) * α z :=
    hi_u2.congr (.of_forall fun z ↦ by simp only [v]; ring)
  have heq1 : (fun z ↦ u z * dbar αt z) =
      fun z ↦ v z * dbar α z + (2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * v z) * α z := by
    ext z; rw [hd_αt z]; simp only [v]; ring
  have heq2 : (fun z ↦ g z * αt z) = fun z ↦ (g z * (Real.exp (2 * ε * ρ z) : ℂ)) * α z := by
    ext z; simp only [αt]; ring
  have heq3 : (fun z ↦ (g z * (Real.exp (2 * ε * ρ z) : ℂ) +
        2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * v z) * α z) =
      fun z ↦ (g z * (Real.exp (2 * ε * ρ z) : ℂ)) * α z +
        (2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * v z) * α z := by
    ext z; ring
  rw [heq1, heq2, integral_add hi_v hi_u2'] at hweak
  rw [heq3, integral_add hi_g hi_u2']
  linear_combination hweak

/-- The Laplacian of `ψ = 2φ + 2ερ` is bounded below by `m`, when `ε ≤ 2m/(B₀+1)`,
`Δφ ≥ m` and `Δρ ≥ -B₀/4`. -/
private lemma lap_two_phi_add_ge {m B₀ ε : ℝ} (hm : 0 < m) (hB₀ : 0 ≤ B₀) (hε : 0 < ε)
    (hε_B : ε ≤ 2 * m / (B₀ + 1)) {φ ρ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_lap : ∀ z, m ≤ paperLap φ z) (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hlap_ρ : ∀ z, -B₀ / 4 ≤ paperLap ρ z) (z : ℂ) :
    m ≤ BOC.lap (fun w ↦ 2 * φ w + 2 * ε * ρ w) z := by
  have h1 : ContDiffAt ℝ 2 (fun w ↦ 2 * φ w) z := (contDiff_const.mul hφ).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun w ↦ 2 * ε * ρ w) z :=
    (contDiff_const.mul (hρ_cd.of_le (by simp))).contDiffAt
  rw [BOC.lap_add h1 h2, BOC.lap_const_mul 2 hφ.contDiffAt,
    BOC.lap_const_mul (2 * ε) (hρ_cd.of_le (by simp)).contDiffAt,
    ← paperLap_eq_boc_lap, ← paperLap_eq_boc_lap]
  have hεB : ε * B₀ ≤ 2 * m := calc
    ε * B₀ ≤ (2 * m / (B₀ + 1)) * B₀ := by gcongr
    _ ≤ (2 * m / (B₀ + 1)) * (B₀ + 1) := by gcongr; linarith
    _ = 2 * m := div_mul_cancel₀ _ (by linarith)
  nlinarith [hφ_lap z, hlap_ρ z, hε.le, hεB]

/-- Pointwise bound `‖FN‖² e^{-ψ}/m ≤ (2/m)‖g‖² e^{-2φ+2ερ} + (2ε²/m)‖u‖² e^{-2φ+2ερ}` for the
twisted right-hand side `FN = g e^{2ερ} + 2ε (∂̄ρ) (u e^{2ερ})`, with `ψ = 2φ + 2ερ`. -/
private lemma twisted_rhs_pointwise_bound {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    {φ ρ : ℂ → ℝ} {g u : ℂ → ℂ} (hdbar_ρ : ∀ z, ‖dbar (BOC.cplx ρ) z‖ ≤ 1 / 2) (z : ℂ) :
    ENNReal.ofReal (‖g z * (Real.exp (2 * ε * ρ z) : ℂ) +
        2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (u z * (Real.exp (2 * ε * ρ z) : ℂ))‖ ^ 2 *
        Real.exp (-(2 * φ z + 2 * ε * ρ z)) / m) ≤
      ENNReal.ofReal (2 / m) * ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) +
      ENNReal.ofReal (2 * ε ^ 2 / m) *
        ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set a : ℂ := g z * (Real.exp (2 * ε * ρ z) : ℂ) with ha
  set b : ℂ := 2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * (u z * (Real.exp (2 * ε * ρ z) : ℂ)) with hb
  have hsq : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans h2
  have hterm1 : ‖a‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z)) =
      ‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z) := by
    rw [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2; ring
  have hterm2 : ‖b‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z)) ≤
      ε ^ 2 * (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) := by
    simp only [hb, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hd1 : 2 * ε * ‖dbar (BOC.cplx ρ) z‖ ≤ ε := by nlinarith [hdbar_ρ z, hε.le]
    have hsq' : (2 * ε * ‖dbar (BOC.cplx ρ) z‖) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd1 2
    calc (2 * ε * ‖dbar (BOC.cplx ρ) z‖ * (‖u z‖ * Real.exp (2 * ε * ρ z))) ^ 2 *
          Real.exp (-(2 * φ z + 2 * ε * ρ z))
        = (2 * ε * ‖dbar (BOC.cplx ρ) z‖) ^ 2 * (‖u z‖ ^ 2 * (Real.exp (2 * ε * ρ z) ^ 2 *
            Real.exp (-(2 * φ z + 2 * ε * ρ z)))) := by ring
      _ ≤ ε ^ 2 * (‖u z‖ ^ 2 * (Real.exp (2 * ε * ρ z) ^ 2 *
            Real.exp (-(2 * φ z + 2 * ε * ρ z)))) := by gcongr
      _ = ε ^ 2 * (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) := by
          congr 2; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  calc ‖a + b‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z)) / m
      ≤ (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) * Real.exp (-(2 * φ z + 2 * ε * ρ z)) / m := by gcongr
    _ = 2 / m * (‖a‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) +
          2 / m * (‖b‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) := by ring
    _ ≤ 2 / m * (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) +
          2 / m * (ε ^ 2 * (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) := by
        rw [hterm1]; gcongr
    _ = _ := by ring

/-- Passing from the weight `e^{-ψ}`, `ψ = 2φ + 2ερ`, back to `e^{-2φ}` costs a factor
`e^{2εM₀}` when `0 ≤ ρ ≤ M₀`. -/
private lemma lintegral_exp_neg_two_phi_lt_top {ε M₀ : ℝ} (hε : 0 < ε) {φ ρ : ℂ → ℝ}
    (hρ_bounds : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ M₀) {w : ℂ → ℂ}
    (hW_int : ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) < ∞) :
    ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ := by
  have hpt : ∀ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
      ENNReal.ofReal (Real.exp (2 * ε * M₀)) *
        ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) := fun z ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : Real.exp (-2 * φ z) ≤
        Real.exp (2 * ε * M₀) * Real.exp (-(2 * φ z + 2 * ε * ρ z)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [(hρ_bounds z).2, hε.le])
    calc ‖w z‖ ^ 2 * Real.exp (-2 * φ z)
        ≤ ‖w z‖ ^ 2 * (Real.exp (2 * ε * M₀) * Real.exp (-(2 * φ z + 2 * ε * ρ z))) := by gcongr
      _ = Real.exp (2 * ε * M₀) * (‖w z‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) := by ring
  exact (lintegral_mono hpt).trans_lt (by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_int)

/-- `L²(e^{-2φ})`-integrability of `u e^{2ερ}` from that of `u`, when `0 ≤ ρ ≤ M₀`. -/
private lemma lintegral_mul_exp_two_mul_lt_top {ε M₀ : ℝ} {φ ρ : ℂ → ℝ} {u : ℂ → ℂ}
    (hρ_bounds : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ M₀) (hε : 0 < ε)
    (hu_int : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞) :
    ∫⁻ z, ENNReal.ofReal
      (‖u z * (Real.exp (2 * ε * ρ z) : ℂ)‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ := by
  have heq : (fun z ↦ ENNReal.ofReal (‖u z * (Real.exp (2 * ε * ρ z) : ℂ)‖ ^ 2 *
        Real.exp (-2 * φ z))) =
      fun z ↦ ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 4 * ε * ρ z)) := by
    ext z; congr 1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, ← Real.exp_natCast_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact lintegral_mul_exp_lt_top (M₀ := 4 * ε * M₀) hu_int
    fun z ↦ by gcongr; exact (hρ_bounds z).2

/-- Measurability of `z ↦ (2/m) ‖g z‖² e^{-2φ + 2ερ}`. -/
private lemma aemeasurable_const_mul_gN {m ε : ℝ} {φ ρ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) {g : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume) :
    AEMeasurable
      (fun z ↦ ENNReal.ofReal (2 / m) *
        ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) volume := by
  refine AEMeasurable.const_mul (ENNReal.continuous_ofReal.measurable.comp_aemeasurable ?_) _
  have hcont_exp : Continuous fun z ↦ Real.exp (-2 * φ z + 2 * ε * ρ z) :=
    Real.continuous_exp.comp
      ((continuous_const.mul hφ.continuous).add (continuous_const.mul hρ_cd.continuous))
  exact (hg_meas.norm.aemeasurable.pow_const 2).mul hcont_exp.measurable.aemeasurable

private lemma delin_berndtsson_hormander {m B₀ ε M₀ : ℝ} (hm : 0 < m) (hB₀ : 0 ≤ B₀)
    (hε : 0 < ε) (hε_B : ε ≤ 2 * m / (B₀ + 1))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_lap : ∀ z, m ≤ paperLap φ z)
    {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_bounds : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ M₀)
    (hdbar_ρ : ∀ z, ‖dbar (BOC.cplx ρ) z‖ ≤ 1 / 2)
    (hlap_ρ : ∀ z, -B₀ / 4 ≤ paperLap ρ z)
    {g u : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞)
    (hu_sol : IsWeakDbarSol univ u g)
    (hu_orth : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0)
    (hu_int : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞) :
    ∃ w : ℂ → ℂ, AEStronglyMeasurable w volume ∧
      ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) ≤
        ENNReal.ofReal (2 / m) *
          (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) +
        ENNReal.ofReal (2 * ε ^ 2 / m) *
          (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) ∧
      ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-(2 * φ z + 2 * ε * ρ z))) < ∞ ∧
      ∫ z, u z * conj (u z * (Real.exp (2 * ε * ρ z) : ℂ) - w z) *
        (Real.exp (-2 * φ z) : ℂ) = 0 := by
  let v : ℂ → ℂ := fun z ↦ u z * (Real.exp (2 * ε * ρ z) : ℂ)
  let FN : ℂ → ℂ := fun z ↦
    g z * (Real.exp (2 * ε * ρ z) : ℂ) + 2 * (ε : ℂ) * dbar (BOC.cplx ρ) z * v z
  have hv_sol : IsWeakDbarSol univ v FN := isWeakDbarSol_mul_exp hρ_cd hu_sol
  have hFN_loc : LocallyIntegrableOn FN univ := locallyIntegrableOn_twisted_rhs hρ_cd hu_sol
  have hv_loc : LocallyIntegrableOn v univ := hv_sol.1
  let ψN : ℂ → ℝ := fun z ↦ 2 * φ z + 2 * ε * ρ z
  have hψN_cd : ContDiffOn ℝ 2 ψN univ :=
    ((contDiff_const.mul hφ).add (contDiff_const.mul (hρ_cd.of_le (by simp)))).contDiffOn
  have hψN_lap : ∀ z ∈ univ, m ≤ BOC.lap ψN z := fun z _ ↦
    lap_two_phi_add_ge hm hB₀ hε hε_B hφ hφ_lap hρ_cd hlap_ρ z
  have hJN_fin : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) < ∞ :=
    lintegral_mul_exp_lt_top (M₀ := 2 * ε * M₀) hu_int
      fun z ↦ by gcongr; exact (hρ_bounds z).2
  have hgN_fin : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) < ∞ :=
    lintegral_mul_exp_lt_top (M₀ := 2 * ε * M₀) hg_int
      fun z ↦ by gcongr; exact (hρ_bounds z).2
  have hFN_pt : ∀ z, ENNReal.ofReal (‖FN z‖ ^ 2 * Real.exp (-ψN z) / m) ≤
      ENNReal.ofReal (2 / m) * ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) +
      ENNReal.ofReal (2 * ε ^ 2 / m) *
        ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) := fun z ↦
    twisted_rhs_pointwise_bound hm hε hdbar_ρ z
  have hmeas_gN := aemeasurable_const_mul_gN (m := m) (ε := ε) hφ hρ_cd hg_meas
  have hFN_meas : AEStronglyMeasurable FN (volume.restrict univ) := hFN_loc.aestronglyMeasurable
  have hFN_int : ∫⁻ z in univ, ENNReal.ofReal (‖FN z‖ ^ 2 * Real.exp (-ψN z) / m) < ∞ := by
    rw [Measure.restrict_univ]
    have h1 := lintegral_mono (μ := volume) hFN_pt
    rw [lintegral_add_left' hmeas_gN,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    exact h1.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgN_fin,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJN_fin⟩)
  obtain ⟨w, hw_bound, hw_sol⟩ := BOC.hormander isOpen_univ hψN_cd continuousOn_const
    (fun _ _ ↦ hm) hψN_lap hFN_meas hFN_int
  rw [Measure.restrict_univ] at hw_bound
  have hw_meas : AEStronglyMeasurable w volume :=
    hw_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  have hv_meas : AEStronglyMeasurable v volume :=
    hv_loc.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  have hvw_sol : BOC.IsWeakDbarSol univ (v - w) 0 := by
    simpa only [sub_self] using
      BOC.IsWeakDbarSol.sub ((isWeakDbarSol_iff_boc _ _ _).mp hv_sol) hw_sol
  obtain ⟨H, hH_diff, hH_ae⟩ := BOC.IsWeakDbarSol.exists_holomorphic isOpen_univ hvw_sol
  rw [Measure.restrict_univ] at hH_ae
  have hW_int : ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-ψN z)) < ∞ :=
    hw_bound.trans_lt (by simpa only [Measure.restrict_univ] using hFN_int)
  have hw_L2 : ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ :=
    lintegral_exp_neg_two_phi_lt_top hε hρ_bounds hW_int
  have hv_L2 : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ :=
    lintegral_mul_exp_two_mul_lt_top hρ_bounds hε hu_int
  have hv_lp := (memLp_two_mul_exp_iff hφ.continuous hv_meas).mpr hv_L2
  have hw_lp := (memLp_two_mul_exp_iff hφ.continuous hw_meas).mpr hw_L2
  have hH_mem : MemFock φ 2 H := by
    refine ⟨differentiableOn_univ.mp hH_diff, ?_⟩
    have hae : (fun z ↦ H z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
        (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) - (fun z ↦ w z * (Real.exp (-φ z) : ℂ)) := by
      filter_upwards [hH_ae] with z hz
      simp only [Pi.sub_apply] at hz ⊢; rw [← hz]; ring
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
    rw [eLpNorm_congr_ae hae]
    exact (hv_lp.sub hw_lp).eLpNorm_lt_top
  have horth_vw : ∫ z, u z * conj (v z - w z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
    refine (integral_congr_ae ?_).trans (hu_orth H hH_mem)
    filter_upwards [hH_ae] with z hz; rw [← hz]; rfl
  have hW_le : ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-ψN z)) ≤
      ENNReal.ofReal (2 / m) *
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) +
      ENNReal.ofReal (2 * ε ^ 2 / m) *
        (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) := by
    have h1 := hw_bound.trans (lintegral_mono hFN_pt)
    rw [lintegral_add_left' hmeas_gN,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    exact h1
  exact ⟨w, hw_meas, hW_le, hW_int, horth_vw⟩

/-- Conjugation preserves `L²`-membership of `u e^{-α}`. -/
private lemma memLp_conj_mul_exp {α : ℂ → ℝ} (hα : Continuous α) {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u volume)
    (hlp : MemLp (fun z ↦ u z * (Real.exp (-α z) : ℂ)) 2 volume) :
    MemLp (fun z ↦ conj (u z * (Real.exp (-α z) : ℂ))) 2 volume := by
  have hconj_meas : AEStronglyMeasurable (fun z ↦ conj (u z * (Real.exp (-α z) : ℂ))) volume :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (by simpa only [neg_one_mul] using aeStronglyMeasurable_mul_exp hα hu_meas (-1))
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_mono hconj_meas fun z ↦ (Complex.norm_conj _).le).trans_lt hlp.eLpNorm_lt_top)

/-- If `u e^{-α} ∈ L²` then `‖u‖² e^{-2α}` is integrable. -/
private lemma integrable_norm_sq_mul_exp {α : ℂ → ℝ} (hα : Continuous α) {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u volume)
    (hlp : MemLp (fun z ↦ u z * (Real.exp (-α z) : ℂ)) 2 volume) :
    Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-2 * α z) := by
  have hi := Complex.reCLM.integrable_comp
    (hlp.integrable_mul (memLp_conj_mul_exp hα hu_meas hlp))
  refine hi.congr (ae_of_all _ fun z ↦ ?_)
  simp only [Complex.reCLM_apply, Pi.mul_apply, map_mul, Complex.conj_ofReal]
  rw [show u z * ↑(Real.exp (-α z)) * (conj (u z) * ↑(Real.exp (-α z))) =
      (u z * conj (u z)) * ↑(Real.exp (-α z) * Real.exp (-α z)) by push_cast; ring,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Real.exp_add, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  congr 2; ring

/-- The squared `L²` norm of the class of `u e^{-α}` is the weighted integral of `‖u‖²`. -/
private lemma norm_sq_toLp_eq {α : ℂ → ℝ} (hα : Continuous α) {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u volume)
    (hlp : MemLp (fun z ↦ u z * (Real.exp (-α z) : ℂ)) 2 volume) :
    ‖hlp.toLp‖ ^ 2 = (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * α z))).toReal := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow, eLpNorm_two_sq_eq_lintegral hα hu_meas]

/-- Pointwise algebra: the orthogonality integrand splits as `‖u‖² e^{-2(φ-ερ)}` minus a
conjugated product of the two `L²` functions `w e^{-(φ+ερ)}` and `conj (u e^{-(φ-ερ)})`. -/
private lemma orth_integrand_eq {φ ρ : ℂ → ℝ} {ε : ℝ} {u w : ℂ → ℂ} (z : ℂ) :
    u z * conj (u z * (Real.exp (2 * ε * ρ z) : ℂ) - w z) * (Real.exp (-2 * φ z) : ℂ) =
      ((‖u z‖ ^ 2 * Real.exp (-2 * (φ z - ε * ρ z)) : ℝ) : ℂ) -
        conj (w z * (Real.exp (-(φ z + ε * ρ z)) : ℂ) *
          conj (u z * (Real.exp (-(φ z - ε * ρ z)) : ℂ))) := by
  simp only [map_sub, map_mul, Complex.conj_ofReal, conj_conj]
  have h1 : (Real.exp (2 * ε * ρ z) : ℂ) * (Real.exp (-2 * φ z) : ℂ) =
      (Real.exp (-2 * (φ z - ε * ρ z)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; ring_nf
  have h2 : (Real.exp (-(φ z + ε * ρ z)) : ℂ) * (Real.exp (-(φ z - ε * ρ z)) : ℂ) =
      (Real.exp (-2 * φ z) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; ring_nf
  calc u z * (conj (u z) * ↑(Real.exp (2 * ε * ρ z)) - conj (w z)) * ↑(Real.exp (-2 * φ z))
      = (u z * conj (u z)) * (↑(Real.exp (2 * ε * ρ z)) * ↑(Real.exp (-2 * φ z))) -
          u z * conj (w z) * (↑(Real.exp (-(φ z + ε * ρ z))) *
            ↑(Real.exp (-(φ z - ε * ρ z)))) := by
        rw [h2]; ring
    _ = ↑(‖u z‖ ^ 2 * Real.exp (-2 * (φ z - ε * ρ z))) -
          conj (w z) * ↑(Real.exp (-(φ z + ε * ρ z))) *
            (u z * ↑(Real.exp (-(φ z - ε * ρ z)))) := by
        rw [Complex.mul_conj', h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul]; ring

/-- Orthogonality of `u` to the Fock space against `u e^{2ερ} - w` gives `‖U₁‖² = Re ⟨U₁, W₁⟩`
for the `L²` classes `U₁ = u e^{-(φ-ερ)}`, `W₁ = w e^{-(φ+ερ)}`. -/
private lemma norm_sq_eq_re_inner {φ ρ : ℂ → ℝ} {ε : ℝ} (hφ : Continuous φ)
    (hρ : Continuous ρ) {u w : ℂ → ℂ} (hu_meas : AEStronglyMeasurable u volume)
    (hU : MemLp (fun z ↦ u z * (Real.exp (-(φ z - ε * ρ z)) : ℂ)) 2 volume)
    (hW : MemLp (fun z ↦ w z * (Real.exp (-(φ z + ε * ρ z)) : ℂ)) 2 volume)
    (horth : ∫ z, u z * conj (u z * (Real.exp (2 * ε * ρ z) : ℂ) - w z) *
      (Real.exp (-2 * φ z) : ℂ) = 0) :
    ‖hU.toLp‖ ^ 2 = (conj (inner ℂ hU.toLp hW.toLp)).re := by
  have hφm : Continuous fun z ↦ φ z - ε * ρ z := hφ.sub (hρ.const_mul ε)
  have hconj := memLp_conj_mul_exp hφm hu_meas hU
  have hi_real := integrable_norm_sq_mul_exp hφm hu_meas hU
  have hi_J : Integrable fun z ↦ ((‖u z‖ ^ 2 * Real.exp (-2 * (φ z - ε * ρ z)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integrable_comp hi_real
  have hinner_eq : ∫ z, conj (w z * (Real.exp (-(φ z + ε * ρ z)) : ℂ) *
      conj (u z * (Real.exp (-(φ z - ε * ρ z)) : ℂ))) = conj (inner ℂ hU.toLp hW.toLp) := by
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp, hW.coeFn_toLp] with z hzU hzW
    rw [hzU, hzW, RCLike.inner_apply', mul_comm]
  rw [← hinner_eq, norm_sq_toLp_eq hφm hu_meas hU]
  have hsub := congrArg Complex.re horth
  have hi_conj : Integrable fun z ↦ conj (w z * (Real.exp (-(φ z + ε * ρ z)) : ℂ) *
      conj (u z * (Real.exp (-(φ z - ε * ρ z)) : ℂ))) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (hW.integrable_mul hconj)).congr (.of_forall fun _ ↦ rfl)
  simp_rw [orth_integrand_eq (φ := φ) (ρ := ρ) (ε := ε)] at hsub
  rw [integral_sub hi_J hi_conj, Complex.sub_re, integral_complex_ofReal,
    Complex.ofReal_re, Complex.zero_re] at hsub
  have hreal : (∫ z, ‖u z‖ ^ 2 * Real.exp (-2 * (φ z - ε * ρ z))) =
      (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * (φ z - ε * ρ z)))).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi_real (.of_forall fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  linarith

/-- Cauchy–Schwarz step: `‖U₁‖² ≤ ‖W₁‖²` from `‖U₁‖² = Re ⟨U₁, W₁⟩`. -/
private lemma norm_sq_le_of_eq_re_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U W : H} (h : ‖U‖ ^ 2 = (conj (inner ℂ U W)).re) : ‖U‖ ^ 2 ≤ ‖W‖ ^ 2 := by
  rcases eq_or_lt_of_le (norm_nonneg U) with h0 | hpos
  · simp [← h0]
  · have hcs : ‖U‖ ^ 2 ≤ ‖U‖ * ‖W‖ := calc
      ‖U‖ ^ 2 = (conj (inner ℂ U W)).re := h
      _ ≤ ‖conj (inner ℂ U W)‖ := Complex.re_le_norm _
      _ = ‖inner ℂ U W‖ := Complex.norm_conj _
      _ ≤ ‖U‖ * ‖W‖ := norm_inner_le_norm U W
    exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left (by nlinarith) hpos) 2

/-- On the support `ball ζ₀ r₀` of `g`, the weight `e^{2ερ}` is at most `e^{2ε(1+r₀)}`. -/
private lemma lintegral_gN_le {ε r₀ : ℝ} (hε : 0 < ε) {φ ρ : ℂ → ℝ} {ζ₀ : ℂ}
    (hρ_le_F : ∀ z, ρ z ≤ Real.sqrt (1 + ‖z - ζ₀‖ ^ 2)) {g : ℂ → ℂ}
    (hg_supp : ∀ z ∉ ball ζ₀ r₀, g z = 0) :
    ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) ≤
      ENNReal.ofReal (Real.exp (2 * ε * (1 + r₀))) *
        ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ ball ζ₀ r₀
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist : ‖z - ζ₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hz
    have hF_le : Real.sqrt (1 + ‖z - ζ₀‖ ^ 2) ≤ 1 + r₀ := by
      have h1 : 1 + ‖z - ζ₀‖ ^ 2 ≤ (1 + r₀) ^ 2 := by nlinarith [norm_nonneg (z - ζ₀)]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith [norm_nonneg (z - ζ₀)]))
    have hle : Real.exp (2 * ε * ρ z) ≤ Real.exp (2 * ε * (1 + r₀)) :=
      Real.exp_le_exp.mpr (by gcongr; exact (hρ_le_F z).trans hF_le)
    rw [Real.exp_add]
    calc ‖g z‖ ^ 2 * (Real.exp (-2 * φ z) * Real.exp (2 * ε * ρ z))
        ≤ ‖g z‖ ^ 2 * (Real.exp (-2 * φ z) * Real.exp (2 * ε * (1 + r₀))) := by gcongr
      _ = Real.exp (2 * ε * (1 + r₀)) * (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by ring
  · simp [hg_supp z hz]

private lemma delin_berndtsson_of_trunc {m r₀ B₀ ε C M₀ : ℝ} (hm : 0 < m) (hB₀ : 0 ≤ B₀)
    (hε : 0 < ε) (hε_B : ε ≤ 2 * m / (B₀ + 1)) (hε_m : ε ≤ Real.sqrt m / 2)
    (hC_eq : C = (4 / m) * Real.exp (2 * ε * (1 + r₀)))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_lap : ∀ z, m ≤ paperLap φ z)
    (ζ₀ : ℂ) {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_bounds : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ M₀)
    (hρ_le_F : ∀ z, ρ z ≤ Real.sqrt (1 + ‖z - ζ₀‖ ^ 2))
    (hdbar_ρ : ∀ z, ‖dbar (BOC.cplx ρ) z‖ ≤ 1 / 2)
    (hlap_ρ : ∀ z, -B₀ / 4 ≤ paperLap ρ z)
    {g u : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_supp : ∀ z ∉ ball ζ₀ r₀, g z = 0)
    (hg_int : (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞)
    (hu_sol : IsWeakDbarSol univ u g)
    (hu_orth : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0)
    (hu_int : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞) :
    ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) ≤
      ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  have hC : 0 < C := by rw [hC_eq]; positivity
  obtain ⟨w, hw_meas, hW_le, hW_int, horth_vw⟩ := delin_berndtsson_hormander hm hB₀ hε hε_B
    hφ hφ_lap hρ_cd hρ_bounds hdbar_ρ hlap_ρ hg_meas hg_int hu_sol hu_orth hu_int
  have hJN_fin : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z)) < ∞ :=
    lintegral_mul_exp_lt_top (M₀ := 2 * ε * M₀) hu_int
      fun z ↦ by gcongr; exact (hρ_bounds z).2
  let ψN : ℂ → ℝ := fun z ↦ 2 * φ z + 2 * ε * ρ z
  have hφm_cont : Continuous fun z ↦ φ z - ε * ρ z :=
    hφ.continuous.sub (hρ_cd.continuous.const_mul ε)
  have hφp_cont : Continuous fun z ↦ φ z + ε * ρ z :=
    hφ.continuous.add (hρ_cd.continuous.const_mul ε)
  have hu_meas' : AEStronglyMeasurable u volume :=
    hu_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  have hU₁_lp : MemLp (fun z ↦ u z * (Real.exp (-(φ z - ε * ρ z)) : ℂ)) 2 volume :=
    (memLp_two_mul_exp_iff hφm_cont hu_meas').mpr (by
      simpa only [show ∀ z, -2 * (φ z - ε * ρ z) = -2 * φ z + 2 * ε * ρ z by intro; ring]
        using hJN_fin)
  have hW₁_lp : MemLp (fun z ↦ w z * (Real.exp (-(φ z + ε * ρ z)) : ℂ)) 2 volume :=
    (memLp_two_mul_exp_iff hφp_cont hw_meas).mpr (by
      simpa only [show ∀ z, -2 * (φ z + ε * ρ z) = -(2 * φ z + 2 * ε * ρ z) by
        intro; ring] using hW_int)
  have hU₁_norm_sq : ‖hU₁_lp.toLp‖ ^ 2 =
      (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))).toReal := by
    rw [norm_sq_toLp_eq hφm_cont hu_meas' hU₁_lp]
    congr 1; refine lintegral_congr fun z ↦ ?_
    congr 3; ring
  have hW₁_norm_sq : ‖hW₁_lp.toLp‖ ^ 2 =
      (∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-ψN z))).toReal := by
    rw [norm_sq_toLp_eq hφp_cont hw_meas hW₁_lp]
    congr 1; refine lintegral_congr fun z ↦ ?_
    congr 3; simp only [ψN]; ring
  have hU₁_le_W₁ : ‖hU₁_lp.toLp‖ ^ 2 ≤ ‖hW₁_lp.toLp‖ ^ 2 :=
    norm_sq_le_of_eq_re_inner
      (norm_sq_eq_re_inner hφ.continuous hρ_cd.continuous hu_meas' hU₁_lp hW₁_lp horth_vw)
  have hgN_le := lintegral_gN_le (r₀ := r₀) (φ := φ) hε hρ_le_F hg_supp
  have hW₁_le : ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 * Real.exp (-ψN z)) ≤
      ENNReal.ofReal (2 / m * Real.exp (2 * ε * (1 + r₀))) *
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) +
      ENNReal.ofReal (2 * ε ^ 2 / m) *
        (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))) := by
    refine hW_le.trans (add_le_add ?_ le_rfl)
    calc ENNReal.ofReal (2 / m) *
          ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * ρ z))
        ≤ ENNReal.ofReal (2 / m) * (ENNReal.ofReal (Real.exp (2 * ε * (1 + r₀))) *
            ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) := by gcongr
      _ = ENNReal.ofReal (2 / m * Real.exp (2 * ε * (1 + r₀))) *
            ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hW₁_real : ‖hW₁_lp.toLp‖ ^ 2 ≤
      2 / m * Real.exp (2 * ε * (1 + r₀)) *
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))).toReal +
      2 * ε ^ 2 / m * ‖hU₁_lp.toLp‖ ^ 2 := by
    rw [hW₁_norm_sq, hU₁_norm_sq]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_int.ne,
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJN_fin.ne⟩) hW₁_le
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_int.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJN_fin.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hε_sq : 2 * ε ^ 2 / m ≤ 1 / 2 := by
    have hsq : ε ^ 2 ≤ m / 4 := calc
      ε ^ 2 ≤ (Real.sqrt m / 2) ^ 2 := pow_le_pow_left₀ hε.le hε_m 2
      _ = m / 4 := by rw [div_pow, Real.sq_sqrt hm.le]; norm_num
    rw [div_le_iff₀ hm]; linarith
  have hU₁_final : ‖hU₁_lp.toLp‖ ^ 2 ≤
      C * (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))).toReal := by
    have h1 : 2 * ε ^ 2 / m * ‖hU₁_lp.toLp‖ ^ 2 ≤ 1 / 2 * ‖hU₁_lp.toLp‖ ^ 2 := by gcongr
    have hC_eq' : C = 2 * (2 / m * Real.exp (2 * ε * (1 + r₀))) := by rw [hC_eq]; ring
    rw [hC_eq']
    linarith [hU₁_le_W₁, hW₁_real]
  rw [← ENNReal.ofReal_toReal hJN_fin.ne, ← hU₁_norm_sq, ← ENNReal.ofReal_toReal hg_int.ne,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hU₁_final

private lemma delin_berndtsson_step {m M r₀ B₀ ε C : ℝ} (hm : 0 < m) (hB₀ : 0 ≤ B₀)
    (hderiv_β : ∀ s : ℝ, -B₀ ≤ deriv (BOC.cutProfile 0 1) s ∧
      deriv (BOC.cutProfile 0 1) s ≤ 0)
    (hε : 0 < ε) (hε_B : ε ≤ 2 * m / (B₀ + 1)) (hε_m : ε ≤ Real.sqrt m / 2)
    (hC_eq : C = (4 / m) * Real.exp (2 * ε * (1 + r₀)))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_lap : ∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M)
    (ζ₀ : ℂ) {g u : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_supp : ∀ z ∉ ball ζ₀ r₀, g z = 0)
    (hg_int : (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞)
    (hu_sol : IsWeakDbarSol univ u g)
    (hu_orth : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0)
    (hu_int : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞) (N : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * radialTrunc ζ₀ N z)) ≤
      ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  obtain ⟨hρ_cd, hρ_bounds, hρ_le_F, hdbar_ρ, hlap_ρ⟩ :=
    radial_trunc_props ζ₀ B₀ hderiv_β N
  exact delin_berndtsson_of_trunc hm hB₀ hε hε_B hε_m hC_eq hφ (fun z ↦ (hφ_lap z).1)
    ζ₀ hρ_cd hρ_bounds hρ_le_F hdbar_ρ hlap_ρ hg_meas hg_supp hg_int hu_sol hu_orth hu_int

/-- Subtracting the Fock-space projection from a weak solution `u₀` of `∂̄u = g` gives a weak
solution `u` orthogonal to the Fock space, with finite weighted `L²` norm. -/
private lemma exists_orthogonal_solution {φ : ℂ → ℝ} {m M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbw : IsBoundedLapWeight φ (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap φ z)) m M)
    {g u₀ : ℂ → ℂ}
    (hu₀_sol : IsWeakDbarSol univ u₀ g)
    (hu₀_int : ∫⁻ z, ENNReal.ofReal (‖u₀ z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
      (∀ f : ℂ → ℂ, MemFock φ 2 f →
        ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ := by
  have hu₀_meas : AEStronglyMeasurable u₀ volume :=
    hu₀_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  have hu₀_lp : MemLp (fun z ↦ u₀ z * (Real.exp (-φ z) : ℂ)) 2 volume :=
    (memLp_two_mul_exp_iff hφ.continuous hu₀_meas).mpr hu₀_int
  let U₀ : Lp ℂ 2 volume := hu₀_lp.toLp
  let S : Submodule ℂ (Lp ℂ 2 volume) := fockSubspace φ
  have : CompleteSpace S := (isClosed_fockSubspace hbw).completeSpace_coe
  let P : S := S.orthogonalProjectionOnto U₀
  obtain ⟨p₀, hp₀_mem, hp₀_ae⟩ := P.2
  let u : ℂ → ℂ := u₀ - p₀
  have hu_sol : IsWeakDbarSol univ u g :=
    (isWeakDbarSol_iff_boc univ u g).mpr (by
      simpa only [sub_zero] using BOC.IsWeakDbarSol.sub hu₀_sol
        ((isWeakDbarSol_iff_boc univ p₀ 0).mp (isWeakDbarSol_zero_of_differentiable hp₀_mem.1)))
  have hu_meas : AEStronglyMeasurable u volume :=
    hu₀_meas.sub hp₀_mem.1.continuous.aestronglyMeasurable
  have hu_ae : ((U₀ - (P : Lp ℂ 2 volume) : Lp ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ u z * (Real.exp (-φ z) : ℂ) := by
    filter_upwards [Lp.coeFn_sub U₀ (P : Lp ℂ 2 volume), hu₀_lp.coeFn_toLp, hp₀_ae]
      with z hz h1 h2
    rw [Pi.sub_apply] at hz
    rw [hz, h1, h2]; simp only [Pi.sub_apply, u]; ring
  have hu_orth : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
    intro f hf
    have hf_lp : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume := by
      rw [memLp_two_mul_exp_iff hφ.continuous hf.1.continuous.aestronglyMeasurable,
        ← eLpNorm_two_sq_eq_lintegral hφ.continuous hf.1.continuous.aestronglyMeasurable]
      exact ENNReal.pow_lt_top (by simpa [fockNorm] using hf.2)
    have hP_eq : (P : Lp ℂ 2 volume) = S.starProjection U₀ := rfl
    let F_lp : Lp ℂ 2 volume := hf_lp.toLp
    have horth := (S.mem_orthogonal (U₀ - (P : Lp ℂ 2 volume))).mp
      (by rw [hP_eq]; exact S.sub_starProjection_mem_orthogonal U₀)
      F_lp ⟨f, hf, hf_lp.coeFn_toLp⟩
    rw [L2.inner_def] at horth
    have heq : (fun z ↦ inner ℂ (F_lp z)
        ((U₀ - (P : Lp ℂ 2 volume) : Lp ℂ 2 volume) z)) =ᵐ[volume]
        fun z ↦ u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) := by
      filter_upwards [hf_lp.coeFn_toLp, hu_ae] with z hzF hzu
      rw [hzF, hzu, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
      calc conj (f z) * (Real.exp (-φ z) : ℂ) * (u z * (Real.exp (-φ z) : ℂ))
          = u z * conj (f z) * ((Real.exp (-φ z) * Real.exp (-φ z) : ℝ) : ℂ) := by
            push_cast; ring
        _ = u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) := by
            rw [← Real.exp_add]; congr 3; ring
    rwa [← integral_congr_ae heq]
  have hu_int : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ := by
    rw [← eLpNorm_two_sq_eq_lintegral hφ.continuous hu_meas, ← eLpNorm_congr_ae hu_ae]
    have hnorm_le : ‖U₀ - (P : Lp ℂ 2 volume)‖ ≤ ‖U₀‖ := by
      change ‖U₀ - S.starProjection U₀‖ ≤ ‖U₀‖
      rw [S.starProjection_minimal U₀]
      calc (⨅ x : S, ‖U₀ - (x : Lp ℂ 2 volume)‖) ≤ ‖U₀ - ((0 : S) : Lp ℂ 2 volume)‖ :=
            ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ 0
        _ = ‖U₀‖ := by simp
    have heLp_le : eLpNorm ((U₀ - (P : Lp ℂ 2 volume) : Lp ℂ 2 volume) : ℂ → ℂ) 2 volume ≤
        eLpNorm (U₀ : ℂ → ℂ) 2 volume := by
      rw [← ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_lt_top.ne (Lp.memLp _).eLpNorm_lt_top.ne,
        ← Lp.norm_def, ← Lp.norm_def]
      exact hnorm_le
    exact ENNReal.pow_lt_top (heLp_le.trans_lt (Lp.memLp _).eLpNorm_lt_top)
  exact ⟨u, hu_sol, hu_orth, hu_int⟩

/-- Weighted `L²(e^{-2φ})` exponential decay for the minimal solution of `∂̄u = g` when `g` is
supported in `ball ζ₀ r₀` (Delin–Berndtsson trick via `BOC.hormander`). -/
theorem delin_berndtsson_decay_aux (m M r₀ : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hr₀ : 0 < r₀) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume →
        (∀ z ∉ ball ζ₀ r₀, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
            ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  obtain ⟨B₀, hB₀, hderiv_β⟩ := cutProfile_deriv_bounds
  set ε : ℝ := min (2 * m / (B₀ + 1)) (Real.sqrt m / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  set C : ℝ := (4 / m) * Real.exp (2 * ε * (1 + r₀))
  have _ : 0 < 1 + r₀ := by linarith [hr₀]
  have hC : 0 < C := by positivity
  refine ⟨C, ε, hC, hε, fun φ hφ hφ_lap ζ₀ g hg_meas hg_supp hg_int ↦ ?_⟩
  have hbw := isBoundedLapWeight_of_contDiff hφ hm hmM hφ_lap
  have hψ0_cd : ContDiffOn ℝ 2 (fun z ↦ 2 * φ z) univ := (contDiff_const.mul hφ).contDiffOn
  have hψ0_lap : ∀ z ∈ univ, 2 * m ≤ BOC.lap (fun w ↦ 2 * φ w) z := fun z _ ↦ by
    rw [BOC.lap_const_mul 2 hφ.contDiffAt, ← paperLap_eq_boc_lap]
    linarith [(hφ_lap z).1]
  have hg_int0 : ∫⁻ z in univ,
      ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-(2 * φ z)) / (2 * m)) < ∞ := by
    rw [Measure.restrict_univ]
    have heq : (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-(2 * φ z)) / (2 * m))) =
        fun z ↦ ENNReal.ofReal (2 * m)⁻¹ * ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := by
      ext z; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring_nf
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int
  obtain ⟨u₀, hu₀_bound, hu₀_sol⟩ := BOC.hormander isOpen_univ hψ0_cd continuousOn_const
    (fun _ _ ↦ by positivity) hψ0_lap hg_meas.restrict hg_int0
  rw [Measure.restrict_univ] at hu₀_bound
  have hu₀_int : ∫⁻ z, ENNReal.ofReal (‖u₀ z‖ ^ 2 * Real.exp (-2 * φ z)) < ∞ := by
    have heq : (fun z ↦ ENNReal.ofReal (‖u₀ z‖ ^ 2 * Real.exp (-2 * φ z))) =
        fun z ↦ ENNReal.ofReal (‖u₀ z‖ ^ 2 * Real.exp (-(2 * φ z))) := by
      ext z; ring_nf
    rw [heq]
    exact hu₀_bound.trans_lt (by simpa only [Measure.restrict_univ] using hg_int0)
  obtain ⟨u, hu_sol, hu_orth, hu_int⟩ := exists_orthogonal_solution hφ hbw hu₀_sol hu₀_int
  have hu_meas : AEStronglyMeasurable u volume :=
    hu_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  refine ⟨u, hu_sol, hu_orth, ?_⟩
  let fN : ℕ → ℂ → ℝ≥0∞ := fun N z ↦
    ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * radialTrunc ζ₀ N z))
  have hfN_meas : ∀ N, AEMeasurable (fN N) volume := fun N ↦ by
    refine ENNReal.continuous_ofReal.measurable.comp_aemeasurable ?_
    exact (hu_meas.norm.aemeasurable.pow_const 2).mul
      (Real.continuous_exp.measurable.comp
        ((hφ.continuous.measurable.const_mul (-2)).add
          ((radial_trunc_props ζ₀ B₀ hderiv_β N).1.continuous.measurable.const_mul
            (2 * ε)))).aemeasurable
  have hfN_mono : ∀ᵐ z ∂volume, Monotone fun N ↦ fN N z := ae_of_all _ fun z N M hNM ↦ by
    apply ENNReal.ofReal_le_ofReal
    have hχ_mono : radialTrunc ζ₀ N z ≤ radialTrunc ζ₀ M z :=
      radialChi_mono hNM (Real.sqrt_nonneg _)
    gcongr
  have hpt_dist : ∀ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
      ⨆ N, fN N z := fun z ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (1 + ‖z - ζ₀‖ ^ 2))
    refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
    have hχ_eq : radialTrunc ζ₀ N z = Real.sqrt (1 + ‖z - ζ₀‖ ^ 2) :=
      radialChi_eq_self (Real.sqrt_nonneg _) hN
    have hdist_le : dist z ζ₀ ≤ radialTrunc ζ₀ N z := by
      rw [hχ_eq, dist_eq_norm]
      calc ‖z - ζ₀‖ = Real.sqrt (‖z - ζ₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (1 + ‖z - ζ₀‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    gcongr
  calc ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀))
      ≤ ∫⁻ z, ⨆ N, fN N z := lintegral_mono hpt_dist
    _ = ⨆ N, ∫⁻ z, fN N z := lintegral_iSup' hfN_meas hfN_mono
    _ ≤ ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) :=
        iSup_le (delin_berndtsson_step hm hB₀ hderiv_β hε (min_le_left _ _) (min_le_right _ _)
          rfl hφ hφ_lap ζ₀ hg_meas hg_supp hg_int hu_sol hu_orth hu_int)


end BD
