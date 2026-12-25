/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Comparison.TraceAux

/-!
# M07 — Ramanathan–Steger comparison lemma (Lemma 4)

Hilbert-space frames and dual frames in `𝓕^2_φ`, the biorthogonal family for an interpolating
sequence in `𝓕^2_φ`, finite-dimensional trace comparison for `T = P_I P_S`, and **Lemma 4**
(pp. 256–258): if `I` is interpolating and `S` is uniformly separated sampling for `𝓕^2_φ`, then
`D^+_φ(I) ≤ D^+_φ(S)` and `D^-_φ(I) ≤ D^-_φ(S)`.

See `blueprint/M07_Comparison.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace BD

/-! ### Step 1: Hilbert space `𝓕^2_φ` and weighted reproducing kernels -/

private structure Fock2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) where
  toFun : ℂ → ℂ
  mem : MemFock φ 2 toFun

private lemma Fock2.ext {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {f g : Fock2 hφ} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; congr

private lemma fockNorm2_zero (φ : ℂ → ℝ) : fockNorm φ 2 0 = 0 := by
  simp [fockNorm]

private lemma fockNorm2_add_le (φ : ℂ → ℝ) (f g : ℂ → ℂ) :
    fockNorm φ 2 (f + g) ≤ fockNorm φ 2 f + fockNorm φ 2 g := by
  simp only [fockNorm, ite_eq_right (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  have heq : (fun z ↦ (f + g) z * (Real.exp (-φ z) : ℂ)) =
      (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) + (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) := by
    ext z; simp [add_mul]
  rw [heq]
  exact eLpNorm_add_le (by norm_num)

private lemma fockNorm2_smul (φ : ℂ → ℝ) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ 2 (c • f) = ENNReal.ofReal ‖c‖ * fockNorm φ 2 f := by
  simp only [fockNorm, ite_eq_right (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  have heq : (fun z ↦ (c • f) z * (Real.exp (-φ z) : ℂ)) =
      c • (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) := by
    ext z; simp [mul_assoc]
  rw [heq, eLpNorm_const_smul]
  congr 1
  simp [eNorm_eq_nnNorm, ENNReal.ofReal]

private instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : Zero (Fock2 hφ) :=
  ⟨⟨0, differentiable_const 0, by rw [fockNorm2_zero]; exact ENNReal.zero_lt_top⟩⟩

private instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : Add (Fock2 hφ) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.mem.1.add g.mem.1,
    (fockNorm2_add_le φ f.toFun g.toFun).trans_lt (ENNReal.add_lt_top.mpr ⟨f.mem.2, g.mem.2⟩)⟩⟩

private instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : Neg (Fock2 hφ) :=
  ⟨fun f ↦ ⟨-f.toFun, f.mem.1.neg, by
    have heq : -f.toFun = (-1 : ℂ) • f.toFun := by ext z; simp
    rw [heq, fockNorm2_smul]
    simp [f.mem.2]⟩⟩

private instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : AddCommGroup (Fock2 hφ) where
  sub f g := ⟨f.toFun - g.toFun, f.mem.1.sub g.mem.1, by
    have heq : f.toFun - g.toFun = f.toFun + (-1 : ℂ) • g.toFun := by ext z; simp [sub_eq_add_neg]
    rw [heq]
    refine (fockNorm2_add_le φ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨f.mem.2, ?_⟩)
    rw [fockNorm2_smul]
    simp [g.mem.2]⟩
  add_assoc _ _ _ := Fock2.ext (add_assoc _ _ _)
  zero_add _ := Fock2.ext (zero_add _)
  add_zero _ := Fock2.ext (add_zero _)
  neg_add_cancel _ := Fock2.ext (neg_add_cancel _)
  add_comm _ _ := Fock2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Fock2.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : Module ℂ (Fock2 hφ) where
  smul c f := ⟨c • f.toFun, f.mem.1.const_smul c, by
    rw [fockNorm2_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.mem.2⟩
  one_smul _ := Fock2.ext (one_smul _ _)
  mul_smul _ _ _ := Fock2.ext (mul_smul _ _ _)
  smul_zero _ := Fock2.ext (smul_zero _)
  smul_add _ _ _ := Fock2.ext (smul_add _ _ _)
  add_smul _ _ _ := Fock2.ext (add_smul _ _ _)
  zero_smul _ := Fock2.ext (zero_smul _ _)

private lemma memLp_of_fock2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (f : Fock2 hφ) :
    MemLp (fun z ↦ f.toFun z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by simpa [fockNorm] using f.mem.2)

private def fockToLp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} (f : Fock2 hφ) : Lp ℂ 2 (volume : Measure ℂ) :=
  (memLp_of_fock2 hφ f).toLp (fun z ↦ f.toFun z * (Real.exp (-φ z) : ℂ))

private lemma fockToLp_add {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} (f g : Fock2 hφ) :
    fockToLp (f + g) = fockToLp f + fockToLp g := by
  refine Lp.ext ?_
  have h1 := MemLp.coeFn_toLp (memLp_of_fock2 hφ (f + g))
  have h2 := MemLp.coeFn_toLp (memLp_of_fock2 hφ f)
  have h3 := MemLp.coeFn_toLp (memLp_of_fock2 hφ g)
  have h4 := Lp.coeFn_add (fockToLp f) (fockToLp g)
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  dsimp only [fockToLp] at hz4 ⊢
  rw [hz1, hz4, Pi.add_apply, hz2, hz3]
  change (f.toFun z + g.toFun z) * (Real.exp (-φ z) : ℂ) = _
  ring

private lemma fockToLp_smul {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} (c : ℂ) (f : Fock2 hφ) :
    fockToLp (c • f) = c • fockToLp f := by
  refine Lp.ext ?_
  have h1 := MemLp.coeFn_toLp (memLp_of_fock2 hφ (c • f))
  have h2 := MemLp.coeFn_toLp (memLp_of_fock2 hφ f)
  have h3 := Lp.coeFn_smul c (fockToLp f)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  dsimp only [fockToLp] at hz3 ⊢
  rw [hz1, hz3, Pi.smul_apply, hz2]
  change (c * f.toFun z) * (Real.exp (-φ z) : ℂ) = c • (f.toFun z * (Real.exp (-φ z) : ℂ))
  simp [mul_assoc]

private lemma fockToLp_norm {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} (f : Fock2 hφ) :
    ‖fockToLp f‖ = (fockNorm φ 2 f.toFun).toReal := by
  rw [fockToLp, Lp.norm_toLp]
  simp [fockNorm]

private lemma fock2_eq_zero_of_fockToLp_eq_zero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {f : Fock2 hφ} (hf : fockToLp f = 0) : f = 0 := by
  have hnorm : (fockNorm φ 2 f.toFun).toReal = 0 := by
    rw [← fockToLp_norm, hf, norm_zero]
  have hf0 : fockNorm φ 2 f.toFun = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right f.mem.2.ne
  obtain ⟨_, _, hpt⟩ := lemma1_pointwise M (lt_of_lt_of_le hφ.hm hφ.hmM)
  refine Fock2.ext (funext fun z ↦ ?_)
  have hz := hpt φ μ m hφ 2 (by norm_num) f.toFun f.mem z
  rw [hf0, mul_zero] at hz
  have hle0 : ‖f.toFun z‖ * Real.exp (-φ z) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (le_antisymm hz bot_le)
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hle0 (Real.exp_pos _))

@[instance_reducible]
private def fock2Core {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : InnerProductSpace.Core ℂ (Fock2 hφ) where
  inner f g := ⟪fockToLp f, fockToLp g⟫_ℂ
  conj_inner_symm f g := inner_conj_symm _ _
  re_inner_nonneg f := inner_self_nonneg
  definite f hf := fock2_eq_zero_of_fockToLp_eq_zero hφ (inner_self_eq_zero.mp hf)
  add_left f g h := by simp only [fockToLp_add, inner_add_left]
  smul_left f g c := by simp only [fockToLp_smul, inner_smul_left]

private instance fock2NormedAddCommGroup {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : NormedAddCommGroup (Fock2 hφ) :=
  (fock2Core hφ).toNormedAddCommGroup

private instance fock2InnerProductSpace {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : InnerProductSpace ℂ (Fock2 hφ) :=
  InnerProductSpace.ofCore (fock2Core hφ).toCore

private lemma fock2_norm_eq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} (f : Fock2 hφ) :
    ‖f‖ = (fockNorm φ 2 f.toFun).toReal := by
  have h1 : ‖f‖ ^ 2 = ‖fockToLp f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (fockToLp f)).symm
  have h2 : ‖f‖ = ‖fockToLp f‖ := by
    nlinarith [norm_nonneg f, norm_nonneg (fockToLp f)]
  rw [h2, fockToLp_norm]

private lemma fock2_inner_eq_integral {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} (f g : Fock2 hφ) :
    ⟪f, g⟫_ℂ = ∫ z, conj (f.toFun z) * g.toFun z * (Real.exp (-2 * φ z) : ℂ) := by
  change ⟪fockToLp f, fockToLp g⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_fock2 hφ f),
    MemLp.coeFn_toLp (memLp_of_fock2 hφ g)] with z hzf hzg
  dsimp only [fockToLp]
  rw [hzf, hzg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hexp : (Real.exp (-φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = (Real.exp (-2 * φ z) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  rw [← hexp]; ring

private instance fock2CompleteSpace {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) : CompleteSpace (Fock2 hφ) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun fs hsum ↦ ?_
  have hsum_enn : (∑' k, fockNorm φ 2 (fs k).toFun) < ∞ := by
    have heq : (fun k ↦ fockNorm φ 2 (fs k).toFun) = fun k ↦ ENNReal.ofReal ‖fs k‖ := by
      ext k; rw [fock2_norm_eq]; exact (ENNReal.ofReal_toReal (fs k).mem.2.ne).symm
    rw [heq]
    exact hsum.tsum_ofReal_lt_top
  obtain ⟨hS_mem, _, _⟩ := fock_tsum_memFock hφ (by norm_num) (fun k ↦ (fs k).mem) hsum_enn
  let S : Fock2 hφ := ⟨fun z ↦ ∑' k, (fs k).toFun z, hS_mem⟩
  refine ⟨S, ?_⟩
  obtain ⟨C, _, hpt⟩ := lemma1_pointwise M (lt_of_lt_of_le hφ.hm hφ.hmM)
  have hsum_pt : ∀ z : ℂ, Summable (fun k ↦ (fs k).toFun z) := fun z ↦ by
    refine Summable.of_norm_bounded (g := fun k ↦ C * Real.exp (φ z) * ‖fs k‖)
      (hsum.mul_left _) fun k ↦ ?_
    have hz := hpt φ μ m hφ 2 (by norm_num) (fs k).toFun (fs k).mem z
    rw [← ENNReal.ofReal_toReal (fs k).mem.2.ne, ← fock2_norm_eq (fs k),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
    have hmul := mul_le_mul_of_nonneg_right hz (Real.exp_pos (φ z)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith [show C * ‖fs k‖ * Real.exp (φ z) = C * Real.exp (φ z) * ‖fs k‖ by ring]
  have htail_bound : ∀ N : ℕ, ‖S - ∑ k ∈ Finset.range N, fs k‖ ≤ ∑' k, ‖fs (k + N)‖ := by
    intro N
    have hdiff_eq : (S - ∑ k ∈ Finset.range N, fs k).toFun =
        fun z ↦ ∑' k, (fs (k + N)).toFun z := by
      ext z
      have hcoe : (∑ k ∈ Finset.range N, fs k).toFun z = ∑ k ∈ Finset.range N, (fs k).toFun z := by
        induction N with
        | zero => rfl
        | succ n ih => simp [Finset.sum_range_succ, ← ih]; rfl
      change S.toFun z - (∑ k ∈ Finset.range N, fs k).toFun z = ∑' k, (fs (k + N)).toFun z
      rw [hcoe]
      have hsplit := (hsum_pt z).sum_add_tsum_nat_add N
      change (∑ k ∈ Finset.range N, (fs k).toFun z) + ∑' k, (fs (k + N)).toFun z =
        S.toFun z at hsplit
      rw [← hsplit, add_sub_cancel_left]
    have hsum_tail : (∑' k, fockNorm φ 2 (fs (k + N)).toFun) < ∞ := by
      have heq : (fun k ↦ fockNorm φ 2 (fs (k + N)).toFun) =
          fun k ↦ ENNReal.ofReal ‖fs (k + N)‖ := by
        ext k; rw [fock2_norm_eq]; exact (ENNReal.ofReal_toReal (fs (k + N)).mem.2.ne).symm
      rw [heq]
      exact (hsum.comp_injective (add_left_injective N)).tsum_ofReal_lt_top
    obtain ⟨_, htail_norm, _⟩ := fock_tsum_memFock hφ (by norm_num)
      (fun k ↦ (fs (k + N)).mem) hsum_tail
    have hnorm_le : fockNorm φ 2 (S - ∑ k ∈ Finset.range N, fs k).toFun ≤
        ENNReal.ofReal (∑' k, ‖fs (k + N)‖) := by
      rw [hdiff_eq]
      refine htail_norm.trans_eq ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (hsum.comp_injective (add_left_injective N))]
      congr 1; ext k
      rw [fock2_norm_eq]
      exact (ENNReal.ofReal_toReal (fs (k + N)).mem.2.ne).symm
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
    rw [← fock2_norm_eq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)] at hle
    exact hle
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_sum_nat_add fun k ↦ ‖fs k‖)
  rw [norm_sub_rev]
  exact htail_bound N

private def weightedKernel {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    (w : ℂ) : Fock2 hφ where
  toFun z := (Real.exp (-φ w) : ℂ) * K z w
  mem := by
    have hmem := hK.1 w
    refine ⟨hmem.1.const_mul _, ?_⟩
    have heq : (fun z ↦ (Real.exp (-φ w) : ℂ) * K z w) =
        (Real.exp (-φ w) : ℂ) • (fun z ↦ K z w) := rfl
    rw [heq, fockNorm2_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem.2

private lemma inner_weightedKernel_left {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    (w : ℂ) (f : Fock2 hφ) :
    ⟪weightedKernel hφ hK w, f⟫_ℂ = (Real.exp (-φ w) : ℂ) * f.toFun w := by
  rw [fock2_inner_eq_integral]
  have heq : (fun z ↦ conj ((weightedKernel hφ hK w).toFun z) * f.toFun z *
      (Real.exp (-2 * φ z) : ℂ)) =
      fun z ↦ (Real.exp (-φ w) : ℂ) * (K w z * f.toFun z * (Real.exp (-2 * φ z) : ℂ)) := by
    ext z
    simp only [weightedKernel, map_mul, Complex.conj_ofReal, ← hK.2.1 w z]
    ring
  rw [heq, integral_const_mul, ← hK.2.2 f.toFun f.mem w]

private lemma weightedKernel_norm_sq_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε_B c_diag : ℝ}
    (hdecay : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε_B * dist z ζ))
    (hdiag : ∀ z : ℂ, c_diag * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0)
    (w : ℂ) :
    c_diag ≤ ‖weightedKernel hφ hK w‖ ^ 2 ∧ ‖weightedKernel hφ hK w‖ ^ 2 ≤ C_B := by
  have hin : ⟪weightedKernel hφ hK w, weightedKernel hφ hK w⟫_ℂ =
      (Real.exp (-2 * φ w) : ℂ) * K w w := by
    rw [inner_weightedKernel_left]
    simp only [weightedKernel]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  have hsq : ‖weightedKernel hφ hK w‖ ^ 2 = Real.exp (-2 * φ w) * (K w w).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hin]
    change ((Real.exp (-2 * φ w) : ℂ) * K w w).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : c_diag ≤ Real.exp (-2 * φ w) * (K w w).re := by
    have hlow := (hdiag w).1
    calc c_diag = Real.exp (-2 * φ w) * (c_diag * Real.exp (2 * φ w)) := by
          rw [mul_left_comm, ← Real.exp_add, show -2 * φ w + 2 * φ w = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ Real.exp (-2 * φ w) * (K w w).re := by gcongr
  have h2 : Real.exp (-2 * φ w) * (K w w).re ≤ C_B := by
    have hup := (Complex.re_le_norm (K w w)).trans (hdecay w w)
    rw [dist_self, mul_zero, sub_zero] at hup
    calc Real.exp (-2 * φ w) * (K w w).re
        ≤ Real.exp (-2 * φ w) * (C_B * Real.exp (φ w + φ w)) := by gcongr
      _ = C_B * Real.exp (-2 * φ w + (φ w + φ w)) := by rw [mul_left_comm, ← Real.exp_add]
      _ = C_B := by ring_nf; simp
  exact ⟨hsq ▸ h1, hsq ▸ h2⟩

private lemma weightedKernel_decay {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε_B : ℝ}
    (hdecay : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε_B * dist z ζ))
    (i s : ℂ) :
    ‖(Real.exp (-φ s) : ℂ) * (weightedKernel hφ hK i).toFun s‖ ≤
      C_B * Real.exp (-ε_B * dist s i) := by
  simp only [weightedKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-φ s) * (Real.exp (-φ i) * ‖K s i‖)
      ≤ Real.exp (-φ s) * (Real.exp (-φ i) *
          (C_B * Real.exp (φ s + φ i - ε_B * dist s i))) := by gcongr; exact hdecay s i
    _ = C_B * (Real.exp (-φ s) * Real.exp (-φ i) *
          Real.exp (φ s + φ i - ε_B * dist s i)) := by ring
    _ = C_B * Real.exp (-ε_B * dist s i) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-! ### Step 2: Frame operator `F` and dual frame `{k̃_s}` -/

private lemma memℓp_two_of_seqNorm_lt_top {φ : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℂ}
    (hf : seqNorm φ 2 S f < ∞) :
    Memℓp (fun s : S ↦ (Real.exp (-φ s.1) : ℂ) * f s.1) 2 := by
  have hq : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hq]
  rw [seqNorm, ite_eq_right (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hf
  have hbn : ∀ s : S, ‖(Real.exp (-φ s.1) : ℂ) * f s.1‖ = ‖f s.1‖ * Real.exp (-φ s.1) := fun s ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  let g : S → ℝ≥0 := fun s ↦ ⟨‖(Real.exp (-φ s.1) : ℂ) * f s.1‖ ^ (2 : ℝ≥0∞).toReal, by positivity⟩
  have hg : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    have heq : (fun s : S ↦ (g s : ℝ≥0∞)) =
        fun s : S ↦ ENNReal.ofReal (‖f s.1‖ * Real.exp (-φ s.1)) ^ (2 : ℝ≥0∞).toReal := by
      ext s
      rw [← hbn s, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
        ← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [heq]
    exact hf.ne)
  exact NNReal.summable_coe.mpr hg

private lemma lp_norm_eq_seqNorm_two {φ : ℂ → ℝ} {S : Set ℂ} (f : ℂ → ℂ)
    (b : lp (fun _ : S ↦ ℂ) 2) (hb : ∀ s : S, b s = (Real.exp (-φ s.1) : ℂ) * f s.1) :
    ENNReal.ofReal ‖b‖ = seqNorm φ 2 S f := by
  have hbn : ∀ s : S, ‖b s‖ = ‖f s.1‖ * Real.exp (-φ s.1) := fun s ↦ by
    rw [hb s, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rw [seqNorm, ite_eq_right (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]
  congr 1
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((lp.memℓp b).summable (by norm_num))]
  congr 1; ext s
  rw [← hbn, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

private def analysisOp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {S : Set ℂ} {C_S : ℝ≥0} (hC_S : 0 < C_S)
    (hS : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      (C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f ≤ fockNorm φ 2 f ∧
        fockNorm φ 2 f ≤ C_S * seqNorm φ 2 S f) :
    Fock2 hφ →L[ℂ] lp (fun _ : S ↦ ℂ) 2 :=
  let lin : Fock2 hφ →ₗ[ℂ] lp (fun _ : S ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨fun s : S ↦ (Real.exp (-φ s.1) : ℂ) * f.toFun s.1,
        memℓp_two_of_seqNorm_lt_top (by
          have h1 := (hS f.toFun f.mem).1
          calc seqNorm φ 2 S f.toFun
              = (C_S : ℝ≥0∞) * ((C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f.toFun) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hC_S.ne')
                  ENNReal.coe_ne_top, one_mul]
            _ ≤ (C_S : ℝ≥0∞) * fockNorm φ 2 f.toFun := by gcongr
            _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top f.mem.2)⟩
      map_add' := fun f g ↦ by
        ext s; change (Real.exp (-φ s.1) : ℂ) * (f.toFun s.1 + g.toFun s.1) = _ + _
        exact mul_add _ _ _
      map_smul' := fun c f ↦ by
        ext s; change (Real.exp (-φ s.1) : ℂ) * (c * f.toFun s.1) = c * _
        ring }
  lin.mkContinuous (C_S : ℝ) fun f ↦ by
    have h1 := (hS f.toFun f.mem).1
    have h2 : seqNorm φ 2 S f.toFun ≤ (C_S : ℝ≥0∞) * fockNorm φ 2 f.toFun := by
      calc seqNorm φ 2 S f.toFun
          = (C_S : ℝ≥0∞) * ((C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f.toFun) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hC_S.ne')
              ENNReal.coe_ne_top, one_mul]
        _ ≤ (C_S : ℝ≥0∞) * fockNorm φ 2 f.toFun := by gcongr
    rw [← lp_norm_eq_seqNorm_two f.toFun (lin f) (fun _ ↦ rfl),
      ← ENNReal.ofReal_toReal f.mem.2.ne, ← fock2_norm_eq f,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2

private lemma analysisOp_norm_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {S : Set ℂ} {C_S : ℝ≥0} {hC_S : 0 < C_S}
    {hS : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      (C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f ≤ fockNorm φ 2 f ∧
        fockNorm φ 2 f ≤ C_S * seqNorm φ 2 S f}
    (f : Fock2 hφ) :
    ((C_S : ℝ) ^ 2)⁻¹ * ‖f‖ ^ 2 ≤ ‖analysisOp hφ hC_S hS f‖ ^ 2 ∧
      ‖analysisOp hφ hC_S hS f‖ ^ 2 ≤ (C_S : ℝ) ^ 2 * ‖f‖ ^ 2 := by
  have h1 := (hS f.toFun f.mem).1
  have h2 := (hS f.toFun f.mem).2
  have hup : ‖analysisOp hφ hC_S hS f‖ ≤ C_S * ‖f‖ := by
    have hmul : seqNorm φ 2 S f.toFun ≤ (C_S : ℝ≥0∞) * fockNorm φ 2 f.toFun := by
      calc seqNorm φ 2 S f.toFun
          = (C_S : ℝ≥0∞) * ((C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f.toFun) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hC_S.ne')
              ENNReal.coe_ne_top, one_mul]
        _ ≤ (C_S : ℝ≥0∞) * fockNorm φ 2 f.toFun := by gcongr
    rw [← lp_norm_eq_seqNorm_two f.toFun (analysisOp hφ hC_S hS f) (fun _ ↦ rfl),
      ← ENNReal.ofReal_toReal f.mem.2.ne, ← fock2_norm_eq f, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmul
    exact hmul
  have hlo : ‖f‖ ≤ C_S * ‖analysisOp hφ hC_S hS f‖ := by
    rw [← lp_norm_eq_seqNorm_two f.toFun (analysisOp hφ hC_S hS f) (fun _ ↦ rfl),
      ← ENNReal.ofReal_toReal f.mem.2.ne, ← fock2_norm_eq f, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2
  have hlo_sq : ‖f‖ ^ 2 ≤ (C_S : ℝ) ^ 2 * ‖analysisOp hφ hC_S hS f‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg f) hlo 2
    linarith [show (C_S * ‖analysisOp hφ hC_S hS f‖) ^ 2 =
      (C_S : ℝ) ^ 2 * ‖analysisOp hφ hC_S hS f‖ ^ 2 by ring]
  have hup_sq : ‖analysisOp hφ hC_S hS f‖ ^ 2 ≤ (C_S : ℝ) ^ 2 * ‖f‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hup 2
    linarith [show (C_S * ‖f‖) ^ 2 = (C_S : ℝ) ^ 2 * ‖f‖ ^ 2 by ring]
  refine ⟨?_, hup_sq⟩
  rw [inv_mul_le_iff₀ (pow_pos (NNReal.coe_pos.mpr hC_S) 2)]
  exact hlo_sq

private lemma analysisOp_adjoint_hasSum {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {S : Set ℂ} {C_S : ℝ≥0} {hC_S : 0 < C_S}
    {hS : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      (C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f ≤ fockNorm φ 2 f ∧
        fockNorm φ 2 f ≤ C_S * seqNorm φ 2 S f}
    (c : lp (fun _ : S ↦ ℂ) 2) :
    HasSum (fun s : S ↦ c s • weightedKernel hφ hK s.1)
      ((analysisOp hφ hC_S hS).adjoint c) := by
  classical
  set Θ := analysisOp hφ hC_S hS
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hC0 : (0 : ℝ) < C_S := hC_S
  have hsumm : Summable (fun s : S ↦ ‖c s‖ ^ 2) := by
    simpa using (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htail_tendsto : Tendsto (fun E : Finset S ↦ (∑' s : S, ‖c s‖ ^ 2) - ∑ s ∈ E, ‖c s‖ ^ 2)
      (SummationFilter.unconditional S).filter (𝓝 0) := by
    have h0 : Tendsto (fun E : Finset S ↦ (∑' s : S, ‖c s‖ ^ 2) - ∑ s ∈ E, ‖c s‖ ^ 2)
        (SummationFilter.unconditional S).filter
        (𝓝 ((∑' s : S, ‖c s‖ ^ 2) - ∑' s : S, ‖c s‖ ^ 2)) :=
      tendsto_const_nhds.sub hsumm.hasSum
    rwa [sub_self] at h0
  have hball : ∀ᶠ E : Finset S in (SummationFilter.unconditional S).filter,
      (∑' s : S, ‖c s‖ ^ 2) - ∑ s ∈ E, ‖c s‖ ^ 2 < (ε / C_S) ^ 2 :=
    htail_tendsto.eventually (gt_mem_nhds (by positivity))
  refine hball.mono fun E hE ↦ ?_
  rw [dist_eq_norm, norm_sub_rev]
  set g : Fock2 hφ := Θ.adjoint c - ∑ s ∈ E, c s • weightedKernel hφ hK s.1
  let c_tail : lp (fun _ : S ↦ ℂ) 2 := ⟨fun s ↦ if s ∈ E then 0 else c s, by
    refine Memℓp.mono' (lp.memℓp c) fun s ↦ ?_
    split_ifs <;> simp⟩
  have hc_tail_norm : ‖c_tail‖ ^ 2 = (∑' s : S, ‖c s‖ ^ 2) - ∑ s ∈ E, ‖c s‖ ^ 2 := by
    have h1 : ‖c_tail‖ ^ 2 = ∑' s : S, ‖c_tail s‖ ^ 2 := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
      exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
    have hsumm_ct : Summable (fun s : S ↦ ‖c_tail s‖ ^ 2) := by
      simpa using (lp.memℓp c_tail).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hsp_ct := hsumm_ct.sum_add_tsum_compl (s := E)
    have hsp_c := hsumm.sum_add_tsum_compl (s := E)
    have hsum_zero : ∑ s ∈ E, ‖c_tail s‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [c_tail, hs]
    have hcompl_eq : ∑' s : ↥(E : Set S)ᶜ, ‖c_tail s.1‖ ^ 2 =
        ∑' s : ↥(E : Set S)ᶜ, ‖c s.1‖ ^ 2 := by
      congr 1; ext s; have hs : s.1 ∉ E := s.2; simp [c_tail, hs]
    rw [h1, ← hsp_ct, hsum_zero, zero_add, hcompl_eq]
    exact eq_sub_of_add_eq' hsp_c
  have hinner : ⟪g, g⟫_ℂ = ⟪c_tail, Θ g⟫_ℂ := by
    have hadj : ⟪Θ.adjoint c, g⟫_ℂ = ⟪c, Θ g⟫_ℂ := Θ.adjoint_inner_left g c
    have hfin : ⟪∑ s ∈ E, c s • weightedKernel hφ hK s.1, g⟫_ℂ =
        ∑ s ∈ E, ⟪c s, Θ g s⟫_ℂ := by
      simp only [sum_inner, inner_smul_left, inner_weightedKernel_left]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change conj (c s) * Θ g s = ⟪c s, Θ g s⟫_ℂ
      simp only [RCLike.inner_apply]; ring
    have hsub : ⟪g, g⟫_ℂ = ⟪c, Θ g⟫_ℂ - ∑ s ∈ E, ⟪c s, Θ g s⟫_ℂ := by
      simp only [g, inner_sub_left, hadj, hfin]
    have hsum_c : HasSum (fun s : S ↦ ⟪c s, Θ g s⟫_ℂ) ⟪c, Θ g⟫_ℂ := lp.hasSum_inner c (Θ g)
    have hsum_ct : HasSum (fun s : S ↦ ⟪c_tail s, Θ g s⟫_ℂ) ⟪c_tail, Θ g⟫_ℂ :=
      lp.hasSum_inner c_tail (Θ g)
    have hsp_c := hsum_c.summable.sum_add_tsum_compl (s := E)
    have hsp_ct := hsum_ct.summable.sum_add_tsum_compl (s := E)
    have h0_ct : ∑ s ∈ E, ⟪c_tail s, Θ g s⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [c_tail, hs]
    have hcompl_eq : ∑' s : ↥(E : Set S)ᶜ, ⟪c_tail s.1, Θ g s.1⟫_ℂ =
        ∑' s : ↥(E : Set S)ᶜ, ⟪c s.1, Θ g s.1⟫_ℂ := by
      congr 1; ext s; have hs : s.1 ∉ E := s.2; simp [c_tail, hs]
    rw [hsub, ← hsum_c.tsum_eq, ← hsum_ct.tsum_eq, ← hsp_ct, h0_ct, zero_add, hcompl_eq]
    exact (eq_sub_of_add_eq' hsp_c).symm
  have hcs : ‖g‖ ^ 2 ≤ ‖c_tail‖ * (C_S * ‖g‖) := by
    calc ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) g
      _ = RCLike.re ⟪c_tail, Θ g⟫_ℂ := by rw [hinner]
      _ ≤ ‖⟪c_tail, Θ g⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖c_tail‖ * ‖Θ g‖ := norm_inner_le_norm c_tail (Θ g)
      _ ≤ ‖c_tail‖ * (C_S * ‖g‖) := by
          gcongr
          have hsq := (analysisOp_norm_bounds (hC_S := hC_S) (hS := hS) g).2
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _),
            show (C_S : ℝ) ^ 2 * ‖g‖ ^ 2 = ((C_S : ℝ) * ‖g‖) ^ 2 by ring,
            Real.sqrt_sq (by positivity)] at this
  have hg_le : ‖g‖ ≤ C_S * ‖c_tail‖ := by
    rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hgpos
    · rw [← hg0]; positivity
    · have h2 : ‖g‖ * ‖g‖ ≤ (C_S * ‖c_tail‖) * ‖g‖ := by linarith
      exact le_of_mul_le_mul_right h2 hgpos
  have hct_lt : ‖c_tail‖ < ε / C_S := by
    rw [← Real.sqrt_sq (norm_nonneg c_tail), hc_tail_norm]
    exact Real.sqrt_lt' (by positivity) |>.mpr hE
  calc ‖g‖ ≤ C_S * ‖c_tail‖ := hg_le
    _ < C_S * (ε / C_S) := mul_lt_mul_of_pos_left hct_lt hC0
    _ = ε := mul_div_cancel₀ ε hC0.ne'

private lemma neumann_norm_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E →L[ℂ] E) (hJ_sym : ∀ u v, ⟪J u, v⟫_ℂ = ⟪u, J v⟫_ℂ)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hJ_quad : ∀ f : E, 0 ≤ (⟪J f, f⟫_ℂ).re ∧ (⟪J f, f⟫_ℂ).re ≤ c * ‖f‖ ^ 2) :
    ‖J‖ ≤ c := by
  refine J.opNorm_le_bound hc0 fun f ↦ ?_
  have hcs : ‖J f‖ ^ 4 ≤ (⟪J f, f⟫_ℂ).re * (⟪J (J f), J f⟫_ℂ).re := by
    set a := (⟪J f, f⟫_ℂ).re
    set b := ‖J f‖ ^ 2
    set d := (⟪J (J f), J f⟫_ℂ).re
    have hd0 : 0 ≤ d := (hJ_quad (J f)).1
    have hpoly : ∀ t : ℝ, 0 ≤ a + 2 * b * t + d * t ^ 2 := fun t ↦ by
      have hnonneg := (hJ_quad (f + (t : ℂ) • J f)).1
      have hexp : (⟪J (f + (t : ℂ) • J f), f + (t : ℂ) • J f⟫_ℂ).re =
          a + 2 * b * t + d * t ^ 2 := by
        have h1 : ⟪J (J f), f⟫_ℂ = ⟪J f, J f⟫_ℂ := hJ_sym (J f) f
        have h2 : ⟪J f, J f⟫_ℂ = (b : ℂ) := by
          have hre : (⟪J f, J f⟫_ℂ).re = b := (norm_sq_eq_re_inner (𝕜 := ℂ) (J f)).symm
          exact Complex.ext hre ((inner_self_im (𝕜 := ℂ) (J f)).trans (Complex.ofReal_im b).symm)
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, h1, h2]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        dsimp [a, b, d]
        ring
      linarith
    have hdisc : b ^ 2 ≤ a * d := by
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · have hb0 : b = 0 := by
          by_contra hb_ne
          have h1 := hpoly (-(a + 1) / (2 * b))
          have h2 : a + 2 * b * (-(a + 1) / (2 * b)) + d * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
            rw [← hd_eq, zero_mul, add_zero]
            field_simp
            ring
          linarith
        rw [hb0, sq, zero_mul, ← hd_eq, mul_zero]
      · have h1 := hpoly (-b / d)
        have h2 : (a + 2 * b * (-b / d) + d * (-b / d) ^ 2) * d = a * d - b ^ 2 := by
          field_simp; ring
        nlinarith
    simpa [b, show (‖J f‖ ^ 2) ^ 2 = ‖J f‖ ^ 4 by ring] using hdisc
  have hpow4 : ‖J f‖ ^ 4 ≤ (c * ‖f‖ * ‖J f‖) ^ 2 := by
    calc ‖J f‖ ^ 4 ≤ (⟪J f, f⟫_ℂ).re * (⟪J (J f), J f⟫_ℂ).re := hcs
      _ ≤ (c * ‖f‖ ^ 2) * (c * ‖J f‖ ^ 2) :=
          mul_le_mul (hJ_quad f).2 (hJ_quad (J f)).2 (hJ_quad (J f)).1 (by positivity)
      _ = (c * ‖f‖ * ‖J f‖) ^ 2 := by ring
  rcases eq_or_lt_of_le (norm_nonneg (J f)) with h0 | hpos
  · rw [← h0]; positivity
  · have hsq : ‖J f‖ ^ 2 ≤ (c * ‖f‖) ^ 2 := by
      have hmul : ‖J f‖ ^ 2 * ‖J f‖ ^ 2 ≤ (c * ‖f‖) ^ 2 * ‖J f‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right hmul (pow_pos hpos 2)
    nlinarith [norm_nonneg (J f), mul_nonneg hc0 (norm_nonneg f)]

/-- Neumann series: a bounded operator `F` with `⟪F u, v⟫ = ⟪u, F v⟫` and
`A ‖f‖² ≤ re ⟪F f, f⟫ ≤ B ‖f‖²` has a left inverse of norm at most `A⁻¹`. -/
private lemma exists_left_inverse_of_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (F : E →L[ℂ] E)
    (hF_sym : ∀ u v, ⟪F u, v⟫_ℂ = ⟪u, F v⟫_ℂ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B)
    (hF_quad : ∀ f : E, A * ‖f‖ ^ 2 ≤ (⟪F f, f⟫_ℂ).re ∧ (⟪F f, f⟫_ℂ).re ≤ B * ‖f‖ ^ 2) :
    ∃ F_inv : E →L[ℂ] E, F_inv ∘L F = ContinuousLinearMap.id ℂ E ∧ ‖F_inv‖ ≤ A⁻¹ := by
  set J : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - ((B⁻¹ : ℝ) : ℂ) • F
  have hJ_sym : ∀ u v, ⟪J u, v⟫_ℂ = ⟪u, J v⟫_ℂ := fun u v ↦ by
    simp only [J, sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hF_sym u v]
  have hJ_quad : ∀ f : E,
      0 ≤ (⟪J f, f⟫_ℂ).re ∧ (⟪J f, f⟫_ℂ).re ≤ (1 - A / B) * ‖f‖ ^ 2 := fun f ↦ by
    have hJ_re : (⟪J f, f⟫_ℂ).re = ‖f‖ ^ 2 - B⁻¹ * (⟪F f, f⟫_ℂ).re := by
      simp only [J, sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
        inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, norm_sq_eq_re_inner (𝕜 := ℂ) f]
      rfl
    have hbd := hF_quad f
    rw [hJ_re]
    constructor
    · have : B⁻¹ * (⟪F f, f⟫_ℂ).re ≤ B⁻¹ * (B * ‖f‖ ^ 2) := by gcongr; exact hbd.2
      rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul] at this
      linarith
    · have : B⁻¹ * (A * ‖f‖ ^ 2) ≤ B⁻¹ * (⟪F f, f⟫_ℂ).re := by gcongr; exact hbd.1
      rw [show B⁻¹ * (A * ‖f‖ ^ 2) = (A / B) * ‖f‖ ^ 2 by ring] at this
      linarith [show (1 - A / B) * ‖f‖ ^ 2 = ‖f‖ ^ 2 - (A / B) * ‖f‖ ^ 2 by ring]
  have hc0 : 0 ≤ 1 - A / B := sub_nonneg.mpr ((div_le_one hB).mpr hAB)
  have hJ_norm : ‖J‖ ≤ 1 - A / B := neumann_norm_bound J hJ_sym hc0 hJ_quad
  have hJ_lt : ‖J‖ < 1 := hJ_norm.trans_lt (by linarith [div_pos hA hB])
  set F_inv : E →L[ℂ] E := ((B⁻¹ : ℝ) : ℂ) • ↑(Units.oneSub J hJ_lt)⁻¹
  have hF_inv_F : F_inv ∘L F = ContinuousLinearMap.id ℂ E := by
    have h_eq : ((B⁻¹ : ℝ) : ℂ) • F = 1 - J := by
      change ((B⁻¹ : ℝ) : ℂ) • F = ContinuousLinearMap.id ℂ E -
        (ContinuousLinearMap.id ℂ E - ((B⁻¹ : ℝ) : ℂ) • F)
      simp
    have h_mul : ↑(Units.oneSub J hJ_lt)⁻¹ * (1 - J) =
        (1 : E →L[ℂ] E) := by
      rw [← Units.val_oneSub J hJ_lt, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    change (((B⁻¹ : ℝ) : ℂ) • ↑(Units.oneSub J hJ_lt)⁻¹) * F = 1
    calc (((B⁻¹ : ℝ) : ℂ) • ↑(Units.oneSub J hJ_lt)⁻¹) * F
        = ↑(Units.oneSub J hJ_lt)⁻¹ * (((B⁻¹ : ℝ) : ℂ) • F) := by
            rw [smul_mul_assoc, mul_smul_comm]
      _ = ↑(Units.oneSub J hJ_lt)⁻¹ * (1 - J) := by rw [h_eq]
      _ = 1 := h_mul
  have hF_inv_norm : ‖F_inv‖ ≤ A⁻¹ := by
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : ‖(↑(Units.oneSub J hJ_lt)⁻¹ : E →L[ℂ] E)‖ ≤ (1 - ‖J‖)⁻¹ := by
      change ‖∑' n : ℕ, J ^ n‖ ≤ (1 - ‖J‖)⁻¹
      linarith [tsum_geometric_le_of_norm_lt_one J hJ_lt]
    have h3 : (1 - ‖J‖)⁻¹ ≤ B / A := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hJ_lt)]
      have hAB_le : A / B ≤ 1 - ‖J‖ := by linarith
      calc 1 = (A / B) * (B / A) := by field_simp
        _ ≤ (1 - ‖J‖) * (B / A) := mul_le_mul_of_nonneg_right hAB_le (by positivity)
        _ = B / A * (1 - ‖J‖) := mul_comm _ _
    calc ‖F_inv‖ = ‖((B⁻¹ : ℝ) : ℂ)‖ *
          ‖(↑(Units.oneSub J hJ_lt)⁻¹ : E →L[ℂ] E)‖ := norm_smul _ _
      _ = B⁻¹ * ‖(↑(Units.oneSub J hJ_lt)⁻¹ : E →L[ℂ] E)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
      _ ≤ B⁻¹ * (B / A) := by gcongr; exact h2.trans h3
      _ = A⁻¹ := by field_simp
  exact ⟨F_inv, hF_inv_F, hF_inv_norm⟩

private lemma exists_dual_frame {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε_B c_diag : ℝ} (hc_diag : 0 < c_diag)
    (hdecay : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε_B * dist z ζ))
    (hdiag : ∀ z : ℂ, c_diag * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0)
    {S : Set ℂ} (hS : IsSampling φ 2 S) :
    ∃ (C_dual : ℝ) (dualFrame : S → Fock2 hφ), 0 < C_dual ∧
      (∀ s : S, ‖dualFrame s‖ ≤ C_dual) ∧
      (∀ f : Fock2 hφ,
        HasSum (fun s : S ↦ ((Real.exp (-φ s.1) : ℂ) * f.toFun s.1) • dualFrame s) f) := by
  obtain ⟨C_S, hC_S, hS_ex⟩ := hS
  have hS_bd : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      (C_S : ℝ≥0∞)⁻¹ * seqNorm φ 2 S f ≤ fockNorm φ 2 f ∧
        fockNorm φ 2 f ≤ C_S * seqNorm φ 2 S f := fun f hf ↦
    ⟨(hS_ex f hf).1 (by norm_num), (hS_ex f hf).2⟩
  set Θ := analysisOp hφ hC_S hS_bd
  set F : Fock2 hφ →L[ℂ] Fock2 hφ := Θ.adjoint ∘L Θ
  set A : ℝ := ((C_S : ℝ) ^ 2)⁻¹
  set B : ℝ := (C_S : ℝ) ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hAB : A ≤ B := by
    have hk0 := weightedKernel_norm_sq_bounds (hφ := hφ) hK hdecay hdiag 0
    have hk0_pos : 0 < ‖weightedKernel hφ hK 0‖ ^ 2 := hc_diag.trans_le hk0.1
    have h_ab := analysisOp_norm_bounds (hS := hS_bd) (hC_S := hC_S) (weightedKernel hφ hK 0)
    exact le_of_mul_le_mul_right (h_ab.1.trans h_ab.2) hk0_pos
  have hF_sym : ∀ u v, ⟪F u, v⟫_ℂ = ⟪u, F v⟫_ℂ := fun u v ↦ by
    simp only [F, ContinuousLinearMap.comp_apply, Θ.adjoint_inner_left, Θ.adjoint_inner_right]
  obtain ⟨F_inv, hF_inv_F, hF_inv_norm⟩ := exists_left_inverse_of_bounds F hF_sym hA hB hAB
    fun f ↦ by
      have hF_re : (⟪F f, f⟫_ℂ).re = ‖Θ f‖ ^ 2 := by
        simp only [F, ContinuousLinearMap.comp_apply, Θ.adjoint_inner_left]
        exact (norm_sq_eq_re_inner (𝕜 := ℂ) (Θ f)).symm
      rw [hF_re]
      exact analysisOp_norm_bounds (hS := hS_bd) (hC_S := hC_S) f
  have hC_B : 0 < C_B := lt_of_lt_of_le hc_diag
    ((weightedKernel_norm_sq_bounds (hφ := hφ) hK hdecay hdiag 0).1.trans
      (weightedKernel_norm_sq_bounds (hφ := hφ) hK hdecay hdiag 0).2)
  refine ⟨A⁻¹ * Real.sqrt C_B, fun s ↦ F_inv (weightedKernel hφ hK s.1), by positivity, ?_, ?_⟩
  · intro s
    have hk := (weightedKernel_norm_sq_bounds (hφ := hφ) hK hdecay hdiag s.1).2
    have hk_le : ‖weightedKernel hφ hK s.1‖ ≤ Real.sqrt C_B := Real.le_sqrt_of_sq_le hk
    calc ‖F_inv (weightedKernel hφ hK s.1)‖
        ≤ ‖F_inv‖ * ‖weightedKernel hφ hK s.1‖ := F_inv.le_opNorm _
      _ ≤ A⁻¹ * Real.sqrt C_B :=
          mul_le_mul hF_inv_norm hk_le (norm_nonneg _) (inv_nonneg.mpr hA.le)
  · intro f
    have hsum := analysisOp_adjoint_hasSum (hφ := hφ) hK (hC_S := hC_S) (hS := hS_bd) (Θ f)
    have hmap := hsum.map F_inv.toLinearMap F_inv.continuous
    have heq : F_inv.toLinearMap ((analysisOp hφ hC_S hS_bd).adjoint (Θ f)) = f := by
      change (F_inv ∘L F) f = f
      rw [hF_inv_F]; rfl
    rw [heq] at hmap
    refine hmap.congr_fun fun s ↦ ?_
    simp [Θ, analysisOp, map_smul]

/-! ### Step 3: Biorthogonal family `{k^*_i}` for `I` -/

private lemma exists_biorthogonal_family {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {I : Set ℂ} (hI : IsInterpolating φ 2 I) :
    ∃ M_I : ℝ, 0 < M_I ∧ ∀ i : I, ∃ kStar : Fock2 hφ,
      (∀ j : I, ⟪weightedKernel hφ hK j.1, kStar⟫_ℂ = if j = i then 1 else 0) ∧
      ‖kStar‖ ≤ M_I := by
  have hlt := interpConst_lt_top hφ (by norm_num) hI
  let S : Set ℝ≥0∞ := {M' : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ 2 I a < ∞ →
    ∃ f : ℂ → ℂ, MemFock φ 2 f ∧ (∀ γ ∈ I, f γ = a γ) ∧
      fockNorm φ 2 f ≤ M' * seqNorm φ 2 I a}
  have hS_lt : ∃ M_e ∈ S, M_e < ∞ := by
    by_contra h
    push Not at h
    have htop : ∞ ≤ interpConst φ 2 I := le_sInf fun x hx ↦ h x hx
    exact (lt_of_le_of_lt htop hlt).false
  obtain ⟨M_e, hM_e_mem, hM_e_lt⟩ := hS_lt
  set M_I : ℝ := max M_e.toReal 1
  refine ⟨M_I, by positivity, fun i ↦ ?_⟩
  let d : ℂ → ℂ := fun z ↦ if z = i.1 then (Real.exp (φ i.1) : ℂ) else 0
  have hd_norm : seqNorm φ 2 I d = 1 := by
    rw [seqNorm, ite_eq_right (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    have htsum : (∑' j : I, ENNReal.ofReal (‖d j.1‖ * Real.exp (-φ j.1)) ^
        (2 : ℝ≥0∞).toReal) = 1 := by
      rw [tsum_eq_single i]
      · simp [d, ← Real.exp_add]
      · rintro ⟨j, _⟩ hj
        have hne : j ≠ i.1 := fun h ↦ hj (Subtype.ext h)
        simp [d, hne]
    rw [htsum, ENNReal.one_rpow]
  obtain ⟨f, hf_mem, hfd, hf_norm⟩ := hM_e_mem d (hd_norm ▸ ENNReal.one_lt_top)
  rw [hd_norm, mul_one] at hf_norm
  let kStar : Fock2 hφ := ⟨f, hf_mem⟩
  refine ⟨kStar, fun j ↦ ?_, ?_⟩
  · rw [inner_weightedKernel_left]
    change (Real.exp (-φ j.1) : ℂ) * f j.1 = if j = i then 1 else 0
    rw [hfd j.1 j.2]
    by_cases hji : j = i
    · simp only [d, hji, ↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one]
    · have hne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
      simp [d, hji, hne]
  · rw [fock2_norm_eq]
    exact (ENNReal.toReal_mono hM_e_lt.ne hf_norm).trans (le_max_left _ _)

/-! ### Step 4: Finite-dimensional subspaces `W_I, W_S` and trace comparison -/

private lemma linearIndependent_weightedKernel {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {I : Set ℂ} (kStar : I → Fock2 hφ)
    (hbio : ∀ i j : I, ⟪weightedKernel hφ hK j.1, kStar i⟫_ℂ = if j = i then 1 else 0)
    (I_R : Finset ℂ) (hI_R : ↑I_R ⊆ I) :
    LinearIndependent ℂ (fun i : I_R ↦ weightedKernel hφ hK i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : ⟪kStar ⟨i.1, hI_R i.2⟩, ∑ j : I_R, c j • weightedKernel hφ hK j.1⟫_ℂ = 0 := by
    rw [hc, inner_zero_right]
  simp only [inner_sum, inner_smul_right] at h0
  have heq : ∀ j : I_R, ⟪kStar ⟨i.1, hI_R i.2⟩, weightedKernel hφ hK j.1⟫_ℂ =
      if j = i then (1 : ℂ) else 0 := fun j ↦ by
    rw [← inner_conj_symm, hbio ⟨i.1, hI_R i.2⟩ ⟨j.1, hI_R j.2⟩]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (⟨j.1, hI_R j.2⟩ : I) ≠ ⟨i.1, hI_R i.2⟩ := fun h ↦
        hji (Subtype.ext (congrArg (Subtype.val : I → ℂ) h))
      simp [hji, hne]
  simp_rw [heq] at h0
  simpa using h0

private lemma trace_comparison_on_finsets {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {I : Set ℂ} (kStar : I → Fock2 hφ) {M_I : ℝ}
    (hbio : ∀ i j : I, ⟪weightedKernel hφ hK j.1, kStar i⟫_ℂ = if j = i then 1 else 0)
    (hkStar_norm : ∀ i : I, ‖kStar i‖ ≤ M_I)
    (I_R : Finset ℂ) (hI_R : ↑I_R ⊆ I)
    (W_S : Submodule ℂ (Fock2 hφ)) [FiniteDimensional ℂ W_S]
    {S_R_card : ℕ} (hW_S_dim : Module.finrank ℂ W_S ≤ S_R_card) :
    (∑ i : I_R, (1 - M_I * ‖weightedKernel hφ hK i.1 -
        W_S.starProjection (weightedKernel hφ hK i.1)‖)) ≤ (S_R_card : ℝ) := by
  classical
  have hli := linearIndependent_weightedKernel hK kStar hbio I_R hI_R
  have hbio' : ∀ i j : I_R, ⟪weightedKernel hφ hK j.1, kStar ⟨i.1, hI_R i.2⟩⟫_ℂ =
      if j = i then 1 else 0 := fun i j ↦ by
    rw [hbio ⟨i.1, hI_R i.2⟩ ⟨j.1, hI_R j.2⟩]
    have hiff : ((⟨j.1, hI_R j.2⟩ : I) = ⟨i.1, hI_R i.2⟩) ↔ j = i :=
      ⟨fun h ↦ Subtype.ext (congrArg (Subtype.val : I → ℂ) h), fun h ↦ by subst h; rfl⟩
    simp only [hiff]
  exact (sum_le_re_trace_compressOp (kS := fun i : I_R ↦ kStar ⟨i.1, hI_R i.2⟩) hli hbio'
    (fun i ↦ hkStar_norm _) W_S).trans
    ((re_trace_compressOp_le_finrank _ W_S).trans (Nat.cast_le.2 hW_S_dim))

/-! ### Step 5: Exponential tail estimate via Theorem B -/

private lemma exp_dist_tail_summable_and_le {S : Set ℂ} (hsep : IsSeparated S)
    {ε_B : ℝ} (hε_B : 0 < ε_B) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (i : ℂ) {r₀ : ℝ}, 0 ≤ r₀ →
      Summable (fun s : {s : S // r₀ ≤ dist s.1 i} ↦ Real.exp (-ε_B * dist s.1.1 i)) ∧
      ∑' s : {s : S // r₀ ≤ dist s.1 i}, Real.exp (-ε_B * dist s.1.1 i) ≤
        C₃ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) := by
  classical
  obtain ⟨δ_S, hδ_S, hS_sep⟩ := hsep
  set C₂ : ℝ := 3 * (2 / δ_S + 1) ^ 2 * 4
  have hC₂ : 0 < C₂ := by positivity
  have hq : ‖Real.exp (-ε_B)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hsum2 := summable_pow_mul_geometric_of_norm_lt_one 2 hq
  have hsum0 := summable_geometric_of_norm_lt_one hq
  set G : ℝ := ∑' n : ℕ, ((n : ℝ) ^ 2 + 1) * Real.exp (-ε_B) ^ n
  have hG_summ : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2 + 1) * Real.exp (-ε_B) ^ n) := by
    simpa [add_mul] using hsum2.add hsum0
  have hG_pos : 0 < G := by
    have h0 : 0 < ((0 : ℕ) : ℝ) ^ 2 + 1 := by norm_num
    have hle : ((0 : ℕ) : ℝ) ^ 2 + 1 ≤ G := by
      simpa using hG_summ.le_tsum 0 (fun _ _ ↦ by positivity)
    exact h0.trans_le hle
  refine ⟨C₂ * G, by positivity, fun i {r₀} _ ↦ ?_⟩
  have hfin_bound : ∀ F : Finset {s : S // r₀ ≤ dist s.1 i},
      ∑ s ∈ F, Real.exp (-ε_B * dist s.1.1 i) ≤
        C₂ * G * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) := by
    intro F
    let f_fl : {s : S // r₀ ≤ dist s.1 i} → ℕ := fun s ↦ ⌊dist s.1.1 i - r₀⌋₊
    let N : ℕ := F.sup f_fl + 1
    have hF_le : ∀ s ∈ F, f_fl s ∈ Finset.range N := fun s hs ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := f_fl) hs))
    rw [← Finset.sum_fiberwise_of_maps_to hF_le (fun s ↦ Real.exp (-ε_B * dist s.1.1 i))]
    have hterm : ∀ n ∈ Finset.range N,
        (∑ s ∈ F with f_fl s = n, Real.exp (-ε_B * dist s.1.1 i)) ≤
          C₂ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) * (((n : ℝ) ^ 2 + 1) * Real.exp (-ε_B) ^ n) := by
      intro n _
      let Fn := F.filter (fun s ↦ f_fl s = n)
      have hdist_lo : ∀ s ∈ Fn, Real.exp (-ε_B * dist s.1.1 i) ≤
          Real.exp (-ε_B * r₀) * Real.exp (-ε_B) ^ n := fun s hs ↦ by
        have hfl : f_fl s = n := (Finset.mem_filter.mp hs).2
        have hn_le : (n : ℝ) ≤ dist s.1.1 i - r₀ := by
          rw [← hfl]; exact Nat.floor_le (sub_nonneg.mpr s.2)
        have h_exp : Real.exp (-ε_B * (r₀ + n)) = Real.exp (-ε_B * r₀) * Real.exp (-ε_B) ^ n := by
          rw [mul_add, Real.exp_add, ← Real.exp_natCast_mul]; ring_nf
        rw [← h_exp]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hcard : (Fn.card : ℝ) ≤ C₂ * (r₀ ^ 2 + 1) * ((n : ℝ) ^ 2 + 1) := by
        let Fn_img : Finset ℂ := Fn.image (fun s ↦ s.1.1)
        have hcard_eq : Fn.card = Fn_img.card := (Finset.card_image_of_injective Fn
          (fun a b hab ↦ Subtype.ext (Subtype.ext hab))).symm
        have hsub : ↑Fn_img ⊆ S ∩ Metric.ball i (r₀ + n + 1) := by
          intro w hw
          simp only [Fn_img, Finset.coe_image, Finset.mem_coe, Set.mem_image] at hw
          obtain ⟨s, hs, rfl⟩ := hw
          have hfl : f_fl s = n := (Finset.mem_filter.mp hs).2
          have hlt : dist s.1.1 i - r₀ < (n : ℝ) + 1 := by
            rw [← hfl]; exact Nat.lt_floor_add_one _
          exact ⟨s.1.2, by rw [Metric.mem_ball]; linarith⟩
        have hncard := BOC.card_le_of_sep hδ_S hS_sep Fn_img hsub
        rw [← hcard_eq] at hncard
        have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        calc (Fn.card : ℝ) ≤ (2 * (r₀ + n + 1) / δ_S + 1) ^ 2 := hncard
          _ = ((2 / δ_S) * r₀ + (2 / δ_S) * n + (2 / δ_S + 1)) ^ 2 := by ring_nf
          _ ≤ 3 * (((2 / δ_S) * r₀) ^ 2 + ((2 / δ_S) * n) ^ 2 + (2 / δ_S + 1) ^ 2) := hsq3 _ _ _
          _ ≤ 3 * ((2 / δ_S + 1) ^ 2 * r₀ ^ 2 + (2 / δ_S + 1) ^ 2 * (n : ℝ) ^ 2 +
                (2 / δ_S + 1) ^ 2) := by
              have h1 : 2 / δ_S ≤ 2 / δ_S + 1 := by linarith
              have h2 : (2 / δ_S) ^ 2 ≤ (2 / δ_S + 1) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
              nlinarith [sq_nonneg r₀, sq_nonneg (n : ℝ)]
          _ ≤ C₂ * (r₀ ^ 2 + 1) * ((n : ℝ) ^ 2 + 1) := by
              dsimp [C₂]
              nlinarith [sq_nonneg r₀, sq_nonneg (n : ℝ), sq_nonneg (r₀ * (n : ℝ))]
      calc (∑ s ∈ Fn, Real.exp (-ε_B * dist s.1.1 i))
          ≤ ∑ _s ∈ Fn, Real.exp (-ε_B * r₀) * Real.exp (-ε_B) ^ n :=
            Finset.sum_le_sum hdist_lo
        _ = (Fn.card : ℝ) * (Real.exp (-ε_B * r₀) * Real.exp (-ε_B) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₂ * (r₀ ^ 2 + 1) * ((n : ℝ) ^ 2 + 1)) *
              (Real.exp (-ε_B * r₀) * Real.exp (-ε_B) ^ n) := by
            gcongr
        _ = C₂ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) *
              (((n : ℝ) ^ 2 + 1) * Real.exp (-ε_B) ^ n) := by ring
    calc ∑ n ∈ Finset.range N,
          ∑ s ∈ F with f_fl s = n, Real.exp (-ε_B * dist s.1.1 i)
        ≤ ∑ n ∈ Finset.range N,
            C₂ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) * (((n : ℝ) ^ 2 + 1) * Real.exp (-ε_B) ^ n) :=
          Finset.sum_le_sum hterm
      _ = C₂ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) *
            ∑ n ∈ Finset.range N, ((n : ℝ) ^ 2 + 1) * Real.exp (-ε_B) ^ n := by
          rw [Finset.mul_sum]
      _ ≤ C₂ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) * G := by
          gcongr; exact hG_summ.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
      _ = C₂ * G * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀) := by ring
  exact ⟨summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hfin_bound,
    Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hfin_bound⟩

private lemma proj_err_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε_B C_dual C₃ : ℝ} (hC_B : 0 < C_B) (hC_dual : 0 < C_dual)
    (hdecay : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε_B * dist z ζ))
    {S : Set ℂ} (dualFrame : S → Fock2 hφ)
    (hdual_norm : ∀ s : S, ‖dualFrame s‖ ≤ C_dual)
    (hdual_sum : ∀ f : Fock2 hφ,
      HasSum (fun s : S ↦ ((Real.exp (-φ s.1) : ℂ) * f.toFun s.1) • dualFrame s) f)
    (htail_bd : ∀ (i : ℂ) {r₀ : ℝ}, 0 ≤ r₀ →
      Summable (fun s : {s : S // r₀ ≤ dist s.1 i} ↦ Real.exp (-ε_B * dist s.1.1 i)) ∧
      ∑' s : {s : S // r₀ ≤ dist s.1 i}, Real.exp (-ε_B * dist s.1.1 i) ≤
        C₃ * (r₀ ^ 2 + 1) * Real.exp (-ε_B * r₀))
    {z : ℂ} {R ρ : ℝ} (hρ : 0 < ρ)
    (S_R : Finset ℂ) (hS_R : ↑S_R ⊆ S) (hS_R_eq : ∀ s ∈ S, dist s z < R + ρ → s ∈ S_R)
    {i : ℂ} (hi_ball : dist i z < R) :
    let W_S : Submodule ℂ (Fock2 hφ) :=
      Submodule.span ℂ (Set.range fun s : S_R ↦ dualFrame ⟨s.1, hS_R s.2⟩)
    have : FiniteDimensional ℂ W_S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    ‖weightedKernel hφ hK i - W_S.starProjection (weightedKernel hφ hK i)‖ ≤
      C_dual * C_B * C₃ * (ρ ^ 2 + 1) * Real.exp (-ε_B * ρ) := by
  intro W_S _
  classical
  let E : Finset S := S_R.subtype (· ∈ S)
  let coeff : S → ℂ := fun s ↦ (Real.exp (-φ s.1) : ℂ) * (weightedKernel hφ hK i).toFun s.1
  let v_i : Fock2 hφ := ∑ s ∈ E, coeff s • dualFrame s
  have hv_mem : v_i ∈ W_S := by
    refine W_S.sum_mem fun s hs ↦ W_S.smul_mem _ ?_
    have hsR : s.1 ∈ S_R := Finset.mem_subtype.mp hs
    exact Submodule.subset_span ⟨⟨s.1, hsR⟩, rfl⟩
  have hmin : ‖weightedKernel hφ hK i - W_S.starProjection (weightedKernel hφ hK i)‖ ≤
      ‖weightedKernel hφ hK i - v_i‖ := by
    rw [W_S.starProjection_minimal (weightedKernel hφ hK i)]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨v_i, hv_mem⟩ : W_S)
  have hsumm_exp0 : Summable (fun s : S ↦ Real.exp (-ε_B * dist s.1 i)) := by
    have h0 := (htail_bd i le_rfl).1
    let e : S ≃ {s : S // (0 : ℝ) ≤ dist s.1 i} :=
      ⟨fun s ↦ ⟨s, dist_nonneg⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact e.summable_iff.mpr h0
  have hsumm_norm : Summable (fun s : S ↦ ‖coeff s • dualFrame s‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (hsumm_exp0.mul_left (C_B * C_dual))
    rw [norm_smul]
    calc ‖coeff s‖ * ‖dualFrame s‖
        ≤ (C_B * Real.exp (-ε_B * dist s.1 i)) * C_dual :=
          mul_le_mul (weightedKernel_decay hK hdecay i s.1) (hdual_norm s)
            (norm_nonneg _) (by positivity)
      _ = C_B * C_dual * Real.exp (-ε_B * dist s.1 i) := by ring
  have hsumm_vec : Summable (fun s : S ↦ coeff s • dualFrame s) := hsumm_norm.of_norm
  have hdiff_tsum : weightedKernel hφ hK i - v_i =
      ∑' s : {s : S // s ∉ E}, coeff s.1 • dualFrame s.1 := by
    have hhas := hdual_sum (weightedKernel hφ hK i)
    have hsplit := hsumm_vec.sum_add_tsum_compl (s := E)
    rw [hhas.tsum_eq] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  have hnorm_tail : ‖weightedKernel hφ hK i - v_i‖ ≤
      ∑' s : {s : S // s ∉ E}, C_dual * C_B * Real.exp (-ε_B * dist s.1.1 i) := by
    rw [hdiff_tsum]
    have hsumm_sub_norm : Summable (fun s : {s : S // s ∉ E} ↦ ‖coeff s.1 • dualFrame s.1‖) :=
      hsumm_norm.subtype _
    have hsumm_rhs : Summable (fun s : {s : S // s ∉ E} ↦
        C_dual * C_B * Real.exp (-ε_B * dist s.1.1 i)) :=
      (hsumm_exp0.subtype _).mul_left _
    refine (norm_tsum_le_tsum_norm hsumm_sub_norm).trans ?_
    refine hsumm_sub_norm.tsum_le_tsum (fun s ↦ ?_) hsumm_rhs
    rw [norm_smul]
    calc ‖coeff s.1‖ * ‖dualFrame s.1‖
        ≤ (C_B * Real.exp (-ε_B * dist s.1.1 i)) * C_dual :=
          mul_le_mul (weightedKernel_decay hK hdecay i s.1.1) (hdual_norm s.1)
            (norm_nonneg _) (by positivity)
      _ = C_dual * C_B * Real.exp (-ε_B * dist s.1.1 i) := by ring
  have htail_comp : ∑' s : {s : S // s ∉ E}, Real.exp (-ε_B * dist s.1.1 i) ≤
      ∑' s : {s : S // ρ ≤ dist s.1 i}, Real.exp (-ε_B * dist s.1.1 i) := by
    let f : {s : S // s ∉ E} → {s : S // ρ ≤ dist s.1 i} := fun s ↦ ⟨s.1, by
      have hnot : s.1.1 ∉ S_R := fun hsR ↦ s.2 (Finset.mem_subtype.mpr hsR)
      have hge : R + ρ ≤ dist s.1.1 z := by
        by_contra hlt
        push Not at hlt
        exact hnot (hS_R_eq s.1.1 s.1.2 hlt)
      have htri := dist_triangle s.1.1 i z
      linarith⟩
    have hf_inj : Function.Injective f := fun _ _ hab ↦
      Subtype.ext (congrArg (fun x : {s : S // ρ ≤ dist s.1 i} ↦ x.1) hab)
    exact (hsumm_exp0.subtype _).tsum_le_tsum_of_inj f hf_inj
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ le_rfl) (htail_bd i hρ.le).1
  calc ‖weightedKernel hφ hK i - W_S.starProjection (weightedKernel hφ hK i)‖
      ≤ ‖weightedKernel hφ hK i - v_i‖ := hmin
    _ ≤ C_dual * C_B * ∑' s : {s : S // s ∉ E}, Real.exp (-ε_B * dist s.1.1 i) := by
        simpa [tsum_mul_left] using hnorm_tail
    _ ≤ C_dual * C_B * ∑' s : {s : S // ρ ≤ dist s.1 i}, Real.exp (-ε_B * dist s.1.1 i) := by
        gcongr
    _ ≤ C_dual * C_B * (C₃ * (ρ ^ 2 + 1) * Real.exp (-ε_B * ρ)) := by
        gcongr; exact (htail_bd i hρ.le).2
    _ = C_dual * C_B * C₃ * (ρ ^ 2 + 1) * Real.exp (-ε_B * ρ) := by ring

private lemma counting_comparison_of_eps {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {I S : Set ℂ}
    (hI_sep : IsSeparated I) (hI : IsInterpolating φ 2 I)
    (hsep : IsSeparated S) (hS : IsSampling φ 2 S)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (z : ℂ) {R : ℝ}, 0 < R →
      (1 - ε) * ((BOC.IsSeparated.finite_inter_ball hI_sep z R).toFinset.card : ℝ) ≤
        ((BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).toFinset.card : ℝ) := by
  classical
  obtain ⟨C_B, ε_B, hC_B, hε_B, hK_ex⟩ := theoremB m M hφ.hm hφ.hmM
  obtain ⟨K, hK, hdecay⟩ := hK_ex φ μ hφ
  obtain ⟨c_diag, hc_diag, hdiag_ex⟩ := bergmanKernel_diag_lower m M hφ.hm hφ.hmM
  have hdiag := hdiag_ex φ μ hφ K hK
  obtain ⟨C_dual, dualFrame, hC_dual, hdual_norm, hdual_sum⟩ :=
    exists_dual_frame hφ hK hc_diag hdecay hdiag hS
  obtain ⟨M_I, hM_I, hkStar_ex⟩ := exists_biorthogonal_family hφ hK hI
  choose kStar hbio hkStar_norm using hkStar_ex
  obtain ⟨C₃, _, htail_bd⟩ := exp_dist_tail_summable_and_le hsep hε_B
  set C_err : ℝ := M_I * C_dual * C_B * C₃
  have htend : Tendsto (fun r : ℝ ↦ C_err * (r ^ 2 + 1) * Real.exp (-ε_B * r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r ^ 2) * Real.exp (-ε_B * r)) atTop (𝓝 0) := by
      have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop hε_B)).const_mul (ε_B ^ 2)⁻¹
      rw [mul_zero] at h0
      refine h0.congr' (Eventually.of_forall fun r ↦ ?_)
      simp only [Function.comp_apply, id_eq, mul_pow]
      rw [neg_mul]; field_simp
    have h2 : Tendsto (fun r : ℝ ↦ Real.exp (-ε_B * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -ε_B < 0))
    have h12 : Tendsto (fun r : ℝ ↦ (r ^ 2 + 1) * Real.exp (-ε_B * r)) atTop (𝓝 0) := by
      simpa [add_mul, zero_add] using h1.add h2
    simpa [mul_assoc, mul_zero] using h12.const_mul C_err
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε0))
  set ρ : ℝ := max ρ₀ 1
  have hρ_pos : 0 < ρ := by positivity
  have hρ_err : C_err * (ρ ^ 2 + 1) * Real.exp (-ε_B * ρ) ≤ ε :=
    (hρ₀ ρ (le_max_left _ _)).le
  refine ⟨ρ, hρ_pos, fun z R _ ↦ ?_⟩
  set I_R := (BOC.IsSeparated.finite_inter_ball hI_sep z R).toFinset
  set S_R := (BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).toFinset
  have hI_R : ↑I_R ⊆ I := fun x hx ↦
    ((BOC.IsSeparated.finite_inter_ball hI_sep z R).mem_toFinset.mp hx).1
  have hS_R : ↑S_R ⊆ S := fun x hx ↦
    ((BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).mem_toFinset.mp hx).1
  let W_S : Submodule ℂ (Fock2 hφ) :=
    Submodule.span ℂ (Set.range fun s : S_R ↦ dualFrame ⟨s.1, hS_R s.2⟩)
  have hW_S_fin : FiniteDimensional ℂ W_S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_S_dim : Module.finrank ℂ W_S ≤ S_R.card :=
    (finrank_span_le_card _).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  have h_proj_err : ∀ i : I_R,
      M_I * ‖weightedKernel hφ hK i.1 - W_S.starProjection (weightedKernel hφ hK i.1)‖ ≤ ε := by
    intro i
    have hi_ball : dist i.1 z < R :=
      Metric.mem_ball.mp ((BOC.IsSeparated.finite_inter_ball hI_sep z R).mem_toFinset.mp i.2).2
    have hpe := proj_err_bound hK hC_B hC_dual hdecay dualFrame hdual_norm hdual_sum
      htail_bd hρ_pos S_R hS_R
      (fun s hs hdist ↦ (BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).mem_toFinset.mpr
        ⟨hs, hdist⟩)
      hi_ball
    calc M_I * ‖weightedKernel hφ hK i.1 - W_S.starProjection (weightedKernel hφ hK i.1)‖
        ≤ M_I * (C_dual * C_B * C₃ * (ρ ^ 2 + 1) * Real.exp (-ε_B * ρ)) :=
          mul_le_mul_of_nonneg_left hpe hM_I.le
      _ = C_err * (ρ ^ 2 + 1) * Real.exp (-ε_B * ρ) := by dsimp [C_err]; ring
      _ ≤ ε := hρ_err
  have htr := trace_comparison_on_finsets hK kStar hbio hkStar_norm I_R hI_R W_S hW_S_dim
  have hlow : (1 - ε) * (I_R.card : ℝ) ≤
      ∑ i : I_R, (1 - M_I * ‖weightedKernel hφ hK i.1 -
        W_S.starProjection (weightedKernel hφ hK i.1)‖) := by
    calc (1 - ε) * (I_R.card : ℝ)
        = ∑ _i : I_R, (1 - ε) := by simp; ring
      _ ≤ ∑ i : I_R, (1 - M_I * ‖weightedKernel hφ hK i.1 -
            W_S.starProjection (weightedKernel hφ hK i.1)‖) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [h_proj_err i]
  exact hlow.trans htr

/-! ### Step 6: Passage from disc counts to `upperDensity` and `lowerDensity` -/

private lemma mu_ball_pos_and_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    0 < μ (Metric.ball z R) ∧ μ (Metric.ball z R) ≠ ∞ := by
  have hm : 0 < m := hφ.hm
  have _ : 0 < Real.pi := Real.pi_pos
  constructor
  · have hvol : volume (Metric.ball z R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
      simp [BOC.volume_ball_complex z hR.le]
    have hge := hφ.measure_ge (Metric.ball z R) measurableSet_ball
    rw [hvol, ← ENNReal.ofReal_mul hm.le] at hge
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hge
  · have hvol : volume (Metric.ball z R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
      simp [BOC.volume_ball_complex z hR.le]
    have hle := hφ.measure_le (Metric.ball z R) measurableSet_ball
    rw [hvol] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne

private lemma mu_ball_ratio_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    μ (Metric.ball z (R + ρ)) ≤
      ENNReal.ofReal (1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) * μ (Metric.ball z R) := by
  have hm : 0 < m := hφ.hm
  have hM : 0 < M := hm.trans_le hφ.hmM
  have _ : 0 < Real.pi := Real.pi_pos
  have hsub : Metric.ball z R ⊆ Metric.ball z (R + ρ) := Metric.ball_subset_ball (by linarith)
  have hdiff_vol : volume (Metric.ball z (R + ρ) \ Metric.ball z R) =
      ENNReal.ofReal (Real.pi * (2 * R * ρ + ρ ^ 2)) := by
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
        (by simp [BOC.volume_ball_complex z hR.le])]
    simp only [BOC.volume_ball_complex z hR.le, BOC.volume_ball_complex z (by linarith : 0 ≤ R + ρ)]
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  have hm_ge : ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ μ (Metric.ball z R) := by
    have h1 := hφ.measure_ge (Metric.ball z R) measurableSet_ball
    simpa [BOC.volume_ball_complex z hR.le, ENNReal.ofReal_mul hm.le, mul_assoc] using h1
  have hdiff_le : μ (Metric.ball z (R + ρ) \ Metric.ball z R) ≤
      ENNReal.ofReal (M * Real.pi * (2 * R * ρ + ρ ^ 2)) := by
    have h1 := hφ.measure_le (Metric.ball z (R + ρ) \ Metric.ball z R)
      ((measurableSet_ball (x := z) (ε := R + ρ)).diff measurableSet_ball)
    rw [hdiff_vol, ← ENNReal.ofReal_mul hM.le] at h1
    simpa only [mul_assoc] using h1
  have hdiff_ratio : μ (Metric.ball z (R + ρ) \ Metric.ball z R) ≤
      ENNReal.ofReal ((M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) * μ (Metric.ball z R) := by
    calc μ (Metric.ball z (R + ρ) \ Metric.ball z R)
        ≤ ENNReal.ofReal (M * Real.pi * (2 * R * ρ + ρ ^ 2)) := hdiff_le
      _ = ENNReal.ofReal ((M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) *
            ENNReal.ofReal (m * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hm0 : m ≠ 0 := hm.ne'
          have hR0 : R ≠ 0 := hR.ne'
          field_simp
      _ ≤ ENNReal.ofReal ((M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) * μ (Metric.ball z R) := by
          gcongr
  have hsplit : μ (Metric.ball z (R + ρ)) =
      μ (Metric.ball z R) + μ (Metric.ball z (R + ρ) \ Metric.ball z R) := by
    rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_ball (x := z) (ε := R + ρ)).diff measurableSet_ball),
      Set.union_sdiff_cancel hsub]
  rw [hsplit, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add_right hdiff_ratio _

private lemma densityQuot_le_of_counting {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {I S : Set ℂ}
    (hI_sep : IsSeparated I) (hsep : IsSeparated S)
    {ε ρ : ℝ} (hε1 : ε < 1) (hρ : 0 < ρ)
    (hcount : ∀ (z : ℂ) {R : ℝ}, 0 < R →
      (1 - ε) * ((BOC.IsSeparated.finite_inter_ball hI_sep z R).toFinset.card : ℝ) ≤
        ((BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).toFinset.card : ℝ))
    (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (1 - ε) * densityQuot μ I R z ≤
      ENNReal.ofReal (1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) *
        densityQuot μ S (R + ρ) z := by
  have hI_enc : ((I ∩ Metric.ball z R).encard : ℝ≥0∞) =
      ((BOC.IsSeparated.finite_inter_ball hI_sep z R).toFinset.card : ℝ≥0∞) := by
    rw [(BOC.IsSeparated.finite_inter_ball hI_sep z R).encard_eq_coe_toFinset_card]
    simp
  have hS_enc : ((S ∩ Metric.ball z (R + ρ)).encard : ℝ≥0∞) =
      ((BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).toFinset.card : ℝ≥0∞) := by
    rw [(BOC.IsSeparated.finite_inter_ball hsep z (R + ρ)).encard_eq_coe_toFinset_card]
    simp
  have hcount_enn : ENNReal.ofReal (1 - ε) * ((I ∩ Metric.ball z R).encard : ℝ≥0∞) ≤
      ((S ∩ Metric.ball z (R + ρ)).encard : ℝ≥0∞) := by
    rw [hI_enc, hS_enc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hε1.le)]
    exact ENNReal.ofReal_le_ofReal (hcount z hR)
  obtain ⟨hμR_pos, hμR_top⟩ := mu_ball_pos_and_ne_top hφ z hR
  obtain ⟨hμRp_pos, hμRp_top⟩ := mu_ball_pos_and_ne_top hφ z (by linarith : 0 < R + ρ)
  have hS_eq : ((S ∩ Metric.ball z (R + ρ)).encard : ℝ≥0∞) =
      densityQuot μ S (R + ρ) z * μ (Metric.ball z (R + ρ)) := by
    rw [densityQuot, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hμRp_pos.ne' hμRp_top,
      mul_one]
  have hI_eq : densityQuot μ I R z =
      ((I ∩ Metric.ball z R).encard : ℝ≥0∞) * (μ (Metric.ball z R))⁻¹ := by
    rw [densityQuot, div_eq_mul_inv]
  calc ENNReal.ofReal (1 - ε) * densityQuot μ I R z
      = (ENNReal.ofReal (1 - ε) * ((I ∩ Metric.ball z R).encard : ℝ≥0∞)) *
          (μ (Metric.ball z R))⁻¹ := by rw [hI_eq, mul_assoc]
    _ ≤ ((S ∩ Metric.ball z (R + ρ)).encard : ℝ≥0∞) * (μ (Metric.ball z R))⁻¹ := by gcongr
    _ = (densityQuot μ S (R + ρ) z * μ (Metric.ball z (R + ρ))) * (μ (Metric.ball z R))⁻¹ := by
        rw [hS_eq]
    _ ≤ (densityQuot μ S (R + ρ) z *
          (ENNReal.ofReal (1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) * μ (Metric.ball z R))) *
          (μ (Metric.ball z R))⁻¹ := by gcongr; exact mu_ball_ratio_bound hφ hρ z hR
    _ = ENNReal.ofReal (1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) *
          densityQuot μ S (R + ρ) z := by
        rw [mul_assoc (densityQuot μ S (R + ρ) z), mul_assoc,
          ENNReal.mul_inv_cancel hμR_pos.ne' hμR_top, mul_one, mul_comm]

private lemma map_add_const_atTop_eq (ρ : ℝ) : Filter.map (· + ρ) atTop = (atTop : Filter ℝ) := by
  have h1 : Tendsto (· + ρ) atTop atTop := tendsto_atTop_add_const_right atTop ρ tendsto_id
  have h2 : Tendsto (· - ρ) atTop atTop := tendsto_atTop_add_const_right atTop (-ρ) tendsto_id
  refine le_antisymm h1 fun s hs ↦ ?_
  have hmem : (· - ρ) ⁻¹' ((· + ρ) ⁻¹' s) ∈ atTop := h2 hs
  simpa [Set.preimage_preimage, sub_add_cancel] using hmem

private lemma limsup_shift_eq (g : ℝ → ℝ≥0∞) (ρ : ℝ) :
    limsup (fun R ↦ g (R + ρ)) atTop = limsup g atTop := by
  rw [limsup, limsup]
  change limsSup (Filter.map (g ∘ (· + ρ)) atTop) = limsSup (Filter.map g atTop)
  rw [← Filter.map_map, map_add_const_atTop_eq ρ]

private lemma liminf_shift_eq (g : ℝ → ℝ≥0∞) (ρ : ℝ) :
    liminf (fun R ↦ g (R + ρ)) atTop = liminf g atTop := by
  rw [liminf, liminf]
  change limsInf (Filter.map (g ∘ (· + ρ)) atTop) = limsInf (Filter.map g atTop)
  rw [← Filter.map_map, map_add_const_atTop_eq ρ]

private lemma alpha_eventually_le {m M ρ δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, 1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2) ≤ 1 + δ := by
  have ht : Tendsto (fun R : ℝ ↦ (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ 2 * ρ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ ↦ ρ ^ 2 / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [mul_zero] using (h1.add h2).const_mul (M / m)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with R hR
  linarith

private lemma density_le_of_mul_le {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ENNReal.ofReal (1 - ε) * a ≤ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne a ∞ with rfl | ha_top
  · have h1 := h (1 / 2) (by norm_num) (by norm_num)
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at h1
    exact not_le_of_gt hlt h1
  · have hb_top : b ≠ ∞ := hlt.ne_top
    have hreal : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * a.toReal ≤ b.toReal := fun ε hε0 hε1 ↦ by
      have h1 := ENNReal.toReal_mono hb_top (h ε hε0 hε1)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
    have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * a.toReal) atTop (𝓝 a.toReal) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using ht.mul_const a.toReal
    have hle_real : a.toReal ≤ b.toReal :=
      le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
        exact hreal (1 / ((n : ℝ) + 2)) (by positivity) hn1)
    have hle : a ≤ b := by
      rw [← ENNReal.ofReal_toReal ha_top, ← ENNReal.ofReal_toReal hb_top]
      exact ENNReal.ofReal_le_ofReal hle_real
    exact not_le_of_gt hlt hle

/-- **Lemma 4 (Ramanathan–Steger comparison lemma, pp. 256–258):** If `I` is an interpolating
sequence for `𝓕^2_φ` and `S` is a uniformly separated sampling sequence for `𝓕^2_φ`, then
`D^+_φ(I) ≤ D^+_φ(S)` and `D^-_φ(I) ≤ D^-_φ(S)`. -/
theorem lemma4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {I S : Set ℂ}
    (hI : IsInterpolating φ 2 I) (hsep : IsSeparated S) (hS : IsSampling φ 2 S) :
    upperDensity μ I ≤ upperDensity μ S ∧ lowerDensity μ I ≤ lowerDensity μ S := by
  have hI_sep : IsSeparated I := prop3 hφ (by norm_num) hI
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (1 - ε) * upperDensity μ I ≤ upperDensity μ S ∧
      ENNReal.ofReal (1 - ε) * lowerDensity μ I ≤ lowerDensity μ S := by
    intro ε hε0 hε1
    obtain ⟨ρ, hρ, hcount⟩ := counting_comparison_of_eps hφ hI_sep hI hsep hS hε0
    have hsup_le : ∀ᶠ R : ℝ in atTop,
        ENNReal.ofReal (1 - ε) * (⨆ z : ℂ, densityQuot μ I R z) ≤
          ENNReal.ofReal (1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) *
            (⨆ z : ℂ, densityQuot μ S (R + ρ) z) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [ENNReal.mul_iSup]
      refine iSup_le fun z ↦ (densityQuot_le_of_counting hφ hI_sep hsep hε1 hρ hcount z hR).trans ?_
      gcongr
      exact le_iSup (fun z ↦ densityQuot μ S (R + ρ) z) z
    have hinf_le : ∀ᶠ R : ℝ in atTop,
        ENNReal.ofReal (1 - ε) * (⨅ z : ℂ, densityQuot μ I R z) ≤
          ENNReal.ofReal (1 + (M / m) * (2 * ρ / R + ρ ^ 2 / R ^ 2)) *
            (⨅ z : ℂ, densityQuot μ S (R + ρ) z) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      conv_rhs => rw [ENNReal.mul_iInf (by simp)]
      refine le_iInf fun z ↦ ?_
      have h1 : ENNReal.ofReal (1 - ε) * (⨅ w : ℂ, densityQuot μ I R w) ≤
          ENNReal.ofReal (1 - ε) * densityQuot μ I R z :=
        mul_le_mul_of_nonneg_left (iInf_le _ z) zero_le
      exact h1.trans (densityQuot_le_of_counting hφ hI_sep hsep hε1 hρ hcount z hR)
    have h_delta : ∀ δ : ℝ, 0 < δ →
        ENNReal.ofReal (1 - ε) * upperDensity μ I ≤ ENNReal.ofReal (1 + δ) * upperDensity μ S ∧
        ENNReal.ofReal (1 - ε) * lowerDensity μ I ≤ ENNReal.ofReal (1 + δ) * lowerDensity μ S := by
      intro δ hδ
      have hα := alpha_eventually_le (m := m) (M := M) (ρ := ρ) hδ
      constructor
      · have h_ev : ∀ᶠ R : ℝ in atTop,
            ENNReal.ofReal (1 - ε) * (⨆ z : ℂ, densityQuot μ I R z) ≤
              ENNReal.ofReal (1 + δ) * (⨆ z : ℂ, densityQuot μ S (R + ρ) z) := by
          filter_upwards [hsup_le, hα] with R hR1 hR2
          exact hR1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hR2) zero_le)
        calc ENNReal.ofReal (1 - ε) * upperDensity μ I
            = limsup (fun R ↦ ENNReal.ofReal (1 - ε) * ⨆ z : ℂ, densityQuot μ I R z) atTop := by
              rw [upperDensity, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          _ ≤ limsup (fun R ↦ ENNReal.ofReal (1 + δ) *
                ⨆ z : ℂ, densityQuot μ S (R + ρ) z) atTop := limsup_le_limsup h_ev
          _ = ENNReal.ofReal (1 + δ) * upperDensity μ S := by
              rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
                limsup_shift_eq (fun R ↦ ⨆ z : ℂ, densityQuot μ S R z) ρ, upperDensity]
      · have h_ev : ∀ᶠ R : ℝ in atTop,
            ENNReal.ofReal (1 - ε) * (⨅ z : ℂ, densityQuot μ I R z) ≤
              ENNReal.ofReal (1 + δ) * (⨅ z : ℂ, densityQuot μ S (R + ρ) z) := by
          filter_upwards [hinf_le, hα] with R hR1 hR2
          exact hR1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hR2) zero_le)
        calc ENNReal.ofReal (1 - ε) * lowerDensity μ I
            = liminf (fun R ↦ ENNReal.ofReal (1 - ε) * ⨅ z : ℂ, densityQuot μ I R z) atTop := by
              rw [lowerDensity, ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          _ ≤ liminf (fun R ↦ ENNReal.ofReal (1 + δ) *
                ⨅ z : ℂ, densityQuot μ S (R + ρ) z) atTop := liminf_le_liminf h_ev
          _ = ENNReal.ofReal (1 + δ) * lowerDensity μ S := by
              rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top,
                liminf_shift_eq (fun R ↦ ⨅ z : ℂ, densityQuot μ S R z) ρ, lowerDensity]
    have h_let_delta : ∀ a b : ℝ≥0∞,
        (∀ δ : ℝ, 0 < δ → a ≤ ENNReal.ofReal (1 + δ) * b) → a ≤ b := fun a b hab ↦ by
      by_contra hlt
      push Not at hlt
      rcases eq_or_ne b ∞ with rfl | hb_top
      · exact not_le_of_gt hlt le_top
      · have ha_top : a ≠ ∞ := by
          have h1 := hab 1 one_pos
          exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb_top.lt_top)).ne
        have hlim : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * b.toReal)
            atTop (𝓝 b.toReal) := by
          have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa using ht.mul_const b.toReal
        have hle_real : a.toReal ≤ b.toReal :=
          ge_of_tendsto hlim (Eventually.of_forall fun n ↦ by
            have h1 := ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb_top)
              (hab (1 / ((n : ℝ) + 1)) (by positivity))
            have hpos : 0 ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at h1)
        have hle : a ≤ b := by
          rw [← ENNReal.ofReal_toReal ha_top, ← ENNReal.ofReal_toReal hb_top]
          exact ENNReal.ofReal_le_ofReal hle_real
        exact not_le_of_gt hlt hle
    exact ⟨h_let_delta _ _ (fun δ hδ ↦ (h_delta δ hδ).1),
      h_let_delta _ _ (fun δ hδ ↦ (h_delta δ hδ).2)⟩
  exact ⟨density_le_of_mul_le (fun ε h0 h1 ↦ (h_eps ε h0 h1).1),
    density_le_of_mul_le (fun ε h0 h1 ↦ (h_eps ε h0 h1).2)⟩

end BD
