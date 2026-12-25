/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates

/-!
# The Banach space `𝓕^p_φ` as a bundled type

For a bounded-Laplacian weight `φ` and `1 ≤ p ≤ ∞`, `FockSpaceElt hφ hp` is the type of entire
functions `f` with `‖f‖_{p,φ} < ∞` (`MemFock φ p f`), equipped with the structure of a complex
Banach space (`NormedAddCommGroup`, `NormedSpace ℂ`, `CompleteSpace`).  As a consequence we get
`fock_exists_limit`, a Cauchy-limit lemma for sequences in `𝓕^p_φ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- The weighted norm of the zero function vanishes. -/
lemma fockNorm_zero (φ : ℂ → ℝ) (p : ℝ≥0∞) : fockNorm φ p 0 = 0 := by
  by_cases hp' : p = ∞
  · subst hp'
    simp [fockNorm]
  · simp [fockNorm, hp']

/-- Triangle inequality for `fockNorm` (`1 ≤ p`). -/
lemma fockNorm_add_le (φ : ℂ → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℂ → ℂ) :
    fockNorm φ p (f + g) ≤ fockNorm φ p f + fockNorm φ p g := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [fockNorm, ↓reduceIte]
    refine iSup_le fun z ↦ ?_
    calc ENNReal.ofReal (‖(f + g) z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal ((‖f z‖ + ‖g z‖) * Real.exp (-φ z)) := by
          gcongr; exact norm_add_le _ _
      _ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) + ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) := by
          rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ (⨆ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) +
            (⨆ w, ENNReal.ofReal (‖g w‖ * Real.exp (-φ w))) :=
          add_le_add (le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) z)
            (le_iSup (fun w ↦ ENNReal.ofReal (‖g w‖ * Real.exp (-φ w))) z)
  · simp only [fockNorm, ite_eq_right hp']
    have heq : (fun z ↦ (f + g) z * (Real.exp (-φ z) : ℂ)) =
        (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) + (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [add_mul]
    rw [heq]
    exact eLpNorm_add_le hp

/-- Homogeneity of `fockNorm`. -/
lemma fockNorm_smul (φ : ℂ → ℝ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ p (c • f) = ENNReal.ofReal ‖c‖ * fockNorm φ p f := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [fockNorm, ↓reduceIte, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc,
      ENNReal.ofReal_mul (norm_nonneg c), ENNReal.mul_iSup]
  · simp only [fockNorm, ite_eq_right hp']
    have heq : (fun z ↦ (c • f) z * (Real.exp (-φ z) : ℂ)) =
        c • (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [mul_assoc]
    rw [heq, eLpNorm_const_smul]
    congr 1
    simp [eNorm_eq_nnNorm, ENNReal.ofReal]

/-- The Fock space `𝓕^p_φ` as a type: entire functions `f` with `‖f‖_{p,φ} < ∞`. -/
structure FockSpaceElt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) where
  /-- The underlying function. -/
  toFun : ℂ → ℂ
  /-- Membership of the function in `𝓕^p_φ`. -/
  mem : MemFock φ p toFun

/-- Extensionality for `FockSpaceElt`. -/
lemma FockSpaceElt.ext {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f g : FockSpaceElt hφ hp} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; congr

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Zero (FockSpaceElt hφ hp) :=
  ⟨⟨0, differentiable_const 0, by rw [fockNorm_zero]; exact ENNReal.zero_lt_top⟩⟩

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Add (FockSpaceElt hφ hp) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.mem.1.add g.mem.1,
    (fockNorm_add_le φ hp f.toFun g.toFun).trans_lt (ENNReal.add_lt_top.mpr ⟨f.mem.2, g.mem.2⟩)⟩⟩

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Neg (FockSpaceElt hφ hp) :=
  ⟨fun f ↦ ⟨-f.toFun, f.mem.1.neg, by
    have heq : -f.toFun = (-1 : ℂ) • f.toFun := by ext z; simp
    rw [heq, fockNorm_smul]
    simp [f.mem.2]⟩⟩

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    AddCommGroup (FockSpaceElt hφ hp) where
  sub f g := ⟨f.toFun - g.toFun, f.mem.1.sub g.mem.1, by
    have heq : f.toFun - g.toFun = f.toFun + (-1 : ℂ) • g.toFun := by ext z; simp [sub_eq_add_neg]
    rw [heq]
    refine (fockNorm_add_le φ hp _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨f.mem.2, ?_⟩)
    rw [fockNorm_smul]
    simp [g.mem.2]⟩
  add_assoc _ _ _ := FockSpaceElt.ext (add_assoc _ _ _)
  zero_add _ := FockSpaceElt.ext (zero_add _)
  add_zero _ := FockSpaceElt.ext (add_zero _)
  neg_add_cancel _ := FockSpaceElt.ext (neg_add_cancel _)
  add_comm _ _ := FockSpaceElt.ext (add_comm _ _)
  sub_eq_add_neg _ _ := FockSpaceElt.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Module ℂ (FockSpaceElt hφ hp) where
  smul c f := ⟨c • f.toFun, f.mem.1.const_smul c, by
    rw [fockNorm_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.mem.2⟩
  one_smul _ := FockSpaceElt.ext (one_smul _ _)
  mul_smul _ _ _ := FockSpaceElt.ext (mul_smul _ _ _)
  smul_zero _ := FockSpaceElt.ext (smul_zero _)
  smul_add _ _ _ := FockSpaceElt.ext (smul_add _ _ _)
  add_smul _ _ _ := FockSpaceElt.ext (add_smul _ _ _)
  zero_smul _ := FockSpaceElt.ext (zero_smul _ _)

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Norm (FockSpaceElt hφ hp) :=
  ⟨fun f ↦ (fockNorm φ p f.toFun).toReal⟩

/-- The `NormedSpace.Core` structure on `𝓕^p_φ`, with `‖f‖ = (fockNorm φ p f).toReal`. -/
lemma FockSpaceElt.normedSpaceCore {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    NormedSpace.Core ℂ (FockSpaceElt hφ hp) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (fockNorm φ p (c • f.toFun)).toReal = ‖c‖ * (fockNorm φ p f.toFun).toReal
    rw [fockNorm_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]
  norm_triangle f g := by
    change (fockNorm φ p (f.toFun + g.toFun)).toReal ≤
      (fockNorm φ p f.toFun).toReal + (fockNorm φ p g.toFun).toReal
    calc (fockNorm φ p (f.toFun + g.toFun)).toReal
        ≤ (fockNorm φ p f.toFun + fockNorm φ p g.toFun).toReal :=
          ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨f.mem.2, g.mem.2⟩).ne
            (fockNorm_add_le φ hp f.toFun g.toFun)
      _ = (fockNorm φ p f.toFun).toReal + (fockNorm φ p g.toFun).toReal :=
          ENNReal.toReal_add f.mem.2.ne g.mem.2.ne
  norm_eq_zero_iff f := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : fockNorm φ p f.toFun = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right f.mem.2.ne
      obtain ⟨C, _, hpt⟩ := lemma1_pointwise M (lt_of_lt_of_le hφ.hm hφ.hmM)
      refine FockSpaceElt.ext (funext fun z ↦ ?_)
      have hz := hpt φ μ m hφ p hp f.toFun f.mem z
      rw [h0, mul_zero] at hz
      have hle0 : ‖f.toFun z‖ * Real.exp (-φ z) ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp (le_antisymm hz bot_le)
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hle0 (Real.exp_pos _))
    · subst h
      change (fockNorm φ p 0).toReal = 0
      simp [fockNorm_zero]

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    NormedAddCommGroup (FockSpaceElt hφ hp) :=
  NormedAddCommGroup.ofCore (FockSpaceElt.normedSpaceCore hφ hp)

instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    NormedSpace ℂ (FockSpaceElt hφ hp) :=
  NormedSpace.ofCore (FockSpaceElt.normedSpaceCore hφ hp)


/-- Pointwise evaluation bound on `𝓕^p_φ`: `|f(z)| ≤ C e^{φ(z)} ‖f‖_{p,φ}` with `C` independent of
`f` and `z` (Lemma 1 of the paper). -/
lemma FockSpaceElt.exists_norm_apply_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : FockSpaceElt hφ hp) (z : ℂ),
      ‖f.toFun z‖ ≤ C * Real.exp (φ z) * ‖f‖ := by
  obtain ⟨C, hC, hpt⟩ := lemma1_pointwise M (lt_of_lt_of_le hφ.hm hφ.hmM)
  refine ⟨C, hC, fun f z ↦ ?_⟩
  have hz := hpt φ μ m hφ p hp f.toFun f.mem z
  rw [← ENNReal.ofReal_toReal f.mem.2.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
  have hmul := mul_le_mul_of_nonneg_right hz (Real.exp_pos (φ z)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  calc ‖f.toFun z‖ ≤ C * ‖f‖ * Real.exp (φ z) := hmul
    _ = C * Real.exp (φ z) * ‖f‖ := by ring

/-- A norm-summable series in `𝓕^p_φ` is pointwise summable. -/
lemma FockSpaceElt.summable_apply {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {fs : ℕ → FockSpaceElt hφ hp} (hsum : Summable fun k ↦ ‖fs k‖) (z : ℂ) :
    Summable fun k ↦ (fs k).toFun z := by
  obtain ⟨C, _, hC⟩ := FockSpaceElt.exists_norm_apply_le hφ hp
  exact Summable.of_norm_bounded (g := fun k ↦ C * Real.exp (φ z) * ‖fs k‖)
    (hsum.mul_left _) fun k ↦ hC (fs k) z

/-- The `ℝ≥0∞`-valued sum of the norms of a norm-summable family is finite. -/
lemma FockSpaceElt.tsum_fockNorm_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {fs : ℕ → FockSpaceElt hφ hp} (hsum : Summable fun k ↦ ‖fs k‖) :
    (∑' k, fockNorm φ p (fs k).toFun) < ∞ := by
  have heq : (fun k ↦ fockNorm φ p (fs k).toFun) = fun k ↦ ENNReal.ofReal ‖fs k‖ := by
    ext k; exact (ENNReal.ofReal_toReal (fs k).mem.2.ne).symm
  rw [heq]
  exact hsum.tsum_ofReal_lt_top

/-- Finite sums in `𝓕^p_φ` are computed pointwise. -/
lemma FockSpaceElt.toFun_sum_range {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (fs : ℕ → FockSpaceElt hφ hp) (N : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range N, fs k).toFun z = ∑ k ∈ Finset.range N, (fs k).toFun z := by
  induction N with
  | zero => rfl
  | succ n ih => simp [Finset.sum_range_succ, ← ih]; rfl

/-- Tail estimate in a norm-summable series: the norm of the `N`-th remainder `S - ∑_{k<N} fs k`,
where `S` is the pointwise sum, is at most `∑_k ‖fs (k + N)‖`. -/
lemma FockSpaceElt.norm_sub_sum_range_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    {hφ : IsBoundedLapWeight φ μ m M} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {fs : ℕ → FockSpaceElt hφ hp} (hsum : Summable fun k ↦ ‖fs k‖)
    (S : FockSpaceElt hφ hp) (hS : S.toFun = fun z ↦ ∑' k, (fs k).toFun z) (N : ℕ) :
    ‖S - ∑ k ∈ Finset.range N, fs k‖ ≤ ∑' k, ‖fs (k + N)‖ := by
  have hdiff_eq : (S - ∑ k ∈ Finset.range N, fs k).toFun =
      fun z ↦ ∑' k, (fs (k + N)).toFun z := by
    ext z
    change S.toFun z - (∑ k ∈ Finset.range N, fs k).toFun z = ∑' k, (fs (k + N)).toFun z
    rw [FockSpaceElt.toFun_sum_range]
    have hsplit := (FockSpaceElt.summable_apply hsum z).sum_add_tsum_nat_add N
    rw [hS]
    simp only
    rw [← hsplit, add_sub_cancel_left]
  have hsum_tail : Summable fun k ↦ ‖fs (k + N)‖ := hsum.comp_injective (add_left_injective N)
  have hfin := FockSpaceElt.tsum_fockNorm_lt_top (fs := fun k ↦ fs (k + N)) hsum_tail
  obtain ⟨_, htail_norm, _⟩ := fock_tsum_memFock hφ hp (fun k ↦ (fs (k + N)).mem) hfin
  have hnorm_le : fockNorm φ p (S - ∑ k ∈ Finset.range N, fs k).toFun ≤
      ENNReal.ofReal (∑' k, ‖fs (k + N)‖) := by
    rw [hdiff_eq]
    refine htail_norm.trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_tail]
    congr 1; ext k
    exact (ENNReal.ofReal_toReal (fs (k + N)).mem.2.ne).symm
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)] at hle

/-- `𝓕^p_φ` is complete (a Banach space). -/
instance {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    CompleteSpace (FockSpaceElt hφ hp) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun fs hsum ↦ ?_
  obtain ⟨hS_mem, _, _⟩ := fock_tsum_memFock hφ hp (fun k ↦ (fs k).mem)
    (FockSpaceElt.tsum_fockNorm_lt_top hsum)
  refine ⟨⟨fun z ↦ ∑' k, (fs k).toFun z, hS_mem⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_sum_nat_add fun k ↦ ‖fs k‖)
  rw [norm_sub_rev]
  exact FockSpaceElt.norm_sub_sum_range_le hsum _ rfl N

/-- Cauchy-limit lemma: if `F n ∈ 𝓕^p_φ` and `‖F n - F m‖ ≤ b n + b m` with `b → 0`, then `F n`
converges pointwise to some `G ∈ 𝓕^p_φ`. -/
lemma fock_exists_limit {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MemFock φ p (F n)) {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (hFb : ∀ n k, fockNorm φ p (F n - F k) ≤ b n + b k) :
    ∃ G : ℂ → ℂ, MemFock φ p G ∧ ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (G z)) := by
  let x : ℕ → FockSpaceElt hφ hp := fun n ↦ ⟨F n, hF n⟩
  have hcau : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hb (ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [dist_eq_norm]
    change (fockNorm φ p (F n - F k)).toReal < ε
    have h1 : fockNorm φ p (F n - F k) ≤ ENNReal.ofReal (ε / 2) := by
      refine (hFb n k).trans ?_
      calc b n + b k ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
            add_le_add (hN n hn) (hN k hk)
        _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨y.toFun, y.mem, fun z ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := FockSpaceElt.exists_norm_apply_le hφ hp
  have hnorm : Tendsto (fun n ↦ ‖x n - y‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hy
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n ↦ C * Real.exp (φ z) * ‖x n - y‖) atTop (𝓝 0) := by
    simpa using hnorm.const_mul (C * Real.exp (φ z))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hC (x n - y) z) h0

end BD
