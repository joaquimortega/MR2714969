/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary.FockBanach

/-!
# M04 — Basic necessary conditions for sampling and interpolation (Propositions 1–3)

Formalization of Propositions 1, 2, and 3 (§3, pp. 253–254), together with the non-circular proof
that every interpolating sequence has finite interpolation constant `interpConst φ p Γ < ∞`
(via the Open Mapping Theorem on the graph-norm Banach space, NOTEBOOK N-08).

See `blueprint/M04_BasicNecessary.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Proposition 1: Plancherel–Pólya upper bound ↔ finite union of separated sets -/

private lemma card_ball_le_of_pp_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Γ : Set ℂ}
    {C : ℝ≥0} (hC : ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f) :
    ∃ r₀ : ℝ, ∃ N₀ : ℕ, 0 < r₀ ∧
      ∀ z : ℂ, ∃ hfin : (Γ ∩ ball z r₀).Finite, hfin.toFinset.card ≤ N₀ := by
  obtain ⟨K₀, hK₀, hpeak⟩ := exists_uniform_peak hφ hp
  obtain ⟨C₁, hC₁, hLip⟩ := lemma1_lipschitz M 1 (lt_of_lt_of_le hφ.hm hφ.hmM) le_rfl
  set r₀ : ℝ := min 1 (1 / (2 * C₁ * (K₀ : ℝ)))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_one : r₀ ≤ 1 := min_le_left _ _
  have hr₀_bound : C₁ * (K₀ : ℝ) * r₀ ≤ 1 / 2 := by
    have h1 : r₀ ≤ 1 / (2 * C₁ * (K₀ : ℝ)) := min_le_right _ _
    calc C₁ * (K₀ : ℝ) * r₀
        ≤ C₁ * (K₀ : ℝ) * (1 / (2 * C₁ * (K₀ : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
  set N₀ : ℕ := ⌊(2 * (C : ℝ) * (K₀ : ℝ)) ^ q⌋₊
  have hcard : ∀ z : ℂ, ∀ t : Finset ℂ, (t : Set ℂ) ⊆ Γ ∩ ball z r₀ → t.card ≤ N₀ := by
    intro z t ht
    obtain ⟨f, hf, hfz, hf_norm⟩ := hpeak z
    have hlow : ∀ w ∈ t, (1 / 2 : ℝ) ≤ ‖f w‖ * Real.exp (-φ w) := by
      intro w hw
      have hw_ball : w ∈ ball z r₀ := (ht hw).2
      have hdist : dist z w ≤ 1 := le_of_lt (lt_of_lt_of_le (mem_ball'.mp hw_ball) hr₀_one)
      have hosc := hLip φ μ m hφ p hp f hf z w hdist
      simp only [Real.rpow_one, neg_one_mul] at hosc
      have hfz_val : ‖f z‖ * Real.exp (-φ z) = 1 := by
        rw [hfz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        simp
      have hfn_le : (fockNorm φ p f).toReal ≤ (K₀ : ℝ) := by
        simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hf_norm
      have hdist_r₀ : dist z w ≤ r₀ := le_of_lt (mem_ball'.mp hw_ball)
      have hle1 : |1 - ‖f w‖ * Real.exp (-φ w)| ≤ 1 / 2 := by
        calc |1 - ‖f w‖ * Real.exp (-φ w)|
            = |‖f z‖ * Real.exp (-φ z) - ‖f w‖ * Real.exp (-φ w)| := by rw [hfz_val]
          _ ≤ C₁ * (fockNorm φ p f).toReal * dist z w := hosc
          _ ≤ C₁ * (K₀ : ℝ) * r₀ := by gcongr
          _ ≤ 1 / 2 := hr₀_bound
      linarith [(abs_le.mp hle1).2]
    let t' : Finset Γ := t.attach.map
      ⟨fun x ↦ ⟨x.1, (ht x.2).1⟩, fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have ht'_card : t'.card = t.card := by simp [t']
    have hsum_le : (t.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ^ q ≤
        (seqNorm φ p Γ f) ^ q := by
      calc (t.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ^ q
          = ∑ _x ∈ t', ENNReal.ofReal (1 / 2) ^ q := by
              rw [Finset.sum_const, nsmul_eq_mul, ht'_card]
        _ ≤ ∑ x ∈ t', ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ^ q := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              simp only [t', Finset.mem_map, Finset.mem_attach, true_and] at hx
              rcases hx with ⟨⟨w, hw⟩, hxw⟩
              have hw_eq : (x : ℂ) = w := congrArg Subtype.val hxw.symm
              rw [hw_eq]
              gcongr
              exact hlow w hw
        _ ≤ ∑' x : Γ, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ^ q := sum_le_tsum t'
        _ = (seqNorm φ p Γ f) ^ q := by
              rw [seqNorm, ite_eq_right hp', ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
                ENNReal.rpow_one]
    have hseq_le : (seqNorm φ p Γ f) ^ q ≤ ENNReal.ofReal (((C : ℝ) * (K₀ : ℝ)) ^ q) := by
      have h1 : seqNorm φ p Γ f ≤ (C : ℝ≥0∞) * (K₀ : ℝ≥0∞) :=
        (hC f hf).trans (mul_le_mul_of_nonneg_left hf_norm zero_le)
      calc (seqNorm φ p Γ f) ^ q
          ≤ ((C : ℝ≥0∞) * (K₀ : ℝ≥0∞)) ^ q := ENNReal.rpow_le_rpow h1 hq_pos.le
        _ = ENNReal.ofReal (((C : ℝ) * (K₀ : ℝ)) ^ q) := by
            rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
    have hcomb := hsum_le.trans hseq_le
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
    have hreal : (t.card : ℝ) ≤ (2 * (C : ℝ) * (K₀ : ℝ)) ^ q := by
      have hmul : (2 : ℝ) ^ q * ((1 / 2 : ℝ) ^ q) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        norm_num
      calc (t.card : ℝ)
          = (t.card : ℝ) * ((1 / 2 : ℝ) ^ q) * (2 : ℝ) ^ q := by
              rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ q), hmul, mul_one]
        _ ≤ ((C : ℝ) * (K₀ : ℝ)) ^ q * (2 : ℝ) ^ q := by gcongr
        _ = (2 * (C : ℝ) * (K₀ : ℝ)) ^ q := by
            rw [mul_comm _ ((2 : ℝ) ^ q), ← Real.mul_rpow (by positivity) (by positivity),
              mul_assoc]
    exact Nat.le_floor hreal
  refine ⟨r₀, N₀, hr₀_pos, fun z ↦ ?_⟩
  have hfin : (Γ ∩ ball z r₀).Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (N₀ + 1)
    have := hcard z t ht
    omega
  exact ⟨hfin, hcard z hfin.toFinset (by rw [Set.Finite.coe_toFinset])⟩

private lemma square_subset_ball {r₀ : ℝ} (hr₀ : 0 < r₀) (a b : ℤ) :
    {w : ℂ | (a : ℝ) * (r₀ / 2) ≤ w.re ∧ w.re < ((a : ℝ) + 1) * (r₀ / 2) ∧
      (b : ℝ) * (r₀ / 2) ≤ w.im ∧ w.im < ((b : ℝ) + 1) * (r₀ / 2)} ⊆
    ball ⟨((a : ℝ) + 1 / 2) * (r₀ / 2), ((b : ℝ) + 1 / 2) * (r₀ / 2)⟩ r₀ := by
  set s := r₀ / 2
  intro w ⟨ha1, ha2, hb1, hb2⟩
  rw [mem_ball, dist_eq_norm]
  set z : ℂ := ⟨((a : ℝ) + 1 / 2) * s, ((b : ℝ) + 1 / 2) * s⟩
  have hre : |(w - z).re| ≤ s / 2 := by
    rw [sub_re, abs_le]
    constructor <;> dsimp [z] <;> linarith
  have him : |(w - z).im| ≤ s / 2 := by
    rw [sub_im, abs_le]
    constructor <;> dsimp [z] <;> linarith
  have hsq : ‖w - z‖ ^ 2 < r₀ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre2 : (w - z).re * (w - z).re ≤ (s / 2) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (w - z).re]) hre
    have him2 : (w - z).im * (w - z).im ≤ (s / 2) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (w - z).im]) him
    have hs2 : (s / 2) ^ 2 + (s / 2) ^ 2 < r₀ ^ 2 := by
      have : r₀ = 2 * s := by dsimp [s]; ring
      rw [this]
      nlinarith
    linarith
  nlinarith [norm_nonneg (w - z)]

private lemma dist_ge_of_parity_squares {s : ℝ} (hs : 0 < s) {a₁ b₁ a₂ b₂ : ℤ}
    {w₁ w₂ : ℂ} (hw₁_re1 : (a₁ : ℝ) * s ≤ w₁.re) (hw₁_re2 : w₁.re < ((a₁ : ℝ) + 1) * s)
    (hw₁_im1 : (b₁ : ℝ) * s ≤ w₁.im) (hw₁_im2 : w₁.im < ((b₁ : ℝ) + 1) * s)
    (hw₂_re1 : (a₂ : ℝ) * s ≤ w₂.re) (hw₂_re2 : w₂.re < ((a₂ : ℝ) + 1) * s)
    (hw₂_im1 : (b₂ : ℝ) * s ≤ w₂.im) (hw₂_im2 : w₂.im < ((b₂ : ℝ) + 1) * s)
    (ha : decide (a₁ % 2 = 0) = decide (a₂ % 2 = 0))
    (hb : decide (b₁ % 2 = 0) = decide (b₂ % 2 = 0))
    (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    s ≤ dist w₁ w₂ := by
  rw [dist_eq_norm]
  rcases hne with ha_ne | hb_ne
  · have hmod : a₁ % 2 = a₂ % 2 := by
      by_cases h1 : a₁ % 2 = 0 <;> by_cases h2 : a₂ % 2 = 0 <;> simp_all; omega
    have hstep : a₁ + 2 ≤ a₂ ∨ a₂ + 2 ≤ a₁ := by omega
    refine le_trans ?_ (Complex.abs_re_le_norm (w₁ - w₂))
    rw [sub_re]
    rcases hstep with h12 | h21
    · have hcast : ((a₁ : ℝ) + 2) * s ≤ (a₂ : ℝ) * s := by
        have : (a₁ : ℝ) + 2 ≤ (a₂ : ℝ) := by exact_mod_cast h12
        gcongr
      have : s ≤ w₂.re - w₁.re := by linarith
      exact this.trans ((neg_le_abs _).trans' (by linarith))
    · have hcast : ((a₂ : ℝ) + 2) * s ≤ (a₁ : ℝ) * s := by
        have : (a₂ : ℝ) + 2 ≤ (a₁ : ℝ) := by exact_mod_cast h21
        gcongr
      have : s ≤ w₁.re - w₂.re := by linarith
      exact this.trans (le_abs_self _)
  · have hmod : b₁ % 2 = b₂ % 2 := by
      by_cases h1 : b₁ % 2 = 0 <;> by_cases h2 : b₂ % 2 = 0 <;> simp_all; omega
    have hstep : b₁ + 2 ≤ b₂ ∨ b₂ + 2 ≤ b₁ := by omega
    refine le_trans ?_ (Complex.abs_im_le_norm (w₁ - w₂))
    rw [sub_im]
    rcases hstep with h12 | h21
    · have hcast : ((b₁ : ℝ) + 2) * s ≤ (b₂ : ℝ) * s := by
        have : (b₁ : ℝ) + 2 ≤ (b₂ : ℝ) := by exact_mod_cast h12
        gcongr
      have : s ≤ w₂.im - w₁.im := by linarith
      exact this.trans ((neg_le_abs _).trans' (by linarith))
    · have hcast : ((b₂ : ℝ) + 2) * s ≤ (b₁ : ℝ) * s := by
        have : (b₂ : ℝ) + 2 ≤ (b₁ : ℝ) := by exact_mod_cast h21
        gcongr
      have : s ≤ w₁.im - w₂.im := by linarith
      exact this.trans (le_abs_self _)

private lemma isFiniteUnionSeparated_of_ball_card_le {Γ : Set ℂ} {r₀ : ℝ} {N₀ : ℕ}
    (hr₀ : 0 < r₀) (hbound : ∀ z : ℂ, ∃ hfin : (Γ ∩ ball z r₀).Finite, hfin.toFinset.card ≤ N₀) :
    IsFiniteUnionSeparated Γ := by
  set s := r₀ / 2
  have hs : 0 < s := by positivity
  let Q : ℤ → ℤ → Set ℂ := fun a b ↦
    {w | (a : ℝ) * s ≤ w.re ∧ w.re < ((a : ℝ) + 1) * s ∧
      (b : ℝ) * s ≤ w.im ∧ w.im < ((b : ℝ) + 1) * s}
  have hQ_fin : ∀ a b : ℤ, (Γ ∩ Q a b).Finite := fun a b ↦
    (hbound _).1.subset (Set.inter_subset_inter_right _ (square_subset_ball hr₀ a b))
  let S : ℤ → ℤ → Finset ℂ := fun a b ↦ (hQ_fin a b).toFinset
  have hS_card : ∀ a b : ℤ, (S a b).card ≤ N₀ := fun a b ↦ by
    obtain ⟨hfin, hc⟩ := hbound ⟨((a : ℝ) + 1 / 2) * s, ((b : ℝ) + 1 / 2) * s⟩
    refine le_trans (Finset.card_le_card fun w hw ↦ ?_) hc
    rw [Set.Finite.mem_toFinset] at hw ⊢
    exact ⟨hw.1, square_subset_ball hr₀ a b hw.2⟩
  let piece : Bool × Bool × Fin N₀ → Set ℂ := fun ⟨c₁, c₂, j⟩ ↦
    {w | ∃ a b : ℤ, decide (a % 2 = 0) = c₁ ∧ decide (b % 2 = 0) = c₂ ∧
      ∃ h : (j : ℕ) < (S a b).toList.length, (S a b).toList[j] = w}
  have hpiece_sep : ∀ idx, IsSeparated (piece idx) := by
    rintro ⟨c₁, c₂, j⟩
    refine ⟨s, hs, ?_⟩
    rintro w₁ ⟨a₁, b₁, ha₁, hb₁, hj₁, rfl⟩ w₂ ⟨a₂, b₂, ha₂, hb₂, hj₂, rfl⟩ hne
    have hab_ne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra h
      push Not at h
      rcases h with ⟨rfl, rfl⟩
      exact hne rfl
    have hw₁ : (S a₁ b₁).toList[j] ∈ Q a₁ b₁ := by
      have hm := (List.getElem_mem hj₁)
      rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hm
      exact hm.2
    have hw₂ : (S a₂ b₂).toList[j] ∈ Q a₂ b₂ := by
      have hm := (List.getElem_mem hj₂)
      rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hm
      exact hm.2
    exact dist_ge_of_parity_squares hs hw₁.1 hw₁.2.1 hw₁.2.2.1 hw₁.2.2.2
      hw₂.1 hw₂.2.1 hw₂.2.2.1 hw₂.2.2.2 (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm) hab_ne
  have hcover : Γ = ⋃ idx, piece idx := by
    apply Set.Subset.antisymm
    · intro w hw
      set a := ⌊w.re / s⌋
      set b := ⌊w.im / s⌋
      have hwQ : w ∈ Q a b := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (le_div_iff₀ hs).mp (Int.floor_le _)
        · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
        · exact (le_div_iff₀ hs).mp (Int.floor_le _)
        · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
      have hwL : w ∈ (S a b).toList := by
        rw [Finset.mem_toList, Set.Finite.mem_toFinset]
        exact ⟨hw, hwQ⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwL
      have hjN : j < N₀ := hj.trans_le (by simpa [Finset.length_toList] using hS_card a b)
      exact Set.mem_iUnion.mpr ⟨(decide (a % 2 = 0), decide (b % 2 = 0), ⟨j, hjN⟩),
        ⟨a, b, rfl, rfl, hj, hjw⟩⟩
    · refine Set.iUnion_subset fun ⟨c₁, c₂, j⟩ w ⟨a, b, _, _, hj, hjw⟩ ↦ ?_
      have hwL : w ∈ (S a b).toList := hjw ▸ List.getElem_mem hj
      rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hwL
      exact hwL.1
  let e := Fintype.equivFin (Bool × Bool × Fin N₀)
  refine ⟨Fintype.card (Bool × Bool × Fin N₀), fun i ↦ piece (e.symm i),
    fun i ↦ hpiece_sep (e.symm i), ?_⟩
  rw [hcover]
  exact Set.Subset.antisymm
    (Set.iUnion_subset fun idx ↦ Set.subset_iUnion_of_subset (e idx) (by simp))
    (Set.iUnion_subset fun i ↦ Set.subset_iUnion_of_subset (e.symm i) Subset.rfl)

/-- **Proposition 1 (p. 253):** For `1 ≤ p < ∞`, the Plancherel–Pólya upper bound
`‖f|Γ‖_{φ,p} ≲ ‖f‖_{φ,p}` holds for all `f ∈ 𝓕^p_φ` if and only if `Γ` is a finite union of
uniformly separated sequences. -/
theorem prop1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    (∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f) ↔
      IsFiniteUnionSeparated Γ := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hΓ ↦ plancherel_polya hφ hΓ hp hp'⟩
  obtain ⟨r₀, N₀, hr₀, hbound⟩ := card_ball_le_of_pp_bound hφ hp hp' hC
  exact isFiniteUnionSeparated_of_ball_card_le hr₀ hbound

/-! ### Proposition 2: Extracting a uniformly separated sampling subsequence -/

private lemma exists_maximal_separated (Γ : Set ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Γ' ⊆ Γ, (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → δ ≤ dist a b) ∧
      ∀ γ ∈ Γ, ∃ γ' ∈ Γ', dist γ γ' < δ := by
  let S : Set (Set ℂ) := {A | A ⊆ Γ ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b}
  have hS_ne : (∅ : Set ℂ) ∈ S := ⟨empty_subset _, fun _ h ↦ h.elim⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hcS hs).1, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro a ⟨A, hAc, ha⟩ b ⟨B, hBc, hb⟩ hab
    rcases hc.total hAc hBc with hAB | hBA
    · exact (hcS hBc).2 a (hAB ha) b hb hab
    · exact (hcS hAc).2 a ha b (hBA hb) hab
  obtain ⟨Γ', _, hΓ'_max⟩ := zorn_subset_nonempty S hchain ∅ hS_ne
  refine ⟨Γ', hΓ'_max.prop.1, hΓ'_max.prop.2, fun γ hγ ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hmem : insert γ Γ' ∈ S := by
    refine ⟨Set.insert_subset_iff.mpr ⟨hγ, hΓ'_max.prop.1⟩, ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact hno b hb'
    · exact dist_comm b a ▸ hno a ha'
    · exact hΓ'_max.prop.2 a ha' b hb' hab
  have hγ_mem : γ ∈ Γ' := by
    have heq : insert γ Γ' = Γ' := (hΓ'_max.eq_of_subset hmem (Set.subset_insert _ _)).symm
    exact heq ▸ Set.mem_insert _ _
  have := hno γ hγ_mem
  rw [dist_self] at this
  linarith

private lemma prop2_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hS : IsSampling φ ∞ Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ ∞ Γ' := by
  obtain ⟨C, hC_pos, hC⟩ := hS
  obtain ⟨C₁, hC₁_pos, hLip⟩ := lemma1_lipschitz M 1 (lt_of_lt_of_le hφ.hm hφ.hmM) le_rfl
  set δ := min 1 (1 / (2 * (C : ℝ) * C₁))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨Γ', hΓ'_sub, hΓ'_sep, hΓ'_near⟩ := exists_maximal_separated Γ hδ_pos
  refine ⟨Γ', hΓ'_sub, ⟨δ, hδ_pos, hΓ'_sep⟩, 2 * C, by positivity, fun f hf ↦ ?_⟩
  refine ⟨fun h ↦ (h rfl).elim, ?_⟩
  rcases eq_or_ne (seqNorm φ ∞ Γ' f) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (by positivity))]
    exact le_top
  have hF_fin : fockNorm φ ∞ f < ∞ := hf.2
  have hseq_bound : seqNorm φ ∞ Γ f ≤ seqNorm φ ∞ Γ' f +
      ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := by
    simp only [seqNorm, ↓reduceIte]
    refine iSup₂_le fun γ hγ ↦ ?_
    obtain ⟨γ', hγ', hdist⟩ := hΓ'_near γ hγ
    have hdist1 : dist γ γ' ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hosc := hLip φ μ m hφ ∞ le_top f hf γ γ' hdist1
    simp only [Real.rpow_one, neg_one_mul] at hosc
    have hδ_bound : C₁ * (fockNorm φ ∞ f).toReal * dist γ γ' ≤
        (fockNorm φ ∞ f).toReal / (2 * (C : ℝ)) := by
      have h1 : δ ≤ 1 / (2 * (C : ℝ) * C₁) := min_le_right _ _
      calc C₁ * (fockNorm φ ∞ f).toReal * dist γ γ'
          ≤ C₁ * (fockNorm φ ∞ f).toReal * δ := by gcongr
        _ ≤ C₁ * (fockNorm φ ∞ f).toReal * (1 / (2 * (C : ℝ) * C₁)) := by gcongr
        _ = (fockNorm φ ∞ f).toReal / (2 * (C : ℝ)) := by field_simp
    have hle : ‖f γ‖ * Real.exp (-φ γ) ≤
        ‖f γ'‖ * Real.exp (-φ γ') + (fockNorm φ ∞ f).toReal / (2 * (C : ℝ)) := by
      linarith [(abs_le.mp hosc).2]
    calc ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))
        ≤ ENNReal.ofReal (‖f γ'‖ * Real.exp (-φ γ') + (fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) :=
            ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (‖f γ'‖ * Real.exp (-φ γ')) +
            ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := ENNReal.ofReal_add_le
      _ ≤ (⨆ γ ∈ Γ', ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) +
            ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) := by
            gcongr
            exact le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) γ' hγ'
  have hmain := (hC f hf).2.trans (mul_le_mul_of_nonneg_left hseq_bound zero_le)
  have hcancel : (C : ℝ≥0∞) * ENNReal.ofReal ((fockNorm φ ∞ f).toReal / (2 * (C : ℝ))) =
      ENNReal.ofReal ((fockNorm φ ∞ f).toReal / 2) := by
    have hC0 : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    congr 1
    field_simp
  rw [mul_add, hcancel] at hmain
  have hmainR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin, ENNReal.ofReal_ne_top⟩)
    hmain
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity)] at hmainR
  have hF_real : (fockNorm φ ∞ f).toReal ≤ 2 * (C : ℝ) * (seqNorm φ ∞ Γ' f).toReal := by
    linarith
  calc fockNorm φ ∞ f
      = ENNReal.ofReal (fockNorm φ ∞ f).toReal := (ENNReal.ofReal_toReal hF_fin.ne).symm
    _ ≤ ENNReal.ofReal (2 * (C : ℝ) * (seqNorm φ ∞ Γ' f).toReal) :=
        ENNReal.ofReal_le_ofReal hF_real
    _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ' f := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin,
          ← NNReal.coe_two, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

private lemma seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ' Γ : Set ℂ}
    (hsub : Γ' ⊆ Γ) (f : ℂ → ℂ) : seqNorm φ p Γ' f ≤ seqNorm φ p Γ f := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte]
    exact iSup₂_le fun γ hγ ↦ le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)))
      γ (hsub hγ)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
    simp only [seqNorm, ite_eq_right hp']
    exact ENNReal.rpow_le_rpow
      (tsum_mono_subtype (fun γ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal) hsub)
      (by positivity)

/-- For `1 ≤ p < ∞` and `q = p.toReal`, `seqNorm φ p Γ f ^ q` is the `ℝ≥0∞`-valued sum of the
`q`-th powers of the weighted values of `f` on `Γ`. -/
private lemma seqNorm_rpow_eq_tsum {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ)
    (f : ℂ → ℂ) :
    seqNorm φ p Γ f ^ p.toReal =
      ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)) := by
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
  rw [seqNorm, ite_eq_right hp', ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
    ENNReal.rpow_one]
  refine tsum_congr fun γ ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
    Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
    neg_mul, mul_comm (φ γ) p.toReal, ← neg_mul]

/-- If every point of a `2δ`-separated set `S` is `δ`-close to a point `qk γ` of `Γ'`, and the
oscillation sum of `f` between `γ` and `qk γ` is small, then the `q`-th power sum of `f` over `S`
is bounded by that over `Γ'` plus the oscillation error. -/
private lemma tsum_rpow_le_of_near {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {S Γ' : Set ℂ} {η₀ δ E : ℝ} (hδη : 2 * δ ≤ η₀)
    (hsepS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → η₀ ≤ dist a b) (qk : S → Γ')
    (hqk : ∀ γ : S, dist (γ : ℂ) (qk γ : ℂ) < δ) (f : ℂ → ℂ)
    (hosc : ∑' γ : S, ENNReal.ofReal
      |‖f (qk γ : ℂ)‖ ^ p.toReal * Real.exp (-p.toReal * φ (qk γ : ℂ)) -
        ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)| ≤ ENNReal.ofReal E *
        fockNorm φ p f ^ p.toReal) :
    ∑' γ : S, ENNReal.ofReal (‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)) ≤
      seqNorm φ p Γ' f ^ p.toReal + ENNReal.ofReal E * fockNorm φ p f ^ p.toReal := by
  set q := p.toReal
  let g : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖f z‖ ^ q * Real.exp (-q * φ z))
  have hqk_inj : Function.Injective qk := by
    intro γ₁ γ₂ heq
    by_contra hne
    have hsep_k := hsepS γ₁.1 γ₁.2 γ₂.1 γ₂.2 (fun h ↦ hne (Subtype.ext h))
    have hpt_eq : (qk γ₁ : ℂ) = qk γ₂ := congrArg Subtype.val heq
    have htri : dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (γ₁ : ℂ) (qk γ₁ : ℂ) + dist (qk γ₂ : ℂ) (γ₂ : ℂ) := by
      rw [← hpt_eq]
      exact dist_triangle _ _ _
    rw [dist_comm (qk γ₂ : ℂ)] at htri
    linarith [hqk γ₁, hqk γ₂]
  have hptwise : ∀ γ : S, g γ ≤ g (qk γ) + ENNReal.ofReal
      |‖f (qk γ : ℂ)‖ ^ q * Real.exp (-q * φ (qk γ : ℂ)) -
        ‖f γ‖ ^ q * Real.exp (-q * φ γ)| := fun γ ↦ by
    dsimp only [g]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [le_abs_self (‖f γ‖ ^ q * Real.exp (-q * φ γ) -
      ‖f (qk γ : ℂ)‖ ^ q * Real.exp (-q * φ (qk γ : ℂ))),
      abs_sub_comm (‖f γ‖ ^ q * Real.exp (-q * φ γ))
        (‖f (qk γ : ℂ)‖ ^ q * Real.exp (-q * φ (qk γ : ℂ)))]
  calc ∑' γ : S, g γ
      ≤ ∑' γ : S, (g (qk γ) + ENNReal.ofReal
          |‖f (qk γ : ℂ)‖ ^ q * Real.exp (-q * φ (qk γ : ℂ)) -
            ‖f γ‖ ^ q * Real.exp (-q * φ γ)|) := tsum_le_tsum hptwise
    _ = (∑' γ : S, g (qk γ)) + ∑' γ : S, ENNReal.ofReal
          |‖f (qk γ : ℂ)‖ ^ q * Real.exp (-q * φ (qk γ : ℂ)) -
            ‖f γ‖ ^ q * Real.exp (-q * φ γ)| := tsum_add
    _ ≤ seqNorm φ p Γ' f ^ q + ENNReal.ofReal E * fockNorm φ p f ^ q := by
        refine add_le_add ?_ hosc
        rw [seqNorm_rpow_eq_tsum hp hp']
        exact tsum_comp_le_tsum_of_injective hqk_inj (fun γ' : Γ' ↦ g γ')

/-- Absorption step: if `F^q ≤ (C^q N) S^q + (1/2) F^q` with `F, S < ∞`, then
`F ≤ (2N)^{1/q} C · S`. -/
private lemma le_mul_of_rpow_le_absorb {F S : ℝ≥0∞} {q : ℝ} (hq : 0 < q) {C C' : ℝ≥0} {N : ℕ}
    (hF : F ≠ ∞) (hS : S ≠ ∞)
    (h : F ^ q ≤ ENNReal.ofReal ((C : ℝ) ^ q * N) * S ^ q + ENNReal.ofReal (1 / 2) * F ^ q)
    (hC' : (2 * (N : ℝ)) ^ (1 / q) * (C : ℝ) ≤ (C' : ℝ)) : F ≤ (C' : ℝ≥0∞) * S := by
  have hF_q_ne : F ^ q ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq.le hF).ne
  have hS_q_ne : S ^ q ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq.le hS).ne
  have hR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_q_ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_q_ne⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_q_ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_q_ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hR
  have hR' : F.toReal ^ q ≤ (2 * (N : ℝ) * (C : ℝ) ^ q) * S.toReal ^ q := by linarith
  have hR_root := Real.rpow_le_rpow (by positivity) hR' (by positivity : 0 ≤ 1 / q)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (NNReal.coe_nonneg C), mul_one_div_cancel hq.ne', Real.rpow_one] at hR_root
  have hF_leR : F.toReal ≤ (C' : ℝ) * S.toReal :=
    hR_root.trans (mul_le_mul_of_nonneg_right hC' ENNReal.toReal_nonneg)
  calc F = ENNReal.ofReal F.toReal := (ENNReal.ofReal_toReal hF).symm
    _ ≤ ENNReal.ofReal ((C' : ℝ) * S.toReal) := ENNReal.ofReal_le_ofReal hF_leR
    _ = (C' : ℝ≥0∞) * S := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C'), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hS]

/-- Combining the sampling inequality for `Γ` with the bound `‖f‖^q ≤ C^q ‖f|Γ‖^q` and the
decomposition estimate for `‖f|Γ‖^q` gives the inequality fed into the absorption step. -/
private lemma rpow_fockNorm_le_of_decomp {F S₀ S : ℝ≥0∞} {q : ℝ} (hq : 0 < q) {C : ℝ≥0} {N : ℕ}
    {L δ : ℝ} (hδ_abs : (C : ℝ) ^ q * L * δ ≤ 1 / 2)
    (hFC : F ≤ C * S₀)
    (hsum : S₀ ^ q ≤ (N : ℝ≥0∞) * S ^ q + ENNReal.ofReal (L * δ) * F ^ q) :
    F ^ q ≤ ENNReal.ofReal ((C : ℝ) ^ q * N) * S ^ q + ENNReal.ofReal (1 / 2) * F ^ q := by
  have h1 : F ^ q ≤ ENNReal.ofReal ((C : ℝ) ^ q) * S₀ ^ q := by
    calc F ^ q ≤ ((C : ℝ≥0∞) * S₀) ^ q := ENNReal.rpow_le_rpow hFC hq.le
      _ = (C : ℝ≥0∞) ^ q * S₀ ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ = ENNReal.ofReal ((C : ℝ) ^ q) * S₀ ^ q := by
          rw [← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg C) hq.le]
  refine h1.trans ((mul_le_mul_of_nonneg_left hsum zero_le).trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  refine add_le_add ?_ ?_
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    gcongr
    linarith [hδ_abs]


private lemma prop2_finite_of_decomp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} {C : ℝ≥0} (hC_pos : 0 < C)
    (hC : ∀ f : ℂ → ℂ, MemFock φ p f →
      (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f ∧ fockNorm φ p f ≤ C * seqNorm φ p Γ f)
    {N : ℕ} (hN : 0 < N) {Γs : Fin N → Set ℂ}
    (hsep : ∀ k, IsSeparated (Γs k)) (hΓ_eq : Γ = ⋃ k, Γs k) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ p Γ' := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  choose δs hδs_pos hδs_sep using hsep
  set η₀ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δs)
  have hη₀_pos : 0 < η₀ := lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδs_pos k)
  have hsep_η₀ : ∀ k a, a ∈ Γs k → ∀ b, b ∈ Γs k → a ≠ b → η₀ ≤ dist a b := fun k a ha b hb hab ↦
    ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))).trans
      (hδs_sep k a ha b hb hab)
  have hosc_ex : ∀ k : Fin N, ∃ L : ℝ, 0 < L ∧ ∀ (η : ℝ), 0 ≤ η → η ≤ 1 / 2 →
      ∀ (q : Γs k → ℂ), (∀ γ : Γs k, dist (q γ) γ ≤ η) → ∀ f : ℂ → ℂ, MemFock φ p f →
        ∑' γ : Γs k, ENNReal.ofReal
          |‖f (q γ)‖ ^ p.toReal * Real.exp (-p.toReal * φ (q γ)) -
            ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)| ≤
          ENNReal.ofReal (L * η) * fockNorm φ p f ^ p.toReal :=
    fun k ↦ local_oscillation_sum hφ hη₀_pos (hsep_η₀ k) hp hp'
  choose Ls hLs_pos hLs_bound using hosc_ex
  set L : ℝ := ∑ k : Fin N, Ls k
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ (hLs_pos k).le
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
  set δ : ℝ := min (1 / 2) (min (η₀ / 2) (1 / (2 * (C : ℝ) ^ q * (L + 1))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eta : δ ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_abs : (C : ℝ) ^ q * L * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (C : ℝ) ^ q * (L + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (C : ℝ) ^ q * L * δ
        ≤ (C : ℝ) ^ q * L * (1 / (2 * (C : ℝ) ^ q * (L + 1))) := by gcongr
      _ = (L / (L + 1)) * (1 / 2) := by field_simp
      _ ≤ 1 * (1 / 2) := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      _ = 1 / 2 := one_mul _
  obtain ⟨Γ', hΓ'_sub, hΓ'_sep, hΓ'_near⟩ := exists_maximal_separated Γ hδ_pos
  choose qpt hqpt_mem hqpt_dist using hΓ'_near
  set C' : ℝ≥0 := max C ⟨(2 * (N : ℝ)) ^ (1 / q) * (C : ℝ), by positivity⟩
  have hC'_ge : C ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC_pos hC'_ge
  refine ⟨Γ', hΓ'_sub, ⟨δ, hδ_pos, hΓ'_sep⟩, C', hC'_pos, fun f hf ↦ ?_⟩
  refine ⟨fun _ ↦ ?_, ?_⟩
  · calc (C' : ℝ≥0∞)⁻¹ * seqNorm φ p Γ' f
        ≤ (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ' f := by gcongr
      _ ≤ (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f := by gcongr; exact seqNorm_mono hp hΓ'_sub f
      _ ≤ fockNorm φ p f := (hC f hf).1
  · rcases eq_or_ne (seqNorm φ p Γ' f) ∞ with htop | hfin
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC'_pos.ne')]
      exact le_top
    have hF_fin : fockNorm φ p f < ∞ := hf.2
    have hk_bound : ∀ k : Fin N, ∑' γ : Γs k, ENNReal.ofReal
        (‖f γ‖ ^ q * Real.exp (-q * φ γ)) ≤
        (seqNorm φ p Γ' f) ^ q + ENNReal.ofReal (Ls k * δ) * fockNorm φ p f ^ q := fun k ↦ by
      have hk_sub : Γs k ⊆ Γ := hΓ_eq ▸ Set.subset_iUnion Γs k
      let qk : Γs k → Γ' := fun γ ↦ ⟨qpt γ.1 (hk_sub γ.2), hqpt_mem γ.1 (hk_sub γ.2)⟩
      refine tsum_rpow_le_of_near hp hp' (by linarith) (hsep_η₀ k) qk
        (fun γ ↦ hqpt_dist γ.1 (hk_sub γ.2)) f ?_
      exact hLs_bound k δ hδ_pos.le hδ_half (fun γ ↦ (qk γ : ℂ))
        (fun γ ↦ by rw [dist_comm]; exact (hqpt_dist γ.1 (hk_sub γ.2)).le) f hf
    have hsum_Γ : (seqNorm φ p Γ f) ^ q ≤
        (N : ℝ≥0∞) * (seqNorm φ p Γ' f) ^ q +
          ENNReal.ofReal (L * δ) * fockNorm φ p f ^ q := by
      let g : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖f z‖ ^ q * Real.exp (-q * φ z))
      calc (seqNorm φ p Γ f) ^ q
          = ∑' γ : Γ, g γ := seqNorm_rpow_eq_tsum hp hp' Γ f
        _ ≤ ∑ k : Fin N, ∑' γ : Γs k, g γ := by
            rw [hΓ_eq]
            exact tsum_iUnion_le g Γs
        _ ≤ ∑ k : Fin N, ((seqNorm φ p Γ' f) ^ q +
              ENNReal.ofReal (Ls k * δ) * fockNorm φ p f ^ q) :=
            Finset.sum_le_sum fun k _ ↦ hk_bound k
        _ = (N : ℝ≥0∞) * (seqNorm φ p Γ' f) ^ q +
              (∑ k : Fin N, ENNReal.ofReal (Ls k * δ)) * fockNorm φ p f ^ q := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Finset.sum_mul]
        _ = (N : ℝ≥0∞) * (seqNorm φ p Γ' f) ^ q + ENNReal.ofReal (L * δ) * fockNorm φ p f ^ q := by
            congr 2
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hLs_pos k).le hδ_pos.le),
              ← Finset.sum_mul]
    exact le_mul_of_rpow_le_absorb hq_pos hF_fin.ne hfin
      (rpow_fockNorm_le_of_decomp hq_pos hδ_abs (hC f hf).2 hsum_Γ)
      (NNReal.coe_le_coe.mpr (le_max_right _ _))

private lemma prop2_finite {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ p Γ' := by
  obtain ⟨C, hC_pos, hC⟩ := hS
  have hpp : ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f := by
    intro f hf
    have h1 := (hC f hf).1 hp'
    calc seqNorm φ p Γ f
        = (C : ℝ≥0∞) * ((C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hC_pos.ne')
            ENNReal.coe_ne_top, one_mul]
      _ ≤ (C : ℝ≥0∞) * fockNorm φ p f := mul_le_mul_of_nonneg_left h1 zero_le
  obtain ⟨N, Γs, hsep, hΓ_eq⟩ := (prop1 hφ hp hp' Γ).mp ⟨C, hpp⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hΓ_empty : Γ = ∅ := by simpa using hΓ_eq
    exact ⟨Γ, Subset.rfl, hΓ_empty ▸ ⟨1, one_pos, fun _ h ↦ h.elim⟩, C, hC_pos, hC⟩
  · exact prop2_finite_of_decomp hφ hp hp' hC_pos
      (fun f hf ↦ ⟨(hC f hf).1 hp', (hC f hf).2⟩) hN hsep hΓ_eq

/-- **Proposition 2 (p. 253):** Every sampling sequence `Γ` for `𝓕^p_φ` (`1 ≤ p ≤ ∞`) contains a
uniformly separated subsequence `Γ' ⊆ Γ` which is also sampling for `𝓕^p_φ`. -/
theorem prop2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hS : IsSampling φ p Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ p Γ' := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · exact prop2_top hφ hS
  · exact prop2_finite hφ hp hp' hS

/-! ### Non-circular finiteness of `interpConst` via OMT on the graph-norm Banach space -/


private lemma memℓp_iff_seqNorm_lt_top {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (a : ℂ → ℂ) :
    Memℓp (fun γ : Γ ↦ a γ * (Real.exp (-φ γ) : ℂ)) p ↔ seqNorm φ p Γ a < ∞ := by
  let b : Γ → ℂ := fun γ ↦ a γ * (Real.exp (-φ γ) : ℂ)
  have hbn : ∀ γ : Γ, ‖b γ‖ = ‖a γ‖ * Real.exp (-φ γ) := fun γ ↦ by
    simp [b, Complex.norm_exp]
  by_cases hp' : p = ∞
  · subst hp'
    rw [memℓp_infty_iff, seqNorm, ite_eq_left rfl]
    constructor
    · rintro ⟨R, hR⟩
      have hle : (⨆ γ ∈ Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) ≤ ENNReal.ofReal R := by
        refine iSup₂_le fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← hbn ⟨γ, hγ⟩]
        exact hR ⟨⟨γ, hγ⟩, rfl⟩
      exact hle.trans_lt ENNReal.ofReal_lt_top
    · intro hlt
      by_cases hne : IsEmpty Γ
      · rw [Set.range_eq_empty]
        exact bddAbove_empty
      · have := not_isEmpty_iff.mp hne
        refine ⟨(⨆ γ ∈ Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))).toReal, ?_⟩
        rintro _ ⟨γ, rfl⟩
        change ‖b γ‖ ≤ _
        rw [hbn]
        have hle : ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ≤
            ⨆ γ ∈ Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) :=
          le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) γ.1 γ.2
        have hleR := ENNReal.toReal_mono hlt.ne hle
        rwa [ENNReal.toReal_ofReal (by positivity)] at hleR
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
    rw [memℓp_gen_iff hq, seqNorm, ite_eq_right hp', ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
    have heq : (fun γ : Γ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal) =
        fun γ : Γ ↦ ENNReal.ofReal (‖b γ‖ ^ p.toReal) := by
      ext γ
      rw [← hbn, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    rw [heq]
    constructor
    · exact fun h ↦ h.tsum_ofReal_lt_top
    · intro hlt
      let g : Γ → ℝ≥0 := fun γ ↦ ⟨‖b γ‖ ^ p.toReal, by positivity⟩
      have hg : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
        have heq' : (fun γ : Γ ↦ (g γ : ℝ≥0∞)) =
            fun γ : Γ ↦ ENNReal.ofReal (‖b γ‖ ^ p.toReal) := by
          ext γ
          simp only [g, ENNReal.ofReal,
            Real.toNNReal_of_nonneg (by positivity : 0 ≤ ‖b γ‖ ^ p.toReal)]
          rfl
        rw [heq']
        exact hlt.ne)
      exact NNReal.summable_coe.mpr hg

private lemma lp_norm_eq_seqNorm_top {φ : ℂ → ℝ} {Γ : Set ℂ}
    (a : ℂ → ℂ) (ha : seqNorm φ ∞ Γ a < ∞) (b : lp (fun _ : Γ ↦ ℂ) ∞)
    (hb : ∀ γ : Γ, b γ = a γ * (Real.exp (-φ γ) : ℂ)) :
    ENNReal.ofReal ‖b‖ = seqNorm φ ∞ Γ a := by
  have hbn : ∀ γ : Γ, ‖b γ‖ = ‖a γ‖ * Real.exp (-φ γ) := fun γ ↦ by
    rw [hb γ]
    simp [Complex.norm_exp]
  simp only [seqNorm, ↓reduceIte]
  refine le_antisymm ?_ ?_
  · have ha' : (⨆ γ ∈ Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) ≠ ∞ := by
      simpa [seqNorm] using ha.ne
    rw [ENNReal.ofReal_le_iff_le_toReal ha', lp.norm_eq_ciSup]
    by_cases hne : IsEmpty Γ
    · simp only [Real.iSup_of_isEmpty]
      exact ENNReal.toReal_nonneg
    · have := not_isEmpty_iff.mp hne
      refine ciSup_le fun γ ↦ ?_
      rw [hbn]
      have hle := le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) γ.1 γ.2
      have hleR := ENNReal.toReal_mono ha' hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at hleR
  · refine iSup₂_le fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← hbn ⟨γ, hγ⟩]
    exact lp.norm_apply_le_norm (by simp) b ⟨γ, hγ⟩

private lemma lp_norm_eq_seqNorm_fin {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (a : ℂ → ℂ) (b : lp (fun _ : Γ ↦ ℂ) p)
    (hb : ∀ γ : Γ, b γ = a γ * (Real.exp (-φ γ) : ℂ)) :
    ENNReal.ofReal ‖b‖ = seqNorm φ p Γ a := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
  have hbn : ∀ γ : Γ, ‖b γ‖ = ‖a γ‖ * Real.exp (-φ γ) := fun γ ↦ by
    rw [hb γ]
    simp [Complex.norm_exp]
  simp only [seqNorm, ite_eq_right hp']
  rw [lp.norm_eq_tsum_rpow hq,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]
  congr 1
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((lp.memℓp b).summable hq)]
  congr 1
  ext γ
  rw [← hbn, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

private lemma lp_norm_eq_seqNorm {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (a : ℂ → ℂ) (ha : seqNorm φ p Γ a < ∞) (b : lp (fun _ : Γ ↦ ℂ) p)
    (hb : ∀ γ : Γ, b γ = a γ * (Real.exp (-φ γ) : ℂ)) :
    ENNReal.ofReal ‖b‖ = seqNorm φ p Γ a := by
  by_cases hp' : p = ∞
  · subst hp'; exact lp_norm_eq_seqNorm_top a ha b hb
  · exact lp_norm_eq_seqNorm_fin hp hp' a b hb

/-- Non-circular finiteness of the interpolation constant `M_Γ` (p. 254, NOTEBOOK N-08): if `Γ` is
interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then `interpConst φ p Γ < ∞`. -/
theorem interpConst_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    interpConst φ p Γ < ∞ := by
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  let F := FockSpaceElt hφ hp
  let Y := lp (fun _ : Γ ↦ ℂ) p
  let Xsub : Submodule ℂ (F × Y) :=
    { carrier := {x : F × Y | ∀ γ : Γ, x.1.toFun γ * (Real.exp (-φ γ) : ℂ) = x.2 γ}
      zero_mem' := fun γ ↦ by change (0 : ℂ) * _ = 0; simp
      add_mem' := fun {x y} hx hy γ ↦ by
        change (x.1.toFun γ + y.1.toFun γ) * (Real.exp (-φ γ) : ℂ) = x.2 γ + y.2 γ
        rw [add_mul, hx γ, hy γ]
      smul_mem' := fun c {x} hx γ ↦ by
        change (c * x.1.toFun γ) * (Real.exp (-φ γ) : ℂ) = c * x.2 γ
        rw [mul_assoc, hx γ] }
  obtain ⟨C₀, _, hpt⟩ := lemma1_pointwise M (lt_of_lt_of_le hφ.hm hφ.hmM)
  have hX_closed : IsClosed (Xsub : Set (F × Y)) := by
    have heq : (Xsub : Set (F × Y)) =
        ⋂ γ : Γ, {x : F × Y | x.1.toFun γ * (Real.exp (-φ γ) : ℂ) - x.2 γ = 0} := by
      ext x; simp [Xsub, sub_eq_zero]
    rw [heq]
    refine isClosed_iInter fun γ ↦ ?_
    let evF : F →L[ℂ] ℂ :=
      ({ toFun := fun f : F ↦ f.toFun γ * (Real.exp (-φ γ) : ℂ)
         map_add' := fun f g ↦ by change (f.toFun γ + g.toFun γ) * _ = _; simp [add_mul]
         map_smul' := fun c f ↦ by change (c * f.toFun γ) * _ = _; simp [mul_assoc] } :
          F →ₗ[ℂ] ℂ).mkContinuous C₀ fun f ↦ by
        have hz := hpt φ μ m hφ p hp f.toFun f.mem γ
        rw [← ENNReal.ofReal_toReal f.mem.2.ne, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
        change ‖f.toFun γ * (Real.exp (-φ γ) : ℂ)‖ ≤ C₀ * (fockNorm φ p f.toFun).toReal
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    let evY : Y →L[ℂ] ℂ :=
      ({ toFun := fun b : Y ↦ b γ
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Y →ₗ[ℂ] ℂ).mkContinuous 1 fun b ↦ by
        change ‖b γ‖ ≤ 1 * ‖b‖
        rw [one_mul]
        exact lp.norm_apply_le_norm (lt_of_lt_of_le zero_lt_one hp).ne' b γ
    have hcont : Continuous (fun x : F × Y ↦ evF x.1 - evY x.2) :=
      (evF.continuous.comp continuous_fst).sub (evY.continuous.comp continuous_snd)
    exact isClosed_singleton.preimage hcont
  have : CompleteSpace Xsub := hX_closed.completeSpace_coe
  let T : Xsub →L[ℂ] Y :=
    ({ toFun := fun x : Xsub ↦ x.1.2
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Xsub →ₗ[ℂ] Y).mkContinuous 1 fun x ↦ by
      change ‖x.1.2‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact le_max_right ‖x.1.1‖ ‖x.1.2‖
  have hT_surj : Function.Surjective T := by
    intro b
    let a : ℂ → ℂ := fun z ↦ if hz : z ∈ Γ then b ⟨z, hz⟩ * (Real.exp (φ z) : ℂ) else 0
    have ha_seq : seqNorm φ p Γ a < ∞ := by
      have hba : (fun γ : Γ ↦ a γ * (Real.exp (-φ γ) : ℂ)) = b := by
        ext γ
        simp only [a, γ.2, ↓reduceDIte, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
      rw [← memℓp_iff_seqNorm_lt_top hp, hba]
      exact lp.memℓp b
    obtain ⟨f, hf, hfa⟩ := hI a ha_seq
    have hx_mem : (⟨f, hf⟩, b) ∈ Xsub := fun γ ↦ by
      change f γ * (Real.exp (-φ γ) : ℂ) = b γ
      rw [hfa γ.1 γ.2]
      simp only [a, γ.2, ↓reduceDIte, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
    exact ⟨⟨(⟨f, hf⟩, b), hx_mem⟩, rfl⟩
  obtain ⟨K, hK_pos, hOMT⟩ := T.exists_preimage_norm_le hT_surj
  have hmem_sInf : ENNReal.ofReal K ∈ {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ p Γ a < ∞ →
      ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧
        fockNorm φ p f ≤ M * seqNorm φ p Γ a} := by
    intro a ha
    let b : Y := ⟨fun γ : Γ ↦ a γ * (Real.exp (-φ γ) : ℂ),
      (memℓp_iff_seqNorm_lt_top hp a).mpr ha⟩
    obtain ⟨x, hxT, hx_norm⟩ := hOMT b
    refine ⟨x.1.1.toFun, x.1.1.mem, fun γ hγ ↦ ?_, ?_⟩
    · have h1 := x.2 ⟨γ, hγ⟩
      have h2 : x.1.2 ⟨γ, hγ⟩ = b ⟨γ, hγ⟩ := congrArg (fun y : Y ↦ y ⟨γ, hγ⟩) hxT
      rw [h2] at h1
      have hmul := congrArg (· * (Real.exp (φ γ) : ℂ)) h1
      simpa [b, mul_assoc, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add] using hmul
    · have hf_norm : ‖x.1.1‖ ≤ K * ‖b‖ := (le_max_left ‖x.1.1‖ ‖x.1.2‖).trans hx_norm
      have hf_eq : fockNorm φ p x.1.1.toFun = ENNReal.ofReal ‖x.1.1‖ :=
        (ENNReal.ofReal_toReal x.1.1.mem.2.ne).symm
      rw [hf_eq, ← lp_norm_eq_seqNorm hp a ha b (fun _ ↦ rfl), ← ENNReal.ofReal_mul hK_pos.le]
      exact ENNReal.ofReal_le_ofReal hf_norm
  exact (sInf_le hmem_sInf).trans_lt ENNReal.ofReal_lt_top

/-! ### Proposition 3: Every interpolating sequence is uniformly separated -/

/-- **Proposition 3 (p. 254):** Every interpolating sequence `Γ` for `𝓕^p_φ` (`1 ≤ p ≤ ∞`) is
uniformly separated. -/
theorem prop3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ := by
  have hlt := interpConst_lt_top hφ hp hI
  let S : Set ℝ≥0∞ := {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ p Γ a < ∞ →
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧
      fockNorm φ p f ≤ M * seqNorm φ p Γ a}
  have hS_lt : ∃ K_e ∈ S, K_e < ∞ := by
    by_contra h
    push Not at h
    have hsub : S ⊆ {∞} := fun x hx ↦ top_le_iff.mp (h x hx)
    have htop : ∞ ≤ sInf S := by simpa using sInf_le_sInf hsub
    exact (lt_of_le_of_lt htop hlt).false
  obtain ⟨K_e, hK_e_mem, hK_e_lt⟩ := hS_lt
  set K : ℝ := max K_e.toReal 1
  have hK_ge : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  obtain ⟨C₁, hC₁_pos, hLip⟩ := lemma1_lipschitz M 1 (lt_of_lt_of_le hφ.hm hφ.hmM) le_rfl
  set δ := min 1 (1 / (C₁ * K))
  refine ⟨δ, by positivity, fun a ha b hb hab ↦ ?_⟩
  rcases le_or_gt 1 (dist a b) with h1 | h1
  · exact (min_le_left _ _).trans h1
  let d : ℂ → ℂ := fun z ↦ if z = a then (Real.exp (φ a) : ℂ) else 0
  have hd_norm : seqNorm φ p Γ d = 1 := by
    by_cases hp' : p = ∞
    · subst hp'
      simp only [seqNorm, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun γ _ ↦ ?_
        by_cases hγ : γ = a
        · subst hγ
          simp [d, ← Real.exp_add]
        · simp [d, hγ]
      · refine le_trans ?_ (le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖d γ‖ * Real.exp (-φ γ))) a ha)
        simp [d, ← Real.exp_add]
    · have hq : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp'
      rw [seqNorm, ite_eq_right hp']
      have htsum : (∑' γ : Γ, ENNReal.ofReal (‖d γ‖ * Real.exp (-φ γ)) ^ p.toReal) = 1 := by
        rw [tsum_eq_single ⟨a, ha⟩]
        · simp [d, ← Real.exp_add]
        · rintro ⟨γ, _⟩ hγ
          have hne : γ ≠ a := fun h ↦ hγ (Subtype.ext h)
          simp only [d, ite_eq_right hne, norm_zero, zero_mul, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hq]
      rw [htsum, ENNReal.one_rpow]
  obtain ⟨f, hf, hfd, hf_norm⟩ := hK_e_mem d (hd_norm ▸ ENNReal.one_lt_top)
  rw [hd_norm, mul_one] at hf_norm
  have hfa : f a = Real.exp (φ a) := by simpa [d] using hfd a ha
  have hfb : f b = 0 := by simpa [d, hab.symm] using hfd b hb
  have hf_real : (fockNorm φ p f).toReal ≤ K :=
    (ENNReal.toReal_mono hK_e_lt.ne hf_norm).trans (le_max_left _ _)
  have hosc := hLip φ μ m hφ p hp f hf a b h1.le
  simp only [Real.rpow_one, neg_one_mul] at hosc
  have hval_a : ‖f a‖ * Real.exp (-φ a) = 1 := by
    rw [hfa, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have hval_b : ‖f b‖ * Real.exp (-φ b) = 0 := by simp [hfb]
  rw [hval_a, hval_b, sub_zero, abs_one] at hosc
  have hle : 1 ≤ C₁ * K * dist a b :=
    hosc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf_real hC₁_pos.le)
      dist_nonneg)
  have hdiv : 1 / (C₁ * K) ≤ dist a b := (div_le_iff₀ (mul_pos hC₁_pos hK_pos)).mpr (by linarith)
  exact (min_le_right _ _).trans hdiv

/-- A sampling set for `𝓕^p_ψ` (`1 ≤ p < ∞`) is a uniqueness set. -/
theorem isUniquenessSet_of_isSampling {ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {Γ : Set ℂ} (hS : IsSampling ψ p Γ) : IsUniquenessSet ψ p Γ := by
  obtain ⟨C, _, hbd⟩ := hS
  intro f hf hz
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hs : seqNorm ψ p Γ f = 0 := by
    have h0 : ∀ γ : Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-ψ γ)) ^ p.toReal = 0 := by
      intro γ
      rw [hz γ γ.2]
      simp [hpr]
    have h1 : (∑' γ : Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-ψ γ)) ^ p.toReal) = 0 := by
      exact tsum_eq_zero_iff.2 h0
    have h2 : 0 < 1 / p.toReal := by positivity
    simp only [seqNorm, hp', ↓reduceIte, h1]
    exact ENNReal.zero_rpow_of_pos h2
  have h0 : fockNorm ψ p f = 0 := by
    have h := (hbd f hf).2
    rw [hs] at h
    simpa using h
  simp only [fockNorm, hp', ↓reduceIte] at h0
  have hae := (eLpNorm_eq_zero_iff hp0).1 h0
  have hae' : f =ᵐ[volume] 0 := by
    filter_upwards [hae] with z hz
    have hne : (Real.exp (-ψ z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    simpa [hne] using hz
  exact hf.1.continuous.ae_eq_iff_eq volume continuous_const |>.1 hae'

end BD
