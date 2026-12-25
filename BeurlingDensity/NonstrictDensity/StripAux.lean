/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.Comparison
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M08 aux — strip/rectangle construction of test sequences

Auxiliary file for `BeurlingDensity.NonstrictDensity`: for every `c > 0` and every bounded-Laplacian
weight, a uniformly separated set `Λ ⊆ ℂ` with `D^-_φ(Λ) = D^+_φ(Λ) = 1 / c`
(`exists_separated_with_density`, p. 258), built from a grid of strips and rectangles of
`μ`-mass `c`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

private def stripRect (k : ℤ) (a b : ℝ) : Set ℂ :=
  {w : ℂ | (k : ℝ) ≤ w.re ∧ w.re < (k : ℝ) + 1 ∧ a ≤ w.im ∧ w.im < b}

private lemma measurableSet_stripRect (k : ℤ) (a b : ℝ) : MeasurableSet (stripRect k a b) := by
  have heq : stripRect k a b =
      (Complex.reCLM ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1)) ∩
      (Complex.imCLM ⁻¹' Ico a b) := by
    ext u; simp [stripRect, mem_Ico, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

private lemma volume_stripRect (k : ℤ) (a b : ℝ) :
    volume (stripRect k a b) = ENNReal.ofReal (b - a) := by
  have heq : stripRect k a b =
      Complex.measurableEquivRealProd ⁻¹' (Ico (k : ℝ) ((k : ℝ) + 1) ×ˢ Ico a b) := by
    ext u; simp [stripRect, mem_prod, mem_Ico, and_assoc]
  rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp only [add_sub_cancel_left, ENNReal.ofReal_one, one_mul]

private lemma mu_stripRect_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) (a b : ℝ) :
    μ (stripRect k a b) ≠ ⊤ := by
  have hle : μ (stripRect k a b) ≤ ENNReal.ofReal M * volume (stripRect k a b) :=
    hφ.measure_le _ (measurableSet_stripRect k a b)
  rcases le_or_gt a b with _ | hba
  · rw [volume_stripRect k a b] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  · have hemp : stripRect k a b = ∅ := by
      ext u; simp only [stripRect, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _ _ h1; exact (hba.trans_le h1).le
    rw [hemp, measure_empty]; exact ENNReal.zero_ne_top

private lemma stripRect_union {k : ℤ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    stripRect k a c = stripRect k a b ∪ stripRect k b c := by
  ext u
  simp only [stripRect, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_ge u.im b with hub | hbu
    · exact Or.inl ⟨h1, h2, h3, hub⟩
    · exact Or.inr ⟨h1, h2, hbu, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, h3, h4.trans_le hbc⟩
    · exact ⟨h1, h2, hab.trans h3, h4⟩

private lemma stripRect_disjoint_im {k : ℤ} (a b c : ℝ) :
    Disjoint (stripRect k a b) (stripRect k b c) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, _, h1⟩ ⟨_, _, h2, _⟩ ↦ (h1.trans_le h2).false

private noncomputable def stripMass (μ : Measure ℂ) (k : ℤ) (y : ℝ) : ℝ :=
  if 0 ≤ y then (μ (stripRect k 0 y)).toReal else -(μ (stripRect k y 0)).toReal

private lemma stripMass_sub {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    stripMass μ k y₂ - stripMass μ k y₁ = (μ (stripRect k y₁ y₂)).toReal := by
  have hmeas_add : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      (μ (stripRect k a c)).toReal = (μ (stripRect k a b)).toReal +
        (μ (stripRect k b c)).toReal := fun a b c hab hbc ↦ by
    rw [stripRect_union hab hbc, measure_union (stripRect_disjoint_im a b c)
      (measurableSet_stripRect k b c), ENNReal.toReal_add (mu_stripRect_ne_top hφ k a b)
      (mu_stripRect_ne_top hφ k b c)]
  rcases le_or_gt 0 y₁ with h1 | h1
  · have h2 : 0 ≤ y₂ := h1.trans hy
    simp only [stripMass, h1, h2, ↓reduceIte]
    linarith [hmeas_add 0 y₁ y₂ h1 hy]
  · rcases le_or_gt 0 y₂ with h2 | h2
    · simp only [stripMass, h1.not_ge, h2, ↓reduceIte, sub_neg_eq_add]
      rw [hmeas_add y₁ 0 y₂ h1.le h2, add_comm]
    · simp only [stripMass, h1.not_ge, h2.not_ge, ↓reduceIte]
      linarith [hmeas_add y₁ y₂ 0 hy h2.le]

private lemma stripMass_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    m * (y₂ - y₁) ≤ stripMass μ k y₂ - stripMass μ k y₁ ∧
      stripMass μ k y₂ - stripMass μ k y₁ ≤ M * (y₂ - y₁) := by
  rw [stripMass_sub hφ k hy]
  have hge := hφ.measure_ge (stripRect k y₁ y₂) (measurableSet_stripRect k y₁ y₂)
  have hle := hφ.measure_le (stripRect k y₁ y₂) (measurableSet_stripRect k y₁ y₂)
  rw [volume_stripRect k y₁ y₂] at hge hle
  rw [← ENNReal.ofReal_mul hφ.hm.le] at hge
  rw [← ENNReal.ofReal_mul (hφ.hm.le.trans hφ.hmM)] at hle
  have hfin := mu_stripRect_ne_top hφ k y₁ y₂
  rw [← ENNReal.ofReal_toReal hfin] at hge hle
  exact ⟨(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hge,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hφ.hm.le.trans hφ.hmM) (sub_nonneg.2 hy))).1 hle⟩

private lemma stripMass_bijective {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) :
    Function.Bijective (stripMass μ k) ∧ StrictMono (stripMass μ k) := by
  have hmono : StrictMono (stripMass μ k) := fun a b hab ↦ by
    have h1 := (stripMass_bounds hφ k hab.le).1
    have h2 : 0 < m * (b - a) := mul_pos hφ.hm (sub_pos.2 hab)
    linarith
  have hcont : Continuous (stripMass μ k) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hM : 0 < M := hφ.hm.trans_le hφ.hmM
    refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · have hbd := (stripMass_bounds hφ k hxy).2
      have hnn : 0 ≤ stripMass μ k y - stripMass μ k x := by
        linarith [(stripMass_bounds hφ k hxy).1, mul_nonneg hφ.hm.le (sub_nonneg.2 hxy)]
      rw [abs_of_nonneg hnn]
      have hxy' : y - x < ε / M := (abs_lt.1 hy).2
      calc stripMass μ k y - stripMass μ k x ≤ M * (y - x) := hbd
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hxy' hM
        _ = ε := mul_div_cancel₀ _ hM.ne'
    · have hbd := (stripMass_bounds hφ k hyx).2
      have hnn : 0 ≤ stripMass μ k x - stripMass μ k y := by
        linarith [(stripMass_bounds hφ k hyx).1, mul_nonneg hφ.hm.le (sub_nonneg.2 hyx)]
      rw [abs_sub_comm, abs_of_nonneg hnn]
      have hyx' : x - y < ε / M := by linarith [(abs_lt.1 hy).1]
      calc stripMass μ k x - stripMass μ k y ≤ M * (x - y) := hbd
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hyx' hM
        _ = ε := mul_div_cancel₀ _ hM.ne'
  have h0 : stripMass μ k 0 = 0 := by
    have hemp : stripRect k 0 0 = ∅ := by
      ext u; simp only [stripRect, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _ _ h1; exact h1
    simp [stripMass, hemp]
  refine ⟨⟨hmono.injective, fun t ↦ ?_⟩, hmono⟩
  set R : ℝ := |t| / m + 1
  have hR : 0 < R := by have := hφ.hm; positivity
  have hlo : stripMass μ k (-R) ≤ t := by
    have h1 := (stripMass_bounds hφ k (by linarith : -R ≤ 0)).1
    rw [h0, zero_sub] at h1
    have ht1 : -|t| ≤ t := neg_abs_le t
    have hmR : m * R = |t| + m := by simp only [R]; field_simp [hφ.hm.ne']
    linarith [hφ.hm]
  have hhi : t ≤ stripMass μ k R := by
    have h1 := (stripMass_bounds hφ k hR.le).1
    rw [h0, sub_zero] at h1
    have ht1 : t ≤ |t| := le_abs_self t
    have hmR : m * R = |t| + m := by simp only [R]; field_simp [hφ.hm.ne']
    linarith [hφ.hm]
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨y, hy⟩

private lemma mu_ball_pos_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    0 < μ (ball z R) ∧ μ (ball z R) ≠ ⊤ := by
  have h1 := hφ.measure_ge (ball z R) measurableSet_ball
  have h2 := hφ.measure_le (ball z R) measurableSet_ball
  rw [BOC.volume_ball_complex z hR.le] at h1 h2
  exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.2 hφ.hm).ne'
    (ENNReal.ofReal_pos.2 (by positivity)).ne').trans_le h1,
    (h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne⟩

private lemma mu_ball_add_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    μ (ball z (R + D)) ≤
      ENNReal.ofReal (1 + (M / m) * (2 * D / R + D ^ 2 / R ^ 2)) * μ (ball z R) := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  have hsub : ball z R ⊆ ball z (R + D) := ball_subset_ball (by linarith)
  have hlow : ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ μ (ball z R) := by
    have h1 := hφ.measure_ge (ball z R) measurableSet_ball
    rw [BOC.volume_ball_complex z hR.le, ← ENNReal.ofReal_mul hφ.hm.le] at h1
    simpa only [mul_assoc] using h1
  have hdiff_le : μ (ball z (R + D) \ ball z R) ≤
      ENNReal.ofReal (M * Real.pi * (2 * R * D + D ^ 2)) := by
    have hvol : volume (ball z (R + D) \ ball z R) =
        ENNReal.ofReal (Real.pi * (2 * R * D + D ^ 2)) := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        BOC.volume_ball_complex z (by linarith), BOC.volume_ball_complex z hR.le,
        ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg R))]
      congr 1; ring
    have h1 := hφ.measure_le (ball z (R + D) \ ball z R)
      (measurableSet_ball.diff measurableSet_ball)
    rw [hvol, ← ENNReal.ofReal_mul hM.le] at h1
    simpa only [mul_assoc] using h1
  have hratio : μ (ball z (R + D) \ ball z R) ≤
      ENNReal.ofReal ((M / m) * (2 * D / R + D ^ 2 / R ^ 2)) * μ (ball z R) := by
    calc μ (ball z (R + D) \ ball z R)
        ≤ ENNReal.ofReal (M * Real.pi * (2 * R * D + D ^ 2)) := hdiff_le
      _ = ENNReal.ofReal ((M / m) * (2 * D / R + D ^ 2 / R ^ 2)) *
            ENNReal.ofReal (m * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_mul (by have := hφ.hm; positivity)]
          congr 1; field_simp [hφ.hm.ne', hR.ne']
      _ ≤ ENNReal.ofReal ((M / m) * (2 * D / R + D ^ 2 / R ^ 2)) * μ (ball z R) := by gcongr
  have hsplit : μ (ball z (R + D)) = μ (ball z R) + μ (ball z (R + D) \ ball z R) := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball),
      Set.union_sdiff_cancel hsub]
  rw [hsplit, ENNReal.ofReal_add zero_le_one (by have := hφ.hm; positivity), ENNReal.ofReal_one,
    add_mul, one_mul]
  exact add_le_add_right hratio _

private lemma mu_ball_sub_ge {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R D : ℝ} (hD : 0 ≤ D) (hRD : D < R)
    (hR_big : 2 * M * D / m < R) :
    ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) ≤ μ (ball z (R - D)) := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  have hR : 0 < R := hD.trans_lt hRD
  have hsub : ball z (R - D) ⊆ ball z R := ball_subset_ball (by linarith)
  have hdiff_le : μ (ball z R \ ball z (R - D)) ≤ ENNReal.ofReal (2 * M * Real.pi * R * D) := by
    have hvol : volume (ball z R \ ball z (R - D)) =
        ENNReal.ofReal (Real.pi * (2 * R * D - D ^ 2)) := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        BOC.volume_ball_complex z hR.le, BOC.volume_ball_complex z (by linarith),
        ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg (R - D)))]
      congr 1; ring
    have h1 := hφ.measure_le (ball z R \ ball z (R - D))
      (measurableSet_ball.diff measurableSet_ball)
    rw [hvol, ← ENNReal.ofReal_mul hM.le] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [mul_nonneg (mul_nonneg hM.le Real.pi_pos.le) (sq_nonneg D),
      show M * (Real.pi * (2 * R * D - D ^ 2)) =
        2 * M * Real.pi * R * D - M * Real.pi * D ^ 2 by ring]
  have hlow : ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ μ (ball z R) := by
    have h1 := hφ.measure_ge (ball z R) measurableSet_ball
    rw [BOC.volume_ball_complex z hR.le, ← ENNReal.ofReal_mul hφ.hm.le] at h1
    simpa only [mul_assoc] using h1
  have hratio : μ (ball z R \ ball z (R - D)) ≤
      ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) := by
    calc μ (ball z R \ ball z (R - D))
        ≤ ENNReal.ofReal (2 * M * Real.pi * R * D) := hdiff_le
      _ = ENNReal.ofReal (2 * M * D / (m * R)) * ENNReal.ofReal (m * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_mul (by have := hφ.hm; positivity)]
          congr 1; field_simp [hφ.hm.ne', hR.ne']
      _ ≤ ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) := by gcongr
  have hsplit : μ (ball z R) = μ (ball z (R - D)) + μ (ball z R \ ball z (R - D)) := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball),
      Set.union_sdiff_cancel hsub]
  have hfin : μ (ball z R \ ball z (R - D)) ≠ ⊤ :=
    (hdiff_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < 1 - 2 * M * D / (m * R) := by
    rw [sub_pos, div_lt_one (mul_pos hφ.hm hR)]
    nlinarith [(div_lt_iff₀ hφ.hm).1 hR_big]
  have hsum : ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) +
      ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) = μ (ball z R) := by
    rw [← add_mul, ← ENNReal.ofReal_add hpos.le (by have := hφ.hm; positivity)]
    rw [sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hle' : ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) +
      μ (ball z R \ ball z (R - D)) ≤
      μ (ball z (R - D)) + μ (ball z R \ ball z (R - D)) := by
    calc ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) + μ (ball z R \ ball z (R - D))
        ≤ ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) +
            ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) := add_le_add_right hratio _
      _ = μ (ball z (R - D)) + μ (ball z R \ ball z (R - D)) := hsum.trans hsplit
  exact (ENNReal.add_le_add_iff_right hfin).1 hle'


/-- A grid of heights `y k j` cutting each vertical strip `k ≤ Re w < k + 1` into rectangles
`stripCell` of `μ`-mass exactly `c`, of height between `c / M` and `c / m`. -/
private structure IsStripGrid (μ : Measure ℂ) (m M c : ℝ) (y : ℤ → ℤ → ℝ) : Prop where
  mass : ∀ k j, μ (stripRect k (y k j) (y k (j + 1))) = ENNReal.ofReal c
  height : ∀ k j, c / M ≤ y k (j + 1) - y k j ∧ y k (j + 1) - y k j ≤ c / m
  cover : ∀ k (t : ℝ), ∃ j : ℤ, y k j ≤ t ∧ t < y k (j + 1)

/-- Existence of a grid of strip rectangles of `μ`-mass `c`: invert the strictly increasing
bijection `stripMass μ k` at the points `j * c`. -/
private lemma exists_stripGrid {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c) : ∃ y : ℤ → ℤ → ℝ, IsStripGrid μ m M c y := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  choose hbij hmono using fun k : ℤ ↦ stripMass_bijective hφ k
  let e : ℤ → (ℝ ≃ ℝ) := fun k ↦ Equiv.ofBijective (stripMass μ k) (hbij k)
  have he_mono : ∀ k, StrictMono (e k).symm := fun k a b hab ↦ by
    by_contra hba
    have h1 := (hmono k).monotone (not_lt.1 hba)
    change (e k) ((e k).symm b) ≤ (e k) ((e k).symm a) at h1
    simp only [Equiv.apply_symm_apply] at h1
    linarith
  let y : ℤ → ℤ → ℝ := fun k j ↦ (e k).symm ((j : ℝ) * c)
  have hdiff : ∀ k j, stripMass μ k (y k (j + 1)) - stripMass μ k (y k j) = c := fun k j ↦ by
    change (e k) (y k (j + 1)) - (e k) (y k j) = c
    simp only [y, Equiv.apply_symm_apply, Int.cast_add, Int.cast_one]
    ring
  have hy_lt : ∀ k j : ℤ, y k j < y k (j + 1) := fun k j ↦ he_mono k (by push_cast; linarith)
  refine ⟨y, ⟨fun k j ↦ ?_, fun k j ↦ ?_, fun k t ↦ ?_⟩⟩
  · have hto : (μ (stripRect k (y k j) (y k (j + 1)))).toReal = c := by
      rw [← stripMass_sub hφ k (hy_lt k j).le, hdiff]
    rw [← ENNReal.ofReal_toReal (mu_stripRect_ne_top hφ k (y k j) (y k (j + 1))), hto]
  · have hbd := stripMass_bounds hφ k (hy_lt k j).le
    rw [hdiff] at hbd
    exact ⟨(div_le_iff₀ hM).2 (by linarith [hbd.2]), (le_div_iff₀ hφ.hm).2 (by linarith [hbd.1])⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊stripMass μ k t / c⌋ := ⟨_, rfl⟩
    refine ⟨j, ?_, ?_⟩
    · have hj1 : (j : ℝ) * c ≤ stripMass μ k t := (le_div_iff₀ hc).1 (hj ▸ Int.floor_le _)
      change (e k).symm _ ≤ t
      rw [← (e k).symm_apply_apply t]
      exact (he_mono k).monotone hj1
    · have hj2 : stripMass μ k t < ((j : ℝ) + 1) * c :=
        (div_lt_iff₀ hc).1 (hj ▸ Int.lt_floor_add_one _)
      change t < (e k).symm _
      rw [← (e k).symm_apply_apply t]
      exact he_mono k (by push_cast; exact hj2)

/-- The centre of the rectangle with index `p = (k, j)`. -/
private def stripPt (y : ℤ → ℤ → ℝ) (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) + 1 / 2, (y p.1 p.2 + y p.1 (p.2 + 1)) / 2⟩

/-- The rectangle with index `p = (k, j)`. -/
private def stripCell (y : ℤ → ℤ → ℝ) (p : ℤ × ℤ) : Set ℂ :=
  stripRect p.1 (y p.1 p.2) (y p.1 (p.2 + 1))

section Grid

variable {μ : Measure ℂ} {m M c : ℝ} {y : ℤ → ℤ → ℝ}

private lemma IsStripGrid.strictMono (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    (k : ℤ) : StrictMono (y k) :=
  strictMono_int_of_lt_succ fun j ↦ by linarith [(hg.height k j).1, div_pos hc hM]

private lemma IsStripGrid.succ_le (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    (k : ℤ) {j₁ j₂ : ℤ} (h : j₁ < j₂) : y k (j₁ + 1) ≤ y k j₂ :=
  (hg.strictMono hM hc k).monotone (Int.add_one_le_iff.2 h)

/-- Each rectangle lies within distance `1 + c / m` of its centre. -/
private lemma dist_lt_of_mem_stripCell (hm : 0 < m) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    (p : ℤ × ℤ) {w : ℂ} (hw : w ∈ stripCell y p) : dist w (stripPt y p) < 1 + c / m := by
  obtain ⟨k, j⟩ := p
  rw [dist_eq_norm]
  have hre : |(w - stripPt y (k, j)).re| ≤ 1 / 2 := by
    rw [sub_re, abs_le]; constructor <;> dsimp [stripPt] <;> linarith [hw.1, hw.2.1]
  have him : |(w - stripPt y (k, j)).im| ≤ c / (2 * m) := by
    rw [sub_im, abs_le]
    have hht := (hg.height k j).2
    constructor <;> dsimp [stripPt] <;>
      linarith [hw.2.2.1, hw.2.2.2, show c / (2 * m) = (c / m) / 2 by ring]
  calc ‖w - stripPt y (k, j)‖ ≤ |(w - stripPt y (k, j)).re| + |(w - stripPt y (k, j)).im| :=
        norm_le_abs_re_add_abs_im _
    _ ≤ 1 / 2 + c / (2 * m) := add_le_add hre him
    _ < 1 + c / m := by
      linarith [div_pos hc hm, show c / (2 * m) = (c / m) / 2 by ring]

private lemma disjoint_stripCell_of_lt {k₁ k₂ : ℤ} (j₁ j₂ : ℤ) (h : k₁ < k₂) :
    Disjoint (stripCell y (k₁, j₁)) (stripCell y (k₂, j₂)) := by
  refine Set.disjoint_left.2 fun w hw₁ hw₂ ↦ ?_
  have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
  linarith [hw₁.2.1, hw₂.1]

private lemma disjoint_stripCell_of_lt' (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    (k : ℤ) {j₁ j₂ : ℤ} (h : j₁ < j₂) : Disjoint (stripCell y (k, j₁)) (stripCell y (k, j₂)) := by
  refine Set.disjoint_left.2 fun w hw₁ hw₂ ↦ ?_
  linarith [hw₁.2.2.2, hw₂.2.2.1, hg.succ_le hM hc k h]

/-- The rectangles are pairwise disjoint. -/
private lemma pairwise_disjoint_stripCell (hM : 0 < M) (hc : 0 < c)
    (hg : IsStripGrid μ m M c y) :
    Pairwise (fun p q ↦ Disjoint (stripCell y p) (stripCell y q)) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact disjoint_stripCell_of_lt j₁ j₂ h
  · rcases lt_or_gt_of_ne (fun h : j₁ = j₂ ↦ hne (by rw [h])) with h | h
    · exact disjoint_stripCell_of_lt' hM hc hg k₁ h
    · exact (disjoint_stripCell_of_lt' hM hc hg k₁ h).symm
  · exact (disjoint_stripCell_of_lt j₂ j₁ h).symm

/-- The rectangles cover the plane. -/
private lemma exists_mem_stripCell (hg : IsStripGrid μ m M c y) (w : ℂ) :
    ∃ p : ℤ × ℤ, w ∈ stripCell y p := by
  obtain ⟨j, hj1, hj2⟩ := hg.cover ⌊w.re⌋ w.im
  exact ⟨(⌊w.re⌋, j), Int.floor_le w.re, Int.lt_floor_add_one w.re, hj1, hj2⟩

/-- Centres of rectangles are separated, for `p` before `q` in the lexicographic order. -/
private lemma min_le_dist_stripPt_of_lt (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    {p q : ℤ × ℤ} (h : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) :
    min 1 (c / M) ≤ dist (stripPt y p) (stripPt y q) := by
  rw [dist_comm, dist_eq_norm]
  rcases h with h | ⟨hk, hj⟩
  · refine (min_le_left _ _).trans (le_trans ?_ (Complex.abs_re_le_norm _))
    have h1 : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
    refine le_trans ?_ (le_abs_self _)
    rw [sub_re]; dsimp [stripPt]; linarith
  · obtain ⟨k₁, j₁⟩ := p
    obtain ⟨k₂, j₂⟩ := q
    dsimp only at hk hj
    subst hk
    refine (min_le_right _ _).trans (le_trans ?_ (Complex.abs_im_le_norm _))
    refine le_trans ?_ (le_abs_self _)
    rw [sub_im]; dsimp [stripPt]
    linarith [(hg.height k₁ j₁).1, (hg.height k₁ j₂).1, hg.succ_le hM hc k₁ hj]

private lemma min_le_dist_stripPt (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    {p q : ℤ × ℤ} (hne : p ≠ q) : min 1 (c / M) ≤ dist (stripPt y p) (stripPt y q) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact min_le_dist_stripPt_of_lt hM hc hg (Or.inl h)
  · rcases lt_or_gt_of_ne (fun h2 : p.2 = q.2 ↦ hne (Prod.ext h h2)) with h2 | h2
    · exact min_le_dist_stripPt_of_lt hM hc hg (Or.inr ⟨h, h2⟩)
    · rw [dist_comm]; exact min_le_dist_stripPt_of_lt hM hc hg (Or.inr ⟨h.symm, h2⟩)
  · rw [dist_comm]; exact min_le_dist_stripPt_of_lt hM hc hg (Or.inl h)

private lemma injective_stripPt (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y) :
    Function.Injective (stripPt y) := fun p q hpq ↦ by
  by_contra hne
  have h1 := min_le_dist_stripPt hM hc hg hne
  rw [hpq, dist_self] at h1
  linarith [lt_min one_pos (div_pos hc hM)]

private lemma isSeparated_range_stripPt (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y) :
    IsSeparated (Set.range (stripPt y)) := by
  refine ⟨min 1 (c / M), lt_min one_pos (div_pos hc hM), ?_⟩
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
  exact min_le_dist_stripPt hM hc hg fun h ↦ hpq (congrArg (stripPt y) h)

/-- The `μ`-mass of a finite union of rectangles is `c` times their number. -/
private lemma measure_biUnion_stripCell (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    (J : Finset (ℤ × ℤ)) : μ (⋃ p ∈ J, stripCell y p) = J.card * ENNReal.ofReal c := by
  rw [measure_biUnion_finset ((pairwise_disjoint_stripCell hM hc hg).set_pairwise _)
    (fun p _ ↦ measurableSet_stripRect p.1 _ _), Finset.sum_congr rfl fun p _ ↦ hg.mass p.1 p.2,
    Finset.sum_const, nsmul_eq_mul]

/-- The points of the grid lying in a ball form a finset `J` whose cardinality is the count. -/
private lemma exists_finset_stripPt (hM : 0 < M) (hc : 0 < c) (hg : IsStripGrid μ m M c y)
    (z : ℂ) (R : ℝ) : ∃ J : Finset (ℤ × ℤ), (∀ p, p ∈ J ↔ stripPt y p ∈ ball z R) ∧
      ((Set.range (stripPt y) ∩ ball z R).encard : ℝ≥0∞) = J.card := by
  have hinj := injective_stripPt hM hc hg
  have hfin := BOC.IsSeparated.finite_inter_ball (isSeparated_range_stripPt hM hc hg) z R
  have hJ : {p : ℤ × ℤ | stripPt y p ∈ ball z R}.Finite := by
    have hsub : stripPt y '' {p : ℤ × ℤ | stripPt y p ∈ ball z R} ⊆
        Set.range (stripPt y) ∩ ball z R := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, hp⟩
    exact (hfin.subset hsub).of_finite_image hinj.injOn
  refine ⟨hJ.toFinset, fun p ↦ by simp, ?_⟩
  have himg : hJ.toFinset.image (stripPt y) = hfin.toFinset := by
    ext w; simp only [Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, hp⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩; exact ⟨p, hp, rfl⟩
  rw [hfin.encard_eq_coe_toFinset_card, ← himg, Finset.card_image_of_injective _ hinj]
  simp

/-- Counting function of the grid points, sandwiched between the `μ`-masses of balls of radii
`R ± D₀`, where `D₀ = 1 + c / m`. -/
private lemma stripPt_count_bounds (hm : 0 < m) (hM : 0 < M) (hc : 0 < c)
    (hg : IsStripGrid μ m M c y) (z : ℂ) (R : ℝ) :
    μ (ball z (R - (1 + c / m))) ≤
        ENNReal.ofReal c * ((Set.range (stripPt y) ∩ ball z R).encard : ℝ≥0∞) ∧
      ENNReal.ofReal c * ((Set.range (stripPt y) ∩ ball z R).encard : ℝ≥0∞) ≤
        μ (ball z (R + (1 + c / m))) := by
  obtain ⟨J, hJ, hcard⟩ := exists_finset_stripPt hM hc hg z R
  have hmass : ENNReal.ofReal c * ((Set.range (stripPt y) ∩ ball z R).encard : ℝ≥0∞) =
      μ (⋃ p ∈ J, stripCell y p) := by
    rw [hcard, measure_biUnion_stripCell hM hc hg, mul_comm]
  rw [hmass]
  refine ⟨measure_mono fun w hw ↦ ?_, measure_mono (Set.iUnion₂_subset fun p hp w hw ↦ ?_)⟩
  · obtain ⟨p, hwp⟩ := exists_mem_stripCell hg w
    refine Set.mem_iUnion₂.2 ⟨p, (hJ p).2 ?_, hwp⟩
    rw [mem_ball] at hw ⊢
    have := dist_lt_of_mem_stripCell hm hc hg p hwp
    linarith [dist_triangle (stripPt y p) w z, dist_comm w (stripPt y p)]
  · have := (hJ p).1 hp
    rw [mem_ball] at this ⊢
    linarith [dist_triangle w (stripPt y p) z, dist_lt_of_mem_stripCell hm hc hg p hw]

end Grid

section Density

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c D₀ : ℝ} {Λ : Set ℂ}

/-- Upper bound for the density quotient at one point, from an upper bound for the counting
function by the mass of the enlarged ball. -/
private lemma densityQuot_le_of_count_le (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c)
    (hD₀ : 0 ≤ D₀) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hcount : ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞) ≤ μ (ball z (R + D₀))) :
    densityQuot μ Λ R z ≤ ENNReal.ofReal c⁻¹ *
      ENNReal.ofReal (1 + (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) := by
  obtain ⟨hμ_pos, hμ_top⟩ := mu_ball_pos_ne_top hφ z hR
  unfold densityQuot
  calc ((Λ ∩ ball z R).encard : ℝ≥0∞) / μ (ball z R)
      = (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞))) /
          μ (ball z R) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
          inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ (ENNReal.ofReal c⁻¹ * μ (ball z (R + D₀))) / μ (ball z R) := by gcongr
    _ ≤ (ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal (1 + (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) *
            μ (ball z R))) / μ (ball z R) := by
        gcongr; exact mu_ball_add_le hφ z hR hD₀
    _ = ENNReal.ofReal c⁻¹ *
          ENNReal.ofReal (1 + (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) := by
        rw [← mul_assoc, div_eq_mul_inv, mul_assoc,
          ENNReal.mul_inv_cancel hμ_pos.ne' hμ_top, mul_one]

/-- Lower bound for the density quotient at one point, from a lower bound for the counting
function by the mass of the shrunken ball. -/
private lemma le_densityQuot_of_count_ge (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c)
    (hD₀ : 0 ≤ D₀) {z : ℂ} {R : ℝ} (hRD : D₀ < R) (hRm : 2 * M * D₀ / m < R)
    (hcount : μ (ball z (R - D₀)) ≤ ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞)) :
    ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - 2 * M * D₀ / (m * R)) ≤ densityQuot μ Λ R z := by
  obtain ⟨hμ_pos, hμ_top⟩ := mu_ball_pos_ne_top hφ z (hD₀.trans_lt hRD)
  calc ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - 2 * M * D₀ / (m * R))
      = (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (1 - 2 * M * D₀ / (m * R)) * μ (ball z R))) /
          μ (ball z R) := by
        conv_rhs =>
          rw [← mul_assoc, div_eq_mul_inv, mul_assoc,
            ENNReal.mul_inv_cancel hμ_pos.ne' hμ_top, mul_one]
    _ ≤ (ENNReal.ofReal c⁻¹ * μ (ball z (R - D₀))) / μ (ball z R) := by
        gcongr; exact mu_ball_sub_ge hφ z hD₀ hRD hRm
    _ ≤ (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞))) /
          μ (ball z R) := by gcongr
    _ = densityQuot μ Λ R z := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]; rfl

private lemma tendsto_mul_ofReal_of_tendsto_one (a : ℝ≥0∞) {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n ↦ a * ENNReal.ofReal (f n)) atTop (𝓝 a) := by
  have h2 : Tendsto (fun n ↦ ENNReal.ofReal (f n)) atTop (𝓝 1) := by
    simpa [ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf
  simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.one_ne_top) h2
    (Or.inl one_ne_zero)

/-- For every `δ > 0`, the upper density is at most `(1 + δ) / c`. -/
private lemma upperDensity_le_mul_of_count_le (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c)
    (hD₀ : 0 < D₀)
    (hcount : ∀ (z : ℂ) (R : ℝ),
      ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞) ≤ μ (ball z (R + D₀)))
    {δ : ℝ} (hδ : 0 < δ) :
    upperDensity μ Λ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 + δ) := by
  have htend : Tendsto (fun R : ℝ ↦ (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ 2 * D₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ ↦ D₀ ^ 2 / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (h1.add h2).const_mul (M / m)
  have hev : ∀ᶠ R : ℝ in atTop,
      (⨆ z : ℂ, densityQuot μ Λ R z) ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 + δ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hδ)]
      with R hR hα
    refine iSup_le fun z ↦ (densityQuot_le_of_count_le hφ hc hD₀.le hR (hcount z R)).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
  exact limsup_le_of_le (by isBoundedDefault) hev

/-- For every `δ > 0`, the lower density is at least `(1 - δ) / c`. -/
private lemma mul_le_lowerDensity_of_count_ge (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c)
    (hD₀ : 0 < D₀)
    (hcount : ∀ (z : ℂ) (R : ℝ),
      μ (ball z (R - D₀)) ≤ ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞))
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - δ) ≤ lowerDensity μ Λ := by
  have htend : Tendsto (fun R : ℝ ↦ 2 * M * D₀ / (m * R)) atTop (𝓝 0) := by
    have : (fun R : ℝ ↦ 2 * M * D₀ / (m * R)) = fun R ↦ (2 * M * D₀ / m) * (1 / R) := by
      ext R; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := 2 * M * D₀ / m)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hev : ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - δ) ≤ ⨅ z : ℂ, densityQuot μ Λ R z := by
    filter_upwards [eventually_gt_atTop D₀, eventually_gt_atTop (2 * M * D₀ / m),
      htend.eventually (gt_mem_nhds hδ)] with R hRD hRm hα
    refine le_iInf fun z ↦ le_trans ?_
      (le_densityQuot_of_count_ge hφ hc hD₀.le hRD hRm (hcount z R))
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
  exact le_liminf_of_le (by isBoundedDefault) hev

/-- If the counting function is bounded above by `μ (ball z (R + D₀)) / c`, the upper density is
at most `1 / c`. -/
private lemma upperDensity_le_of_count_le (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c)
    (hD₀ : 0 < D₀)
    (hcount : ∀ (z : ℂ) (R : ℝ),
      ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞) ≤ μ (ball z (R + D₀))) :
    upperDensity μ Λ ≤ ENNReal.ofReal c⁻¹ := by
  have hlim := tendsto_mul_ofReal_of_tendsto_one (ENNReal.ofReal c⁻¹)
    (f := fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) (by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    upperDensity_le_mul_of_count_le hφ hc hD₀ hcount (by positivity))

/-- If the counting function is bounded below by `μ (ball z (R - D₀)) / c`, the lower density is
at least `1 / c`. -/
private lemma le_lowerDensity_of_count_ge (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c)
    (hD₀ : 0 < D₀)
    (hcount : ∀ (z : ℂ) (R : ℝ),
      μ (ball z (R - D₀)) ≤ ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞)) :
    ENNReal.ofReal c⁻¹ ≤ lowerDensity μ Λ := by
  have hlim := tendsto_mul_ofReal_of_tendsto_one (ENNReal.ofReal c⁻¹)
    (f := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) (by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
    mul_le_lowerDensity_of_count_ge hφ hc hD₀ hcount (by positivity))

end Density

/-- Strip/rectangle construction (p. 258): for every `c > 0`, there is a uniformly separated set
`Λ ⊆ ℂ` with `D^-_φ(Λ) = D^+_φ(Λ) = 1 / c`. -/
theorem exists_separated_with_density {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c) :
    ∃ Λ : Set ℂ, IsSeparated Λ ∧
      lowerDensity μ Λ = ENNReal.ofReal c⁻¹ ∧ upperDensity μ Λ = ENNReal.ofReal c⁻¹ := by
  have hm := hφ.hm
  have hM : 0 < M := hm.trans_le hφ.hmM
  obtain ⟨y, hg⟩ := exists_stripGrid hφ hc
  have hD₀ : 0 < 1 + c / m := by positivity
  have hupper := upperDensity_le_of_count_le hφ hc hD₀ fun z R ↦
    (stripPt_count_bounds hm hM hc hg z R).2
  have hlower := le_lowerDensity_of_count_ge hφ hc hD₀ fun z R ↦
    (stripPt_count_bounds hm hM hc hg z R).1
  have hle := lowerDensity_le_upperDensity μ (Set.range (stripPt y))
  exact ⟨_, isSeparated_range_stripPt hM hc hg, le_antisymm (hle.trans hupper) hlower,
    le_antisymm hupper (hlower.trans hle)⟩

end BD
