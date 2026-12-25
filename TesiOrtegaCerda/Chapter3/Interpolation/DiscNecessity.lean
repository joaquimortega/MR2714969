/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.DiscNecessityUniform
import FiniteRiemannSurfaces.Disc.Sampling

/-!
# Theorem 3.2, necessity (chapter 3, section 3)

A sampling sequence for `F²_α(𝔻)` is a finite union of separated sequences, and it contains a
separated sequence of lower density larger than `α`.

## Implementation notes

* NOTEBOOK: the thesis quotes this direction from Seip. The proof given here reduces it to the
  uniform norm, where the necessary condition of MR2439653 applies
  (`FRS.Disc.exists_discMass_le_discSum`).
* SIMPLIFICATION: only the points with `ρ(z, a) > 1 / 2` are moved away from `z`; the others are
  boundedly many and stay where they are.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Interpolation

open Tesi.Bergman (disc rho normalized SeparatedBy mobius mapsTo_mobius mobius_mobius_disc)

variable {α : ℝ} {Γ : Set ℂ} {z a : ℂ}

/-! ### Moving the points away from `z` -/

private theorem rho_mul_self (u : ℂ) {t : ℝ} (ht : 1 ≤ t) (htx : t * ‖u‖ ^ 2 < 1) :
    rho u (t * u) = (t * ‖u‖ - ‖u‖) / (1 - ‖u‖ * (t * ‖u‖)) := by
  have h1 : u - t * u = ((1 - t : ℝ) : ℂ) * u := by
    push_cast
    ring
  have h2 : 1 - conj u * (t * u) = ((1 - t * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [rho, h1, h2, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 ht), abs_of_pos (by linarith)]
  ring

/-- A point with `ρ(z,a) = x > 1/2` can be moved by the pseudohyperbolic distance `h` so that
its distance to `z` becomes `(x + h) / (1 + h x)`. -/
private theorem exists_push (hz : z ∈ disc) (ha : a ∈ disc) {h : ℝ} (hh : 0 ≤ h) (hh1 : h < 1)
    (hx : 1 / 2 < rho z a) :
    ∃ b ∈ disc, rho a b = h ∧ rho z b = (rho z a + h) / (1 + h * rho z a) := by
  set u := mobius z a with hu
  set x := rho z a
  have hux : ‖u‖ = x := norm_div _ _
  have hud : u ∈ disc := mapsTo_mobius hz ha
  have hx1 : x < 1 := hux ▸ mem_ball_zero_iff.1 hud
  have hx0 : 0 < x := by linarith
  have hden : 0 < 1 + h * x := by positivity
  set y := (x + h) / (1 + h * x) with hy
  have hxy : x ≤ y := by
    rw [hy, le_div_iff₀ hden]
    nlinarith [mul_nonneg hh (by nlinarith : (0 : ℝ) ≤ 1 - x ^ 2)]
  have hy1 : y < 1 := by
    rw [hy, div_lt_one hden]
    nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hh1)]
  set t := y / x
  have htx : t * x = y := div_mul_cancel₀ _ hx0.ne'
  have ht1 : 1 ≤ t := (one_le_div hx0).2 hxy
  have htu : ‖(t : ℂ) * u‖ = y := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hux, htx]
  have htud : (t : ℂ) * u ∈ disc := mem_ball_zero_iff.2 (htu ▸ hy1)
  refine ⟨mobius z (t * u), mapsTo_mobius hz htud, ?_, ?_⟩
  · have h1 := rho_mobius hz ha (mapsTo_mobius hz htud)
    rw [mobius_mobius_disc hz htud, ← hu] at h1
    have h2 : t * ‖u‖ ^ 2 < 1 := by
      rw [hux, sq, ← mul_assoc, htx]
      nlinarith
    rw [← h1, rho_mul_self u ht1 h2, hux, htx]
    have h4 : 0 < 1 - x ^ 2 := by nlinarith
    have e1 : y - x = h * (1 - x ^ 2) / (1 + h * x) := by
      rw [hy]
      field_simp
      ring
    have e2 : 1 - x * y = (1 - x ^ 2) / (1 + h * x) := by
      rw [hy]
      field_simp
      ring
    rw [e1, e2]
    field_simp
  · rw [show rho z (mobius z (t * u)) = ‖mobius z (mobius z (t * u))‖ from (norm_div _ _).symm,
      mobius_mobius_disc hz htud, htu]

/-! ### The sum over the moved points -/

private theorem tanh_quarter_pos : 0 < Real.tanh (1 / 4) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 (by norm_num)) (Real.cosh_pos _)

private theorem tanh_quarter_le : Real.tanh (1 / 4) ≤ 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (1 / 4) ^ 2 ≤ 3 := by
    rw [← Real.exp_natCast_mul]
    exact (Real.exp_le_exp.2 (by norm_num)).trans Real.exp_one_lt_three.le
  have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 / 4 : ℝ), Real.exp_pos (-(1 / 4) : ℝ)]

/-- The kernel at a point farther than `1 / 2` from `z` is at most `log (1 / ρ)`, and it vanishes
unless `ρ < t`. -/
private theorem kap_le (hz : z ∈ disc) (ha : a ∈ disc) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    FRS.Disc.kap (2 * Real.artanh t) z a = 0 ∨
      (Real.tanh (1 / 4) ≤ rho z a ∧ rho z a < t ∧
        FRS.Disc.kap (2 * Real.artanh t) z a ≤ Real.log (1 / rho z a)) := by
  have htanh : Real.tanh (2 * Real.artanh t / 2) = t := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact Real.tanh_artanh ⟨by linarith [ht.1], ht.2⟩
  rw [FRS.Disc.kap]
  split_ifs with h
  swap
  · exact Or.inl rfl
  rw [FRS.Disc.gR, htanh, ← rho_eq_tanh_dd hz ha]
  have hy : Real.tanh (1 / 4) ≤ rho z a := by
    rw [rho_eq_tanh_dd hz ha]
    exact Real.tanh_strictMono.monotone (by linarith)
  have hy0 : 0 < rho z a := tanh_quarter_pos.trans_le hy
  rcases le_or_gt (Real.log t - Real.log (rho z a)) 0 with h0 | h0
  · exact Or.inl (max_eq_left h0)
  refine Or.inr ⟨hy, (Real.log_lt_log_iff hy0 ht.1).1 (by linarith), ?_⟩
  rw [max_eq_right h0.le, one_div, Real.log_inv]
  linarith [Real.log_nonpos ht.1.le ht.2.le]

/-- The bound for the sum of the kernel over the moved points. -/
private theorem discSum_push_le {Λ : Set ℂ} (hΛ : Λ ⊆ disc) (hz : z ∈ disc) {h : ℝ} (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) {T : ℂ → ℂ} (hT : InjOn T Λ) (hTd : ∀ a ∈ Λ, T a ∈ disc)
    (hmove : ∀ a ∈ Λ, 1 / 2 < rho z a → rho z (T a) = (rho z a + h) / (1 + h * rho z a))
    {N : ℕ} (hN : ∀ s : Finset ℂ, (∀ a ∈ s, a ∈ Λ ∧ rho z a ≤ 1 / 2) → s.card ≤ N)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    FRS.Disc.discSum (2 * Real.artanh t) (T '' Λ) z ≤
      N * ENNReal.ofReal (Real.log (1 / Real.tanh (1 / 4))) +
      ENNReal.ofReal (1 / (2 * (1 + h))) *
        ∑' a : {a ∈ Λ | 1 / 2 < rho z a ∧ rho z a < t},
          ENNReal.ofReal (Real.log (1 / rho z a ^ 2)) := by
  set c := ENNReal.ofReal (Real.log (1 / Real.tanh (1 / 4)))
  set q : ℂ → ℝ≥0∞ := fun a ↦
    ENNReal.ofReal (1 / (2 * (1 + h))) * ENNReal.ofReal (Real.log (1 / rho z a ^ 2))
  set s₁ : Set ℂ := {a ∈ Λ | rho z a ≤ 1 / 2}
  set s₂ : Set ℂ := {a ∈ Λ | 1 / 2 < rho z a ∧ rho z a < t}
  have hterm : ∀ a ∈ Λ, ENNReal.ofReal (FRS.Disc.kap (2 * Real.artanh t) z (T a)) ≤
      s₁.indicator (fun _ ↦ c) a + s₂.indicator q a := by
    intro a ha
    rcases kap_le hz (hTd a ha) ht with h0 | ⟨hlow, hlt, hle⟩
    · rw [h0, ENNReal.ofReal_zero]
      exact zero_le
    rcases le_or_gt (rho z a) (1 / 2) with hx | hx
    · rw [indicator_of_mem (show a ∈ s₁ from ⟨ha, hx⟩)]
      refine le_add_right (ENNReal.ofReal_le_ofReal (hle.trans ?_))
      exact Real.log_le_log (one_div_pos.2 (tanh_quarter_pos.trans_le hlow))
        (one_div_le_one_div_of_le tanh_quarter_pos hlow)
    have hy := hmove a ha hx
    have hx1 : rho z a < 1 := by
      rw [rho_eq_tanh_dd hz (hΛ ha)]
      exact Real.tanh_lt_one _
    set x := rho z a with hxdef
    set y := rho z (T a)
    have hden : 0 < 1 + h * x := by positivity
    have hxy : x ≤ y := by
      rw [hy, le_div_iff₀ hden]
      nlinarith [mul_nonneg hh.le (by nlinarith : (0 : ℝ) ≤ 1 - x ^ 2)]
    have hy1 : y < 1 := hlt.trans ht.2
    have hback : (y - h) / (1 - h * y) = x := by
      have h1 : y * (1 + h * x) = x + h := by rw [hy, div_mul_cancel₀ _ hden.ne']
      have h2 : 0 < 1 - h * y := by nlinarith
      rw [div_eq_iff h2.ne']
      linear_combination h1
    have hlog := Tesi.Bergman.one_add_mul_log_le hh hh4 (hx.trans_le hxy) hy1
    rw [hback] at hlog
    rw [indicator_of_mem (show a ∈ s₂ from ⟨ha, hx, hxy.trans_lt hlt⟩)]
    refine le_add_left ?_
    simp only [q, ← hxdef]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    have h2 : Real.log (1 / x ^ 2) = 2 * Real.log (1 / x) := by
      rw [← one_div_pow, Real.log_pow, Nat.cast_ofNat]
    rw [h2, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hs₁ : ∑' _a : s₁, c ≤ N * c := by
    rw [ENNReal.tsum_set_const]
    refine mul_le_mul_left ?_ _
    have : s₁.encard ≤ N := by
      by_contra hcon
      obtain ⟨u, hu, hucard⟩ := exists_subset_encard_eq (k := (N + 1 : ℕ))
        (show ((N + 1 : ℕ) : ℕ∞) ≤ s₁.encard by
          push_cast
          exact Order.add_one_le_of_lt (not_le.1 hcon))
      have hufin : u.Finite := finite_of_encard_eq_coe hucard
      have := hN hufin.toFinset fun a ha ↦ hu (hufin.mem_toFinset.1 ha)
      rw [hufin.encard_eq_coe_toFinset_card] at hucard
      have : hufin.toFinset.card = N + 1 := by exact_mod_cast hucard
      omega
    exact_mod_cast this
  rw [FRS.Disc.discSum, tsum_image
    (fun b ↦ ENNReal.ofReal (FRS.Disc.kap (2 * Real.artanh t) z b)) hT]
  calc ∑' a : Λ, ENNReal.ofReal (FRS.Disc.kap (2 * Real.artanh t) z (T a))
      = ∑' a, Λ.indicator (fun a ↦
          ENNReal.ofReal (FRS.Disc.kap (2 * Real.artanh t) z (T a))) a :=
        tsum_subtype Λ fun a ↦ ENNReal.ofReal (FRS.Disc.kap (2 * Real.artanh t) z (T a))
    _ ≤ ∑' a, (s₁.indicator (fun _ ↦ c) a + s₂.indicator q a) := by
        refine tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ Λ
        · rw [indicator_of_mem ha]
          exact hterm a ha
        · rw [indicator_of_notMem ha]
          exact zero_le
    _ = ∑' _a : s₁, c + ∑' a : s₂, q a := by
        rw [tsum_add, ← tsum_subtype s₁ fun _ ↦ c, ← tsum_subtype s₂ q]
    _ ≤ _ := add_le_add hs₁ (le_of_eq ENNReal.tsum_mul_left)

/-! ### The lower density -/

/-- The number of points of `Λ` with `dd ≤ 1/2` from `z` after the move. -/
private theorem ncard_push_le {Λ : Set ℂ} (hz : z ∈ disc) {T : ℂ → ℂ}
    (hTd : ∀ a ∈ Λ, T a ∈ disc) (hfix : ∀ a ∈ Λ, rho z a ≤ 1 / 2 → T a = a)
    (hge : ∀ a ∈ Λ, 1 / 2 < rho z a → 1 / 2 < rho z (T a))
    {N : ℕ} (hN : ∀ s : Finset ℂ, (∀ a ∈ s, a ∈ Λ ∧ rho z a ≤ 1 / 2) → s.card ≤ N) :
    (T '' Λ ∩ {w | FRS.Disc.dd z w ≤ 1 / 2}).ncard ≤ N := by
  have hsub : T '' Λ ∩ {w | FRS.Disc.dd z w ≤ 1 / 2} ⊆ {a ∈ Λ | rho z a ≤ 1 / 2} := by
    rintro _ ⟨⟨a, ha, rfl⟩, hd⟩
    have h1 : rho z (T a) ≤ 1 / 2 := by
      rw [rho_eq_tanh_dd hz (hTd a ha)]
      exact (Real.tanh_strictMono.monotone (by
        change FRS.Disc.dd z (T a) ≤ 1 / 2 at hd
        linarith : FRS.Disc.dd z (T a) / 2 ≤ 1 / 4)).trans tanh_quarter_le
    have h2 : rho z a ≤ 1 / 2 := le_of_not_gt fun h ↦ (hge a ha h).not_ge h1
    rw [hfix a ha h2]
    exact ⟨ha, h2⟩
  have hfin : {a ∈ Λ | rho z a ≤ 1 / 2}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := hN s fun a ha ↦ hs ha
    omega
  refine (ncard_le_ncard hsub hfin).trans ?_
  rw [ncard_eq_toFinset_card _ hfin]
  exact hN _ fun a ha ↦ hfin.mem_toFinset.1 ha

/-- The logarithm of the denominator of the density tends to infinity. -/
private theorem tendsto_log_one_sub :
    Tendsto (fun t : ℝ ↦ Real.log (1 / (1 - t))) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.const_sub 1
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (show t < 1 from ht)
  have h2 := tendsto_inv_nhdsGT_zero.comp h1
  refine Real.tendsto_log_atTop.comp (h2.congr fun t ↦ ?_)
  simp

/-- A linear lower bound in `log (1 / (1 - t))` for the numerators gives a lower bound for the
lower density. -/
private theorem lt_lowerDensityDisc {Λ : Set ℂ} (hα : 0 < α) {β C t₀ : ℝ} (hβ : α < β)
    (ht₀ : t₀ < 1)
    (h : ∀ t ∈ Ioo t₀ 1, ∀ z ∈ disc,
      ENNReal.ofReal (β * Real.log (1 / (1 - t)) - C) ≤
        ∑' a : {a ∈ Λ | 1 / 2 < rho z a ∧ rho z a < t},
          ENNReal.ofReal (Real.log (1 / rho z a ^ 2))) :
    ENNReal.ofReal α < lowerDensityDisc Λ := by
  set α' := (α + β) / 2 with hα'
  have h1 : α < α' := by
    rw [hα']
    linarith
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hα.trans h1)).2 h1) ?_
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hL := tendsto_log_one_sub.eventually_ge_atTop (max (C / (β - α')) 1)
  filter_upwards [hL, Ioo_mem_nhdsLT ht₀] with t htL ht
  refine le_iInf₂ fun z hz ↦ ?_
  set L := Real.log (1 / (1 - t))
  have hL1 : 1 ≤ L := (le_max_right _ _).trans htL
  have hβ' : 0 < β - α' := by
    rw [hα']
    linarith
  have hC : C ≤ (β - α') * L := by
    have := (div_le_iff₀ hβ').1 ((le_max_left _ _).trans htL)
    linarith
  rw [discQuotient, ENNReal.le_div_iff_mul_le (Or.inl
    (ENNReal.ofReal_pos.2 (show 0 < L by linarith)).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (hα.trans h1).le]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (h t ht z hz)

/-- All the points of `Λ` with `ρ(z,a) > 1/2` can be moved away from `z` at once. -/
private theorem exists_push_map {Λ : Set ℂ} (hΛ : Λ ⊆ disc) (hz : z ∈ disc) {h : ℝ}
    (hh : 0 ≤ h) (hh1 : h < 1) :
    ∃ T : ℂ → ℂ, ∀ a, a ∈ Λ → T a ∈ disc ∧ rho a (T a) ≤ h ∧ (rho z a ≤ 1 / 2 → T a = a) ∧
      (1 / 2 < rho z a → rho z (T a) = (rho z a + h) / (1 + h * rho z a)) := by
  have hpush : ∀ a, ∃ b, a ∈ Λ → b ∈ disc ∧ rho a b ≤ h ∧ (rho z a ≤ 1 / 2 → b = a) ∧
      (1 / 2 < rho z a → rho z b = (rho z a + h) / (1 + h * rho z a)) := by
    intro a
    by_cases ha : a ∈ Λ
    swap
    · exact ⟨a, fun h ↦ absurd h ha⟩
    rcases le_or_gt (rho z a) (1 / 2) with hx | hx
    · refine ⟨a, fun _ ↦ ⟨hΛ ha, ?_, fun _ ↦ rfl, fun h ↦ absurd hx h.not_ge⟩⟩
      simp [rho, hh]
    obtain ⟨b, hb, hab, hzb⟩ := exists_push hz (hΛ ha) hh hh1 hx
    exact ⟨b, fun _ ↦ ⟨hb, hab.le, fun h ↦ absurd h hx.not_ge, fun _ ↦ hzb⟩⟩
  choose T hT using hpush
  exact ⟨T, hT⟩

/-- A separated set of the disc is separated for the hyperbolic distance. -/
private theorem sep_artanh_of_separatedBy {Λ : Set ℂ} (hΛ : Λ ⊆ disc) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hsep : SeparatedBy δ Λ) : FRS.Disc.Sep (2 * Real.artanh δ) Λ := by
  refine ⟨hΛ, fun a ha b hb hab ↦ ?_⟩
  have h1 := hsep a ha b hb hab
  rw [rho_eq_tanh_dd (hΛ ha) (hΛ hb), ← Real.tanh_artanh (x := δ) ⟨by linarith, hδ1⟩] at h1
  linarith [Real.tanh_strictMono.le_iff_le.1 h1]

/-- The bound for the logarithmic sum, written with `log (1 / (1 - t))`. -/
private theorem ofReal_log_le_of_le_add {κ h C t : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hC : 0 ≤ C)
    (ht : t ∈ Ioo (0 : ℝ) 1) {Q : ℝ≥0∞}
    (htot : ENNReal.ofReal (κ * Real.log (1 / (1 - t ^ 2)) - κ / Real.pi) ≤
      ENNReal.ofReal (1 / (2 * (1 + h))) * Q + ENNReal.ofReal C) :
    ENNReal.ofReal (2 * (1 + h) * κ * Real.log (1 / (1 - t)) -
      2 * (1 + h) * (κ * Real.log 2 + κ / Real.pi + C)) ≤ Q := by
  rcases eq_or_ne Q ∞ with hQ | hQ
  · rw [hQ]
    exact le_top
  rw [← ENNReal.ofReal_toReal hQ] at htot ⊢
  have hQ0 : 0 ≤ Q.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) hQ0) hC,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) hQ0) hC)] at htot
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : Real.log (1 / (1 - t)) - Real.log 2 ≤ Real.log (1 / (1 - t ^ 2)) := by
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    have h2 : 0 < 1 + t := by linarith [ht.1]
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, one_div, one_div, Real.log_inv,
      Real.log_inv, Real.log_mul h1.ne' h2.ne']
    linarith [Real.log_le_log h2 (by linarith [ht.2] : 1 + t ≤ 2)]
  have h3 := mul_le_mul_of_nonneg_left hlog hκ
  have h4 : κ * Real.log (1 / (1 - t)) - (κ * Real.log 2 + κ / Real.pi + C) ≤
      Q.toReal / (2 * (1 + h)) := by
    rw [show Q.toReal / (2 * (1 + h)) = 1 / (2 * (1 + h)) * Q.toReal by ring]
    linarith
  rw [le_div_iff₀ (by positivity)] at h4
  refine le_trans (le_of_eq ?_) h4
  ring

/-- **Step E5**: if every small perturbation of a separated sequence `Λ` keeps the lower
inequality, then the lower density of `Λ` is larger than `α`. -/
private theorem lt_lowerDensityDisc_of_stable (hα : 0 < α) {Λ : Set ℂ} (hΛ : Λ ⊆ disc)
    {h₁ h A : ℝ} (hsep : SeparatedBy h₁ Λ) (h₁1 : h₁ ≤ 1) (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hhh : h ≤ h₁ / 4)
    (hA : 0 < A)
    (hstab : ∀ e : ℂ → ℂ, (∀ a ∈ Λ, e a ∈ disc ∧ rho a (e a) ≤ h) →
      ∀ f, DifferentiableOn ℂ f disc → sqNorm α f < ∞ →
        ENNReal.ofReal A * sqNorm α f ≤ ∑' a : Λ, sqVal α f (e a))
    {N : ℕ} (hN : ∀ ζ ∈ disc, ∀ s : Finset ℂ, (∀ a ∈ s, a ∈ Λ ∧ rho ζ a ≤ 1 / 2) → s.card ≤ N) :
    ENNReal.ofReal α < lowerDensityDisc Λ := by
  have h₁0 : 0 < h₁ := by linarith
  set ε := α * h / (2 * (1 + h)) with hε
  have hε0 : 0 < ε := by positivity
  have hβ : α < (1 + h) * (α - ε) := by
    have e : (1 + h) * (α - ε) = α + α * h / 2 := by
      rw [hε]
      field_simp
      ring
    rw [e]
    linarith [mul_pos hα hh]
  have hεα : ε < α := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 + h)
      (sub_nonpos.2 (not_lt.1 hcon))
    linarith
  set κ := (α - ε) / 2 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]
    linarith
  obtain ⟨K, hK⟩ := exists_isSampW α hε0 (δ := h₁ / 2) (half_pos h₁0) hA
  obtain ⟨m₀, hm₀⟩ := FRS.Disc.exists_discMass_le_discSum κ.toNNReal κ.toNNReal
    (Real.toNNReal_pos.2 hκ0) K
  set c₀ := Real.log (1 / Real.tanh (1 / 4))
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg
    ((one_le_div tanh_quarter_pos).2 (tanh_quarter_le.trans (by norm_num)))
  set C₁ := N * c₀ + (max m₀ 0 + 2 * N) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set t₀ := Real.tanh (1 / 2) with ht₀
  have ht₀1 : t₀ < 1 := Real.tanh_lt_one _
  have ht₀0 : 0 < t₀ := by
    rw [ht₀, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by norm_num)) (Real.cosh_pos _)
  refine lt_lowerDensityDisc hα hβ ht₀1
    (C := 2 * (1 + h) * (κ * Real.log 2 + κ / Real.pi + C₁)) fun t ht z hz ↦ ?_
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht₀0.trans ht.1, ht.2⟩
  have htanh : Real.tanh (Real.artanh t) = t :=
    Real.tanh_artanh ⟨by linarith [ht01.1], ht.2⟩
  -- the moved points
  obtain ⟨T, hT⟩ := exists_push_map hΛ hz hh.le (by linarith : h < 1)
  have hTd : ∀ a ∈ Λ, T a ∈ disc := fun a ha ↦ (hT a ha).1
  have hmove : ∀ a ∈ Λ, T a ∈ disc ∧ rho a (T a) ≤ h := fun a ha ↦ ⟨hTd a ha, (hT a ha).2.1⟩
  have hsepT : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → h₁ / 2 ≤ rho (T a) (T b) := fun a ha b hb hab ↦
    le_trans (by linarith) (hsep.sub_le_rho_map hΛ hmove ha hb hab)
  have hinj : InjOn T Λ := hsep.injOn_map hΛ hmove (by linarith)
  have hTdisc : T '' Λ ⊆ disc := image_subset_iff.2 hTd
  have hTsep : SeparatedBy (h₁ / 2) (T '' Λ) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hsepT a ha b hb fun h ↦ hab (h ▸ rfl)
  have hTlow : LowerIneq α (T '' Λ) A := by
    intro f hf hfin
    rw [tsum_image (fun b ↦ sqVal α f b) hinj]
    exact hstab T hmove f hf hfin
  -- the necessary condition for the uniform norm
  have hρ1 : h₁ / 2 < 1 := by linarith
  have hFsep : FRS.Disc.Sep (2 * Real.artanh (h₁ / 2)) (T '' Λ) :=
    sep_artanh_of_separatedBy hTdisc (half_pos h₁0) hρ1 hTsep
  have hloc : FRS.Disc.LocFin (T '' Λ) :=
    FRS.Disc.Sep.locFin (mul_pos two_pos (Real.artanh_pos ⟨half_pos h₁0, hρ1⟩)) hFsep
  have hR : 1 ≤ 2 * Real.artanh t := by
    have h1 : Real.tanh (1 / 2) ≤ Real.tanh (Real.artanh t) := by
      rw [htanh, ← ht₀]
      exact ht.1.le
    linarith [Real.tanh_strictMono.le_iff_le.1 h1]
  have hmain := hm₀ _ _ (isDW_discWeight hκ0.le) _ hloc (hK _ hTdisc hTsep hTlow) z hz _ hR
  have hmass := le_discMass_discWeight hκ0.le hR hz
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), htanh] at hmass
  have hcard := ncard_push_le hz hTd (fun a ha ↦ (hT a ha).2.2.1)
    (fun a ha hx ↦ by
      rw [(hT a ha).2.2.2 hx, lt_div_iff₀ (by positivity)]
      have : rho z a < 1 := by
        rw [rho_eq_tanh_dd hz (hΛ ha)]
        exact Real.tanh_lt_one _
      nlinarith [mul_nonneg hh.le (by linarith : (0 : ℝ) ≤ 1 - rho z a / 2)])
    (hN z hz)
  have hsum := discSum_push_le hΛ hz hh (by linarith) hinj hTd
    (fun a ha ↦ (hT a ha).2.2.2) (hN z hz) ht01
  set Q := ∑' a : {a ∈ Λ | 1 / 2 < rho z a ∧ rho z a < t},
    ENNReal.ofReal (Real.log (1 / rho z a ^ 2))
  have htot : ENNReal.ofReal (κ * Real.log (1 / (1 - t ^ 2)) - κ / Real.pi) ≤
      ENNReal.ofReal (1 / (2 * (1 + h))) * Q + ENNReal.ofReal C₁ := by
    refine (hmass.trans hmain).trans ((add_le_add hsum (ENNReal.ofReal_le_ofReal
      (show _ ≤ max m₀ 0 + 2 * (N : ℝ) from add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcard) zero_le_two)))).trans_eq ?_)
    rw [hC₁, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg N) hc₀0) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    ring
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    (ofReal_log_le_of_le_add hκ0.le hh hC₁0 ht01 htot)
  rw [hκ]
  ring

/-! ### The theorem -/

/-- The sum over `Γ` of values at the image of a map with bounded fibres. -/
private theorem tsum_comp_le {Γ Γ' : Set ℂ} {σ : ℂ → ℂ} (hσ : ∀ a ∈ Γ, σ a ∈ Γ') {n : ℕ}
    (hn : ∀ b ∈ Γ', ∀ s : Finset ℂ, (∀ a ∈ s, a ∈ Γ ∧ σ a = b) → s.card ≤ n) (F : ℂ → ℝ≥0∞) :
    ∑' a : Γ, F (σ a) ≤ n * ∑' b : Γ', F b := by
  classical
  have h1 : ∀ a : Γ, F (σ a) = ∑' b : Γ', if σ a = b then F b else 0 := by
    intro a
    rw [tsum_eq_single (⟨σ a, hσ a a.property⟩ : Γ') fun b hb ↦ ?_]
    · simp
    · exact ite_eq_right fun h ↦ hb (Subtype.ext h.symm)
  rw [tsum_congr h1, tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun b ↦ tsum_le_of_sum_le' zero_le fun s ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine hn b b.property _ fun a ha ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
  exact ⟨x.property, (Finset.mem_filter.1 hx).2⟩

/-- A step small enough for the stability of a lower inequality with constant `A`. -/
private theorem exists_step {K A : ℝ} (hK : 0 < K) (hA : 0 < A) (n : ℕ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 8 ∧ ∀ h', 0 ≤ h' → h' ≤ h → n * (K * h') ^ 2 ≤ A / 4 := by
  set r := Real.sqrt (A / (4 * (n + 1))) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  refine ⟨min (1 / 8) (r / K), lt_min (by norm_num) (div_pos hr0 hK), min_le_left _ _,
    fun h' h0 hle ↦ ?_⟩
  have h1 : K * h' ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hK]
    exact hle.trans (min_le_right _ _)
  have h2 := pow_le_pow_left₀ (mul_nonneg hK.le h0) h1 2
  rw [hr, Real.sq_sqrt (by positivity)] at h2
  calc n * (K * h') ^ 2 ≤ (n + 1) * (A / (4 * (n + 1))) :=
        mul_le_mul (by linarith) h2 (sq_nonneg _) (by positivity)
    _ = A / 4 := by field_simp

/-- **Theorem 3.2** (Seip), necessity. -/
theorem theorem3_2_necessity (hα : 0 < α) (hΓ : Γ ⊆ Bergman.disc)
    (h : BOC.IsDiskSampling (discWeight α) Γ) :
    IsFiniteUnionDiskSeparated Γ ∧
      ∃ Γ' ⊆ Γ, BOC.IsDiskSeparated Γ' ∧ ENNReal.ofReal α < lowerDensityDisc Γ' := by
  obtain ⟨A, B, hA, hAB⟩ := h
  have hmem : ∀ f, DifferentiableOn ℂ f disc → sqNorm α f < ∞ →
      BOC.MemBergman (discWeight α) f := fun f hf hfin ↦
    ⟨hf, (bergmanNormSq_discWeight α f).trans_lt hfin⟩
  have hlow : LowerIneq α Γ A := fun f hf hfin ↦ by
    have := (hAB f (hmem f hf hfin)).1
    rwa [bergmanNormSq_discWeight, diskSeqNormSq_discWeight α hΓ,
      ← ENNReal.ofReal_coe_nnreal] at this
  have hupp : ∀ f, DifferentiableOn ℂ f disc → sqNorm α f < ∞ →
      ∑' a : Γ, sqVal α f a ≤ B * sqNorm α f := fun f hf hfin ↦ by
    have := (hAB f (hmem f hf hfin)).2
    rwa [bergmanNormSq_discWeight, diskSeqNormSq_discWeight α hΓ] at this
  have hsepBOC : ∀ (Λ : Set ℂ) (δ : ℝ), 0 < δ → Λ ⊆ disc → SeparatedBy δ Λ →
      BOC.IsDiskSeparated Λ := fun Λ δ hδ hΛ hsep ↦
    ⟨hΛ, δ, hδ, fun a ha b hb hab ↦ (hsep a ha b hb hab).trans_eq (norm_div _ _).symm⟩
  -- E1
  obtain ⟨n, hn⟩ := exists_card_le hα hΓ B hupp
  obtain ⟨G, hG, hGU⟩ := exists_sep_pieces hΓ hn
  refine ⟨⟨n, G, fun i ↦ hsepBOC _ _ (by norm_num) ((hG i).1.trans hΓ) (hG i).2, hGU⟩, ?_⟩
  have hG' : ∀ i, G i ⊆ disc ∧ SeparatedBy (1 / 2) (G i) := fun i ↦
    ⟨(hG i).1.trans hΓ, (hG i).2⟩
  -- E3: a separated subsequence with the lower inequality
  obtain ⟨K, hK0, hK⟩ := exists_stability hα
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  obtain ⟨h₁, h₁0, h₁8, hstep₁⟩ := exists_step hK0 hA' n
  obtain ⟨Γ', hΓ'Γ, hΓ'sep, hΓ'max⟩ := exists_maximal_sep Γ h₁0
  have hΓ'd : Γ' ⊆ disc := hΓ'Γ.trans hΓ
  have hnear : ∀ a, ∃ b, a ∈ Γ → b ∈ Γ' ∧ rho a b < h₁ := fun a ↦ by
    by_cases ha : a ∈ Γ
    · obtain ⟨b, hb⟩ := hΓ'max a ha
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨a, fun h ↦ absurd h ha⟩
  choose σ hσ using hnear
  set A₁ : ℝ := A / 4 / (n + 1) with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  have hlow' : LowerIneq α Γ' A₁ := by
    intro f hf hfin
    have h1 := hK n G hG' Γ hGU.le A hlow h₁ h₁0.le h₁8 (hstep₁ h₁ h₁0.le le_rfl) σ
      (fun a ha ↦ ⟨hΓ'd (hσ a ha).1, (hσ a ha).2.le⟩) f hf hfin
    have h2 := tsum_comp_le (fun a ha ↦ (hσ a ha).1) (n := n) (fun b hb s hs ↦
      hn b (hΓ'd hb) s fun a ha ↦ by
        obtain ⟨haΓ, hab⟩ := hs a ha
        refine ⟨haΓ, ?_⟩
        rw [Tesi.Bergman.rho_comm, ← hab]
        linarith [(hσ a haΓ).2]) (sqVal α f)
    have h3 : ENNReal.ofReal (A / 4) = ((n : ℝ≥0∞) + 1) * ENNReal.ofReal A₁ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
        ← ENNReal.ofReal_mul (by positivity), hA₁, mul_div_cancel₀]
      positivity
    have h4 : ((n : ℝ≥0∞) + 1) * (ENNReal.ofReal A₁ * sqNorm α f) ≤
        ((n : ℝ≥0∞) + 1) * ∑' b : Γ', sqVal α f b := by
      rw [← mul_assoc, ← h3]
      exact (h1.trans h2).trans (mul_le_mul_left (le_add_of_nonneg_right zero_le) _)
    exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h4
  refine ⟨Γ', hΓ'Γ, hsepBOC _ _ h₁0 hΓ'd hΓ'sep, ?_⟩
  -- E3 again, and E4, E5
  obtain ⟨h₂, h₂0, h₂8, hstep₂⟩ := exists_step hK0 hA₁0 n
  set h₃ := min (h₁ / 4) h₂
  have h₃0 : 0 < h₃ := lt_min (by positivity) h₂0
  have h₃8 : h₃ ≤ 1 / 8 := (min_le_right _ _).trans h₂8
  refine lt_lowerDensityDisc_of_stable hα hΓ'd (A := A₁ / 4) (N := n) hΓ'sep
    (h₁8.trans (by norm_num)) h₃0 h₃8
    (min_le_left _ _) (by positivity) (fun e he f hf hfin ↦ ?_)
    fun ζ hζ s hs ↦ hn ζ hζ s fun a ha ↦ ⟨hΓ'Γ (hs a ha).1, (hs a ha).2⟩
  exact hK n G hG' Γ' (hΓ'Γ.trans hGU.le) A₁ hlow' h₃ h₃0.le h₃8
    (hstep₂ h₃ h₃0.le (min_le_right _ _)) e he f hf hfin

end Tesi.Interpolation
