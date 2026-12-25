/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SamplingAux

/-!
# Sampling in the disc: the sufficient condition (blueprint M13, part E4)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal
open AnalysisToolkit (discInvolution)

namespace FRS.Disc

/-- A holomorphic function which takes the values of `f` on a finite separated set `Z` and is
small if these values are small. -/
private theorem exists_correction {f H : ℂ → ℂ} {φ : ℂ → ℝ} {s' A τ η : ℝ} {N : ℕ}
    {Z : Finset ℂ} (hs' : s' ≤ 1) (hHs : DifferentiableOn ℂ H (ball 0 s'))
    (hHA' : ∀ w ∈ ball (0 : ℂ) s', |(H w).re - φ w| ≤ A) (hZs : ∀ l ∈ Z, l ∈ ball (0 : ℂ) s')
    (hτI : τ ∈ Ioo (0 : ℝ) 1) (hsep : ∀ l ∈ Z, ∀ m ∈ Z, l ≠ m → τ ≤ ‖discInvolution m l‖)
    (hZN : Z.card ≤ N) (hη0 : 0 ≤ η) (hfl : ∀ l ∈ Z, ‖f l‖ ≤ η * Real.exp (φ l)) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball 0 s') ∧ (∀ a ∈ Z, Q a = f a) ∧
      ∀ w ∈ ball (0 : ℂ) s',
        ‖Q w‖ ≤ η * ((N + 1) * Real.exp (2 * A) * τ⁻¹ ^ N) * Real.exp (φ w) := by
  classical
  have hs'𝔻 : ball (0 : ℂ) s' ⊆ 𝔻 := ball_subset_ball hs'
  have hZ𝔻 : ∀ l ∈ Z, l ∈ 𝔻 := fun l hl ↦ hs'𝔻 (hZs l hl)
  have hτ1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτI.1).2 hτI.2.le
  have : 0 < τ⁻¹ := inv_pos.2 hτI.1
  set Q : ℂ → ℂ := fun w ↦ ∑ l ∈ Z, f l * exp (H w - H l) *
    ∏ m ∈ Z.erase l, discInvolution m w / discInvolution m l with hQ
  have hQZ : ∀ a ∈ Z, Q a = f a := by
    intro a ha
    rw [hQ]
    change ∑ l ∈ Z, f l * exp (H a - H l) *
      ∏ m ∈ Z.erase l, discInvolution m a / discInvolution m l = f a
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [sub_self, Complex.exp_zero, mul_one, Finset.prod_eq_one, mul_one]
      intro m hm
      refine div_self fun h0 ↦ ?_
      have hm' := Finset.mem_erase.1 hm
      have h1 := hsep a ha m hm'.2 hm'.1.symm
      rw [h0, norm_zero] at h1
      exact (lt_of_lt_of_le hτI.1 h1).false
    · intro l _ hla
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hla.symm, ha⟩), mul_zero]
      rw [AnalysisToolkit.discInvolution_self, zero_div]
  have hQd : DifferentiableOn ℂ Q (ball 0 s') := by
    refine DifferentiableOn.fun_sum fun l _ ↦ ?_
    refine ((differentiableOn_const _).mul (hHs.sub_const _).cexp).mul ?_
    refine DifferentiableOn.fun_finsetProd fun m hm ↦ ?_
    have hm' := hZ𝔻 m (Finset.mem_of_mem_erase hm)
    exact ((AnalysisToolkit.differentiableOn_discInvolution (mem_ball_zero_iff.1 hm')).mono
      hs'𝔻).div_const _
  refine ⟨Q, hQd, hQZ, ?_⟩
  intro w hw
  have hterm : ∀ l ∈ Z, ‖f l * exp (H w - H l) *
      ∏ m ∈ Z.erase l, discInvolution m w / discInvolution m l‖ ≤
      η * Real.exp (2 * A) * τ⁻¹ ^ N * Real.exp (φ w) := by
    intro l hl
    have h1 := hfl l hl
    have h2 : ‖exp (H w - H l)‖ ≤ Real.exp (φ w - φ l + 2 * A) := by
      rw [Complex.norm_exp, Complex.sub_re]
      refine Real.exp_le_exp.2 ?_
      have h3 := (abs_le.1 (hHA' w hw)).2
      have h4 := (abs_le.1 (hHA' l (hZs l hl))).1
      linarith
    have h5 : ‖∏ m ∈ Z.erase l, discInvolution m w / discInvolution m l‖ ≤ τ⁻¹ ^ N := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ τ⁻¹) (fun _ _ ↦ norm_nonneg _)
        fun m hm ↦ ?_).trans ?_
      · have hm' := Finset.mem_erase.1 hm
        have hm𝔻 := hZ𝔻 m hm'.2
        have h6 := hsep l hl m hm'.2 hm'.1.symm
        have h10 : ‖discInvolution m w‖ ≤ 1 :=
          (mem_ball_zero_iff.1 (discInvolution_maps hm𝔻 (hs'𝔻 hw))).le
        rw [norm_div, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) h10).trans
          (inv_anti₀ hτI.1 h6)
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hτ1 ((Finset.card_erase_le).trans hZN)
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h5
      (norm_nonneg _) (by positivity)).trans_eq ?_
    have e : Real.exp (φ l) * Real.exp (φ w - φ l + 2 * A) =
        Real.exp (2 * A) * Real.exp (φ w) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [mul_assoc η, e]
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  have h1 : (Z.card : ℝ) ≤ N + 1 := by
    have : (Z.card : ℝ) ≤ N := by exact_mod_cast hZN
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  ring

/-- On the disc of hyperbolic radius `R` the truncated Green function is a logarithm. -/
private theorem gR_eq_log {R : ℝ} (hR0 : 0 < R) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (tR R)) :
    gR R (dd 0 w) = Real.log (tR R / ‖w‖) := by
  have hsI := tR_mem_Ioo hR0
  have hw𝔻 : w ∈ 𝔻 := ball_subset_ball hsI.2.le hw
  rw [gR_dd_zero_of_norm_lt R (mem_ball_zero_iff.1 hw𝔻)]
  rcases eq_or_ne w 0 with rfl | hw0
  · simp only [norm_zero, Real.log_zero, sub_zero, div_zero]
    exact max_eq_left (Real.log_nonpos hsI.1.le hsI.2.le)
  have hn := norm_pos_iff.2 hw0
  rw [← Real.log_div hsI.1.ne' hn.ne']
  exact max_eq_right (Real.log_nonneg ((one_le_div hn).2 (mem_ball_zero_iff.1 hw).le))

/-- The sum of the kernel at the origin is at most the Jensen sum over the points of `Λ` in the
disc of radius `R`. -/
private theorem discSum_zero_le {R : ℝ} (hR0 : 0 < R) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (Z : Finset ℂ)
    (hmemZ : ∀ l, l ∈ Z ↔ l ∈ Λ ∧ dd 0 l < R) :
    discSum R Λ 0 ≤ ENNReal.ofReal (∑ a ∈ Z, Real.log (tR R / ‖a‖)) := by
  classical
  have hZball : ∀ a ∈ Z, a ∈ ball (0 : ℂ) (tR R) := fun a ha ↦
    (mem_ball_tR_iff (hΛ ((hmemZ a).1 ha).1)).2 ((hmemZ a).1 ha).2
  have hzero : ∀ l : Λ, l ∉ Z.subtype (· ∈ Λ) → ENNReal.ofReal (kap R 0 l) = 0 := by
    intro l hl
    have h1 : R ≤ dd 0 (l : ℂ) := by
      rw [Finset.mem_subtype, hmemZ] at hl
      exact not_lt.1 fun h ↦ hl ⟨l.property, h⟩
    have h2 : gR R (dd 0 (l : ℂ)) = 0 := by
      have hl𝔻 := hΛ l.property
      rw [gR_dd_zero_of_norm_lt R (mem_ball_zero_iff.1 hl𝔻)]
      refine max_eq_left (sub_nonpos.2 (Real.log_le_log (tR_mem_Ioo hR0).1 ?_))
      refine not_lt.1 fun h ↦ ?_
      exact (not_lt.2 h1) ((mem_ball_tR_iff hl𝔻).1 (mem_ball_zero_iff.2 h))
    rw [kap, h2, ite_self, ENNReal.ofReal_zero]
  rw [discSum, tsum_eq_sum hzero,
    ENNReal.ofReal_sum_of_nonneg fun a ha ↦ by
      rw [← gR_eq_log hR0 (hZball a ha)]; exact le_max_left _ _]
  rw [Finset.sum_subtype_eq_sum_filter (s := Z) (p := (· ∈ Λ))
    (f := fun l ↦ ENNReal.ofReal (kap R 0 l))]
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
    (Finset.sum_le_sum fun a ha ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [← gR_eq_log hR0 (hZball a ha), kap]
  split_ifs
  exacts [le_rfl, le_max_left _ _]

/-- The logarithmic average of `μ` over a disc is at most the mass of the truncated Green
function. -/
private theorem ofReal_logAverage_le (R : ℝ) (hR0 : 0 < R) (μ : Measure ℂ) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) (tR R), Real.log (tR R / ‖w‖) ∂μ) ≤
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
  have hsI := tR_mem_Ioo hR0
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h1 : ENNReal.ofReal (∫ w in ball (0 : ℂ) (tR R), Real.log (tR R / ‖w‖) ∂μ) ≤
      ∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd 0 w)) ∂μ := by
    by_cases hi : Integrable (fun w ↦ Real.log (tR R / ‖w‖)) (μ.restrict (ball 0 (tR R)))
    swap
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
    rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_ball).mono
      fun w hw ↦ by
        change 0 ≤ Real.log (tR R / ‖w‖)
        rw [← gR_eq_log hR0 hw]
        exact le_max_left _ _)]
    refine le_trans (le_of_eq ?_) (lintegral_mono_set (ball_subset_ball hsI.2.le))
    exact setLIntegral_congr_fun measurableSet_ball fun w hw ↦ by simp only [gR_eq_log hR0 hw]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hπ.le), ENNReal.ofReal_inv_of_pos hπ, mul_comm,
    ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right h1 _

/-- Small values of a function on a separated set can be interpolated, in the hyperbolic disc of
radius `R` about the origin, by a small function holomorphic in the disc of radius `R + 1`. -/
private theorem exists_small_interpolant (C : ℝ≥0) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 < R) :
    ∃ M > (0 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ f : ℂ → ℂ, ∀ η : ℝ, 0 ≤ η →
      (∀ l ∈ Λ, ‖wt φ f l‖ ≤ η) → ∃ (Z : Finset ℂ) (Q : ℂ → ℂ),
        (∀ l, l ∈ Z ↔ l ∈ Λ ∧ dd 0 l < R) ∧ DifferentiableOn ℂ Q (ball 0 (tR (R + 1))) ∧
        (∀ a ∈ Z, Q a = f a) ∧
        ∀ w ∈ ball (0 : ℂ) (tR (R + 1)), ‖Q w‖ ≤ η * M * Real.exp (φ w) := by
  obtain ⟨A, hA⟩ := exists_local_phase C (R + 1)
  set s' : ℝ := tR (R + 1) with hs'
  have hs'I := tR_mem_Ioo (R := R + 1) (by linarith)
  rw [← hs'] at hs'I
  set τ : ℝ := Real.tanh (δ / 2) with hτ
  have hτI := tR_mem_Ioo hδ
  rw [tR, ← hτ] at hτI
  set N : ℕ := ⌈pack δ R⌉₊
  have : 0 < τ⁻¹ := inv_pos.2 hτI.1
  refine ⟨(N + 1) * Real.exp (2 * A) * τ⁻¹ ^ N, by positivity,
    fun c φ μ h Λ hΛ f η hη0 hΛle ↦ ?_⟩
  have h0𝔻 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hs'𝔻 : ball (0 : ℂ) s' ⊆ 𝔻 := ball_subset_ball hs'I.2.le
  -- the points in the disc of radius `R`
  obtain ⟨hfin, hcard⟩ := ncard_le_pack hδ hR0 hΛ h0𝔻
  set Z := hfin.toFinset with hZ
  have hmemZ : ∀ l, l ∈ Z ↔ l ∈ Λ ∧ dd 0 l < R := fun l ↦ by
    rw [hZ, Finite.mem_toFinset]
    rfl
  have hZN : Z.card ≤ N := by
    rw [ncard_eq_toFinset_card _ hfin, ← hZ] at hcard
    exact_mod_cast hcard.trans (Nat.le_ceil _)
  have hZs : ∀ l ∈ Z, l ∈ ball (0 : ℂ) s' := fun l hl ↦ by
    have h1 := (hmemZ l).1 hl
    exact (mem_ball_tR_iff (hΛ.1 h1.1)).2 (by linarith [h1.2])
  -- the local holomorphic function with real part `φ`
  obtain ⟨H, hH, hHA⟩ := hA c φ μ h 0 h0𝔻
  have hmem : ∀ w ∈ ball (0 : ℂ) s', w ∈ 𝔻 ∩ {z | dd z 0 < R + 1} := fun w hw ↦ by
    refine ⟨hs'𝔻 hw, ?_⟩
    change dd w 0 < R + 1
    rw [dd_symm]
    exact (mem_ball_tR_iff (hs'𝔻 hw)).1 hw
  have hHs : DifferentiableOn ℂ H (ball 0 s') := hH.mono hmem
  have hHA' : ∀ w ∈ ball (0 : ℂ) s', |(H w).re - φ w| ≤ A := fun w hw ↦
    hHA w (hs'𝔻 hw) (hmem w hw).2
  -- the correction
  have hZ𝔻 : ∀ l ∈ Z, l ∈ 𝔻 := fun l hl ↦ hΛ.1 ((hmemZ l).1 hl).1
  have hfl : ∀ l ∈ Z, ‖f l‖ ≤ η * Real.exp (φ l) := fun l hl ↦ by
    have h1 := hΛle l ((hmemZ l).1 hl).1
    rw [norm_wt, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    exact h1
  have hsep : ∀ l ∈ Z, ∀ m ∈ Z, l ≠ m → τ ≤ ‖discInvolution m l‖ := fun l hl m hm hlm ↦ by
    rw [norm_discInvolution_eq_tanh (hZ𝔻 l hl) (hZ𝔻 m hm)]
    have h7 := hΛ.2 l ((hmemZ l).1 hl).1 m ((hmemZ m).1 hm).1 hlm
    have h8 := tR_mem_Ioo (R := dd l m) (by linarith)
    rw [tR] at h8
    have h9 := Real.artanh_le_artanh_iff (x := τ) (y := Real.tanh (dd l m / 2))
      ⟨by linarith [hτI.1], hτI.2⟩ ⟨by linarith [h8.1], h8.2⟩
    rw [hτ, Real.artanh_tanh, Real.artanh_tanh] at h9
    rw [hτ]
    exact h9.1 (by linarith)
  obtain ⟨Q, hQd, hQZ, hQb⟩ := exists_correction hs'I.2.le hHs hHA' hZs hτI hsep hZN hη0 hfl
  exact ⟨Z, Q, hmemZ, hQd, hQZ, hQb⟩

/-- Jensen's formula for `f - Q`: if `|f| e^{-φ} ≤ 1`, `|f(0)| e^{-φ(0)} ≥ 1/2` and `Q` is a
correction with `|Q| ≤ e^φ / 4` agreeing with `f` on `Z`, then the Jensen sum over `Z` exceeds the
logarithmic average of `μ` by at most `log 8`. -/
private theorem sum_log_le_of_peak {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {s s' : ℝ} (hsI : s ∈ Ioo (0 : ℝ) 1) (hss' : s < s') (hs'1 : s' ≤ 1) {f Q : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f 𝔻) (hQd : DifferentiableOn ℂ Q (ball 0 s'))
    (hle : ∀ z ∈ 𝔻, ‖wt φ f z‖ ≤ 1) (hQb : ∀ w ∈ ball (0 : ℂ) s', ‖Q w‖ ≤ 1 / 4 * Real.exp (φ w))
    (h0 : 1 / 2 ≤ ‖wt φ f 0‖) (Z : Finset ℂ) (hZball : ∀ a ∈ Z, a ∈ ball (0 : ℂ) s)
    (hQZ : ∀ a ∈ Z, Q a = f a) :
    ∑ a ∈ Z, Real.log (s / ‖a‖) ≤
      Real.log 8 + (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ := by
  have hs'𝔻 : ball (0 : ℂ) s' ⊆ 𝔻 := ball_subset_ball hs'1
  set g : ℂ → ℂ := fun w ↦ f w - Q w with hg
  have hgd : DifferentiableOn ℂ g (ball 0 s') := (hf.mono hs'𝔻).sub hQd
  have hga : AnalyticOnNhd ℂ g (closedBall 0 s) :=
    (hgd.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hss')
  have h0s' : (0 : ℂ) ∈ ball (0 : ℂ) s' := mem_ball_self (hsI.1.trans hss')
  have hg0 : 1 / 4 * Real.exp (φ 0) ≤ ‖g 0‖ := by
    rw [norm_wt, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h0
    have h1 := hQb 0 h0s'
    have h2 := norm_sub_norm_le (f 0) (Q 0)
    change 1 / 4 * Real.exp (φ 0) ≤ ‖f 0 - Q 0‖
    linarith
  have hg0' : g 0 ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) hg0
  have hgZ : ∀ a ∈ Z, g a = 0 := fun a ha ↦ sub_eq_zero.2 (hQZ a ha).symm
  have hJ := jensen_fun hsI.1 hga hg0' Z fun a ha ↦ ⟨hZball a ha, hgZ a ha⟩
  have hsphere : sphere (0 : ℂ) |s| ⊆ 𝔻 := by
    rw [abs_of_pos hsI.1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hsI.2)
  have hsphere' : sphere (0 : ℂ) |s| ⊆ ball 0 s' := by
    rw [abs_of_pos hsI.1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hss')
  have hφi : CircleIntegrable φ 0 s :=
    ContinuousOn.circleIntegrable' (h.weight.continuousOn.mono hsphere)
  have hcount : (ball (0 : ℂ) s' ∩ g ⁻¹' {0}).Countable :=
    countable_zeros_ball (hgd.analyticOnNhd isOpen_ball) h0s' hg0'
  have hav : Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 s ≤
      Real.log 2 + Real.circleAverage φ 0 s := by
    have h1 : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 s :=
      MeromorphicOn.circleIntegrable_log_norm fun x hx ↦
        (hga x (by
          rw [abs_of_pos hsI.1] at hx
          exact sphere_subset_closedBall hx)).meromorphicAt
    have h2 := circleAverage_mono_of_countable hsI.1.ne' h1
      ((circleIntegrable_const (Real.log 2) 0 s).add hφi) hcount fun x hx hxT ↦ by
        have hx0 : g x ≠ 0 := fun h0 ↦ hxT ⟨hsphere' hx, h0⟩
        have h3 : ‖g x‖ ≤ 2 * Real.exp (φ x) := by
          have h4 := hle x (hsphere hx)
          rw [norm_wt, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h4
          have h5 := hQb x (hsphere' hx)
          have h6 := norm_sub_le (f x) (Q x)
          change ‖f x - Q x‖ ≤ 2 * Real.exp (φ x)
          linarith [Real.exp_pos (φ x)]
        have h7 := Real.log_le_log (norm_pos_iff.2 hx0) h3
        rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h7
    refine h2.trans_eq ?_
    rw [Real.circleAverage_add (circleIntegrable_const _ _ _) hφi, Real.circleAverage_const]
  have hlog0 : Real.log (1 / 4) + φ 0 ≤ Real.log ‖g 0‖ := by
    have h1 := Real.log_le_log (by positivity) hg0
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
  have hW := jensen_weight h.weight h.upper hsI
  have h8 : Real.log 8 = Real.log 2 - Real.log (1 / 4) := by
    rw [← Real.log_div two_ne_zero (by norm_num)]
    norm_num
  linarith

/-- The local form of E4 at the origin: if the points of `Λ` carry more than the mass of `μ`, a
normalized function that is small on `Λ` is small at `0`. -/
theorem small_at_zero (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ η > (0 : ℝ), ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      ENNReal.ofReal (1 + ε) * discMass R μ 0 ≤ discSum R Λ 0 → ∀ f, DifferentiableOn ℂ f 𝔻 →
        (∀ z ∈ 𝔻, ‖wt φ f z‖ ≤ 1) → (∀ l ∈ Λ, ‖wt φ f l‖ ≤ η) → ‖wt φ f 0‖ < 1 / 2 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  set B : ℝ := Real.log 8 + C / Real.pi with hB
  have hB0 : 0 ≤ B := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  refine ⟨max 1 ((B + 1) / (ε * c) + 2), fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hRB : B + 1 ≤ ε * (c * (R - 2)) := by
    have h1 : (B + 1) / (ε * c) ≤ R - 2 := by linarith [(le_max_right _ _).trans hR]
    rw [div_le_iff₀ (mul_pos hε hc')] at h1
    linarith
  obtain ⟨M, hM0, hinterp⟩ := exists_small_interpolant C hδ hR0
  set s : ℝ := tR R with hs
  set s' : ℝ := tR (R + 1) with hs'
  have hsI := tR_mem_Ioo hR0
  have hs'I := tR_mem_Ioo (R := R + 1) (by linarith)
  rw [← hs] at hsI
  rw [← hs'] at hs'I
  have hss' : s < s' := tR_lt_tR hR0 (lt_add_one R)
  refine ⟨1 / (4 * M), by positivity, fun φ μ h Λ hΛ hmass f hf hle hΛle ↦ ?_⟩
  by_contra h0
  rw [not_lt] at h0
  have h0𝔻 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  obtain ⟨Z, Q, hmemZ, hQd, hQZ, hQb'⟩ :=
    hinterp c φ μ h Λ hΛ f (1 / (4 * M)) (by positivity) hΛle
  have hQb : ∀ w ∈ ball (0 : ℂ) s', ‖Q w‖ ≤ 1 / 4 * Real.exp (φ w) := fun w hw ↦ by
    have e : 1 / (4 * M) * M = 1 / 4 := by field_simp
    rw [← e]
    exact hQb' w hw
  have hZball : ∀ a ∈ Z, a ∈ ball (0 : ℂ) s := fun a ha ↦
    (mem_ball_tR_iff (hΛ.1 ((hmemZ a).1 ha).1)).2 ((hmemZ a).1 ha).2
  set Φ : ℝ := (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ
  have hsum : ∑ a ∈ Z, Real.log (s / ‖a‖) ≤ Real.log 8 + Φ :=
    sum_log_le_of_peak h hsI hss' hs'I.2.le hf hQd hle hQb h0 Z hZball hQZ
  -- comparison with the mass
  have hleft := discSum_zero_le hR0 hΛ.1 Z hmemZ
  rw [← hs] at hleft
  have hΦ := ofReal_logAverage_le R hR0 μ
  rw [← hs] at hΦ
  have hA5 := discMass_bounds h hR1 h0𝔻
  have hfinal : ENNReal.ofReal (1 + ε) * discMass R μ 0 ≤ ENNReal.ofReal B + discMass R μ 0 := by
    refine hmass.trans (hleft.trans ((ENNReal.ofReal_le_ofReal hsum).trans ?_))
    refine ENNReal.ofReal_add_le.trans ?_
    refine (add_le_add le_rfl (hΦ.trans hA5.2.2.1)).trans_eq ?_
    rw [hB, ENNReal.ofReal_add (Real.log_nonneg (by norm_num)) (by positivity)]
    ring
  have htop : discMass R μ 0 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA5.2.1
  set F := (discMass R μ 0).toReal
  have hF : discMass R μ 0 = ENNReal.ofReal F := (ENNReal.ofReal_toReal htop).symm
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hlow : c * (R - 2) ≤ F := (ENNReal.ofReal_le_iff_le_toReal htop).1 hA5.1
  rw [hF, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hB0 hF0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  have := mul_le_mul_of_nonneg_left hlow hε.le
  linarith

end FRS.Disc
