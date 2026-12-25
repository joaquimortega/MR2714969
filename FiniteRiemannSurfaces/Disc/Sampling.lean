/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SamplingSufficient
public import FiniteRiemannSurfaces.Disc.SamplingNecessary
public import FiniteRiemannSurfaces.Disc.SamplingKey

/-!
# Sampling in the disc (blueprint M13, part E)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal ComplexConjugate
open AnalysisToolkit (discInvolution)

namespace FRS.Disc

/-- A sampling set contains a uniformly separated sampling set, and it remains sampling when
its points are moved a little; in both cases the constant at most doubles. -/
theorem exists_sep_isSampW (C : ℝ≥0) {K : ℝ≥0} (hK : 1 ≤ K) : ∃ δ >
    (0 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ E ⊆ 𝔻,
    IsSampW φ E K →
    (∃ Λ ⊆ E, Sep δ Λ ∧ IsSampW φ Λ (2 * K)) ∧
    ∀ e : ℂ → ℂ, (∀ x ∈ E, e x ∈ 𝔻 ∧ dd (e x) x ≤ δ) → IsSampW φ (e '' E) (2 * K) := by
  obtain ⟨C_L, hC1, hL⟩ := lipschitz_wt C
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK1
  have hC0 : 0 < C_L := lt_of_lt_of_le one_pos hC1
  set δ : ℝ := 1 / (2 * K * C_L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : C_L * δ * K ≤ 1 / 2 := le_of_eq (by rw [hδ]; field_simp)
  refine ⟨δ, hδ0, fun c φ μ h E hE hS ↦ ?_⟩
  have hφ := h.weight.continuousOn
  refine ⟨?_, fun e he ↦ ?_⟩
  · obtain ⟨Λ, hΛ⟩ : ∃ Λ, Maximal (· ∈ {S : Set ℂ | S ⊆ E ∧ Sep δ S}) Λ := by
      refine zorn_subset _ fun t ht hc ↦ ⟨⋃₀ t, ⟨?_, ?_, ?_⟩, fun s hs ↦
        subset_sUnion_of_mem hs⟩
      · exact sUnion_subset fun s hs ↦ (ht hs).1
      · exact sUnion_subset fun s hs ↦ (ht hs).2.1
      · rintro a ⟨s, hs, ha⟩ b ⟨s', hs', hb⟩ hab
        rcases hc.total hs hs' with hss | hss
        · exact (ht hs').2.2 a (hss ha) b hb hab
        · exact (ht hs).2.2 a ha b (hss hb) hab
    obtain ⟨hΛE, hΛsep⟩ := hΛ.1
    refine ⟨Λ, hΛE, hΛsep, isSampW_of_close hφ hE hK hC0.le hδK (hL c φ μ h) hS
      fun x hx ↦ ?_⟩
    by_contra hcon
    push Not at hcon
    have hxΛ : x ∉ Λ := fun hxΛ ↦
      (hcon x hxΛ (hE hx)).not_ge (by rw [dd_self]; exact hδ0.le)
    have hins : insert x Λ ∈ {S : Set ℂ | S ⊆ E ∧ Sep δ S} := by
      refine ⟨insert_subset hx hΛE, insert_subset (hE hx) hΛsep.1, ?_⟩
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact absurd rfl hab
      · exact (hcon b hb (hΛsep.1 hb)).le
      · rw [dd_symm]
        exact (hcon a ha (hΛsep.1 ha)).le
      · exact hΛsep.2 a ha b hb hab
    exact hxΛ (hΛ.2 hins (subset_insert _ _) (mem_insert _ _))
  · refine isSampW_of_close hφ hE hK hC0.le hδK (hL c φ μ h) hS fun x hx ↦
      ⟨e x, mem_image_of_mem e hx, (he x hx).1, ?_⟩
    rw [dd_symm]
    exact (he x hx).2

/-- A smooth profile with values in `[0, 1]`, equal to one at zero and vanishing from one on,
whose derivative is bounded on the positive half line. -/
private theorem exists_cutoff_profile : ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧
    (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ θ 0 = 1 ∧ (∀ x, 1 ≤ x → θ x = 0) ∧
    ∃ M, ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ M := by
  set θ : ℝ → ℝ := fun x ↦ Real.smoothTransition ((1 - x) * (4 / 3))
  have hθs : ContDiff ℝ (⊤ : ℕ∞) θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
  have hθ0 : ∀ x, 1 ≤ x → θ x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv θ x‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hθs.continuous_deriv (by simp)).continuousOn
  refine ⟨θ, hθs, fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    Real.smoothTransition.one_of_one_le (by norm_num), hθ0, M, fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with h1 | h1
  · exact hM x ⟨hx, h1⟩
  have h2 : θ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h1] with y hy using hθ0 y (le_of_lt hy)
  rw [h2.deriv_eq, deriv_const, norm_zero]
  exact (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))

/-- If `-log (1 - t²) < L` then the radius `t` is at most `tanh ((L + 2) / 2)`. -/
private theorem le_tanh_of_neg_log_lt {t L : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : -Real.log (1 - t ^ 2) < L) : t ≤ Real.tanh ((L + 2) / 2) := by
  have h2 : Real.artanh t < (L + 2) / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith, ht1.le⟩]
    have h3 : Real.log ((1 + t) / (1 - t)) ≤ Real.log 4 + -Real.log (1 - t ^ 2) := by
      have h4 : 0 < 1 - t ^ 2 := by nlinarith
      have h5 : 0 < 1 - t := by linarith
      rw [← sub_eq_add_neg, ← Real.log_div (by norm_num) h4.ne']
      refine Real.log_le_log (div_pos (by linarith) h5) ?_
      rw [div_le_div_iff₀ h5 h4]
      have h6 : (1 + t) ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h6 h5.le]
    have h7 : Real.log 4 ≤ 2 := by
      have h8 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h8, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    linarith
  refine (Real.artanh_le_artanh_iff (x := t) (y := Real.tanh ((L + 2) / 2))
    ⟨by linarith, ht1⟩ ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).1 ?_
  rw [Real.artanh_tanh]
  exact h2.le

/-- The invariant `∂̄` derivative of the cut-off `θ (-log (1 - ‖ψ_a z‖²) / L)` is `O(1 / L)`,
where `ψ_a` is the involution of the disc exchanging `0` and `a`. -/
private theorem dbar_cutoff_le {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) {θ : ℝ → ℝ}
    (hθd : Differentiable ℝ θ) {M L : ℝ} (hL0 : 0 < L) (hM : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ M) :
    (1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar
      (fun z ↦ (θ (-Real.log (1 - ‖discInvolution a z‖ ^ 2) / L) : ℂ)) z‖ ≤ (2 * M + 1) / L := by
  have ha1 := mem_ball_zero_iff.1 ha
  set ψ := discInvolution a with hψ
  have hψm : MapsTo ψ 𝔻 𝔻 := discInvolution_maps ha
  have hz2 := one_sub_sq_pos hz
  have hw2 : 0 < 1 - ‖ψ z‖ ^ 2 := one_sub_sq_pos (hψm hz)
  have hw1 : ‖ψ z‖ ≤ 1 := (mem_ball_zero_iff.1 (hψm hz)).le
  set x := -Real.log (1 - ‖ψ z‖ ^ 2) / L
  have hx0 : 0 ≤ x := by
    refine div_nonneg (neg_nonneg.2 (Real.log_nonpos hw2.le ?_)) hL0.le
    linarith [sq_nonneg ‖ψ z‖]
  have hψd : DifferentiableAt ℂ ψ z :=
    (AnalysisToolkit.differentiableOn_discInvolution ha1).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have h1 := norm_dbar_comp_normSq_le (Θ := fun x ↦ θ (-Real.log (1 - x) / L))
    (d := deriv θ x * (((1 - ‖ψ z‖ ^ 2)⁻¹) / L)) hψd (by
      have h2 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) ((1 - ‖ψ z‖ ^ 2)⁻¹)
          (‖ψ z‖ ^ 2) := by
        have h3 := (((hasDerivAt_id (‖ψ z‖ ^ 2)).const_sub 1).log hw2.ne').neg
        refine h3.congr_deriv ?_
        rw [id_eq, neg_div, neg_neg, one_div]
      exact (hθd _).hasDerivAt.comp _ (h2.div_const L))
  have h5 := AnalysisToolkit.norm_deriv_discInvolution ha1 (mem_ball_zero_iff.1 hz)
  rw [← hψ] at h5
  refine (mul_le_mul_of_nonneg_left h1 hz2.le).trans ?_
  rw [h5, norm_mul, Real.norm_of_nonneg (div_nonneg (inv_nonneg.2 hw2.le) hL0.le)]
  calc (1 - ‖z‖ ^ 2) * (‖deriv θ x‖ * ((1 - ‖ψ z‖ ^ 2)⁻¹ / L) *
        (2 * ‖ψ z‖ * ((1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2))))
      = 2 * ‖ψ z‖ * ‖deriv θ x‖ / L := by
        have := hz2.ne'
        have := hw2.ne'
        field_simp
    _ ≤ (2 * M + 1) / L := by
        refine div_le_div_of_nonneg_right ?_ hL0.le
        have := mul_le_mul hw1 (hM x hx0) (norm_nonneg _) zero_le_one
        nlinarith

/-- E3: cut-off functions on large hyperbolic discs, with small `∂̄` derivative in the invariant
sense. -/
theorem cutoffDisc : ∃ C_X > (0 : ℝ), ∀ a ∈ 𝔻, ∀ L ≥ (1 : ℝ), ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
    (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ 𝔻 ∩ {z | dd z a ≤ L + 2} ∧ χ a = 1 ∧
    ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar (fun z ↦ (χ z : ℂ)) z‖ ≤ C_X / L := by
  obtain ⟨θ, hθs, hθI, hθ1, hθ0, M, hM⟩ := exists_cutoff_profile
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  refine ⟨2 * M + 1, by positivity, fun a ha L hL ↦ ?_⟩
  have ha1 := mem_ball_zero_iff.1 ha
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  set ψ := discInvolution a with hψ
  set ℓ : ℂ → ℝ := fun z ↦ -Real.log (1 - ‖ψ z‖ ^ 2) with hℓ
  set χ : ℂ → ℝ := 𝔻.indicator fun z ↦ θ (ℓ z / L) with hχ
  set r : ℝ := Real.tanh ((L + 2) / 2) with hr
  have hr1 : r < 1 := Real.tanh_lt_one _
  have hψm : MapsTo ψ 𝔻 𝔻 := discInvolution_maps ha
  have hψ1 : ∀ z ∈ 𝔻, 0 < 1 - ‖ψ z‖ ^ 2 := fun z hz ↦ one_sub_sq_pos (hψm hz)
  set S : Set ℂ := ψ '' closedBall 0 r
  have hr𝔻 : closedBall (0 : ℂ) r ⊆ 𝔻 := closedBall_subset_ball hr1
  have hSc : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn
    ((AnalysisToolkit.differentiableOn_discInvolution ha1).continuousOn.mono hr𝔻)
  have hS𝔻 : S ⊆ 𝔻 := (hψm.mono_left hr𝔻).image_subset
  -- the support
  have hsupp : Function.support χ ⊆ S := by
    intro z hz
    have hz𝔻 : z ∈ 𝔻 := mem_of_indicator_ne_zero hz
    rw [Function.mem_support, hχ, indicator_of_mem hz𝔻] at hz
    have h1 : ℓ z < L := by
      by_contra hlt
      exact hz (hθ0 _ ((one_le_div hL0).2 (not_lt.1 hlt)))
    exact ⟨ψ z, mem_closedBall_zero_iff.2 (le_tanh_of_neg_log_lt (norm_nonneg _)
      (mem_ball_zero_iff.1 (hψm hz𝔻)) h1), discInvolution_twice ha hz𝔻⟩
  have htsupp : tsupport χ ⊆ S := closure_minimal hsupp hSc.isClosed
  -- smoothness
  have hsm : ∀ z ∈ 𝔻, ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ θ (ℓ z / L)) z := by
    intro z hz
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) ψ z :=
      (((AnalysisToolkit.differentiableOn_discInvolution ha1).contDiffOn isOpen_ball
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) ℓ z :=
      ((contDiffAt_const.sub (h1.norm_sq ℝ)).log (hψ1 z hz).ne').neg
    exact hθs.contDiffAt.comp z (h2.div_const L)
  have heq : ∀ z ∈ 𝔻, χ =ᶠ[𝓝 z] fun z ↦ θ (ℓ z / L) := fun z hz ↦ by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using indicator_of_mem hw _
  refine ⟨χ, ?_, fun z ↦ ?_, ?_, ?_, fun z hz ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ 𝔻
    · exact (hsm z hz).congr_of_eventuallyEq (heq z hz)
    · have h1 : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hS𝔻 (htsupp h))
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · refine ⟨indicator_nonneg (fun _ _ ↦ (hθI _).1) z, ?_⟩
    exact indicator_apply_le' (fun _ ↦ (hθI _).2) fun _ ↦ zero_le_one
  · refine htsupp.trans fun z hz ↦ ⟨hS𝔻 hz, ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    have hw𝔻 := hr𝔻 hw
    have h1 : dd (ψ w) a = 2 * Real.artanh ‖w‖ := by
      have h0 := discInvolution_twice ha hw𝔻
      rw [← hψ] at h0
      rw [dd_eq_artanh, ← hψ, h0]
    have h2 : Real.artanh ‖w‖ ≤ Real.artanh r :=
      Real.artanh_le_artanh (by linarith [norm_nonneg w]) hr1 (mem_closedBall_zero_iff.1 hw)
    have h3 : Real.artanh r = (L + 2) / 2 := by rw [hr, Real.artanh_tanh]
    change dd (ψ w) a ≤ L + 2
    linarith
  · have h0 : ψ a = 0 := AnalysisToolkit.discInvolution_self a
    rw [hχ, indicator_of_mem ha]
    simp only [hℓ, h0, norm_zero]
    simpa using hθ1
  · have e : (fun z ↦ (χ z : ℂ)) =ᶠ[𝓝 z] fun z ↦ ((θ (ℓ z / L)) : ℂ) := by
      filter_upwards [heq z hz] with w hw
      rw [hw]
    have h4 : AnalysisToolkit.dbar (fun z ↦ (χ z : ℂ)) z =
        AnalysisToolkit.dbar (fun z ↦ ((θ (ℓ z / L)) : ℂ)) z := by
      simp only [AnalysisToolkit.dbar, e.fderiv_eq]
    rw [h4]
    exact dbar_cutoff_le ha hz (hθs.differentiable (by simp)) hL0 hM

/-- The sufficient condition for sampling: if for one large radius the points of a separated
set carry more than the mass of `μ` around every point, the set is sampling. -/
theorem exists_isSampW_of_discSum (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
    ∃ K : ℝ≥0,
    ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, ENNReal.ofReal (1 + ε) * discMass R μ z ≤ discSum R Λ z) → IsSampW φ Λ K := by
  obtain ⟨R₀, hR₀⟩ := small_at_zero c C hc hδ hε
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨η, hη, h0⟩ := hR₀ R hR
  refine ⟨(2 / η).toNNReal, fun φ μ h Λ hΛ hmass f hf ↦ ?_⟩
  have hφ := h.weight.continuousOn
  obtain ⟨hfd, hfn⟩ := (memP_top_iff hφ).1 hf
  have hK : (((2 / η).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 / η) := rfl
  rw [hK]
  rcases eq_or_ne (nrm φ Λ f) ∞ with ht | ht
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set N := (nrm φ 𝔻 f).toReal
  set a := (nrm φ Λ f).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  suffices hNa : N ≤ 2 / η * a by
    calc nrm φ 𝔻 f = ENNReal.ofReal N := (ENNReal.ofReal_toReal hfn.ne).symm
      _ ≤ ENNReal.ofReal (2 / η * a) := ENNReal.ofReal_le_ofReal hNa
      _ = ENNReal.ofReal (2 / η) * nrm φ Λ f := by
        rw [ENNReal.ofReal_mul (by positivity), ha, ENNReal.ofReal_toReal ht]
  by_contra hlt
  rw [not_le] at hlt
  have hN0 : 0 < N := lt_of_le_of_lt (by positivity) hlt
  -- a point where the norm is almost attained
  obtain ⟨z, hz, hzN⟩ : ∃ z ∈ 𝔻, N / 2 ≤ ‖wt φ f z‖ := by
    by_contra hcon
    push Not at hcon
    have h1 : nrm φ 𝔻 f ≤ ENNReal.ofReal (N / 2) := nrm_le_ofReal fun z hz ↦ (hcon z hz).le
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    linarith
  have hz1 := mem_ball_zero_iff.1 hz
  set ψ := discInvolution z with hψ
  set g : ℂ → ℂ := fun w ↦ (N⁻¹ : ℝ) * f (ψ w) with hg
  have hwt : ∀ w, ‖wt (φ ∘ ψ) g w‖ = N⁻¹ * ‖wt φ f (ψ w)‖ := fun w ↦ by
    rw [norm_wt, norm_wt, hg]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hN0.le),
      Function.comp_apply, mul_assoc]
  have h' := isDW_comp h hz
  have hgd : DifferentiableOn ℂ g 𝔻 := (hfd.comp
    (AnalysisToolkit.differentiableOn_discInvolution hz1) (discInvolution_maps hz)).const_mul _
  have h1 := h0 _ _ h' (ψ '' Λ) (hΛ.image hz) (by
    rw [discSum_image hΛ.1 hz, discMass_map R μ hz]
    exact hmass z hz) g hgd
    (fun w hw ↦ by
      rw [hwt, inv_mul_le_one₀ hN0]
      exact norm_wt_le_toReal hfn.ne (discInvolution_maps hz hw))
    (by
      rintro _ ⟨l, hl, rfl⟩
      rw [hwt, hψ, discInvolution_twice hz (hΛ.1 hl), inv_mul_le_iff₀ hN0]
      refine (norm_wt_le_toReal ht hl).trans ?_
      rw [← ha]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hη] at hlt
      nlinarith [mul_pos hN0 hη])
  rw [hwt, hψ, AnalysisToolkit.discInvolution_zero_right, inv_mul_lt_iff₀ hN0] at h1
  linarith

/-- The key lemma: for a sampling set, the Green potential of `μ` on a disc exceeds the one of
the points of the set by at most a constant. -/
theorem exists_greenPotential_sub_le (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) :
    ∃ m₀ : ℝ, ∀ φ μ, IsDW c C φ μ →
    ∀ Λ, LocFin Λ → IsSampW φ Λ K → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ ball (0 : ℂ) t \ Λ,
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t ζ w ∂μ - ∑' l : ↥(Λ ∩ ball (0 : ℂ) t),
      Gt t ζ l ≤ m₀ := by
  obtain ⟨C₁, hC₁, hdbar⟩ := FRS.dbar_sup_disc (a := 4 * c) (b := 4 * C) (by positivity)
  obtain ⟨C_X, hC_X, hcut⟩ := cutoffDisc
  set L : ℝ := 1 + 8 * (K + 1) * C₁ * C_X with hL
  have hKC : 0 ≤ 8 * ((K : ℝ) + 1) * C₁ * C_X := by positivity
  have hL1 : 1 ≤ L := by linarith
  refine ⟨C * (L + 3) + Real.log 2, fun φ μ h Λ hΛ hS t ht ζ hζ ↦ ?_⟩
  classical
  have htball : closedBall (0 : ℂ) t ⊆ 𝔻 := closedBall_subset_ball ht.2
  have ht𝔻 : ball (0 : ℂ) t ⊆ 𝔻 := ball_subset_closedBall.trans htball
  -- the radius
  set R : ℝ := 2 * Real.artanh t with hR
  have hR0 : 0 < R := mul_pos two_pos (Real.artanh_pos ht)
  have htR : tR R = t := by
    have e : R / 2 = Real.artanh t := by rw [hR]; ring
    rw [tR, e, Real.tanh_artanh ⟨by linarith [ht.1], ht.2⟩]
  -- the points in the disc
  have hfin : (Λ ∩ ball (0 : ℂ) t).Finite :=
    (hΛ.2 _ htball (isCompact_closedBall _ _)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  set Z := hfin.toFinset
  have hZco : (Z : Set ℂ) = Λ ∩ ball (0 : ℂ) t := hfin.coe_toFinset
  have hmemZ : ∀ l, l ∈ Z ↔ l ∈ Λ ∧ l ∈ ball (0 : ℂ) t := fun l ↦ by
    rw [← Finset.mem_coe, hZco, mem_inter_iff]
  have hZt : ∀ l ∈ Z, ‖l‖ < t := fun l hl ↦ mem_ball_zero_iff.1 ((hmemZ l).1 hl).2
  have hsum : ∀ z, ∑' l : ↥(Λ ∩ ball (0 : ℂ) t), Gt t z l = ∑ l ∈ Z, Gt t z l := fun z ↦ by
    rw [← hZco]
    exact Finset.tsum_subtype' Z fun l ↦ Gt t z l
  obtain ⟨f, hfd, hfZ, hfM⟩ := exists_green_function h.weight h.upper ht Z hZt
  set M : ℂ → ℝ := fun z ↦ (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t z w ∂μ -
    ∑ l ∈ Z, Gt t z l
  have hMle : ∀ z ∈ ball (0 : ℂ) t, M z ≤ C * (R - dd 0 z) := fun z hz ↦ by
    have h1 := green_sub_points_le h.upper hR0 Z (by rwa [htR]) (z := z) (by rwa [htR])
    rwa [htR] at h1
  -- the supremum of `‖f‖ e^{-φ}`
  set V : Set ℝ := (fun z ↦ ‖wt φ f z‖) '' ball (0 : ℂ) t
  have hζt : ζ ∈ ball (0 : ℂ) t := hζ.1
  have hζZ : ζ ∉ Z := fun h1 ↦ hζ.2 ((hmemZ ζ).1 h1).1
  have hVne : V.Nonempty := ⟨_, mem_image_of_mem _ hζt⟩
  have hVbd : BddAbove V := by
    refine ⟨Real.exp (C * R), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖wt φ f z‖ ≤ Real.exp (C * R)
    by_cases hzZ : z ∈ Z
    · rw [norm_wt, hfZ z hzZ, norm_zero, zero_mul]
      exact (Real.exp_pos _).le
    rw [hfM z hz hzZ]
    refine Real.exp_le_exp.2 ((hMle z hz).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg))
    have : 0 ≤ dd 0 z := by
      rw [dd_zero_left]
      exact mul_nonneg zero_le_two (Real.artanh_nonneg (norm_nonneg _))
    linarith
  set S : ℝ := sSup V
  have hSle : ∀ z ∈ ball (0 : ℂ) t, ‖wt φ f z‖ ≤ S := fun z hz ↦
    le_csSup hVbd (mem_image_of_mem _ hz)
  have hMζ : Real.exp (M ζ) ≤ S := hfM ζ hζt hζZ ▸ hSle ζ hζt
  have hS0 : 0 < S := (Real.exp_pos _).trans_le hMζ
  have hMS : M ζ ≤ Real.log S := (Real.le_log_iff_exp_le hS0).2 hMζ
  rw [hsum]
  change M ζ ≤ C * (L + 3) + Real.log 2
  refine hMS.trans (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀S⟩ := exists_lt_of_lt_csSup hVne (half_lt_self hS0)
  change S / 2 < ‖wt φ f z₀‖ at hz₀S
  have hz₀Z : z₀ ∉ Z := fun h1 ↦ by
    rw [norm_wt, hfZ z₀ h1, norm_zero, zero_mul] at hz₀S
    linarith
  have hz₀𝔻 := ht𝔻 hz₀
  have hfar : L + 3 < R - dd 0 z₀ := by
    have h1 : Real.log S - Real.log 2 < M z₀ := by
      rw [hfM z₀ hz₀ hz₀Z] at hz₀S
      have h2 := Real.log_lt_log (half_pos hS0) hz₀S
      rwa [Real.log_exp, Real.log_div hS0.ne' two_ne_zero] at h2
    have h3 := hMle z₀ hz₀
    exact lt_of_mul_lt_mul_left (a := (C : ℝ)) (by linarith) C.coe_nonneg
  -- the cut-off and the contradiction
  obtain ⟨χ, hχs, hχI, hχsupp, hχ1, hχd⟩ := hcut z₀ hz₀𝔻 L hL1
  have hsupp : tsupport χ ⊆ ball (0 : ℂ) t := by
    intro z hz
    obtain ⟨hz𝔻, hzd⟩ := hχsupp hz
    change dd z z₀ ≤ L + 2 at hzd
    have h0𝔻 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
    have h1 := dd_triangle h0𝔻 hz𝔻 hz₀𝔻
    rw [dd_symm z₀ z] at h1
    rw [← htR]
    exact (mem_ball_tR_iff hz𝔻).2 (by linarith)
  have hlow : ENNReal.ofReal (4 * c) • AnalysisToolkit.hyperbolicArea ≤ μ := by
    have := h.lower
    rwa [smul_areaDisc] at this
  have hup : μ ≤ ENNReal.ofReal (4 * C) • AnalysisToolkit.hyperbolicArea := by
    have := h.upper
    rwa [smul_areaDisc] at this
  refine false_of_peak h hΛ.1 hS hC_X.le (by linarith [hL]) (by linarith [hL1])
    (hdbar φ μ h.weight hlow hup) hfd (fun l hl hlt ↦ hfZ l ((hmemZ l).2 ⟨hl, hlt⟩)) hS0 hSle
    hz₀𝔻 hz₀S hχs hχI hsupp hχ1 hχd

/-- For a sampling set the mass of `μ` around any point, also close to the set, is at most the
sum over the set plus a constant. -/
theorem exists_discMass_le_discSum (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) :
    ∃ m₀ : ℝ, ∀ φ μ, IsDW c C φ μ →
    ∀ Λ, LocFin Λ → IsSampW φ Λ K → ∀ z ∈ 𝔻, ∀ R ≥ (1 : ℝ),
      discMass R μ z ≤ discSum R Λ z +
        ENNReal.ofReal (m₀ + 2 * (Λ ∩ {w | dd z w ≤ 1 / 2}).ncard) := by
  obtain ⟨m₀, hm₀⟩ := exists_greenPotential_sub_le c C hc K
  refine ⟨max m₀ 0, fun φ μ h Λ hΛ hS z hz R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have h' := isDW_comp h hz
  have hΛ' := hΛ.image hz
  have hS' := hS.image h.weight.continuousOn hz hΛ.1
  have h1 := discMass_le_of_green_bound h' hΛ' hR (le_max_right m₀ 0) fun ζ hζ ↦
    (hm₀ _ _ h' _ hΛ' hS' _ (tR_mem_Ioo hR0) ζ hζ).trans (le_max_left _ _)
  have hn : (discInvolution z '' Λ ∩ {w | dd 0 w ≤ 1 / 2}).ncard =
      (Λ ∩ {w | dd z w ≤ 1 / 2}).ncard := by
    have e : discInvolution z '' Λ ∩ {w | dd 0 w ≤ 1 / 2} =
        discInvolution z '' (Λ ∩ {w | dd z w ≤ 1 / 2}) := by
      ext w
      constructor
      · rintro ⟨⟨l, hl, rfl⟩, hd⟩
        change dd 0 (discInvolution z l) ≤ 1 / 2 at hd
        rw [dd_zero_map hz (hΛ.1 hl)] at hd
        exact ⟨l, ⟨hl, hd⟩, rfl⟩
      · rintro ⟨l, ⟨hl, hd⟩, rfl⟩
        refine ⟨⟨l, hl, rfl⟩, ?_⟩
        change dd 0 (discInvolution z l) ≤ 1 / 2
        rwa [dd_zero_map hz (hΛ.1 hl)]
    rw [e, ((discInvolution_injOn hz).mono (inter_subset_left.trans hΛ.1)).ncard_image]
  rwa [discMass_map R μ hz, discSum_image hΛ.1 hz, hn] at h1

/-- A point of the disc can be moved by at most `η` so that its hyperbolic distance to `z`
grows by exactly `η`, when this distance is larger than `1 / 2`; otherwise it is not moved. -/
private theorem exists_dd_push {z l : ℂ} (hz : z ∈ 𝔻) (hl𝔻 : l ∈ 𝔻) {η : ℝ} (hη0 : 0 ≤ η) :
    ∃ w ∈ 𝔻, dd w l ≤ η ∧ (1 / 2 < dd z l → dd z w = dd z l + η) ∧ (¬1 / 2 < dd z l → w = l) := by
  by_cases hd2 : 1 / 2 < dd z l
  swap
  · exact ⟨l, hl𝔻, by rw [dd_self]; exact hη0, fun h ↦ absurd h hd2, fun _ ↦ rfl⟩
  set ψ := discInvolution z with hψ
  set d := dd z l with hd
  have hψm := discInvolution_maps hz
  have hψl : ‖ψ l‖ = Real.tanh (d / 2) := by
    rw [hψ, norm_discInvolution_eq_tanh hl𝔻 hz, hd, dd_symm]
  have htpos : ∀ x : ℝ, 0 < x → 0 < Real.tanh x := fun x hx ↦ by
    have := (tR_mem_Ioo (R := 2 * x) (by linarith)).1
    rwa [tR, mul_div_cancel_left₀ x two_ne_zero] at this
  have ha : 0 < Real.tanh ((d + η) / 2) := htpos _ (by linarith)
  have hb : 0 < Real.tanh (d / 2) := htpos _ (by linarith)
  set u : ℂ := ψ l / (Real.tanh (d / 2) : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, hψl, div_self hb.ne']
  have hψlu : ψ l = (Real.tanh (d / 2) : ℂ) * u := by
    rw [hu, mul_div_cancel₀]
    exact_mod_cast hb.ne'
  set v : ℂ := (Real.tanh ((d + η) / 2) : ℂ) * u with hv
  have hvn : ‖v‖ = Real.tanh ((d + η) / 2) := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hu1, mul_one]
  have hv𝔻 : v ∈ 𝔻 := mem_ball_zero_iff.2 (hvn ▸ Real.tanh_lt_one _)
  have hle : Real.tanh (d / 2) ≤ Real.tanh ((d + η) / 2) :=
    Real.tanh_strictMono.monotone (by linarith)
  refine ⟨ψ v, hψm hv𝔻, ?_, fun _ ↦ ?_, fun h ↦ absurd hd2 h⟩
  · have h1 : dd (ψ v) l = dd (ψ l) v := by
      have h2 := dd_map hz (hψm hl𝔻) hv𝔻
      have h3 := discInvolution_twice hz hl𝔻
      rw [← hψ] at h2 h3
      rw [h3] at h2
      rw [dd_symm, h2]
    rw [h1, dd, hψlu, hv, AnalysisToolkit.hyperbolicDist_radial hb.le hle
      (Real.tanh_lt_one _) hu1,
      Real.artanh_tanh, Real.artanh_tanh]
    linarith
  · have h1 : dd z (ψ v) = dd 0 v := by
      rw [← dd_zero_map hz (hψm hv𝔻), discInvolution_twice hz hv𝔻]
    rw [h1, dd_zero_left, hvn, Real.artanh_tanh]
    ring

/-- The necessary condition for sampling: a sampling set contains a uniformly separated set
whose points carry at least the mass of `μ` around every point, with a gain and up to a
constant. -/
theorem exists_sep_discMass_le (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) (hK : 1 ≤ K) : ∃ δ > (0 : ℝ),
    ∃ η > (0 : ℝ), ∃ B : ℝ,
    ∀ φ μ, IsDW c C φ μ → ∀ E ⊆ 𝔻, IsSampW φ E K → ∃ Λ ⊆ E, Sep δ Λ ∧ ∀ z ∈ 𝔻, ∀ R ≥ (1 : ℝ),
      discMass R μ z ≤ ENNReal.ofReal (1 - η / 9) * discSum R Λ z + ENNReal.ofReal B := by
  obtain ⟨δ₁, hδ₁, hE₁⟩ := exists_sep_isSampW C hK
  have h2K : (1 : ℝ≥0) ≤ 2 * K := one_le_mul one_le_two hK
  obtain ⟨δ₂, hδ₂, hE₂⟩ := exists_sep_isSampW C h2K
  obtain ⟨m₀, hm₀⟩ := exists_discMass_le_discSum c C hc (2 * (2 * K))
  set η : ℝ := min 1 (min (δ₁ / 4) δ₂)
  have hη0 : 0 < η := lt_min one_pos (lt_min (by positivity) hδ₂)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη4 : η ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₁, hδ₁, η, hη0, max m₀ 0 + 2 * pack δ₁ 1, fun φ μ h E hE hS ↦ ?_⟩
  obtain ⟨Λ, hΛE, hΛsep, hΛS⟩ := (hE₁ c φ μ h E hE hS).1
  refine ⟨Λ, hΛE, hΛsep, fun z hz R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  -- the points moved away from `z`
  have hpush : ∀ l, ∃ w, l ∈ 𝔻 → w ∈ 𝔻 ∧ dd w l ≤ η ∧
      (1 / 2 < dd z l → dd z w = dd z l + η) ∧ (¬1 / 2 < dd z l → w = l) := fun l ↦ by
    by_cases hl : l ∈ 𝔻
    · obtain ⟨w, hw⟩ := exists_dd_push hz hl hη0.le
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨l, fun h ↦ absurd h hl⟩
  choose e he using hpush
  have hmove : ∀ l ∈ Λ, e l ∈ 𝔻 ∧ dd (e l) l ≤ η ∧
      (1 / 2 < dd z l → dd z (e l) = dd z l + η) := fun l hl ↦
    have h := he l (hΛsep.1 hl)
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hinj : InjOn e Λ := by
    intro a ha b hb hab
    by_contra hne
    have ha𝔻 := hΛsep.1 ha
    have hb𝔻 := hΛsep.1 hb
    have h1 := hΛsep.2 a ha b hb hne
    have h2 := dd_triangle ha𝔻 hb𝔻 (hmove a ha).1
    have h3 : dd a (e a) ≤ η := by
      rw [dd_symm]
      exact (hmove a ha).2.1
    have h4 : dd (e a) b ≤ η := by
      rw [hab]
      exact (hmove b hb).2.1
    linarith
  set Γ := e '' Λ with hΓ
  have hΓsep : Sep (δ₁ / 2) Γ := by
    refine ⟨image_subset_iff.2 fun l hl ↦ (hmove l hl).1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hne : a ≠ b := fun h' ↦ hab (h' ▸ rfl)
    have ha𝔻 := hΛsep.1 ha
    have hb𝔻 := hΛsep.1 hb
    have h1 := hΛsep.2 a ha b hb hne
    have h2 := dd_triangle ha𝔻 hb𝔻 (hmove a ha).1
    have h3 := dd_triangle (hmove a ha).1 hb𝔻 (hmove b hb).1
    have h4 : dd a (e a) ≤ η := by
      rw [dd_symm]
      exact (hmove a ha).2.1
    have h5 := (hmove b hb).2.1
    linarith
  have hΓS : IsSampW φ Γ (2 * (2 * K)) :=
    (hE₂ c φ μ h Λ hΛsep.1 hΛS).2 e fun l hl ↦
      ⟨(hmove l hl).1, (hmove l hl).2.1.trans hηδ⟩
  have h6 := hm₀ φ μ h Γ (hΓsep.locFin (half_pos hδ₁)) hΓS z hz R hR
  -- the number of points near `z`
  have hn : ((Γ ∩ {w | dd z w ≤ 1 / 2}).ncard : ℝ) ≤ pack δ₁ 1 := by
    obtain ⟨hfin, hcard⟩ := ncard_le_pack (R := 1) hδ₁ one_pos hΛsep hz
    refine le_trans ?_ hcard
    have hsub : Γ ∩ {w | dd z w ≤ 1 / 2} ⊆ Λ ∩ {w | dd z w < 1} := by
      rintro _ ⟨⟨l, hl, rfl⟩, hd⟩
      change dd z (e l) ≤ 1 / 2 at hd
      have hfix : ¬ 1 / 2 < dd z l := fun h1 ↦ by
        rw [(hmove l hl).2.2 h1] at hd
        linarith
      have e1 : e l = l := (he l (hΛsep.1 hl)).2.2.2 hfix
      rw [e1] at hd ⊢
      exact ⟨hl, show dd z l < 1 by linarith⟩
    exact_mod_cast ncard_le_ncard hsub hfin
  -- the sum
  have hsum : discSum R Γ z ≤ ENNReal.ofReal (1 - η / 9) * discSum R Λ z := by
    rw [discSum, hΓ, tsum_image (fun a ↦ ENNReal.ofReal (kap R z a)) hinj, discSum,
      ← ENNReal.tsum_mul_left]
    refine CompleteLattice.summable.tsum_le_tsum (fun l ↦ ?_) CompleteLattice.summable
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hd2 : 1 / 2 < dd z l
    · have h1 := (hmove l l.property).2.2 hd2
      rw [kap, kap, ite_eq_left hd2, ite_eq_left (show 1 / 2 < dd z (e l) by linarith), h1]
      exact gR_add_le hR0 hd2 hη0 hη1
    · have e1 : e l = l := (he l (hΛsep.1 l.property)).2.2.2 hd2
      rw [e1, kap, ite_eq_right hd2, mul_zero]
  refine h6.trans (add_le_add hsum (ENNReal.ofReal_le_ofReal ?_))
  exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left hn zero_le_two)

end FRS.Disc
