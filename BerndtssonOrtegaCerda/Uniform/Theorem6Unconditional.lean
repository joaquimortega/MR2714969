/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Theorem6
import OrtegaCerdaMultipliers.Theorem2

/-!
# M23 — Theorem 6 without Theorem G (via the RMI project)

See `blueprint/M23_Theorem6Unconditional.md`.  Auxiliary lemmas carry the prefix `t6u_`; the bridge
lemmas to RMI end in `_oc`.

M22 (`Theorem6Aux.lean`) used Theorem G (Duke 1992, Theorem 4, stated as `TheoremG`) only to
obtain, for the smooth weights `ψ₀ = ψ₀(S)` with `δ ≤ Δ̃ψ₀ ≤ M` uniformly in the finite set
`S ⊆ Γ`, a solution `W` of `∂̄W = g` on `𝔻` with `|W| e^{-ψ₀/2} ≤ C D` a.e., `C` independent of
`S`.  Here that solution comes from the companion project `OrtegaCerdaMultipliers`
(Ortega-Cerdà, *Rev. Mat. Iberoam.* 18 (2002)): `OC.dbar_sup_estimate_C2_uniform`, a corollary of
the uniform form `OC.theorem2_uniform` of its Theorem 2 (a solution operator built from
multipliers, with a constant depending only on the doubling constant and the mass radius of
`Δψ₀`).  Neither the canonical solution nor the harmonic replacement `P_a` is needed any more.

The definitions `𝔻`, `dbar`, `IsWeakDbarSol`, `lap` and `invLap` of the two projects are
textually identical, so the bridge lemmas below hold by `rfl`.  The rest of the argument (the
glued interpolant `f_S`, the Blaschke division, the normal-family limit, the smoothing of the
weight) is that of M22; since the canonical solution is no longer used, the weight need not be
measurable on `ℂ`, which removes the extension by `0` in `theorem6_of_theoremG`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## The bridge to `OrtegaCerdaMultipliers` -/

theorem disc_eq_oc : 𝔻 = OC.𝔻 := rfl

theorem dbar_eq_oc (f : ℂ → ℂ) : dbar f = OC.dbar f := rfl

theorem isWeakDbarSol_iff_oc {Ω : Set ℂ} {u g : ℂ → ℂ} :
    IsWeakDbarSol Ω u g ↔ OC.IsWeakDbarSol Ω u g := Iff.rfl

theorem lap_eq_oc (φ : ℂ → ℝ) : lap φ = OC.lap φ := rfl

theorem invLap_eq_oc (φ : ℂ → ℝ) : invLap φ = OC.invLap φ := rfl

/-- **The weighted sup estimate for `∂̄`** (RMI's `OC.dbar_sup_estimate_C2_uniform`, from
`OC.theorem2_uniform`), with BOC's definitions, for data smooth on `𝔻` vanishing off a compact
subset of `𝔻` and with `|g| e^{-ψ₀/2} ≤ A / (1 - |z|²)`.  The constant depends only on `δ, M`. -/
theorem t6u_dbar_sup_estimate {δ M : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ₀ : ℂ → ℝ, ContDiffOn ℝ 2 ψ₀ 𝔻 → (∀ z ∈ 𝔻, δ ≤ invLap ψ₀ z) →
      (∀ z ∈ 𝔻, invLap ψ₀ z ≤ M) → ∀ (g : ℂ → ℂ) (L : Set ℂ), ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 →
      IsCompact L → L ⊆ 𝔻 → (∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L) → ∀ A : ℝ, 0 ≤ A →
      (∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤ A / (1 - ‖z‖ ^ 2)) →
      ∃ W : ℂ → ℂ, IsWeakDbarSol 𝔻 W g ∧
        ∀ᵐ z ∂(volume.restrict 𝔻), ‖W z‖ * Real.exp (-ψ₀ z / 2) ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := OC.dbar_sup_estimate_C2_uniform (M := M) hδ
  refine ⟨C, hC0, fun ψ₀ hψ hlow hup g L hg hL hLD hgL A hA hgb ↦ ?_⟩
  -- extend `g` by `0` off `𝔻`: a smooth function with compact support in `𝔻`
  set F : ℂ → ℂ := 𝔻.indicator g with hF_def
  have hFeq : EqOn g F 𝔻 := fun z hz ↦ (indicator_of_mem hz g).symm
  have hsupp : Function.support F ⊆ L := by
    intro z hz
    rw [hF_def, support_indicator] at hz
    exact hgL z hz.1 hz.2
  have htL : tsupport F ⊆ L := closure_minimal hsupp hL.isClosed
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball (hg.congr fun z hz ↦ (hFeq hz).symm)
      (htL.trans hLD)
  have hFc : HasCompactSupport F := hL.of_isClosed_subset (isClosed_tsupport _) htL
  obtain ⟨W, hWF, hest⟩ := hC ψ₀ hψ hlow hup F hFs hFc (htL.trans hLD)
  have hW : IsWeakDbarSol 𝔻 W g :=
    (isWeakDbarSol_iff_oc.2 hWF).congr isOpen_ball fun z hz ↦ (hFeq hz).symm
  refine ⟨W, hW, hest A fun ζ hζ ↦ ?_⟩
  rw [← hFeq hζ]
  have hz2 := one_sub_normSq_pos hζ
  have hr := norm_lt_one_of_mem_disc hζ
  have hr2 : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  calc ‖g ζ‖ * (1 - ‖ζ‖) * Real.exp (-ψ₀ ζ / 2)
      = ‖g ζ‖ * Real.exp (-ψ₀ ζ / 2) * (1 - ‖ζ‖) := by ring
    _ ≤ A / (1 - ‖ζ‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
        mul_le_mul (hgb ζ hζ) hr2 (by linarith) (by positivity)
    _ = A := div_mul_cancel₀ _ hz2.ne'

/-! ## The finite step -/

/-- **Finite step** (M22's `t6_finite_step`, with the a.e. bound from RMI instead of Theorem G):
for every finite `S ⊆ Γ` there is a function holomorphic on `𝔻`, interpolating `c` on `S`, with
`|h| e^{-φ/2} ≤ C D` on `𝔻`, where `C` does not depend on `S` (nor on `c`).  Assumes the
pointwise thinness condition; no measurability of the weight is needed. -/
theorem t6u_finite_step {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThin φ Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ → ℂ) (D : ℝ), 0 ≤ D →
      (∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2) →
      ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ Γ → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
        (∀ w ∈ S, h w = c w) ∧ ∀ z ∈ 𝔻, ‖h z‖ * Real.exp (-φ z / 2) ≤ C * D := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  obtain ⟨t₁, t₂, t₃, t₄, δ, h₁, h₁₂, h₂₃, h₃₄, h₄, hδ, hker⟩ := disc_thin_kernel hΓ hM ht
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  have hΓD : Γ ⊆ 𝔻 := hΓ.1
  obtain ⟨ε₀, hε₀, hε₀1, hsep⟩ := t6_exists_eps hΓ
  -- local holomorphic data and cut-off
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    have h0 : 0 ≤ invLap φ z := mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz)
    rw [abs_of_nonneg h0]
    exact hM z hz
  obtain ⟨K, hK⟩ := disc_local_holo_approx hφ.contDiffOn hM' hε₀ hε₀1
  obtain ⟨G, hGd, hG0, hGb⟩ := t6_exists_local_G hΓD hK
  obtain ⟨χc, hχs, hχ1, hχ0, hχb, Cχ, hCχ⟩ := exists_cutoff hε₀
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  -- uniform constants: the sup estimate for `∂̄` (RMI) depends only on `δ` and `M`
  obtain ⟨C₂, hC₂⟩ := t6_exists_sum_wFn_ge hp h₄ hΓ (half_pos hε₀)
  obtain ⟨CA, hCA0, hCA⟩ := t6u_dbar_sup_estimate (M := M) hδ
  set p := discProfile t₁ t₂ t₃ t₄
  set Bc : ℝ := Cχ * Real.exp ((K + C₂) / 2)
  refine ⟨Real.exp (K / 2) + CA * Bc, by positivity, fun c D hD0 hD S hSΓ ↦ ?_⟩
  -- the finite set `S`
  have hSD : (↑S : Set ℂ) ⊆ 𝔻 := hSΓ.trans hΓD
  have hsepS := t6_sep_mono hSΓ hsep
  have hSsep : IsDiskSeparated (↑S : Set ℂ) := hΓ.mono hSΓ
  have hGdS : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    fun w hw ↦ hGd w (hSΓ hw)
  have hGbS : ∀ w ∈ (↑S : Set ℂ), ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ →
      |φ z - φ w - 2 * (G w z).re| ≤ K := fun w hw ↦ hGb w (hSΓ hw)
  have hDS : ∀ w ∈ (↑S : Set ℂ), ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2 := fun w hw ↦ hD w (hSΓ hw)
  -- the glued interpolant
  set f := t3aGlue (↑S) χc G c
  obtain ⟨hfs, hfc, hfd, hdf0⟩ := t6_glue_props c hSD hε₀ hsepS hχs hχ1 hχ0 hGdS
    (fun w hw ↦ hG0 w (hSΓ hw))
  have hf1 : ContDiffOn ℝ 1 f 𝔻 := hfs.of_le (by exact_mod_cast le_top)
  -- the weights: `ψ₀` smooth, `ψ = ψ₀ + log |B_S|²` with poles
  set ψ₀ := t6Psi0 φ p t₄ S
  set ψ := t3aWeight φ ↑S p t₄
  have hψeq : logPoleWeightDisc ψ₀ S = ψ := t6_logPoleWeightDisc_eq φ p t₄ S
  obtain ⟨-, -, hψφ, -, -⟩ := t3a_weight_spec hφ.contDiffOn hSsep hp h₄ hε₀ hε₀1 hsepS
  have hψ₀s : ContDiffOn ℝ 2 ψ₀ 𝔻 := t6_contDiffOn_psi0 hp hφ.contDiffOn hSD
  have hψ₀inv : ∀ z ∈ 𝔻, δ ≤ invLap ψ₀ z := fun z hz ↦
    t6_invLap_psi0_ge hφ.contDiffOn hΓ h₁ h₁₂ h₂₃ h₃₄ h₄ hker hSΓ hz
  have hψ₀M : ∀ z ∈ 𝔻, invLap ψ₀ z ≤ M := fun z hz ↦
    t6_invLap_psi0_le hp hφ.contDiffOn hSD hM hz
  -- the Blaschke product
  set Bl := t6Blaschke S
  have hBd : DifferentiableOn ℂ Bl 𝔻 := t6_differentiableOn_blaschke hSD
  have hBe : ∀ z ∈ 𝔻, z ∉ S → ‖Bl z‖ * Real.exp (ψ₀ z / 2) = Real.exp (ψ z / 2) :=
    fun z hz hzS ↦ by rw [← hψeq]; exact t6_norm_blaschke_mul_exp hSD ψ₀ hz hzS
  -- the data `g = ∂̄f / B_S`: smooth, compactly supported in `𝔻`
  set g : ℂ → ℂ := fun z ↦ dbar f z / Bl z
  obtain ⟨hgs, L, hL, hLD, hgL⟩ : ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 ∧ ∃ L : Set ℂ, IsCompact L ∧
      L ⊆ 𝔻 ∧ ∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L :=
    t6_g_props hSD hε₀ hε₀1 hsepS hχ1 hχ0 hGdS hfs hdf0
  have hdb : ∀ z ∈ 𝔻, ‖dbar f z‖ * Real.exp (-ψ z / 2) ≤ Bc * D / (1 - ‖z‖ ^ 2) :=
    fun z hz ↦ t6_dbar_glue_bound hΓD hsep hSΓ hε₀ hχs hχ1 hχ0 hCχ hGd hGb (hC₂ S hSΓ) hD0 hD hz
  have hgb : ∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤ Bc * D / (1 - ‖z‖ ^ 2) := fun z hz ↦
    t6_norm_g_bound (fun hzS ↦ t6_blaschke_eq_zero hzS) (hBe z hz) (hdb z hz)
      (div_nonneg (by positivity) (one_sub_normSq_pos hz).le)
  -- RMI: a solution `W` of `∂̄W = g` with `|W| e^{-ψ₀/2} ≤ CA · Bc D` a.e.
  obtain ⟨W, hW, hae⟩ := hCA ψ₀ hψ₀s hψ₀inv hψ₀M g L hgs hL hLD hgL (Bc * D) (by positivity) hgb
  -- `f − W B_S` is holomorphic
  obtain ⟨H, hHd, hHae⟩ := t6_exists_holo_diff hSD (fun z ↦ rfl) hW hBd hf1 hdf0
  -- interpolation: `H = c` on `S`
  have hHc : ∀ s ∈ S, H s = c s := fun s hs ↦ by
    rw [← hfc s hs]
    exact t6_interp_at_nodes hε₀ hε₀1 hSD (fun z ↦ rfl) hW hf1 hBd hfd
      (fun s hs ↦ t6_blaschke_eq_zero hs) hHd hHae s hs
  -- the bound
  have hb := t6_bound_of_ae (S := S) (A := CA * (Bc * D)) hφ.contDiffOn.continuousOn hHd
    hHae hae
    (fun z hz ↦ t6_glue_bound hSD hε₀ hsepS hχ0 hχb hGbS hD0 hDS hz (c := c)) hBe
    fun z hz hzS ↦ hψφ z ⟨hz, hzS⟩
  refine ⟨H, hHd, hHc, fun z hz ↦ (hb z hz).trans_eq ?_⟩
  ring

/-! ## The normal-family limit -/

/-- **Theorem 6 under the pointwise thinness hypothesis** (M22's
`t6_isDiskBFInterpolating_of_thin`, without Theorem G and without measurability of the weight):
the interpolants of the finite steps have a holomorphic cluster point along `Finset Γ` (Montel). -/
theorem t6u_isDiskBFInterpolating_of_thin {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThin φ Γ) : IsDiskBFInterpolating φ Γ := by
  obtain ⟨C, -, hC⟩ := t6u_finite_step hφ hΓ ht
  rintro c ⟨C₀, hC₀⟩
  set D := Real.sqrt (max C₀ 0) with hD_def
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD : ∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2 := fun w hw ↦ by
    rw [hD_def, Real.sq_sqrt (le_max_right _ _)]
    exact (hC₀ w hw).trans (le_max_left _ _)
  have hfam : ∀ T : Finset Γ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
      (∀ w ∈ T, h w = c w) ∧ ∀ z ∈ 𝔻, ‖h z‖ * Real.exp (-φ z / 2) ≤ C * D := by
    intro T
    have hsub : (↑(T.map (Function.Embedding.subtype (· ∈ Γ))) : Set ℂ) ⊆ Γ := by
      intro z hz
      rw [Finset.coe_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact w.2
    obtain ⟨h, h1, h2, h3⟩ := hC c D hD0 hD _ hsub
    exact ⟨h, h1, fun w hw ↦ h2 w (Finset.mem_map_of_mem _ hw), h3⟩
  choose F hFd hFc hFb using hfam
  set Mf : ℂ → ℝ := fun z ↦ C * D * Real.exp (φ z / 2) with hMf_def
  have hMc : ContinuousOn Mf 𝔻 :=
    continuousOn_const.mul (hφ.contDiffOn.continuousOn.div_const 2).rexp
  have hsplit : ∀ x : ℝ, ∀ z, x = x * Real.exp (-φ z / 2) * Real.exp (φ z / 2) := by
    intro x z
    rw [mul_assoc, ← Real.exp_add]
    have : -φ z / 2 + φ z / 2 = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hFM : ∀ T, ∀ z ∈ 𝔻, ‖F T z‖ ≤ Mf z := fun T z hz ↦ by
    rw [hsplit ‖F T z‖ z]
    exact mul_le_mul_of_nonneg_right (hFb T z hz) (Real.exp_pos _).le
  obtain ⟨H, hHd, hHM, hHclus⟩ :=
    exists_holomorphic_clusterPt (l := (atTop : Filter (Finset Γ))) isOpen_ball hFd hMc hFM
  refine ⟨H, ⟨hHd, (C * D) ^ 2, fun z hz ↦ ?_⟩, fun w hw ↦ ?_⟩
  · refine t6_sq_le_of_mul_exp_half_le (norm_nonneg _) ?_
    calc ‖H z‖ * Real.exp (-φ z / 2) ≤ Mf z * Real.exp (-φ z / 2) :=
          mul_le_mul_of_nonneg_right (hHM z hz) (Real.exp_pos _).le
      _ = C * D := by
          rw [hMf_def]
          dsimp only
          rw [mul_assoc, ← Real.exp_add]
          have : φ z / 2 + -φ z / 2 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  · by_contra hne
    have hpos : 0 < ‖c w - H w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hev : ∀ᶠ T in (atTop : Filter (Finset Γ)), F T w = c w :=
      (eventually_ge_atTop {⟨w, hw⟩}).mono fun T hT ↦
        hFc T ⟨w, hw⟩ (hT (Finset.mem_singleton_self _))
    obtain ⟨T, hT1, hT2⟩ := ((hHclus w (hΓ.1 hw) _ hpos).and_eventually hev).exists
    rw [hT2] at hT1
    exact lt_irrefl _ hT1

/-! ## Theorem 6 -/

/-- **Theorem 6** (unconditional): a separated sequence in the disc satisfying the hypothesis of
Theorem 4(a) is interpolating for `BF_φ(𝔻)` (corrected definition, NOTEBOOK N-20).  This is
`theorem6_of_theoremG` without the hypothesis `TheoremG`: the weighted sup estimate for `∂̄`
comes from RMI's `OC.theorem2_uniform`. -/
theorem theorem6 (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ := by
  -- smoothing (Theorem 4)
  obtain ⟨r, hr, hr1, δ, hδ, hthin⟩ := ht
  obtain ⟨φ', hφ', ⟨C, hC⟩, hclose⟩ := t4_smoothed_weight hφ hr hr1 hδ
  have hthin' : IsDiskThin φ' Γ := by
    refine ⟨r, hr, hr1, δ / 2, by positivity, fun z hz ↦ ?_⟩
    have h := hclose z hz
    change |invLap φ' z - invConvXi (invLap φ) r z| ≤ δ / 2 at h
    exact (hthin z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).1]))
  exact isDiskBFInterpolating_of_abs_sub_le hΓ.1 hC
    (t6u_isDiskBFInterpolating_of_thin hφ' hΓ hthin')

/-- Alias of `theorem6` (its name before 2026-11-01). -/
theorem theorem6_uncond (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ :=
  theorem6 φ hφ Γ hΓ ht

end BOC
