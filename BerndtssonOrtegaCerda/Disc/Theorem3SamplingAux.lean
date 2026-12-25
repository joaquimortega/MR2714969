/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Plane.SamplingAux
import BerndtssonOrtegaCerda.Plane.Sampling

/-!
# Auxiliary lemmas for M18(b) (Theorem 3(b))

* Local versions (on an open set `Ω`) of the Green identity (W13) and of (W14).
* The disc cut-offs `(1 - |z|²) χ((1 - |z|²)/s)` and Step A in the disc:
  `∫_𝔻 |h|² e^{-ψ} Δ̃ψ / (1 - |z|²) ≥ 0`.
* The sampling weight in the disc and its properties.
* The local estimate on pseudo-hyperbolic discs.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Local Green identity -/

theorem t3b_contDiffOn_dz {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f Ω) :
    ContDiffOn ℝ 1 (dz f) Ω := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ f z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ f z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

theorem t3b_tsupport_dbar_subset (f : ℂ → ℂ) : tsupport (dbar f) ⊆ tsupport f := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ (f := f))
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp_all [dbar]

theorem t3b_tsupport_cplx_subset (g : ℂ → ℝ) : tsupport (cplx g) ⊆ tsupport g := by
  refine closure_mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro h
  exact hz (by simp [cplx, h])

/-- Local Green identity (W13): `∫ g Δ U = ∫ Δg U` for `g ∈ C²_c(Ω)` and `U ∈ C²(Ω)`. -/
theorem t3b_integral_mul_lap {Ω : Set ℂ} (hΩ : IsOpen Ω) {g U : ℂ → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) (hU : ContDiffOn ℝ 2 U Ω) :
    ∫ z, g z * lap U z = ∫ z, lap g z * U z := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  push_cast
  have hgC : ContDiff ℝ 2 (cplx g) := contDiff_cplx hg
  have hUC : ContDiffOn ℝ 2 (cplx U) Ω := ofRealCLM.contDiff.comp_contDiffOn hU
  have hgcC : HasCompactSupport (cplx g) := hasCompactSupport_cplx hgc
  have hgsC : tsupport (cplx g) ⊆ Ω := (t3b_tsupport_cplx_subset g).trans hgs
  have e1 : ∀ z, (g z : ℂ) * (lap U z : ℂ) = dbar (dz (cplx U)) z * cplx g z := by
    intro z
    by_cases hz : z ∈ Ω
    · rw [dbar_dz_cplx (hU.contDiffAt (hΩ.mem_nhds hz))]
      simp only [cplx]
      ring
    · have : g z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hgs h))
      simp [cplx, this]
  have hg2 : ∀ z, (lap g z : ℂ) = dz (dbar (cplx g)) z := fun z ↦
    (dz_dbar_cplx hg.contDiffAt).symm
  have h1 := integral_mul_dbar hΩ (u := dz (cplx U)) (α := cplx g) (t3b_contDiffOn_dz hΩ hUC)
    (hgC.of_le (by norm_num)) hgcC hgsC
  have h2 := integral_mul_dz' hΩ (u := cplx U) (α := dbar (cplx g)) (hUC.of_le (by norm_num))
    (contDiff_dbar hgC) (hasCompactSupport_dbar hgcC) ((t3b_tsupport_dbar_subset _).trans hgsC)
  calc ∫ z, (g z : ℂ) * (lap U z : ℂ) = ∫ z, dbar (dz (cplx U)) z * cplx g z := by
        congr 1; ext z; exact e1 z
    _ = -∫ z, dz (cplx U) z * dbar (cplx g) z := by rw [h1, neg_neg]
    _ = ∫ z, cplx U z * dz (dbar (cplx g)) z := h2.symm
    _ = ∫ z, (lap g z : ℂ) * (U z : ℂ) := by
        congr 1; ext z; rw [hg2 z]; simp only [cplx]; ring

/-! ### Local (W14) -/

theorem t3b_dbar_normSq_mul_exp {h : ℂ → ℂ} {ψ : ℂ → ℝ} {w : ℂ} (hh : DifferentiableAt ℂ h w)
    (hψ : DifferentiableAt ℝ ψ w) :
    dbar (cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w))) w =
      h w * Complex.exp (-(cplx ψ w)) * conj (deriv h w - h w * dz (cplx ψ) w) := by
  have hhR : DifferentiableAt ℝ h w := hh.restrictScalars ℝ
  have hcψ : DifferentiableAt ℝ (cplx ψ) w := ofRealCLM.differentiableAt.comp w hψ
  have hncψ : DifferentiableAt ℝ (fun w ↦ -(cplx ψ w)) w := hcψ.neg
  have hEw : DifferentiableAt ℝ (fun w ↦ Complex.exp (-(cplx ψ w))) w := hncψ.cexp
  have e : cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) =
      fun w ↦ h w * (conj (h w) * Complex.exp (-(cplx ψ w))) := by
    ext w
    simp only [cplx]
    push_cast
    rw [← mul_assoc, mul_conj']
  have hcE : DifferentiableAt ℝ (fun w ↦ conj (h w) * Complex.exp (-(cplx ψ w))) w :=
    (differentiableAt_conj hhR).mul hEw
  rw [e, dbar_mul hhR hcE,
    dbar_mul (differentiableAt_conj hhR) hEw, dbar_conj hhR, dz_eq_deriv hh,
    dbar_eq_zero_of_differentiableAt hh, dbar_cexp hncψ, dbar_neg,
    dbar_cplx_eq_conj_dz]
  simp only [map_sub, map_mul]
  ring

/-- (W14) for `h` holomorphic near `z` only. -/
theorem t3b_lap_normSq_mul_exp {h : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ}
    (hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w) (hψ : ContDiffAt ℝ 2 ψ z) :
    lap (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z =
      ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z := by
  have hhz : DifferentiableAt ℂ h z := hh.self_of_nhds
  have han : AnalyticAt ℂ h z := Complex.analyticAt_iff_eventually_differentiableAt.2 hh
  have hh'z : DifferentiableAt ℂ (deriv h) z := han.deriv.differentiableAt
  have hhRz : DifferentiableAt ℝ h z := hhz.restrictScalars ℝ
  have hh'Rz : DifferentiableAt ℝ (deriv h) z := hh'z.restrictScalars ℝ
  have hhC : ContDiffAt ℝ 2 h z := han.contDiffAt.restrict_scalars ℝ
  have hU : ContDiffAt ℝ 2 (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z :=
    ((contDiff_norm_sq ℝ).contDiffAt.comp z hhC).mul
      (Real.contDiff_exp.contDiffAt.comp z hψ.neg)
  have hψev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ ψ w :=
    (hψ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hev : dbar (cplx (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w))) =ᶠ[𝓝 z]
      fun w ↦ h w * Complex.exp (-(cplx ψ w)) * conj (deriv h w - h w * dz (cplx ψ) w) :=
    (hψev.and hh).mono fun w hw ↦ t3b_dbar_normSq_mul_exp hw.2 hw.1
  have hcψC2 : ContDiffAt ℝ 2 (cplx ψ) z := contDiffAt_cplx hψ
  have hcψ : DifferentiableAt ℝ (cplx ψ) z := hcψC2.differentiableAt (by norm_num)
  have hncψ : DifferentiableAt ℝ (fun w ↦ -(cplx ψ w)) z := hcψ.neg
  have hEz : DifferentiableAt ℝ (fun w ↦ Complex.exp (-(cplx ψ w))) z := hncψ.cexp
  have hdzψ : DifferentiableAt ℝ (dz (cplx ψ)) z :=
    differentiableAt_dz (differentiableAt_fderiv_of_contDiffAt hcψC2)
  have hGz : DifferentiableAt ℝ (fun w ↦ deriv h w - h w * dz (cplx ψ) w) z :=
    hh'Rz.sub (hhRz.mul hdzψ)
  have hhdz : DifferentiableAt ℝ (fun w ↦ h w * dz (cplx ψ) w) z := hhRz.mul hdzψ
  have hhE : DifferentiableAt ℝ (fun w ↦ h w * Complex.exp (-(cplx ψ w))) z := hhRz.mul hEz
  have hdbarG : dbar (fun w ↦ deriv h w - h w * dz (cplx ψ) w) z = -(h z * (lap ψ z : ℂ)) := by
    rw [dbar_sub hh'Rz hhdz, dbar_mul hhRz hdzψ,
      dbar_eq_zero_of_differentiableAt hh'z, dbar_eq_zero_of_differentiableAt hhz,
      dbar_dz_cplx hψ]
    ring
  apply Complex.ofReal_injective
  rw [← dz_dbar_cplx hU, dz_congr hev, dz_mul hhE (differentiableAt_conj hGz),
    dz_mul hhRz hEz, dz_conj hGz, dz_eq_deriv hhz, dz_cexp' hncψ, dz_neg, hdbarG]
  push_cast
  rw [← mul_conj', ← mul_conj' (h z)]
  simp only [cplx, map_neg, map_mul, conj_ofReal]
  ring

/-- `Δ U ≥ -U Δψ` for `U = |h|² e^{-ψ}`, `h` holomorphic near `z`. -/
theorem t3b_lap_normSq_mul_exp_ge {h : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ}
    (hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w) (hψ : ContDiffAt ℝ 2 ψ z) :
    -(‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z) ≤ lap (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z := by
  rw [t3b_lap_normSq_mul_exp hh hψ]
  have : 0 ≤ ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z) := by positivity
  linarith

/-! ### The disc cut-offs -/

/-- `B(x) = x χ(x)` with `χ(x) = smoothTransition (2x - 1)`: `0` for `x ≤ 1/2`, `x` for `x ≥ 1`. -/
def t3bB (x : ℝ) : ℝ := x * Real.smoothTransition (2 * x - 1)

theorem contDiff_t3bB : ContDiff ℝ (⊤ : ℕ∞) t3bB :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem t3bB_of_one_le {x : ℝ} (hx : 1 ≤ x) : t3bB x = x := by
  rw [t3bB, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem t3bB_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : t3bB x = 0 := by
  rw [t3bB, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem t3bB_nonneg (x : ℝ) : 0 ≤ t3bB x := by
  rcases le_or_gt x (1 / 2) with hx | hx
  · rw [t3bB_of_le_half hx]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem t3bB_le {x : ℝ} (hx : 0 ≤ x) : t3bB x ≤ x :=
  mul_le_of_le_one_right hx (Real.smoothTransition.le_one _)

theorem deriv_t3bB_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv t3bB x = 1 ∧ deriv (deriv t3bB) x = 0 := by
  have hev : t3bB =ᶠ[𝓝 x] id := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact t3bB_of_one_le (le_of_lt hy)
  have hd : deriv t3bB =ᶠ[𝓝 x] fun _ ↦ 1 := by
    filter_upwards [hev.deriv] with y hy
    rw [hy, deriv_id]
  exact ⟨hd.self_of_nhds, by rw [hd.deriv_eq, deriv_const]⟩

theorem contDiff_deriv_t3bB : ContDiff ℝ (⊤ : ℕ∞) (deriv t3bB) :=
  (contDiff_infty_iff_deriv.1 contDiff_t3bB).2

theorem exists_deriv_t3bB_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) 1,
    |deriv t3bB x| ≤ K ∧ |deriv (deriv t3bB) x| ≤ K := by
  have h1 : Continuous (deriv t3bB) := contDiff_deriv_t3bB.continuous
  have h2 : Continuous (deriv (deriv t3bB)) := contDiff_deriv_t3bB.continuous_deriv (by simp)
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h1.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h2.continuousOn
  refine ⟨max (max C₁ C₂) 1, le_max_right _ _, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have := hC₁ x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := hC₂ x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The disc cut-off `α_s(z) = s B((1 - |z|²)/s) = (1 - |z|²) χ((1 - |z|²)/s)`. -/
def t3bCut (s : ℝ) (z : ℂ) : ℝ := s * t3bB ((1 - ‖z‖ ^ 2) / s)

theorem contDiff_t3bCut (s : ℝ) : ContDiff ℝ 2 (t3bCut s) := by
  have : ContDiff ℝ 2 (fun t : ℝ ↦ s * t3bB ((1 - t) / s)) :=
    contDiff_const.mul ((contDiff_t3bB.of_le (by simp)).comp
      ((contDiff_const.sub contDiff_id).div_const s))
  exact this.comp (contDiff_norm_sq ℝ)

theorem t3bCut_nonneg {s : ℝ} (hs : 0 < s) (z : ℂ) : 0 ≤ t3bCut s z :=
  mul_nonneg hs.le (t3bB_nonneg _)

theorem t3bCut_le {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ 𝔻) : t3bCut s z ≤ 1 - ‖z‖ ^ 2 := by
  have h0 : 0 ≤ (1 - ‖z‖ ^ 2) / s := div_nonneg (one_sub_normSq_pos hz).le hs.le
  calc t3bCut s z ≤ s * ((1 - ‖z‖ ^ 2) / s) := mul_le_mul_of_nonneg_left (t3bB_le h0) hs.le
    _ = 1 - ‖z‖ ^ 2 := mul_div_cancel₀ _ hs.ne'

theorem t3bCut_eq {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : s ≤ 1 - ‖z‖ ^ 2) :
    t3bCut s z = 1 - ‖z‖ ^ 2 := by
  rw [t3bCut, t3bB_of_one_le ((le_div_iff₀ hs).2 (by linarith)), mul_div_cancel₀ _ hs.ne']

theorem t3bCut_eq_zero {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : 1 - s / 4 ≤ ‖z‖) :
    t3bCut s z = 0 := by
  rw [t3bCut, t3bB_of_le_half, mul_zero]
  rw [div_le_iff₀ hs]
  have h0 : 0 ≤ 1 - s / 4 := by linarith
  have : (1 - s / 4) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ h0 hz 2
  nlinarith

theorem t3bCut_eventually_zero {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ}
    (hz : 1 - s / 4 < ‖z‖) : t3bCut s =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have : {w : ℂ | 1 - s / 4 < ‖w‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hz
  filter_upwards [this] with w hw
  exact t3bCut_eq_zero hs hs1 (le_of_lt hw)

theorem tsupport_t3bCut_subset {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    tsupport (t3bCut s) ⊆ closedBall 0 (1 - s / 4) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [Function.mem_support] at hz
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (t3bCut_eq_zero hs hs1 (le_of_lt (not_le.1 h)))

theorem t3b_closedBall_subset_disc {s : ℝ} (hs : 0 < s) : closedBall (0 : ℂ) (1 - s / 4) ⊆ 𝔻 :=
  closedBall_subset_ball (by linarith)

theorem hasCompactSupport_t3bCut {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    HasCompactSupport (t3bCut s) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1 - s / 4)) fun _ hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_t3bCut_subset hs hs1 h)

theorem lap_t3bCut_eq_zero {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : 1 - s / 4 < ‖z‖) :
    lap (t3bCut s) z = 0 := by
  rw [lap_congr (t3bCut_eventually_zero hs hs1 hz)]
  simp [lap]

theorem lap_t3bCut {s : ℝ} (hs : 0 < s) (z : ℂ) :
    lap (t3bCut s) z = -deriv t3bB ((1 - ‖z‖ ^ 2) / s) +
      ‖z‖ ^ 2 * (deriv (deriv t3bB) ((1 - ‖z‖ ^ 2) / s) / s) := by
  set F : ℝ → ℝ := fun t ↦ s * t3bB ((1 - t) / s)
  have hL : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t) / s) (-1 / s) t := fun t ↦
    ((hasDerivAt_id t).const_sub 1).div_const s
  have hFd : ∀ t, HasDerivAt F (-deriv t3bB ((1 - t) / s)) t := by
    intro t
    have h2 := ((contDiff_t3bB.differentiable (by simp)) ((1 - t) / s)).hasDerivAt.comp t (hL t)
    convert h2.const_mul s using 1
    · rfl
    · field_simp
  have hderivF : deriv F = fun t ↦ -deriv t3bB ((1 - t) / s) := funext fun t ↦ (hFd t).deriv
  have hFd2 : ∀ t, HasDerivAt (fun t ↦ -deriv t3bB ((1 - t) / s))
      (deriv (deriv t3bB) ((1 - t) / s) / s) t := by
    intro t
    have hd : Differentiable ℝ (deriv t3bB) := contDiff_deriv_t3bB.differentiable (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ deriv t3bB ((1 - t) / s))
        (deriv (deriv t3bB) ((1 - t) / s) * (-1 / s)) t :=
      HasDerivAt.comp (h := fun t : ℝ ↦ (1 - t) / s) t (hd ((1 - t) / s)).hasDerivAt (hL t)
    convert h2.neg using 1
    field_simp
  have hFC : ContDiffAt ℝ 2 F (‖z‖ ^ 2) :=
    (contDiff_const.mul ((contDiff_t3bB.of_le (by simp)).comp
      ((contDiff_const.sub contDiff_id).div_const s))).contDiffAt
  rw [show t3bCut s = fun w ↦ F (‖w‖ ^ 2) from rfl, lap_comp_normSq hFC, hderivF,
    (hFd2 _).deriv]

theorem exists_lap_t3bCut_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℝ, 0 < s → ∀ z ∈ 𝔻,
    |lap (t3bCut s) z| ≤ K / (1 - ‖z‖ ^ 2) ∧ (s < 1 - ‖z‖ ^ 2 → lap (t3bCut s) z ≤ 0) := by
  obtain ⟨K, hK1, hK⟩ := exists_deriv_t3bB_bound
  refine ⟨2 * K, by linarith, fun s hs z hz ↦ ?_⟩
  have ht := one_sub_normSq_pos hz
  have ht0 : 0 ≤ ‖z‖ ^ 2 := by positivity
  have ht1 : ‖z‖ ^ 2 < 1 := by linarith
  set x := (1 - ‖z‖ ^ 2) / s with hx
  have hx0 : 0 ≤ x := div_nonneg ht.le hs.le
  rw [lap_t3bCut hs]
  have hinv : 1 ≤ 1 / (1 - ‖z‖ ^ 2) := by
    rw [le_div_iff₀ ht]; linarith
  rcases lt_or_ge 1 x with hx1 | hx1
  · obtain ⟨e1, e2⟩ := deriv_t3bB_of_one_lt hx1
    rw [← hx, e1, e2]
    refine ⟨?_, fun _ ↦ by simp⟩
    simp only [zero_div, mul_zero, add_zero, abs_neg, abs_one]
    calc (1 : ℝ) ≤ 1 / (1 - ‖z‖ ^ 2) := hinv
      _ ≤ 2 * K / (1 - ‖z‖ ^ 2) := by gcongr; linarith
  · have hxs : 1 - ‖z‖ ^ 2 ≤ s := by rwa [hx, div_le_one hs] at hx1
    refine ⟨?_, fun h ↦ absurd h (not_lt.2 hxs)⟩
    obtain ⟨hb1, hb2⟩ := hK x ⟨hx0, hx1⟩
    rw [← hx]
    have hs' : 1 / s ≤ 1 / (1 - ‖z‖ ^ 2) := one_div_le_one_div_of_le ht hxs
    calc |-deriv t3bB x + ‖z‖ ^ 2 * (deriv (deriv t3bB) x / s)|
        ≤ |deriv t3bB x| + ‖z‖ ^ 2 * (|deriv (deriv t3bB) x| / s) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_of_nonneg ht0, abs_div, abs_of_pos hs]
      _ ≤ K + 1 * (K / s) := by gcongr
      _ = K * 1 + K * (1 / s) := by ring
      _ ≤ K * (1 / (1 - ‖z‖ ^ 2)) + K * (1 / (1 - ‖z‖ ^ 2)) := by gcongr
      _ = 2 * K / (1 - ‖z‖ ^ 2) := by ring

/-! ### Step A in the disc -/

theorem t3b_continuous_mul_of_tsupport {Ω : Set ℂ} (hΩ : IsOpen Ω) {f β : ℂ → ℝ}
    (hf : ContinuousOn f Ω) (hβ : Continuous β) (hs : tsupport β ⊆ Ω) :
    Continuous (fun x ↦ β x * f x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hβ.continuousAt.mul (hf.continuousAt (hΩ.mem_nhds hx))
  · have hx' : x ∉ tsupport β := fun h' ↦ hx (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    have : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 x] fun x ↦ β x * f x := by
      filter_upwards [hx'] with y hy
      simp [hy]
    exact continuousAt_const.congr this

theorem t3b_eventually_differentiableAt {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻) {z : ℂ}
    (hz : z ∈ 𝔻) : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
    hh.differentiableAt (isOpen_ball.mem_nhds hw)

theorem t3b_measurableSet_le_one_sub (s : ℝ) : MeasurableSet {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s} :=
  measurableSet_le (continuous_const.sub (continuous_norm.pow 2)).measurable measurable_const

theorem t3b_continuousOn_one_sub_normSq_inv {U : ℂ → ℝ} (hU : ContinuousOn U 𝔻) :
    ContinuousOn (fun z ↦ U z / (1 - ‖z‖ ^ 2)) 𝔻 :=
  hU.div (continuousOn_const.sub (continuous_norm.pow 2).continuousOn)
    fun _ hz ↦ (one_sub_normSq_pos hz).ne'

/-- The key inequality of Step A for a fixed cut-off. -/
theorem t3b_stepA_key {h : ℂ → ℂ} {ψ : ℂ → ℝ} (hh : DifferentiableOn ℂ h 𝔻)
    (hψ : ContDiffOn ℝ 2 ψ 𝔻) {K : ℝ}
    (hK : ∀ s : ℝ, 0 < s → ∀ z ∈ 𝔻,
      |lap (t3bCut s) z| ≤ K / (1 - ‖z‖ ^ 2) ∧ (s < 1 - ‖z‖ ^ 2 → lap (t3bCut s) z ≤ 0))
    (hFi : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) 𝔻)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    -∫ z in 𝔻, t3bCut s z * (‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z) ≤
      K * ∫ z in 𝔻, {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s}.indicator
        (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) z := by
  set U : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z)
  set F : ℂ → ℝ := fun z ↦ U z / (1 - ‖z‖ ^ 2) with hFdef
  set α := t3bCut s
  have hD : IsOpen 𝔻 := isOpen_ball
  have hDm : MeasurableSet 𝔻 := measurableSet_ball
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ by positivity
  have hhC : ContDiffOn ℝ 2 h 𝔻 := (hh.contDiffOn hD).restrict_scalars ℝ
  have hUC : ContDiffOn ℝ 2 U 𝔻 :=
    ((contDiff_norm_sq ℝ).comp_contDiffOn hhC).mul (Real.contDiff_exp.comp_contDiffOn hψ.neg)
  have hUc : ContinuousOn U 𝔻 := hUC.continuousOn
  have hlapψc : ContinuousOn (lap ψ) 𝔻 := continuousOn_lap hD hψ
  have hαC : ContDiff ℝ 2 α := contDiff_t3bCut s
  have hαc : HasCompactSupport α := hasCompactSupport_t3bCut hs hs1
  have hαs : tsupport α ⊆ 𝔻 := (tsupport_t3bCut_subset hs hs1).trans (t3b_closedBall_subset_disc hs)
  have hα0 : ∀ z ∉ 𝔻, α z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hαs h)
  -- Green
  have green : ∫ z, α z * lap U z = ∫ z, lap α z * U z := t3b_integral_mul_lap hD hαC hαc hαs hUC
  -- support of `lap α`
  have hlapα_supp : tsupport (lap α) ⊆ closedBall 0 (1 - s / 4) := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    rw [Function.mem_support] at hz
    rw [mem_closedBall, dist_zero_right]
    by_contra hc
    exact hz (lap_t3bCut_eq_zero hs hs1 (not_le.1 hc))
  have hlapαc : Continuous (lap α) :=
    continuousOn_univ.1 (continuousOn_lap isOpen_univ hαC.contDiffOn)
  have hlapα0 : ∀ z ∉ 𝔻, lap α z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (t3b_closedBall_subset_disc hs (hlapα_supp h))
  -- integrability
  have I1 : Integrable (fun z ↦ α z * lap U z) :=
    (t3b_continuous_mul_of_tsupport hD (continuousOn_lap hD hUC) hαC.continuous hαs
      ).integrable_of_hasCompactSupport hαc.mul_right
  have I2 : Integrable (fun z ↦ α z * (U z * lap ψ z)) :=
    (t3b_continuous_mul_of_tsupport hD (hUc.mul hlapψc) hαC.continuous hαs
      ).integrable_of_hasCompactSupport hαc.mul_right
  have hlapαcs : HasCompactSupport (lap α) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (1 - s / 4)) fun _ hz ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (hlapα_supp h)
  have I3 : Integrable (fun z ↦ lap α z * U z) :=
    (t3b_continuous_mul_of_tsupport hD hUc hlapαc
      (hlapα_supp.trans (t3b_closedBall_subset_disc hs))).integrable_of_hasCompactSupport
      hlapαcs.mul_right
  -- (W14)
  have step1 : ∫ z, α z * (-(U z * lap ψ z)) ≤ ∫ z, α z * lap U z := by
    have I2' : Integrable (fun z ↦ α z * (-(U z * lap ψ z))) :=
      I2.neg.congr (Eventually.of_forall fun z ↦ by simp)
    refine integral_mono I2' I1 fun z ↦ ?_
    by_cases hz : z ∈ 𝔻
    · exact mul_le_mul_of_nonneg_left
        (t3b_lap_normSq_mul_exp_ge (t3b_eventually_differentiableAt hh hz)
          (hψ.contDiffAt (hD.mem_nhds hz)))
        (t3bCut_nonneg hs z)
    · simp [hα0 z hz]
  -- the cut-off estimate
  have hFiK : IntegrableOn (fun z ↦ K * {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s}.indicator F z) 𝔻 :=
    (hFi.indicator (t3b_measurableSet_le_one_sub s)).const_mul K
  have step2 : ∫ z, lap α z * U z ≤
      ∫ z in 𝔻, K * {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s}.indicator F z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝔻)
      (fun z hz ↦ by simp [hlapα0 z hz])]
    refine setIntegral_mono_on I3.integrableOn hFiK hDm fun z hz ↦ ?_
    obtain ⟨hb1, hb2⟩ := hK s hs z hz
    by_cases hzs : 1 - ‖z‖ ^ 2 ≤ s
    · rw [indicator_of_mem (show z ∈ {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s} from hzs)]
      calc lap α z * U z ≤ K / (1 - ‖z‖ ^ 2) * U z :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb1) (hU0 z)
        _ = K * F z := by simp only [hFdef]; ring
    · rw [indicator_of_notMem (show z ∉ {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s} from hzs), mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hb2 (not_le.1 hzs)) (hU0 z)
  have e1 : ∫ z in 𝔻, α z * (U z * lap ψ z) = ∫ z, α z * (U z * lap ψ z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by simp [hα0 z hz])
  rw [e1, ← integral_const_mul, ← integral_neg]
  calc ∫ z, -(α z * (U z * lap ψ z)) = ∫ z, α z * -(U z * lap ψ z) := by
        congr 1; ext z; ring
    _ ≤ ∫ z, α z * lap U z := step1
    _ = ∫ z, lap α z * U z := green
    _ ≤ _ := step2

/-- **Step A in the disc**: for `h` holomorphic on `𝔻`, `ψ ∈ C²(𝔻)` with `Δ̃ψ` bounded and
`∫_𝔻 |h|² e^{-ψ}/(1 - |z|²) < ∞`, we have `∫_𝔻 |h|² e^{-ψ} Δ̃ψ/(1 - |z|²) ≥ 0`, i.e.
`∫_𝔻 (1 - |z|²) U Δψ ≥ 0`. -/
theorem t3b_stepA {h : ℂ → ℂ} {ψ : ℂ → ℝ} (hh : DifferentiableOn ℂ h 𝔻)
    (hψ : ContDiffOn ℝ 2 ψ 𝔻) {L : ℝ} (hL : ∀ z ∈ 𝔻, |invLap ψ z| ≤ L)
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) < ∞) :
    0 ≤ ∫ z in 𝔻, ‖h z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2) * invLap ψ z := by
  set U : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z)
  set F : ℂ → ℝ := fun z ↦ U z / (1 - ‖z‖ ^ 2) with hFdef
  have hD : IsOpen 𝔻 := isOpen_ball
  have hDm : MeasurableSet 𝔻 := measurableSet_ball
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ by positivity
  have hF0 : ∀ z ∈ 𝔻, 0 ≤ F z := fun z hz ↦ div_nonneg (hU0 z) (one_sub_normSq_pos hz).le
  have hhC : ContDiffOn ℝ 2 h 𝔻 := (hh.contDiffOn hD).restrict_scalars ℝ
  have hUC : ContDiffOn ℝ 2 U 𝔻 :=
    ((contDiff_norm_sq ℝ).comp_contDiffOn hhC).mul (Real.contDiff_exp.comp_contDiffOn hψ.neg)
  have hUc : ContinuousOn U 𝔻 := hUC.continuousOn
  have hlapψc : ContinuousOn (lap ψ) 𝔻 := continuousOn_lap hD hψ
  have hFc : ContinuousOn F 𝔻 := t3b_continuousOn_one_sub_normSq_inv hUc
  have hFi : IntegrableOn F 𝔻 := by
    refine ⟨hFc.aestronglyMeasurable hDm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' hDm).2 (Eventually.of_forall hF0))]
    exact hfin
  have hid : ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * (U z * lap ψ z) = F z * invLap ψ z := by
    intro z hz
    have := (one_sub_normSq_pos hz).ne'
    simp only [hFdef, invLap]
    field_simp
  obtain ⟨K, -, hK⟩ := exists_lap_t3bCut_bound
  set s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) with hsdef
  have hs0 : ∀ n, 0 < s n := fun n ↦ by positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n ↦ by
    rw [hsdef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hstend : Tendsto s atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
      this.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun n ↦ ?_
    simp only [hsdef]; push_cast; ring
  have hev : ∀ z ∈ 𝔻, ∀ᶠ n in atTop, s n < 1 - ‖z‖ ^ 2 := fun z hz ↦
    hstend.eventually (gt_mem_nhds (one_sub_normSq_pos hz))
  have key : ∀ n, -∫ z in 𝔻, t3bCut (s n) z * (U z * lap ψ z) ≤
      K * ∫ z in 𝔻, {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s n}.indicator F z := fun n ↦
    t3b_stepA_key hh hψ hK hFi (hs0 n) (hs1 n)
  have hlim1 : Tendsto (fun n ↦ ∫ z in 𝔻, t3bCut (s n) z * (U z * lap ψ z)) atTop
      (𝓝 (∫ z in 𝔻, (1 - ‖z‖ ^ 2) * (U z * lap ψ z))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ L * F z)
      (fun n ↦ ((contDiff_t3bCut (s n)).continuous.continuousOn.mul
        (hUc.mul hlapψc)).aestronglyMeasurable hDm) (hFi.const_mul L)
      (fun n ↦ ae_restrict_of_forall_mem hDm fun z hz ↦ ?_)
      (ae_restrict_of_forall_mem hDm fun z hz ↦ ?_)
    · have h1 := t3bCut_nonneg (hs0 n) z
      have h2 := t3bCut_le (hs0 n) hz
      have h3 : |(1 - ‖z‖ ^ 2) * (U z * lap ψ z)| ≤ L * F z := by
        rw [hid z hz, abs_mul, abs_of_nonneg (hF0 z hz), mul_comm]
        exact mul_le_mul_of_nonneg_right (hL z hz) (hF0 z hz)
      rw [abs_mul, abs_of_nonneg (one_sub_normSq_pos hz).le] at h3
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h3
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z hz] with n hn
      rw [t3bCut_eq (hs0 n) hn.le]
  have hlim2 : Tendsto (fun n ↦ ∫ z in 𝔻, {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s n}.indicator F z) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict 𝔻)
      (F := fun n z ↦ {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s n}.indicator F z) (f := fun _ ↦ (0 : ℝ)) F
      (fun n ↦ (hFi.indicator (t3b_measurableSet_le_one_sub (s n))).aestronglyMeasurable) hFi
      (fun n ↦ ae_restrict_of_forall_mem hDm fun z hz ↦ ?_)
      (ae_restrict_of_forall_mem hDm fun z hz ↦ ?_)
    · simpa using this
    · by_cases hzs : z ∈ {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s n}
      · rw [indicator_of_mem hzs, Real.norm_eq_abs, abs_of_nonneg (hF0 z hz)]
      · rw [indicator_of_notMem hzs, norm_zero]; exact hF0 z hz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z hz] with n hn
      rw [indicator_of_notMem (show z ∉ {z : ℂ | 1 - ‖z‖ ^ 2 ≤ s n} from not_le.2 hn)]
  have hlim : -∫ z in 𝔻, (1 - ‖z‖ ^ 2) * (U z * lap ψ z) ≤ K * 0 :=
    le_of_tendsto_of_tendsto' hlim1.neg (hlim2.const_mul K) key
  rw [setIntegral_congr_fun hDm hid] at hlim
  linarith

/-! ### Sums over disc-separated sets -/

theorem t3b_tsum_eq_sum {Γ : Set ℂ} {T : Finset ℂ} (hT : ↑T ⊆ Γ) {g : ℂ → ℝ}
    (hg : ∀ w ∈ Γ, w ∉ T → g w = 0) : ∑' w : Γ, g w = ∑ w ∈ T, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := T)]
  · exact Finset.sum_congr rfl fun w hw ↦ indicator_of_mem (hT hw) _
  · intro w hw
    by_cases hwΓ : w ∈ Γ
    · rw [indicator_of_mem hwΓ]; exact hg w hwΓ hw
    · exact indicator_of_notMem hwΓ _

theorem t3b_tsum_eq_sum_pseudoBall {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR : R < 1)
    {z : ℂ} (hz : z ∈ 𝔻) {g : ℂ → ℝ} (hg : ∀ w ∈ Γ, R ≤ pseudoHyp z w → g w = 0) :
    ∑' w : Γ, g w = ∑ w ∈ (hΓ.finite_pseudoBall hR z hz).toFinset, g w :=
  t3b_tsum_eq_sum
    (fun _ hw ↦ by rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw; exact hw.1)
    fun w hwΓ hwT ↦
    hg w hwΓ (not_lt.1 fun h ↦ hwT ((Set.Finite.mem_toFinset _).2 ⟨hwΓ, h⟩))

theorem t3b_summable {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR : R < 1) {z : ℂ}
    (hz : z ∈ 𝔻) {g : ℂ → ℝ} (hg : ∀ w ∈ Γ, R ≤ pseudoHyp z w → g w = 0) :
    Summable (fun w : Γ ↦ g w) := by
  apply summable_of_hasFiniteSupport
  refine ((hΓ.finite_pseudoBall hR z hz).preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  rw [Function.mem_support] at hw
  exact ⟨w.2, by_contra fun h ↦ hw (hg w w.2 (not_lt.1 h))⟩

theorem t3b_abs_tsum_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR : R < 1) {N : ℕ}
    (hN : ∀ z ∈ 𝔻, {w ∈ Γ | pseudoHyp z w < R}.ncard ≤ N) {z : ℂ} (hz : z ∈ 𝔻) {C : ℝ}
    (hC : 0 ≤ C) {g : ℂ → ℝ} (hg : ∀ w ∈ Γ, R ≤ pseudoHyp z w → g w = 0)
    (hgC : ∀ w ∈ Γ, |g w| ≤ C) : |∑' w : Γ, g w| ≤ N * C := by
  rw [t3b_tsum_eq_sum_pseudoBall hΓ hR hz hg]
  have hfin := hΓ.finite_pseudoBall hR z hz
  calc |∑ w ∈ hfin.toFinset, g w| ≤ ∑ w ∈ hfin.toFinset, |g w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ hfin.toFinset, C := Finset.sum_le_sum fun w hw ↦ by
        rw [Set.Finite.mem_toFinset] at hw; exact hgC w hw.1
    _ = hfin.toFinset.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * C := by
        gcongr
        rw [← Set.ncard_eq_toFinset_card _ hfin]
        exact_mod_cast hN z hz

/-- Near `z₀ ∈ 𝔻`, a sum over `Γ` of terms vanishing when `ρ(w, z) ≥ R` is a fixed finite sum. -/
theorem t3b_eventually_tsum_eq_sum {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR : R < 1)
    {F : ℂ → ℂ → ℝ} (hF : ∀ w ∈ Γ, ∀ z ∈ 𝔻, R ≤ pseudoHyp w z → F w z = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ 𝔻) :
    ∃ T : Finset ℂ, ↑T ⊆ Γ ∧ (∀ w ∈ Γ, w ∉ T → R ≤ pseudoHyp w z₀) ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ 𝔻 ∧ ∑' w : Γ, F w z = ∑ w ∈ T, F w z := by
  set R₀ := max R 0
  have hR₀ : R₀ < 1 := max_lt hR one_pos
  set η := (1 - R₀) / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hR' : R₀ + η < 1 := by rw [hηdef]; linarith
  have hfin := hΓ.finite_pseudoBall hR' z₀ hz₀
  have hfar : ∀ w ∈ Γ, w ∉ hfin.toFinset → R₀ + η ≤ pseudoHyp z₀ w := fun w hwΓ hwT ↦
    not_lt.1 fun h ↦ hwT ((Set.Finite.mem_toFinset _).2 ⟨hwΓ, h⟩)
  have hRR : R ≤ R₀ := le_max_left R 0
  refine ⟨hfin.toFinset, fun w hw ↦ ((Set.Finite.mem_toFinset _).1 hw).1,
    fun w hwΓ hwT ↦ ?_, ?_⟩
  · have := hfar w hwΓ hwT
    rw [pseudoHyp_comm]; linarith
  have hc : Tendsto (fun z ↦ pseudoHyp z₀ z) (𝓝 z₀) (𝓝 0) := by
    have h := (differentiableAt_mobius hz₀ hz₀).continuousAt.norm
    rw [ContinuousAt, mobius_self, norm_zero] at h
    exact h
  filter_upwards [hc.eventually (gt_mem_nhds hη), isOpen_ball.mem_nhds hz₀] with z hz hzD
  refine ⟨hzD, t3b_tsum_eq_sum
    (fun w hw ↦ by rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw; exact hw.1)
    fun w hwΓ hwT ↦ hF w hwΓ z hzD ?_⟩
  have h1 := hfar w hwΓ hwT
  have h2 := pseudoHyp_triangle hz₀ hzD (hΓ.1 hwΓ)
  rw [pseudoHyp_comm w z]
  linarith

theorem t3b_continuousOn_tsum {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR : R < 1)
    {f : ℂ → ℝ} (hf : Continuous f) (hfR : ∀ ζ, R ≤ ‖ζ‖ → f ζ = 0) :
    ContinuousOn (fun z ↦ ∑' w : Γ, f (mobius w z)) 𝔻 := by
  intro z₀ hz₀
  obtain ⟨T, hT, -, hev⟩ := t3b_eventually_tsum_eq_sum hΓ hR (F := fun w z ↦ f (mobius w z))
    (fun w _ z _ h ↦ hfR _ h) hz₀
  have : ContinuousAt (fun z ↦ ∑ w ∈ T, f (mobius w z)) z₀ :=
    tendsto_finsetSum T fun w hw ↦
      hf.continuousAt.comp (differentiableAt_mobius (hΓ.1 (hT hw)) hz₀).continuousAt
  exact (this.congr (hev.mono fun z hz ↦ hz.2.symm)).continuousWithinAt

/-! ### The sampling weight -/

/-- `Q(ζ) = S_p(|ζ|²) − S_ε(|ζ|²)`, with `S_ε = sFun (ε²/4) ε²`. -/
def t3bQ (p : ℝ → ℝ) (b ε : ℝ) (ζ : ℂ) : ℝ :=
  sFn p b (‖ζ‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖ζ‖ ^ 2)

/-- The sampling weight `ψ(z) = φ(z) + t ∑_w Q(φ_w(z))` (blueprint M17.3). -/
def t3bWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (p : ℝ → ℝ) (b t ε : ℝ) (z : ℂ) : ℝ :=
  φ z + t * ∑' w : Γ, t3bQ p b ε (mobius w z)

/-- The small bump `β_ε(ζ) = (1 - |ζ|²)² p_ε(|ζ|²)`, `p_ε = planeProfile (ε²/4) ε²`. -/
def t3bBeta (ε : ℝ) (ζ : ℂ) : ℝ :=
  (1 - ‖ζ‖ ^ 2) ^ 2 * planeProfile (ε ^ 2 / 4) (ε ^ 2) (‖ζ‖ ^ 2)

/-- `κ(ζ) = (1 - |ζ|²)² p(|ζ|²)`. -/
def t3bKappa (p : ℝ → ℝ) (ζ : ℂ) : ℝ := (1 - ‖ζ‖ ^ 2) ^ 2 * p (‖ζ‖ ^ 2)

section weight

variable {p : ℝ → ℝ} {b ε : ℝ}

theorem contDiff_t3bQ (hp : IsProfile p b) (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (t3bQ p b ε) :=
  (hp.contDiff_sFn.comp (contDiff_norm_sq ℝ)).sub
    ((contDiff_sFun (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)).comp (contDiff_norm_sq ℝ))

theorem t3bQ_eq_zero (hp : IsProfile p b) (hε : 0 < ε) (hεb : ε ^ 2 ≤ b) {ζ : ℂ}
    (hζ : b ≤ ‖ζ‖ ^ 2) : t3bQ p b ε ζ = 0 := by
  rw [t3bQ, hp.sFn_of_ge hζ,
    sFun_of_ge (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) (hεb.trans hζ), sub_self]

theorem t3b_le_normSq_of_sqrt_le {b : ℝ} (hb : 0 ≤ b) {ζ : ℂ} (hζ : Real.sqrt b ≤ ‖ζ‖) :
    b ≤ ‖ζ‖ ^ 2 :=
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb).symm
    _ ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hζ 2

theorem t3bQ_eq_zero_of_le_norm (hp : IsProfile p b) (hε : 0 < ε) (hεb : ε ^ 2 ≤ b) {ζ : ℂ}
    (hζ : Real.sqrt b ≤ ‖ζ‖) : t3bQ p b ε ζ = 0 :=
  t3bQ_eq_zero hp hε hεb (t3b_le_normSq_of_sqrt_le hp.pos.le hζ)

theorem t3b_gFn_le_gFn_planeProfile (hp : IsProfile p b) {t₁ : ℝ} (hp0 : ∀ t ≤ t₁, p t = 0)
    (hε : 0 < ε) (hεt : ε ^ 2 ≤ t₁) {τ : ℝ} (hτ : 0 ≤ τ) :
    gFn p τ ≤ gFn (planeProfile (ε ^ 2 / 4) (ε ^ 2)) τ := by
  have hpp := isProfile_planeProfile (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)
  rcases lt_or_ge τ (ε ^ 2) with h | h
  · have : gFn p τ = 0 := by
      unfold gFn
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      apply hp0
      calc τ * u ≤ τ * 1 := mul_le_mul_of_nonneg_left hu.2 hτ
        _ ≤ t₁ := by linarith
    rw [this]; exact hpp.gFn_nonneg hτ
  · rw [hpp.gFn_of_ge h]
    exact hp.gFn_le_inv (lt_of_lt_of_le (by positivity) h)

theorem t3bQ_nonpos (hp : IsProfile p b) {t₁ : ℝ} (hp0 : ∀ t ≤ t₁, p t = 0) (hε : 0 < ε)
    (hεt : ε ^ 2 ≤ t₁) (ζ : ℂ) : t3bQ p b ε ζ ≤ 0 := by
  have hpp := isProfile_planeProfile (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)
  exact sub_nonpos.2 (sFn_le_sFn_of_gFn_le hpp hp
    (fun τ hτ ↦ t3b_gFn_le_gFn_planeProfile hp hp0 hε hεt hτ) (by positivity))

theorem exists_abs_t3bQ_le (hp : IsProfile p b) (hε : 0 < ε) (hεb : ε ^ 2 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ, |t3bQ p b ε ζ| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hp.exists_abs_sFn_le b
  obtain ⟨C₂, hC₂⟩ := exists_abs_sFun_le (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) b
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 ⟨le_rfl, hp.pos.le⟩)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 ⟨le_rfl, hp.pos.le⟩)
  refine ⟨C₁ + C₂, by positivity, fun ζ ↦ ?_⟩
  rcases le_or_gt b (‖ζ‖ ^ 2) with hz | hz
  · rw [t3bQ_eq_zero hp hε hεb hz, abs_zero]; positivity
  · have hmem : ‖ζ‖ ^ 2 ∈ Set.Icc (0 : ℝ) b := ⟨by positivity, hz.le⟩
    exact (abs_sub _ _).trans (add_le_add (hC₁ _ hmem) (hC₂ _ hmem))

/-- The own term: `|Q(ζ) − log ε²| ≤ C` on `|ζ| < ε`, with `C` independent of `ε`. -/
theorem exists_abs_t3bQ_sub_log_le (hp : IsProfile p b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ^ 2 ≤ b → ∀ ζ : ℂ, ‖ζ‖ < ε →
      |t3bQ p b ε ζ - Real.log (ε ^ 2)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hp.exists_abs_sFn_le b
  obtain ⟨C₂, hC₂⟩ := exists_abs_sFun_le (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) 1
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 ⟨le_rfl, hp.pos.le⟩)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C₁ + C₂, by positivity, fun ε hε hεb ζ hz ↦ ?_⟩
  have hscale := sFun_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) hε (‖ζ‖ ^ 2)
  rw [show ε ^ 2 * (1 / 4) = ε ^ 2 / 4 by ring, mul_one] at hscale
  have hε2 : 0 < ε ^ 2 := by positivity
  have hz2 : ‖ζ‖ ^ 2 < ε ^ 2 := by gcongr
  have e : t3bQ p b ε ζ - Real.log (ε ^ 2) =
      sFn p b (‖ζ‖ ^ 2) - sFun (1 / 4) 1 (‖ζ‖ ^ 2 / ε ^ 2) := by
    rw [t3bQ, hscale]; ring
  rw [e]
  have hm1 : ‖ζ‖ ^ 2 ∈ Set.Icc (0 : ℝ) b := ⟨by positivity, by linarith⟩
  have hm2 : ‖ζ‖ ^ 2 / ε ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hε2).2 hz2.le⟩
  exact (abs_sub _ _).trans (add_le_add (hC₁ _ hm1) (hC₂ _ hm2))

/-- Far terms: `|Q(ζ)| ≤ C` for `|ζ| ≥ max(η, ε)`, with `C` independent of `ε`. -/
theorem exists_abs_t3bQ_far_le (hp : IsProfile p b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ ζ : ℂ, η ≤ ‖ζ‖ → ε ≤ ‖ζ‖ → |t3bQ p b ε ζ| ≤ C := by
  obtain ⟨C, hC⟩ := hp.exists_wFn_ge hη
  refine ⟨max C 0, le_max_right _ _, fun ε hε ζ hηζ hεζ ↦ ?_⟩
  have hz2 : ε ^ 2 ≤ ‖ζ‖ ^ 2 := by gcongr
  have e : t3bQ p b ε ζ = wFn p b ζ := by
    rw [t3bQ, sFun_of_ge (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε) hz2, wFn]; ring
  rw [e]
  have hz0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hηζ; linarith
  have h1 := hp.wFn_nonpos hz0
  have h2 := hC ζ hηζ
  rw [abs_of_nonpos h1]
  have := le_max_left C 0
  linarith

theorem invLap_t3bQ_comp_mobius (hp : IsProfile p b) (hε : 0 < ε) {w z : ℂ} (hw : w ∈ 𝔻)
    (hz : z ∈ 𝔻) :
    invLap (fun ζ ↦ t3bQ p b ε (mobius w ζ)) z =
      t3bBeta ε (mobius w z) - t3bKappa p (mobius w z) := by
  have hpp := isProfile_planeProfile (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)
  have hm : ContDiffAt ℝ 2 (mobius w) z := contDiffAt_mobius hw hz
  have h1 : ContDiffAt ℝ 2 (fun ζ ↦ sFn p b (‖mobius w ζ‖ ^ 2)) z :=
    (((hp.contDiff_sFn.comp (contDiff_norm_sq ℝ)).of_le (by simp)).contDiffAt (x := mobius w z)
      ).comp z hm
  have h2 : ContDiffAt ℝ 2
      (fun ζ ↦ sFn (planeProfile (ε ^ 2 / 4) (ε ^ 2)) (ε ^ 2) (‖mobius w ζ‖ ^ 2)) z :=
    (((hpp.contDiff_sFn.comp (contDiff_norm_sq ℝ)).of_le (by simp)).contDiffAt
      (x := mobius w z)).comp z hm
  have e : invLap (fun ζ ↦ t3bQ p b ε (mobius w ζ)) z =
      invLap (fun ζ ↦ sFn p b (‖mobius w ζ‖ ^ 2)) z -
        invLap (fun ζ ↦ sFn (planeProfile (ε ^ 2 / 4) (ε ^ 2)) (ε ^ 2) (‖mobius w ζ‖ ^ 2)) z := by
    unfold invLap
    rw [← mul_sub, ← lap_sub h1 h2]
    rfl
  rw [e, invLap_sFn_comp_mobius hp hw hz, invLap_sFn_comp_mobius hpp hw hz, t3bBeta, t3bKappa]
  ring

theorem t3bBeta_eq_zero (hε : 0 < ε) {ζ : ℂ} (hζ : ε ≤ ‖ζ‖) : t3bBeta ε ζ = 0 := by
  have hpp := isProfile_planeProfile (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)
  rw [t3bBeta, hpp.vanish _ (pow_le_pow_left₀ hε.le hζ 2), mul_zero]

theorem t3bKappa_eq_zero (hp : IsProfile p b) {ζ : ℂ} (hζ : Real.sqrt b ≤ ‖ζ‖) :
    t3bKappa p ζ = 0 := by
  rw [t3bKappa, hp.vanish _ (t3b_le_normSq_of_sqrt_le hp.pos.le hζ), mul_zero]

theorem t3bBeta_nonneg (hε : 0 < ε) (ζ : ℂ) : 0 ≤ t3bBeta ε ζ :=
  mul_nonneg (sq_nonneg _)
    ((isProfile_planeProfile (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)).nonneg _)

theorem t3bKappa_nonneg (hp : IsProfile p b) (ζ : ℂ) : 0 ≤ t3bKappa p ζ :=
  mul_nonneg (sq_nonneg _) (hp.nonneg _)

theorem t3bBeta_le (hε : 0 < ε) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : t3bBeta ε ζ ≤ 4 / ε ^ 2 := by
  have ha := eps_sq_div_four_pos hε
  have hab := eps_sq_div_four_lt hε
  have hpp := isProfile_planeProfile ha hab
  have h1 : planeProfile (ε ^ 2 / 4) (ε ^ 2) (‖ζ‖ ^ 2) ≤ 4 / ε ^ 2 := by
    have hk := kernel_le ha hab ζ
    rw [kernel] at hk
    have hpi := Real.pi_pos
    have : planeProfile (ε ^ 2 / 4) (ε ^ 2) (‖ζ‖ ^ 2) ≤ Real.pi * (Real.pi * (ε ^ 2 / 4))⁻¹ := by
      rwa [div_le_iff₀ hpi, mul_comm] at hk
    calc _ ≤ Real.pi * (Real.pi * (ε ^ 2 / 4))⁻¹ := this
      _ = 4 / ε ^ 2 := by field_simp
  have h2 : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ 1 := by
    have : 0 ≤ ‖ζ‖ ^ 2 := by positivity
    have : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    nlinarith
  calc t3bBeta ε ζ ≤ 1 * (4 / ε ^ 2) :=
        mul_le_mul h2 h1 (hpp.nonneg _) zero_le_one
    _ = 4 / ε ^ 2 := one_mul _

theorem exists_t3bKappa_le (hp : IsProfile p b) : ∃ P : ℝ, 0 ≤ P ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    t3bKappa p ζ ≤ P := by
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨P, hP0, fun ζ hζ ↦ ?_⟩
  have h0 : 0 ≤ ‖ζ‖ ^ 2 := by positivity
  have h1 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
  have h2 : (1 - ‖ζ‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
  have h3 : p (‖ζ‖ ^ 2) ≤ P := by
    have := hP _ ⟨h0, h1⟩
    rw [Real.norm_of_nonneg (hp.nonneg _)] at this
    exact this
  calc t3bKappa p ζ ≤ 1 * P := mul_le_mul h2 h3 (hp.nonneg _) zero_le_one
    _ = P := one_mul _

theorem continuous_t3bBeta (hε : 0 < ε) : Continuous (t3bBeta ε) :=
  ((continuous_const.sub (continuous_norm.pow 2)).pow 2).mul
    ((isProfile_planeProfile (eps_sq_div_four_pos hε)
      (eps_sq_div_four_lt hε)).continuous.comp (continuous_norm.pow 2))

theorem t3b_sqrt_lt_one {b : ℝ} (hb : b < 1) : Real.sqrt b < 1 :=
  (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hb)

theorem t3bBeta_mobius_eq_zero (hε : 0 < ε) {z w : ℂ} (h : ε ≤ pseudoHyp z w) :
    t3bBeta ε (mobius w z) = 0 := by
  rw [pseudoHyp_comm] at h
  exact t3bBeta_eq_zero hε h

theorem t3bKappa_mobius_eq_zero (hp : IsProfile p b) {z w : ℂ}
    (h : Real.sqrt b ≤ pseudoHyp z w) : t3bKappa p (mobius w z) = 0 := by
  rw [pseudoHyp_comm] at h
  exact t3bKappa_eq_zero hp h

theorem t3b_summable_beta {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (hε : 0 < ε) (hε1 : ε < 1)
    {z : ℂ} (hz : z ∈ 𝔻) : Summable (fun w : Γ ↦ t3bBeta ε (mobius w z)) :=
  t3b_summable hΓ hε1 hz (g := fun w ↦ t3bBeta ε (mobius w z)) fun _ _ h ↦
    t3bBeta_mobius_eq_zero hε h

theorem t3b_summable_kappa {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (hp : IsProfile p b)
    (hsb : Real.sqrt b < 1) {z : ℂ} (hz : z ∈ 𝔻) :
    Summable (fun w : Γ ↦ t3bKappa p (mobius w z)) :=
  t3b_summable hΓ hsb hz (g := fun w ↦ t3bKappa p (mobius w z)) fun _ _ h ↦
    t3bKappa_mobius_eq_zero hp h

theorem t3b_tsum_beta_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (hε : 0 < ε) (hε1 : ε < 1)
    {N : ℕ} (hN : ∀ z ∈ 𝔻, {w ∈ Γ | pseudoHyp z w < ε}.ncard ≤ N) {z : ℂ} (hz : z ∈ 𝔻) :
    ∑' w : Γ, t3bBeta ε (mobius w z) ≤ N * (4 / ε ^ 2) :=
  (le_abs_self _).trans (t3b_abs_tsum_le hΓ hε1 hN hz (C := 4 / ε ^ 2) (by positivity)
    (g := fun w ↦ t3bBeta ε (mobius w z)) (fun _ _ h ↦ t3bBeta_mobius_eq_zero hε h) fun w hw ↦ by
      rw [abs_of_nonneg (t3bBeta_nonneg hε _)]
      exact t3bBeta_le hε (norm_lt_one_of_mem_disc (mobius_mem_disc (hΓ.1 hw) hz)).le)

theorem t3b_tsum_kappa_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (hp : IsProfile p b)
    (hsb : Real.sqrt b < 1) {N : ℕ}
    (hN : ∀ z ∈ 𝔻, {w ∈ Γ | pseudoHyp z w < Real.sqrt b}.ncard ≤ N) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → t3bKappa p ζ ≤ P) {z : ℂ} (hz : z ∈ 𝔻) :
    ∑' w : Γ, t3bKappa p (mobius w z) ≤ N * P :=
  (le_abs_self _).trans (t3b_abs_tsum_le hΓ hsb hN hz hP0
    (g := fun w ↦ t3bKappa p (mobius w z)) (fun _ _ h ↦ t3bKappa_mobius_eq_zero hp h) fun w hw ↦ by
      rw [abs_of_nonneg (t3bKappa_nonneg hp _)]
      exact hP _ (norm_lt_one_of_mem_disc (mobius_mem_disc (hΓ.1 hw) hz)).le)

theorem t3b_contDiffOn_tsum_Q {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (hp : IsProfile p b)
    (hb1 : b < 1) (hε : 0 < ε) (hεb : ε ^ 2 ≤ b) :
    ContDiffOn ℝ 2 (fun z ↦ ∑' w : Γ, t3bQ p b ε (mobius w z)) 𝔻 := by
  intro z₀ hz₀
  obtain ⟨T, hT, -, hev⟩ := t3b_eventually_tsum_eq_sum hΓ (t3b_sqrt_lt_one hb1)
    (F := fun w z ↦ t3bQ p b ε (mobius w z))
    (fun _ _ _ _ h ↦ t3bQ_eq_zero_of_le_norm hp hε hεb h) hz₀
  have : ContDiffAt ℝ 2 (fun z ↦ ∑ w ∈ T, t3bQ p b ε (mobius w z)) z₀ :=
    ContDiffAt.sum fun w hw ↦ (((contDiff_t3bQ hp hε).of_le (by simp)).contDiffAt).comp z₀
      (contDiffAt_mobius (hΓ.1 (hT hw)) hz₀)
  exact (this.congr_of_eventuallyEq (hev.mono fun z hz ↦ hz.2)).contDiffWithinAt

theorem t3b_invLap_tsum_Q {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (hp : IsProfile p b)
    (hb1 : b < 1) (hε : 0 < ε) (hεb : ε ^ 2 ≤ b) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (fun z ↦ ∑' w : Γ, t3bQ p b ε (mobius w z)) z =
      ∑' w : Γ, (t3bBeta ε (mobius w z) - t3bKappa p (mobius w z)) := by
  obtain ⟨T, hT, hfar, hev⟩ := t3b_eventually_tsum_eq_sum hΓ (t3b_sqrt_lt_one hb1)
    (F := fun w z ↦ t3bQ p b ε (mobius w z))
    (fun _ _ _ _ h ↦ t3bQ_eq_zero_of_le_norm hp hε hεb h) hz
  have hC : ∀ w ∈ T, ContDiffAt ℝ 2 (fun z ↦ t3bQ p b ε (mobius w z)) z := fun w hw ↦
    (((contDiff_t3bQ hp hε).of_le (by simp)).contDiffAt).comp z
      (contDiffAt_mobius (hΓ.1 (hT hw)) hz)
  have e1 : invLap (fun z ↦ ∑' w : Γ, t3bQ p b ε (mobius w z)) z =
      ∑ w ∈ T, invLap (fun z ↦ t3bQ p b ε (mobius w z)) z := by
    unfold invLap
    rw [lap_congr (hev.mono fun z hz ↦ hz.2),
      lap_sum_finset (F := fun w z ↦ t3bQ p b ε (mobius w z)) T hC, Finset.mul_sum]
  rw [e1, t3b_tsum_eq_sum (g := fun w ↦ t3bBeta ε (mobius w z) - t3bKappa p (mobius w z)) hT
    fun w hwΓ hwT ↦ ?_]
  · exact Finset.sum_congr rfl fun w hw ↦ invLap_t3bQ_comp_mobius hp hε (hΓ.1 (hT hw)) hz
  · have h := hfar w hwΓ hwT
    have hεb' : ε ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hεb
    rw [t3bBeta_eq_zero hε (hεb'.trans h), t3bKappa_eq_zero hp h, sub_zero]

/-- Properties of the sampling weight (blueprint M17.3 and M18(b).1). -/
theorem t3b_weight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hΓ : IsDiskSeparated Γ) (hp : IsProfile p b) (hb1 : b < 1) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (ht₁b : t₁ ≤ b) (hp0 : ∀ t ≤ t₁, p t = 0) :
    ∃ ε₁ > 0, ∃ C₁ : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
      ContDiffOn ℝ 2 (t3bWeight φ Γ p b t ε) 𝔻 ∧
      (∀ z, t3bWeight φ Γ p b t ε z ≤ φ z) ∧
      (∃ Cε : ℝ, ∀ z ∈ 𝔻, φ z - Cε ≤ t3bWeight φ Γ p b t ε z) ∧
      (∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε →
        |t3bWeight φ Γ p b t ε z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) ∧
      (∀ z ∈ 𝔻, invLap (t3bWeight φ Γ p b t ε) z =
        invLap φ z + t * ∑' w : Γ, (t3bBeta ε (mobius w z) - t3bKappa p (mobius w z))) := by
  obtain ⟨hΓ𝔻, εs, hεs0, hsep⟩ := id hΓ
  have hsb := t3b_sqrt_lt_one hb1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hsb
  obtain ⟨Cown, -, hown⟩ := exists_abs_t3bQ_sub_log_le hp
  obtain ⟨Cfar, hCfar0, hfar⟩ := exists_abs_t3bQ_far_le hp (half_pos hεs0)
  refine ⟨min (Real.sqrt t₁) (εs / 2), lt_min (Real.sqrt_pos.2 ht₁) (half_pos hεs0),
    Cown + N * Cfar, fun t ht ε hε ↦ ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hε0, hε1⟩ := hε
  have hεt : ε ^ 2 ≤ t₁ := (Real.le_sqrt hε0.le ht₁.le).1 (hε1.trans (min_le_left _ _))
  have hεb : ε ^ 2 ≤ b := hεt.trans ht₁b
  have hεs : ε ≤ εs / 2 := hε1.trans (min_le_right _ _)
  have hεsb : ε ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hεb
  set S : ℂ → ℝ := fun z ↦ ∑' w : Γ, t3bQ p b ε (mobius w z)
  have hψ : t3bWeight φ Γ p b t ε = fun z ↦ φ z + t * S z := rfl
  have hSC : ContDiffOn ℝ 2 S 𝔻 := t3b_contDiffOn_tsum_Q hΓ hp hb1 hε0 hεb
  have hvan : ∀ z ∈ 𝔻, ∀ w ∈ Γ, Real.sqrt b ≤ pseudoHyp z w →
      t3bQ p b ε (mobius w z) = 0 := fun z _ w _ h ↦ by
    rw [pseudoHyp_comm] at h
    exact t3bQ_eq_zero_of_le_norm hp hε0 hεb h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hψ]; exact hφ.add (contDiffOn_const.mul hSC)
  · intro z
    rw [hψ]
    have : S z ≤ 0 := tsum_nonpos fun w ↦ t3bQ_nonpos hp hp0 hε0 hεt _
    have : t * S z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le this
    linarith
  · obtain ⟨CQ, hCQ0, hCQ⟩ := exists_abs_t3bQ_le hp hε0 hεb
    refine ⟨N * CQ, fun z hz ↦ ?_⟩
    have hb := t3b_abs_tsum_le hΓ hsb hN hz hCQ0 (g := fun w ↦ t3bQ p b ε (mobius w z))
      (hvan z hz) (fun w _ ↦ hCQ _)
    have h1 : -(N * CQ) ≤ S z := (abs_le.1 hb).1
    have hNC : 0 ≤ (N : ℝ) * CQ := by positivity
    rw [hψ]
    nlinarith
  · intro w₀ hw₀ z hz hzw₀
    have hS_eq := t3b_tsum_eq_sum_pseudoBall hΓ hsb hz
      (g := fun w ↦ t3bQ p b ε (mobius w z)) (hvan z hz)
    set T := (hΓ.finite_pseudoBall hsb z hz).toFinset with hT
    have hw₀T : w₀ ∈ T := by
      rw [hT, Set.Finite.mem_toFinset]
      refine ⟨hw₀, ?_⟩
      rw [pseudoHyp_comm]; linarith
    have hSz : S z = t3bQ p b ε (mobius w₀ z) + ∑ w ∈ T.erase w₀, t3bQ p b ε (mobius w z) := by
      rw [Finset.add_sum_erase T (fun w ↦ t3bQ p b ε (mobius w z)) hw₀T]
      exact hS_eq
    have h1 : |t3bQ p b ε (mobius w₀ z) - Real.log (ε ^ 2)| ≤ Cown := hown ε hε0 hεb _ hzw₀
    have h2 : |∑ w ∈ T.erase w₀, t3bQ p b ε (mobius w z)| ≤ N * Cfar := by
      calc |∑ w ∈ T.erase w₀, t3bQ p b ε (mobius w z)|
          ≤ ∑ w ∈ T.erase w₀, |t3bQ p b ε (mobius w z)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ T.erase w₀, Cfar := Finset.sum_le_sum fun w hw ↦ by
            rw [Finset.mem_erase, hT, Set.Finite.mem_toFinset] at hw
            have hd := hsep w hw.2.1 w₀ hw₀ hw.1
            have htri := pseudoHyp_triangle (hΓ𝔻 hw.2.1) hz (hΓ𝔻 hw₀)
            have hzw0' : pseudoHyp z w₀ < ε := by rw [pseudoHyp_comm]; exact hzw₀
            have hwz : εs / 2 ≤ ‖mobius w z‖ := by
              change εs / 2 ≤ pseudoHyp w z
              linarith
            exact hfar ε hε0 _ hwz (hεs.trans hwz)
        _ = (T.erase w₀).card * Cfar := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * Cfar := by
            gcongr ?_ * _
            calc ((T.erase w₀).card : ℝ) ≤ T.card := by
                  exact_mod_cast Finset.card_erase_le
              _ = {w ∈ Γ | pseudoHyp z w < Real.sqrt b}.ncard := by
                  rw [hT, Set.ncard_eq_toFinset_card _ (hΓ.finite_pseudoBall hsb z hz)]
              _ ≤ N := by exact_mod_cast hN z hz
    have hb : |S z - Real.log (ε ^ 2)| ≤ Cown + N * Cfar := by
      rw [hSz]
      calc |t3bQ p b ε (mobius w₀ z) + ∑ w ∈ T.erase w₀, t3bQ p b ε (mobius w z) -
            Real.log (ε ^ 2)| =
          |(t3bQ p b ε (mobius w₀ z) - Real.log (ε ^ 2)) +
            ∑ w ∈ T.erase w₀, t3bQ p b ε (mobius w z)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [hψ]
    change |φ z + t * S z - φ z - t * Real.log (ε ^ 2)| ≤ Cown + N * Cfar
    rw [show φ z + t * S z - φ z - t * Real.log (ε ^ 2) = t * (S z - Real.log (ε ^ 2)) by ring,
      abs_mul, abs_of_pos ht0]
    calc t * |S z - Real.log (ε ^ 2)| ≤ 1 * |S z - Real.log (ε ^ 2)| := by gcongr
      _ ≤ Cown + N * Cfar := by rw [one_mul]; exact hb
  · intro z hz
    have hzn := isOpen_ball.mem_nhds hz
    have := t3b_invLap_tsum_Q hΓ hp hb1 hε0 hεb hz
    rw [hψ, ← this]
    unfold invLap
    rw [lap_add (φ := φ) (ψ := fun z ↦ t * S z) (hφ.contDiffAt hzn)
      ((contDiffOn_const.mul hSC).contDiffAt hzn), lap_const_mul t (hSC.contDiffAt hzn)]
    ring

end weight

/-! ### Step B in the disc -/

/-- Pointwise comparison of the Bergman integrands of two weights with `φ - C ≤ ψ`. -/
theorem t3b_pt_le {φ ψ : ℂ → ℝ} (h : ℂ → ℂ) {C : ℝ} {z : ℂ} (hz : z ∈ 𝔻)
    (hC : φ z - C ≤ ψ z) :
    ‖h z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2) ≤
      Real.exp C * (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (one_sub_normSq_pos hz)]
  calc ‖h z‖ ^ 2 * Real.exp (-ψ z) ≤ ‖h z‖ ^ 2 * Real.exp (C + -φ z) := by
        gcongr; linarith
    _ = Real.exp C * (‖h z‖ ^ 2 * Real.exp (-φ z)) := by rw [Real.exp_add]; ring

/-- A nonnegative integrable function times a continuous function bounded on the disc is
integrable on the disc. -/
theorem t3b_integrableOn_mul {F G : ℂ → ℝ} {K : ℝ} (hFi : IntegrableOn F 𝔻)
    (hFc : ContinuousOn F 𝔻) (hGc : ContinuousOn G 𝔻) (hF0 : ∀ z ∈ 𝔻, 0 ≤ F z)
    (hG : ∀ z ∈ 𝔻, |G z| ≤ K) : IntegrableOn (fun z ↦ F z * G z) 𝔻 := by
  have hDm : MeasurableSet (𝔻 : Set ℂ) := measurableSet_ball
  refine Integrable.mono' (hFi.const_mul K) ((hFc.mul hGc).aestronglyMeasurable hDm)
    (ae_restrict_of_forall_mem hDm fun z hz ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hF0 z hz), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG z hz) (hF0 z hz)

/-- The integral of `F · ∑_w β(φ_w z)` over the disc is bounded by the local integrals of `Fφ`
over the pseudo-hyperbolic discs `Δ_ρ(w, ε)`, if `F ≤ E Fφ` there. -/
theorem t3b_lintegral_mul_beta_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {F Fφ : ℂ → ℝ} {E : ℝ} (hE : 0 ≤ E) (hF0 : ∀ z ∈ 𝔻, 0 ≤ F z)
    (hFc : ContinuousOn F 𝔻)
    (hloc : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε → F z ≤ E * Fφ z) :
    ∫⁻ z in 𝔻, ENNReal.ofReal (F z * ∑' w : Γ, t3bBeta ε (mobius w z)) ≤
      ENNReal.ofReal (4 / ε ^ 2 * E) *
        ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε}, ENNReal.ofReal (Fφ z) := by
  have hDm : MeasurableSet (𝔻 : Set ℂ) := measurableSet_ball
  have hc0 : 0 ≤ 4 / ε ^ 2 * E := by positivity
  have : Countable Γ := hΓ.countable.to_subtype
  have hpt : ∀ z ∈ 𝔻, ENNReal.ofReal (F z * ∑' w : Γ, t3bBeta ε (mobius w z)) =
      ∑' w : Γ, ENNReal.ofReal (F z * t3bBeta ε (mobius w z)) := by
    intro z hz
    have hsum : Summable (fun w : Γ ↦ F z * t3bBeta ε (mobius w z)) :=
      t3b_summable hΓ hε1 hz (g := fun w ↦ F z * t3bBeta ε (mobius w z))
        fun w _ h ↦ by rw [t3bBeta_mobius_eq_zero hε h, mul_zero]
    rw [← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun w ↦ mul_nonneg (hF0 z hz) (t3bBeta_nonneg hε _)) hsum
  rw [setLIntegral_congr_fun hDm hpt]
  have hcw : ∀ w : Γ, ContinuousOn (fun z ↦ F z * t3bBeta ε (mobius w z)) 𝔻 := fun w ↦
    hFc.mul ((continuous_t3bBeta hε).comp_continuousOn
      (differentiableOn_mobius (hΓ.1 w.2)).continuousOn)
  rw [lintegral_tsum (f := fun (w : Γ) z ↦ ENNReal.ofReal (F z * t3bBeta ε (mobius w z)))
    fun w ↦ ((hcw w).aemeasurable hDm).ennreal_ofReal]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ ?_
  set Δ := {z ∈ 𝔻 | pseudoHyp (w : ℂ) z < ε}
  calc ∫⁻ z in 𝔻, ENNReal.ofReal (F z * t3bBeta ε (mobius w z))
      ≤ ∫⁻ z in 𝔻, Δ.indicator (fun z ↦ ENNReal.ofReal (4 / ε ^ 2 * E) *
          ENNReal.ofReal (Fφ z)) z := by
        refine setLIntegral_mono' hDm fun z hz ↦ ?_
        by_cases hzΔ : z ∈ Δ
        · rw [indicator_of_mem hzΔ, ← ENNReal.ofReal_mul hc0]
          apply ENNReal.ofReal_le_ofReal
          have h1 := hloc w w.2 z hz hzΔ.2
          have h2 := t3bBeta_le hε (norm_lt_one_of_mem_disc (mobius_mem_disc (hΓ.1 w.2) hz)).le
          calc F z * t3bBeta ε (mobius w z) ≤ F z * (4 / ε ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (hF0 z hz)
            _ ≤ E * Fφ z * (4 / ε ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 4 / ε ^ 2 * E * Fφ z := by ring
        · rw [indicator_of_notMem hzΔ]
          have : ε ≤ pseudoHyp z w := by
            rw [pseudoHyp_comm]
            exact not_lt.1 fun h ↦ hzΔ ⟨hz, h⟩
          rw [t3bBeta_mobius_eq_zero hε this, mul_zero, ENNReal.ofReal_zero]
    _ ≤ ∫⁻ z, Δ.indicator (fun z ↦ ENNReal.ofReal (4 / ε ^ 2 * E) *
          ENNReal.ofReal (Fφ z)) z := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in Δ, ENNReal.ofReal (4 / ε ^ 2 * E) * ENNReal.ofReal (Fφ z) :=
        lintegral_indicator (measurableSet_pseudoBall _ _) _
    _ = ENNReal.ofReal (4 / ε ^ 2 * E) * ∫⁻ z in Δ, ENNReal.ofReal (Fφ z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Step B (the paper's inequality after "Taking into account (7)", p. 123):
`(δ/2) ‖h‖² ≤ t (4/ε²) e^{C₁ - t log ε²} ∑_w ∫_{Δ_ρ(w,ε)} |h|² e^{-φ}/(1 - |z|²)`. -/
theorem t3b_stepB {φ ψ : ℂ → ℝ} {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {h : ℂ → ℂ}
    (hh : MemBergman φ h) (hψ : ContDiffOn ℝ 2 ψ 𝔻) {L : ℝ}
    (hL : ∀ z ∈ 𝔻, |invLap ψ z| ≤ L) (hψφ : ∀ z ∈ 𝔻, ψ z ≤ φ z) {Cε : ℝ}
    (hCε : ∀ z ∈ 𝔻, φ z - Cε ≤ ψ z) {t ε δ C₁ : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hlap : ∀ z ∈ 𝔻, invLap ψ z ≤ t * ∑' w : Γ, t3bBeta ε (mobius w z) - δ / 2)
    (hloc : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε →
      |ψ z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) :
    ENNReal.ofReal (δ / 2) * bergmanNormSq φ h ≤
      ENNReal.ofReal (t * (4 / ε ^ 2 * Real.exp (C₁ - t * Real.log (ε ^ 2)))) *
        ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
  set U : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z) with hUdef
  set F : ℂ → ℝ := fun z ↦ U z / (1 - ‖z‖ ^ 2) with hFdef
  set Fφ : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2) with hFφdef
  set B : ℂ → ℝ := fun z ↦ ∑' w : Γ, t3bBeta ε (mobius w z)
  set c : ℝ := 4 / ε ^ 2 * Real.exp (C₁ - t * Real.log (ε ^ 2))
  have hDm : MeasurableSet 𝔻 := measurableSet_ball
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ by positivity
  have hF0 : ∀ z ∈ 𝔻, 0 ≤ F z := fun z hz ↦ div_nonneg (hU0 z) (one_sub_normSq_pos hz).le
  have hhc : ContinuousOn h 𝔻 := hh.1.continuousOn
  have hUc : ContinuousOn U 𝔻 :=
    ((continuous_norm.comp_continuousOn hhc).pow 2).mul
      (Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg)
  have hFc : ContinuousOn F 𝔻 := t3b_continuousOn_one_sub_normSq_inv hUc
  have hBc : ContinuousOn B 𝔻 :=
    t3b_continuousOn_tsum hΓ hε1 (continuous_t3bBeta hε) fun ζ hζ ↦ t3bBeta_eq_zero hε hζ
  have hB0 : ∀ z, 0 ≤ B z := fun z ↦ tsum_nonneg fun w ↦ t3bBeta_nonneg hε _
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hε1
  have hBle : ∀ z ∈ 𝔻, B z ≤ N * (4 / ε ^ 2) := fun z hz ↦ t3b_tsum_beta_le hΓ hε hε1 hN hz
  have hUle : ∀ z ∈ 𝔻, F z ≤ Real.exp Cε * Fφ z := fun z hz ↦
    t3b_pt_le (φ := φ) (ψ := ψ) h hz (hCε z hz)
  have hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (F z) < ∞ := by
    calc ∫⁻ z in 𝔻, ENNReal.ofReal (F z)
        ≤ ∫⁻ z in 𝔻, ENNReal.ofReal (Real.exp Cε) * ENNReal.ofReal (Fφ z) := by
          refine setLIntegral_mono' hDm fun z hz ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hUle z hz)
      _ = ENNReal.ofReal (Real.exp Cε) * bergmanNormSq φ h :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2
  have hFi : IntegrableOn F 𝔻 := by
    refine ⟨hFc.aestronglyMeasurable hDm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem hDm hF0)]
    exact hfin
  have hA : 0 ≤ ∫ z in 𝔻, F z * invLap ψ z := t3b_stepA hh.1 hψ hL hfin
  have hinvc : ContinuousOn (invLap ψ) 𝔻 := by
    change ContinuousOn (fun z ↦ (1 - ‖z‖ ^ 2) ^ 2 * lap ψ z) 𝔻
    exact ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).pow 2).mul
      (continuousOn_lap isOpen_ball hψ)
  have hVi : IntegrableOn (fun z ↦ F z * invLap ψ z) 𝔻 :=
    t3b_integrableOn_mul hFi hFc hinvc hF0 hL
  have hFBi : IntegrableOn (fun z ↦ F z * B z) 𝔻 :=
    t3b_integrableOn_mul hFi hFc hBc hF0 (K := N * (4 / ε ^ 2)) fun z hz ↦ by
      rw [abs_of_nonneg (hB0 z)]
      exact hBle z hz
  have hB1 : δ / 2 * ∫ z in 𝔻, F z ≤ t * ∫ z in 𝔻, F z * B z := by
    have h1 : ∫ z in 𝔻, F z * invLap ψ z ≤ ∫ z in 𝔻, (t * (F z * B z) - δ / 2 * F z) := by
      refine setIntegral_mono_on hVi ((hFBi.const_mul _).sub (hFi.const_mul _)) hDm
        fun z hz ↦ ?_
      calc F z * invLap ψ z ≤ F z * (t * B z - δ / 2) :=
            mul_le_mul_of_nonneg_left (hlap z hz) (hF0 z hz)
        _ = _ := by ring
    rw [integral_sub (hFBi.const_mul _) (hFi.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    linarith
  have hφU : bergmanNormSq φ h ≤ ∫⁻ z in 𝔻, ENNReal.ofReal (F z) := by
    refine setLIntegral_mono' hDm fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    change Fφ z ≤ F z
    have := hψφ z hz
    simp only [hFdef, hFφdef, hUdef]
    gcongr
    · exact (one_sub_normSq_pos hz).le
  have hUint : ∫⁻ z in 𝔻, ENNReal.ofReal (F z) = ENNReal.ofReal (∫ z in 𝔻, F z) :=
    (ofReal_integral_eq_lintegral_ofReal hFi (ae_restrict_of_forall_mem hDm hF0)).symm
  have hUBint : ∫⁻ z in 𝔻, ENNReal.ofReal (F z * B z) =
      ENNReal.ofReal (∫ z in 𝔻, F z * B z) :=
    (ofReal_integral_eq_lintegral_ofReal hFBi
      (ae_restrict_of_forall_mem hDm fun z hz ↦ mul_nonneg (hF0 z hz) (hB0 z))).symm
  have hloc' : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε →
      F z ≤ Real.exp (C₁ - t * Real.log (ε ^ 2)) * Fφ z := by
    intro w hw z hz hwz
    have := (abs_le.1 (hloc w hw z hz hwz)).1
    exact t3b_pt_le (φ := φ) (ψ := ψ) h hz (by linarith)
  have hB2 : ∫⁻ z in 𝔻, ENNReal.ofReal (F z * B z) ≤ ENNReal.ofReal c *
      ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε}, ENNReal.ofReal (Fφ z) :=
    t3b_lintegral_mul_beta_le hΓ hε hε1 (Real.exp_pos _).le hF0 hFc hloc'
  calc ENNReal.ofReal (δ / 2) * bergmanNormSq φ h
      ≤ ENNReal.ofReal (δ / 2) * ENNReal.ofReal (∫ z in 𝔻, F z) := by
        gcongr; rw [← hUint]; exact hφU
    _ = ENNReal.ofReal (δ / 2 * ∫ z in 𝔻, F z) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (t * ∫ z in 𝔻, F z * B z) := ENNReal.ofReal_le_ofReal hB1
    _ = ENNReal.ofReal t * ∫⁻ z in 𝔻, ENNReal.ofReal (F z * B z) := by
        rw [hUBint, ENNReal.ofReal_mul ht]
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal c * ∑' w : Γ,
          ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε}, ENNReal.ofReal (Fφ z)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul ht]

/-! ### The local estimate (Step C) -/

/-- Comparison of `1 - |z|²` and `1 - |w|²` on `Δ_ρ(w, 1/2)`. -/
theorem t3b_one_sub_normSq_half {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻)
    (hρ : pseudoHyp w z < 1 / 2) :
    (1 - ‖w‖ ^ 2) / 3 ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 3 * (1 - ‖w‖ ^ 2) := by
  have := one_sub_normSq_comparable hw hz (s := 1 / 2) (by norm_num) hρ
  have e1 : (1 - 1 / 2) / (1 + 1 / 2) * (1 - ‖w‖ ^ 2) = (1 - ‖w‖ ^ 2) / 3 := by ring
  have e2 : (1 + 1 / 2) / (1 - 1 / 2) * (1 - ‖w‖ ^ 2) = 3 * (1 - ‖w‖ ^ 2) := by ring
  rw [e1, e2] at this
  exact this

/-- The `L²`-mass of `g = h e^{-G}` on a small disc is controlled by the weighted mass of `h`. -/
theorem t3b_gint_le {φ : ℂ → ℝ} {h g : ℂ → ℂ} {w : ℂ} {R r A J : ℝ} (hA0 : 0 < A) (hr0 : 0 < r)
    (hballR : ball w R ⊆ {z ∈ 𝔻 | pseudoHyp w z < 1 / 2})
    (hb : ∀ z ∈ {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
      ‖g z‖ ^ 2 ≤ A * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)))
    (hcomp : ∀ z ∈ {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}, 1 - ‖z‖ ^ 2 ≤ 3 * r)
    (hJ : ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
      ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) = ENNReal.ofReal J) :
    ∫⁻ z in ball w R, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (3 * A * Real.exp (φ w) * r * J) := by
  calc ∫⁻ z in ball w R, ENNReal.ofReal (‖g z‖ ^ 2)
      ≤ ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}, ENNReal.ofReal (‖g z‖ ^ 2) :=
        lintegral_mono_set hballR
    _ ≤ ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}, ENNReal.ofReal (3 * A * Real.exp (φ w) * r) *
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
        refine setLIntegral_mono' (measurableSet_pseudoBall w _) fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 := hb z hz
        have h2 := hcomp z hz
        have hz2 := one_sub_normSq_pos hz.1
        have e : ‖h z‖ ^ 2 * Real.exp (-φ z) =
            (1 - ‖z‖ ^ 2) * (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
          field_simp
        calc ‖g z‖ ^ 2 ≤ A * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)) := h1
          _ = A * Real.exp (φ w) * (1 - ‖z‖ ^ 2) *
              (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
                rw [mul_assoc (A * Real.exp (φ w)), ← e]
          _ ≤ A * Real.exp (φ w) * (3 * r) *
              (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by gcongr
          _ = 3 * A * Real.exp (φ w) * r *
              (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by ring
    _ = ENNReal.ofReal (3 * A * Real.exp (φ w) * r) * ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by rw [hJ, ← ENNReal.ofReal_mul (by positivity)]

/-- Mean value estimate for `g` from a bound on its derivative on `B(w, R/2)`. -/
theorem t3b_sq_le_of_deriv_le {g : ℂ → ℂ} {w z : ℂ} {R ρ D : ℝ} (hR0 : 0 < R)
    (hgd : DifferentiableOn ℂ g (ball w R)) (hD : 0 ≤ D)
    (hderiv : ∀ z ∈ ball w (R / 2), ‖deriv g z‖ ≤ Real.sqrt D) (hzR : z ∈ ball w (R / 2))
    (hzρ : ‖z - w‖ ≤ ρ) : ‖g z‖ ^ 2 ≤ 2 * ‖g w‖ ^ 2 + 2 * ρ ^ 2 * D := by
  have hmv : ‖g z - g w‖ ≤ Real.sqrt D * ‖z - w‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx ↦ ?_) hderiv
      (convex_ball _ _) (mem_ball_self (by positivity)) hzR
    exact hgd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
  have hgz : ‖g z‖ ≤ ‖g w‖ + Real.sqrt D * ρ := by
    have := norm_le_norm_add_norm_sub' (g z) (g w)
    nlinarith [Real.sqrt_nonneg D]
  have hb2 : (Real.sqrt D * ρ) ^ 2 = D * ρ ^ 2 := by rw [mul_pow, Real.sq_sqrt hD]
  have h0 : 0 ≤ ‖g z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖g w‖ - Real.sqrt D * ρ), Real.sqrt_nonneg D]

/-- The integral of `f` over `Δ_ρ(w, ε) ⊆ B(w, ρ)` if `f ≤ Y` there. -/
theorem t3b_lintegral_pseudoBall_le {f : ℂ → ℝ} {w : ℂ} {ε ρ Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y)
    (hsub : {z ∈ 𝔻 | pseudoHyp w z < ε} ⊆ ball w ρ)
    (hpt : ∀ z ∈ {z ∈ 𝔻 | pseudoHyp w z < ε}, f z ≤ Y) :
    ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε}, ENNReal.ofReal (f z) ≤
      ENNReal.ofReal (Y * (Real.pi * ρ ^ 2)) := by
  calc ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε}, ENNReal.ofReal (f z)
      ≤ ∫⁻ _ in {z ∈ 𝔻 | pseudoHyp w z < ε}, ENNReal.ofReal Y :=
        setLIntegral_mono' (measurableSet_pseudoBall w ε) fun z hz ↦
          ENNReal.ofReal_le_ofReal (hpt z hz)
    _ = ENNReal.ofReal Y * volume {z ∈ 𝔻 | pseudoHyp w z < ε} := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal Y * volume (ball w ρ) := by gcongr
    _ = ENNReal.ofReal Y * ENNReal.ofReal (Real.pi * ρ ^ 2) := by
        rw [volume_ball_eq_ofReal w hρ.le]
    _ = _ := by rw [← ENNReal.ofReal_mul hY]

/-- The algebra behind the constant of Step C. -/
theorem t3b_local_arith {A r ε J a φw : ℝ} (hr0 : 0 < r) :
    3 * A * Real.exp (-φw) / r * (2 * a + 2 * (2 * ε * r) ^ 2 *
      (256 / (Real.pi * (r / 4) ^ 4) * (3 * A * Real.exp φw * r * J))) *
      (Real.pi * (2 * ε * r) ^ 2) =
    24 * Real.pi * A * ε ^ 2 * (a * Real.exp (-φw) * r) + 18874368 * A ^ 2 * ε ^ 4 * J := by
  rw [Real.exp_neg]
  field_simp
  ring

/-- The final bookkeeping of Step C. -/
theorem t3b_local_final {A X J ε : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hJ : 0 ≤ J) :
    ENNReal.ofReal (24 * Real.pi * A * ε ^ 2 * X + 18874368 * A ^ 2 * ε ^ 4 * J) ≤
      ENNReal.ofReal ((24 * Real.pi * A + 18874368 * A ^ 2) * ε ^ 2 * X) +
        ENNReal.ofReal ((24 * Real.pi * A + 18874368 * A ^ 2) * ε ^ 4) * ENNReal.ofReal J := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ 18874368 * A ^ 2 * ε ^ 2 * X + 24 * Real.pi * A * ε ^ 4 * J := by positivity
  nlinarith

/-- Step C in the disc: for `0 < ε ≤ 1/16`,
`∫_{Δ_ρ(w,ε)} |h|² e^{-φ}/(1-|z|²) ≤ C ε² |h(w)|² e^{-φ(w)} (1-|w|²) +
  C ε⁴ ∫_{Δ_ρ(w,1/2)} |h|² e^{-φ}/(1-|z|²)`. -/
theorem t3b_local_estimate {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 → ∀ w ∈ 𝔻,
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 16),
      ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (C * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2))) +
        ENNReal.ofReal (C * ε ^ 4) *
          ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨C₀, hC₀⟩ := disc_local_holo_approx hφ hM (s := 1 / 2) (by norm_num) (by norm_num)
  set A : ℝ := Real.exp C₀
  have hA0 : 0 < A := Real.exp_pos _
  set C : ℝ := 24 * Real.pi * A + 18874368 * A ^ 2 with hC
  refine ⟨C, by positivity, fun h hh w hw ε hε ↦ ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  set r := 1 - ‖w‖ ^ 2 with hr
  have hr0 : 0 < r := one_sub_normSq_pos hw
  set Δh := {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}
  set I₁ := ∫⁻ z in Δh, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
  by_cases htop : I₁ = ⊤
  · rw [htop, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    simp
  obtain ⟨G, hGd, hG0, hGb⟩ := hC₀ w hw
  set g : ℂ → ℂ := fun z ↦ h z * Complex.exp (-G z) with hg
  set R := r / 4 with hR
  have hR0 : 0 < R := by positivity
  have hballR : ball w R ⊆ Δh := by
    have := ball_subset_pseudoBall hw (s := 1 / 2) (by norm_num) (by norm_num)
    rw [show 1 / 2 * (1 - ‖w‖ ^ 2) / 2 = R by rw [hR, hr]; ring] at this
    exact this
  have hΔhD : Δh ⊆ 𝔻 := fun z hz ↦ hz.1
  have hgd : DifferentiableOn ℂ g (ball w R) :=
    (hh.mono (hballR.trans hΔhD)).mul (hGd.mono hballR).neg.cexp
  have hgw : g w = h w := by simp [hg, hG0]
  have hb : ∀ z ∈ Δh, ‖h z‖ ^ 2 * Real.exp (-φ z) ≤ A * Real.exp (-φ w) * ‖g z‖ ^ 2 ∧
      ‖g z‖ ^ 2 ≤ A * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
    fun z hz ↦ local_g_bounds (hGb z hz.1 hz.2) h
  have hcomp : ∀ z ∈ Δh, r / 3 ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 3 * r := fun z hz ↦
    t3b_one_sub_normSq_half hw hz.1 hz.2
  set J := I₁.toReal
  have hI₁J : I₁ = ENNReal.ofReal J := (ENNReal.ofReal_toReal htop).symm
  have hgint : ∫⁻ z in ball w R, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (3 * A * Real.exp (φ w) * r * J) :=
    t3b_gint_le hA0 hr0 hballR (fun z hz ↦ (hb z hz).2) (fun z hz ↦ (hcomp z hz).2) hI₁J
  set D2 : ℝ := 256 / (Real.pi * R ^ 4) * (3 * A * Real.exp (φ w) * r * J) with hD2
  have hD20 : 0 ≤ D2 := by positivity
  have hderiv : ∀ z ∈ ball w (R / 2), ‖deriv g z‖ ≤ Real.sqrt D2 := by
    intro z hz
    have h1 := norm_deriv_sq_le hR0 hgd hz
    have h2 : ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤ ENNReal.ofReal D2 := by
      refine h1.trans ?_
      rw [hD2, ENNReal.ofReal_mul (by positivity)]
      gcongr
    rw [ENNReal.ofReal_le_ofReal_iff hD20] at h2
    exact Real.le_sqrt_of_sq_le h2
  have hsub : {z ∈ 𝔻 | pseudoHyp w z < ε} ⊆ ball w (2 * ε * r) := by
    refine (pseudoBall_subset_ball hw (by linarith)).trans (ball_subset_ball ?_)
    rw [div_le_iff₀ (by linarith), ← hr]
    nlinarith [mul_nonneg (mul_pos hε0 hr0).le (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
  have hsub2 : ball w (2 * ε * r) ⊆ ball w (R / 2) := ball_subset_ball (by rw [hR]; nlinarith)
  have hΔεh : {z ∈ 𝔻 | pseudoHyp w z < ε} ⊆ Δh := fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  set Y : ℝ := 3 * A * Real.exp (-φ w) / r * (2 * ‖h w‖ ^ 2 + 2 * (2 * ε * r) ^ 2 * D2)
    with hY
  have hpt : ∀ z ∈ {z ∈ 𝔻 | pseudoHyp w z < ε},
      ‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2) ≤ Y := by
    intro z hz
    have hzb : z ∈ ball w (2 * ε * r) := hsub hz
    have hzR : z ∈ ball w (R / 2) := hsub2 hzb
    have hzh : z ∈ Δh := hΔεh hz
    have hzw' : ‖z - w‖ ≤ 2 * ε * r := by rw [← dist_eq_norm]; exact (mem_ball.1 hzb).le
    have hgz2 : ‖g z‖ ^ 2 ≤ 2 * ‖h w‖ ^ 2 + 2 * (2 * ε * r) ^ 2 * D2 := by
      have := t3b_sq_le_of_deriv_le hR0 hgd hD20 hderiv hzR hzw'
      rwa [hgw] at this
    have hz2 := one_sub_normSq_pos hz.1
    have hinv : 1 / (1 - ‖z‖ ^ 2) ≤ 3 / r := by
      rw [div_le_div_iff₀ hz2 hr0]; linarith [(hcomp z hzh).1]
    calc ‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)
        = ‖h z‖ ^ 2 * Real.exp (-φ z) * (1 / (1 - ‖z‖ ^ 2)) := by ring
      _ ≤ A * Real.exp (-φ w) * ‖g z‖ ^ 2 * (3 / r) :=
          mul_le_mul (hb z hzh).1 hinv (by positivity) (by positivity)
      _ ≤ A * Real.exp (-φ w) * (2 * ‖h w‖ ^ 2 + 2 * (2 * ε * r) ^ 2 * D2) * (3 / r) := by
          gcongr
      _ = Y := by rw [hY]; ring
  have hint : ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
      ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (Y * (Real.pi * (2 * ε * r) ^ 2)) :=
    t3b_lintegral_pseudoBall_le (by positivity) (by rw [hY]; positivity) hsub hpt
  set X : ℝ := ‖h w‖ ^ 2 * Real.exp (-φ w) * r with hX
  have hYeq : Y * (Real.pi * (2 * ε * r) ^ 2) =
      24 * Real.pi * A * ε ^ 2 * X + 18874368 * A ^ 2 * ε ^ 4 * J := by
    rw [hY, hD2, hR, hX]
    exact t3b_local_arith hr0
  refine hint.trans ?_
  rw [hYeq, hI₁J, hC]
  exact t3b_local_final hA0.le (by positivity) ENNReal.toReal_nonneg

/-! ### Summing over `Γ`; the upper bound -/

theorem t3b_continuousOn_bergman_integrand {φ : ℂ → ℝ} (hφc : ContinuousOn φ 𝔻) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h 𝔻) :
    ContinuousOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) 𝔻 :=
  t3b_continuousOn_one_sub_normSq_inv
    ((hh.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφc.neg))

/-- Bounded overlap of the pseudo-hyperbolic discs `Δ_ρ(w, 1/2)`, for the Bergman integrand. -/
theorem t3b_tsum_pseudoBall_le {φ : ℂ → ℝ} {Γ : Set ℂ} {N₁ : ℕ}
    (hN₁ : ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}, F z ≤ (N₁ : ℝ≥0∞) * ∫⁻ z in 𝔻, F z)
    (hφc : ContinuousOn φ 𝔻) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻) :
    ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
        ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) ≤
      (N₁ : ℝ≥0∞) * bergmanNormSq φ h := by
  set Fφ : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)
  have hF : Measurable (𝔻.indicator fun z ↦ ENNReal.ofReal (Fφ z)) := by
    classical
    refine ContinuousOn.measurable_piecewise ?_ continuous_const.continuousOn measurableSet_ball
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (t3b_continuousOn_bergman_integrand hφc hh)
  have hsum := hN₁ _ hF
  have e1 : ∀ w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
      𝔻.indicator (fun z ↦ ENNReal.ofReal (Fφ z)) z =
      ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}, ENNReal.ofReal (Fφ z) := fun w ↦
    setLIntegral_congr_fun (measurableSet_pseudoBall _ _) fun z hz ↦ indicator_of_mem hz.1 _
  have e2 : ∫⁻ z in 𝔻, 𝔻.indicator (fun z ↦ ENNReal.ofReal (Fφ z)) z = bergmanNormSq φ h :=
    setLIntegral_congr_fun measurableSet_ball fun z hz ↦ indicator_of_mem hz _
  rw [e2, tsum_congr e1] at hsum
  exact hsum

/-- Step C summed over `Γ` (Step D). -/
theorem t3b_sum_local_estimate {φ : ℂ → ℝ} {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {C₂ : ℝ}
    {N₁ : ℕ}
    (hloc : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 → ∀ w ∈ 𝔻, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 16),
      ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (C₂ * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2))) +
        ENNReal.ofReal (C₂ * ε ^ 4) *
          ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)))
    (hC₂ : 0 < C₂)
    (hN₁ : ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2}, F z ≤ (N₁ : ℝ≥0∞) * ∫⁻ z in 𝔻, F z)
    (hφc : ContinuousOn φ 𝔻) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 16)) :
    ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
        ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (C₂ * ε ^ 2) * diskSeqNormSq φ Γ h +
        ENNReal.ofReal (C₂ * ε ^ 4 * N₁) * bergmanNormSq φ h := by
  have hε0 := hε.1
  calc ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
        ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
      ≤ ∑' w : Γ, (ENNReal.ofReal (C₂ * ε ^ 2) *
          ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖(w : ℂ)‖ ^ 2)) +
          ENNReal.ofReal (C₂ * ε ^ 4) * ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))) := by
        refine tsum_le_tsum fun w ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact hloc h hh w (hΓ.1 w.2) ε hε
    _ = ENNReal.ofReal (C₂ * ε ^ 2) * diskSeqNormSq φ Γ h + ENNReal.ofReal (C₂ * ε ^ 4) *
          ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        rfl
    _ ≤ ENNReal.ofReal (C₂ * ε ^ 2) * diskSeqNormSq φ Γ h + ENNReal.ofReal (C₂ * ε ^ 4) *
          ((N₁ : ℝ≥0∞) * bergmanNormSq φ h) := by
        gcongr
        exact t3b_tsum_pseudoBall_le hN₁ hφc hh
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

theorem t3b_invLap_nonneg {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) {z : ℂ} (hz : z ∈ 𝔻) :
    0 ≤ invLap φ z :=
  mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz)

/-- Step E: the upper sampling inequality. -/
theorem t3b_upper {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodDiskWeight φ) (hΓ : IsDiskSeparated Γ) :
    ∃ B : ℝ≥0, ∀ h : ℂ → ℂ, MemBergman φ h →
      diskSeqNormSq φ Γ h ≤ (B : ℝ≥0∞) * bergmanNormSq φ h := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    rw [abs_of_nonneg (t3b_invLap_nonneg hφ hz)]; exact hM z hz
  obtain ⟨C, hC, hloc⟩ := disc_local_bergman hφ.contDiffOn hM' (s := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨N₁, hN₁⟩ := hΓ.exists_tsum_lintegral_le (s := 1 / 2) (by norm_num)
  refine ⟨Real.toNNReal (C * N₁), fun h hh ↦ ?_⟩
  calc diskSeqNormSq φ Γ h
      ≤ ∑' w : Γ, ENNReal.ofReal C * ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) :=
        tsum_le_tsum fun w ↦ hloc h hh.1 w (hΓ.1 w.2)
    _ = ENNReal.ofReal C * ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < 1 / 2},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ((N₁ : ℝ≥0∞) * bergmanNormSq φ h) := by
        gcongr
        exact t3b_tsum_pseudoBall_le hN₁ hφ.contDiffOn.continuousOn hh.1
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC.le]
        rfl

/-- `K̃(ζ) = (1 - |ζ|²)² p(|ζ|²)` for the disc profile. -/
theorem t3b_discKernel_eq {t₁ t₂ t₃ t₄ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    discKernel t₁ t₂ t₃ t₄ ζ = t3bKappa (discProfile t₁ t₂ t₃ t₄) ζ := by
  have hc := (discConst_pos h₁ h₁₂ h₂₃ h₃₄ h₄).ne'
  have h1 : (1 - ‖ζ‖ ^ 2) ≠ 0 := by
    have : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    linarith
  unfold discKernel t3bKappa discProfile
  field_simp

end BOC
