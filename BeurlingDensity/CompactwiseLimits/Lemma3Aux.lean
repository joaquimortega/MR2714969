/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations

/-!
# M06 — Beurling compactwise limits, Lemma 3, and Theorem 3

Properties of Fréchet distance and Beurling compactwise convergence `Q_j ⇀ Q`, sequential
compactness of closed subsets of `ℂ` and of the hull `W(Γ, φ)`, **Lemma 3** (stability of sampling
under compactwise limits for all `1 ≤ p ≤ ∞`, pp. 255–256), and **Theorem 3** (Beurling's
uniqueness characterization of `𝓕^∞_φ`-sampling sequences, p. 256).

See `blueprint/M06_CompactwiseLimits.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Auxiliary lemmas for Fréchet distance and compactwise convergence -/

lemma infEDist_lt_ofReal_iff {z : ℂ} {S : Set ℂ} {r : ℝ} (hr : 0 < r) :
    infEDist z S < ENNReal.ofReal r ↔ ∃ w ∈ S, dist z w < r := by
  constructor
  · intro h
    rw [Metric.infEDist_lt_iff] at h
    obtain ⟨w, hwS, hw⟩ := h
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hw
    exact ⟨w, hwS, hw⟩
  · rintro ⟨w, hwS, hw⟩
    refine lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hwS) ?_
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]

lemma frechetDist_symm (Q R : Set ℂ) : frechetDist Q R = frechetDist R Q := by
  simp only [frechetDist, max_comm]

lemma iSup_infEDist_le_frechetDist (Q R : Set ℂ) :
    (⨆ z ∈ Q, infEDist z R) ≤ frechetDist Q R :=
  le_max_left _ _

lemma infEDist_le_frechetDist_of_mem {Q R : Set ℂ} {z : ℂ} (hz : z ∈ Q) :
    infEDist z R ≤ frechetDist Q R :=
  (le_iSup₂ (f := fun z _ ↦ infEDist z R) z hz).trans (iSup_infEDist_le_frechetDist Q R)

lemma frechetDist_triangle (A B C : Set ℂ) :
    frechetDist A C ≤ frechetDist A B + frechetDist B C := by
  have half : ∀ X Y Z : Set ℂ,
      (⨆ x ∈ X, infEDist x Z) ≤ frechetDist X Y + frechetDist Y Z := by
    intro X Y Z
    refine iSup₂_le fun x hx ↦ ?_
    have hxy : infEDist x Z ≤ infEDist x Y + frechetDist Y Z := by
      rcases eq_or_ne (frechetDist Y Z) ⊤ with htop | _hne
      · simp [htop]
      · refine tsub_le_iff_right.mp ?_
        refine Metric.le_infEDist.mpr fun y hy ↦ tsub_le_iff_right.mpr ?_
        calc infEDist x Z ≤ edist x y + infEDist y Z := Metric.infEDist_le_edist_add_infEDist
          _ ≤ edist x y + frechetDist Y Z := by gcongr; exact infEDist_le_frechetDist_of_mem hy
    calc infEDist x Z ≤ infEDist x Y + frechetDist Y Z := hxy
      _ ≤ frechetDist X Y + frechetDist Y Z := by
          gcongr; exact infEDist_le_frechetDist_of_mem hx
  refine max_le (half A B C) ?_
  simpa only [add_comm (frechetDist A B), frechetDist_symm] using half C B A

lemma notMem_frontier_closedBall_of_dist_lt {z w : ℂ} {r : ℝ} (h : dist z w < r) :
    w ∉ frontier (closedBall z r) := by
  rw [frontier_closedBall' z r, mem_sphere_iff_norm, dist_comm] at *
  intro heq
  rw [dist_eq_norm] at h
  linarith

lemma tendstoCompactwise_comp {Qs : ℕ → Set ℂ} {Q : Set ℂ}
    (hconv : TendstoCompactwise Qs Q) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoCompactwise (fun j ↦ Qs (σ j)) Q :=
  fun D hD ↦ (hconv D hD).comp hσ.tendsto_atTop


/-! ### Lemma 3 — Stability of sampling under compactwise limits -/

private lemma cutProfile_shift_scale (a b t : ℝ) :
    BOC.cutProfile a b t = BOC.cutProfile 0 1 ((t - a) / (b - a)) := by
  simp [BOC.cutProfile]

private lemma cutProfile_deriv_shift_scale (a b t : ℝ) :
    deriv (BOC.cutProfile a b) t =
      deriv (BOC.cutProfile 0 1) ((t - a) / (b - a)) / (b - a) := by
  have hfn' : BOC.cutProfile a b =
      (BOC.cutProfile 0 1 ∘ fun s ↦ (s - a) / (b - a)) :=
    funext (cutProfile_shift_scale a b)
  have hd_aff : HasDerivAt (fun s ↦ (s - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hβ_diff : Differentiable ℝ (BOC.cutProfile 0 1) :=
    (BOC.contDiff_cutProfile 0 1).differentiable (by simp)
  have hcomp : HasDerivAt (BOC.cutProfile 0 1 ∘ fun s ↦ (s - a) / (b - a))
      (deriv (BOC.cutProfile 0 1) ((t - a) / (b - a)) * (1 / (b - a))) t :=
    (hβ_diff ((t - a) / (b - a))).hasDerivAt.comp t hd_aff
  rw [hfn', hcomp.deriv, mul_one_div]

/-- Properties of the radial cutoff `χ(z) = β((R-1)², R²; |z|²)`: smooth, `0 ≤ χ ≤ 1`, equal to
`1` on `|z| ≤ R-1`, `0` on `|z| ≥ R`, with `∂̄χ` supported in the annulus and bounded by `B₀`. -/
lemma radialCutoff_props {R B₀ : ℝ} (hR : 2 < R) (hB₀ : 0 ≤ B₀)
    (hderiv : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ B₀) :
    let χ : ℂ → ℝ := fun z ↦ BOC.cutProfile ((R - 1) ^ 2) (R ^ 2) (‖z‖ ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ z, ‖z‖ ≤ R - 1 → χ z = 1) ∧ (∀ z, R ≤ ‖z‖ → χ z = 0) ∧
    (∀ z, ‖z‖ < R - 1 → dbar (BOC.cplx χ) z = 0) ∧
    (∀ z, R < ‖z‖ → dbar (BOC.cplx χ) z = 0) ∧
    (∀ z, ‖dbar (BOC.cplx χ) z‖ ≤ B₀) := by
  intro χ
  have hlt : (R - 1) ^ 2 < R ^ 2 := by nlinarith
  have hcd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (BOC.contDiff_cutProfile _ _).comp (contDiff_norm_sq ℝ)
  have hmem : ∀ z, χ z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ BOC.cutProfile_mem_Icc _ _ _
  have h1 : ∀ z, ‖z‖ ≤ R - 1 → χ z = 1 := fun z hz ↦
    BOC.cutProfile_of_le hlt (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have h0 : ∀ z, R ≤ ‖z‖ → χ z = 0 := fun z hz ↦
    BOC.cutProfile_of_ge hlt (pow_le_pow_left₀ (by linarith) hz 2)
  have hd_in : ∀ z, ‖z‖ < R - 1 → dbar (BOC.cplx χ) z = 0 := fun z hz ↦ by
    have hev : BOC.cplx χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))] with w hw
      simp [BOC.cplx, h1 w (mem_ball_zero_iff.mp hw).le]
    rw [dbar_eq_boc_dbar, BOC.dbar_congr hev]
    simp [BOC.dbar]
  have hd_out : ∀ z, R < ‖z‖ → dbar (BOC.cplx χ) z = 0 := fun z hz ↦ by
    have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : BOC.cplx χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp [BOC.cplx, h0 w (le_of_lt hw)]
    rw [dbar_eq_boc_dbar, BOC.dbar_congr hev]
    simp [BOC.dbar]
  have hd_bd : ∀ z, ‖dbar (BOC.cplx χ) z‖ ≤ B₀ := fun z ↦ by
    by_cases hz : R < ‖z‖
    · rw [hd_out z hz, norm_zero]; exact hB₀
    · push Not at hz
      have hG : DifferentiableAt ℝ (BOC.cutProfile ((R - 1) ^ 2) (R ^ 2)) (‖z‖ ^ 2) :=
        (BOC.contDiff_cutProfile _ _).differentiable (by simp) _
      rw [dbar_eq_boc_dbar, BOC.dbar_cplx_comp_normSq hG, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hderiv_eq : deriv (BOC.cutProfile ((R - 1) ^ 2) (R ^ 2)) (‖z‖ ^ 2) =
          deriv (BOC.cutProfile 0 1) ((‖z‖ ^ 2 - (R - 1) ^ 2) / (R ^ 2 - (R - 1) ^ 2)) /
            (R ^ 2 - (R - 1) ^ 2) :=
        cutProfile_deriv_shift_scale _ _ _
      have hdiff : R ^ 2 - (R - 1) ^ 2 = 2 * R - 1 := by ring
      rw [hderiv_eq, hdiff, abs_div, abs_of_pos (by linarith : 0 < 2 * R - 1)]
      have hRratio : ‖z‖ / (2 * R - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc |deriv (BOC.cutProfile 0 1) _| / (2 * R - 1) * ‖z‖
          = |deriv (BOC.cutProfile 0 1) _| * (‖z‖ / (2 * R - 1)) := by ring
        _ ≤ B₀ * 1 := mul_le_mul (hderiv _) hRratio (div_nonneg (norm_nonneg z) (by linarith)) hB₀
        _ = B₀ := mul_one _
  exact ⟨hcd, hmem, h1, h0, hd_in, hd_out, hd_bd⟩

/-- Elementary inequality `1 - ε ≤ (1 - ε^q)^{1/q}` for `0 ≤ ε ≤ 1`, `q ≥ 1`. -/
lemma rpow_sub_one_le_one_sub_rpow {ε q : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : 1 ≤ q) :
    1 - ε ≤ (1 - ε ^ q) ^ (1 / q) := by
  have h1 : (1 - ε) ^ q ≤ 1 - ε := Real.rpow_le_self_of_le_one (by linarith) (by linarith) hq
  have h2 : ε ^ q ≤ ε := Real.rpow_le_self_of_le_one hε0 hε1 hq
  have hpow : (1 - ε) ^ q ≤ 1 - ε ^ q := by linarith
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel (by linarith), Real.rpow_one] at hroot

/-- The sequence norm is subadditive over unions of index sets (`p < ∞`). -/
lemma seqNorm_union_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (A B : Set ℂ) (g : ℂ → ℂ) :
    seqNorm φ p (A ∪ B) g ≤ seqNorm φ p A g + seqNorm φ p B g := by
  classical
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  simp only [seqNorm, hp', ↓reduceIte]
  let F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ^ q
  have hsum : (∑' γ : ↥(A ∪ B), F γ) ≤ (∑' γ : A, F γ) + ∑' γ : B, F γ := by
    simp_rw [tsum_subtype]
    rw [← tsum_add]
    refine tsum_le_tsum fun z ↦ ?_
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp [hzA, hzB]
  calc (∑' γ : ↥(A ∪ B), F γ) ^ (1 / q)
      ≤ ((∑' γ : A, F γ) + ∑' γ : B, F γ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ ≤ (∑' γ : A, F γ) ^ (1 / q) + (∑' γ : B, F γ) ^ (1 / q) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (div_le_one_of_le₀ hq hq0.le)

/-- A `tsum` over a finite subset of `ℂ` is the corresponding finite sum. -/
lemma tsum_subtype_eq_sum_of_finite {A : Set ℂ} (hA : A.Finite) (F : ℂ → ℝ≥0∞) :
    ∑' γ : A, F γ = ∑ γ ∈ hA.toFinset, F γ := by
  rw [tsum_subtype A F,
    tsum_eq_sum (s := hA.toFinset) fun x hx ↦ by simp [hA.mem_toFinset.not.mp hx]]
  exact Finset.sum_congr rfl fun b hb ↦ indicator_of_mem (hA.mem_toFinset.mp hb) _

/-- Triangle inequality for the sequence norm on a finite index set (`p < ∞`). -/
lemma seqNorm_sub_le_finset {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {A : Set ℂ} (hA : A.Finite) (f₁ f₂ : ℂ → ℂ) :
    seqNorm φ p A (fun z ↦ f₁ z - f₂ z) ≤ seqNorm φ p A f₁ + seqNorm φ p A f₂ := by
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  simp only [seqNorm, hp', ↓reduceIte]
  have hfin : ∀ h : ℂ → ℂ, (∑' γ : A, ENNReal.ofReal (‖h γ‖ * Real.exp (-φ γ)) ^ q) =
      ∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖h γ‖ * Real.exp (-φ γ)) ^ q := fun h ↦
    tsum_subtype_eq_sum_of_finite hA (fun γ ↦ ENNReal.ofReal (‖h γ‖ * Real.exp (-φ γ)) ^ q)
  rw [hfin (fun z ↦ f₁ z - f₂ z), hfin f₁, hfin f₂]
  calc (∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖f₁ γ - f₂ γ‖ * Real.exp (-φ γ)) ^ q) ^ (1 / q)
      ≤ (∑ γ ∈ hA.toFinset, (ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) +
          ENNReal.ofReal (‖f₂ γ‖ * Real.exp (-φ γ))) ^ q) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun γ _ ↦
          ENNReal.rpow_le_rpow ?_ (by positivity)) (by positivity)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
          (Real.exp_pos _).le)
    _ ≤ (∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) ^ q) ^ (1 / q) +
        (∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖f₂ γ‖ * Real.exp (-φ γ)) ^ q) ^ (1 / q) :=
        ENNReal.Lp_add_le _ _ _ hq

/-- A continuous function with `L^∞` norm `≤ B` satisfies `‖G z‖ ≤ B` everywhere. -/
lemma pointwise_le_of_eLpNorm_infty_le {G : ℂ → ℂ} (hG : Continuous G)
    {B : ℝ} (hB : 0 ≤ B) (hnorm : eLpNorm G ∞ volume ≤ ENNReal.ofReal B) (z : ℂ) :
    ‖G z‖ ≤ B := by
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen {w : ℂ | B < ‖G w‖} := isOpen_lt continuous_const hG.norm
  have hpos : 0 < volume {w : ℂ | B < ‖G w‖} := hopen.measure_pos volume ⟨z, hgt⟩
  have hae : ∀ᵐ w ∂volume, ‖G w‖ₑ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hG.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] at hnorm
    exact (ENNReal.ae_le_essSup _).mono fun w hw ↦ hw.trans hnorm
  have hzero : volume {w : ℂ | B < ‖G w‖} = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) hae
    change ¬ (‖G w‖ₑ ≤ ENNReal.ofReal B)
    have hw' : B < ‖G w‖ := hw
    rw [not_le, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hB.trans_lt hw')).mpr hw'
  exact hpos.ne' hzero

/-! ### Shared ingredients for the unit-sphere lemmas -/

/-- The `∂̄`-equation `∂̄u = F` with weight `φ` in `L^p` is solvable with constant `C`
(the conclusion of Theorem A for a fixed weight and exponent). -/
def DbarSolvable (φ : ℂ → ℝ) (p : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ F : ℂ → ℂ, AEStronglyMeasurable F volume →
    eLpNorm (fun z ↦ F z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
    ∃ u : ℂ → ℂ, IsWeakDbarSol univ u F ∧
      eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
        ENNReal.ofReal C * eLpNorm (fun z ↦ F z * (Real.exp (-φ z) : ℂ)) p volume

/-- Theorem A with a positive real constant: all weights in the class are `DbarSolvable`. -/
lemma exists_dbarSolvable {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ p : ℝ≥0∞, 1 ≤ p → DbarSolvable φ p C := by
  obtain ⟨C, hC⟩ := theoremA m M hm hmM
  refine ⟨max (C : ℝ) 1, lt_max_of_lt_right one_pos, fun φ μ hφ p hp F hF hF_lt ↦ ?_⟩
  obtain ⟨u, hu, hnorm⟩ := hC φ μ hφ p hp F hF hF_lt
  refine ⟨u, hu, hnorm.trans ?_⟩
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- If `|x - y| ≤ η` then `e^{-x} ≤ e^{η} e^{-y}`. -/
lemma exp_neg_le_exp_mul_of_abs_sub_le {x y η : ℝ} (h : |x - y| ≤ η) :
    Real.exp (-x) ≤ Real.exp η * Real.exp (-y) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1])

/-- If `|x - y| ≤ η` then `e^{-η} e^{-y} ≤ e^{-x}`. -/
lemma exp_neg_mul_le_exp_neg_of_abs_sub_le {x y η : ℝ} (h : |x - y| ≤ η) :
    Real.exp (-η) * Real.exp (-y) ≤ Real.exp (-x) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).2])

/-- Weight comparison from `|x - y| ≤ log c` (`c * d = 1`): `d e^{-y} ≤ e^{-x} ≤ c e^{-y}`. -/
lemma exp_neg_comparison {x y c d : ℝ} (hc : 0 < c) (hcd : c * d = 1)
    (h : |x - y| ≤ Real.log c) :
    d * Real.exp (-y) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ c * Real.exp (-y) := by
  refine ⟨?_, ?_⟩
  · have := exp_neg_mul_le_exp_neg_of_abs_sub_le h
    rwa [Real.exp_neg, Real.exp_log hc, inv_eq_of_mul_eq_one_right hcd] at this
  · have := exp_neg_le_exp_mul_of_abs_sub_le h
    rwa [Real.exp_log hc] at this

/-- If `ε ≤ 1/A` with `A > 0` then `A ε ≤ 1`. -/
lemma mul_le_one_of_le_one_div {A ε : ℝ} (hA : 0 < A) (h : ε ≤ 1 / A) : A * ε ≤ 1 :=
  calc A * ε ≤ A * (1 / A) := by gcongr
    _ = 1 := by field_simp

/-- The cutoff `χ` of radius `R` with `‖∂̄χ‖ ≤ B`: see `radialCutoff_props`. -/
def IsCutoff (R B : ℝ) (χ : ℂ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ z, ‖z‖ ≤ R - 1 → χ z = 1) ∧
    (∀ z, R ≤ ‖z‖ → χ z = 0) ∧ (∀ z, ‖z‖ < R - 1 → dbar (BOC.cplx χ) z = 0) ∧
    (∀ z, R < ‖z‖ → dbar (BOC.cplx χ) z = 0) ∧ (∀ z, ‖dbar (BOC.cplx χ) z‖ ≤ B)

/-- The radial cutoff `β((R-1)², R²; |z|²)` is an `IsCutoff`. -/
lemma isCutoff_radial {R B : ℝ} (hR : 2 < R) (hB : 0 ≤ B)
    (hderiv : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ B) :
    IsCutoff R B (fun z ↦ BOC.cutProfile ((R - 1) ^ 2) (R ^ 2) (‖z‖ ^ 2)) :=
  radialCutoff_props hR hB hderiv

/-- `∂̄` of a smooth real function is continuous. -/
lemma continuous_dbar_cplx {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    Continuous (dbar (BOC.cplx χ)) :=
  BOC.continuousOn_dbar isOpen_univ
    ((BOC.contDiff_cplx hχ).contDiffOn.of_le (by norm_num)) |> continuousOn_univ.mp

/-- Solving `∂̄u = f ∂̄χ` gives an entire function `g = χ f - u` (almost everywhere) with
`‖(χ f - g) e^{-φ'}‖ ≤ C ‖f ∂̄χ e^{-φ'}‖` in `L^p`. -/
lemma exists_dbar_correction {φ' : ℂ → ℝ} {p : ℝ≥0∞} {C : ℝ} (hA : DbarSolvable φ' p C)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hF : eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) p volume < ∞) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      eLpNorm (fun z ↦ ((χ z : ℂ) * f z - g z) * (Real.exp (-φ' z) : ℂ)) p volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun z ↦ (f z * dbar (BOC.cplx χ) z) * (Real.exp (-φ' z) : ℂ)) p volume := by
  let h : ℂ → ℂ := fun z ↦ (χ z : ℂ) * f z
  let F : ℂ → ℂ := fun z ↦ f z * dbar (BOC.cplx χ) z
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
    (Complex.ofRealCLM.contDiff.comp hχ).mul ((hf.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ)
  have hF_meas : AEStronglyMeasurable F volume :=
    (hf.continuous.mul (continuous_dbar_cplx hχ)).aestronglyMeasurable
  obtain ⟨u, hu_sol, hu_norm⟩ := hA F hF_meas hF
  have hh_sol : BOC.IsWeakDbarSol univ h F := by
    refine (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ
      (hh_cd.of_le (by norm_num)).contDiffOn).congr isOpen_univ fun z _ ↦ ?_
    dsimp only [h, F]
    rw [BOC.dbar_mul (f := fun w ↦ (χ w : ℂ)) (g := f)
      ((Complex.ofRealCLM.contDiff.comp hχ).differentiable (by simp) z)
      ((hf z).restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt (hf z),
      mul_zero, add_zero]
    exact mul_comm _ _
  have hdiff_sol : BOC.IsWeakDbarSol univ (h - u) 0 := by
    simpa only [sub_self] using hh_sol.sub ((isWeakDbarSol_iff_boc _ _ _).mp hu_sol)
  obtain ⟨g, hg_diff_on, hg_ae⟩ := hdiff_sol.exists_holomorphic isOpen_univ
  rw [Measure.restrict_univ] at hg_ae
  refine ⟨g, differentiableOn_univ.mp hg_diff_on, ?_⟩
  have hae : (fun z ↦ (h z - g z) * (Real.exp (-φ' z) : ℂ)) =ᵐ[volume]
      fun z ↦ u z * (Real.exp (-φ' z) : ℂ) := by
    filter_upwards [hg_ae] with z hz
    rw [← hz, Pi.sub_apply]; ring
  rw [eLpNorm_congr_ae hae]
  exact hu_norm

/-- Along a compactwise / locally uniform limit, some index `j` is simultaneously `η`-close in
`phiTrans` on `closedBall 0 r₁` and `ρ`-close in Fréchet distance on `closedBall 0 r₂`. -/
lemma exists_index_phi_frechet {μ : Measure ℂ} {a : ℕ → ℂ} {Γ Λ : Set ℂ} {ψ : ℂ → ℝ}
    (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop)
    {r₁ r₂ η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ j, (∀ z ∈ closedBall (0 : ℂ) r₁, |phiTrans μ (a j) z - ψ z| ≤ η) ∧
      frechetDist (((· - a j) '' Γ ∩ closedBall 0 r₂) ∪ frontier (closedBall 0 r₂))
        ((Λ ∩ closedBall 0 r₂) ∪ frontier (closedBall 0 r₂)) < ENNReal.ofReal ρ := by
  have h_unif : ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) r₁, |phiTrans μ (a j) z - ψ z| ≤ η := by
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hφ_conv)
      (closedBall (0 : ℂ) r₁) (isCompact_closedBall 0 _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu η hη] with j hj z hz
    simpa only [Real.dist_eq, abs_sub_comm] using (hj z hz).le
  have h_conv : ∀ᶠ j in atTop,
      frechetDist (((· - a j) '' Γ ∩ closedBall 0 r₂) ∪ frontier (closedBall 0 r₂))
        ((Λ ∩ closedBall 0 r₂) ∪ frontier (closedBall 0 r₂)) < ENNReal.ofReal ρ :=
    (ENNReal.tendsto_nhds_zero.mp (hΓ_conv (closedBall 0 r₂) (isCompact_closedBall 0 _))
      (ENNReal.ofReal (ρ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hρ))).mono fun _ hj ↦
      hj.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (half_lt_self hρ))
  obtain ⟨j, hj1, hj2⟩ := (h_unif.and h_conv).exists
  exact ⟨j, hj1, hj2⟩

/-- Pointwise bound `|f| e^{-φ} ≤ 1` from `‖f‖_{φ,∞} = 1`. -/
lemma norm_mul_exp_le_one_of_fockNorm_one {φ : ℂ → ℝ} {f : ℂ → ℂ} (h : fockNorm φ ∞ f = 1)
    (z : ℂ) : ‖f z‖ * Real.exp (-φ z) ≤ 1 := by
  have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ 1 := by
    rw [← h]
    simp only [fockNorm, ↓reduceIte]
    exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) z
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1

end BD
