/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Sufficiency
public import FiniteRiemannSurfaces.Disc.Necessity
public import FiniteRiemannSurfaces.Disc.Sampling
public import FiniteRiemannSurfaces.Extension
public import FiniteRiemannSurfaces.Green.Pole
public import FiniteRiemannSurfaces.Metric.Disc

/-!
# The density theorems in the disc (blueprint M13, part F)

In the unit disc, with a Laplacian comparable with the hyperbolic area: interpolation is
equivalent to separation and upper density less than one, and sampling to the existence of a
separated subset of lower density greater than one. The definitions of `Defs` are first
translated into those of `Disc/Basic` (the dictionary N3).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- In the disc the hyperbolic disc of `Defs` is a disc for `dd`. -/
private theorem hypDisc_disc {z : ℂ} (hz : z ∈ 𝔻) {r : ℝ} (hr : 0 < r) :
    hypDisc 𝔻 z r = {w | w ∈ 𝔻 ∧ dd z w < r} := by
  ext w
  refine and_congr_right fun hw ↦ ?_
  rw [hypEDist_ball_zero_one (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw),
    ENNReal.ofReal_lt_ofReal_iff hr, dd]

/-- The Green function of a hyperbolic disc of the unit disc is the truncated kernel `gR`. -/
private theorem green_hypDisc_disc {z w : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) {r : ℝ} (hr : 0 < r) :
    green (hypDisc 𝔻 z r) z w = gR r (dd z w) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set T := Real.tanh (r / 2) with hT
  have hT0 : 0 < T := tanh_pos_of_pos (by linarith)
  have hT1 : T < 1 := Real.tanh_lt_one _
  have h0 := TauCeti.pseudoHyperbolicExpr_nonneg w z
  have h1 : TauCeti.pseudoHyperbolicExpr w z < 1 :=
    TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1 hz1
  have htanh : Real.tanh (dd z w / 2) = TauCeti.pseudoHyperbolicExpr w z := by
    rw [dd, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), TauCeti.hyperbolicDist_comm,
      TauCeti.hyperbolicDist_def, Real.tanh_artanh ⟨by linarith, h1⟩]
  have hiff : ∀ v ∈ 𝔻, (dd z v < r ↔ TauCeti.pseudoHyperbolicExpr v z < T) := by
    intro v hv
    have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
    have h0 := TauCeti.pseudoHyperbolicExpr_nonneg v z
    have h1 : TauCeti.pseudoHyperbolicExpr v z < 1 :=
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hv1 hz1
    rw [dd, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def, hT,
      ← Real.artanh_lt_artanh_iff ⟨by linarith, h1⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩,
      Real.artanh_tanh]
    constructor <;> intro h <;> linarith
  have hset : hypDisc 𝔻 z r = {v : ℂ | ‖v‖ < 1 ∧ TauCeti.pseudoHyperbolicExpr v z < T} := by
    rw [hypDisc_disc hz hr]
    ext v
    simp only [mem_ofPred_eq]
    rw [← mem_ball_zero_iff]
    exact and_congr_right fun hv ↦ hiff v hv
  rcases eq_or_ne w z with rfl | hne
  · rw [green_self (by rw [hset]; exact ⟨hw1, by simpa using hT0⟩), dd_self, gR,
      zero_div, Real.tanh_zero, Real.log_zero, sub_zero, ← hT,
      max_eq_left (Real.log_nonpos hT0.le hT1.le)]
  have hρ : 0 < TauCeti.pseudoHyperbolicExpr w z := by
    refine h0.lt_of_ne fun h ↦ hne ?_
    have h' : TauCeti.hyperbolicDist w z = 0 := by
      rw [TauCeti.hyperbolicDist_def, ← h, Real.artanh_zero]
    exact (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball hw hz).1 h'
  rw [gR, htanh, ← hT]
  by_cases hwr : dd z w < r
  · have hwT := (hiff w hw).1 hwr
    have he : OpenPartialHomeomorph.refl ℂ ∈ charts ℂ := chartAt_mem_charts (0 : ℂ)
    have hG := green_chart_disc he hz1 ⟨hT0, hT1.le⟩ (subset_univ _) hw1 hwT hne
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq,
      image_id] at hG
    rw [hset, hG, ← Real.log_div hT0.ne' hρ.ne', max_eq_right]
    exact Real.log_nonneg ((one_le_div hρ).2 hwT.le)
  · have hwT : T ≤ TauCeti.pseudoHyperbolicExpr w z := not_lt.1 fun h ↦ hwr ((hiff w hw).2 h)
    rw [green_eq_zero (by rw [hset]; exact fun h ↦ h.2.not_ge hwT),
      max_eq_left (sub_nonpos.2 (Real.log_le_log hT0 hwT))]

/-- The mass of the whole kernel `gR`, that is, the kernel without the cut at `1/2`. -/
private noncomputable def fullMass (R : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi)

/-- **N3.** The quotient of the densities of `Defs` in the disc. -/
private theorem densityRatio_disc {μ : Measure ℂ} {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) {z : ℂ}
    (hz : z ∈ 𝔻) {r : ℝ} (hr : 0 < r) :
    densityRatio 𝔻 μ Λ r z = discSum r Λ z / fullMass r μ z := by
  unfold densityRatio fullMass discSum
  congr 1
  · set s : Set ℂ := {l | l ∈ Λ ∧ ENNReal.ofReal (1 / 2) < hypEDist 𝔻 z l ∧ l ∈ hypDisc 𝔻 z r}
    change ∑' l : s, ENNReal.ofReal (green (hypDisc 𝔻 z r) z l) = _
    rw [tsum_subtype s fun l ↦ ENNReal.ofReal (green (hypDisc 𝔻 z r) z l),
      tsum_subtype Λ fun l ↦ ENNReal.ofReal (kap r z l)]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : l ∈ Λ
    swap
    · rw [indicator_of_notMem (fun h : l ∈ s ↦ hl h.1), indicator_of_notMem hl]
    have hl𝔻 := hΛ hl
    have hhalf : ENNReal.ofReal (1 / 2) < hypEDist 𝔻 z l ↔ 1 / 2 < dd z l := by
      rw [hypEDist_ball_zero_one (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hl𝔻),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num), dd]
    rw [indicator_of_mem hl, kap]
    by_cases hs : l ∈ s
    · rw [indicator_of_mem hs, green_hypDisc_disc hz hl𝔻 hr, ite_eq_left (hhalf.1 hs.2.1)]
    rw [indicator_of_notMem hs]
    split_ifs with h2
    · have : r ≤ dd z l := not_lt.1 fun h ↦
        hs ⟨hl, hhalf.2 h2, by rw [hypDisc_disc hz hr]; exact ⟨hl𝔻, h⟩⟩
      rw [gR_of_le hr this, ENNReal.ofReal_zero]
    · rw [ENNReal.ofReal_zero]
  · have hm : MeasurableSet (hypDisc 𝔻 z r) := by
      rw [hypDisc_disc hz hr]
      exact measurableSet_ball.inter (measurableSet_lt (measurable_dd z) measurable_const)
    have hsub : hypDisc 𝔻 z r ⊆ 𝔻 := fun w hw ↦ hw.1
    congr 1
    rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator hm]
    refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    by_cases h : w ∈ hypDisc 𝔻 z r
    · rw [indicator_of_mem h, green_hypDisc_disc hz hw hr]
    · have : r ≤ dd z w := not_lt.1 fun h' ↦ h (by rw [hypDisc_disc hz hr]; exact ⟨hw, h'⟩)
      rw [indicator_of_notMem h, gR_of_le hr this, ENNReal.ofReal_zero]

/-- For large radii the two masses are finite, comparable and large, uniformly in the centre. -/
private theorem exists_mass_bounds {c C : ℝ≥0} (hc : 0 < c) {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDW c C φ μ) (M : ℝ) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁, ∀ z ∈ 𝔻, ∃ F G : ℝ,
      discMass R μ z = ENNReal.ofReal F ∧ fullMass R μ z = ENNReal.ofReal G ∧
      M ≤ F ∧ 0 < F ∧ F ≤ G ∧ G ≤ F + C / Real.pi := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨max 3 (M / c + 2), le_trans (by norm_num) (le_max_left _ _), fun R hR z hz ↦ ?_⟩
  have h3 : 3 ≤ R := (le_max_left _ _).trans hR
  have hM : M / c + 2 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨hlow, hup, hfull, -⟩ := discMass_bounds h (by linarith : 1 ≤ R) hz
  have hle : discMass R μ z ≤ fullMass R μ z := by
    refine ENNReal.div_le_div_right (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_) _
    unfold kap
    split_ifs
    exacts [le_rfl, le_max_left _ _]
  have hF : discMass R μ z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hG : fullMass R μ z ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hF, ENNReal.ofReal_ne_top⟩) hfull
  have hlow' : c * (R - 2) ≤ (discMass R μ z).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hF).1 hlow
  have hMc : M ≤ c * (R - 2) := by
    have := (div_le_iff₀ hc').1 (show M / c ≤ R - 2 by linarith)
    linarith
  refine ⟨_, _, (ENNReal.ofReal_toReal hF).symm, (ENNReal.ofReal_toReal hG).symm,
    hMc.trans hlow', (mul_pos hc' (by linarith)).trans_le hlow',
    ENNReal.toReal_mono hG hle, ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF, ENNReal.ofReal_ne_top⟩) hfull
  rwa [ENNReal.toReal_add hF ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at this

/-- A weight of the disc with bounded Laplacian belongs to one of the classes `IsDW`. -/
private theorem exists_isDW {φ : ℂ → ℝ} {μ : Measure ℂ} (hw : IsWeight 𝔻 φ μ)
    (hb : HasBoundedLaplacian 𝔻 μ) : ∃ c C : ℝ≥0, 0 < c ∧ IsDW c C φ μ := by
  obtain ⟨a, b, ha, hl, hu⟩ := hasBoundedLaplacian_ball_iff.1 hb
  have key : ∀ x : ℝ,
      (x / 4).toNNReal • areaDisc = ENNReal.ofReal x • AnalysisToolkit.hyperbolicArea := by
    intro x
    have h4 : (((x / 4).toNNReal * 4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := by
      rw [ENNReal.coe_mul, ← ENNReal.ofReal, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul' (by norm_num), div_mul_cancel₀ x (by norm_num)]
    rw [areaDisc, smul_smul, ← h4]
    rfl
  refine ⟨(a / 4).toNNReal, (b / 4).toNNReal, Real.toNNReal_pos.2 (by positivity),
    isWeight_ball_iff.1 hw, ?_, ?_⟩
  · rw [key]
    exact hl
  · rw [key]
    exact hu

/-- Uniform separation in the sense of `Defs` is separation for `dd`. -/
private theorem isUniformlySeparated_iff_sep {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) :
    IsUniformlySeparated 𝔻 Λ ↔ ∃ δ > (0 : ℝ), Sep δ Λ := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, hΛ, fun a ha b hb hab ↦ not_lt.1 fun hlt ↦ ?_⟩
    refine disjoint_left.1 (h ha hb hab) (?_ : b ∈ _) ?_
    · change b ∈ hypDisc 𝔻 a ε
      rw [hypDisc_disc (hΛ ha) hε]
      exact ⟨hΛ hb, hlt⟩
    · change b ∈ hypDisc 𝔻 b ε
      rw [hypDisc_disc (hΛ hb) hε]
      exact ⟨hΛ hb, by rwa [dd_self]⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / 2, by positivity, fun a ha b hb hab ↦ disjoint_left.2 fun w hwa hwb ↦ ?_⟩
    change w ∈ hypDisc 𝔻 a (δ / 2) at hwa
    change w ∈ hypDisc 𝔻 b (δ / 2) at hwb
    rw [hypDisc_disc (hΛ ha) (by positivity)] at hwa
    rw [hypDisc_disc (hΛ hb) (by positivity)] at hwb
    have h1 := dd_triangle (hΛ ha) (hΛ hb) hwa.1
    rw [dd_symm w b] at h1
    linarith [h.2 a ha b hb hab, hwa.2, hwb.2]

/-- **The interpolation theorem in the disc for all `p`** (M13, F1 and F2): a separated set is
interpolating with some constant if and only if its upper density is less than one. -/
theorem disc_interpWith_iff {c C : ℝ≥0} (hc : 0 < c) {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDW c C φ μ) {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : Sep δ Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∃ K, IsInterpWith p φ Λ K) ↔ FRS.upperDensity 𝔻 μ Λ < 1 := by
  have hdef : FRS.upperDensity 𝔻 μ Λ
      = AnalysisToolkit.upperDensity 𝔻 (densityRatio 𝔻 μ Λ) atTop := rfl
  rw [hdef, AnalysisToolkit.upperDensity_lt_iff]
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨η, B, hη, hmain⟩ := discSum_le_of_interp c C hc hδ K
    obtain ⟨R₁, hR₁, hmass⟩ := exists_mass_bounds hc h (2 * max B 0 / η)
    refine ⟨ENNReal.ofReal ((1 + η / 2) / (1 + η)), ?_, ?_⟩
    · rw [ENNReal.ofReal_lt_one, div_lt_one (by positivity)]
      linarith
    filter_upwards [eventually_gt_atTop R₁] with r hr z hz
    have hr1 : 1 < r := hR₁.trans_lt hr
    obtain ⟨F, G, hF, hG, hMF, hF0, hFG, -⟩ := hmass r hr.le z hz
    have h1 := hmain φ μ h Λ hΛ p hp hK z hz r hr1
    rw [densityRatio_disc hΛ.1 hz (by linarith), hG]
    rw [hF] at h1
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h2 : ENNReal.ofReal (1 + η) * discSum r Λ z ≤ ENNReal.ofReal (F + max B 0) := by
      rw [ENNReal.ofReal_add hF0.le (le_max_right _ _)]
      exact h1.trans (by gcongr; exact le_max_left _ _)
    have h3 : F + max B 0 ≤ (1 + η / 2) * G := by
      rw [div_le_iff₀ hη] at hMF
      nlinarith
    have h4 : discSum r Λ z ≤ ENNReal.ofReal (F + max B 0) / ENNReal.ofReal (1 + η) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
    rw [← ENNReal.ofReal_div_of_pos (by positivity)] at h4
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_mul_eq_mul_div]
    gcongr
  · rintro ⟨b, hb, hev⟩
    have hbt : b ≠ ∞ := (hb.trans ENNReal.one_lt_top).ne
    have hb1 : b.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hbt ENNReal.one_ne_top).2 hb
    set ε := (1 - b.toReal) / 3 with hε
    have hε0 : 0 < ε := by
      rw [hε]
      linarith
    obtain ⟨R₀, hR₀⟩ := interp_of_discSum_le c C hc δ (2 * ε) hδ (by positivity)
    obtain ⟨R₁, hR₁, hmass⟩ := exists_mass_bounds hc h (C / Real.pi / ε)
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 hev
    set R := max R₀ (max R₁ R₂)
    have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨K, hK⟩ := hR₀ R (le_max_left _ _)
    refine ⟨K, hK φ μ h Λ hΛ (fun z hz ↦ ?_) p hp⟩
    obtain ⟨F, G, hF, hG, hMF, hF0, hFG, hGF⟩ := hmass R hRR₁ z hz
    have hG0 : 0 < G := hF0.trans_le hFG
    have h1 := hR₂ R ((le_max_right _ _).trans (le_max_right _ _)) z hz
    rw [densityRatio_disc hΛ.1 hz (by linarith), hG,
      ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hG0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_toReal hbt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
    have h2 : 0 ≤ 1 - 2 * ε := by
      have : 0 ≤ b.toReal := ENNReal.toReal_nonneg
      linarith
    rw [hF, ← ENNReal.ofReal_mul h2]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hε0] at hMF
    have hbε : b.toReal = 1 - 3 * ε := by
      rw [hε]
      ring
    have h3 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    have h4 : (0 : ℝ) ≤ C / Real.pi := by positivity
    rw [hbε] at h3 ⊢
    nlinarith

/-- **The interpolation theorem in the disc** (M13, F1 and F2). -/
theorem disc_interpolating_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻)
    (hw : IsWeight 𝔻 φ μ) (hb : HasBoundedLaplacian 𝔻 μ) :
    IsInterpolating 𝔻 φ Λ ↔ IsUniformlySeparated 𝔻 Λ ∧ FRS.upperDensity 𝔻 μ Λ < 1 := by
  obtain ⟨c, C, hc, h⟩ := exists_isDW hw hb
  have hφ := h.weight.continuousOn
  rw [isUniformlySeparated_iff_sep hΛ]
  constructor
  · intro hi
    obtain ⟨K, hK⟩ := exists_isInterpSup hφ hΛ hi
    obtain ⟨δ, hδ, hD⟩ := exists_sep_of_isInterpSup C K
    have hs := hD c φ μ h Λ hΛ hK
    have hK' := (isInterpWith_top_iff hφ (Sep.locFin hδ hs) K).2 hK
    exact ⟨⟨δ, hδ, hs⟩, (disc_interpWith_iff hc h hδ hs le_top).1 ⟨K, hK'⟩⟩
  · rintro ⟨⟨δ, hδ, hs⟩, hD⟩
    obtain ⟨K, hK⟩ := (disc_interpWith_iff hc h hδ hs le_top).2 hD
    intro v hv
    obtain ⟨f, hf, hfv, hfn⟩ := (isInterpWith_top_iff hφ (Sep.locFin hδ hs) K).1 hK v hv
    exact ⟨f, ⟨mdifferentiableOn_iff_differentiableOn.2 hf,
      hfn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)⟩, hfv⟩

/-- Sampling in the sense of `Defs` is sampling with a constant for `p = ∞`. -/
private theorem isSampling_iff_isSampW {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {E : Set ℂ} :
    IsSampling 𝔻 φ E ↔ ∃ K, IsSampW φ E K := by
  refine exists_congr fun K ↦ forall_congr' fun f ↦ ?_
  rw [memP_top_iff hφ, nrm_eq_supNorm, nrm_eq_supNorm, MemA,
    mdifferentiableOn_iff_differentiableOn]

/-- **The sampling theorem in the disc** (M13, F3 and F4). -/
theorem disc_sampling_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {E : Set ℂ} (hE : E ⊆ 𝔻)
    (hw : IsWeight 𝔻 φ μ) (hb : HasBoundedLaplacian 𝔻 μ) :
    IsSampling 𝔻 φ E ↔
      ∃ Λ ⊆ E, IsUniformlySeparated 𝔻 Λ ∧ 1 < FRS.lowerDensity 𝔻 μ Λ := by
  obtain ⟨c, C, hc, h⟩ := exists_isDW hw hb
  have hφ := h.weight.continuousOn
  have hdef : ∀ Λ : Set ℂ, FRS.lowerDensity 𝔻 μ Λ
      = AnalysisToolkit.lowerDensity 𝔻 (densityRatio 𝔻 μ Λ) atTop := fun _ ↦ rfl
  simp only [hdef, AnalysisToolkit.lt_lowerDensity_iff]
  rw [isSampling_iff_isSampW hφ]
  constructor
  · rintro ⟨K, hK⟩
    have hK' : IsSampW φ E (max K 1) := fun f hf ↦
      (hK f hf).trans (by gcongr; exact le_max_left _ _)
    obtain ⟨δ, hδ, η, hη, B, hmain⟩ := exists_sep_discMass_le c C hc (max K 1) (le_max_right _ _)
    obtain ⟨Λ, hΛE, hs, hN⟩ := hmain φ μ h E hE hK'
    refine ⟨Λ, hΛE, (isUniformlySeparated_iff_sep hs.1).2 ⟨δ, hδ, hs⟩, ?_⟩
    -- `t` replaces `1 - η / 9`, to have it positive, and `s` is between `t` and `1`
    set t := max (1 - η / 9) (1 / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht1 : t < 1 := max_lt (by linarith) (by norm_num)
    set s := (1 + t) / 2 with hs'
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by
      rw [hs']
      linarith
    set q := t / s with hq
    have hq0 : 0 < q := div_pos ht0 hs0
    have hq1 : q < 1 := by
      rw [hq, div_lt_one hs0, hs']
      linarith
    obtain ⟨R₁, hR₁, hmass⟩ :=
      exists_mass_bounds hc h ((q * (C / Real.pi) + max B 0) / (1 - q))
    refine ⟨ENNReal.ofReal s⁻¹, ?_, ?_⟩
    · rw [gt_iff_lt, ENNReal.one_lt_ofReal]
      exact (one_lt_inv₀ hs0).2 hs1
    filter_upwards [eventually_ge_atTop R₁] with r hr z hz
    obtain ⟨F, G, hF, hG, hMF, hF0, hFG, hGF⟩ := hmass r hr z hz
    have hG0 : 0 < G := hF0.trans_le hFG
    rw [densityRatio_disc hs.1 hz (by linarith), hG,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hG0).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (inv_nonneg.2 hs0.le)]
    rcases eq_or_ne (discSum r Λ z) ∞ with htop | htop
    · rw [htop]
      exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    set n := (discSum r Λ z).toReal with hn
    have h1 := hN z hz r (hR₁.trans hr)
    rw [hF, ← ENNReal.ofReal_toReal htop, ← hn] at h1
    have h2 : ENNReal.ofReal F ≤ ENNReal.ofReal (t * n + max B 0) := by
      rw [ENNReal.ofReal_add (mul_nonneg ht0.le ENNReal.toReal_nonneg) (le_max_right _ _),
        ENNReal.ofReal_mul ht0.le]
      exact h1.trans (by gcongr <;> exact le_max_left _ _)
    rw [ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg ht0.le ENNReal.toReal_nonneg) (le_max_right _ _))] at h2
    rw [div_le_iff₀ (by linarith)] at hMF
    rw [inv_mul_le_iff₀ hs0]
    have h3 : q * G ≤ q * (F + C / Real.pi) := mul_le_mul_of_nonneg_left hGF hq0.le
    have h4 : q * G ≤ t * n := by linarith
    have h5 : q * G = t * (G / s) := by
      rw [hq]
      ring
    rw [h5] at h4
    have h6 := le_of_mul_le_mul_left h4 ht0
    rwa [div_le_iff₀ hs0, mul_comm n] at h6
  · rintro ⟨Λ, hΛE, hsep, b, hb1, hev⟩
    have hΛ := hΛE.trans hE
    obtain ⟨δ, hδ, hs⟩ := (isUniformlySeparated_iff_sep hΛ).1 hsep
    set β := min b 2
    have hβt : β ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right _ _)
    have hβ1 : 1 < β.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hβt).2
        (lt_min hb1 ENNReal.one_lt_two)
    obtain ⟨R₀, hR₀⟩ := exists_isSampW_of_discSum c C hc hδ (sub_pos.2 hβ1)
    obtain ⟨R₁, hR₁, hmass⟩ := exists_mass_bounds hc h 0
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 hev
    set R := max R₀ (max R₁ R₂)
    have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨K, hK⟩ := hR₀ R (le_max_left _ _)
    have hsamp : IsSampW φ Λ K := by
      refine hK φ μ h Λ hs fun z hz ↦ ?_
      obtain ⟨F, G, hF, hG, -, hF0, hFG, -⟩ := hmass R hRR₁ z hz
      have hG0 : 0 < G := hF0.trans_le hFG
      have h1 := hR₂ R ((le_max_right _ _).trans (le_max_right _ _)) z hz
      rw [densityRatio_disc hΛ hz (by linarith), hG,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hG0).ne')
          (Or.inl ENNReal.ofReal_ne_top)] at h1
      rw [add_sub_cancel, ENNReal.ofReal_toReal hβt, hF]
      exact le_trans (mul_le_mul' (min_le_left _ _) (ENNReal.ofReal_le_ofReal hFG)) h1
    refine ⟨K, fun f hf ↦ (hsamp f hf).trans ?_⟩
    gcongr
    exact biSup_mono fun z hz ↦ hΛE hz

end FRS.Disc
