/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar.Area

/-!
# Areas of hyperbolic discs (blueprint M04, step 8)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)
  (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

section
variable [MeasurableSpace X] [BorelSpace X] {A : Measure X}

omit [T2Space X] hH in
/-- The area of the image of a chart, as an integral of the density. -/
private theorem FiniteSurface.hypArea_image_symm (hA : IsHypArea S.carrier A)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {W : Set ℂ} (hW : MeasurableSet W)
    (ht : W ⊆ e.target) (hS : ∀ z ∈ W, e.symm z ∈ S.carrier) :
    A (e.symm '' W) = ∫⁻ ζ in W, hypDensity S.carrier e (e.symm ζ) ^ 2 := by
  have h1 : e.symm '' W = e.source ∩ e ⁻¹' W := e.symm_image_eq_source_inter_preimage ht
  have h2 : e '' (e.symm '' W ∩ S.carrier) = W := by
    have h3 : e.symm '' W ∩ S.carrier = e.symm '' W :=
      inter_eq_left.2 (image_subset_iff.2 hS)
    rw [h3, image_image]
    exact (image_congr fun z hz ↦ e.right_inv (ht hz)).trans (image_id' W)
  rw [S.hypArea_apply hc hA he (h1 ▸ measurableSet_source_inter_preimage e hW)
    (h1 ▸ inter_subset_left), h2]

/-- Two-sided bounds for the area of the hyperbolic discs around `x`. -/
private def AreaBounds (S : Set X) (A : Measure X) (a C c : ℝ) (x : X) : Prop :=
  (∀ ρ ∈ Ioc (0 : ℝ) 1, A (hypDisc S x ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) ∧
    A (hypDisc S x a) ≤ ENNReal.ofReal C ∧ ENNReal.ofReal c ≤ A (hypDisc S x a)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH [BorelSpace X] in
/-- `AreaBounds` is preserved when the upper constant increases and the lower one decreases. -/
private theorem AreaBounds.mono {S : Set X} {a C C' c c' : ℝ} {x : X}
    (h : AreaBounds S A a C c x) (hC : C ≤ C') (hc : c' ≤ c) : AreaBounds S A a C' c' x :=
  ⟨fun ρ hρ ↦ (h.1 ρ hρ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (sq_nonneg ρ))),
    h.2.1.trans (ENNReal.ofReal_le_ofReal hC), (ENNReal.ofReal_le_ofReal hc).trans h.2.2⟩

/-- There are uniform area bounds on the set `N`. -/
private def HasAreaBounds (S : Set X) (A : Measure X) (a : ℝ) (N : Set X) : Prop :=
  ∃ C : ℝ, ∃ c > (0 : ℝ), ∀ x ∈ N, AreaBounds S A a C c x

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH [BorelSpace X] in
/-- Uniform area bounds pass to unions. -/
private theorem HasAreaBounds.union {S : Set X} {a : ℝ} {N N' : Set X}
    (h : HasAreaBounds S A a N) (h' : HasAreaBounds S A a N') :
    HasAreaBounds S A a (N ∪ N') := by
  obtain ⟨C, c, hc, h⟩ := h
  obtain ⟨C', c', hc', h'⟩ := h'
  refine ⟨max C C', min c c', lt_min hc hc', fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · exact (h x hx).mono (le_max_left _ _) (min_le_left _ _)
  · exact (h' x hx).mono (le_max_right _ _) (min_le_right _ _)

/-- Uniform area bounds near an end. -/
private theorem FiniteSurface.areaBounds_end (hA : IsHypArea S.carrier A) (i : Fin S.numEnds)
    {a : ℝ} (ha : 0 < a) :
    ∃ t ∈ Ioo (S.inner i) 1, HasAreaBounds S.carrier A a (S.funnel i t) := by
  have := S.inner_pos i
  have hi1 := S.inner_lt_one i
  set s := (1 + S.inner i) / 2 with hs
  have hsm : s ∈ Ioo (S.inner i) 1 := ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hR : (0 : ℝ) < max a 1 := lt_max_of_lt_left ha
  obtain ⟨t, ht, h⟩ := S.hypDisc_collar hH i hR one_pos hsm.2
  obtain ⟨B, hB1, hlo, hup⟩ := S.area_collar hc hH hA i hsm
  have hB0 : B ≠ 0 := (zero_lt_one.trans_le hB1).ne'
  -- the bounds for one disc
  have key : ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc (0 : ℝ) (max a 1),
      A (hypDisc S.carrier x r) ≤ ENNReal.ofReal (B * 4 * Real.pi * Real.sinh r ^ 2) ∧
      ENNReal.ofReal ((B : ℝ)⁻¹ * 4 * Real.pi * Real.sinh (r / 4) ^ 2)
        ≤ A (hypDisc S.carrier x r) := by
    intro x hx r hr
    obtain ⟨h1, h2, h3, -⟩ := h x hx r hr
    set D := hypDisc S.carrier x r
    set ψ := S.collar i
    have hDo : IsOpen D := isOpen_hypDisc S.isOpen_carrier hH x r
    have hDs : D ⊆ ψ.source := fun y hy ↦ (h1 hy).1
    have hIm : MeasurableSet (ψ '' D) := measurableSet_image_chart ψ hDo.measurableSet hDs
    have hmap : (A.restrict (S.funnel i s)).map ψ (ψ '' D) = A D := by
      have hfo : MeasurableSet (S.funnel i s) := (FiniteSurface.isOpen_funnel s).measurableSet
      have hm : AEMeasurable ψ (A.restrict (S.funnel i s)) :=
        (ψ.continuousOn.mono fun _ (hx : _ ∈ S.funnel i s) ↦ hx.1).aemeasurable hfo
      rw [Measure.map_apply_of_aemeasurable hm hIm, Measure.restrict_apply' hfo]
      congr 1
      ext y
      constructor
      · rintro ⟨⟨z, hz, hzy⟩, hy⟩
        exact ψ.injOn (hDs hz) hy.1 hzy ▸ hz
      · exact fun hy ↦ ⟨mem_image_of_mem ψ hy, h1 hy⟩
    have hx1 : ‖ψ x‖ < 1 := hx.2.2
    have hball : ∀ u : ℝ, 0 ≤ u →
        areaDisc {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w (ψ x) < u}
          = ENNReal.ofReal (4 * Real.pi * Real.sinh u ^ 2) := fun u hu ↦ by
      rw [areaDisc, smul_apply, hyperbolicArea_setOf_hyperbolicDist_lt hx1 hu,
        ENNReal.smul_def, smul_eq_mul, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    constructor
    · have hsub : ψ '' D ⊆ {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w (ψ x) < r} := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := h3 hw
        refine ⟨mem_ball_zero_iff.2 hw1, ?_⟩
        rw [hyperbolicDist_comm]
        rw [one_add_one_eq_two] at hw2
        linarith
      rw [← hmap]
      refine (hup (ψ '' D)).trans ?_
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      refine (mul_le_mul_right ((Measure.restrict_apply_le _ _).trans
        ((measure_mono hsub).trans_eq (hball r hr.1.le))) _).trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul B.coe_nonneg]
      congr 1
      ring
    · have hsub : {w ∈ ball (0 : ℂ) 1 | hyperbolicDist w (ψ x) < r / 4} ⊆ ψ '' D := by
        intro w hw
        refine h2 ⟨mem_ball_zero_iff.1 hw.1, ?_⟩
        rw [hyperbolicDist_comm, one_add_one_eq_two]
        have := hw.2
        linarith
      have hsub' : ψ '' D ⊆ {ζ : ℂ | s < ‖ζ‖} := by
        rintro _ ⟨y, hy, rfl⟩
        exact (h1 hy).2.1
      rw [← hmap]
      refine le_trans ?_ (hlo (ψ '' D))
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_eq_self _ hsub']
      refine le_trans ?_ (mul_le_mul_right (measure_mono hsub) _)
      rw [hball _ (by linarith [hr.1]), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
        ← ENNReal.ofReal_mul (inv_nonneg.2 B.coe_nonneg)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
  set C := max (B * 4 * Real.pi * 4) (B * 4 * Real.pi * Real.sinh a ^ 2)
  have : (0 : ℝ) < B := NNReal.coe_pos.2 (pos_of_ne_zero hB0)
  have : 0 < Real.sinh (a / 4) := Real.sinh_pos_iff.2 (by positivity)
  refine ⟨t, ht, C, (B : ℝ)⁻¹ * 4 * Real.pi * Real.sinh (a / 4) ^ 2, by positivity,
    fun x hx ↦ ⟨fun ρ hρ ↦ ?_, ?_, ?_⟩⟩
  · refine (key x hx ρ ⟨hρ.1, hρ.2.trans (le_max_right _ _)⟩).1.trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.sinh ρ ≤ 2 * ρ := by
      have h2 := Real.abs_exp_sub_one_le (x := ρ) (by rw [abs_of_pos hρ.1]; exact hρ.2)
      have h3 := Real.abs_exp_sub_one_le (x := -ρ) (by rw [abs_neg, abs_of_pos hρ.1]; exact hρ.2)
      rw [abs_of_pos hρ.1] at h2
      rw [abs_neg, abs_of_pos hρ.1] at h3
      rw [Real.sinh_eq]
      linarith [le_abs_self (Real.exp ρ - 1), neg_abs_le (Real.exp (-ρ) - 1)]
    have h4 : Real.sinh ρ ^ 2 ≤ 4 * ρ ^ 2 := by
      have h5 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 hρ.1.le) h1 2
      linarith
    calc B * 4 * Real.pi * Real.sinh ρ ^ 2 ≤ B * 4 * Real.pi * (4 * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = B * 4 * Real.pi * 4 * ρ ^ 2 := by ring
      _ ≤ C * ρ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ)
  · exact (key x hx a ⟨ha, le_max_left _ _⟩).1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · exact (key x hx a ⟨ha, le_max_left _ _⟩).2

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH S [MeasurableSpace X]
  [BorelSpace X] in
/-- The image of a closed disc under the inverse of a chart is compact. -/
private theorem isCompact_image_symm_closedBall {e : OpenPartialHomeomorph X ℂ} {a : ℂ} {r : ℝ}
    (h : closedBall a r ⊆ e.target) : IsCompact (e.symm '' closedBall a r) :=
  (ProperSpace.isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono h)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH S [MeasurableSpace X]
  [BorelSpace X] in
/-- The image of a closed disc under the inverse of a chart is a neighbourhood of the point
at the centre. -/
private theorem image_closedBall_mem_nhds {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hpe : p ∈ e.source) {r : ℝ} (hr : 0 < r) : e.symm '' closedBall (e p) r ∈ 𝓝 p := by
  have h : e.source ∩ e ⁻¹' ball (e p) r ∈ 𝓝 p :=
    inter_mem (e.open_source.mem_nhds hpe)
      ((e.continuousAt hpe).preimage_mem_nhds (ball_mem_nhds _ hr))
  exact mem_of_superset h fun x hx ↦ ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩

/-- Compact subsets of the surface have finite area. -/
private theorem FiniteSurface.hypArea_lt_top (hA : IsHypArea S.carrier A) {K : Set X}
    (hK : IsCompact K) (hKS : K ⊆ S.carrier) : A K < ∞ := by
  refine hK.measure_lt_top_of_nhdsWithin fun p hp ↦ ?_
  set e := chartAt ℂ p
  have hec : e ∈ charts X := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  have hW : e.target ∩ e.symm ⁻¹' S.carrier ∈ 𝓝 (e p) := by
    refine (e.isOpen_inter_preimage_symm S.isOpen_carrier).mem_nhds ⟨e.map_source hpe, ?_⟩
    rw [mem_preimage, e.left_inv hpe]
    exact hKS hp
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hW
  set W := closedBall (e p) r
  have hWt : W ⊆ e.target := hball.trans inter_subset_left
  have hN : IsCompact (e.symm '' W) := isCompact_image_symm_closedBall hWt
  obtain ⟨m, -, M, -, hb⟩ := exists_hypDensity_bounds S.isOpen_carrier hH hec hN
    (image_subset_iff.2 fun z hz ↦ ⟨(hball hz).2, e.map_target (hWt hz)⟩)
  refine ⟨e.symm '' W, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · exact image_closedBall_mem_nhds hpe hr
  · rw [S.hypArea_image_symm hc hA hec measurableSet_closedBall hWt fun z hz ↦ (hball hz).2]
    refine (setLIntegral_mono measurable_const fun z hz ↦
      pow_le_pow_left₀ zero_le (hb _ (mem_image_of_mem _ hz)).2 2).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      measure_closedBall_lt_top

omit [T2Space X] hH in
/-- The area of the image of a closed disc is bounded by the bound of the density. -/
private theorem FiniteSurface.hypArea_image_closedBall_le (hA : IsHypArea S.carrier A)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {a : ℂ} {ρ M : ℝ}
    (ht : closedBall a ρ ⊆ e.target ∩ e.symm ⁻¹' S.carrier) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hb : ∀ z ∈ closedBall a ρ, hypDensity S.carrier e (e.symm z) ≤ ENNReal.ofReal M) :
    A (e.symm '' closedBall a ρ) ≤ ENNReal.ofReal (M ^ 2 * (ρ ^ 2 * Real.pi)) := by
  rw [S.hypArea_image_symm hc hA he measurableSet_closedBall
    (ht.trans inter_subset_left) fun z hz ↦ (ht hz).2]
  refine (setLIntegral_mono measurable_const fun z hz ↦
    pow_le_pow_left₀ zero_le (hb z hz) 2).trans ?_
  rw [setLIntegral_const, Complex.volume_closedBall, ← ENNReal.ofReal_pow hM,
    ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

omit [T2Space X] hH in
/-- The area of the image of a disc is bounded below by the lower bound of the density. -/
private theorem FiniteSurface.le_hypArea_image_ball (hA : IsHypArea S.carrier A)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {a : ℂ} {ρ : ℝ} {m : ℝ≥0∞}
    (ht : ball a ρ ⊆ e.target ∩ e.symm ⁻¹' S.carrier)
    (hb : ∀ z ∈ ball a ρ, m ≤ hypDensity S.carrier e (e.symm z)) :
    m ^ 2 * volume (ball (0 : ℂ) ρ) ≤ A (e.symm '' ball a ρ) := by
  rw [S.hypArea_image_symm hc hA he measurableSet_ball
    (ht.trans inter_subset_left) fun z hz ↦ (ht hz).2]
  refine le_trans ?_ (setLIntegral_mono' measurableSet_ball fun z hz ↦
    pow_le_pow_left₀ zero_le (hb z hz) 2)
  rw [setLIntegral_const, Complex.volume_ball, Complex.volume_ball]

/-- Uniform area bounds near a point of the surface. -/
private theorem FiniteSurface.areaBounds_local (hA : IsHypArea S.carrier A) {a : ℝ} (ha : 0 < a)
    {p : X} (hp : p ∈ S.carrier) : ∃ N ∈ 𝓝 p, HasAreaBounds S.carrier A a N := by
  set e := chartAt ℂ p
  have hec : e ∈ charts X := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  have hW : e.target ∩ e.symm ⁻¹' S.carrier ∈ 𝓝 (e p) := by
    refine (e.isOpen_inter_preimage_symm S.isOpen_carrier).mem_nhds ⟨e.map_source hpe, ?_⟩
    rwa [mem_preimage, e.left_inv hpe]
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 hW
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have h2r : closedBall (e p) (2 * r) ⊆ e.target ∩ e.symm ⁻¹' S.carrier := by
    rwa [hr, mul_div_cancel₀ ρ two_ne_zero]
  have hrr : closedBall (e p) r ⊆ closedBall (e p) (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  set N := e.symm '' closedBall (e p) (2 * r)
  set L := e.symm '' closedBall (e p) r
  have hNc : IsCompact N := isCompact_image_symm_closedBall (h2r.trans inter_subset_left)
  have hLc : IsCompact L :=
    isCompact_image_symm_closedBall (hrr.trans (h2r.trans inter_subset_left))
  have hNS : N ⊆ S.carrier ∩ e.source :=
    image_subset_iff.2 fun z hz ↦ ⟨(h2r hz).2, e.map_target (h2r hz).1⟩
  have hLS : L ⊆ S.carrier ∩ e.source := (image_mono hrr).trans hNS
  obtain ⟨m, hm, M, hM, hb⟩ := exists_hypDensity_bounds S.isOpen_carrier hH hec hNc hNS
  obtain ⟨a', ha', A', hA', δ, hδ, hcomp⟩ :=
    exists_uniform_comparison S.isOpen_carrier hH hec hLc hLS
  obtain ⟨K, hKS, hK, hKd⟩ := S.exists_isCompact_iUnion_hypDisc hc hH hLc
    (hLS.trans inter_subset_left) (max a 1)
  have hKtop : A K ≠ ∞ := (S.hypArea_lt_top hc hH hA hK hKS).ne
  set δ₀ := min δ (a' * r)
  have hδ₀0 : 0 < δ₀ := lt_min hδ (by positivity)
  set σ := min r (min (δ / 2) (a / (2 * A')))
  have hσ0 : 0 < σ := lt_min hr0 (lt_min (by positivity) (by positivity))
  have hσr : σ ≤ r := min_le_left _ _
  have hσδ : σ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσa : A' * σ < a := by
    have h1 : σ ≤ a / (2 * A') := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).1 h1]
  set C := max (max (M ^ 2 * Real.pi / a' ^ 2) ((A K).toReal / δ₀ ^ 2)) (A K).toReal
  have hAK : A K = ENNReal.ofReal (A K).toReal := (ENNReal.ofReal_toReal hKtop).symm
  have hbig : ∀ u, δ₀ < u → A K ≤ ENNReal.ofReal (C * u ^ 2) := fun u hu ↦ by
    refine hAK.le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← div_mul_cancel₀ (A K).toReal (pow_ne_zero 2 hδ₀0.ne')]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (pow_le_pow_left₀ hδ₀0.le hu.le 2) (sq_nonneg _)
      (le_max_of_le_right ENNReal.toReal_nonneg)
  have hmem : ∀ x ∈ L, x ∈ e.source ∧ dist (e x) (e p) ≤ r := fun x hx ↦ by
    refine ⟨(hLS hx).2, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [e.right_inv (h2r (hrr hz)).1]
  refine ⟨L, image_closedBall_mem_nhds hpe hr0, C,
    (ENNReal.ofReal m ^ 2 * volume (ball (0 : ℂ) σ)).toReal, ?_,
    fun x hx ↦ ?_⟩
  · refine ENNReal.toReal_pos (mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hm).ne')
      (measure_ball_pos volume _ hσ0).ne') ?_
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
  have hxp := hmem x hx
  have hK1 : ∀ u ≤ max a 1, hypDisc S.carrier x u ⊆ K := fun u hu y hy ↦
    hKd x hx ⟨hy.1, hy.2.trans_le (ENNReal.ofReal_le_ofReal hu)⟩
  refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
  · rcases le_or_gt u δ₀ with huδ | huδ
    · have hur : u / a' ≤ r := (div_le_iff₀' ha').2 (huδ.trans (min_le_right _ _))
      have hsub : closedBall (e x) (u / a') ⊆ closedBall (e p) (2 * r) := fun z hz ↦ by
        rw [mem_closedBall] at hz ⊢
        linarith [dist_triangle z (e x) (e p), hxp.2]
      have hD : hypDisc S.carrier x u ⊆ e.symm '' closedBall (e x) (u / a') := by
        intro y hy
        have h := (hcomp x hx).2 y (hy.2.trans_le
          (ENNReal.ofReal_le_ofReal (huδ.trans (min_le_left _ _))))
        refine ⟨e y, ?_, e.left_inv h.1.2⟩
        have h1 := (ENNReal.ofReal_lt_ofReal_iff hu.1).1 (h.2.trans_lt hy.2)
        rw [mem_closedBall, dist_comm, dist_eq_norm, le_div_iff₀ ha', mul_comm]
        exact h1.le
      refine (measure_mono hD).trans ?_
      refine (S.hypArea_image_closedBall_le hc hA hec (hsub.trans h2r) hM.le
        (div_nonneg hu.1.le ha'.le)
        fun z hz ↦ (hb _ (mem_image_of_mem _ (hsub hz))).2).trans (ENNReal.ofReal_le_ofReal ?_)
      calc M ^ 2 * ((u / a') ^ 2 * Real.pi) = M ^ 2 * Real.pi / a' ^ 2 * u ^ 2 := by ring
        _ ≤ C * u ^ 2 := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg u)
    · exact (measure_mono (hK1 u (hu.2.trans (le_max_right _ _)))).trans (hbig u huδ)
  · refine (measure_mono (hK1 a (le_max_left _ _))).trans ?_
    rw [hAK]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · have hsub : ball (e x) σ ⊆ closedBall (e p) (2 * r) := fun z hz ↦ by
      rw [mem_ball] at hz
      rw [mem_closedBall]
      linarith [dist_triangle z (e x) (e p), hxp.2]
    have hD : e.symm '' ball (e x) σ ⊆ hypDisc S.carrier x a := by
      rintro _ ⟨z, hz, rfl⟩
      have hzt := (h2r (hsub hz)).1
      have hzn : ‖e x - e (e.symm z)‖ < σ := by
        rwa [e.right_inv hzt, ← dist_eq_norm, dist_comm]
      have h := (hcomp x hx).1 (e.symm z) (e.map_target hzt)
        (hzn.trans_le (hσδ.trans (by linarith)))
      refine ⟨h.1, h.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ha).2 ?_)⟩
      exact (mul_le_mul_of_nonneg_left hzn.le hA'.le).trans_lt hσa
    refine ENNReal.ofReal_toReal_le.trans (le_trans ?_ (measure_mono hD))
    exact S.le_hypArea_image_ball hc hA hec (hsub.trans h2r)
      fun z hz ↦ (hb _ (mem_image_of_mem _ (hsub hz))).1

/-- **Areas of hyperbolic discs**: quadratic upper bound for small radii, and uniform bounds
from above and below for a fixed radius. -/
theorem FiniteSurface.area_hypDisc (hA : IsHypArea S.carrier A) {a : ℝ} (ha : 0 < a) :
    (∃ C : NNReal, ∀ z ∈ S.carrier, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      A (hypDisc S.carrier z ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) ∧
    (∃ C : NNReal, ∀ z ∈ S.carrier, A (hypDisc S.carrier z a) ≤ C) ∧
      ∃ c : NNReal, 0 < c ∧ ∀ z ∈ S.carrier, c ≤ A (hypDisc S.carrier z a) := by
  choose t ht h using fun i ↦ S.areaBounds_end hc hH hA i ha
  obtain ⟨s, hs1, -, hs⟩ := exists_lt_one_forall_lt (fun i ↦ (ht i).2) zero_lt_one
  have hcore : IsCompact (S.core s) :=
    S.isCompact_core hc hs1
  have h0 : HasAreaBounds S.carrier A a ∅ := ⟨0, 1, one_pos, by simp⟩
  have hsub : ∀ N N' : Set X, N ⊆ N' → HasAreaBounds S.carrier A a N' →
      HasAreaBounds S.carrier A a N := fun N N' hNN ⟨C, c, hc, h⟩ ↦
    ⟨C, c, hc, fun x hx ↦ h x (hNN hx)⟩
  have hK : HasAreaBounds S.carrier A a (S.core s) := by
    refine hcore.induction_on (p := HasAreaBounds S.carrier A a) h0
      (fun N N' ↦ hsub N N') (fun N N' h h' ↦ h.union h') fun p hp ↦ ?_
    obtain ⟨N, hN, h⟩ := S.areaBounds_local hc hH hA ha hp.1
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩
  have hF : ∀ J : Finset (Fin S.numEnds),
      HasAreaBounds S.carrier A a (⋃ i ∈ J, S.funnel i (t i)) := by
    intro J
    induction J using Finset.induction with
    | empty => simpa using h0
    | insert j J _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h j).union ih
  obtain ⟨C, c, hc0, hall⟩ := hsub S.carrier _ (fun x hx ↦ by
    by_cases hxc : x ∈ S.core s
    · exact Or.inl hxc
    have hxf : x ∈ ⋃ i, S.funnel i s := by
      by_contra h'
      exact hxc ⟨hx, h'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxf
    exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i,
      FiniteSurface.funnel_anti (hs i).le hi⟩)) (hK.union (hF Finset.univ))
  have hC : ∀ u : ℝ, 0 ≤ u → ENNReal.ofReal (C * u) ≤ ENNReal.ofReal (C.toNNReal * u) :=
    fun u hu ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) hu)
  refine ⟨⟨C.toNNReal, fun z hz ρ hρ ↦ ((hall z hz).1 ρ hρ).trans (hC _ (sq_nonneg ρ))⟩,
    ⟨C.toNNReal, fun z hz ↦ (hall z hz).2.1⟩,
    c.toNNReal, Real.toNNReal_pos.2 hc0, fun z hz ↦ (hall z hz).2.2⟩

end
end Collar

end FRS
