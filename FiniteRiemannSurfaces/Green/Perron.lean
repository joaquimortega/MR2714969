/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Green.Subharmonic
public import TauCeti.Analysis.PDE.Harnack.Convergence
public import TauCeti.Analysis.PDE.Harnack.StrongPrinciple
public import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# The Perron family of the Green function (blueprint M05, sections 4-6)

First properties of the family, comparison with harmonic majorants, finiteness of the supremum and
harmonicity of the Green function off the pole.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti InnerProductSpace
open scoped Manifold

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The logarithm of the distance to the pole in the chart at the pole tends to `-∞`. -/
theorem tendsto_log_norm_chart (z : X) :
    Tendsto (fun x ↦ Real.log ‖chartAt ℂ z x - chartAt ℂ z z‖) (𝓝[≠] z) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : ContinuousAt (fun x ↦ ‖chartAt ℂ z x - chartAt ℂ z z‖) z :=
      (((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).sub continuousAt_const).norm
    have := h.tendsto
    rw [sub_self, norm_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have : (chartAt ℂ z).source ∈ 𝓝 z :=
      (chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with x hx hxz
    rw [mem_Ioi, norm_pos_iff, sub_ne_zero]
    exact fun h ↦ hxz ((chartAt ℂ z).injOn hx (mem_chart_source ℂ z) h)

/-- The zero function belongs to the Perron family. -/
theorem zero_mem_perronFamily (V : Set X) (z : X) : (fun _ ↦ 0) ∈ perronFamily V z := by
  refine ⟨⟨continuousOn_const, fun x _ ↦ .of_forall fun r ↦
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ le_rfl⟩,
    ⟨∅, empty_subset _, isCompact_empty, fun _ _ ↦ rfl⟩, 0, ?_⟩
  filter_upwards [(tendsto_log_norm_chart z).eventually (eventually_le_atBot 0)] with x hx
  rwa [zero_add]

/-- The Perron family is not empty. -/
instance nonempty_perronFamily (V : Set X) (z : X) : Nonempty (perronFamily V z) :=
  ⟨⟨_, zero_mem_perronFamily V z⟩⟩

/-- The Green function vanishes outside the open set. -/
theorem green_eq_zero {V : Set X} {z w : X} (hw : w ∉ V) : green V z w = 0 := by
  have h : ∀ v : perronFamily V z, v.val w = 0 := fun v ↦ by
    obtain ⟨K, hKV, -, hK⟩ := v.property.2.1
    exact hK w fun h ↦ hw (hKV h)
  simp only [green, h, ciSup_const]

/-- The value of the Green function at the pole is zero, since the supremum is infinite. -/
theorem green_self {V : Set X} {z : X} (hz : z ∈ V) : green V z z = 0 := by
  refine Real.iSup_of_not_bddAbove fun ⟨C, hC⟩ ↦ ?_
  classical
  let v : X → ℝ := fun x ↦ if x = z then |C| + 1 else 0
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ by simp only [v]; split_ifs <;> positivity
  have hvz : ∀ x, x ≠ z → v x = 0 := fun x hx ↦ by simp [v, hx]
  have hv : v ∈ perronFamily V z := by
    refine ⟨⟨continuousOn_const.congr fun x hx ↦ hvz x hx.2, fun x hx ↦ .of_forall fun r ↦ ?_⟩,
      ⟨{z}, singleton_subset_iff.2 hz, isCompact_singleton, hvz⟩, 0, ?_⟩
    · rw [hvz x hx.2]
      exact Real.circleAverage_nonneg_of_nonneg fun y _ ↦ hv0 _
    · filter_upwards [(tendsto_log_norm_chart z).eventually (eventually_le_atBot 0),
        self_mem_nhdsWithin] with x hx hxz
      rwa [hvz x hxz, zero_add]
  have := hC ⟨⟨v, hv⟩, rfl⟩
  simp only [v, ite_true] at this
  linarith [le_abs_self C]

/-- The maximum of two members of the Perron family belongs to it. -/
theorem max_mem_perronFamily [T2Space X] {V : Set X} (hV : IsOpen V) {z : X} {v v' : X → ℝ}
    (hv : v ∈ perronFamily V z) (hv' : v' ∈ perronFamily V z) :
    (fun x ↦ max (v x) (v' x)) ∈ perronFamily V z := by
  obtain ⟨h1, ⟨K, hKV, hK, hK0⟩, C, hC⟩ := hv
  obtain ⟨h1', ⟨K', hKV', hK', hK0'⟩, C', hC'⟩ := hv'
  refine ⟨h1.max h1' (hV.sdiff isClosed_singleton),
    ⟨K ∪ K', union_subset hKV hKV', hK.union hK', fun x hx ↦ ?_⟩, max C C', ?_⟩
  · change max (v x) (v' x) = 0
    rw [hK0 x fun h ↦ hx (Or.inl h), hK0' x fun h ↦ hx (Or.inr h), max_self]
  · filter_upwards [hC, hC'] with x hx hx'
    rw [← max_add_add_right]
    exact max_le_max hx hx'

/-- Members of the Perron family are subharmonic everywhere off the pole. -/
theorem isSubharmonicOn_compl_of_mem [T2Space X] {V : Set X} (hV : IsOpen V) {z : X}
    {v : X → ℝ} (hv : v ∈ perronFamily V z) : IsSubharmonicOn v {z}ᶜ := by
  obtain ⟨h1, ⟨K, hKV, hK, hK0⟩, -⟩ := hv
  refine isSubharmonicOn_of_locally fun x _ ↦ ?_
  by_cases hxV : x ∈ V
  · exact ⟨V, hV, hxV, h1.mono fun y hy ↦ ⟨hy.2, hy.1⟩⟩
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, fun h ↦ hxV (hKV h), ?_⟩
  have h0 : IsSubharmonicOn (fun _ : X ↦ (0 : ℝ)) ({z}ᶜ ∩ Kᶜ) :=
    ⟨continuousOn_const, fun _ _ ↦ .of_forall fun r ↦
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ le_rfl⟩
  exact h0.congr (isOpen_compl_singleton.inter hK.isClosed.isOpen_compl) fun y hy ↦ hK0 y hy.2

/-- The Perron family grows with the open set. -/
theorem perronFamily_subset [T2Space X] {V V' : Set X} (hV : IsOpen V) (h : V ⊆ V') (z : X) :
    perronFamily V z ⊆ perronFamily V' z := fun _ hv ↦
  ⟨(isSubharmonicOn_compl_of_mem hV hv).mono fun _ hx ↦ hx.2,
    let ⟨K, hKV, hK, hK0⟩ := hv.2.1
    ⟨K, hKV.trans h, hK, hK0⟩, hv.2.2⟩

/-- The Poisson modification of a member, on a disc away from the pole, is a member. -/
theorem poissonMod_mem_perronFamily [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) {z : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) {c : ℂ} {r : ℝ} (hr : 0 < r) (hb : closedBall c r ⊆ e.target)
    (hB : e.symm '' closedBall c r ⊆ V \ {z}) {v : X → ℝ} (hv : v ∈ perronFamily V z) :
    poissonMod e c r v ∈ perronFamily V z := by
  obtain ⟨h1, ⟨K, hKV, hK, hK0⟩, C, hC⟩ := hv
  refine ⟨h1.poissonMod he hr hb (hV.sdiff isClosed_singleton) hB,
    ⟨K ∪ e.symm '' closedBall c r, union_subset hKV (hB.trans sdiff_subset),
      hK.union (isCompact_chart_closedBall hb), fun x hx ↦ ?_⟩, C, ?_⟩
  · rw [poissonMod_of_notMem hb fun h ↦ hx (Or.inr h)]
    exact hK0 x fun h ↦ hx (Or.inl h)
  · have : (e.symm '' closedBall c r)ᶜ ∈ 𝓝 z :=
      (isCompact_chart_closedBall hb).isClosed.isOpen_compl.mem_nhds fun h ↦ (hB h).2 rfl
    filter_upwards [hC, nhdsWithin_le_nhds this] with x hx hx'
    rwa [poissonMod_of_notMem hb hx']

/-- A member is at most a harmonic majorant. -/
theorem le_of_mem_perronFamily [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) {z : X} {Φ : X → ℝ}
    (hΦ : IsHarmonicOn Φ (V \ {z})) (h0 : ∀ x ∈ V \ {z}, 0 ≤ Φ x) {c : ℝ}
    (hc : ∀ᶠ x in 𝓝[≠] z, c ≤ Φ x + Real.log ‖chartAt ℂ z x - chartAt ℂ z z‖)
    {v : X → ℝ} (hv : v ∈ perronFamily V z) {x : X} (hx : x ∈ V \ {z}) : v x ≤ Φ x := by
  obtain ⟨h1, ⟨K, hKV, hK, hK0⟩, C, hC⟩ := hv
  have key : ∀ η > (0 : ℝ), v x - (1 + η) * Φ x ≤ 0 := by
    intro η hη
    have hW : IsOpen (V \ {z}) := hV.sdiff isClosed_singleton
    have hΨ : IsSubharmonicOn (fun y ↦ v y + -((1 + η) * Φ y)) (V \ {z}) := by
      refine h1.add (IsHarmonicOn.isSubharmonicOn fun e he ζ hζ ↦ ?_) hW
      exact ((hΦ e he ζ hζ).const_smul (c := 1 + η)).neg
    have hnear : ∀ᶠ y in 𝓝[≠] z, v y - (1 + η) * Φ y ≤ 0 := by
      have hL := tendsto_log_norm_chart z
      filter_upwards [hC, hc,
        hL.eventually (eventually_le_atBot (-(C - (1 + η) * c) / η))] with y hy1 hy2 hy3
      have h3 := mul_le_mul_of_nonneg_left hy3 hη.le
      rw [mul_div_cancel₀ _ hη.ne'] at h3
      have h4 := mul_le_mul_of_nonneg_left hy2 (show (0 : ℝ) ≤ 1 + η by linarith)
      linarith
    obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
    rw [sub_eq_add_neg]
    refine hΨ.le_of_compact hW (fun h ↦ (h ▸ mem_univ z : z ∈ V \ {z}).2 rfl)
      (fun m' hm' ↦ ⟨K \ N, ?_, hK.diff hNo, fun y hy ↦ ?_⟩) hx
    · exact fun y hy ↦ ⟨hKV hy.1, fun h ↦ hy.2 (h ▸ hzN)⟩
    · refine le_trans ?_ hm'.le
      rw [← sub_eq_add_neg]
      by_cases hyN : y ∈ N
      · exact hN y hyN hy.1.2
      rw [hK0 y fun h ↦ hy.2 ⟨h, hyN⟩, zero_sub, neg_nonpos]
      exact mul_nonneg (by linarith) (h0 y hy.1)
  by_contra! hlt
  have hΦx := h0 x hx
  set d := v x - Φ x
  have := key (d / (2 * (Φ x + 1))) (by positivity)
  have h2 : d / (2 * (Φ x + 1)) * Φ x ≤ d / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `g` is the smallest positive superharmonic function with a pole at `z`. -/
theorem green_le_of [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) {z : X}
    {Φ : X → ℝ} (hΦ : IsHarmonicOn Φ (V \ {z})) (h0 : ∀ x ∈ V \ {z}, 0 ≤ Φ x)
    {c : ℝ} (hc : ∀ᶠ x in 𝓝[≠] z, c ≤ Φ x + Real.log ‖chartAt ℂ z x - chartAt ℂ z z‖) :
    ∀ x ∈ V \ {z}, green V z x ≤ Φ x := fun _ hx ↦
  ciSup_le fun v ↦ le_of_mem_perronFamily hV hΦ h0 hc v.property hx

/-- The logarithm of the modulus of a holomorphic function is harmonic off the zeros. -/
theorem isHarmonicOn_log_norm {F : X → ℂ} {U : Set X}
    (hU : IsOpen U) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F U) (h0 : ∀ x ∈ U, F x ≠ 0) :
    IsHarmonicOn (fun x ↦ Real.log ‖F x‖) U := fun e he _ hζ ↦
  have ha : AnalyticAt ℂ (F ∘ e.symm) _ :=
    DifferentiableOn.analyticAt (s := e.target ∩ e.symm ⁻¹' U)
      (fun _ hw ↦ (differentiableAt_comp_symm he hU hF hw.1 hw.2).differentiableWithinAt)
      ((e.isOpen_inter_preimage_symm hU).mem_nhds hζ)
  ha.harmonicAt_log_norm (h0 _ hζ.2)

/-- The comparison of a member with `log (N / ‖F‖)`, where `F` is holomorphic, bounded by `N` and
vanishes at the pole. -/
theorem le_log_div_of_mem [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) {z : X} (hz : z ∈ V) {F : X → ℂ}
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V) (hFz : F z = 0) {N : ℝ} (hN : 0 < N)
    (hFN : ∀ x ∈ V, ‖F x‖ ≤ N) {v : X → ℝ} (hv : v ∈ perronFamily V z) {x : X} (hx : x ∈ V)
    (hFx : F x ≠ 0) : v x ≤ Real.log (N / ‖F x‖) := by
  obtain ⟨h1, ⟨K, hKV, hK, hK0⟩, C, hC⟩ := hv
  set W : Set X := V ∩ F ⁻¹' {0}ᶜ
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have hzW : z ∉ W := fun h ↦ h.2 hFz
  have hWV : W ⊆ V \ {z} := fun y hy ↦ ⟨hy.1, fun h ↦ hzW (h ▸ hy)⟩
  have hΦ0 : ∀ y ∈ W, 0 ≤ Real.log (N / ‖F y‖) := fun y hy ↦
    Real.log_nonneg ((one_le_div (norm_pos_iff.2 hy.2)).2 (hFN y hy.1))
  -- near the pole, `F` is at most a constant times the distance to the pole
  obtain ⟨C₁, hC₁, hFC⟩ : ∃ C₁ > 0, ∀ᶠ y in 𝓝 z,
      ‖F y‖ ≤ C₁ * ‖chartAt ℂ z y - chartAt ℂ z z‖ := by
    have ha := differentiableAt_comp_symm (chartAt_mem_charts z) hV hF (mem_chart_target ℂ z)
      (by rwa [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)])
    obtain ⟨C₁, hC₁, h⟩ := ha.hasDerivAt.isBigO_sub.exists_pos
    refine ⟨C₁, hC₁, ?_⟩
    have := ((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).eventually h.bound
    filter_upwards [this,
      (chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)] with y hy hys
    simpa only [Function.comp_apply, (chartAt ℂ z).left_inv hys,
      (chartAt ℂ z).left_inv (mem_chart_source ℂ z), hFz, sub_zero] using hy
  have key : ∀ η > (0 : ℝ), v x - (1 + η) * Real.log (N / ‖F x‖) ≤ 0 := by
    intro η hη
    have hΨ : IsSubharmonicOn (fun y ↦ v y + -((1 + η) * Real.log (N / ‖F y‖))) W := by
      refine (h1.mono hWV).add (IsHarmonicOn.isSubharmonicOn fun e he ζ hζ ↦ ?_) hW
      have hlog := isHarmonicOn_log_norm hW (hF.mono inter_subset_left) (fun y hy ↦ hy.2)
        e he ζ hζ
      have h2 := (((harmonicAt_const (Real.log N) (x := ζ)).sub hlog).const_smul (c := 1 + η)).neg
      refine (harmonicAt_congr_nhds ?_).1 h2
      filter_upwards [(e.isOpen_inter_preimage_symm hW).mem_nhds hζ] with w hw
      simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Real.log_div hN.ne' (norm_ne_zero_iff.2 hw.2.2)]
    have hnear : ∀ᶠ y in 𝓝[≠] z, y ∈ W → v y - (1 + η) * Real.log (N / ‖F y‖) ≤ 0 := by
      set C' := C - (1 + η) * Real.log N + (1 + η) * Real.log C₁
      filter_upwards [hC, nhdsWithin_le_nhds hFC,
        (tendsto_log_norm_chart z).eventually (eventually_le_atBot (-C' / η))]
        with y hy1 hy2 hy3 hyW
      have h3 := mul_le_mul_of_nonneg_left hy3 hη.le
      rw [mul_div_cancel₀ _ hη.ne'] at h3
      have hFy : 0 < ‖F y‖ := norm_pos_iff.2 hyW.2
      have hd : 0 < ‖chartAt ℂ z y - chartAt ℂ z z‖ :=
        pos_of_mul_pos_right (hFy.trans_le hy2) hC₁.le
      have h4 : Real.log ‖F y‖ ≤ Real.log C₁ + Real.log ‖chartAt ℂ z y - chartAt ℂ z z‖ := by
        rw [← Real.log_mul hC₁.ne' hd.ne']
        exact Real.log_le_log hFy hy2
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + η by linarith)
      rw [Real.log_div hN.ne' hFy.ne']
      simp only [C'] at h3
      linarith
    obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
    have hKO : K \ O ⊆ V \ {z} := fun y hy ↦ ⟨hKV hy.1, fun h ↦ hy.2 (h ▸ hzO)⟩
    obtain ⟨a, ha⟩ := (hK.diff hOo).bddAbove_image (h1.1.mono hKO)
    set a' := max a 0
    set δ := N * Real.exp (-a') with hδ
    have hδ0 : 0 < δ := by positivity
    rw [sub_eq_add_neg]
    refine hΨ.le_of_compact hW (fun h ↦ hzW (h ▸ mem_univ z))
      (fun m' hm' ↦ ⟨(K \ O) ∩ (fun y ↦ ‖F y‖) ⁻¹' Ici δ, ?_, ?_, fun y hy ↦ ?_⟩) ⟨hx, hFx⟩
    · exact fun y hy ↦ ⟨(hKO hy.1).1, norm_pos_iff.1 (hδ0.trans_le hy.2)⟩
    · refine (hK.diff hOo).of_isClosed_subset ?_ inter_subset_left
      exact ((hF.continuousOn.norm).mono fun y hy ↦ (hKO hy).1).preimage_isClosed_of_isClosed
        (hK.diff hOo).isClosed isClosed_Ici
    · refine le_trans ?_ hm'.le
      rw [← sub_eq_add_neg]
      have hy0 := mul_nonneg (show (0 : ℝ) ≤ 1 + η by linarith) (hΦ0 y hy.1)
      by_cases hyO : y ∈ O
      · exact hO y hyO (fun h ↦ hzW (h ▸ hy.1)) hy.1
      by_cases hyK : y ∈ K
      swap
      · rw [hK0 y hyK]
        linarith
      have hFy : 0 < ‖F y‖ := norm_pos_iff.2 hy.1.2
      have hyδ : ‖F y‖ < δ := not_le.1 fun h ↦ hy.2 ⟨⟨hyK, hyO⟩, h⟩
      have h6 : a' ≤ Real.log (N / ‖F y‖) := by
        have h7 := Real.log_le_log hFy hyδ.le
        rw [hδ, Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
        rw [Real.log_div hN.ne' hFy.ne']
        linarith
      have h8 : v y ≤ a' := (ha (mem_image_of_mem _ ⟨hyK, hyO⟩)).trans (le_max_left _ _)
      have h9 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + η by linarith) (hΦ0 y hy.1)
      linarith
  by_contra! hlt
  have hΦx := hΦ0 x ⟨hx, hFx⟩
  set L := Real.log (N / ‖F x‖)
  set d := v x - L
  have := key (d / (2 * (L + 1))) (by positivity)
  have h2 : d / (2 * (L + 1)) * L ≤ d / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit [ChartedSpace ℂ X] in
/-- Around a point there is a closed coordinate disc on whose boundary a function with isolated
level sets avoids a given value. -/
theorem exists_closedBall_forall_sphere_ne {Y : Type*} {H : X → Y} {c : Y} {O : Set X}
    (hO : IsOpen O) {x : X} (hne : ∀ᶠ y in 𝓝[≠] x, H y ≠ c) {e : OpenPartialHomeomorph X ℂ}
    (hxs : x ∈ e.source) (hxO : x ∈ O) :
    ∃ r > (0 : ℝ), closedBall (e x) r ⊆ e.target ∩ e.symm ⁻¹' O ∧
      ∀ w ∈ sphere (e x) r, H (e.symm w) ≠ c := by
  have h1 := eventually_closedBall_chart_subset hO hxs hxO
  have h2 : ∀ᶠ w in 𝓝[≠] (e x), H (e.symm w) ≠ c := by
    rw [eventually_nhdsWithin_iff] at hne ⊢
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hxs)
    rw [← e.left_inv hxs] at hne
    filter_upwards [hc.eventually hne, e.open_target.mem_nhds (e.map_source hxs)]
      with w hw hwt hwx
    refine hw fun h ↦ hwx ?_
    rw [e.left_inv hxs] at h
    exact mem_singleton_iff.2 (by rw [← e.right_inv hwt, mem_singleton_iff.1 h])
  obtain ⟨R, hR, hRn⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨r, hr1, hr2⟩ := (h1.and (Ioo_mem_nhdsGT hR)).exists
  refine ⟨r, hr2.1, hr1, fun w hw ↦ hRn ⟨?_, ?_⟩⟩
  · rw [mem_ball, mem_sphere.1 hw]; exact hr2.2
  · exact fun h ↦ hr2.1.ne (by rw [← mem_sphere.1 hw, mem_singleton_iff.1 h, dist_self])

/-- Around every point of `A` other than the pole the members are uniformly bounded, if `A`
carries a bounded nonconstant holomorphic function. -/
theorem exists_nhds_forall_le [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V A : Set X} (hV : IsOpen V) (hVA : V ⊆ A) (hH : HasFunction A) {z : X} (hz : z ∈ V)
    {x : X} (hx : x ∈ A) (hxz : x ≠ z) :
    ∃ C : ℝ, ∃ O ∈ 𝓝 x, ∀ v ∈ perronFamily V z, ∀ y ∈ O, v y ≤ C := by
  obtain ⟨H, W, M, hW, hAW, hHd, hHM, hHne⟩ := hH
  set F : X → ℂ := fun y ↦ H y - H z
  set N := 2 * |M| + 1
  have hN : 0 < N := by positivity
  have hFd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F W := hHd.sub mdifferentiableOn_const
  have hFN : ∀ y ∈ V, ‖F y‖ ≤ N := fun y hy ↦ by
    refine (norm_sub_le _ _).trans ?_
    linarith [hHM y (hVA hy), hHM z (hVA hz), le_abs_self M]
  set e := chartAt ℂ x 
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  -- a closed disc with centre `x` on whose boundary `F` does not vanish
  obtain ⟨r, hr, hb, hcirc'⟩ := exists_closedBall_forall_sphere_ne (hW.inter
    isOpen_compl_singleton) (hHne x (hAW hx) (H z)) hxs ⟨hAW hx, hxz⟩
  have hcirc : ∀ w ∈ sphere (e x) r, F (e.symm w) ≠ 0 := fun w hw ↦ sub_ne_zero.2 (hcirc' w hw)
  have hbt : closedBall (e x) r ⊆ e.target := hb.trans inter_subset_left
  have hcont : ContinuousOn (fun w ↦ Real.log (N / ‖F (e.symm w)‖)) (sphere (e x) r) := by
    have h1 : ContinuousOn (fun w ↦ ‖F (e.symm w)‖) (sphere (e x) r) := by
      have h2 : ContinuousOn (F ∘ e.symm) (e.target ∩ e.symm ⁻¹' W) :=
        continuousOn_comp_chart_symm hFd.continuousOn e
      exact h2.norm.mono fun w hw ↦
        have h := hb (sphere_subset_closedBall hw)
        ⟨h.1, h.2.1⟩
    refine (continuousOn_const.div h1 fun w hw ↦ norm_ne_zero_iff.2 (hcirc w hw)).log
      fun w hw ↦ (div_pos hN (norm_pos_iff.2 (hcirc w hw))).ne'
  obtain ⟨m, hm⟩ := (isCompact_sphere (e x) r).bddAbove_image hcont
  refine ⟨max m 0, e.symm '' closedBall (e x) r, ?_, fun v hv y hy ↦ ?_⟩
  · refine mem_of_superset ((isOpen_chart_ball hbt).mem_nhds ?_)
      (image_mono ball_subset_closedBall)
    exact ⟨e x, mem_ball_self hr, e.left_inv hxs⟩
  have hsub := isSubharmonicOn_compl_of_mem hV hv
  have hBz : e.symm '' closedBall (e x) r ⊆ {z}ᶜ :=
    image_subset_iff.2 fun w hw ↦ (hb hw).2.2
  refine hsub.mono ((image_mono ball_subset_closedBall).trans hBz)
    |>.le_on_chart_disc hr hbt (hsub.1.mono hBz) (fun w hw ↦ ?_) hy
  by_cases hwV : e.symm w ∈ V
  · refine (le_log_div_of_mem hV hz (hFd.mono (hVA.trans hAW)) (sub_self _) hN hFN hv hwV
      (hcirc w hw)).trans ((hm (mem_image_of_mem _ hw)).trans (le_max_left _ _))
  · obtain ⟨K, hKV, -, hK0⟩ := hv.2.1
    rw [hK0 _ fun h ↦ hwV (hKV h)]
    exact le_max_right _ _

/-- Open sets on which the Green function is finite. -/
theorem bddAbove_perronFamily [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) (hH : HasFunction V) {z w : X} (hz : z ∈ V)
    (hw : w ≠ z) : BddAbove (range fun v : perronFamily V z ↦ v.val w) := by
  by_cases hwV : w ∈ V
  · obtain ⟨C, O, hO, h⟩ := exists_nhds_forall_le hV subset_rfl hH hz hwV hw
    exact ⟨C, forall_mem_range.2 fun v ↦ h v.val v.property w (mem_of_mem_nhds hO)⟩
  refine ⟨0, forall_mem_range.2 fun v ↦ ?_⟩
  obtain ⟨K, hKV, -, hK0⟩ := v.property.2.1
  exact (hK0 w fun h ↦ hwV (hKV h)).le

/-- The members are uniformly bounded on compact sets away from the pole. -/
theorem exists_forall_le_of_isCompact [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) (hH : HasFunction (closure V)) {z : X} (hz : z ∈ V)
    {L : Set X} (hL : IsCompact L) (hzL : z ∉ L) :
    ∃ C : ℝ, ∀ v ∈ perronFamily V z, ∀ y ∈ L, v y ≤ C := by
  refine hL.induction_on (p := fun s ↦ ∃ C : ℝ, ∀ v ∈ perronFamily V z, ∀ y ∈ s, v y ≤ C)
    ⟨0, by simp⟩ (fun s t hst ⟨C, h⟩ ↦ ⟨C, fun v hv y hy ↦ h v hv y (hst hy)⟩)
    (fun s t ⟨C, h⟩ ⟨C', h'⟩ ↦ ⟨max C C', fun v hv y hy ↦ hy.elim
      (fun hy ↦ (h v hv y hy).trans (le_max_left _ _))
      (fun hy ↦ (h' v hv y hy).trans (le_max_right _ _))⟩) fun x hx ↦ ?_
  have hxz : x ≠ z := fun h ↦ hzL (h ▸ hx)
  by_cases hxV : x ∈ closure V
  · obtain ⟨C, O, hO, h⟩ := exists_nhds_forall_le hV subset_closure hH hz hxV hxz
    exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, C, h⟩
  refine ⟨(closure V)ᶜ, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxV),
    0, fun v hv y hy ↦ ?_⟩
  obtain ⟨K, hKV, -, hK0⟩ := hv.2.1
  exact (hK0 y fun h ↦ hy (subset_closure (hKV h))).le

/-- Members lie below the Green function off the pole. -/
theorem le_green [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) (hH : HasFunction V) {z w : X} (hz : z ∈ V)
    (hw : w ≠ z) {v : X → ℝ} (hv : v ∈ perronFamily V z) : v w ≤ green V z w :=
  le_ciSup (bddAbove_perronFamily hV hH hz hw) ⟨v, hv⟩

/-- The Green function is nonnegative. -/
theorem green_nonneg [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) (hH : HasFunction V) {z : X} (hz : z ∈ V)
    (w : X) : 0 ≤ green V z w := by
  rcases eq_or_ne w z with rfl | hw
  · exact (green_self hz).ge
  exact le_green hV hH hz hw (zero_mem_perronFamily V z)

/-- The Green function increases with the open set. -/
theorem green_mono [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V V' : Set X} (hV : IsOpen V) (hV' : IsOpen V') (hH : HasFunction V')
    (h : V ⊆ V')
    {z : X} (hz : z ∈ V) (w : X) : green V z w ≤ green V' z w := by
  rcases eq_or_ne w z with rfl | hw
  · rw [green_self hz, green_self (h hz)]
  exact ciSup_le fun v ↦ le_green hV' hH (h hz) hw (perronFamily_subset hV h z v.property)

/-- The limit of the Poisson modifications of an increasing sequence of members is harmonic on the
disc and lies between the members and the Green function. -/
private theorem exists_harmonic_of_monotone [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    [PreconnectedSpace X] {V : Set X} (hV : IsOpen V) (hH : HasFunction V)
    {z : X} (hz : z ∈ V) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : closedBall c r ⊆ e.target) (hB : e.symm '' closedBall c r ⊆ V \ {z})
    {q : ℕ → X → ℝ} (hq : ∀ n, q n ∈ perronFamily V z) (hmono : ∀ x, Monotone fun n ↦ q n x) :
    HarmonicOnNhd (fun ζ ↦ ⨆ n, poissonMod e c r (q n) (e.symm ζ)) (ball c r) ∧
      (∀ ζ ∈ ball c r, ∀ n, q n (e.symm ζ) ≤ poissonMod e c r (q n) (e.symm ζ) ∧
        poissonMod e c r (q n) (e.symm ζ) ≤ ⨆ n, poissonMod e c r (q n) (e.symm ζ)) ∧
      ∀ ζ ∈ ball c r, ⨆ n, poissonMod e c r (q n) (e.symm ζ) ≤ green V z (e.symm ζ) := by
  have hmem := fun n ↦ poissonMod_mem_perronFamily hV he hr hb hB (hq n)
  have hc : ∀ n, ContinuousOn (q n) (e.symm '' closedBall c r) := fun n ↦ (hq n).1.1.mono hB
  have hsz : ∀ ζ ∈ ball c r, e.symm ζ ≠ z := fun ζ hζ ↦
    (hB (mem_image_of_mem _ (ball_subset_closedBall hζ))).2
  have hle : ∀ ζ ∈ ball c r, ∀ n, poissonMod e c r (q n) (e.symm ζ) ≤ green V z (e.symm ζ) :=
    fun ζ hζ n ↦ le_green hV hH hz (hsz ζ hζ) (hmem n)
  have hbdd : ∀ ζ ∈ ball c r, BddAbove (range fun n ↦ poissonMod e c r (q n) (e.symm ζ)) :=
    fun ζ hζ ↦ ⟨_, forall_mem_range.2 (hle ζ hζ)⟩
  have hPm : ∀ x, Monotone fun n ↦ poissonMod e c r (q n) x := fun x n m hnm ↦
    poissonMod_mono he hr hb (hc n) (hc m) (fun y ↦ hmono y hnm) x
  refine ⟨?_, fun ζ hζ n ↦ ⟨?_, le_ciSup (hbdd ζ hζ) n⟩, fun ζ hζ ↦ ciSup_le (hle ζ hζ)⟩
  · refine harmonicOnNhd_iSup_of_monotone (F := fun n ζ ↦ poissonMod e c r (q n) (e.symm ζ))
      isOpen_ball (convex_ball c r).isPreconnected (fun n ζ hζ ↦ ?_) (fun ζ _ ↦ hPm _)
      (mem_ball_self hr) (hbdd c (mem_ball_self hr))
    have h1 := (isHarmonicOn_poissonMod he hb (hc n)).harmonicAt he
      (e.map_target (hb (ball_subset_closedBall hζ))) (mem_image_of_mem _ hζ)
    rwa [e.right_inv (hb (ball_subset_closedBall hζ))] at h1
  · exact le_poissonMod he hr hb (hq n).1 hB _

/-- The Green function is harmonic off the pole. -/
theorem isHarmonicOn_green [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsOpen V) (hH : HasFunction V) {z : X} (hz : z ∈ V) :
    IsHarmonicOn (green V z) (V \ {z}) := by
  refine isHarmonicOn_of_exists_chart fun x₀ hx₀ ↦ ?_
  set e := chartAt ℂ x₀ 
  have he : e ∈ charts X := chartAt_mem_charts x₀
  have hxs : x₀ ∈ e.source := mem_chart_source ℂ x₀
  refine ⟨e, he, hxs, ?_⟩
  set c := e x₀ 
  have hx₀c : e.symm c = x₀ := e.left_inv hxs
  obtain ⟨r, hrb, hr⟩ := ((eventually_closedBall_chart_subset (hV.sdiff isClosed_singleton) hxs
    hx₀).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  have hb : closedBall c r ⊆ e.target := hrb.trans inter_subset_left
  have hB : e.symm '' closedBall c r ⊆ V \ {z} :=
    image_subset_iff.2 (hrb.trans inter_subset_right)
  have hcb : c ∈ ball c r := mem_ball_self hr0
  -- a sequence of members whose values at `x₀` tend to the supremum
  obtain ⟨t, -, ht, htm⟩ := exists_seq_tendsto_sSup
    (range_nonempty fun v : perronFamily V z ↦ v.val x₀)
    (bddAbove_perronFamily hV hH hz hx₀.2)
  choose v hv using htm
  let q : ℕ → X → ℝ := fun n ↦ Nat.rec (v 0).val (fun m f x ↦ max (f x) ((v (m + 1)).val x)) n
  have hq : ∀ n, q n ∈ perronFamily V z := fun n ↦ by
    induction n with
    | zero => exact (v 0).property
    | succ m ih => exact max_mem_perronFamily hV ih (v (m + 1)).property
  have hmono : ∀ x, Monotone fun n ↦ q n x := fun x ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have htq : ∀ n, t n ≤ q n x₀ := fun n ↦ by
    rw [← hv n]
    cases n with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  obtain ⟨hU, hUq, hUg⟩ := exists_harmonic_of_monotone hV hH hz he hr0 hb hB hq hmono
  set U : ℂ → ℝ := fun ζ ↦ ⨆ n, poissonMod e c r (q n) (e.symm ζ) with hUdef
  have hUc : U c = green V z x₀ := by
    refine le_antisymm (hx₀c ▸ hUg c hcb) (le_of_tendsto' ht fun n ↦ (htq n).trans ?_)
    have := hUq c hcb n
    rw [hx₀c] at this
    refine this.1.trans (this.2.trans_eq ?_)
    simp only [hUdef, hx₀c]
  have hUeq : ∀ ζ ∈ ball c r, U ζ = green V z (e.symm ζ) := by
    intro ζ₁ hζ₁
    refine le_antisymm (hUg ζ₁ hζ₁) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨⟨w, hw⟩, hwlt⟩ := exists_lt_of_lt_ciSup hlt
    let q' : ℕ → X → ℝ := fun n x ↦ max (q n x) (w x)
    have hq' : ∀ n, q' n ∈ perronFamily V z := fun n ↦ max_mem_perronFamily hV (hq n) hw
    have hmono' : ∀ x, Monotone fun n ↦ q' n x := fun x n m h ↦
      max_le_max (hmono x h) le_rfl
    obtain ⟨hU', hUq', hUg'⟩ := exists_harmonic_of_monotone hV hH hz he hr0 hb hB hq' hmono'
    set U' : ℂ → ℝ := fun ζ ↦ ⨆ n, poissonMod e c r (q' n) (e.symm ζ)
    have hUU' : ∀ ζ ∈ ball c r, U ζ ≤ U' ζ := fun ζ hζ ↦
      ciSup_le fun n ↦ (poissonMod_mono he hr0 hb ((hq n).1.1.mono hB) ((hq' n).1.1.mono hB)
        (fun y ↦ le_max_left _ _) _).trans (hUq' ζ hζ n).2
    have hcc : U' c = U c :=
      le_antisymm (hUc ▸ hx₀c ▸ hUg' c hcb) (hUU' c hcb)
    have hmax : IsMaxOn (fun ζ ↦ U ζ - U' ζ) (ball c r) c := fun ζ hζ ↦ by
      change U ζ - U' ζ ≤ U c - U' c
      rw [hcc, sub_self, sub_nonpos]
      exact hUU' ζ hζ
    have := eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen (f := fun ζ ↦ U ζ - U' ζ)
      isOpen_ball hcb (convex_ball c r).isPreconnected
      (fun ζ hζ ↦ (hU ζ hζ).sub (hU' ζ hζ)) hmax hζ₁
    simp only [Function.const_apply, hcc, sub_self, sub_eq_zero] at this
    have hwU : w (e.symm ζ₁) ≤ U' ζ₁ :=
      (le_max_right _ _).trans ((hUq' ζ₁ hζ₁ 0).1.trans (hUq' ζ₁ hζ₁ 0).2)
    exact absurd hwlt (not_lt.2 (this ▸ hwU))
  refine (harmonicAt_congr_nhds ?_).1 (hU c hcb)
  filter_upwards [isOpen_ball.mem_nhds hcb] with ζ hζ using hUeq ζ hζ

end FRS
