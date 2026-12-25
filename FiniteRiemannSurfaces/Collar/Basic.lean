/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric

/-!
# The ends of a finite surface: funnels, core and topology (blueprint M04, step 0)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The complement of the funnels. -/
def FiniteSurface.core (S : FiniteSurface X) (t : ℝ) : Set X := S.carrier \ ⋃ i, S.funnel i t

/-- The area of the disc for the density `2 / (1 - |ζ|²)`. -/
noncomputable def areaDisc : Measure ℂ := (4 : NNReal) • hyperbolicArea

/-- The set `a ≤ |ζ| ≤ b` of the collar `i`. -/
def FiniteSurface.band (S : FiniteSurface X) (i : Fin S.numEnds) (a b : ℝ) : Set X :=
  {x ∈ (S.collar i).source | a ≤ ‖S.collar i x‖ ∧ ‖S.collar i x‖ ≤ b}

namespace FiniteSurface

variable (S : FiniteSurface X) (i : Fin S.numEnds)

/-- The inner radius of a collar is positive. -/
theorem inner_pos : 0 < S.inner i := (S.inner_mem i).1

/-- The inner radius of a collar is smaller than `1`. -/
theorem inner_lt_one : S.inner i < 1 := (S.inner_mem i).2

/-- The outer radius of a collar is larger than `1`. -/
theorem one_lt_inv_inner : 1 < (S.inner i)⁻¹ :=
  (one_lt_inv₀ (S.inner_pos i)).2 (S.inner_lt_one i)

variable {S i}

/-- The values of the collar coordinate lie in the annulus. -/
theorem norm_collar_mem {x : X} (hx : x ∈ (S.collar i).source) :
    S.inner i < ‖S.collar i x‖ ∧ ‖S.collar i x‖ < (S.inner i)⁻¹ := by
  have h := (S.collar i).map_source hx
  rwa [S.collar_target i] at h

/-- A point of the annulus is a value of the collar coordinate. -/
theorem mem_collar_target {ζ : ℂ} (h1 : S.inner i < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ζ ∈ (S.collar i).target := by
  rw [S.collar_target i]
  exact ⟨h1, h2.trans (S.one_lt_inv_inner i)⟩

/-- A point of the collar with `|ζ| < 1` belongs to the surface. -/
theorem mem_carrier_of_norm_lt {x : X} (hx : x ∈ (S.collar i).source)
    (h : ‖S.collar i x‖ < 1) : x ∈ S.carrier :=
  (S.mem_carrier_iff i x hx).2 h

/-- A point of the surface in the collar has `|ζ| < 1`. -/
theorem norm_lt_of_mem_carrier {x : X} (hx : x ∈ (S.collar i).source) (h : x ∈ S.carrier) :
    ‖S.collar i x‖ < 1 :=
  (S.mem_carrier_iff i x hx).1 h

/-- The point with coordinate `ζ`, `inner < |ζ| < 1`, lies in the surface. -/
theorem symm_mem_carrier {ζ : ℂ} (h1 : S.inner i < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    (S.collar i).symm ζ ∈ S.carrier := by
  have h := mem_collar_target h1 h2
  refine mem_carrier_of_norm_lt ((S.collar i).map_target h) ?_
  rwa [(S.collar i).right_inv h]

/-- Funnels are contained in the surface. -/
theorem funnel_subset_carrier (t : ℝ) : S.funnel i t ⊆ S.carrier :=
  fun _ hx ↦ mem_carrier_of_norm_lt hx.1 hx.2.2

/-- Funnels decrease with the radius. -/
theorem funnel_anti {s t : ℝ} (h : s ≤ t) : S.funnel i t ⊆ S.funnel i s :=
  fun _ hx ↦ ⟨hx.1, h.trans_lt hx.2.1, hx.2.2⟩

/-- A band with `b < 1` is contained in the surface. -/
theorem band_subset {a b : ℝ} (hb : b < 1) : S.band i a b ⊆ S.carrier ∩ (S.collar i).source :=
  fun _ hx ↦ ⟨mem_carrier_of_norm_lt hx.1 (hx.2.2.trans_lt hb), hx.1⟩

/-- A band inside the annulus is compact. -/
theorem isCompact_band {a b : ℝ} (ha : S.inner i < a) (hb : b < (S.inner i)⁻¹) :
    IsCompact (S.band i a b) := by
  have hK : IsCompact {ζ : ℂ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b} := by
    refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_
      fun ζ hζ ↦ mem_closedBall_zero_iff.2 hζ.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKt : {ζ : ℂ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b} ⊆ (S.collar i).target := fun ζ hζ ↦ by
    rw [S.collar_target i]
    exact ⟨ha.trans_le hζ.1, hζ.2.trans_lt hb⟩
  have h : S.band i a b = (S.collar i).symm '' {ζ : ℂ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b} := by
    ext x
    constructor
    · exact fun hx ↦ ⟨S.collar i x, hx.2, (S.collar i).left_inv hx.1⟩
    · rintro ⟨ζ, hζ, rfl⟩
      refine ⟨(S.collar i).map_target (hKt hζ), ?_⟩
      rwa [(S.collar i).right_inv (hKt hζ)]
  rw [h]
  exact hK.image_of_continuousOn ((S.collar i).continuousOn_symm.mono hKt)

/-- Funnels are open. -/
theorem isOpen_funnel (t : ℝ) : IsOpen (S.funnel i t) := by
  have h : IsOpen {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  exact (S.collar i).isOpen_inter_preimage h

end FiniteSurface

/-- Finitely many numbers smaller than `1` and one more are below a common number smaller
than `1`. -/
theorem exists_lt_one_forall_lt {ι : Type} [Finite ι] {f : ι → ℝ} (hf : ∀ i, f i < 1) {a : ℝ}
    (ha : a < 1) : ∃ t < 1, a < t ∧ ∀ i, f i < t := by
  have h : ∀ᶠ t in 𝓝[<] (1 : ℝ), a < t ∧ ∀ i, f i < t :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ha)).and
      (eventually_all.2 fun i ↦
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (hf i)))
  obtain ⟨t, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

section Core
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)
  (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hH in
/-- The core of the surface is compact. -/
theorem FiniteSurface.isCompact_core {t : ℝ} (h1 : t < 1) : IsCompact (S.core t) := by
  set U : Set X := ⋃ i, {x ∈ (S.collar i).source | t < ‖S.collar i x‖}
  have hUo : IsOpen U := isOpen_iUnion fun i ↦
    (S.collar i).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
  have h : S.core t = closure S.carrier \ U := by
    ext x
    constructor
    · rintro ⟨hx, hxf⟩
      refine ⟨subset_closure hx, fun hxU ↦ hxf ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
      exact mem_iUnion.2 ⟨i, hi.1, hi.2, norm_lt_of_mem_carrier hi.1 hx⟩
    · rintro ⟨hx, hxU⟩
      have hxS : x ∈ S.carrier := by
        rw [closure_eq_self_union_frontier] at hx
        rcases hx with hx | hx
        · exact hx
        rw [S.frontier_eq] at hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact (hxU (mem_iUnion.2 ⟨i, hi.1, hi.2.symm ▸ h1⟩)).elim
      refine ⟨hxS, fun hxf ↦ hxU ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxf
      exact mem_iUnion.2 ⟨i, hi.1, hi.2.1⟩
  rw [h]
  exact hc.diff hUo

omit [IsManifold 𝓘(ℂ) 1 X] hc hH in
/-- On a compact subset of the surface, the collar coordinate stays away from the circle. -/
theorem FiniteSurface.exists_band_bound {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier)
    (i : Fin S.numEnds) : ∃ b < (1 : ℝ), ∀ x ∈ K, x ∈ (S.collar i).source → ‖S.collar i x‖ ≤ b := by
  set a := (1 + S.inner i) / 2 with ha
  have hi1 := S.inner_lt_one i
  have ha1 : S.inner i < a := by rw [ha]; linarith
  have ha2 : a < 1 := by rw [ha]; linarith
  have hL : IsCompact (K ∩ S.band i a 1) :=
    hK.inter_right (FiniteSurface.isCompact_band ha1 (S.one_lt_inv_inner i)).isClosed
  rcases (K ∩ S.band i a 1).eq_empty_or_nonempty with h | h
  · refine ⟨a, ha2, fun x hx hxs ↦ le_of_not_gt fun hlt ↦ ?_⟩
    have : x ∈ K ∩ S.band i a 1 :=
      ⟨hx, hxs, hlt.le, (FiniteSurface.norm_lt_of_mem_carrier hxs (hKS hx)).le⟩
    rwa [h] at this
  have hcont : ContinuousOn (fun x ↦ ‖S.collar i x‖) (K ∩ S.band i a 1) :=
    ((S.collar i).continuousOn.mono fun _ (hx : _ ∈ K ∩ S.band i a 1) ↦ hx.2.1).norm
  obtain ⟨y, hy, hmax⟩ := hL.exists_isMaxOn h hcont
  have hy1 : ‖S.collar i y‖ < 1 := FiniteSurface.norm_lt_of_mem_carrier hy.2.1 (hKS hy.1)
  refine ⟨max a ‖S.collar i y‖, max_lt ha2 hy1, fun x hx hxs ↦ ?_⟩
  rcases le_total a ‖S.collar i x‖ with hax | hax
  · exact le_max_of_le_right
      (hmax ⟨hx, hxs, hax, (FiniteSurface.norm_lt_of_mem_carrier hxs (hKS hx)).le⟩)
  · exact le_max_of_le_left hax

omit [IsManifold 𝓘(ℂ) 1 X] hc hH in
/-- A compact subset of the surface is contained in a core. -/
theorem FiniteSurface.exists_subset_core {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier)
    {t₀ : ℝ} (ht₀ : t₀ < 1) : ∃ t ∈ Ioo t₀ 1, K ⊆ S.core t := by
  choose b hb1 hb using fun i ↦ S.exists_band_bound hK hKS i
  obtain ⟨t, ht1, ht0, htb⟩ := exists_lt_one_forall_lt hb1 ht₀
  refine ⟨t, ⟨ht0, ht1⟩, fun x hx ↦ ⟨hKS hx, fun hxf ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxf
  exact absurd (htb i) (not_lt.2 (hi.2.1.le.trans (hb i x hx hi.1)))

end Core

end FRS
