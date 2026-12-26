/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Order
public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Spec
public import TesiOrtegaCerda.Chapter0.Components.ReducedEquation

/-!
# The multiplicities of a Cousin datum

The zeros of a Cousin datum form a hypersurface `X`. At a regular point of `X` with regular equation
`g`, the functions of the datum are units times `g ^ m`; the multiplicity `m ≥ 1` is constant on
each connected component of the regular part.
-/

open Set Metric Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type v} {Ω : Set E} {U : ι → Set E} {f : ι → E → ℂ}

/-- The zero set of a Cousin datum. -/
@[expose] def zeroSet (U : ι → Set E) (f : ι → E → ℂ) : Set E := ⋃ i, {z ∈ U i | f i z = 0}

/-- The functions of a Cousin datum are holomorphic at the points of their domains. -/
lemma IsCousinDatum.analyticAt (hf : IsCousinDatum Ω U f) {i : ι} {z : E} (hz : z ∈ U i) :
    AnalyticAt ℂ (f i) z :=
  (hf.differentiableOn i).analyticOnNhd_of_finiteDimensional (hf.isOpen i) z hz

omit [FiniteDimensional ℂ E] in
/-- In `U i`, the zero set of the datum is that of `f i`. -/
lemma IsCousinDatum.mem_zeroSet_iff (hf : IsCousinDatum Ω U f) {i : ι} {z : E} (hz : z ∈ U i) :
    z ∈ zeroSet U f ↔ f i z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.2 ⟨i, hz, h⟩⟩
  obtain ⟨j, hzj, h0⟩ := mem_iUnion.1 h
  obtain ⟨u, -, hu⟩ := hf.sameDivisorOn i j
  rw [hu z ⟨hz, hzj⟩, h0, mul_zero]

omit [FiniteDimensional ℂ E] in
lemma IsCousinDatum.subset_domain (hf : IsCousinDatum Ω U f) (i : ι) : U i ⊆ Ω :=
  hf.iUnion_eq ▸ subset_iUnion U i

omit [FiniteDimensional ℂ E] in
lemma IsCousinDatum.eventually_mem_zeroSet_iff (hf : IsCousinDatum Ω U f) {i : ι} {y : E}
    (hy : y ∈ U i) : ∀ᶠ w in 𝓝 y, w ∈ zeroSet U f ↔ f i w = 0 := by
  filter_upwards [(hf.isOpen i).mem_nhds hy] with w hw using hf.mem_zeroSet_iff hw

omit [FiniteDimensional ℂ E] in
/-- The zero set of a Cousin datum is a hypersurface. -/
lemma IsCousinDatum.isAnalyticHypersurface (hf : IsCousinDatum Ω U f) :
    IsAnalyticHypersurface Ω (zeroSet U f) := by
  refine ⟨iUnion_subset fun i z hz ↦ hf.subset_domain i hz.1, fun p hp ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hf.iUnion_eq ▸ hp : p ∈ ⋃ i, U i)
  refine ⟨U i, f i, hf.isOpen i, hi, hf.subset_domain i, hf.differentiableOn i,
    hf.exists_ne_zero i, ?_⟩
  ext z
  exact ⟨fun h ↦ ⟨h.2, (hf.mem_zeroSet_iff h.2).1 h.1⟩,
    fun h ↦ ⟨(hf.mem_zeroSet_iff h.1).2 h.2, h.1⟩⟩

/-- Some function of the datum is, at `y`, a unit times the `m`-th power of a regular equation. -/
private def HasOrderAt (U : ι → Set E) (f : ι → E → ℂ) (y : E) (m : ℕ) : Prop :=
  ∃ (i : ι) (g h : E → ℂ), y ∈ U i ∧ IsRegularEquation (zeroSet U f) y g ∧ AnalyticAt ℂ h y ∧
    h y ≠ 0 ∧ f i =ᶠ[𝓝 y] fun w ↦ h w * g w ^ m

open Classical in
/-- The multiplicity of a Cousin datum at a regular point of its zero set. -/
noncomputable def mult (U : ι → Set E) (f : ι → E → ℂ) (y : E) : ℕ :=
  if h : ∃ m, HasOrderAt U f y m then h.choose else 0

/-- At a regular point `y` of the zero set, `f i = h g ^ mult` with `h y ≠ 0`, for each `i` with
`y ∈ U i` and each regular equation `g`. -/
lemma IsCousinDatum.eq_mul_pow_mult (hf : IsCousinDatum Ω U f) {y : E} {i : ι} {g : E → ℂ}
    (hy : y ∈ U i) (hyX : y ∈ zeroSet U f) (hg : IsRegularEquation (zeroSet U f) y g) :
    ∃ h : E → ℂ, AnalyticAt ℂ h y ∧ h y ≠ 0 ∧ f i =ᶠ[𝓝 y] fun w ↦ h w * g w ^ mult U f y := by
  have hex : ∃ m, HasOrderAt U f y m := by
    obtain ⟨m, h, hh, hh0, heq⟩ := exists_eq_mul_regularEquation_pow hg hyX
      (hf.analyticAt hy) (hf.eventually_mem_zeroSet_iff hy)
    exact ⟨m, i, g, h, hy, hg, hh, hh0, heq⟩
  have hspec : HasOrderAt U f y (mult U f y) := by
    rw [mult, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  obtain ⟨j, g', h', hyj, hg', hh', hh0', heq'⟩ := hspec
  obtain ⟨m, h, hh, hh0, heq⟩ := exists_eq_mul_regularEquation_pow hg hyX
    (hf.analyticAt hy) (hf.eventually_mem_zeroSet_iff hy)
  obtain ⟨v, hv, hv0, hgv⟩ := hg'.exists_unit hg.isReducedEquation
  obtain ⟨c, hc, hfc⟩ := hf.sameDivisorOn j i
  have hUU : U j ∩ U i ∈ 𝓝 y := ((hf.isOpen j).inter (hf.isOpen i)).mem_nhds ⟨hyj, hy⟩
  have hca : AnalyticAt ℂ c y := (hc.1.analyticOnNhd_of_finiteDimensional
    ((hf.isOpen j).inter (hf.isOpen i))) y ⟨hyj, hy⟩
  have key : mult U f y = m := by
    refine eq_of_mul_pow_eventuallyEq (h := fun w ↦ h' w * v w ^ mult U f y)
      (h' := fun w ↦ c w * h w) hg hyX (hh'.fun_mul (hv.fun_pow _))
      (mul_ne_zero hh0' (pow_ne_zero _ hv0)) (hca.fun_mul hh)
      (mul_ne_zero (hc.2 y ⟨hyj, hy⟩) hh0) ?_
    filter_upwards [hUU, heq', heq, hgv] with w hw h1 h2 h3
    rw [mul_assoc, ← mul_pow, ← h3, ← h1, hfc w hw, h2, mul_assoc]
  exact ⟨h, hh, hh0, by rwa [key]⟩

/-- The multiplicity at a regular point is at least one. -/
lemma IsCousinDatum.one_le_mult (hf : IsCousinDatum Ω U f) {y : E}
    (hy : y ∈ regularPart (zeroSet U f)) : 1 ≤ mult U f y := by
  obtain ⟨hyX, g, hg⟩ := hy
  obtain ⟨i, hi, h0⟩ := mem_iUnion.1 hyX
  obtain ⟨h, -, hh0, heq⟩ := hf.eq_mul_pow_mult hi hyX hg
  by_contra hlt
  have h1 := heq.self_of_nhds
  dsimp only at h1
  rw [h0, show mult U f y = 0 by omega, pow_zero, mul_one] at h1
  exact hh0 h1.symm

/-- The multiplicity is constant near a regular point. -/
lemma IsCousinDatum.eventually_mult_eq (hf : IsCousinDatum Ω U f) {y : E}
    (hy : y ∈ regularPart (zeroSet U f)) :
    ∀ᶠ z in 𝓝 y, z ∈ zeroSet U f → mult U f z = mult U f y := by
  obtain ⟨hyX, g, hg⟩ := hy
  obtain ⟨i, hi, -⟩ := mem_iUnion.1 hyX
  obtain ⟨h, hh, hh0, heq⟩ := hf.eq_mul_pow_mult hi hyX hg
  filter_upwards [(hf.isOpen i).mem_nhds hi, hg.eventually, heq.eventually_nhds,
    hh.eventually_analyticAt, hh.continuousAt.eventually_ne hh0] with z hz hgz heqz hhz hhz0 hzX
  obtain ⟨h', hh', hh0', heq'⟩ := hf.eq_mul_pow_mult hz hzX hgz
  refine eq_of_mul_pow_eventuallyEq (h := h') (h' := h) hgz hzX hh' hh0' hhz hhz0 ?_
  filter_upwards [heq', heqz] with w h1 h2 using h1.symm.trans h2

/-- The multiplicity is constant on each connected component of the regular part. -/
lemma IsCousinDatum.mult_eq_of_mem (hf : IsCousinDatum Ω U f) {z y y' : E}
    (hy : y ∈ connectedComponentIn (regularPart (zeroSet U f)) z)
    (hy' : y' ∈ connectedComponentIn (regularPart (zeroSet U f)) z) :
    mult U f y = mult U f y' := by
  refine isPreconnected_connectedComponentIn.constant (fun c hc ↦ ?_) hy hy'
  have hcR := connectedComponentIn_subset _ _ hc
  have h : mult U f =ᶠ[𝓝[connectedComponentIn (regularPart (zeroSet U f)) z] c]
      fun _ ↦ mult U f c := by
    filter_upwards [nhdsWithin_le_nhds (hf.eventually_mult_eq hcR), self_mem_nhdsWithin]
      with w hw hwC
    exact hw (connectedComponentIn_subset _ _ hwC).1
  exact (continuousWithinAt_const (b := mult U f c)).congr_of_eventuallyEq h rfl

end Tesi.Cousin
