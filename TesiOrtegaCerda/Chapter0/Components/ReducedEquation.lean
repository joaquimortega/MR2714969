/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TesiOrtegaCerda.Chapter0.ComponentsDefs
public import TesiOrtegaCerda.Chapter0.Reduced

/-!
# Reduced and regular equations of a hypersurface

Reduced equations exist at every point of `Ω`, they remain reduced at the nearby points, two of
them differ by a unit, and a regular equation is reduced (blueprint `M50_GeneralData.md`, D1).
-/

open Set Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y Ω : Set E} {p : E} {f g u : E → ℂ}

/-! ### Functions which are not locally zero -/

/-- The product of two functions, not identically zero near any point of an open set where they
are holomorphic, is not identically zero near any point of this set. -/
theorem frequently_mul_ne_zero {U : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hf0 : ∀ q ∈ U, ∃ᶠ z in 𝓝 q, f z ≠ 0) (hg0 : ∀ q ∈ U, ∃ᶠ z in 𝓝 q, g z ≠ 0) {q : E}
    (hq : q ∈ U) : ∃ᶠ z in 𝓝 q, f z * g z ≠ 0 := by
  intro hcon
  obtain ⟨W, hW, hWo, hqW⟩ := _root_.eventually_nhds_iff.1 (hcon.and (hU.mem_nhds hq))
  obtain ⟨z, hz0, hzW⟩ := ((hf0 q hq).and_eventually (hWo.mem_nhds hqW)).exists
  have hzU : z ∈ U := (hW z hzW).2
  refine hg0 z hzU ?_
  filter_upwards [hWo.mem_nhds hzW, (hf z hzU).continuousAt.eventually_ne hz0] with t ht ht0
  exact fun h ↦ (hW t ht).1 (mul_ne_zero ht0 h)

/-- A finite product of powers of functions, holomorphic and not identically zero near any point of
an open set, is not identically zero near any point of this set. -/
theorem frequently_prod_pow_ne_zero {ι : Type*} {U : Set E} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E → ℂ} (m : ι → ℕ) (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U)
    (hf0 : ∀ i ∈ s, ∀ q ∈ U, ∃ᶠ z in 𝓝 q, f i z ≠ 0) :
    ∀ q ∈ U, ∃ᶠ z in 𝓝 q, ∏ i ∈ s, f i z ^ m i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun q _ ↦ Frequently.of_forall fun _ ↦ by simp
  | insert a s ha ih =>
    have ha0 : ∀ q ∈ U, ∃ᶠ z in 𝓝 q, f a z ^ m a ≠ 0 := fun q hq ↦
      (hf0 a (s.mem_insert_self a) q hq).mono fun z hz ↦ pow_ne_zero _ hz
    intro q hq
    simp only [Finset.prod_insert ha]
    exact frequently_mul_ne_zero hU
      (fun z hz ↦ (hf a (s.mem_insert_self a) z hz).fun_pow (m a)) ha0
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hq

/-! ### Reduced equations -/

/-- A reduced equation is holomorphic at the point. -/
theorem IsReducedEquation.analyticAt (hf : IsReducedEquation X p f) : AnalyticAt ℂ f p := hf.1

/-- Near the point, `X` is the zero set of its reduced equation. -/
theorem IsReducedEquation.eventually_mem_iff (hf : IsReducedEquation X p f) :
    ∀ᶠ z in 𝓝 p, z ∈ X ↔ f z = 0 := hf.2.1

/-- At the point itself: `f p = 0` exactly when `p ∈ X`, so the equation is a unit outside `X`. -/
theorem IsReducedEquation.apply_eq_zero_iff (hf : IsReducedEquation X p f) : f p = 0 ↔ p ∈ X :=
  hf.2.1.self_of_nhds.symm

/-- A reduced equation divides every germ of holomorphic function which vanishes on `X`. -/
theorem IsReducedEquation.dvd (hf : IsReducedEquation X p f) (hg : AnalyticAt ℂ g p)
    (h : ∀ᶠ z in 𝓝 p, z ∈ X → g z = 0) :
    ∃ k : E → ℂ, AnalyticAt ℂ k p ∧ g =ᶠ[𝓝 p] fun z ↦ k z * f z := hf.2.2 g hg h

/-- A reduced equation of `X` at `p` is one of every set which agrees with `X` near `p`. -/
theorem IsReducedEquation.congr_set (hf : IsReducedEquation X p f)
    (h : ∀ᶠ z in 𝓝 p, z ∈ X ↔ z ∈ Y) : IsReducedEquation Y p f := by
  refine ⟨hf.1, ?_, fun g hg hv ↦ hf.dvd hg ?_⟩
  · filter_upwards [hf.2.1, h] with z h1 h2
    exact h2.symm.trans h1
  · filter_upwards [hv, h] with z h1 h2 hz
    exact h1 (h2.1 hz)

/-- The constant `1` is a reduced equation at the points near which `X` is empty. -/
theorem isReducedEquation_one (h : ∀ᶠ z in 𝓝 p, z ∉ X) : IsReducedEquation X p 1 := by
  refine ⟨analyticAt_const, h.mono fun z hz ↦ iff_of_false hz one_ne_zero, fun g hg _ ↦ ?_⟩
  exact ⟨g, hg, Eventually.of_forall fun z ↦ (mul_one (g z)).symm⟩

/-- A reduced equation times a unit is a reduced equation. -/
theorem IsReducedEquation.of_unit (hf : IsReducedEquation X p f) (hu : AnalyticAt ℂ u p)
    (hu0 : u p ≠ 0) (h : g =ᶠ[𝓝 p] fun z ↦ u z * f z) : IsReducedEquation X p g := by
  have hne : ∀ᶠ z in 𝓝 p, u z ≠ 0 := hu.continuousAt.eventually_ne hu0
  refine ⟨(hu.fun_mul hf.1).congr h.symm, ?_, fun k hk hv ↦ ?_⟩
  · filter_upwards [hf.2.1, h, hne] with z h1 h2 h3
    rw [h1, h2, mul_eq_zero, or_iff_right h3]
  · obtain ⟨a, ha, hka⟩ := hf.dvd hk hv
    refine ⟨fun z ↦ a z * (u z)⁻¹, ha.fun_mul (hu.fun_inv hu0), ?_⟩
    filter_upwards [hka, h, hne] with z h1 h2 h3
    rw [h1, h2, mul_assoc, inv_mul_cancel_left₀ h3]

/-- Two reduced equations of `X` at the same point differ by a unit. -/
theorem IsReducedEquation.exists_unit (hf : IsReducedEquation X p f)
    (hg : IsReducedEquation X p g) :
    ∃ u : E → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧ g =ᶠ[𝓝 p] fun z ↦ u z * f z := by
  obtain ⟨h, hh, hgh⟩ := hf.dvd hg.1 (hg.2.1.mono fun z hz ↦ hz.1)
  obtain ⟨k, hk, hfk⟩ := hg.dvd hf.1 (hf.2.1.mono fun z hz ↦ hz.1)
  by_cases h0 : ∃ᶠ z in 𝓝 p, f z ≠ 0
  · have h1 : k p * h p = 1 := by
      refine eq_of_frequently_ne_zero (f := fun z ↦ k z * h z) (g := fun _ ↦ 1)
        (hk.continuousAt.mul hh.continuousAt) continuousAt_const h0 ?_
      filter_upwards [hgh, hfk] with z h1 h2 h3
      refine mul_right_cancel₀ h3 ?_
      rw [one_mul, mul_assoc, ← h1, ← h2]
    exact ⟨h, hh, right_ne_zero_of_mul_eq_one h1, hgh⟩
  · refine ⟨1, analyticAt_const, one_ne_zero, ?_⟩
    filter_upwards [hgh, not_frequently.1 h0] with z h1 h2
    rw [h1, not_not.1 h2, mul_zero, mul_zero]

/-- Finite products of powers of reduced equations of the same sets differ by a unit. -/
theorem exists_unit_prod_pow {ι : Type*} (s : Finset ι) {X : ι → Set E} {f g : ι → E → ℂ}
    (m : ι → ℕ) (hf : ∀ i ∈ s, IsReducedEquation (X i) p (f i))
    (hg : ∀ i ∈ s, IsReducedEquation (X i) p (g i)) :
    ∃ u : E → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      (fun z ↦ ∏ i ∈ s, g i z ^ m i) =ᶠ[𝓝 p] fun z ↦ u z * ∏ i ∈ s, f i z ^ m i := by
  have h : ∀ i ∈ s, ∃ u : E → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      g i =ᶠ[𝓝 p] fun z ↦ u z * f i z := fun i hi ↦ (hf i hi).exists_unit (hg i hi)
  choose! a ha ha0 hag using h
  refine ⟨fun z ↦ ∏ i ∈ s, a i z ^ m i, s.analyticAt_fun_prod fun i hi ↦ (ha i hi).fun_pow _,
    Finset.prod_ne_zero_iff.2 fun i hi ↦ pow_ne_zero _ (ha0 i hi), ?_⟩
  filter_upwards [(eventually_all_finset s).2 hag] with z hz
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hz i hi, mul_pow]

/-! ### Existence -/

/-- The reduced equation of the zeros of a function which is not locally zero: it is holomorphic
and reduced at every point of a neighbourhood `U ⊆ N`. -/
theorem exists_isReducedEquation_of_zeros [FiniteDimensional ℂ E] (hf : AnalyticAt ℂ f p)
    (hf0 : ∃ᶠ z in 𝓝 p, f z ≠ 0) (hX : ∀ᶠ z in 𝓝 p, z ∈ X ↔ f z = 0) {N : Set E}
    (hN : N ∈ 𝓝 p) :
    ∃ (U : Set E) (P : E → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ DifferentiableOn ℂ P U ∧
      (∀ q ∈ U, ∃ᶠ z in 𝓝 q, P z ≠ 0) ∧ ∀ q ∈ U, IsReducedEquation X q P := by
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 hX
  obtain ⟨U, P, hUo, hpU, hUV, hP, hP0, hPf, hR⟩ := exists_reduced_equation hf hf0
    (inter_mem (hWo.mem_nhds hpW) hN)
  have hPX : ∀ z ∈ U, z ∈ X ↔ P z = 0 := fun z hz ↦
    (hW z (hUV hz).1).trans (hPf z hz).symm
  refine ⟨U, P, hUo, hpU, fun z hz ↦ (hUV hz).2, hP, fun q hq hcon ↦ ?_,
    fun q hq ↦ ⟨hP.analyticOnNhd_of_finiteDimensional hUo q hq, ?_, fun g hg hv ↦ ?_⟩⟩
  · obtain ⟨V, hV, hVo, hqV⟩ := _root_.eventually_nhds_iff.1 (hcon.and (hUo.mem_nhds hq))
    obtain ⟨z, hz, hz0⟩ := hP0 V (fun z hz ↦ (hV z hz).2) hVo ⟨q, hqV⟩
    exact (hV z hz).1 hz0
  · filter_upwards [hUo.mem_nhds hq] with z hz using hPX z hz
  · refine hR q hq g hg ?_
    filter_upwards [hUo.mem_nhds hq, hv] with z hz h1 h2
    exact h1 ((hPX z hz).2 h2)

/-- **D1.** At every point `p ∈ Ω`, in or outside the hypersurface `X`, there is a holomorphic
function on a neighbourhood `U` of `p`, contained in `Ω` and in `N`, which is a reduced equation
of `X` at every point of `U`. -/
theorem IsAnalyticHypersurface.exists_isReducedEquation_nhds [FiniteDimensional ℂ E]
    (hX : IsAnalyticHypersurface Ω X) (hp : p ∈ Ω) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ (U : Set E) (f : E → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧ U ⊆ N ∧ DifferentiableOn ℂ f U ∧
      (∀ q ∈ U, ∃ᶠ z in 𝓝 q, f z ≠ 0) ∧ ∀ q ∈ U, IsReducedEquation X q f := by
  obtain ⟨V, g, hVo, hpV, hVΩ, hg, hg0, hXV⟩ := hX.2 p hp
  have hg0' : ∃ᶠ z in 𝓝 p, g z ≠ 0 := by
    intro hcon
    obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 (hcon.and (hVo.mem_nhds hpV))
    obtain ⟨z, hz, hz0⟩ := hg0 W (fun z hz ↦ (hW z hz).2) hWo ⟨p, hpW⟩
    exact (hW z hz).1 hz0
  have hXg : ∀ᶠ z in 𝓝 p, z ∈ X ↔ g z = 0 := by
    filter_upwards [hVo.mem_nhds hpV] with z hz
    have := Set.ext_iff.1 hXV z
    simpa only [mem_inter_iff, mem_ofPred_eq, hz, true_and, and_true] using this
  obtain ⟨U, P, hUo, hpU, hUN, hP, hP0, hR⟩ := exists_isReducedEquation_of_zeros
    (hg.analyticOnNhd_of_finiteDimensional hVo p hpV) hg0' hXg
    (inter_mem (hVo.mem_nhds hpV) hN)
  exact ⟨U, P, hUo, hpU, fun z hz ↦ hVΩ (hUN hz).1, fun z hz ↦ (hUN hz).2, hP, hP0, hR⟩

/-- A hypersurface of `Ω` has a reduced equation at every point of `Ω`. -/
theorem IsAnalyticHypersurface.exists_isReducedEquation [FiniteDimensional ℂ E]
    (hX : IsAnalyticHypersurface Ω X) (hp : p ∈ Ω) : ∃ f : E → ℂ, IsReducedEquation X p f := by
  obtain ⟨U, f, -, hpU, -, -, -, -, hR⟩ := hX.exists_isReducedEquation_nhds hp univ_mem
  exact ⟨f, hR p hpU⟩

/-- A reduced equation of a hypersurface of `Ω` at a point of `Ω` is not locally zero. -/
theorem IsReducedEquation.frequently_ne_zero [FiniteDimensional ℂ E]
    (hf : IsReducedEquation X p f) (hX : IsAnalyticHypersurface Ω X) (hp : p ∈ Ω) :
    ∃ᶠ z in 𝓝 p, f z ≠ 0 := by
  obtain ⟨U, g, -, hpU, -, -, -, hg0, hR⟩ := hX.exists_isReducedEquation_nhds hp univ_mem
  obtain ⟨u, hu, hu0, h⟩ := (hR p hpU).exists_unit hf
  refine ((hg0 p hpU).and_eventually (h.and (hu.continuousAt.eventually_ne hu0))).mono ?_
  rintro z ⟨h1, h2, h3⟩
  rw [h2]
  exact mul_ne_zero h3 h1

/-- A reduced equation of `X` at `p` is a reduced equation of `X` at every point near `p`. -/
theorem IsReducedEquation.eventually [FiniteDimensional ℂ E] (hf : IsReducedEquation X p f) :
    ∀ᶠ q in 𝓝 p, IsReducedEquation X q f := by
  by_cases h0 : ∃ᶠ z in 𝓝 p, f z ≠ 0
  · obtain ⟨U, P, hUo, hpU, -, -, -, hR⟩ := exists_isReducedEquation_of_zeros hf.1 h0 hf.2.1
      univ_mem
    obtain ⟨u, hu, hu0, h⟩ := (hR p hpU).exists_unit hf
    filter_upwards [hUo.mem_nhds hpU, h.eventually_nhds, hu.eventually_analyticAt,
      hu.continuousAt.eventually_ne hu0] with q hq h1 h2 h3
    exact (hR q hq).of_unit h2 h3 h1
  · have hf0 : ∀ᶠ z in 𝓝 p, f z = 0 := (not_frequently.1 h0).mono fun z ↦ not_not.1
    filter_upwards [hf.1.eventually_analyticAt, hf.2.1.eventually_nhds,
      hf0.eventually_nhds] with q hq h1 h2
    refine ⟨hq, h1, fun g _ hv ↦ ⟨0, analyticAt_const, ?_⟩⟩
    filter_upwards [hv, h1, h2] with z hz hz1 hz2
    rw [hz (hz1.2 hz2), Pi.zero_apply, zero_mul]

/-! ### Regular equations -/

/-- A regular equation is not identically zero near the point. -/
theorem IsRegularEquation.frequently_ne_zero (hg : IsRegularEquation X p g) :
    ∃ᶠ z in 𝓝 p, g z ≠ 0 := by
  intro hcon
  have h0 : g =ᶠ[𝓝 p] fun _ ↦ 0 := hcon.mono fun _ ↦ not_not.1
  exact hg.2.1 (by rw [h0.fderiv_eq, fderiv_const_apply])

/-- A regular equation is a unit times any reduced equation. -/
theorem IsRegularEquation.exists_unit (hg : IsRegularEquation X p g)
    (hf : IsReducedEquation X p f) :
    ∃ u : E → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧ g =ᶠ[𝓝 p] fun z ↦ u z * f z := by
  obtain ⟨k, hk, hgk⟩ := hf.dvd hg.1 (hg.2.2.mono fun z hz ↦ hz.1)
  refine ⟨k, hk, fun hk0 ↦ ?_, hgk⟩
  by_cases hp : p ∈ X
  · refine hg.2.1 ?_
    rw [hgk.fderiv_eq, fderiv_fun_mul hk.differentiableAt hf.1.differentiableAt, hk0,
      hf.apply_eq_zero_iff.2 hp]
    ext v
    simp
  · refine hp (hg.2.2.self_of_nhds.2 ?_)
    have h : g p = k p * f p := hgk.self_of_nhds
    rw [h, hk0, zero_mul]

/-- A regular equation of `X` is a reduced equation of `X`. -/
theorem IsRegularEquation.isReducedEquation [FiniteDimensional ℂ E]
    (hg : IsRegularEquation X p g) : IsReducedEquation X p g := by
  obtain ⟨U, P, -, hpU, -, -, -, hR⟩ := exists_isReducedEquation_of_zeros hg.1
    hg.frequently_ne_zero hg.2.2 univ_mem
  obtain ⟨u, hu, hu0, h⟩ := hg.exists_unit (hR p hpU)
  exact (hR p hpU).of_unit hu hu0 h

/-- A regular equation of `X` at `p` is one at every point near `p`. -/
theorem IsRegularEquation.eventually (hg : IsRegularEquation X p g) :
    ∀ᶠ q in 𝓝 p, IsRegularEquation X q g := by
  filter_upwards [hg.1.eventually_analyticAt, hg.2.2.eventually_nhds,
    hg.1.fderiv.continuousAt.eventually_ne hg.2.1] with q h1 h2 h3
  exact ⟨h1, h3, h2⟩

end Tesi.Cousin
