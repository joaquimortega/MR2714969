/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TesiOrtegaCerda.Chapter0.Defs
public import TesiOrtegaCerda.Chapter0.Reduced

/-!
# Analytic hypersurfaces are Cousin data

An analytic set of pure dimension `n - 1` is the set of zeros of a Cousin datum: its local
equations are chosen reduced (`exists_reduced_equation`), so the quotient of two of them is
holomorphic without zeros.
-/

open Set Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two functions with the same zeros, each of which divides locally all functions vanishing on
its zeros, define the same divisor. -/
private lemma sameDivisorOn_of_divides {P Q : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hP0 : ∀ q ∈ U, ∃ᶠ z in 𝓝 q, P z ≠ 0) (hQ0 : ∀ q ∈ U, ∃ᶠ z in 𝓝 q, Q z ≠ 0)
    (hPQ : ∀ q ∈ U, ∃ h : E → ℂ, AnalyticAt ℂ h q ∧ P =ᶠ[𝓝 q] fun z ↦ h z * Q z)
    (hQP : ∀ q ∈ U, ∃ h : E → ℂ, AnalyticAt ℂ h q ∧ Q =ᶠ[𝓝 q] fun z ↦ h z * P z) :
    SameDivisorOn P Q U := by
  choose! h hh heq using hPQ
  have hH : ∀ q ∈ U, (fun z ↦ h z z) =ᶠ[𝓝 q] h q := fun q hq ↦ by
    filter_upwards [hU.mem_nhds hq, (heq q hq).eventually_nhds,
      (hh q hq).eventually_analyticAt] with z hz hzq hza
    refine eq_of_frequently_ne_zero (f := h z) (g := h q) (hh z hz).continuousAt
      hza.continuousAt (hQ0 z hz) ?_
    filter_upwards [heq z hz, hzq] with t ht1 ht2 ht0
    exact mul_right_cancel₀ ht0 (ht1.symm.trans ht2)
  refine ⟨fun z ↦ h z z, ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩, fun q hq ↦ (heq q hq).self_of_nhds⟩
  · exact ((hh q hq).congr (hH q hq).symm).differentiableAt.differentiableWithinAt
  · obtain ⟨k, hk, hkeq⟩ := hQP q hq
    have h1 : h q q * k q = 1 := by
      refine eq_of_frequently_ne_zero (f := h q * k) (g := fun _ ↦ 1) ((hh q hq).continuousAt.mul
        hk.continuousAt) continuousAt_const (hP0 q hq) ?_
      filter_upwards [heq q hq, hkeq] with z hz1 hz2 hz0
      refine mul_right_cancel₀ hz0 ?_
      rw [one_mul, Pi.mul_apply, mul_assoc, ← hz2, ← hz1]
    exact left_ne_zero_of_mul_eq_one h1

omit [NormedSpace ℂ E] in
/-- A function which is not identically zero on any open subset of `U` is not identically zero
near any point of `U`. -/
private lemma frequently_ne_zero_of_forall_open {f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (h : ∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ z ∈ W, f z ≠ 0) {q : E} (hq : q ∈ U) :
    ∃ᶠ z in 𝓝 q, f z ≠ 0 := by
  intro hcon
  obtain ⟨W, hW, hWo, hqW⟩ := _root_.eventually_nhds_iff.1 (hcon.and (hU.mem_nhds hq))
  obtain ⟨z, hz, hz0⟩ := h W (fun z hz ↦ (hW z hz).2) hWo ⟨q, hqW⟩
  exact (hW z hz).1 hz0

/-- An analytic set of pure dimension `n - 1` is the set of zeros of a Cousin datum: it has local
equations `f_i` with `f_i / f_j ∈ H*(U_i ∩ U_j)`. -/
theorem IsAnalyticHypersurface.exists_isCousinDatum [FiniteDimensional ℂ E] {Ω X : Set E}
    (hX : IsAnalyticHypersurface Ω X) :
    ∃ (U : Ω → Set E) (f : Ω → E → ℂ), IsCousinDatum Ω U f ∧
      ∀ i, X ∩ U i = {z ∈ U i | f i z = 0} := by
  have key : ∀ p : Ω, ∃ (U : Set E) (P : E → ℂ), IsOpen U ∧ (p : E) ∈ U ∧ U ⊆ Ω ∧
      DifferentiableOn ℂ P U ∧ (∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ z ∈ W, P z ≠ 0) ∧
      (∀ z ∈ U, P z = 0 ↔ z ∈ X) ∧
      ∀ q ∈ U, ∀ g : E → ℂ, AnalyticAt ℂ g q → (∀ᶠ z in 𝓝 q, P z = 0 → g z = 0) →
        ∃ h : E → ℂ, AnalyticAt ℂ h q ∧ g =ᶠ[𝓝 q] fun z ↦ h z * P z := by
    intro p
    obtain ⟨V, f, hVo, hpV, hVΩ, hf, hf0, hXV⟩ := hX.2 p p.property
    obtain ⟨U, P, hUo, hpU, hUV, hP, hP0, hPf, hR⟩ := exists_reduced_equation
      (hf.analyticOnNhd_of_finiteDimensional hVo p hpV)
      (frequently_ne_zero_of_forall_open hVo hf0 hpV) (hVo.mem_nhds hpV)
    refine ⟨U, P, hUo, hpU, hUV.trans hVΩ, hP, hP0, fun z hz ↦ (hPf z hz).trans ?_, hR⟩
    have := Set.ext_iff.1 hXV z
    simp only [mem_inter_iff, mem_ofPred_eq, hUV hz, true_and, and_true] at this
    exact this.symm
  choose U P hUo hpU hUΩ hP hP0 hPX hR using key
  have hPa : ∀ i, ∀ z ∈ U i, AnalyticAt ℂ (P i) z := fun i ↦
    (hP i).analyticOnNhd_of_finiteDimensional (hUo i)
  have hdiv : ∀ i j, ∀ q ∈ U i ∩ U j,
      ∃ h : E → ℂ, AnalyticAt ℂ h q ∧ P i =ᶠ[𝓝 q] fun z ↦ h z * P j z := by
    intro i j q hq
    refine hR j q hq.2 (P i) (hPa i q hq.1) ?_
    filter_upwards [(hUo i).mem_nhds hq.1, (hUo j).mem_nhds hq.2] with z hzi hzj h0
    exact (hPX i z hzi).2 ((hPX j z hzj).1 h0)
  refine ⟨U, P, ⟨hUo, ?_, hP, hP0, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · exact Subset.antisymm (iUnion_subset hUΩ) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hpU _⟩
  · refine sameDivisorOn_of_divides ((hUo i).inter (hUo j))
      (fun q hq ↦ frequently_ne_zero_of_forall_open (hUo i) (hP0 i) hq.1)
      (fun q hq ↦ frequently_ne_zero_of_forall_open (hUo j) (hP0 j) hq.2) (hdiv i j)
      fun q hq ↦ hdiv j i q ⟨hq.2, hq.1⟩
  · ext z
    exact ⟨fun h ↦ ⟨h.2, (hPX i z h.2).2 h.1⟩, fun h ↦ ⟨(hPX i z h.1).1 h.2, h.1⟩⟩

end Tesi.Cousin
