/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Mult
public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Quotient

/-!
# The local form of a Cousin datum at a singular point

At each point of the zero set of a Cousin datum, each function of the datum is a unit times the
product of the powers of the reduced equations of the irreducible components through the point.
-/

open Set Metric Filter
open scoped Topology

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type v} {Ω : Set E} {U : ι → Set E} {f : ι → E → ℂ}

/-- A point of the closure in `Ω` of the component of `c` which is regular belongs to the
component, so both components coincide. -/
lemma component_eq_of_mem {Ω X : Set E} {c y : E} (hy : y ∈ regularPart X)
    (h : y ∈ Ω ∩ closure (connectedComponentIn (regularPart X) c)) :
    connectedComponentIn (regularPart X) c = connectedComponentIn (regularPart X) y :=
  connectedComponentIn_eq (mem_connectedComponentIn_of_mem_closure h.2 hy)

namespace LocalModel

variable {p : E} {N : Set E} (L : LocalModel (zeroSet U f) p N)

/-- At a zero over the good set, the equation of a component is a regular equation of `X`. -/
lemma isRegularEquation_equation (hX : IsAnalyticHypersurface Ω (zeroSet U f))
    (hN : N ⊆ Ω) {c : E} {Q : (Fin L.n → ℂ) × ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q (ball 0 L.r ×ˢ univ))
    (hQg : ∀ q : (Fin L.n → ℂ) × ℂ, q.1 ∈ L.good →
      Q q = L.compProd (connectedComponentIn (regularPart (zeroSet U f)) c) q)
    (hQz : ∀ q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ, (Q q = 0 ↔
      L.chart q ∈ closure (connectedComponentIn (regularPart (zeroSet U f)) c)))
    {q : (Fin L.n → ℂ) × ℂ} (hqg : q.1 ∈ L.good) (hqρ : q.2 ∈ ball (0 : ℂ) L.ρ)
    (hqC : L.chart q ∈ connectedComponentIn (regularPart (zeroSet U f)) c) :
    IsRegularEquation (zeroSet U f) (L.chart q) fun y ↦ Q (L.coord y) := by
  classical
  have hqb : q ∈ ball 0 L.r ×ˢ ball (0 : ℂ) L.ρ := ⟨hqg.1, hqρ⟩
  have hQa : AnalyticAt ℂ (fun y ↦ Q (L.coord y)) (L.chart q) :=
    (hQ q ⟨hqg.1, mem_univ _⟩).comp_of_eq (L.analyticAt_coord _) (L.coord_chart _)
  refine ⟨hQa, fun h0 ↦ ?_, ?_⟩
  · obtain ⟨α, J, h⟩ := L.compProd_eventually hqg c
    obtain ⟨-, -, hr, hJ, hprod⟩ := h.self_of_nhds
    have hroot : q.2 ∈ (L.P q.1).roots := by
      refine L.mem_roots_P.2 (L.eval_coord (y := L.chart q) ?_ ?_) |> fun h ↦ by
        rwa [L.coord_chart] at h
      · exact L.chart_mem_box hqb
      · exact (connectedComponentIn_subset _ _ hqC).1
    rw [hr] at hroot
    obtain ⟨j₀, -, hj₀⟩ := Multiset.mem_map.1 hroot
    have hj₀J : j₀ ∈ J := (hJ j₀).1 (by rwa [hj₀])
    have hinj : ∀ j, α j q.1 = q.2 → j = j₀ := fun j hj ↦ by
      have hnd := L.nodup q.1 hqg.1 hqg.2
      change (L.P q.1).roots.Nodup at hnd
      rw [hr] at hnd
      exact Multiset.inj_on_of_nodup_map hnd j (Finset.mem_univ_val j) j₀
        (Finset.mem_univ_val j₀) (hj.trans hj₀.symm)
    have hd : HasDerivAt (fun w ↦ Q (q.1, w)) (∏ j ∈ J.erase j₀, (q.2 - α j q.1)) q.2 := by
      have h1 : HasDerivAt (fun w ↦ (w - α j₀ q.1) * ∏ j ∈ J.erase j₀, (w - α j q.1))
          (∏ j ∈ J.erase j₀, (q.2 - α j q.1)) q.2 := by
        have h2 : DifferentiableAt ℂ (fun w ↦ ∏ j ∈ J.erase j₀, (w - α j q.1)) q.2 :=
          DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.sub_const _
        have := ((hasDerivAt_id q.2).sub_const (α j₀ q.1)).mul h2.hasDerivAt
        exact this.congr_deriv (by simp [hj₀])
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      change Q (q.1, w) = (w - α j₀ q.1) * ∏ j ∈ J.erase j₀, (w - α j q.1)
      rw [hQg (q.1, w) hqg, hprod, Finset.mul_prod_erase J (fun j ↦ w - α j q.1) hj₀J]
    have hline : HasDerivAt (fun t ↦ L.chart (q.1, t)) (L.M (0, 1)) q.2 := by
      have h1 : HasDerivAt (fun t : ℂ ↦ ((q.1, t) : (Fin L.n → ℂ) × ℂ)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact ((L.M.hasFDerivAt).comp_hasDerivAt q.2 h1).const_add p
    have h2 := (hQa.differentiableAt.hasFDerivAt).comp_hasDerivAt q.2 hline
    have h3 : ((fun y ↦ Q (L.coord y)) ∘ fun t ↦ L.chart (q.1, t)) = fun t ↦ Q (q.1, t) :=
      funext fun t ↦ by simp [L.coord_chart]
    rw [h0, h3, zero_apply] at h2
    refine Finset.prod_ne_zero_iff.2 (fun j hj ↦ ?_) (hd.unique h2)
    exact sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hj).1 (hinj j h.symm)
  · obtain ⟨V, hVo, hqV, hVC⟩ := exists_inter_subset_connectedComponentIn hqC
    have hbox : L.box ∈ 𝓝 (L.chart q) := L.isOpen_box.mem_nhds
      (L.chart_mem_box hqb)
    filter_upwards [hVo.mem_nhds hqV, hbox] with w hwV hwb
    have hz := hQz _ hwb
    rw [L.chart_coord] at hz
    rw [hz]
    exact ⟨fun h ↦ subset_closure (hVC ⟨h, hwV⟩),
      fun h ↦ hX.inter_closure_subset c ⟨hN (L.box_subset hwb), h⟩⟩

end LocalModel

end Tesi.Cousin
