/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Torus.Moments
public import CharpentierOrtegaCerda.OneVar.Factorization

/-!
# M22: the number of poles of the slices is uniformly bounded

`exists_denominator`: if `H = h q` with `q` holomorphic on a corner, there is `N` such that every
slice `q(…, ζ, …)` in the variable `j` becomes holomorphic in the disc after multiplication by a
polynomial of degree at most `N`. The set of the slices with `h ≢ 0` is covered by the closed
sets on which the Hankel determinants of order `N + 1` vanish; Baire and the identity theorem
give that for some `N` they vanish everywhere.

Blueprint `M22_RudinDn.md`; this is C2 of `reviews/rv5_M21_M22.md`.
-/

@[expose] public section

open Metric Set Filter Topology Complex Polynomial
open scoped Real

namespace Tesi.Torus

variable {n : ℕ} {r : ℝ}

theorem differentiableOn_slice {q : (Fin n → ℂ) → ℂ} (hq : DifferentiableOn ℂ q (corner n r))
    {z : Fin n → ℂ} (hz : z ∈ corner n r) (j : Fin n) :
    DifferentiableOn ℂ (fun ζ ↦ q (Function.update z j ζ)) (COC.annulus r 1) :=
  hq.comp (differentiable_update z j).differentiableOn fun _ hζ ↦ update_mem_corner hz j hζ

theorem differentiableOn_slice_ball {h : (Fin n → ℂ) → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) (j : Fin n) :
    DifferentiableOn ℂ (fun ζ ↦ h (Function.update z j ζ)) (ball 0 1) :=
  hh.comp (differentiable_update z j).differentiableOn fun _ hζ ↦ update_mem_ball hz j hζ

/-- The moments of the slices depend holomorphically on the other variables. -/
theorem differentiableOn_moment_slice {q : (Fin n → ℂ) → ℂ}
    (hq : DifferentiableOn ℂ q (corner n r)) (hr : 0 ≤ r) {s : ℝ} (hs : r < s) (hs1 : s < 1)
    (j : Fin n) (k : ℕ) :
    DifferentiableOn ℂ (fun z ↦ moment (fun ζ ↦ q (Function.update z j ζ)) s k) (corner n r) := by
  have hsph : sphere (0 : ℂ) s ⊆ COC.annulus r 1 := COC.sphere_subset_annulus hs hs1
  refine differentiableOn_circleAverage_param (isOpen_corner n r) (hr.trans hs.le) ?_
    fun ζ hζ ↦ ?_
  · refine (continuousOn_snd.pow _).mul (hq.continuousOn.comp
      (differentiable_update_prod j).continuous.continuousOn fun p hp ↦ ?_)
    exact update_mem_corner hp.1 j (hsph hp.2)
  · refine (differentiableOn_const (c := ζ ^ (k + 1))).mul (hq.comp ?_ fun z hz ↦
      update_mem_corner hz j (hsph hζ))
    exact ((differentiable_update_prod j).comp
      (differentiable_id.prodMk (differentiable_const ζ))).differentiableOn

/-- A slice on which `h` does not vanish identically: the moments of `q` satisfy a linear
relation whose length is the degree of the Weierstrass polynomial of `h`. -/
theorem exists_relation_of_ne_zero {H h q : (Fin n → ℂ) → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hh : DifferentiableOn ℂ h (ball 0 1)) (hr : 0 ≤ r)
    (hq : DifferentiableOn ℂ q (corner n r)) (hHq : ∀ z ∈ corner n r, H z = h z * q z)
    {z : Fin n → ℂ} (hz : z ∈ corner n r) (j : Fin n) {s : ℝ} (hs : r < s) (hs1 : s < 1)
    (hne : ∃ ζ ∈ ball (0 : ℂ) 1, h (Function.update z j ζ) ≠ 0) :
    ∃ (N : ℕ) (α : Fin (N + 1) → ℂ), α ≠ 0 ∧
      ∀ k, ∑ b, α b * moment (fun ζ ↦ q (Function.update z j ζ)) s (k + b) = 0 := by
  have hzb := corner_subset_ball n r hz
  set hz' : ℂ → ℂ := fun ζ ↦ h (Function.update z j ζ)
  have hd : DifferentiableOn ℂ hz' (ball 0 1) := differentiableOn_slice_ball hh hzb j
  obtain ⟨ρ, hρ, hρne⟩ : ∃ ρ ∈ Ioo r 1, ∀ w : ℂ, ‖w‖ = ρ → hz' w ≠ 0 := by
    set t : ℝ := (r + 1) / 2 with ht
    have hfin : (closedBall (0 : ℂ) t ∩ {w | hz' w = 0}).Finite := by
      obtain ⟨w₀, hw₀, hw₀ne⟩ := hne
      by_contra hinf
      obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
        (isCompact_closedBall (0 : ℂ) t) inter_subset_left
      have hxb : x ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by linarith) hxK
      have h0 := (hd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball _ _).isPreconnected hxb
        ((accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy ↦ hy.2)
      exact hw₀ne (h0 hw₀)
    obtain ⟨ρ, hρ, hρn⟩ := ((Ioo_infinite (show r < t by linarith)).sdiff
      (hfin.image fun w ↦ ‖w‖)).nonempty
    refine ⟨ρ, ⟨hρ.1, hρ.2.trans (by linarith)⟩, fun w hw h0 ↦ hρn ⟨w, ⟨?_, h0⟩, hw⟩⟩
    rw [mem_closedBall_zero_iff, hw]
    exact hρ.2.le
  have hρ0 : 0 < ρ := hr.trans_lt hρ.1
  obtain ⟨s₀, R, -, hs₀ρ, hρR, hRU, hR0⟩ := COC.exists_annulus_ne_zero isOpen_ball
    hd.continuousOn hρ0 le_rfl (closedBall_subset_ball hρ.2)
    fun w h1 h2 ↦ hρne w (le_antisymm h2 h1)
  obtain ⟨P, hPm, -, -, -, v, hv, hv0, hPv⟩ := COC.exists_eq_polynomial_mul (g := hz')
    (hs₀ρ.trans hρR) (hd.mono hRU) hR0
  refine ⟨P.natDegree, fun b ↦ P.coeff b, fun h0 ↦ ?_, fun k ↦ ?_⟩
  · have := congrFun h0 (Fin.last P.natDegree)
    simp [hPm.coeff_natDegree] at this
  · have hsph : sphere (0 : ℂ) ρ ⊆ COC.annulus r 1 := COC.sphere_subset_annulus hρ.1 hρ.2
    have hqc := (differentiableOn_slice hq hz j).continuousOn.mono hsph
    have h0 : moment (fun ζ ↦ P.eval ζ * q (Function.update z j ζ)) ρ k = 0 := by
      have hG : DifferentiableOn ℂ (fun ζ ↦ H (Function.update z j ζ) / v ζ) (ball 0 (min R 1)) :=
        ((differentiableOn_slice_ball hH hzb j).mono (ball_subset_ball (min_le_right _ _))).div
          (hv.mono (ball_subset_ball (min_le_left _ _)))
          fun w hw ↦ hv0 w (ball_subset_ball (min_le_left _ _) hw)
      refine moment_eq_zero_of_ball hG hρ0.le (lt_min hρR hρ.2) (fun w hw ↦ ?_) k
      have hwR : w ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]
        exact hρR
      have hmem := update_mem_corner hz j (hsph hw)
      have h2 : h (Function.update z j w) = P.eval w * v w := hPv w hwR
      rw [eq_div_iff (hv0 w hwR), hHq _ hmem, h2]
      ring
    rw [moment_polynomial_mul hρ0.le hqc le_rfl] at h0
    rw [← h0, ← Fin.sum_univ_eq_sum_range
      (fun b ↦ P.coeff b * moment (fun ζ ↦ q (Function.update z j ζ)) ρ (k + b))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [moment_eq_of_annulus hr (differentiableOn_slice hq hz j) hs hs1 hρ.1 hρ.2]

/-- **Uniform denominators** for the slices of `q`. -/
theorem exists_denominator {H h q : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hr : 0 ≤ r) (hr1 : r < 1)
    (hq : DifferentiableOn ℂ q (corner n r)) (hHq : ∀ z ∈ corner n r, H z = h z * q z)
    (hne : ∃ z ∈ corner n r, h z ≠ 0) (j : Fin n) :
    ∃ N : ℕ, ∀ z ∈ corner n r, ∃ A : ℂ[X], A ≠ 0 ∧ A.natDegree ≤ N ∧ ∃ E : ℂ → ℂ,
      DifferentiableOn ℂ E (ball 0 1) ∧
        ∀ ζ ∈ COC.annulus r 1, A.eval ζ * q (Function.update z j ζ) = E ζ := by
  set s : ℝ := (r + 1) / 2 with hsdef
  have hs : r < s := by linarith
  have hs1 : s < 1 := by linarith
  set c : (Fin n → ℂ) → ℕ → ℂ := fun z ↦ moment (fun ζ ↦ q (Function.update z j ζ)) s
  set d : (N : ℕ) → (Fin (N + 1) → ℕ) → (Fin n → ℂ) → ℂ :=
    fun N i z ↦ (Matrix.of fun a b : Fin (N + 1) ↦ c z (i a + b)).det with hd
  have hdd : ∀ N i, DifferentiableOn ℂ (d N i) (corner n r) := by
    intro N i
    simp only [hd, Matrix.det_apply', Matrix.of_apply]
    refine DifferentiableOn.fun_sum fun σ _ ↦ DifferentiableOn.const_mul ?_ _
    have hprod : ∀ t : Finset (Fin (N + 1)),
        DifferentiableOn ℂ (fun z ↦ ∏ a ∈ t, c z (i (σ a) + a)) (corner n r) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using differentiableOn_const (c := (1 : ℂ))
      | insert a t ha ih =>
        simp only [Finset.prod_insert ha]
        exact (differentiableOn_moment_slice hq hr hs hs1 j _).mul ih
    exact hprod _
  -- the good slices
  set Ω : Set (Fin n → ℂ) := {z | z ∈ corner n r ∧
    ∃ ζ ∈ ball (0 : ℂ) 1, h (Function.update z j ζ) ≠ 0}
  have hΩo : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    obtain ⟨hzc, ζ, hζ, h0⟩ := hz
    have hmem := update_mem_ball (corner_subset_ball n r hzc) j hζ
    have h1 : ContinuousAt h (Function.update z j ζ) :=
      hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)
    have h2 : Continuous fun y : Fin n → ℂ ↦ Function.update y j ζ := by fun_prop
    have hcont : Tendsto (fun y ↦ h (Function.update y j ζ)) (𝓝 z)
        (𝓝 (h (Function.update z j ζ))) := h1.tendsto.comp h2.continuousAt
    filter_upwards [(isOpen_corner n r).mem_nhds hzc, hcont.eventually_ne h0] with y hy hy0
    exact ⟨hy, ζ, hζ, hy0⟩
  have hΩc : Ω ⊆ corner n r := fun z hz ↦ And.left hz
  have : BaireSpace Ω := hΩo.baireSpace
  have : Nonempty Ω := by
    obtain ⟨z, hz, h0⟩ := hne
    exact ⟨⟨z, hz, z j, mem_ball_zero_iff.2 (hz j).2, by rwa [Function.update_eq_self]⟩⟩
  obtain ⟨N, hN⟩ : ∃ N, (interior {z : Ω | ∀ i, d N i z = 0}).Nonempty := by
    refine nonempty_interior_of_iUnion_of_closed (fun N ↦ ?_) ?_
    · rw [ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
      exact ((hdd N i).continuousOn.mono hΩc).domRestrict
    · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
      obtain ⟨N, α, hα, hrel⟩ := exists_relation_of_ne_zero hH hh hr hq hHq (hΩc z.property)
        j hs hs1
        (And.right z.property)
      exact ⟨N, (exists_relation_iff_det_eq_zero (c z) N).1 ⟨α, hα, hrel⟩⟩
  have hzero : ∀ i, EqOn (d N i) 0 (corner n r) := by
    intro i
    set V : Set (Fin n → ℂ) := Subtype.val '' interior {z : Ω | ∀ i, d N i z = 0}
    have hVo : IsOpen V := hΩo.isOpenMap_subtypeVal _ isOpen_interior
    obtain ⟨x, hx⟩ := hN
    have hxV : (x : Fin n → ℂ) ∈ V := mem_image_of_mem _ hx
    refine ((hdd N i).analyticOnNhd_of_finiteDimensional
      (isOpen_corner n r)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_corner n r) (hΩc x.property) ?_
    filter_upwards [hVo.mem_nhds hxV] with y hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact interior_subset (s := {z : Ω | ∀ i, d N i z = 0}) hy' i
  refine ⟨N, fun z hz ↦ ?_⟩
  obtain ⟨α, hα, hrel⟩ := (exists_relation_iff_det_eq_zero (c z) N).2 fun i ↦ hzero i hz
  set A : ℂ[X] := ∑ b : Fin (N + 1), monomial (b : ℕ) (α b) with hA
  have hcoeff : ∀ b : Fin (N + 1), A.coeff b = α b := by
    intro b
    rw [hA, finsetSum_coeff, Finset.sum_eq_single b]
    · rw [coeff_monomial]
      exact Finsupp.single_eq_same
    · intro b' _ hb'
      rw [coeff_monomial]
      exact Finsupp.single_eq_of_ne (Fin.val_injective.ne hb'.symm)
    · simp
  have hA0 : A ≠ 0 := fun h0 ↦ hα (funext fun b ↦ by rw [← hcoeff b, h0]; simp)
  have hAdeg : A.natDegree ≤ N := by
    refine natDegree_sum_le_of_forall_le _ _ fun b _ ↦ ?_
    exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 b.isLt)
  refine ⟨A, hA0, hAdeg, exists_extension_of_moment
    (F := fun ζ ↦ A.eval ζ * q (Function.update z j ζ)) hr hr1
    ((A.differentiable.differentiableOn).mul (differentiableOn_slice hq hz j)) hs hs1
    (fun k ↦ ?_) |>.imp fun E hE ↦ ⟨hE.1, fun ζ hζ ↦ (hE.2 hζ).symm⟩⟩
  rw [moment_polynomial_mul (hr.trans hs.le) ((differentiableOn_slice hq hz j).continuousOn.mono
    (COC.sphere_subset_annulus hs hs1)) hAdeg, ← Fin.sum_univ_eq_sum_range
    (fun b ↦ A.coeff b * moment (fun ζ ↦ q (Function.update z j ζ)) s (k + b))]
  simp only [hcoeff]
  exact hrel k

end Tesi.Torus
