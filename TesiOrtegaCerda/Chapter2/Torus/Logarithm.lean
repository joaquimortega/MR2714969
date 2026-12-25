/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Torus.Corner

/-!
# M22: a holomorphic function without zeros on a corner is `z^m e^g`

Blueprint `M22_RudinDn.md`; this is C1 of `reviews/rv5_M21_M22.md`. It is the `n`-variable version
of `COC.exists_log_prod_annulus`.
-/

@[expose] public section

open Metric Set Filter Topology Complex
open scoped Real

namespace Tesi.Torus

variable {n : ℕ} {r : ℝ}

/-- The product of strips which the exponential maps onto the corner. -/
noncomputable def cornerStrip (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) :=
  univ.pi fun _ ↦ Complex.re ⁻¹' Ioo (Real.log r) 0

theorem isOpen_cornerStrip (n : ℕ) (r : ℝ) : IsOpen (cornerStrip n r) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo.preimage Complex.continuous_re

theorem convex_cornerStrip (n : ℕ) (r : ℝ) : Convex ℝ (cornerStrip n r) :=
  convex_pi fun _ _ ↦ (convex_Ioo _ _).linear_preimage Complex.reLm

theorem exp_mem_corner (hr : 0 < r) {w : Fin n → ℂ} (hw : w ∈ cornerStrip n r) :
    (fun j ↦ exp (w j)) ∈ corner n r := by
  intro j
  have h := hw j (mem_univ j)
  rw [norm_exp]
  exact ⟨(Real.log_lt_iff_lt_exp hr).1 h.1, Real.exp_lt_one_iff.2 h.2⟩

theorem mem_cornerStrip_of_exp (hr : 0 < r) {z w : Fin n → ℂ} (hz : z ∈ corner n r)
    (h : ∀ j, exp (w j) = z j) : w ∈ cornerStrip n r := by
  intro j _
  have h1 : Real.exp (w j).re = ‖z j‖ := by rw [← norm_exp, h j]
  have h2 := hz j
  rw [← h1] at h2
  exact ⟨(Real.log_lt_iff_lt_exp hr).2 h2.1, Real.exp_lt_one_iff.1 h2.2⟩

theorem add_mem_cornerStrip {w a : Fin n → ℂ} (hw : w ∈ cornerStrip n r) (ha : ∀ j, (a j).re = 0) :
    w + a ∈ cornerStrip n r := by
  intro j _
  simpa [ha j] using hw j (mem_univ j)

/-- A function on the strips which has the period `2πi` in each variable only depends on the
exponentials. -/
theorem eq_of_exp_eq_of_periodic {Φ : (Fin n → ℂ) → ℂ}
    (hper : ∀ j, ∀ w ∈ cornerStrip n r, Φ (w + Pi.single j (2 * π * I)) = Φ w)
    {w w' : Fin n → ℂ} (hw : w ∈ cornerStrip n r) (h : ∀ j, exp (w' j) = exp (w j)) :
    Φ w' = Φ w := by
  have hre : ∀ (j : Fin n) (k : ℤ) (i : Fin n),
      ((Pi.single j (k * (2 * π * I)) : Fin n → ℂ) i).re = 0 := by
    intro j k i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hint : ∀ (j : Fin n) (k : ℤ), ∀ v ∈ cornerStrip n r,
      Φ (v + Pi.single j (k * (2 * π * I))) = Φ v := by
    intro j k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro v hv
      have e : v + Pi.single j (((k : ℤ) + 1 : ℤ) * (2 * π * I))
          = v + Pi.single j (((k : ℤ) : ℂ) * (2 * π * I)) + Pi.single j (2 * π * I) := by
        rw [add_assoc, ← Pi.single_add]
        push_cast
        ring_nf
      rw [e, hper j _ (add_mem_cornerStrip hv (hre j k)), ih v hv]
    | pred k ih =>
      intro v hv
      have e : v + Pi.single j (((-(k : ℤ)) : ℤ) * (2 * π * I))
          = v + Pi.single j (((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I))
            + Pi.single j (2 * π * I) := by
        rw [add_assoc, ← Pi.single_add]
        push_cast
        ring_nf
      have h1 := hper j _ (add_mem_cornerStrip hv (hre j (-(k : ℤ) - 1)))
      rw [← e, ih v hv] at h1
      exact h1.symm
  choose k hk using fun j ↦ exp_eq_exp_iff_exists_int.1 (h j)
  have hsum : ∀ s : Finset (Fin n), ∀ v ∈ cornerStrip n r,
      Φ (v + ∑ j ∈ s, Pi.single j (k j * (2 * π * I))) = Φ v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro v hv
      rw [Finset.sum_insert hj, ← add_assoc,
        ih _ (add_mem_cornerStrip hv (hre j (k j))), hint j (k j) v hv]
  have e : w' = w + ∑ j, Pi.single j (k j * (2 * π * I)) := by
    rw [Finset.univ_sum_single (fun j ↦ (k j : ℂ) * (2 * π * I))]
    exact funext hk
  rw [e, hsum _ w hw]

/-- A holomorphic function on the strips with the period `2πi` in each variable is a holomorphic
function of the exponentials. -/
theorem exists_comp_exp_eq (hr : 0 < r) {Φ : (Fin n → ℂ) → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (cornerStrip n r))
    (hper : ∀ j, ∀ w ∈ cornerStrip n r, Φ (w + Pi.single j (2 * π * I)) = Φ w) :
    ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g (corner n r) ∧
      ∀ z ∈ corner n r, g z = Φ fun j ↦ log (z j) := by
  refine ⟨fun z ↦ Φ fun j ↦ log (z j), fun z₀ hz₀ ↦ ?_, fun _ _ ↦ rfl⟩
  have h0 : ∀ j, z₀ j ≠ 0 := fun j ↦ norm_pos_iff.1 (hr.trans (hz₀ j).1)
  set L : (Fin n → ℂ) → (Fin n → ℂ) := fun z j ↦ log (z₀ j) + log (z j / z₀ j) with hL
  have hLd : DifferentiableAt ℂ L z₀ := by
    refine differentiableAt_pi.2 fun j ↦ (DifferentiableAt.clog ?_ ?_).const_add _
    · have h : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ z j) z₀ := by fun_prop
      exact h.mul_const _
    · rw [div_self (h0 j)]
      exact one_mem_slitPlane
  have hexp : ∀ z ∈ corner n r, ∀ j, exp (L z j) = z j := by
    intro z hz j
    have hzj : z j ≠ 0 := norm_pos_iff.1 (hr.trans (hz j).1)
    simp only [hL, exp_add]
    rw [exp_log (h0 j), exp_log (div_ne_zero hzj (h0 j)), mul_div_cancel₀ _ (h0 j)]
  have hLmem : L z₀ ∈ cornerStrip n r := mem_cornerStrip_of_exp hr hz₀ (hexp z₀ hz₀)
  have hcomp : DifferentiableAt ℂ (fun z ↦ Φ (L z)) z₀ :=
    (hΦ.differentiableAt ((isOpen_cornerStrip n r).mem_nhds hLmem)).comp z₀ hLd
  refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_corner n r).mem_nhds hz₀] with z hz
  refine eq_of_exp_eq_of_periodic hper (mem_cornerStrip_of_exp hr hz (hexp z hz)) fun j ↦ ?_
  rw [hexp z hz j, exp_log (norm_pos_iff.1 (hr.trans (hz j).1))]

/-- **Logarithm on a corner**: a holomorphic function without zeros on `{r < |z_j| < 1}` is
`∏ z_j ^ m_j * exp g` with `g` holomorphic. -/
theorem exists_log_corner (hr : 0 < r) {q : (Fin n → ℂ) → ℂ}
    (hq : DifferentiableOn ℂ q (corner n r)) (hq0 : ∀ z ∈ corner n r, q z ≠ 0) :
    ∃ (m : Fin n → ℤ) (g : (Fin n → ℂ) → ℂ), DifferentiableOn ℂ g (corner n r) ∧
      ∀ z ∈ corner n r, q z = (∏ j, z j ^ m j) * exp (g z) := by
  have hE : Differentiable ℂ fun w : Fin n → ℂ ↦ fun j ↦ exp (w j) :=
    differentiable_pi.2 fun j ↦ (differentiable_pi.1 differentiable_id j).cexp
  obtain ⟨G, hGd, hG⟩ := COC.exists_log_of_convex (isOpen_cornerStrip n r)
    (convex_cornerStrip n r) (hq.comp hE.differentiableOn fun w hw ↦ exp_mem_corner hr hw)
    fun w hw ↦ hq0 _ (exp_mem_corner hr hw)
  have hre : ∀ (j i : Fin n), ((Pi.single j (2 * π * I) : Fin n → ℂ) i).re = 0 := by
    intro j i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hm : ∀ j : Fin n, ∃ m : ℤ, ∀ w ∈ cornerStrip n r,
      G (w + Pi.single j (2 * π * I)) = G w + m * (2 * π * I) := by
    intro j
    refine COC.exists_int_of_exp_eq (convex_cornerStrip n r).isPreconnected ?_ hGd.continuousOn ?_
    · exact hGd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun w hw ↦ add_mem_cornerStrip hw (hre j)
    · intro w hw
      rw [hG _ (add_mem_cornerStrip hw (hre j)), hG w hw]
      refine congrArg q (funext fun i ↦ ?_)
      rcases eq_or_ne i j with rfl | hij
      · simp [exp_add]
      · simp [hij]
  choose m hm using hm
  set Φ : (Fin n → ℂ) → ℂ := fun w ↦ G w - ∑ j, m j * w j with hΦ
  have hΦd : DifferentiableOn ℂ Φ (cornerStrip n r) :=
    hGd.sub (Differentiable.fun_sum fun j _ ↦
      (differentiable_pi.1 differentiable_id j).const_mul _).differentiableOn
  have hper : ∀ j, ∀ w ∈ cornerStrip n r, Φ (w + Pi.single j (2 * π * I)) = Φ w := by
    intro j w hw
    have e : ∑ i, (m i : ℂ) * (w + Pi.single j (2 * π * I) : Fin n → ℂ) i
        = (∑ i, (m i : ℂ) * w i) + m j * (2 * π * I) := by
      have h1 : ∑ i, (m i : ℂ) * (Pi.single j (2 * π * I) : Fin n → ℂ) i
          = m j * (2 * π * I) := by
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp), Pi.single_eq_same]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1]
    simp only [hΦ, e, hm j w hw]
    ring
  obtain ⟨g, hgd, hg⟩ := exists_comp_exp_eq hr hΦd hper
  refine ⟨m, g, hgd, fun z hz ↦ ?_⟩
  have h0 : ∀ j, exp (log (z j)) = z j := fun j ↦ exp_log (norm_pos_iff.1 (hr.trans (hz j).1))
  have hmem := mem_cornerStrip_of_exp (w := fun j ↦ log (z j)) hr hz h0
  have h1 : q z = exp (G fun j ↦ log (z j)) := by
    rw [hG _ hmem]
    exact congrArg q (funext fun j ↦ (h0 j).symm)
  have h2 : (G fun j ↦ log (z j)) = (∑ j, m j * log (z j)) + g z := by
    rw [hg z hz]
    simp only [hΦ]
    ring
  rw [h1, h2, exp_add, exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [exp_intCast_mul, h0 j]

end Tesi.Torus
