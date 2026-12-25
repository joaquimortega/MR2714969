/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Torus.Logarithm
public import TesiOrtegaCerda.Chapter2.Torus.SlicePoles
public import TesiOrtegaCerda.Chapter2.Torus.Projection

/-!
# M22: divisors that agree near the torus (chapter 2, Proposition 2.2, in the polydisc of `ℂⁿ`)

`proposition2_2`: if the divisor of `H` agrees near `Tⁿ` with the divisor of a bounded function,
it is the divisor of a bounded function. `rudin_polydisc`: Rudin's theorem, the case without zeros
near `Tⁿ`. Both also for an arbitrary neighbourhood of the torus (`…_nhds`).

A divisor is given here by a holomorphic function `H` on the polydisc with this divisor; that
every divisor has such a function is Theorem 1.3 of chapter 0 (`Cousin.theorem1_3_divisor`).

Blueprint `M22_RudinDn.md`; the proof is section C of `reviews/rv5_M21_M22.md`. With `q = H / h`
near `Tⁿ`: `q = z ^ m e ^ g` (`exists_log_corner`), the slices of `q` have a uniformly bounded
number of poles (`exists_denominator`), so the negative parts of the Laurent series of `g` are
bounded (`norm_lminus_le_of_denominator`) and `g = G + bounded` with `G` holomorphic in `Dⁿ`
(`exists_sub_bounded`). Then `f = H e ^ (-G)`.

## Implementation notes

* SIMPLIFICATION: the thesis separates the irreducible components of the divisors, uses twice that
  divisors of `Dⁿ` are principal and quotes Rudin's theorem. Here there are no components, and
  Rudin's theorem is a consequence of the same proof. That `X = div H` with a global `H` is
  Theorem 1.3 of chapter 0.
* NOTEBOOK: the boundedness of `h` is only used on a corner.
-/

@[expose] public section

open Metric Set Filter Topology Complex Polynomial
open scoped Real

namespace Tesi.Torus

variable {n : ℕ} {r : ℝ}

/-- One step of `exists_sub_bounded`: the bound for the part with nonnegative exponents in one
more variable. -/
theorem norm_sub_extPlus_le {g G : (Fin n → ℂ) → ℂ} (hr : 0 ≤ r)
    (hg : DifferentiableOn ℂ g (corner n r)) {j : Fin n} {z : Fin n → ℂ} {r' σ M K : ℝ}
    (hrr' : r ≤ r') (hr'σ : r' < σ) (hz : z ∈ corner n r) (hσz : σ < ‖z j‖)
    (hz' : ∀ ξ ∈ sphere (0 : ℂ) σ, Function.update z j ξ ∈ corner n r')
    (hG : DifferentiableOn ℂ (fun ζ ↦ G (Function.update z j ζ)) (COC.annulus r 1))
    (hM : ∀ y ∈ corner n r', ‖g y - G y‖ ≤ M) (hzr : z ∈ corner n r')
    (hK : ‖COC.lminus σ (fun ζ ↦ g (Function.update z j ζ)) (z j)‖ ≤ K) :
    ‖g z - extPlus r (fun ζ ↦ G (Function.update z j ζ)) (z j)‖
      ≤ M + K + σ / (‖z j‖ - σ) * M := by
  set F : ℂ → ℂ := fun ζ ↦ g (Function.update z j ζ)
  set F' : ℂ → ℂ := fun ζ ↦ G (Function.update z j ζ) with hF'
  have hσ0 : 0 < σ := (hr.trans hrr').trans_lt hr'σ
  have hrσ : r < σ := hrr'.trans_lt hr'σ
  have hsph : sphere (0 : ℂ) σ ⊆ COC.annulus r 1 :=
    COC.sphere_subset_annulus hrσ (hσz.trans (hz j).2)
  have hFc : ContinuousOn F (sphere 0 σ) :=
    (differentiableOn_slice hg hz j).continuousOn.mono hsph
  have hF'c : ContinuousOn F' (sphere 0 σ) := hG.continuousOn.mono hsph
  have hDc : ContinuousOn (fun ζ ↦ F ζ - F' ζ) (sphere 0 σ) := hFc.sub hF'c
  have h1 : extPlus r F' (z j) + COC.lminus σ F' (z j) = G z := by
    have := extPlus_add_lminus hr hG hrσ hσz (hz j).2
    simpa only [hF', Function.update_eq_self] using this
  have h2 : COC.lminus σ F (z j)
      = COC.lminus σ F' (z j) + COC.lminus σ (fun ζ ↦ F ζ - F' ζ) (z j) := by
    rw [← COC.lminus_add hσ0.le hF'c hDc hσz.ne']
    simp only [add_sub_cancel]
  have h3 : ‖COC.lminus σ (fun ζ ↦ F ζ - F' ζ) (z j)‖ ≤ σ / (‖z j‖ - σ) * M := by
    have hne : ∀ ξ ∈ sphere (0 : ℂ) σ, z j - ξ ≠ 0 := fun ξ hξ h0 ↦ by
      rw [sub_eq_zero.1 h0, mem_sphere_zero_iff_norm.1 hξ] at hσz
      exact lt_irrefl _ hσz
    have hc : ContinuousOn (fun ξ ↦ ξ / (z j - ξ) * (F ξ - F' ξ)) (sphere 0 σ) :=
      (continuousOn_id.div (continuousOn_const.sub continuousOn_id) hne).mul hDc
    refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
    refine Real.circleAverage_mono_on_of_le_circle (hc.circleIntegrable hσ0.le).norm fun ξ hξ ↦ ?_
    rw [abs_of_pos hσ0] at hξ
    have hξn := mem_sphere_zero_iff_norm.1 hξ
    have hpos : 0 < ‖z j‖ - σ := by linarith
    rw [norm_mul, norm_div, hξn]
    refine mul_le_mul ?_ (hM _ (hz' ξ hξ)) (norm_nonneg _) (div_nonneg hσ0.le hpos.le)
    refine div_le_div_of_nonneg_left hσ0.le hpos ?_
    rw [← hξn]
    exact norm_sub_norm_le _ _
  have e : g z - extPlus r F' (z j)
      = (g z - G z) + COC.lminus σ F (z j) - COC.lminus σ (fun ζ ↦ F ζ - F' ζ) (z j) := by
    rw [h2, ← h1]
    ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hM z hzr) hK)) h3)

/-- If the negative parts of `g` in each variable are bounded, then `g` differs from a function
holomorphic in the polydisc by a function bounded on a smaller corner. -/
theorem exists_sub_bounded {g : (Fin n → ℂ) → ℂ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (corner n r))
    (hB : ∀ (j : Fin n) (σ : ℝ), r < σ → σ < 1 → ∃ K : ℝ, ∀ z ∈ corner n r, σ < ‖z j‖ →
      ‖COC.lminus σ (fun ζ ↦ g (Function.update z j ζ)) (z j)‖ ≤ K) :
    ∃ G : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∃ r' M : ℝ, r ≤ r' ∧ r' < 1 ∧
      ∀ z ∈ corner n r', ‖g z - G z‖ ≤ M := by
  set U : Finset (Fin n) → Set (Fin n → ℂ) :=
    fun J ↦ univ.pi fun i ↦ if i ∈ J then ball 0 1 else COC.annulus r 1 with hU
  have hUo : ∀ J, IsOpen (U J) := fun J ↦ isOpen_set_pi finite_univ fun i _ ↦ by
    split_ifs
    exacts [isOpen_ball, COC.isOpen_annulus r 1]
  have hcU : ∀ J, corner n r ⊆ U J := fun J z hz i _ ↦ by
    dsimp only
    split_ifs
    exacts [mem_ball_zero_iff.2 (hz i).2, hz i]
  have key : ∀ J : Finset (Fin n), ∃ G : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G (U J) ∧
      ∃ r' M : ℝ, r ≤ r' ∧ r' < 1 ∧ ∀ z ∈ corner n r', ‖g z - G z‖ ≤ M := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have e : U ∅ = corner n r := by simp [hU, corner_eq_pi]
      exact ⟨g, e ▸ hg, r, 0, le_rfl, hr1, fun z _ ↦ by simp⟩
    | insert j J hj ih =>
      obtain ⟨G, hG, r', M, hrr', hr'1, hM⟩ := ih
      have hslice : ∀ z ∈ U (insert j J), ∀ ζ ∈ COC.annulus r 1, Function.update z j ζ ∈ U J := by
        intro z hz ζ hζ i _
        dsimp only
        rcases eq_or_ne i j with rfl | hij
        · rw [ite_eq_right hj, Function.update_self]
          exact hζ
        · have := hz i (mem_univ i)
          simpa only [Finset.mem_insert, hij, false_or, Function.update_of_ne hij] using this
      have hzj : ∀ z ∈ U (insert j J), ‖z j‖ < 1 := fun z hz ↦ by
        have := hz j (mem_univ j)
        dsimp only at this
        rw [ite_eq_left (Finset.mem_insert_self _ _)] at this
        exact mem_ball_zero_iff.1 this
      set G' : (Fin n → ℂ) → ℂ := fun z ↦ extPlus r (fun ζ ↦ G (Function.update z j ζ)) (z j)
      have hG' : DifferentiableOn ℂ G' (U (insert j J)) := by
        refine differentiableOn_extPlus (hUo _) hr hr1 ?_
          (differentiable_pi.1 differentiable_id j).differentiableOn hzj
        exact hG.comp (differentiable_update_prod j).differentiableOn
          fun p hp ↦ hslice p.1 hp.1 p.2 hp.2
      set r'' : ℝ := (r' + 1) / 2 with hr''
      set σ : ℝ := (r' + r'') / 2 with hσ
      have h1 : r' < σ := by linarith
      have h2 : σ < r'' := by linarith
      have h3 : r'' < 1 := by linarith
      obtain ⟨K, hK⟩ := hB j σ (hrr'.trans_lt h1) (h2.trans h3)
      refine ⟨G', hG', r'', M + K + σ / (r'' - σ) * M, by linarith, h3, fun z hz ↦ ?_⟩
      have hzr' : z ∈ corner n r' := corner_mono (h1.trans h2).le hz
      have hzr : z ∈ corner n r := corner_mono hrr' hzr'
      have hσz : σ < ‖z j‖ := h2.trans (hz j).1
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzr')
      have hσ0 : 0 ≤ σ := (hr.trans hrr').trans h1.le
      refine (norm_sub_extPlus_le hr hg hrr' h1 hzr hσz (fun ξ hξ ↦ ?_)
        (hG.comp (differentiable_update z j).differentiableOn fun ζ hζ ↦
          hslice z (hcU _ hzr) ζ hζ) hM hzr' (hK z hzr hσz)).trans ?_
      · refine update_mem_corner hzr' j ⟨?_, ?_⟩
        · rwa [mem_sphere_zero_iff_norm.1 hξ]
        · rw [mem_sphere_zero_iff_norm.1 hξ]
          exact h2.trans h3
      · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hM0)
        exact div_le_div_of_nonneg_left hσ0 (by linarith) (sub_le_sub_right (hz j).1.le _)
  obtain ⟨G, hG, hrest⟩ := key Finset.univ
  have e : U Finset.univ = ball 0 1 := by simp [hU, ball_zero_one_eq_pi]
  exact ⟨G, e ▸ hG, hrest⟩

/-- **The main step**: if `H = h q` near the torus, with `q` holomorphic without zeros there and
`h ≢ 0`, there is `G` holomorphic in the polydisc such that `|q e ^ (-G)|` is bounded above and
below on a corner. -/
theorem exists_bounded_mul_exp {H h q : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hr : 0 < r) (hr1 : r < 1)
    (hq : DifferentiableOn ℂ q (corner n r)) (hq0 : ∀ z ∈ corner n r, q z ≠ 0 ∧ H z = h z * q z)
    (hne : ∃ z ∈ corner n r, h z ≠ 0) :
    ∃ G : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∃ r' c C : ℝ, r ≤ r' ∧ r' < 1 ∧
      0 < c ∧ ∀ z ∈ corner n r', c ≤ ‖q z * exp (-G z)‖ ∧ ‖q z * exp (-G z)‖ ≤ C := by
  obtain ⟨m, g, hg, hqg⟩ := exists_log_corner hr hq fun z hz ↦ (hq0 z hz).1
  have hB : ∀ (j : Fin n) (σ : ℝ), r < σ → σ < 1 → ∃ K : ℝ, ∀ z ∈ corner n r, σ < ‖z j‖ →
      ‖COC.lminus σ (fun ζ ↦ g (Function.update z j ζ)) (z j)‖ ≤ K := by
    intro j σ hσ _
    obtain ⟨N, hN⟩ := exists_denominator hH hh hr.le hr1 hq (fun z hz ↦ (hq0 z hz).2) hne j
    refine ⟨(2 * N + |(m j : ℝ)|) * -Real.log (1 - r / σ), fun z hz hσz ↦ ?_⟩
    obtain ⟨A, hA, hAN, E, hE, hAq⟩ := hN z hz
    set c : ℂ := ∏ i ∈ Finset.univ.erase j, z i ^ m i with hc
    have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
      zpow_ne_zero _ (norm_pos_iff.1 (hr.trans (hz i).1))
    refine norm_lminus_le_of_denominator (q := fun ζ ↦ q (Function.update z j ζ)) hr hr1
      (differentiableOn_slice hg hz j) hc0 (m := m j) (fun ζ hζ ↦ ?_) hA hAN hE hAq hσ hσz (hz j).2
    rw [hqg _ (update_mem_corner hz j hζ), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      Function.update_self, hc, mul_comm (ζ ^ m j)]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  obtain ⟨G, hG, r', M, hrr', hr'1, hM⟩ := exists_sub_bounded hr.le hr1 hg hB
  have hr'0 : 0 < r' := hr.trans_le hrr'
  set a : ℝ := ∏ j, r' ^ |(m j : ℝ)| with ha
  have : 0 < a := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos hr'0 _
  refine ⟨G, hG, r', a * Real.exp (-M), a⁻¹ * Real.exp M, hrr', hr'1, by positivity,
    fun z hz ↦ ?_⟩
  have hzr := corner_mono hrr' hz
  have hnorm : ‖q z * exp (-G z)‖ = (∏ j, ‖z j‖ ^ (m j : ℝ)) * Real.exp ((g z - G z).re) := by
    rw [hqg z hzr, mul_assoc, ← exp_add, norm_mul, norm_prod, norm_exp, ← sub_eq_add_neg]
    simp only [norm_zpow, Real.rpow_intCast]
  have hre : |(g z - G z).re| ≤ M := (abs_re_le_norm _).trans (hM z hz)
  rw [abs_le] at hre
  have hb : ∀ j, r' ^ |(m j : ℝ)| ≤ ‖z j‖ ^ (m j : ℝ) ∧
      ‖z j‖ ^ (m j : ℝ) ≤ (r' ^ |(m j : ℝ)|)⁻¹ := by
    intro j
    have h0 : 0 < ‖z j‖ := hr'0.trans (hz j).1
    have h1 : ‖z j‖ ≤ 1 := (hz j).2.le
    rw [← Real.rpow_neg hr'0.le]
    rcases le_total 0 (m j : ℝ) with hm | hm
    · rw [abs_of_nonneg hm]
      exact ⟨Real.rpow_le_rpow hr'0.le (hz j).1.le hm, (Real.rpow_le_one h0.le h1 hm).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr'0 hr'1.le (neg_nonpos.2 hm))⟩
    · rw [abs_of_nonpos hm, neg_neg]
      exact ⟨(Real.rpow_le_one hr'0.le hr'1.le (neg_nonneg.2 hm)).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 hm),
        Real.rpow_le_rpow_of_nonpos hr'0 (hz j).1.le hm⟩
  rw [hnorm]
  constructor
  · exact mul_le_mul (Finset.prod_le_prod₀ (fun j _ ↦ (Real.rpow_pos_of_pos hr'0 _).le)
      fun j _ ↦ (hb j).1) (Real.exp_le_exp.2 hre.1) (Real.exp_pos _).le
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  · rw [ha, ← Finset.prod_inv_distrib]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun j _ ↦ (hb j).2) (Real.exp_le_exp.2 hre.2) (Real.exp_pos _).le
      (Finset.prod_nonneg fun j _ ↦ inv_nonneg.2 (Real.rpow_nonneg hr'0.le _))

/-- **Maximum principle on the polydisc**: a bound on a corner holds everywhere. -/
theorem norm_le_of_le_on_corner {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : 0 ≤ r) (hr1 : r < 1) {C : ℝ} (hC : ∀ z ∈ corner n r, ‖f z‖ ≤ C) :
    ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ ≤ C := by
  intro z hz
  rw [mem_ball_zero_one_iff] at hz
  obtain ⟨ρ, hρ, hρ1, hzρ⟩ : ∃ ρ : ℝ, r < ρ ∧ ρ < 1 ∧ ∀ j, ‖z j‖ < ρ := by
    set S : Finset ℝ := insert r (Finset.univ.image fun j ↦ ‖z j‖)
    have hS : S.Nonempty := Finset.insert_nonempty _ _
    have h1 : S.max' hS < 1 := (Finset.max'_lt_iff _ _).2 fun x hx ↦ by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hr1
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        exact hz j
    have h2 : r ≤ S.max' hS := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    refine ⟨(S.max' hS + 1) / 2, by linarith, by linarith, fun j ↦ ?_⟩
    have : ‖z j‖ ≤ S.max' hS := Finset.le_max' S ‖z j‖
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j ↦ ‖z j‖) (Finset.mem_univ j)))
    linarith
  have hρ0 : 0 < ρ := hr.trans_lt hρ
  have key : ∀ J : Finset (Fin n), ∀ y : Fin n → ℂ, (∀ j, ‖y j‖ ≤ ρ) → (∀ j ∉ J, ‖y j‖ = ρ) →
      ‖f y‖ ≤ C := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro y _ hy
      refine hC y fun j ↦ ?_
      rw [hy j (Finset.notMem_empty j)]
      exact ⟨hρ, hρ1⟩
    | insert i J hi ih =>
      intro y hy hy'
      have hyb : y ∈ ball (0 : Fin n → ℂ) 1 :=
        mem_ball_zero_one_iff.2 fun j ↦ (hy j).trans_lt hρ1
      have hd : DiffContOnCl ℂ (fun ζ ↦ f (Function.update y i ζ)) (ball 0 ρ) := by
        have h1 := differentiableOn_slice_ball hf hyb i
        exact ⟨h1.mono (ball_subset_ball hρ1.le), h1.continuousOn.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
      have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := C)
        (fun ζ hζ ↦ by
          rw [frontier_ball _ hρ0.ne'] at hζ
          have hζn := mem_sphere_zero_iff_norm.1 hζ
          refine ih _ (fun j ↦ ?_) fun j hj ↦ ?_
          · rcases eq_or_ne j i with rfl | hij
            · rw [Function.update_self, hζn]
            · rw [Function.update_of_ne hij]
              exact hy j
          · rcases eq_or_ne j i with rfl | hij
            · rw [Function.update_self, hζn]
            · rw [Function.update_of_ne hij]
              exact hy' j (by simp [hij, hj]))
        (z := y i) (by
          rw [closure_ball _ hρ0.ne', mem_closedBall_zero_iff]
          exact hy i)
      simpa only [Function.update_eq_self] using this
  exact key Finset.univ z (fun j ↦ (hzρ j).le) fun j hj ↦ absurd (Finset.mem_univ j) hj

/-- A neighbourhood of the torus contains a corner. -/
theorem exists_corner_subset {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U) : ∃ r : ℝ, r < 1 ∧ corner n r ⊆ U ∩ ball 0 1 := by
  have hT : {z : Fin n → ℂ | ∀ j, ‖z j‖ = 1} = univ.pi fun _ ↦ sphere (0 : ℂ) 1 := by
    ext z
    simp
  have hTc : IsCompact {z : Fin n → ℂ | ∀ j, ‖z j‖ = 1} := by
    rw [hT]
    exact isCompact_univ_pi fun _ ↦ isCompact_sphere _ _
  obtain ⟨δ, hδ, hδU⟩ := hTc.exists_thickening_subset_open hU hTU
  refine ⟨max (1 - δ) 0, max_lt (by linarith) one_pos,
    fun z hz ↦ ⟨hδU ?_, corner_subset_ball n _ hz⟩⟩
  have h0 : ∀ j, 0 < ‖z j‖ := fun j ↦ (le_max_right _ _).trans_lt (hz j).1
  refine mem_thickening_iff.2 ⟨fun j ↦ z j / (‖z j‖ : ℂ), fun j ↦ ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (h0 j).ne']
  refine (dist_pi_lt_iff hδ).2 fun j ↦ ?_
  have hne : (‖z j‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (h0 j).ne'
  have e : z j - z j / (‖z j‖ : ℂ) = (z j / (‖z j‖ : ℂ)) * ((‖z j‖ - 1 : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [dist_eq_norm, e, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self (h0 j).ne',
    one_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith [(hz j).2])]
  linarith [(le_max_left (1 - δ) 0).trans_lt (hz j).1]

/-- **Proposition 2.2**: if the divisor of `H` agrees near `Tⁿ` with the divisor of a bounded
function `h`, then it is the divisor of a bounded function. -/
theorem proposition2_2 {H h q : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hb : ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖h z‖ ≤ C) {r : ℝ}
    (hr : r < 1) (hq : DifferentiableOn ℂ q (corner n r))
    (hq0 : ∀ z ∈ corner n r, q z ≠ 0 ∧ H z = h z * q z) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C := by
  set s : ℝ := max r (1 / 2)
  have hs0 : 0 < s := lt_of_lt_of_le one_half_pos (le_max_right _ _)
  have hs1 : s < 1 := max_lt hr (by norm_num)
  have hsub : corner n s ⊆ corner n r := corner_mono (le_max_left _ _)
  by_cases hne : ∃ z ∈ corner n s, h z ≠ 0
  · obtain ⟨G, hG, r', c, C, hsr', hr'1, -, hqG⟩ := exists_bounded_mul_exp hH hh hs0 hs1
      (hq.mono hsub) (fun z hz ↦ hq0 z (hsub hz)) hne
    obtain ⟨Ch, hCh⟩ := hb
    have he : DifferentiableOn ℂ (fun z ↦ exp (-G z)) (ball 0 1) := hG.neg.cexp
    refine ⟨fun z ↦ H z * exp (-G z), _, he, fun z _ ↦ ⟨exp_ne_zero _, rfl⟩, Ch * C,
      norm_le_of_le_on_corner (f := fun z ↦ H z * exp (-G z)) (hH.mul he) (hs0.le.trans hsr')
        hr'1 fun z hz ↦ ?_⟩
    have hzs := corner_mono hsr' hz
    have hzb := corner_subset_ball n _ hz
    rw [(hq0 z (hsub hzs)).2, mul_assoc, norm_mul]
    exact mul_le_mul (hCh z hzb) (hqG z hz).2 (norm_nonneg _) ((norm_nonneg _).trans (hCh z hzb))
  · have hH0 : EqOn H 0 (ball 0 1) := eqOn_zero_of_corner hH hs0.le hs1 fun z hz ↦ by
      have h0 : h z = 0 := by_contra fun h0 ↦ hne ⟨z, hz, h0⟩
      rw [(hq0 z (hsub hz)).2, h0, zero_mul]
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, differentiableOn_const _, fun z hz ↦ ⟨one_ne_zero, ?_⟩, 0,
      fun z _ ↦ by simp⟩
    rw [hH0 hz, Pi.zero_apply, zero_mul]

/-- **Proposition 2.2**, for an arbitrary neighbourhood `U` of `Tⁿ`. -/
theorem proposition2_2_nhds {H h q : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hb : ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖h z‖ ≤ C)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U)
    (hq : DifferentiableOn ℂ q (U ∩ ball 0 1))
    (hq0 : ∀ z ∈ U ∩ ball 0 1, q z ≠ 0 ∧ H z = h z * q z) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ ∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C := by
  obtain ⟨r, hr, hrU⟩ := exists_corner_subset hU hTU
  exact proposition2_2 hH hh hb hr (hq.mono hrU) fun z hz ↦ hq0 z (hrU hz)

/-- **Rudin's theorem in the polydisc**: if `H` has no zeros near `Tⁿ`, its divisor is the divisor
of a bounded function, which is also bounded below near `Tⁿ`. -/
theorem rudin_polydisc {H : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr : r < 1) (h0 : ∀ z ∈ corner n r, H z ≠ 0) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ (∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C) ∧
        ∃ r' : ℝ, r' < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ corner n r', c ≤ ‖f z‖ := by
  set s : ℝ := max r (1 / 2)
  have hs0 : 0 < s := lt_of_lt_of_le one_half_pos (le_max_right _ _)
  have hs1 : s < 1 := max_lt hr (by norm_num)
  have hsub : corner n s ⊆ corner n r := corner_mono (le_max_left _ _)
  obtain ⟨z₀, hz₀⟩ := nonempty_corner n hs0.le hs1
  obtain ⟨G, hG, r', c, C, hsr', hr'1, hc, hb⟩ := exists_bounded_mul_exp hH
    (differentiableOn_const (c := (1 : ℂ))) hs0 hs1
    (hH.mono (corner_subset_ball n s)) (fun z hz ↦ ⟨h0 z (hsub hz), (one_mul _).symm⟩)
    ⟨z₀, hz₀, one_ne_zero⟩
  have he : DifferentiableOn ℂ (fun z ↦ exp (-G z)) (ball 0 1) := hG.neg.cexp
  exact ⟨fun z ↦ H z * exp (-G z), _, he, fun z _ ↦ ⟨exp_ne_zero _, rfl⟩,
    ⟨C, norm_le_of_le_on_corner (f := fun z ↦ H z * exp (-G z)) (hH.mul he) (hs0.le.trans hsr')
      hr'1 fun z hz ↦ (hb z hz).2⟩,
    r', hr'1, c, hc, fun z hz ↦ (hb z hz).1⟩

/-- **Rudin's theorem in the polydisc**, for an arbitrary neighbourhood `U` of `Tⁿ`. -/
theorem rudin_polydisc_nhds {H : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U)
    (h0 : ∀ z ∈ U ∩ ball 0 1, H z ≠ 0) :
    ∃ f e : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ e (ball 0 1) ∧
      (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ (∃ C : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C) ∧
        ∃ r' : ℝ, r' < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ corner n r', c ≤ ‖f z‖ := by
  obtain ⟨r, hr, hrU⟩ := exists_corner_subset hU hTU
  exact rudin_polydisc hH hr fun z hz ↦ h0 z (hrU hz)

end Tesi.Torus
