/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs
import CharpentierOrtegaCerda.Laurent.Log

/-!
# The second Cousin problem from the first one and `Ȟ²(Ω, ℤ) = 0`

Let `f_ij` be the data of a second Cousin problem. On the cover by small balls, the intersections
are convex, so `f_ij = exp(2πi h_ij)`; the sums `h_jk - h_ik + h_ij` are an integer 2-cocycle. Since
`Ȟ²(Ω, ℤ) = 0` the logarithms can be corrected, on a refinement, to an additive cocycle, which the
first Cousin problem solves. The exponentials of the solution are glued back to the original cover.

## Implementation notes

* NOTEBOOK: the thesis states this implication without proof; this is the standard argument.
-/

open Set Metric Complex Filter
open scoped Topology Real

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous integer function on an open set is holomorphic. -/
private theorem differentiableOn_intCast {s : Set E} (hs : IsOpen s) {b : E → ℤ}
    (hb : ContinuousOn b s) : DifferentiableOn ℂ (fun w ↦ (b w : ℂ)) s := by
  intro w hw
  have hev : ∀ᶠ w' in 𝓝 w, b w' = b w :=
    (hb.continuousAt (hs.mem_nhds hw)).eventually ((isOpen_discrete {b w}).mem_nhds rfl)
  have heq : (fun w' ↦ (b w' : ℂ)) =ᶠ[𝓝 w] fun _ ↦ (b w : ℂ) :=
    hev.mono fun w' hw' ↦ by simp only [hw']
  exact ((differentiableAt_const (b w : ℂ)).congr_of_eventuallyEq heq).differentiableWithinAt

/-- An integer function whose cast to `ℂ` is continuous is continuous. -/
private theorem continuousOn_of_intCast {X : Type*} [TopologicalSpace X] {s : Set X} {n : X → ℤ}
    {c : X → ℂ} (hc : ContinuousOn c s) (h : ∀ w ∈ s, (n w : ℂ) = c w) : ContinuousOn n s := by
  refine Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 ?_
  refine (continuous_re.comp_continuousOn hc).congr fun w hw ↦ ?_
  simp [← h w hw]

/-- The logarithms of the data on the intersections of a family of convex open sets define an
integer 2-cocycle. -/
private theorem exists_intCocycle {α : Type*} {B : α → Set E} {φ h : α → α → E → ℂ}
    (hh : ∀ x y, DifferentiableOn ℂ (h x y) (B x ∩ B y))
    (hexp : ∀ x y, ∀ w ∈ B x ∩ B y, exp (2 * π * I * h x y w) = φ x y w)
    (hφ0 : ∀ x y, ∀ w ∈ B x ∩ B y, φ x y w ≠ 0)
    (hsymm : ∀ x y, ∀ w ∈ B x ∩ B y, φ x y w = (φ y x w)⁻¹)
    (hmul : ∀ x y z, ∀ w ∈ B x ∩ B y ∩ B z, φ x y w * φ y z w * φ z x w = 1) :
    ∃ n : α → α → α → E → ℤ, (∀ x y z, ContinuousOn (n x y z) (B x ∩ B y ∩ B z)) ∧
      (∀ x y z, ∀ w ∈ B x ∩ B y ∩ B z, (n x y z w : ℂ) = h y z w - h x z w + h x y w) ∧
      ∀ x y z t, ∀ w ∈ B x ∩ B y ∩ B z ∩ B t,
        n y z t w - n x z t w + n x y t w - n x y z w = 0 := by
  let n : α → α → α → E → ℤ := fun x y z w ↦ ⌊(h y z w - h x z w + h x y w).re⌋
  have hn : ∀ x y z, ∀ w ∈ B x ∩ B y ∩ B z,
      (n x y z w : ℂ) = h y z w - h x z w + h x y w := by
    rintro x y z w ⟨⟨hx, hy⟩, hz⟩
    have h1 : exp (2 * π * I * (h y z w - h x z w + h x y w)) = 1 := by
      rw [mul_add, mul_sub, exp_add, exp_sub, hexp y z w ⟨hy, hz⟩, hexp x z w ⟨hx, hz⟩,
        hexp x y w ⟨hx, hy⟩, div_mul_eq_mul_div, div_eq_one_iff_eq (hφ0 x z w ⟨hx, hz⟩),
        mul_comm]
      have h2 := hmul x y z w ⟨⟨hx, hy⟩, hz⟩
      rwa [hsymm z x w ⟨hz, hx⟩, mul_inv_eq_one₀ (hφ0 x z w ⟨hx, hz⟩)] at h2
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h1
    have h3 : h y z w - h x z w + h x y w = m :=
      mul_left_cancel₀ two_pi_I_ne_zero (hm.trans (mul_comm _ _))
    simp only [n, h3, intCast_re, Int.floor_intCast]
  refine ⟨n, fun x y z ↦ ?_, hn, fun x y z t w hw ↦ ?_⟩
  · have d1 : ContinuousOn (h y z) (B x ∩ B y ∩ B z) :=
      (hh y z).continuousOn.mono fun w hw ↦ ⟨hw.1.2, hw.2⟩
    have d2 : ContinuousOn (h x z) (B x ∩ B y ∩ B z) :=
      (hh x z).continuousOn.mono fun w hw ↦ ⟨hw.1.1, hw.2⟩
    have d3 : ContinuousOn (h x y) (B x ∩ B y ∩ B z) :=
      (hh x y).continuousOn.mono inter_subset_left
    exact continuousOn_of_intCast ((d1.sub d2).add d3) (hn x y z)
  · obtain ⟨⟨⟨hx, hy⟩, hz⟩, ht⟩ := hw
    have key : (n y z t w : ℂ) - n x z t w + n x y t w - n x y z w = 0 := by
      rw [hn y z t w ⟨⟨hy, hz⟩, ht⟩, hn x z t w ⟨⟨hx, hz⟩, ht⟩, hn x y t w ⟨⟨hx, hy⟩, ht⟩,
        hn x y z w ⟨⟨hx, hy⟩, hz⟩]
      ring
    exact_mod_cast key

/-- A solution of the second Cousin problem on a refinement gives a solution on the cover. -/
private theorem exists_of_refinement {ι : Type*} {κ : Type*} {Ω : Set E} {U : ι → Set E}
    {f : ι → ι → E → ℂ} (hU : ∀ i, IsOpen (U i)) (hUΩ : ⋃ i, U i = Ω)
    (hf : ∀ i j, IsUnitOn (f i j) (U i ∩ U j))
    (hsymm : ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = (f j i z)⁻¹)
    (hmul : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i j z * f j k z * f k i z = 1)
    {V : κ → Set E} {s : κ → ι} (hV : ∀ a, IsOpen (V a)) (hVΩ : ⋃ a, V a = Ω)
    (hVU : ∀ a, V a ⊆ U (s a)) {e : κ → E → ℂ} (he : ∀ a, IsUnitOn (e a) (V a))
    (heq : ∀ a a', ∀ z ∈ V a ∩ V a', f (s a) (s a') z = e a z / e a' z) :
    ∃ g : ι → E → ℂ, (∀ i, IsUnitOn (g i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = g i z / g j z := by
  classical
  have hmul' : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i j z * f j k z = f i k z := by
    intro i j k z hz
    have h1 := hmul i j k z hz
    rwa [hsymm k i z ⟨hz.2, hz.1.1⟩,
      mul_inv_eq_one₀ ((hf i k).2 z ⟨hz.1.1, hz.2⟩)] at h1
  have hUs : ∀ i, U i ⊆ Ω := fun i ↦ hUΩ ▸ subset_iUnion U i
  have hex : ∀ i, ∀ z ∈ U i, ∃ a, z ∈ V a := fun i z hz ↦ mem_iUnion.1 (hVΩ.symm ▸ hUs i hz)
  let g : ι → E → ℂ := fun i z ↦
    if hz : ∃ a, z ∈ V a then f i (s hz.choose) z * e hz.choose z else 1
  have hg : ∀ i a, ∀ z ∈ U i ∩ V a, g i z = f i (s a) z * e a z := by
    intro i a z hz
    have hz' : ∃ a, z ∈ V a := ⟨a, hz.2⟩
    simp only [g, dite_eq_left hz']
    set a' := hz'.choose
    have ha' : z ∈ V a' := hz'.choose_spec
    rw [← hmul' i (s a) (s a') z ⟨⟨hz.1, hVU a hz.2⟩, hVU a' ha'⟩, heq a a' z ⟨hz.2, ha'⟩,
      mul_assoc, div_mul_cancel₀ _ ((he a').2 z ha')]
  refine ⟨g, fun i ↦ ⟨?_, fun z hz ↦ ?_⟩, fun i j z hz ↦ ?_⟩
  · have : U i = ⋃ a, U i ∩ V a := by rw [← inter_iUnion, hVΩ, inter_eq_left.2 (hUs i)]
    rw [this]
    refine DifferentiableOn.iUnion_of_isOpen (fun a ↦ ?_) fun a ↦ (hU i).inter (hV a)
    have d1 : DifferentiableOn ℂ (f i (s a)) (U i ∩ V a) :=
      (hf i (s a)).1.mono (inter_subset_inter_right _ (hVU a))
    exact (d1.mul ((he a).1.mono inter_subset_right)).congr (hg i a)
  · obtain ⟨a, ha⟩ := hex i z hz
    rw [hg i a z ⟨hz, ha⟩]
    exact mul_ne_zero ((hf i (s a)).2 z ⟨hz, hVU a ha⟩) ((he a).2 z ha)
  · obtain ⟨a, ha⟩ := hex i z hz.1
    have hs := hVU a ha
    rw [hg i a z ⟨hz.1, ha⟩, hg j a z ⟨hz.2, ha⟩, mul_div_mul_right _ _ ((he a).2 z ha),
      eq_div_iff ((hf j (s a)).2 z ⟨hz.2, hs⟩), hmul' i j (s a) z ⟨hz, hs⟩]

/-- If the first Cousin problem is always solvable in `Ω` and `Ȟ²(Ω, ℤ) = 0`, the second Cousin
problem is always solvable. -/
theorem cousinTwo_of_cechH2Zero {Ω : Set E} (h1 : CousinOne.{u, u} Ω) (h2 : CechH2Zero Ω) :
    CousinTwo.{u, v} Ω := by
  intro ι U f hU hUΩ hf hsymm hmul
  -- the cover by balls
  have hball : ∀ x : Ω, ∃ i, ∃ r > 0, ball (x : E) r ⊆ U i := fun x ↦ by
    have hx : (x : E) ∈ ⋃ i, U i := by rw [hUΩ]; exact x.property
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, Metric.isOpen_iff.1 (hU i) _ hi⟩
  choose σ r hr hrU using hball
  let B : Ω → Set E := fun x ↦ ball (x : E) (r x)
  have hBU : ∀ x y, B x ∩ B y ⊆ U (σ x) ∩ U (σ y) := fun x y ↦ inter_subset_inter (hrU x) (hrU y)
  have hBΩ : ⋃ x, B x = Ω := by
    refine Subset.antisymm (iUnion_subset fun x ↦ (hrU x).trans (hUΩ ▸ subset_iUnion U (σ x)))
      fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩
  -- the logarithms
  have hlog : ∀ x y : Ω, ∃ h : E → ℂ, DifferentiableOn ℂ h (B x ∩ B y) ∧
      ∀ w ∈ B x ∩ B y, exp (2 * π * I * h w) = f (σ x) (σ y) w := fun x y ↦ by
    obtain ⟨Ψ, hΨ, hΨf⟩ := COC.exists_log_of_convex (isOpen_ball.inter isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)) ((hf (σ x) (σ y)).1.mono (hBU x y))
      fun w hw ↦ (hf (σ x) (σ y)).2 w (hBU x y hw)
    refine ⟨fun w ↦ Ψ w / (2 * π * I), hΨ.mul_const (2 * π * I)⁻¹, fun w hw ↦ ?_⟩
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, hΨf w hw]
  choose h hh hexp using hlog
  obtain ⟨n, hnc, hn, hncoc⟩ := exists_intCocycle (B := B) (h := h)
    (φ := fun x y ↦ f (σ x) (σ y)) hh hexp
    (fun x y w hw ↦ (hf _ _).2 w (hBU x y hw)) (fun x y w hw ↦ hsymm _ _ w (hBU x y hw))
    (fun x y z w hw ↦ hmul _ _ _ w ⟨⟨hrU x hw.1.1, hrU y hw.1.2⟩, hrU z hw.2⟩)
  obtain ⟨κ, V, τ, b, hV, hVΩ, hVB, hbc, hb⟩ :=
    h2 Ω B n (fun _ ↦ isOpen_ball) hBΩ hnc hncoc
  -- the additive cocycle on the refinement
  let k : κ → κ → E → ℂ := fun a a' w ↦ h (τ a) (τ a') w - b a a' w
  have hk : ∀ a a' a'', ∀ w ∈ V a ∩ V a' ∩ V a'', k a' a'' w - k a a'' w + k a a' w = 0 := by
    intro a a' a'' w hw
    have e1 := hn (τ a) (τ a') (τ a'') w ⟨⟨hVB a hw.1.1, hVB a' hw.1.2⟩, hVB a'' hw.2⟩
    rw [hb a a' a'' w hw] at e1
    push_cast at e1
    simp only [k]
    linear_combination -e1
  have hk0 : ∀ a, ∀ w ∈ V a, k a a w = 0 := fun a w hw ↦ by
    simpa using hk a a a w ⟨⟨hw, hw⟩, hw⟩
  have hksymm : ∀ a a', ∀ w ∈ V a ∩ V a', k a a' w = -k a' a w := fun a a' w hw ↦ by
    linear_combination hk a a' a w ⟨hw, hw.1⟩ + hk0 a w hw.1
  obtain ⟨g, hg, hgk⟩ := h1 κ V k hV hVΩ
    (fun a a' ↦ ((hh (τ a) (τ a')).mono (inter_subset_inter (hVB a) (hVB a'))).sub
      (differentiableOn_intCast ((hV a).inter (hV a')) (hbc a a')))
    hksymm fun a a' a'' w hw ↦ by
      linear_combination hk a a' a'' w hw + hksymm a'' a w ⟨hw.2, hw.1.1⟩
  -- exponentiation and gluing
  refine exists_of_refinement hU hUΩ hf hsymm hmul (s := fun a ↦ σ (τ a)) hV hVΩ
    (fun a ↦ (hVB a).trans (hrU _)) (e := fun a w ↦ exp (2 * π * I * g a w))
    (fun a ↦ ⟨((hg a).const_mul _).cexp, fun _ _ ↦ exp_ne_zero _⟩) fun a a' w hw ↦ ?_
  have e1 : h (τ a) (τ a') w = g a w - g a' w + b a a' w := by
    rw [← hgk a a' w hw]; simp only [k, sub_add_cancel]
  rw [← hexp (τ a) (τ a') w ⟨hVB a hw.1, hVB a' hw.2⟩, e1, ← exp_sub, ← mul_sub, mul_add,
    exp_add, mul_comm (2 * π * I) (b a a' w : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

end Tesi.Cousin
