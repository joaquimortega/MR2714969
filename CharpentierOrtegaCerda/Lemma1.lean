/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import CharpentierOrtegaCerda.OneVar

/-!
# M05 — Lemma 1

Constancy of the slice counts along the curve of tori (blueprint `M05_Lemma1.md`).

Let `h` be holomorphic on the bidisc and suppose that `h` has no zeros on the tori
`T_t = T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`.  The number of zeros of the slice `h(·, c)` in the
disc `D_{η₁(t)}` is locally constant in `(t, c)` near `{(t, c) : t ∈ [0,1), |c| = η₂(t)}`
(local constancy, `COC.eventually_zeroCount_eq`), and this parameter set is preconnected
(image of `[0, 1) × ℝ` under `(t, θ) ↦ (t, η₂(t) e^{iθ})`), so the count is a constant `M`.
The second count `N` is obtained by applying the same result to `h ∘ Prod.swap`.  The
neighbourhood `U` of the torus is the product of the interiors of the two sets where the counts
take the values `M`, `N`, intersected with the bidisc.

Degenerate radii `η_i(t) = 0` need no special treatment: `eventually_zeroCount_eq` allows
`ρ₀ = 0` (the zero count in a disc of radius `0` is `0`).

## Main statements

* `COC.eventually_zeroCount_fst_eq`: local constancy of the first count in `(t, c)`.
* `COC.zeroCount_fst_eq_of_mem_torus`: the first count is constant on the curve of tori.
* `COC.lemma1`: Lemma 1 (p. 331), divisor form.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-! ### Symmetry -/

/-- The hypotheses on the radii are symmetric in `η₁, η₂`. -/
theorem IsRadiusCurve.swap {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) : IsRadiusCurve η₂ η₁ :=
  ⟨hη.continuousOn_snd, hη.continuousOn_fst, hη.mapsTo_snd, hη.mapsTo_fst, hη.tendsto_snd,
    hη.tendsto_fst⟩

/-- If `h` avoids the tori `T_{η₁(t)} × T_{η₂(t)}`, then `h ∘ Prod.swap` avoids the tori
`T_{η₂(t)} × T_{η₁(t)}`. -/
theorem AvoidsTori.swap {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ} (hE : AvoidsTori h η₁ η₂) :
    AvoidsTori (fun z : ℂ × ℂ ↦ h z.swap) η₂ η₁ :=
  fun t ht z hz ↦ hE t ht z.swap ⟨hz.2, hz.1⟩

/-- `h ∘ Prod.swap` is holomorphic on the bidisc if `h` is (`differentiableOn_comp_swap` and
`preimage_swap_ball` of `Basic.lean`). -/
theorem differentiableOn_comp_swap_ball {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ h z.swap) (ball 0 1) := by
  simpa only [preimage_swap_ball] using differentiableOn_comp_swap hh

/-! ### Local constancy and constancy of the first count -/

/-- **Local constancy of the first slice count along the curve of tori.**  For `t₀ ∈ [0, 1)` and
`|c₀| = η₂(t₀)`, the number of zeros of `h(·, c)` in `D_{η₁(t)}` equals that of `h(·, c₀)` in
`D_{η₁(t₀)}` for `(t, c)` close to `(t₀, c₀)` with `t ∈ [0, 1)`.  (From `eventually_zeroCount_eq`
composed with `(t, c) ↦ (c, η₁(t))`.) -/
theorem eventually_zeroCount_fst_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {c₀ : ℂ} (hc₀ : ‖c₀‖ = η₂ t₀) :
    ∀ᶠ p in 𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀),
      zeroCount (fun w ↦ h (w, p.2)) (η₁ p.1) = zeroCount (fun w ↦ h (w, c₀)) (η₁ t₀) := by
  have hρ := hη.mapsTo_fst ht₀
  have hc1 : ‖c₀‖ < 1 := hc₀ ▸ (hη.mapsTo_snd ht₀).2
  have H := eventually_zeroCount_eq isOpen_ball hh
    (fun w hw ↦ mem_ball_zero_iff.2 (max_lt (hw.trans_lt hρ.2) hc1))
    (fun w hw ↦ hE t₀ ht₀ (w, c₀) ⟨hw, hc₀⟩)
  have hfst : Tendsto Prod.fst (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀)) (𝓝[Ico 0 1] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt,
      eventually_mem_nhdsWithin.mono fun p hp ↦ hp.1⟩
  have hφ : Tendsto (fun p : ℝ × ℂ ↦ (p.2, η₁ p.1)) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀))
      (𝓝 (c₀, η₁ t₀)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt).prodMk_nhds
      ((hη.continuousOn_fst t₀ ht₀).tendsto.comp hfst)
  exact hφ.eventually H

/-- **The first slice count is constant on the curve of tori**: for `t ∈ [0, 1)` and
`|c| = η₂(t)` it equals its value at `t = 0`, `c = η₂(0)`.  (Preconnectedness of
`[0, 1) × ℝ` and `IsPreconnected.constant`.) -/
theorem zeroCount_fst_eq_of_mem_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ = η₂ t) :
    zeroCount (fun w ↦ h (w, c)) (η₁ t) = zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0) := by
  set S : Set (ℝ × ℝ) := Ico 0 1 ×ˢ univ
  let ψ : ℝ × ℝ → ℝ × ℂ := fun q ↦ (q.1, (η₂ q.1 : ℂ) * Complex.exp (q.2 * Complex.I))
  let F : ℝ × ℝ → ℕ := fun q ↦ zeroCount (fun w ↦ h (w, (ψ q).2)) (η₁ (ψ q).1)
  have hS : IsPreconnected S := isPreconnected_Ico.prod isPreconnected_univ
  have hnorm : ∀ q ∈ S, ‖(ψ q).2‖ = η₂ (ψ q).1 := fun q hq ↦ by
    simp only [ψ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Complex.norm_of_nonneg (hη.mapsTo_snd hq.1).1
  have hcont : ContinuousOn F S := by
    intro q hq
    have hloc := eventually_zeroCount_fst_eq hh hη hE hq.1 (hnorm q hq)
    have hψ : Tendsto ψ (𝓝[S] q) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (ψ q)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun q' hq' ↦
        ⟨hq'.1, mem_univ _⟩⟩
      have h1 : Tendsto (fun q' : ℝ × ℝ ↦ q'.1) (𝓝[S] q) (𝓝[Ico 0 1] q.1) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt,
          eventually_mem_nhdsWithin.mono fun p hp ↦ hp.1⟩
      have h2 : Tendsto (fun q' : ℝ × ℝ ↦ (η₂ q'.1 : ℂ)) (𝓝[S] q) (𝓝 (η₂ q.1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((hη.continuousOn_snd q.1 hq.1).tendsto.comp h1)
      have h3 : Tendsto (fun q' : ℝ × ℝ ↦ Complex.exp (q'.2 * Complex.I)) (𝓝[S] q)
          (𝓝 (Complex.exp (q.2 * Complex.I))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun q' : ℝ × ℝ ↦
          Complex.exp (q'.2 * Complex.I)).continuousAt
      exact (tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt).prodMk_nhds
        (h2.mul h3)
    exact tendsto_const_nhds.congr' ((hψ.eventually hloc).mono fun q' hq' ↦ hq'.symm)
  have key := hS.constant hcont (x := (t, Complex.arg c)) (y := (0, 0)) ⟨ht, mem_univ _⟩
    ⟨left_mem_Ico.2 zero_lt_one, mem_univ _⟩
  have e1 : (η₂ t : ℂ) * Complex.exp (Complex.arg c * Complex.I) = c := by
    rw [← hc]; exact Complex.norm_mul_exp_arg_mul_I c
  simpa [F, ψ, e1] using key

/-- The first slice count keeps its constant value near each point of the circle
`|c| = η₂(t)`, for fixed `t`. -/
theorem eventually_zeroCount_fst_eq_of_mem_torus {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂)
    (hE : AvoidsTori h η₁ η₂) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ = η₂ t) :
    ∀ᶠ c' in 𝓝 c,
      zeroCount (fun w ↦ h (w, c')) (η₁ t) = zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0) := by
  have hT : Tendsto (fun c' : ℂ ↦ (t, c')) (𝓝 c) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t, c)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_const.prodMk continuous_id).tendsto' _ _ rfl,
      Eventually.of_forall fun c' ↦ ⟨ht, mem_univ _⟩⟩
  filter_upwards [hT.eventually (eventually_zeroCount_fst_eq hh hη hE ht hc)] with c' hc'
  rw [hc', zeroCount_fst_eq_of_mem_torus hh hη hE ht hc]

/-! ### Lemma 1 -/

/-- **Lemma 1** (p. 331, divisor form).  Under the hypotheses of Theorem 1 the numbers of zeros of
the slices, `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂) = M` and `∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂) = N`, do not depend on
`t` nor on `z` in a neighbourhood `ϑ_t` of the torus `T_{η₁(t)} × T_{η₂(t)}`. -/
theorem lemma1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (η₁ t) (η₂ t) ⊆ U ∧
      U ⊆ ball 0 1 ∧ ∀ z ∈ U, zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M ∧
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N := by
  have hh' := differentiableOn_comp_swap_ball hh
  have hη' := hη.swap
  have hE' := hE.swap
  refine ⟨zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0),
    zeroCount (fun w ↦ h ((η₁ 0 : ℂ), w)) (η₂ 0), fun t ht ↦ ?_⟩
  set M := zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0)
  set N := zeroCount (fun w ↦ h ((η₁ 0 : ℂ), w)) (η₂ 0)
  let V₂ := interior {c : ℂ | zeroCount (fun w ↦ h (w, c)) (η₁ t) = M}
  let V₁ := interior {c : ℂ | zeroCount (fun w ↦ h (c, w)) (η₂ t) = N}
  refine ⟨(V₁ ×ˢ V₂) ∩ ball 0 1, (isOpen_interior.prod isOpen_interior).inter isOpen_ball,
    fun z hz ↦ ⟨⟨?_, ?_⟩, torus_subset_ball (hη.mapsTo_fst ht).2 (hη.mapsTo_snd ht).2 hz⟩,
    inter_subset_right, fun z hz ↦ ⟨interior_subset hz.1.2, interior_subset hz.1.1⟩⟩
  · exact mem_interior_iff_mem_nhds.mpr
      (eventually_zeroCount_fst_eq_of_mem_torus hh' hη' hE' ht hz.1)
  · exact mem_interior_iff_mem_nhds.mpr
      (eventually_zeroCount_fst_eq_of_mem_torus hh hη hE ht hz.2)

end COC
