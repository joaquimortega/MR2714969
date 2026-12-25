/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Theorem1

/-!
# M11 — Section 3: Rudin's theorem with lower bound, Proposition 2 and Theorem 3 (analytic core)

Blueprint `M11_SectionIII.md`.

* `rudin`: Rudin's theorem in the bidisc, with the lower bound `|f| ≥ c` on a smaller corner that
  the proof of Proposition 2 uses without proof (p. 345, "moreover `1/h₂` is bounded in a
  neighbourhood of `Tⁿ`").  Proof: along the radii `ρ_n = rudinRadius r (1 - 1/(n+2))`, the units
  `e_n` of `Theorem1Prime.exists_unit_polydisc` (dilated `lemma4_strong`) satisfy a lower bound
  `|h e_n| ≥ c` on the closed corner `{b ≤ |z_i| ≤ ρ_n}` that does not depend on `n`
  (`le_norm_mul_of_corner`, from `lemma4_corner`); the limit unit of
  `Theorem1Prime.exists_limit_unit` inherits it.
* `prop2_core`, `theorem3_core` (and `theorem3_core'`, the paper's wording): the analytic core of
  the proofs of Proposition 2 (`n = 2`) and Theorem 3 (pp. 345–346).  The decomposition of the
  divisors into irreducible components and the identification of the components meeting `ϑ(T²)`
  (resp. `Δ_r`) are **not** formalized: they are replaced by explicit factorizations `F = F′ F″`,
  `h = h′ h″` of the defining functions, with `F′ ∼ h′` (`SameDivisorOn`) on the whole bidisc.

Uses from other modules: `lemma1`, `lemma2` (M05, M06), `Theorem1.rudinRadius` and its lemmas
(M10), `Theorem1Prime.exists_unit_polydisc`, `Theorem1Prime.exists_limit_unit`,
`Theorem1Prime.dilate`, `Theorem1Prime.zeroCount_comp_mul` (M09), `theorem1` (M10),
`exists_eq_polynomial_mul`, `norm_eval_le_two_pow`, `pow_sub_le_norm_eval`,
`eventually_zeroCount_eq_snd` (M03), `isPreconnected_annulus` (M04),
`norm_le_of_forall_mem_corner` (M02), `analyticOnNhd_of_differentiableOn` (M01) and the API of
`Basic.lean` (M00).
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-! ### One-variable lower bound -/

/-- **One-variable lower bound.**  Let `g` be holomorphic on `D_R` (`R > 1`) without zeros in
`s < |w| < R` (`0 ≤ s`), with at most `d` zeros in `D`, and let `φ` be holomorphic and zero-free on
`D_{R'}` (`R' > 1`).  If `c ≤ |g φ|` on the unit circle, then `c ((a - s)/2)^d ≤ |g φ|` on the
closed annulus `a ≤ |w| ≤ 1` (`s < a`).  (Factor `g = P e`; the minimum principle for the zero-free
`e φ` on the closed disc; `|P(w)| ≥ (|w| - s)^{deg P}`, `|P| ≤ 2^{deg P}` on the circle.) -/
theorem le_norm_mul_of_sphere {g φ : ℂ → ℂ} {R R' s : ℝ} (hR : 1 < R) (hR' : 1 < R')
    (hs : 0 ≤ s) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) {d : ℕ} (hd : zeroCount g 1 ≤ d)
    (hφ : DifferentiableOn ℂ φ (ball 0 R')) (hφ0 : ∀ w ∈ ball (0 : ℂ) R', φ w ≠ 0) {c : ℝ}
    (hc : ∀ w : ℂ, ‖w‖ = 1 → c ≤ ‖g w * φ w‖) {a : ℝ} (ha : s < a) {w : ℂ} (hw : a ≤ ‖w‖)
    (hw1 : ‖w‖ ≤ 1) :
    c * ((a - s) / 2) ^ d ≤ ‖g w * φ w‖ := by
  have hs1 : s < 1 := ha.trans_le (hw.trans hw1)
  have hε : 0 < (a - s) / 2 := by linarith
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)).trans (norm_nonneg _)
  obtain ⟨P, hP, hroots, -, hcount, e, he, he0, hge⟩ :=
    exists_eq_polynomial_mul (hs1.trans hR) hg hne
  have hm : P.natDegree ≤ d := by rw [← hcount 1 hs1 hR]; exact hd
  set m := P.natDegree
  set ψ : ℂ → ℂ := fun w ↦ e w * φ w
  have hsub : ∀ w : ℂ, ‖w‖ < min R R' → ‖w‖ < R ∧ ‖w‖ < R' := fun w hw ↦ lt_min_iff.1 hw
  have hψ : DifferentiableOn ℂ ψ (ball 0 (min R R')) :=
    (he.mono fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢; exact (hsub w hw).1).mul
      (hφ.mono fun w hw ↦ by rw [mem_ball_zero_iff] at hw ⊢; exact (hsub w hw).2)
  have hψ0 : ∀ w ∈ ball (0 : ℂ) (min R R'), ψ w ≠ 0 := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    exact mul_ne_zero (he0 w (mem_ball_zero_iff.2 (hsub w hw).1))
      (hφ0 w (mem_ball_zero_iff.2 (hsub w hw).2))
  have h1R : ∀ w : ℂ, ‖w‖ ≤ 1 → w ∈ ball (0 : ℂ) (min R R') := fun w hw ↦ by
    rw [mem_ball_zero_iff]; exact lt_min (hw.trans_lt hR) (hw.trans_lt hR')
  have hgφ : ∀ w : ℂ, ‖w‖ ≤ 1 → g w * φ w = P.eval w * ψ w := fun w hw ↦ by
    rw [hge w (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 (h1R w hw)).trans_le (min_le_left _ _))),
      mul_assoc]
  have hroots1 : ∀ α ∈ P.roots, ‖α‖ ≤ 1 := fun α hα ↦ (hroots α hα).trans hs1.le
  -- lower bound for `ψ` on the closed disc
  have hcirc : ∀ w : ℂ, ‖w‖ = 1 → ‖(ψ w)⁻¹‖ ≤ 2 ^ m / c := by
    intro w hw
    have h2 := norm_eval_le_two_pow hP hroots1 hw
    have h4 := hc w hw
    rw [hgφ w hw.le, norm_mul] at h4
    have h5 : 0 < ‖ψ w‖ := norm_pos_iff.2 (hψ0 w (h1R w hw.le))
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ h5 hc0]
    nlinarith [norm_nonneg (ψ w)]
  have hdc : DiffContOnCl ℂ (fun w ↦ (ψ w)⁻¹) (ball (0 : ℂ) 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ one_ne_zero]
    exact (hψ.inv hψ0).mono fun w hw ↦ h1R w (mem_closedBall_zero_iff.1 hw)
  have hψlow : ∀ w : ℂ, ‖w‖ ≤ 1 → c / 2 ^ m ≤ ‖ψ w‖ := by
    intro w hw
    have := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdc
      (fun z hz ↦ hcirc z (by simpa [frontier_ball _ one_ne_zero] using hz))
      (z := w) (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw)
    have h5 : 0 < ‖ψ w‖ := norm_pos_iff.2 (hψ0 w (h1R w hw))
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ h5 hc0] at this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hwa : a - s ≤ ‖w‖ - s := by linarith
  have hP1 : (a - s) ^ m ≤ ‖P.eval w‖ :=
    (pow_le_pow_left₀ (by linarith) hwa m).trans
      (pow_sub_le_norm_eval hP hroots (ha.le.trans hw))
  have hε1 : (a - s) / 2 ≤ 1 := by linarith
  calc c * ((a - s) / 2) ^ d ≤ c * ((a - s) / 2) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 hm) hc0.le
    _ = (a - s) ^ m * (c / 2 ^ m) := by rw [div_pow]; ring
    _ ≤ ‖P.eval w‖ * ‖ψ w‖ :=
        mul_le_mul hP1 (hψlow w hw1) (by positivity) (norm_nonneg _)
    _ = ‖g w * φ w‖ := by rw [hgφ w hw1, norm_mul (P.eval w) (ψ w)]

/-! ### The lower bound on a closed corner -/

/-- The number of zeros in `D` of the slice `H(c, ·)` does not depend on `c` in the annulus
`s < |c| < R` (local constancy, `eventually_zeroCount_eq_snd`, and connectedness of the annulus,
`isPreconnected_annulus`). -/
theorem zeroCount_snd_eq_of_annulus {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R)
    (hs : s < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {c c' : ℂ}
    (hc : s < ‖c‖) (hcR : ‖c‖ < R) (hc' : s < ‖c'‖) (hc'R : ‖c'‖ < R) :
    zeroCount (fun w ↦ H (c, w)) 1 = zeroCount (fun w ↦ H (c', w)) 1 := by
  set N : ℂ → ℕ := fun c ↦ zeroCount (fun w ↦ H (c, w)) 1
  have hloc : ∀ c₀ ∈ annulus s R, ∀ᶠ c in 𝓝 c₀, N c = N c₀ := by
    intro c₀ hc₀
    rw [mem_annulus] at hc₀
    have hev := eventually_zeroCount_eq_snd (isOpen_ball (x := (0 : ℂ × ℂ)) (ε := R)) hH
      (c₀ := c₀) (ρ₀ := 1)
      (fun w hw ↦ by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]; exact ⟨hc₀.2, hw.trans_lt hR⟩)
      (fun w hw ↦ hne (c₀, w) hc₀.1 hc₀.2 (by simp only [hw]; exact hs)
        (by simp only [hw]; exact hR))
    exact ((continuous_id.prodMk continuous_const).tendsto c₀).eventually hev |>.mono fun c hc ↦ hc
  have hcont : ContinuousOn N (annulus s R) := fun c₀ hc₀ ↦
    (continuousAt_const.congr (Filter.EventuallyEq.symm (hloc c₀ hc₀))).continuousWithinAt
  exact (isPreconnected_annulus s R).constant_of_mapsTo (T := Set.univ)
    (isDiscrete_univ_iff.2 inferInstance) hcont
    (fun _ _ ↦ Set.mem_univ _) (mem_annulus.2 ⟨hc, hcR⟩) (mem_annulus.2 ⟨hc', hc'R⟩)

/-- A slice `w ↦ H (w, c)` of a function holomorphic on `D_R²` is holomorphic on `D_R`
(for `|c| < R`). -/
theorem diffOn_fst_ball {H : ℂ × ℂ → ℂ} {R : ℝ} (hH : DifferentiableOn ℂ H (ball 0 R)) {c : ℂ}
    (hc : ‖c‖ < R) : DifferentiableOn ℂ (fun w ↦ H (w, c)) (ball 0 R) :=
  (differentiableOn_slice_fst hH c).mono fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    exact mem_ball_zero_iff_prod.2 ⟨hw, hc⟩

/-- A slice `w ↦ H (c, w)` of a function holomorphic on `D_R²` is holomorphic on `D_R`
(for `|c| < R`). -/
theorem diffOn_snd_ball {H : ℂ × ℂ → ℂ} {R : ℝ} (hH : DifferentiableOn ℂ H (ball 0 R)) {c : ℂ}
    (hc : ‖c‖ < R) : DifferentiableOn ℂ (fun w ↦ H (c, w)) (ball 0 R) :=
  (differentiableOn_slice_snd hH c).mono fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    exact mem_ball_zero_iff_prod.2 ⟨hc, hw⟩

/-- **Lower bound on a closed corner** (complement to `lemma4_strong`, regularized situation).
In the setting of `lemma4_strong`, if `E` is holomorphic and zero-free near `D̄²` and `c ≤ |H E|`
on `T²`, then `c ((a - s)/2)^{2M} ≤ |H E|` on `{a ≤ |z₁| ≤ 1, a ≤ |z₂| ≤ 1}` (`s < a`).  This
replaces the "maximum principle on a product of annuli" of README §3.7, whose inner and mixed
boundary tori are not controlled by `lemma4_strong`. -/
theorem lemma4_corner {H E : ℂ × ℂ → ℂ} {R R' s : ℝ} (hR : 1 < R) (hR' : 1 < R') (hs0 : 0 ≤ s)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M)
    (hE : DifferentiableOn ℂ E (ball 0 R')) (hE0 : ∀ z ∈ ball (0 : ℂ × ℂ) R', E z ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ torus 1 1, c ≤ ‖H z * E z‖) {a : ℝ} (ha : s < a) {z : ℂ × ℂ}
    (hz₁ : a ≤ ‖z.1‖) (hz₁' : ‖z.1‖ ≤ 1) (hz₂ : a ≤ ‖z.2‖) (hz₂' : ‖z.2‖ ≤ 1) :
    c * ((a - s) / 2) ^ (2 * M) ≤ ‖H z * E z‖ := by
  have hs1 : s < 1 := ha.trans_le (hz₁.trans hz₁')
  -- step 1: `|z₂| = 1`
  have step1 : ∀ w₂ : ℂ, ‖w₂‖ = 1 → ∀ w₁ : ℂ, a ≤ ‖w₁‖ → ‖w₁‖ ≤ 1 →
      c * ((a - s) / 2) ^ M ≤ ‖H (w₁, w₂) * E (w₁, w₂)‖ := by
    intro w₂ hw₂ w₁ hw₁ hw₁'
    refine le_norm_mul_of_sphere (g := fun w ↦ H (w, w₂)) (φ := fun w ↦ E (w, w₂)) hR hR' hs0
      (diffOn_fst_ball hH (by rw [hw₂]; exact hR)) (fun w hw hwR ↦ hne (w, w₂) hw hwR
        (by simp only [hw₂]; exact hs1) (by simp only [hw₂]; exact hR)) ?_
      (diffOn_fst_ball hE (by rw [hw₂]; exact hR')) (fun w hw ↦ hE0 (w, w₂) ?_) ?_ ha hw₁ hw₁'
    · exact Nat.le_of_add_right_le (hM (1, w₂) ⟨by simp, hw₂⟩)
    · rw [mem_ball_zero_iff] at hw
      rw [mem_ball_zero_iff_prod]
      exact ⟨hw, hw₂ ▸ hR'⟩
    · intro w hw
      exact hc (w, w₂) ⟨hw, hw₂⟩
  -- step 2
  have hz₁ne : ‖z.1‖ ≠ 0 := (hs0.trans_lt (ha.trans_le hz₁)).ne'
  have hcount : zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M := by
    have hunit : ‖z.1 / (‖z.1‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hz₁ne]
    rw [zeroCount_snd_eq_of_annulus hR hs1 hH hne (c' := z.1 / (‖z.1‖ : ℂ))
      (ha.trans_le hz₁) (hz₁'.trans_lt hR) (by rw [hunit]; exact hs1) (by rw [hunit]; exact hR)]
    exact Nat.le_of_add_left_le (hM (z.1 / (‖z.1‖ : ℂ), 1) ⟨hunit, by simp⟩)
  have hz₁R : ‖z.1‖ < R := hz₁'.trans_lt hR
  have hz₁R' : ‖z.1‖ < R' := hz₁'.trans_lt hR'
  have key := le_norm_mul_of_sphere (g := fun w ↦ H (z.1, w)) (φ := fun w ↦ E (z.1, w))
    (c := c * ((a - s) / 2) ^ M) hR hR' hs0 (diffOn_snd_ball hH hz₁R)
    (fun w hw hwR ↦ hne (z.1, w) (ha.trans_le hz₁) hz₁R hw hwR) hcount
    (diffOn_snd_ball hE hz₁R') (fun w hw ↦ hE0 (z.1, w) (by
      rw [mem_ball_zero_iff] at hw
      rw [mem_ball_zero_iff_prod]
      exact ⟨hz₁R', hw⟩))
    (fun w hw ↦ step1 w hw z.1 hz₁ hz₁') ha hz₂ hz₂'
  calc c * ((a - s) / 2) ^ (2 * M) = c * ((a - s) / 2) ^ M * ((a - s) / 2) ^ M := by
        rw [two_mul, pow_add, mul_assoc]
    _ ≤ ‖H (z.1, z.2) * E (z.1, z.2)‖ := key
    _ = ‖H z * E z‖ := rfl

/-- Norms of the coordinates of a dilation by `ρ > 0`. -/
theorem norm_dilate {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ × ℂ) :
    ‖(Theorem1Prime.dilate ρ ρ w).1‖ = ρ * ‖w.1‖ ∧
      ‖(Theorem1Prime.dilate ρ ρ w).2‖ = ρ * ‖w.2‖ := by
  simp only [Theorem1Prime.dilate_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ, and_self]

/-- The zero counts of the slices of `h ∘ dilate ρ ρ` at radius `1` are those of the slices of
`h` at radius `ρ` (`ρ > 0`). -/
theorem zeroCount_slices_dilate {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ × ℂ) :
    zeroCount (fun w ↦ h (Theorem1Prime.dilate ρ ρ (w, z.2))) 1 =
        zeroCount (fun v ↦ h (v, (ρ : ℂ) * z.2)) ρ ∧
      zeroCount (fun w ↦ h (Theorem1Prime.dilate ρ ρ (z.1, w))) 1 =
        zeroCount (fun v ↦ h ((ρ : ℂ) * z.1, v)) ρ := by
  constructor
  · simpa [Theorem1Prime.dilate_apply] using
      Theorem1Prime.zeroCount_comp_mul (g := fun v ↦ h (v, (ρ : ℂ) * z.2)) hρ 1
  · simpa [Theorem1Prime.dilate_apply] using
      Theorem1Prime.zeroCount_comp_mul (g := fun v ↦ h ((ρ : ℂ) * z.1, v)) hρ 1

/-- The dilation `h ∘ dilate ρ ρ` of a function without zeros on `corner s` has no zeros on the
product of annuli `{s/ρ < |w_i| < ρ⁻¹}`. -/
theorem ne_zero_dilate {h : ℂ × ℂ → ℂ} {s ρ : ℝ} (hρ : 0 < ρ) (hne : ∀ z ∈ corner s, h z ≠ 0)
    (w : ℂ × ℂ) (h1 : s / ρ < ‖w.1‖) (h2 : ‖w.1‖ < ρ⁻¹) (h3 : s / ρ < ‖w.2‖)
    (h4 : ‖w.2‖ < ρ⁻¹) : h (Theorem1Prime.dilate ρ ρ w) ≠ 0 := by
  have hlt : ∀ x : ℝ, x < ρ⁻¹ → ρ * x < 1 := fun x hx ↦
    (mul_lt_mul_of_pos_left hx hρ).trans_eq (mul_inv_cancel₀ hρ.ne')
  refine hne _ ?_
  rw [corner, mem_ofPred_eq, (norm_dilate hρ w).1, (norm_dilate hρ w).2]
  refine ⟨?_, hlt _ h2, ?_, hlt _ h4⟩
  · rw [mul_comm]; exact (div_lt_iff₀ hρ).1 h1
  · rw [mul_comm]; exact (div_lt_iff₀ hρ).1 h3

/-- **Lower bound on a closed corner at radius `ρ`** (`lemma4_corner` transported by the dilation
`Theorem1Prime.dilate ρ ρ`).  Let `h` be holomorphic on `D²` without zeros on `corner s`
(`0 ≤ s < ρ < 1`) with slice counts at most `K` on `T_ρ × T_ρ`, and `e` holomorphic and zero-free
on `D_{ρ'} × D_{ρ'}` (`ρ < ρ'`).  If `c ≤ |h e|` on `T_ρ × T_ρ`, then `c ((a - s)/2)^{2K} ≤ |h e|`
on `{a ≤ |z_i| ≤ ρ}` (`s < a`). -/
theorem le_norm_mul_of_corner {h e : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {s ρ ρ' : ℝ} (hs : 0 ≤ s) (hsρ : s < ρ) (hρ : ρ < 1) (hρρ' : ρ < ρ')
    (hne : ∀ z ∈ corner s, h z ≠ 0) {K : ℕ}
    (hK : ∀ z ∈ torus ρ ρ,
      zeroCount (fun w ↦ h (w, z.2)) ρ + zeroCount (fun w ↦ h (z.1, w)) ρ ≤ K)
    (he : DifferentiableOn ℂ e (ball 0 ρ')) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) ρ', e z ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ torus ρ ρ, c ≤ ‖h z * e z‖) {a : ℝ} (ha : s < a) {z : ℂ × ℂ}
    (hz₁ : a ≤ ‖z.1‖) (hz₁' : ‖z.1‖ ≤ ρ) (hz₂ : a ≤ ‖z.2‖) (hz₂' : ‖z.2‖ ≤ ρ) :
    c * ((a - s) / 2) ^ (2 * K) ≤ ‖h z * e z‖ := by
  have hρp : 0 < ρ := hs.trans_lt hsρ
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)).trans (norm_nonneg _)
  have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρp
  have hρR : 1 < ρ⁻¹ := (one_lt_inv₀ hρp).2 hρ
  have hρ'R : 1 < ρ' / ρ := (one_lt_div hρp).2 hρρ'
  have hlt' : ∀ x : ℝ, x < ρ' / ρ → ρ * x < ρ' := fun x hx ↦
    (mul_lt_mul_of_pos_left hx hρp).trans_eq (mul_div_cancel₀ _ hρp.ne')
  have hH : DifferentiableOn ℂ (fun w ↦ h (Theorem1Prime.dilate ρ ρ w)) (ball 0 ρ⁻¹) :=
    Theorem1Prime.differentiableOn_comp_dilate hh hρp hρp (by rw [inv_mul_cancel₀ hρp.ne'])
      (by rw [inv_mul_cancel₀ hρp.ne'])
  have hne' := ne_zero_dilate hρp hne
  have hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ h (Theorem1Prime.dilate ρ ρ (w, z.2))) 1 +
        zeroCount (fun w ↦ h (Theorem1Prime.dilate ρ ρ (z.1, w))) 1 ≤ K := by
    intro z hz
    rw [(zeroCount_slices_dilate (h := h) hρp z).1, (zeroCount_slices_dilate (h := h) hρp z).2]
    exact hK (Theorem1Prime.dilate ρ ρ z) ⟨by rw [(norm_dilate hρp z).1, hz.1, mul_one],
      by rw [(norm_dilate hρp z).2, hz.2, mul_one]⟩
  have hmapsE : ∀ w : ℂ × ℂ, w ∈ ball (0 : ℂ × ℂ) (ρ' / ρ) →
      Theorem1Prime.dilate ρ ρ w ∈ ball (0 : ℂ × ℂ) ρ' := by
    intro w hw
    rw [mem_ball_zero_iff_prod] at hw
    rw [mem_ball_zero_iff_prod, (norm_dilate hρp w).1, (norm_dilate hρp w).2]
    exact ⟨hlt' _ hw.1, hlt' _ hw.2⟩
  have hE' : DifferentiableOn ℂ (fun w ↦ e (Theorem1Prime.dilate ρ ρ w)) (ball 0 (ρ' / ρ)) :=
    he.comp (Theorem1Prime.differentiable_dilate ρ ρ).differentiableOn hmapsE
  have hc' : ∀ w ∈ torus 1 1,
      c ≤ ‖h (Theorem1Prime.dilate ρ ρ w) * e (Theorem1Prime.dilate ρ ρ w)‖ := fun w hw ↦
    hc _ ⟨by rw [(norm_dilate hρp w).1, hw.1, mul_one],
      by rw [(norm_dilate hρp w).2, hw.2, mul_one]⟩
  have hDw : Theorem1Prime.dilate ρ ρ (Theorem1Prime.dilate ρ⁻¹ ρ⁻¹ z) = z :=
    Theorem1Prime.dilate_dilate_inv hρp.ne' hρp.ne' z
  have hnw := norm_dilate hρinv z
  have key := lemma4_corner (H := fun w ↦ h (Theorem1Prime.dilate ρ ρ w))
    (E := fun w ↦ e (Theorem1Prime.dilate ρ ρ w)) (R := ρ⁻¹) (R' := ρ' / ρ) (s := s / ρ) hρR hρ'R
    (div_nonneg hs hρp.le) hH hne' hM hE' (fun w hw ↦ he0 _ (hmapsE w hw)) hc'
    (a := a / ρ) (div_lt_div_of_pos_right ha hρp) (z := Theorem1Prime.dilate ρ⁻¹ ρ⁻¹ z)
    (by rw [hnw.1, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hz₁ hρp.le)
    (by rw [hnw.1, inv_mul_eq_div, div_le_one hρp]; exact hz₁')
    (by rw [hnw.2, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hz₂ hρp.le)
    (by rw [hnw.2, inv_mul_eq_div, div_le_one hρp]; exact hz₂')
  simp only [hDw] at key
  refine le_trans ?_ key
  have hle : (a - s) / 2 ≤ (a / ρ - s / ρ) / 2 := by
    rw [← sub_div]
    have := le_div_self (sub_nonneg.2 ha.le) hρp hρ.le
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hle _) hc0.le

/-! ### Rudin's theorem with lower bound -/

/-- **A unit at radius `ρ` with a lower bound on the corner** (from `exists_unit_polydisc` and
`le_norm_mul_of_corner`).  The lower bound `(1 - r₀/ρ)^K ((b - r₀)/2)^{2K}` on
`{b ≤ |z_i| ≤ ρ}` is uniform as `ρ → 1`. -/
theorem exists_unit_corner_bound {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₀ ρ : ℝ} (hr₀ : 0 ≤ r₀) (hrρ : r₀ < ρ) (hρ : ρ < 1) (hne : ∀ z ∈ corner r₀, h z ≠ 0)
    {K : ℕ} (hK : ∀ z ∈ torus ρ ρ,
      zeroCount (fun w ↦ h (w, z.2)) ρ + zeroCount (fun w ↦ h (z.1, w)) ρ ≤ K) :
    ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (Theorem1Prime.polydisc ρ ρ) ∧
      (∀ z ∈ Theorem1Prime.polydisc ρ ρ, e z ≠ 0) ∧
      (∀ z ∈ Theorem1Prime.polydisc ρ ρ, ‖h z * e z‖ ≤ 2 ^ K) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ ρ ∧
      ∀ b : ℝ, r₀ < b → ∀ z : ℂ × ℂ, b ≤ ‖z.1‖ → ‖z.1‖ ≤ ρ → b ≤ ‖z.2‖ → ‖z.2‖ ≤ ρ →
        (1 - r₀ / ρ) ^ K * ((b - r₀) / 2) ^ (2 * K) ≤ ‖h z * e z‖ := by
  have hρp : 0 < ρ := hr₀.trans_lt hrρ
  obtain ⟨R', hR', e, he, he0, hup, hlow, hlog⟩ := Theorem1Prime.exists_unit_polydisc hh hρp hρp
    (div_nonneg hr₀ hρp.le) ((div_lt_one hρp).2 hrρ) (R := ρ⁻¹) ((one_lt_inv₀ hρp).2 hρ)
    (by rw [inv_mul_cancel₀ hρp.ne']) (by rw [inv_mul_cancel₀ hρp.ne'])
    (ne_zero_dilate hρp hne) hK
  have hρR : ρ < R' * ρ := lt_mul_of_one_lt_left hρp hR'
  have hsub : Theorem1Prime.polydisc ρ ρ ⊆ Theorem1Prime.polydisc (R' * ρ) (R' * ρ) :=
    fun z hz ↦ Theorem1Prime.mem_polydisc.2
      ⟨(Theorem1Prime.mem_polydisc.1 hz).1.trans hρR,
        (Theorem1Prime.mem_polydisc.1 hz).2.trans hρR⟩
  have hball : ball (0 : ℂ × ℂ) (R' * ρ) = Theorem1Prime.polydisc (R' * ρ) (R' * ρ) := by
    ext z; rw [mem_ball_zero_iff_prod, Theorem1Prime.mem_polydisc]
  refine ⟨e, he.mono hsub, fun z hz ↦ he0 z (hsub hz), fun z hz ↦ ?_, hlog,
    fun b hb z hz₁ hz₁' hz₂ hz₂' ↦ ?_⟩
  · exact hup z (Theorem1Prime.mem_polydisc.1 hz).1.le (Theorem1Prime.mem_polydisc.1 hz).2.le
  · exact le_norm_mul_of_corner hh hr₀ hrρ hρ hρR hne hK (hball ▸ he)
      (fun z hz ↦ he0 z (hball ▸ hz)) hlow hb hz₁ hz₁' hz₂ hz₂'

/-- **Rudin's theorem in the bidisc** ([Ru1]; Remark 1 after Theorem 1, p. 328), with the lower
bound near `T²` used in the proof of Proposition 2 (p. 345: "moreover `1/h₂` is bounded in a
neighbourhood of `Tⁿ`"). -/
theorem rudin {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) ∧
      ∃ r' < 1, ∃ c > 0, ∀ z ∈ corner r', c ≤ ‖f z‖ := by
  set r₀ := max r 0 with hr₀def
  have hr₀0 : 0 ≤ r₀ := le_max_right _ _
  have hr₀1 : r₀ < 1 := max_lt hr one_pos
  have hne₀ : ∀ z ∈ corner r₀, h z ≠ 0 := fun z hz ↦ hne z (corner_anti (le_max_left r 0) hz)
  set η := Theorem1.rudinRadius r with hηdef
  have hη := Theorem1.isRadiusCurve_rudinRadius hr
  have hE := Theorem1.avoidsTori_rudinRadius hr hne
  obtain ⟨M, N, hMN⟩ := lemma1 hh hη hE
  obtain ⟨A, hA, -⟩ := lemma2 hh hη hE
  obtain ⟨t, ht, htl⟩ := Theorem1.exists_seq_radii hη
  set b : ℝ := (1 + r₀) / 2 with hb
  have hb1 : b < 1 := by rw [hb]; linarith
  have hr₀b : r₀ < b := by rw [hb]; linarith
  have hρb : ∀ n, b ≤ η (t n) := fun n ↦ by
    have := (ht n).1.1
    simp only [hηdef, Theorem1.rudinRadius, hb, ← hr₀def]
    nlinarith
  have hρ1 : ∀ n, η (t n) < 1 := fun n ↦ (hη.mapsTo_fst (ht n).1).2
  have hρlim : Tendsto (fun n ↦ η (t n)) atTop (𝓝 1) := hη.tendsto_fst.comp htl
  have hunit : ∀ n, ∃ e : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ e (Theorem1Prime.polydisc (η (t n)) (η (t n))) ∧
      (∀ z ∈ Theorem1Prime.polydisc (η (t n)) (η (t n)), e z ≠ 0) ∧
      (∀ z ∈ Theorem1Prime.polydisc (η (t n)) (η (t n)), ‖h z * e z‖ ≤ 2 ^ (M + N)) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) (η (t n)) (η (t n)) ∧
      ∀ b' : ℝ, r₀ < b' → ∀ z : ℂ × ℂ, b' ≤ ‖z.1‖ → ‖z.1‖ ≤ η (t n) → b' ≤ ‖z.2‖ →
        ‖z.2‖ ≤ η (t n) →
        (1 - r₀ / η (t n)) ^ (M + N) * ((b' - r₀) / 2) ^ (2 * (M + N)) ≤ ‖h z * e z‖ := by
    intro n
    refine exists_unit_corner_bound hh hr₀0 (hr₀b.trans_le (hρb n)) (hρ1 n) hne₀ fun z hz ↦ ?_
    obtain ⟨U, -, hTU, -, hU⟩ := hMN (t n) (ht n).1
    rw [(hU z (hTU hz)).1, (hU z (hTU hz)).2]
  choose e he he0 hup hlog hlow using hunit
  obtain ⟨g, hg, hg0, hgb, hlim⟩ := Theorem1Prime.exists_limit_unit (Ultrafilter.of atTop)
    (Ultrafilter.of_le _) hh (r₁ := fun n ↦ η (t n)) (r₂ := fun n ↦ η (t n)) hρ1 hρ1 hρlim hρlim
    (fun n z hz ↦ hE (t n) (ht n).1 z hz) (B := 2 ^ (M + N)) (A := A) (e := e) he he0 hup
    fun n ↦ by rw [hlog n]; exact neg_le_neg (hA (t n) (ht n).1)
  refine ⟨fun z ↦ h z * g z, ⟨hh.mul hg, 2 ^ (M + N), hgb⟩, ⟨g, hg, hg0, fun z _ ↦ mul_comm _ _⟩,
    b, hb1, ((1 - r₀) / (1 + r₀)) ^ (M + N) * ((1 - r₀) / 4) ^ (2 * (M + N)), ?_, ?_⟩
  · have : 0 < 1 - r₀ := by linarith
    have : 0 < 1 + r₀ := by linarith
    positivity
  intro z hz
  have hzball : z ∈ ball (0 : ℂ × ℂ) 1 := corner_subset_ball _ (corner_anti hr₀b.le hz)
  have hev : ∀ᶠ n in atTop, ((1 - r₀) / (1 + r₀)) ^ (M + N) * ((1 - r₀) / 4) ^ (2 * (M + N)) ≤
      ‖h z * e n z‖ := by
    filter_upwards [hρlim.eventually (eventually_gt_nhds hz.2.1),
      hρlim.eventually (eventually_gt_nhds hz.2.2.2)] with n hn1 hn2
    have h1 : (1 - r₀) / (1 + r₀) ≤ 1 - r₀ / η (t n) := by
      have : r₀ / η (t n) ≤ r₀ / b := div_le_div_of_nonneg_left hr₀0 (by linarith) (hρb n)
      have h2 : (1 - r₀) / (1 + r₀) = 1 - r₀ / b := by
        rw [hb]; field_simp; ring
      linarith
    have h3 : (b - r₀) / 2 = (1 - r₀) / 4 := by rw [hb]; ring
    refine le_trans ?_ (hlow n b hr₀b z hz.1.le hn1.le hz.2.2.1.le hn2.le)
    rw [h3]
    have : 0 ≤ (1 - r₀) / (1 + r₀) := by
      apply div_nonneg <;> linarith
    exact mul_le_mul (pow_le_pow_left₀ this h1 _) le_rfl (by
      apply pow_nonneg; linarith) (pow_nonneg (by linarith [h1]) _)
  have hlim' : Tendsto (fun n ↦ ‖h z * e n z‖) (Ultrafilter.of (atTop : Filter ℕ))
      (𝓝 ‖h z * g z‖) := ((hlim z hzball).const_mul (h z)).norm
  exact ge_of_tendsto hlim' ((Ultrafilter.of_le _) hev)

/-! ### Proposition 2 and Theorem 3: analytic core -/

/-- **Proposition 2, analytic core** (`n = 2`; p. 329, proof p. 345).  `X = div F`, `Y = div h`
with `h ∈ H^∞(D²)`.  The components of `X` (resp. `Y`) meeting `ϑ(T²)` form `X′ = div F′` (resp.
`Y′ = div h′`), the others `X″ = div F″` (resp. `Y″ = div h″`); the paper shows `X′ = Y′`.  Given
these factorizations, `F′ ∼ h′` on `D²`, and `F″`, `h″` zero-free on a corner, `X` is the divisor
of a bounded holomorphic function (`f = f₂ h / h₂`, `f₂`, `h₂` from `rudin`). -/
theorem prop2_core {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1)) (hh' : DifferentiableOn ℂ h' (ball 0 1))
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1)) (hh'' : DifferentiableOn ℂ h'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''r : ∀ z ∈ corner r, F'' z ≠ 0) (hh''r : ∀ z ∈ corner r, h'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f F (ball 0 1) := by
  obtain ⟨g', hg', hg'0, hFg⟩ := hX'
  obtain ⟨f₂, ⟨hf₂, C₂, hC₂⟩, ⟨g₁, hg₁, hg₁0, hf₂g⟩, -⟩ := rudin hF'' hr hF''r
  obtain ⟨h₂, -, ⟨g₃, hg₃, hg₃0, hh₂g⟩, r', hr', c, hc0, hc⟩ :=
    rudin hh'' hr hh''r
  obtain ⟨-, C, hC⟩ := hhb
  have hC20 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 (by simp))
  have hg₃inv : DifferentiableOn ℂ (fun z ↦ (g₃ z)⁻¹) (ball 0 1) := hg₃.inv hg₃0
  have hfd : DifferentiableOn ℂ (fun z ↦ f₂ z * h' z * (g₃ z)⁻¹) (ball 0 1) :=
    (hf₂.mul hh').mul hg₃inv
  -- on the corner `corner r'`, `f * h₂ = f₂ * h`
  have hcorner : ∀ z ∈ corner r', ‖f₂ z * h' z * (g₃ z)⁻¹‖ ≤ C₂ * C / c := by
    intro z hz
    have hzb : z ∈ ball (0 : ℂ × ℂ) 1 := corner_subset_ball _ hz
    have hg3 := hg₃0 z hzb
    have hprod : f₂ z * h' z * (g₃ z)⁻¹ * h₂ z = f₂ z * h z := by
      rw [hh₂g z hzb, hh z hzb]; field_simp
    have hcz := hc z hz
    rw [le_div_iff₀ hc0]
    calc ‖f₂ z * h' z * (g₃ z)⁻¹‖ * c ≤ ‖f₂ z * h' z * (g₃ z)⁻¹‖ * ‖h₂ z‖ :=
          mul_le_mul_of_nonneg_left hcz (norm_nonneg _)
      _ = ‖f₂ z‖ * ‖h z‖ := by rw [← norm_mul, hprod, norm_mul]
      _ ≤ C₂ * C := mul_le_mul (hC₂ z hzb) (hC z hzb) (norm_nonneg _) hC20
  refine ⟨fun z ↦ f₂ z * h' z * (g₃ z)⁻¹,
    ⟨hfd, C₂ * C / c, fun z hz ↦ norm_le_of_forall_mem_corner hfd hr' hcorner hz⟩,
    fun z ↦ g₁ z * (g₃ z)⁻¹ * (g' z)⁻¹, ((hg₁.mul hg₃inv).mul (hg'.inv hg'0)),
    fun z hz ↦ mul_ne_zero (mul_ne_zero (hg₁0 z hz) (inv_ne_zero (hg₃0 z hz)))
      (inv_ne_zero (hg'0 z hz)), fun z hz ↦ ?_⟩
  have := hg'0 z hz
  dsimp only
  rw [hf₂g z hz, hF z hz, hFg z hz]
  field_simp

/-- **Theorem 3, analytic core** (p. 330, proof pp. 345–346).  `X = div F`, `Y = div h` with
`h ∈ H^∞(D²)`.  The components of `X` meeting `Δ_r = {r < |z₁| = |z₂| < 1}` form `X′ = div F′`,
the others `X″ = div F″`; the paper shows that `X′` is a sub-divisor `Y′ = div h′` of `Y`,
`h = h′ h″`.  Given these factorizations, `F′ ∼ h′` on `D²` and `F″` zero-free on `Δ_r`, `X` is
contained (with multiplicities) in the divisor of a bounded holomorphic function `f`
(`f = f₂ h`, `f₂` from `theorem1`); precisely, `div f = X + Y″`: `f ∼ F h″` on `D²`.  (This
exact form is not trivial: `f = 0` is possible only if `F h″ ≡ 0`.  The paper's wording is
`theorem3_core'`.) -/
theorem theorem3_core {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1))
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''Δ : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ → F'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      SameDivisorOn f (fun z ↦ F z * h'' z) (ball 0 1) := by
  obtain ⟨g', hg', hg'0, hFg⟩ := hX'
  have hm1 : max r 0 < 1 := max_lt hr one_pos
  have hAv : AvoidsTori F'' (Theorem1.rudinRadius r) (Theorem1.rudinRadius r) := by
    intro t ht z hz
    have h1 : r < Theorem1.rudinRadius r t := by
      have := le_max_left r 0
      simp only [Theorem1.rudinRadius]; nlinarith [ht.1, ht.2]
    have h2 : Theorem1.rudinRadius r t < 1 := by
      simp only [Theorem1.rudinRadius]; nlinarith [ht.1, ht.2]
    obtain ⟨hz1, hz2⟩ := hz
    refine hF''Δ z (mem_ball_zero_iff_prod.2 ⟨hz1 ▸ h2, hz2 ▸ h2⟩) (hz1 ▸ h1) (hz1.trans hz2.symm)
  obtain ⟨f₂, ⟨hf₂, C₂, hC₂⟩, ⟨g₁, hg₁, hg₁0, hf₂g⟩⟩ :=
    theorem1 hF'' (Theorem1.isRadiusCurve_rudinRadius hr) hAv
  obtain ⟨hhd, C, hC⟩ := hhb
  have hC20 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 (by simp))
  refine ⟨fun z ↦ f₂ z * h z, ⟨hf₂.mul hhd, C₂ * C, fun z hz ↦ ?_⟩,
    fun z ↦ g₁ z * (g' z)⁻¹, hg₁.mul (hg'.inv hg'0),
    fun z hz ↦ mul_ne_zero (hg₁0 z hz) (inv_ne_zero (hg'0 z hz)), fun z hz ↦ ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hC₂ z hz) (hC z hz) (norm_nonneg _) hC20
  · have := hg'0 z hz
    dsimp only
    rw [hf₂g z hz, hh z hz, hF z hz, hFg z hz]
    field_simp

/-- A product `f₂ h` of holomorphic functions on `D²` with `f₂ (z₀) ≠ 0` and `h ≢ 0` is not
identically zero (identity theorem in `ℂ²`, via Osgood). -/
theorem exists_mul_ne_zero_of_ne_zero {f₂ h : ℂ × ℂ → ℂ} (hf₂ : DifferentiableOn ℂ f₂ (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ × ℂ) 1)
    (hf₂z₀ : f₂ z₀ ≠ 0) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ z ∈ ball (0 : ℂ × ℂ) 1, f₂ z * h z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₁, hz₁, hz₁0⟩ := hh0
  have hev : h =ᶠ[𝓝 z₀] 0 := by
    have h1 : ∀ᶠ z in 𝓝 z₀, f₂ z ≠ 0 :=
      (hf₂.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)).eventually_ne hf₂z₀
    filter_upwards [h1, isOpen_ball.mem_nhds hz₀] with z hz hzD
    have := hcon z hzD
    simpa [hz] using this
  have hhan := analyticOnNhd_of_differentiableOn isOpen_ball hh
  exact hz₁0 (hhan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ × ℂ) 1).isPreconnected hz₀ hev hz₁)

/-- **Theorem 3, analytic core, in the paper's wording** (p. 330): with `Y = div h` a divisor
(`h ≢ 0`), `X` is contained in the divisor of a bounded holomorphic function `f ≢ 0`.  (From
`theorem3_core`: `f ∼ F h″` and `F h″ ∼ (F″ ⋅ unit) h`, which is `≢ 0` by
`exists_mul_ne_zero_of_ne_zero`.) -/
theorem theorem3_core' {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0)
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1)) (hh'' : DifferentiableOn ℂ h'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''Δ : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ → F'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ DivisorLEOn F f (ball 0 1) := by
  obtain ⟨f, hf, u, hu, hu0, hfu⟩ := theorem3_core hF hh hhb hF'' hX' hr hF''Δ
  obtain ⟨v, hv, hv0, hF'v⟩ := hX'
  -- a point `z₀ = (ρ, ρ)` of `Δ_r`
  set ρ := (max r 0 + 1) / 2
  have hm1 : max r 0 < 1 := max_lt hr one_pos
  have hρ0 : 0 ≤ ρ := by have := le_max_right r 0; simp only [ρ]; linarith
  have hρr : r < ρ := by have := le_max_left r 0; simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  set z₀ : ℂ × ℂ := ((ρ : ℂ), (ρ : ℂ))
  have hz₀ : z₀ ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    simp [z₀, abs_of_nonneg hρ0, hρ1]
  have hF''z₀ : F'' z₀ ≠ 0 := hF''Δ z₀ hz₀ (by simp [z₀, abs_of_nonneg hρ0, hρr]) rfl
  obtain ⟨z, hz, hz0⟩ := exists_mul_ne_zero_of_ne_zero (f₂ := fun z ↦ u z * v z * F'' z)
    ((hu.mul hv).mul hF'') hhb.1 hz₀
    (mul_ne_zero (mul_ne_zero (hu0 z₀ hz₀) (hv0 z₀ hz₀)) hF''z₀) hh0
  refine ⟨f, hf, ⟨z, hz, ?_⟩, ⟨fun z ↦ u z * h'' z, hu.mul hh'', fun z hz ↦ ?_⟩⟩
  · rw [hfu z hz]
    convert hz0 using 1
    dsimp only
    rw [hF z hz, hF'v z hz, hh z hz]
    ring
  · rw [hfu z hz]
    ring

end COC
