/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Laurent.Projection

/-!
# M04 (part 4) — Holomorphic logarithms on convex sets and on products of annuli

* `exists_int_of_exp_eq`: two continuous logarithms of the same function on a preconnected set
  differ by a constant in `2πiℤ`.
* `differentiableAt_of_continuousAt_of_exp`: a continuous logarithm of a holomorphic function is
  holomorphic.
* `exists_log_of_convex`: a zero-free holomorphic function on a convex open subset of a complex
  normed space has a holomorphic logarithm (Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp`
  on a contractible, hence simply connected, set).
* `eq_zero_of_exp_eq_zpow`: `w ↦ w ^ k` has a continuous logarithm on a circle only if `k = 0`.
* `exists_log_prod_annulus`: a zero-free holomorphic `H` on a product of annuli is
  `z₁ ^ m * z₂ ^ n * exp Φ` with `Φ` holomorphic (pull back by `exp × exp` to a product of strips,
  take a logarithm there, compute its periods, subtract `m w₁ + n w₂` and descend).

Blueprint `M04_Laurent.md`, §3.4.
-/

@[expose] public section

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- The multiples of `2πi` form a discrete subset of `ℂ`. -/
theorem isDiscrete_range_int_mul_two_pi_I :
    IsDiscrete (range (fun n : ℤ ↦ (n : ℂ) * (2 * π * I))) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ ⟨n, rfl⟩
  refine ⟨ball ((n : ℂ) * (2 * π * I)) π, isOpen_ball, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ball, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨hy, m, rfl⟩
    have h : ‖(((m - n : ℤ) : ℂ)) * (2 * π * I)‖ < π := by
      rw [dist_eq_norm] at hy; push_cast; rwa [sub_mul]
    rw [norm_mul, Complex.norm_intCast] at h
    have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2] at h
    have h3 : |((m - n : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg ((m - n : ℤ) : ℝ)]
    have h4 : |m - n| < 1 := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    have := Int.abs_lt_one_iff.mp h4
    simp [show m = n by omega]
  · rintro rfl; exact ⟨by simp [Real.pi_pos], n, rfl⟩

/-- Two continuous logarithms of the same function on a preconnected set differ by a constant
integer multiple of `2πi`. -/
theorem exists_int_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfg : ∀ x ∈ S, exp (f x) = exp (g x)) :
    ∃ n : ℤ, ∀ x ∈ S, f x = g x + n * (2 * π * I) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  have hmaps : MapsTo (fun x ↦ f x - g x) S (range (fun n : ℤ ↦ (n : ℂ) * (2 * π * I))) := by
    intro x hx
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (hfg x hx)
    exact ⟨n, by simp only; rw [hn]; ring⟩
  obtain ⟨n, hn⟩ := hmaps hx₀
  refine ⟨n, fun x hx ↦ ?_⟩
  have := hS.constant_of_mapsTo isDiscrete_range_int_mul_two_pi_I (hf.sub hg) hmaps hx hx₀
  simp only [Pi.sub_apply] at this hn
  linear_combination this - hn

/-- An integer multiple of `2πi` of norm `< 2π` is zero. -/
theorem int_eq_zero_of_norm_lt {n : ℤ} (h : ‖(n : ℂ) * (2 * π * I)‖ < 2 * π) : n = 0 := by
  rw [norm_mul, Complex.norm_intCast] at h
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2] at h
  have h3 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
  have h4 : |n| < 1 := by rw [← Int.cast_abs] at h3; exact_mod_cast h3
  exact Int.abs_lt_one_iff.mp h4

/-- A continuous logarithm of a holomorphic function is holomorphic: if `Ψ` is continuous at `x`
and `exp ∘ Ψ` is complex differentiable at `x`, so is `Ψ`. -/
theorem differentiableAt_of_continuousAt_of_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ψ : E → ℂ} {x : E} (hc : ContinuousAt Ψ x)
    (hd : DifferentiableAt ℂ (fun y ↦ exp (Ψ y)) x) : DifferentiableAt ℂ Ψ x := by
  set c := Ψ x
  set L : E → ℂ := fun y ↦ c + log (exp (Ψ y) * exp (-c))
  have h1 : exp (Ψ x) * exp (-c) = 1 := by rw [← exp_add]; simp [c]
  have hslit : exp (Ψ x) * exp (-c) ∈ slitPlane := by rw [h1]; exact one_mem_slitPlane
  have hLexp : ∀ y, exp (L y) = exp (Ψ y) := by
    intro y
    simp only [L]
    rw [exp_add, exp_log (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)), mul_comm,
      mul_assoc, ← exp_add]
    simp
  have hLx : L x = c := by simp only [L]; rw [h1, log_one, add_zero]
  have hLd : DifferentiableAt ℂ L x :=
    (differentiableAt_const _).add ((hd.mul_const (exp (-c))).clog hslit)
  have hev : ∀ᶠ y in 𝓝 x, Ψ y = L y := by
    have hA : ∀ᶠ y in 𝓝 x, dist (Ψ y) c < π := hc.eventually (ball_mem_nhds _ Real.pi_pos)
    have hB : ∀ᶠ y in 𝓝 x, dist (L y) c < π := by
      have := hLd.continuousAt
      rw [ContinuousAt, hLx] at this
      exact this.eventually (ball_mem_nhds _ Real.pi_pos)
    filter_upwards [hA, hB] with y hy1 hy2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (hLexp y).symm
    have : n = 0 := by
      apply int_eq_zero_of_norm_lt
      have : (n : ℂ) * (2 * π * I) = (Ψ y - c) - (L y - c) := by rw [hn]; ring
      rw [this]
      calc ‖(Ψ y - c) - (L y - c)‖ ≤ ‖Ψ y - c‖ + ‖L y - c‖ := norm_sub_le _ _
        _ < π + π := by rw [← dist_eq_norm, ← dist_eq_norm]; exact add_lt_add hy1 hy2
        _ = 2 * π := by ring
    rw [hn, this]; simp
  exact hLd.congr_of_eventuallyEq hev

/-- **Holomorphic logarithm on a convex open set.** -/
theorem exists_log_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {K : E → ℂ} (hK : DifferentiableOn ℂ K U)
    (hK0 : ∀ x ∈ U, K x ≠ 0) :
    ∃ Ψ : E → ℂ, DifferentiableOn ℂ Ψ U ∧ ∀ x ∈ U, exp (Ψ x) = K x := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  have : ContractibleSpace U := hUc.contractibleSpace hne
  have hsc : IsSimplyConnected U := SimplyConnectedSpace.ofContractible U
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_continuousOn_eqOn_exp_comp hsc hUo hK.continuousOn
    (by rintro ⟨w, hw, h⟩; exact hK0 w hw h)
  refine ⟨Ψ, fun x hx ↦ ?_, fun x hx ↦ hΨ hx⟩
  have hd : DifferentiableAt ℂ (fun y ↦ exp (Ψ y)) x := by
    refine ((hK.differentiableAt (hUo.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hx] with y hy using hΨ hy
  exact (differentiableAt_of_continuousAt_of_exp
    (hΨc.continuousAt (hUo.mem_nhds hx)) hd).differentiableWithinAt

/-- `w ↦ w ^ k` has a continuous logarithm on the circle `|w| = ρ` only if `k = 0`. -/
theorem eq_zero_of_exp_eq_zpow {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {k : ℤ}
    (hg : ContinuousOn g (sphere 0 ρ)) (h : ∀ w ∈ sphere (0 : ℂ) ρ, exp (g w) = w ^ k) :
    k = 0 := by
  set a : ℝ → ℂ := fun θ ↦ g (circleMap 0 ρ θ)
  set b : ℝ → ℂ := fun θ ↦ (k : ℂ) * ((Real.log ρ : ℂ) + θ * I)
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le
  have ha : Continuous a := hg.comp_continuous (continuous_circleMap 0 ρ) hmem
  have hb : Continuous b := by fun_prop
  have hab : ∀ θ ∈ (univ : Set ℝ), exp (a θ) = exp (b θ) := by
    intro θ _
    simp only [a, b]
    rw [h _ (hmem θ), exp_intCast_mul, exp_add, ← ofReal_exp, Real.exp_log hρ, circleMap_zero]
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_univ ha.continuousOn hb.continuousOn hab
  have h0 := hn 0 trivial
  have h2 := hn (2 * π) trivial
  have hper : a (2 * π) = a 0 := by
    simp only [a]; have := periodic_circleMap 0 ρ 0; rw [zero_add] at this; rw [this]
  rw [hper, h0] at h2
  simp only [b] at h2
  have : (k : ℂ) * (2 * π * I) = 0 := by
    push_cast at h2; linear_combination -h2
  simpa [Real.pi_ne_zero, I_ne_zero] using this

/-- The product of vertical strips `{a < Re w₁ < b} × {a < Re w₂ < b}`; `exp × exp` maps it onto
the product of annuli `{e^a < |z_i| < e^b}`. -/
def stripProd (a b : ℝ) : Set (ℂ × ℂ) :=
  {w | a < w.1.re ∧ w.1.re < b ∧ a < w.2.re ∧ w.2.re < b}

theorem isOpen_stripProd (a b : ℝ) : IsOpen (stripProd a b) := by
  have h1 : Continuous fun w : ℂ × ℂ ↦ w.1.re := by fun_prop
  have h2 : Continuous fun w : ℂ × ℂ ↦ w.2.re := by fun_prop
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

theorem convex_stripProd (a b : ℝ) : Convex ℝ (stripProd a b) := by
  have l1 : IsLinearMap ℝ fun w : ℂ × ℂ ↦ w.1.re := ⟨by intros; simp, by intros; simp⟩
  have l2 : IsLinearMap ℝ fun w : ℂ × ℂ ↦ w.2.re := ⟨by intros; simp, by intros; simp⟩
  exact (convex_halfSpace_gt l1 a).inter ((convex_halfSpace_lt l1 b).inter
    ((convex_halfSpace_gt l2 a).inter (convex_halfSpace_lt l2 b)))

theorem add_mem_stripProd_fst {a b : ℝ} {w : ℂ × ℂ} (hw : w ∈ stripProd a b) (c : ℂ)
    (hc : c.re = 0) : (w.1 + c, w.2) ∈ stripProd a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  exact ⟨by simpa [hc] using h1, by simpa [hc] using h2, h3, h4⟩

theorem add_mem_stripProd_snd {a b : ℝ} {w : ℂ × ℂ} (hw : w ∈ stripProd a b) (c : ℂ)
    (hc : c.re = 0) : (w.1, w.2 + c) ∈ stripProd a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  exact ⟨h1, h2, by simpa [hc] using h3, by simpa [hc] using h4⟩

/-- The periods of a continuous logarithm on the product of strips are constant. -/
theorem exists_periods {Ψ : ℂ × ℂ → ℂ} {a b : ℝ} (hΨ : ContinuousOn Ψ (stripProd a b))
    (h₁ : ∀ w ∈ stripProd a b, exp (Ψ (w.1 + 2 * π * I, w.2)) = exp (Ψ w))
    (h₂ : ∀ w ∈ stripProd a b, exp (Ψ (w.1, w.2 + 2 * π * I)) = exp (Ψ w)) :
    ∃ m n : ℤ, ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w + m * (2 * π * I) ∧
      Ψ (w.1, w.2 + 2 * π * I) = Ψ w + n * (2 * π * I) := by
  have hre : (2 * π * I : ℂ).re = 0 := by simp
  have hpre := (convex_stripProd a b).isPreconnected
  have hc1 : ContinuousOn (fun w : ℂ × ℂ ↦ Ψ (w.1 + 2 * π * I, w.2)) (stripProd a b) :=
    hΨ.comp (by fun_prop) fun w hw ↦ add_mem_stripProd_fst hw _ hre
  have hc2 : ContinuousOn (fun w : ℂ × ℂ ↦ Ψ (w.1, w.2 + 2 * π * I)) (stripProd a b) :=
    hΨ.comp (by fun_prop) fun w hw ↦ add_mem_stripProd_snd hw _ hre
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq hpre hc1 hΨ h₁
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq hpre hc2 hΨ h₂
  exact ⟨m, n, fun w hw ↦ ⟨hm w hw, hn w hw⟩⟩

/-- Integer translations in the first variable preserve a periodic function. -/
theorem periodic_fst_int {Ψ : ℂ × ℂ → ℂ} {a b : ℝ}
    (h₁ : ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w) (k : ℤ) :
    ∀ w ∈ stripProd a b, Ψ (w.1 + k * (2 * π * I), w.2) = Ψ w := by
  have hre : ∀ j : ℤ, ((j : ℂ) * (2 * π * I)).re = 0 := by intro j; simp
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ j ih =>
    intro w hw
    have hw' := add_mem_stripProd_fst hw _ (hre j)
    have := h₁ _ hw'
    simp only at this
    rw [← ih w hw, ← this]
    congr 2
    push_cast; ring
  | pred j ih =>
    intro w hw
    have hw' := add_mem_stripProd_fst hw _ (hre (-(j : ℤ) - 1))
    have := h₁ _ hw'
    simp only at this
    rw [← ih w hw, ← this]
    congr 2
    push_cast; ring

/-- Integer translations in the second variable preserve a periodic function. -/
theorem periodic_snd_int {Ψ : ℂ × ℂ → ℂ} {a b : ℝ}
    (h₂ : ∀ w ∈ stripProd a b, Ψ (w.1, w.2 + 2 * π * I) = Ψ w) (k : ℤ) :
    ∀ w ∈ stripProd a b, Ψ (w.1, w.2 + k * (2 * π * I)) = Ψ w := by
  have hre : ∀ j : ℤ, ((j : ℂ) * (2 * π * I)).re = 0 := by intro j; simp
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ j ih =>
    intro w hw
    have hw' := add_mem_stripProd_snd hw _ (hre j)
    have := h₂ _ hw'
    simp only at this
    rw [← ih w hw, ← this]
    congr 2
    push_cast; ring
  | pred j ih =>
    intro w hw
    have hw' := add_mem_stripProd_snd hw _ (hre (-(j : ℤ) - 1))
    have := h₂ _ hw'
    simp only at this
    rw [← ih w hw, ← this]
    congr 2
    push_cast; ring

/-- A logarithm `u` of a point `ζ` has real part `log ‖ζ‖`. -/
theorem re_eq_log_norm_of_exp_eq {u ζ : ℂ} (h : exp u = ζ) : u.re = Real.log ‖ζ‖ := by
  rw [← h, norm_exp, Real.log_exp]

/-- Logarithms of a point of the product of annuli lie in the strip product. -/
theorem mem_stripProd_of_exp {a b : ℝ} {z u : ℂ × ℂ}
    (hz : z ∈ annulus (Real.exp a) (Real.exp b) ×ˢ annulus (Real.exp a) (Real.exp b))
    (h₁ : exp u.1 = z.1) (h₂ : exp u.2 = z.2) : u ∈ stripProd a b := by
  obtain ⟨⟨hz1, hz1'⟩, hz2, hz2'⟩ := hz
  have key : ∀ ζ : ℂ, Real.exp a < ‖ζ‖ → ‖ζ‖ < Real.exp b →
      a < Real.log ‖ζ‖ ∧ Real.log ‖ζ‖ < b := fun ζ h h' ↦
    ⟨(Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos a) h)).mpr h,
     (Real.log_lt_iff_lt_exp (lt_trans (Real.exp_pos a) h)).mpr h'⟩
  have e1 := re_eq_log_norm_of_exp_eq h₁
  have e2 := re_eq_log_norm_of_exp_eq h₂
  obtain ⟨k1, k2⟩ := key _ hz1 hz1'
  obtain ⟨k3, k4⟩ := key _ hz2 hz2'
  exact ⟨by rw [e1]; exact k1, by rw [e1]; exact k2, by rw [e2]; exact k3, by rw [e2]; exact k4⟩

/-- Any logarithms `u` of a point of the product of annuli give the same value of a periodic
function. -/
theorem periodic_eq_of_exp {Ψ : ℂ × ℂ → ℂ} {a b : ℝ}
    (h₁ : ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w)
    (h₂ : ∀ w ∈ stripProd a b, Ψ (w.1, w.2 + 2 * π * I) = Ψ w) {z u : ℂ × ℂ}
    (hz : z ∈ annulus (Real.exp a) (Real.exp b) ×ˢ annulus (Real.exp a) (Real.exp b))
    (hu₁ : exp u.1 = z.1) (hu₂ : exp u.2 = z.2) : Ψ u = Ψ (log z.1, log z.2) := by
  have hz1 : z.1 ≠ 0 := by
    intro h
    have := hz.1.1
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr (Real.exp_pos a).le)
  have hz2 : z.2 ≠ 0 := by
    intro h
    have := hz.2.1
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr (Real.exp_pos a).le)
  have hv : (log z.1, log z.2) ∈ stripProd a b :=
    mem_stripProd_of_exp hz (exp_log hz1) (exp_log hz2)
  obtain ⟨k1, hk1⟩ := exp_eq_exp_iff_exists_int.mp (hu₁.trans (exp_log hz1).symm)
  obtain ⟨k2, hk2⟩ := exp_eq_exp_iff_exists_int.mp (hu₂.trans (exp_log hz2).symm)
  have hv1 : (log z.1 + k1 * (2 * π * I), log z.2) ∈ stripProd a b :=
    add_mem_stripProd_fst hv _ (by simp)
  have e1 := periodic_fst_int h₁ k1 _ hv
  have e2 := periodic_snd_int h₂ k2 _ hv1
  have : u = (log z.1 + k1 * (2 * π * I), log z.2 + k2 * (2 * π * I)) := by
    ext
    · exact hk1
    · exact hk2
  rw [this]
  simp only at e1 e2
  exact e2.trans e1

/-- **Descent.**  A holomorphic function on the product of strips which is `2πi`-periodic in each
variable is `Φ ∘ (exp × exp)`, with `Φ(z) = Ψ(log z₁, log z₂)` holomorphic on the product of
annuli. -/
theorem differentiableOn_comp_log_of_periodic {Ψ : ℂ × ℂ → ℂ} {a b : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ (stripProd a b))
    (h₁ : ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w)
    (h₂ : ∀ w ∈ stripProd a b, Ψ (w.1, w.2 + 2 * π * I) = Ψ w) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ Ψ (log z.1, log z.2))
      (annulus (Real.exp a) (Real.exp b) ×ˢ annulus (Real.exp a) (Real.exp b)) := by
  intro z₀ hz₀
  have hnz : ∀ ζ ∈ annulus (Real.exp a) (Real.exp b), ζ ≠ 0 := by
    intro ζ hζ h
    have := hζ.1
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr (Real.exp_pos a).le)
  have h10 := hnz _ hz₀.1
  have h20 := hnz _ hz₀.2
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → ℂ → ℂ, ∀ c ζ, ℓ c ζ = log (ζ / c) + log c := ⟨_, fun _ _ ↦ rfl⟩
  have hℓexp : ∀ c ζ : ℂ, c ≠ 0 → ζ ≠ 0 → exp (ℓ c ζ) = ζ := by
    intro c ζ hc hζ
    rw [hℓ, exp_add, exp_log (div_ne_zero hζ hc), exp_log hc]
    field_simp
  have hℓd : ∀ c : ℂ, c ≠ 0 → DifferentiableAt ℂ (ℓ c) c := by
    intro c hc
    have : (c / c) ∈ slitPlane := by rw [div_self hc]; exact one_mem_slitPlane
    have h := (((differentiableAt_id.div_const c).clog this).add_const (log c))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ hℓ c ζ)
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ × ℂ, ∀ z, G z = (ℓ z₀.1 z.1, ℓ z₀.2 z.2) :=
    ⟨_, fun _ ↦ rfl⟩
  have hGd : DifferentiableAt ℂ G z₀ := by
    have : G = fun z ↦ (ℓ z₀.1 z.1, ℓ z₀.2 z.2) := funext hG
    rw [this]
    exact ((hℓd _ h10).comp z₀ differentiableAt_fst).prodMk
      ((hℓd _ h20).comp z₀ differentiableAt_snd)
  have hGz : G z₀ ∈ stripProd a b := by
    rw [hG]
    exact mem_stripProd_of_exp hz₀ (hℓexp _ _ h10 h10) (hℓexp _ _ h20 h20)
  have hΨd : DifferentiableAt ℂ Ψ (G z₀) :=
    hΨ.differentiableAt ((isOpen_stripProd a b).mem_nhds hGz)
  have hcomp : DifferentiableAt ℂ (fun z ↦ Ψ (G z)) z₀ := DifferentiableAt.comp z₀ hΨd hGd
  have hopen : annulus (Real.exp a) (Real.exp b) ×ˢ annulus (Real.exp a) (Real.exp b) ∈ 𝓝 z₀ :=
    ((isOpen_annulus _ _).prod (isOpen_annulus _ _)).mem_nhds hz₀
  have hev : (fun z : ℂ × ℂ ↦ Ψ (log z.1, log z.2)) =ᶠ[𝓝 z₀] fun z ↦ Ψ (G z) := by
    filter_upwards [hopen] with z hz
    rw [hG]
    exact (periodic_eq_of_exp h₁ h₂ (u := (ℓ z₀.1 z.1, ℓ z₀.2 z.2)) hz (hℓexp _ _ h10 (hnz _ hz.1))
      (hℓexp _ _ h20 (hnz _ hz.2))).symm
  exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Logarithm on a product of annuli.**  A zero-free holomorphic function on
`{r₁ < |z₁| < r₂} × {r₁ < |z₂| < r₂}` (`0 < r₁`) is `z₁ ^ m * z₂ ^ n * exp Φ` with `m, n ∈ ℤ` and
`Φ` holomorphic. -/
theorem exists_log_prod_annulus {H : ℂ × ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hH : DifferentiableOn ℂ H (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    (hne : ∀ z ∈ annulus r₁ r₂ ×ˢ annulus r₁ r₂, H z ≠ 0) :
    ∃ m n : ℤ, ∃ Φ : ℂ × ℂ → ℂ, DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂) ∧
      ∀ z ∈ annulus r₁ r₂ ×ˢ annulus r₁ r₂, H z = z.1 ^ m * z.2 ^ n * exp (Φ z) := by
  by_cases hlt : r₁ < r₂
  swap
  · have hemp : annulus r₁ r₂ ×ˢ annulus r₁ r₂ = ∅ := by
      ext z
      simp only [mem_prod, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩
      exact hlt (h1.trans h2)
    exact ⟨0, 0, 0, by simp [hemp], by simp [hemp]⟩
  have hr₂ : 0 < r₂ := hr₁.trans hlt
  set a := Real.log r₁
  set b := Real.log r₂
  have ha : Real.exp a = r₁ := Real.exp_log hr₁
  have hb : Real.exp b = r₂ := Real.exp_log hr₂
  have hmaps : MapsTo (fun w : ℂ × ℂ ↦ (exp w.1, exp w.2)) (stripProd a b)
      (annulus r₁ r₂ ×ˢ annulus r₁ r₂) := by
    rintro w ⟨h1, h2, h3, h4⟩
    have key : ∀ x : ℝ, a < x → x < b → r₁ < Real.exp x ∧ Real.exp x < r₂ := fun x hx hx' ↦
      ⟨ha ▸ Real.exp_lt_exp.mpr hx, hb ▸ Real.exp_lt_exp.mpr hx'⟩
    exact ⟨by simpa [annulus, norm_exp] using key _ h1 h2,
      by simpa [annulus, norm_exp] using key _ h3 h4⟩
  set K : ℂ × ℂ → ℂ := fun w ↦ H (exp w.1, exp w.2) with hK
  have hKd : DifferentiableOn ℂ K (stripProd a b) :=
    hH.comp (by fun_prop) hmaps
  have hK0 : ∀ w ∈ stripProd a b, K w ≠ 0 := fun w hw ↦ hne _ (hmaps hw)
  obtain ⟨Ψ, hΨd, hΨ⟩ := exists_log_of_convex (isOpen_stripProd a b) (convex_stripProd a b) hKd hK0
  have hre : (2 * π * I : ℂ).re = 0 := by simp
  have hKp₁ : ∀ w ∈ stripProd a b, exp (Ψ (w.1 + 2 * π * I, w.2)) = exp (Ψ w) := by
    intro w hw
    rw [hΨ _ (add_mem_stripProd_fst hw _ hre), hΨ w hw]
    simp only [hK, exp_add, exp_two_pi_mul_I, mul_one]
  have hKp₂ : ∀ w ∈ stripProd a b, exp (Ψ (w.1, w.2 + 2 * π * I)) = exp (Ψ w) := by
    intro w hw
    rw [hΨ _ (add_mem_stripProd_snd hw _ hre), hΨ w hw]
    simp only [hK, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨m, n, hmn⟩ := exists_periods hΨd.continuousOn hKp₁ hKp₂
  set Ψt : ℂ × ℂ → ℂ := fun w ↦ Ψ w - m * w.1 - n * w.2 with hΨt
  have hΨtd : DifferentiableOn ℂ Ψt (stripProd a b) := by
    refine (hΨd.sub ?_).sub ?_ <;> fun_prop
  have hp₁ : ∀ w ∈ stripProd a b, Ψt (w.1 + 2 * π * I, w.2) = Ψt w := by
    intro w hw
    simp only [hΨt]
    rw [(hmn w hw).1]; ring
  have hp₂ : ∀ w ∈ stripProd a b, Ψt (w.1, w.2 + 2 * π * I) = Ψt w := by
    intro w hw
    simp only [hΨt]
    rw [(hmn w hw).2]; ring
  have hdesc := differentiableOn_comp_log_of_periodic hΨtd hp₁ hp₂
  rw [ha, hb] at hdesc
  refine ⟨m, n, fun z ↦ Ψt (log z.1, log z.2), hdesc, fun z hz ↦ ?_⟩
  have hz1 : z.1 ≠ 0 := by
    intro h; have := hz.1.1; rw [h, norm_zero] at this; linarith
  have hz2 : z.2 ≠ 0 := by
    intro h; have := hz.2.1; rw [h, norm_zero] at this; linarith
  have hw : (log z.1, log z.2) ∈ stripProd a b := by
    refine mem_stripProd_of_exp (a := a) (b := b) ?_ (exp_log hz1) (exp_log hz2)
    rw [ha, hb]; exact hz
  have h1 := hΨ _ hw
  simp only [hK, exp_log hz1, exp_log hz2, Prod.mk.eta] at h1
  have h2 : exp (Ψt (log z.1, log z.2)) = H z * (z.1 ^ m)⁻¹ * (z.2 ^ n)⁻¹ := by
    simp only [hΨt]
    rw [exp_sub, exp_sub, h1, exp_intCast_mul, exp_intCast_mul, exp_log hz1, exp_log hz2,
      div_eq_mul_inv, div_eq_mul_inv]
  rw [h2]
  have : z.1 ^ m ≠ 0 := zpow_ne_zero _ hz1
  have : z.2 ^ n ≠ 0 := zpow_ne_zero _ hz2
  field_simp

end COC
