/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Plane.InterpolationAux
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Ohsawa
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local

/-!
# M18(a) — auxiliary lemmas for Theorem 3(a)

See `blueprint/M18_Theorem3.md`, part (a).  Disc analogues of `Plane/InterpolationAux.lean`:

* small geometric facts about pseudo-hyperbolic discs;
* finite sums over pseudo-hyperbolically separated sets;
* the interpolation weight `ψ = φ + ∑_{w ∈ Γ} wFn p b (φ_w z)`: smoothness off `Γ`, invariant
  Laplacian, sign, and the two-sided bounds near and away from `Γ`;
* gluing the local interpolants `c(w) e^{G_w}` with the cut-offs `χ(φ_w z)`;
* integration over unions of pseudo-hyperbolic discs;
* removability at the points of `Γ` and the norm of the final interpolant.

All names carry the prefix `t3a_`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Geometric helpers -/

theorem t3a_continuousOn_pseudoHyp {w : ℂ} (hw : w ∈ 𝔻) : ContinuousOn (pseudoHyp w) 𝔻 :=
  (differentiableOn_mobius hw).continuousOn.norm

theorem t3a_isOpen_pseudoBall {w : ℂ} (hw : w ∈ 𝔻) (s : ℝ) :
    IsOpen {z ∈ 𝔻 | pseudoHyp w z < s} :=
  (t3a_continuousOn_pseudoHyp hw).isOpen_inter_preimage isOpen_ball isOpen_Iio

theorem t3a_pseudoBall_mem_nhds {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) {s : ℝ}
    (hzs : pseudoHyp w z < s) : {y ∈ 𝔻 | pseudoHyp w y < s} ∈ 𝓝 z :=
  (t3a_isOpen_pseudoBall hw s).mem_nhds ⟨hz, hzs⟩

theorem t3a_mobius_eq_zero_iff {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    mobius w z = 0 ↔ z = w := by
  unfold mobius
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact absurd h (one_sub_conj_mul_ne_zero_of_mem hw hz)
  · intro h; exact Or.inl h.symm

theorem t3a_mobius_ne_zero {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) (hzw : z ≠ w) :
    mobius w z ≠ 0 :=
  fun h ↦ hzw ((t3a_mobius_eq_zero_iff hw hz).1 h)

/-- `|φ_w(z)| ≤ |z − w| / (1 − |w|)`. -/
theorem t3a_norm_mobius_le {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖mobius w z‖ ≤ ‖z - w‖ / (1 - ‖w‖) := by
  have hw1 := norm_lt_one_of_mem_disc hw
  have hz1 := norm_lt_one_of_mem_disc hz
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have h1 := one_sub_mul_le_norm_one_sub_conj_mul w z
  have h2 : 1 - ‖w‖ ≤ ‖1 - conj w * z‖ := by
    have : ‖w‖ * ‖z‖ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg w) hz1.le
    linarith
  unfold mobius
  rw [norm_div, norm_sub_rev w z]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos h2

/-- `|φ_w'(z)| ≤ 1 / (1 − |z|²)`. -/
theorem t3a_norm_deriv_mobius_le {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖deriv (mobius w) z‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
  rw [norm_deriv_mobius hw hz]
  have := one_sub_normSq_pos hz
  gcongr
  linarith [sq_nonneg ‖mobius w z‖]

theorem t3a_volume_pseudoBall_le {w : ℂ} (hw : w ∈ 𝔻) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    volume {z ∈ 𝔻 | pseudoHyp w z < r} ≤
      ENNReal.ofReal (Real.pi * (r / (1 - r)) ^ 2 * (1 - ‖w‖ ^ 2) ^ 2) := by
  have hw2 := one_sub_normSq_pos hw
  refine (measure_mono (pseudoBall_subset_ball hw hr1)).trans ?_
  rw [volume_ball_complex _ (by positivity)]
  apply le_of_eq
  congr 1
  field_simp

/-- The other points of a `2ε₀`-separated set are at pseudo-distance `> 2ε₀ − r` from any point
of the pseudo-disc of radius `r` around `w`. -/
theorem t3a_lt_pseudoHyp_of_sep {Γ : Set ℂ} (hΓD : Γ ⊆ 𝔻) {ε₀ : ℝ}
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    {w w' : ℂ} (hw : w ∈ Γ) (hw' : w' ∈ Γ) (hne : w' ≠ w) {z : ℂ} (hz : z ∈ 𝔻) {r : ℝ}
    (hzr : pseudoHyp w z < r) : 2 * ε₀ - r < pseudoHyp w' z := by
  have hd := hsep w' hw' w hw hne
  have ht := pseudoHyp_triangle (hΓD hw') hz (hΓD hw)
  rw [pseudoHyp_comm z w] at ht
  linarith

/-! ## Finite sums over pseudo-hyperbolically separated sets -/

/-- A sum over `Γ` whose nonzero terms at `z` all come from the pseudo-disc of radius `R` around
`z` is the finite sum over that pseudo-disc. -/
theorem t3a_tsum_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR1 : R < 1) {z : ℂ} (hz : z ∈ 𝔻) (g : ℂ → E)
    (hg : ∀ w ∈ Γ, g w ≠ 0 → pseudoHyp z w < R) :
    ∑' w : Γ, g w = ∑ w ∈ (hΓ.finite_pseudoBall hR1 z hz).toFinset, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := (hΓ.finite_pseudoBall hR1 z hz).toFinset)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      by_contra hne
      exact hw ⟨hwΓ, hg w hwΓ hne⟩
    · exact Set.indicator_of_notMem hwΓ _

/-- Local finiteness: near `z₀ ∈ 𝔻`, a sum over `Γ` of functions `F w` supported (in `𝔻`) in the
pseudo-disc of radius `R < 1` around `w` is a fixed finite sum. -/
theorem t3a_eventually_tsum_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR1 : R < 1) (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, ∀ z ∈ 𝔻, F w z ≠ 0 → pseudoHyp w z < R) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (↑S ⊆ Γ) ∧
      ∀ᶠ z in 𝓝 z₀, ∑' w : Γ, F w z = ∑ w ∈ S, F w z := by
  set η : ℝ := (1 - R) / 2 with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  have hRη : R + η < 1 := by rw [hη_def]; linarith
  set S := (hΓ.finite_pseudoBall hRη z₀ hz₀).toFinset
  refine ⟨S, fun w hw ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw
    exact hw.1
  filter_upwards [t3a_pseudoBall_mem_nhds hz₀ hz₀ (by rw [pseudoHyp_self]; exact hη)] with z hz
  obtain ⟨hzD, hzη⟩ := hz
  rw [tsum_subtype Γ (fun w ↦ F w z), tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      by_contra hne
      apply hw
      refine ⟨hwΓ, ?_⟩
      have h1 := hF w hwΓ z hzD hne
      have ht := pseudoHyp_triangle hz₀ hzD (hΓ.1 hwΓ)
      rw [pseudoHyp_comm z w] at ht
      linarith
    · exact Set.indicator_of_notMem hwΓ _

/-- A sum over `Γ` whose terms vanish off the finite set `S ⊆ Γ` is the finite sum over `S`. -/
theorem t3a_tsum_eq_sum_of_vanish {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} {S : Finset ℂ} (hS : ↑S ⊆ Γ) (g : ℂ → E) (hg : ∀ w ∈ Γ, w ∉ S → g w = 0) :
    ∑' w : Γ, g w = ∑ w ∈ S, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun w hw ↦ Set.indicator_of_mem (hS hw) _
  · intro w hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]; exact hg w hwΓ hw
    · exact Set.indicator_of_notMem hwΓ _

/-- Local finiteness, with the finite set containing the pseudo-disc of radius `R` around `z₀`. -/
theorem t3a_eventually_tsum_eq_sum' {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR1 : R < 1) (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, ∀ z ∈ 𝔻, F w z ≠ 0 → pseudoHyp w z < R) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (↑S ⊆ Γ) ∧ (∀ w ∈ Γ, pseudoHyp z₀ w < R → w ∈ S) ∧
      ∀ᶠ z in 𝓝 z₀, ∑' w : Γ, F w z = ∑ w ∈ S, F w z := by
  set η : ℝ := (1 - R) / 2 with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  have hRη : R + η < 1 := by rw [hη_def]; linarith
  set S := (hΓ.finite_pseudoBall hRη z₀ hz₀).toFinset
  have hSΓ : ↑S ⊆ Γ := fun w hw ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw
    exact hw.1
  refine ⟨S, hSΓ, fun w hw hwR ↦ ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨hw, by linarith⟩
  filter_upwards [t3a_pseudoBall_mem_nhds hz₀ hz₀ (by rw [pseudoHyp_self]; exact hη)] with z hz
  obtain ⟨hzD, hzη⟩ := hz
  refine t3a_tsum_eq_sum_of_vanish hSΓ (fun w ↦ F w z) fun w hwΓ hw ↦ ?_
  by_contra hne
  apply hw
  rw [Set.Finite.mem_toFinset]
  refine ⟨hwΓ, ?_⟩
  have h1 := hF w hwΓ z hzD hne
  have ht := pseudoHyp_triangle hz₀ hzD (hΓ.1 hwΓ)
  rw [pseudoHyp_comm z w] at ht
  linarith

/-! ## The interpolation weight -/

section Weight

variable {p : ℝ → ℝ} {b : ℝ}

/-- The interpolation weight `ψ = φ + ∑_{w ∈ Γ} wFn p b (φ_w z)` (M17.3). -/
def t3aWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (p : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℝ :=
  φ z + ∑' w : Γ, wFn p b (mobius w z)

theorem t3a_lap_wFn (hp : IsProfile p b) {ζ : ℂ} (hζ : ζ ≠ 0) :
    lap (wFn p b) ζ = -p (‖ζ‖ ^ 2) := by
  have hn : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) ζ := (contDiff_norm_sq ℝ).contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) ζ :=
    (Real.contDiffAt_log.2 (by positivity)).comp ζ hn
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ sFn p b (‖w‖ ^ 2)) ζ :=
    (hp.contDiff_sFn.contDiffAt.of_le (by simp)).comp ζ hn
  change lap (fun w ↦ Real.log (‖w‖ ^ 2) + sFn p b (‖w‖ ^ 2)) ζ = _
  rw [lap_add h1 h2, lap_log_normSq hζ, zero_add]
  exact hp.lap_sFn_normSq ζ

theorem t3a_pseudoHyp_lt_of_wFn_ne_zero (hp : IsProfile p b) {w z : ℂ}
    (h : wFn p b (mobius w z) ≠ 0) : pseudoHyp w z < Real.sqrt b := by
  by_contra h'
  apply h
  apply hp.wFn_eq_zero
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hp.pos.le).symm
    _ ≤ ‖mobius w z‖ ^ 2 := by gcongr; exact not_lt.1 h'

theorem t3a_contDiffAt_wFn_mobius (hp : IsProfile p b) {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻)
    (hzw : z ≠ w) : ContDiffAt ℝ 2 (fun y ↦ wFn p b (mobius w y)) z := by
  have h1 : ContDiffAt ℝ 2 (wFn p b) (mobius w z) :=
    (hp.contDiffOn_wFn.contDiffAt (isOpen_compl_singleton.mem_nhds
      (t3a_mobius_ne_zero hw hz hzw))).of_le (by simp)
  exact h1.comp z (contDiffAt_mobius hw hz)

theorem t3a_invLap_wFn_mobius (hp : IsProfile p b) {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻)
    (hzw : z ≠ w) :
    invLap (fun y ↦ wFn p b (mobius w y)) z =
      -((1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2)) := by
  have h1 : ContDiffAt ℝ 2 (wFn p b) (mobius w z) :=
    (hp.contDiffOn_wFn.contDiffAt (isOpen_compl_singleton.mem_nhds
      (t3a_mobius_ne_zero hw hz hzw))).of_le (by simp)
  change invLap (wFn p b ∘ mobius w) z = _
  rw [invLap_comp_mobius hw hz h1, invLap, t3a_lap_wFn hp (t3a_mobius_ne_zero hw hz hzw)]
  ring

theorem t3a_sqrt_lt_one (hb1 : b < 1) : Real.sqrt b < 1 := by
  rw [Real.sqrt_lt' one_pos]; simpa using hb1

/-- The singular part, near a point of `𝔻 ∖ Γ`, is a fixed finite sum. -/
theorem t3a_eventually_tsum_wFn (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (↑S ⊆ Γ) ∧ (∀ w ∈ Γ, pseudoHyp z₀ w < Real.sqrt b → w ∈ S) ∧
      ∀ᶠ z in 𝓝 z₀, ∑' w : Γ, wFn p b (mobius w z) = ∑ w ∈ S, wFn p b (mobius w z) :=
  t3a_eventually_tsum_eq_sum' hΓ (t3a_sqrt_lt_one hb1) (fun w z ↦ wFn p b (mobius w z))
    (fun _ _ _ _ h ↦ t3a_pseudoHyp_lt_of_wFn_ne_zero hp h) hz₀

theorem t3a_contDiffOn_tsum_wFn (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) :
    ContDiffOn ℝ 2 (fun z ↦ ∑' w : Γ, wFn p b (mobius w z)) (𝔻 \ Γ) := by
  intro z₀ hz₀
  obtain ⟨S, hSΓ, -, hev⟩ := t3a_eventually_tsum_wFn hp hb1 hΓ hz₀.1
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  refine ContDiffAt.sum fun w hw ↦ t3a_contDiffAt_wFn_mobius hp (hΓ.1 (hSΓ hw)) hz₀.1 ?_
  rintro rfl
  exact hz₀.2 (hSΓ hw)

theorem t3a_invLap_tsum_wFn (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻 \ Γ) :
    invLap (fun z ↦ ∑' w : Γ, wFn p b (mobius w z)) z₀ =
      -∑' w : Γ, (1 - ‖mobius w z₀‖ ^ 2) ^ 2 * p (‖mobius w z₀‖ ^ 2) := by
  obtain ⟨S, hSΓ, hSmem, hev⟩ := t3a_eventually_tsum_wFn hp hb1 hΓ hz₀.1
  have hne : ∀ w ∈ S, z₀ ≠ w := by
    rintro w hw rfl
    exact hz₀.2 (hSΓ hw)
  have hvan : ∀ w ∈ Γ, w ∉ S → (1 - ‖mobius w z₀‖ ^ 2) ^ 2 * p (‖mobius w z₀‖ ^ 2) = 0 := by
    intro w hwΓ hwS
    have h1 : Real.sqrt b ≤ pseudoHyp w z₀ := by
      by_contra h
      exact hwS (hSmem w hwΓ (by rw [pseudoHyp_comm]; exact not_le.1 h))
    rw [hp.vanish _ (by
      calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hp.pos.le).symm
        _ ≤ ‖mobius w z₀‖ ^ 2 := by gcongr; exact h1), mul_zero]
  rw [t3a_tsum_eq_sum_of_vanish hSΓ _ hvan, invLap, lap_congr hev,
    lap_finset_sum S (fun w z ↦ wFn p b (mobius w z))
      fun w hw ↦ t3a_contDiffAt_wFn_mobius hp (hΓ.1 (hSΓ hw)) hz₀.1 (hne w hw),
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have := t3a_invLap_wFn_mobius hp (hΓ.1 (hSΓ hw)) hz₀.1 (hne w hw)
  rw [invLap] at this
  exact this

theorem t3a_tsum_wFn_nonpos (hp : IsProfile p b) {Γ : Set ℂ} (hΓD : Γ ⊆ 𝔻) {z : ℂ}
    (hz : z ∈ 𝔻 \ Γ) : ∑' w : Γ, wFn p b (mobius w z) ≤ 0 := by
  refine tsum_nonpos fun w ↦ hp.wFn_nonpos (t3a_mobius_ne_zero (hΓD w.2) hz.1 ?_)
  rintro h
  exact hz.2 (h ▸ w.2)

/-- Property (v): away from `Γ` the singular part is bounded below. -/
theorem t3a_exists_tsum_wFn_ge (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ 𝔻, (∀ w ∈ Γ, η ≤ pseudoHyp w z) →
      -C ≤ ∑' w : Γ, wFn p b (mobius w z) := by
  obtain ⟨CW, hCW⟩ := hp.exists_wFn_ge hη
  have hR1 := t3a_sqrt_lt_one hb1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hR1
  refine ⟨N * |CW|, fun z hz hfar ↦ ?_⟩
  rw [t3a_tsum_eq_sum hΓ hR1 hz (fun w ↦ wFn p b (mobius w z)) fun w _ h ↦ by
    rw [pseudoHyp_comm]; exact t3a_pseudoHyp_lt_of_wFn_ne_zero hp h]
  set S := (hΓ.finite_pseudoBall hR1 z hz).toFinset
  have hb := abs_finset_sum_le_card_mul S (fun w ↦ wFn p b (mobius w z)) (C := |CW|) ?_
  · have hc : (S.card : ℝ) ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ (hΓ.finite_pseudoBall hR1 z hz)]
      exact_mod_cast hN z hz
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    linarith [neg_abs_le (∑ w ∈ S, wFn p b (mobius w z))]
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    have h1 := hCW (mobius w z) (hfar w hw.1)
    have h2 := hp.wFn_nonpos (z := mobius w z) (by
      intro h0
      have := hfar w hw.1
      rw [pseudoHyp, h0, norm_zero] at this
      linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

/-- Property (ii) of the paper: near `w₀ ∈ Γ` the singular part is `log |φ_{w₀}(z)|²` up to a
bounded error. -/
theorem t3a_exists_abs_tsum_wFn_sub_log_le (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) :
    ∃ C₁ : ℝ, ∀ w₀ ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w₀ z < ε₀ → z ≠ w₀ →
      |∑' w : Γ, wFn p b (mobius w z) - Real.log (‖mobius w₀ z‖ ^ 2)| ≤ C₁ := by
  obtain ⟨CS, hCS⟩ := hp.exists_abs_sFn_le 1
  obtain ⟨CW, hCW⟩ := hp.exists_wFn_ge hε₀
  set R : ℝ := max (Real.sqrt b) ε₀
  have hR1 : R < 1 := max_lt (t3a_sqrt_lt_one hb1) hε₀1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hR1
  refine ⟨CS + N * |CW|, fun w₀ hw₀ z hz hzw₀ _ ↦ ?_⟩
  rw [t3a_tsum_eq_sum hΓ hR1 hz (fun w ↦ wFn p b (mobius w z)) fun w _ h ↦ by
    rw [pseudoHyp_comm]
    exact (t3a_pseudoHyp_lt_of_wFn_ne_zero hp h).trans_le (le_max_left _ _)]
  set S := (hΓ.finite_pseudoBall hR1 z hz).toFinset with hS
  have hw₀S : w₀ ∈ S := by
    rw [hS, Set.Finite.mem_toFinset]
    refine ⟨hw₀, ?_⟩
    rw [pseudoHyp_comm]
    exact hzw₀.trans_le (le_max_right _ _)
  rw [← Finset.add_sum_erase S _ hw₀S]
  have hown : wFn p b (mobius w₀ z) =
      Real.log (‖mobius w₀ z‖ ^ 2) + sFn p b (‖mobius w₀ z‖ ^ 2) := rfl
  have hS1 : |sFn p b (‖mobius w₀ z‖ ^ 2)| ≤ CS := by
    apply hCS
    refine ⟨by positivity, ?_⟩
    have := pseudoHyp_lt_one (hΓ.1 hw₀) hz
    rw [pseudoHyp] at this
    nlinarith [norm_nonneg (mobius w₀ z)]
  have hrest := abs_finset_sum_le_card_mul (S.erase w₀) (fun w ↦ wFn p b (mobius w z))
    (C := |CW|) ?_
  · have hc : ((S.erase w₀).card : ℝ) ≤ N := by
      have h1 : (S.erase w₀).card ≤ S.card := Finset.card_erase_le
      have h2 : S.card ≤ N := by
        rw [hS, ← Set.ncard_eq_toFinset_card _ (hΓ.finite_pseudoBall hR1 z hz)]
        exact hN z hz
      exact_mod_cast h1.trans h2
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    rw [hown]
    have e : Real.log (‖mobius w₀ z‖ ^ 2) + sFn p b (‖mobius w₀ z‖ ^ 2) +
        ∑ w ∈ S.erase w₀, wFn p b (mobius w z) - Real.log (‖mobius w₀ z‖ ^ 2) =
        sFn p b (‖mobius w₀ z‖ ^ 2) + ∑ w ∈ S.erase w₀, wFn p b (mobius w z) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · intro w hw
    rw [Finset.mem_erase] at hw
    obtain ⟨hww₀, hw⟩ := hw
    rw [hS, Set.Finite.mem_toFinset] at hw
    have hfar : ε₀ ≤ pseudoHyp w z := by
      have := t3a_lt_pseudoHyp_of_sep hΓ.1 hsep hw₀ hw.1 hww₀ hz hzw₀
      linarith
    have h1 := hCW (mobius w z) hfar
    have h2 := hp.wFn_nonpos (z := mobius w z) (by
      intro h0
      rw [pseudoHyp, h0, norm_zero] at hfar
      linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

end Weight

/-- `K̃ = (1 − t)² p(t)` for the disc profile, `t = |ζ|² < 1`. -/
theorem t3a_discKernel_eq {t₁ t₂ t₃ t₄ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    discKernel t₁ t₂ t₃ t₄ ζ = (1 - ‖ζ‖ ^ 2) ^ 2 * discProfile t₁ t₂ t₃ t₄ (‖ζ‖ ^ 2) := by
  have h1 : 1 - ‖ζ‖ ^ 2 ≠ 0 := by
    have : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    linarith
  unfold discKernel discProfile
  rcases eq_or_ne (discConst t₁ t₂ t₃ t₄) 0 with h | h
  · simp [h]
  · field_simp

/-- The interpolation weight and its properties (M17.3 / M13 `interpWeight_spec`). -/
theorem t3a_weight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hΓ : IsDiskSeparated Γ) {t₁ t₂ t₃ t₄ : ℝ} (hp : IsProfile (discProfile t₁ t₂ t₃ t₄) t₄)
    (h₄ : t₄ < 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) :
    ContDiffOn ℝ 2 (t3aWeight φ Γ (discProfile t₁ t₂ t₃ t₄) t₄) (𝔻 \ Γ) ∧
    (∀ z ∈ 𝔻 \ Γ, invLap (t3aWeight φ Γ (discProfile t₁ t₂ t₃ t₄) t₄) z =
      invLap φ z - discKernelSum t₁ t₂ t₃ t₄ Γ z) ∧
    (∀ z ∈ 𝔻 \ Γ, t3aWeight φ Γ (discProfile t₁ t₂ t₃ t₄) t₄ z ≤ φ z) ∧
    (∃ C₁ : ℝ, ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → z ≠ w →
      |t3aWeight φ Γ (discProfile t₁ t₂ t₃ t₄) t₄ z - φ z - Real.log (‖mobius w z‖ ^ 2)| ≤
        C₁) ∧
    (∃ C₂ : ℝ, ∀ z ∈ 𝔻, (∀ w ∈ Γ, ε₀ / 2 ≤ pseudoHyp w z) →
      φ z - C₂ ≤ t3aWeight φ Γ (discProfile t₁ t₂ t₃ t₄) t₄ z) := by
  set p := discProfile t₁ t₂ t₃ t₄
  have hT := t3a_contDiffOn_tsum_wFn hp h₄ hΓ
  have hopen : IsOpen (𝔻 \ Γ) := hΓ.isOpen_diff
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hφ.mono sdiff_subset).add hT
  · intro z hz
    have hφz : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (isOpen_ball.mem_nhds hz.1)
    have hTz : ContDiffAt ℝ 2 (fun x ↦ ∑' w : Γ, wFn p t₄ (mobius w x)) z :=
      hT.contDiffAt (hopen.mem_nhds hz)
    have hI := t3a_invLap_tsum_wFn hp h₄ hΓ hz
    unfold invLap at hI ⊢
    change (1 - ‖z‖ ^ 2) ^ 2 * lap (fun x ↦ φ x + ∑' w : Γ, wFn p t₄ (mobius w x)) z = _
    rw [lap_add hφz hTz, mul_add, hI, discKernelSum]
    have hsum : ∑' w : Γ, (1 - ‖mobius (w : ℂ) z‖ ^ 2) ^ 2 * p (‖mobius (w : ℂ) z‖ ^ 2) =
        ∑' w : Γ, discKernel t₁ t₂ t₃ t₄ (mobius z w) := by
      refine tsum_congr fun w ↦ ?_
      have hlt := pseudoHyp_lt_one hz.1 (hΓ.1 w.2)
      rw [t3a_discKernel_eq hlt]
      have e : ‖mobius z w‖ = ‖mobius (w : ℂ) z‖ := pseudoHyp_comm z w
      rw [e]
    rw [hsum]
    ring
  · intro z hz
    have := t3a_tsum_wFn_nonpos hp hΓ.1 hz
    simp only [t3aWeight]
    linarith
  · obtain ⟨C₁, hC₁⟩ := t3a_exists_abs_tsum_wFn_sub_log_le hp h₄ hΓ hε₀ hε₀1 hsep
    refine ⟨C₁, fun w hw z hz hzw hne ↦ ?_⟩
    have := hC₁ w hw z hz hzw hne
    simp only [t3aWeight]
    convert this using 2
    ring
  · obtain ⟨C₂, hC₂⟩ := t3a_exists_tsum_wFn_ge hp h₄ hΓ (half_pos hε₀)
    refine ⟨C₂, fun z hz hfar ↦ ?_⟩
    have := hC₂ z hz hfar
    simp only [t3aWeight]
    linarith

/-! ## Gluing local interpolants -/

section Glue

/-- The glued interpolant `f = ∑_{w ∈ Γ} χ(φ_w(z)) c(w) e^{G_w(z)}`. -/
def t3aGlue (Γ : Set ℂ) (χc : ℂ → ℂ) (G : ℂ → ℂ → ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' w : Γ, χc (mobius w z) * (c w * Complex.exp (G w z))

variable {Γ : Set ℂ} {ε₀ : ℝ} {χc : ℂ → ℂ} {G : ℂ → ℂ → ℂ} {c : ℂ → ℂ}

theorem t3a_glue_eq_of_mem (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ 𝔻)
    (hzw : pseudoHyp w z < ε₀) :
    t3aGlue Γ χc G c z = χc (mobius w z) * (c w * Complex.exp (G w z)) := by
  unfold t3aGlue
  rw [tsum_eq_single (⟨w, hw⟩ : Γ)]
  intro w' hw'
  have hne : (w' : ℂ) ≠ w := fun h ↦ hw' (Subtype.ext h)
  have := t3a_lt_pseudoHyp_of_sep hΓD hsep hw w'.2 hne hz hzw
  rw [hχ0 (mobius w' z) (by
    change 3 * ε₀ / 4 ≤ pseudoHyp w' z; linarith [pseudoHyp_nonneg w z]), zero_mul]

theorem t3a_glue_eventuallyEq_of_mem (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ 𝔻)
    (hzw : pseudoHyp w z < ε₀) :
    t3aGlue Γ χc G c =ᶠ[𝓝 z] fun y ↦ χc (mobius w y) * (c w * Complex.exp (G w y)) :=
  Filter.eventually_of_mem (t3a_pseudoBall_mem_nhds (hΓD hw) hz hzw)
    fun _ hy ↦ t3a_glue_eq_of_mem hΓD hsep hχ0 hw hy.1 hy.2

theorem t3a_glue_eq_zero_of_far (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {z : ℂ}
    (hz : ∀ w ∈ Γ, 3 * ε₀ / 4 ≤ pseudoHyp w z) : t3aGlue Γ χc G c z = 0 := by
  unfold t3aGlue
  refine (tsum_congr fun w ↦ ?_).trans tsum_zero
  rw [hχ0 _ (hz w w.2), zero_mul]

theorem t3a_glue_eventuallyEq_zero (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {z : ℂ} (hz : z ∈ 𝔻)
    (hfar : ∀ w ∈ Γ, ε₀ ≤ pseudoHyp w z) : t3aGlue Γ χc G c =ᶠ[𝓝 z] fun _ ↦ 0 := by
  refine Filter.eventually_of_mem (t3a_pseudoBall_mem_nhds hz hz
    (by rw [pseudoHyp_self]; exact (by positivity : 0 < ε₀ / 4)))
    fun y hy ↦ t3a_glue_eq_zero_of_far hχ0 fun w hw ↦ ?_
  have h1 := hfar w hw
  have ht := pseudoHyp_triangle (hΓD hw) hy.1 hz
  rw [pseudoHyp_comm y z] at ht
  linarith [hy.2]

theorem t3a_contDiffAt_glue_term (hχs : ContDiff ℝ (⊤ : ℕ∞) χc)
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀})
    {w : ℂ} (hw : w ∈ Γ) (hwD : w ∈ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) (hzw : pseudoHyp w z < ε₀) :
    ContDiffAt ℝ 2 (fun y ↦ χc (mobius w y) * (c w * Complex.exp (G w y))) z := by
  have h1 : ContDiffAt ℝ 2 (fun y ↦ χc (mobius w y)) z :=
    (hχs.of_le (by simp)).contDiffAt.comp z (contDiffAt_mobius hwD hz)
  have hd : DifferentiableOn ℂ (fun y ↦ c w * Complex.exp (G w y))
      {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    (differentiableOn_const (c w)).mul (hGd w hw).cexp
  have h2 : ContDiffAt ℝ 2 (fun y ↦ c w * Complex.exp (G w y)) z :=
    ((hd.contDiffOn (t3a_isOpen_pseudoBall hwD ε₀)).contDiffAt
      (t3a_pseudoBall_mem_nhds hwD hz hzw)).restrict_scalars ℝ
  exact h1.mul h2

theorem t3a_contDiffOn_glue (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀}) :
    ContDiffOn ℝ 2 (t3aGlue Γ χc G c) 𝔻 := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : ∃ w ∈ Γ, pseudoHyp w z < ε₀
  · obtain ⟨w, hw, hzw⟩ := h
    exact (t3a_contDiffAt_glue_term hχs hGd hw (hΓD hw) hz hzw).congr_of_eventuallyEq
      (t3a_glue_eventuallyEq_of_mem hΓD hsep hχ0 hw hz hzw)
  · push Not at h
    exact contDiffAt_const.congr_of_eventuallyEq (t3a_glue_eventuallyEq_zero hΓD hε₀ hχ0 hz h)

theorem t3a_glue_apply_of_mem (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hG0 : ∀ w ∈ Γ, G w w = 0) {w : ℂ} (hw : w ∈ Γ) : t3aGlue Γ χc G c w = c w := by
  rw [t3a_glue_eq_of_mem hΓD hsep hχ0 hw (hΓD hw) (by rw [pseudoHyp_self]; exact hε₀),
    mobius_self, hχ1 0 (by rw [norm_zero]; positivity), hG0 w hw, Complex.exp_zero, mul_one,
    one_mul]

/-- Near `w ∈ Γ`, the glued function is the local interpolant `c(w) e^{G_w}`. -/
theorem t3a_glue_eventuallyEq_local (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ 𝔻) (hzw : pseudoHyp w z < ε₀ / 2) :
    t3aGlue Γ χc G c =ᶠ[𝓝 z] fun y ↦ c w * Complex.exp (G w y) := by
  refine Filter.eventually_of_mem (t3a_pseudoBall_mem_nhds (hΓD hw) hz hzw) fun y hy ↦ ?_
  rw [t3a_glue_eq_of_mem hΓD hsep hχ0 hw hy.1 (by linarith [hy.2]), hχ1 _ hy.2, one_mul]

theorem t3a_differentiableOn_glue (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀}) {w : ℂ}
    (hw : w ∈ Γ) : DifferentiableOn ℂ (t3aGlue Γ χc G c) {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2} := by
  intro z hz
  have hz' : pseudoHyp w z < ε₀ := by linarith [hz.2]
  have hd : DifferentiableAt ℂ (fun y ↦ c w * Complex.exp (G w y)) z :=
    (differentiableAt_const (c w)).mul
      (((hGd w hw).differentiableAt (t3a_pseudoBall_mem_nhds (hΓD hw) hz.1 hz')).cexp)
  exact (hd.congr_of_eventuallyEq
    (t3a_glue_eventuallyEq_local hΓD hε₀ hsep hχ1 hχ0 hw hz.1 hz.2)).differentiableWithinAt

/-- `∂̄f` is supported in the pseudo-annuli `ε₀/2 ≤ ρ(w, z) < ε₀`. -/
theorem t3a_dbar_glue_ne_zero (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ1 : ∀ z, ‖z‖ < ε₀ / 2 → χc z = 1) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀}) {z : ℂ}
    (hz : z ∈ 𝔻) (hne : dbar (t3aGlue Γ χc G c) z ≠ 0) :
    ∃ w ∈ Γ, ε₀ / 2 ≤ pseudoHyp w z ∧ pseudoHyp w z < ε₀ := by
  by_cases h : ∃ w ∈ Γ, pseudoHyp w z < ε₀
  · obtain ⟨w, hw, hzw⟩ := h
    refine ⟨w, hw, ?_, hzw⟩
    by_contra h2
    apply hne
    apply dbar_eq_zero_of_differentiableAt
    exact (t3a_differentiableOn_glue hΓD hε₀ hsep hχ1 hχ0 hGd hw).differentiableAt
      (t3a_pseudoBall_mem_nhds (hΓD hw) hz (not_le.1 h2))
  · push Not at h
    exfalso
    apply hne
    rw [dbar_congr (t3a_glue_eventuallyEq_zero hΓD hε₀ hχ0 hz h)]
    exact dbar_eq_zero_of_differentiableAt (differentiableAt_const _)

theorem t3a_dbar_glue_eq (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0)
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀})
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ 𝔻) (hzw : pseudoHyp w z < ε₀) :
    dbar (t3aGlue Γ χc G c) z =
      dbar χc (mobius w z) * conj (deriv (mobius w) z) * (c w * Complex.exp (G w z)) := by
  rw [dbar_congr (t3a_glue_eventuallyEq_of_mem hΓD hsep hχ0 hw hz hzw)]
  have hd : DifferentiableAt ℂ (fun y ↦ c w * Complex.exp (G w y)) z :=
    (differentiableAt_const (c w)).mul
      (((hGd w hw).differentiableAt (t3a_pseudoBall_mem_nhds (hΓD hw) hz hzw)).cexp)
  have hχd : DifferentiableAt ℝ χc (mobius w z) := hχs.differentiable (by simp) _
  have hmd : DifferentiableAt ℂ (mobius w) z := differentiableAt_mobius (hΓD hw) hz
  have hcd : DifferentiableAt ℝ (fun y ↦ χc (mobius w y)) z :=
    hχd.comp z (hmd.restrictScalars ℝ)
  rw [dbar_mul hcd (hd.restrictScalars ℝ), dbar_eq_zero_of_differentiableAt hd, mul_zero,
    add_zero]
  congr 1
  exact dbar_comp_holomorphic hχd hmd

theorem t3a_glue_bound (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) (hχb : ∀ z, ‖χc z‖ ≤ 1) {φ : ℂ → ℝ} {K : ℝ}
    (hGb : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K)
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ 𝔻) (hzw : pseudoHyp w z < ε₀) :
    ‖t3aGlue Γ χc G c z‖ ^ 2 * Real.exp (-φ z) ≤
      Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) := by
  rw [t3a_glue_eq_of_mem hΓD hsep hχ0 hw hz hzw, norm_mul, mul_pow]
  have h1 : ‖χc (mobius w z)‖ ^ 2 ≤ 1 := by
    have := hχb (mobius w z)
    have h0 := norm_nonneg (χc (mobius w z))
    nlinarith
  have h2 := norm_mul_exp_sq_mul_exp_le (cw := c w) (hGb w hw z hz hzw)
  calc ‖χc (mobius w z)‖ ^ 2 * ‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)
      = ‖χc (mobius w z)‖ ^ 2 * (‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)) := by ring
    _ ≤ 1 * (‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := by rw [one_mul]; exact h2

theorem t3a_dbar_glue_bound (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χc) (hχ0 : ∀ z, 3 * ε₀ / 4 ≤ ‖z‖ → χc z = 0) {Cχ : ℝ}
    (hCχ : ∀ z, ‖dbar χc z‖ ≤ Cχ) {φ : ℂ → ℝ} {K : ℝ}
    (hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀})
    (hGb : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K)
    {w : ℂ} (hw : w ∈ Γ) {z : ℂ} (hz : z ∈ 𝔻) (hzw : pseudoHyp w z < ε₀) :
    ‖dbar (t3aGlue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z) ≤
      Cχ ^ 2 * Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) / (1 - ‖z‖ ^ 2) ^ 2 := by
  rw [t3a_dbar_glue_eq hΓD hsep hχs hχ0 hGd hw hz hzw, norm_mul, norm_mul, Complex.norm_conj,
    mul_pow, mul_pow]
  have hz2 := one_sub_normSq_pos hz
  have h1 : ‖dbar χc (mobius w z)‖ ^ 2 ≤ Cχ ^ 2 := by
    have := hCχ (mobius w z)
    have h0 := norm_nonneg (dbar χc (mobius w z))
    nlinarith
  have hd1 : ‖deriv (mobius w) z‖ ^ 2 ≤ 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
    have := t3a_norm_deriv_mobius_le (hΓD hw) hz
    rw [one_div, ← inv_pow, ← one_div]
    gcongr
  have h2 := norm_mul_exp_sq_mul_exp_le (cw := c w) (hGb w hw z hz hzw)
  calc ‖dbar χc (mobius w z)‖ ^ 2 * ‖deriv (mobius w) z‖ ^ 2 *
        ‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)
      = ‖dbar χc (mobius w z)‖ ^ 2 * ‖deriv (mobius w) z‖ ^ 2 *
          (‖c w * Complex.exp (G w z)‖ ^ 2 * Real.exp (-φ z)) := by ring
    _ ≤ Cχ ^ 2 * (1 / (1 - ‖z‖ ^ 2) ^ 2) * (Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w))) := by
        gcongr
    _ = _ := by ring

end Glue

/-! ## Integration over unions of pseudo-hyperbolic discs -/

/-- Integrating over `𝔻` a function bounded on each pseudo-disc `Δ_ρ(w, r)` (`w ∈ Γ`) by
`D A(w) / (1 − |w|²)²` and nonpositive off these discs. -/
theorem t3a_lintegral_le_of_forall_pseudoBall {Γ : Set ℂ} (hΓc : Γ.Countable) (hΓD : Γ ⊆ 𝔻)
    {r D : ℝ} (hr : 0 < r) (hr1 : r < 1) (hD : 0 ≤ D) (F A : ℂ → ℝ)
    (hA : ∀ w ∈ Γ, 0 ≤ A w)
    (h0 : ∀ z ∈ 𝔻, (∀ w ∈ Γ, r ≤ pseudoHyp w z) → F z ≤ 0)
    (h1 : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < r → F z ≤ D * A w / (1 - ‖w‖ ^ 2) ^ 2) :
    ∫⁻ z in 𝔻, ENNReal.ofReal (F z) ≤
      ENNReal.ofReal (D * (Real.pi * (r / (1 - r)) ^ 2)) * ∑' w : Γ, ENNReal.ofReal (A w) := by
  have := hΓc.to_subtype
  set P : ℂ → Set ℂ := fun w ↦ {z ∈ 𝔻 | pseudoHyp w z < r}
  set B : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (D * A w / (1 - ‖w‖ ^ 2) ^ 2) with hB
  calc ∫⁻ z in 𝔻, ENNReal.ofReal (F z)
      ≤ ∫⁻ z in 𝔻, ∑' w : Γ, (P w).indicator (fun _ ↦ B w) z := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        by_cases hzw : ∃ w ∈ Γ, pseudoHyp w z < r
        · obtain ⟨w, hw, hzw⟩ := hzw
          refine le_trans ?_ (le_tsum _ (⟨w, hw⟩ : Γ))
          rw [indicator_of_mem (show z ∈ P w from ⟨hz, hzw⟩)]
          exact ENNReal.ofReal_le_ofReal (h1 w hw z hz hzw)
        · push Not at hzw
          rw [ENNReal.ofReal_of_nonpos (h0 z hz hzw)]
          exact zero_le
    _ ≤ ∫⁻ z, ∑' w : Γ, (P w).indicator (fun _ ↦ B w) z := setLIntegral_le_lintegral _ _
    _ = ∑' w : Γ, ∫⁻ z, (P w).indicator (fun _ ↦ B w) z := by
        rw [lintegral_tsum fun w : Γ ↦
          (measurable_const.indicator (measurableSet_pseudoBall (w : ℂ) r)).aemeasurable]
    _ = ∑' w : Γ, B w * volume (P w) := by
        refine tsum_congr fun w ↦ ?_
        rw [lintegral_indicator_const (measurableSet_pseudoBall w r)]
    _ ≤ ∑' w : Γ, ENNReal.ofReal (D * (Real.pi * (r / (1 - r)) ^ 2)) *
          ENNReal.ofReal (A w) := by
        refine tsum_le_tsum fun w ↦ ?_
        have hwD := hΓD w.2
        have hw2 := one_sub_normSq_pos hwD
        have hAw := hA w w.2
        calc B w * volume (P w)
            ≤ B w * ENNReal.ofReal (Real.pi * (r / (1 - r)) ^ 2 * (1 - ‖(w : ℂ)‖ ^ 2) ^ 2) := by
              gcongr
              exact t3a_volume_pseudoBall_le hwD hr hr1
          _ = _ := by
              rw [hB]
              dsimp only
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
    _ = _ := ENNReal.tsum_mul_left

/-- `1/(1 − |z|²) ≤ ((1 + s)/(1 − s)) / (1 − |w|²)` on `Δ_ρ(w, s)`. -/
theorem t3a_inv_one_sub_normSq_le {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) {s : ℝ} (hs1 : s < 1)
    (hzw : pseudoHyp w z < s) :
    1 / (1 - ‖z‖ ^ 2) ≤ (1 + s) / (1 - s) / (1 - ‖w‖ ^ 2) := by
  have hz2 := one_sub_normSq_pos hz
  have hw2 := one_sub_normSq_pos hw
  have hs0 : 0 ≤ s := (pseudoHyp_nonneg w z).trans hzw.le
  have h := (one_sub_normSq_comparable hw hz hs1 hzw).1
  rw [div_le_div_iff₀ hz2 hw2, one_mul]
  calc 1 - ‖w‖ ^ 2 = (1 + s) / (1 - s) * ((1 - s) / (1 + s) * (1 - ‖w‖ ^ 2)) := by
        field_simp
    _ ≤ (1 + s) / (1 - s) * (1 - ‖z‖ ^ 2) := by gcongr

/-- Steps 1–2: a smooth interpolant with controlled `∂̄`. -/
theorem t3a_exists_smooth_interpolant {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodDiskWeight φ)
    (hΓ : IsDiskSeparated Γ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) :
    ∃ C : ℝ, ∀ c : ℂ → ℂ, ∃ f : ℂ → ℂ, ContDiffOn ℝ 2 f 𝔻 ∧ (∀ w ∈ Γ, f w = c w) ∧
      (∀ w ∈ Γ, DifferentiableOn ℂ f {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2}) ∧
      (∀ z ∈ 𝔻, dbar f z ≠ 0 → ∃ w ∈ Γ, ε₀ / 2 ≤ pseudoHyp w z ∧ pseudoHyp w z < ε₀) ∧
      bergmanNormSq φ f ≤ ENNReal.ofReal C * diskSeqNormSq φ Γ c ∧
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal C * diskSeqNormSq φ Γ c := by
  have hΓD := hΓ.1
  have hΓc := hΓ.countable
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    have h0 : 0 ≤ invLap φ z := mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz)
    rw [abs_of_nonneg h0]
    exact hM z hz
  obtain ⟨K, hK⟩ := disc_local_holo_approx hφ.contDiffOn hM' hε₀ hε₀1
  have hK' : ∀ w : ℂ, ∃ G : ℂ → ℂ, w ∈ 𝔻 →
      DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < ε₀} ∧ G w = 0 ∧
        ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G z).re| ≤ K := by
    intro w
    by_cases hw : w ∈ 𝔻
    · obtain ⟨G, hG⟩ := hK w hw
      exact ⟨G, fun _ ↦ hG⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose G hG using hK'
  have hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    fun w hw ↦ (hG w (hΓD hw)).1
  have hG0 : ∀ w ∈ Γ, G w w = 0 := fun w hw ↦ (hG w (hΓD hw)).2.1
  have hGb : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K :=
    fun w hw ↦ (hG w (hΓD hw)).2.2
  obtain ⟨χc, hχs, hχ1, hχ0, hχb, Cχ, hCχ⟩ := exists_cutoff hε₀
  set Q : ℝ := (1 + ε₀) / (1 - ε₀)
  set D : ℝ := (1 + Cχ ^ 2) * Real.exp K * Q with hD_def
  have hD : 0 ≤ D := by positivity
  refine ⟨D * (Real.pi * (ε₀ / (1 - ε₀)) ^ 2), fun c ↦ ?_⟩
  have hA : ∀ w ∈ Γ, 0 ≤ ‖c w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2) := fun w hw ↦ by
    have := one_sub_normSq_pos (hΓD hw); positivity
  -- the key algebraic step `X / (1 - |z|²) ≤ D A(w) / (1 - |w|²)²`
  have hkey : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → ∀ X : ℝ, 0 ≤ X →
      X ≤ (1 + Cχ ^ 2) * Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) →
      X / (1 - ‖z‖ ^ 2) ≤ D * (‖c w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2)) /
        (1 - ‖w‖ ^ 2) ^ 2 := by
    intro w hw z hz hzw X _ hXle
    have hw2 := one_sub_normSq_pos (hΓD hw)
    have hinv := t3a_inv_one_sub_normSq_le (hΓD hw) hz hε₀1 hzw
    have hz2 := one_sub_normSq_pos hz
    calc X / (1 - ‖z‖ ^ 2) = X * (1 / (1 - ‖z‖ ^ 2)) := by ring
      _ ≤ ((1 + Cχ ^ 2) * Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w))) *
            (Q / (1 - ‖w‖ ^ 2)) := by
          gcongr
      _ = _ := by rw [hD_def]; field_simp
  refine ⟨t3aGlue Γ χc G c,
    t3a_contDiffOn_glue hΓD hε₀ hsep hχs hχ0 hGd,
    fun w hw ↦ t3a_glue_apply_of_mem hΓD hε₀ hsep hχ1 hχ0 hG0 hw,
    fun w hw ↦ t3a_differentiableOn_glue hΓD hε₀ hsep hχ1 hχ0 hGd hw,
    fun z hz ↦ t3a_dbar_glue_ne_zero hΓD hε₀ hsep hχ1 hχ0 hGd hz, ?_, ?_⟩
  · unfold bergmanNormSq diskSeqNormSq
    refine t3a_lintegral_le_of_forall_pseudoBall hΓc hΓD hε₀ hε₀1 hD
      (fun z ↦ ‖t3aGlue Γ χc G c z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
      (fun w ↦ ‖c w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2)) hA ?_ ?_
    · intro z _ hfar
      rw [t3a_glue_eq_zero_of_far hχ0 fun w hw ↦ by linarith [hfar w hw]]
      simp
    · intro w hw z hz hzw
      refine hkey w hw z hz hzw _ (by positivity) ?_
      refine (t3a_glue_bound hΓD hsep hχ0 hχb hGb hw hz hzw).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [Real.exp_pos K, sq_nonneg Cχ]
  · unfold diskSeqNormSq
    refine t3a_lintegral_le_of_forall_pseudoBall hΓc hΓD hε₀ hε₀1 hD
      (fun z ↦ ‖dbar (t3aGlue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2))
      (fun w ↦ ‖c w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2)) hA ?_ ?_
    · intro z hz hfar
      by_cases h0 : dbar (t3aGlue Γ χc G c) z = 0
      · simp [h0]
      · exfalso
        obtain ⟨w, hw, -, hzw⟩ := t3a_dbar_glue_ne_zero hΓD hε₀ hsep hχ1 hχ0 hGd hz h0
        linarith [hfar w hw]
    · intro w hw z hz hzw
      have hz2 := one_sub_normSq_pos hz
      have hb := t3a_dbar_glue_bound hΓD hsep hχs hχ0 hCχ hGd hGb hw hz hzw (c := c) (φ := φ)
      have e : ‖dbar (t3aGlue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2) =
          (‖dbar (t3aGlue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2) ^ 2) /
            (1 - ‖z‖ ^ 2) := by
        field_simp
      rw [e]
      refine hkey w hw z hz hzw _ (by positivity) ?_
      have hb' : ‖dbar (t3aGlue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2) ^ 2 ≤
          Cχ ^ 2 * Real.exp K * (‖c w‖ ^ 2 * Real.exp (-φ w)) := by
        rw [le_div_iff₀ (by positivity)] at hb
        exact hb
      refine hb'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Real.exp_pos K, sq_nonneg Cχ]

/-! ## Solving `∂̄`, removability, and the interpolant -/

section Assemble

variable {Γ : Set ℂ} {ε₀ : ℝ}

/-- The input of Ohsawa's theorem is finite: on the support of `∂̄f` the weight `ψ` is comparable
to `φ`. -/
theorem t3a_lintegral_dbar_le (hΓD : Γ ⊆ 𝔻)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    {φ ψ : ℂ → ℝ} {C₂ : ℝ}
    (hC₂ : ∀ z ∈ 𝔻, (∀ w ∈ Γ, ε₀ / 2 ≤ pseudoHyp w z) → φ z - C₂ ≤ ψ z) {g : ℂ → ℂ}
    (hg : ∀ z ∈ 𝔻, g z ≠ 0 → ∃ w ∈ Γ, ε₀ / 2 ≤ pseudoHyp w z ∧ pseudoHyp w z < ε₀) :
    ∫⁻ z in 𝔻 \ Γ, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp C₂) *
        ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2)) := by
  calc ∫⁻ z in 𝔻 \ Γ, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2))
      ≤ ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) :=
        lintegral_mono_set sdiff_subset
    _ ≤ ∫⁻ z in 𝔻, ENNReal.ofReal (Real.exp C₂) *
          ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2)) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        have hz2 := one_sub_normSq_pos hz
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases h0 : g z = 0
        · simp [h0]
        · obtain ⟨w, hw, h1, h2⟩ := hg z hz h0
          have hall : ∀ v ∈ Γ, ε₀ / 2 ≤ pseudoHyp v z := by
            intro v hv
            by_cases hvw : v = w
            · rw [hvw]; exact h1
            · have := t3a_lt_pseudoHyp_of_sep hΓD hsep hw hv hvw hz h2
              linarith
          have hle := hC₂ z hz hall
          have hexp : Real.exp (-ψ z) ≤ Real.exp C₂ * Real.exp (-φ z) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
          calc ‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)
              ≤ ‖g z‖ ^ 2 * (Real.exp C₂ * Real.exp (-φ z)) * (1 - ‖z‖ ^ 2) := by gcongr
            _ = Real.exp C₂ * (‖g z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2)) := by ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem t3a_ball_diff_singleton_subset (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) {w : ℂ} (hw : w ∈ Γ) :
    ball w (ε₀ / 2 * (1 - ‖w‖ ^ 2) / 2) \ {w} ⊆ 𝔻 \ Γ := by
  rintro z ⟨hz, hzw⟩
  obtain ⟨hzD, hzρ⟩ := ball_subset_pseudoBall (hΓD hw) (half_pos hε₀) (by linarith) hz
  refine ⟨hzD, fun hzΓ ↦ ?_⟩
  have := hsep z hzΓ w hw hzw
  rw [pseudoHyp_comm] at this
  linarith

/-- Step 5: at each `w ∈ Γ`, `f − H` extends holomorphically across `w` with value `0`. -/
theorem t3a_exists_removable_at (hΓD : Γ ⊆ 𝔻) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) {ψ φ : ℂ → ℝ}
    (hφc : ContinuousOn φ 𝔻) {C₁ : ℝ}
    (hψ4 : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → z ≠ w →
      |ψ z - φ z - Real.log (‖mobius w z‖ ^ 2)| ≤ C₁)
    {f U H : ℂ → ℂ} (hf : ∀ w ∈ Γ, DifferentiableOn ℂ f {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2})
    (hH : DifferentiableOn ℂ H (𝔻 \ Γ))
    (hae : ∀ᵐ z ∂(volume.restrict (𝔻 \ Γ)), f z - U z = H z)
    (hU : ∫⁻ z in 𝔻 \ Γ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) < ∞)
    {w : ℂ} (hw : w ∈ Γ) :
    ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (ball w (ε₀ / 2 * (1 - ‖w‖ ^ 2) / 2)) ∧ V w = 0 ∧
      ∀ z ∈ ball w (ε₀ / 2 * (1 - ‖w‖ ^ 2) / 2) \ {w}, V z = f z - H z := by
  have hwD := hΓD hw
  have hw2 := one_sub_normSq_pos hwD
  have hw1 := norm_lt_one_of_mem_disc hwD
  set r : ℝ := ε₀ / 2 * (1 - ‖w‖ ^ 2) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hsubP : ball w r ⊆ {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2} :=
    ball_subset_pseudoBall hwD (half_pos hε₀) (by linarith)
  have hsub := t3a_ball_diff_singleton_subset hΓD hε₀ hε₀1 hsep hw
  have hcb : closedBall w r ⊆ 𝔻 := by
    refine (closedBall_subset_ball (by linarith : r < 2 * r)).trans ?_
    have := ball_subset_pseudoBall hwD hε₀ hε₀1
    refine fun z hz ↦ (this (by rw [hr_def] at hz; convert hz using 2; ring)).1
  obtain ⟨Φ, hΦ⟩ := (isCompact_closedBall w r).exists_bound_of_continuousOn (hφc.mono hcb)
  have hpos1 : 0 < 1 - ‖w‖ := by linarith
  set B : ℝ := Real.exp (Φ + C₁) / (1 - ‖w‖) ^ 2 with hB_def
  have hB : 0 ≤ B := by positivity
  refine removable_of_lintegral_div_normSq hr
    (((hf w hw).mono (sdiff_subset.trans hsubP)).sub (hH.mono hsub)) ?_
  have hs_meas : MeasurableSet (ball w r \ {w}) :=
    measurableSet_ball.diff (measurableSet_singleton w)
  have hae' : ∀ᵐ z ∂(volume.restrict (ball w r \ {w})),
      z ∈ ball w r \ {w} ∧ f z - U z = H z :=
    (ae_restrict_mem hs_meas).and (ae_restrict_of_ae_restrict_of_subset hsub hae)
  calc ∫⁻ z in ball w r, ENNReal.ofReal (‖f z - H z‖ ^ 2 / ‖z - w‖ ^ 2)
      = ∫⁻ z in ball w r \ {w}, ENNReal.ofReal (‖f z - H z‖ ^ 2 / ‖z - w‖ ^ 2) :=
        setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton w)).symm
    _ ≤ ∫⁻ z in ball w r \ {w},
          ENNReal.ofReal B *
            ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) := by
        refine lintegral_mono_ae (hae'.mono fun z hz ↦ ?_)
        obtain ⟨hz, hzU⟩ := hz
        rw [← ENNReal.ofReal_mul hB]
        apply ENNReal.ofReal_le_ofReal
        have hfH : f z - H z = U z := by rw [← hzU]; ring
        rw [hfH]
        have hzw : z ≠ w := hz.2
        obtain ⟨hzD, hzρ⟩ := hsubP hz.1
        have hz2 := one_sub_normSq_pos hzD
        have hzρ' : pseudoHyp w z < ε₀ := by linarith
        have hmz : 0 < ‖mobius w z‖ := norm_pos_iff.2 (t3a_mobius_ne_zero hwD hzD hzw)
        have hd : 0 < ‖mobius w z‖ ^ 2 := by positivity
        have hΦz : φ z ≤ Φ := by
          have := hΦ z (ball_subset_closedBall hz.1)
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans this
        have key := one_div_le_exp_mul_exp_neg hd (hψ4 w hw z hzD hzρ' hzw) hΦz
        have hm := t3a_norm_mobius_le hwD hzD
        have hzw' : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
        have h1 : 1 / ‖z - w‖ ^ 2 ≤ 1 / (1 - ‖w‖) ^ 2 * (1 / ‖mobius w z‖ ^ 2) := by
          rw [div_mul_div_comm, one_mul]
          apply one_div_le_one_div_of_le (by positivity)
          have : ‖mobius w z‖ * (1 - ‖w‖) ≤ ‖z - w‖ := by
            rwa [le_div_iff₀ hpos1] at hm
          calc (1 - ‖w‖) ^ 2 * ‖mobius w z‖ ^ 2 = (‖mobius w z‖ * (1 - ‖w‖)) ^ 2 := by ring
            _ ≤ ‖z - w‖ ^ 2 := by gcongr
        have h2 : 1 ≤ 1 / (1 - ‖z‖ ^ 2) := by
          rw [le_div_iff₀ hz2]; nlinarith [norm_nonneg z]
        calc ‖U z‖ ^ 2 / ‖z - w‖ ^ 2 = ‖U z‖ ^ 2 * (1 / ‖z - w‖ ^ 2) := by ring
          _ ≤ ‖U z‖ ^ 2 * (1 / (1 - ‖w‖) ^ 2 *
                (Real.exp (Φ + C₁) * Real.exp (-ψ z)) * (1 / (1 - ‖z‖ ^ 2))) := by
              gcongr
              calc 1 / ‖z - w‖ ^ 2 ≤ 1 / (1 - ‖w‖) ^ 2 * (1 / ‖mobius w z‖ ^ 2) := h1
                _ ≤ 1 / (1 - ‖w‖) ^ 2 * (Real.exp (Φ + C₁) * Real.exp (-ψ z)) := by gcongr
                _ = 1 / (1 - ‖w‖) ^ 2 * (Real.exp (Φ + C₁) * Real.exp (-ψ z)) * 1 := by ring
                _ ≤ _ := by gcongr
          _ = B * (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) := by
              rw [hB_def]; field_simp
    _ = ENNReal.ofReal B * ∫⁻ z in ball w r \ {w},
          ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * ∫⁻ z in 𝔻 \ Γ,
          ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) := by
        gcongr
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU

/-- Step 6: the function equal to `c` on `Γ` and to `H` off `Γ` is holomorphic on `𝔻`. -/
theorem t3a_exists_holo_of_removable (hΓD : Γ ⊆ 𝔻) (hΩ : IsOpen (𝔻 \ Γ)) (hε₀ : 0 < ε₀)
    (hε₀1 : ε₀ < 1) (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) {ψ φ : ℂ → ℝ}
    (hφc : ContinuousOn φ 𝔻) {C₁ : ℝ}
    (hψ4 : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → z ≠ w →
      |ψ z - φ z - Real.log (‖mobius w z‖ ^ 2)| ≤ C₁)
    {f U H : ℂ → ℂ} (hf : ∀ w ∈ Γ, DifferentiableOn ℂ f {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2})
    (hH : DifferentiableOn ℂ H (𝔻 \ Γ))
    (hae : ∀ᵐ z ∂(volume.restrict (𝔻 \ Γ)), f z - U z = H z)
    (hU : ∫⁻ z in 𝔻 \ Γ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) < ∞)
    (c : ℂ → ℂ) (hfc : ∀ w ∈ Γ, f w = c w) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧ (∀ w ∈ Γ, h w = c w) ∧
      ∀ z ∈ 𝔻, z ∉ Γ → h z = H z := by
  classical
  refine ⟨fun z ↦ if z ∈ Γ then c z else H z, ?_, fun w hw ↦ ite_eq_left hw,
    fun z _ hz ↦ ite_eq_right hz⟩
  intro z hzD
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hz : z ∈ Γ
  · obtain ⟨V, hVd, hV0, hVeq⟩ :=
      t3a_exists_removable_at hΓD hε₀ hε₀1 hsep hφc hψ4 hf hH hae hU hz
    have hz2 := one_sub_normSq_pos hzD
    set r : ℝ := ε₀ / 2 * (1 - ‖z‖ ^ 2) / 2
    have hr : 0 < r := by positivity
    have hball : ball z r ∈ 𝓝 z := ball_mem_nhds z hr
    have hfz : DifferentiableAt ℂ f z :=
      (hf z hz).differentiableAt
        (t3a_pseudoBall_mem_nhds hzD hzD (by rw [pseudoHyp_self]; positivity))
    have hd : DifferentiableAt ℂ (fun y ↦ f y - V y) z :=
      hfz.sub (hVd.differentiableAt hball)
    refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem hball fun y hy ↦ ?_)
    dsimp only
    by_cases hyz : y = z
    · rw [hyz, ite_eq_left hz, hV0, sub_zero, hfc z hz]
    · have hyΓ : y ∉ Γ :=
        (t3a_ball_diff_singleton_subset hΓD hε₀ hε₀1 hsep hz ⟨hy, hyz⟩).2
      rw [ite_eq_right hyΓ, hVeq y ⟨hy, hyz⟩]
      ring
  · have hzΩ : z ∈ 𝔻 \ Γ := ⟨hzD, hz⟩
    refine ((hH z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hΩ.mem_nhds hzΩ) fun y hy ↦ ite_eq_right hy.2

/-- Step 7: the norm of `h = f − U` (a.e.). -/
theorem t3a_bergmanNormSq_le_of_ae_eq (hΓ0 : volume Γ = 0) {φ ψ : ℂ → ℝ}
    (hφc : ContinuousOn φ 𝔻) (hψφ : ∀ z ∈ 𝔻 \ Γ, ψ z ≤ φ z) {f U H h : ℂ → ℂ}
    (hfc : ContinuousOn f 𝔻) (hae : ∀ᵐ z ∂(volume.restrict (𝔻 \ Γ)), f z - U z = H z)
    (hhH : ∀ z ∈ 𝔻, z ∉ Γ → h z = H z) :
    bergmanNormSq φ h ≤ 2 * bergmanNormSq φ f +
      2 * ∫⁻ z in 𝔻 \ Γ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) := by
  have hrestr : volume.restrict (𝔻 \ Γ) = volume.restrict 𝔻 :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self hΓ0)
  rw [hrestr] at hae ⊢
  have hnotΓ : ∀ᵐ z ∂(volume.restrict 𝔻), z ∉ Γ :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 hΓ0)
  have hae2 : ∀ᵐ z ∂(volume.restrict 𝔻), z ∈ 𝔻 ∧ z ∉ Γ ∧ h z = f z - U z :=
    ((ae_restrict_mem measurableSet_ball).and (hae.and hnotΓ)).mono fun z hz ↦
      ⟨hz.1, hz.2.2, by rw [hhH z hz.1 hz.2.2, hz.2.1]⟩
  have hden : ContinuousOn (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) 𝔻 :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) 𝔻 :=
    ((hfc.norm.pow 2).mul hφc.neg.rexp).div hden fun z hz ↦ (one_sub_normSq_pos hz).ne'
  have hmeas : AEMeasurable
      (fun z ↦ 2 * ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)))
      (volume.restrict 𝔻) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable
      measurableSet_ball).const_mul 2
  unfold bergmanNormSq
  calc ∫⁻ z in 𝔻, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
      ≤ ∫⁻ z in 𝔻, (2 * ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) +
          2 * ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2))) := by
        refine lintegral_mono_ae (hae2.mono fun z hz ↦ ?_)
        obtain ⟨hzD, hzΓ, hzh⟩ := hz
        rw [hzh]
        have hz2 := one_sub_normSq_pos hzD
        have hexp : Real.exp (-φ z) ≤ Real.exp (-ψ z) :=
          Real.exp_le_exp.2 (by linarith [hψφ z ⟨hzD, hzΓ⟩])
        have hle : ‖f z - U z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2) ≤
            2 * (‖f z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) +
              2 * (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) := by
          have h1 := norm_sub_sq_le (f z) (U z)
          have h2 : ‖U z‖ ^ 2 * Real.exp (-φ z) ≤ ‖U z‖ ^ 2 * Real.exp (-ψ z) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          apply div_le_div_of_nonneg_right _ hz2.le
          nlinarith [Real.exp_pos (-φ z)]
        calc ENNReal.ofReal (‖f z - U z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
            ≤ ENNReal.ofReal (2 * (‖f z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) +
                2 * (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2))) :=
              ENNReal.ofReal_le_ofReal hle
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
              simp
    _ = _ := by
        rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

end Assemble

end BOC
