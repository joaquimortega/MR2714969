/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Basic

/-!
# Subharmonic functions in `L^p(ℝⁿ)`: the claims of §2 before Theorem 2.1 (M11)

See `blueprint/M11_Section2.md`.  Paper: pp. 572–573 (TeX l. 91–137).

Throughout, `1 ≤ p < ∞` (`p : ℝ`, `MemLp u (ENNReal.ofReal p) volume`), `Δu = μ` weakly on `E`
(`IsWeakLaplacian univ u μ`) and `μ` is finite on compact sets.  Liouville, `u ≤ 0`, uniqueness
and the representation are false for `p = ∞` (constants, NOTEBOOK N11-1); claim 5 survives at
`p = ∞` (item 6).

1. A (weakly) harmonic function in `L^p(E)` vanishes (`harmonic_Lp_eq_zero`,
   `weakHarmonic_Lp_ae_eq_zero`, from M02's Liouville); hence `u` is determined by `μ`
   (`subharmonic_Lp_unique`).
2. `u ≤ 0` a.e. (`subharmonic_Lp_nonpos`).
3. `n = 2`: `u = 0` a.e. and `μ = 0` (`subharmonic_Lp_plane`).
4. `n ≥ 3`: `u` is the Newtonian potential, `−u = c_n T₂μ` a.e. with `c_n = 1/((n − 2)σ_n)`, so
   `T₂μ ∈ L^p`, and `p > n/(n − 2)` unless `μ = 0` (`subharmonic_Lp_newtonian`); conversely
   `−c_n T₂μ` solves `Δu = μ` whenever `T₂μ ∈ L^p` (`subharmonic_Lp_of_rieszPotential`).
5. Hence, for `n ≥ 3`, a subharmonic `u ∈ L^p(E)` with `Δu = μ` exists iff `T₂μ ∈ L^p(E)`
   (`exists_subharmonic_Lp_iff`); for `n = 2` iff `μ = 0`.
6. `p = ∞` (p. 571 announces `1 ≤ p ≤ ∞`): a bounded `u` with `Δu = μ` exists iff `T₂μ` is
   bounded (`n ≥ 3`, `exists_subharmonic_Linfty_iff`), resp. iff `μ = 0` (`n = 2`,
   `exists_subharmonic_Linfty_iff_of_eq_two`): the bound `|u * η_R − u| ≲ ‖u‖_∞` replaces the
   limit `u * η_R → 0`.

**Route** (README §2.7, NOTEBOOK N11-2).  Instead of the Green decomposition in `B(0, R)` and the
least harmonic majorants `h_R`, we use M02's a.e. identity
`u * η_R(x) − u(x) = ∫ ψ_{0,R}(x − y) dμ(y)` (`IsWeakLaplacian.ae_mollify_sub_eq_lintegral`):
`u * η_R(x) → 0` as `R → ∞` (`p < ∞`), while `ψ_{0,R} = Γ_R − Γ` increases to `c_n |·|^{2−n}`
(`n ≥ 3`) or to `∞` (`n = 2`).  Monotone convergence gives `ofReal(−u(x)) = c_n T₂μ(x)`, resp.
`= ∞ · μ(E)`.  The converse uses Fubini and the representation formula `Φ = Γ * ΔΦ` (M01).

## Implementation notes

* New helper `abs_mollify_le_of_ae_bound` (uniform bound `|u * η_R| ≤ c_E |B₁| ‖u‖_∞`) for
  `exists_ae_lintegral_iSup_meanValueKernel_le`.
* `memLp_newtonPotential`, `memLp_top_newtonPotential`: in this Mathlib the a.e. measurability
  is passed to `eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top` / `memLp_top_of_bound`.
* `neg_fundSol_eq` uses `simp only [hn, ↓reduceIte, …]` since `if_neg` is deprecated.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The Newtonian constant and the kernel `Γ` in terms of `edist` -/

variable (E) in
/-- `c_n = 1/((n − 2)σ_n)`: for `n ≥ 3`, `−Γ(z) = c_n |z|^{2−n}` (`neg_fundSol_eq`), so the
Newtonian potential `∫ Γ(x − y) dμ(y)` of `μ` is `−c_n T₂μ(x)`.  (The paper's `c_n` of p. 572 is
`−c_n`, NOTEBOOK N11-4.) -/
def newtonConst : ℝ :=
  (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹

/-- `newtonConst` in the Mathlib terms of the main statements (`σ_n = n · vol(B(0,1))`). -/
theorem newtonConst_eq :
    newtonConst E = (((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ :=
  rfl

theorem newtonConst_pos (hn : 3 ≤ finrank ℝ E) : 0 < newtonConst E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h3 : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  exact inv_pos.2 (mul_pos (by linarith) sphereArea_pos)

/-- `−Γ(z) = c_n ‖z‖^{2−n}` for `n ≠ 2` (at `z = 0` both sides are `0`). -/
theorem neg_fundSol_eq (hn : finrank ℝ E ≠ 2) (z : E) :
    -fundSol z = newtonConst E * ‖z‖ ^ (2 - (finrank ℝ E : ℝ)) := by
  unfold fundSol
  simp only [hn, ↓reduceIte, div_eq_inv_mul, mul_neg, neg_neg]
  rfl

/-- `Γ(x − y) = −c_n |x − y|^{2−n}` with the `ℝ≥0∞` power of `edist` (`n ≠ 2`; at `y = x` both
sides are `0`: `0 ^ (2 − n) = ∞` has `toReal = 0`). -/
theorem fundSol_sub_eq_neg_toReal (hn : finrank ℝ E ≠ 2) (x y : E) :
    fundSol (x - y) = -(newtonConst E * (edist x y ^ (2 - (finrank ℝ E : ℝ))).toReal) := by
  have hs : (2 : ℝ) - finrank ℝ E ≠ 0 := by
    intro h
    apply hn
    have : (finrank ℝ E : ℝ) = 2 := by linarith
    exact_mod_cast this
  rw [← neg_neg (fundSol (x - y)), neg_fundSol_eq hn]
  congr 2
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero, Real.zero_rpow hs, edist_self]
    rcases lt_or_gt_of_ne hs with h | h
    · rw [ENNReal.zero_rpow_of_neg h]; simp
    · rw [ENNReal.zero_rpow_of_pos h]; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hpos,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le _)]

theorem enorm_fundSol_sub_le (hn : 3 ≤ finrank ℝ E) (x y : E) :
    ‖fundSol (x - y)‖ₑ ≤ ENNReal.ofReal (newtonConst E) * edist x y ^ (2 - (finrank ℝ E : ℝ)) := by
  have hc := newtonConst_pos hn
  rw [fundSol_sub_eq_neg_toReal (by omega), eNorm_neg,
    Real.eNorm_eq_ofReal (mul_nonneg hc.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hc.le]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-! ## Claims 1 and 2: harmonic functions vanish, subharmonic functions are nonpositive -/

/-- **§2, claim 1** (p. 572): a harmonic function in `L^p(E)`, `1 ≤ p < ∞`, vanishes. -/
theorem harmonic_Lp_eq_zero [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {h : E → ℝ}
    (hh : HarmonicOnNhd h univ) (hL : MemLp h (ENNReal.ofReal p) volume) : h = 0 :=
  eq_zero_of_harmonicOnNhd_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hh hL

/-- **§2, claim 1**, weak form: a weakly harmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem weakHarmonic_Lp_ae_eq_zero [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (h : IsWeakLaplacian univ u 0) (hu : MemLp u (ENNReal.ofReal p) volume) : u =ᵐ[volume] 0 :=
  h.ae_eq_zero_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hu

/-- p. 572: "any subharmonic function `u` in `L^p(ℝⁿ)` is completely determined by its
Laplacian" (no finiteness of `μ` is needed). -/
theorem subharmonic_Lp_unique [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u v : E → ℝ}
    {μ : Measure E} (hu : MemLp u (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume) (huμ : IsWeakLaplacian univ u μ)
    (hvμ : IsWeakLaplacian univ v μ) : u =ᵐ[volume] v := by
  filter_upwards [weakHarmonic_Lp_ae_eq_zero hp (huμ.sub hvμ) (hu.sub hv)] with x hx
  exact sub_eq_zero.1 hx

/-- **§2, claim 2** (p. 572): a subharmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, is `≤ 0` a.e.
(`u ≤ u * η_R → 0`; no finiteness of `μ` is needed). -/
theorem subharmonic_Lp_nonpos [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E}
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u ≤ᵐ[volume] 0 := by
  filter_upwards [ae_tendsto_mollify isOpen_univ h.1] with x hx
  have hx := hx (mem_univ x)
  have h2 : ∀ R : ℝ, 0 < R → u x ≤ mollify R u x := fun R hR ↦ by
    refine le_of_tendsto hx ?_
    filter_upwards [Ioc_mem_nhdsGT hR] with r hr
    exact h.mollify_mono hr.1 hr.2 (subset_univ _)
  have hm := tendsto_mollify_atTop_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hu x
  exact ge_of_tendsto hm ((eventually_gt_atTop 0).mono h2)

/-! ## The limit `R → ∞` of the mean-value identity -/

/-- **The limit identity** (any `n ≥ 1`): for a.e. `x`, `u(x) ≤ 0` and
`−u(x) = ∫ sup_k ψ_{0,k+1}(x − y) dμ(y)` (M02's identity with `R = k + 1 → ∞`, monotone
convergence, `u * η_R(x) → 0`). -/
theorem ae_ofReal_neg_eq_lintegral_iSup [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∀ᵐ x, u x ≤ 0 ∧
      ENNReal.ofReal (-u x) = ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ := by
  have hgpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ Nat.cast_add_one_pos k
  have hg : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have gmono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) := fun k l hkl ↦ by
    simp only; gcongr
  filter_upwards [h.ae_mollify_sub_eq_lintegral (fun K hK _ ↦ hμ K hK)] with x hx
  have key := fun k : ℕ ↦ hx ((k : ℝ) + 1) (hgpos k) (subset_univ _)
  have hm : Tendsto (fun k : ℕ ↦ mollify ((k : ℝ) + 1) u x) atTop (𝓝 0) :=
    (tendsto_mollify_atTop_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hu x).comp hg
  refine ⟨ge_of_tendsto' hm fun k ↦ (key k).1, ?_⟩
  have h4 : Tendsto (fun k : ℕ ↦ ∫⁻ y, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (-u x))) := by
    have := ENNReal.tendsto_ofReal (hm.sub_const (u x))
    rw [zero_sub] at this
    exact this.congr fun k ↦ (key k).2.symm
  have hmeas : ∀ k : ℕ, Measurable fun y ↦ meanValueKernel ((k : ℝ) + 1) (x - y) := fun k ↦
    (measurable_meanValueKernel _).comp (measurable_const.sub measurable_id)
  have hmono : Monotone fun (k : ℕ) y ↦ meanValueKernel ((k : ℝ) + 1) (x - y) :=
    fun k l hkl y ↦ meanValueKernel_mono (hgpos k) (gmono hkl) _
  rw [lintegral_iSup hmeas hmono]
  refine tendsto_nhds_unique h4 (tendsto_atTop_iSup fun k l hkl ↦ lintegral_mono fun y ↦ ?_)
  exact hmono hkl y

/-- `n ≥ 3`: `sup_k ψ_{0,k+1}(z) = −Γ(z) = c_n |z|^{2−n}`, for every `z` (both sides are `∞` at
`z = 0`). -/
theorem iSup_meanValueKernel_of_three_le (hn : 3 ≤ finrank ℝ E) (z : E) :
    ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) z =
      ENNReal.ofReal (newtonConst E) * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hc := newtonConst_pos hn
  have hn2 : (2 : ℝ) - finrank ℝ E < 0 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  have hgpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ Nat.cast_add_one_pos k
  have hg : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have gmono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) := fun k l hkl ↦ by
    simp only; gcongr
  by_cases hz : z = 0
  · subst hz
    rw [eNorm_zero, ENNReal.zero_rpow_of_neg hn2, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 hc).ne']
    refine eq_top_iff.2 (le_iSup_of_le 0 ?_)
    rw [Nat.cast_zero, zero_add, meanValueKernel_zero (by omega) one_pos]
  · have hmono : Monotone fun k : ℕ ↦ meanValueKernel ((k : ℝ) + 1) z :=
      fun k l hkl ↦ meanValueKernel_mono (hgpos k) (gmono hkl) _
    have := tendsto_nhds_unique (tendsto_atTop_iSup hmono)
      ((tendsto_meanValueKernel_atTop_of_three_le hn hz).comp hg)
    rw [this, neg_fundSol_eq (by omega), ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz), ofReal_norm]

/-- `n = 2`: `sup_k ψ_{0,k+1}(z) = ∞` for every `z`. -/
theorem iSup_meanValueKernel_of_eq_two (hn : finrank ℝ E = 2) (z : E) :
    ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) z = ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hgpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ Nat.cast_add_one_pos k
  have hg : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have gmono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) := fun k l hkl ↦ by
    simp only; gcongr
  have hmono : Monotone fun k : ℕ ↦ meanValueKernel ((k : ℝ) + 1) z :=
    fun k l hkl ↦ meanValueKernel_mono (hgpos k) (gmono hkl) _
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono)
    ((tendsto_meanValueKernel_atTop_of_eq_two hn z).comp hg)

theorem lintegral_iSup_meanValueKernel_of_three_le (hn : 3 ≤ finrank ℝ E) (μ : Measure E)
    (x : E) :
    ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ =
      ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x := by
  simp_rw [iSup_meanValueKernel_of_three_le hn, ← eDist_eq_eNorm_sub]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem lintegral_iSup_meanValueKernel_of_eq_two (hn : finrank ℝ E = 2) (μ : Measure E)
    (x : E) :
    ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ = ∞ * μ univ := by
  simp_rw [iSup_meanValueKernel_of_eq_two hn]
  exact lintegral_const ∞

/-! ## Claim 3: the plane -/

/-- **§2, claim 3** (p. 573): there are no nonzero subharmonic functions in `L^p(ℝ²)`,
`1 ≤ p < ∞`: if `Δu = μ` weakly on `E`, `dim E = 2`, `μ` finite on compact sets and
`u ∈ L^p(E)`, then `u = 0` a.e. and `μ = 0`. -/
theorem subharmonic_Lp_plane (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] 0 ∧ μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have H := ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h
  simp_rw [lintegral_iSup_meanValueKernel_of_eq_two hn μ] at H
  have hμ0 : μ univ = 0 := by
    obtain ⟨x, -, hx⟩ := H.exists
    by_contra hne
    rw [ENNReal.top_mul hne] at hx
    exact ENNReal.ofReal_ne_top hx
  refine ⟨?_, Measure.measure_univ_eq_zero.1 hμ0⟩
  filter_upwards [H] with x ⟨hle, hx⟩
  rw [hμ0, mul_zero, ENNReal.ofReal_eq_zero] at hx
  exact le_antisymm hle (neg_nonpos.1 hx)

/-! ## Claim 4: `n ≥ 3`, Newtonian potentials -/

/-- **Newtonian representation** (p. 573), `ℝ≥0∞` form: for a.e. `x`, `u(x) ≤ 0` and
`−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)`. -/
theorem ae_ofReal_neg_eq_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∀ᵐ x, u x ≤ 0 ∧
      ENNReal.ofReal (-u x) = ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact (ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h).mono fun x hx ↦
    ⟨hx.1, hx.2.trans (lintegral_iSup_meanValueKernel_of_three_le hn μ x)⟩

/-- `T₂μ ∈ L^p(E)` when `Δu = μ` for some `u ∈ L^p(E)`, `n ≥ 3`. -/
theorem lintegral_rieszPotential_rpow_lt_top_of_subharmonic (hn : 3 ≤ finrank ℝ E) {p : ℝ}
    (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hc := newtonConst_pos hn
  have hp0 : 0 < p := by linarith
  have h1 : ∀ᵐ x ∂volume, (ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x) ^ p ≤
      ‖u x‖ₑ ^ p := by
    filter_upwards [ae_ofReal_neg_eq_rieszPotential hn hp hμ hu h] with x hx
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [← hx.2, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have h2 : ∫⁻ x, ‖u x‖ₑ ^ p < ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal p)
      (by simpa using hp0) ENNReal.ofReal_ne_top hu.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have h3 : ENNReal.ofReal (newtonConst E) ^ p * ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ := by
    rw [← lintegral_const_mul _ ((measurable_rieszPotential 2 μ).pow_const p)]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h2
    filter_upwards [h1] with x hx
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hx
  exact ENNReal.lt_top_of_mul_ne_top_right h3.ne (ENNReal.rpow_pos
    (ENNReal.ofReal_pos.2 hc) ENNReal.ofReal_ne_top).ne'

/-- `T_α μ(x) < ∞` a.e. when `T_α μ ∈ L^p`, `p > 0`. -/
theorem ae_rieszPotential_lt_top {α p : ℝ} (hp : 0 < p) {μ : Measure E}
    (hT : ∫⁻ x, rieszPotential α μ x ^ p < ∞) : ∀ᵐ x, rieszPotential α μ x < ∞ := by
  filter_upwards [ae_lt_top ((measurable_rieszPotential α μ).pow_const p) hT.ne] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 hx

omit [FiniteDimensional ℝ E] in
/-- `T_α μ(x) < ∞` forces `μ{x} = 0` when `α < n`. -/
theorem measure_singleton_eq_zero_of_rieszPotential_lt_top {α : ℝ} (hα : α < finrank ℝ E)
    {μ : Measure E} {x : E} (hx : rieszPotential α μ x < ∞) : μ {x} = 0 := by
  by_contra hne
  have hα' : α - (finrank ℝ E : ℝ) < 0 := by linarith
  have h1 : ∫⁻ y in {x}, edist x y ^ (α - finrank ℝ E) ∂μ ≤ rieszPotential α μ x :=
    setLIntegral_le_lintegral _ _
  rw [lintegral_singleton, edist_self, ENNReal.zero_rpow_of_neg hα', ENNReal.top_mul hne] at h1
  exact hx.not_ge h1

/-- The Newtonian potential as a Bochner integral: `∫ Γ(x − y) dμ(y) = −c_n T₂μ(x)` when
`T₂μ(x) < ∞`, `n ≥ 3`. -/
theorem integral_fundSol_eq_neg_rieszPotential (hn : 3 ≤ finrank ℝ E) {μ : Measure E} {x : E}
    (hx : rieszPotential 2 μ x < ∞) :
    ∫ y, fundSol (x - y) ∂μ = -(newtonConst E * (rieszPotential 2 μ x).toReal) := by
  have hn2 : (2 : ℝ) < finrank ℝ E := by exact_mod_cast (show 2 < finrank ℝ E by omega)
  have hx0 := measure_singleton_eq_zero_of_rieszPotential_lt_top hn2 hx
  simp_rw [fundSol_sub_eq_neg_toReal (by omega) x]
  rw [integral_neg, integral_const_mul]
  congr 3
  refine integral_toReal (measurable_edist_right.pow_const _).aemeasurable ?_
  rw [ae_iff]
  refine measure_mono_null (t := {x}) (fun y hy ↦ ?_) hx0
  by_contra hyx
  exact hy (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero
    (edist_pos.2 (Ne.symm hyx)).ne' (edist_ne_top _ _)))

/-- **§2, claim 4** (p. 573), with M01's normalisation: `u = Γ * μ` a.e., i.e.
`u(x) = ∫ Γ(x − y) dμ(y) = −c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`. -/
theorem subharmonic_Lp_ae_eq_integral_fundSol (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] fun x ↦ ∫ y, fundSol (x - y) ∂μ := by
  have hc := newtonConst_pos hn
  have hT := lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h
  filter_upwards [ae_ofReal_neg_eq_rieszPotential hn hp hμ hu h,
    ae_rieszPotential_lt_top (by linarith) hT] with x hx hfin
  rw [integral_fundSol_eq_neg_rieszPotential hn hfin]
  have := congrArg ENNReal.toReal hx.2
  rw [ENNReal.toReal_ofReal (neg_nonneg.2 hx.1),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this
  linarith

/-! ### `p > n/(n − 2)` unless `μ = 0` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem exists_measure_ball_pos {μ : Measure E} (hμ0 : μ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ 0 < μ (ball (0 : E) ρ) := by
  by_contra hcon
  push Not at hcon
  apply hμ0
  refine Measure.measure_univ_eq_zero.1 ?_
  rw [← Metric.iUnion_ball_nat_succ (0 : E)]
  exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.1 (hcon _ (Nat.cast_add_one_pos k))

omit [FiniteDimensional ℝ E] in
/-- Far from `B(a, ρ)`: `μ(B(a, ρ)) (2|x − a|)^{α−n} ≤ T_α μ(x)` when `ρ ≤ |x − a|`, `α ≤ n`. -/
theorem measure_ball_mul_le_rieszPotential {α : ℝ} (hα : α ≤ finrank ℝ E) (μ : Measure E)
    (a : E) {ρ : ℝ} {x : E} (hx : ρ ≤ dist a x) :
    μ (ball a ρ) * (2 * edist a x) ^ (α - finrank ℝ E) ≤ rieszPotential α μ x := by
  calc μ (ball a ρ) * (2 * edist a x) ^ (α - finrank ℝ E)
      = ∫⁻ _ in ball a ρ, (2 * edist a x) ^ (α - finrank ℝ E) ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in ball a ρ, edist x y ^ (α - finrank ℝ E) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        refine ennreal_rpow_le_rpow_of_nonpos ?_ (by linarith)
        have h1 : edist a y ≤ edist a x := by
          rw [edist_dist, edist_dist]
          exact ENNReal.ofReal_le_ofReal ((dist_comm y a ▸ (mem_ball.1 hy)).le.trans hx)
        calc edist x y ≤ edist x a + edist a y := edist_triangle _ _ _
          _ ≤ edist a x + edist a x := by rw [edist_comm x a]; gcongr
          _ = 2 * edist a x := (two_mul _).symm
    _ ≤ rieszPotential α μ x := setLIntegral_le_lintegral _ _

/-- `∫_{|x − y| ≥ ρ} |x − y|^{−s} dy = ∞` for `s ≤ n`, `ρ > 0`. -/
theorem lintegral_compl_ball_edist_rpow_eq_top [Nontrivial E] (x : E) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : s ≤ finrank ℝ E) : ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) = ∞ := by
  have hn1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 Module.finrank_pos.ne'
  have hf : Measurable fun t : ℝ ↦ ENNReal.ofReal t ^ (-s) :=
    ENNReal.measurable_ofReal.pow_const _
  have h1 : ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) =
      ∫⁻ y in (ball x ρ)ᶜ, (fun t : ℝ ↦ ENNReal.ofReal t ^ (-s)) ‖x - y‖ := by
    refine lintegral_congr fun y ↦ ?_
    simp only [edist_dist, dist_eq_norm]
  rw [h1, lintegral_compl_ball_comp_norm_sub x hρ.le hf]
  set a : ℝ := (finrank ℝ E : ℝ) - 1 - s with ha
  have h2 : ∫⁻ t in Ici ρ, ENNReal.ofReal (t ^ (finrank ℝ E - 1)) * ENNReal.ofReal t ^ (-s) =
      ∫⁻ t in Ici ρ, ENNReal.ofReal (t ^ a) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    have htpos : 0 < t := hρ.trans_le ht
    rw [ENNReal.ofReal_rpow_of_pos htpos, ← ENNReal.ofReal_mul (pow_nonneg htpos.le _),
      ← Real.rpow_natCast, Nat.cast_sub hn1, ← Real.rpow_add htpos]
    congr 2
    rw [ha]; push_cast; ring
  rw [h2]
  have h3 : ∫⁻ t in Ioi ρ, ENNReal.ofReal (t ^ a) = ∞ := by
    by_contra hlt
    have hlt := lt_top_iff_ne_top.2 hlt
    have h0 : 0 ≤ᵐ[volume.restrict (Ioi ρ)] fun t : ℝ ↦ t ^ a :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        Real.rpow_nonneg (hρ.trans ht).le _
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioi ρ) :=
      ⟨(measurable_id.pow_const a).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 hlt⟩
    have := (integrableOn_Ioi_rpow_iff hρ).1 hint
    rw [ha] at this
    linarith
  have h4 : ∞ ≤ ∫⁻ t in Ici ρ, ENNReal.ofReal (t ^ a) :=
    h3 ▸ lintegral_mono_set Ioi_subset_Ici_self
  rw [top_le_iff.1 h4, ENNReal.mul_top (ENNReal.ofReal_pos.2 sphereArea_pos).ne']

/-- p. 573: "unless `μ` is identically zero, `|u(x)|` dominates `|x|^{2−n}` for large `|x|`". -/
theorem subharmonic_Lp_dominates (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) (hμ0 : μ ≠ 0) :
    ∃ C ρ : ℝ, 0 < C ∧ ∀ᵐ x, ρ ≤ ‖x‖ → C * ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) ≤ |u x| := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hc := newtonConst_pos hn
  obtain ⟨ρ, hρ, hm⟩ := exists_measure_ball_pos hμ0
  have hmfin : μ (ball (0 : E) ρ) < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (hμ _ (isCompact_closedBall 0 ρ))
  have hT := lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h
  have hmpos : 0 < (μ (ball (0 : E) ρ)).toReal := ENNReal.toReal_pos hm.ne' hmfin.ne
  refine ⟨newtonConst E * (μ (ball (0 : E) ρ)).toReal * 2 ^ (2 - (finrank ℝ E : ℝ)), ρ,
    by positivity, ?_⟩
  filter_upwards [ae_ofReal_neg_eq_rieszPotential hn hp hμ hu h,
    ae_rieszPotential_lt_top (by linarith) hT] with x hx hfin hxρ
  have hxpos : 0 < ‖x‖ := hρ.trans_le hxρ
  have h3 : |u x| = newtonConst E * (rieszPotential 2 μ x).toReal := by
    have := congrArg ENNReal.toReal hx.2
    rw [ENNReal.toReal_ofReal (neg_nonneg.2 hx.1),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this
    rw [abs_of_nonpos hx.1]; linarith
  have h4 := ENNReal.toReal_mono hfin.ne
    (measure_ball_mul_le_rieszPotential (α := 2) (by
      have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
      linarith) μ 0 (ρ := ρ) (x := x) (by rw [dist_zero_left]; exact hxρ))
  have h5 : (μ (ball (0 : E) ρ) * (2 * edist 0 x) ^ (2 - (finrank ℝ E : ℝ))).toReal =
      (μ (ball (0 : E) ρ)).toReal * (2 ^ (2 - (finrank ℝ E : ℝ)) *
        ‖x‖ ^ (2 - (finrank ℝ E : ℝ))) := by
    rw [edist_dist, dist_zero_left, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.rpow_nonneg (by positivity) _), Real.mul_rpow (by norm_num) hxpos.le]
  rw [h5] at h4
  rw [h3]
  calc newtonConst E * (μ (ball (0 : E) ρ)).toReal * 2 ^ (2 - (finrank ℝ E : ℝ)) *
        ‖x‖ ^ (2 - (finrank ℝ E : ℝ))
      = newtonConst E * ((μ (ball (0 : E) ρ)).toReal * (2 ^ (2 - (finrank ℝ E : ℝ)) *
        ‖x‖ ^ (2 - (finrank ℝ E : ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc.le

/-- If `T₂μ ∈ L^p(E)`, `n ≥ 3`, `p > 0` and `μ ≠ 0`, then `p > n/(n − 2)`. -/
theorem div_lt_of_lintegral_rieszPotential_rpow_lt_top (hn : 3 ≤ finrank ℝ E) {p : ℝ}
    (hp : 0 < p) {μ : Measure E} (hμ0 : μ ≠ 0) (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h3 : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  obtain ⟨ρ, hρ, hm⟩ := exists_measure_ball_pos hμ0
  rw [div_lt_iff₀ (by linarith)]
  by_contra hcon
  push Not at hcon
  set s : ℝ := ((finrank ℝ E : ℝ) - 2) * p with hs
  have hsn : s ≤ finrank ℝ E := by rw [hs]; linarith
  set m := μ (ball (0 : E) ρ)
  have h3' : ∀ x ∈ (ball (0 : E) ρ)ᶜ,
      (m ^ p * 2 ^ (-s)) * edist 0 x ^ (-s) ≤ rieszPotential 2 μ x ^ p := by
    intro x hx
    have hx' : ρ ≤ dist 0 x := by
      rw [mem_compl_iff, mem_ball, not_lt] at hx
      rwa [dist_comm]
    have heq : (m ^ p * 2 ^ (-s)) * edist 0 x ^ (-s) =
        (m * (2 * edist 0 x) ^ (2 - (finrank ℝ E : ℝ))) ^ p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofNat_ne_top (edist_ne_top _ _), mul_assoc]
      have : (2 - (finrank ℝ E : ℝ)) * p = -s := by rw [hs]; ring
      rw [this]
    rw [heq]
    exact ENNReal.rpow_le_rpow (measure_ball_mul_le_rieszPotential (by linarith) μ 0 hx') hp.le
  have hK : m ^ p * 2 ^ (-s) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h0
      rcases ENNReal.rpow_eq_zero_iff.1 h0 with h | h
      · exact hm.ne' h.1
      · exact absurd h.2 (by linarith)
    · intro h0
      rcases ENNReal.rpow_eq_zero_iff.1 h0 with h | h <;> simp at h
  have hinf := lintegral_compl_ball_edist_rpow_eq_top (0 : E) hρ hsn
  have : ∞ ≤ ∫⁻ x, rieszPotential 2 μ x ^ p := by
    calc (∞ : ℝ≥0∞) = (m ^ p * 2 ^ (-s)) * ∫⁻ x in (ball (0 : E) ρ)ᶜ, edist 0 x ^ (-s) := by
          rw [hinf, ENNReal.mul_top hK]
      _ = ∫⁻ x in (ball (0 : E) ρ)ᶜ, (m ^ p * 2 ^ (-s)) * edist 0 x ^ (-s) :=
          (lintegral_const_mul _ (measurable_edist_right.pow_const _)).symm
      _ ≤ ∫⁻ x in (ball (0 : E) ρ)ᶜ, rieszPotential 2 μ x ^ p :=
          setLIntegral_mono' measurableSet_ball.compl h3'
      _ ≤ ∫⁻ x, rieszPotential 2 μ x ^ p := setLIntegral_le_lintegral _ _
  exact hT.ne (top_le_iff.1 this)

/-- **§2, claim 4b** (p. 573): if `n ≥ 3` and there is a subharmonic `u ∈ L^p(E)` with
`Δu = μ ≠ 0`, then `p > n/(n − 2)`. -/
theorem subharmonic_Lp_exponent (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) (hμ0 : μ ≠ 0) :
    (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p :=
  div_lt_of_lintegral_rieszPotential_rpow_lt_top hn (by linarith) hμ0
    (lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h)

/-- **§2, claim 4** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, a subharmonic `u ∈ L^p(E)` with
`Δu = μ` (`μ` finite on compact sets) is the Newtonian potential of `μ`:
`u ≤ 0` and `−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`, `c_n = 1/((n − 2)σ_n)`,
`σ_n = n · vol(B(0,1))`; the Riesz potential `T₂μ` is in `L^p(E)`; and `p > n/(n − 2)` unless
`μ = 0`. -/
theorem subharmonic_Lp_newtonian (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    (∀ᵐ x, u x ≤ 0 ∧ ENNReal.ofReal (-u x) =
        ENNReal.ofReal
            ((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹) *
          rieszPotential 2 μ x) ∧
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ ∧
      (μ ≠ 0 → (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p) :=
  ⟨ae_ofReal_neg_eq_rieszPotential hn hp hμ hu h,
    lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h,
    fun hμ0 ↦ subharmonic_Lp_exponent hn hp hμ hu h hμ0⟩

/-! ## The converse: Newtonian potentials in `L^p` solve `Δu = μ` -/

omit [FiniteDimensional ℝ E] in
/-- `T_α μ(x₀) < ∞` at one point forces `μ` to be finite on compact sets (`α ≤ n`). -/
theorem measure_lt_top_of_rieszPotential_lt_top {α : ℝ} (hα : α ≤ finrank ℝ E) {μ : Measure E}
    {x₀ : E} (hx₀ : rieszPotential α μ x₀ < ∞) {K : Set E} (hK : IsCompact K) : μ K < ∞ := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x₀
  set ρ := max r 1
  have hρ : 0 < ρ := lt_max_of_lt_right one_pos
  have hKρ : K ⊆ closedBall x₀ ρ := hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hb : 0 < (ENNReal.ofReal ρ) ^ (α - finrank ℝ E) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top
  have h1 : (ENNReal.ofReal ρ) ^ (α - finrank ℝ E) * μ K < ∞ := by
    calc (ENNReal.ofReal ρ) ^ (α - finrank ℝ E) * μ K
        = ∫⁻ _ in K, (ENNReal.ofReal ρ) ^ (α - finrank ℝ E) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in K, edist x₀ y ^ (α - finrank ℝ E) ∂μ := by
          refine setLIntegral_mono' hK.measurableSet fun y hy ↦ ?_
          refine ennreal_rpow_le_rpow_of_nonpos ?_ (by linarith)
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (by
            have := mem_closedBall.1 (hKρ hy)
            rwa [dist_comm] at this)
      _ ≤ rieszPotential α μ x₀ := setLIntegral_le_lintegral _ _
      _ < ∞ := hx₀
  exact ENNReal.lt_top_of_mul_ne_top_right h1.ne hb.ne'

/-- `T_α μ ∈ L^p`, `p ≥ 1`, is integrable on compact sets. -/
theorem setLIntegral_rieszPotential_lt_top {α p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hT : ∫⁻ x, rieszPotential α μ x ^ p < ∞) {K : Set E} (hK : IsCompact K) :
    ∫⁻ x in K, rieszPotential α μ x < ∞ := by
  have hle : ∀ x, rieszPotential α μ x ≤ 1 + rieszPotential α μ x ^ p := fun x ↦ by
    rcases le_total (rieszPotential α μ x) 1 with h1 | h1
    · exact h1.trans le_self_add
    · exact (ENNReal.le_rpow_self_of_one_le h1 hp).trans le_add_self
  calc ∫⁻ x in K, rieszPotential α μ x ≤ ∫⁻ x in K, (1 + rieszPotential α μ x ^ p) :=
        lintegral_mono hle
    _ = volume K + ∫⁻ x in K, rieszPotential α μ x ^ p := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hK.measure_lt_top,
        (setLIntegral_le_lintegral _ _).trans_lt hT⟩

/-- `c · T₂μ ∈ L^p` when `T₂μ ∈ L^p` (`toReal` is harmless: `T₂μ < ∞` a.e.). -/
theorem memLp_newtonPotential {p : ℝ} (hp : 0 < p) {μ : Measure E} (c : ℝ)
    (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) volume :=
    (((measurable_rieszPotential 2 μ).ennreal_toReal.const_mul c).neg).aestronglyMeasurable
  have hb : ∀ x, ‖-(c * (rieszPotential 2 μ x).toReal)‖ₑ ≤ ‖c‖ₑ * rieszPotential 2 μ x := by
    intro x
    rw [eNorm_neg, eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    gcongr
    exact ENNReal.ofReal_toReal_le
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne',
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp)
    ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp.le]
  calc ∫⁻ x, ‖-(c * (rieszPotential 2 μ x).toReal)‖ₑ ^ p
      ≤ ∫⁻ x, (‖c‖ₑ * rieszPotential 2 μ x) ^ p :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hb x) hp.le
    _ = ‖c‖ₑ ^ p * ∫⁻ x, rieszPotential 2 μ x ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact lintegral_const_mul _ ((measurable_rieszPotential 2 μ).pow_const p)
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top) hT

/-- Fubini's hypothesis for `∫∫ Γ(x − y) ΔΦ(x) dx dμ(y)`, when `T₂μ` is integrable on compact
sets (e.g. `T₂μ ∈ L^p`, `p ≥ 1`, by `setLIntegral_rieszPotential_lt_top`, or `T₂μ` bounded). -/
theorem integrable_fundSol_mul_laplacian (hn : 3 ≤ finrank ℝ E) {μ : Measure E} [SFinite μ]
    (hT : ∀ K : Set E, IsCompact K → ∫⁻ x in K, rieszPotential 2 μ x < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction univ Φ) :
    Integrable (Function.uncurry fun x y ↦ fundSol (x - y) * Δ Φ x) (volume.prod μ) := by
  have hΔ : Continuous (Δ Φ) := (hΦ.laplacian.contDiff (k := 0)).continuous
  have hF : Measurable (Function.uncurry fun x y ↦ fundSol (x - y) * Δ Φ x) := by
    have : Function.uncurry (fun x y ↦ fundSol (x - y) * Δ Φ x) = fun z : E × E ↦
        -(newtonConst E * (edist z.1 z.2 ^ (2 - (finrank ℝ E : ℝ))).toReal) * Δ Φ z.1 := by
      funext z
      simp only [Function.uncurry]
      rw [fundSol_sub_eq_neg_toReal (by omega)]
    rw [this]
    exact ((((measurable_fst.edist measurable_snd).pow_const _).ennreal_toReal.const_mul
      _).neg).mul (hΔ.measurable.comp measurable_fst)
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  obtain ⟨M, hM⟩ := hΔ.bounded_above_of_compact_support hΦ.laplacian.hasCompactSupport
  set K := tsupport Φ
  have hKc : IsCompact K := hΦ.hasCompactSupport
  have hbd : ∀ x, ‖Δ Φ x‖ₑ ≤ K.indicator (fun _ ↦ ENNReal.ofReal M) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM x)
    · rw [indicator_of_notMem hx, laplacian_eq_zero_of_notMem_tsupport hx]
      simp
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hF.eNorm.aemeasurable]
  have h1 : ∀ x, ∫⁻ y, ‖Function.uncurry (fun x y ↦ fundSol (x - y) * Δ Φ x) (x, y)‖ₑ ∂μ ≤
      K.indicator (fun x ↦ ENNReal.ofReal M * ENNReal.ofReal (newtonConst E) *
        rieszPotential 2 μ x) x := by
    intro x
    have h2 : ∀ y, ‖Function.uncurry (fun x y ↦ fundSol (x - y) * Δ Φ x) (x, y)‖ₑ ≤
        (K.indicator (fun _ ↦ ENNReal.ofReal M) x * ENNReal.ofReal (newtonConst E)) *
          edist x y ^ (2 - (finrank ℝ E : ℝ)) := fun y ↦ by
      simp only [Function.uncurry]
      rw [eNorm_mul]
      calc ‖fundSol (x - y)‖ₑ * ‖Δ Φ x‖ₑ
          ≤ (ENNReal.ofReal (newtonConst E) * edist x y ^ (2 - (finrank ℝ E : ℝ))) *
            K.indicator (fun _ ↦ ENNReal.ofReal M) x := by
            gcongr
            · exact enorm_fundSol_sub_le hn x y
            · exact hbd x
        _ = _ := by ring
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]; exact ENNReal.ofReal_ne_top
      · rw [indicator_of_notMem hx]; exact ENNReal.zero_ne_top) ENNReal.ofReal_ne_top)]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  refine lt_of_le_of_lt (lintegral_mono h1) ?_
  rw [lintegral_indicator hKc.measurableSet, lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (hT K hKc)

/-- The Newtonian potential `−c_n T₂μ` solves `Δu = μ` weakly on `E` when `T₂μ` is integrable
on compact sets (e.g. `T₂μ ∈ L^p`, `p ≥ 1`, or `T₂μ` bounded), `n ≥ 3` (Fubini and `Φ = Γ * ΔΦ`;
no finiteness hypothesis on `μ` is needed). -/
theorem isWeakLaplacian_newtonPotential (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hT : ∀ K : Set E, IsCompact K → ∫⁻ x in K, rieszPotential 2 μ x < ∞) :
    IsWeakLaplacian univ (fun x ↦ -(newtonConst E * (rieszPotential 2 μ x).toReal)) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h2n : (2 : ℝ) ≤ finrank ℝ E := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  have hfin : ∀ᵐ x, rieszPotential 2 μ x < ∞ := by
    have h1 : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (closedBall (0 : E) k),
        rieszPotential 2 μ x < ∞ := fun k ↦
      ae_lt_top (measurable_rieszPotential 2 μ) (hT _ (isCompact_closedBall 0 k)).ne
    have := ae_restrict_iUnion_iff _ _ |>.2 h1
    rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at this
  obtain ⟨x₀, hx₀⟩ := hfin.exists
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun K hK ↦ measure_lt_top_of_rieszPotential_lt_top h2n hx₀ hK⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ -(newtonConst E * (rieszPotential 2 μ x).toReal))
      volume :=
    (((measurable_rieszPotential 2 μ).ennreal_toReal.const_mul _).neg).aestronglyMeasurable
  have hloc : LocallyIntegrable
      (fun x ↦ -(newtonConst E * (rieszPotential 2 μ x).toReal)) volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ⟨hmeas.restrict, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ x in K, ‖-(newtonConst E * (rieszPotential 2 μ x).toReal)‖ₑ
        ≤ ∫⁻ x in K, ‖newtonConst E‖ₑ * rieszPotential 2 μ x := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_neg, eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ‖newtonConst E‖ₑ * ∫⁻ x in K, rieszPotential 2 μ x :=
          lintegral_const_mul' _ _ eNorm_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (hT K hK)
  refine ⟨locallyIntegrableOn_univ.2 hloc, fun Φ hΦ ↦ ?_⟩
  have hint := integrable_fundSol_mul_laplacian hn hT hΦ
  calc ∫ x, -(newtonConst E * (rieszPotential 2 μ x).toReal) * Δ Φ x
      = ∫ x, (∫ y, fundSol (x - y) ∂μ) * Δ Φ x := by
        refine integral_congr_ae ?_
        filter_upwards [hfin] with x hx
        rw [integral_fundSol_eq_neg_rieszPotential hn hx]
    _ = ∫ x, ∫ y, fundSol (x - y) * Δ Φ x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ x, fundSol (x - y) * Δ Φ x ∂volume ∂μ := integral_integral_swap hint
    _ = ∫ y, Φ y ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp_rw [fundSol_sub_comm _ y]
        exact integral_fundSol_mul_laplacian (hΦ.contDiff (k := 2)) hΦ.hasCompactSupport y

/-- **§2, converse of claim 4** (p. 573, "exactly those Newtonian potentials belonging to
`L^p`"): for `n ≥ 3`, `1 ≤ p < ∞`, if `T₂μ ∈ L^p(E)` then `u = −c_n T₂μ` is in `L^p(E)` and
solves `Δu = μ` weakly on `E`. -/
theorem subharmonic_Lp_of_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ *
        (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume ∧
      IsWeakLaplacian univ (fun x ↦ -((((finrank ℝ E : ℝ) - 2) *
        (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ * (rieszPotential 2 μ x).toReal)) μ :=
  ⟨memLp_newtonPotential (by linarith) _ hT,
    isWeakLaplacian_newtonPotential hn fun _ hK ↦ setLIntegral_rieszPotential_lt_top hp hT hK⟩

/-! ## Claim 5: existence of subharmonic `L^p` solutions -/

/-- **§2, claim 5** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, there is a subharmonic `u ∈ L^p(E)`
with `Δu = μ` iff the Riesz potential of order `2` of `μ` is in `L^p(E)`. -/
theorem exists_subharmonic_Lp_iff (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ :=
  ⟨fun ⟨_, hu, h⟩ ↦ lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h,
    fun hT ↦ ⟨_, subharmonic_Lp_of_rieszPotential hn hp hT⟩⟩

/-- **§2, claim 5 for `n = 2`** (p. 573, "the question only makes sense for `n > 2`"): a
subharmonic `u ∈ L^p(E)` with `Δu = μ` exists iff `μ = 0`. -/
theorem exists_subharmonic_Lp_iff_of_eq_two (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by
  refine ⟨fun ⟨_, hu, h⟩ ↦ (subharmonic_Lp_plane hn hp hμ hu h).2, ?_⟩
  rintro rfl
  exact ⟨0, MemLp.zero, isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩⟩

/-! ## `p = ∞`: claim 5 for bounded solutions -/

/-- A uniform bound on the mollifications of an a.e. bounded function. -/
theorem abs_mollify_le_of_ae_bound {u : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x, |u x| ≤ M) {R : ℝ} (hR : 0 < R) (x : E) :
    |mollify R u x| ≤ (mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1) * M := by
  have hm := mollifierMass_pos (E := E)
  have hV : volume (ball (0 : E) 1) = ENNReal.ofReal (volume.real (ball (0 : E) 1)) :=
    (ofReal_measureReal measure_ball_lt_top.ne).symm
  have h1 : ∫⁻ y in ball x R, ‖u y‖ₑ ≤ ENNReal.ofReal M * volume (ball x R) := by
    calc ∫⁻ y in ball x R, ‖u y‖ₑ ≤ ∫⁻ _ in ball x R, ENNReal.ofReal M := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hM] with y hy
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hy
      _ = _ := by rw [setLIntegral_const]
  have h2 := (enorm_mollify_le hR u x).trans (mul_le_mul' le_rfl h1)
  rw [Measure.addHaar_ball_of_pos _ _ hR, hV, ← mul_assoc, ← mul_assoc] at h2
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- **`L^∞` form of the limit identity** (any `n ≥ 1`): if `u ∈ L^∞(E)` and `Δu = μ` weakly on `E`
(`μ` finite on compact sets), there is `C` with `∫ sup_k ψ_{0,k+1}(x − y) dμ(y) ≤ C` for a.e. `x`
(M02's identity, `|u * η_R(x)| ≤ c_E |B₁| ‖u‖_∞` uniformly in `R`, monotone convergence). -/
theorem exists_ae_lintegral_iSup_meanValueKernel_le [Nontrivial E] {u : E → ℝ} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) (hu : MemLp u ∞ volume)
    (h : IsWeakLaplacian univ u μ) :
    ∃ C : ℝ, ∀ᵐ x, ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ ≤ ENNReal.ofReal C := by
  have hgpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ Nat.cast_add_one_pos k
  have gmono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) := fun k l hkl ↦ by
    simp only; gcongr
  set M : ℝ := (eLpNorm u ∞ volume).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hM : ∀ᵐ x, |u x| ≤ M := by
    have := ae_le_eLpNormEssSup (f := u) (μ := volume)
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at this
    filter_upwards [this] with x hx
    rw [Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hu.eLpNorm_ne_top).1 hx
  set M₁ := (mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1) * M
  refine ⟨M₁ + M, ?_⟩
  filter_upwards [h.ae_mollify_sub_eq_lintegral (fun K hK _ ↦ hμ K hK), hM] with x hx hMx
  have hle : ∀ k : ℕ, ∫⁻ y, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ ≤ ENNReal.ofReal (M₁ + M) :=
    fun k ↦ by
    rw [(hx ((k : ℝ) + 1) (hgpos k) (subset_univ _)).2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (le_abs_self _).trans (abs_mollify_le_of_ae_bound hM0 hM (hgpos k) x)
    have h2 := (neg_le_abs (u x)).trans hMx
    linarith
  have hmeas : ∀ k : ℕ, Measurable fun y ↦ meanValueKernel ((k : ℝ) + 1) (x - y) := fun k ↦
    (measurable_meanValueKernel _).comp (measurable_const.sub measurable_id)
  have hmono : Monotone fun (k : ℕ) y ↦ meanValueKernel ((k : ℝ) + 1) (x - y) :=
    fun k l hkl y ↦ meanValueKernel_mono (hgpos k) (gmono hkl) _
  rw [lintegral_iSup hmeas hmono]
  exact iSup_le hle

/-- `c · T₂μ ∈ L^∞` when `T₂μ` is bounded a.e. -/
theorem memLp_top_newtonPotential {μ : Measure E} (c : ℝ) {C : ℝ}
    (hC : ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C) :
    MemLp (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) ∞ volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) volume :=
    (((measurable_rieszPotential 2 μ).ennreal_toReal.const_mul c).neg).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (|c| * max C 0) ?_
  filter_upwards [hC] with x hx
  have h1 : (rieszPotential 2 μ x).toReal ≤ max C 0 :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hx.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    ENNReal.toReal_nonneg]
  gcongr

/-- **§2, claim 5 for `p = ∞`, `n ≥ 3`** (p. 571 announces `1 ≤ p ≤ ∞`; NOTEBOOK N11-1): there is
a bounded `u` with `Δu = μ` weakly on `E` iff the Riesz potential `T₂μ` is bounded a.e. -/
theorem exists_subharmonic_Linfty_iff (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔
      ∃ C : ℝ, ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hc := newtonConst_pos hn
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_ae_lintegral_iSup_meanValueKernel_le hμ hu h
    refine ⟨C / newtonConst E, ?_⟩
    filter_upwards [hC] with x hx
    rw [lintegral_iSup_meanValueKernel_of_three_le hn μ x] at hx
    rw [ENNReal.ofReal_div_of_pos hc]
    have h0 : ENNReal.ofReal (newtonConst E) ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    refine (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rwa [mul_comm]
  · refine ⟨_, memLp_top_newtonPotential _ hC, isWeakLaplacian_newtonPotential hn fun K hK ↦ ?_⟩
    calc ∫⁻ x in K, rieszPotential 2 μ x ≤ ∫⁻ _ in K, ENNReal.ofReal C :=
          lintegral_mono_ae (ae_restrict_of_ae hC)
      _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- **§2, claim 5 for `p = ∞`, `n = 2`**: there is a bounded `u` with `Δu = μ` weakly on `E` iff
`μ = 0`. -/
theorem exists_subharmonic_Linfty_iff_of_eq_two (hn : finrank ℝ E = 2) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun ⟨_, hu, h⟩ ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_ae_lintegral_iSup_meanValueKernel_le hμ hu h
    simp_rw [lintegral_iSup_meanValueKernel_of_eq_two hn μ] at hC
    obtain ⟨_, hx⟩ := hC.exists
    refine Measure.measure_univ_eq_zero.1 (by_contra fun hne ↦ ?_)
    rw [ENNReal.top_mul hne, top_le_iff] at hx
    exact ENNReal.ofReal_ne_top hx
  · rintro rfl
    exact ⟨0, MemLp.zero, isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩⟩

end BrOC
