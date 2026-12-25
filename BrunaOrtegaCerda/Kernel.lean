/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.WeakLaplacian
public import BrunaOrtegaCerda.Domain.Boundary

/-!
# The kernel `k(x, y)` of Theorems 3.3 and 3.4 (M08)

See `blueprint/M08_Kernel.md` §1–§4 (paper p. 578).

For reflection data `(R₁, z)` of `Ω` (`IsReflection`, from M05's `IsC2Domain.exists_reflection`:
for `x ∈ Ω` with `δ(x) ≤ R₁`, `|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for `y ∈ Ω`), the
kernel is
`k(x, y) = Γ(x − y) − h_x(y)` if `δ(x) ≤ R₁`, `k(x, y) = Γ(x − y)` otherwise,
where `h_x(y) = fundSolTaylor (z x) x y` is the second-order Taylor polynomial of `w ↦ Γ(w − y)` at
`w = z(x)`, evaluated at `w = x`.  Since `y ↦ h_x(y)` is harmonic off `z(x) ∉ Ω`:

* `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` for every test function `Φ` on `Ω` and `x ∈ Ω`;
* `|k(x, y)| ≤ C · kerBound Ω x y` for `x, y ∈ Ω`, where `kerBound Ω x y` is
  `δ(x)³ |x − y|^{−n−1}` for `|x − y| ≥ 3δ(x)` and `δ(x)^{1/2} |x − y|^{3/2−n}` otherwise
  (this unifies the paper's bounds `|x − y|^{2−n}` (`n ≥ 3`) and `c + log(3δ(x)/|x − y|)`
  (`n = 2`) near the diagonal);
* the integrals of `kerBound` needed for Theorem 3.3 (`∫ kerBound(x, ·) ≲ δ(x)²`) and for the
  weighted Schur tests of Theorem 3.4 and of the solution operator (`Theorem34.lean`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Directional derivatives of harmonic functions -/

section Symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry of second derivatives in directional form: `∂_a(∂_u h)(y) = ∂_u(∂_a h)(y)` for `h`
`C²` at `y`. -/
theorem fderiv_fderiv_apply_comm {h : E → ℝ} {y : E} (hh : ContDiffAt ℝ 2 h y) (u a : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ h y u) y a = fderiv ℝ (fun y ↦ fderiv ℝ h y a) y u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ v w : E, fderiv ℝ (fun y ↦ fderiv ℝ h y v) y w = fderiv ℝ (fderiv ℝ h) y w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [e, e]
  exact (hh.isSymmSndFDerivAt (by simp)).eq a u

end Symm

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A directional derivative `w ↦ Df(w) v` of a smooth function with `Δf = 0` on an open set `U`
is smooth with vanishing Laplacian on `U` (`Δ` commutes with `∂_v`, by the symmetry of second
derivatives). -/
theorem fderiv_apply_harmonic {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hΔ : ∀ w ∈ U, Δ f w = 0) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ f w v) U ∧
      ∀ w ∈ U, Δ (fun w ↦ fderiv ℝ f w v) w = 0 := by
  have h1 : ∀ {f : E → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f U → ∀ v : E,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ f w v) U := by
    intro f hf v
    exact (hf.fderiv_of_isOpen hU (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply
      contDiffOn_const
  have h2 : ∀ {f : E → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f U → ∀ w ∈ U, ContDiffAt ℝ 2 f w := by
    intro f hf w hw
    exact (hf.contDiffAt (hU.mem_nhds hw)).of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨h1 hf v, fun w hw => ?_⟩
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv_fderiv b (h2 (h1 hf v) w hw)]
  have key : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w v) y (b i)) w (b i) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w (b i)) y (b i)) w v := by
    intro i
    have e1 : (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w v) y (b i)) =ᶠ[nhds w]
        fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w (b i)) y v := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact fderiv_fderiv_apply_comm (h2 hf y hy) v (b i)
    rw [e1.fderiv_eq]
    exact (fderiv_fderiv_apply_comm (h2 (h1 hf (b i)) w hw) (b i) v).symm
  simp_rw [key]
  have hdiff : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w (b i)) y (b i)) w := fun i _ =>
    ((h1 (h1 hf (b i)) (b i)).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hsum := fderiv_fun_sum (u := Finset.univ) hdiff
  have hL : (fun y ↦ ∑ i, fderiv ℝ (fun w ↦ fderiv ℝ f w (b i)) y (b i)) =ᶠ[nhds w] 0 := by
    filter_upwards [hU.mem_nhds hw] with y hy
    rw [← laplacian_eq_sum_fderiv_fderiv b (h2 hf y hy)]
    exact hΔ y hy
  have h0 := hL.fderiv_eq (𝕜 := ℝ)
  rw [show (0 : E → ℝ) = fun _ ↦ 0 from rfl, fderiv_fun_const] at h0
  rw [← sum_apply, ← hsum, h0]
  rfl

end Harmonic

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## Reflection data -/

/-- **Reflection data** for `Ω` (M05, `IsC2Domain.exists_reflection`): a radius `R₁ > 0` and a
measurable map `z` such that for `x ∈ Ω` with `δ(x) ≤ R₁`, `|x − z(x)| = 2δ(x)` and
`|z(x) − y| ≥ δ(x)` for every `y ∈ Ω` (`z(x) = 2p(x) − x` is the reflected point of p. 578). -/
structure IsReflection (Ω : Set E) (R₁ : ℝ) (z : E → E) : Prop where
  pos : 0 < R₁
  measurable : Measurable z
  dist_eq : ∀ x ∈ Ω, bdist Ω x ≤ R₁ → dist x (z x) = 2 * bdist Ω x
  le_dist : ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y

/-- The reflected point lies outside `Ω` (for `Ω` open, `Ω ≠ univ`, so that `δ > 0` on `Ω`). -/
theorem IsReflection.notMem (hz : IsReflection Ω R₁ z) (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {x : E} (hx : x ∈ Ω) (hxR : bdist Ω x ≤ R₁) : z x ∉ Ω := fun hzx => by
  have := hz.le_dist x hx hxR (z x) hzx
  rw [dist_self] at this
  exact (bdist_pos hΩo hne hx).not_ge this

end Reflection

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-- A bounded `C²` domain has reflection data. -/
theorem IsC2Domain.exists_isReflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ R₁ z, IsReflection Ω R₁ z := by
  obtain ⟨R₁, hR₁, z, hzm, hz⟩ := hΩ.exists_reflection
  exact ⟨R₁, z, hR₁, hzm, fun x hx h ↦ (hz x hx h).1, fun x hx h ↦ (hz x hx h).2⟩

/-! ## The Taylor polynomial `h_x` and the kernel -/

/-- The second-order Taylor polynomial of `w ↦ Γ(w − y)` at `w = c`, evaluated at `w = x`
(p. 578): `Γ(c − y) + DΓ(c − y)(x − c) + ½ D²Γ(c − y)(x − c, x − c)`. -/
def fundSolTaylor (c x y : E) : ℝ :=
  fundSol (c - y) + fderiv ℝ fundSol (c - y) (x - c) +
    2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)

/-- Smoothness and harmonicity of the Taylor polynomial off `c` (auxiliary). -/
theorem fundSolTaylor_aux (c x : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ fundSolTaylor c x y) {c}ᶜ ∧
      ∀ w ∈ ({c}ᶜ : Set E), Δ (fun y ↦ fundSolTaylor c x y) w = 0 := by
  set v := x - c
  have hU0 : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hg0 : ContDiffOn ℝ (⊤ : ℕ∞) (fundSol (E := E)) {0}ᶜ := contDiffOn_fundSol
  have hΔ0 : ∀ w ∈ ({0}ᶜ : Set E), Δ (fundSol (E := E)) w = 0 := fun w hw => laplacian_fundSol hw
  obtain ⟨hg1, hΔ1⟩ := fderiv_apply_harmonic hU0 hg0 hΔ0 v
  obtain ⟨hg1', hΔ1'⟩ := fderiv_apply_harmonic hU0 hg1 hΔ1 v
  have hg2 : ∀ w ∈ ({0}ᶜ : Set E),
      iteratedFDeriv ℝ 2 (fundSol (E := E)) w (fun _ ↦ v) =
        fderiv ℝ (fun w ↦ fderiv ℝ (fundSol (E := E)) w v) w v := by
    intro w hw
    have h := iteratedFDeriv_two_apply_same
      ((hg0.contDiffAt (hU0.mem_nhds hw)).of_le (WithTop.coe_le_coe.2 le_top)) v
    have e : (fun _ : Fin 2 ↦ v) = ![v, v] := by funext i; fin_cases i <;> rfl
    rw [e]; exact h
  have hg2c : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ iteratedFDeriv ℝ 2 (fundSol (E := E)) w
      (fun _ ↦ v)) {0}ᶜ := hg1'.congr hg2
  have hΔ2 : ∀ w ∈ ({0}ᶜ : Set E), Δ (fun w ↦ iteratedFDeriv ℝ 2 (fundSol (E := E)) w
      (fun _ ↦ v)) w = 0 := by
    intro w hw
    have : (fun w ↦ iteratedFDeriv ℝ 2 (fundSol (E := E)) w (fun _ ↦ v)) =ᶠ[nhds w]
        fun w ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fundSol (E := E)) w v) w v := by
      filter_upwards [hU0.mem_nhds hw] with y hy using hg2 y hy
    rw [(laplacian_congr_nhds this).eq_of_nhds]
    exact hΔ1' w hw
  -- composition with `y ↦ c - y`
  have hsub : ∀ {g : E → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g {0}ᶜ →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ g (c - y)) {c}ᶜ := by
    intro g hg
    refine hg.comp (contDiff_const.sub contDiff_id).contDiffOn ?_
    intro y hy
    simpa [sub_eq_zero, eq_comm] using hy
  have hlap : ∀ {g : E → ℝ}, (∀ w ∈ ({0}ᶜ : Set E), Δ g w = 0) →
      ∀ y ∈ ({c}ᶜ : Set E), Δ (fun y ↦ g (c - y)) y = 0 := by
    intro g hg y hy
    rw [laplacian_comp_sub_left]
    exact hg _ (by simpa [sub_eq_zero, eq_comm] using hy)
  have hc0 := hsub hg0
  have hc1 := hsub hg1
  have hc2 := hsub hg2c
  have hU : IsOpen ({c}ᶜ : Set E) := isOpen_compl_singleton
  have hd : ∀ {g : E → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g {c}ᶜ → ∀ y ∈ ({c}ᶜ : Set E),
      ContDiffAt ℝ 2 g y := fun hg y hy =>
    (hg.contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have heq : (fun y ↦ fundSolTaylor c x y) = fun y ↦ fundSol (c - y) +
      fderiv ℝ fundSol (c - y) v + 2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ v) := rfl
  rw [heq]
  refine ⟨(hc0.add hc1).add (contDiffOn_const.mul hc2), fun y hy => ?_⟩
  have a0 := hd hc0 y hy
  have a1 := hd hc1 y hy
  have a2 := hd hc2 y hy
  have l0 := hlap hΔ0 y hy
  have l1 := hlap hΔ1 y hy
  have l2 := hlap hΔ2 y hy
  have a22 : ContDiffAt ℝ 2 ((2⁻¹ : ℝ) • (fun y ↦ iteratedFDeriv ℝ 2 fundSol (c - y)
      (fun _ ↦ v))) y := a2.const_smul (2⁻¹ : ℝ)
  have a01 : ContDiffAt ℝ 2 ((fun y ↦ fundSol (c - y)) +
      (fun y ↦ fderiv ℝ fundSol (c - y) v)) y := a0.add a1
  have h3 : (fun y ↦ fundSol (c - y) + fderiv ℝ fundSol (c - y) v +
      2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ v)) =
      ((fun y ↦ fundSol (c - y)) + (fun y ↦ fderiv ℝ fundSol (c - y) v)) +
        (2⁻¹ : ℝ) • (fun y ↦ iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ v)) := rfl
  rw [h3, a01.laplacian_add a22, a0.laplacian_add a1,
    laplacian_smul _ a2]
  simp [l0, l1, l2]

theorem contDiffOn_fundSolTaylor (c x : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ fundSolTaylor c x y) {c}ᶜ :=
  (fundSolTaylor_aux c x).1

/-- `y ↦ h(c, x, y)` is harmonic off `c` ("one can subtract to `G(x, y)` any harmonic function",
p. 578). -/
theorem harmonicOnNhd_fundSolTaylor (c x : E) :
    HarmonicOnNhd (fun y ↦ fundSolTaylor c x y) {c}ᶜ := by
  intro y hy
  have hU : IsOpen ({c}ᶜ : Set E) := isOpen_compl_singleton
  refine ⟨((contDiffOn_fundSolTaylor c x).contDiffAt (hU.mem_nhds hy)).of_le
    (WithTop.coe_le_coe.2 le_top), ?_⟩
  filter_upwards [hU.mem_nhds hy] with w hw
  exact (fundSolTaylor_aux c x).2 w hw

/-- The Taylor polynomial annihilates `ΔΦ` when the base point `c` is outside `Ω`. -/
theorem integral_fundSolTaylor_mul_laplacian {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {c : E}
    (hc : c ∉ Ω) (x : E) : ∫ y, fundSolTaylor c x y * Δ Φ y = 0 := by
  have hsub : Ω ⊆ {c}ᶜ := fun w hw hwc => hc (by rw [← Set.mem_singleton_iff.1 hwc]; exact hw)
  have hΦ' : IsTestFunction {c}ᶜ Φ := hΦ.mono hsub
  have := (isWeakLaplacian_zero_of_harmonicOnNhd isOpen_compl_singleton
    (harmonicOnNhd_fundSolTaylor c x)).integral_mul_laplacian hΦ'
  simpa using this

/-- **The kernel of Theorems 3.3 and 3.4** (p. 578):
`k(x, y) = Γ(x − y) − h_x(y)` for `δ(x) ≤ R₁`, `k(x, y) = Γ(x − y)` otherwise. -/
def reflKernel (Ω : Set E) (R₁ : ℝ) (z : E → E) (x y : E) : ℝ :=
  fundSol (x - y) - if bdist Ω x ≤ R₁ then fundSolTaylor (z x) x y else 0

/-- `Γ` is Borel measurable (continuous off `0`). -/
theorem measurable_fundSol : Measurable (fundSol (E := E)) :=
  measurable_of_continuousOn_compl_singleton 0 contDiffOn_fundSol.continuousOn

theorem measurable_reflKernel (hz : Measurable z) :
    Measurable (Function.uncurry (reflKernel Ω R₁ z)) := by
  have hw : Measurable fun p : E × E ↦ z p.1 - p.2 := (hz.comp measurable_fst).sub measurable_snd
  have hv : Measurable fun p : E × E ↦ p.1 - z p.1 := measurable_fst.sub (hz.comp measurable_fst)
  have h1 : Measurable fun p : E × E ↦ fderiv ℝ fundSol (z p.1 - p.2) (p.1 - z p.1) :=
    ContinuousLinearMap.measurable_apply₂.comp
      (((measurable_fderiv ℝ (fundSol (E := E))).comp hw).prodMk hv)
  have h2 : Measurable fun p : E × E ↦
      iteratedFDeriv ℝ 2 fundSol (z p.1 - p.2) (fun _ ↦ p.1 - z p.1) := by
    have e : ∀ p : E × E, iteratedFDeriv ℝ 2 fundSol (z p.1 - p.2) (fun _ ↦ p.1 - z p.1) =
        fderiv ℝ (fderiv ℝ fundSol) (z p.1 - p.2) (p.1 - z p.1) (p.1 - z p.1) := fun p => by
      rw [iteratedFDeriv_two_apply]
    simp_rw [e]
    have h3 : Measurable fun p : E × E ↦
        fderiv ℝ (fderiv ℝ fundSol) (z p.1 - p.2) (p.1 - z p.1) :=
      ContinuousLinearMap.measurable_apply₂.comp
        (((measurable_fderiv ℝ (fderiv ℝ (fundSol (E := E)))).comp hw).prodMk hv)
    exact ContinuousLinearMap.measurable_apply₂.comp (h3.prodMk hv)
  have hT : Measurable fun p : E × E ↦ fundSolTaylor (z p.1) p.1 p.2 :=
    ((measurable_fundSol.comp hw).add h1).add (h2.const_mul _)
  unfold reflKernel Function.uncurry
  exact (measurable_fundSol.comp (measurable_fst.sub measurable_snd)).sub
    (Measurable.ite (measurableSet_le ((measurable_bdist Ω).comp measurable_fst)
      measurable_const) hT measurable_const)

/-- **Representation formula** with the corrected kernel: `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` for
`x ∈ Ω` (p. 578). -/
theorem IsReflection.integral_reflKernel_mul_laplacian [Nontrivial E] (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {x : E} (hx : x ∈ Ω) :
    ∫ y, reflKernel Ω R₁ z x y * Δ Φ y = Φ x := by
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.contDiff
  have hrep := integral_fundSol_mul_laplacian hΦ2 hΦ.hasCompactSupport x
  by_cases hR : bdist Ω x ≤ R₁
  swap
  · simpa [reflKernel, hR] using hrep
  have hc : z x ∉ Ω := hz.notMem hΩ.isOpen hΩ.ne_univ hx hR
  have hΔc : Continuous (Δ Φ) := contDiff_laplacian (k := 0) (by simpa using hΦ2) |>.continuous
  have hΔs : HasCompactSupport (Δ Φ) := hasCompactSupport_laplacian hΦ.hasCompactSupport
  have i1 : Integrable fun y ↦ fundSol (x - y) * Δ Φ y := by
    have : Integrable fun w ↦ fundSol w * Δ Φ (x - w) := by
      have hc' : Continuous fun w ↦ Δ Φ (x - w) := hΔc.comp (continuous_const.sub continuous_id)
      have hs' : HasCompactSupport fun w ↦ Δ Φ (x - w) :=
        hΔs.comp_homeomorph (Homeomorph.subLeft x)
      exact locallyIntegrable_fundSol.integrable_smul_right_of_hasCompactSupport hc' hs'
    simpa using this.comp_sub_left x
  have i2 : Integrable fun y ↦ fundSolTaylor (z x) x y * Δ Φ y := by
    refine integrable_mul_of_continuousOn (U := {z x}ᶜ) isOpen_compl_singleton
      (contDiffOn_fundSolTaylor (z x) x).continuousOn hΔc hΔs ?_
    intro w hw hwc
    exact hc ((Set.mem_singleton_iff.1 hwc) ▸ ((tsupport_laplacian_subset Φ).trans
      hΦ.tsupport_subset) hw)
  have : ∀ y, reflKernel Ω R₁ z x y * Δ Φ y =
      fundSol (x - y) * Δ Φ y - fundSolTaylor (z x) x y * Δ Φ y := fun y => by
    simp [reflKernel, hR, sub_mul]
  simp_rw [this]
  rw [integral_sub i1 i2, hrep, integral_fundSolTaylor_mul_laplacian hΦ hc x, sub_zero]

/-! ## Pointwise bounds -/

/-- The majorant of `|k(x, y)|`: `δ(x)³ |x − y|^{−n−1}` if `|x − y| ≥ 3δ(x)`,
`δ(x)^{1/2} |x − y|^{3/2−n}` otherwise. -/
def kerBound (Ω : Set E) (x y : E) : ℝ≥0∞ :=
  if 3 * bdist Ω x ≤ dist x y then
    ENNReal.ofReal (bdist Ω x) ^ (3 : ℝ) * edist x y ^ (-((finrank ℝ E : ℝ) + 1))
  else ENNReal.ofReal (bdist Ω x) ^ ((1 : ℝ) / 2) * edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)

theorem measurable_kerBound : Measurable (Function.uncurry (kerBound (E := E) Ω)) := by
  have hb : Measurable fun p : E × E ↦ ENNReal.ofReal (bdist Ω p.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_bdist Ω).comp measurable_fst)
  have he : Measurable fun p : E × E ↦ edist p.1 p.2 := measurable_edist
  unfold kerBound Function.uncurry
  exact Measurable.ite (measurableSet_le (((measurable_bdist Ω).comp measurable_fst).const_mul _)
    (continuous_dist.measurable)) ((hb.pow_const _).mul (he.pow_const _))
    ((hb.pow_const _).mul (he.pow_const _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The far branch of `kerBound` as a real expression (`x ≠ y`). -/
theorem kerBound_eq_far {x y : E} (h : 3 * bdist Ω x ≤ dist x y) (hxy : 0 < dist x y) :
    kerBound Ω x y =
      ENNReal.ofReal (bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1))) := by
  have hδ := bdist_nonneg Ω x
  simp only [kerBound, h, ↓reduceIte]
  rw [ENNReal.ofReal_mul (by positivity),
    edist_dist, ENNReal.ofReal_rpow_of_pos hxy, ← Real.rpow_natCast,
    ENNReal.ofReal_rpow_of_nonneg hδ (by norm_num)]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The near branch of `kerBound` as a real expression (`x ≠ y`). -/
theorem kerBound_eq_near {x y : E} (h : dist x y < 3 * bdist Ω x) (hxy : 0 < dist x y) :
    kerBound Ω x y =
      ENNReal.ofReal (bdist Ω x ^ ((1 : ℝ) / 2) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) := by
  have hδ := bdist_nonneg Ω x
  have h' : ¬ 3 * bdist Ω x ≤ dist x y := not_le.2 h
  simp only [kerBound, h', ↓reduceIte]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ _), edist_dist, ENNReal.ofReal_rpow_of_pos hxy,
    ENNReal.ofReal_rpow_of_nonneg hδ (by norm_num)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `kerBound Ω x x = ∞` when `δ(x) > 0` and `n ≥ 2` (`0 ^ (3/2 − n) = ∞`). -/
theorem kerBound_self (hn : 2 ≤ finrank ℝ E) {x : E} (hx : 0 < bdist Ω x) :
    kerBound Ω x x = ∞ := by
  have hn' : (3 : ℝ) / 2 - finrank ℝ E < 0 := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  have h' : ¬ 3 * bdist Ω x ≤ dist x x := by rw [dist_self]; linarith
  simp only [kerBound, h', ↓reduceIte]
  rw [edist_self, ENNReal.zero_rpow_of_neg hn', ENNReal.mul_top]
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hx) ENNReal.ofReal_ne_top).ne'
  

/-- The kernel as the Taylor remainder of `w ↦ Γ(w − y)` at `c` (auxiliary). -/
theorem fundSol_sub_fundSolTaylor_eq (c x y : E) :
    fundSol (x - y) - fundSolTaylor c x y =
      fundSol (x - y) - fundSol (c - y) - fderiv ℝ (fun w ↦ fundSol (w - y)) c (x - c) -
        2⁻¹ * iteratedFDeriv ℝ 2 (fun w ↦ fundSol (w - y)) c (fun _ ↦ x - c) := by
  rw [fderiv_comp_sub, iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fundSol (E := E)) 2 y c]
  simp only [fundSolTaylor]
  ring

/-- **Far field** (p. 578, Taylor's formula): `|k(x, y)| ≤ C δ(x)³ |x − y|^{−n−1}` for
`|x − y| ≥ 3δ(x)`, `δ(x) ≤ R₁` (any `y`).  No hypothesis on `Ω`: if `δ(x) = 0` then `z(x) = x`,
`k(x, ·) = 0` and both sides vanish. -/
theorem IsReflection.exists_abs_reflKernel_le_far (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y, 3 * bdist Ω x ≤ dist x y →
      |reflKernel Ω R₁ z x y| ≤ C * bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1)) := by
  obtain ⟨C₃, hC₃⟩ := exists_norm_iteratedFDeriv_fundSol_le (E := E) (k := 3) (by norm_num)
  set n : ℝ := (finrank ℝ E : ℝ)
  refine ⟨4 / 3 * (3 : ℝ) ^ (n + 1) * max C₃ 0, fun x hx hxR y hxy => ?_⟩
  have hδ := bdist_nonneg Ω x
  have hdist := hz.dist_eq x hx hxR
  rcases hδ.eq_or_lt with h0 | hpos
  · have hzx : z x = x := by
      have : dist x (z x) = 0 := by rw [hdist, ← h0]; ring
      exact (dist_eq_zero.1 this).symm
    have hk : reflKernel Ω R₁ z x y = 0 := by
      have e : ∀ g : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ, g (fun _ ↦ 0) = 0 :=
        fun g => g.map_zero
      simp [reflKernel, hxR, fundSolTaylor, hzx, e]
    rw [hk, ← h0]
    simp
  · have hrpos : 0 < dist x y := by linarith
    have hxc : ‖x - z x‖ = 2 * bdist Ω x := by rw [← dist_eq_norm]; exact hdist
    have hU : IsOpen ({y}ᶜ : Set E) := isOpen_compl_singleton
    have hf : ContDiffOn ℝ 3 (fun w ↦ fundSol (w - y)) {y}ᶜ := by
      refine (contDiffOn_fundSol (E := E).comp (contDiff_id.sub contDiff_const).contDiffOn
        (fun w hw => by simpa [sub_eq_zero] using hw)).of_le (WithTop.coe_le_coe.2 le_top)
    have hseg : ∀ w ∈ segment ℝ (z x) x, dist x y / 3 ≤ dist w y := by
      intro w hw
      have h1 : dist w x ≤ dist (z x) x := mem_closedBall.1 (segment_subset_closedBall_right _ _ hw)
      have h2 : dist (z x) x = 2 * bdist Ω x := by rw [dist_comm]; exact hdist
      linarith [dist_comm w x, dist_triangle x w y]
    have hsegU : segment ℝ (z x) x ⊆ {y}ᶜ := fun w hw hwy => by
      have := hseg w hw
      rw [Set.mem_singleton_iff.1 hwy, dist_self] at this
      linarith
    have hM : ∀ w ∈ segment ℝ (z x) x, ‖iteratedFDeriv ℝ 3 (fun w ↦ fundSol (w - y)) w‖ ≤
        max C₃ 0 * ((3 : ℝ) ^ (n + 1) * dist x y ^ (-(n + 1))) := by
      intro w hw
      rw [iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fundSol (E := E)) 3 y w]
      have hwy := hseg w hw
      have hwpos : 0 < dist w y := lt_of_lt_of_le (by positivity) hwy
      have hw0 : w - y ≠ 0 := sub_ne_zero.2 (dist_pos.1 hwpos)
      have h1 := hC₃ (w - y) hw0
      rw [← dist_eq_norm] at h1
      have hz2 : 2 - n - ((3 : ℕ) : ℝ) = -(n + 1) := by push_cast; ring
      rw [hz2] at h1
      have h2 : dist w y ^ (-(n + 1)) ≤ (dist x y / 3) ^ (-(n + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hwy (by
          have : (0 : ℝ) ≤ n := by positivity
          linarith)
      have h3 : (dist x y / 3) ^ (-(n + 1)) = (3 : ℝ) ^ (n + 1) * dist x y ^ (-(n + 1)) := by
        rw [Real.div_rpow hrpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp
      have h5 : 0 ≤ dist w y ^ (-(n + 1)) := by positivity
      calc _ ≤ C₃ * dist w y ^ (-(n + 1)) := h1
        _ ≤ max C₃ 0 * dist w y ^ (-(n + 1)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h5
        _ ≤ max C₃ 0 * ((3 : ℝ) ^ (n + 1) * dist x y ^ (-(n + 1))) :=
            mul_le_mul_of_nonneg_left (h2.trans h3.le) (le_max_right _ _)
    have hT := abs_sub_taylor_two_le hU hf hsegU hM
    rw [← fundSol_sub_fundSolTaylor_eq] at hT
    have hk : reflKernel Ω R₁ z x y = fundSol (x - y) - fundSolTaylor (z x) x y := by
      simp [reflKernel, hxR]
    rw [hk]
    refine hT.trans ?_
    rw [hxc]
    apply le_of_eq
    ring

/-- Triangle inequality for the Taylor remainder `Γ(x − y) − h(y)` (auxiliary). -/
theorem abs_fundSol_sub_fundSolTaylor_le (c x y : E) :
    |fundSol (x - y) - fundSolTaylor c x y| ≤ |fundSol (x - y)| + |fundSol (c - y)| +
      ‖fderiv ℝ fundSol (c - y)‖ * ‖x - c‖ +
        2⁻¹ * (‖iteratedFDeriv ℝ 2 fundSol (c - y)‖ * ‖x - c‖ ^ 2) := by
  have h1 : |fderiv ℝ fundSol (c - y) (x - c)| ≤ ‖fderiv ℝ fundSol (c - y)‖ * ‖x - c‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ fundSol (c - y)).le_opNorm (x - c)
  have h2 : |iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| ≤
      ‖iteratedFDeriv ℝ 2 fundSol (c - y)‖ * ‖x - c‖ ^ 2 := by
    have := (iteratedFDeriv ℝ 2 (fundSol (E := E)) (c - y)).le_opNorm (fun _ ↦ x - c)
    simpa [Real.norm_eq_abs] using this
  have h3 : |2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| ≤
      2⁻¹ * (‖iteratedFDeriv ℝ 2 fundSol (c - y)‖ * ‖x - c‖ ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  unfold fundSolTaylor
  calc _ = |fundSol (x - y) - fundSol (c - y) - fderiv ℝ fundSol (c - y) (x - c) -
        2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| := by ring_nf
    _ ≤ |fundSol (x - y)| + |fundSol (c - y)| + |fderiv ℝ fundSol (c - y) (x - c)| +
        |2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by gcongr

/-- Triangle inequality keeping the difference `Γ(x − y) − Γ(c − y)` (auxiliary). -/
theorem abs_fundSol_sub_fundSolTaylor_le' (c x y : E) :
    |fundSol (x - y) - fundSolTaylor c x y| ≤ |fundSol (x - y) - fundSol (c - y)| +
      ‖fderiv ℝ fundSol (c - y)‖ * ‖x - c‖ +
        2⁻¹ * (‖iteratedFDeriv ℝ 2 fundSol (c - y)‖ * ‖x - c‖ ^ 2) := by
  have h1 : |fderiv ℝ fundSol (c - y) (x - c)| ≤ ‖fderiv ℝ fundSol (c - y)‖ * ‖x - c‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ fundSol (c - y)).le_opNorm (x - c)
  have h2 : |iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| ≤
      ‖iteratedFDeriv ℝ 2 fundSol (c - y)‖ * ‖x - c‖ ^ 2 := by
    have := (iteratedFDeriv ℝ 2 (fundSol (E := E)) (c - y)).le_opNorm (fun _ ↦ x - c)
    simpa [Real.norm_eq_abs] using this
  have h3 : |2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| ≤
      2⁻¹ * (‖iteratedFDeriv ℝ 2 fundSol (c - y)‖ * ‖x - c‖ ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  unfold fundSolTaylor
  calc _ = |(fundSol (x - y) - fundSol (c - y)) - fderiv ℝ fundSol (c - y) (x - c) -
        2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| := by ring_nf
    _ ≤ |fundSol (x - y) - fundSol (c - y)| + |fderiv ℝ fundSol (c - y) (x - c)| +
        |2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by gcongr

/-- **Near field, `n ≥ 3`** (p. 578): `|k(x, y)| ≤ C |x − y|^{2−n}` for `y ∈ Ω`, `y ≠ x`,
`|x − y| < 3δ(x)`, `δ(x) ≤ R₁`. -/
theorem IsReflection.exists_abs_reflKernel_le_near_of_three_le (hn : 3 ≤ finrank ℝ E)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤ C * dist x y ^ (2 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_fundSol_le (E := E) (k := 2) (by norm_num)
  have hn3 : (3 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ E : ℝ)
  have hne2 : finrank ℝ E ≠ 2 := by omega
  have hσ : 0 < sphereArea E := sphereArea_pos
  set σ := sphereArea E
  have hcn : 0 < ((n - 2) * σ)⁻¹ := inv_pos.2 (mul_pos (by linarith) hσ)
  set cn := ((n - 2) * σ)⁻¹ with hcndef
  have hΓ : ∀ w : E, |fundSol w| = cn * ‖w‖ ^ (2 - n) := by
    intro w
    unfold fundSol
    simp only [hne2, ↓reduceIte]
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos (mul_pos (by linarith) hσ), hcndef]
    ring
  refine ⟨cn + (3 : ℝ) ^ (n - 2) * (cn + 2 * σ⁻¹ + 2 * max C₂ 0), fun x hx hxR y hy hyx hr => ?_⟩
  have hk : reflKernel Ω R₁ z x y = fundSol (x - y) - fundSolTaylor (z x) x y := by
    simp [reflKernel, hxR]
  have hrpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
  have hδpos : 0 < bdist Ω x := by linarith
  have hxc : ‖x - z x‖ = 2 * bdist Ω x := by rw [← dist_eq_norm]; exact hz.dist_eq x hx hxR
  have hρδ : bdist Ω x ≤ dist (z x) y := hz.le_dist x hx hxR y hy
  set δ := bdist Ω x
  set r := dist x y
  set ρ := dist (z x) y
  have hρpos : 0 < ρ := lt_of_lt_of_le hδpos hρδ
  have hcy : z x - y ≠ 0 := sub_ne_zero.2 (dist_pos.1 hρpos)
  have hnorm : ‖z x - y‖ = ρ := (dist_eq_norm _ _).symm
  have hxy' : ‖x - y‖ = r := (dist_eq_norm _ _).symm
  have hT := abs_fundSol_sub_fundSolTaylor_le (z x) x y
  rw [hxc, hΓ, hΓ, norm_fderiv_fundSol hcy, hnorm, hxy'] at hT
  have hD2 := hC₂ (z x - y) hcy
  rw [hnorm] at hD2
  have hs : (2 : ℝ) - n ≤ 0 := by linarith
  have A : ρ ^ (2 - n) ≤ δ ^ (2 - n) := Real.rpow_le_rpow_of_nonpos hδpos hρδ hs
  have B : ρ ^ (1 - n) ≤ δ ^ (1 - n) := Real.rpow_le_rpow_of_nonpos hδpos hρδ (by linarith)
  have C' : ρ ^ (2 - n - ((2 : ℕ) : ℝ)) ≤ δ ^ (2 - n - ((2 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hδpos hρδ (by push_cast; linarith)
  have e1 : δ ^ (1 - n) * δ = δ ^ (2 - n) := by
    rw [← Real.rpow_add_one hδpos.ne']; ring_nf
  have e2 : δ ^ (2 - n - ((2 : ℕ) : ℝ)) * δ ^ 2 = δ ^ (2 - n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδpos]; push_cast; ring_nf
  have hD : δ ^ (2 - n) ≤ 3 ^ (n - 2) * r ^ (2 - n) := by
    have h1 : δ ^ (2 - n) ≤ (r / 3) ^ (2 - n) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs
    have h3 : (r / 3) ^ (2 - n) = (3 : ℝ) ^ (n - 2) * r ^ (2 - n) := by
      rw [Real.div_rpow hrpos.le (by norm_num),
        show (2 : ℝ) - n = -(n - 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      field_simp
    exact h1.trans h3.le
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  have T2 : cn * ρ ^ (2 - n) ≤ cn * δ ^ (2 - n) := mul_le_mul_of_nonneg_left A hcn.le
  have T3 : σ⁻¹ * ρ ^ (1 - n) * (2 * δ) ≤ 2 * σ⁻¹ * δ ^ (2 - n) := by
    rw [← e1]
    have := mul_le_mul_of_nonneg_left B hσi.le
    nlinarith [this, hδpos]
  have T4 : 2⁻¹ * (‖iteratedFDeriv ℝ 2 fundSol (z x - y)‖ * (2 * δ) ^ 2) ≤
      2 * max C₂ 0 * δ ^ (2 - n) := by
    have h5 : ‖iteratedFDeriv ℝ 2 fundSol (z x - y)‖ ≤ max C₂ 0 * δ ^ (2 - n - ((2 : ℕ) : ℝ)) :=
      hD2.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left C' (le_max_right _ _)))
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ (2 * δ) ^ 2)
    calc _ ≤ 2⁻¹ * (max C₂ 0 * δ ^ (2 - n - ((2 : ℕ) : ℝ)) * (2 * δ) ^ 2) := by gcongr
      _ = 2 * max C₂ 0 * (δ ^ (2 - n - ((2 : ℕ) : ℝ)) * δ ^ 2) := by ring
      _ = _ := by rw [e2]
  rw [hk]
  have hfin : cn * r ^ (2 - n) + cn * δ ^ (2 - n) + 2 * σ⁻¹ * δ ^ (2 - n) +
      2 * max C₂ 0 * δ ^ (2 - n) ≤
      (cn + (3 : ℝ) ^ (n - 2) * (cn + 2 * σ⁻¹ + 2 * max C₂ 0)) * r ^ (2 - n) := by
    have hm : 0 ≤ cn + 2 * σ⁻¹ + 2 * max C₂ 0 := by positivity
    have := mul_le_mul_of_nonneg_left hD hm
    nlinarith
  linarith

/-- **Near field, `n = 2`** (p. 578): `|k(x, y)| ≤ C (1 + log(3δ(x)/|x − y|))` for `y ∈ Ω`,
`y ≠ x`, `|x − y| < 3δ(x)`, `δ(x) ≤ R₁`. -/
theorem IsReflection.exists_abs_reflKernel_le_near_of_two (h2 : finrank ℝ E = 2)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤ C * (1 + Real.log (3 * bdist Ω x / dist x y)) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_fundSol_le (E := E) (k := 2) (by norm_num)
  have hn2 : (finrank ℝ E : ℝ) = 2 := by exact_mod_cast h2
  have hσ : sphereArea E = 2 * Real.pi := sphereArea_of_finrank_eq_two h2
  refine ⟨2 / Real.pi + 2 * max C₂ 0, fun x hx hxR y hy hyx hr => ?_⟩
  have hk : reflKernel Ω R₁ z x y = fundSol (x - y) - fundSolTaylor (z x) x y := by
    simp [reflKernel, hxR]
  have hrpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
  have hδpos : 0 < bdist Ω x := by linarith
  have hxc : ‖x - z x‖ = 2 * bdist Ω x := by rw [← dist_eq_norm]; exact hz.dist_eq x hx hxR
  have hρδ : bdist Ω x ≤ dist (z x) y := hz.le_dist x hx hxR y hy
  have hρ5 : dist (z x) y ≤ dist x y + 2 * bdist Ω x := by
    have := dist_triangle (z x) x y
    rw [dist_comm (z x) x, hz.dist_eq x hx hxR] at this
    linarith
  set δ := bdist Ω x
  set r := dist x y
  set ρ := dist (z x) y
  have hρpos : 0 < ρ := lt_of_lt_of_le hδpos hρδ
  have hcy : z x - y ≠ 0 := sub_ne_zero.2 (dist_pos.1 hρpos)
  have hnorm : ‖z x - y‖ = ρ := (dist_eq_norm _ _).symm
  have hxy' : ‖x - y‖ = r := (dist_eq_norm _ _).symm
  have hT := abs_fundSol_sub_fundSolTaylor_le' (z x) x y
  have hΓd : |fundSol (x - y) - fundSol (z x - y)| =
      |Real.log r / (2 * Real.pi) - Real.log ρ / (2 * Real.pi)| := by
    rw [fundSol_of_finrank_eq_two h2, fundSol_of_finrank_eq_two h2, hxy', hnorm]
  rw [hxc, norm_fderiv_fundSol hcy, hnorm, hΓd, hσ, hn2] at hT
  have hD2 := hC₂ (z x - y) hcy
  rw [hnorm, hn2] at hD2
  set L := Real.log (3 * δ / r) with hL
  have h3r : 1 < 3 * δ / r := by rw [lt_div_iff₀ hrpos]; linarith
  have hL0 : 0 ≤ L := Real.log_nonneg h3r.le
  have hLe : L = Real.log 3 + Real.log δ - Real.log r := by
    rw [hL, Real.log_div (by positivity) hrpos.ne', Real.log_mul (by norm_num) hδpos.ne']
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hdiff : |Real.log r - Real.log ρ| ≤ 2 + L := by
    rcases le_or_gt r ρ with hrρ | hρr
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.log_le_log hrpos hrρ])]
      have h5 : Real.log ρ ≤ Real.log 5 + Real.log δ := by
        rw [← Real.log_mul (by norm_num) hδpos.ne']
        exact Real.log_le_log hρpos (by linarith)
      have h53 : Real.log 5 - Real.log 3 ≤ 1 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3); linarith
      linarith
    · rw [abs_of_nonneg (by linarith [Real.log_le_log hρpos hρr.le])]
      have : Real.log r - Real.log δ ≤ 2 := by
        rw [← Real.log_div hrpos.ne' hδpos.ne']
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < r / δ)
        have h3 : r / δ < 3 := by rw [div_lt_iff₀ hδpos]; linarith
        linarith
      have := Real.log_le_log hδpos hρδ
      linarith
  have T1 : |Real.log r / (2 * Real.pi) - Real.log ρ / (2 * Real.pi)| ≤
      (2 + L) / (2 * Real.pi) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    gcongr
  have T3 : (2 * Real.pi)⁻¹ * ρ ^ (1 - (2 : ℝ)) * (2 * δ) ≤ 1 / Real.pi := by
    have : ρ ^ (1 - (2 : ℝ)) = ρ⁻¹ := by rw [← Real.rpow_neg_one]; norm_num
    rw [this]
    have : δ / ρ ≤ 1 := (div_le_one hρpos).2 hρδ
    calc _ = (δ / ρ) / Real.pi := by field_simp
      _ ≤ 1 / Real.pi := by gcongr
  have T4 : 2⁻¹ * (‖iteratedFDeriv ℝ 2 fundSol (z x - y)‖ * (2 * δ) ^ 2) ≤ 2 * max C₂ 0 := by
    have h5 : ‖iteratedFDeriv ℝ 2 fundSol (z x - y)‖ ≤ max C₂ 0 * (ρ ^ 2)⁻¹ := by
      refine hD2.trans ?_
      have : ρ ^ (2 - (2 : ℝ) - ((2 : ℕ) : ℝ)) = (ρ ^ 2)⁻¹ := by
        rw [show (2 : ℝ) - 2 - ((2 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hρpos.le, Real.rpow_natCast]
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h6 : δ ^ 2 / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
    calc _ ≤ 2⁻¹ * (max C₂ 0 * (ρ ^ 2)⁻¹ * (2 * δ) ^ 2) := by gcongr
      _ = 2 * max C₂ 0 * (δ ^ 2 / ρ ^ 2) := by field_simp
      _ ≤ 2 * max C₂ 0 * 1 := by gcongr
      _ = _ := by ring
  rw [hk]
  refine hT.trans ?_
  have hp : 0 ≤ 1 / Real.pi := by positivity
  have e3 : (2 + L) / (2 * Real.pi) = 1 / Real.pi + 1 / Real.pi * L / 2 := by field_simp
  have e4 : 2 / Real.pi = 2 * (1 / Real.pi) := by ring
  have hm : 0 ≤ max C₂ 0 := le_max_right _ _
  rw [e3] at T1
  rw [e4]
  generalize 1 / Real.pi = p at hp T1 T3
  have s1 := mul_nonneg hm hL0
  have s2 := mul_nonneg hp hL0
  have expand : (2 * p + 2 * max C₂ 0) * (1 + L) =
      2 * p + 2 * (p * L) + 2 * max C₂ 0 + 2 * (max C₂ 0 * L) := by ring
  rw [expand]
  linarith

/-- Mild singularity bound for `Γ` on bounded sets: `|Γ(w)| ≤ C ‖w‖^{3/2−n}` for `0 < ‖w‖ ≤ D`
(auxiliary, used for the interior points). -/
theorem exists_abs_fundSol_le (hn : 2 ≤ finrank ℝ E) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E, w ≠ 0 → ‖w‖ ≤ D →
      |fundSol w| ≤ C * ‖w‖ ^ ((3 : ℝ) / 2 - finrank ℝ E) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hσ : 0 < sphereArea E := sphereArea_pos
  rcases hn.eq_or_lt with h2 | h3
  · have hn2 : (finrank ℝ E : ℝ) = 2 := by exact_mod_cast h2.symm
    refine ⟨(2 + 2 * max D 0) / (2 * Real.pi), by positivity, fun w hw hwD => ?_⟩
    have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [hn2, fundSol_of_finrank_eq_two h2.symm, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    set r := ‖w‖
    have hlog : |Real.log r| ≤ (2 + 2 * max D 0) * r ^ ((3 : ℝ) / 2 - 2) := by
      have e : r ^ ((3 : ℝ) / 2 - 2) = (r ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hr.le]; norm_num
      have e2 : r ^ (1 / 2 : ℝ) = r * r ^ ((3 : ℝ) / 2 - 2) := by
        rw [show (3 : ℝ) / 2 - 2 = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hr, Real.rpow_one]
        field_simp
      have hp : 0 < r ^ ((3 : ℝ) / 2 - 2) := by positivity
      rcases le_or_gt r 1 with h1 | h1
      · rw [abs_of_nonpos (Real.log_nonpos hr.le h1)]
        have := Real.log_le_rpow_div (inv_nonneg.mpr hr.le) (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.log_inv, Real.inv_rpow hr.le, ← e] at this
        have h0 : 0 ≤ max D 0 := le_max_right _ _
        nlinarith [mul_nonneg h0 hp.le]
      · rw [abs_of_nonneg (Real.log_nonneg h1.le)]
        have := Real.log_le_rpow_div hr.le (by norm_num : (0 : ℝ) < 1 / 2)
        rw [e2] at this
        have hrD : r ≤ max D 0 := hwD.trans (le_max_left _ _)
        nlinarith [mul_le_mul_of_nonneg_right hrD hp.le]
    calc |Real.log r| / (2 * Real.pi) ≤ (2 + 2 * max D 0) * r ^ ((3 : ℝ) / 2 - 2) /
          (2 * Real.pi) := by gcongr
      _ = _ := by ring
  · have hn3 : (3 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast h3
    have hne2 : finrank ℝ E ≠ 2 := by omega
    set n : ℝ := (finrank ℝ E : ℝ)
    have hcn : 0 ≤ ((n - 2) * sphereArea E)⁻¹ := (inv_pos.2 (mul_pos (by linarith) hσ)).le
    refine ⟨((n - 2) * sphereArea E)⁻¹ * (max D 0) ^ (1 / 2 : ℝ),
      mul_nonneg hcn (by positivity), fun w hw hwD => ?_⟩
    have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hΓ : |fundSol w| = ((n - 2) * sphereArea E)⁻¹ * ‖w‖ ^ (2 - n) := by
      unfold fundSol
      simp only [hne2, ↓reduceIte]
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity),
        abs_of_pos (mul_pos (by linarith) hσ)]
      ring
    rw [hΓ]
    have e : ‖w‖ ^ (2 - n) = ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ ((3 : ℝ) / 2 - n) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h1 : ‖w‖ ^ (1 / 2 : ℝ) ≤ (max D 0) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hr.le (hwD.trans (le_max_left _ _)) (by norm_num)
    rw [e, ← mul_assoc, mul_assoc _ (‖w‖ ^ (1 / 2 : ℝ)), mul_assoc]
    gcongr

/-- **Interior points** (`δ(x) > R₁`, where `k(x, y) = Γ(x − y)`; p. 578: "it is enough to prove
the inequality for points `x` close to `∂Ω`"). -/
theorem exists_abs_reflKernel_le_interior (hn : 2 ≤ finrank ℝ E)
    (hΩb : Bornology.IsBounded Ω) (hR₁ : 0 < R₁) :
    ∃ C : ℝ, ∀ x ∈ Ω, R₁ < bdist Ω x → ∀ y ∈ Ω, y ≠ x →
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C', hC'0, hC'⟩ := exists_abs_fundSol_le (E := E) hn (max (diam Ω) 1)
  have hn2 : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ E : ℝ)
  set D := max (diam Ω) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hDpos : 0 < D := by linarith
  set A₁ := C' * ((R₁ ^ (1 / 2 : ℝ))⁻¹) with hA₁
  set A₂ := C' * (3 * R₁) ^ ((3 : ℝ) / 2 - n) * (R₁ ^ 3)⁻¹ * D ^ (n + 1) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂, fun x hx hxR y hy hyx => ?_⟩
  have hk : reflKernel Ω R₁ z x y = fundSol (x - y) := by simp [reflKernel, not_le.2 hxR]
  have hrpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
  have hrD : dist x y ≤ D := (Metric.dist_le_diam_of_mem hΩb hx hy).trans (le_max_left _ _)
  have hδ : R₁ < bdist Ω x := hxR
  have hδ0 : 0 ≤ bdist Ω x := bdist_nonneg Ω x
  have hΓ : |reflKernel Ω R₁ z x y| ≤ C' * dist x y ^ ((3 : ℝ) / 2 - n) := by
    rw [hk]
    have := hC' (x - y) (sub_ne_zero.2 hyx.symm) (by
      rw [← dist_eq_norm]; exact hrD)
    rwa [← dist_eq_norm] at this
  rcases lt_or_ge (dist x y) (3 * bdist Ω x) with hnear | hfar
  · rw [kerBound_eq_near hnear hrpos, ← ENNReal.ofReal_mul (add_nonneg hA₁0 hA₂0)]
    refine ENNReal.ofReal_le_ofReal (hΓ.trans ?_)
    have h1 : R₁ ^ (1 / 2 : ℝ) ≤ bdist Ω x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hR₁.le hδ.le (by norm_num)
    have hR1p : 0 < R₁ ^ (1 / 2 : ℝ) := by positivity
    have h2 : 1 ≤ (R₁ ^ (1 / 2 : ℝ))⁻¹ * bdist Ω x ^ (1 / 2 : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hR1p]; linarith
    have hp : 0 ≤ C' * dist x y ^ ((3 : ℝ) / 2 - n) := by positivity
    have hK : 0 ≤ bdist Ω x ^ (1 / 2 : ℝ) * dist x y ^ ((3 : ℝ) / 2 - n) := by positivity
    calc C' * dist x y ^ ((3 : ℝ) / 2 - n)
        ≤ C' * dist x y ^ ((3 : ℝ) / 2 - n) *
          ((R₁ ^ (1 / 2 : ℝ))⁻¹ * bdist Ω x ^ (1 / 2 : ℝ)) := le_mul_of_one_le_right hp h2
      _ = A₁ * (bdist Ω x ^ (1 / 2 : ℝ) * dist x y ^ ((3 : ℝ) / 2 - n)) := by rw [hA₁]; ring
      _ ≤ _ := by nlinarith [mul_nonneg hA₂0 hK]
  · rw [kerBound_eq_far hfar hrpos, ← ENNReal.ofReal_mul (add_nonneg hA₁0 hA₂0)]
    refine ENNReal.ofReal_le_ofReal (hΓ.trans ?_)
    have h1 : dist x y ^ ((3 : ℝ) / 2 - n) ≤ (3 * R₁) ^ ((3 : ℝ) / 2 - n) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : R₁ ^ 3 ≤ bdist Ω x ^ 3 := by gcongr
    have h3 : D ^ (-(n + 1)) ≤ dist x y ^ (-(n + 1)) :=
      Real.rpow_le_rpow_of_nonpos hrpos hrD (by linarith)
    have h4 : D ^ (n + 1) * D ^ (-(n + 1)) = 1 := by
      rw [← Real.rpow_add hDpos]; simp
    have hK : R₁ ^ 3 * D ^ (-(n + 1)) ≤ bdist Ω x ^ 3 * dist x y ^ (-(n + 1)) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have hK0 : 0 ≤ bdist Ω x ^ 3 * dist x y ^ (-(n + 1)) := by positivity
    calc C' * dist x y ^ ((3 : ℝ) / 2 - n)
        ≤ C' * (3 * R₁) ^ ((3 : ℝ) / 2 - n) := by gcongr
      _ = A₂ * (R₁ ^ 3 * D ^ (-(n + 1))) := by
          rw [hA₂]
          field_simp
          rw [mul_assoc, h4]; ring
      _ ≤ A₂ * (bdist Ω x ^ 3 * dist x y ^ (-(n + 1))) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hA₁0 hK0]

/-- Near field in the shape of `kerBound` (auxiliary, for every `n ≥ 2`):
`|k(x, y)| ≤ C δ(x)^{1/2} |x − y|^{3/2−n}` for `|x − y| < 3δ(x)`. -/
theorem IsReflection.exists_abs_reflKernel_le_near (hn : 2 ≤ finrank ℝ E)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤
        C * (bdist Ω x ^ ((1 : ℝ) / 2) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) := by
  rcases hn.eq_or_lt with h2 | h3
  · obtain ⟨C₂, hC₂⟩ := hz.exists_abs_reflKernel_le_near_of_two h2.symm
    have hn2 : (finrank ℝ E : ℝ) = 2 := by exact_mod_cast h2.symm
    refine ⟨3 * (3 : ℝ) ^ (1 / 2 : ℝ) * max C₂ 0, by positivity, fun x hx hxR y hy hyx hr => ?_⟩
    have hrpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
    have hδpos : 0 < bdist Ω x := by linarith
    have h1 := hC₂ x hx hxR y hy hyx hr
    set t := 3 * bdist Ω x / dist x y with ht
    have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hrpos]; linarith
    have ht0 : 0 < t := by linarith
    have hs1 : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have hlog : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hts : t ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (1 / 2 : ℝ) *
        (bdist Ω x ^ ((1 : ℝ) / 2) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) := by
      rw [ht, Real.div_rpow (by positivity) hrpos.le, Real.mul_rpow (by norm_num) hδpos.le, hn2,
        show (3 : ℝ) / 2 - 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrpos.le]
      field_simp
    calc _ ≤ C₂ * (1 + Real.log t) := h1
      _ ≤ max C₂ 0 * (1 + Real.log t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [Real.log_nonneg ht1])
      _ ≤ max C₂ 0 * (3 * t ^ (1 / 2 : ℝ)) := by gcongr; linarith
      _ = _ := by rw [hts]; ring
  · obtain ⟨C₃, hC₃⟩ := hz.exists_abs_reflKernel_le_near_of_three_le (by omega) 
    refine ⟨(3 : ℝ) ^ (1 / 2 : ℝ) * max C₃ 0, by positivity, fun x hx hxR y hy hyx hr => ?_⟩
    have hrpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
    have hδpos : 0 < bdist Ω x := by linarith
    have h1 := hC₃ x hx hxR y hy hyx hr
    have e : dist x y ^ (2 - (finrank ℝ E : ℝ)) =
        dist x y ^ (1 / 2 : ℝ) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E) := by
      rw [← Real.rpow_add hrpos]; ring_nf
    have h2 : dist x y ^ (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) * bdist Ω x ^ ((1 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) hδpos.le]
      exact Real.rpow_le_rpow hrpos.le hr.le (by norm_num)
    calc _ ≤ C₃ * dist x y ^ (2 - (finrank ℝ E : ℝ)) := h1
      _ ≤ max C₃ 0 * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max C₃ 0 * (dist x y ^ (1 / 2 : ℝ) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) := by rw [e]
      _ ≤ max C₃ 0 * ((3 : ℝ) ^ (1 / 2 : ℝ) * bdist Ω x ^ ((1 : ℝ) / 2) *
          dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) := by gcongr
      _ = _ := by ring

/-- **Unified pointwise bound** `|k(x, y)| ≤ C · kerBound Ω x y` for `x, y ∈ Ω`. -/
theorem IsReflection.exists_abs_reflKernel_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C_f, hCf⟩ := hz.exists_abs_reflKernel_le_far
  obtain ⟨C_n, hCn0, hCn⟩ := hz.exists_abs_reflKernel_le_near hn
  obtain ⟨C_i, hCi⟩ := exists_abs_reflKernel_le_interior (z := z) hn hΩ.isBounded hz.pos
  have hCf0 : 0 ≤ max C_f 0 := le_max_right _ _
  have hCi0 : 0 ≤ max C_i 0 := le_max_right _ _
  refine ⟨1 + max C_f 0 + C_n + max C_i 0, by positivity, fun x hx y hy => ?_⟩
  set C := 1 + max C_f 0 + C_n + max C_i 0 with hC
  have hCpos : 0 < C := by positivity
  have hδ := bdist_pos hΩ.isOpen hΩ.ne_univ hx
  have gen : ∀ {C' K : ℝ}, C' ≤ C → 0 ≤ K →
      |reflKernel Ω R₁ z x y| ≤ C' * K → kerBound Ω x y = ENNReal.ofReal K →
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y := by
    intro C' K hC'C hK0 hle hkb
    rw [hkb, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (mul_le_mul_of_nonneg_right hC'C hK0))
  by_cases hyx : y = x
  · subst hyx
    rw [kerBound_self hn hδ, ENNReal.mul_top (by simpa using hCpos)]
    exact le_top
  have hrpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
  by_cases hxR : bdist Ω x ≤ R₁
  swap
  · calc _ ≤ ENNReal.ofReal (max C_i 0) * kerBound Ω x y := by
          refine (hCi x hx (not_le.1 hxR) y hy hyx).trans ?_
          gcongr
          exact le_max_left _ _
      _ ≤ _ := by gcongr; linarith [hC]
  rcases lt_or_ge (dist x y) (3 * bdist Ω x) with hnear | hfar
  · refine gen (by linarith [hC]) (by positivity) (hCn x hx hxR y hy hyx hnear) ?_
    exact kerBound_eq_near hnear hrpos
  · refine gen (C' := max C_f 0) (by linarith [hC]) (by positivity) ?_
      (kerBound_eq_far hfar hrpos)
    calc _ ≤ C_f * bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1)) := hCf x hx hxR y hfar
      _ ≤ max C_f 0 * bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1)) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring

/-! ## Integrals of the majorant -/

/-- `∫ kerBound(x, y) dy ≤ C δ(x)²` (`C = σ_n (1/3 + 2√3)`): the estimate behind Theorem 3.3. -/
theorem lintegral_kerBound_le [Nontrivial E] :
    ∃ C : ℝ, ∀ (Ω : Set E) (x : E), 0 < bdist Ω x →
      ∫⁻ y, kerBound Ω x y ≤ ENNReal.ofReal C * ENNReal.ofReal (bdist Ω x ^ 2) := by
  have hσ := sphereArea_pos (E := E)
  refine ⟨sphereArea E * (1 / 3 + 2 * (3 : ℝ) ^ (1 / 2 : ℝ)), fun Ω x hδ => ?_⟩
  have hB : MeasurableSet (ball x (3 * bdist Ω x)) := measurableSet_ball
  rw [← lintegral_add_compl _ hB]
  have hfar : ∫⁻ y in (ball x (3 * bdist Ω x))ᶜ, kerBound Ω x y =
      ENNReal.ofReal (sphereArea E * bdist Ω x ^ 2 / 3) := by
    have hcongr : ∀ y ∈ (ball x (3 * bdist Ω x))ᶜ, kerBound Ω x y =
        ENNReal.ofReal (bdist Ω x) ^ (3 : ℝ) * edist x y ^ (-((finrank ℝ E : ℝ) + 1)) := by
      intro y hy
      have h : 3 * bdist Ω x ≤ dist x y := by simpa [mem_ball, dist_comm] using hy
      simp only [kerBound, h, ↓reduceIte]
    rw [setLIntegral_congr_fun hB.compl hcongr, lintegral_const_mul' _ _ (by simp),
      lintegral_compl_ball_edist_rpow x (by positivity) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg hδ.le (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) + 1) = -1 by ring, Real.rpow_neg_one,
      show (finrank ℝ E : ℝ) + 1 - (finrank ℝ E : ℝ) = 1 by ring,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hnear : ∫⁻ y in ball x (3 * bdist Ω x), kerBound Ω x y =
      ENNReal.ofReal (2 * (3 : ℝ) ^ (1 / 2 : ℝ) * sphereArea E * bdist Ω x ^ 2) := by
    have hcongr : ∀ y ∈ ball x (3 * bdist Ω x), kerBound Ω x y =
        ENNReal.ofReal (bdist Ω x) ^ (1 / 2 : ℝ) *
          edist x y ^ (-((finrank ℝ E : ℝ) - 3 / 2)) := by
      intro y hy
      have h : ¬ 3 * bdist Ω x ≤ dist x y := by
        rw [not_le]; simpa [mem_ball, dist_comm] using hy
      simp only [kerBound, h, ↓reduceIte]
      rw [show -((finrank ℝ E : ℝ) - 3 / 2) = 3 / 2 - (finrank ℝ E : ℝ) by ring]
    rw [setLIntegral_congr_fun hB hcongr, lintegral_const_mul' _ _ (by simp),
      lintegral_ball_edist_rpow x (by positivity) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg hδ.le (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h31 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * (3 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have hd : bdist Ω x ^ (1 / 2 : ℝ) * bdist Ω x ^ (3 / 2 : ℝ) = bdist Ω x ^ 2 := by
      rw [← Real.rpow_add hδ]; norm_num
    rw [show (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - 3 / 2) = 3 / 2 by ring,
      Real.mul_rpow (by norm_num) hδ.le]
    calc _ = sphereArea E / (3 / 2) * (3 : ℝ) ^ (3 / 2 : ℝ) *
          (bdist Ω x ^ (1 / 2 : ℝ) * bdist Ω x ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [h31, hd]; ring
  rw [hfar, hnear, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

/-- `ofReal D ^ a * ofReal D ^ b = ofReal (D ^ (a + b))` for `D > 0` (auxiliary). -/
theorem ofReal_rpow_mul_ofReal_rpow {D : ℝ} (hD : 0 < D) (a b : ℝ) :
    ENNReal.ofReal D ^ a * ENNReal.ofReal D ^ b = ENNReal.ofReal (D ^ (a + b)) := by
  rw [ENNReal.ofReal_rpow_of_pos hD, ENNReal.ofReal_rpow_of_pos hD,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hD]

/-- Near part of `IsC2Domain.exists_lintegral_kerBound_mul_rpow_le`: on `Ω ∩ B(x, 3δ(x))`,
`kerBound = δ(x)^{1/2} |x − y|^{3/2−n}`, and the boundary estimate `hCN` (M05, `γ = 3/2`) gives
`C_N⁺ 3^{3/2−b} δ(x)^{−b}`. -/
private theorem lintegral_inter_ball_kerBound_mul_rpow_le (hΩo : IsOpen Ω) {b C_N : ℝ}
    (hCN : ∀ (x : E) (ρ : ℝ), 0 < ρ → ∫⁻ y in ball x ρ ∩ Ω,
      edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E) * ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
        ENNReal.ofReal (C_N * ρ ^ ((3 : ℝ) / 2 - b)))
    {x : E} (hD : 0 < bdist Ω x) :
    ∫⁻ y in Ω ∩ ball x (3 * bdist Ω x), ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) *
        kerBound Ω x y * ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
      ENNReal.ofReal (max C_N 0 * (3 : ℝ) ^ ((3 : ℝ) / 2 - b)) *
        ENNReal.ofReal (bdist Ω x) ^ (-b) := by
  set D := bdist Ω x with hDdef
  have hB : MeasurableSet (ball x (3 * D)) := measurableSet_ball
  have hcongr : ∀ y ∈ Ω ∩ ball x (3 * D), ENNReal.ofReal D ^ (-2 : ℝ) * kerBound Ω x y *
      ENNReal.ofReal (bdist Ω y) ^ (-b) = ENNReal.ofReal (D ^ (-3 / 2 : ℝ)) *
        (edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E) * ENNReal.ofReal (bdist Ω y) ^ (-b)) := by
    intro y hy
    have h : ¬ 3 * bdist Ω x ≤ dist x y := by
      rw [not_le]; simpa [mem_ball, dist_comm] using hy.2
    have hk : kerBound Ω x y = ENNReal.ofReal D ^ ((1 : ℝ) / 2) *
        edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E) := by
      simp only [kerBound, h, ↓reduceIte, hDdef]
    have key : ENNReal.ofReal D ^ (-2 : ℝ) * ENNReal.ofReal D ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal (D ^ (-3 / 2 : ℝ)) := by
      rw [ofReal_rpow_mul_ofReal_rpow hD]; norm_num
    rw [hk, ← key]
    ring
  rw [setLIntegral_congr_fun (hΩo.measurableSet.inter hB) hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Set.inter_comm]
  have h1 := hCN x (3 * D) (by positivity)
  have h2 : ENNReal.ofReal (C_N * (3 * D) ^ ((3 : ℝ) / 2 - b)) ≤
      ENNReal.ofReal (max C_N 0 * (3 : ℝ) ^ ((3 : ℝ) / 2 - b) * D ^ ((3 : ℝ) / 2 - b)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num) hD.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (by positivity)
  calc _ ≤ ENNReal.ofReal (D ^ (-3 / 2 : ℝ)) * ENNReal.ofReal (max C_N 0 *
        (3 : ℝ) ^ ((3 : ℝ) / 2 - b) * D ^ ((3 : ℝ) / 2 - b)) := by gcongr; exact h1.trans h2
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_pos hD, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : D ^ (-3 / 2 : ℝ) * D ^ ((3 : ℝ) / 2 - b) = D ^ (-b) := by
          rw [← Real.rpow_add hD]; ring_nf
        rw [← this]; ring

/-- Far part of `IsC2Domain.exists_lintegral_kerBound_mul_rpow_le`: on `Ω ∖ B(x, 3δ(x))`,
`kerBound = δ(x)³ |x − y|^{−n−1}`, and the boundary estimate `hCF` (M05, `β = 1`) gives
`C_F⁺ 3^{−1−b} δ(x)^{−b}`. -/
private theorem lintegral_diff_ball_kerBound_mul_rpow_le (hΩo : IsOpen Ω) {b C_F : ℝ}
    (hCF : ∀ (x : E) (ρ : ℝ), 0 < ρ → ∫⁻ y in Ω \ ball x ρ,
      edist x y ^ (-((finrank ℝ E : ℝ) + 1)) * ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
        ENNReal.ofReal (C_F * ρ ^ (-(1 + b))))
    {x : E} (hD : 0 < bdist Ω x) :
    ∫⁻ y in Ω \ ball x (3 * bdist Ω x), ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) *
        kerBound Ω x y * ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
      ENNReal.ofReal (max C_F 0 * (3 : ℝ) ^ (-1 - b)) * ENNReal.ofReal (bdist Ω x) ^ (-b) := by
  set D := bdist Ω x with hDdef
  have hB : MeasurableSet (ball x (3 * D)) := measurableSet_ball
  have hDt : ENNReal.ofReal D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcongr : ∀ y ∈ Ω \ ball x (3 * D), ENNReal.ofReal D ^ (-2 : ℝ) * kerBound Ω x y *
      ENNReal.ofReal (bdist Ω y) ^ (-b) = ENNReal.ofReal D *
        (edist x y ^ (-((finrank ℝ E : ℝ) + 1)) * ENNReal.ofReal (bdist Ω y) ^ (-b)) := by
    intro y hy
    have h : 3 * bdist Ω x ≤ dist x y := by
      simpa [mem_ball, dist_comm] using hy.2
    have hk : kerBound Ω x y = ENNReal.ofReal D ^ (3 : ℝ) *
        edist x y ^ (-((finrank ℝ E : ℝ) + 1)) := by
      simp only [kerBound, h, ↓reduceIte, hDdef]
    have key : ENNReal.ofReal D ^ (-2 : ℝ) * ENNReal.ofReal D ^ (3 : ℝ) =
        ENNReal.ofReal D := by
      rw [ofReal_rpow_mul_ofReal_rpow hD]; norm_num
    rw [hk]
    calc _ = (ENNReal.ofReal D ^ (-2 : ℝ) * ENNReal.ofReal D ^ (3 : ℝ)) *
          (edist x y ^ (-((finrank ℝ E : ℝ) + 1)) * ENNReal.ofReal (bdist Ω y) ^ (-b)) := by
            ring
      _ = _ := by rw [key]
  rw [setLIntegral_congr_fun (hΩo.measurableSet.diff hB) hcongr,
    lintegral_const_mul' _ _ hDt]
  have h1 := hCF x (3 * D) (by positivity)
  have h2 : ENNReal.ofReal (C_F * (3 * D) ^ (-(1 + b))) ≤
      ENNReal.ofReal (max C_F 0 * (3 : ℝ) ^ (-1 - b) * D ^ (-(1 + b))) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num) hD.le, ← mul_assoc, show -(1 + b) = -1 - b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (by positivity)
  calc _ ≤ ENNReal.ofReal D * ENNReal.ofReal (max C_F 0 *
        (3 : ℝ) ^ (-1 - b) * D ^ (-1 - b)) := by
          gcongr
          refine h1.trans ?_
          rw [show -(1 + b) = -1 - b by ring] at h2 ⊢
          exact h2
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_pos hD, ← ENNReal.ofReal_mul hD.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : D * D ^ (-1 - b) = D ^ (-b) := by
          rw [mul_comm, ← Real.rpow_add_one hD.ne']; ring_nf
        rw [← this]; ring

/-- **Schur integral in `y`** (weights `δ(y)^{−b}`, `0 ≤ b < 1`; uses the boundary estimates of
M05): `∫_Ω δ(x)^{−2} kerBound(x, y) δ(y)^{−b} dy ≤ A δ(x)^{−b}`. -/
theorem IsC2Domain.exists_lintegral_kerBound_mul_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ A : ℝ, ∀ x ∈ Ω,
      ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
          ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
        ENNReal.ofReal A * ENNReal.ofReal (bdist Ω x) ^ (-b) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hn32 : (3 : ℝ) / 2 ≤ finrank ℝ E := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  obtain ⟨C_N, hCN⟩ := hΩ.lintegral_ball_edist_le (s := b) (γ := 3 / 2) hb0 hb1
    (by linarith) hn32
  obtain ⟨C_F, hCF⟩ := hΩ.lintegral_compl_ball_le (s := b) (β := 1) hb0 hb1 one_pos
  refine ⟨max C_N 0 * (3 : ℝ) ^ ((3 : ℝ) / 2 - b) + max C_F 0 * (3 : ℝ) ^ (-1 - b),
    fun x hx => ?_⟩
  have hD := bdist_pos hΩ.isOpen hΩ.ne_univ hx
  set D := bdist Ω x
  have hB : MeasurableSet (ball x (3 * D)) := measurableSet_ball
  rw [← lintegral_inter_add_sdiff _ Ω hB]
  calc _ ≤ ENNReal.ofReal (max C_N 0 * (3 : ℝ) ^ ((3 : ℝ) / 2 - b)) * ENNReal.ofReal D ^ (-b) +
        ENNReal.ofReal (max C_F 0 * (3 : ℝ) ^ (-1 - b)) * ENNReal.ofReal D ^ (-b) :=
          add_le_add (lintegral_inter_ball_kerBound_mul_rpow_le hΩ.isOpen hCN hD)
            (lintegral_diff_ball_kerBound_mul_rpow_le hΩ.isOpen hCF hD)
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem real_far_ineq {δ r n c : ℝ} (hδ : 0 < δ) (hr : 3 * δ ≤ r) (hc1 : c < 1) :
    δ ^ (-2 : ℝ) * (δ ^ 3 * r ^ (-(n + 1))) * δ ^ (-c) ≤ r ^ (-(n + c)) := by
  have hrpos : 0 < r := by linarith
  have e : δ ^ (-2 : ℝ) * (δ ^ 3 * r ^ (-(n + 1))) * δ ^ (-c) = δ ^ (1 - c) * r ^ (-(n + 1)) := by
    have : δ ^ (1 - c) = δ ^ (-2 : ℝ) * δ ^ (3 : ℝ) * δ ^ (-c) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; ring_nf
    rw [this, ← Real.rpow_natCast]; push_cast; ring
  rw [e]
  have h1 : δ ^ (1 - c) ≤ r ^ (1 - c) := Real.rpow_le_rpow hδ.le (by linarith) (by linarith)
  calc δ ^ (1 - c) * r ^ (-(n + 1)) ≤ r ^ (1 - c) * r ^ (-(n + 1)) := by gcongr
    _ = r ^ (-(n + c)) := by rw [← Real.rpow_add hrpos]; ring_nf

private theorem rpow_combo {δ R c : ℝ} (hδ : 0 < δ) :
    δ ^ (-2 : ℝ) * (δ ^ ((1 : ℝ) / 2) * R) * δ ^ (-c) = δ ^ (-((3 : ℝ) / 2 + c)) * R := by
  have : δ ^ (-((3 : ℝ) / 2 + c)) = δ ^ (-2 : ℝ) * δ ^ ((1 : ℝ) / 2) * δ ^ (-c) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; ring_nf
  rw [this]; ring

private theorem real_near_small {δ d r n c : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hdδ : d < 4 * δ) (hc : 0 ≤ c) :
    δ ^ (-((3 : ℝ) / 2 + c)) * r ^ ((3 : ℝ) / 2 - n) ≤
      4 ^ ((3 : ℝ) / 2 + c) * d ^ (-((3 : ℝ) / 2 + c)) * r ^ ((3 : ℝ) / 2 - n) := by
  have h1 : δ ^ (-((3 : ℝ) / 2 + c)) ≤ (d / 4) ^ (-((3 : ℝ) / 2 + c)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (d / 4) ^ (-((3 : ℝ) / 2 + c)) = 4 ^ ((3 : ℝ) / 2 + c) * d ^ (-((3 : ℝ) / 2 + c)) := by
    rw [Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    field_simp
  rw [h2] at h1
  gcongr

private theorem real_near_large {δ r n c : ℝ} (hr : 0 < r) (hrδ : r < 3 * δ)
    (hc : 0 ≤ c) :
    δ ^ (-((3 : ℝ) / 2 + c)) * r ^ ((3 : ℝ) / 2 - n) ≤ 3 ^ ((3 : ℝ) / 2 + c) * r ^ (-(n + c)) := by
  have h1 : δ ^ (-((3 : ℝ) / 2 + c)) ≤ (r / 3) ^ (-((3 : ℝ) / 2 + c)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (r / 3) ^ (-((3 : ℝ) / 2 + c)) = 3 ^ ((3 : ℝ) / 2 + c) * r ^ (-((3 : ℝ) / 2 + c)) := by
    rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp
  rw [h2] at h1
  calc δ ^ (-((3 : ℝ) / 2 + c)) * r ^ ((3 : ℝ) / 2 - n) ≤
      3 ^ ((3 : ℝ) / 2 + c) * r ^ (-((3 : ℝ) / 2 + c)) * r ^ ((3 : ℝ) / 2 - n) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hr]; ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise majorant for the Schur integral in `x` (`0 ≤ c < 1`, `δ(y) > 0`): on
`|x − y| < 3δ(x)` one only has `δ(x) > max(|x − y|/3, δ(y)/4)`, hence the split at `|x − y| = δ(y)`;
on `|x − y| ≥ 3δ(x)` one has `|x − y| ≥ 3δ(y)/4`. -/
theorem kerBound_mul_rpow_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {y : E} (hy : 0 < bdist Ω y)
    (x : E) :
    ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * ENNReal.ofReal (bdist Ω x) ^ (-c) ≤
      (ball y (3 / 4 * bdist Ω y))ᶜ.indicator
          (fun x ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x +
        ENNReal.ofReal (4 ^ ((3 : ℝ) / 2 + c) * bdist Ω y ^ (-((3 : ℝ) / 2 + c))) *
          (ball y (bdist Ω y)).indicator (fun x ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) x +
        ENNReal.ofReal (3 ^ ((3 : ℝ) / 2 + c)) *
          (ball y (bdist Ω y))ᶜ.indicator (fun x ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x := by
  have key : ∀ T1 T2 T3 I : ℝ≥0∞, (I ≤ T1 ∨ I ≤ T2 ∨ I ≤ T3) → I ≤ T1 + T2 + T3 := by
    rintro T1 T2 T3 I (h | h | h)
    · exact h.trans (le_self_add.trans le_self_add)
    · exact h.trans (le_add_self.trans le_self_add)
    · exact h.trans le_add_self
  refine key _ _ _ _ ?_
  have hnat : finrank ℝ E ≤ 1 ∨ 2 ≤ finrank ℝ E := by omega
  rcases (bdist_nonneg Ω x).eq_or_lt with h0 | hδ
  · -- `δ(x) = 0`
    have hr : 0 < dist x y := by
      rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h | h
      · have := dist_eq_zero.1 h.symm
        subst this
        rw [← h0] at hy
        exact absurd hy (lt_irrefl _)
      · exact h
    have hfar : 3 * bdist Ω x ≤ dist x y := by rw [← h0]; linarith
    have hk : kerBound Ω x y = 0 := by
      simp only [kerBound, hfar, ↓reduceIte]
      rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    left
    rw [hk, mul_zero, zero_mul]
    exact bot_le
  · by_cases hfar : 3 * bdist Ω x ≤ dist x y
    · -- far branch
      have hr : 0 < dist x y := by linarith
      left
      have hxb : x ∈ (ball y (3 / 4 * bdist Ω y))ᶜ := by
        have := bdist_le_bdist_add_dist Ω x y
        simp only [mem_compl_iff, mem_ball, not_lt]
        linarith
      rw [Set.indicator_of_mem hxb, kerBound_eq_far hfar hr, edist_dist,
        ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_rpow_of_pos hδ,
        ENNReal.ofReal_rpow_of_pos hδ, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (real_far_ineq hδ hfar hc1)
    · -- near branch
      have hnear : dist x y < 3 * bdist Ω x := not_le.1 hfar
      rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h | hr
      · -- `x = y`
        have hxy := dist_eq_zero.1 h.symm
        subst hxy
        have hk : kerBound Ω x x = ENNReal.ofReal (bdist Ω x) ^ ((1 : ℝ) / 2) *
            edist x x ^ ((3 : ℝ) / 2 - finrank ℝ E) := by
          simp only [kerBound, hfar, ↓reduceIte]
        rcases hnat with hn1 | hn2
        · have hn1' : (finrank ℝ E : ℝ) ≤ 1 := by exact_mod_cast hn1
          left
          rw [hk, edist_self, ENNReal.zero_rpow_of_pos (by linarith), mul_zero, mul_zero,
            zero_mul]
          exact bot_le
        · have hn2' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn2
          right; left
          have hmem : x ∈ ball x (bdist Ω x) := mem_ball_self hy
          rw [Set.indicator_of_mem hmem, edist_self,
            ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top]
          · exact le_top
          · refine (ENNReal.ofReal_pos.2 ?_).ne'
            positivity
      · have hk := kerBound_eq_near hnear hr
        have hd4 : bdist Ω y < 4 * bdist Ω x := by
          have := bdist_le_bdist_add_dist Ω x y; linarith
        right
        have hI : ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
            ENNReal.ofReal (bdist Ω x) ^ (-c) = ENNReal.ofReal (bdist Ω x ^ (-((3 : ℝ) / 2 + c)) *
              dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) := by
          rw [hk, ENNReal.ofReal_rpow_of_pos hδ, ENNReal.ofReal_rpow_of_pos hδ,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            rpow_combo hδ]
        rw [hI]
        rcases lt_or_ge (dist x y) (bdist Ω y) with hrd | hrd
        · left
          have hmem : x ∈ ball y (bdist Ω y) := mem_ball.2 hrd
          rw [Set.indicator_of_mem hmem, edist_dist, ENNReal.ofReal_rpow_of_pos hr,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact real_near_small hy hr hd4 hc0
        · right
          have hmem : x ∈ (ball y (bdist Ω y))ᶜ := by
            simpa [mem_ball] using hrd
          rw [Set.indicator_of_mem hmem, edist_dist, ENNReal.ofReal_rpow_of_pos hr,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact real_near_large hr hnear hc0

/-- **Schur integral in `x`** (weights `δ(x)^{−c}`, `0 < c < 1`; no boundary estimate needed):
`∫_Ω δ(x)^{−2} kerBound(x, y) δ(x)^{−c} dx ≤ B δ(y)^{−c}`. -/
theorem exists_lintegral_kerBound_mul_rpow_le' [Nontrivial E] {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    ∃ B : ℝ, ∀ (Ω : Set E) (y : E), 0 < bdist Ω y →
      ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
          ENNReal.ofReal (bdist Ω x) ^ (-c) ≤
        ENNReal.ofReal B * ENNReal.ofReal (bdist Ω y) ^ (-c) := by
  have hσ := sphereArea_pos (E := E)
  refine ⟨sphereArea E * ((4 / 3 : ℝ) ^ c / c + 2 / 3 * (4 : ℝ) ^ ((3 : ℝ) / 2 + c) +
    (3 : ℝ) ^ ((3 : ℝ) / 2 + c) / c), fun Ω y hy => ?_⟩
  set d := bdist Ω y
  have hB1 : MeasurableSet (ball y (3 / 4 * d))ᶜ := measurableSet_ball.compl
  have hB2 : MeasurableSet (ball y d) := measurableSet_ball
  have hB3 : MeasurableSet (ball y d)ᶜ := measurableSet_ball.compl
  have m1 : Measurable ((ball y (3 / 4 * d))ᶜ.indicator
      (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c)))) :=
    (by fun_prop : Measurable (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c)))).indicator hB1
  have m2 : Measurable ((ball y d).indicator
      (fun x : E ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E))) :=
    (by fun_prop : Measurable (fun x : E ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E))).indicator hB2
  have m3 : Measurable ((ball y d)ᶜ.indicator
      (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c)))) :=
    (by fun_prop : Measurable (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c)))).indicator hB3
  have hdpos : 0 < d := hy
  -- the three integrals
  have I1 : ∫⁻ x, (ball y (3 / 4 * d))ᶜ.indicator
      (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x =
      ENNReal.ofReal (sphereArea E / c * (3 / 4 * d) ^ (-c)) := by
    rw [lintegral_indicator hB1]
    simp_rw [edist_comm _ y]
    rw [lintegral_compl_ball_edist_rpow y (by positivity) (by linarith)]
    congr 1
    rw [show (finrank ℝ E : ℝ) + c - finrank ℝ E = c by ring,
      show (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) + c) = -c by ring]
  have I3 : ∫⁻ x, (ball y d)ᶜ.indicator
      (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x =
      ENNReal.ofReal (sphereArea E / c * d ^ (-c)) := by
    rw [lintegral_indicator hB3]
    simp_rw [edist_comm _ y]
    rw [lintegral_compl_ball_edist_rpow y hdpos (by linarith)]
    congr 1
    rw [show (finrank ℝ E : ℝ) + c - finrank ℝ E = c by ring,
      show (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) + c) = -c by ring]
  have I2 : ∫⁻ x, (ball y d).indicator
      (fun x : E ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) x =
      ENNReal.ofReal (sphereArea E / (3 / 2) * d ^ ((3 : ℝ) / 2)) := by
    rw [lintegral_indicator hB2]
    simp_rw [edist_comm _ y]
    have := lintegral_ball_edist_rpow y (r := d) (s := (finrank ℝ E : ℝ) - 3 / 2) hdpos.le
      (by linarith)
    rw [show (3 : ℝ) / 2 - finrank ℝ E = -((finrank ℝ E : ℝ) - 3 / 2) by ring, this]
    congr 1
    rw [show (finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - 3 / 2) = 3 / 2 by ring]
  calc ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
        ENNReal.ofReal (bdist Ω x) ^ (-c)
      ≤ ∫⁻ x, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
        ENNReal.ofReal (bdist Ω x) ^ (-c) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, ((ball y (3 / 4 * d))ᶜ.indicator
          (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x +
        ENNReal.ofReal (4 ^ ((3 : ℝ) / 2 + c) * d ^ (-((3 : ℝ) / 2 + c))) *
          (ball y d).indicator (fun x : E ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) x +
        ENNReal.ofReal (3 ^ ((3 : ℝ) / 2 + c)) *
          (ball y d)ᶜ.indicator (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x) :=
        lintegral_mono fun x => kerBound_mul_rpow_le hc0.le hc1 hy x
    _ = _ := by
        have hm12 : Measurable (fun x : E ↦ (ball y (3 / 4 * d))ᶜ.indicator
            (fun x : E ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x +
            ENNReal.ofReal (4 ^ ((3 : ℝ) / 2 + c) * d ^ (-((3 : ℝ) / 2 + c))) *
              (ball y d).indicator (fun x : E ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) x) :=
          m1.add (m2.const_mul _)
        rw [lintegral_add_left hm12, lintegral_add_left m1,
          lintegral_const_mul _ m2, lintegral_const_mul _ m3, I1, I2, I3,
          ENNReal.ofReal_rpow_of_pos hdpos, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : (3 / 4 * d) ^ (-c) = (4 / 3 : ℝ) ^ c * d ^ (-c) := by
          rw [Real.mul_rpow (by norm_num) hdpos.le, Real.rpow_neg (by norm_num),
            ← Real.inv_rpow (by norm_num)]
          norm_num
        have e2 : d ^ (-((3 : ℝ) / 2 + c)) * d ^ ((3 : ℝ) / 2) = d ^ (-c) := by
          rw [← Real.rpow_add hdpos]; ring_nf
        rw [e1]
        linear_combination (4 ^ ((3 : ℝ) / 2 + c) * sphereArea E / (3 / 2)) * e2

end Kernel

end BrOC
