/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Theorem33
import BrunaOrtegaCerda.Disc.Projection

/-!
# Theorem 3.4 and the solution operator in `L^p` (M08)

See `blueprint/M08_Kernel.md` §8–§10 (paper p. 580).

Plain file: it imports `BrunaOrtegaCerda.Disc.Projection` (a plain file) for the weighted Schur
test `BrOC.Disc.schur_test_weighted`.

* `theorem3_4`: `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`, `1 < q < ∞`, for test functions `Φ`.  Instead of
  tubular coordinates, Hardy's inequality and the Calderón–Zygmund bound `‖∇²Φ‖_q ≲ ‖ΔΦ‖_q`
  (p. 580), we use `|Φ(x)| δ(x)^{−2} ≤ C ∫_Ω δ(x)^{−2} kerBound(x, y) |ΔΦ(y)| dy` and a **Schur test
  with weight `δ^{−a}`**, `a = 1/(q q')`, for the kernel `δ(x)^{−2} kerBound(x, y)`.
* The transposed Schur test gives `‖S f‖_p ≤ C ‖δ² f‖_p` for the solution operator `S f`
  (`p > 1`; `p = 1` is `IsReflection.memLp_one_solFun`), hence the statement of p. 580 "given `f`
  with `δ² f ∈ L^p(Ω)` there is `u ∈ L^p(Ω)` with `Δu = f` and `∫|u|^p ≤ M ∫ δ^{2p} |f|^p`"
  (`exists_solution_of_memLp`), without the duality argument.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## The Schur bounds for the kernel `δ(x)^{−2} kerBound(x, y)` -/

/-- Weighted Schur test on `Ω` with the weights `δ^{−1/(pq)}` (auxiliary, shared by the two
Schur bounds below). -/
private theorem schur_aux {Ω : Set E} (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {K : E → E → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {p q : ℝ} (hpq : p.HolderConjugate q) {A B : ℝ}
    (hA : ∀ x ∈ Ω, ∫⁻ y in Ω, K x y * ENNReal.ofReal (bdist Ω y) ^ (-(1 / p)) ≤
      ENNReal.ofReal A * ENNReal.ofReal (bdist Ω x) ^ (-(1 / p)))
    (hB : ∀ y ∈ Ω, ∫⁻ x in Ω, K x y * ENNReal.ofReal (bdist Ω x) ^ (-(1 / q)) ≤
      ENNReal.ofReal B * ENNReal.ofReal (bdist Ω y) ^ (-(1 / q)))
    {F : E → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict Ω)) :
    ∫⁻ x in Ω, (∫⁻ y in Ω, K x y * F y) ^ p ≤
      ENNReal.ofReal (max A 0 ^ (p / q) * max B 0) * ∫⁻ x in Ω, F x ^ p := by
  have hp0 : p ≠ 0 := hpq.ne_zero
  have hq0 : q ≠ 0 := hpq.symm.ne_zero
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  set h : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (bdist Ω x) ^ (-(1 / (p * q))) with hhdef
  have hh : Measurable h :=
    (ENNReal.measurable_ofReal.comp (measurable_bdist Ω)).pow_const _
  have hq' : ∀ x, h x ^ q = ENNReal.ofReal (bdist Ω x) ^ (-(1 / p)) := fun x ↦ by
    rw [hhdef]; simp only
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hp' : ∀ x, h x ^ p = ENNReal.ofReal (bdist Ω x) ^ (-(1 / q)) := fun x ↦ by
    rw [hhdef]; simp only
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hmem : ∀ x ∈ Ω, h x ≠ 0 ∧ h x ≠ ∞ := fun x hx ↦ by
    have := bdist_pos hΩo hne hx
    rw [hhdef]; simp only
    rw [ENNReal.ofReal_rpow_of_pos this]
    exact ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩
  have key := Disc.schur_test_weighted (ν := volume.restrict Ω) (k := K) hK hh
    (ae_restrict_of_forall_mem hΩm fun x hx ↦ (hmem x hx).1)
    (ae_restrict_of_forall_mem hΩm fun x hx ↦ (hmem x hx).2) hpq
    (A := ENNReal.ofReal (max A 0)) (B := ENNReal.ofReal (max B 0))
    (ae_restrict_of_forall_mem hΩm fun x hx ↦ by
      simp only [hq']
      exact (hA x hx).trans (by gcongr; exact le_max_left _ _))
    (ae_restrict_of_forall_mem hΩm fun y hy ↦ by
      simp only [hp']
      exact (hB y hy).trans (by gcongr; exact le_max_left _ _)) hF
  refine key.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _)
    (div_nonneg hpq.nonneg hpq.symm.nonneg)]

/-- **Schur bound** (weights `δ^{−a}`, `a = 1/(q q')`): the kernel `δ(x)^{−2} kerBound(x, y)` is
bounded on `L^q(Ω)`, `1 < q < ∞`. -/
theorem IsC2Domain.exists_lintegral_kerBound_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ F : E → ℝ≥0∞, AEMeasurable F (volume.restrict Ω) →
      ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * F y) ^ q ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, F x ^ q := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hpq := Real.HolderConjugate.conjExponent hq
  set q' := Real.conjExponent q
  have hb1 : 1 / q < 1 := by
    rw [div_lt_one hpq.pos]; exact hq
  have hc1 : 1 / q' < 1 := by
    rw [div_lt_one hpq.symm.pos]; exact hpq.symm.lt
  obtain ⟨A, hA⟩ := hΩ.exists_lintegral_kerBound_mul_rpow_le hn hpq.one_div_nonneg hb1
  obtain ⟨B, hB⟩ := exists_lintegral_kerBound_mul_rpow_le' (E := E) hpq.symm.one_div_pos hc1
  have hK : Measurable (Function.uncurry fun x y : E ↦
      ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y) :=
    (((ENNReal.measurable_ofReal.comp (measurable_bdist Ω)).pow_const _).comp
      measurable_fst).mul measurable_kerBound
  refine ⟨max A 0 ^ (q / q') * max B 0, fun F hF ↦ ?_⟩
  exact schur_aux hΩ.isOpen hΩ.ne_univ hK hpq hA
    (fun y hy ↦ hB Ω y (bdist_pos hΩ.isOpen hΩ.ne_univ hy)) hF

/-- **Transposed Schur bound**: the kernel `(y, x) ↦ δ(x)^{−2} kerBound(x, y)` is bounded on
`L^p(Ω)`, `1 < p < ∞` (same weight, exponents exchanged). -/
theorem IsC2Domain.exists_lintegral_kerBound_rpow_le' (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {p : ℝ} (hp : 1 < p) :
    ∃ M : ℝ, ∀ G : E → ℝ≥0∞, AEMeasurable G (volume.restrict Ω) →
      ∫⁻ y in Ω, (∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) ^ p ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, G x ^ p := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hpq := Real.HolderConjugate.conjExponent hp
  set p' := Real.conjExponent p
  have hb1 : 1 / p' < 1 := by
    rw [div_lt_one hpq.symm.pos]; exact hpq.symm.lt
  have hc1 : 1 / p < 1 := by
    rw [div_lt_one hpq.pos]; exact hp
  obtain ⟨A, hA⟩ := hΩ.exists_lintegral_kerBound_mul_rpow_le hn hpq.symm.one_div_nonneg hb1
  obtain ⟨B, hB⟩ := exists_lintegral_kerBound_mul_rpow_le' (E := E) hpq.one_div_pos hc1
  have hK : Measurable (Function.uncurry fun y x : E ↦
      ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y) := by
    have h1 : Measurable fun q : E × E ↦ ENNReal.ofReal (bdist Ω q.2) ^ (-2 : ℝ) :=
      ((ENNReal.measurable_ofReal.comp (measurable_bdist Ω)).pow_const _).comp measurable_snd
    have h2 : Measurable fun q : E × E ↦ kerBound Ω q.2 q.1 := by
      have h := Measurable.comp (g := Function.uncurry (kerBound (E := E) Ω)) (f := Prod.swap)
        measurable_kerBound measurable_swap
      exact h
    have e : (Function.uncurry fun y x : E ↦
        ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y) = fun q : E × E ↦
        ENNReal.ofReal (bdist Ω q.2) ^ (-2 : ℝ) * kerBound Ω q.2 q.1 := funext fun q ↦ rfl
    rw [e]
    exact h1.mul h2
  refine ⟨max B 0 ^ (p / p') * max A 0, fun G hG ↦ ?_⟩
  exact schur_aux (K := fun y x : E ↦ ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y)
    hΩ.isOpen hΩ.ne_univ hK hpq
    (fun y hy ↦ hB Ω y (bdist_pos hΩ.isOpen hΩ.ne_univ hy)) hA hG

/-! ## Theorem 3.4 -/

/-- Pointwise domination: `|Φ(x)| δ(x)^{−2} ≤ C ∫_Ω δ(x)^{−2} kerBound(x, y) |ΔΦ(y)| dy`. -/
theorem IsReflection.exists_abs_mul_rpow_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ x ∈ Ω,
      ENNReal.ofReal (|Φ x| * bdist Ω x ^ (-2 : ℝ)) ≤
        ENNReal.ofReal C *
          ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * ‖Δ Φ y‖ₑ := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C, -, hC⟩ := hz.exists_abs_reflKernel_le hn hΩ
  refine ⟨C, fun Φ hΦ x hx ↦ ?_⟩
  have hδ := bdist_pos hΩ.isOpen hΩ.ne_univ hx
  have h1 := hz.ofReal_abs_le_lintegral hΩ hΦ hx
  have h2 : ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ ≤
      ENNReal.ofReal C * ∫⁻ y in Ω, kerBound Ω x y * ‖Δ Φ y‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy ↦ ?_
    rw [← mul_assoc]
    gcongr
    exact hC x hx y hy
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_rpow_of_pos hδ]
  calc ENNReal.ofReal |Φ x| * ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ)
      ≤ (ENNReal.ofReal C * ∫⁻ y in Ω, kerBound Ω x y * ‖Δ Φ y‖ₑ) *
        ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) := by gcongr; exact h1.trans h2
    _ = ENNReal.ofReal C * ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) *
          kerBound Ω x y * ‖Δ Φ y‖ₑ := by
        have hne : ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) ≠ ⊤ := by
          rw [ENNReal.ofReal_rpow_of_pos hδ]; exact ENNReal.ofReal_ne_top
        simp_rw [mul_assoc]
        rw [lintegral_const_mul' _ _ hne]
        ring

/-- **Theorem 3.4** (p. 580). For `1 < q < ∞` there is `M` (depending on `q` and `Ω`) such that
every test function `Φ` on `Ω` satisfies `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`. -/
theorem theorem3_4 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ →
      ∫⁻ x in Ω, ENNReal.ofReal (|Φ x| ^ q * bdist Ω x ^ (-2 * q)) ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, ENNReal.ofReal (|Δ Φ x| ^ q) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨R₁, z, hz⟩ := hΩ.exists_isReflection
  obtain ⟨C, hC⟩ := hz.exists_abs_mul_rpow_le hn hΩ
  obtain ⟨M₀, hM₀⟩ := hΩ.exists_lintegral_kerBound_rpow_le hn hq
  have hq0 : 0 ≤ q := by linarith
  refine ⟨max C 0 ^ q * max M₀ 0, fun Φ hΦ ↦ ?_⟩
  have hΔc : Continuous (Δ Φ) := (hΦ.laplacian.contDiff (k := 0)).continuous
  have hFm : Measurable fun y ↦ ‖Δ Φ y‖ₑ := hΔc.measurable.eNorm
  have hpt : ∀ x ∈ Ω, ENNReal.ofReal (|Φ x| ^ q * bdist Ω x ^ (-2 * q)) ≤
      ENNReal.ofReal (max C 0) ^ q * (∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) *
        kerBound Ω x y * ‖Δ Φ y‖ₑ) ^ q := by
    intro x hx
    have hδ := bdist_pos hΩ.isOpen hΩ.ne_univ hx
    have e : |Φ x| ^ q * bdist Ω x ^ (-2 * q) = (|Φ x| * bdist Ω x ^ (-2 : ℝ)) ^ q := by
      rw [Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul hδ.le]
    rw [e, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
      ← ENNReal.mul_rpow_of_nonneg _ _ hq0]
    refine ENNReal.rpow_le_rpow ?_ hq0
    exact (hC Φ hΦ x hx).trans (by gcongr; exact le_max_left _ _)
  calc ∫⁻ x in Ω, ENNReal.ofReal (|Φ x| ^ q * bdist Ω x ^ (-2 * q))
      ≤ ∫⁻ x in Ω, ENNReal.ofReal (max C 0) ^ q * (∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^
        (-2 : ℝ) * kerBound Ω x y * ‖Δ Φ y‖ₑ) ^ q :=
        setLIntegral_mono' hΩ.isOpen.measurableSet hpt
    _ = ENNReal.ofReal (max C 0) ^ q * ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^
        (-2 : ℝ) * kerBound Ω x y * ‖Δ Φ y‖ₑ) ^ q :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (max C 0) ^ q * (ENNReal.ofReal M₀ * ∫⁻ x in Ω, ‖Δ Φ x‖ₑ ^ q) := by
        gcongr
        exact hM₀ _ hFm.aemeasurable
    _ ≤ ENNReal.ofReal (max C 0) ^ q * (ENNReal.ofReal (max M₀ 0) *
          ∫⁻ x in Ω, ENNReal.ofReal (|Δ Φ x| ^ q)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_of_eq (by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0])
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _)
          hq0, mul_assoc]

/-! ## The solution operator in `L^p` -/

/-- `‖S f‖_p ≤ C ‖δ² f‖_p` for `1 < p < ∞` (transposed Schur bound). -/
theorem IsReflection.exists_lintegral_enorm_solFun_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ f : E → ℝ, AEStronglyMeasurable f (volume.restrict Ω) →
      ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C_k, -, hCk⟩ := hz.exists_abs_reflKernel_le hn hΩ
  obtain ⟨M₁, hM₁⟩ := hΩ.exists_lintegral_kerBound_rpow_le' hn hp
  have hp0 : 0 ≤ p := by linarith
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  refine ⟨max C_k 0 ^ p * max M₁ 0, fun f hf ↦ ?_⟩
  set G : E → ℝ≥0∞ := fun x ↦ ‖bdist Ω x ^ 2 * f x‖ₑ with hG
  have hGm : AEMeasurable G (volume.restrict Ω) :=
    ((((measurable_bdist Ω).pow_const 2).aestronglyMeasurable).mul hf).eNorm
  have hfG : ∀ x ∈ Ω, ‖f x‖ₑ = ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * G x := by
    intro x hx
    have hδ := bdist_pos hΩ.isOpen hΩ.ne_univ hx
    have hnn : |bdist Ω x ^ 2| = bdist Ω x ^ 2 := abs_of_nonneg (by positivity)
    simp only [hG]
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (bdist Ω x ^ 2), hnn, ← mul_assoc,
      ENNReal.ofReal_rpow_of_pos hδ, ← ENNReal.ofReal_mul (by positivity)]
    have : bdist Ω x ^ (-2 : ℝ) * bdist Ω x ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hδ]; norm_num
    rw [this]; simp
  have hpt : ∀ y ∈ Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p ≤ ENNReal.ofReal (max C_k 0) ^ p *
      (∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) ^ p := by
    intro y hy
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine ENNReal.rpow_le_rpow ?_ hp0
    calc ‖solFun Ω R₁ z f y‖ₑ ≤ ∫⁻ x in Ω, ‖reflKernel Ω R₁ z x y * f x‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (max C_k 0) *
            (ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) := by
          refine setLIntegral_mono' hΩm fun x hx ↦ ?_
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, hfG x hx]
          have := hCk x hx y hy
          calc ENNReal.ofReal |reflKernel Ω R₁ z x y| *
                (ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * G x)
              ≤ (ENNReal.ofReal (max C_k 0) * kerBound Ω x y) *
                (ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * G x) := by
                gcongr
                exact this.trans (by gcongr; exact le_max_left _ _)
            _ = _ := by ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p
      ≤ ∫⁻ y in Ω, ENNReal.ofReal (max C_k 0) ^ p *
        (∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) ^ p :=
        setLIntegral_mono' hΩm hpt
    _ = ENNReal.ofReal (max C_k 0) ^ p * ∫⁻ y in Ω,
        (∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) ^ p :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (max C_k 0) ^ p * (ENNReal.ofReal M₁ * ∫⁻ x in Ω, G x ^ p) := by
        gcongr
        exact hM₁ G hGm
    _ ≤ ENNReal.ofReal (max C_k 0) ^ p * (ENNReal.ofReal (max M₁ 0) * ∫⁻ x in Ω, G x ^ p) := by
        gcongr
        exact le_max_left _ _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _)
          hp0, mul_assoc]

/-- `S f ∈ L^p(Ω)` with `‖S f‖_p ≤ C ‖δ² f‖_p`, `1 ≤ p < ∞`. -/
theorem IsReflection.memLp_solFun (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ f : E → ℝ,
      MemLp (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) →
        MemLp (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ∧
          eLpNorm (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            ENNReal.ofReal C *
              eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  rcases hp.eq_or_lt with h1 | h1
  · subst h1
    obtain ⟨C, hC⟩ := hz.memLp_one_solFun hn hΩ
    refine ⟨C, fun f hf ↦ ?_⟩
    simpa using hC f (by simpa using hf)
  · obtain ⟨C₀, hC₀⟩ := hz.exists_lintegral_enorm_solFun_rpow_le hn hΩ h1
    refine ⟨max C₀ 0 ^ (1 / p), fun f hf ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hP0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
    have hPt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
      aestronglyMeasurable_of_bdist_sq_mul hΩ.isOpen hΩ.ne_univ hf.aestronglyMeasurable
    have hSm := hz.aestronglyMeasurable_solFun hfm
    have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hP0 hPt hf.eLpNorm_lt_top
    rw [hPr] at hfin
    have hS := hC₀ f hfm
    have hSfin : ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p < ⊤ :=
      lt_of_le_of_lt hS (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    have hmem : MemLp (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (memLp_iff_eLpNorm_of_ne_zero hP0).2
        ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hP0 hPt hSm).2 (by rwa [hPr]))
    refine ⟨hmem, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hSm, hPr,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hf.aestronglyMeasurable, hPr]
    have h1p : 0 ≤ 1 / p := by positivity
    calc (∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal C₀ * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hS h1p
      _ = ENNReal.ofReal C₀ ^ (1 / p) * (∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ h1p
      _ ≤ ENNReal.ofReal (max C₀ 0 ^ (1 / p)) * (∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p) ^
            (1 / p) := by
          gcongr
          rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) h1p]
          gcongr
          exact le_max_left _ _

/-- **The `L^p` solution of `Δu = f`** (p. 580: "given a function `f` (`= R(μ)`) with
`δ² f ∈ L^p(Ω)` there is `u ∈ L^p(Ω)` such that `Δu = f` in the distribution sense, with
`∫_Ω |u|^p ≤ M ∫_Ω δ^{2p} |f|^p`"), `1 ≤ p < ∞`; here `u = S f`. -/
theorem exists_solution_of_memLp (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ M : ℝ, ∀ f : E → ℝ,
      MemLp (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) →
        ∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
          (∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∫ y, u y * Δ Φ y = ∫ x in Ω, f x * Φ x) ∧
          ∫⁻ y in Ω, ‖u y‖ₑ ^ p ≤ ENNReal.ofReal M * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨R₁, z, hz⟩ := hΩ.exists_isReflection
  obtain ⟨C, hC⟩ := hz.memLp_solFun hn hΩ hp
  have hp0 : 0 < p := by linarith
  have hP0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hPt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨max C 0 ^ p, fun f hf ↦ ⟨solFun Ω R₁ z f, ?_⟩⟩
  obtain ⟨hmem, hnorm⟩ := hC f hf
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_of_bdist_sq_mul hΩ.isOpen hΩ.ne_univ hf.aestronglyMeasurable
  have hSm := hz.aestronglyMeasurable_solFun hfm
  refine ⟨hmem, fun Φ hΦ ↦ ?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
    have hint : IntegrableOn (fun x ↦ bdist Ω x ^ 2 * f x) Ω :=
      hf.integrable (by simpa using hp)
    exact hz.integral_solFun_mul_laplacian hn hΩ hint hΦ
  · have e : ∀ {g : E → ℝ}, AEStronglyMeasurable g (volume.restrict Ω) →
        ∫⁻ y in Ω, ‖g y‖ₑ ^ p = eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ^ p := by
      intro g hg
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hg, hPr, ← ENNReal.rpow_mul,
        one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    rw [e hSm, e hf.aestronglyMeasurable]
    calc eLpNorm (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ^ p
        ≤ (ENNReal.ofReal C * eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p)
          (volume.restrict Ω)) ^ p := ENNReal.rpow_le_rpow hnorm hp0.le
      _ ≤ (ENNReal.ofReal (max C 0) * eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p)
          (volume.restrict Ω)) ^ p := by
          gcongr
          exact le_max_left _ _
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp0.le]

end BrOC
