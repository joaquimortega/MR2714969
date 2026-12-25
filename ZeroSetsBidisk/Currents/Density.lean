/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Currents.TestFunctions

/-!
# The coefficients of a positive current are measures

The coefficients of a closed positive `(1,1)`-current `Θ` on the bidisc are `θ_jk = H_jk σ`, where
`σ` is a positive measure, locally finite on the bidisc, and `H` is a measurable field of positive
semidefinite Hermitian matrices with entries bounded by `1` (`ZB.IsDensity`,
`ZB.ClosedPositiveCurrent.exists_density`). Closedness is not used here.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter
open scoped Topology ComplexConjugate Distributions ComplexOrder

namespace ZB

/-- A measure that lives on the bidisc and is finite on its compact subsets is σ-finite. -/
theorem sigmaFinite_of_lt_top {σ : Measure (ℂ × ℂ)} (h0 : σ (bidisc : Set (ℂ × ℂ))ᶜ = 0)
    (h : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ⊤) : SigmaFinite σ := by
  obtain ⟨L, hL, hLΩ⟩ : IsSigmaCompact ((bidisc : Opens (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
    have : LocallyCompactSpace bidisc := bidisc.isOpen.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstanceAs (SigmaCompactSpace bidisc))
  refine ⟨⟨⟨fun n ↦ L n ∪ (bidisc : Set (ℂ × ℂ))ᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · refine (measure_union_le _ _).trans_lt ?_
    rw [h0, add_zero]
    exact h _ (hLΩ ▸ subset_iUnion L n) (hL n)
  · rw [← iUnion_union, hLΩ, union_compl_self]

namespace ClosedPositiveCurrent

variable (Θ : ClosedPositiveCurrent)

/-- The functional `∑ ξ_j ξ̄_k θ_jk`. -/
def quadForm (ξ : Fin 2 → ℂ) : 𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ :=
  ∑ j, ∑ k, (ξ j * conj (ξ k)) • Θ.coeff j k

theorem quadForm_apply (ξ : Fin 2 → ℂ) (φ : 𝓓(bidisc, ℂ)) :
    Θ.quadForm ξ φ = ∑ j, ∑ k, ξ j * conj (ξ k) * Θ.coeff j k φ := by
  simp [quadForm, Fin.sum_univ_two]

/-- The positive measures `∑ ξ_j ξ̄_k θ_jk`. -/
theorem exists_measure_quadForm (ξ : Fin 2 → ℂ) : ∃ μ : Measure (ℂ × ℂ),
    μ (bidisc : Set (ℂ × ℂ))ᶜ = 0 ∧ (∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → μ K < ⊤) ∧
      ∀ φ : 𝓓(bidisc, ℂ), Θ.quadForm ξ φ = ∫ z, φ z ∂μ :=
  exists_measure_of_nonneg _ fun φ hφ ↦ by
    rw [quadForm_apply]
    exact Θ.nonneg φ hφ ξ

theorem quadForm_add_perp (ξ : Fin 2 → ℂ) (φ : 𝓓(bidisc, ℂ)) :
    Θ.quadForm ξ φ + Θ.quadForm ![-conj (ξ 1), conj (ξ 0)] φ =
      ((‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 : ℝ) : ℂ) * (Θ.quadForm ![1, 0] φ + Θ.quadForm ![0, 1] φ) := by
  simp only [quadForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_neg, map_one, map_zero, starRingEnd_self_apply, Complex.ofReal_add,
    Complex.ofReal_pow, ← Complex.mul_conj']
  ring

end ClosedPositiveCurrent

/-- The integral of a complex test function determines the measure (complex version of
`measure_eq_of_forall_testFunction`). -/
theorem measure_eq_of_forall_testFunction_complex {μ ν : Measure (ℂ × ℂ)}
    (hμ : μ (bidisc : Set (ℂ × ℂ))ᶜ = 0) (hν : ν (bidisc : Set (ℂ × ℂ))ᶜ = 0)
    (hμ' : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → μ K < ⊤)
    (hν' : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → ν K < ⊤)
    (h : ∀ φ : 𝓓(bidisc, ℂ), ∫ z, φ z ∂μ = ∫ z, φ z ∂ν) : μ = ν :=
  measure_eq_of_forall_testFunction hμ hν hμ' hν' fun φ _ ↦ by
    have := h (ofRealTest φ)
    simp only [ofRealTest_apply, integral_complex_ofReal] at this
    exact_mod_cast this

/-- The data of the construction: a measure `σ` and nonnegative densities `d ξ` with
`∑ ξ_j ξ̄_k θ_jk = d ξ σ`. -/
theorem exists_quadForm_density (Θ : ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (d : (Fin 2 → ℂ) → ℂ × ℂ → ℝ),
      σ (bidisc : Set (ℂ × ℂ))ᶜ = 0 ∧ (∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ⊤) ∧
      (∀ ξ, Measurable (d ξ)) ∧ (∀ ξ z, 0 ≤ d ξ z) ∧
      (∀ ξ, LocallyIntegrableOn (d ξ) bidisc σ) ∧
      (∀ᵐ z ∂σ, d ![1, 0] z ≤ 1 ∧ d ![0, 1] z ≤ 1) ∧
      ∀ ξ φ, Θ.quadForm ξ φ = ∫ z, φ z * d ξ z ∂σ := by
  choose μ hμ0 hμK hμ using Θ.exists_measure_quadForm
  let σ := μ ![1, 0] + μ ![0, 1]
  have hσ0 : σ (bidisc : Set (ℂ × ℂ))ᶜ = 0 := by simp [σ, hμ0]
  have hσK : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ⊤ := fun K h hK ↦ by
    simpa [σ] using ⟨hμK _ K h hK, hμK _ K h hK⟩
  have hμs : ∀ ξ, SigmaFinite (μ ξ) := fun ξ ↦ sigmaFinite_of_lt_top (hμ0 ξ) (hμK ξ)
  have hσs : SigmaFinite σ := sigmaFinite_of_lt_top hσ0 hσK
  have hac : ∀ ξ, μ ξ ≪ σ := fun ξ ↦ by
    have hc : μ ξ + μ ![-conj (ξ 1), conj (ξ 0)] =
        ENNReal.ofReal (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) • σ := by
      refine measure_eq_of_forall_testFunction_complex (by simp [hμ0]) (by simp [hσ0])
        (fun K h hK ↦ by simpa using ⟨hμK _ K h hK, hμK _ K h hK⟩)
        (fun K h hK ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hσK K h hK)) fun φ ↦ ?_
      have hi := fun ξ ↦ integrable_testFunction (hμK ξ) φ
      rw [integral_smul_measure, integral_add_measure (hi _) (hi _),
        integral_add_measure (hi _) (hi _), ← hμ, ← hμ, ← hμ, ← hμ, Θ.quadForm_add_perp ξ φ,
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have h1 : μ ξ ≤ ENNReal.ofReal (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) • σ := hc ▸ Measure.le_add_right le_rfl
    exact h1.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  refine ⟨σ, fun ξ z ↦ ((μ ξ).rnDeriv σ z).toReal, hσ0, hσK,
    fun ξ ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal, fun ξ z ↦ ENNReal.toReal_nonneg,
    fun ξ ↦ ?_, ?_, fun ξ φ ↦ ?_⟩
  · refine (locallyIntegrableOn_iff bidisc.isOpen.isLocallyClosed).2 fun K hK hKc ↦ ?_
    refine integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    exact ((Measure.setLIntegral_rnDeriv_le K).trans_lt (hμK ξ K hK hKc)).ne
  · have h1 := Measure.rnDeriv_le_one_of_le (μ := μ ![1, 0]) (ν := σ) (Measure.le_add_right le_rfl)
    have h2 := Measure.rnDeriv_le_one_of_le (μ := μ ![0, 1]) (ν := σ) (Measure.le_add_left le_rfl)
    filter_upwards [h1, h2] with z h1 h2
    exact ⟨ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1),
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)⟩
  · rw [hμ, ← integral_rnDeriv_smul (hac ξ)]
    simp only [Complex.real_smul, mul_comm]

/-- The matrix with entries `G₀₀ = a`, `G₁₁ = b`, `G₀₁ = c`, `G₁₀ = c̄`. -/
def hermMatrix (a b : ℝ) (c : ℂ) (j k : Fin 2) : ℂ :=
  if j = 0 then if k = 0 then a else c else if k = 0 then conj c else b

/-- Positivity of the quadratic form of `hermMatrix` for all `ξ` gives `|c|² ≤ a b`. -/
theorem norm_sq_le_of_hermMatrix {a b : ℝ} {c : ℂ}
    (h : ∀ ξ : Fin 2 → ℂ, 0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * hermMatrix a b c j k) :
    ‖c‖ ^ 2 ≤ a * b := by
  have h1 : ∀ t : ℝ, 0 ≤ ‖c‖ ^ 2 * a * (t * t) + (-(2 * ‖c‖ ^ 2)) * t + b := fun t ↦ by
    have := h ![-(t * conj c), 1]
    simp only [hermMatrix, Fin.sum_univ_two] at this
    have h2 : ((‖c‖ ^ 2 * a * (t * t) + (-(2 * ‖c‖ ^ 2)) * t + b : ℝ) : ℂ) =
      -(t * conj c) * conj (-(t * conj c)) * a + -(t * conj c) * conj 1 * c +
        (1 * conj (-(t * conj c)) * conj c + 1 * conj 1 * b) := by
      push_cast
      rw [← Complex.mul_conj']
      simp
      ring
    rw [← Complex.zero_le_real, h2]
    simpa using this
  have hd := discrim_le_zero h1
  have h0 := h ![1, 0]
  have hb := h1 0
  have ha : 0 ≤ a := by simpa [hermMatrix, Fin.sum_univ_two] using h0
  simp only [discrim] at hd
  by_cases hc : ‖c‖ ^ 2 = 0
  · rw [hc]
    exact mul_nonneg ha (by simpa using hb)
  · have : 0 < ‖c‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hc)
    nlinarith

/-- The off-diagonal density obtained by polarization. -/
def polar (d : (Fin 2 → ℂ) → ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℂ :=
  ((d ![1, 1] z - d ![1, 0] z - d ![0, 1] z : ℝ) +
    Complex.I * (d ![1, Complex.I] z - d ![1, 0] z - d ![0, 1] z : ℝ)) / 2

theorem integral_polarization {σ : Measure (ℂ × ℂ)} {d : (Fin 2 → ℂ) → ℂ × ℂ → ℝ}
    {φ : ℂ × ℂ → ℂ} (hi : ∀ ξ, Integrable (fun z ↦ φ z * d ξ z) σ) (c : ℂ) :
    ∫ z, φ z * (((d ![1, 1] z - d ![1, 0] z - d ![0, 1] z : ℝ) +
      c * (d ![1, Complex.I] z - d ![1, 0] z - d ![0, 1] z : ℝ)) / 2) ∂σ =
      ((∫ z, φ z * d ![1, 1] z ∂σ - ∫ z, φ z * d ![1, 0] z ∂σ - ∫ z, φ z * d ![0, 1] z ∂σ) +
        c * (∫ z, φ z * d ![1, Complex.I] z ∂σ - ∫ z, φ z * d ![1, 0] z ∂σ -
          ∫ z, φ z * d ![0, 1] z ∂σ)) / 2 := by
  have h3 : ∀ ξ, Integrable (fun z ↦ φ z * d ξ z - φ z * d ![1, 0] z - φ z * d ![0, 1] z) σ :=
    fun ξ ↦ ((hi _).sub (hi _)).sub (hi _)
  have h : ∀ ξ, ∫ z, φ z * d ξ z ∂σ - ∫ z, φ z * d ![1, 0] z ∂σ - ∫ z, φ z * d ![0, 1] z ∂σ =
      ∫ z, (φ z * d ξ z - φ z * d ![1, 0] z - φ z * d ![0, 1] z) ∂σ := fun ξ ↦ by
    rw [integral_sub (f := fun z ↦ φ z * d ξ z - φ z * d ![1, 0] z) ((hi _).sub (hi _)) (hi _),
      integral_sub (hi _) (hi _)]
  rw [h, h, ← integral_const_mul, ← integral_add (h3 _) ((h3 _).const_mul c), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  push_cast
  ring

theorem coeff_eq_of_quadForm_density {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
    {d : (Fin 2 → ℂ) → ℂ × ℂ → ℝ} (hi : ∀ ξ (φ : 𝓓(bidisc, ℂ)), Integrable (fun z ↦ φ z * d ξ z) σ)
    (h : ∀ ξ φ, Θ.quadForm ξ φ = ∫ z, φ z * d ξ z ∂σ) (j k : Fin 2) (φ : 𝓓(bidisc, ℂ)) :
    Θ.coeff j k φ = ∫ z, φ z * hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k ∂σ := by
  have h10 := h ![1, 0] φ
  have h01 := h ![0, 1] φ
  have h11 := h ![1, 1] φ
  have h1I := h ![1, Complex.I] φ
  simp only [Θ.quadForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, map_zero, Complex.conj_I] at h10 h01 h11 h1I
  fin_cases j <;> fin_cases k
  · simpa [hermMatrix] using h10
  · have := integral_polarization (fun ξ ↦ hi ξ φ) Complex.I
    simp only [hermMatrix, polar] at this ⊢
    simp only [Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false]
    rw [this, ← h10, ← h01, ← h11, ← h1I]
    linear_combination (1 / 2 * (Θ.coeff 0 1 φ - Θ.coeff 1 0 φ) +
      Complex.I / 2 * Θ.coeff 1 1 φ) * Complex.I_sq
  · have := integral_polarization (fun ξ ↦ hi ξ φ) (-Complex.I)
    simp only [hermMatrix, polar] at this ⊢
    simp only [Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false, map_div₀, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [this, ← h10, ← h01, ← h11, ← h1I]
    linear_combination (1 / 2 * (Θ.coeff 1 0 φ - Θ.coeff 0 1 φ) -
      Complex.I / 2 * Θ.coeff 1 1 φ) * Complex.I_sq
  · simpa [hermMatrix] using h01

theorem locallyIntegrableOn_ofReal {σ : Measure (ℂ × ℂ)} {f : ℂ × ℂ → ℝ}
    (hf : LocallyIntegrableOn f bidisc σ) : LocallyIntegrableOn (fun z ↦ (f z : ℂ)) bidisc σ :=
  fun x hx ↦ by
    obtain ⟨s, hs, h⟩ := hf x hx
    exact ⟨s, hs, h.ofReal⟩

theorem locallyIntegrableOn_hermMatrix {σ : Measure (ℂ × ℂ)} {d : (Fin 2 → ℂ) → ℂ × ℂ → ℝ}
    (hd : ∀ ξ, LocallyIntegrableOn (d ξ) bidisc σ) (j k : Fin 2) : LocallyIntegrableOn
      (fun z ↦ hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k) bidisc σ := by
  have hc : ∀ (c : ℂ) {f : ℂ × ℂ → ℂ}, LocallyIntegrableOn f bidisc σ →
      LocallyIntegrableOn (fun z ↦ c * f z) bidisc σ := fun c f hf x hx ↦ by
    obtain ⟨s, hs, h⟩ := hf x hx
    exact ⟨s, hs, h.const_mul c⟩
  have hp : ∀ c : ℂ, LocallyIntegrableOn (fun z ↦ 1 / 2 * (((d ![1, 1] z - d ![1, 0] z -
      d ![0, 1] z : ℝ) : ℂ) + c * (d ![1, Complex.I] z - d ![1, 0] z - d ![0, 1] z : ℝ)))
      bidisc σ := fun c ↦
    hc _ ((locallyIntegrableOn_ofReal (((hd _).sub (hd _)).sub (hd _))).add
      (hc c (locallyIntegrableOn_ofReal (((hd _).sub (hd _)).sub (hd _)))))
  fin_cases j <;> fin_cases k
  · exact locallyIntegrableOn_ofReal (hd _)
  · convert hp Complex.I using 2 with z
    simp only [hermMatrix, polar, Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false]
    ring
  · convert hp (-Complex.I) using 2 with z
    simp only [hermMatrix, polar, Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false,
      map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  · exact locallyIntegrableOn_ofReal (hd _)

theorem integrable_mul_of_locallyIntegrableOn {σ : Measure (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hf : LocallyIntegrableOn f bidisc σ) (φ : 𝓓(bidisc, ℂ)) :
    Integrable (fun z ↦ φ z * f z) σ := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun z hz ↦
    subset_tsupport φ (left_ne_zero_of_mul hz)).1 ?_
  exact (hf.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport).bdd_mul
    φ.continuous.aestronglyMeasurable (Eventually.of_forall hM)

/-- The quadratic form of the matrix of densities is `d ξ`, for each `ξ` almost everywhere. -/
theorem ae_sum_hermMatrix_eq {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
    {d : (Fin 2 → ℂ) → ℂ × ℂ → ℝ} (hσ : σ (bidisc : Set (ℂ × ℂ))ᶜ = 0)
    (hd : ∀ ξ, LocallyIntegrableOn (d ξ) bidisc σ)
    (h : ∀ ξ φ, Θ.quadForm ξ φ = ∫ z, φ z * d ξ z ∂σ) (ξ : Fin 2 → ℂ) :
    ∀ᵐ z ∂σ, ∑ j, ∑ k, ξ j * conj (ξ k) *
      hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k = d ξ z := by
  have hH := locallyIntegrableOn_hermMatrix hd
  have hi : ∀ ξ (φ : 𝓓(bidisc, ℂ)), Integrable (fun z ↦ φ z * d ξ z) σ := fun ξ φ ↦
    integrable_mul_of_locallyIntegrableOn (locallyIntegrableOn_ofReal (hd ξ)) φ
  have hF : LocallyIntegrableOn (fun z ↦ ∑ j, ∑ k, ξ j * conj (ξ k) *
      hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k - d ξ z) bidisc σ := fun x hx ↦ by
    have h1 : ∀ j k, IntegrableAtFilter (fun z ↦ ξ j * conj (ξ k) *
        hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k) (𝓝[bidisc] x) σ := fun j k ↦ by
      obtain ⟨s, hs, h⟩ := hH j k x hx
      exact ⟨s, hs, h.const_mul _⟩
    simp only [Fin.sum_univ_two]
    exact (((h1 0 0).add (h1 0 1)).add ((h1 1 0).add (h1 1 1))).sub
      (locallyIntegrableOn_ofReal (hd ξ) x hx)
  have h0 := bidisc.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF fun g hg hgc hgs ↦ by
    let φ : 𝓓(bidisc, ℂ) := ofRealTest ⟨g, hg, hgc, hgs⟩
    have hφ : ∀ z, φ z = g z := fun z ↦ by simp [φ]
    have hij : ∀ j k, Integrable (fun z ↦ ξ j * conj (ξ k) *
        (φ z * hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k)) σ := fun j k ↦
      (integrable_mul_of_locallyIntegrableOn (hH j k) φ).const_mul _
    have h1 : ∑ j, ∑ k, ξ j * conj (ξ k) * Θ.coeff j k φ - ∫ z, φ z * d ξ z ∂σ = 0 := by
      rw [← h, Θ.quadForm_apply, sub_self]
    simp only [coeff_eq_of_quadForm_density hi h, ← integral_const_mul] at h1
    simp only [← integral_finsetSum _ fun k _ ↦ hij _ k] at h1
    rw [← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hij j k,
      ← integral_sub (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hij j k)
      (hi ξ φ)] at h1
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [Complex.real_smul, ← hφ, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  filter_upwards [h0, (show ∀ᵐ z ∂σ, z ∈ bidisc from hσ)] with z hz hzb
  exact sub_eq_zero.1 (hz hzb)

/-- **The coefficients of a closed positive current are measures.** -/
theorem ClosedPositiveCurrent.exists_density (Θ : ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), IsDensity Θ σ H := by
  obtain ⟨σ, d, hσ0, hσK, hdm, hd0, hdi, hd1, hd⟩ := exists_quadForm_density Θ
  have hcoeff := coeff_eq_of_quadForm_density
    (fun ξ φ ↦ integrable_mul_of_locallyIntegrableOn (locallyIntegrableOn_ofReal (hdi ξ)) φ) hd
  let G : Fin 2 → Fin 2 → ℂ × ℂ → ℂ := fun j k z ↦
    hermMatrix (d ![1, 0] z) (d ![0, 1] z) (polar d z) j k
  have hGm : ∀ j k, Measurable (G j k) := fun j k ↦ by
    have hpm : Measurable (polar d) := by
      have := hdm ![1, 0]; have := hdm ![0, 1]; have := hdm ![1, 1]; have := hdm ![1, Complex.I]
      unfold polar
      fun_prop
    fin_cases j <;> fin_cases k
    · exact Complex.measurable_ofReal.comp (hdm _)
    · exact hpm
    · exact Complex.continuous_conj.measurable.comp hpm
    · exact Complex.measurable_ofReal.comp (hdm _)
  -- the good points
  have hgood : ∀ᵐ z ∂σ, (d ![1, 0] z ≤ 1 ∧ d ![0, 1] z ≤ 1) ∧
      ‖polar d z‖ ^ 2 ≤ d ![1, 0] z * d ![0, 1] z := by
    have hall : ∀ᵐ z ∂σ, ∀ n, 0 ≤ ∑ j, ∑ k, denseSeq (Fin 2 → ℂ) n j *
        conj (denseSeq (Fin 2 → ℂ) n k) * G j k z := ae_all_iff.2 fun n ↦ by
      filter_upwards [ae_sum_hermMatrix_eq hσ0 hdi hd (denseSeq (Fin 2 → ℂ) n)] with z hz
      rw [hz, Complex.zero_le_real]
      exact hd0 _ z
    filter_upwards [hd1, hall] with z h1 h2
    refine ⟨h1, norm_sq_le_of_hermMatrix fun ξ ↦ ?_⟩
    refine isClosed_property (p := fun ξ : Fin 2 → ℂ ↦ 0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * G j k z)
      (denseRange_denseSeq (Fin 2 → ℂ)) ?_ h2 ξ
    refine isClosed_le continuous_const (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦ ?_)
    have := Complex.continuous_conj
    fun_prop
  let N := toMeasurable σ {z | ¬ ((d ![1, 0] z ≤ 1 ∧ d ![0, 1] z ≤ 1) ∧
      ‖polar d z‖ ^ 2 ≤ d ![1, 0] z * d ![0, 1] z)}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : σ N = 0 := (measure_toMeasurable _).trans hgood
  have hN : ∀ z ∉ N, (d ![1, 0] z ≤ 1 ∧ d ![0, 1] z ≤ 1) ∧
      ‖polar d z‖ ^ 2 ≤ d ![1, 0] z * d ![0, 1] z := fun z hz ↦ by
    by_contra h
    exact hz (subset_toMeasurable _ _ h)
  refine ⟨σ, fun j k ↦ Nᶜ.indicator (G j k), hσ0, hσK, fun j k ↦ (hGm j k).indicator hNm.compl,
    fun j k z ↦ ?_, fun j z ↦ ?_, fun j k z ↦ ?_, fun z ↦ ?_, fun j k φ ↦ ?_⟩
  · by_cases hz : z ∈ N
    · simp [hz]
    · fin_cases j <;> fin_cases k <;> simp [hz, G, hermMatrix]
  · by_cases hz : z ∈ N
    · simp [hz]
    · fin_cases j <;> simpa [hz, G, hermMatrix] using hd0 _ z
  · by_cases hz : z ∈ N
    · simp [hz]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hN z hz
      have hp : ‖polar d z‖ ≤ 1 := by
        rw [← sq_le_one_iff₀ (norm_nonneg _)]
        exact h3.trans ((mul_le_mul h1 h2 (hd0 _ z) zero_le_one).trans_eq (one_mul 1))
      fin_cases j <;> fin_cases k <;> simpa [hz, G, hermMatrix, abs_of_nonneg, hd0]
  · by_cases hz : z ∈ N
    · simp [hz]
    · simpa [hz, G, hermMatrix, abs_of_nonneg, hd0] using (hN z hz).2
  · rw [hcoeff j k φ]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
    simp [hz, G]

namespace IsDensity

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

theorem sigmaFinite (h : IsDensity Θ σ H) : SigmaFinite σ :=
  sigmaFinite_of_lt_top h.measure_compl h.lt_top

theorem ae_mem (h : IsDensity Θ σ H) : ∀ᵐ z ∂σ, z ∈ bidisc := h.measure_compl

/-- `|H₁₀| = |H₀₁|`. -/
theorem norm_symm (h : IsDensity Θ σ H) (j k : Fin 2) (z : ℂ × ℂ) : ‖H j k z‖ = ‖H k j z‖ := by
  rw [← h.conj_symm, RCLike.norm_conj]

/-- `H_jj = |H_jj|`. -/
theorem diag_eq (h : IsDensity Θ σ H) (j : Fin 2) (z : ℂ × ℂ) : H j j z = (‖H j j z‖ : ℂ) :=
  (Complex.norm_of_nonneg' (h.diag_nonneg j z)).symm

theorem integrable_testFunction (h : IsDensity Θ σ H) (φ : 𝓓(bidisc, ℂ)) (j k : Fin 2) :
    Integrable (fun z ↦ φ z * H j k z) σ :=
  (ZB.integrable_testFunction h.lt_top φ).mul_bdd (c := 1)
    (h.measurable j k).aestronglyMeasurable (Eventually.of_forall (h.norm_le_one j k))

end IsDensity

end ZB
