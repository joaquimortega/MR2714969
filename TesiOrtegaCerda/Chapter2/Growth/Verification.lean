/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Decay

/-!
# The symmetric solution solves `i ∂∂̄u = Θ`

`v(z) = ∑ ∫ K_jk(ζ, z) H_jk(ζ) dσ(ζ)`, where the two-variable kernels `K_jk` are products of the
one-variable kernels. Fubini's theorem gives `∫ v ψ = ∑ ∫ (K_jk* ψ) H_jk dσ`, and the extended
closedness of the current gives `∫ v ∂_j ∂̄_k φ = θ_jk(φ)`. Since `Θ` is Hermitian, `Re v` is a
solution too. The structure follows `ZeroSetsBidisk.Sufficiency.Pairing` and `.Verification`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate ContDiff Topology Distributions

namespace Tesi.Growth.Sym

open ZB

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {n : ℕ} {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ}

/-! ## The identities in the second variable -/

theorem dz_one_swap (F : ℂ × ℂ → ℂ) : dz 1 F ∘ Prod.swap = dz 0 (F ∘ Prod.swap) :=
  (comp_swap_dz_one F).1

theorem dzbar_one_swap (F : ℂ × ℂ → ℂ) : dzbar 1 F ∘ Prod.swap = dzbar 0 (F ∘ Prod.swap) :=
  (comp_swap_dz_one F).2.1

theorem onSnd_opE_dz (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    onSnd (opFst (kerE n)) (dz 1 F) ζ = 0 ∧ onSnd (opFst (kerE n)) (dzbar 1 F) ζ = 0 := by
  have h := opFst_kerE_dz (n := n) hF (swap_mem_bidisc.2 hζ)
  simp only [onSnd, dz_one_swap, dzbar_one_swap]
  exact h

theorem onSnd_opM_dz_dzbar (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    onSnd (opFst (kerM n)) (dz 1 (dzbar 1 F)) ζ = F ζ := by
  have h := opFst_kerM_dz_dzbar (n := n) hF (swap_mem_bidisc.2 hζ)
  simp only [onSnd, dz_one_swap, dzbar_one_swap]
  exact h

theorem onSnd_opSc_dz (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    onSnd (opSc n) (dz 1 F) ζ = -F ζ := by
  have h := opSc_dz (n := n) hF (swap_mem_bidisc.2 hζ)
  simp only [onSnd, dz_one_swap]
  exact h

theorem onSnd_opS_dzbar (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    onSnd (opS n) (dzbar 1 F) ζ = -F ζ := by
  have h := opS_dzbar (n := n) hF (swap_mem_bidisc.2 hζ)
  simp only [onSnd, dzbar_one_swap]
  exact h

theorem onSnd_opTc_dz (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    onSnd (opFst (kerTc n)) (dz 1 F) ζ = 0 := by
  have h := opFst_kerTc_dz (n := n) hF (swap_mem_bidisc.2 hζ)
  simp only [onSnd, dz_one_swap]
  exact h

theorem onSnd_opSc_dzbar (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    onSnd (opSc n) (dzbar 1 F) ζ = -dzbar 1 (onSnd (opFst (kerM n)) (dzbar 1 F)) ζ := by
  have hs := swap_mem_bidisc.2 hζ
  have h := dzbar_opFst_kerM (n := n) (FstCompact.dzbar hF 0) hs
  rw [opFst_kerT_dzbar hF hs, add_zero] at h
  rw [(dz_one_onSnd _ _ ζ).2]
  simp only [onSnd, dzbar_one_swap]
  rw [h, neg_neg]

theorem dz_one_onSnd_opM_dzbar (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    dz 1 (onSnd (opFst (kerM n)) (dzbar 1 F)) ζ =
      F ζ - onSnd (opFst (kerTc n)) (dzbar 1 F) ζ := by
  have h := dz_opFst_kerM_dzbar (n := n) hF (swap_mem_bidisc.2 hζ)
  rw [(dz_one_onSnd _ _ ζ).1]
  simp only [onSnd, dzbar_one_swap]
  exact h

theorem dzbar_one_onSnd_opTc (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    dzbar 1 (onSnd (opFst (kerTc n)) F) ζ =
      onSnd (opFst (kerBc n)) F ζ - onSnd (opFst (kerE n)) F ζ := by
  rw [(dz_one_onSnd _ _ ζ).2]
  exact dzbar_opFst_kerTc hF (swap_mem_bidisc.2 hζ)

theorem dz_one_onSnd_opSc (hF : SndCompact F) (hζ : ζ ∈ bidisc) :
    dz 1 (onSnd (opSc n) F) ζ = onSnd (opFst (kerBc n)) F ζ - F ζ := by
  rw [(dz_one_onSnd _ _ ζ).1]
  exact dz_opSc hF (swap_mem_bidisc.2 hζ)

/-! ## Negation -/

theorem opFst_fun_neg (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    opFst k (fun ζ ↦ -F ζ) ζ = -opFst k F ζ := by
  simp only [opFst, mul_neg, integral_neg]

theorem dz_fun_neg (F : ℂ × ℂ → ℂ) (j : Fin 2) : dz j (fun ζ ↦ -F ζ) = fun ζ ↦ -dz j F ζ := by
  funext ζ
  have h : fderiv ℝ (fun ζ ↦ -F ζ) ζ = -fderiv ℝ F ζ := fderiv_fun_neg
  simp only [dz, h, _root_.neg_apply]; ring

theorem opS_neg (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : opS n (fun ζ ↦ -F ζ) ζ = -opS n F ζ := by
  simp only [opS, dz_fun_neg, opFst_fun_neg]; ring

theorem opS_congr {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) (hζ : ζ ∈ bidisc) :
    opS n F ζ = opS n G ζ := by
  rw [opS, opS, opFst_congr h hζ, opFst_congr (fun x hx ↦ dz_congr h 0 hx) hζ]

theorem opSc_congr {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) (hζ : ζ ∈ bidisc) :
    opSc n F ζ = opSc n G ζ := by
  rw [opSc, opSc, opFst_congr h hζ, opFst_congr (fun x hx ↦ dzbar_congr h 0 hx) hζ]

theorem FstCompact.fun_sub {F G : ℂ × ℂ → ℂ} (hF : FstCompact F) (hG : FstCompact G) :
    FstCompact fun ζ ↦ F ζ - G ζ := by
  obtain ⟨K, hK, hKc, h⟩ := hF
  obtain ⟨L, hL, hLc, h'⟩ := hG
  refine ⟨K ∪ L, union_subset hK hL, hKc.union hLc, h.contDiffOn.sub h'.contDiffOn,
    fun w hw ζ₂ hζ ↦ ?_⟩
  rw [mem_union, not_or] at hw
  rw [h.eq_zero w hw.1 ζ₂ hζ, h'.eq_zero w hw.2 ζ₂ hζ, sub_zero]

/-! ## The regular operators -/

theorem regular_opE (n : ℕ) : Regular (opFst (kerE n)) := regular_opFst (contDiffOn_kerE n)

theorem regular_opT (n : ℕ) : Regular (opFst (kerT n)) := regular_opFst (contDiffOn_kerT n)

theorem regular_opTc (n : ℕ) : Regular (opFst (kerTc n)) := regular_opFst (contDiffOn_kerTc n)

/-! ## The four adjoint operators -/

/-- `K₀₀* ψ = M₁ E₂ ψ`. -/
def adj00 (n : ℕ) (ψ : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ := opFst (kerM n) (opSnd (kerE n) ψ)

/-- `K₁₁* ψ = E₁ M₂ ψ`. -/
def adj11 (n : ℕ) (ψ : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ := opFst (kerE n) (opSnd (kerM n) ψ)

/-- `K₁₀* ψ = S₁ S̄₂ ψ`. -/
def adj10 (n : ℕ) (ψ : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ := opFst (kerSing n) (opSnd (kerSingc n) ψ)

/-- `K₀₁* ψ = -(S̄₁ T̄₂ + T₁ S₂ + T₁ T̄₂) ψ`. -/
def adj01 (n : ℕ) (ψ : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ :=
  -(opFst (kerSingc n) (opSnd (kerTc n) ψ) ζ + opFst (kerT n) (opSnd (kerSing n) ψ) ζ +
    opFst (kerT n) (opSnd (kerTc n) ψ) ζ)

theorem opSnd_kerSingc_eq (hF : SndCompact F) : EqOn (opSnd (kerSingc n) F) (onSnd (opSc n) F)
    bidisc := fun _ hζ ↦ (opSc_eq_opFst_kerSingc hF (swap_mem_bidisc.2 hζ)).symm

theorem opSnd_kerSing_eq (hF : SndCompact F) : EqOn (opSnd (kerSing n) F) (onSnd (opS n) F)
    bidisc := fun _ hζ ↦ (opS_eq_opFst_kerSing hF (swap_mem_bidisc.2 hζ)).symm

theorem adj10_eq (hF : FstCompact F) (hF' : SndCompact F) (hζ : ζ ∈ bidisc) :
    adj10 n F ζ = opS n (onSnd (opSc n) F) ζ := by
  rw [adj10, opFst_congr (opSnd_kerSingc_eq hF') hζ,
    opS_eq_opFst_kerSing (fstCompact_onSnd (regular_opSc n) hF hF') hζ]

theorem adj01_eq (hF : FstCompact F) (hF' : SndCompact F) (hζ : ζ ∈ bidisc) :
    adj01 n F ζ = -(opSc n (onSnd (opFst (kerTc n)) F) ζ +
      opFst (kerT n) (onSnd (opS n) F) ζ + opFst (kerT n) (onSnd (opFst (kerTc n)) F) ζ) := by
  rw [adj01, onSnd_opFst, opFst_congr (opSnd_kerSing_eq hF') hζ,
    opSc_eq_opFst_kerSingc (onSnd_opFst (kerTc n) F ▸
      fstCompact_onSnd (regular_opTc n) hF hF') hζ]

/-! ## The coefficient `(0, 0)` -/

/-- `∑ ∫ (K_jk* ψ) H_jk dσ`. -/
def fourSum (n : ℕ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (ψ : ℂ × ℂ → ℂ) :
    ℂ :=
  ∫ ζ, adj00 n ψ ζ * H 0 0 ζ ∂σ + ∫ ζ, adj01 n ψ ζ * H 0 1 ζ ∂σ +
    ∫ ζ, adj10 n ψ ζ * H 1 0 ζ ∂σ + ∫ ζ, adj11 n ψ ζ * H 1 1 ζ ∂σ

theorem fourSum_zero_zero (h : IsDensity Θ σ H) (hm : HasMassN n σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum n σ H (testDz 0 (testDzbar 0 φ)) = Θ.coeff 0 0 φ := by
  have hF := FstCompact.of_testFunction φ
  have hS := SndCompact.of_testFunction φ
  set ψ := testDz 0 (testDzbar 0 φ) with hψ
  have hψF := FstCompact.of_testFunction ψ
  have hψS := SndCompact.of_testFunction ψ
  set X := onSnd (opFst (kerE n)) φ
  set X₁ := onSnd (opSc n) φ
  set X₂ := onSnd (opFst (kerTc n)) φ
  have cX : FstCompact X := fstCompact_onSnd (regular_opE n) hF hS
  have cX₁ : ContDiffOn ℝ ∞ X₁ bidisc := contDiffOn_onSnd (regular_opSc n) hS
  have cX₂ : ContDiffOn ℝ ∞ X₂ bidisc := contDiffOn_onSnd (regular_opTc n) hS
  have e00 : ∀ ζ ∈ bidisc, adj00 n ψ ζ = X ζ := fun ζ hζ ↦ by
    have e : EqOn (opSnd (kerE n) ψ) (dz 0 (dzbar 0 X)) bidisc := fun x hx ↦ by
      rw [← onSnd_opFst]
      refine (dz_onSnd (regular_opE n) (SndCompact.of_testFunction (testDzbar 0 φ)) hx).1.symm.trans
        ?_
      exact dz_congr (fun y hy ↦ (dz_onSnd (regular_opE n) hS hy).2.symm) 0 hx
    rw [adj00, opFst_congr e hζ, opFst_kerM_dz_dzbar cX hζ]
  have e11 : ∀ ζ ∈ bidisc, adj11 n ψ ζ = 0 := fun ζ hζ ↦ by
    have e : EqOn (opSnd (kerM n) ψ) (dz 0 (onSnd (opFst (kerM n)) (testDzbar 0 φ))) bidisc :=
      fun x hx ↦ (dz_onSnd (regular_opM n) (SndCompact.of_testFunction (testDzbar 0 φ)) hx).1.symm
    rw [adj11, opFst_congr e hζ]
    exact (opFst_kerE_dz (fstCompact_onSnd (regular_opM n)
      (FstCompact.of_testFunction (testDzbar 0 φ)) (SndCompact.of_testFunction _)) hζ).1
  have e10 : ∀ ζ ∈ bidisc, adj10 n ψ ζ = -dz 0 X₁ ζ := fun ζ hζ ↦ by
    have e : EqOn (onSnd (opSc n) ψ) (dzbar 0 (onSnd (opSc n) (testDz 0 φ))) bidisc :=
      fun x hx ↦ by
        rw [hψ, testDz_testDzbar_comm]
        exact (dz_onSnd (regular_opSc n) (SndCompact.of_testFunction (testDz 0 φ)) hx).2.symm
    rw [adj10_eq hψF hψS hζ, opS_congr e hζ, opS_dzbar (fstCompact_onSnd (regular_opSc n)
      (FstCompact.of_testFunction (testDz 0 φ)) (SndCompact.of_testFunction _)) hζ]
    exact congrArg _ (dz_onSnd (regular_opSc n) hS hζ).1.symm
  have e01 : ∀ ζ ∈ bidisc, adj01 n ψ ζ = dzbar 0 X₂ ζ := fun ζ hζ ↦ by
    have a : EqOn (onSnd (opFst (kerTc n)) ψ)
        (dz 0 (onSnd (opFst (kerTc n)) (testDzbar 0 φ))) bidisc := fun x hx ↦
      (dz_onSnd (regular_opTc n) (SndCompact.of_testFunction (testDzbar 0 φ)) hx).1.symm
    have b : EqOn (onSnd (opS n) ψ) (dzbar 0 (onSnd (opS n) (testDz 0 φ))) bidisc :=
      fun x hx ↦ by
        rw [hψ, testDz_testDzbar_comm]
        exact (dz_onSnd (regular_opS n) (SndCompact.of_testFunction (testDz 0 φ)) hx).2.symm
    have c : EqOn (onSnd (opFst (kerTc n)) ψ)
        (dzbar 0 (onSnd (opFst (kerTc n)) (testDz 0 φ))) bidisc := fun x hx ↦ by
      rw [hψ, testDz_testDzbar_comm]
      exact (dz_onSnd (regular_opTc n) (SndCompact.of_testFunction (testDz 0 φ)) hx).2.symm
    have t1 : opSc n (onSnd (opFst (kerTc n)) ψ) ζ = -dzbar 0 X₂ ζ := by
      rw [opSc_congr a hζ, opSc_dz (fstCompact_onSnd (regular_opTc n)
        (FstCompact.of_testFunction (testDzbar 0 φ)) (SndCompact.of_testFunction _)) hζ]
      exact congrArg _ (dz_onSnd (regular_opTc n) hS hζ).2.symm
    have t2 : opFst (kerT n) (onSnd (opS n) ψ) ζ = 0 := by
      rw [opFst_congr b hζ]
      exact opFst_kerT_dzbar (fstCompact_onSnd (regular_opS n)
        (FstCompact.of_testFunction (testDz 0 φ)) (SndCompact.of_testFunction _)) hζ
    have t3 : opFst (kerT n) (onSnd (opFst (kerTc n)) ψ) ζ = 0 := by
      rw [opFst_congr c hζ]
      exact opFst_kerT_dzbar (fstCompact_onSnd (regular_opTc n)
        (FstCompact.of_testFunction (testDz 0 φ)) (SndCompact.of_testFunction _)) hζ
    rw [adj01_eq hψF hψS hζ, t1, t2, t3]; ring
  -- closedness
  have d1 : ∀ a, Decay a n (onSnd (opFst (kerBc n)) φ) := fun a ↦
    decay_onSnd (gains_opBc n) hS (decay_testFunction a 0 φ)
  have d2 : ∀ a, Decay a n X := fun a ↦
    decay_onSnd (gains_opE n) hS (decay_testFunction a 0 φ)
  have q1 : ∀ ζ ∈ bidisc, dz 1 X₁ ζ = onSnd (opFst (kerBc n)) φ ζ - φ ζ := fun ζ hζ ↦
    dz_one_onSnd_opSc hS hζ
  have q2 : ∀ ζ ∈ bidisc, dzbar 1 X₂ ζ = onSnd (opFst (kerBc n)) φ ζ - X ζ := fun ζ hζ ↦
    dzbar_one_onSnd_opTc hS hζ
  have D1 : Decay (n + 2) n (dz 1 X₁) := ((d1 _).sub (decay_testFunction _ _ φ)).congr q1
  have D2 : Decay (n + 2) n (dzbar 1 X₂) := ((d1 _).sub (d2 _)).congr q2
  have c1 : ∫ ζ, dz 0 X₁ ζ * H 1 0 ζ ∂σ = ∫ ζ, dz 1 X₁ ζ * H 0 0 ζ ∂σ := by
    refine integral_dz_eq_of_decayN h hm cX₁ 1 0 0 ?_ ?_ D1
    · exact (decay_onSnd (gains_opSc n) (SndCompact.of_testFunction (testDz 0 φ))
        (decay_testFunction (n + 1) 0 _)).congr fun ζ hζ ↦ (dz_onSnd (regular_opSc n) hS hζ).1
    · exact decay_onSnd (gains_opSc n) hS (decay_testFunction (n + 2) 0 φ)
  have c2 : ∫ ζ, dzbar 0 X₂ ζ * H 0 1 ζ ∂σ = ∫ ζ, dzbar 1 X₂ ζ * H 0 0 ζ ∂σ := by
    refine integral_dzbar_eq_of_decayN h hm cX₂ 0 1 0 ?_ ?_ D2
    · exact (decay_onSnd (gains_opTc n) (SndCompact.of_testFunction (testDzbar 0 φ))
        (decay_testFunction (n + 1) 0 _)).congr fun ζ hζ ↦ (dz_onSnd (regular_opTc n) hS hζ).2
    · exact decay_onSnd (gains_opTc n) hS (decay_testFunction (n + 2) 0 φ)
  have i0 : Integrable (fun ζ ↦ X ζ * H 0 0 ζ) σ :=
    integrable_mul_of_smooth h hm (d2 _) cX.contDiffOn
  have i1 : Integrable (fun ζ ↦ dz 1 X₁ ζ * H 0 0 ζ) σ :=
    integrable_mul_of_smooth h hm D1 (contDiffOn_dz cX₁ 1)
  have i2 : Integrable (fun ζ ↦ dzbar 1 X₂ ζ * H 0 0 ζ) σ :=
    integrable_mul_of_smooth h hm D2 (contDiffOn_dzbar cX₂ 1)
  rw [fourSum, h.integral_congr 0 0 e00, h.integral_congr 0 1 e01, h.integral_congr 1 0 e10,
    h.integral_eq_zero 1 1 e11, add_zero]
  simp only [neg_mul, integral_neg]
  have i3 : Integrable (fun ζ ↦ X ζ * H 0 0 ζ + dzbar 1 X₂ ζ * H 0 0 ζ) σ := i0.add i2
  rw [c1, c2, h.coeff_eq, ← sub_eq_add_neg, ← integral_add i0 i2, ← integral_sub i3 i1]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_mem] with ζ hζ
  rw [q1 ζ hζ, q2 ζ hζ]; ring

/-! ## The coefficient `(1, 1)` -/

theorem fourSum_one_one (h : IsDensity Θ σ H) (hm : HasMassN n σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum n σ H (testDz 1 (testDzbar 1 φ)) = Θ.coeff 1 1 φ := by
  have hF := FstCompact.of_testFunction φ
  have hS := SndCompact.of_testFunction φ
  set ψ := testDz 1 (testDzbar 1 φ)
  have hψF := FstCompact.of_testFunction ψ
  have hψS := SndCompact.of_testFunction ψ
  set X := opFst (kerE n) φ
  set X₁ := opS n φ
  set X₂ := opFst (kerT n) φ
  have cX : ContDiffOn ℝ ∞ X bidisc := (regular_opE n).smooth _ hF
  have cX₁ : ContDiffOn ℝ ∞ X₁ bidisc := (regular_opS n).smooth _ hF
  have cX₂ : ContDiffOn ℝ ∞ X₂ bidisc := (regular_opT n).smooth _ hF
  have e00 : ∀ ζ ∈ bidisc, adj00 n ψ ζ = 0 := fun ζ hζ ↦
    opFst_eq_zero_of_eq_zero (fun x hx ↦
      (onSnd_opE_dz (SndCompact.of_testFunction (testDzbar 1 φ)) hx).1) hζ
  have e11 : ∀ ζ ∈ bidisc, adj11 n ψ ζ = X ζ := fun ζ hζ ↦
    opFst_congr (fun x hx ↦ onSnd_opM_dz_dzbar hS hx) hζ
  have e10 : ∀ ζ ∈ bidisc, adj10 n ψ ζ = -dzbar 1 X₁ ζ := fun ζ hζ ↦ by
    have e : EqOn (onSnd (opSc n) ψ) (fun x ↦ -testDzbar 1 φ x) bidisc := fun x hx ↦
      onSnd_opSc_dz (SndCompact.of_testFunction (testDzbar 1 φ)) hx
    rw [adj10_eq hψF hψS hζ, opS_congr e hζ, opS_neg]
    exact congrArg _ ((regular_opS n).dzbar_one _ hF ζ hζ).symm
  have e01 : ∀ ζ ∈ bidisc, adj01 n ψ ζ = dz 1 X₂ ζ := fun ζ hζ ↦ by
    have hψ' : ψ = testDzbar 1 (testDz 1 φ) := testDz_testDzbar_comm φ 1 1
    have a : EqOn (onSnd (opFst (kerTc n)) ψ) (fun _ ↦ 0) bidisc := fun x hx ↦
      onSnd_opTc_dz (SndCompact.of_testFunction (testDzbar 1 φ)) hx
    have b : EqOn (onSnd (opS n) ψ) (fun x ↦ -testDz 1 φ x) bidisc := fun x hx ↦ by
      rw [hψ']
      exact onSnd_opS_dzbar (SndCompact.of_testFunction (testDz 1 φ)) hx
    have t1 : opSc n (onSnd (opFst (kerTc n)) ψ) ζ = 0 := by
      have z : ∀ x ∈ bidisc, dzbar 0 (fun _ : ℂ × ℂ ↦ (0 : ℂ)) x = 0 := fun x _ ↦ by
        simp [dzbar]
      rw [opSc_congr a hζ, opSc, opFst_eq_zero_of_eq_zero (fun _ _ ↦ rfl) hζ,
        opFst_eq_zero_of_eq_zero z hζ, sub_zero]
    have t2 : opFst (kerT n) (onSnd (opS n) ψ) ζ = -dz 1 X₂ ζ := by
      rw [opFst_congr b hζ, opFst_fun_neg]
      exact congrArg _ ((regular_opT n).dz_one _ hF ζ hζ).symm
    have t3 : opFst (kerT n) (onSnd (opFst (kerTc n)) ψ) ζ = 0 :=
      opFst_eq_zero_of_eq_zero a hζ
    rw [adj01_eq hψF hψS hζ, t1, t2, t3]; ring
  -- closedness
  have q1 : ∀ ζ ∈ bidisc, dzbar 0 X₁ ζ = opFst (kerB n) φ ζ - φ ζ := fun ζ hζ ↦
    dzbar_opS hF hζ
  have q2 : ∀ ζ ∈ bidisc, dz 0 X₂ ζ = opFst (kerB n) φ ζ - X ζ := fun ζ hζ ↦
    dz_opFst_kerT hF hζ
  have d1 : ∀ b, Decay n b (opFst (kerB n) φ) := fun b ↦
    gains_opB n _ b hF (decay_testFunction 0 b φ)
  have d2 : ∀ b, Decay n b X := fun b ↦ gains_opE n _ b hF (decay_testFunction 0 b φ)
  have D1 : Decay n (n + 2) (dzbar 0 X₁) := ((d1 _).sub (decay_testFunction _ _ φ)).congr q1
  have D2 : Decay n (n + 2) (dz 0 X₂) := ((d1 _).sub (d2 _)).congr q2
  have c1 : ∫ ζ, dzbar 1 X₁ ζ * H 1 0 ζ ∂σ = ∫ ζ, dzbar 0 X₁ ζ * H 1 1 ζ ∂σ := by
    refine integral_dzbar_eq_of_decayN h hm cX₁ 1 0 1 ?_ ?_ D1
    · exact (gains_opS n _ (n + 1) (FstCompact.of_testFunction (testDzbar 1 φ))
        (decay_testFunction 0 _ _)).congr fun ζ hζ ↦ (regular_opS n).dzbar_one _ hF ζ hζ
    · exact gains_opS n _ (n + 2) hF (decay_testFunction 0 _ φ)
  have c2 : ∫ ζ, dz 1 X₂ ζ * H 0 1 ζ ∂σ = ∫ ζ, dz 0 X₂ ζ * H 1 1 ζ ∂σ := by
    refine integral_dz_eq_of_decayN h hm cX₂ 0 1 1 ?_ ?_ D2
    · exact (gains_opT n _ (n + 1) (FstCompact.of_testFunction (testDz 1 φ))
        (decay_testFunction 0 _ _)).congr fun ζ hζ ↦ (regular_opT n).dz_one _ hF ζ hζ
    · exact gains_opT n _ (n + 2) hF (decay_testFunction 0 _ φ)
  have i0 : Integrable (fun ζ ↦ X ζ * H 1 1 ζ) σ := integrable_mul_of_smooth h hm (d2 _) cX
  have i1 : Integrable (fun ζ ↦ dzbar 0 X₁ ζ * H 1 1 ζ) σ :=
    integrable_mul_of_smooth h hm D1 (contDiffOn_dzbar cX₁ 0)
  have i2 : Integrable (fun ζ ↦ dz 0 X₂ ζ * H 1 1 ζ) σ :=
    integrable_mul_of_smooth h hm D2 (contDiffOn_dz cX₂ 0)
  rw [fourSum, h.integral_eq_zero 0 0 e00, h.integral_congr 0 1 e01, h.integral_congr 1 0 e10,
    h.integral_congr 1 1 e11, zero_add]
  simp only [neg_mul, integral_neg]
  have i3 : Integrable (fun ζ ↦ dz 0 X₂ ζ * H 1 1 ζ - dzbar 0 X₁ ζ * H 1 1 ζ) σ := i2.sub i1
  rw [c1, c2, h.coeff_eq, ← sub_eq_add_neg, ← integral_sub i2 i1, ← integral_add i3 i0]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_mem] with ζ hζ
  rw [q1 ζ hζ, q2 ζ hζ]; ring

/-! ## The coefficient `(1, 0)` -/

theorem fourSum_one_zero (h : IsDensity Θ σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum n σ H (testDz 1 (testDzbar 0 φ)) = Θ.coeff 1 0 φ := by
  have hF := FstCompact.of_testFunction φ
  set ψ := testDz 1 (testDzbar 0 φ)
  have hψF := FstCompact.of_testFunction ψ
  have hψS := SndCompact.of_testFunction ψ
  have hψ' : ψ = testDzbar 0 (testDz 1 φ) := testDz_testDzbar_comm φ 1 0
  have e00 : ∀ ζ ∈ bidisc, adj00 n ψ ζ = 0 := fun ζ hζ ↦
    opFst_eq_zero_of_eq_zero (fun x hx ↦
      (onSnd_opE_dz (SndCompact.of_testFunction (testDzbar 0 φ)) hx).1) hζ
  have e11 : ∀ ζ ∈ bidisc, adj11 n ψ ζ = 0 := fun ζ hζ ↦ by
    have e : EqOn (opSnd (kerM n) ψ) (dzbar 0 (onSnd (opFst (kerM n)) (testDz 1 φ))) bidisc :=
      fun x hx ↦ by
        rw [hψ']
        exact (dz_onSnd (regular_opM n) (SndCompact.of_testFunction (testDz 1 φ)) hx).2.symm
    rw [adj11, opFst_congr e hζ]
    exact (opFst_kerE_dz (fstCompact_onSnd (regular_opM n)
      (FstCompact.of_testFunction (testDz 1 φ)) (SndCompact.of_testFunction _)) hζ).2
  have e10 : ∀ ζ ∈ bidisc, adj10 n ψ ζ = φ ζ := fun ζ hζ ↦ by
    have e : EqOn (onSnd (opSc n) ψ) (fun x ↦ -testDzbar 0 φ x) bidisc := fun x hx ↦
      onSnd_opSc_dz (SndCompact.of_testFunction (testDzbar 0 φ)) hx
    have e' : opS n (testDzbar 0 φ) ζ = -φ ζ := opS_dzbar hF hζ
    rw [adj10_eq hψF hψS hζ, opS_congr e hζ, opS_neg, e', neg_neg]
  have e01 : ∀ ζ ∈ bidisc, adj01 n ψ ζ = 0 := fun ζ hζ ↦ by
    have a : EqOn (onSnd (opFst (kerTc n)) ψ) (fun _ ↦ 0) bidisc := fun x hx ↦
      onSnd_opTc_dz (SndCompact.of_testFunction (testDzbar 0 φ)) hx
    have b : EqOn (onSnd (opS n) ψ) (dzbar 0 (onSnd (opS n) (testDz 1 φ))) bidisc :=
      fun x hx ↦ by
        rw [hψ']
        exact (dz_onSnd (regular_opS n) (SndCompact.of_testFunction (testDz 1 φ)) hx).2.symm
    have t1 : opSc n (onSnd (opFst (kerTc n)) ψ) ζ = 0 := by
      have z : ∀ x ∈ bidisc, dzbar 0 (fun _ : ℂ × ℂ ↦ (0 : ℂ)) x = 0 := fun x _ ↦ by
        simp [dzbar]
      rw [opSc_congr a hζ, opSc, opFst_eq_zero_of_eq_zero (fun _ _ ↦ rfl) hζ,
        opFst_eq_zero_of_eq_zero z hζ, sub_zero]
    have t2 : opFst (kerT n) (onSnd (opS n) ψ) ζ = 0 := by
      rw [opFst_congr b hζ]
      exact opFst_kerT_dzbar (fstCompact_onSnd (regular_opS n)
        (FstCompact.of_testFunction (testDz 1 φ)) (SndCompact.of_testFunction _)) hζ
    have t3 : opFst (kerT n) (onSnd (opFst (kerTc n)) ψ) ζ = 0 :=
      opFst_eq_zero_of_eq_zero a hζ
    rw [adj01_eq hψF hψS hζ, t1, t2, t3]; ring
  rw [fourSum, h.integral_eq_zero 0 0 e00, h.integral_eq_zero 0 1 e01, h.integral_congr 1 0 e10,
    h.integral_eq_zero 1 1 e11, h.coeff_eq]
  simp

/-! ## The coefficient `(0, 1)` -/

/-- The function `w = M₂ ∂₁∂̄₂φ` of the coefficient `(0, 1)`. -/
private def mixW (n : ℕ) (φ : 𝓓(bidisc, ℂ)) : ℂ × ℂ → ℂ :=
  onSnd (opFst (kerM n)) (testDz 0 (testDzbar 1 φ))

/-- The function `r = T̃₂ ∂̄₂φ` of the coefficient `(0, 1)`. -/
private def mixR (n : ℕ) (φ : 𝓓(bidisc, ℂ)) : ℂ × ℂ → ℂ :=
  onSnd (opFst (kerTc n)) (testDzbar 1 φ)

/-- `∂₁∂̄₂φ` is `∂̄₂` of the test function `∂₁φ`. -/
private theorem testDz_zero_testDzbar_one (φ : 𝓓(bidisc, ℂ)) :
    (testDz 0 (testDzbar 1 φ) : ℂ × ℂ → ℂ) = dzbar 1 (testDz 0 φ) := by
  rw [testDz_testDzbar_comm φ 0 1]; rfl

/-- `w` has compact support in the first variable. -/
private theorem fstCompact_mixW (φ : 𝓓(bidisc, ℂ)) : FstCompact (mixW n φ) :=
  fstCompact_onSnd (regular_opM n) (FstCompact.of_testFunction _) (SndCompact.of_testFunction _)

/-- `r` has compact support in the first variable. -/
private theorem fstCompact_mixR (φ : 𝓓(bidisc, ℂ)) : FstCompact (mixR n φ) :=
  fstCompact_onSnd (regular_opTc n) (FstCompact.of_testFunction _)
    (SndCompact.of_testFunction _)

/-- `∂₁ (M₂ ∂̄₂φ) = w`. -/
private theorem dz_zero_onSnd_opM_dzbar (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    dz 0 (onSnd (opFst (kerM n)) (testDzbar 1 φ)) ζ = mixW n φ ζ :=
  (dz_onSnd (regular_opM n) (SndCompact.of_testFunction (testDzbar 1 φ)) hζ).1

/-- `∂₁ r = T̃₂ ∂₁∂̄₂φ`. -/
private theorem dz_zero_mixR (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    dz 0 (mixR n φ) ζ = onSnd (opFst (kerTc n)) (testDz 0 (testDzbar 1 φ)) ζ :=
  (dz_onSnd (regular_opTc n) (SndCompact.of_testFunction (testDzbar 1 φ)) hζ).1

/-- `∂₂ w`, in terms of `∂₁φ`. -/
private theorem dz_one_mixW (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    dz 1 (mixW n φ) ζ =
      testDz 0 φ ζ - onSnd (opFst (kerTc n)) (testDz 0 (testDzbar 1 φ)) ζ := by
  rw [mixW, testDz_zero_testDzbar_one]
  exact dz_one_onSnd_opM_dzbar (SndCompact.of_testFunction (testDz 0 φ)) hζ

/-- `∂₂ w = ∂₁ (φ - r)`. -/
private theorem dz_one_mixW_eq (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    dz 1 (mixW n φ) ζ = dz 0 (fun ζ ↦ φ ζ - mixR n φ ζ) ζ := by
  have d1 := differentiableAt_of_contDiffOn φ.contDiff.contDiffOn hζ
  have d2 := differentiableAt_of_contDiffOn (fstCompact_mixR (n := n) φ).contDiffOn hζ
  rw [dz_one_mixW φ hζ, (dz_sub d1 d2 0).1, dz_zero_mixR φ hζ]
  rfl

/-- `∂̄₂ w`. -/
private theorem dzbar_one_mixW (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    dzbar 1 (mixW n φ) ζ = -onSnd (opSc n) (testDz 0 (testDzbar 1 φ)) ζ := by
  have e : onSnd (opSc n) (testDz 0 (testDzbar 1 φ)) ζ = -dzbar 1 (mixW n φ) ζ := by
    rw [mixW, testDz_zero_testDzbar_one]
    exact onSnd_opSc_dzbar (SndCompact.of_testFunction (testDz 0 φ)) hζ
  rw [e, neg_neg]

/-- The adjoint of the coefficient `(1, 0)` on `∂₁∂̄₂φ` is `∂₁∂̄₂ M₁w`. -/
private theorem adj10_mixed (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    adj10 n (testDz 0 (testDzbar 1 φ)) ζ = dz 0 (dzbar 1 (opFst (kerM n) (mixW n φ))) ζ := by
  have hψF := FstCompact.of_testFunction (testDz 0 (testDzbar 1 φ))
  have hψS := SndCompact.of_testFunction (testDz 0 (testDzbar 1 φ))
  set W := mixW n φ with hW
  set V := onSnd (opFst (kerM n)) (testDzbar 1 φ)
  set G := opFst (kerM n) W
  have cW : FstCompact W := fstCompact_mixW φ
  have cV : FstCompact V := fstCompact_onSnd (regular_opM n)
    (FstCompact.of_testFunction (testDzbar 1 φ)) (SndCompact.of_testFunction _)
  have cG : ContDiffOn ℝ ∞ G bidisc := (regular_opM n).smooth _ cW
  have wz : ∀ ζ ∈ bidisc, dz 0 V ζ = W ζ := fun ζ hζ ↦ dz_zero_onSnd_opM_dzbar φ hζ
  have e : EqOn (onSnd (opSc n) (testDz 0 (testDzbar 1 φ))) (fun x ↦ -dzbar 1 W x) bidisc :=
    fun x hx ↦ by
      change _ = -dzbar 1 W x
      rw [hW, dzbar_one_mixW φ hx, neg_neg]
  have a : EqOn (opS n W) (fun x ↦ -dz 0 G x) bidisc := fun x hx ↦ by
    have k := dz_opFst_kerM (n := n) (FstCompact.dz cV 0) hx
    rw [opFst_kerTc_dz cV hx, add_zero] at k
    change _ = -dz 0 G x
    rw [opS_congr (fun y hy ↦ (wz y hy).symm) hx]
    have k' : dz 0 G x = dz 0 (opFst (kerM n) (dz 0 V)) x :=
      dz_congr (opFst_congr fun y hy ↦ (wz y hy).symm) 0 hx
    rw [k', k, neg_neg]
  have b : dzbar 1 (opS n W) ζ = -dzbar 1 (dz 0 G) ζ := by
    rw [dzbar_congr a 1 hζ]
    have : dzbar 1 (fun x ↦ -dz 0 G x) ζ = -dzbar 1 (dz 0 G) ζ := by
      have hn : fderiv ℝ (fun x ↦ -dz 0 G x) ζ = -fderiv ℝ (dz 0 G) ζ := fderiv_fun_neg
      simp only [dzbar, hn, _root_.neg_apply]; ring
    exact this
  rw [adj10_eq hψF hψS hζ, opS_congr e hζ, opS_neg, ← (regular_opS n).dzbar_one _ cW ζ hζ, b,
    neg_neg, dz_dzbar_comm (contDiffAt_two cG hζ)]

/-- The adjoint of the coefficient `(0, 1)` on `∂₁∂̄₂φ`. -/
private theorem adj01_mixed (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    adj01 n (testDz 0 (testDzbar 1 φ)) ζ =
      mixR n φ ζ + opFst (kerT n) (testDz 0 φ) ζ - opFst (kerT n) (dz 0 (mixR n φ)) ζ := by
  have hψF := FstCompact.of_testFunction (testDz 0 (testDzbar 1 φ))
  have hψS := SndCompact.of_testFunction (testDz 0 (testDzbar 1 φ))
  have rz : ∀ ζ ∈ bidisc,
      dz 0 (mixR n φ) ζ = onSnd (opFst (kerTc n)) (testDz 0 (testDzbar 1 φ)) ζ :=
    fun ζ hζ ↦ dz_zero_mixR φ hζ
  have t1 : opSc n (onSnd (opFst (kerTc n)) (testDz 0 (testDzbar 1 φ))) ζ = -mixR n φ ζ := by
    rw [opSc_congr (fun x hx ↦ (rz x hx).symm) hζ, opSc_dz (fstCompact_mixR φ) hζ]
  have t2 : opFst (kerT n) (onSnd (opS n) (testDz 0 (testDzbar 1 φ))) ζ =
      -opFst (kerT n) (testDz 0 φ) ζ := by
    have b : EqOn (onSnd (opS n) (testDz 0 (testDzbar 1 φ))) (fun x ↦ -testDz 0 φ x) bidisc :=
      fun x hx ↦ by
        rw [testDz_zero_testDzbar_one]
        exact onSnd_opS_dzbar (SndCompact.of_testFunction (testDz 0 φ)) hx
    rw [opFst_congr b hζ, opFst_fun_neg]
  have t3 : opFst (kerT n) (onSnd (opFst (kerTc n)) (testDz 0 (testDzbar 1 φ))) ζ =
      opFst (kerT n) (dz 0 (mixR n φ)) ζ :=
    opFst_congr (fun x hx ↦ (rz x hx).symm) hζ
  rw [adj01_eq hψF hψS hζ, t1, t2, t3]; ring

/-- `∂̄₁∂₂ M₁w` is `φ` minus the adjoint of the coefficient `(0, 1)`. -/
private theorem dzbar_zero_dz_one_mixed (φ : 𝓓(bidisc, ℂ)) (hζ : ζ ∈ bidisc) :
    dzbar 0 (dz 1 (opFst (kerM n) (mixW n φ))) ζ =
      φ ζ - mixR n φ ζ - opFst (kerT n) (testDz 0 φ) ζ +
        opFst (kerT n) (dz 0 (mixR n φ)) ζ := by
  set W := mixW n φ with hW
  set R := mixR n φ with hR
  set χ := testDz 0 φ
  set Q : ℂ × ℂ → ℂ := fun ζ ↦ φ ζ - R ζ with hQ
  have cW : FstCompact W := fstCompact_mixW φ
  have cR : FstCompact R := fstCompact_mixR φ
  have cQ : FstCompact Q := FstCompact.fun_sub (FstCompact.of_testFunction φ) cR
  have w1' : ∀ ζ ∈ bidisc, dz 1 W ζ = dz 0 Q ζ := fun ζ hζ ↦ dz_one_mixW_eq φ hζ
  have z1 : ∀ ζ ∈ bidisc, dz 1 (opFst (kerM n) W) ζ = opFst (kerM n) (dz 1 W) ζ :=
    fun ζ hζ ↦ (regular_opM n).dz_one _ cW ζ hζ
  have k : dzbar 0 (dz 1 (opFst (kerM n) W)) ζ = dzbar 0 (opFst (kerM n) (dz 0 Q)) ζ :=
    dzbar_congr (fun x hx ↦ (z1 x hx).trans (opFst_congr w1' hx)) 0 hζ
  have l : opFst (kerT n) (dz 0 Q) ζ = opFst (kerT n) χ ζ - opFst (kerT n) (dz 0 R) ζ := by
    have e : EqOn (dz 0 Q) (fun x ↦ χ x - dz 0 R x) bidisc := fun x hx ↦ by
      change _ = χ x - dz 0 R x
      rw [← w1' x hx, hW, dz_one_mixW φ hx, hR, dz_zero_mixR φ hx]
    rw [opFst_congr e hζ]
    simp only [opFst, mul_sub]
    exact integral_sub (integrable_opFst_of_smooth (contDiffOn_kerT n)
      (FstCompact.of_testFunction χ) hζ)
      (integrable_opFst_of_smooth (contDiffOn_kerT n) (cR.dz 0) hζ)
  rw [k, dzbar_opFst_kerM_dz cQ hζ, l, hQ]; ring

/-- The decay of the derivatives of `w`. -/
private theorem decay_mixW (φ : 𝓓(bidisc, ℂ)) :
    Decay 0 (n + 1) (dzbar 1 (mixW n φ)) ∧ Decay 0 (n + 1) (dz 1 (mixW n φ)) ∧
      Decay 0 n (dz 1 (dzbar 1 (mixW n φ))) := by
  set ψ := testDz 0 (testDzbar 1 φ) with hψ
  have hψS := SndCompact.of_testFunction ψ
  set χ := testDz 0 φ
  set W := mixW n φ with hW
  have cW : FstCompact W := fstCompact_mixW φ
  have w1 : ∀ ζ ∈ bidisc, dz 1 W ζ = χ ζ - onSnd (opFst (kerTc n)) ψ ζ := fun ζ hζ ↦
    dz_one_mixW φ hζ
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := decay_onSnd (gains_opSc n) hψS (decay_testFunction 0 0 ψ)
    refine ⟨C, fun ζ hζ ↦ ?_⟩
    rw [hW, dzbar_one_mixW φ hζ, norm_neg]; exact hC ζ hζ
  · exact ((decay_testFunction 0 (n + 1) χ).sub
      (decay_onSnd (gains_opTc n) hψS (decay_testFunction 0 0 ψ))).congr w1
  have e : ∀ ζ ∈ bidisc, dz 1 (dzbar 1 W) ζ =
      ψ ζ - (onSnd (opFst (kerBc n)) ψ ζ - onSnd (opFst (kerE n)) ψ ζ) := fun ζ hζ ↦ by
    have c2 := contDiffAt_two cW.contDiffOn hζ
    have d2 := differentiableAt_of_contDiffOn
      (contDiffOn_onSnd (regular_opTc n) hψS) hζ
    have k : dzbar 1 (dz 1 W) ζ = dzbar 1 (testDzbar 1 χ) ζ * 0 +
        (dzbar 1 χ ζ - dzbar 1 (onSnd (opFst (kerTc n)) ψ) ζ) := by
      have d3 := differentiableAt_of_contDiffOn χ.contDiff.contDiffOn hζ
      rw [mul_zero, zero_add, dzbar_congr w1 1 hζ, (dz_sub d3 d2 1).2]
    rw [dz_dzbar_comm c2, k, mul_zero, zero_add, dzbar_one_onSnd_opTc hψS hζ, hψ,
      testDz_zero_testDzbar_one]
  exact ((decay_testFunction 0 n ψ).sub ((decay_onSnd (gains_opBc n) hψS
    (decay_testFunction 0 0 ψ)).sub (decay_onSnd (gains_opE n) hψS
      (decay_testFunction 0 0 ψ)))).congr e

/-- The decay of `M₁w` and of its derivatives. -/
private theorem decay_opM_mixW (φ : 𝓓(bidisc, ℂ)) :
    Decay (n + 2) (n + 1) (dzbar 1 (opFst (kerM n) (mixW n φ))) ∧
    Decay (n + 2) (n + 1) (dz 1 (opFst (kerM n) (mixW n φ))) ∧
    Decay (n + 2) n (dz 1 (dzbar 1 (opFst (kerM n) (mixW n φ)))) ∧
    Decay (n + 1) (n + 1) (dz 0 (dzbar 1 (opFst (kerM n) (mixW n φ)))) ∧
    Decay (n + 1) (n + 1) (dzbar 0 (dz 1 (opFst (kerM n) (mixW n φ)))) := by
  obtain ⟨dW2, dW1, dW12⟩ := decay_mixW (n := n) φ
  set W := mixW n φ
  set G := opFst (kerM n) W
  set Y := dzbar 1 G
  set Z := dz 1 G
  have cW : FstCompact W := fstCompact_mixW φ
  have cW1 : FstCompact (dz 1 W) := cW.dz 1
  have cW2 : FstCompact (dzbar 1 W) := cW.dzbar 1
  have y1 : ∀ ζ ∈ bidisc, Y ζ = opFst (kerM n) (dzbar 1 W) ζ := fun ζ hζ ↦
    (regular_opM n).dzbar_one _ cW ζ hζ
  have z1 : ∀ ζ ∈ bidisc, Z ζ = opFst (kerM n) (dz 1 W) ζ := fun ζ hζ ↦
    (regular_opM n).dz_one _ cW ζ hζ
  have DY : Decay (n + 2) (n + 1) Y := (gains_opM n _ _ cW2 dW2).congr y1
  have DZ : Decay (n + 2) (n + 1) Z := (gains_opM n _ _ cW1 dW1).congr z1
  have DY1 : Decay (n + 2) n (dz 1 Y) :=
    (gains_opM n _ _ (cW2.dz 1) dW12).congr fun ζ hζ ↦
      (dz_congr y1 1 hζ).trans ((regular_opM n).dz_one _ cW2 ζ hζ)
  refine ⟨DY, DZ, DY1, ?_, ?_⟩
  · have e : ∀ ζ ∈ bidisc, dz 0 Y ζ =
        -(opS n (dzbar 1 W) ζ + opFst (kerTc n) (dzbar 1 W) ζ) := fun ζ hζ ↦
      (dz_congr y1 0 hζ).trans (dz_opFst_kerM cW2 hζ)
    obtain ⟨C, hC⟩ := gains_opS n _ _ cW2 dW2
    obtain ⟨C', hC'⟩ := gains_opTc n _ _ cW2 dW2
    refine ⟨C + C', fun ζ hζ ↦ ?_⟩
    rw [e ζ hζ, norm_neg]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith [hC ζ hζ, hC' ζ hζ]
  · have e : ∀ ζ ∈ bidisc, dzbar 0 Z ζ =
        -(opSc n (dz 1 W) ζ + opFst (kerT n) (dz 1 W) ζ) := fun ζ hζ ↦
      (dzbar_congr z1 0 hζ).trans (dzbar_opFst_kerM cW1 hζ)
    obtain ⟨C, hC⟩ := gains_opSc n _ _ cW1 dW1
    obtain ⟨C', hC'⟩ := gains_opT n _ _ cW1 dW1
    refine ⟨C + C', fun ζ hζ ↦ ?_⟩
    rw [e ζ hζ, norm_neg]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith [hC ζ hζ, hC' ζ hζ]

theorem fourSum_zero_one (h : IsDensity Θ σ H) (hm : HasMassN n σ H) (φ : 𝓓(bidisc, ℂ)) :
    fourSum n σ H (testDz 0 (testDzbar 1 φ)) = Θ.coeff 0 1 φ := by
  set ψ := testDz 0 (testDzbar 1 φ) with hψ
  set W := mixW n φ with hW
  set G := opFst (kerM n) W with hG
  have cG : ContDiffOn ℝ ∞ G bidisc := (regular_opM n).smooth _ (fstCompact_mixW φ)
  have e00 : ∀ ζ ∈ bidisc, adj00 n ψ ζ = 0 := fun ζ hζ ↦
    opFst_eq_zero_of_eq_zero (fun x hx ↦ by
      rw [← onSnd_opFst, hψ, testDz_zero_testDzbar_one]
      exact (onSnd_opE_dz (SndCompact.of_testFunction (testDz 0 φ)) hx).2) hζ
  have e11 : ∀ ζ ∈ bidisc, adj11 n ψ ζ = 0 := fun ζ hζ ↦ by
    have cV : FstCompact (onSnd (opFst (kerM n)) (testDzbar 1 φ)) :=
      fstCompact_onSnd (regular_opM n)
        (FstCompact.of_testFunction (testDzbar 1 φ)) (SndCompact.of_testFunction _)
    rw [adj11, ← onSnd_opFst,
      opFst_congr (fun x hx ↦ (show dz 0 (onSnd (opFst (kerM n)) (testDzbar 1 φ)) x =
        onSnd (opFst (kerM n)) ψ x from dz_zero_onSnd_opM_dzbar φ hx).symm) hζ]
    exact (opFst_kerE_dz cV hζ).1
  have e10 : ∀ ζ ∈ bidisc, adj10 n ψ ζ = dz 0 (dzbar 1 G) ζ := fun ζ hζ ↦ adj10_mixed φ hζ
  -- the derivatives of `G`
  set Y := dzbar 1 G
  set Z := dz 1 G with hZ
  have cY : ContDiffOn ℝ ∞ Y bidisc := contDiffOn_dzbar cG 1
  have cZ : ContDiffOn ℝ ∞ Z bidisc := contDiffOn_dz cG 1
  have yz : ∀ ζ ∈ bidisc, dz 1 Y ζ = dzbar 1 Z ζ := fun ζ hζ ↦
    dz_dzbar_comm (contDiffAt_two cG hζ) 1 1
  obtain ⟨DY, DZ, DY1, DY0, DZ0⟩ := decay_opM_mixW (n := n) φ
  have c1 : ∫ ζ, dz 0 Y ζ * H 1 0 ζ ∂σ = ∫ ζ, dz 1 Y ζ * H 0 0 ζ ∂σ :=
    integral_dz_eq_of_decayN h hm cY 1 0 0 DY0 DY DY1
  have c2 : ∫ ζ, dzbar 1 Z ζ * H 0 0 ζ ∂σ = ∫ ζ, dzbar 0 Z ζ * H 0 1 ζ ∂σ :=
    integral_dzbar_eq_of_decayN h hm cZ 0 0 1 (DY1.congr fun ζ hζ ↦ (yz ζ hζ).symm) DZ DZ0
  have i1 : Integrable (fun ζ ↦ dzbar 0 Z ζ * H 0 1 ζ) σ :=
    integrable_mul_of_smooth h hm DZ0 (contDiffOn_dzbar cZ 0)
  have i2 : Integrable (fun ζ ↦ (φ ζ - dzbar 0 Z ζ) * H 0 1 ζ) σ := by
    have i0 : Integrable (fun ζ ↦ φ ζ * H 0 1 ζ) σ :=
      integrable_mul_of_smooth h hm (decay_testFunction _ _ φ) φ.contDiff.contDiffOn
    simp only [sub_mul]
    exact i0.sub i1
  have f01 : ∀ ζ ∈ bidisc, adj01 n ψ ζ = φ ζ - dzbar 0 Z ζ := fun ζ hζ ↦ by
    rw [hψ, adj01_mixed φ hζ, hZ, hG, hW, dzbar_zero_dz_one_mixed φ hζ]; ring
  rw [fourSum, h.integral_eq_zero 0 0 e00, h.integral_congr 0 1 f01, h.integral_congr 1 0 e10,
    h.integral_eq_zero 1 1 e11, zero_add, add_zero, c1,
    h.integral_congr 0 0 yz, c2, h.coeff_eq, ← integral_add i2 i1]
  exact integral_congr_ae (ae_of_all _ fun ζ ↦ by ring)

/-! ## The two-variable kernels and Fubini -/

/-- `K` represents the adjoint operator `A` on test functions, with decay `ρ₁^a ρ₂^b`. -/
structure Represents (K : ℂ × ℂ → ℂ × ℂ → ℂ) (A : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ) (a b : ℕ) :
    Prop where
  measurable : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ K q.2 q.1
  bound : ∀ ψ : 𝓓(bidisc, ℂ), ∃ C : ℝ≥0, ∀ ζ ∈ bidisc,
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖K ζ z * ψ z‖ₑ ≤ C * ENNReal.ofReal (rho ζ.1 ^ a * rho ζ.2 ^ b)
  eq : ∀ ψ : 𝓓(bidisc, ℂ), ∀ ζ ∈ bidisc,
    ∫ z in (bidisc : Set (ℂ × ℂ)), K ζ z * ψ z = A ψ ζ

/-- The product `k₁ ⊗ k₂`. -/
def tensor (k₁ k₂ : ℂ → ℂ → ℂ) (ζ z : ℂ × ℂ) : ℂ := k₁ ζ.1 z.1 * k₂ ζ.2 z.2

theorem represents_tensor {k₁ k₂ : ℂ → ℂ → ℂ} {a b : ℕ} (hk₁ : KernelDecay k₁ a)
    (hk₂ : KernelDecay k₂ b) :
    Represents (tensor k₁ k₂) (fun ψ ↦ opFst k₁ (opSnd k₂ ψ)) a b where
  measurable := by
    have h1 : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ k₁ q.2.1 q.1.1 :=
      hk₁.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
    have h2 : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ k₂ q.2.2 q.1.2 :=
      hk₂.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact h1.mul h2
  bound ψ := lintegral_tensor_le hk₁ hk₂ ψ
  eq ψ _ hζ := integral_tensor_eq hk₁ hk₂ ψ hζ

theorem Represents.integrable {K A a b} (h : Represents K A a b) (ψ : 𝓓(bidisc, ℂ))
    (hζ : ζ ∈ bidisc) : IntegrableOn (fun z ↦ K ζ z * ψ z) bidisc := by
  obtain ⟨C, hC⟩ := h.bound ψ
  refine ⟨?_, (hC ζ hζ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  have hm : Measurable fun z ↦ K ζ z := h.measurable.comp (measurable_id.prodMk measurable_const)
  exact (hm.mul ψ.continuous.measurable).aestronglyMeasurable

theorem Represents.add {K K' A A' a b} (h : Represents K A a b) (h' : Represents K' A' a b) :
    Represents (fun ζ z ↦ K ζ z + K' ζ z) (fun ψ ζ ↦ A ψ ζ + A' ψ ζ) a b where
  measurable := h.measurable.add h'.measurable
  bound ψ := by
    obtain ⟨C, hC⟩ := h.bound ψ
    obtain ⟨C', hC'⟩ := h'.bound ψ
    refine ⟨C + C', fun ζ hζ ↦ ?_⟩
    have hm : Measurable fun z ↦ ‖K ζ z * ψ z‖ₑ :=
      ((h.measurable.comp (measurable_id.prodMk measurable_const)).mul
        ψ.continuous.measurable).eNorm
    calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖(K ζ z + K' ζ z) * ψ z‖ₑ
        ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (‖K ζ z * ψ z‖ₑ + ‖K' ζ z * ψ z‖ₑ) :=
          lintegral_mono fun z ↦ by rw [add_mul]; exact eNorm_add_le _ _
      _ = _ := lintegral_add_left hm _
      _ ≤ _ := add_le_add (hC ζ hζ) (hC' ζ hζ)
      _ = _ := by rw [ENNReal.coe_add, add_mul]
  eq ψ ζ hζ := by
    simp only [add_mul]
    rw [integral_add (h.integrable ψ hζ) (h'.integrable ψ hζ), h.eq ψ ζ hζ, h'.eq ψ ζ hζ]

theorem Represents.neg {K A a b} (h : Represents K A a b) :
    Represents (fun ζ z ↦ -K ζ z) (fun ψ ζ ↦ -A ψ ζ) a b where
  measurable := h.measurable.neg
  bound ψ := by simpa only [neg_mul, eNorm_neg] using h.bound ψ
  eq ψ ζ hζ := by simp only [neg_mul, integral_neg, h.eq ψ ζ hζ]

/-- The two-variable kernels of the solution. -/
def kerK (n : ℕ) (j k : Fin 2) : ℂ × ℂ → ℂ × ℂ → ℂ :=
  if j = 0 then
    if k = 0 then tensor (kerM n) (kerE n)
    else fun ζ z ↦ -(tensor (kerSingc n) (kerTc n) ζ z + tensor (kerT n) (kerSing n) ζ z +
      tensor (kerT n) (kerTc n) ζ z)
  else
    if k = 0 then tensor (kerSing n) (kerSingc n) else tensor (kerE n) (kerM n)

/-- The adjoint operators, indexed. -/
def adj (n : ℕ) (j k : Fin 2) : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ :=
  if j = 0 then if k = 0 then adj00 n else adj01 n else if k = 0 then adj10 n else adj11 n

theorem represents_kerK (n : ℕ) (j k : Fin 2) :
    Represents (kerK n j k) (adj n j k) (n + wexp 0 j k) (n + wexp 1 j k) := by
  fin_cases j <;> fin_cases k
  · exact represents_tensor (kernelDecay_kerM n) (kernelDecay_kerE n)
  · exact (((represents_tensor (kernelDecay_kerSingc n) (kernelDecay_kerTc n)).add
      (represents_tensor (kernelDecay_kerT n) (kernelDecay_kerSing n))).add
      (represents_tensor (kernelDecay_kerT n) (kernelDecay_kerTc n))).neg
  · exact represents_tensor (kernelDecay_kerSing n) (kernelDecay_kerSingc n)
  · exact represents_tensor (kernelDecay_kerE n) (kernelDecay_kerM n)

/-- The explicit solution, before taking the real part. -/
def vsol (n : ℕ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∑ j, ∑ k, ∫ ζ, kerK n j k ζ z * H j k ζ ∂σ

theorem measurable_vsol (h : IsDensity Θ σ H) : Measurable (vsol n σ H) := by
  have := h.sigmaFinite
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  have hm : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ kerK n j k q.2 q.1 * H j k q.2 :=
    (represents_kerK n j k).measurable.mul ((h.measurable j k).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := σ)).measurable

/-- Fubini for one of the four terms. -/
theorem integral_term_mul (h : IsDensity Θ σ H) (hm : HasMassN n σ H) (j k : Fin 2)
    (ψ : 𝓓(bidisc, ℂ)) :
    IntegrableOn (fun z ↦ (∫ ζ, kerK n j k ζ z * H j k ζ ∂σ) * ψ z) bidisc ∧
    ∫ z in (bidisc : Set (ℂ × ℂ)), (∫ ζ, kerK n j k ζ z * H j k ζ ∂σ) * ψ z =
      ∫ ζ, adj n j k ψ ζ * H j k ζ ∂σ := by
  have := h.sigmaFinite
  have hR := represents_kerK n j k
  obtain ⟨C, hC⟩ := hR.bound ψ
  have hK : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ kerK n j k q.2 q.1 * H j k q.2 :=
    hR.measurable.mul ((h.measurable j k).comp measurable_snd)
  have hfin : ∫⁻ ζ, (∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖kerK n j k ζ z * H j k ζ * ψ z‖ₑ) ∂σ <
      ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦ C *
      (ENNReal.ofReal (rho ζ.1 ^ (n + wexp 0 j k) * rho ζ.2 ^ (n + wexp 1 j k)) *
        ‖H j k ζ‖ₑ)) ?_) ?_
    · filter_upwards [h.ae_mem] with ζ hζ
      calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖kerK n j k ζ z * H j k ζ * ψ z‖ₑ
          = (∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖kerK n j k ζ z * ψ z‖ₑ) * ‖H j k ζ‖ₑ := by
            rw [← lintegral_mul_const' _ _ eNorm_ne_top]
            refine lintegral_congr fun z ↦ ?_
            rw [← eNorm_mul]; congr 1; ring
        _ ≤ C * ENNReal.ofReal (rho ζ.1 ^ (n + wexp 0 j k) * rho ζ.2 ^ (n + wexp 1 j k)) *
              ‖H j k ζ‖ₑ := by gcongr; exact hC ζ hζ
        _ = _ := mul_assoc _ _ _
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hm j k)
  obtain ⟨-, h1, h2⟩ := integral_mul_eq_of_lintegral_lt_top hK ψ.continuous.measurable hfin
  refine ⟨h1, h2.trans (integral_congr_ae ?_)⟩
  filter_upwards [h.ae_mem] with ζ hζ
  rw [← hR.eq ψ ζ hζ, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

theorem integral_vsol_mul (h : IsDensity Θ σ H) (hm : HasMassN n σ H) (ψ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), vsol n σ H z * ψ z = fourSum n σ H ψ := by
  have i := fun j k ↦ (integral_term_mul h hm j k ψ).1
  have e := fun j k ↦ (integral_term_mul h hm j k ψ).2
  simp only [vsol, Fin.sum_univ_two, add_mul]
  have i0 : IntegrableOn (fun z ↦ (∫ ζ, kerK n 0 0 ζ z * H 0 0 ζ ∂σ) * ψ z +
      (∫ ζ, kerK n 0 1 ζ z * H 0 1 ζ ∂σ) * ψ z) bidisc := (i 0 0).add (i 0 1)
  have i1 : IntegrableOn (fun z ↦ (∫ ζ, kerK n 1 0 ζ z * H 1 0 ζ ∂σ) * ψ z +
      (∫ ζ, kerK n 1 1 ζ z * H 1 1 ζ ∂σ) * ψ z) bidisc := (i 1 0).add (i 1 1)
  rw [integral_add i0 i1, integral_add (i 0 0) (i 0 1), integral_add (i 1 0) (i 1 1),
    e 0 0, e 0 1, e 1 0, e 1 1, fourSum, ← add_assoc]
  rfl

/-- `∫ v ∂_j ∂̄_k φ = θ_jk(φ)`. -/
theorem coeff_eq_integral_vsol (h : IsDensity Θ σ H) (hm : HasMassN n σ H) (j k : Fin 2)
    (φ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), vsol n σ H z * dz j (dzbar k φ) z = Θ.coeff j k φ := by
  have e := integral_vsol_mul h hm (testDz j (testDzbar k φ))
  refine e.trans ?_
  fin_cases j <;> fin_cases k
  · exact fourSum_zero_zero h hm φ
  · exact fourSum_zero_one h hm φ
  · exact fourSum_one_zero h φ
  · exact fourSum_one_one h hm φ

/-- The real part of `v` is a solution, since `Θ` is Hermitian. -/
theorem isSolution_re_vsol (h : IsDensity Θ σ H) (hm : HasMassN n σ H)
    (hv : LocallyIntegrableOn (vsol n σ H) bidisc) :
    IsSolution Θ fun z ↦ (vsol n σ H z).re := by
  refine ⟨fun x hx ↦ ?_, fun j k φ ↦ ?_⟩
  · obtain ⟨s, hs, hi⟩ := hv x hx
    exact ⟨s, hs, Integrable.re hi⟩
  have hint : ∀ (j k : Fin 2) (φ : 𝓓(bidisc, ℂ)),
      IntegrableOn (fun z ↦ vsol n σ H z * dz j (dzbar k φ) z) bidisc := by
    intro j k φ
    have := fun a b ↦ (integral_term_mul h hm a b (testDz j (testDzbar k φ))).1
    have hs := Integrable.add ((this 0 0).add (this 0 1)) ((this 1 0).add (this 1 1))
    refine hs.congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, vsol, Fin.sum_univ_two, add_mul]
    rfl
  -- the conjugate of `v` solves the equation
  have hc : ∀ z, conj (dz k (dzbar j (conjTest φ)) z) = dz j (dzbar k φ) z := fun z ↦ by
    have e1 : dzbar j (conjTest φ) = fun x ↦ conj (dz j φ x) :=
      funext fun x ↦ dzbar_conj j φ x
    have e2 : conj (dz k (fun x ↦ conj (dz j φ x)) z) = dzbar k (dz j φ) z := by
      rw [dz_conj, conj_conj]
    rw [e1, e2, ← dz_dzbar_comm (φ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
  have hθ : conj (Θ.coeff k j (conjTest φ)) = Θ.coeff j k φ := by
    rw [h.coeff_eq, h.coeff_eq, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [conjTest_apply, h.conj_symm])
  have e2 : ∫ z in (bidisc : Set (ℂ × ℂ)), conj (vsol n σ H z) * dz j (dzbar k φ) z =
      Θ.coeff j k φ := by
    rw [← hθ, ← coeff_eq_integral_vsol h hm k j (conjTest φ), ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [map_mul, hc]
  have i1 := hint j k φ
  have i2 : IntegrableOn (fun z ↦ conj (vsol n σ H z) * dz j (dzbar k φ) z) bidisc := by
    have := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint k j (conjTest φ))
    refine this.congr (ae_of_all _ fun z ↦ ?_)
    change conj (vsol n σ H z * dz k (dzbar j (conjTest φ)) z) = _
    rw [map_mul, hc]
  have e3 : ∀ z, ((vsol n σ H z).re : ℂ) * dz j (dzbar k φ) z =
      (1 / 2) * (vsol n σ H z * dz j (dzbar k φ) z +
        conj (vsol n σ H z) * dz j (dzbar k φ) z) := fun z ↦ by
    rw [re_eq_add_conj]; ring
  simp only [e3]
  rw [integral_const_mul, integral_add i1 i2, coeff_eq_integral_vsol h hm, e2]
  ring

end Tesi.Growth.Sym
