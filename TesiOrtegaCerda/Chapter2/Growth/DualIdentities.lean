/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Kernels
public import ZeroSetsBidisk.TestOperators

/-!
# The one-variable identities on test functions, for the weight `(1 - |ζ|²)ⁿ`

The operators with kernels `e`, `b`, `t`, `m` and `s` act on the first variable of a function that
is smooth on the bidisc with compact support in that variable. The operator of the singular kernel
`s` is written as `S F = D F - L ∂F`, with smooth `D` and the logarithmic kernel `L`, so that
smoothness and derivatives come from `ZeroSetsBidisk.TestOperators`.

The identities are: `S ∂̄F = -F`, `∂̄ S F = B F - F`, `T ∂̄F = 0`, `∂ T F = B F - E F`,
`E ∂F = E ∂̄F = 0`, `M ∂∂̄F = F`, `∂ M F = -(S F + T̄ F)`, and their conjugates.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal ComplexConjugate ContDiff Topology

namespace Tesi.Growth.Sym

open ZB

/-! ## The kernels of the conjugate operators, and the operators -/

/-- `t̄`. -/
def kerTc (n : ℕ) (ζ w : ℂ) : ℂ := conj (kerT n ζ w)

/-- `b̄`. -/
def kerBc (n : ℕ) (ζ w : ℂ) : ℂ := conj (kerB n ζ w)

/-- `D̄_N`. -/
def kerDc (N : ℕ) (ζ w : ℂ) : ℂ := conj (kerD N ζ w)

/-- `s̄`. -/
def kerSingc (n : ℕ) (ζ w : ℂ) : ℂ := conj (kerSing n ζ w)

/-- The operator `S` of the kernel `s`. -/
def opS (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ :=
  opFst (kerD (n + 1)) F ζ - opFst kerL (dz 0 F) ζ

/-- The operator `S̄`. -/
def opSc (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ :=
  opFst (kerDc (n + 1)) F ζ - opFst kerL (dzbar 0 F) ζ

/-- An operator in the first variable, made to act on the second one. -/
def onSnd (X : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ :=
  X (F ∘ Prod.swap) ζ.swap

theorem onSnd_opFst (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) : onSnd (opFst k) F = opSnd k F := rfl

variable {n : ℕ} {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ}

theorem contDiffOn_kerTc (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerTc n p.1 p.2) (disc ×ˢ disc) := (contDiffOn_kerT n).star

theorem contDiffOn_kerBc (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerBc n p.1 p.2) (disc ×ˢ disc) := (contDiffOn_kerB n).star

theorem contDiffOn_kerDc (N : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ kerDc N p.1 p.2) (disc ×ˢ disc) := (contDiffOn_kerD N).star

/-! ## Commutation with the derivatives in the other variable -/

/-- The properties of an operator in the first variable that let it be combined with an operator
in the second one. -/
structure Regular (X : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ) : Prop where
  smooth : ∀ F, FstCompact F → ContDiffOn ℝ ∞ (X F) bidisc
  dz_one : ∀ F, FstCompact F → ∀ ζ ∈ bidisc, dz 1 (X F) ζ = X (dz 1 F) ζ
  dzbar_one : ∀ F, FstCompact F → ∀ ζ ∈ bidisc, dzbar 1 (X F) ζ = X (dzbar 1 F) ζ
  vanish : ∀ (F : ℂ × ℂ → ℂ) (U : Set ℂ), IsOpen U → (∀ x ∈ disc, ∀ y ∈ U, F (x, y) = 0) →
    ∀ x ∈ disc, ∀ y ∈ U, X F (x, y) = 0

theorem opFst_vanish (k : ℂ → ℂ → ℂ) {F : ℂ × ℂ → ℂ} {U : Set ℂ}
    (h : ∀ x ∈ disc, ∀ y ∈ U, F (x, y) = 0) {x y : ℂ} (hy : y ∈ U) : opFst k F (x, y) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by rw [h w hw y hy, mul_zero]

theorem dz_vanish {F : ℂ × ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ x ∈ disc, ∀ y ∈ U, F (x, y) = 0) (j : Fin 2) :
    (∀ x ∈ disc, ∀ y ∈ U, dz j F (x, y) = 0) ∧ ∀ x ∈ disc, ∀ y ∈ U, dzbar j F (x, y) = 0 := by
  have h0 : ∀ x ∈ disc, ∀ y ∈ U, fderiv ℝ F (x, y) = 0 := fun x hx y hy ↦ by
    have : F =ᶠ[𝓝 (x, y)] fun _ ↦ 0 := by
      filter_upwards [(isOpen_disc.prod hU).mem_nhds (mk_mem_prod hx hy)] with p hp
      exact h p.1 hp.1 p.2 hp.2
    rw [this.fderiv_eq]; simp
  exact ⟨fun x hx y hy ↦ by simp [dz, h0 x hx y hy],
    fun x hx y hy ↦ by simp [dzbar, h0 x hx y hy]⟩

theorem regular_opFst {k : ℂ → ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc)) : Regular (opFst k) where
  smooth _ hF := contDiffOn_opFst_of_smooth hk hF
  dz_one _ hF _ hζ := (dz_one_opFst_of_smooth hk hF hζ).1
  dzbar_one _ hF _ hζ := (dz_one_opFst_of_smooth hk hF hζ).2
  vanish _ _ _ h _ _ _ hy := opFst_vanish k h hy

theorem regular_opM (n : ℕ) : Regular (opFst (kerM n)) := by
  have hdec : ∀ G, FstCompact G → ∀ ζ ∈ bidisc,
      opFst (kerM n) G ζ = opFst kerL G ζ + opFst (kerS n) G ζ := by
    intro G hG ζ hζ
    rw [opFst, opFst, opFst, ← integral_add (integrable_opFst_kerL hG hζ)
      (integrable_opFst_of_smooth (contDiffOn_kerS n) hG hζ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume ζ.1)] with w hw hne
    rw [kerM_eq_add hζ.1 hw hne.symm, add_mul]
  have hd : ∀ G, FstCompact G → ∀ ζ ∈ bidisc,
      dz 1 (opFst (kerM n) G) ζ = opFst (kerM n) (dz 1 G) ζ ∧
        dzbar 1 (opFst (kerM n) G) ζ = opFst (kerM n) (dzbar 1 G) ζ := by
    intro G hG ζ hζ
    have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL hG) hζ
    have h2 := differentiableAt_of_contDiffOn
      (contDiffOn_opFst_of_smooth (contDiffOn_kerS n) hG) hζ
    have h3 : EqOn (opFst (kerM n) G) (fun ζ ↦ opFst kerL G ζ + opFst (kerS n) G ζ) bidisc :=
      fun ζ hζ ↦ hdec G hG ζ hζ
    have h4 := dz_opFst_kerL hG 1 hζ
    have h5 := dz_one_opFst_of_smooth (contDiffOn_kerS n) hG hζ
    rw [dz_congr h3 1 hζ, dzbar_congr h3 1 hζ, (dz_add h1 h2 1).1, (dz_add h1 h2 1).2,
      h4.1, h4.2, h5.1, h5.2, hdec _ (hG.dz 1) ζ hζ, hdec _ (hG.dzbar 1) ζ hζ]
    exact ⟨rfl, rfl⟩
  exact
    { smooth := fun F hF ↦ ((contDiffOn_opFst_kerL hF).add
        (contDiffOn_opFst_of_smooth (contDiffOn_kerS n) hF)).congr fun ζ hζ ↦ hdec F hF ζ hζ
      dz_one := fun F hF ζ hζ ↦ (hd F hF ζ hζ).1
      dzbar_one := fun F hF ζ hζ ↦ (hd F hF ζ hζ).2
      vanish := fun F U _ h x _ y hy ↦ opFst_vanish _ h hy }

theorem dz_sub {G₁ G₂ : ℂ × ℂ → ℂ} (h₁ : DifferentiableAt ℝ G₁ ζ) (h₂ : DifferentiableAt ℝ G₂ ζ)
    (j : Fin 2) : dz j (fun ζ ↦ G₁ ζ - G₂ ζ) ζ = dz j G₁ ζ - dz j G₂ ζ ∧
      dzbar j (fun ζ ↦ G₁ ζ - G₂ ζ) ζ = dzbar j G₁ ζ - dzbar j G₂ ζ := by
  have h : fderiv ℝ (fun ζ ↦ G₁ ζ - G₂ ζ) ζ = fderiv ℝ G₁ ζ - fderiv ℝ G₂ ζ := fderiv_sub h₁ h₂
  constructor
  · simp only [dz, h, _root_.sub_apply]; ring
  · simp only [dzbar, h, _root_.sub_apply]; ring

theorem regular_opS (n : ℕ) : Regular (opS n) := by
  have hk := contDiffOn_kerD (n + 1)
  have hs : ∀ G, FstCompact G → ContDiffOn ℝ ∞ (opS n G) bidisc := fun G hG ↦
    (contDiffOn_opFst_of_smooth hk hG).sub (contDiffOn_opFst_kerL (hG.dz 0))
  have hd : ∀ G, FstCompact G → ∀ ζ ∈ bidisc,
      dz 1 (opS n G) ζ = opS n (dz 1 G) ζ ∧ dzbar 1 (opS n G) ζ = opS n (dzbar 1 G) ζ := by
    intro G hG ζ hζ
    have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_of_smooth hk hG) hζ
    have h2 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL (hG.dz 0)) hζ
    have h3 := dz_one_opFst_of_smooth hk hG hζ
    have h4 := dz_opFst_kerL (hG.dz 0) 1 hζ
    have e1 := opFst_congr (k := kerL) (F := dz 1 (dz 0 G)) (G := dz 0 (dz 1 G))
      (fun _ h ↦ dz_dz_comm (contDiffAt_two hG.contDiffOn h) 1 0) hζ
    have e2 := opFst_congr (k := kerL) (F := dzbar 1 (dz 0 G)) (G := dz 0 (dzbar 1 G))
      (fun _ h ↦ (dz_dzbar_comm (contDiffAt_two hG.contDiffOn h) 0 1).symm) hζ
    unfold opS
    rw [(dz_sub h1 h2 1).1, (dz_sub h1 h2 1).2, h3.1, h3.2, h4.1, h4.2, e1, e2]
    exact ⟨rfl, rfl⟩
  exact
    { smooth := hs
      dz_one := fun F hF ζ hζ ↦ (hd F hF ζ hζ).1
      dzbar_one := fun F hF ζ hζ ↦ (hd F hF ζ hζ).2
      vanish := fun F U hU h x _ y hy ↦ by
        rw [opS, opFst_vanish _ h hy, opFst_vanish _ (dz_vanish hU h 0).1 hy, sub_zero] }

theorem regular_opSc (n : ℕ) : Regular (opSc n) := by
  have hk := contDiffOn_kerDc (n + 1)
  have hs : ∀ G, FstCompact G → ContDiffOn ℝ ∞ (opSc n G) bidisc := fun G hG ↦
    (contDiffOn_opFst_of_smooth hk hG).sub (contDiffOn_opFst_kerL (hG.dzbar 0))
  have hd : ∀ G, FstCompact G → ∀ ζ ∈ bidisc,
      dz 1 (opSc n G) ζ = opSc n (dz 1 G) ζ ∧ dzbar 1 (opSc n G) ζ = opSc n (dzbar 1 G) ζ := by
    intro G hG ζ hζ
    have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_of_smooth hk hG) hζ
    have h2 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL (hG.dzbar 0)) hζ
    have h3 := dz_one_opFst_of_smooth hk hG hζ
    have h4 := dz_opFst_kerL (hG.dzbar 0) 1 hζ
    have e1 := opFst_congr (k := kerL) (F := dz 1 (dzbar 0 G)) (G := dzbar 0 (dz 1 G))
      (fun _ h ↦ dz_dzbar_comm (contDiffAt_two hG.contDiffOn h) 1 0) hζ
    have e2 := opFst_congr (k := kerL) (F := dzbar 1 (dzbar 0 G)) (G := dzbar 0 (dzbar 1 G))
      (fun _ h ↦ dzbar_dzbar_comm (contDiffAt_two hG.contDiffOn h) 1 0) hζ
    unfold opSc
    rw [(dz_sub h1 h2 1).1, (dz_sub h1 h2 1).2, h3.1, h3.2, h4.1, h4.2, e1, e2]
    exact ⟨rfl, rfl⟩
  exact
    { smooth := hs
      dz_one := fun F hF ζ hζ ↦ (hd F hF ζ hζ).1
      dzbar_one := fun F hF ζ hζ ↦ (hd F hF ζ hζ).2
      vanish := fun F U hU h x _ y hy ↦ by
        rw [opSc, opFst_vanish _ h hy, opFst_vanish _ (dz_vanish hU h 0).2 hy, sub_zero] }

/-! ## Conjugation -/

theorem conj_opFst_kerM (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst (kerM n) F ζ) = opFst (kerM n) (fun ζ ↦ conj (F ζ)) ζ := by
  rw [conj_opFst]; simp only [kerM, conj_ofReal]; rfl

theorem conj_opFst_kerT (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst (kerT n) F ζ) = opFst (kerTc n) (fun ζ ↦ conj (F ζ)) ζ := by
  rw [conj_opFst]; rfl

theorem conj_opFst_kerTc (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst (kerTc n) F ζ) = opFst (kerT n) (fun ζ ↦ conj (F ζ)) ζ := by
  rw [conj_opFst]; simp only [kerTc, conj_conj]

theorem conj_opFst_kerB (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst (kerB n) F ζ) = opFst (kerBc n) (fun ζ ↦ conj (F ζ)) ζ := by
  rw [conj_opFst]; rfl

theorem conj_opFst_kerE (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst (kerE n) F ζ) = opFst (kerE n) (fun ζ ↦ conj (F ζ)) ζ := by
  have h : ∀ ζ w, conj (kerE n ζ w) = kerE n ζ w := fun ζ w ↦ by
    have h1 : conj (n + 1 : ℂ) = n + 1 := by rw [map_add, map_natCast, map_one]
    simp only [kerE, map_mul, map_div₀, map_pow, conj_ofReal, h1]
  rw [conj_opFst]; simp only [h]

theorem conj_opFst_kerL (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst kerL F ζ) = opFst kerL (fun ζ ↦ conj (F ζ)) ζ := by
  rw [conj_opFst]; simp only [kerL, conj_ofReal]; rfl

theorem conj_opS (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opS n F ζ) = opSc n (fun ζ ↦ conj (F ζ)) ζ := by
  have h : (fun ζ ↦ conj (dz 0 F ζ)) = dzbar 0 fun ζ ↦ conj (F ζ) :=
    funext fun ζ ↦ (dzbar_conj 0 F ζ).symm
  rw [opS, opSc, map_sub, conj_opFst_kerL, h, conj_opFst]
  rfl

theorem conj_opSc (n : ℕ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opSc n F ζ) = opS n (fun ζ ↦ conj (F ζ)) ζ := by
  have h := conj_opS n (fun ζ ↦ conj (F ζ)) ζ
  simp only [conj_conj] at h
  rw [← h, conj_conj]

/-! ## The identities -/

/-- `∫ k ∂̄F = 0` for a kernel holomorphic in `w`, and similarly for `∂`. -/
theorem opFst_dzbar_eq_zero {k : ℂ → ℂ → ℂ}
    (hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ k p.1 p.2) (disc ×ˢ disc))
    (h : ∀ z ∈ disc, ∀ w ∈ disc, ∃ a, HasWirtAt (fun w ↦ k z w) a 0 w)
    (hF : FstCompact F) (hζ : ζ ∈ bidisc) : opFst k (dzbar 0 F) ζ = 0 := by
  have h' := (opFst_dz (a := fun z w ↦ dz₁ (k z) w) (b := fun _ _ ↦ 0) hk
    (fun z hz w hw ↦ (h z hz w hw).choose_spec.self_left) hF hζ).2
  rw [h', opFst_zero, neg_zero]

/-- `E ∂F = E ∂̄F = 0`. -/
theorem opFst_kerE_dz (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    opFst (kerE n) (dz 0 F) ζ = 0 ∧ opFst (kerE n) (dzbar 0 F) ζ = 0 := by
  have h := opFst_dz (a := fun _ _ ↦ 0) (b := fun _ _ ↦ 0) (contDiffOn_kerE n)
    (fun z _ w _ ↦ HasWirtAt.const (kerE n z 0) w) hF hζ
  rw [h.1, h.2, opFst_zero, neg_zero]
  exact ⟨rfl, rfl⟩

/-- `T ∂̄F = 0`. -/
theorem opFst_kerT_dzbar (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    opFst (kerT n) (dzbar 0 F) ζ = 0 :=
  opFst_dzbar_eq_zero (contDiffOn_kerT n) (fun _ hz _ hw ↦ hasWirtAt_kerT_snd hz hw) hF hζ

/-- `T̄ ∂F = 0`. -/
theorem opFst_kerTc_dz (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    opFst (kerTc n) (dz 0 F) ζ = 0 := by
  have h := opFst_kerT_dzbar (n := n) hF.star hζ
  have h1 : dzbar 0 (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (dz 0 F ζ) :=
    funext fun ζ ↦ dzbar_conj 0 F ζ
  rw [h1] at h
  rw [← conj_conj (opFst (kerTc n) (dz 0 F) ζ), conj_opFst_kerTc, h, map_zero]

/-- `S ∂̄F = -F`. -/
theorem opS_dzbar (hF : FstCompact F) (hζ : ζ ∈ bidisc) : opS n (dzbar 0 F) ζ = -F ζ := by
  rw [opS, opFst_dzbar_eq_zero (contDiffOn_kerD _)
    (fun _ hz _ hw ↦ hasWirtAt_kerD_snd hz hw _) hF hζ, opFst_kerL_dz_dzbar hF hζ.2, zero_sub]

/-- `S̄ ∂F = -F`. -/
theorem opSc_dz (hF : FstCompact F) (hζ : ζ ∈ bidisc) : opSc n (dz 0 F) ζ = -F ζ := by
  have h := opS_dzbar (n := n) hF.star hζ
  have h1 : dzbar 0 (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (dz 0 F ζ) :=
    funext fun ζ ↦ dzbar_conj 0 F ζ
  rw [h1] at h
  rw [← conj_conj (opSc n (dz 0 F) ζ), conj_opSc, h, map_neg, conj_conj]

/-- `∂̄ S F = B F - F`. -/
theorem dzbar_opS (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dzbar 0 (opS n F) ζ = opFst (kerB n) F ζ - F ζ := by
  have hk := contDiffOn_kerD (n + 1)
  have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_of_smooth hk hF) hζ
  have h2 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL (hF.dz 0)) hζ
  have h3 := (dz_zero_opFst_of_smooth (b := kerB n) hk hF
    (a := fun z w ↦ dz₁ (fun z ↦ kerD (n + 1) z w) z)
    (fun z hz w hw ↦ by
      refine (hasWirtAt_kerD_fst hz hw (n + 1)).choose_spec.self_left.congr' rfl ?_
      simp only [kerB, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring) hζ).2
  have e := opFst_congr (k := kerL) (F := dzbar 0 (dz 0 F)) (G := dz 0 (dzbar 0 F))
    (fun _ h ↦ (dz_dzbar_comm (contDiffAt_two hF.contDiffOn h) 0 0).symm) hζ
  unfold opS
  rw [(dz_sub h1 h2 0).2, h3, (dz_opFst_kerL (hF.dz 0) 0 hζ).2, e, opFst_kerL_dz_dzbar hF hζ.2]

/-- `∂ S̄ F = B̄ F - F`. -/
theorem dz_opSc (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dz 0 (opSc n F) ζ = opFst (kerBc n) F ζ - F ζ := by
  have h := congrArg conj (dzbar_opS (n := n) hF.star hζ)
  have h1 : opS n (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (opSc n F ζ) :=
    funext fun ζ ↦ (conj_opSc n F ζ).symm
  rw [h1, dzbar_conj, conj_conj, map_sub, conj_opFst_kerB] at h
  simpa only [conj_conj] using h

/-- `∂ T F = B F - E F`. -/
theorem dz_opFst_kerT (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dz 0 (opFst (kerT n) F) ζ = opFst (kerB n) F ζ - opFst (kerE n) F ζ := by
  have h := (dz_zero_opFst_of_smooth (a := fun z w ↦ kerB n z w - kerE n z w)
    (b := fun z w ↦ dzbar₁ (fun z ↦ kerT n z w) z) (contDiffOn_kerT n) hF
    (fun z hz w hw ↦ (hasWirtAt_kerT_fst hz hw).choose_spec.self_right) hζ).1
  rw [h, opFst, opFst, opFst, ← integral_sub
    (integrable_opFst_of_smooth (contDiffOn_kerB n) hF hζ)
    (integrable_opFst_of_smooth (contDiffOn_kerE n) hF hζ)]
  exact integral_congr_ae (ae_of_all _ fun w ↦ sub_mul _ _ _)

/-- `∂̄ T̄ F = B̄ F - E F`. -/
theorem dzbar_opFst_kerTc (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dzbar 0 (opFst (kerTc n) F) ζ = opFst (kerBc n) F ζ - opFst (kerE n) F ζ := by
  have h := congrArg conj (dz_opFst_kerT (n := n) hF.star hζ)
  have h1 : opFst (kerT n) (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (opFst (kerTc n) F ζ) :=
    funext fun ζ ↦ (conj_opFst_kerTc n F ζ).symm
  rw [h1, dz_conj, conj_conj, map_sub, conj_opFst_kerB, conj_opFst_kerE] at h
  simpa only [conj_conj] using h

/-- `M ∂∂̄F = F`. -/
theorem opFst_kerM_dz_dzbar (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    opFst (kerM n) (dz 0 (dzbar 0 F)) ζ = F ζ := by
  have h1 := (opFst_dz (contDiffOn_kerS n) (fun z hz w hw ↦ hasWirtAt_kerS_snd hz hw)
    (hF.dzbar 0) hζ).1
  have h2 := opFst_dzbar_eq_zero (contDiffOn_kerD (n + 2))
    (fun _ hz _ hw ↦ hasWirtAt_kerD_snd hz hw _) hF hζ
  have h3 : opFst (kerM n) (dz 0 (dzbar 0 F)) ζ = opFst kerL (dz 0 (dzbar 0 F)) ζ +
      opFst (kerS n) (dz 0 (dzbar 0 F)) ζ := by
    have hG := (hF.dzbar 0).dz 0
    rw [opFst, opFst, opFst, ← integral_add (integrable_opFst_kerL hG hζ)
      (integrable_opFst_of_smooth (contDiffOn_kerS n) hG hζ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume ζ.1)] with w hw hne
    rw [kerM_eq_add hζ.1 hw hne.symm, add_mul]
  rw [h3, opFst_kerL_dz_dzbar hF hζ.2, h1, h2, neg_zero, add_zero]

/-- `∂ M F = -(S F + T̄ F)`. -/
theorem dz_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dz 0 (opFst (kerM n) F) ζ = -(opS n F ζ + opFst (kerTc n) F ζ) := by
  have hdec : EqOn (opFst (kerM n) F) (fun ζ ↦ opFst kerL F ζ + opFst (kerS n) F ζ) bidisc := by
    intro ζ hζ
    change _ = _ + _
    rw [opFst, opFst, opFst, ← integral_add (integrable_opFst_kerL hF hζ)
      (integrable_opFst_of_smooth (contDiffOn_kerS n) hF hζ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume ζ.1)] with w hw hne
    rw [kerM_eq_add hζ.1 hw hne.symm, add_mul]
  have h1 := differentiableAt_of_contDiffOn (contDiffOn_opFst_kerL hF) hζ
  have h2 := differentiableAt_of_contDiffOn
    (contDiffOn_opFst_of_smooth (contDiffOn_kerS n) hF) hζ
  have h3 := (dz_zero_opFst_of_smooth (contDiffOn_kerS n) hF
    (fun z hz w hw ↦ hasWirtAt_kerS_fst hz hw) hζ).1
  have h4 : opFst (dzS n) F ζ = -opFst (kerTc n) F ζ - opFst (kerD (n + 1)) F ζ := by
    have i1 : Integrable (fun w ↦ -(kerTc n ζ.1 w * F (w, ζ.2))) (volume.restrict disc) :=
      (integrable_opFst_of_smooth (contDiffOn_kerTc n) hF hζ).neg
    have i2 := integrable_opFst_of_smooth (contDiffOn_kerD (n + 1)) hF hζ
    simp only [opFst]
    rw [← integral_neg, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [dzS, kerTc]; ring
  rw [dz_congr hdec 0 hζ, (dz_add h1 h2 0).1, (dz_opFst_kerL hF 0 hζ).1, h3, h4, opS]
  ring

/-- `∂̄ M F = -(S̄ F + T F)`. -/
theorem dzbar_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dzbar 0 (opFst (kerM n) F) ζ = -(opSc n F ζ + opFst (kerT n) F ζ) := by
  have h := congrArg conj (dz_opFst_kerM (n := n) hF.star hζ)
  have h1 : opFst (kerM n) (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (opFst (kerM n) F ζ) :=
    funext fun ζ ↦ (conj_opFst_kerM n F ζ).symm
  rw [h1, dz_conj, conj_conj, map_neg, map_add, conj_opS, conj_opFst_kerTc] at h
  simpa only [conj_conj] using h

/-- `∂̄ M ∂F = F - T ∂F`. -/
theorem dzbar_opFst_kerM_dz (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dzbar 0 (opFst (kerM n) (dz 0 F)) ζ = F ζ - opFst (kerT n) (dz 0 F) ζ := by
  rw [dzbar_opFst_kerM (hF.dz 0) hζ, opSc_dz hF hζ]; ring

/-- `∂ M ∂̄F = F - T̄ ∂̄F`. -/
theorem dz_opFst_kerM_dzbar (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dz 0 (opFst (kerM n) (dzbar 0 F)) ζ = F ζ - opFst (kerTc n) (dzbar 0 F) ζ := by
  rw [dz_opFst_kerM (hF.dzbar 0) hζ, opS_dzbar hF hζ]; ring

/-- `∂∂̄ M F = F - B F - B̄ F + E F`. -/
theorem dz_dzbar_opFst_kerM (hF : FstCompact F) (hζ : ζ ∈ bidisc) :
    dz 0 (dzbar 0 (opFst (kerM n) F)) ζ =
      F ζ - opFst (kerB n) F ζ - opFst (kerBc n) F ζ + opFst (kerE n) F ζ := by
  have e : EqOn (dzbar 0 (opFst (kerM n) F))
      (fun ζ ↦ (-1) * (opSc n F ζ + opFst (kerT n) F ζ)) bidisc := fun ζ hζ ↦ by
    rw [dzbar_opFst_kerM hF hζ]
    exact (neg_one_mul _).symm
  have h1 := differentiableAt_of_contDiffOn ((regular_opSc n).smooth F hF) hζ
  have h2 := differentiableAt_of_contDiffOn
    (contDiffOn_opFst_of_smooth (contDiffOn_kerT n) hF) hζ
  have h3 : dz 0 (fun ζ ↦ (-1) * (opSc n F ζ + opFst (kerT n) F ζ)) ζ =
      -(dz 0 (opSc n F) ζ + dz 0 (opFst (kerT n) F) ζ) := by
    have h4 : HasFDerivAt (fun ζ ↦ (-1) * (opSc n F ζ + opFst (kerT n) F ζ))
        ((-1 : ℂ) • (fderiv ℝ (opSc n F) ζ + fderiv ℝ (opFst (kerT n) F) ζ)) ζ :=
      (h1.hasFDerivAt.add h2.hasFDerivAt).const_mul _
    simp only [dz, h4.fderiv, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    ring
  rw [dz_congr e 0 hζ, h3, dz_opSc hF hζ, dz_opFst_kerT hF hζ]
  ring

end Tesi.Growth.Sym
