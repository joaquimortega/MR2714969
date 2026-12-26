/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Fubini
public import TesiOrtegaCerda.Chapter2.Andersson.Current.Kernels
public import TesiOrtegaCerda.Chapter2.Andersson.Current.MKernel
public import TesiOrtegaCerda.Chapter2.Andersson.CurrentDefs
public import TesiOrtegaCerda.Chapter2.Andersson.Formula

/-!
# Andersson's formula for currents: the terms of `Π` and of `L`

Apart from the slice term, `L` is a sum of seven integrals against product kernels, and `Π` of
three.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff

namespace Tesi.Andersson

open ZB

/-- A product kernel `a(ζ₁, z₁) b(ζ₂, z₂)`, of orders `p` and `q`. -/
structure KerTerm where
  /-- The kernel in the first variable. -/
  a : ℂ → ℂ → ℂ
  /-- The kernel in the second variable. -/
  b : ℂ → ℂ → ℂ
  /-- The order of `a`. -/
  p : ℕ
  /-- The order of `b`. -/
  q : ℕ
  /-- `a` is admissible. -/
  ha : NiceKer a p
  /-- `b` is admissible. -/
  hb : NiceKer b q

/-- The kernel of the term. -/
def KerTerm.ker (T : KerTerm) (ζ z : ℂ × ℂ) : ℂ := T.a ζ.1 z.1 * T.b ζ.2 z.2

/-- The three terms of `Π`. -/
def piTerm : Fin 3 → KerTerm :=
  ![⟨bKer, bKer, 0, 0, niceKer_bKer, niceKer_bKer⟩,
    ⟨_, _, 0, 0, niceKer_bKer.conj, niceKer_bKer.conj⟩,
    ⟨_, _, 0, 0, niceKer_one.const_mul (-(1 / Real.pi)), niceKer_one.const_mul (1 / Real.pi)⟩]

/-- The seven terms of `L` that are integrals against product kernels. -/
def lTerm : Fin 7 → KerTerm :=
  ![⟨_, _, 0, 2, niceKer_one.const_mul (1 / Real.pi : ℝ), niceKer_mKer⟩,
    ⟨_, _, 2, 0, niceKer_mKer.const_mul (1 / Real.pi : ℝ), niceKer_one⟩,
    ⟨tKer, sKer, 1, 1, niceKer_tKer, niceKer_sKer⟩,
    ⟨_, _, 1, 1, niceKer_sKer.conj, niceKer_tKer.conj⟩,
    ⟨_, _, 1, 1, niceKer_tKer.const_mul (-1), niceKer_tKer.conj⟩,
    ⟨_, _, 2, 0, niceKer_mKer.const_mul (-1), niceKer_bKer.conj⟩,
    ⟨_, _, 1, 1, niceKer_tKer.conj, niceKer_sKer.conj⟩]

/-- The first index of the coefficient in the terms of `L`. -/
def lj : Fin 7 → Fin 2 := ![1, 0, 0, 0, 0, 0, 1]

/-- The second index of the coefficient in the terms of `L`. -/
def lk : Fin 7 → Fin 2 := ![1, 0, 1, 1, 1, 0, 0]

/-- The seven kernels are integrable in `ζ`. -/
lemma integrableOn_lTerm (i : Fin 7) {z : ℂ × ℂ} (hz : z ∈ (bidisc : Set (ℂ × ℂ))) :
    IntegrableOn (fun x ↦ (lTerm i).a x z.1) disc ∧
      IntegrableOn (fun x ↦ (lTerm i).b x z.2) disc := by
  have h1 : z.1 ∈ disc := hz.1
  have h2 : z.2 ∈ disc := hz.2
  have he : ∀ c : ℂ, IntegrableOn (fun _ : ℂ ↦ c * 1) disc := fun c ↦
    integrableOn_disc_of_continuousOn continuousOn_const
  fin_cases i
  · exact ⟨he _, integrableOn_mK h2⟩
  · exact ⟨(integrableOn_mK h1).const_mul _,
      integrableOn_disc_of_continuousOn continuousOn_const⟩
  · exact ⟨integrableOn_tK h1, integrableOn_sKer h2⟩
  · exact ⟨integrableOn_scK h1, integrableOn_tcK h2⟩
  · exact ⟨(integrableOn_tK h1).const_mul _, integrableOn_tcK h2⟩
  · exact ⟨(integrableOn_mK h1).const_mul _, integrableOn_bcK h2⟩
  · exact ⟨integrableOn_tcK h1, integrableOn_scK h2⟩

/-- `L` on a smooth function as a sum of the seven terms and the slice term. -/
lemma anderssonSolution_eq_sum {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hz : z ∈ (bidisc : Set (ℂ × ℂ)))
    (hθ : ∀ j k, ContinuousOn (dz j (dzbar k u)) cbidisc) :
    anderssonSolution u z =
      (∑ i, ∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm i).ker ζ z * dz (lj i) (dzbar (lk i) u) ζ)
        + ∫ w in disc, mKer w z.1 * dz 0 (dzbar 0 u) (w, z.2) := by
  have hi : ∀ i j k, IntegrableOn (fun ζ ↦ (lTerm i).ker ζ z * dz j (dzbar k u) ζ)
      (bidisc : Set (ℂ × ℂ)) := fun i j k ↦
    integrable_tensor (integrableOn_lTerm i hz).1 (integrableOn_lTerm i hz).2 (hθ j k)
  have e : ∫ ζ in (bidisc : Set (ℂ × ℂ)), (tKer ζ.1 z.1 * sKer ζ.2 z.2 +
        conj (sKer ζ.1 z.1) * conj (tKer ζ.2 z.2) - tKer ζ.1 z.1 * conj (tKer ζ.2 z.2)) *
          dz 0 (dzbar 1 u) ζ
      = (∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 2).ker ζ z * dz 0 (dzbar 1 u) ζ)
        + (∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 3).ker ζ z * dz 0 (dzbar 1 u) ζ)
        + ∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 4).ker ζ z * dz 0 (dzbar 1 u) ζ := by
    have h23 : IntegrableOn (fun ζ ↦ (lTerm 2).ker ζ z * dz 0 (dzbar 1 u) ζ
        + (lTerm 3).ker ζ z * dz 0 (dzbar 1 u) ζ) (bidisc : Set (ℂ × ℂ)) :=
      (hi 2 0 1).add (hi 3 0 1)
    rw [← integral_add (hi 2 0 1) (hi 3 0 1), ← integral_add h23 (hi 4 0 1)]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [KerTerm.ker, lTerm, Matrix.cons_val]
    ring
  have e5 : ∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 5).ker ζ z * dz 0 (dzbar 0 u) ζ
      = -∫ ζ in (bidisc : Set (ℂ × ℂ)), mKer ζ.1 z.1 * conj (bKer ζ.2 z.2) *
          dz 0 (dzbar 0 u) ζ := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [KerTerm.ker, lTerm, Matrix.cons_val]
    ring
  have e0 : ∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 0).ker ζ z * dz 1 (dzbar 1 u) ζ
      = ∫ ζ in (bidisc : Set (ℂ × ℂ)), (1 / Real.pi : ℝ) * mKer ζ.2 z.2 * dz 1 (dzbar 1 u) ζ := by
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp [KerTerm.ker, lTerm]
  have e1 : ∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 1).ker ζ z * dz 0 (dzbar 0 u) ζ
      = ∫ ζ in (bidisc : Set (ℂ × ℂ)), (1 / Real.pi : ℝ) * mKer ζ.1 z.1 * dz 0 (dzbar 0 u) ζ := by
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp [KerTerm.ker, lTerm]
  have e6 : ∫ ζ in (bidisc : Set (ℂ × ℂ)), (lTerm 6).ker ζ z * dz 1 (dzbar 0 u) ζ
      = ∫ ζ in (bidisc : Set (ℂ × ℂ)), conj (tKer ζ.1 z.1) * conj (sKer ζ.2 z.2) *
          dz 1 (dzbar 0 u) ζ := rfl
  have l : lj 0 = 1 ∧ lj 1 = 0 ∧ lj 2 = 0 ∧ lj 3 = 0 ∧ lj 4 = 0 ∧ lj 5 = 0 ∧ lj 6 = 1 ∧
      lk 0 = 1 ∧ lk 1 = 0 ∧ lk 2 = 1 ∧ lk 3 = 1 ∧ lk 4 = 1 ∧ lk 5 = 0 ∧ lk 6 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, k0, k1, k2, k3, k4, k5, k6⟩ := l
  rw [Fin.sum_univ_seven, j0, j1, j2, j3, j4, j5, j6, k0, k1, k2, k3, k4, k5, k6, e0, e1, e5, e6]
  simp only [anderssonSolution]
  rw [e]
  ring

/-- `Π` as a sum of three terms. -/
lemma pluriharmonicPart_eq_sum {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hi : ∀ i, IntegrableOn (fun ζ ↦ (piTerm i).ker ζ z * u ζ) (bidisc : Set (ℂ × ℂ))) :
    pluriharmonicPart u z =
      ∑ i, ∫ ζ in (bidisc : Set (ℂ × ℂ)), (piTerm i).ker ζ z * u ζ := by
  have h01 : IntegrableOn (fun ζ ↦ (piTerm 0).ker ζ z * u ζ + (piTerm 1).ker ζ z * u ζ)
      (bidisc : Set (ℂ × ℂ)) := (hi 0).add (hi 1)
  rw [Fin.sum_univ_three, ← integral_add (hi 0) (hi 1), ← integral_add h01 (hi 2),
    pluriharmonicPart]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [KerTerm.ker, piTerm, Matrix.cons_val, map_mul]
  ring

end Tesi.Andersson
