/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Formula

/-!
# Theorem 1.4 (Andersson)

`u z = Π u z + L [i ∂∂̄u] z`. The eight terms of `L` are computed one by one as combinations of
the slice integrals `∫ k(a) u(a, z₂) da`, `∫ k(b) u(z₁, b) db` and of the double integrals
`∫∫ k₁(a) k₂(b) u(a, b)`, where `k` is one of the kernels of `E`, `B`, `B̄`.

## Implementation notes

* CORRECTION: in the thesis the kernel `k` (here `-s`) is printed with the wrong sign: it needs
  `z - ζ` in the denominator.
* CORRECTION: the kernel of `Π` has the constant `1 / π²`; the thesis prints `1 / π`, which is
  false already for `u = 1`.
* CORRECTION: the operator `L` is applied to `i∂∂̄u`; the thesis writes `∂∂̄u`.
* The thesis states the formula for less regular `u`; here `u` is of class `C²` on a ball of
  radius `R > 1`.
-/

public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology

namespace Tesi.Andersson

open ZB

variable {u : ℂ × ℂ → ℂ} {R : ℝ} {z : ℂ × ℂ}

/-- `∫∫ k₁(a) k₂(b) u(a, b)`, the first variable outside. -/
private def J (u : ℂ × ℂ → ℂ) (k₁ k₂ : ℂ → ℂ) : ℂ :=
  ∫ a in disc, k₁ a * ∫ b in disc, k₂ b * u (a, b)

namespace Data

variable (h : Data u R z)
include h

private lemma contOn : ContinuousOn u cbidisc :=
  h.contDiffOn.continuousOn.mono (cbidisc_subset_ball h.one_lt)

private lemma J_swap {k₁ k₂ : ℂ → ℂ} (h₁ : IntegrableOn k₁ disc) (h₂ : IntegrableOn k₂ disc) :
    ∫ b in disc, k₂ b * ∫ a in disc, k₁ a * u (a, b) = J u k₁ k₂ := by
  rw [J, ← integral_tensor_fst h₁ h₂ h.contOn, integral_tensor_snd h₁ h₂ h.contOn]

private lemma contOn_fst {b : ℂ} (hb : b ∈ disc) :
    ContinuousOn (fun a ↦ u (a, b)) (closedBall 0 1) :=
  h.contOn.comp (by fun_prop) fun _ ha ↦ mem_cbidisc_left ha hb

private lemma contOn_snd {a : ℂ} (ha : a ∈ disc) :
    ContinuousOn (fun b ↦ u (a, b)) (closedBall 0 1) :=
  h.contOn.comp (by fun_prop) fun _ hb ↦ ⟨disc_subset_closedBall ha, hb⟩

private lemma int_P {k : ℂ → ℂ} (hk : IntegrableOn k disc) :
    IntegrableOn (fun a ↦ k a * u (a, z.2)) disc :=
  integrableOn_disc_mul hk (h.contOn_fst h.snd_mem)

private lemma int_Q {k : ℂ → ℂ} (hk : IntegrableOn k disc) :
    IntegrableOn (fun b ↦ k b * u (z.1, b)) disc :=
  integrableOn_disc_mul hk (h.contOn_snd h.fst_mem)

/-! ### Derivatives -/

private lemma differentiableAt {a b : ℂ} (ha : a ∈ disc) (hb : b ∈ disc) :
    DifferentiableAt ℝ u (a, b) :=
  ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (cbidisc_subset_ball h.one_lt
    ⟨disc_subset_closedBall ha, disc_subset_closedBall hb⟩)))).differentiableAt two_ne_zero

private lemma differentiableAt_d {G : ℂ × ℂ → ℂ} (hG : ContDiffOn ℝ 1 G (ball 0 R)) {a b : ℂ}
    (ha : a ∈ disc) (hb : b ∈ disc) : DifferentiableAt ℝ G (a, b) :=
  ((hG.contDiffAt (isOpen_ball.mem_nhds (cbidisc_subset_ball h.one_lt
    ⟨disc_subset_closedBall ha, disc_subset_closedBall hb⟩)))).differentiableAt one_ne_zero

/-- `∂₁u` and `∂̄₁u` on a slice. -/
private lemma d_fst {a b : ℂ} (ha : a ∈ disc) (hb : b ∈ disc) :
    dz 0 u (a, b) = dz₁ (fun x ↦ u (x, b)) a ∧
      dzbar 0 u (a, b) = dzbar₁ (fun x ↦ u (x, b)) a :=
  dz_fst_eq (h.differentiableAt ha hb)

private lemma theta_fst {a b : ℂ} (ha : a ∈ disc) (hb : b ∈ disc) :
    dz 0 (dzbar 0 u) (a, b) = dz₁ (dzbar₁ fun x ↦ u (x, b)) a := by
  rw [(dz_fst_eq (h.differentiableAt_d (contDiffOn_dz h.contDiffOn 0).2 ha hb)).1]
  have he : (fun x ↦ dzbar 0 u (x, b)) =ᶠ[𝓝 a] dzbar₁ fun x ↦ u (x, b) := by
    filter_upwards [isOpen_disc.mem_nhds ha] with x hx
    exact (h.d_fst hx hb).2
  unfold dz₁
  rw [he.fderiv_eq]

private lemma theta_snd {a b : ℂ} (ha : a ∈ disc) (hb : b ∈ disc) :
    dz 1 (dzbar 1 u) (a, b) = dz₁ (dzbar₁ fun y ↦ u (a, y)) b := by
  rw [(dz_snd_eq (h.differentiableAt_d (contDiffOn_dz h.contDiffOn 1).2 ha hb)).1]
  have he : (fun y ↦ dzbar 1 u (a, y)) =ᶠ[𝓝 b] dzbar₁ fun y ↦ u (a, y) := by
    filter_upwards [isOpen_disc.mem_nhds hb] with y hy
    exact (dz_snd_eq (h.differentiableAt ha hy)).2
  unfold dz₁
  rw [he.fderiv_eq]

private lemma theta_01 {a b : ℂ} (ha : a ∈ disc) (hb : b ∈ disc) :
    dz 0 (dzbar 1 u) (a, b) = dzbar₁ (fun y ↦ dz 0 u (a, y)) b := by
  have h2 : ContDiffAt ℝ 2 u (a, b) :=
    h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (cbidisc_subset_ball h.one_lt
      ⟨disc_subset_closedBall ha, disc_subset_closedBall hb⟩))
  rw [dz_dzbar_comm h2]
  exact (dz_snd_eq (h.differentiableAt_d (contDiffOn_dz h.contDiffOn 0).1 ha hb)).2

private lemma theta_10 {a b : ℂ} (ha : a ∈ disc) (hb : b ∈ disc) :
    dz 1 (dzbar 0 u) (a, b) = dz₁ (fun y ↦ dzbar 0 u (a, y)) b :=
  (dz_snd_eq (h.differentiableAt_d (contDiffOn_dz h.contDiffOn 0).2 ha hb)).1

private lemma contOn_theta (j k : Fin 2) : ContinuousOn (dz j (dzbar k u)) cbidisc :=
  (continuousOn_dz_dz h.one_lt (contDiffOn_dz h.contDiffOn k).2 j).1

private lemma contOn_d (j : Fin 2) :
    ContinuousOn (dz j u) cbidisc ∧ ContinuousOn (dzbar j u) cbidisc :=
  continuousOn_dz_dz h.one_lt (h.contDiffOn.of_le one_le_two) j

/-! ### The identities on the slices of `u` -/

private lemma M_fst {b : ℂ} (hb : b ∈ disc) :
    ∫ a in disc, (mKer a z.1 : ℂ) * dz 0 (dzbar 0 u) (a, b) =
      u (z.1, b) - (∫ a in disc, bKer a z.1 * u (a, b)) -
        (∫ a in disc, conj (bKer a z.1) * u (a, b)) + ∫ a in disc, eK a * u (a, b) := by
  have e := integral_mKer_dz_dzbar h.one_lt (contDiffOn_slice_fst h.one_lt h.contDiffOn hb)
    h.fst_mem
  refine Eq.trans ?_ e
  exact setIntegral_congr_fun measurableSet_disc fun a ha ↦ by simp only [h.theta_fst ha hb]

private lemma M_snd {a : ℂ} (ha : a ∈ disc) :
    ∫ b in disc, (mKer b z.2 : ℂ) * dz 1 (dzbar 1 u) (a, b) =
      u (a, z.2) - (∫ b in disc, bKer b z.2 * u (a, b)) -
        (∫ b in disc, conj (bKer b z.2) * u (a, b)) + ∫ b in disc, eK b * u (a, b) := by
  have e := integral_mKer_dz_dzbar h.one_lt (contDiffOn_slice_snd h.one_lt h.contDiffOn ha)
    h.snd_mem
  refine Eq.trans ?_ e
  exact setIntegral_congr_fun measurableSet_disc fun b hb ↦ by simp only [h.theta_snd ha hb]

private lemma T_fst {b : ℂ} (hb : b ∈ disc) :
    ∫ a in disc, tKer a z.1 * dz 0 u (a, b) =
      (∫ a in disc, bKer a z.1 * u (a, b)) - ∫ a in disc, eK a * u (a, b) := by
  have e := integral_tKer_dz h.one_lt
    ((contDiffOn_slice_fst h.one_lt h.contDiffOn hb).of_le one_le_two) h.fst_mem
  refine Eq.trans ?_ e
  exact setIntegral_congr_fun measurableSet_disc fun a ha ↦ by simp only [(h.d_fst ha hb).1]

private lemma Tc_fst {b : ℂ} (hb : b ∈ disc) :
    ∫ a in disc, conj (tKer a z.1) * dzbar 0 u (a, b) =
      (∫ a in disc, conj (bKer a z.1) * u (a, b)) - ∫ a in disc, eK a * u (a, b) := by
  have e := integral_conj_tKer_dzbar h.one_lt
    ((contDiffOn_slice_fst h.one_lt h.contDiffOn hb).of_le one_le_two) h.fst_mem
  refine Eq.trans ?_ e
  exact setIntegral_congr_fun measurableSet_disc fun a ha ↦ by simp only [(h.d_fst ha hb).2]

private lemma Sc_fst {b : ℂ} (hb : b ∈ disc) :
    ∫ a in disc, conj (sKer a z.1) * dz 0 u (a, b) =
      u (z.1, b) - ∫ a in disc, conj (bKer a z.1) * u (a, b) := by
  have e := integral_conj_sKer_dz h.one_lt
    ((contDiffOn_slice_fst h.one_lt h.contDiffOn hb).of_le one_le_two) h.fst_mem
  refine Eq.trans ?_ e
  exact setIntegral_congr_fun measurableSet_disc fun a ha ↦ by simp only [(h.d_fst ha hb).1]

/-! ### The terms of `L` -/

private lemma term1 :
    ∫ x in (bidisc : Set (ℂ × ℂ)), eK x.1 * (mKer x.2 z.2 : ℂ) * dz 1 (dzbar 1 u) x =
      (∫ a in disc, eK a * u (a, z.2)) - J u eK (fun b ↦ bKer b z.2) -
        J u eK (fun b ↦ conj (bKer b z.2)) + J u eK eK := by
  have he := integrableOn_eK
  have h1 := integrableOn_bK h.snd_mem
  have h2 := integrableOn_bcK h.snd_mem
  have i0 := h.int_P he
  have i1 := integrableOn_fst he h1 h.contOn
  have i2 := integrableOn_fst he h2 h.contOn
  have i3 := integrableOn_fst he he h.contOn
  unfold J
  rw [integral_tensor_snd (k₂ := fun b ↦ (mKer b z.2 : ℂ)) he (integrableOn_mK h.snd_mem)
    (h.contOn_theta 1 1), ← integral_sub i0 i1, ← integral_sub (i0.fun_sub i1) i2,
    ← integral_add ((i0.fun_sub i1).fun_sub i2) i3]
  refine setIntegral_congr_fun measurableSet_disc fun a ha ↦ ?_
  simp only [h.M_snd ha]
  ring

private lemma term2 :
    ∫ x in (bidisc : Set (ℂ × ℂ)), (mKer x.1 z.1 : ℂ) * eK x.2 * dz 0 (dzbar 0 u) x =
      (∫ b in disc, eK b * u (z.1, b)) - J u (fun a ↦ bKer a z.1) eK -
        J u (fun a ↦ conj (bKer a z.1)) eK + J u eK eK := by
  have he := integrableOn_eK
  have h1 := integrableOn_bK h.fst_mem
  have h2 := integrableOn_bcK h.fst_mem
  have i0 := h.int_Q he
  have i1 := integrableOn_snd h1 he h.contOn
  have i2 := integrableOn_snd h2 he h.contOn
  have i3 := integrableOn_snd he he h.contOn
  rw [← h.J_swap h1 he, ← h.J_swap h2 he, ← h.J_swap he he,
    integral_tensor_fst (k₁ := fun a ↦ (mKer a z.1 : ℂ)) (integrableOn_mK h.fst_mem) he
    (h.contOn_theta 0 0), ← integral_sub i0 i1, ← integral_sub (i0.fun_sub i1) i2,
    ← integral_add ((i0.fun_sub i1).fun_sub i2) i3]
  refine setIntegral_congr_fun measurableSet_disc fun b hb ↦ ?_
  simp only [h.M_fst hb]
  ring

private lemma term3a :
    ∫ x in (bidisc : Set (ℂ × ℂ)), tKer x.1 z.1 * sKer x.2 z.2 * dz 0 (dzbar 1 u) x =
      (∫ a in disc, bKer a z.1 * u (a, z.2)) - (∫ a in disc, eK a * u (a, z.2)) -
        J u (fun a ↦ bKer a z.1) (fun b ↦ bKer b z.2) + J u eK (fun b ↦ bKer b z.2) := by
  have ht := integrableOn_tK h.fst_mem
  have hb := integrableOn_bK h.snd_mem
  have he := integrableOn_eK
  have h1 := integrableOn_bK h.fst_mem
  have hd := (h.contOn_d 0).1
  have i0 : IntegrableOn (fun a ↦ tKer a z.1 * dz 0 u (a, z.2)) disc :=
    integrableOn_disc_mul ht (hd.comp (by fun_prop) fun a ha ↦ mem_cbidisc_left ha h.snd_mem)
  have i1 := integrableOn_fst ht hb hd
  have e1 : ∫ a in disc, tKer a z.1 * ∫ b in disc, sKer b z.2 * dz 0 (dzbar 1 u) (a, b) =
      (∫ a in disc, tKer a z.1 * dz 0 u (a, z.2)) -
        ∫ a in disc, tKer a z.1 * ∫ b in disc, bKer b z.2 * dz 0 u (a, b) := by
    rw [← integral_sub i0 i1]
    refine setIntegral_congr_fun measurableSet_disc fun a ha ↦ ?_
    have e := integral_sKer_dzbar h.one_lt
      (contDiffOn_slice_snd h.one_lt (contDiffOn_dz h.contDiffOn 0).1 ha) h.snd_mem
    have e' : ∫ b in disc, sKer b z.2 * dz 0 (dzbar 1 u) (a, b) =
        dz 0 u (a, z.2) - ∫ b in disc, bKer b z.2 * dz 0 u (a, b) :=
      Eq.trans (setIntegral_congr_fun measurableSet_disc fun b hb ↦ by
        simp only [h.theta_01 ha hb]) e
    simp only [e']
    ring
  have e2 : ∫ a in disc, tKer a z.1 * ∫ b in disc, bKer b z.2 * dz 0 u (a, b) =
      J u (fun a ↦ bKer a z.1) (fun b ↦ bKer b z.2) - J u eK (fun b ↦ bKer b z.2) := by
    rw [← integral_tensor_snd ht hb hd, integral_tensor_fst ht hb hd, ← h.J_swap h1 hb,
      ← h.J_swap he hb, ← integral_sub (integrableOn_snd h1 hb h.contOn)
        (integrableOn_snd he hb h.contOn)]
    refine setIntegral_congr_fun measurableSet_disc fun b hb' ↦ ?_
    simp only [h.T_fst hb']
    ring
  rw [integral_tensor_snd (k₁ := fun a ↦ tKer a z.1) (k₂ := fun b ↦ sKer b z.2) ht
    (integrableOn_sKer h.snd_mem) (h.contOn_theta 0 1), e1, e2, h.T_fst h.snd_mem]
  ring

/-- `T̄₂` applied to `∂̄₂∂₁u`, then Fubini. -/
private lemma conj_t_snd {k : ℂ → ℂ} (hk : IntegrableOn k disc) :
    ∫ x in (bidisc : Set (ℂ × ℂ)), k x.1 * conj (tKer x.2 z.2) * dz 0 (dzbar 1 u) x =
      (∫ b in disc, conj (bKer b z.2) * ∫ a in disc, k a * dz 0 u (a, b)) -
        ∫ b in disc, eK b * ∫ a in disc, k a * dz 0 u (a, b) := by
  have htc := integrableOn_tcK h.snd_mem
  have hbc := integrableOn_bcK h.snd_mem
  have he := integrableOn_eK
  have hd := (h.contOn_d 0).1
  rw [integral_tensor_snd (k₂ := fun b ↦ conj (tKer b z.2)) hk htc (h.contOn_theta 0 1),
    ← integral_tensor_fst hk hbc hd, ← integral_tensor_fst hk he hd,
    integral_tensor_snd hk hbc hd, integral_tensor_snd hk he hd,
    ← integral_sub (integrableOn_fst hk hbc hd) (integrableOn_fst hk he hd)]
  refine setIntegral_congr_fun measurableSet_disc fun a ha ↦ ?_
  have e := integral_conj_tKer_dzbar h.one_lt
    (contDiffOn_slice_snd h.one_lt (contDiffOn_dz h.contDiffOn 0).1 ha) h.snd_mem
  have e' : ∫ b in disc, conj (tKer b z.2) * dz 0 (dzbar 1 u) (a, b) =
      (∫ b in disc, conj (bKer b z.2) * dz 0 u (a, b)) - ∫ b in disc, eK b * dz 0 u (a, b) :=
    Eq.trans (setIntegral_congr_fun measurableSet_disc fun b hb ↦ by
      simp only [h.theta_01 ha hb]) e
  simp only [e']
  ring

private lemma term3b :
    ∫ x in (bidisc : Set (ℂ × ℂ)),
        conj (sKer x.1 z.1) * conj (tKer x.2 z.2) * dz 0 (dzbar 1 u) x =
      (∫ b in disc, conj (bKer b z.2) * u (z.1, b)) - (∫ b in disc, eK b * u (z.1, b)) -
        J u (fun a ↦ conj (bKer a z.1)) (fun b ↦ conj (bKer b z.2)) +
          J u (fun a ↦ conj (bKer a z.1)) eK := by
  have h1 := integrableOn_bcK h.fst_mem
  have aux : ∀ k : ℂ → ℂ, IntegrableOn k disc →
      ∫ b in disc, k b * ∫ a in disc, conj (sKer a z.1) * dz 0 u (a, b) =
        (∫ b in disc, k b * u (z.1, b)) - J u (fun a ↦ conj (bKer a z.1)) k := by
    intro k hk
    rw [← h.J_swap h1 hk, ← integral_sub (h.int_Q hk) (integrableOn_snd h1 hk h.contOn)]
    refine setIntegral_congr_fun measurableSet_disc fun b hb ↦ ?_
    simp only [h.Sc_fst hb]
    ring
  rw [h.conj_t_snd (k := fun a ↦ conj (sKer a z.1)) (integrableOn_scK h.fst_mem),
    aux _ (integrableOn_bcK h.snd_mem), aux _ integrableOn_eK]
  ring

private lemma term3c :
    ∫ x in (bidisc : Set (ℂ × ℂ)), tKer x.1 z.1 * conj (tKer x.2 z.2) * dz 0 (dzbar 1 u) x =
      (J u (fun a ↦ bKer a z.1) (fun b ↦ conj (bKer b z.2)) -
          J u eK (fun b ↦ conj (bKer b z.2))) -
        (J u (fun a ↦ bKer a z.1) eK - J u eK eK) := by
  have h1 := integrableOn_bK h.fst_mem
  have he := integrableOn_eK
  have aux : ∀ k : ℂ → ℂ, IntegrableOn k disc →
      ∫ b in disc, k b * ∫ a in disc, tKer a z.1 * dz 0 u (a, b) =
        J u (fun a ↦ bKer a z.1) k - J u eK k := by
    intro k hk
    rw [← h.J_swap h1 hk, ← h.J_swap he hk,
      ← integral_sub (integrableOn_snd h1 hk h.contOn) (integrableOn_snd he hk h.contOn)]
    refine setIntegral_congr_fun measurableSet_disc fun b hb ↦ ?_
    simp only [h.T_fst hb]
    ring
  rw [h.conj_t_snd (k := fun a ↦ tKer a z.1) (integrableOn_tK h.fst_mem),
    aux _ (integrableOn_bcK h.snd_mem), aux _ integrableOn_eK]

private lemma term4 :
    ∫ w in disc, (mKer w z.1 : ℂ) * dz 0 (dzbar 0 u) (w, z.2) =
      u z - (∫ a in disc, bKer a z.1 * u (a, z.2)) -
        (∫ a in disc, conj (bKer a z.1) * u (a, z.2)) + ∫ a in disc, eK a * u (a, z.2) :=
  h.M_fst h.snd_mem

private lemma term5 :
    ∫ x in (bidisc : Set (ℂ × ℂ)),
        (mKer x.1 z.1 : ℂ) * conj (bKer x.2 z.2) * dz 0 (dzbar 0 u) x =
      (∫ b in disc, conj (bKer b z.2) * u (z.1, b)) -
        J u (fun a ↦ bKer a z.1) (fun b ↦ conj (bKer b z.2)) -
        J u (fun a ↦ conj (bKer a z.1)) (fun b ↦ conj (bKer b z.2)) +
        J u eK (fun b ↦ conj (bKer b z.2)) := by
  have he := integrableOn_eK
  have h1 := integrableOn_bK h.fst_mem
  have h2 := integrableOn_bcK h.fst_mem
  have hk := integrableOn_bcK h.snd_mem
  have i0 := h.int_Q hk
  have i1 := integrableOn_snd h1 hk h.contOn
  have i2 := integrableOn_snd h2 hk h.contOn
  have i3 := integrableOn_snd he hk h.contOn
  rw [← h.J_swap h1 hk, ← h.J_swap h2 hk, ← h.J_swap he hk,
    integral_tensor_fst (k₁ := fun a ↦ (mKer a z.1 : ℂ))
      (k₂ := fun b ↦ conj (bKer b z.2)) (integrableOn_mK h.fst_mem) hk
    (h.contOn_theta 0 0), ← integral_sub i0 i1, ← integral_sub (i0.fun_sub i1) i2,
    ← integral_add ((i0.fun_sub i1).fun_sub i2) i3]
  refine setIntegral_congr_fun measurableSet_disc fun b hb ↦ ?_
  simp only [h.M_fst hb]
  ring

private lemma term6 :
    ∫ x in (bidisc : Set (ℂ × ℂ)),
        conj (tKer x.1 z.1) * conj (sKer x.2 z.2) * dz 1 (dzbar 0 u) x =
      (∫ a in disc, conj (bKer a z.1) * u (a, z.2)) - (∫ a in disc, eK a * u (a, z.2)) -
        J u (fun a ↦ conj (bKer a z.1)) (fun b ↦ conj (bKer b z.2)) +
          J u eK (fun b ↦ conj (bKer b z.2)) := by
  have ht := integrableOn_tcK h.fst_mem
  have hb := integrableOn_bcK h.snd_mem
  have he := integrableOn_eK
  have h1 := integrableOn_bcK h.fst_mem
  have hd := (h.contOn_d 0).2
  have i0 : IntegrableOn (fun a ↦ conj (tKer a z.1) * dzbar 0 u (a, z.2)) disc :=
    integrableOn_disc_mul ht (hd.comp (by fun_prop) fun a ha ↦ mem_cbidisc_left ha h.snd_mem)
  have i1 := integrableOn_fst ht hb hd
  have e1 : ∫ a in disc, conj (tKer a z.1) *
        ∫ b in disc, conj (sKer b z.2) * dz 1 (dzbar 0 u) (a, b) =
      (∫ a in disc, conj (tKer a z.1) * dzbar 0 u (a, z.2)) -
        ∫ a in disc, conj (tKer a z.1) *
          ∫ b in disc, conj (bKer b z.2) * dzbar 0 u (a, b) := by
    rw [← integral_sub i0 i1]
    refine setIntegral_congr_fun measurableSet_disc fun a ha ↦ ?_
    have e := integral_conj_sKer_dz h.one_lt
      (contDiffOn_slice_snd h.one_lt (contDiffOn_dz h.contDiffOn 0).2 ha) h.snd_mem
    have e' : ∫ b in disc, conj (sKer b z.2) * dz 1 (dzbar 0 u) (a, b) =
        dzbar 0 u (a, z.2) - ∫ b in disc, conj (bKer b z.2) * dzbar 0 u (a, b) :=
      Eq.trans (setIntegral_congr_fun measurableSet_disc fun b hb ↦ by
        simp only [h.theta_10 ha hb]) e
    simp only [e']
    ring
  have e2 : ∫ a in disc, conj (tKer a z.1) *
        ∫ b in disc, conj (bKer b z.2) * dzbar 0 u (a, b) =
      J u (fun a ↦ conj (bKer a z.1)) (fun b ↦ conj (bKer b z.2)) -
        J u eK (fun b ↦ conj (bKer b z.2)) := by
    rw [← integral_tensor_snd ht hb hd, integral_tensor_fst ht hb hd, ← h.J_swap h1 hb,
      ← h.J_swap he hb, ← integral_sub (integrableOn_snd h1 hb h.contOn)
        (integrableOn_snd he hb h.contOn)]
    refine setIntegral_congr_fun measurableSet_disc fun b hb' ↦ ?_
    simp only [h.Tc_fst hb']
    ring
  rw [integral_tensor_snd (k₁ := fun a ↦ conj (tKer a z.1)) (k₂ := fun b ↦ conj (sKer b z.2)) ht
    (integrableOn_scK h.snd_mem) (h.contOn_theta 1 0), e1, e2, h.Tc_fst h.snd_mem]
  ring

/-! ### `Π` -/

private lemma pluriharmonicPart_eq :
    pluriharmonicPart u z = J u (fun a ↦ bKer a z.1) (fun b ↦ bKer b z.2) +
      J u (fun a ↦ conj (bKer a z.1)) (fun b ↦ conj (bKer b z.2)) - J u eK eK := by
  have h1 := integrableOn_bK h.fst_mem
  have h2 := integrableOn_bK h.snd_mem
  have h3 := integrableOn_bcK h.fst_mem
  have h4 := integrableOn_bcK h.snd_mem
  have he := integrableOn_eK
  have i1 := integrable_tensor h1 h2 h.contOn
  have i2 := integrable_tensor h3 h4 h.contOn
  have i3 := integrable_tensor he he h.contOn
  unfold J pluriharmonicPart
  rw [← integral_tensor_snd h1 h2 h.contOn, ← integral_tensor_snd h3 h4 h.contOn,
    ← integral_tensor_snd he he h.contOn, ← integral_add i1 i2, ← integral_sub (i1.fun_add i2) i3]
  refine setIntegral_congr_fun measurableSet_bidisc fun x _ ↦ ?_
  simp only [eK, map_mul]
  ring

private lemma mixed :
    ∫ x in (bidisc : Set (ℂ × ℂ)), (tKer x.1 z.1 * sKer x.2 z.2 +
        conj (sKer x.1 z.1) * conj (tKer x.2 z.2) -
          tKer x.1 z.1 * conj (tKer x.2 z.2)) * dz 0 (dzbar 1 u) x =
      (∫ x in (bidisc : Set (ℂ × ℂ)), tKer x.1 z.1 * sKer x.2 z.2 * dz 0 (dzbar 1 u) x) +
        (∫ x in (bidisc : Set (ℂ × ℂ)),
          conj (sKer x.1 z.1) * conj (tKer x.2 z.2) * dz 0 (dzbar 1 u) x) -
        ∫ x in (bidisc : Set (ℂ × ℂ)),
          tKer x.1 z.1 * conj (tKer x.2 z.2) * dz 0 (dzbar 1 u) x := by
  have i1 := integrable_tensor (integrableOn_tK h.fst_mem) (integrableOn_sKer h.snd_mem)
    (h.contOn_theta 0 1)
  have i2 := integrable_tensor (integrableOn_scK h.fst_mem) (integrableOn_tcK h.snd_mem)
    (h.contOn_theta 0 1)
  have i3 := integrable_tensor (integrableOn_tK h.fst_mem) (integrableOn_tcK h.snd_mem)
    (h.contOn_theta 0 1)
  rw [← integral_add i1 i2, ← integral_sub (i1.fun_add i2) i3]
  refine setIntegral_congr_fun measurableSet_bidisc fun x _ ↦ ?_
  ring

private theorem formula : u z = pluriharmonicPart u z + anderssonSolution u z := by
  have c1 : ∫ x in (bidisc : Set (ℂ × ℂ)),
        ((1 / Real.pi : ℝ) : ℂ) * (mKer x.2 z.2 : ℂ) * dz 1 (dzbar 1 u) x =
      ∫ x in (bidisc : Set (ℂ × ℂ)), eK x.1 * (mKer x.2 z.2 : ℂ) * dz 1 (dzbar 1 u) x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [eK])
  have c2 : ∫ x in (bidisc : Set (ℂ × ℂ)),
        ((1 / Real.pi : ℝ) : ℂ) * (mKer x.1 z.1 : ℂ) * dz 0 (dzbar 0 u) x =
      ∫ x in (bidisc : Set (ℂ × ℂ)), (mKer x.1 z.1 : ℂ) * eK x.2 * dz 0 (dzbar 0 u) x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [eK, mul_comm])
  unfold anderssonSolution
  simp only
  rw [c1, c2, h.pluriharmonicPart_eq, h.mixed, h.term1, h.term2, h.term3a, h.term3b, h.term3c,
    h.term4, h.term5, h.term6]
  ring

end Data

/-- **Theorem 1.4** (Andersson), with the sign of the kernel `k` corrected. The constant of `Π` is
`1 / π²` (the thesis prints `1 / π`), and `L` is applied to `i∂∂̄u`. -/
theorem theorem1_4 {u : ℂ × ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hu : ContDiffOn ℝ 2 u (ball 0 R))
    {z : ℂ × ℂ} (hz : z ∈ ZB.bidisc) : u z = pluriharmonicPart u z + anderssonSolution u z :=
  Data.formula ⟨hR, hu, (ZB.mem_bidisc.1 hz).1, (ZB.mem_bidisc.1 hz).2⟩

end Tesi.Andersson
