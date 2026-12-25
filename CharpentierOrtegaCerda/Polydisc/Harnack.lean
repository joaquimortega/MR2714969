/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# M02 helpers — Harnack's inequality in one variable

Helper statements for `COC.harnack_log_norm` (blueprint `M02_Polydisc.md`, §4):

* `B - log ‖g‖` is harmonic where `g` is holomorphic and zero-free
  (Mathlib: `AnalyticAt.harmonicAt_log_norm`);
* Harnack's inequality `u w ≤ (R + |w|)/(R - |w|) · u 0` for a nonnegative harmonic function on
  the disc `D_R`, from Mathlib's Poisson formula on the circles `|ζ| = s < R`
  (`InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul`), the kernel bound
  `re_herglotzRieszKernel_le` and the limit `s → R⁻`;
* the same with the uniform constant `(R + ρ)/(R - ρ)` on `|w| ≤ ρ`.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- `B - log ‖g‖` is harmonic on an open set where `g` is holomorphic and zero-free. -/
theorem harmonicOnNhd_const_sub_log_norm {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) (hg0 : ∀ w ∈ V, g w ≠ 0) (B : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun w ↦ B - Real.log ‖g w‖) V := fun w hw ↦
  (InnerProductSpace.harmonicAt_const B).sub
    ((hg.analyticAt (hV.mem_nhds hw)).harmonicAt_log_norm (hg0 w hw))

/-- **Harnack's inequality** on the disc `D_R` (one variable): a nonnegative harmonic function `u`
on `D_R` satisfies `u w ≤ (R + |w|)/(R - |w|) · u 0` for `|w| < R`. -/
theorem harnack_disc {u : ℂ → ℝ} {R : ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R))
    (hu0 : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ u w) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    u w ≤ (R + ‖w‖) / (R - ‖w‖) * u 0 := by
  rw [mem_ball_zero_iff] at hw
  -- bound at every radius s ∈ (‖w‖, R)
  have key : ∀ s ∈ Ioo ‖w‖ R, u w ≤ (s + ‖w‖) / (s - ‖w‖) * u 0 := by
    intro s hs
    have hs0 : 0 < s := (norm_nonneg w).trans_lt hs.1
    have hcl : closedBall (0 : ℂ) s ⊆ ball 0 R := closedBall_subset_ball hs.2
    have hus : InnerProductSpace.HarmonicOnNhd u (closedBall 0 s) := hu.mono hcl
    have hwb : w ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 hs.1
    have hP := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hus hwb
    have hM : Real.circleAverage u 0 s = u 0 := by
      have := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (R := s) (c := 0)
        (by rwa [abs_of_pos hs0])
      exact this
    have hcont : ContinuousOn u (sphere 0 |s|) :=
      hus.continuousOn.mono (by rw [abs_of_pos hs0]; exact sphere_subset_closedBall)
    have hKcont : ContinuousOn (poissonKernel 0 w) (sphere 0 |s|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      refine Complex.continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere fun h ↦ ?_)
      rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at h
      exact absurd h (ne_of_lt hs.1)
    calc u w = Real.circleAverage (poissonKernel 0 w • u) 0 s := hP.symm
      _ ≤ Real.circleAverage (((s + ‖w‖) / (s - ‖w‖)) • u) 0 s := by
        apply Real.circleAverage_mono
        · exact (hKcont.smul hcont).circleIntegrable'
        · exact (continuousOn_const.smul hcont).circleIntegrable'
        intro z hz
        rw [abs_of_pos hs0] at hz
        have hzR : z ∈ ball (0 : ℂ) R := hcl (sphere_subset_closedBall hz)
        have hK : poissonKernel 0 w z ≤ (s + ‖w‖) / (s - ‖w‖) := by
          rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
            herglotzRieszKernel_def]
          simpa using re_herglotzRieszKernel_le hz hwb
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hK (hu0 z hzR)
      _ = (s + ‖w‖) / (s - ‖w‖) * u 0 := by
        rw [Real.circleAverage_smul, hM, smul_eq_mul]
  -- limit s → R⁻
  have hcont : ContinuousAt (fun s ↦ (s + ‖w‖) / (s - ‖w‖) * u 0) R :=
    ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 (ne_of_gt hw))).mul continuousAt_const
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hw] with s hs
  exact key s hs

/-- **Harnack's inequality** on the disc `D_R`, uniform form: for `|w| ≤ ρ < R`,
`u w ≤ (R + ρ)/(R - ρ) · u 0`. -/
theorem harnack_disc_of_norm_le {u : ℂ → ℝ} {R ρ : ℝ} (hρR : ρ < R)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R))
    (hu0 : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ u w) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    u w ≤ (R + ρ) / (R - ρ) * u 0 := by
  have hwR : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hw.trans_lt hρR)
  refine (harnack_disc hu hu0 hwR).trans (mul_le_mul_of_nonneg_right ?_ (hu0 0 (mem_ball_self
    ((norm_nonneg w).trans_lt (mem_ball_zero_iff.1 hwR)))))
  have h1 : 0 < R - ρ := by linarith
  have h2 : 0 < R - ‖w‖ := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [norm_nonneg w]

end COC
