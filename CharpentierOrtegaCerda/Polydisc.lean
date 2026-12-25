/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import CharpentierOrtegaCerda.Osgood
public import CharpentierOrtegaCerda.Polydisc.Harnack
public import CharpentierOrtegaCerda.Polydisc.Slices

/-!
# M02 — Holomorphic functions on polydiscs (interface)

Two-variable facts obtained from one-variable ones (blueprint `M02_Polydisc.md`):

* the maximum principle on a closed polydisc, with the distinguished boundary (a torus);
* a holomorphic function on `D²` bounded on a corner (a neighbourhood of `T²`) is bounded;
* locally uniform limits of holomorphic functions of two variables are holomorphic;
* Montel's theorem in two variables, in ultrafilter form;
* Harnack's inequality for `log |e|`, `e` holomorphic without zeros on a polydisc.

Recall that the norm of `ℂ × ℂ` is the sup norm: `ball (0 : ℂ × ℂ) R` is the polydisc
`D_R × D_R` and `closedBall (0 : ℂ × ℂ) R` its closure.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- **Maximum principle on a closed polydisc.**  If `f` is holomorphic on an open set containing
the closed polydisc `{|z₁| ≤ r₁, |z₂| ≤ r₂}` and `|f| ≤ C` on the torus `T_{r₁} × T_{r₂}`, then
`|f| ≤ C` on the closed polydisc. -/
theorem norm_le_of_forall_mem_torus {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {r₁ r₂ : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → z ∈ U) {C : ℝ}
    (hC : ∀ z ∈ torus r₁ r₂, ‖f z‖ ≤ C) {z : ℂ × ℂ} (hz₁ : ‖z.1‖ ≤ r₁) (hz₂ : ‖z.2‖ ≤ r₂) :
    ‖f z‖ ≤ C := by
  have hd : ∀ a b : ℂ, ‖a‖ ≤ r₁ → ‖b‖ ≤ r₂ → DifferentiableAt ℂ f (a, b) := fun a b ha hb ↦
    hf.differentiableAt (hU.mem_nhds (hsub (a, b) ha hb))
  -- Step 1: on `{|w₁| ≤ r₁} × T_{r₂}`
  have h1 : ∀ b : ℂ, ‖b‖ = r₂ → ‖f (z.1, b)‖ ≤ C := fun b hb ↦
    norm_le_of_forall_mem_sphere_of_differentiableAt (g := fun w ↦ f (w, b))
      (fun w hw ↦ differentiableAt_slice_fst (hd w b hw hb.le))
      (fun w hw ↦ hC (w, b) ⟨hw, hb⟩) hz₁
  -- Step 2: in the second variable
  exact norm_le_of_forall_mem_sphere_of_differentiableAt (g := fun w ↦ f (z.1, w))
    (fun w hw ↦ differentiableAt_slice_snd (hd z.1 w hz₁ hw)) h1 hz₂

/-- A holomorphic function on the bidisc which is bounded on a corner `corner r` is bounded on the
bidisc (by the same bound). -/
theorem norm_le_of_forall_mem_corner {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r C : ℝ} (hr : r < 1) (hC : ∀ z ∈ corner r, ‖f z‖ ≤ C) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    ‖f z‖ ≤ C := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  set t := (max r (max ‖z.1‖ ‖z.2‖) + 1) / 2 with ht
  have hm : max r (max ‖z.1‖ ‖z.2‖) < 1 := max_lt hr (max_lt hz.1 hz.2)
  have hrt : r < t := by have := le_max_left r (max ‖z.1‖ ‖z.2‖); linarith
  have h1t : ‖z.1‖ < t := by
    have := (le_max_left ‖z.1‖ ‖z.2‖).trans (le_max_right r _); linarith
  have h2t : ‖z.2‖ < t := by
    have := (le_max_right ‖z.1‖ ‖z.2‖).trans (le_max_right r _); linarith
  have ht1 : t < 1 := by linarith
  refine norm_le_of_forall_mem_torus isOpen_ball hf (fun w hw1 hw2 ↦ ?_)
    (fun w hw ↦ hC w ?_) h1t.le h2t.le
  · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hw1.trans_lt ht1, hw2.trans_lt ht1⟩
  · obtain ⟨hw1, hw2⟩ := hw
    exact ⟨hw1 ▸ hrt, hw1 ▸ ht1, hw2 ▸ hrt, hw2 ▸ ht1⟩

/-- A locally uniform limit of holomorphic functions on an open subset of `ℂ × ℂ` is
holomorphic. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hlim : TendstoLocallyUniformlyOn F f l U) :
    DifferentiableOn ℂ f U := by
  have hc : ContinuousOn f U :=
    hlim.continuousOn (hF.mono fun i hi ↦ hi.continuousOn).frequently
  refine differentiableOn_of_separately hU hc (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · -- first variable
    set V : Set ℂ := {w | (w, z.2) ∈ U}
    have hV : IsOpen V := hU.preimage (by fun_prop)
    have hlimV : TendstoLocallyUniformlyOn (fun i w ↦ F i (w, z.2)) (fun w ↦ f (w, z.2)) l V :=
      hlim.comp (fun w ↦ (w, z.2)) (fun w hw ↦ hw) (by fun_prop)
    have hFV : ∀ᶠ i in l, DifferentiableOn ℂ (fun w ↦ F i (w, z.2)) V := hF.mono fun i hi ↦
      hi.comp (by fun_prop) (fun w hw ↦ hw)
    exact (hlimV.differentiableOn hFV hV).differentiableAt (hV.mem_nhds hz)
  · set V : Set ℂ := {w | (z.1, w) ∈ U}
    have hV : IsOpen V := hU.preimage (by fun_prop)
    have hlimV : TendstoLocallyUniformlyOn (fun i w ↦ F i (z.1, w)) (fun w ↦ f (z.1, w)) l V :=
      hlim.comp (fun w ↦ (z.1, w)) (fun w hw ↦ hw) (by fun_prop)
    have hFV : ∀ᶠ i in l, DifferentiableOn ℂ (fun w ↦ F i (z.1, w)) V := hF.mono fun i hi ↦
      hi.comp (by fun_prop) (fun w hw ↦ hw)
    exact (hlimV.differentiableOn hFV hV).differentiableAt (hV.mem_nhds hz)

/-- **Montel's theorem in two variables (ultrafilter form).**  A family of holomorphic functions
on an open set `U ⊆ ℂ × ℂ`, bounded by a continuous function `M`, converges locally uniformly on
`U` along any ultrafilter, to a holomorphic function bounded by `M`. -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι : Type*} (𝒰 : Ultrafilter ι)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : ι → ℂ × ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℂ × ℂ → ℝ} (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ M z) ∧
      TendstoLocallyUniformlyOn F f (𝒰 : Filter ι) U := by
  classical
  have hlim : ∀ z ∈ U, ∃ x : ℂ, ‖x‖ ≤ M z ∧ Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 x) := by
    intro z hz
    obtain ⟨x, hx, hle⟩ := (isCompact_closedBall (0 : ℂ) (M z)).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i ↦ F i z) 𝒰)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa [mem_closedBall_zero_iff] using hFM i z hz))
    exact ⟨x, by simpa [mem_closedBall_zero_iff] using hx, hle⟩
  choose! H hHM hHt using hlim
  have hTLU : TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
    set r := R / 3 with hrdef
    have hr : 0 < r := by positivity
    have hcl : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hRU
    have hbr : ball x r ⊆ U := (ball_subset_ball (by rw [hrdef]; linarith)).trans hRU
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn (hM.mono hcl)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (mem_closedBall_self (by positivity)))
    set L := 2 * (C / r)
    have hL : 0 ≤ L := by positivity
    have hFC : ∀ i, ∀ y ∈ closedBall x (2 * r), ‖F i y‖ ≤ C := fun i y hy ↦
      (hFM i y (hcl hy)).trans ((le_abs_self _).trans (by simpa using hC y hy))
    have hlipF : ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ‖F i y - F i y'‖ ≤ L * ‖y - y'‖ :=
      fun i y hy y' hy' ↦ norm_sub_le_of_polydisc hU (hF i) hr hcl (hFC i) hy hy'
    have hlipH : ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ‖H y - H y'‖ ≤ L * ‖y - y'‖ := by
      intro y hy y' hy'
      have ht := ((hHt y (hbr hy)).sub (hHt y' (hbr hy'))).norm
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun i ↦ hlipF i y hy y' hy')
    set δ := ε / (3 * (L + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hLδ : L * δ ≤ ε / 3 := by
      have e : L * δ = ε / 3 * (L / (L + 1)) := by
        rw [hδdef]; field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    obtain ⟨T, hTs, hTf, hcover⟩ :=
      finite_cover_balls_of_compact (isCompact_closedBall x (r / 2)) hδ
    have hTr : ∀ y ∈ T, y ∈ ball x r := fun y hy ↦
      closedBall_subset_ball (by linarith) (hTs hy)
    have hev : ∀ᶠ i in (𝒰 : Filter ι), ∀ y ∈ T, dist (H y) (F i y) < ε / 3 := by
      rw [hTf.eventually_all]
      intro y hy
      filter_upwards [Metric.tendsto_nhds.1 (hHt y (hbr (hTr y hy))) (ε / 3) (by positivity)]
        with i hi
      rwa [dist_comm]
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), ?_⟩
    filter_upwards [hev] with i hi y hy
    obtain ⟨y₀, hy₀T, hyy₀⟩ : ∃ y₀ ∈ T, y ∈ ball y₀ δ := by
      simpa using hcover (ball_subset_closedBall hy)
    have hyr : y ∈ ball x r := ball_subset_ball (by linarith) hy
    have hy₀r := hTr y₀ hy₀T
    have hd : ‖y - y₀‖ < δ := by rw [← dist_eq_norm]; exact hyy₀
    have hd' : ‖y₀ - y‖ < δ := by rw [norm_sub_rev]; exact hd
    have e1 : dist (H y) (H y₀) ≤ ε / 3 := by
      rw [dist_eq_norm]
      calc ‖H y - H y₀‖ ≤ L * ‖y - y₀‖ := hlipH y hyr y₀ hy₀r
        _ ≤ L * δ := by gcongr
        _ ≤ ε / 3 := hLδ
    have e3 : dist (F i y₀) (F i y) ≤ ε / 3 := by
      rw [dist_eq_norm]
      calc ‖F i y₀ - F i y‖ ≤ L * ‖y₀ - y‖ := hlipF i y₀ hy₀r y hyr
        _ ≤ L * δ := by gcongr
        _ ≤ ε / 3 := hLδ
    have e2 := hi y₀ hy₀T
    calc dist (H y) (F i y) ≤ dist (H y) (H y₀) + dist (H y₀) (F i y₀) + dist (F i y₀) (F i y) :=
          dist_triangle4 _ _ _ _
      _ < ε := by linarith
  exact ⟨H, differentiableOn_of_tendstoLocallyUniformlyOn hU
    (Filter.Eventually.of_forall hF) hTLU, hHM, hTLU⟩

/-- **Harnack's inequality for `log |e|` on a polydisc.**  Let `e` be holomorphic and zero-free on
the polydisc `D_R × D_R` with `log |e| ≤ B` there.  Then on the closed polydisc of radius
`ρ < R`, `B - log |e(z)| ≤ ((R + ρ)/(R - ρ))² (B - log |e(0)|)`. -/
theorem harnack_log_norm {e : ℂ × ℂ → ℂ} {R ρ B : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, Real.log ‖e z‖ ≤ B) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) ρ) :
    B - Real.log ‖e z‖ ≤ ((R + ρ) / (R - ρ)) ^ 2 * (B - Real.log ‖e 0‖) := by
  rw [mem_closedBall_zero_iff, norm_prod_le_iff] at hz
  have hmem : ∀ a b : ℂ, a ∈ ball (0 : ℂ) R → b ∈ ball (0 : ℂ) R → (a, b) ∈ ball (0 : ℂ × ℂ) R :=
    fun a b ha hb ↦ by
      rw [mem_ball_zero_iff] at ha hb ⊢
      rw [Prod.norm_def, max_lt_iff]; exact ⟨ha, hb⟩
  have hball : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have hR : 0 < R := hρ.trans_lt hρR
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hz2 : z.2 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz.2.trans_lt hρR)
  -- harmonic slices
  have hsl1 : ∀ b ∈ ball (0 : ℂ) R, InnerProductSpace.HarmonicOnNhd
      (fun w ↦ B - Real.log ‖e (w, b)‖) (ball 0 R) := fun b hb ↦
    harmonicOnNhd_const_sub_log_norm hball
      (fun w hw ↦ (differentiableAt_slice_fst ((he _ (hmem w b hw hb)).differentiableAt
        (isOpen_ball.mem_nhds (hmem w b hw hb)))).differentiableWithinAt)
      (fun w hw ↦ he0 _ (hmem w b hw hb)) B
  have hsl2 : InnerProductSpace.HarmonicOnNhd (fun w ↦ B - Real.log ‖e (0, w)‖) (ball 0 R) :=
    harmonicOnNhd_const_sub_log_norm hball
      (fun w hw ↦ (differentiableAt_slice_snd ((he _ (hmem 0 w h0 hw)).differentiableAt
        (isOpen_ball.mem_nhds (hmem 0 w h0 hw)))).differentiableWithinAt)
      (fun w hw ↦ he0 _ (hmem 0 w h0 hw)) B
  have hpos : ∀ a b : ℂ, a ∈ ball (0 : ℂ) R → b ∈ ball (0 : ℂ) R → 0 ≤ B - Real.log ‖e (a, b)‖ :=
    fun a b ha hb ↦ sub_nonneg.2 (hB _ (hmem a b ha hb))
  set K := (R + ρ) / (R - ρ)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  have s1 : B - Real.log ‖e (z.1, z.2)‖ ≤ K * (B - Real.log ‖e (0, z.2)‖) :=
    harnack_disc_of_norm_le hρR (hsl1 z.2 hz2) (fun w hw ↦ hpos w z.2 hw hz2) hz.1
  have s2 : B - Real.log ‖e (0, z.2)‖ ≤ K * (B - Real.log ‖e (0, 0)‖) :=
    harnack_disc_of_norm_le hρR hsl2 (fun w hw ↦ hpos 0 w h0 hw) hz.2
  calc B - Real.log ‖e z‖ = B - Real.log ‖e (z.1, z.2)‖ := rfl
    _ ≤ K * (B - Real.log ‖e (0, z.2)‖) := s1
    _ ≤ K * (K * (B - Real.log ‖e (0, 0)‖)) := mul_le_mul_of_nonneg_left s2 hK
    _ = K ^ 2 * (B - Real.log ‖e 0‖) := by rw [Prod.zero_eq_mk]; ring

end COC
