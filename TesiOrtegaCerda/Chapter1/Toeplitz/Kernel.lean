/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter1.Toeplitz.Defs
import AnalysisToolkit.Complex.Polar

/-!
# The Bergman kernel of the disc and the factorization `T_ν = π J* J`

The reproducing formula `∫_𝔻 f(w) (1 - z w̄)⁻² dm(w) = π f(z)`, the kernel vectors of
`A²(𝔻)`, and, when `A²(𝔻) ⊆ L²(ν)`, the inclusion `J : A²(𝔻) → L²(ν)`, which satisfies
`T_ν = π J* J`.

## Implementation notes

* SIMPLIFICATION. The reproducing formula is proved for integrable holomorphic functions, from the
  Cauchy formula for the Taylor coefficients on each circle.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace Tesi.Toeplitz

/-- The integral of `f w̄ⁿ` over the disc computes the `n`-th Taylor coefficient of `f`. -/
private theorem setIntegral_mul_conj_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f BrOC.disc)
    (hfi : IntegrableOn f BrOC.disc) (n : ℕ) :
    ∫ w in BrOC.disc, f w * conj w ^ n =
      (Real.pi : ℂ) / (n + 1) * (iteratedDeriv n f 0 / n.factorial) := by
  set a : ℂ := iteratedDeriv n f 0 / n.factorial with ha
  have hint : IntegrableOn (fun w ↦ f w * conj w ^ n) (ball 0 1) := by
    refine Integrable.mul_bdd (c := 1) hfi (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
    rw [norm_pow, Complex.norm_conj]
    exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le
  have havg : ∀ s ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun w ↦ f w * conj w ^ n) 0 s = (s : ℂ) ^ (2 * n) * a := by
    intro s hs
    have hsub : closedBall (0 : ℂ) s ⊆ BrOC.disc := closedBall_subset_ball hs.2
    have h1 : EqOn (fun w : ℂ ↦ f w * conj w ^ n)
        (fun w ↦ (s : ℂ) ^ (2 * n) • (f w / w ^ n)) (sphere 0 |s|) := by
      intro w hw
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs.1] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hs.1)
      have h2 : w * conj w = (s : ℂ) ^ 2 := by rw [Complex.mul_conj', hw]
      simp only [smul_eq_mul, pow_mul, ← h2, mul_pow]
      field_simp
    rw [Real.circleAverage_congr_sphere h1, Real.circleAverage_fun_smul, smul_eq_mul]
    congr 1
    rw [Real.circleAverage_eq_circleIntegral hs.1.ne']
    have h3 := (hf.mono hsub).circleIntegral_one_div_sub_center_pow_smul hs.1 n
    have h4 : (∮ w in C(0, s), (w - 0)⁻¹ • (f w / w ^ n)) =
        ∮ w in C(0, s), (1 / (w - 0) ^ (n + 1)) • f w := by
      congr 1; funext w
      simp only [sub_zero, smul_eq_mul, one_div, pow_succ, mul_inv]
      ring
    rw [h4, h3, smul_smul, ha, smul_eq_mul]
    have : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    field_simp
  rw [show BrOC.disc = ball (0 : ℂ) 1 from rfl,
    AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hint]
  have h : ∫ s in (0 : ℝ)..1, (2 * Real.pi * s) •
        Real.circleAverage (fun w ↦ f w * conj w ^ n) 0 s =
      ∫ s in (0 : ℝ)..1, ((2 * Real.pi * s ^ (2 * n + 1) : ℝ) : ℂ) * a := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff]
    filter_upwards [h1] with s hs1 hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [havg s ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩, Complex.real_smul]
    push_cast; ring
  rw [h, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, integral_pow]
  have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [one_pow, zero_pow (by omega), sub_zero]
  push_cast
  field_simp
  rw [show (2 * (n : ℂ) + 1 + 1) = 2 * ((n : ℂ) + 1) by ring]
  field_simp

/-- **The reproducing formula** of the Bergman space of the disc. -/
theorem setIntegral_div_one_sub_mul_conj_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f BrOC.disc)
    (hfi : IntegrableOn f BrOC.disc) {z : ℂ} (hz : z ∈ BrOC.disc) :
    ∫ w in BrOC.disc, f w / (1 - z * conj w) ^ 2 = Real.pi * f z := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set F : ℕ → ℂ → ℂ := fun n w ↦ (((n : ℂ) + 1) * z ^ n) * (f w * conj w ^ n) with hF
  have hFi (n : ℕ) : Integrable (F n) (volume.restrict BrOC.disc) := by
    refine (Integrable.mul_bdd (c := 1) hfi
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_).const_mul _
    refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
    rw [norm_pow, Complex.norm_conj]
    exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖z‖ ^ n := by
    simpa using (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
      (r := ‖z‖) (by rwa [norm_norm])).summable
  have hsum : Summable fun n ↦ ∫ w in BrOC.disc, ‖F n w‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hs.mul_right (∫ w in BrOC.disc, ‖f w‖))
    rw [← integral_const_mul]
    refine integral_mono_ae (hFi n).norm (hfi.norm.const_mul _) ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
    have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    simp only [hF, norm_mul, norm_pow, Complex.norm_conj, h1]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) ?_) (by positivity)
    exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le
  have h1 := hasSum_integral_of_summable_integral_norm hFi hsum
  have h2 : (∫ w in BrOC.disc, ∑' n, F n w) =
      ∫ w in BrOC.disc, f w / (1 - z * conj w) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    have hzw : ‖z * conj w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.1 hw).le).trans_lt hz'
    have h3 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * (z * conj w) ^ n)
        (1 / (1 - z * conj w) ^ 2) := by
      simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hzw
    have h4 := h3.mul_left (f w)
    rw [mul_one_div] at h4
    refine (HasSum.tsum_eq ?_)
    refine h4.congr_fun fun n ↦ ?_
    simp only [hF, mul_pow]
    ring
  have h5 : HasSum (fun n ↦ ∫ w in BrOC.disc, F n w) (Real.pi * f z) := by
    have h6 := (Complex.hasSum_taylorSeries_on_ball (c := 0) hf hz).mul_left (Real.pi : ℂ)
    refine h6.congr_fun fun n ↦ ?_
    simp only [hF]
    rw [integral_const_mul, setIntegral_mul_conj_pow hf hfi]
    have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    simp only [sub_zero, smul_eq_mul]
    field_simp
  rw [← h2]
  exact h1.unique h5

theorem differentiableOn_value (f : BergmanDisc) : DifferentiableOn ℂ (value f) BrOC.disc :=
  f.property.choose_spec.1

theorem coeFn_ae_eq_value (f : BergmanDisc) :
    (f.val : ℂ → ℂ) =ᵐ[volume.restrict BrOC.disc] value f :=
  f.property.choose_spec.2

/-- `A²(𝔻)` is the Bergman space of Tau Ceti. -/
theorem bergmanSubmodule_eq : bergmanSubmodule = TauCeti.bergmanSpace ℂ discOpens :=
  Submodule.ext fun _ ↦ (TauCeti.mem_weightedBergmanSpace_iff ℂ discOpens _).symm

instance : CompleteSpace BergmanDisc := by
  have h : IsClosed (bergmanSubmodule : Set (Lp ℂ 2 (volume.restrict BrOC.disc))) := by
    rw [bergmanSubmodule_eq]
    exact TauCeti.WeightedBergmanSpace.isClosed
  exact h.completeSpace_coe

/-- The values of `f` are those of any function holomorphic in the disc in the class of `f`. -/
theorem value_eq_of_ae_eq {f : BergmanDisc} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g BrOC.disc)
    (h : (f.val : ℂ → ℂ) =ᵐ[volume.restrict BrOC.disc] g) {z : ℂ} (hz : z ∈ BrOC.disc) :
    value f z = g z := by
  let f' : TauCeti.bergmanSpace ℂ discOpens := ⟨f.val, bergmanSubmodule_eq ▸ f.property⟩
  have h1 := TauCeti.WeightedBergmanSpace.eqOn_representative (u := f') (U := discOpens)
    (differentiableOn_value f) (coeFn_ae_eq_value f) hz
  have h2 := TauCeti.WeightedBergmanSpace.eqOn_representative (u := f') (U := discOpens) hg h hz
  exact h1.symm.trans h2

theorem memLp_value (f : BergmanDisc) : MemLp (value f) 2 (volume.restrict BrOC.disc) :=
  (Lp.memLp f.val).ae_eq (coeFn_ae_eq_value f)

theorem lintegral_enorm_value_sq (f : BergmanDisc) :
    ∫⁻ z in BrOC.disc, ‖value f z‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h : eLpNorm (value f) 2 (volume.restrict BrOC.disc) = ENNReal.ofReal ‖f‖ := by
    rw [← Submodule.norm_coe, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae (coeFn_ae_eq_value f)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((Lp.aestronglyMeasurable _).congr (coeFn_ae_eq_value f))] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  rw [ENNReal.ofReal_pow (norm_nonneg f), ← h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem value_add (f g : BergmanDisc) {z : ℂ} (hz : z ∈ BrOC.disc) :
    value (f + g) z = value f z + value g z :=
  value_eq_of_ae_eq ((differentiableOn_value f).add (differentiableOn_value g))
    ((Lp.coeFn_add f.val g.val).trans ((coeFn_ae_eq_value f).add (coeFn_ae_eq_value g))) hz

theorem value_smul (c : ℂ) (f : BergmanDisc) {z : ℂ} (hz : z ∈ BrOC.disc) :
    value (c • f) z = c * value f z :=
  value_eq_of_ae_eq ((differentiableOn_value f).const_smul c)
    ((Lp.coeFn_smul c f.val).trans ((coeFn_ae_eq_value f).const_smul c)) hz

theorem value_zero {z : ℂ} (hz : z ∈ BrOC.disc) : value 0 z = 0 :=
  value_eq_of_ae_eq (differentiableOn_const 0) (Lp.coeFn_zero ℂ 2 _) hz

/-- The element of `A²(𝔻)` given by a holomorphic function in `L²(𝔻)`. -/
def ofFun (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f BrOC.disc)
    (hm : MemLp f 2 (volume.restrict BrOC.disc)) : BergmanDisc :=
  ⟨hm.toLp f, f, hf, hm.coeFn_toLp⟩

theorem value_of {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f BrOC.disc)
    (hm : MemLp f 2 (volume.restrict BrOC.disc)) {z : ℂ} (hz : z ∈ BrOC.disc) :
    value (ofFun f hf hm) z = f z :=
  value_eq_of_ae_eq hf hm.coeFn_toLp hz

/-! ### Kernel vectors -/

/-- The function `w ↦ (π (1 - w z̄)²)⁻¹`, the Bergman kernel at `z`. -/
def kerFn (z w : ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * ((1 - w * conj z) ^ 2)⁻¹

private theorem one_sub_mul_conj_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - w * conj z ≠ 0 := by
  refine sub_ne_zero.2 fun h ↦ ?_
  have : ‖w * conj z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg z) hw).trans_lt hz
  rw [← h, norm_one] at this
  exact lt_irrefl _ this

private theorem differentiableOn_kerFn {z : ℂ} (hz : z ∈ BrOC.disc) :
    DifferentiableOn ℂ (kerFn z) BrOC.disc := by
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have h := one_sub_mul_conj_ne_zero (mem_ball_zero_iff.1 hz) hw'.le
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w * conj z) w :=
    (differentiableAt_id.mul_const (conj z)).const_sub 1
  exact ((h1.fun_pow 2).fun_inv (pow_ne_zero 2 h)).const_mul ((Real.pi : ℂ)⁻¹)

private theorem memLp_kerFn {z : ℂ} (hz : z ∈ BrOC.disc) :
    MemLp (kerFn z) 2 (volume.restrict BrOC.disc) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have : IsFiniteMeasure (volume.restrict BrOC.disc) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (by unfold kerFn; fun_prop))
    (Real.pi⁻¹ * ((1 - ‖z‖) ^ 2)⁻¹) ?_
  refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have h1 : 1 - ‖z‖ ≤ ‖1 - w * conj z‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg z]
  have : 0 < 1 - ‖z‖ := by linarith
  rw [kerFn, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_of_nonneg Real.pi_pos.le]
  gcongr

/-- The kernel vector `k_z` of `A²(𝔻)` (it is `0` for `z` outside the disc). -/
def kz (z : ℂ) : BergmanDisc :=
  open Classical in
  if hz : z ∈ BrOC.disc then
    ofFun (kerFn z) (differentiableOn_kerFn hz) (memLp_kerFn hz)
  else 0

theorem value_kz {z w : ℂ} (hz : z ∈ BrOC.disc) (hw : w ∈ BrOC.disc) :
    value (kz z) w = kerFn z w := by
  rw [kz, dite_eq_left hz]
  exact value_of _ _ hw

/-- **The reproducing property** of the kernel vectors. -/
theorem inner_kz (f : BergmanDisc) {z : ℂ} (hz : z ∈ BrOC.disc) : ⟪kz z, f⟫_ℂ = value f z := by
  have : IsFiniteMeasure (volume.restrict BrOC.disc) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h1 : ⟪kz z, f⟫_ℂ = ∫ w in BrOC.disc, value f w * conj (value (kz z) w) := by
    rw [Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ae_eq_value f, coeFn_ae_eq_value (kz z)] with w h2 h3
    rw [h2, h3, RCLike.inner_apply]
  have h4 : ∫ w in BrOC.disc, value f w * conj (value (kz z) w) =
      ∫ w in BrOC.disc, (Real.pi : ℂ)⁻¹ * (value f w / (1 - z * conj w) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    rw [value_kz hz hw, kerFn]
    simp only [map_mul, map_inv₀, map_pow, map_sub, map_one, Complex.conj_ofReal,
      Complex.conj_conj]
    rw [mul_comm (conj w), div_eq_mul_inv]
    ring
  rw [h1, h4, integral_const_mul, setIntegral_div_one_sub_mul_conj_sq (differentiableOn_value f)
    ((memLp_value f).integrable one_le_two) hz,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]

theorem norm_kz_sq {z : ℂ} (hz : z ∈ BrOC.disc) :
    ‖kz z‖ ^ 2 = (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
  have h1 : ⟪kz z, kz z⟫_ℂ = kerFn z z := by rw [inner_kz _ hz, value_kz hz hz]
  have h2 : kerFn z z = (((Real.pi * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [kerFn, Complex.mul_conj']
    push_cast; rw [mul_inv]
  rw [inner_self_eq_norm_sq_to_K, h2] at h1
  have h3 : ((‖kz z‖ ^ 2 : ℝ) : ℂ) = (((Real.pi * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← h1, Complex.ofReal_pow]; rfl
  exact Complex.ofReal_injective h3

theorem norm_kz_pos {z : ℂ} (hz : z ∈ BrOC.disc) : 0 < ‖kz z‖ := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : 0 < ‖kz z‖ ^ 2 := by
    rw [norm_kz_sq hz]; exact inv_pos.2 (mul_pos Real.pi_pos (pow_pos h 2))
  exact lt_of_le_of_ne (norm_nonneg _) fun e ↦ by rw [← e] at h1; simp at h1

/-! ### The inclusion `J : A² → L²(ν)` -/

section Inclusion

variable {ν : Measure ℂ} (h : ∀ f : BergmanDisc, MemLp (value f) 2 (ν.restrict BrOC.disc))

/-- The inclusion of `A²(𝔻)` in `L²(ν)`, as a linear map. -/
def inclLM : BergmanDisc →ₗ[ℂ] Lp ℂ 2 (ν.restrict BrOC.disc) where
  toFun f := (h f).toLp (value f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_restrict_of_forall_mem measurableSet_ball fun _ hz ↦
      value_add f g hz)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_restrict_of_forall_mem measurableSet_ball fun _ hz ↦
      value_smul c f hz)

private theorem continuous_inclLM : Continuous (inclLM h) := by
  refine (inclLM h).continuous_of_seq_closed_graph fun u f g hu hg ↦ ?_
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine Lp.ext ?_
  have hco : ∀ᵐ z ∂(ν.restrict BrOC.disc), ∀ n, (inclLM h (u n)) z = value (u n) z :=
    ae_all_iff.2 fun n ↦ (h (u n)).coeFn_toLp
  filter_upwards [hae, hco, (h f).coeFn_toLp, ae_restrict_mem measurableSet_ball]
    with z hz hcz hfz hzd
  have h1 : Tendsto (fun n ↦ value (u n) z) atTop (𝓝 (value f z)) := by
    have := (((innerSL ℂ (kz z)).continuous.tendsto f).comp hu)
    simpa only [Function.comp_def, innerSL_apply_apply, inner_kz _ hzd] using this
  change g z = ((h f).toLp (value f) : ℂ → ℂ) z
  rw [hfz]
  exact tendsto_nhds_unique (hz.congr fun i ↦ hcz _) (h1.comp hns.tendsto_atTop)

/-- The inclusion `J` of `A²(𝔻)` in `L²(ν)` (bounded, by the closed graph theorem). -/
def incl : BergmanDisc →L[ℂ] Lp ℂ 2 (ν.restrict BrOC.disc) :=
  ⟨inclLM h, continuous_inclLM h⟩

theorem coeFn_incl (f : BergmanDisc) : incl h f =ᵐ[ν.restrict BrOC.disc] value f :=
  (h f).coeFn_toLp

theorem eNorm_incl_sq (f : BergmanDisc) :
    ‖incl h f‖ₑ ^ 2 = ∫⁻ w in BrOC.disc, ‖value f w‖ₑ ^ 2 ∂ν := by
  have h1 : ‖incl h f‖ₑ = eLpNorm (value f) 2 (ν.restrict BrOC.disc) := by
    rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (coeFn_incl h f)
  rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (h f).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `⟪k_z, J* J f⟫ = π⁻¹ ∫ f(w) (1 - z w̄)⁻² dν(w)`. -/
theorem value_adjoint_comp_incl (f : BergmanDisc) {z : ℂ} (hz : z ∈ BrOC.disc) :
    (Real.pi : ℂ) * value (((incl h).adjoint ∘L incl h) f) z =
      ∫ w in BrOC.disc, value f w / (1 - z * conj w) ^ 2 ∂ν := by
  have h1 : value (((incl h).adjoint ∘L incl h) f) z = ⟪incl h (kz z), incl h f⟫_ℂ := by
    rw [← inner_kz _ hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪incl h (kz z), incl h f⟫_ℂ =
      ∫ w in BrOC.disc, (Real.pi : ℂ)⁻¹ * (value f w / (1 - z * conj w) ^ 2) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_incl h f, coeFn_incl h (kz z), ae_restrict_mem measurableSet_ball]
      with w h3 h4 hw
    rw [h3, h4, RCLike.inner_apply, value_kz hz hw, kerFn]
    simp only [map_mul, map_inv₀, map_pow, map_sub, map_one, Complex.conj_ofReal,
      Complex.conj_conj]
    rw [mul_comm (conj w), div_eq_mul_inv]
    ring
  rw [h1, h2, integral_const_mul,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]

end Inclusion

/-- A function of `A²(𝔻)` is determined by its values in the disc. -/
theorem eq_of_value_eq {f g : BergmanDisc} (h : ∀ z ∈ BrOC.disc, value f z = value g z) :
    f = g := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_ae_eq_value f, coeFn_ae_eq_value g,
    ae_restrict_mem measurableSet_ball] with z h1 h2 hz
  rw [h1, h2, h z hz]

/-- `T_ν = π J* J`. -/
theorem isToeplitz_iff {ν : Measure ℂ} {T : BergmanDisc →L[ℂ] BergmanDisc} :
    IsToeplitz ν T ↔ ∃ h : ∀ f : BergmanDisc, MemLp (value f) 2 (ν.restrict BrOC.disc),
      T = (Real.pi : ℂ) • ((incl h).adjoint ∘L incl h) := by
  constructor
  · intro hT
    refine ⟨fun f ↦ (hT f).1, ContinuousLinearMap.ext fun f ↦ eq_of_value_eq fun z hz ↦ ?_⟩
    rw [_root_.smul_apply, value_smul _ _ hz, value_adjoint_comp_incl _ _ hz]
    exact (hT f).2 z hz
  · rintro ⟨h, rfl⟩ f
    refine ⟨h f, fun z hz ↦ ?_⟩
    rw [_root_.smul_apply, value_smul _ _ hz, value_adjoint_comp_incl _ _ hz]

end Tesi.Toeplitz
