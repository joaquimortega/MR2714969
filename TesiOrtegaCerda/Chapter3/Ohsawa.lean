/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.OhsawaRegularization

/-!
# Theorem 3.5 of chapter 3 (Ohsawa) for every subharmonic weight

`blueprint/M40_Complements.md`, C4.  `BOC.ohsawa_on` is applied on the discs of radius
`radius n` with the mollified weights `smoothWeight ψ n`; the solutions, multiplied by the square
roots of the weights, are bounded in one space `L²(ℂ)`, and a single weak limit there gives the
solution (no diagonal argument and no monotone convergence are needed).

## Implementation notes

SIMPLIFICATION of C4: one weak limit of `U_n e^{-ψ_n/2} (1 - |z|²)^{-1/2}` in `L²(ℂ)`.
-/

open MeasureTheory Metric Set Filter BOC
open scoped Topology Laplacian ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace Tesi.Chapter3

/-- For `C²` weights it is the pointwise condition. -/
theorem hasInvLapGE_of_contDiffOn {ψ : ℂ → ℝ} {δ : ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) : HasInvLapGE ψ δ := by
  refine ⟨hψ.continuousOn.locallyIntegrableOn measurableSet_ball, fun χ hχ hc hs h0 ↦ ?_⟩
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hG : ∫ z, ψ z * lap χ z = ∫ z, lap ψ z * χ z := by
    have h := AnalysisToolkit.integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume)
      isOpen_ball hψ hχ2 hc hs
    simp only [lap, mul_left_comm (ψ _), mul_assoc, integral_const_mul, h]
  have hsc : Continuous fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 :=
    (continuous_const.sub (continuous_norm.pow 2)).pow 2
  have hne : ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) ^ 2 ≠ 0 := fun z hz ↦
    pow_ne_zero 2 (one_sub_normSq_pos hz).ne'
  have hz0 : ∀ z ∉ tsupport χ, χ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hi1 : Integrable fun z ↦ χ z / (1 - ‖z‖ ^ 2) ^ 2 := by
    have h1 : IntegrableOn (fun z ↦ χ z / (1 - ‖z‖ ^ 2) ^ 2) (tsupport χ) :=
      (hχ2.continuous.continuousOn.div hsc.continuousOn fun z hz ↦
        hne z (hs hz)).integrableOn_compact hc
    exact h1.integrable_of_forall_notMem_eq_zero fun z hz ↦ by rw [hz0 z hz, zero_div]
  have hi2 : Integrable fun z ↦ lap ψ z * χ z := by
    have h1 : ContinuousOn (fun z ↦ lap ψ z * χ z) (tsupport χ) :=
      ((continuousOn_const.mul (hψ.continuousOn_laplacian isOpen_ball)).mono hs).mul
        hχ2.continuous.continuousOn
    exact (h1.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
      fun z hz ↦ by rw [hz0 z hz, mul_zero]
  rw [hG, ← integral_const_mul]
  refine integral_mono (hi1.const_mul δ) hi2 fun z ↦ ?_
  by_cases hz : z ∈ tsupport χ
  · have hzD := hs hz
    have hpos : 0 < (1 - ‖z‖ ^ 2) ^ 2 := pow_pos (one_sub_normSq_pos hzD) 2
    have h1 : δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ lap ψ z := by
      rw [div_le_iff₀ hpos, mul_comm]
      exact hδψ z hzD
    calc δ * (χ z / (1 - ‖z‖ ^ 2) ^ 2) = δ / (1 - ‖z‖ ^ 2) ^ 2 * χ z := by ring
      _ ≤ lap ψ z * χ z := mul_le_mul_of_nonneg_right h1 (h0 z)
  · simp only [hz0 z hz, zero_div, mul_zero, le_refl]

/-! ### A weak limit in a Hilbert space -/

/-- A bounded sequence of a Hilbert space has a weak limit along an ultrafilter. -/
private lemma exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x : ℕ → H) {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) :
    ∃ X : H, ∀ y : H,
      Tendsto (fun n ↦ ⟪x n, y⟫_ℂ) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 ⟪X, y⟫_ℂ) := by
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hb : ∀ (y : H) n, ⟪x n, y⟫_ℂ ∈ closedBall (0 : ℂ) (M * ‖y‖) := fun y n ↦
    mem_closedBall_zero_iff.2 ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _)))
  have hex : ∀ y : H, ∃ a ∈ closedBall (0 : ℂ) (M * ‖y‖),
      Tendsto (fun n ↦ ⟪x n, y⟫_ℂ) 𝒰 (𝓝 a) := fun y ↦
    (isCompact_closedBall (0 : ℂ) (M * ‖y‖)).ultrafilter_le_nhds
      (𝒰.map fun n ↦ ⟪x n, y⟫_ℂ) (le_principal_iff.2 (mem_map.2 (univ_mem' (hb y))))
  choose f hf hlim using hex
  let F : H →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun y y' ↦ tendsto_nhds_unique (hlim (y + y'))
        (((hlim y).add (hlim y')).congr fun n ↦ (inner_add_right _ _ _).symm)
      map_smul' := fun c y ↦ tendsto_nhds_unique (hlim (c • y))
        (((hlim y).const_mul c).congr fun n ↦ (inner_smul_right _ _ _).symm) }
  let G : H →L[ℂ] ℂ := F.mkContinuous M fun y ↦ mem_closedBall_zero_iff.1 (hf y)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm G, fun y ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hlim y

/-- A weak limit, with the sharp bound of the norm, which can be paired with strong limits. -/
private lemma exists_weak_limit_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : ℕ → H) {b : ℕ → ℝ} {L : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ b n) (hb : Tendsto b atTop (𝓝 L)) :
    ∃ X : H, ‖X‖ ≤ L ∧ ∀ (y : ℕ → H) (Y : H), Tendsto y atTop (𝓝 Y) →
      Tendsto (fun n ↦ ⟪x n, y n⟫_ℂ) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 ⟪X, Y⟫_ℂ) := by
  obtain ⟨M, hM⟩ := hb.bddAbove_range
  have hxM : ∀ n, ‖x n‖ ≤ M := fun n ↦ (hx n).trans (hM (mem_range_self n))
  obtain ⟨X, hX⟩ := exists_weak_limit x hxM
  have hle : (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨X, ?_, fun y Y hy ↦ ?_⟩
  · have h1 : ‖X‖ ^ 2 ≤ L * ‖X‖ := by
      have h2 := (Complex.continuous_re.tendsto _).comp (hX X)
      have h3 : (⟪X, X⟫_ℂ).re = ‖X‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) X).symm
      rw [h3] at h2
      refine le_of_tendsto_of_tendsto' h2 ((hb.mono_left hle).mul_const ‖X‖) fun n ↦ ?_
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _)))
    have hL : 0 ≤ L := ge_of_tendsto' hb fun n ↦ (norm_nonneg _).trans (hx n)
    rcases (norm_nonneg X).eq_or_lt with h | h
    · rw [← h]; exact hL
    · exact le_of_mul_le_mul_right (by rwa [sq] at h1) h
  · have h0 : Tendsto (fun n ↦ ⟪x n, y n - Y⟫_ℂ) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hxM n) (norm_nonneg _))) ?_
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hy).const_mul M
      rw [mul_zero] at this
      exact this.mono_left hle
    have := (hX Y).add h0
    rw [add_zero] at this
    exact this.congr fun n ↦ by rw [inner_sub_right]; ring

/-! ### The discs and the smooth weights -/

/-- The radius of the `n`-th disc. -/
private def radius (n : ℕ) : ℝ := 1 - (1 / 2) ^ (n + 1)

/-- The scale of the `n`-th mollification. -/
private def scale (n : ℕ) : ℝ := (1 / 4) ^ (n + 2)

private lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private lemma scale_eq (n : ℕ) : scale n = (1 / 2) ^ (n + 1) * (1 / 2) ^ (n + 3) := by
  rw [scale, ← pow_add, show n + 1 + (n + 3) = 2 * (n + 2) by ring, pow_mul]
  norm_num

private lemma scale_le (n : ℕ) : scale n ≤ (1 / 2) ^ (n + 1) / 8 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (show 3 ≤ n + 3 by omega)
  have h3 : (1 / 2 : ℝ) ^ (n + 3) ≤ 1 / 8 := h.trans (le_of_eq (by norm_num))
  rw [scale_eq]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))

private lemma radius_add_scale_lt (n : ℕ) : radius n + scale n < 1 := by
  have h := scale_le n
  have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  unfold radius
  linarith

private lemma radius_lt_one (n : ℕ) : radius n < 1 := by
  linarith [radius_add_scale_lt n, scale_pos n]

private lemma radius_mono : Monotone radius := fun n m hnm ↦ by
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (show n + 1 ≤ m + 1 by omega)
  unfold radius
  linarith

private lemma ball_radius_subset (n : ℕ) : ball (0 : ℂ) (radius n) ⊆ 𝔻 :=
  ball_subset_ball (radius_lt_one n).le

private lemma exists_radius {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ 𝔻) :
    ∃ n, K ⊆ ball 0 (radius n) := by
  refine hK.elim_directed_cover (fun n ↦ ball (0 : ℂ) (radius n)) (fun _ ↦ isOpen_ball)
    (fun z hz ↦ ?_) (Monotone.directed_le fun n m h ↦ ball_subset_ball (radius_mono h))
  have hz1 := mem_ball_zero_iff.1 (hKD hz)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hz1) (by norm_num : (1 / 2 : ℝ) < 1)
  refine mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 ?_⟩
  have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ
  unfold radius
  linarith

/-- The smooth weight which replaces `ψ` on the `n`-th disc. -/
private def smoothWeight (ψ : ℂ → ℝ) (n : ℕ) : ℂ → ℝ :=
  moll (cut ψ (radius n + scale n)) (scale n)

private lemma contDiff_smoothWeight {ψ : ℂ → ℝ} (hψ : LocallyIntegrableOn ψ 𝔻) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothWeight ψ n) :=
  contDiff_moll (integrable_cut hψ (radius_add_scale_lt n)) (scale_pos n)

private lemma smoothWeight_eq (ψ : ℂ → ℝ) {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) (radius n)) :
    smoothWeight ψ n z = moll ψ (scale n) z := by
  rw [mem_ball_zero_iff] at hz
  exact moll_cut (scale_pos n) (by linarith)

private lemma smoothWeight_anti {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ)
    {n m : ℕ} (hnm : n ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (radius n)) :
    smoothWeight ψ m z ≤ smoothWeight ψ n z := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hzk := ball_subset_ball (radius_mono hk) hz
    have hzk' := ball_subset_ball (radius_mono (Nat.le_succ k)) hzk
    refine le_trans ?_ ih
    rw [smoothWeight_eq ψ hzk, smoothWeight_eq ψ hzk']
    have hs : scale (k + 1) = scale k / 4 := by
      rw [scale, scale, show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]
      ring
    refine moll_le_moll hδ h (scale_pos _) (by rw [hs]; linarith [scale_pos k]) ?_
    rw [mem_ball_zero_iff] at hzk
    have h1 := scale_le k
    have h2 : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    unfold radius at hzk
    rw [hs]
    linarith

private lemma ae_le_smoothWeight {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ) (n : ℕ) :
    ∀ᵐ z, z ∈ ball (0 : ℂ) (radius n) → ψ z ≤ smoothWeight ψ n z := by
  filter_upwards [ae_le_moll hδ h (scale_pos n) (radius_add_scale_lt n)] with z hz hzn
  rw [smoothWeight_eq ψ hzn]
  exact hz hzn

private lemma ae_tendsto_smoothWeight {ψ : ℂ → ℝ} (hψ : LocallyIntegrableOn ψ 𝔻) :
    ∀ᵐ z, z ∈ 𝔻 → Tendsto (fun n ↦ smoothWeight ψ n z) atTop (𝓝 (ψ z)) := by
  have hs : Tendsto scale atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall scale_pos⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  have hall := ae_all_iff.2 fun m ↦ ae_tendsto_moll hψ (radius_lt_one m)
  filter_upwards [hall] with z hz hzD
  obtain ⟨m, hm⟩ := exists_radius (isCompact_singleton (x := z)) (singleton_subset_iff.2 hzD)
  have hzm := singleton_subset_iff.1 hm
  refine ((hz m hzm).comp hs).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (smoothWeight_eq ψ (ball_subset_ball (radius_mono hn) hzm)).symm

/-- The square root of `e^{v} (1 - |z|²)`. -/
private def rootWeight (v : ℂ → ℝ) (z : ℂ) : ℝ := Real.sqrt (Real.exp (v z) * (1 - ‖z‖ ^ 2))

private lemma continuous_rootWeight {v : ℂ → ℝ} (hv : Continuous v) :
    Continuous (rootWeight v) :=
  (hv.rexp.mul (continuous_const.sub (continuous_norm.pow 2))).sqrt

private lemma rootWeight_mono {v v' : ℂ → ℝ} {z : ℂ} (hz : z ∈ 𝔻) (h : v z ≤ v' z) :
    rootWeight v z ≤ rootWeight v' z :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (one_sub_normSq_pos hz).le)

private lemma norm_sq_eq_weighted (v : ℂ → ℝ) {z : ℂ} (hz : z ∈ 𝔻) (a : ℂ) :
    ‖a‖ ^ 2 = ‖a * (rootWeight v z : ℂ)‖ ^ 2 * Real.exp (-v z) / (1 - ‖z‖ ^ 2) := by
  have h := one_sub_normSq_pos hz
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, rootWeight,
    Real.sq_sqrt (by positivity), Real.exp_neg]
  field_simp

private lemma eLpNorm_two_eq {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat]

private lemma enorm_rpow_two (a : ℂ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### The theorem -/

/-- The test functions `conj (∂̄α) e^{ψ_n/2} (1 - |z|²)^{1/2}` converge in `L²`. -/
private lemma tendsto_test {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ) {β : ℂ → ℂ}
    {m : ℕ} (hm : tsupport β ⊆ ball 0 (radius m))
    (hmem : ∀ n, MemLp (fun z ↦ β z * (rootWeight (smoothWeight ψ n) z : ℂ)) 2 volume)
    (hW : AEStronglyMeasurable (fun z ↦ β z * (rootWeight ψ z : ℂ)) volume) :
    ∃ hWmem : MemLp (fun z ↦ β z * (rootWeight ψ z : ℂ)) 2 volume,
      Tendsto (fun n ↦ (hmem n).toLp _) atTop (𝓝 (hWmem.toLp _)) := by
  have hbound : ∀ᵐ z, ∀ n, m ≤ n →
      ‖β z * (rootWeight (smoothWeight ψ n) z : ℂ) - β z * (rootWeight ψ z : ℂ)‖ ≤
          ‖β z * (rootWeight (smoothWeight ψ m) z : ℂ)‖ ∧
        ‖β z * (rootWeight ψ z : ℂ)‖ ≤ ‖β z * (rootWeight (smoothWeight ψ m) z : ℂ)‖ := by
    have hall := ae_all_iff.2 (ae_le_smoothWeight hδ h)
    filter_upwards [hall] with z hz n hn
    by_cases hzs : z ∈ tsupport β
    swap
    · simp [image_eq_zero_of_notMem_tsupport hzs]
    have hzm := hm hzs
    have hzn := ball_subset_ball (radius_mono hn) hzm
    have hzD := ball_radius_subset m hzm
    have h1 := rootWeight_mono (v := ψ) (v' := smoothWeight ψ n) hzD (hz n hzn)
    have h2 := rootWeight_mono (v := smoothWeight ψ n) (v' := smoothWeight ψ m) hzD
      (smoothWeight_anti hδ h hn hzm)
    have h0 : 0 ≤ rootWeight ψ z := Real.sqrt_nonneg _
    have hnorm : ∀ t : ℝ, 0 ≤ t → ‖β z * (t : ℂ)‖ = ‖β z‖ * t := fun t ht ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    have hm0 : 0 ≤ rootWeight (smoothWeight ψ m) z := Real.sqrt_nonneg _
    rw [← mul_sub, ← Complex.ofReal_sub, hnorm _ (sub_nonneg.2 h1), hnorm _ h0, hnorm _ hm0]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _),
      mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)⟩
  have hWmem : MemLp (fun z ↦ β z * (rootWeight ψ z : ℂ)) 2 volume :=
    (hmem m).mono hW (by
      filter_upwards [hbound] with z hz using (hz m le_rfl).2)
  refine ⟨hWmem, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem _ hWmem).2 ?_⟩
  have hfin : ∫⁻ z, ‖β z * (rootWeight (smoothWeight ψ m) z : ℂ)‖ₑ ^ (2 : ℝ) ≠ ∞ := by
    have := (hmem m).eLpNorm_lt_top
    rw [eLpNorm_two_eq (hmem m).aestronglyMeasurable] at this
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 this).ne
  have hlim : Tendsto (fun n ↦ ∫⁻ z, ‖β z * (rootWeight (smoothWeight ψ n) z : ℂ) -
      β z * (rootWeight ψ z : ℂ)‖ₑ ^ (2 : ℝ)) atTop (𝓝 (∫⁻ _ : ℂ, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun z ↦ ‖β z * (rootWeight (smoothWeight ψ m) z : ℂ)‖ₑ ^ (2 : ℝ))
      (Eventually.of_forall fun n ↦
        ((hmem n).aestronglyMeasurable.sub hW).eNorm.pow_const _) ?_ hfin ?_
    · filter_upwards [eventually_ge_atTop m] with n hn
      filter_upwards [hbound] with z hz
      exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 (hz n hn).1) (by norm_num)
    · have hall : ∀ᵐ z, z ∈ 𝔻 → Tendsto (fun n ↦ smoothWeight ψ n z) atTop (𝓝 (ψ z)) :=
        ae_tendsto_smoothWeight h.locallyIntegrableOn
      filter_upwards [hall] with z hz
      by_cases hzs : z ∈ tsupport β
      swap
      · simp [image_eq_zero_of_notMem_tsupport hzs]
      have h1 := hz (ball_radius_subset m (hm hzs))
      have h2 : Tendsto (fun n ↦ rootWeight (smoothWeight ψ n) z) atTop (𝓝 (rootWeight ψ z)) :=
        ((Real.continuous_exp.tendsto _).comp h1 |>.mul_const _).sqrt
      have h3 : Tendsto (fun n ↦ β z * (rootWeight (smoothWeight ψ n) z : ℂ) -
          β z * (rootWeight ψ z : ℂ)) atTop (𝓝 0) := by
        have := (((Complex.continuous_ofReal.tendsto _).comp h2).const_mul (β z)).sub_const
          (β z * (rootWeight ψ z : ℂ))
        rwa [sub_self] at this
      have h4 := (h3.eNorm.ennrpow_const (2 : ℝ))
      rwa [eNorm_zero, ENNReal.zero_rpow_of_pos two_pos] at h4
  rw [lintegral_zero] at hlim
  have h5 := hlim.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
  exact h5.congr fun n ↦ (eLpNorm_two_eq ((hmem n).aestronglyMeasurable.sub hW)).symm

/-- The solutions on the discs, normalized so that they are bounded in `L²(ℂ)`. -/
private lemma exists_solutions {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : HasInvLapGE ψ δ)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict 𝔻)) {A : ℝ≥0∞}
    (hA : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) = A)
    (hfin : A < ∞) (n : ℕ) :
    ∃ V : ℂ → ℂ, AEStronglyMeasurable V volume ∧
      ∫⁻ z, ‖V z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 / (δ / (1 + (1 / 2) ^ n) ^ 2) +
        4 / (δ / (1 + (1 / 2) ^ n) ^ 2) ^ 2) * A ∧
      IsWeakDbarSol (ball 0 (radius n))
        (fun z ↦ V z * (rootWeight (smoothWeight ψ n) z : ℂ)) g := by
  set δn : ℝ := δ / (1 + (1 / 2) ^ n) ^ 2 with hδn
  have hδn0 : 0 < δn := by positivity
  set D : Set ℂ := ball 0 (radius n)
  have hD : D ⊆ 𝔻 := ball_radius_subset n
  have hsm := contDiff_smoothWeight hψ.locallyIntegrableOn n
  have hlap : ∀ z ∈ D, δn ≤ invLap (smoothWeight ψ n) z := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    refine le_trans ?_ (le_invLap_moll_cut hδ.le hψ (radius_add_scale_lt n) (scale_pos n)
      (add_le_add_left hz'.le _))
    set a : ℝ := 1 - ‖z‖ ^ 2 with ha
    set t : ℝ := (1 / 2) ^ (n + 1) with ht
    have ht0 : 0 < t := by positivity
    have hat : t ≤ a := by
      have h1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 (hD hz)).le
      have h2 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      unfold radius at hz'
      rw [ha]
      linarith
    have hs : 2 * scale n ≤ a * (1 / 2) ^ n := by
      have h1 : 2 * scale n = t * (1 / 2) ^ (n + 2) := by
        rw [scale_eq, ← ht, pow_succ (1 / 2 : ℝ) (n + 2)]
        ring
      rw [h1]
      exact mul_le_mul hat (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (by positivity) (ht0.le.trans hat)
    have hden : 0 < a + 2 * scale n := by linarith [scale_pos n]
    have hfrac : 1 / (1 + (1 / 2) ^ n) ≤ a / (a + 2 * scale n) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      linarith
    rw [hδn, div_eq_mul_one_div, ← one_div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac 2) hδ.le
  have hle : ∫⁻ z in D, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-smoothWeight ψ n z) *
      (1 - ‖z‖ ^ 2)) ≤ A := by
    rw [← hA]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set hD)
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [ae_le_smoothWeight hδ.le hψ n] with z hz hzD
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (one_sub_normSq_pos (hD hzD)).le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hz hzD))) (sq_nonneg _)
  obtain ⟨U, hU, hsol⟩ := ohsawa_on isOpen_ball hD hδn0
    (hsm.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn hlap (hg.mono_set hD)
    (hle.trans_lt hfin)
  set V : ℂ → ℂ := D.indicator fun z ↦ U z / (rootWeight (smoothWeight ψ n) z : ℂ) with hV
  have hq0 : ∀ z ∈ D, (rootWeight (smoothWeight ψ n) z : ℂ) ≠ 0 := fun z hz ↦
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2
      (mul_pos (Real.exp_pos _) (one_sub_normSq_pos (hD hz)))).ne'
  have hUV : EqOn (fun z ↦ V z * (rootWeight (smoothWeight ψ n) z : ℂ)) U D := fun z hz ↦ by
    simp only [hV, indicator_of_mem hz, div_mul_cancel₀ _ (hq0 z hz)]
  have hUm : AEStronglyMeasurable U (volume.restrict D) := hsol.1.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V volume := by
    rw [hV, aestronglyMeasurable_indicator_iff measurableSet_ball]
    have hc := Complex.continuous_ofReal.comp (continuous_rootWeight hsm.continuous)
    exact (hUm.aemeasurable.div hc.measurable.aemeasurable).aestronglyMeasurable
  refine ⟨V, hVm, ?_, ?_, hsol.2.1, fun α hα hc hs ↦ ?_⟩
  · have h1 : ∫⁻ z, ‖V z‖ₑ ^ (2 : ℝ) = ∫⁻ z in D,
        ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-smoothWeight ψ n z) / (1 - ‖z‖ ^ 2)) := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz, enorm_rpow_two,
          norm_sq_eq_weighted (smoothWeight ψ n) (hD hz),
          show V z * (rootWeight (smoothWeight ψ n) z : ℂ) = U z from hUV hz]
      · rw [indicator_of_notMem hz, hV, indicator_of_notMem hz, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos]
    rw [h1]
    exact hU.trans (mul_le_mul_right hle _)
  · rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
    exact fun K hK hKc ↦ (hsol.1.integrableOn_compact_subset hK hKc).congr_fun
      (fun z hz ↦ (hUV (hK hz)).symm) hKc.measurableSet
  · rw [← hsol.2.2 α hα hc hs]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ tsupport α
    · exact congrArg (· * dbar α z) (hUV (hs hz))
    · simp [dbar_eq_zero_of_notMem_tsupport hz]

/-- The square root of the weight is measurable in the disc. -/
private lemma aestronglyMeasurable_rootWeight {ψ : ℂ → ℝ} (hψ : LocallyIntegrableOn ψ 𝔻) :
    AEStronglyMeasurable (fun z ↦ (rootWeight ψ z : ℂ)) (volume.restrict 𝔻) := by
  have h1 : AEMeasurable (rootWeight ψ) (volume.restrict 𝔻) :=
    (hψ.aestronglyMeasurable.aemeasurable.exp.mul
      (continuous_const.sub (continuous_norm.pow 2)).aemeasurable).sqrt
  exact (Complex.measurable_ofReal.comp_aemeasurable h1).aestronglyMeasurable

/-- The constants of the discs of radius `radius n` tend to the constant of the theorem. -/
private lemma tendsto_sqrt_ohsawa_constant {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((2 / (δ / (1 + (1 / 2) ^ n) ^ 2) +
        4 / (δ / (1 + (1 / 2) ^ n) ^ 2) ^ 2) * a)) atTop
      (𝓝 (Real.sqrt ((2 / δ + 4 / δ ^ 2) * a))) := by
  have hdl : Tendsto (fun n : ℕ ↦ δ / (1 + (1 / 2) ^ n) ^ 2) atTop (𝓝 δ) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_add 1).pow 2
    have h2 := h1.inv₀ (by norm_num)
    have h3 := h2.const_mul δ
    simpa [div_eq_mul_inv] using h3
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).div hdl hδ.ne'
  have h5 := (tendsto_const_nhds (x := (4 : ℝ))).div (hdl.pow 2) (pow_ne_zero 2 hδ.ne')
  exact ((h4.add h5).mul_const _).sqrt

/-- A function of `L²` times the square root of the weight is locally integrable in the disc. -/
private lemma locallyIntegrableOn_mul_rootWeight {δ : ℝ} (hδ : 0 ≤ δ) {ψ : ℂ → ℝ}
    (hψ : HasInvLapGE ψ δ) {X : ℂ → ℂ} (hX : MemLp X 2 volume) :
    LocallyIntegrableOn (fun z ↦ X z * (rootWeight ψ z : ℂ)) 𝔻 := by
  have hqm := aestronglyMeasurable_rootWeight hψ.locallyIntegrableOn
  rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
  intro K hKD hK
  obtain ⟨m, hm⟩ := exists_radius hK hKD
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hsm := (contDiff_smoothWeight hψ.locallyIntegrableOn m).continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_rootWeight hsm).continuousOn
  have hXK : IntegrableOn X K := (hX.restrict K).integrable one_le_two
  refine Integrable.mul_bdd (c := B) hXK (hqm.mono_set hKD) ?_
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [ae_le_smoothWeight hδ hψ m] with z hz hzK
  rw [Complex.norm_real]
  refine le_trans ?_ (hB z hzK)
  have h1 := rootWeight_mono (v := ψ) (hKD hzK) (hz (hm hzK))
  have h0 : 0 ≤ rootWeight ψ z := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h1)]
  exact h1

/-- The weak limit of the solutions on the discs solves the equation in the unit disc. -/
private lemma integral_weakLimit_mul_dbar {δ : ℝ} (hδ : 0 ≤ δ) {ψ : ℂ → ℝ}
    (hψ : HasInvLapGE ψ δ) {g : ℂ → ℂ} {V : ℕ → ℂ → ℂ} (hVmem : ∀ n, MemLp (V n) 2 volume)
    (hVs : ∀ n, IsWeakDbarSol (ball 0 (radius n))
      (fun z ↦ V n z * (rootWeight (smoothWeight ψ n) z : ℂ)) g)
    (X : Lp ℂ 2 (volume : Measure ℂ))
    (hXw : ∀ (y : ℕ → Lp ℂ 2 (volume : Measure ℂ)) Y, Tendsto y atTop (𝓝 Y) →
      Tendsto (fun n ↦ ⟪(hVmem n).toLp _, y n⟫_ℂ) (Ultrafilter.of atTop : Ultrafilter ℕ)
        (𝓝 ⟪X, Y⟫_ℂ))
    {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ 𝔻) :
    ∫ z, X z * (rootWeight ψ z : ℂ) * dbar α z = -∫ z, g z * α z := by
  have hqm := aestronglyMeasurable_rootWeight hψ.locallyIntegrableOn
  set x : ℕ → Lp ℂ 2 (volume : Measure ℂ) := fun n ↦ (hVmem n).toLp _
  obtain ⟨m, hm⟩ := exists_radius hc hs
  set β : ℂ → ℂ := fun z ↦ conj (dbar α z) with hβdef
  have hα2 : ContDiff ℝ 2 α := hα.of_le (WithTop.coe_le_coe.2 le_top)
  have hβ : Continuous β := Complex.continuous_conj.comp (contDiff_dbar hα2).continuous
  have hβ0 : ∀ z ∉ tsupport α, β z = 0 := fun z hz ↦ by
    simp [hβdef, dbar_eq_zero_of_notMem_tsupport hz]
  have hβs : tsupport β ⊆ tsupport α :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (hβ0 z h)) (isClosed_tsupport α)
  have hβc : HasCompactSupport β := hc.of_isClosed_subset (isClosed_tsupport β) hβs
  have hmem : ∀ n, MemLp (fun z ↦ β z * (rootWeight (smoothWeight ψ n) z : ℂ)) 2 volume :=
    fun n ↦ (hβ.mul (Complex.continuous_ofReal.comp (continuous_rootWeight
      (contDiff_smoothWeight hψ.locallyIntegrableOn n).continuous))).memLp_of_hasCompactSupport
      hβc.mul_right
  have hW : AEStronglyMeasurable (fun z ↦ β z * (rootWeight ψ z : ℂ)) volume := by
    have h1 : AEStronglyMeasurable (fun z ↦ β z * (rootWeight ψ z : ℂ))
        (volume.restrict 𝔻) := hβ.aestronglyMeasurable.mul hqm
    have h2 : (𝔻.indicator fun z ↦ β z * (rootWeight ψ z : ℂ)) =
        fun z ↦ β z * (rootWeight ψ z : ℂ) := by
      refine indicator_eq_self.2 fun z hz ↦ ?_
      by_contra h
      exact hz (by simp only [hβ0 z fun h' ↦ h (hs h'), zero_mul])
    rw [← h2, aestronglyMeasurable_indicator_iff measurableSet_ball]
    exact h1
  obtain ⟨hWmem, hlim⟩ := tendsto_test hδ hψ (hβs.trans hm) hmem hW
  have hlim' := hXw _ _ hlim
  have hinner : ∀ (v : Lp ℂ 2 (volume : Measure ℂ)) (w : ℂ → ℂ) (hw : MemLp w 2 volume),
      conj ⟪v, hw.toLp w⟫_ℂ = ∫ z, v z * conj (w z) := fun v w hw ↦ by
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, map_mul, Complex.conj_conj, mul_comm]
  have hprod : ∀ (v : ℂ → ℂ) (q : ℝ) (z : ℂ),
      v z * conj (β z * (q : ℂ)) = v z * (q : ℂ) * dbar α z := fun v q z ↦ by
    simp only [hβdef, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have hev : ∀ᶠ n in atTop, conj ⟪x n, (hmem n).toLp _⟫_ℂ = -∫ z, g z * α z := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hinner _ _ (hmem n), ← (hVs n).2.2 α hα hc
      (hm.trans (ball_subset_ball (radius_mono hn)))]
    refine integral_congr_ae ?_
    filter_upwards [(hVmem n).coeFn_toLp] with z hz
    rw [show x n z = V n z from hz]
    exact hprod (V n) _ z
  have h1 : conj ⟪X, hWmem.toLp _⟫_ℂ = -∫ z, g z * α z :=
    tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp hlim')
      (tendsto_const_nhds.congr' (EventuallyEq.symm (hev.filter_mono (Ultrafilter.of_le _))))
  rw [← h1, hinner _ _ hWmem]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (hprod X _ z).symm)

/-- **Theorem 3.5** (Ohsawa), for every subharmonic weight. -/
theorem theorem3_5 {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : HasInvLapGE ψ δ) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g := by
  obtain ⟨A, hA⟩ : ∃ A, ∫⁻ z in 𝔻,
      ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) = A := ⟨_, rfl⟩
  rw [hA] at hfin ⊢
  choose V hVm hVb hVs using exists_solutions hδ hψ hg hA hfin
  set C : ℝ → ℝ := fun d ↦ 2 / d + 4 / d ^ 2 with hC
  set d : ℕ → ℝ := fun n ↦ δ / (1 + (1 / 2) ^ n) ^ 2 with hd
  have hC0 : ∀ n, 0 ≤ C (d n) := fun n ↦ by
    have : 0 < d n := by simp only [hd]; positivity
    simp only [hC]; positivity
  have hb : ∀ n, ∫⁻ z, ‖V n z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C (d n) * A.toReal) := fun n ↦ by
    rw [ENNReal.ofReal_mul (hC0 n), ENNReal.ofReal_toReal hfin.ne]
    exact hVb n
  have hVmem : ∀ n, MemLp (V n) 2 volume := fun n ↦ by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_two_eq (hVm n)]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ((hb n).trans_lt ENNReal.ofReal_lt_top).ne
  set x : ℕ → Lp ℂ 2 (volume : Measure ℂ) := fun n ↦ (hVmem n).toLp _
  have hx : ∀ n, ‖x n‖ ≤ Real.sqrt (C (d n) * A.toReal) := fun n ↦ by
    have h0 : 0 ≤ C (d n) * A.toReal := mul_nonneg (hC0 n) ENNReal.toReal_nonneg
    rw [Lp.norm_toLp, eLpNorm_two_eq (hVm n), Real.sqrt_eq_rpow]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num)]
    exact ENNReal.rpow_le_rpow (hb n) (by norm_num)
  have hblim : Tendsto (fun n ↦ Real.sqrt (C (d n) * A.toReal)) atTop
      (𝓝 (Real.sqrt (C δ * A.toReal))) := tendsto_sqrt_ohsawa_constant hδ _
  obtain ⟨X, hXn, hXw⟩ := exists_weak_limit_of_tendsto x hx hblim
  have hXm : AEStronglyMeasurable (X : ℂ → ℂ) volume := Lp.aestronglyMeasurable X
  set U : ℂ → ℂ := fun z ↦ X z * (rootWeight ψ z : ℂ)
  have hUloc : LocallyIntegrableOn U 𝔻 :=
    locallyIntegrableOn_mul_rootWeight hδ.le hψ (Lp.memLp X)
  have hgloc : LocallyIntegrableOn g 𝔻 := by
    rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
    intro K hKD hK
    obtain ⟨m, hm⟩ := exists_radius hK hKD
    exact (hVs m).2.1.integrableOn_compact_subset hm hK
  refine ⟨U, ?_, hUloc, hgloc, fun α hα hc hs ↦ ?_⟩
  · have hC0' : 0 ≤ C δ := by simp only [hC]; positivity
    have h1 : ∫⁻ z, ‖X z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C δ * A.toReal) := by
      have h0 : 0 ≤ C δ * A.toReal := mul_nonneg hC0' ENNReal.toReal_nonneg
      have h2 : eLpNorm (X : ℂ → ℂ) 2 volume ≤ ENNReal.ofReal (Real.sqrt (C δ * A.toReal)) := by
        rw [← Lp.eNorm_def, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hXn
      rw [eLpNorm_two_eq hXm, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num)] at h2
      exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h2
    rw [ENNReal.ofReal_mul hC0', ENNReal.ofReal_toReal hfin.ne] at h1
    refine le_trans ?_ h1
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral 𝔻 _)
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [enorm_rpow_two]
    exact congrArg _ (norm_sq_eq_weighted ψ hz (X z)).symm
  · exact integral_weakLimit_mul_dbar hδ.le hψ hVmem (fun n ↦ (hVs n)) X hXw hα hc hs

end Tesi.Chapter3
