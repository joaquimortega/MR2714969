/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26
public import TesiOrtegaCerda.Chapter2.Bounded.PullBack
import CharpentierOrtegaCerda.Basic

/-!
# Theorem 2.1'

A closed positive current of the bidisc whose coefficient `θ₁₂` vanishes near the tori
`|z₁| = r₁ n`, `|z₂| = r₂ n`, whose slices have bounded mass there, and which satisfies the Blaschke
condition has a potential which is negative and integrable. It is the limit of the potentials given
by Lemma 2.6 for the dilated currents.
-/

public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff Distributions

namespace Tesi.Bounded

local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The equation tested against a function supported in a ball passes to uniform limits on that
ball. -/
private theorem integral_eq_of_uniform_limit {c : ℂ} {l : Filter ℕ} [l.NeBot]
    {v : ℕ → ℂ × ℂ → ℝ} {u : ℂ × ℂ → ℝ} {r : ℝ} {j k : Fin 2} (φ : 𝓓(ZB.bidisc, ℂ))
    (hφ : tsupport φ ⊆ ball 0 r)
    (hv : ∀ᶠ n in l, IntegrableOn (v n) (ball 0 r) ∧
      ∫ z, (v n z : ℂ) * ZB.dz j (ZB.dzbar k φ) z = c)
    (hu : IntegrableOn u (ball 0 r))
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ᵐ z ∂volume.restrict (ball 0 r), |v n z - u z| ≤ ε) :
    ∫ z, (u z : ℂ) * ZB.dz j (ZB.dzbar k φ) z = c := by
  set D : ℂ × ℂ → ℂ := fun z ↦ ZB.dz j (ZB.dzbar k φ) z
  have hDψ : ⇑(ZB.testDz j (ZB.testDzbar k φ)) = D := rfl
  have hDc : Continuous D := hDψ ▸ (ZB.testDz j (ZB.testDzbar k φ)).continuous
  have hDs : HasCompactSupport D := hDψ ▸ (ZB.testDz j (ZB.testDzbar k φ)).hasCompactSupport
  obtain ⟨B, hB⟩ := hDs.exists_bound_of_continuous hDc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : ∀ z ∉ tsupport φ, D z = 0 := fun z hz ↦
    dz_dzbar_eq_zero_of_notMem_tsupport j k hz
  have hrestr : ∀ w : ℂ × ℂ → ℝ, ∫ z, (w z : ℂ) * D z
      = ∫ z in ball 0 r, (w z : ℂ) * D z := fun w ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [hD0 z fun h ↦ hz (hφ h), mul_zero]).symm
  have hwD : ∀ w : ℂ × ℂ → ℝ, IntegrableOn w (ball 0 r) →
      IntegrableOn (fun z ↦ (w z : ℂ) * D z) (ball 0 r) := fun w hw ↦
    hw.ofReal.mul_bdd hDc.aestronglyMeasurable (ae_of_all _ hB)
  rw [hrestr]
  set V : ℝ := volume.real (ball (0 : ℂ × ℂ) r) with hV
  have : 0 ≤ V := measureReal_nonneg
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  set δ : ℝ := ε / (B * V + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  obtain ⟨n, ⟨hn, heq⟩, hclose⟩ := (hv.and (hunif δ hδ0)).exists
  rw [dist_eq_norm, ← heq, hrestr, ← integral_sub (hwD u hu) (hwD (v n) hn)]
  refine (norm_setIntegral_le_of_norm_le_const_ae' (C := δ * B) measure_ball_lt_top ?_).trans ?_
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hclose] with z hz hzm
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
    exact mul_le_mul (hz hzm) (hB z) (norm_nonneg _) hδ0.le
  · rw [← hV, hδ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- A function which is a uniform limit, on every ball of an exhaustion of the bidisc, of
solutions of the equation on that ball is a solution. -/
private theorem solution_of_uniform_limit {Θ : ZB.ClosedPositiveCurrent} {K : ℝ≥0}
    (𝒰 : Ultrafilter ℕ) (v : ℕ → ℂ × ℂ → ℝ) (u : ℂ × ℂ → ℝ) (S : ℕ → ℝ) (N : ℕ → ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hS : Monotone S) (hS1 : ∀ m, S m < 1)
    (hSlim : Tendsto S atTop (𝓝 1))
    (hint : ∀ m n, N m ≤ n → IntegrableOn (v n) (ball 0 (S m)))
    (hK : ∀ m n, N m ≤ n → ∫⁻ z in ball 0 (S m), ‖v n z‖ₑ ≤ K)
    (hneg : ∀ m n, N m ≤ n → ∀ᵐ z ∂volume.restrict (ball 0 (S m)), v n z ≤ 0)
    (heq : ∀ m n, N m ≤ n → ∀ (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)), tsupport φ ⊆ ball 0 (S m) →
      ∫ z, (v n z : ℂ) * ZB.dz j (ZB.dzbar k φ) z = Θ.coeff j k φ)
    (hunif : ∀ m, ∀ ε > (0 : ℝ), ∀ᶠ n in (𝒰 : Filter ℕ),
      ∀ᵐ z ∂volume.restrict (ball 0 (S m)), |v n z - u z| ≤ ε) :
    ZB.IsSolution Θ u ∧ (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
      ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ K := by
  have hcover : (ZB.bidisc : Set (ℂ × ℂ)) = ⋃ m, ball 0 (S m) := by
    rw [← ball_eq_bidisc]
    refine Subset.antisymm (fun z hz ↦ ?_)
      (iUnion_subset fun m ↦ ball_subset_ball (hS1 m).le)
    obtain ⟨m, hm⟩ := (hSlim.eventually_const_lt (mem_ball_zero_iff.1 hz)).exists
    exact mem_iUnion.2 ⟨m, mem_ball_zero_iff.2 hm⟩
  have hNm : ∀ m, ∀ᶠ n in (𝒰 : Filter ℕ), N m ≤ n := fun m ↦
    h𝒰 (eventually_ge_atTop (N m))
  -- a sequence which converges to `u`
  have hseq : ∀ m, ∃ n : ℕ → ℕ, (∀ i, N m ≤ n i) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) (S m)),
        Tendsto (fun i ↦ v (n i) z) atTop (𝓝 (u z)) := by
    intro m
    have h : ∀ i : ℕ, ∃ n, N m ≤ n ∧ ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) (S m)),
        |v n z - u z| ≤ 1 / ((i : ℝ) + 1) := fun i ↦
      ((hNm m).and (hunif m _ (by positivity))).exists
    choose n hn hb using h
    refine ⟨n, hn, ?_⟩
    filter_upwards [ae_all_iff.2 hb] with z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hz tendsto_one_div_add_atTop_nhds_zero_nat
  have hmeas : ∀ m, AEStronglyMeasurable u (volume.restrict (ball 0 (S m))) := by
    intro m
    obtain ⟨n, hn, ht⟩ := hseq m
    exact aestronglyMeasurable_of_tendsto_ae _ (fun i ↦ (hint m _ (hn i)).1) ht
  have hneg' : ∀ m, ∀ᵐ z ∂volume.restrict (ball 0 (S m)), u z ≤ 0 := by
    intro m
    obtain ⟨n, hn, ht⟩ := hseq m
    filter_upwards [ht, ae_all_iff.2 fun i ↦ hneg m _ (hn i)] with z hz hz'
    exact le_of_tendsto' hz hz'
  have hbound : ∀ m, ∫⁻ z in ball 0 (S m), ‖u z‖ₑ ≤ K := by
    intro m
    obtain ⟨n, hn, ht⟩ := hseq m
    calc ∫⁻ z in ball 0 (S m), ‖u z‖ₑ
        = ∫⁻ z in ball 0 (S m), liminf (fun i ↦ ‖v (n i) z‖ₑ) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [ht] with z hz
          exact hz.eNorm.liminf_eq.symm
      _ ≤ liminf (fun i ↦ ∫⁻ z in ball 0 (S m), ‖v (n i) z‖ₑ) atTop :=
          lintegral_liminf_le' fun i ↦ (hint m _ (hn i)).1.eNorm
      _ ≤ K := liminf_le_of_le (h := fun b hb ↦ by
          obtain ⟨i, hi⟩ := hb.exists
          exact hi.trans (hK m _ (hn i)))
  have hmono : Monotone fun m ↦ ball (0 : ℂ × ℂ) (S m) := fun _ _ h ↦ ball_subset_ball (hS h)
  have htot : ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ K := by
    rw [hcover, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le hbound
  have hmeasD : AEStronglyMeasurable u (volume.restrict (ZB.bidisc : Set (ℂ × ℂ))) := by
    rw [hcover]; exact aestronglyMeasurable_iUnion_iff.2 hmeas
  have hu : IntegrableOn u (ZB.bidisc : Set (ℂ × ℂ)) :=
    ⟨hmeasD, htot.trans_lt ENNReal.coe_lt_top⟩
  refine ⟨⟨hu.locallyIntegrableOn, fun j k φ ↦ ?_⟩, ?_, htot⟩
  swap
  · rw [hcover, ae_restrict_iUnion_iff]; exact hneg'
  -- the equation
  obtain ⟨m, hm⟩ : ∃ m, tsupport φ ⊆ ball 0 (S m) := by
    refine φ.hasCompactSupport.isCompact.elim_directed_cover (fun m ↦ ball 0 (S m))
      (fun _ ↦ isOpen_ball) (by rw [← hcover]; exact φ.tsupport_subset) hmono.directed_le
  have huS : IntegrableOn u (ball 0 (S m)) :=
    hu.mono_set (by rw [hcover]; exact subset_iUnion (fun m ↦ ball (0 : ℂ × ℂ) (S m)) m)
  have hbid : ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z : ℂ) * ZB.dz j (ZB.dzbar k φ) z
      = ∫ z, (u z : ℂ) * ZB.dz j (ZB.dzbar k φ) z :=
    ZB.setIntegral_mul_test _ (ZB.testDz j (ZB.testDzbar k φ))
  change Θ.coeff j k φ = ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z : ℂ) * ZB.dz j (ZB.dzbar k φ) z
  rw [hbid]
  refine (integral_eq_of_uniform_limit (l := 𝒰) (v := v) φ hm ?_ huS (hunif m)).symm
  filter_upwards [hNm m] with n hn
  exact ⟨hint m n hn, heq m n hn j k φ hm⟩

/-- An almost everywhere property on an open set, read after a dilation. -/
private theorem ae_comp_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℂ × ℂ → Prop}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) (h : ∀ᵐ z ∂volume.restrict U, p z) :
    ∀ᵐ z, scale a b z ∈ U → p (scale a b z) := by
  have h' := (ae_restrict_iff' hU.measurableSet).1 h
  refine ae_of_ae_map (p := fun x ↦ x ∈ U → p x) (scale a b).continuous.aemeasurable ?_
  rw [map_scale_volume ha hb]
  exact Measure.ae_smul_measure h' _

/-- A dilation is quasi-measure-preserving between two sets which it maps one into the other. -/
private theorem quasiMeasurePreserving_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {s t : Set (ℂ × ℂ)} (h : MapsTo (scale a b) s t) :
    QuasiMeasurePreserving (scale a b) (volume.restrict s) (volume.restrict t) := by
  refine QuasiMeasurePreserving.restrict ⟨(scale _ _).continuous.measurable.aemeasurable, ?_⟩ h
  rw [map_scale_volume ha hb]
  exact Measure.smul_absolutelyContinuous

/-- The norm of the image of a point by a dilation with equal radii. -/
private theorem norm_scale_self {R : ℝ} (hR : 0 ≤ R) (z : ℂ × ℂ) : ‖scale R R z‖ = R * ‖z‖ := by
  change ‖R • z‖ = _
  rw [norm_smul, Real.norm_of_nonneg hR]

/-- The Blaschke mass of the dilated slice kernels is at most four times that of the kernels. -/
private theorem blaschkeMass_pullKernel_le (κ₁ κ₂ : Kernel ℂ ℂ) {a b : ℝ} (ha : 1 / 2 ≤ a)
    (ha1 : a < 1) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    blaschkeMass (pullKernel κ₁ b a) (pullKernel κ₂ a b) ≤ 4 * blaschkeMass κ₁ κ₂ := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have h1 := lintegral_min_pullKernel_le κ₁ hb0 hb1 hb ha0 ha1
  have h2 := lintegral_min_pullKernel_le κ₂ ha0 ha1 ha hb0 hb1
  have e : ∀ κ : Kernel ℂ ℂ,
      ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (min (1 - ‖w‖) (1 - ‖ζ‖)) ∂κ w
        = ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (min (1 - ‖ζ‖) (1 - ‖w‖)) ∂κ w := fun κ ↦
    lintegral_congr fun w ↦ lintegral_congr fun ζ ↦ by rw [min_comm]
  unfold blaschkeMass
  rw [e (pullKernel κ₂ a b), e κ₂, mul_add]
  exact add_le_add h1 h2

/-- A corner whose image by a dilation is near the torus. -/
private theorem exists_corner_scale {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) {U : Set (ℂ × ℂ)} (hU : IsOpen U) (h : COC.torus a b ⊆ U) :
    ∃ ρ < (1 : ℝ), ∀ z ∈ COC.corner ρ, scale a b z ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := (COC.isCompact_torus a b).exists_thickening_subset_open hU h
  refine ⟨max (1 / 2) (1 - δ / 2), max_lt (by norm_num) (by linarith), fun z hz ↦ hsub ?_⟩
  have key : ∀ (s : ℝ) (w : ℂ), 0 < s → s < 1 → max (1 / 2) (1 - δ / 2) < ‖w‖ → ‖w‖ < 1 →
      ∃ x : ℂ, ‖x‖ = s ∧ dist (s • w) x < δ := by
    intro s w hs hs1 h1 h2
    have hw : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans h1.le)
    refine ⟨s • (‖w‖⁻¹ • w), ?_, ?_⟩
    · rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw.ne', mul_one,
        Real.norm_of_nonneg hs.le]
    · have e : s • w - s • (‖w‖⁻¹ • w) = (s * (1 - ‖w‖⁻¹)) • w := by
        rw [smul_smul, ← sub_smul, mul_sub, mul_one]
      have e2 : (1 - ‖w‖⁻¹) * ‖w‖ = ‖w‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hw.ne']
      have e3 : ‖s * (1 - ‖w‖⁻¹)‖ * ‖w‖ = s * (1 - ‖w‖) := by
        have : 1 - ‖w‖⁻¹ ≤ 0 := by
          have := (one_le_inv₀ hw).2 h2.le
          linarith
        rw [norm_mul, Real.norm_of_nonneg hs.le, Real.norm_of_nonpos this, mul_assoc,
          neg_mul, e2, neg_sub]
      rw [dist_eq_norm, e, norm_smul, e3]
      have := (le_max_right (1 / 2) (1 - δ / 2)).trans_lt h1
      exact (mul_le_of_le_one_left (by linarith) hs1.le).trans_lt (by linarith)
  obtain ⟨x, hx, hxd⟩ := key a z.1 ha ha1 hz.1 hz.2.1
  obtain ⟨y, hy, hyd⟩ := key b z.2 hb hb1 hz.2.2.1 hz.2.2.2
  refine mem_thickening_iff.2 ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hxd hyd

/-- The potential of `Θ` on the bidisc of radii `a`, `b`, given by Lemma 2.6 for the dilated
current. -/
private theorem exists_solution_scale {C : ℝ≥0}
    (hC : ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ) (r : ℝ)
      (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → r < 1 → VanishesOn Θ (COC.corner r) →
        (∀ᵐ z ∂volume.restrict (COC.corner r), κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) →
          blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
            (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
              ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A))
    {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} {a b : ℝ} {M A : ℝ≥0}
    (hκ : ZB.IsSlicing Θ κ₁ κ₂) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hvan : ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus a b ⊆ U ∧ VanishesOn Θ U)
    (hmass : ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus a b ⊆ U ∧
      ∀ᵐ z ∂volume.restrict U, κ₁ z.2 (ball 0 a) + κ₂ z.1 (ball 0 b) ≤ M)
    (hA : blaschkeMass κ₁ κ₂ ≤ A) :
    ∃ v : ℂ × ℂ → ℝ, ∀ R : ℝ, R ≤ a → R ≤ b →
      IntegrableOn v (ball 0 R) ∧ ∫⁻ z in ball 0 R, ‖v z‖ₑ ≤ C * (M + 4 * A) ∧
        (∀ᵐ z ∂volume.restrict (ball 0 R), v z ≤ 0) ∧
          ∀ (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)), tsupport φ ⊆ ball 0 R →
            ∫ z, (v z : ℂ) * ZB.dz j (ZB.dzbar k φ) z = Θ.coeff j k φ := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  obtain ⟨U, hUo, hUt, hUv⟩ := hvan
  obtain ⟨U', hUo', hUt', hUm⟩ := hmass
  obtain ⟨ρ, hρ1, hρ⟩ := exists_corner_scale ha0 ha1 hb0 hb1 hUo hUt
  obtain ⟨ρ', hρ1', hρ'⟩ := exists_corner_scale ha0 ha1 hb0 hb1 hUo' hUt'
  have hm' : ∀ᵐ z ∂volume.restrict (COC.corner (max ρ ρ')),
      pullKernel κ₁ b a z.2 ZB.disc + pullKernel κ₂ a b z.1 ZB.disc ≤ M := by
    refine (ae_restrict_iff' (COC.isOpen_corner _).measurableSet).2 ?_
    filter_upwards [ae_comp_scale ha0 hb0 hUo' hUm] with z hz hzc
    rw [pullKernel_disc κ₁ b ha0, pullKernel_disc κ₂ a hb0]
    exact hz (hρ' z (COC.corner_anti (le_max_right _ _) hzc))
  have hA' : blaschkeMass (pullKernel κ₁ b a) (pullKernel κ₂ a b) ≤ ((4 * A : ℝ≥0) : ℝ≥0∞) := by
    refine (blaschkeMass_pullKernel_le κ₁ κ₂ ha ha1 hb hb1).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; exact mul_le_mul' le_rfl hA
  obtain ⟨u, hu, huneg, huK⟩ := hC (pullCurrent ha0 hb0 ha1 hb1 Θ) (pullKernel κ₁ b a)
    (pullKernel κ₂ a b) (max ρ ρ') M (4 * A) (isSlicing_pullCurrent ha0 hb0 ha1 hb1 hκ)
    (max_lt hρ1 hρ1')
    (pullCurrent_vanishes ha0 hb0 ha1 hb1 hUv fun z hz ↦ hρ z
      (COC.corner_anti (le_max_left _ _) hz))
    hm' hA'
  rw [ENNReal.coe_mul] at huK
  have huK' : ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + 4 * A) := by
    simpa using huK
  have ha' : 0 < a⁻¹ := inv_pos.2 ha0
  have hb' : 0 < b⁻¹ := inv_pos.2 hb0
  set v : ℂ × ℂ → ℝ := fun z ↦ u (scale a⁻¹ b⁻¹ z) with hv
  refine ⟨v, fun R hRa hRb ↦ ?_⟩
  have hin : ball (0 : ℂ × ℂ) R ⊆ scale a⁻¹ b⁻¹ ⁻¹' (ZB.bidisc : Set (ℂ × ℂ)) := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    have key : ∀ (s : ℝ) (w : ℂ), 0 < s → R ≤ s → ‖w‖ ≤ ‖z‖ → s⁻¹ • w ∈ ball (0 : ℂ) 1 := by
      intro s w hs hRs hw
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
        inv_mul_lt_iff₀ hs, mul_one]
      exact hw.trans_lt (hz'.trans_le hRs)
    exact ⟨key a z.1 ha0 hRa (norm_fst_le z), key b z.2 hb0 hRb (norm_snd_le z)⟩
  have hum : AEStronglyMeasurable u (volume.restrict (ZB.bidisc : Set (ℂ × ℂ))) :=
    hu.locallyIntegrableOn.aestronglyMeasurable
  have hqmp := quasiMeasurePreserving_scale ha' hb'
    (mapsTo_preimage (scale a⁻¹ b⁻¹) (ZB.bidisc : Set (ℂ × ℂ)))
  have hvm : AEStronglyMeasurable v (volume.restrict (ball 0 R)) :=
    (hum.comp_quasiMeasurePreserving hqmp).mono_measure (Measure.restrict_mono hin le_rfl)
  have hvK : ∫⁻ z in ball 0 R, ‖v z‖ₑ ≤ C * (M + 4 * A) := by
    refine (lintegral_mono_set hin).trans ?_
    rw [hv, setLIntegral_comp_scale ha' hb' fun x ↦ ‖u x‖ₑ]
    refine le_trans (mul_le_of_le_one_left (zero_le) ?_) huK'
    refine ENNReal.ofReal_le_one.2 ?_
    rw [inv_pow, inv_pow, inv_inv, inv_inv]
    have h1 : a ^ 2 ≤ 1 := pow_le_one₀ ha0.le ha1.le
    have h2 : b ^ 2 ≤ 1 := pow_le_one₀ hb0.le hb1.le
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hfin : (C : ℝ≥0∞) * (M + 4 * A) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top⟩)
  refine ⟨⟨hvm, hvK.trans_lt hfin⟩, hvK, ?_, fun j k φ hφ ↦ ?_⟩
  · exact ae_mono (Measure.restrict_mono hin le_rfl)
      (hqmp.ae (p := fun x ↦ u x ≤ 0) huneg)
  · exact integral_comp_eq_coeff ha0 hb0 ha1 hb1 hu j k φ fun z hz ↦ hin (hφ hz)

/-- The dilation of ratio `R` maps the unit ball into the ball of radius `R`. -/
private theorem mapsTo_scale_ball {R : ℝ} (hR : 0 < R) :
    MapsTo (scale R R) (ball 0 1) (ball 0 R) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_scale_self hR.le]
  exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz)

/-- The `L¹` bound for the dilated difference of two functions with bounded `L¹` norm on the ball
of radius `R`. -/
private theorem integrableOn_dilated_sub {R : ℝ} (hR : 0 < R) {K : ℝ≥0} {f g : ℂ × ℂ → ℝ}
    (hf : IntegrableOn f (ball 0 R)) (hg : IntegrableOn g (ball 0 R))
    (hfK : ∫⁻ z in ball 0 R, ‖f z‖ₑ ≤ K) (hgK : ∫⁻ z in ball 0 R, ‖g z‖ₑ ≤ K) :
    IntegrableOn (fun z ↦ f (scale R R z) - g (scale R R z)) (ball 0 1) ∧
      ∫⁻ z in ball 0 1, ‖f (scale R R z) - g (scale R R z)‖ₑ
        ≤ ENNReal.ofReal (R ^ 4)⁻¹ * (2 * K) := by
  have hR' : 0 < R⁻¹ := inv_pos.2 hR
  have hpre : scale R⁻¹ R⁻¹ ⁻¹' ball (0 : ℂ × ℂ) 1 = ball 0 R := by
    ext z
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, norm_scale_self hR'.le,
      inv_mul_lt_iff₀ hR, mul_one]
  have hK : ∫⁻ z in ball 0 1, ‖f (scale R R z) - g (scale R R z)‖ₑ
      ≤ ENNReal.ofReal (R ^ 4)⁻¹ * (2 * K) := by
    have h := setLIntegral_comp_scale hR' hR'
      (fun z ↦ ‖f (scale R R z) - g (scale R R z)‖ₑ) (ball 0 1)
    simp only [scale_inv_scale hR.ne' hR.ne', hpre] at h
    have h2 : ∫⁻ x in ball 0 R, ‖f x - g x‖ₑ ≤ 2 * K := by
      refine (lintegral_mono fun x ↦ eNorm_sub_le).trans ?_
      rw [lintegral_add_left' hf.1.eNorm, two_mul]
      exact add_le_add hfK hgK
    have e : ((R⁻¹ ^ 2)⁻¹ * (R⁻¹ ^ 2)⁻¹ : ℝ) = R ^ 4 := by
      rw [inv_pow, inv_inv]; ring
    rw [e] at h
    rw [h] at h2
    have h3 := mul_le_mul' (le_refl (ENNReal.ofReal (R ^ 4)⁻¹)) h2
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), ENNReal.ofReal_one, one_mul] at h3
  have hfin : ENNReal.ofReal (R ^ 4)⁻¹ * (2 * K) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top)
  have hqmp := quasiMeasurePreserving_scale hR hR (mapsTo_scale_ball hR)
  exact ⟨⟨(hf.1.comp_quasiMeasurePreserving hqmp).sub (hg.1.comp_quasiMeasurePreserving hqmp),
    hK.trans_lt hfin⟩, hK⟩

/-- If two functions solve the same equation on the ball of radius `R`, their dilated difference
is pluriharmonic. -/
private theorem isPluriharmonic_dilated_sub {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    {f g : ℂ × ℂ → ℝ} (hf : IntegrableOn f (ball 0 R)) (hg : IntegrableOn g (ball 0 R))
    (heq : ∀ (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)), tsupport φ ⊆ ball 0 R →
      ∫ z, (f z : ℂ) * ZB.dz j (ZB.dzbar k φ) z = ∫ z, (g z : ℂ) * ZB.dz j (ZB.dzbar k φ) z)
    (hw : IntegrableOn (fun z ↦ f (scale R R z) - g (scale R R z)) (ball 0 1)) :
    ZB.IsPluriharmonic (fun z ↦ f (scale R R z) - g (scale R R z)) := by
  have hR' : 0 < R⁻¹ := inv_pos.2 hR
  have hwi : IntegrableOn (fun z ↦ f (scale R R z) - g (scale R R z))
      (ZB.bidisc : Set (ℂ × ℂ)) := ball_eq_bidisc ▸ hw
  refine ⟨hwi.locallyIntegrableOn, fun j k φ ↦ ?_⟩
  have hφR : ∀ z ∈ tsupport φ, ‖scale R R z‖ < R := by
    intro z hz
    have h := φ.tsupport_subset hz
    rw [← ball_eq_bidisc] at h
    exact mem_ball_zero_iff.1 (mapsTo_scale_ball hR h)
  have hsupp : ∀ z ∈ tsupport φ, scale R⁻¹⁻¹ R⁻¹⁻¹ z ∈ (ZB.bidisc : Set (ℂ × ℂ)) := by
    intro z hz
    rw [inv_inv, ← ball_eq_bidisc, mem_ball_zero_iff]
    exact (hφR z hz).trans hR1
  set ψ := compScale R⁻¹ R⁻¹ hR'.ne' hR'.ne' φ hsupp
  have hψs : tsupport ψ ⊆ ball 0 R := by
    refine (tsupport_compScale_subset _ _ _ _).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [inv_inv, mem_ball_zero_iff]
    exact hφR z hz
  set D : ℂ × ℂ → ℂ := fun x ↦ ZB.dz j (ZB.dzbar k ψ) x
  have hDc : Continuous D := (ZB.testDz j (ZB.testDzbar k ψ)).continuous
  obtain ⟨B, hB⟩ :=
    (ZB.testDz j (ZB.testDzbar k ψ)).hasCompactSupport.exists_bound_of_continuous
      (ZB.testDz j (ZB.testDzbar k ψ)).continuous
  have hDs : ∀ x ∉ ball (0 : ℂ × ℂ) R, D x = 0 := by
    intro x hx
    exact dz_dzbar_eq_zero_of_notMem_tsupport j k fun h ↦ hx (hψs h)
  have hvD : ∀ v : ℂ × ℂ → ℝ, IntegrableOn v (ball 0 R) →
      Integrable fun x ↦ (v x : ℂ) * D x := by
    intro v hv
    have h : IntegrableOn (fun x ↦ (v x : ℂ) * D x) (ball 0 R) :=
      hv.ofReal.mul_bdd hDc.aestronglyMeasurable (ae_of_all _ hB)
    exact h.integrable_of_forall_notMem_eq_zero fun x hx ↦ by rw [hDs x hx, mul_zero]
  have hφψ : ∀ z, ZB.dz j (ZB.dzbar k φ) z = (R : ℂ) * R * D (scale R R z) := by
    intro z
    have e : ⇑φ = fun x ↦ ψ (scale R R x) := by
      funext x
      change φ x = φ (scale R⁻¹ R⁻¹ (scale R R x))
      rw [scale_scale hR.ne' hR.ne']
    have h := dz_dzbar_comp_scale (f := ψ)
      (ψ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) R R j k z
    rw [← e] at h
    simpa [radius] using h
  have h0 : ∫ x, ((f x : ℂ) - g x) * D x = 0 := by
    simp only [sub_mul]
    rw [integral_sub (hvD f hf) (hvD g hg), heq j k ψ hψs, sub_self]
  have h5 := integral_comp_scale hR hR fun x ↦ ((f x : ℂ) - g x) * D x
  rw [h0, mul_zero] at h5
  have e : ∀ z, ((f (scale R R z) - g (scale R R z) : ℝ) : ℂ) * ZB.dz j (ZB.dzbar k φ) z
      = (R : ℂ) * R * (((f (scale R R z) : ℂ) - g (scale R R z)) * D (scale R R z)) := by
    intro z
    rw [hφψ]
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero, h5, mul_zero]
  intro x hx
  rw [hDs, mul_zero]
  intro h
  rw [← ball_eq_bidisc] at hx
  rw [mem_ball_zero_iff, norm_scale_self hR.le] at h
  exact hx (mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left (by rwa [mul_one]) hR.le))

/-- A family of pluriharmonic functions of the bidisc which is bounded in `L¹` has, along an
ultrafilter, a locally uniform limit (after a choice of representatives). -/
private theorem exists_limit_of_isPluriharmonic (𝒰 : Ultrafilter ℕ) (w : ℕ → ℂ × ℂ → ℝ)
    (N : ℕ) {M : ℝ≥0∞} (hM : M < ⊤) (hwi : ∀ n, N ≤ n → IntegrableOn (w n) (ball 0 1))
    (hwK : ∀ n, N ≤ n → ∫⁻ z in ball 0 1, ‖w n z‖ₑ ≤ M)
    (hph : ∀ n, N ≤ n → ZB.IsPluriharmonic (w n)) :
    ∃ (F : ℕ → ℂ × ℂ → ℝ) (g : ℂ × ℂ → ℝ),
      (∀ n, N ≤ n → ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) 1), F n z = w n z) ∧
        ∀ ρ < (1 : ℝ), TendstoUniformlyOn F g (𝒰 : Filter ℕ) (closedBall 0 ρ) := by
  have hG : ∀ n, N ≤ n → ∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) 1), w n z = (G z).re := by
    intro n hn
    rw [ball_eq_bidisc]
    exact (hph n hn).exists_re_ae_eq
  choose! G hGd hGe using hG
  set F : ℕ → ℂ × ℂ → ℝ := fun n z ↦ if N ≤ n then (G n z).re else 0 with hF
  have hFw : ∀ n, N ≤ n → ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) 1), F n z = w n z := by
    intro n hn
    filter_upwards [hGe n hn] with z hz
    simp only [hF, hn, ite_true, hz]
  have hF0 : ∀ n, ¬ N ≤ n → F n = 0 := fun n hn ↦ by
    funext z; simp only [hF, hn, ite_false, Pi.zero_apply]
  have hFi : ∀ n, IntegrableOn (F n) (ball 0 1) := by
    intro n
    by_cases hn : N ≤ n
    · exact (hwi n hn).congr ((hFw n hn).mono fun z hz ↦ hz.symm)
    · rw [hF0 n hn]; exact integrableOn_zero
  have hFmv : ∀ n (δ : ℝ) (x : ℂ × ℂ), 0 < δ → ‖x‖ + δ < 1 →
      F n x = ∫ t, F n t * bump δ (t - x) := by
    intro n δ x hδ hx
    by_cases hn : N ≤ n
    · have e : F n = fun z ↦ (G n z).re := by funext z; simp only [hF, hn, ite_true]
      rw [e]
      exact re_eq_integral_bump (hGd n hn) hδ hx
    · simp [hF0 n hn]
  have hFK : ∀ n, ∫ t in ball 0 1, |F n t| ≤ M.toReal := by
    intro n
    have h : ∫⁻ t in ball 0 1, ‖F n t‖ₑ ≤ M := by
      by_cases hn : N ≤ n
      · refine le_of_eq_of_le (lintegral_congr_ae ?_) (hwK n hn)
        filter_upwards [hFw n hn] with z hz
        rw [hz]
      · simp [hF0 n hn]
    have h' := ENNReal.toReal_mono hM.ne h
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hFi n),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h'
    simpa only [Real.norm_eq_abs] using h'
  obtain ⟨g, hg⟩ := exists_tendstoUniformlyOn_ultrafilter 𝒰 hFmv hFi hFK
  exact ⟨F, g, hFw, hg⟩

/-- On the bidisc of radius `R`, the differences of the potentials are, after a dilation, real
parts of holomorphic functions, which converge locally uniformly. -/
private theorem exists_diff_limit (𝒰 : Ultrafilter ℕ) (v : ℕ → ℂ × ℂ → ℝ)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (N : ℕ) (K : ℝ≥0)
    (hint : ∀ n, N ≤ n → IntegrableOn (v n) (ball 0 R))
    (hK : ∀ n, N ≤ n → ∫⁻ z in ball 0 R, ‖v n z‖ₑ ≤ K)
    (heq : ∀ n n', N ≤ n → N ≤ n' → ∀ (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)),
      tsupport φ ⊆ ball 0 R → ∫ z, (v n z : ℂ) * ZB.dz j (ZB.dzbar k φ) z
        = ∫ z, (v n' z : ℂ) * ZB.dz j (ZB.dzbar k φ) z) :
    ∃ (F : ℕ → ℂ × ℂ → ℝ) (g : ℂ × ℂ → ℝ),
      (∀ n, N ≤ n → ∀ᵐ z ∂volume.restrict (ball 0 R), v n z - v N z = F n (R⁻¹ • z)) ∧
        ∀ ρ < (1 : ℝ), TendstoUniformlyOn F g (𝒰 : Filter ℕ) (closedBall 0 ρ) := by
  have hR' : 0 < R⁻¹ := inv_pos.2 hR
  set w : ℕ → ℂ × ℂ → ℝ := fun n z ↦ v n (scale R R z) - v N (scale R R z) with hw
  have hwb := fun n (hn : N ≤ n) ↦
    integrableOn_dilated_sub hR (hint n hn) (hint N le_rfl) (hK n hn) (hK N le_rfl)
  obtain ⟨F, g, hFw, hg⟩ := exists_limit_of_isPluriharmonic 𝒰 w N
    (M := ENNReal.ofReal (R ^ 4)⁻¹ * (2 * K))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top))
    (fun n hn ↦ (hwb n hn).1) (fun n hn ↦ (hwb n hn).2)
    (fun n hn ↦ isPluriharmonic_dilated_sub hR hR1 (hint n hn) (hint N le_rfl)
      (heq n N hn le_rfl) (hwb n hn).1)
  refine ⟨F, g, fun n hn ↦ ?_, hg⟩
  have hmaps : MapsTo (scale R⁻¹ R⁻¹) (ball 0 R) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_scale_self hR'.le, inv_mul_lt_iff₀ hR, mul_one]
    exact mem_ball_zero_iff.1 hz
  filter_upwards [(quasiMeasurePreserving_scale hR' hR' hmaps).ae
    (p := fun z ↦ F n z = w n z) (hFw n hn)] with x hx
  simp only [hw, scale_inv_scale hR.ne' hR.ne'] at hx
  exact hx.symm

/-- Potentials of the same current on the ball of radius `R`, bounded in `L¹`, converge along an
ultrafilter uniformly on the ball of radius `R²`. -/
private theorem eventually_abs_sub_limUnder_le (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (v : ℕ → ℂ × ℂ → ℝ) (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (N : ℕ) (K : ℝ≥0)
    (hint : ∀ n, N ≤ n → IntegrableOn (v n) (ball 0 R))
    (hK : ∀ n, N ≤ n → ∫⁻ z in ball 0 R, ‖v n z‖ₑ ≤ K)
    (heq : ∀ n n', N ≤ n → N ≤ n' → ∀ (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)),
      tsupport φ ⊆ ball 0 R → ∫ z, (v n z : ℂ) * ZB.dz j (ZB.dzbar k φ) z
        = ∫ z, (v n' z : ℂ) * ZB.dz j (ZB.dzbar k φ) z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in (𝒰 : Filter ℕ), ∀ᵐ z ∂volume.restrict (ball 0 (R * R)),
      |v n z - limUnder (𝒰 : Filter ℕ) (fun n ↦ v n z)| ≤ ε := by
  intro ε hε
  obtain ⟨F, g, hF, hg⟩ := exists_diff_limit 𝒰 v R hR hR1 N K hint hK heq
  have hNm : ∀ᶠ n in (𝒰 : Filter ℕ), N ≤ n := h𝒰 (eventually_ge_atTop N)
  have hsub : ball (0 : ℂ × ℂ) (R * R) ⊆ ball 0 R :=
    ball_subset_ball (mul_le_of_le_one_left hR.le hR1.le)
  have hscale : ∀ z ∈ ball (0 : ℂ × ℂ) (R * R), R⁻¹ • z ∈ closedBall (0 : ℂ × ℂ) R := by
    intro z hz
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR]
    exact (mem_ball_zero_iff.1 hz).le
  have hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) (R * R)), ∀ n, N ≤ n →
      v n z - v N z = F n (R⁻¹ • z) := by
    refine ae_all_iff.2 fun n ↦ ?_
    by_cases hn : N ≤ n
    · filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hF n hn)] with z hz _
      exact hz
    · exact ae_of_all _ fun _ h ↦ absurd h hn
  have hcl : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ ball (0 : ℂ × ℂ) (R * R),
      dist (g (R⁻¹ • z)) (F n (R⁻¹ • z)) < ε :=
    (Metric.tendstoUniformlyOn_iff.1 (hg _ hR1) ε hε).mono fun n hn z hz ↦ hn _ (hscale z hz)
  have hlim : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) (R * R)),
      limUnder (𝒰 : Filter ℕ) (fun n ↦ v n z) = v N z + g (R⁻¹ • z) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz hzm
    have ht : Tendsto (fun n ↦ F n (R⁻¹ • z)) (𝒰 : Filter ℕ) (𝓝 (g (R⁻¹ • z))) :=
      (hg _ hR1).tendsto_at (hscale z hzm)
    refine Tendsto.limUnder_eq ((ht.const_add (v N z)).congr' ?_)
    filter_upwards [hNm] with n hn
    rw [← hz n hn]; ring
  filter_upwards [hNm, hcl] with n hn hnc
  filter_upwards [hae, hlim, ae_restrict_mem measurableSet_ball] with z hz hzu hzm
  have e : v n z - limUnder (𝒰 : Filter ℕ) (fun n ↦ v n z) = F n (R⁻¹ • z) - g (R⁻¹ • z) := by
    rw [hzu, ← hz n hn]; ring
  rw [e, ← Real.dist_eq, dist_comm]
  exact (hnc z hzm).le

/-- **Theorem 2.1'**. -/
theorem theorem2_1_prime : ∃ C : ℝ≥0, ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ)
    (r₁ r₂ : ℕ → ℝ) (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → (∀ n, r₁ n < 1) → (∀ n, r₂ n < 1) →
      Tendsto r₁ atTop (𝓝 1) → Tendsto r₂ atTop (𝓝 1) →
        (∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (r₁ n) (r₂ n) ⊆ U ∧ VanishesOn Θ U) →
        (∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (r₁ n) (r₂ n) ⊆ U ∧
          ∀ᵐ z ∂volume.restrict U, κ₁ z.2 (ball 0 (r₁ n)) + κ₂ z.1 (ball 0 (r₂ n)) ≤ M) →
        blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
          (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
            ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A) := by
  obtain ⟨C, hC⟩ := lemma2_6
  refine ⟨4 * C, fun Θ κ₁ κ₂ r₁ r₂ M A hκ h1 h2 ht1 ht2 hvan hmass hA ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ht1.eventually_const_le
    (show (1 / 2 : ℝ) < 1 by norm_num)).and (ht2.eventually_const_le
    (show (1 / 2 : ℝ) < 1 by norm_num)))
  -- the potentials of the dilated currents
  have hsol := fun n ↦ exists_solution_scale hC hκ (hn₀ (n + n₀) (Nat.le_add_left _ _)).1
    (h1 _) (hn₀ (n + n₀) (Nat.le_add_left _ _)).2 (h2 _) (hvan (n + n₀)) (hmass (n + n₀)) hA
  choose v hv using hsol
  set a : ℕ → ℝ := fun n ↦ r₁ (n + n₀)
  set b : ℕ → ℝ := fun n ↦ r₂ (n + n₀)
  obtain ⟨R, hRs, hR01, hRlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hR0 : ∀ m, 0 < R m := fun m ↦ (hR01 m).1
  have hR1 : ∀ m, R m < 1 := fun m ↦ (hR01 m).2
  have hRm : Monotone R := hRs.monotone
  have hN : ∀ m, ∃ N, ∀ n, N ≤ n → R m ≤ a n ∧ R m ≤ b n := fun m ↦
    eventually_atTop.1 (((ht1.comp (tendsto_add_atTop_nat n₀)).eventually_const_le (hR1 m)).and
      ((ht2.comp (tendsto_add_atTop_nat n₀)).eventually_const_le (hR1 m)))
  choose N hN using hN
  have hsolR : ∀ m n, N m ≤ n → _ := fun m n hn ↦
    hv n (R m) (hN m n hn).1 (hN m n hn).2
  set K : ℝ≥0 := C * (M + 4 * A) with hKdef
  have hKc : (K : ℝ≥0∞) = C * (M + 4 * A) := by simp [hKdef]
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  set u : ℂ × ℂ → ℝ := fun z ↦ limUnder (𝒰 : Filter ℕ) fun n ↦ v n z
  set S : ℕ → ℝ := fun m ↦ R m * R m
  have hSR : ∀ m, S m ≤ R m := fun m ↦ mul_le_of_le_one_left (hR0 m).le (hR1 m).le
  have hSsub : ∀ m, ball (0 : ℂ × ℂ) (S m) ⊆ ball 0 (R m) := fun m ↦ ball_subset_ball (hSR m)
  -- the differences are pluriharmonic, hence converge uniformly
  have hunif : ∀ m, ∀ ε > (0 : ℝ), ∀ᶠ n in (𝒰 : Filter ℕ),
      ∀ᵐ z ∂volume.restrict (ball 0 (S m)), |v n z - u z| ≤ ε := fun m ↦
    eventually_abs_sub_limUnder_le 𝒰 h𝒰 v (R m) (hR0 m) (hR1 m) (N m) K
      (fun n hn ↦ (hsolR m n hn).1) (fun n hn ↦ hKc ▸ (hsolR m n hn).2.1)
      fun n n' hn hn' j k φ hφ ↦
        ((hsolR m n hn).2.2.2 j k φ hφ).trans ((hsolR m n' hn').2.2.2 j k φ hφ).symm
  have hmain := solution_of_uniform_limit (Θ := Θ) (K := K) 𝒰 v u S N h𝒰
    (fun m n h ↦ mul_le_mul (hRm h) (hRm h) (hR0 m).le (hR0 n).le)
    (fun m ↦ (hSR m).trans_lt (hR1 m)) (by simpa using hRlim.mul hRlim)
    (fun m n hn ↦ (hsolR m n hn).1.mono_set (hSsub m))
    (fun m n hn ↦ (lintegral_mono_set (hSsub m)).trans (hKc ▸ (hsolR m n hn).2.1))
    (fun m n hn ↦ ae_mono (Measure.restrict_mono (hSsub m) le_rfl) (hsolR m n hn).2.2.1)
    (fun m n hn j k φ hφ ↦ (hsolR m n hn).2.2.2 j k φ (hφ.trans (hSsub m))) hunif
  refine ⟨u, hmain.1, hmain.2.1, hmain.2.2.trans ?_⟩
  have h : K ≤ 4 * C * (M + A) := by
    rw [hKdef, mul_comm 4 C, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) le_rfl
  exact_mod_cast h

end Tesi.Bounded
