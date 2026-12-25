module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace

/-!
# Smooth Strictly Plurisubharmonic Exhaustions from Plurisubharmonic Convexity

Proves that every plurisubharmonically convex open subset `Ω ⊆ ι → ℂ` admits a `C^∞` strictly
plurisubharmonic exhaustion (`Complex.hasSmoothStrictlyPshExhaustion_of_isPshConvex`).

## Main declarations

* `Complex.hasSmoothStrictlyPshExhaustion_of_isPshConvex`: every plurisubharmonically convex open
  set `Ω ⊆ ι → ℂ` admits a smooth strictly plurisubharmonic exhaustion function.
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti TopologicalSpace
open ContinuousLinearMap (lsmul)
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

section SmoothConvexRamp

private noncomputable def smoothConvexRamp (t : ℝ) : ℝ :=
  t ^ 2 * expNegInvGlue t

private lemma contDiff_smoothConvexRamp : ContDiff ℝ ∞ smoothConvexRamp :=
  (contDiff_id.pow 2).mul (expNegInvGlue.contDiff (n := (⊤ : ℕ∞)))

private lemma smoothConvexRamp_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    smoothConvexRamp t = 0 := by
  simp [smoothConvexRamp, expNegInvGlue.zero_of_nonpos ht]

private lemma smoothConvexRamp_nonneg (t : ℝ) : 0 ≤ smoothConvexRamp t :=
  mul_nonneg (sq_nonneg t) (expNegInvGlue.nonneg t)

private lemma smoothConvexRamp_pos {t : ℝ} (ht : 0 < t) : 0 < smoothConvexRamp t :=
  mul_pos (sq_pos_of_pos ht) (expNegInvGlue.pos_of_pos ht)

private lemma deriv_smoothConvexRamp_of_pos {t : ℝ} (ht : 0 < t) :
    deriv smoothConvexRamp t = (2 * t + 1) * Real.exp (-t⁻¹) := by
  have hev : smoothConvexRamp =ᶠ[𝓝 t] fun x : ℝ ↦ x ^ 2 * Real.exp (-x⁻¹) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
      simp [smoothConvexRamp, expNegInvGlue, not_le.mpr hx]
  rw [hev.deriv_eq]
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have hd_inv : HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((t ^ 2)⁻¹) t := by
      have h := (hasDerivAt_inv ht.ne').neg
      simpa only [Pi.neg_def, neg_neg] using h
    exact hd_inv.exp
  have hd_mul : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.exp (-x⁻¹))
      (2 * t ^ (2 - 1) * Real.exp (-t⁻¹) + t ^ 2 * (Real.exp (-t⁻¹) * (t ^ 2)⁻¹)) t := by
    simpa only [Pi.mul_def, Nat.cast_ofNat] using (hasDerivAt_pow 2 t).mul hd_exp
  rw [hd_mul.deriv]
  have hne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  field_simp [hne]
  ring

private lemma deriv_smoothConvexRamp_of_neg {t : ℝ} (ht : t < 0) :
    deriv smoothConvexRamp t = 0 := by
  have hev : smoothConvexRamp =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦
      smoothConvexRamp_eq_zero_of_nonpos hx.le
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_smoothConvexRamp_nonneg (t : ℝ) : 0 ≤ deriv smoothConvexRamp t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [deriv_smoothConvexRamp_of_neg ht]
  · have hcont : Continuous (deriv smoothConvexRamp) :=
      contDiff_smoothConvexRamp.continuous_deriv (by simp)
    have htend : Tendsto (deriv smoothConvexRamp) (𝓝[<] (0 : ℝ)) (𝓝 (deriv smoothConvexRamp 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (deriv smoothConvexRamp) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦
        (deriv_smoothConvexRamp_of_neg hx).symm)
    rw [tendsto_nhds_unique htend htend0]
  · rw [deriv_smoothConvexRamp_of_pos ht]
    exact mul_nonneg (by linarith) (Real.exp_nonneg _)

private lemma deriv_smoothConvexRamp_pos {t : ℝ} (ht : 0 < t) :
    0 < deriv smoothConvexRamp t := by
  rw [deriv_smoothConvexRamp_of_pos ht]
  exact mul_pos (by linarith) (Real.exp_pos _)

private lemma iteratedDeriv_two_smoothConvexRamp_of_pos {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 smoothConvexRamp t = (2 + (2 * t + 1) * (t ^ 2)⁻¹) * Real.exp (-t⁻¹) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv smoothConvexRamp =ᶠ[𝓝 t] fun x : ℝ ↦ (2 * x + 1) * Real.exp (-x⁻¹) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦
      deriv_smoothConvexRamp_of_pos hx
  rw [hev.deriv_eq]
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const (1 : ℝ)
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have hd_inv : HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((t ^ 2)⁻¹) t := by
      have h := (hasDerivAt_inv ht.ne').neg
      simpa only [Pi.neg_def, neg_neg] using h
    exact hd_inv.exp
  have hd_mul : HasDerivAt (fun x : ℝ ↦ (2 * x + 1) * Real.exp (-x⁻¹))
      (2 * Real.exp (-t⁻¹) + (2 * t + 1) * (Real.exp (-t⁻¹) * (t ^ 2)⁻¹)) t := by
    simpa only [Pi.mul_def] using hd_lin.mul hd_exp
  rw [hd_mul.deriv]
  ring

private lemma iteratedDeriv_two_smoothConvexRamp_of_neg {t : ℝ} (ht : t < 0) :
    iteratedDeriv 2 smoothConvexRamp t = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv smoothConvexRamp =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦
      deriv_smoothConvexRamp_of_neg hx
  rw [hev.deriv_eq, deriv_const]

private lemma iteratedDeriv_two_smoothConvexRamp_nonneg (t : ℝ) :
    0 ≤ iteratedDeriv 2 smoothConvexRamp t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [iteratedDeriv_two_smoothConvexRamp_of_neg ht]
  · have hcont : Continuous (iteratedDeriv 2 smoothConvexRamp) :=
      contDiff_smoothConvexRamp.continuous_iteratedDeriv 2 (by simp)
    have htend : Tendsto (iteratedDeriv 2 smoothConvexRamp) (𝓝[<] (0 : ℝ))
        (𝓝 (iteratedDeriv 2 smoothConvexRamp 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (iteratedDeriv 2 smoothConvexRamp) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦
        (iteratedDeriv_two_smoothConvexRamp_of_neg hx).symm)
    rw [tendsto_nhds_unique htend htend0]
  · rw [iteratedDeriv_two_smoothConvexRamp_of_pos ht]
    exact mul_nonneg (by positivity) (Real.exp_nonneg _)

private lemma monotone_smoothConvexRamp : Monotone smoothConvexRamp :=
  monotone_of_deriv_nonneg (contDiff_smoothConvexRamp.differentiable (by simp))
    deriv_smoothConvexRamp_nonneg

private lemma monotone_deriv_smoothConvexRamp : Monotone (deriv smoothConvexRamp) := by
  have hd : Differentiable ℝ (deriv smoothConvexRamp) := by
    simpa only [iteratedDeriv_one] using
      contDiff_smoothConvexRamp.differentiable_iteratedDeriv 1 (by simp)
  refine monotone_of_deriv_nonneg hd fun t ↦ ?_
  have h := iteratedDeriv_two_smoothConvexRamp_nonneg t
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

end SmoothConvexRamp

section ContinuousPshExhaustion

private lemma coe_max_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_max

private lemma exists_compact_interior_superset {ι : Type*} [Finite ι] {Ω K : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L : Set (ι → ℂ), IsCompact L ∧ L ⊆ Ω ∧ K ⊆ interior L := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  exact ⟨L, hL, hLΩ, hKL⟩

variable {ι : Type*} [Fintype ι]

private lemma exists_pshHull_compact_exhaustion {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ univ) (hpsh : IsPshConvex Ω) :
    ∃ K : ℕ → Set (ι → ℂ),
      (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ Ω) ∧
      (∀ m, pshHull Ω (K m) = K m) ∧
      (∀ m, K m ⊆ interior (K (m + 1))) ∧
      ⋃ m, K m = Ω := by
  classical
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hΩ_proper
  let C : ℕ → Set (ι → ℂ) := fun m ↦
    {z : ι → ℂ | ‖z‖ ≤ (m : ℝ) ∧ (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist z Ωᶜ}
  have hC_sub (m : ℕ) : C m ⊆ Ω := fun z hz ↦ by
    have hpos : 0 < Metric.infDist z Ωᶜ := lt_of_lt_of_le (by positivity) hz.2
    have hnot : z ∉ closure Ωᶜ := (Metric.infDist_pos_iff_notMem_closure hcompl_ne).mpr hpos
    simpa [hΩ.isClosed_compl.closure_eq] using hnot
  have hC_cpt (m : ℕ) : IsCompact (C m) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
    · exact (isBounded_closedBall (x := (0 : ι → ℂ)) (r := (m : ℝ))).subset fun z hz ↦
        mem_closedBall_zero_iff.mpr hz.1
  have hC_union : ⋃ m, C m = Ω := by
    refine Subset.antisymm (iUnion_subset hC_sub) fun z hz ↦ ?_
    have hpos : 0 < Metric.infDist z Ωᶜ :=
      (Metric.infDist_pos_iff_notMem_closure hcompl_ne).mp (by
        simpa [hΩ.isClosed_compl.closure_eq] using hz)
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖z‖
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (Metric.infDist z Ωᶜ)⁻¹
    let m := max m₁ m₂
    refine mem_iUnion.mpr ⟨m, hm₁.trans (Nat.cast_le.mpr (le_max_left _ _)), ?_⟩
    have hm₂' : (Metric.infDist z Ωᶜ)⁻¹ < (m : ℝ) + 1 := by
      have : (m₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    rw [one_div, inv_le_comm₀ (by positivity) hpos]
    exact hm₂'.le
  let step : Set (ι → ℂ) → Set (ι → ℂ) := fun S ↦
    if h : IsCompact S ∧ S ⊆ Ω then
      pshHull Ω (Classical.choose (exists_compact_interior_superset hΩ h.1 h.2))
    else ∅
  let K : ℕ → Set (ι → ℂ) := Nat.rec (pshHull Ω (C 0)) fun m prev ↦ step (prev ∪ C (m + 1))
  have hK_props : ∀ m, IsCompact (K m) ∧ K m ⊆ Ω ∧ pshHull Ω (K m) = K m ∧ C m ⊆ K m := by
    intro m
    induction m with
    | zero =>
      exact ⟨hpsh (hC_sub 0) (hC_cpt 0), pshHull_subset Ω (C 0), pshHull_idem Ω (C 0),
        subset_pshHull (hC_sub 0)⟩
    | succ m ih =>
      have hcond : IsCompact (K m ∪ C (m + 1)) ∧ K m ∪ C (m + 1) ⊆ Ω :=
        ⟨ih.1.union (hC_cpt (m + 1)), union_subset ih.2.1 (hC_sub (m + 1))⟩
      have hK_eq : K (m + 1) =
          pshHull Ω (Classical.choose (exists_compact_interior_superset hΩ hcond.1 hcond.2)) := by
        change step (K m ∪ C (m + 1)) = _
        simp [step, hcond]
      obtain ⟨hL_cpt, hL_sub, hL_int⟩ :=
        Classical.choose_spec (exists_compact_interior_superset hΩ hcond.1 hcond.2)
      rw [hK_eq]
      exact ⟨hpsh hL_sub hL_cpt, pshHull_subset Ω _, pshHull_idem Ω _,
        (subset_union_right.trans (hL_int.trans interior_subset)).trans (subset_pshHull hL_sub)⟩
  have hK_int : ∀ m, K m ⊆ interior (K (m + 1)) := fun m ↦ by
    have hcond : IsCompact (K m ∪ C (m + 1)) ∧ K m ∪ C (m + 1) ⊆ Ω :=
      ⟨(hK_props m).1.union (hC_cpt (m + 1)), union_subset (hK_props m).2.1 (hC_sub (m + 1))⟩
    have hK_eq : K (m + 1) =
        pshHull Ω (Classical.choose (exists_compact_interior_superset hΩ hcond.1 hcond.2)) := by
      change step (K m ∪ C (m + 1)) = _
      simp [step, hcond]
    obtain ⟨_, hL_sub, hL_int⟩ :=
      Classical.choose_spec (exists_compact_interior_superset hΩ hcond.1 hcond.2)
    rw [hK_eq]
    exact (subset_union_left.trans hL_int).trans (interior_mono (subset_pshHull hL_sub))
  have _ := hΩ_ne
  refine ⟨K, fun m ↦ (hK_props m).1, fun m ↦ (hK_props m).2.1, fun m ↦ (hK_props m).2.2.1,
    hK_int, Subset.antisymm (iUnion_subset fun m ↦ (hK_props m).2.1) ?_⟩
  rw [← hC_union]
  exact iUnion_mono fun m ↦ (hK_props m).2.2.2

private lemma exists_psh_separating_compact {Ω K S : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) (hK_hull : pshHull Ω K = K) (hS_cpt : IsCompact S) (hS_sub : S ⊆ Ω)
    (hdisj : Disjoint S K) :
    ∃ v : (ι → ℂ) → ℝ,
      ContinuousOn v Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω ∧
      (∀ z ∈ K, v z ≤ 0) ∧
      (∀ z ∈ S, 1 ≤ v z) := by
  have hpt : ∀ w ∈ S, ∃ u : (ι → ℂ) → ℝ,
      ContinuousOn u Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
      (∀ z ∈ K, u z ≤ 0) ∧ 1 < u w := fun w hw ↦ by
    have hw_not : w ∉ pshHull Ω K := by
      rw [hK_hull]
      exact Set.disjoint_left.mp hdisj hw
    have hwΩ : w ∈ Ω := hS_sub hw
    rw [mem_pshHull_iff] at hw_not
    push Not at hw_not
    obtain ⟨u, huc, hup, c, hcK, hcuw⟩ := hw_not hwΩ
    have hpos : 0 < u w - c := sub_pos.mpr hcuw
    let a : ℝ := 2 / (u w - c)
    have ha : 0 < a := by positivity
    let v : (ι → ℂ) → ℝ := fun z ↦ a * (u z - c)
    refine ⟨v, continuousOn_const.mul (huc.sub continuousOn_const), ?_, fun z hz ↦ ?_, ?_⟩
    · have hsub : IsPlurisubharmonicOn (fun z ↦ ((u z - c : ℝ) : EReal)) Ω := by
        convert hup.add (isPlurisubharmonicOn_coe_const (-c) Ω) using 1
        ext z
        simp [sub_eq_add_neg, EReal.coe_add]
      simpa only [v, EReal.coe_mul] using hsub.const_mul ha.le
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (hcK z hz))
    · dsimp only [v, a]
      rw [div_mul_cancel₀ 2 hpos.ne']
      norm_num
  choose u hu_cont hu_psh hu_K hu_w using hpt
  let U : (ι → ℂ) → Set (ι → ℂ) := fun w ↦ ⋃ (hw : w ∈ S), {z ∈ Ω | 1 < u w hw z}
  have hopen (w : ι → ℂ) (_ : w ∈ S) : IsOpen (U w) :=
    isOpen_iUnion fun hw ↦ (hu_cont w hw).isOpen_inter_preimage hΩ isOpen_Ioi
  obtain ⟨b', hb'_sub, hb'_fin, hs⟩ := hS_cpt.elim_finite_subcover_image hopen fun w hw ↦
    mem_iUnion₂.mpr ⟨w, hw, mem_iUnion.mpr ⟨hw, hS_sub hw, hu_w w hw⟩⟩
  classical
  have hfin : ∀ t : Finset (ι → ℂ), (∀ w ∈ t, w ∈ S) →
      ∃ v : (ι → ℂ) → ℝ,
        ContinuousOn v Ω ∧
        IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω ∧
        (∀ z ∈ K, v z ≤ 0) ∧
        ∀ w ∈ t, ∀ (hw : w ∈ S), ∀ z ∈ Ω, u w hw z ≤ v z := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ ↦ 0, continuousOn_const, isPlurisubharmonicOn_coe_const 0 Ω,
        fun _ _ ↦ le_rfl, by simp⟩
    | insert w t hwt ih =>
      intro hsub
      have hwS : w ∈ S := hsub w (Finset.mem_insert_self w t)
      obtain ⟨v₀, hv₀_c, hv₀_p, hv₀_K, hv₀_le⟩ := ih fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)
      refine ⟨fun z ↦ max (u w hwS z) (v₀ z), ContinuousOn.sup (hu_cont w hwS) hv₀_c, ?_,
        fun z hz ↦ max_le (hu_K w hwS z hz) (hv₀_K z hz), fun x hx hxS z hz ↦ ?_⟩
      · simpa only [coe_max_ereal] using (hu_psh w hwS).max hv₀_p
      · rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_max_left _ _
        · exact (hv₀_le x hxt hxS z hz).trans (le_max_right _ _)
  let s' : Finset (ι → ℂ) := hb'_fin.toFinset
  obtain ⟨v, hv_cont, hv_psh, hv_K, hv_le⟩ :=
    hfin s' (fun _ hx ↦ hb'_sub (hb'_fin.mem_toFinset.mp hx))
  refine ⟨v, hv_cont, hv_psh, hv_K, fun z hzS ↦ ?_⟩
  obtain ⟨w, hws, hzu⟩ := mem_iUnion₂.mp (hs hzS)
  obtain ⟨hwS, hzΩ, h1lt⟩ := mem_iUnion.mp hzu
  exact h1lt.le.trans (hv_le w (hb'_fin.mem_toFinset.mpr hws) hwS z hzΩ)

private lemma exists_nonneg_continuous_psh_exhaustion {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ univ) (hpsh : IsPshConvex Ω) :
    ∃ ψ₀ : (ι → ℂ) → ℝ,
      ContinuousOn ψ₀ Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (ψ₀ z : EReal)) Ω ∧
      (∀ z ∈ Ω, 0 ≤ ψ₀ z) ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ₀ z ≤ c} := by
  obtain ⟨K, hK_cpt, hK_sub, hK_hull, hK_int, hK_union⟩ :=
    exists_pshHull_compact_exhaustion hΩ hΩ_ne hΩ_proper hpsh
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hK_int m).trans interior_subset
  have hsep (m : ℕ) : ∃ v : (ι → ℂ) → ℝ,
      ContinuousOn v Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω ∧
      (∀ z ∈ K m, v z ≤ 0) ∧
      ∀ z ∈ K (m + 2) \ interior (K (m + 1)), 1 ≤ v z := by
    have hS_cpt : IsCompact (K (m + 2) \ interior (K (m + 1))) :=
      (hK_cpt (m + 2)).diff isOpen_interior
    have hS_sub : K (m + 2) \ interior (K (m + 1)) ⊆ Ω := sdiff_subset.trans (hK_sub (m + 2))
    have hdisj : Disjoint (K (m + 2) \ interior (K (m + 1))) (K m) :=
      Set.disjoint_left.mpr fun z hz hzKm ↦ hz.2 (hK_int m hzKm)
    exact exists_psh_separating_compact hΩ (hK_hull m) hS_cpt hS_sub hdisj
  choose v hv_cont hv_psh hv_K hv_S using hsep
  let w : ℕ → (ι → ℂ) → ℝ := fun m z ↦ ((m : ℝ) + 1) * max 0 (v m z)
  have hw_nonneg (m : ℕ) (z : ι → ℂ) : 0 ≤ w m z := mul_nonneg (by positivity) (le_max_left _ _)
  have hw_cont (m : ℕ) : ContinuousOn (w m) Ω :=
    continuousOn_const.mul (ContinuousOn.sup continuousOn_const (hv_cont m))
  have hw_psh (m : ℕ) : IsPlurisubharmonicOn (fun z ↦ (w m z : EReal)) Ω := by
    have hmax : IsPlurisubharmonicOn (fun z ↦ ((max 0 (v m z) : ℝ) : EReal)) Ω := by
      simpa only [coe_max_ereal] using (isPlurisubharmonicOn_coe_const 0 Ω).max (hv_psh m)
    simpa only [w, EReal.coe_mul] using hmax.const_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
  have hw_zero (m : ℕ) {z : ι → ℂ} (hz : z ∈ K m) : w m z = 0 := by
    simp [w, max_eq_left (hv_K m z hz)]
  let ψ₀ : (ι → ℂ) → ℝ := fun z ↦ ∑' m : ℕ, w m z
  have hψ₀_fin (N : ℕ) {z : ι → ℂ} (hz : z ∈ K N) : ψ₀ z = ∑ m ∈ Finset.range N, w m z := by
    refine tsum_eq_sum fun m hm ↦ ?_
    have hNm : N ≤ m := not_lt.mp (Finset.mem_range.not.mp hm)
    exact hw_zero m (hK_mono hNm hz)
  have hψ₀_cont : ContinuousOn ψ₀ Ω := fun z hz ↦ by
    have hz_u : z ∈ ⋃ m, K m := hK_union.symm ▸ hz
    obtain ⟨N, hzN⟩ := mem_iUnion.mp hz_u
    have hz_int : z ∈ interior (K (N + 1)) := hK_int N hzN
    have hfin_cont : ContinuousAt (fun x ↦ ∑ m ∈ Finset.range (N + 1), w m x) z :=
      (continuousOn_finsetSum (Finset.range (N + 1)) fun m _ ↦ hw_cont m).continuousAt
        (hΩ.mem_nhds hz)
    have hcont_at : ContinuousAt ψ₀ z := by
      refine hfin_cont.congr ?_
      filter_upwards [isOpen_interior.mem_nhds hz_int] with x hx
      exact (hψ₀_fin (N + 1) (interior_subset hx)).symm
    exact hcont_at.continuousWithinAt
  have hfin_psh : ∀ N : ℕ, IsPlurisubharmonicOn
      (fun z ↦ ((∑ m ∈ Finset.range N, w m z : ℝ) : EReal)) Ω := fun N ↦ by
    induction N with
    | zero => simpa using isPlurisubharmonicOn_coe_const 0 Ω
    | succ N ih =>
      simp_rw [Finset.sum_range_succ, EReal.coe_add]
      exact ih.add (hw_psh N)
  have hψ₀_psh : IsPlurisubharmonicOn (fun z ↦ (ψ₀ z : EReal)) Ω := by
    refine (isPlurisubharmonicOn_coe_iff hψ₀_cont).mpr fun z hz v₀ hD ↦ ?_
    let D : Set (ι → ℂ) := (fun ζ : ℂ ↦ z + ζ • v₀) '' closedBall (0 : ℂ) 1
    have hD_cpt : IsCompact D := (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)
    have hD_cov : D ⊆ ⋃ m : ℕ, interior (K (m + 1)) := fun x hx ↦ by
      obtain ⟨m, hxm⟩ := mem_iUnion.mp (hK_union.symm ▸ hD hx)
      exact mem_iUnion.mpr ⟨m, hK_int m hxm⟩
    obtain ⟨s, hs⟩ := hD_cpt.elim_finite_subcover (fun m ↦ interior (K (m + 1)))
      (fun _ ↦ isOpen_interior) hD_cov
    let N : ℕ := (s.sup id) + 1
    have hD_KN : D ⊆ K N := fun x hx ↦ by
      obtain ⟨m, hms, hxm⟩ := mem_iUnion₂.mp (hs hx)
      exact hK_mono (Nat.succ_le_succ (Finset.le_sup (f := id) hms)) (interior_subset hxm)
    have hD_eq : ∀ ζ ∈ closedBall (0 : ℂ) 1,
        ψ₀ (z + ζ • v₀) = ∑ m ∈ Finset.range N, w m (z + ζ • v₀) := fun ζ hζ ↦
      hψ₀_fin N (hD_KN ⟨ζ, hζ, rfl⟩)
    have hz_eq : ψ₀ z = ∑ m ∈ Finset.range N, w m z := by
      simpa using hD_eq 0 (mem_closedBall_self zero_le_one)
    rw [hz_eq]
    have havg_eq : Real.circleAverage (fun ζ ↦ ψ₀ (z + ζ • v₀)) 0 1 =
        Real.circleAverage (fun ζ ↦ ∑ m ∈ Finset.range N, w m (z + ζ • v₀)) 0 1 :=
      Real.circleAverage_congr_sphere fun ζ hζ ↦
        hD_eq ζ (sphere_subset_closedBall (by simpa using hζ))
    rw [havg_eq]
    exact (hfin_psh N).le_circleAverage
      (continuousOn_finsetSum (Finset.range N) fun m _ ↦ hw_cont m) hz hD
  have hψ₀_nonneg : ∀ z ∈ Ω, 0 ≤ ψ₀ z := fun z hz ↦ by
    obtain ⟨N, hzN⟩ := mem_iUnion.mp (hK_union.symm ▸ hz)
    rw [hψ₀_fin N hzN]
    exact Finset.sum_nonneg fun m _ ↦ hw_nonneg m z
  refine ⟨ψ₀, hψ₀_cont, hψ₀_psh, hψ₀_nonneg, fun c ↦ ?_⟩
  let N : ℕ := max 1 (Nat.ceil (max c 0) + 1)
  have hsub_KN : {z ∈ Ω | ψ₀ z ≤ c} ⊆ K N := fun z ⟨hzΩ, hψ_le⟩ ↦ by
    by_cases hz1 : z ∈ K 1
    · exact hK_mono (le_max_left 1 _) hz1
    · classical
      have hex : ∃ n : ℕ, z ∈ K n := mem_iUnion.mp (hK_union.symm ▸ hzΩ)
      let n₀ : ℕ := Nat.find hex
      have hn₀_mem : z ∈ K n₀ := Nat.find_spec hex
      have hn₀_ge2 : 2 ≤ n₀ := by
        by_contra hlt
        have hle1 : n₀ ≤ 1 := by omega
        exact hz1 (hK_mono hle1 hn₀_mem)
      let m : ℕ := n₀ - 2
      have hm_eq : m + 2 = n₀ := by omega
      have hz_not_m1 : z ∉ K (m + 1) := Nat.find_min hex (by omega)
      have hz_shell : z ∈ K (m + 2) \ interior (K (m + 1)) :=
        ⟨hm_eq ▸ hn₀_mem, fun hint ↦ hz_not_m1 (interior_subset hint)⟩
      have hwm_ge : (m : ℝ) + 1 ≤ w m z := by
        dsimp only [w]
        have h1 : (1 : ℝ) ≤ max 0 (v m z) := (hv_S m z hz_shell).trans (le_max_right _ _)
        nlinarith
      have hψ_ge : w m z ≤ ψ₀ z := by
        rw [hψ₀_fin (m + 2) (hm_eq ▸ hn₀_mem)]
        exact Finset.single_le_sum (fun k _ ↦ hw_nonneg k z)
          (Finset.mem_range.mpr (by omega))
      have hm_le_c : (m : ℝ) + 1 ≤ c := hwm_ge.trans (hψ_ge.trans hψ_le)
      have hm_le_ceil : m + 1 ≤ Nat.ceil (max c 0) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ max c 0 := by push_cast; linarith [le_max_left c 0]
        exact Nat.cast_le.mp (h1.trans (Nat.le_ceil (max c 0)))
      have hn₀_le_N : n₀ ≤ N := by omega
      exact hK_mono hn₀_le_N hn₀_mem
  have hclosed : IsClosed {z ∈ Ω | ψ₀ z ≤ c} := by
    have hcl_sub : closure {z ∈ Ω | ψ₀ z ≤ c} ⊆ Ω :=
      ((hK_cpt N).isClosed.closure_subset_iff.mpr hsub_KN).trans (hK_sub N)
    refine closure_subset_iff_isClosed.mp fun z hz ↦ ?_
    have hzΩ : z ∈ Ω := hcl_sub hz
    have hne : (𝓝[{w ∈ Ω | ψ₀ w ≤ c}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact ⟨hzΩ, le_of_tendsto ((hψ₀_cont.continuousAt (hΩ.mem_nhds hzΩ)).tendsto.mono_left
      nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ {w ∈ Ω | ψ₀ w ≤ c}) ↦ hw.2)⟩
  exact (hK_cpt N).of_isClosed_subset hclosed hsub_KN

end ContinuousPshExhaustion

section MollifiedPsh

variable {ι : Type*} [Fintype ι]

private lemma exists_mollified_psh_approx {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {ψ₀ : (ι → ℂ) → ℝ} (hψ₀_cont : ContinuousOn ψ₀ Ω)
    (hψ₀_psh : IsPlurisubharmonicOn (fun z ↦ (ψ₀ z : EReal)) Ω)
    (hψ₀_exh : ∀ c : ℝ, IsCompact {z ∈ Ω | ψ₀ z ≤ c}) (m : ℕ) :
    ∃ u : (ι → ℂ) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ z ∈ Ω, ψ₀ z ≤ (m : ℝ) + 4 → |u z - ψ₀ z| ≤ 1 / 8) ∧
      ∀ z ∈ Ω, ψ₀ z < (m : ℝ) + 4 → ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm u z v v).re := by
  let A4 : Set (ι → ℂ) := {z ∈ Ω | ψ₀ z ≤ (m : ℝ) + 4}
  let A5 : Set (ι → ℂ) := {z ∈ Ω | ψ₀ z ≤ (m : ℝ) + 5}
  let B4 : Set (ι → ℂ) := {z ∈ Ω | ψ₀ z < (m : ℝ) + 4}
  let B5 : Set (ι → ℂ) := {z ∈ Ω | ψ₀ z < (m : ℝ) + 5}
  have hA4_cpt : IsCompact A4 := hψ₀_exh ((m : ℝ) + 4)
  have hA5_cpt : IsCompact A5 := hψ₀_exh ((m : ℝ) + 5)
  have hB4_open : IsOpen B4 := hψ₀_cont.isOpen_inter_preimage hΩ isOpen_Iio
  have hB5_open : IsOpen B5 := hψ₀_cont.isOpen_inter_preimage hΩ isOpen_Iio
  have hA4_B5 : A4 ⊆ B5 := fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := hA4_cpt.exists_thickening_subset_open hB5_open hA4_B5
  have hunif : UniformContinuousOn ψ₀ A5 :=
    hA5_cpt.uniformContinuousOn_of_continuous (hψ₀_cont.mono fun _ hz ↦ hz.1)
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (1 / 8) (by norm_num)
  let ε : ℝ := min (r / 2) (η / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos hη_pos)
  have hshift_B5 {z y : ι → ℂ} (hz : z ∈ A4) (hy : y ∈ closedBall (0 : ι → ℂ) ε) :
      z - y ∈ B5 := by
    refine hr_sub (Metric.mem_thickening_iff.mpr ⟨z, hz, ?_⟩)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hshift_A5 {z y : ι → ℂ} (hz : z ∈ A4) (hy : y ∈ closedBall (0 : ι → ℂ) ε) :
      z - y ∈ A5 :=
    have h := hshift_B5 hz hy
    ⟨h.1, h.2.le⟩
  let b : ContDiffBump (0 : ι → ℂ) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let κ : (ι → ℂ) → ℝ := b.normed (volume : Measure (ι → ℂ))
  let g : (ι → ℂ) → ℝ := A5.indicator ψ₀
  let u : (ι → ℂ) → ℝ := κ ⋆[lsmul ℝ ℝ, (volume : Measure (ι → ℂ))] g
  have hA5_meas : MeasurableSet A5 := hA5_cpt.measurableSet
  have hg_int : Integrable g (volume : Measure (ι → ℂ)) :=
    (integrable_indicator_iff hA5_meas).mpr
      ((hψ₀_cont.mono fun _ (hz : _ ∈ A5) ↦ hz.1).integrableOn_compact hA5_cpt)
  have hu_sm : ContDiff ℝ ∞ u :=
    b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (b.contDiff_normed (n := (⊤ : ℕ∞))) hg_int.locallyIntegrable
  have hκ_int : ∫ y, κ y ∂(volume : Measure (ι → ℂ)) = 1 := b.integral_normed
  have hκ_intable : Integrable κ (volume : Measure (ι → ℂ)) :=
    (b.contDiff_normed (n := (0 : ℕ∞))).continuous.integrable_of_hasCompactSupport
      b.hasCompactSupport_normed
  have hκ_nonneg (y : ι → ℂ) : 0 ≤ κ y := b.nonneg_normed y
  have hκ_zero {y : ι → ℂ} (hy : y ∉ closedBall (0 : ι → ℂ) ε) : κ y = 0 := by
    have hge : b.rOut ≤ dist y 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hy
      simpa [b, dist_zero_right] using hy.le
    dsimp only [κ]
    rw [ContDiffBump.normed_def, b.zero_of_le_dist hge, zero_div]
  have hu_eq (z : ι → ℂ) : u z = ∫ y, κ y * g (z - y) ∂(volume : Measure (ι → ℂ)) := by
    simp [u, convolution_def]
  have hu_approx : ∀ z ∈ Ω, ψ₀ z ≤ (m : ℝ) + 4 → |u z - ψ₀ z| ≤ 1 / 8 := fun z hzΩ hz4 ↦ by
    have hzA4 : z ∈ A4 := ⟨hzΩ, hz4⟩
    have hzA5 : z ∈ A5 := ⟨hzΩ, by linarith⟩
    have hdiff_eq : u z - ψ₀ z =
        ∫ y, κ y * (g (z - y) - ψ₀ z) ∂(volume : Measure (ι → ℂ)) := by
      have hint1 : Integrable (fun y ↦ κ y * g (z - y)) (volume : Measure (ι → ℂ)) := by
        have hcomp : Integrable (fun y ↦ g (z - y)) (volume : Measure (ι → ℂ)) :=
          hg_int.comp_sub_left z
        have hκ_cont0 : Continuous κ :=
          (b.contDiff_normed (μ := (volume : Measure (ι → ℂ))) (n := (0 : ℕ∞))).continuous
        have hκ_cpt : HasCompactSupport κ :=
          b.hasCompactSupport_normed (μ := (volume : Measure (ι → ℂ)))
        obtain ⟨Mκ, hMκ⟩ := hκ_cpt.isCompact.exists_bound_of_continuousOn
          hκ_cont0.continuousOn
        refine (hcomp.norm.const_mul (max Mκ 0)).mono'
          (hκ_cont0.aestronglyMeasurable.mul
            hcomp.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ tsupport κ
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hMκ y hy).trans (le_max_left _ _)) (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, norm_zero]
          positivity
      have hconst_int : ∫ y, κ y * ψ₀ z ∂(volume : Measure (ι → ℂ)) = ψ₀ z := by
        rw [integral_mul_const, hκ_int, one_mul]
      conv_lhs =>
        rw [hu_eq, ← hconst_int, ← integral_sub hint1 (hκ_intable.mul_const (ψ₀ z))]
      exact integral_congr_ae (.of_forall fun y ↦ by ring)
    have hpt_le (y : ι → ℂ) : ‖κ y * (g (z - y) - ψ₀ z)‖ ≤ κ y * (1 / 8) := by
      by_cases hy : y ∈ closedBall (0 : ι → ℂ) ε
      · have hzyA5 : z - y ∈ A5 := hshift_A5 hzA4 hy
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ_nonneg y),
          indicator_of_mem hzyA5]
        refine mul_le_mul_of_nonneg_left ?_ (hκ_nonneg y)
        have hdist : dist (z - y) z < η := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact (mem_closedBall_zero_iff.mp hy).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hη_pos))
        exact (by simpa [Real.dist_eq] using hη (z - y) hzyA5 z hzA5 hdist :
          |ψ₀ (z - y) - ψ₀ z| < 1 / 8).le
      · simp [hκ_zero hy]
    calc |u z - ψ₀ z| = ‖∫ y, κ y * (g (z - y) - ψ₀ z) ∂(volume : Measure (ι → ℂ))‖ := by
          rw [hdiff_eq, Real.norm_eq_abs]
      _ ≤ ∫ y, ‖κ y * (g (z - y) - ψ₀ z)‖ ∂(volume : Measure (ι → ℂ)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, κ y * (1 / 8) ∂(volume : Measure (ι → ℂ)) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hκ_intable.mul_const _)
            (.of_forall hpt_le)
      _ = 1 / 8 := by rw [integral_mul_const, hκ_int, one_mul]
  have hu_psh_B4 : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) B4 := by
    refine (isPlurisubharmonicOn_coe_iff hu_sm.continuous.continuousOn).mpr fun z hzB4 v hD ↦ ?_
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    let F : (ι → ℂ) → ℝ → ℝ := fun y θ ↦ κ y * g (z + circleMap 0 1 θ • v - y)
    have hD_A4 : ∀ ζ ∈ closedBall (0 : ℂ) 1, z + ζ • v ∈ A4 := fun ζ hζ ↦
      have h := hD ⟨ζ, hζ, rfl⟩
      ⟨h.1, h.2.le⟩
    have hκ_cont : Continuous κ :=
      (b.contDiff_normed (μ := (volume : Measure (ι → ℂ))) (n := (0 : ℕ∞))).continuous
    obtain ⟨Mκ, hMκ⟩ := (isCompact_closedBall (0 : ι → ℂ) ε).exists_bound_of_continuousOn
      hκ_cont.continuousOn
    obtain ⟨Mψ, hMψ⟩ := hA5_cpt.exists_bound_of_continuousOn
      (hψ₀_cont.mono fun _ (hz : _ ∈ A5) ↦ hz.1)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume : Measure (ι → ℂ)).prod ν) := by
      have hmap_cont : Continuous (fun p : (ι → ℂ) × ℝ ↦ z + circleMap 0 1 p.2 • v - p.1) := by
        fun_prop
      have hg_meas : Measurable g := by
        classical
        refine measurable_of_isClosed fun C hC ↦ ?_
        have hpre : g ⁻¹' C = (A5 ∩ ψ₀ ⁻¹' C) ∪ (if (0 : ℝ) ∈ C then A5ᶜ else ∅) := by
          ext x; by_cases hx : x ∈ A5 <;> simp [g, hx]
        rw [hpre]
        refine ((hψ₀_cont.mono fun _ (hz : _ ∈ A5) ↦ hz.1).preimage_isClosed_of_isClosed
          hA5_cpt.isClosed hC).measurableSet.union ?_
        split_ifs
        · exact hA5_meas.compl
        · exact MeasurableSet.empty
      exact ((hκ_cont.comp continuous_fst).measurable.mul
        (hg_meas.comp hmap_cont.measurable)).aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F) ((volume : Measure (ι → ℂ)).prod ν) := by
      let S_prod : Set ((ι → ℂ) × ℝ) := closedBall (0 : ι → ℂ) ε ×ˢ Set.univ
      have hS_meas : MeasurableSet S_prod :=
        isClosed_closedBall.measurableSet.prod MeasurableSet.univ
      have hS_fin : ((volume : Measure (ι → ℂ)).prod ν) S_prod < ⊤ := by
        rw [Measure.prod_prod, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top measure_closedBall_lt_top
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      have hdom : Integrable (S_prod.indicator fun _ ↦ max Mκ 0 * max Mψ 0)
          ((volume : Measure (ι → ℂ)).prod ν) :=
        (integrable_indicator_iff hS_meas).mpr
          (integrableOn_const hS_fin.ne (hC := eNorm_ne_top))
      refine hdom.mono' hF_meas (.of_forall fun ⟨y, θ⟩ ↦ ?_)
      by_cases hy : y ∈ closedBall (0 : ι → ℂ) ε
      · have hmem : (y, θ) ∈ S_prod := ⟨hy, trivial⟩
        rw [indicator_of_mem hmem, Function.uncurry_apply_pair]
        dsimp only [F, g]
        rw [norm_mul]
        have hcirc : z + circleMap 0 1 θ • v ∈ A4 :=
          hD_A4 (circleMap 0 1 θ) (by simp)
        have hzy : z + circleMap 0 1 θ • v - y ∈ A5 := hshift_A5 hcirc hy
        rw [indicator_of_mem hzy]
        exact mul_le_mul ((hMκ y hy).trans (le_max_left _ _))
          ((hMψ _ hzy).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · have hnot : (y, θ) ∉ S_prod := fun h ↦ hy h.1
        simp [indicator_of_notMem hnot, F, hκ_zero hy]
    have hpt_avg (y : ι → ℂ) :
        κ y * g (z - y) ≤ (2 * Real.pi)⁻¹ * ∫ θ, F y θ ∂ν := by
      by_cases hy : y ∈ closedBall (0 : ι → ℂ) ε
      · have hD_y : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
          rintro _ ⟨ζ, hζ, rfl⟩
          have heq : (z - y) + ζ • v = (z + ζ • v) - y := by abel
          dsimp only
          rw [heq]
          exact (hshift_A5 (hD_A4 ζ hζ) hy).1
        have hz_yA5 : z - y ∈ A5 := hshift_A5 ⟨hzB4.1, hzB4.2.le⟩ hy
        have hle := hψ₀_psh.le_circleAverage hψ₀_cont hz_yA5.1 hD_y
        have hrhs : (2 * Real.pi)⁻¹ * ∫ θ, F y θ ∂ν =
            κ y * Real.circleAverage (fun ζ ↦ ψ₀ ((z - y) + ζ • v)) 0 1 := by
          rw [Real.circleAverage_def, smul_eq_mul,
            intervalIntegral.integral_of_le Real.two_pi_pos.le]
          have hfeq : (fun θ : ℝ ↦ F y θ) =
              fun θ : ℝ ↦ κ y * ψ₀ ((z - y) + circleMap 0 1 θ • v) := by
            funext θ
            have heq : z + circleMap 0 1 θ • v - y = (z - y) + circleMap 0 1 θ • v := by abel
            have hcirc : z + circleMap 0 1 θ • v ∈ A4 :=
              hD_A4 (circleMap 0 1 θ) (by simp)
            dsimp only [F, g]
            rw [indicator_of_mem (hshift_A5 hcirc hy), heq]
          rw [hfeq, integral_const_mul]
          ring
        dsimp only [g]
        rw [hrhs, indicator_of_mem hz_yA5]
        exact mul_le_mul_of_nonneg_left hle (hκ_nonneg y)
      · simp [F, hκ_zero hy]
    have hint_lhs : Integrable (fun y ↦ κ y * g (z - y)) (volume : Measure (ι → ℂ)) := by
      have hcomp := hg_int.comp_sub_left z
      refine (hcomp.norm.const_mul (max Mκ 0)).mono'
        (hκ_cont.aestronglyMeasurable.mul hcomp.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ closedBall (0 : ι → ℂ) ε
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hMκ y hy).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [hκ_zero hy, zero_mul, norm_zero]
        positivity
    have hint_rhs : Integrable (fun y ↦ (2 * Real.pi)⁻¹ * ∫ θ, F y θ ∂ν)
        (volume : Measure (ι → ℂ)) := hF_int.integral_prod_left.const_mul _
    calc u z = ∫ y, κ y * g (z - y) ∂(volume : Measure (ι → ℂ)) := hu_eq z
      _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, F y θ ∂ν ∂(volume : Measure (ι → ℂ)) :=
          integral_mono hint_lhs hint_rhs hpt_avg
      _ = (2 * Real.pi)⁻¹ * ∫ y, ∫ θ, F y θ ∂ν ∂(volume : Measure (ι → ℂ)) :=
          integral_const_mul _ _
      _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ y, F y θ ∂(volume : Measure (ι → ℂ)) ∂ν := by
          rw [integral_integral_swap hF_int]
      _ = Real.circleAverage (fun ζ ↦ u (z + ζ • v)) 0 1 := by
          rw [Real.circleAverage_def, smul_eq_mul,
            intervalIntegral.integral_of_le Real.two_pi_pos.le]
          congr 1
  refine ⟨u, hu_sm, hu_approx, fun z hzΩ hz4 v ↦ ?_⟩
  exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hB4_open
    (hu_sm.of_le (by simp)).contDiffOn).mp hu_psh_B4 z ⟨hzΩ, hz4⟩ v

end MollifiedPsh

section MainExhaustion

variable {ι : Type*} [Fintype ι]

private lemma norm_sq_le_sum_norm_sq (v : ι → ℂ) : ‖v‖ ^ 2 ≤ ∑ j : ι, ‖v j‖ ^ 2 := by
  have hsum : 0 ≤ ∑ j : ι, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm : ‖v‖ ≤ Real.sqrt (∑ j : ι, ‖v j‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦
      Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ j : ι, ‖v j‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ∑ j : ι, ‖v j‖ ^ 2 := Real.sq_sqrt hsum

private lemma re_leviForm_lower_bound_on_compact {g : (ι → ℂ) → ℝ} (hg : ContDiff ℝ ∞ g)
    {T : Set (ι → ℂ)} (hT : IsCompact T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ T, ∀ v : ι → ℂ,
      -M * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm g z v v).re := by
  by_cases hne : Nonempty ι
  · have hs_cpt : IsCompact (sphere (0 : ι → ℂ) 1) := isCompact_sphere 0 1
    have hcont : Continuous fun p : (ι → ℂ) × (ι → ℂ) ↦ (TauCeti.leviForm g p.1 p.2 p.2).re := by
      have h2 : ContDiff ℝ 2 g := hg.of_le (by simp)
      have hhess : Continuous fun z : ι → ℂ ↦ fderiv ℝ (fderiv ℝ g) z :=
        (h2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
      have h1 : Continuous fun p : (ι → ℂ) × (ι → ℂ) ↦ fderiv ℝ (fderiv ℝ g) p.1 p.2 p.2 :=
        ((hhess.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
      have hIsnd : Continuous fun p : (ι → ℂ) × (ι → ℂ) ↦ (I : ℂ) • p.2 := by fun_prop
      have h2' : Continuous fun p : (ι → ℂ) × (ι → ℂ) ↦
          fderiv ℝ (fderiv ℝ g) p.1 ((I : ℂ) • p.2) ((I : ℂ) • p.2) :=
        ((hhess.comp continuous_fst).clm_apply hIsnd).clm_apply hIsnd
      have hcomb : Continuous fun p : (ι → ℂ) × (ι → ℂ) ↦
          (fderiv ℝ (fderiv ℝ g) p.1 p.2 p.2 +
            fderiv ℝ (fderiv ℝ g) p.1 ((I : ℂ) • p.2) ((I : ℂ) • p.2)) / 4 :=
        (h1.add h2').div_const 4
      exact hcomb.congr fun p ↦ (TauCeti.re_leviForm_apply g p.1 p.2 p.2).symm
    obtain ⟨M₀, hM₀⟩ := (hT.prod hs_cpt).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun z hz v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · let r : ℝ := ‖v‖
      have hr : 0 < r := norm_pos_iff.mpr hv
      let w : ι → ℂ := (r⁻¹ : ℝ) • v
      have hw_sph : w ∈ sphere (0 : ι → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne']
      have hscale : (TauCeti.leviForm g z v v).re = r ^ 2 * (TauCeti.leviForm g z w w).re := by
        have hv_eq : v = (r : ℂ) • w := by
          ext j
          simp only [w, Pi.smul_apply, smul_eq_mul, Complex.real_smul, ofReal_inv]
          have hne_c : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
          field_simp [hne_c]
        have hbilin : TauCeti.leviForm g z ((r : ℂ) • w) ((r : ℂ) • w) =
            (r : ℂ) * ((r : ℂ) * TauCeti.leviForm g z w w) := by
          rw [map_smul, (TauCeti.leviForm g z).map_smulₛₗ (r : ℂ) w,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, conj_ofReal]
        conv_lhs => rw [hv_eq]
        rw [hbilin, ← mul_assoc, ← ofReal_mul, ← sq, re_ofReal_mul]
      have hM_w : -(max M₀ 0) ≤ (TauCeti.leviForm g z w w).re := by
        have hb := hM₀ (z, w) ⟨hz, hw_sph⟩
        dsimp only at hb
        rw [Real.norm_eq_abs] at hb
        have hneg := neg_abs_le (TauCeti.leviForm g z w w).re
        linarith [le_max_left M₀ 0]
      have hr2_le : r ^ 2 ≤ ∑ j : ι, ‖v j‖ ^ 2 := norm_sq_le_sum_norm_sq v
      have h1 : -(max M₀ 0) * r ^ 2 ≤ (TauCeti.leviForm g z v v).re := by
        rw [hscale]
        nlinarith [sq_nonneg r]
      nlinarith [le_max_right M₀ 0]
  · refine ⟨0, le_rfl, fun z _ v ↦ ?_⟩
    have hv : v = 0 := funext fun j ↦ (hne ⟨j⟩).elim
    subst hv; simp

/-- **Plurisubharmonic convexity implies existence of a smooth strictly plurisubharmonic
exhaustion.** Every plurisubharmonically convex open subset `Ω ⊆ ι → ℂ` admits a `C^∞` strictly
plurisubharmonic exhaustion function. -/
theorem hasSmoothStrictlyPshExhaustion_of_isPshConvex {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) (hpsh : IsPshConvex Ω) :
    HasSmoothStrictlyPshExhaustion Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact hasSmoothStrictlyPshExhaustion_empty
  rcases eq_or_ne Ω univ with rfl | hΩ_proper
  · exact hasSmoothStrictlyPshExhaustion_univ
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_psh, hψ₀_nonneg, hψ₀_exh⟩ :=
    exists_nonneg_continuous_psh_exhaustion hΩ hΩ_ne hΩ_proper hpsh
  let A : ℝ → Set (ι → ℂ) := fun r ↦ {z ∈ Ω | ψ₀ z ≤ r}
  let B : ℝ → Set (ι → ℂ) := fun r ↦ {z ∈ Ω | ψ₀ z < r}
  have hB_open (r : ℝ) : IsOpen (B r) := hψ₀_cont.isOpen_inter_preimage hΩ isOpen_Iio
  have hA_cpt (r : ℝ) : IsCompact (A r) := hψ₀_exh r
  choose u hu_sm hu_approx hu_levi using fun m : ℕ ↦
    exists_mollified_psh_approx hΩ hψ₀_cont hψ₀_psh hψ₀_exh m
  have hδ_ex (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ A ((m : ℝ) + 4),
      δ * ∑ j : ι, ‖z j‖ ^ 2 ≤ 1 / 8 := by
    obtain ⟨R, hR⟩ := (hA_cpt ((m : ℝ) + 4)).exists_bound_of_continuousOn
      ((contDiff_bargmannFockWeight (ι := ι) (n := 0) 1).continuous.continuousOn)
    refine ⟨1 / (8 * (max R 0 + 1)), by positivity, fun z hz ↦ ?_⟩
    have hnorm : ∑ j : ι, ‖z j‖ ^ 2 ≤ max R 0 := by
      have hb := hR z hz
      rw [bargmannFockWeight_def, one_mul,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hb
      exact hb.trans (le_max_left R 0)
    have hden : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_max_right R 0]
  choose δ hδ_pos hδ_le using hδ_ex
  let a : ℕ → (ι → ℂ) → ℝ := fun m z ↦
    u m z + δ m * (∑ j : ι, ‖z j‖ ^ 2) - ((m : ℝ) + 1 / 2)
  have ha_sm (m : ℕ) : ContDiff ℝ ∞ (a m) :=
    ((hu_sm m).add (contDiff_const.mul (.sum fun j _ ↦
      (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j)))).sub contDiff_const
  have ha_levi (m : ℕ) {z : ι → ℂ} (hz : z ∈ B ((m : ℝ) + 4)) (v : ι → ℂ) :
      δ m * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm (a m) z v v).re := by
    have heq : a m = (u m + bargmannFockWeight (δ m)) + fun _ : ι → ℂ ↦ -((m : ℝ) + 1 / 2) := by
      ext y; simp [a, bargmannFockWeight_def]; ring
    have hu_c2 : ContDiffAt ℝ 2 (u m) z := ((hu_sm m).of_le (by simp)).contDiffAt
    have hbf_c2 : ContDiffAt ℝ 2 (bargmannFockWeight (ι := ι) (δ m)) z :=
      (contDiff_bargmannFockWeight (δ m)).contDiffAt
    have hsum_c2 : ContDiffAt ℝ 2 (u m + bargmannFockWeight (δ m)) z := hu_c2.add hbf_c2
    have hconst : TauCeti.leviForm (fun _ : ι → ℂ ↦ -((m : ℝ) + 1 / 2)) z = 0 := by
      simp
    rw [heq, TauCeti.leviForm_add hsum_c2 contDiffAt_const, TauCeti.leviForm_add hu_c2 hbf_c2,
      hconst]
    simp only [LinearMap.add_apply, add_zero, add_re, re_leviForm_bargmannFockWeight_self]
    linarith [hu_levi m z hz.1 hz.2 v]
  let h : ℕ → (ι → ℂ) → ℝ := fun m ↦ smoothConvexRamp ∘ a m
  have hh_sm (m : ℕ) : ContDiff ℝ ∞ (h m) := contDiff_smoothConvexRamp.comp (ha_sm m)
  have hh_nonneg (m : ℕ) (z : ι → ℂ) : 0 ≤ h m z := smoothConvexRamp_nonneg _
  have hh_zero (m : ℕ) {z : ι → ℂ} (hz : z ∈ B ((m : ℝ) + 1 / 8)) : h m z = 0 := by
    have hzA4 : z ∈ A ((m : ℝ) + 4) := ⟨hz.1, by linarith [hz.2]⟩
    have h1 := (abs_le.mp (hu_approx m z hz.1 hzA4.2)).2
    have h2 := hδ_le m z hzA4
    have hneg : a m z ≤ 0 := by dsimp only [a]; linarith [hz.2]
    exact smoothConvexRamp_eq_zero_of_nonpos hneg
  have hh_ge_pos (m : ℕ) {z : ι → ℂ} (hzΩ : z ∈ Ω) (hlo : (m : ℝ) + 1 ≤ ψ₀ z)
      (hhi : ψ₀ z ≤ (m : ℝ) + 4) : (3 / 8 : ℝ) ≤ a m z := by
    have h1 := (abs_le.mp (hu_approx m z hzΩ hhi)).1
    have h2 : 0 ≤ δ m * ∑ j : ι, ‖z j‖ ^ 2 :=
      mul_nonneg (hδ_pos m).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [a]; linarith
  have hh_levi_nonneg (m : ℕ) {z : ι → ℂ} (hz : z ∈ B ((m : ℝ) + 4)) (v : ι → ℂ) :
      0 ≤ (TauCeti.leviForm (h m) z v v).re := by
    have h1 := TauCeti.le_re_leviForm_scalar_comp_apply_self
      (contDiff_smoothConvexRamp.of_le (by simp)).contDiffAt
      ((ha_sm m).of_le (by simp)).contDiffAt
      (iteratedDeriv_two_smoothConvexRamp_nonneg (a m z)) v
    have h2 : 0 ≤ (TauCeti.leviForm (a m) z v v).re :=
      (mul_nonneg (hδ_pos m).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (ha_levi m hz v)
    exact (mul_nonneg (deriv_smoothConvexRamp_nonneg (a m z)) h2).trans h1
  let c0 : ℝ := smoothConvexRamp (3 / 8)
  let dc0 : ℝ := deriv smoothConvexRamp (3 / 8)
  have hc0_pos : 0 < c0 := smoothConvexRamp_pos (by norm_num)
  have hdc0_pos : 0 < dc0 := deriv_smoothConvexRamp_pos (by norm_num)
  have hh_levi_strict (m : ℕ) {z : ι → ℂ} (hz : z ∈ B ((m : ℝ) + 4)) (hlo : (m : ℝ) + 1 ≤ ψ₀ z)
      (v : ι → ℂ) : dc0 * δ m * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm (h m) z v v).re := by
    have ha38 : (3 / 8 : ℝ) ≤ a m z := hh_ge_pos m hz.1 hlo hz.2.le
    have hdc : dc0 ≤ deriv smoothConvexRamp (a m z) := monotone_deriv_smoothConvexRamp ha38
    have h1 := TauCeti.le_re_leviForm_scalar_comp_apply_self
      (contDiff_smoothConvexRamp.of_le (by simp)).contDiffAt
      ((ha_sm m).of_le (by simp)).contDiffAt
      (iteratedDeriv_two_smoothConvexRamp_nonneg (a m z)) v
    have h2 := ha_levi m hz v
    have h3 : 0 ≤ (TauCeti.leviForm (a m) z v v).re :=
      (mul_nonneg (hδ_pos m).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h2
    calc dc0 * δ m * ∑ j : ι, ‖v j‖ ^ 2
        = dc0 * (δ m * ∑ j : ι, ‖v j‖ ^ 2) := by ring
      _ ≤ dc0 * (TauCeti.leviForm (a m) z v v).re := mul_le_mul_of_nonneg_left h2 hdc0_pos.le
      _ ≤ deriv smoothConvexRamp (a m z) * (TauCeti.leviForm (a m) z v v).re :=
          mul_le_mul_of_nonneg_right hdc h3
      _ ≤ (TauCeti.leviForm (h m) z v v).re := h1
  choose η hη_sm hη_01 hη_one hη_cpt hη_supp using fun m : ℕ ↦
    (hA_cpt ((m : ℝ) + 2)).exists_contDiff_cutoff_eventuallyEq_one (hB_open ((m : ℝ) + 3))
      (fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩)
  let g : ℕ → (ι → ℂ) → ℝ := fun m z ↦ η m z * h m z
  have hg_sm (m : ℕ) : ContDiff ℝ ∞ (g m) := (hη_sm m).mul (hh_sm m)
  have hg_nonneg (m : ℕ) (z : ι → ℂ) : 0 ≤ g m z :=
    mul_nonneg (hη_01 m ⟨z, rfl⟩).1 (hh_nonneg m z)
  have hg_zero_below (m : ℕ) {z : ι → ℂ} (hz : z ∈ B ((m : ℝ) + 1 / 8)) : g m z = 0 := by
    simp [g, hh_zero m hz]
  have hg_eq_h_near (m : ℕ) {z : ι → ℂ} (hz : z ∈ A ((m : ℝ) + 2)) : g m =ᶠ[𝓝 z] h m :=
    (hη_one m z hz).mono fun x hx ↦ by simp [g, hx]
  have hg_zero_above (m : ℕ) {z : ι → ℂ} (hz : z ∉ tsupport (η m)) : g m =ᶠ[𝓝 z] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hz).mono fun x hx ↦ by simp [g, hx]
  have hM_ex (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ tsupport (η m) \ B ((m : ℝ) + 2),
      ∀ v : ι → ℂ, -M * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm (g m) z v v).re :=
    re_leviForm_lower_bound_on_compact (hg_sm m) ((hη_cpt m).diff (hB_open ((m : ℝ) + 2)))
  choose M hM_nonneg hM_le using hM_ex
  let coeff : ℕ → ℝ := Nat.rec 1 fun m prev ↦
    max ((prev * M m + 1) / (dc0 * δ (m + 1))) (((m : ℝ) + 2) / c0)
  have hcoeff_pos : ∀ m, 0 < coeff m := by
    intro m
    induction m with
    | zero => exact zero_lt_one
    | succ m ih =>
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      have : 0 ≤ coeff m * M m := mul_nonneg ih.le (hM_nonneg m)
      exact div_pos (by linarith) (mul_pos hdc0_pos (hδ_pos (m + 1)))
  let q : (ι → ℂ) → ℝ := fun z ↦ ∑ j : ι, ‖z j‖ ^ 2
  have hq_sm : ContDiff ℝ ∞ q :=
    .sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j)
  let ψ : (ι → ℂ) → ℝ := fun z ↦ q z + ∑' m : ℕ, coeff m * g m z
  have hψ_fin (N : ℕ) {z : ι → ℂ} (hz : z ∈ B (N : ℝ)) :
      ψ z = q z + ∑ m ∈ Finset.range N, coeff m * g m z := by
    dsimp only [ψ]; congr 1
    refine tsum_eq_sum fun m hm ↦ ?_
    have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hm))
    have hzB : z ∈ B ((m : ℝ) + 1 / 8) := ⟨hz.1, by linarith [hz.2]⟩
    simp [hg_zero_below m hzB]
  have hψ_sm : ContDiffOn ℝ ∞ ψ Ω := fun z hz ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (ψ₀ z)
    have hzB : z ∈ B (N : ℝ) := ⟨hz, hN⟩
    have hev : ψ =ᶠ[𝓝 z] fun x ↦ q x + ∑ m ∈ Finset.range N, coeff m * g m x :=
      Filter.mem_of_superset ((hB_open (N : ℝ)).mem_nhds hzB) fun x hx ↦ hψ_fin N hx
    have hfin_sm : ContDiffAt ℝ ∞ (fun x ↦ q x + ∑ m ∈ Finset.range N, coeff m * g m x) z :=
      hq_sm.contDiffAt.add (.sum fun m _ ↦ contDiffAt_const.mul (hg_sm m).contDiffAt)
    exact (hfin_sm.congr_of_eventuallyEq hev).contDiffWithinAt
  have hψ_strict : ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z := fun z hz ↦ by
    refine TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ ?_
    have hv_sum_pos : 0 < ∑ j : ι, ‖v j‖ ^ 2 := by
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      exact hv_pos.trans_le (norm_sq_le_sum_norm_sq v)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (ψ₀ z) 2 + 1)
    have hzB : z ∈ B (N : ℝ) := ⟨hz, by linarith [le_max_left (ψ₀ z) 2]⟩
    have hev : ψ =ᶠ[𝓝 z] fun x ↦ q x + ∑ m ∈ Finset.range N, coeff m * g m x :=
      Filter.mem_of_superset ((hB_open (N : ℝ)).mem_nhds hzB) fun x hx ↦ hψ_fin N hx
    have hlevi_eq : (TauCeti.leviForm ψ z v v).re =
        (∑ j : ι, ‖v j‖ ^ 2) +
          ∑ m ∈ Finset.range N, coeff m * (TauCeti.leviForm (g m) z v v).re := by
      rw [TauCeti.leviForm_congr_of_eventuallyEq hev]
      have hterm_c2 (m : ℕ) : ContDiffAt ℝ 2 (coeff m • g m) z :=
        ((hg_sm m).of_le (by simp)).contDiffAt.const_smul (coeff m)
      have hsum_c2 : ∀ M : ℕ, ContDiffAt ℝ 2 (∑ m ∈ Finset.range M, coeff m • g m) z := by
        intro M
        induction M with
        | zero =>
          rw [Finset.range_zero, Finset.sum_empty]
          exact contDiffAt_const (c := (0 : ℝ))
        | succ k ih =>
          rw [Finset.sum_range_succ]
          exact ih.add (hterm_c2 k)
      have hfn : (fun x ↦ q x + ∑ m ∈ Finset.range N, coeff m * g m x) =
          bargmannFockWeight 1 + ∑ m ∈ Finset.range N, coeff m • g m := by
        ext x; simp [q, bargmannFockWeight_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfn, TauCeti.leviForm_add (contDiff_bargmannFockWeight 1).contDiffAt (hsum_c2 N),
        TauCeti.leviForm_sum (Finset.range N) (fun m _ ↦ hterm_c2 m)]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, add_re, Complex.re_sum,
        re_leviForm_bargmannFockWeight_self, one_mul, TauCeti.leviForm_smul,
        LinearMap.smul_apply, smul_eq_mul, re_ofReal_mul]
    rw [hlevi_eq]
    by_cases hlt2 : ψ₀ z < 2
    · have hterm_nn : ∀ m ∈ Finset.range N, 0 ≤ coeff m * (TauCeti.leviForm (g m) z v v).re :=
        fun m _ ↦ by
          have hzA : z ∈ A ((m : ℝ) + 2) := ⟨hz, by linarith⟩
          have hzB4 : z ∈ B ((m : ℝ) + 4) := ⟨hz, by linarith⟩
          rw [TauCeti.leviForm_congr_of_eventuallyEq (hg_eq_h_near m hzA)]
          exact mul_nonneg (hcoeff_pos m).le (hh_levi_nonneg m hzB4 v)
      have hsum_nn := Finset.sum_nonneg hterm_nn
      linarith
    · have hge2 : 2 ≤ ψ₀ z := not_lt.mp hlt2
      let m₀ : ℕ := ⌊ψ₀ z⌋₊ - 2
      have hm₀_lo : (m₀ : ℝ) + 2 ≤ ψ₀ z := by
        have hfl : (2 : ℕ) ≤ ⌊ψ₀ z⌋₊ := Nat.le_floor (by exact_mod_cast hge2)
        have hcast : (m₀ : ℝ) + 2 = (⌊ψ₀ z⌋₊ : ℝ) := by
          have : m₀ + 2 = ⌊ψ₀ z⌋₊ := Nat.sub_add_cancel hfl
          exact_mod_cast this
        rw [hcast]
        exact Nat.floor_le (hψ₀_nonneg z hz)
      have hm₀_hi : ψ₀ z < (m₀ : ℝ) + 3 := by
        have hfl : (2 : ℕ) ≤ ⌊ψ₀ z⌋₊ := Nat.le_floor (by exact_mod_cast hge2)
        have hcast : (m₀ : ℝ) + 3 = (⌊ψ₀ z⌋₊ : ℝ) + 1 := by
          have : m₀ + 2 = ⌊ψ₀ z⌋₊ := Nat.sub_add_cancel hfl
          have : (m₀ : ℝ) + 2 = (⌊ψ₀ z⌋₊ : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast]
        exact Nat.lt_floor_add_one (ψ₀ z)
      have hm₀_in : m₀ ∈ Finset.range N := Finset.mem_range.mpr (by
        have : (m₀ : ℝ) + 2 < (N : ℝ) := by linarith [le_max_left (ψ₀ z) 2]
        exact_mod_cast (by linarith : (m₀ : ℝ) < (N : ℝ)))
      have hm₁_in : m₀ + 1 ∈ Finset.range N := Finset.mem_range.mpr (by
        have : (m₀ : ℝ) + 2 < (N : ℝ) - 1 := by linarith [le_max_left (ψ₀ z) 2]
        have hltR : ((m₀ + 1 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
        exact_mod_cast hltR)
      have hterm_other (k : ℕ) (hk : k ≠ m₀) :
          (if k = m₀ + 1 then (coeff m₀ * M m₀ + 1) * ∑ j : ι, ‖v j‖ ^ 2 else 0) ≤
            coeff k * (TauCeti.leviForm (g k) z v v).re := by
        by_cases hk1 : k = m₀ + 1
        · subst hk1
          simp only [↓reduceIte]
          have hzA : z ∈ A (((m₀ + 1 : ℕ) : ℝ) + 2) := ⟨hz, by push_cast; linarith⟩
          have hzB4 : z ∈ B (((m₀ + 1 : ℕ) : ℝ) + 4) := ⟨hz, by push_cast; linarith⟩
          rw [TauCeti.leviForm_congr_of_eventuallyEq (hg_eq_h_near (m₀ + 1) hzA)]
          have hstrict := hh_levi_strict (m₀ + 1) hzB4 (by push_cast; linarith) v
          have hc_ge : (coeff m₀ * M m₀ + 1) / (dc0 * δ (m₀ + 1)) ≤ coeff (m₀ + 1) :=
            le_max_left _ _
          have hpos_den : 0 < dc0 * δ (m₀ + 1) := mul_pos hdc0_pos (hδ_pos (m₀ + 1))
          have hmul : coeff m₀ * M m₀ + 1 ≤ coeff (m₀ + 1) * (dc0 * δ (m₀ + 1)) :=
            (div_le_iff₀ hpos_den).mp hc_ge
          calc (coeff m₀ * M m₀ + 1) * ∑ j : ι, ‖v j‖ ^ 2
              ≤ coeff (m₀ + 1) * (dc0 * δ (m₀ + 1)) * ∑ j : ι, ‖v j‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hmul hv_sum_pos.le
            _ = coeff (m₀ + 1) * (dc0 * δ (m₀ + 1) * ∑ j : ι, ‖v j‖ ^ 2) := by ring
            _ ≤ coeff (m₀ + 1) * (TauCeti.leviForm (h (m₀ + 1)) z v v).re :=
                mul_le_mul_of_nonneg_left hstrict (hcoeff_pos (m₀ + 1)).le
        · simp only [hk1, ↓reduceIte]
          by_cases hlt : k < m₀
          · have hz_not : z ∉ tsupport (η k) := fun hmem ↦ by
              have hlt3 := (hη_supp k hmem).2
              have hk_le : (k : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            rw [TauCeti.leviForm_congr_of_eventuallyEq (hg_zero_above k hz_not)]
            have h0 : TauCeti.leviForm (0 : (ι → ℂ) → ℝ) z = 0 := by
              simpa using TauCeti.leviForm_smul 0 (0 : (ι → ℂ) → ℝ) z
            simp [h0]
          · have hge : m₀ + 2 ≤ k := by omega
            have hgeR : (m₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge
            have hzA : z ∈ A ((k : ℝ) + 2) := ⟨hz, by linarith⟩
            have hzB4 : z ∈ B ((k : ℝ) + 4) := ⟨hz, by linarith⟩
            rw [TauCeti.leviForm_congr_of_eventuallyEq (hg_eq_h_near k hzA)]
            exact mul_nonneg (hcoeff_pos k).le (hh_levi_nonneg k hzB4 v)
      have hterm_m₀ : -(coeff m₀ * M m₀) * ∑ j : ι, ‖v j‖ ^ 2 ≤
          coeff m₀ * (TauCeti.leviForm (g m₀) z v v).re := by
        by_cases hsupp : z ∈ tsupport (η m₀)
        · have hzT : z ∈ tsupport (η m₀) \ B ((m₀ : ℝ) + 2) :=
            ⟨hsupp, fun hB ↦ not_lt.mpr hm₀_lo hB.2⟩
          have h1 := hM_le m₀ z hzT v
          calc -(coeff m₀ * M m₀) * ∑ j : ι, ‖v j‖ ^ 2
              = coeff m₀ * (-M m₀ * ∑ j : ι, ‖v j‖ ^ 2) := by ring
            _ ≤ coeff m₀ * (TauCeti.leviForm (g m₀) z v v).re :=
                mul_le_mul_of_nonneg_left h1 (hcoeff_pos m₀).le
        · rw [TauCeti.leviForm_congr_of_eventuallyEq (hg_zero_above m₀ hsupp)]
          have h0 : TauCeti.leviForm (0 : (ι → ℂ) → ℝ) z = 0 := by
            simpa using TauCeti.leviForm_smul 0 (0 : (ι → ℂ) → ℝ) z
          simp only [h0, LinearMap.zero_apply, zero_re, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (mul_nonneg (hcoeff_pos m₀).le (hM_nonneg m₀))) hv_sum_pos.le
      let lb : ℕ → ℝ := fun k ↦
        if k = m₀ then -(coeff m₀ * M m₀) * ∑ j : ι, ‖v j‖ ^ 2
        else if k = m₀ + 1 then (coeff m₀ * M m₀ + 1) * ∑ j : ι, ‖v j‖ ^ 2
        else 0
      have hsum_ge : ∑ k ∈ Finset.range N, lb k ≤
          ∑ k ∈ Finset.range N, coeff k * (TauCeti.leviForm (g k) z v v).re :=
        Finset.sum_le_sum fun k _ ↦ by
          dsimp only [lb]
          split_ifs with hkm₀ hkm₁
          · subst hkm₀; exact hterm_m₀
          · have h := hterm_other k hkm₀
            simpa only [hkm₁, ↓reduceIte] using h
          · have h := hterm_other k hkm₀
            simpa only [hkm₁, ↓reduceIte] using h
      have hlb_sum : ∑ k ∈ Finset.range N, lb k = ∑ j : ι, ‖v j‖ ^ 2 := by
        rw [Finset.sum_eq_add m₀ (m₀ + 1) (by omega)
          (fun k _ ⟨hk0, hk1⟩ ↦ by simp [lb, hk0, hk1])
          (fun h ↦ absurd hm₀_in h) (fun h ↦ absurd hm₁_in h)]
        simp only [lb, ↓reduceIte, show m₀ + 1 ≠ m₀ by omega]
        ring
      linarith
  refine ⟨hΩ, ψ, hψ_sm, hψ_strict, fun c ↦ ?_⟩
  let N : ℕ := max 2 (Nat.ceil (max c 0) + 1)
  have hsub_AN : {z ∈ Ω | ψ z ≤ c} ⊆ A (N : ℝ) := fun z ⟨hzΩ, hψ_le⟩ ↦ by
    refine ⟨hzΩ, ?_⟩
    by_cases hlt2 : ψ₀ z < 2
    · exact hlt2.le.trans (by exact_mod_cast le_max_left 2 _)
    · have hge2 : 2 ≤ ψ₀ z := not_lt.mp hlt2
      let m₀ : ℕ := ⌊ψ₀ z⌋₊ - 2
      have hfl : (2 : ℕ) ≤ ⌊ψ₀ z⌋₊ := Nat.le_floor (by exact_mod_cast hge2)
      have hm₀_lo : (m₀ : ℝ) + 2 ≤ ψ₀ z := by
        have : m₀ + 2 = ⌊ψ₀ z⌋₊ := Nat.sub_add_cancel hfl
        have : (m₀ : ℝ) + 2 = (⌊ψ₀ z⌋₊ : ℝ) := by exact_mod_cast this
        rw [this]; exact Nat.floor_le (hψ₀_nonneg z hzΩ)
      have hm₀_hi : ψ₀ z < (m₀ : ℝ) + 3 := by
        have : m₀ + 2 = ⌊ψ₀ z⌋₊ := Nat.sub_add_cancel hfl
        have : (m₀ : ℝ) + 2 = (⌊ψ₀ z⌋₊ : ℝ) := by exact_mod_cast this
        linarith [Nat.lt_floor_add_one (ψ₀ z)]
      have hzB : z ∈ B ((m₀ + 3 : ℕ) : ℝ) := ⟨hzΩ, by push_cast; linarith⟩
      have hψ_ge : coeff (m₀ + 1) * g (m₀ + 1) z ≤ ψ z := by
        rw [hψ_fin (m₀ + 3) hzB]
        have hq_nn : 0 ≤ q z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hle := Finset.single_le_sum
          (f := fun k ↦ coeff k * g k z)
          (fun k _ ↦ mul_nonneg (hcoeff_pos k).le (hg_nonneg k z))
          (Finset.mem_range.mpr (by omega : m₀ + 1 < m₀ + 3))
        linarith
      have hzA : z ∈ A (((m₀ + 1 : ℕ) : ℝ) + 2) := ⟨hzΩ, by push_cast; linarith⟩
      have hg_eq : g (m₀ + 1) z = h (m₀ + 1) z := (hg_eq_h_near (m₀ + 1) hzA).self_of_nhds
      have hh_ge : c0 ≤ h (m₀ + 1) z :=
        monotone_smoothConvexRamp (hh_ge_pos (m₀ + 1) hzΩ (by push_cast; linarith)
          (by push_cast; linarith))
      have hc_ge : ((m₀ : ℝ) + 2) / c0 ≤ coeff (m₀ + 1) := le_max_right _ _
      have hm₂_le : (m₀ : ℝ) + 2 ≤ c := by
        have h1 : (m₀ : ℝ) + 2 ≤ coeff (m₀ + 1) * c0 := (div_le_iff₀ hc0_pos).mp hc_ge
        have h2 : coeff (m₀ + 1) * c0 ≤ coeff (m₀ + 1) * g (m₀ + 1) z := by
          rw [hg_eq]; exact mul_le_mul_of_nonneg_left hh_ge (hcoeff_pos (m₀ + 1)).le
        linarith
      have hceil : (m₀ : ℝ) + 2 ≤ (Nat.ceil (max c 0) : ℝ) :=
        hm₂_le.trans ((le_max_left c 0).trans (Nat.le_ceil (max c 0)))
      have hN_ge : (Nat.ceil (max c 0) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (max c 0) + 1)
      linarith
  have hclosed : IsClosed {z ∈ Ω | ψ z ≤ c} := by
    have hcl_sub : closure {z ∈ Ω | ψ z ≤ c} ⊆ Ω :=
      ((hA_cpt (N : ℝ)).isClosed.closure_subset_iff.mpr hsub_AN).trans fun _ hz ↦ hz.1
    refine closure_subset_iff_isClosed.mp fun z hz ↦ ?_
    have hzΩ : z ∈ Ω := hcl_sub hz
    have hne : (𝓝[{w ∈ Ω | ψ w ≤ c}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact ⟨hzΩ, le_of_tendsto
      ((hψ_sm.continuousOn.continuousAt (hΩ.mem_nhds hzΩ)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ {w ∈ Ω | ψ w ≤ c}) ↦ hw.2)⟩
  exact (hA_cpt (N : ℝ)).of_isClosed_subset hclosed hsub_AN

end MainExhaustion

end Complex
