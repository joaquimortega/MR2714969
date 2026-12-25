module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Data.Finset.Basic

/-!
# The Morrey–Kohn–Hörmander Twisted Identity and Hörmander's Weighted `L²` Estimate

The Morrey–Kohn–Hörmander twisted `L²` identity and Hörmander's weighted `L²` a priori inequality
in general degree `(0, q + 1)` and degree `(0, 1)` on `ι → ℂ`, together with the Bargmann–Fock
coercivity witness and the flat-weight (`φ = 0`) scaling obstruction to global `L²` coercivity.

## Main declarations

* `Complex.morrey_kohn_hormander_identity`, `Complex.morrey_kohn_hormander_identity_one`:
  Morrey–Kohn–Hörmander twisted `L²` identities in general degree `(0, q + 1)` and degree `(0, 1)`.
* `Complex.hormander_apriori_l2`, `Complex.hormander_apriori_l2_one`: Hörmander's weighted `L²`
  a priori estimates in general degree `(0, q + 1)` and degree `(0, 1)`.
* `Complex.exists_leviForm_coercive_sum_norm_sq`,
  `Complex.not_exists_pos_l2_coercive_zero_weight`: Bargmann–Fock coercivity witness and
  flat-weight scaling obstruction.
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace Complex

/-! ### The Morrey–Kohn–Hörmander twisted identity and Hörmander `L²` estimate -/

section MKHHelpers

private lemma contDiffOn_wirtingerDeriv_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set V} (hU : IsOpen U) {m n : WithTop ℕ∞} {g : V → W} (hg : ContDiffOn ℝ n g U)
    (hmn : m + 1 ≤ n) (v : V) : ContDiffOn ℝ m (fun z ↦ wirtingerDeriv g z v) U := by
  have hdf := hg.fderiv_of_isOpen hU hmn; simp only [wirtingerDeriv_apply]
  exact ((hdf.clm_apply contDiffOn_const).sub
    ((hdf.clm_apply contDiffOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma contDiffOn_conjWirtingerDeriv_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set V} (hU : IsOpen U) {m n : WithTop ℕ∞} {g : V → W} (hg : ContDiffOn ℝ n g U)
    (hmn : m + 1 ≤ n) (v : V) : ContDiffOn ℝ m (fun z ↦ conjWirtingerDeriv g z v) U := by
  have hdf := hg.fderiv_of_isOpen hU hmn; simp only [conjWirtingerDeriv_apply]
  exact ((hdf.clm_apply contDiffOn_const).add
    ((hdf.clm_apply contDiffOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma integrable_of_continuousOn_of_zero_outside {E R : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup R]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → R} (hF : ContinuousOn F U) (hzero : ∀ z, z ∉ K → F z = 0) : Integrable F μ := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun z ↦ by
    by_cases hz : z ∈ U; · exact hF.continuousAt (hU.mem_nhds hz)
    · exact (continuousAt_const (y := (0 : R))).congr (Eventually.mono
        (hK.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hKU hm)) fun y hy ↦ (hzero y hy).symm)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
    fun z hz ↦ by_contra fun hzK ↦ hz (hzero z hzK))

private lemma integral_finsetSum_double {α β E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Finset α} {T : α → Finset β} {F : α → β → E → ℝ}
    (hF : ∀ a ∈ S, ∀ b ∈ T a, Integrable (F a b) μ) :
    ∫ z, ∑ a ∈ S, ∑ b ∈ T a, F a b z ∂μ = ∑ a ∈ S, ∑ b ∈ T a, ∫ z, F a b z ∂μ := by
  rw [integral_finsetSum S fun a ha ↦ integrable_finsetSum (T a) (hF a ha)]
  exact sum_congr rfl fun a ha ↦ integral_finsetSum (T a) (hF a ha)

private lemma norm_sum_sq_eq_sum_re {α : Type*} (S : Finset α) (x : α → ℂ) :
    ‖∑ j ∈ S, x j‖ ^ 2 = ∑ j ∈ S, ∑ k ∈ S, (conj (x j) * x k).re := by
  have h1 : ((normSq (∑ j ∈ S, x j) : ℝ) : ℂ) = conj (∑ j ∈ S, x j) * ∑ k ∈ S, x k := by
    rw [mul_comm, mul_conj]
  rw [← normSq_eq_norm_sq, show normSq (∑ j ∈ S, x j) = (conj (∑ j ∈ S, x j) * ∑ k ∈ S, x k).re by
    simpa using congrArg Complex.re h1, map_sum, sum_mul]; simp_rw [mul_sum, re_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma leviForm_pi_apply (φ : (ι → ℂ) → ℝ) (z v w : ι → ℂ) :
    leviForm φ z v w = ∑ j : ι, ∑ k : ι, conj (v j) * w k *
      leviForm φ z (Pi.single j 1) (Pi.single k 1) := by
  conv_lhs =>
    rw [show v = ∑ j, v j • Pi.single j (1 : ℂ) by ext; simp [Pi.single_apply],
      show w = ∑ k : ι, w k • Pi.single k (1 : ℂ) by ext; simp [Pi.single_apply]]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
    starRingEnd_apply, smul_eq_mul, mul_sum]; rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma integral_re_conj_twistedWirtingerDeriv_mul_twistedWirtingerDeriv
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {a b : (ι → ℂ) → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ U) (j k : ι) :
    Integrable (fun z ↦ conj (twistedWirtingerDeriv φ j a z) *
        twistedWirtingerDeriv φ k b z * Real.exp (-φ z)) μ ∧
      Integrable (fun z ↦ leviForm φ z (Pi.single j 1) (Pi.single k 1) *
        conj (a z) * b z * Real.exp (-φ z)) μ ∧
      ∫ z, (conj (twistedWirtingerDeriv φ j a z) *
          twistedWirtingerDeriv φ k b z).re * Real.exp (-φ z) ∂μ =
        ∫ z, (conj (conjWirtingerDeriv a z (Pi.single k 1)) *
            conjWirtingerDeriv b z (Pi.single j 1)).re * Real.exp (-φ z) ∂μ +
          ∫ z, (leviForm φ z (Pi.single j 1) (Pi.single k 1) *
            conj (a z) * b z).re * Real.exp (-φ z) ∂μ := by
  let ej : ι → ℂ := Pi.single j 1
  let ek : ι → ℂ := Pi.single k 1
  have hφ_exp := continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
  have htw_a := contDiffOn_twistedWirtingerDeriv_of_isOpen hU hφ ha.contDiffOn (m := 1)
    (by norm_num) j
  have htw_b := contDiffOn_twistedWirtingerDeriv_of_isOpen hU hφ hb.contDiffOn (m := 1)
    (by norm_num) k
  have hφ_k := contDiffOn_wirtingerDeriv_apply hU (ofRealCLM.contDiff.comp_contDiffOn hφ)
    (m := 1) (by norm_num) ek
  have hlevi_c : ContinuousOn (fun z ↦ leviForm φ z ej ek) U :=
    (contDiffOn_conjWirtingerDeriv_apply hU hφ_k (m := 0) (by norm_num) ej).continuousOn.congr
      fun z hz ↦ (conjWirtingerDeriv_wirtingerDeriv_eq_leviForm
        (hφ.contDiffAt (hU.mem_nhds hz)) _ _).symm
  have hint_L : Integrable (fun z ↦ conj (twistedWirtingerDeriv φ j a z) *
      twistedWirtingerDeriv φ k b z * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU hac has
      (((continuous_conj.comp_continuousOn htw_a.continuousOn).mul htw_b.continuousOn).mul hφ_exp)
      fun _ hz ↦ by
        have ha0 := notMem_tsupport_iff_eventuallyEq.1 hz
        simp [twistedWirtingerDeriv_def, ha0.wirtingerDeriv_eq, ha0.self_of_nhds]
  have hint_t2 : Integrable (fun z ↦ leviForm φ z ej ek * conj (a z) * b z * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU hac has
      (((hlevi_c.mul (continuous_conj.comp ha.continuous).continuousOn).mul
        hb.continuous.continuousOn).mul hφ_exp)
      fun _ hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨hint_L, hint_t2, ?_⟩
  have hφ1 : ContDiffOn ℝ 1 φ U := hφ.of_le (by norm_num)
  have ha1 : ContDiffOn ℝ 1 a U := (ha.of_le (by norm_num)).contDiffOn
  have hdb_j := contDiffOn_conjWirtingerDeriv_apply hU hb.contDiffOn (m := 1) (by norm_num) ej
  have hibp1 := congrArg conj (integral_conj_conjWirtingerDeriv_mul_exp_neg (μ := μ) hU
    hφ1 htw_b ha1 (Or.inr ⟨hac, has⟩) j)
  rw [← integral_conj, map_neg, ← integral_conj] at hibp1
  have hibp1' : ∫ z, conj (twistedWirtingerDeriv φ j a z) * twistedWirtingerDeriv φ k b z *
        Real.exp (-φ z) ∂μ = ∫ z, -(conj (a z) *
          conjWirtingerDeriv (twistedWirtingerDeriv φ k b) z ej * Real.exp (-φ z)) ∂μ := by
    have hneg := neg_eq_iff_eq_neg.1 hibp1.symm; rw [← integral_neg] at hneg
    refine (integral_congr_ae (.of_forall fun _ ↦ ?_)).trans
      (hneg.trans (integral_congr_ae (.of_forall fun _ ↦ ?_))) <;>
      · simp only [ej, map_mul, conj_conj, conj_ofReal]; ring
  have hcomm_pt (z : ι → ℂ) :
      -(conj (a z) * conjWirtingerDeriv (twistedWirtingerDeriv φ k b) z ej * Real.exp (-φ z)) =
        -(conj (a z) * twistedWirtingerDeriv φ k (fun y ↦ conjWirtingerDeriv b y ej) z *
          Real.exp (-φ z)) + leviForm φ z ej ek * conj (a z) * b z * Real.exp (-φ z) := by
    by_cases hz : z ∈ tsupport a
    · have hcomm := twistedWirtingerDeriv_conjWirtingerDeriv_sub_comm
        (hφ.contDiffAt (hU.mem_nhds (has hz))) hb.contDiffAt k j
      rw [show conjWirtingerDeriv (twistedWirtingerDeriv φ k b) z ej =
          twistedWirtingerDeriv φ k (fun y ↦ conjWirtingerDeriv b y ej) z -
            leviForm φ z ej ek * b z by linear_combination -hcomm]; ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hint_pair1 : Integrable (fun z ↦ conj (conjWirtingerDeriv a z ek) *
      conjWirtingerDeriv b z ej * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU hac has
      (((continuous_conj.comp_continuousOn (contDiffOn_conjWirtingerDeriv_apply hU ha1 (m := 0)
        (by norm_num) ek).continuousOn).mul hdb_j.continuousOn).mul hφ_exp)
      fun _ hz ↦ by simp [(notMem_tsupport_iff_eventuallyEq.1 hz).conjWirtingerDeriv_eq]
  have hint_t1 : Integrable (fun z ↦ -(conj (a z) *
      twistedWirtingerDeriv φ k (fun y ↦ conjWirtingerDeriv b y ej) z * Real.exp (-φ z))) μ :=
    (integrable_of_continuousOn_of_zero_outside hU hac has
      (((continuous_conj.comp_continuousOn ha1.continuousOn).mul
        (contDiffOn_twistedWirtingerDeriv_of_isOpen hU hφ1 hdb_j (m := 0)
          (by norm_num) k).continuousOn).mul hφ_exp)
      fun _ hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]).neg
  have hC : ∫ z, conj (twistedWirtingerDeriv φ j a z) * twistedWirtingerDeriv φ k b z *
        Real.exp (-φ z) ∂μ =
      ∫ z, conj (conjWirtingerDeriv a z ek) * conjWirtingerDeriv b z ej * Real.exp (-φ z) ∂μ +
        ∫ z, leviForm φ z ej ek * conj (a z) * b z * Real.exp (-φ z) ∂μ := by
    rw [hibp1']; simp_rw [hcomm_pt]; rw [integral_add hint_t1 hint_t2, integral_neg,
      ← integral_conj_conjWirtingerDeriv_mul_exp_neg (μ := μ) hU hφ1 ha1 hdb_j
        (Or.inl ⟨hac, has⟩) k]
  have h_re := congrArg (RCLike.reCLM (K := ℂ)) hC
  rw [map_add, ← RCLike.reCLM.integral_comp_comm hint_L,
    ← RCLike.reCLM.integral_comp_comm hint_pair1,
    ← RCLike.reCLM.integral_comp_comm hint_t2] at h_re
  have hre_mul (x : ℂ) (r : ℝ) : (x * (r : ℂ)).re = x.re * r := by
    rw [mul_comm, re_ofReal_mul, mul_comm]
  simpa only [RCLike.reCLM_apply, RCLike.re_eq_complex_re, hre_mul, ej, ek] using h_re

omit [DecidableEq ι] in
private lemma integral_mul_sum_norm_sq_le_re_leviForm
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U K : Set (ι → ℂ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (hc : ContinuousOn c U)
    (hlevi : ∀ z ∈ U, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {v : (ι → ℂ) → ι → ℂ} (hv : Continuous v) (hv0 : ∀ z, z ∉ K → v z = 0) :
    Integrable (fun z ↦ c z * (∑ j : ι, ‖v z j‖ ^ 2) * Real.exp (-φ z)) μ ∧
      ∫ z, c z * (∑ j : ι, ‖v z j‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        ∫ z, (leviForm φ z (v z) (v z)).re * Real.exp (-φ z) ∂μ := by
  have hφ_exp := Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg
  have hf2 : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ φ) z) U :=
    ((hφ.fderiv_of_isOpen hU (m := 1) (by norm_num)).fderiv_of_isOpen hU
      (m := 0) (by norm_num)).continuousOn
  have hre_c : ContinuousOn (fun z ↦ (leviForm φ z (v z) (v z)).re) U := by
    simp only [re_leviForm_apply]
    exact (((hf2.clm_apply hv.continuousOn).clm_apply hv.continuousOn).add
      ((hf2.clm_apply (hv.continuousOn.const_smul I)).clm_apply
        (hv.continuousOn.const_smul I))).div_const 4
  have hsum_c : ContinuousOn (fun z ↦ ∑ j : ι, ‖v z j‖ ^ 2) U :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp hv).norm.pow 2).continuousOn
  have hint_c : Integrable (fun z ↦ c z * (∑ j : ι, ‖v z j‖ ^ 2) * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU hK hKU ((hc.mul hsum_c).mul hφ_exp)
      fun z hz ↦ by simp [hv0 z hz]
  have hint_L : Integrable (fun z ↦ (leviForm φ z (v z) (v z)).re * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU hK hKU (hre_c.mul hφ_exp)
      fun z hz ↦ by rw [hv0 z hz]; simp
  refine ⟨hint_c, integral_mono hint_c hint_L fun z ↦ ?_⟩
  by_cases hz : z ∈ U
  · exact mul_le_mul_of_nonneg_right (hlevi z hz _) (Real.exp_nonneg _)
  · rw [hv0 z fun hm ↦ hz (hKU hm)]; simp
end MKHHelpers

section GeneralDegreeMKH
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private lemma sum_powersetCard_succ_sum_mem {M : Type*} [AddCommMonoid M]
    (q : ℕ) (g : Finset ι → ι → M) :
    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ∑ j ∈ I, g I j =
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι), ∑ j ∈ Finset.univ \ K, g (insert j K) j := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, j⟩ hp; simp only [mem_sigma, mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    exact ⟨by rw [card_erase_of_mem hp.2, hp.1]; rfl, notMem_erase j I⟩
  · rintro ⟨K, j⟩ hp; simp only [mem_sigma, mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    exact ⟨by rw [card_insert_of_notMem hp.2, hp.1], mem_insert_self j K⟩
  · rintro ⟨I, j⟩ hp; simp only [mem_sigma] at hp; dsimp only; rw [insert_erase hp.2]
  · rintro ⟨K, j⟩ hp; simp only [mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    dsimp only; rw [erase_insert hp.2]
  · rintro ⟨I, j⟩ hp; simp only [mem_sigma] at hp; rw [insert_erase hp.2]

private lemma sum_norm_delBarCoeff_sq_add_offDiag (q : ℕ) (f : Finset ι → (ι → ℂ) → ℂ) (z : ι → ℂ) :
    ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι), ‖delBarCoeff f M z‖ ^ 2 +
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι), ∑ j ∈ Finset.univ \ K, ∑ k ∈ Finset.univ \ K,
        (-1 : ℝ) ^ #{i ∈ K | i < j} * (-1 : ℝ) ^ #{i ∈ K | i < k} *
          (conj (conjWirtingerDeriv (f (insert j K)) z (Pi.single k 1)) *
            conjWirtingerDeriv (f (insert k K)) z (Pi.single j 1)).re =
    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
      ∑ k : ι, ‖conjWirtingerDeriv (f I) z (Pi.single k 1)‖ ^ 2 := by
  let d (I : Finset ι) (k : ι) : ℂ := conjWirtingerDeriv (f I) z (Pi.single k 1)
  change ∑ M ∈ powersetCard (q + 2) Finset.univ, ‖delBarCoeff f M z‖ ^ 2 +
      ∑ K ∈ powersetCard q Finset.univ, ∑ j ∈ Finset.univ \ K, ∑ k ∈ Finset.univ \ K,
        (-1 : ℝ) ^ #{i ∈ K | i < j} * (-1 : ℝ) ^ #{i ∈ K | i < k} *
          (conj (d (insert j K) k) * d (insert k K) j).re =
    ∑ I ∈ powersetCard (q + 1) Finset.univ, ∑ k : ι, ‖d I k‖ ^ 2
  have hsplit (S : Finset ι) (ε : ι → ℕ) (B : ι → ι → ℂ) :
      ∑ j ∈ S, ∑ k ∈ S, (-1 : ℝ) ^ ε j * (-1 : ℝ) ^ ε k * (conj (B j k) * B k j).re =
        ∑ j ∈ S, ‖B j j‖ ^ 2 + ∑ j ∈ S, ∑ k ∈ S.erase j,
          (-1 : ℝ) ^ ε j * (-1 : ℝ) ^ ε k * (conj (B j k) * B k j).re := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_; conv_lhs => rw [← insert_erase hj]
    rw [sum_insert (notMem_erase j S), show (-1 : ℝ) ^ ε j * (-1 : ℝ) ^ ε j = 1 by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
      one_mul, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, ofReal_re]
  have hM_exp (M : Finset ι) : ‖delBarCoeff f M z‖ ^ 2 = ∑ j ∈ M, ‖d (M.erase j) j‖ ^ 2 +
      ∑ j ∈ M, ∑ k ∈ M.erase j, (-1 : ℝ) ^ #{i ∈ M | i < j} * (-1 : ℝ) ^ #{i ∈ M | i < k} *
        (conj (d (M.erase j) j) * d (M.erase k) k).re := by
    rw [delBarCoeff_def, norm_sum_sq_eq_sum_re,
      ← hsplit M (fun j ↦ #{i ∈ M | i < j}) (fun j _ ↦ d (M.erase j) j)]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [show conj ((-1 : ℂ) ^ #{i ∈ M | i < j} • d (M.erase j) j) *
        ((-1 : ℂ) ^ #{i ∈ M | i < k} • d (M.erase k) k) =
        (((-1 : ℝ) ^ #{i ∈ M | i < j} * (-1 : ℝ) ^ #{i ∈ M | i < k} : ℝ) : ℂ) *
          (conj (d (M.erase j) j) * d (M.erase k) k) by
      simp only [smul_eq_mul, map_mul, map_pow, map_neg, map_one]; push_cast; ring, re_ofReal_mul]
  simp_rw [hM_exp, sum_add_distrib, fun K : Finset ι ↦ hsplit (Finset.univ \ K)
    (fun j ↦ #{i ∈ K | i < j}) (fun j k ↦ d (insert j K) k), sum_add_distrib]
  have hdiag1 : ∑ M ∈ powersetCard (q + 2) Finset.univ, ∑ j ∈ M, ‖d (M.erase j) j‖ ^ 2 =
      ∑ I ∈ powersetCard (q + 1) Finset.univ, ∑ j ∈ Finset.univ \ I, ‖d I j‖ ^ 2 := by
    rw [sum_powersetCard_succ_sum_mem (q + 1)]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hj ↦ by
      rw [erase_insert (Finset.mem_sdiff.1 hj).2]
  have hbij {G : Finset ι → ι → ι → ℝ} :
      ∑ S ∈ powersetCard (q + 2) (Finset.univ : Finset ι), ∑ j ∈ S, ∑ k ∈ S.erase j, G S j k =
        ∑ K ∈ powersetCard q (Finset.univ : Finset ι), ∑ j ∈ Finset.univ \ K,
          ∑ k ∈ (Finset.univ \ K).erase j, G (insert j (insert k K)) j k := by
    rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
    refine sum_bij' (fun t _ ↦ ⟨⟨(t.1.1.erase t.1.2).erase t.2, t.1.2⟩, t.2⟩)
      (fun t _ ↦ ⟨⟨insert t.1.2 (insert t.2 t.1.1), t.1.2⟩, t.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨S, j⟩, k⟩ ht; simp only [mem_sigma, mem_powersetCard, Finset.subset_univ, true_and,
        mem_erase, Finset.mem_sdiff, Finset.mem_univ] at ht ⊢
      exact ⟨⟨by rw [card_erase_of_mem (mem_erase.2 ht.2), card_erase_of_mem ht.1.2, ht.1.1]; rfl,
        by simp⟩, ht.2.1, by simp⟩
    · rintro ⟨⟨K, j⟩, k⟩ ht; simp only [mem_sigma, mem_powersetCard, Finset.subset_univ, true_and,
        mem_erase, Finset.mem_sdiff, Finset.mem_univ] at ht ⊢
      refine ⟨⟨?_, mem_insert_self _ _⟩, ht.2.1, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [card_insert_of_notMem (by simp [ht.1.2, ht.2.1.symm]), card_insert_of_notMem ht.2.2,
        ht.1.1]
    · rintro ⟨⟨S, j⟩, k⟩ ht; simp only [mem_sigma, mem_erase] at ht
      dsimp only; rw [insert_erase (mem_erase.2 ht.2), insert_erase ht.1.2]
    · rintro ⟨⟨K, j⟩, k⟩ ht; simp only [mem_sigma, mem_erase, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at ht; dsimp only; rw [erase_insert (by simp [ht.1.2, ht.2.1.symm]),
        erase_insert ht.2.2]
    · rintro ⟨⟨S, j⟩, k⟩ ht; simp only [mem_sigma, mem_erase] at ht
      rw [insert_erase (mem_erase.2 ht.2), insert_erase ht.1.2]
  have hoff : ∑ M ∈ powersetCard (q + 2) Finset.univ, ∑ j ∈ M, ∑ k ∈ M.erase j,
        (-1 : ℝ) ^ #{i ∈ M | i < j} * (-1 : ℝ) ^ #{i ∈ M | i < k} *
          (conj (d (M.erase j) j) * d (M.erase k) k).re =
      -∑ K ∈ powersetCard q Finset.univ, ∑ j ∈ Finset.univ \ K, ∑ k ∈ (Finset.univ \ K).erase j,
        (-1 : ℝ) ^ #{i ∈ K | i < j} * (-1 : ℝ) ^ #{i ∈ K | i < k} *
          (conj (d (insert j K) k) * d (insert k K) j).re := by
    rw [hbij, ← sum_neg_distrib]; refine sum_congr rfl fun K _ ↦ ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun j hj ↦ ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun k hk ↦ ?_
    have hjK := (Finset.mem_sdiff.1 hj).2
    have hkj := (mem_erase.1 hk).1
    have hkK := (Finset.mem_sdiff.1 (mem_erase.1 hk).2).2
    have hsign : (-1 : ℝ) ^ #{i ∈ insert j (insert k K) | i < j} *
          (-1 : ℝ) ^ #{i ∈ insert j (insert k K) | i < k} =
        -((-1 : ℝ) ^ #{i ∈ K | i < j} * (-1 : ℝ) ^ #{i ∈ K | i < k}) := by
      rw [show #{i ∈ insert j (insert k K) | i < j} = #{i ∈ insert k K | i < j} by
          simp [filter_insert], Finset.insert_comm j k K,
        show #{i ∈ insert k (insert j K) | i < k} = #{i ∈ insert j K | i < k} by
          simp [filter_insert]]
      rcases hkj.lt_or_gt with hlt | hgt
      · simp only [filter_insert, hlt, hlt.not_gt, ↓reduceIte,
          card_insert_of_notMem (by simp [hkK] : k ∉ {i ∈ K | i < j}), pow_succ]; ring
      · simp only [filter_insert, hgt, hgt.not_gt, ↓reduceIte,
          card_insert_of_notMem (by simp [hjK] : j ∉ {i ∈ K | i < k}), pow_succ]; ring
    have hre_symm (a b : ℂ) : (conj a * b).re = (conj b * a).re := by
      rw [← conj_re (conj b * a)]; simp [mul_comm]
    have hej : (insert j (insert k K)).erase j = insert k K :=
      erase_insert (by simp [hjK, hkj.symm])
    have hek : (insert j (insert k K)).erase k = insert j K := by
      rw [Finset.insert_comm j k K, erase_insert (by simp [hkK, hkj])]
    simp only [d, hej, hek, hsign, hre_symm]; ring
  rw [hdiag1, ← sum_powersetCard_succ_sum_mem q (fun I j ↦ ‖d I j‖ ^ 2), hoff]
  have hcomb : ∑ I ∈ powersetCard (q + 1) Finset.univ, ∑ j ∈ Finset.univ \ I, ‖d I j‖ ^ 2 +
      ∑ I ∈ powersetCard (q + 1) Finset.univ, ∑ j ∈ I, ‖d I j‖ ^ 2 =
      ∑ I ∈ powersetCard (q + 1) Finset.univ, ∑ k : ι, ‖d I k‖ ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun I _ ↦ sum_sdiff (Finset.subset_univ I)
  linarith

private lemma integrable_norm_delBarCoeff_sq_exp [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {U : Set (ι → ℂ)} (hU : IsOpen U)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) {f : Finset ι → (ι → ℂ) → ℂ}
    (hf : ∀ I, ContDiff ℝ 2 (f I)) (hfc : ∀ I, HasCompactSupport (f I))
    (hfs : ∀ I, tsupport (f I) ⊆ U) (M : Finset ι) :
    Integrable (fun z ↦ ‖delBarCoeff f M z‖ ^ 2 * Real.exp (-φ z)) μ := by
  have hcontM : ContinuousOn (delBarCoeff f M) U := by
    rw [funext (delBarCoeff_def f M)]; exact continuousOn_finsetSum M fun j _ ↦
      ((contDiffOn_conjWirtingerDeriv_apply hU (hf (M.erase j)).contDiffOn (m := 1) (by norm_num)
        (Pi.single j 1)).continuousOn).const_smul ((-1 : ℂ) ^ #{i ∈ M | i < j})
  refine integrable_of_continuousOn_of_zero_outside hU (isCompact_iUnion hfc) (iUnion_subset hfs)
    ((hcontM.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg))
    fun z hz ↦ ?_
  rw [delBarCoeff_congr (w := 0) fun j _ ↦
    notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (mem_iUnion.2 ⟨M.erase j, hm⟩)]; simp

/-- **The Morrey–Kohn–Hörmander twisted identity in general degree `(0, q + 1)`.** On a linearly
ordered finite index type `ι`, for any open set `U`, `C²` weight `φ` on `U`, and compactly
supported `C²` form `f : Finset ι → (ι → ℂ) → ℂ` with supports in `U`, the weighted `L²` sum of
`‖bar∂ f‖²` (over `|M| = q + 2`) and `‖ϑ_φ f‖²` (over `|K| = q`) equals the `(0, 1)`-gradient sum
over `|I| = q + 1` plus the Levi curvature sum on `Complex.signedFormSlice f K z`. -/
theorem morrey_kohn_hormander_identity
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (q : ℕ)
    {f : Finset ι → (ι → ℂ) → ℂ} (hf : ∀ I, ContDiff ℝ 2 (f I))
    (hfc : ∀ I, HasCompactSupport (f I)) (hfs : ∀ I, tsupport (f I) ⊆ U) :
    ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
        ∫ z, ‖delBarCoeff f M z‖ ^ 2 * Real.exp (-φ z) ∂μ +
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
        ∫ z, ‖weightedDelBarAdj φ f K z‖ ^ 2 * Real.exp (-φ z) ∂μ =
    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ∑ k : ι,
        ∫ z, ‖conjWirtingerDeriv (f I) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ +
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
        ∫ z, (leviForm φ z (signedFormSlice f K z) (signedFormSlice f K z)).re *
          Real.exp (-φ z) ∂μ := by
  let ε (K : Finset ι) (j k : ι) : ℝ := (-1 : ℝ) ^ #{i ∈ K | i < j} * (-1 : ℝ) ^ #{i ∈ K | i < k}
  have hφ_exp := Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg
  have hcont_d (I : Finset ι) (k : ι) := (contDiffOn_conjWirtingerDeriv_apply hU
    (hf I).contDiffOn (m := 1) (by norm_num) (Pi.single k 1)).continuousOn
  have hint_sq (I : Finset ι) (k : ι) :
      Integrable (fun z ↦ ‖conjWirtingerDeriv (f I) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU (hfc I) (hfs I)
      (((hcont_d I k).norm.pow 2).mul hφ_exp) fun _ hz ↦ by
      simp [(notMem_tsupport_iff_eventuallyEq.1 hz).conjWirtingerDeriv_eq]
  have hint_delBar := integrable_norm_delBarCoeff_sq_exp (μ := μ) hU hφ hf hfc hfs
  have hint_mix (K : Finset ι) (j k : ι) : Integrable (fun z ↦ ε K j k *
      ((conj (conjWirtingerDeriv (f (insert j K)) z (Pi.single k 1)) *
        conjWirtingerDeriv (f (insert k K)) z (Pi.single j 1)).re * Real.exp (-φ z))) μ :=
    (integrable_of_continuousOn_of_zero_outside hU (hfc (insert j K)) (hfs (insert j K))
      ((continuous_re.comp_continuousOn ((continuous_conj.comp_continuousOn (hcont_d _ k)).mul
        (hcont_d _ j))).mul hφ_exp) fun _ hz ↦ by
        simp [(notMem_tsupport_iff_eventuallyEq.1 hz).conjWirtingerDeriv_eq]).const_mul _
  have hre_int {g : (ι → ℂ) → ℂ} (hg : Integrable (fun z ↦ g z * Real.exp (-φ z)) μ) :
      Integrable (fun z ↦ (g z).re * Real.exp (-φ z)) μ :=
    (RCLike.reCLM.integrable_comp hg).congr (.of_forall fun z ↦ by
      change (g z * (Real.exp (-φ z) : ℂ)).re = _; rw [mul_comm, re_ofReal_mul, mul_comm])
  have hibp_K (K : Finset ι) (j k : ι) :=
    integral_re_conj_twistedWirtingerDeriv_mul_twistedWirtingerDeriv (μ := μ) hU hφ
      (hf (insert j K)) (hf (insert k K)) (hfc (insert j K)) (hfs (insert j K)) j k
  have h_adj_K (K : Finset ι) : ∫ z, ‖weightedDelBarAdj φ f K z‖ ^ 2 * Real.exp (-φ z) ∂μ =
      ∫ z, ∑ j ∈ Finset.univ \ K, ∑ k ∈ Finset.univ \ K, ε K j k *
          ((conj (conjWirtingerDeriv (f (insert j K)) z (Pi.single k 1)) *
            conjWirtingerDeriv (f (insert k K)) z (Pi.single j 1)).re * Real.exp (-φ z)) ∂μ +
        ∫ z, (leviForm φ z (signedFormSlice f K z) (signedFormSlice f K z)).re *
          Real.exp (-φ z) ∂μ := by
    have hsign_re (j k : ι) (a b c : ℂ) :
        (conj ((-1 : ℂ) ^ #{i ∈ K | i < j} * a) * ((-1 : ℂ) ^ #{i ∈ K | i < k} * b) * c).re =
          ε K j k * (c * conj a * b).re := by
      rw [show conj ((-1 : ℂ) ^ #{i ∈ K | i < j} * a) * ((-1 : ℂ) ^ #{i ∈ K | i < k} * b) * c =
          (ε K j k : ℂ) * (c * conj a * b) by
        simp only [ε, map_mul, map_pow, map_neg, map_one]; push_cast; ring, re_ofReal_mul]
    have hptK (z : ι → ℂ) : ‖weightedDelBarAdj φ f K z‖ ^ 2 * Real.exp (-φ z) =
        ∑ j ∈ Finset.univ \ K, ∑ k ∈ Finset.univ \ K, ε K j k *
          ((conj (twistedWirtingerDeriv φ j (f (insert j K)) z) *
            twistedWirtingerDeriv φ k (f (insert k K)) z).re * Real.exp (-φ z)) := by
      rw [weightedDelBarAdj_def, norm_neg, norm_sum_sq_eq_sum_re, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_; rw [sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
      simpa [mul_assoc] using congrArg (· * Real.exp (-φ z)) (hsign_re j k _ _ 1)
    simp_rw [hptK]; rw [integral_finsetSum_double fun j _ k _ ↦
      (hre_int (hibp_K K j k).1).const_mul (ε K j k)]
    simp_rw [integral_const_mul, fun j k ↦ (hibp_K K j k).2.2, mul_add, ← integral_const_mul,
      sum_add_distrib, ← integral_finsetSum_double fun j _ k _ ↦ hint_mix K j k,
      ← integral_finsetSum_double fun j _ k _ ↦ (hre_int (hibp_K K j k).2.1).const_mul (ε K j k)]
    congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    rw [leviForm_pi_apply φ z (signedFormSlice f K z) (signedFormSlice f K z),
      ← sum_sdiff (Finset.subset_univ K),
      show ∑ j ∈ K, ∑ k : ι, conj (signedFormSlice f K z j) * signedFormSlice f K z k *
          leviForm φ z (Pi.single j 1) (Pi.single k 1) = 0 from
        sum_eq_zero fun j hj ↦ by simp [signedFormSlice_of_mem f z hj],
      add_zero, re_sum, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_; rw [← sum_sdiff (Finset.subset_univ K),
      show ∑ k ∈ K, conj (signedFormSlice f K z j) * signedFormSlice f K z k *
          leviForm φ z (Pi.single j 1) (Pi.single k 1) = 0 from
        sum_eq_zero fun k hk ↦ by simp [signedFormSlice_of_mem f z hk],
      add_zero, re_sum, sum_mul]
    exact sum_congr rfl fun k hk ↦ by
      rw [signedFormSlice_of_notMem f z (Finset.mem_sdiff.1 hj).2,
        signedFormSlice_of_notMem f z (Finset.mem_sdiff.1 hk).2, hsign_re]; ring
  simp_rw [h_adj_K, sum_add_distrib, ← add_assoc]; congr 1
  rw [← integral_finsetSum _ fun M _ ↦ hint_delBar M, ← integral_finsetSum _ fun K _ ↦
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_mix K j k,
    ← integral_add (integrable_finsetSum _ fun M _ ↦ hint_delBar M)
      (integrable_finsetSum _ fun K _ ↦
        integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_mix K j k),
    ← integral_finsetSum_double fun I _ k _ ↦ hint_sq I k]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  simpa only [ε, add_mul, sum_mul, mul_assoc] using
    congrArg (fun t : ℝ ↦ t * Real.exp (-φ z)) (sum_norm_delBarCoeff_sq_add_offDiag q f z)

/-- **Hörmander's weighted `L²` a priori inequality in general degree `(0, q + 1)`.** Under the
Levi lower bound `(TauCeti.leviForm φ z v v).re ≥ c(z) ∑ j, ‖v j‖²` on `U`, every compactly
supported `C²` `(0, q + 1)`-form `f` with supports in `U` satisfies the weighted `L²` bound with the
sharp `(q + 1)` degree factor. -/
theorem hormander_apriori_l2
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hc : ContinuousOn c U)
    (hlevi : ∀ z ∈ U, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    (q : ℕ) {f : Finset ι → (ι → ℂ) → ℂ} (hf : ∀ I, ContDiff ℝ 2 (f I))
    (hfc : ∀ I, HasCompactSupport (f I)) (hfs : ∀ I, tsupport (f I) ⊆ U) :
    (q + 1 : ℝ) * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
        ∫ z, c z * ‖f I z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
      ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
          ∫ z, ‖delBarCoeff f M z‖ ^ 2 * Real.exp (-φ z) ∂μ +
        ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, ‖weightedDelBarAdj φ f K z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  rw [morrey_kohn_hormander_identity hU hφ q hf hfc hfs]
  have hgrad_nn : 0 ≤ ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ∑ k : ι,
      ∫ z, ‖conjWirtingerDeriv (f I) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hφ_exp := Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg
  have hint_I (I : Finset ι) : Integrable (fun z ↦ c z * ‖f I z‖ ^ 2 * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU (hfc I) (hfs I)
      ((hc.mul (((hf I).continuous.norm.pow 2).continuousOn)).mul hφ_exp) fun _ hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hbound (K : Finset ι) := integral_mul_sum_norm_sq_le_re_leviForm (μ := μ) hU
    (isCompact_iUnion hfc) (iUnion_subset hfs) hφ hc hlevi (v := fun z ↦ signedFormSlice f K z)
    (continuous_pi fun j ↦ by
      by_cases hj : j ∈ K; · simp [signedFormSlice_of_mem f _ hj, continuous_const]
      · simp only [signedFormSlice_of_notMem f _ hj]
        exact continuous_const.mul (hf (insert j K)).continuous)
    fun z hz ↦ funext fun j ↦ by
      by_cases hj : j ∈ K; · simp [signedFormSlice_of_mem f z hj]
      · simp [signedFormSlice_of_notMem f z hj,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hz (mem_iUnion.2 ⟨insert j K, hm⟩)]
  have hslice_pt (z : ι → ℂ) :
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι), ∑ j : ι, ‖signedFormSlice f K z j‖ ^ 2 =
        (q + 1 : ℝ) * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ‖f I z‖ ^ 2 := by
    have hK (K : Finset ι) : ∑ j : ι, ‖signedFormSlice f K z j‖ ^ 2 =
        ∑ j ∈ Finset.univ \ K, ‖f (insert j K) z‖ ^ 2 := by
      rw [← sum_sdiff (Finset.subset_univ K), show ∑ j ∈ K, ‖signedFormSlice f K z j‖ ^ 2 = 0 from
        sum_eq_zero fun j hj ↦ by simp [hj], add_zero]
      exact sum_congr rfl fun _ hj ↦ by simp [(Finset.mem_sdiff.1 hj).2]
    simp_rw [hK, ← sum_powersetCard_succ_sum_mem q (fun I _ ↦ ‖f I z‖ ^ 2)]; rw [mul_sum]
    exact sum_congr rfl fun _ hI ↦ by simp [sum_const, (mem_powersetCard.1 hI).2, nsmul_eq_mul]
  have hLHS_eq : (q + 1 : ℝ) * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
        ∫ z, c z * ‖f I z‖ ^ 2 * Real.exp (-φ z) ∂μ =
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
        ∫ z, c z * (∑ j : ι, ‖signedFormSlice f K z j‖ ^ 2) * Real.exp (-φ z) ∂μ := by
    rw [← integral_finsetSum _ fun I _ ↦ hint_I I, ← integral_const_mul,
      ← integral_finsetSum _ fun K _ ↦ (hbound K).1]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hpt := congrArg (fun t : ℝ ↦ c z * t * Real.exp (-φ z)) (hslice_pt z).symm
    exact (by simp only [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring :
      _ = c z * ((q + 1 : ℝ) * ∑ I ∈ powersetCard (q + 1) Finset.univ, ‖f I z‖ ^ 2) *
        Real.exp (-φ z)).trans (hpt.trans (by simp only [mul_sum, sum_mul]))
  linarith [sum_le_sum fun K (_ : K ∈ powersetCard q Finset.univ) ↦ (hbound K).2]
end GeneralDegreeMKH

section DegreeOneSpecializations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[instance_reducible]
private def liftedLinearOrder (e : ι ≃ Fin (Fintype.card ι)) : LinearOrder ι where
  le a b := e a ≤ e b; lt a b := e a < e b
  le_refl a := le_refl (e a); le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := e.injective (le_antisymm h1 h2); le_total a b := le_total (e a) (e b)
  toDecidableLE a b := inferInstanceAs (Decidable (e a ≤ e b)); toDecidableEq := ‹DecidableEq ι›
  toDecidableLT a b := inferInstanceAs (Decidable (e a < e b))

/-- **The Morrey–Kohn–Hörmander twisted identity in degree `(0, 1)`.** For an open set `U`, a `C²`
weight `φ` on `U`, and a compactly supported `C²` family `f : ι → (ι → ℂ) → ℂ` with supports in `U`,
the weighted `L²` sum of the `(0, 2)` `bar∂`-curl energy and `‖ϑ_φ^{(1)} f‖²` equals the `(0, 1)`
gradient energy plus the Levi curvature integral. -/
theorem morrey_kohn_hormander_identity_one
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {f : ι → (ι → ℂ) → ℂ} (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) (hfs : ∀ j, tsupport (f j) ⊆ U) :
    (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ∫ z, ‖conjWirtingerDeriv (f k) z (Pi.single j 1) -
        conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ +
      ∫ z, ‖weightedDelBarAdjOne φ f z‖ ^ 2 * Real.exp (-φ z) ∂μ =
    ∑ j : ι, ∑ k : ι, ∫ z, ‖conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ +
      ∫ z, (leviForm φ z (fun j ↦ f j z) (fun j ↦ f j z)).re * Real.exp (-φ z) ∂μ := by
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  let _ : LinearOrder ι := liftedLinearOrder e
  let F : Finset ι → (ι → ℂ) → ℂ := fun I z ↦ ∑ j ∈ I, f j z
  let d (j k : ι) (z : ι → ℂ) : ℂ := conjWirtingerDeriv (f j) z (Pi.single k 1)
  have hF_c2 (I : Finset ι) : ContDiff ℝ 2 (F I) := ContDiff.sum fun j _ ↦ hf j
  have hF_sub (I : Finset ι) : Function.support (F I) ⊆ ⋃ j, tsupport (f j) := fun z hz ↦
    by_contra fun hzI ↦ hz (sum_eq_zero fun j _ ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hzI (mem_iUnion.2 ⟨j, hm⟩))
  have hF_cpt (I : Finset ι) : HasCompactSupport (F I) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion hfc) (hF_sub I)
  have hF_ts (I : Finset ι) : tsupport (F I) ⊆ U :=
    (closure_minimal (hF_sub I) (isCompact_iUnion hfc).isClosed).trans (iUnion_subset hfs)
  have hid := morrey_kohn_hormander_identity (μ := μ) hU hφ 0 hF_c2 hF_cpt hF_ts
  have hφ_exp := Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg
  have hcont_d (j k : ι) : ContinuousOn (d j k) U :=
    (contDiffOn_conjWirtingerDeriv_apply hU (hf j).contDiffOn (m := 1)
      (by norm_num) (Pi.single k 1)).continuousOn
  have hint_curl (j k : ι) : Integrable (fun z ↦ ‖d k j z - d j k z‖ ^ 2 * Real.exp (-φ z)) μ :=
    integrable_of_continuousOn_of_zero_outside hU ((hfc k).union (hfc j))
      (union_subset (hfs k) (hfs j)) ((((hcont_d k j).sub (hcont_d j k)).norm.pow 2).mul hφ_exp)
      fun _ hz ↦ by
      simp [d, (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (Or.inl h)).conjWirtingerDeriv_eq,
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (Or.inr h)).conjWirtingerDeriv_eq]
  have hF_sing (j : ι) : F {j} = f j := by ext; simp [F]
  have hcurl_pt (z : ι → ℂ) : ∑ M ∈ powersetCard 2 (Finset.univ : Finset ι),
        ‖delBarCoeff F M z‖ ^ 2 = (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ‖d k j z - d j k z‖ ^ 2 := by
    have h0 := sum_norm_delBarCoeff_sq_add_offDiag 0 F z
    simp only [zero_add, powersetCard_zero, sum_singleton, Finset.sdiff_empty, filter_empty,
      Finset.card_empty, pow_zero, one_mul, Finset.insert_eq, Finset.union_empty, hF_sing,
      powersetCard_one, sum_map, Function.Embedding.coeFn_mk] at h0
    have hhalf (a b : ℂ) :
        (2 : ℝ)⁻¹ * ‖a - b‖ ^ 2 = (2 : ℝ)⁻¹ * ‖a‖ ^ 2 + (2 : ℝ)⁻¹ * ‖b‖ ^ 2 - (conj b * a).re := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub]
      simp only [normSq_apply, mul_re, conj_re, conj_im]; ring
    have hcurl : (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ‖d k j z - d j k z‖ ^ 2 =
        ∑ j : ι, ∑ k : ι, ‖d j k z‖ ^ 2 - ∑ j : ι, ∑ k : ι, (conj (d j k z) * d k j z).re := by
      simp_rw [mul_sum, hhalf, sum_sub_distrib, sum_add_distrib]
      rw [Finset.sum_comm (f := fun j k ↦ (2 : ℝ)⁻¹ * ‖d k j z‖ ^ 2), ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun _ _ ↦ ?_
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    dsimp only [d] at hcurl; linarith
  have h1 : ∑ M ∈ powersetCard 2 (Finset.univ : Finset ι),
        ∫ z, ‖delBarCoeff F M z‖ ^ 2 * Real.exp (-φ z) ∂μ =
      (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ∫ z, ‖d k j z - d j k z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    rw [← integral_finsetSum _ fun M _ ↦
        integrable_norm_delBarCoeff_sq_exp (μ := μ) hU hφ hF_c2 hF_cpt hF_ts M,
      ← integral_finsetSum_double fun j _ k _ ↦ hint_curl j k, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    rw [← sum_mul, hcurl_pt z]; simp only [mul_assoc, sum_mul]
  have hF_slice (z : ι → ℂ) : signedFormSlice F ∅ z = fun j ↦ f j z := by
    ext j; simp [F]
  simpa only [zero_add, h1, d, powersetCard_zero, sum_singleton, powersetCard_one, sum_map,
    Function.Embedding.coeFn_mk, weightedDelBarAdj_empty_eq_weightedDelBarAdjOne,
    hF_sing, hF_slice] using hid

/-- **Hörmander's weighted `L²` a priori inequality in degree `(0, 1)`.** If the Levi diagonal of
`φ` is bounded below on `U` by `c(z) ∑ j, ‖v j‖ ^ 2` for continuous `c` on `U`, then
`∫ c(z) (∑ j, ‖f_j(z)‖²) e^{-φ(z)} dμ` is controlled by the weighted `(0, 2)` curl plus
`‖ϑ_φ^{(1)} f‖²` for every compactly supported `C²` family `f` with supports in `U`. -/
theorem hormander_apriori_l2_one
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hc : ContinuousOn c U)
    (hlevi : ∀ z ∈ U, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) (hfs : ∀ j, tsupport (f j) ⊆ U) :
    ∫ z, c z * (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
      (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ∫ z, ‖conjWirtingerDeriv (f k) z (Pi.single j 1) -
          conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ +
        ∫ z, ‖weightedDelBarAdjOne φ f z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  rw [morrey_kohn_hormander_identity_one hU hφ hf hfc hfs]
  have hgrad_nn : 0 ≤ ∑ j : ι, ∑ k : ι,
      ∫ z, ‖conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  linarith [(integral_mul_sum_norm_sq_le_re_leviForm (μ := μ) hU
    (isCompact_iUnion hfc) (iUnion_subset hfs) hφ hc hlevi
    (continuous_pi fun j ↦ (hf j).continuous) fun z hz ↦
      funext fun j ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (mem_iUnion.2 ⟨j, hm⟩)).2]
end DegreeOneSpecializations

section WitnessesAndFlatFailure
variable {ι : Type*} [Fintype ι]

/-- Non-vacuity witness for Hörmander's weighted `L²` a priori inequality: the Bargmann–Fock weight
`φ(z) = ∑ j, ‖z j‖²` on `ι → ℂ` is `C²` and satisfies the strict Levi lower bound with `c = 1`. -/
theorem exists_leviForm_coercive_sum_norm_sq :
    ∃ φ c : (ι → ℂ) → ℝ, ContDiff ℝ 2 φ ∧ Continuous c ∧ (∀ z, 0 < c z) ∧
      ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re := by
  refine ⟨fun z ↦ ∑ j : ι, ‖z j‖ ^ 2, fun _ ↦ 1,
    ContDiff.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j),
    continuous_const, fun _ ↦ one_pos, fun z v ↦ ?_⟩
  have hc2 : ∀ j ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ ‖y j‖ ^ 2) z := fun j _ ↦
    ((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j)).contDiffAt
  have hsum : leviForm (fun y : ι → ℂ ↦ ∑ j : ι, ‖y j‖ ^ 2) z v v = ∑ j : ι, conj (v j) * v j := by
    rw [show (fun y : ι → ℂ ↦ ∑ j : ι, ‖y j‖ ^ 2) = ∑ j : ι, fun y : ι → ℂ ↦ ‖y j‖ ^ 2 by ext; simp,
      leviForm_sum Finset.univ hc2]; simp only [LinearMap.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    let pj : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j
    change leviForm ((fun ζ : ℂ ↦ ‖ζ‖ ^ 2) ∘ pj) z v v = _
    rw [leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt (pj.contDiff (n := 2)).contDiffAt,
      pj.fderiv, leviForm_norm_sq]; simp [pj, mul_comm, mul_conj, normSq_eq_norm_sq]
  rw [hsum, one_mul, re_sum]
  exact le_of_eq (sum_congr rfl fun _ _ ↦ by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_re]).symm

variable [DecidableEq ι]

/-- **Failure of global `L²` coercivity for the flat weight `φ = 0`.** On `ι → ℂ` for nonempty
finite `ι`, no constant `c₀ > 0` bounds `c₀ ∑ j, ∫ ‖f_j‖² dμ` by the unweighted `(0, 2)` curl plus
`‖ϑ_0^{(1)} f‖²` across all compactly supported `C^∞` `(0, 1)`-forms `f`. -/
theorem not_exists_pos_l2_coercive_zero_weight
    [Nonempty ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ f : ι → (ι → ℂ) → ℂ,
      (∀ j, ContDiff ℝ ∞ (f j)) → (∀ j, HasCompactSupport (f j)) →
        c₀ * ∑ j : ι, ∫ z, ‖f j z‖ ^ 2 ∂μ ≤
          (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ∫ z, ‖conjWirtingerDeriv (f k) z (Pi.single j 1) -
              conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 ∂μ +
          ∫ z, ‖weightedDelBarAdjOne 0 f z‖ ^ 2 ∂μ := by
  rintro ⟨c₀, hc₀, hcoer⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let d := Module.finrank ℝ (ι → ℂ)
  obtain ⟨χR, hχR_smooth, -, hχR_one, hχR_cpt, -⟩ :=
    (isCompact_singleton (x := (0 : ι → ℂ))).exists_contDiff_cutoff isOpen_univ (Set.subset_univ _)
  let χ : (ι → ℂ) → ℂ := fun z ↦ (χR z : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp hχR_smooth
  have hχ_cpt : HasCompactSupport χ := hχR_cpt.comp_left ofReal_zero
  let g : ι → (ι → ℂ) → ℂ := fun j z ↦ if j = j₀ then χ z else 0
  have hg_smooth (j : ι) : ContDiff ℝ ∞ (g j) := by
    by_cases hj : j = j₀ <;> simp [g, hj, hχ_smooth, contDiff_const]
  have hg_cpt (j : ι) : HasCompactSupport (g j) := by
    by_cases hj : j = j₀; · simpa [g, hj] using hχ_cpt
    · rw [show g j = 0 by ext; simp [g, hj]]; exact HasCompactSupport.zero
  have hχ0 : χ 0 = 1 := by
    have h1 : χR 0 = 1 := interior_subset (hχR_one (Set.mem_singleton 0)); simp [χ, h1]
  have hχ2_cpt := hχ_cpt.norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hpos_χ : 0 < ∫ z, ‖χ z‖ ^ 2 ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hχ_smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport hχ2_cpt)).2
      (IsOpen.measure_pos μ (hχ_smooth.continuous.norm.pow 2).isOpen_support ⟨0, by simp [hχ0]⟩)
  have hd_smul {h : (ι → ℂ) → ℂ} (hh : Differentiable ℝ h) (R : ℝ) (z v : ι → ℂ) :
      fderiv ℝ (fun y ↦ h (R⁻¹ • y)) z v = R⁻¹ • fderiv ℝ h (R⁻¹ • z) v := by
    have hd : HasFDerivAt (fun y ↦ h (R⁻¹ • y)) _ z :=
      (hh (R⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R⁻¹)
    simp [hd.fderiv]
  let A : ℝ := ∫ z, ‖χ z‖ ^ 2 ∂μ
  let B : ℝ := (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, ∫ z, ‖conjWirtingerDeriv (g k) z (Pi.single j 1) -
      conjWirtingerDeriv (g j) z (Pi.single k 1)‖ ^ 2 ∂μ +
    ∫ z, ‖weightedDelBarAdjOne 0 g z‖ ^ 2 ∂μ
  have h_scale (R : ℝ) (hR : 0 < R) : c₀ * A * R ^ 2 ≤ B := by
    let fR : ι → (ι → ℂ) → ℂ := fun j z ↦ g j (R⁻¹ • z)
    have h_ineq := hcoer fR (fun j ↦ (hg_smooth j).comp (contDiff_id.const_smul R⁻¹))
      fun j ↦ (hg_cpt j).comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
    have hLHS : ∑ j : ι, ∫ z, ‖fR j z‖ ^ 2 ∂μ = R ^ d * A := by
      rw [sum_eq_single j₀ (fun j _ hj ↦ by simp [fR, g, hj])
        (fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀)]; simp only [fR, g, ↓reduceIte]
      rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun z ↦ ‖χ z‖ ^ 2) hR.le, smul_eq_mul]
    have hscale_sq {P Q : (ι → ℂ) → ℂ} (hPQ : ∀ z, P z = R⁻¹ • Q (R⁻¹ • z)) :
        ∫ z, ‖P z‖ ^ 2 ∂μ = R ^ d * R⁻¹ ^ 2 * ∫ z, ‖Q z‖ ^ 2 ∂μ := by
      simp_rw [hPQ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), mul_pow]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ (fun y ↦ ‖Q y‖ ^ 2) hR.le,
        smul_eq_mul]; ring
    have hRHS1 (j k : ι) := hscale_sq
      (P := fun z ↦ conjWirtingerDeriv (fR k) z (Pi.single j 1) -
        conjWirtingerDeriv (fR j) z (Pi.single k 1))
      (Q := fun y ↦ conjWirtingerDeriv (g k) y (Pi.single j 1) -
        conjWirtingerDeriv (g j) y (Pi.single k 1)) fun z ↦ by
      simp only [fR, conjWirtingerDeriv_apply,
        hd_smul ((hg_smooth k).differentiable (by simp)) R z,
        hd_smul ((hg_smooth j).differentiable (by simp)) R z,
        smul_comm I R⁻¹, ← smul_add, smul_comm (2 : ℂ)⁻¹ R⁻¹, smul_sub]
    have hRHS2 := hscale_sq (P := weightedDelBarAdjOne 0 fR) (Q := weightedDelBarAdjOne 0 g)
      fun z ↦ by
        simp only [weightedDelBarAdjOne_def, twistedWirtingerDeriv_zero_weight, smul_neg, smul_sum]
        exact congrArg Neg.neg (sum_congr rfl fun j _ ↦ by
          simp only [fR, wirtingerDeriv_apply, hd_smul ((hg_smooth j).differentiable (by simp)) R z,
            smul_comm I R⁻¹, ← smul_sub, smul_comm (2 : ℂ)⁻¹ R⁻¹])
    rw [hLHS] at h_ineq; simp_rw [hRHS1, hRHS2] at h_ineq
    rw [show (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι, (R ^ d * R⁻¹ ^ 2 *
          ∫ z, ‖conjWirtingerDeriv (g k) z (Pi.single j 1) -
            conjWirtingerDeriv (g j) z (Pi.single k 1)‖ ^ 2 ∂μ) +
        R ^ d * R⁻¹ ^ 2 * ∫ z, ‖weightedDelBarAdjOne 0 g z‖ ^ 2 ∂μ = R ^ d * R⁻¹ ^ 2 * B by
      simp only [B]; simp_rw [← mul_sum]; ring] at h_ineq
    have h_div : c₀ * A ≤ R⁻¹ ^ 2 * B := by nlinarith [pow_pos hR d]
    calc c₀ * A * R ^ 2 ≤ (R⁻¹ ^ 2 * B) * R ^ 2 := mul_le_mul_of_nonneg_right h_div (sq_nonneg R)
      _ = B * (R⁻¹ * R) ^ 2 := by ring
      _ = B := by rw [inv_mul_cancel₀ hR.ne', one_pow, mul_one]
  have hcA : 0 < c₀ * A := mul_pos hc₀ hpos_χ
  let R₀ : ℝ := max 1 (Real.sqrt (max 0 B / (c₀ * A)) + 1)
  have hsq : max 0 B / (c₀ * A) < R₀ ^ 2 :=
    (Real.sq_sqrt (div_nonneg (le_max_left _ _) hcA.le)).symm.trans_lt
      (pow_lt_pow_left₀ (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
        (Real.sqrt_nonneg _) two_ne_zero)
  linarith [h_scale R₀ (lt_of_lt_of_le one_pos (le_max_left _ _)),
    le_max_right 0 B, (div_lt_iff₀ hcA).1 hsq]
end WitnessesAndFlatFailure

end Complex
