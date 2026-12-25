/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar.Density

/-!
# The distance of the surface near the ends (blueprint M04, steps 2 and 4)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The ratio lemma: rescaling by `s` close to `1` changes `artanh` by a factor close to `1`,
uniformly on `[0, T]`. -/
private theorem artanh_div_le {t T s : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hTs : T < s) (hs : s < 1) :
    Real.artanh (t / s) ≤ (1 + (1 / s - 1) / (1 - T ^ 2 / s ^ 2)) * Real.artanh t := by
  have hs0 : 0 < s := by linarith
  have ht1 : t < 1 := by linarith
  have : 0 ≤ T := ht.trans htT
  set x := t / s with hx
  have htx : t ≤ x := by
    rw [hx, le_div_iff₀ hs0]
    exact mul_le_of_le_one_right ht hs.le
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hs0]
    linarith
  have : 0 ≤ x := ht.trans htx
  have hxt : 0 < 1 - t * x := by nlinarith
  have htt : 0 < 1 - t ^ 2 := by nlinarith
  have hxx : 0 < 1 - x ^ 2 := by nlinarith
  have hsub : Real.artanh x - Real.artanh t = Real.artanh ((x - t) / (1 - t * x)) := by
    have h1 := hyperbolicDist_radial ht htx hx1 (u := 1) norm_one
    rw [mul_one, mul_one] at h1
    rw [← h1, hyperbolicDist_def, pseudoHyperbolicExpr_eq_norm_div_norm]
    have e1 : (t : ℂ) - x = ((t - x : ℝ) : ℂ) := by push_cast; ring
    have e2 : 1 - conj (x : ℂ) * t = ((1 - t * x : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]; push_cast; ring
    rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.2 htx),
      Real.norm_of_nonneg hxt.le, neg_sub]
  set y := (x - t) / (1 - t * x) with hy
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.2 htx) hxt.le
  have hy1 : y < 1 := by
    rw [hy, div_lt_one hxt]
    nlinarith
  have h2 : y / (1 - y ^ 2) ≤ (x - t) / (1 - x ^ 2) := by
    have h3 : 1 - y ^ 2 = (1 - x ^ 2) * (1 - t ^ 2) / (1 - t * x) ^ 2 := by
      rw [hy, div_pow, one_sub_div (pow_ne_zero 2 hxt.ne')]
      congr 1
      ring
    have h4 : y / (1 - y ^ 2) = (x - t) / (1 - x ^ 2) * ((1 - t * x) / (1 - t ^ 2)) := by
      rw [h3, hy]
      field_simp
    rw [h4]
    refine mul_le_of_le_one_right (div_nonneg (sub_nonneg.2 htx) hxx.le) ?_
    rw [div_le_one htt]
    nlinarith
  have hsT : 0 < 1 - T ^ 2 / s ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have h5 : (x - t) / (1 - x ^ 2) ≤ t * (1 / s - 1) / (1 - T ^ 2 / s ^ 2) := by
    have h6 : x - t = t * (1 / s - 1) := by
      rw [hx]
      ring
    have h7 : 0 ≤ t * (1 / s - 1) := h6 ▸ sub_nonneg.2 htx
    rw [h6]
    refine div_le_div_of_nonneg_left h7 hsT ?_
    have h8 : x ^ 2 ≤ T ^ 2 / s ^ 2 := by
      rw [hx, div_pow]
      gcongr
    linarith
  have h9 : t ≤ Real.artanh t := Real.self_le_artanh ht ht1
  have h10 : 0 ≤ (1 / s - 1) / (1 - T ^ 2 / s ^ 2) := by
    refine div_nonneg (sub_nonneg.2 ?_) hsT.le
    rw [le_div_iff₀ hs0]
    linarith
  have h11 : Real.artanh y ≤ t * ((1 / s - 1) / (1 - T ^ 2 / s ^ 2)) := by
    rw [← mul_div_assoc]
    exact (Real.artanh_le_self_div_one_sub_sq hy0 hy1).trans (h2.trans h5)
  have h12 := mul_le_mul_of_nonneg_right h9 h10
  linarith

/-- There is a radius `s ∈ (T, 1)` for which the factor of the ratio lemma is at most
`1 + ε`. -/
private theorem exists_ratio_radius {T ε : ℝ} (hT : -1 < T) (hT1 : T < 1) (hε : 0 < ε) :
    ∃ s, T < s ∧ (1 / s - 1) / (1 - T ^ 2 / s ^ 2) < ε ∧ s < 1 := by
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), T < s ∧ (1 / s - 1) / (1 - T ^ 2 / s ^ 2) < ε := by
    have hTsq : T ^ 2 < 1 := by nlinarith
    have hden : (1 : ℝ) - T ^ 2 / 1 ^ 2 ≠ 0 := by
      rw [one_pow, div_one]
      exact (sub_pos.2 hTsq).ne'
    have h1 : ContinuousAt (fun s : ℝ ↦ (1 / s - 1) / (1 - T ^ 2 / s ^ 2)) 1 := by
      refine ContinuousAt.div ?_ ?_ hden
      · exact (continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const
      · exact continuousAt_const.sub
          (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num))
    have h2 : (fun s : ℝ ↦ (1 / s - 1) / (1 - T ^ 2 / s ^ 2)) 1 < ε := by
      simpa using hε
    exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hT1)).and
      (eventually_nhdsWithin_of_eventually_nhds (h1.eventually_lt_const h2))
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨s, h1, h2, h3⟩

/-- A holomorphic self-map of the disc sending `0` to `a` and the pseudohyperbolic distance of
`a` and `b` to `b`. -/
private theorem exists_disc_map {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ m : ℂ → ℂ, DifferentiableOn ℂ m (ball 0 1) ∧ MapsTo m (ball 0 1) (ball 0 1) ∧
      m 0 = a ∧ m (pseudoHyperbolicExpr a b) = b := by
  set p := pseudoHyperbolicExpr a b with hp
  set c := discInvolution a b with hcdef
  have hcp : ‖c‖ = p := by rw [hp, pseudoHyperbolicExpr_comm, hcdef, norm_discInvolution]
  obtain ⟨u, hu, huc⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (p : ℂ) * u = c := by
    rcases eq_or_ne c 0 with h | h
    · refine ⟨1, norm_one, ?_⟩
      rw [← hcp, h]
      simp
    · have h' : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      refine ⟨c / ‖c‖, ?_, by rw [← hcp, mul_div_cancel₀ c h']⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  have humaps : MapsTo (fun w : ℂ ↦ u * w) (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [norm_mul, hu, one_mul]
  refine ⟨fun w ↦ discInvolution a (u * w),
    (differentiableOn_discInvolution ha).comp (differentiableOn_id.const_mul _) humaps,
    (mapsTo_discInvolution ha).comp humaps, by simp, ?_⟩
  simp only
  rw [mul_comm, huc, hcdef, discInvolution_discInvolution ha hb.le]

/-- The pseudohyperbolic distance, as the quotient used in the definition of `discDist`. -/
private theorem norm_sub_div_eq_pseudoHyperbolicExpr (a b : ℂ) :
    ‖a - b‖ / ‖1 - conj a * b‖ = pseudoHyperbolicExpr a b := by
  rw [pseudoHyperbolicExpr_comm, pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)

variable (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- The first half of the comparison of distances: a short step from a point close to the circle
is not much shorter than the step in the disc. -/
private theorem FiniteSurface.collar_step (i : Fin S.numEnds) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y, x ∈ (S.collar i).source → x ∈ S.carrier →
      1 - ‖S.collar i x‖ ^ 2 < δ → discDist S.carrier x y < ENNReal.ofReal R →
      y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
        ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε) * discDist S.carrier x y := by
  set T := Real.tanh (R / 2) with hT
  have hT1 : T < 1 := Real.tanh_lt_one _
  obtain ⟨s, hTs, hsε, hs1⟩ := exists_ratio_radius (T := T) (Real.neg_one_lt_tanh _) hT1 hε
  have hT0 : 0 ≤ T := by
    rw [hT, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  have hs0 : 0 < s := hT0.trans_lt hTs
  obtain ⟨B, -, δ, hδ, hloc⟩ := S.localize hH i hs1
  refine ⟨δ, hδ, fun x y hxs _ hxQ hxy ↦ ?_⟩
  -- the bound for one disc whose length is smaller than `R`
  have main : ∀ f, IsDisc S.carrier f → ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1,
      f a = x → f b = y → 2 * Real.artanh (pseudoHyperbolicExpr a b) < R →
      y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
        2 * hyperbolicDist (S.collar i x) (S.collar i y)
          ≤ (1 + ε) * (2 * Real.artanh (pseudoHyperbolicExpr a b)) := by
    intro f hf a ha b hb hfa hfb hab
    set p := pseudoHyperbolicExpr a b
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
    have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
    have hp0 : 0 ≤ p := pseudoHyperbolicExpr_nonneg a b
    have hp1 : p < 1 := pseudoHyperbolicExpr_lt_one_of_mem_ball ha hb
    have hpT : p < T := by
      have h1 : Real.tanh (Real.artanh p) < Real.tanh (R / 2) :=
        Real.tanh_strictMono (by linarith)
      rwa [Real.tanh_artanh ⟨by linarith, hp1⟩] at h1
    -- a disc from `x` with `g p = y`
    obtain ⟨m, hmd, hmm, hm0, hmp⟩ := exists_disc_map ha1 hb1
    set g := f ∘ m
    have hgd : IsDisc S.carrier g := hf.comp hmd hmm
    have hg0 : g 0 = x := by rw [← hfa, ← hm0]; rfl
    have hgp : g p = y := by rw [← hfb, ← hmp]; rfl
    have hsrc : ∀ w ∈ ball (0 : ℂ) 1, g ((s : ℂ) * w) ∈ (S.collar i).source := fun w hw ↦ by
      refine (hloc g hgd (hg0 ▸ hxs) (hg0.symm ▸ hxQ) _ ?_).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact mul_le_of_le_one_right hs0.le (mem_ball_zero_iff.1 hw).le
    obtain ⟨hd, hmt⟩ := S.rescaled_disc hgd hs0.le hs1.le hsrc
    have hps : p / s < 1 := (div_lt_one hs0).2 (hpT.trans hTs)
    have hpsm : ((p / s : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsps : (s : ℂ) * ((p / s : ℝ) : ℂ) = p := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ p hs0.ne']
    have hsp := hyperbolicDist_map_le hd hmt (mem_ball_self one_pos) hpsm
    rw [mul_zero, hsps, hg0, hgp, hyperbolicDist_comm 0, hyperbolicDist_zero_right,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hsp
    have hys : y ∈ (S.collar i).source := by
      have h := hsrc _ hpsm
      rwa [hsps, hgp] at h
    refine ⟨hys, hfb ▸ hf.2 hb, ?_⟩
    have h1 := artanh_div_le hp0 hpT.le hTs hs1
    have h2 : 0 ≤ Real.artanh p := Real.artanh_nonneg hp0
    have h3 := mul_le_mul_of_nonneg_right hsε.le h2
    nlinarith
  have hdisc : ∀ d, discDist S.carrier x y < d → d ≤ ENNReal.ofReal R →
      y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
        ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε) * d := by
    intro d hd hdR
    simp only [discDist, iInf_lt_iff] at hd
    obtain ⟨f, hf, a, ha, b, hb, hfa, hfb, hlt⟩ := hd
    rw [norm_sub_div_eq_pseudoHyperbolicExpr] at hlt
    have hab := (ENNReal.ofReal_lt_ofReal_iff hR).1 (hlt.trans_le hdR)
    obtain ⟨h1, h2, h3⟩ := main f hf a ha b hb hfa hfb hab
    refine ⟨h1, h2, ?_⟩
    calc _ ≤ ENNReal.ofReal ((1 + ε) * (2 * Real.artanh (pseudoHyperbolicExpr a b))) :=
          ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (1 + ε)
          * ENNReal.ofReal (2 * Real.artanh (pseudoHyperbolicExpr a b)) :=
        ENNReal.ofReal_mul (by linarith)
      _ ≤ _ := by gcongr
  obtain ⟨h1, h2, -⟩ := hdisc _ hxy le_rfl
  refine ⟨h1, h2, ?_⟩
  have h0 : ENNReal.ofReal (1 + ε) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  rw [mul_comm (ENNReal.ofReal (1 + ε)),
    ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt_imp_ge_of_dense fun d hd ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm d]
  exact (hdisc (min d (ENNReal.ofReal R)) (lt_min hd hxy) (min_le_right _ _)).2.2.trans
    (by gcongr; exact min_le_left _ _)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH in
/-- The first half of the comparison along chains of discs: the distance of the disc is at most
`1 + ε` times the distance of the surface. -/
private theorem FiniteSurface.collar_chain (i : Fin S.numEnds) {R ε δ : ℝ} (hR : 0 < R)
    (hε : 0 < ε)
    (hstep : ∀ x y, x ∈ (S.collar i).source → x ∈ S.carrier →
      1 - ‖S.collar i x‖ ^ 2 < δ → discDist S.carrier x y < ENNReal.ofReal R →
      y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
        ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε) * discDist S.carrier x y)
    {x y : X} (hxs : x ∈ (S.collar i).source) (hxS : x ∈ S.carrier)
    (hQ : ∀ ζ : ℂ, ‖ζ‖ < 1 → 2 * hyperbolicDist (S.collar i x) ζ ≤ (1 + ε) * R →
      1 - ‖ζ‖ ^ 2 < δ)
    (hy : hypEDist S.carrier x y < ENNReal.ofReal R) :
    y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
      ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
        ≤ ENNReal.ofReal (1 + ε) * hypEDist S.carrier x y := by
  set ζx := S.collar i x with hζx
  have hζ1 : ‖ζx‖ < 1 := FiniteSurface.norm_lt_of_mem_carrier hxs hxS
  -- the estimate along a chain of discs
  have chain : ∀ (n : ℕ) (z : ℕ → X), z 0 = x →
      (∑ j ∈ Finset.range n, discDist S.carrier (z j) (z (j + 1))) < ENNReal.ofReal R →
      ∀ k ≤ n, z k ∈ (S.collar i).source ∧ z k ∈ S.carrier ∧
        ENNReal.ofReal (2 * hyperbolicDist ζx (S.collar i (z k)))
          ≤ ENNReal.ofReal (1 + ε)
            * ∑ j ∈ Finset.range k, discDist S.carrier (z j) (z (j + 1)) := by
    intro n z hz0 hsum k
    induction k with
    | zero =>
      intro _
      rw [hz0]
      refine ⟨hxs, hxS, ?_⟩
      rw [← hζx, hyperbolicDist_self]
      simp
    | succ k ih =>
      intro hk
      obtain ⟨hzs, hzS, hzd⟩ := ih (by omega)
      have hsub : ∑ j ∈ Finset.range (k + 1), discDist S.carrier (z j) (z (j + 1))
          < ENNReal.ofReal R :=
        (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans_lt hsum
      rw [Finset.sum_range_succ] at hsub ⊢
      have hzQ : 1 - ‖S.collar i (z k)‖ ^ 2 < δ := by
        have hz1 := FiniteSurface.norm_lt_of_mem_carrier hzs hzS
        refine hQ _ hz1 ?_
        have h1 : ENNReal.ofReal (2 * hyperbolicDist ζx (S.collar i (z k)))
            ≤ ENNReal.ofReal ((1 + ε) * R) := by
          rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 + ε by linarith)]
          refine hzd.trans ?_
          gcongr
          exact (le_self_add.trans_lt hsub).le
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
      obtain ⟨h1, h2, h3⟩ := hstep (z k) (z (k + 1)) hzs hzS hzQ
        (le_add_self.trans_lt hsub)
      refine ⟨h1, h2, ?_⟩
      have htri := hyperbolicDist_triangle (z := ζx) (w := S.collar i (z (k + 1)))
        (u := S.collar i (z k)) (mem_ball_zero_iff.2 hζ1)
        (mem_ball_zero_iff.2 (FiniteSurface.norm_lt_of_mem_carrier h1 h2))
        (mem_ball_zero_iff.2 (FiniteSurface.norm_lt_of_mem_carrier hzs hzS))
      calc _ ≤ ENNReal.ofReal (2 * hyperbolicDist ζx (S.collar i (z k))
            + 2 * hyperbolicDist (S.collar i (z k)) (S.collar i (z (k + 1)))) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := ENNReal.ofReal_add_le
        _ ≤ _ := by
            rw [mul_add]
            exact add_le_add hzd h3
  have fin : ∀ (n : ℕ) (z : ℕ → X), z 0 = x → z n = y →
      (∑ j ∈ Finset.range n, discDist S.carrier (z j) (z (j + 1))) < ENNReal.ofReal R →
      y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
        ENNReal.ofReal (2 * hyperbolicDist ζx (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε)
            * ∑ j ∈ Finset.range n, discDist S.carrier (z j) (z (j + 1)) := by
    intro n z hz0 hzn hsum
    exact hzn ▸ chain n z hz0 hsum n le_rfl
  have hchain : ∀ d, hypEDist S.carrier x y < d → d ≤ ENNReal.ofReal R →
      y ∈ (S.collar i).source ∧ y ∈ S.carrier ∧
        ENNReal.ofReal (2 * hyperbolicDist ζx (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε) * d := by
    intro d hd hdR
    simp only [hypEDist, iInf_lt_iff] at hd
    obtain ⟨n, z, hz0, hzn, hsum⟩ := hd
    obtain ⟨h1, h2, h3⟩ := fin n z hz0 hzn (hsum.trans_le hdR)
    exact ⟨h1, h2, h3.trans (by gcongr)⟩
  obtain ⟨hys, hyS, -⟩ := hchain _ hy le_rfl
  refine ⟨hys, hyS, ?_⟩
  have h0 : ENNReal.ofReal (1 + ε) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  rw [mul_comm (ENNReal.ofReal (1 + ε)),
  ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt_imp_ge_of_dense fun d hd ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
  mul_comm d]
  exact (hchain (min d (ENNReal.ofReal R)) (lt_min hd hy) (min_le_right _ _)).2.2.trans
    (by gcongr; exact min_le_left _ _)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] S hc hH in
/-- Two points of the disc at distance at most `s / 2` have pseudo-hyperbolic expression at most
`tanh (s / 2)`. -/
private theorem pseudoHyperbolicExpr_le_tanh {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) {s : ℝ}
    (h : hyperbolicDist a ζ ≤ s / 2) : pseudoHyperbolicExpr a ζ ≤ Real.tanh (s / 2) := by
  have h1 : Real.tanh (Real.artanh (pseudoHyperbolicExpr a ζ)) ≤ Real.tanh (s / 2) := by
    refine Real.tanh_strictMono.monotone ?_
    rwa [← hyperbolicDist_def]
  rwa [Real.tanh_artanh (pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one ha hζ)] at h1

omit hc hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The distance from a point deep in a collar to the point with coordinate `ζ` is at most the
length of the radius of a suitable disc of the collar. -/
private theorem FiniteSurface.hypEDist_collar_symm_le (i : Fin S.numEnds) {x : X}
    (hx : x ∈ (S.collar i).source) (hζ1 : ‖S.collar i x‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hpr : pseudoHyperbolicExpr (S.collar i x) ζ < r)
    (hdeep : (1 + r) / (1 - r) * (1 - ‖S.collar i x‖ ^ 2) < 1 - S.inner i ^ 2) :
    hypEDist S.carrier x ((S.collar i).symm ζ)
      ≤ ENNReal.ofReal (2 * Real.artanh (pseudoHyperbolicExpr (S.collar i x) ζ / r)) := by
  have hi0 := S.inner_pos i
  set ζx := S.collar i x with hζx
  set p := pseudoHyperbolicExpr ζx ζ with hp
  have hp0 : 0 ≤ p := pseudoHyperbolicExpr_nonneg _ _
  -- a disc from `x` to the point with coordinate `ζ`
  obtain ⟨m', hm'd, hm'm, hm'0, hm'p⟩ := exists_disc_map hζ1 hζ
  rw [← hp] at hm'p
  set M : ℂ → ℂ := fun w ↦ m' ((r : ℂ) * w) with hM
  have hrmaps := mapsTo_ofReal_mul_ball hr0.le hr1.le
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    hm'd.comp (differentiableOn_id.const_mul _) hrmaps
  have hMmem : ∀ w ∈ ball (0 : ℂ) 1, S.inner i < ‖M w‖ ∧ ‖M w‖ < 1 := fun w hw ↦ by
    have hz : (r : ℂ) * w ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.1 hw).le
    -- the image lies close to `ζx`, by Schwarz-Pick
    have hz1 : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := hrmaps hw
    have hsp := pseudoHyperbolicExpr_map_le hm'd hm'm hz1 (mem_ball_self one_pos)
    rw [hm'0, pseudoHyperbolicExpr_zero_right] at hsp
    have hlt : ‖M w‖ < 1 := mem_ball_zero_iff.1 (hm'm hz1)
    have h4 := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le hζ1 hlt hr1
      (hsp.trans (mem_closedBall_zero_iff.1 hz))
    change 1 - ‖M w‖ ^ 2 ≤ _ at h4
    refine ⟨?_, hlt⟩
    nlinarith [norm_nonneg (M w)]
  set f := (S.collar i).symm ∘ M with hf
  have hfd : IsDisc S.carrier f := S.isDisc_symm_comp i hMd hMmem
  have hf0 : f 0 = x := by simp [hf, hM, hm'0, hζx, (S.collar i).left_inv hx]
  have hpr1 : p / r < 1 := (div_lt_one hr0).2 hpr
  have hprm : ((p / r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfp : f ((p / r : ℝ) : ℂ) = (S.collar i).symm ζ := by
    have h1 : (r : ℂ) * ((p / r : ℝ) : ℂ) = p := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ p hr0.ne']
    rw [hf, Function.comp_apply, hM]
    simp only
    rw [h1, hm'p]
  have hdist : discDist S.carrier x ((S.collar i).symm ζ)
      ≤ ENNReal.ofReal (2 * Real.artanh (p / r)) := by
    refine (iInf₂_le f hfd).trans <| (iInf₂_le 0 (mem_ball_self one_pos)).trans <|
      (iInf₂_le _ hprm).trans <| (iInf₂_le hf0 hfp).trans_eq ?_
    rw [norm_sub_div_eq_pseudoHyperbolicExpr, pseudoHyperbolicExpr_zero_left,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hE : hypEDist S.carrier x ((S.collar i).symm ζ)
      ≤ discDist S.carrier x ((S.collar i).symm ζ) := by
    refine (iInf_le _ 1).trans <| (iInf_le _ fun k ↦ if k = 0 then x else
      (S.collar i).symm ζ).trans <| (iInf₂_le (by simp) (by simp)).trans_eq ?_
    simp
  exact hE.trans hdist

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- **The distance near an end** is close to the distance of the disc, in bounded balls. -/
theorem FiniteSurface.hypEDist_collar (i : Fin S.numEnds) {R ε t₀ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht₀ : t₀ < 1) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t,
      (∀ y, hypEDist S.carrier x y < ENNReal.ofReal R → y ∈ S.funnel i t₀ ∧
        ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε) * hypEDist S.carrier x y) ∧
      ∀ ζ : ℂ, ‖ζ‖ < 1 → 2 * hyperbolicDist (S.collar i x) ζ < R →
        max t₀ (S.inner i) < ‖ζ‖ ∧ hypEDist S.carrier x ((S.collar i).symm ζ)
          ≤ ENNReal.ofReal ((1 + ε) * (2 * hyperbolicDist (S.collar i x) ζ)) := by
  have hi0 := S.inner_pos i
  have hi1 := S.inner_lt_one i
  obtain ⟨δ, hδ, hstep⟩ := S.collar_step hH i hR hε
  set T := Real.tanh (R / 2) with hT
  have hT1 : T < 1 := Real.tanh_lt_one _
  set T' := Real.tanh ((1 + ε) * R / 2) with hT'
  have hT'1 : T' < 1 := Real.tanh_lt_one _
  have hT'0 : 0 ≤ T' := by
    rw [hT', Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  have hT0 : 0 ≤ T := by
    rw [hT, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  -- a radius `r ∈ (T, 1)` with `(1/r - 1)/(1 - T²/r²) ≤ ε`
  obtain ⟨r, hTr, hrε, hr1⟩ := exists_ratio_radius (T := T) (Real.neg_one_lt_tanh _) hT1 hε
  have hr0 : 0 < r := hT0.trans_lt hTr
  set D := (1 + T') / (1 - T') with hD
  set D₁ := (1 + r) / (1 - r)
  have hD1 : 1 ≤ D := by
    rw [hD, one_le_div (by linarith)]
    linarith
  have hD₁0 : 0 ≤ D₁ := div_nonneg (by linarith) (by linarith [show r < 1 from hr1])
  set m := max t₀ (S.inner i)
  have hm1 : m < 1 := max_lt ht₀ hi1
  have hm0 : 0 < m := hi0.trans_le (le_max_right _ _)
  have hev' : ∀ᶠ t in 𝓝[<] (1 : ℝ), S.inner i < t ∧ (D + D₁) * (1 - t ^ 2) < δ ∧
      (D + D₁) * (1 - t ^ 2) < 1 - m ^ 2 :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hi1)).and
      ((eventually_mul_one_sub_sq_lt _ hδ).and
        (eventually_mul_one_sub_sq_lt _ (by nlinarith)))
  obtain ⟨t, ⟨ht1, htδ, htm⟩, ht2⟩ := (hev'.and self_mem_nhdsWithin).exists
  refine ⟨t, ⟨ht1, ht2⟩, fun x hx ↦ ?_⟩
  set ζx := S.collar i x
  have hζ1 : ‖ζx‖ < 1 := hx.2.2
  have hQ0 : 0 < 1 - ‖ζx‖ ^ 2 := by nlinarith [norm_nonneg ζx]
  have hQt : 1 - ‖ζx‖ ^ 2 ≤ 1 - t ^ 2 := by
    have : t < ‖ζx‖ := hx.2.1
    nlinarith [hi0.trans ht1]
  have hDQ : (D + D₁) * (1 - ‖ζx‖ ^ 2) ≤ (D + D₁) * (1 - t ^ 2) :=
    mul_le_mul_of_nonneg_left hQt (by linarith)
  have hQδ : D * (1 - ‖ζx‖ ^ 2) < δ := by
    have := mul_nonneg hD₁0 hQ0.le
    linarith
  have hQm : D * (1 - ‖ζx‖ ^ 2) < 1 - m ^ 2 := by
    have := mul_nonneg hD₁0 hQ0.le
    linarith
  have hQD : 1 - ‖ζx‖ ^ 2 ≤ D * (1 - ‖ζx‖ ^ 2) := le_mul_of_one_le_left hQ0.le hD1
  -- points of the collar close to `ζx` are deep in the end
  have hclose : ∀ ζ : ℂ, ‖ζ‖ < 1 → pseudoHyperbolicExpr ζx ζ ≤ T' →
      1 - ‖ζ‖ ^ 2 ≤ D * (1 - ‖ζx‖ ^ 2) ∧ m < ‖ζ‖ := by
    intro ζ hζ h
    rw [pseudoHyperbolicExpr_comm] at h
    have h1 := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le hζ1 hζ hT'1 h
    refine ⟨h1, ?_⟩
    nlinarith [norm_nonneg ζ]
  have htanh : ∀ ζ : ℂ, ‖ζ‖ < 1 → 2 * hyperbolicDist ζx ζ ≤ (1 + ε) * R →
      pseudoHyperbolicExpr ζx ζ ≤ T' := fun ζ hζ h ↦
    pseudoHyperbolicExpr_le_tanh hζ1 hζ (by linarith)
  have : m < ‖ζx‖ := by nlinarith [norm_nonneg ζx, hQD.trans_lt hQm]
  have hxS : x ∈ S.carrier := FiniteSurface.mem_carrier_of_norm_lt hx.1 hζ1
  have hεR : R ≤ (1 + ε) * R := le_mul_of_one_le_left hR.le (by linarith)
  constructor
  · intro y hy
    obtain ⟨hys, hyS, h3⟩ := S.collar_chain i hR hε hstep hx.1 hxS
      (fun ζ hζ h ↦ (hclose ζ hζ (htanh ζ hζ h)).1.trans_lt hQδ) hy
    have hy1 := FiniteSurface.norm_lt_of_mem_carrier hys hyS
    have hyp : pseudoHyperbolicExpr ζx (S.collar i y) ≤ T' := by
      refine htanh _ hy1 ?_
      have h4 := h3.trans (mul_le_mul_right hy.le (ENNReal.ofReal (1 + ε)))
      rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 + ε by linarith)] at h4
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
    exact ⟨⟨hys, (le_max_left _ _).trans_lt (hclose _ hy1 hyp).2, hy1⟩, h3⟩
  · intro ζ hζ hR'
    have hpT : pseudoHyperbolicExpr ζx ζ < T := by
      have h1 : Real.tanh (Real.artanh (pseudoHyperbolicExpr ζx ζ)) < Real.tanh (R / 2) := by
        refine Real.tanh_strictMono ?_
        rw [← hyperbolicDist_def]
        linarith
      rwa [Real.tanh_artanh (pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hζ1 hζ)] at h1
    refine ⟨(hclose ζ hζ (htanh ζ hζ (hR'.le.trans hεR))).2, ?_⟩
    have hdeep : D₁ * (1 - ‖ζx‖ ^ 2) < 1 - S.inner i ^ 2 := by
      have := mul_nonneg (zero_le_one.trans hD1) hQ0.le
      have h2 : S.inner i ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hi0.le (le_max_right _ _) 2
      linarith
    refine (S.hypEDist_collar_symm_le i hx.1 hζ1 hζ hr0 hr1 (hpT.trans hTr) hdeep).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hp0 : 0 ≤ pseudoHyperbolicExpr ζx ζ := pseudoHyperbolicExpr_nonneg _ _
    have h1 := artanh_div_le hp0 hpT.le hTr hr1
    have h3 := mul_le_mul_of_nonneg_right hrε.le (Real.artanh_nonneg hp0)
    rw [hyperbolicDist_def]
    nlinarith

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- **Hyperbolic discs near an end** are close to hyperbolic discs of the unit disc. -/
theorem FiniteSurface.hypDisc_collar (i : Fin S.numEnds) {R ε t₀ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht₀ : t₀ < 1) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc (0 : ℝ) R,
      hypDisc S.carrier x r ⊆ S.funnel i t₀ ∧
      {ζ : ℂ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < r / (1 + ε)}
        ⊆ S.collar i '' hypDisc S.carrier x r ∧
      S.collar i '' hypDisc S.carrier x r
        ⊆ {ζ : ℂ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < (1 + ε) * r} ∧
      {ζ : ℂ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < (1 + ε) * r}
        ⊆ {ζ : ℂ | max t₀ (S.inner i) < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  have hε1 : 0 < 1 + ε := by linarith
  obtain ⟨t₁, ht₁, h₁⟩ := S.hypEDist_collar hH i hR hε ht₀
  obtain ⟨t₂, ht₂, h₂⟩ := S.hypEDist_collar hH i (mul_pos hε1 hR) hε ht₀
  refine ⟨max t₁ t₂, ⟨ht₁.1.trans_le (le_max_left _ _), max_lt ht₁.2 ht₂.2⟩,
    fun x hx r hr ↦ ?_⟩
  have hx₁ := h₁ x (FiniteSurface.funnel_anti (le_max_left _ _) hx)
  have hx₂ := h₂ x (FiniteSurface.funnel_anti (le_max_right _ _) hx)
  have hfirst : ∀ y ∈ hypDisc S.carrier x r, y ∈ S.funnel i t₀ ∧
      2 * hyperbolicDist (S.collar i x) (S.collar i y) < (1 + ε) * r := by
    intro y hy
    have h := hx₁.1 y (hy.2.trans_le (ENNReal.ofReal_le_ofReal hr.2))
    refine ⟨h.1, (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε1 hr.1)).1 (h.2.trans_lt ?_)⟩
    rw [ENNReal.ofReal_mul hε1.le]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hε1).ne'
      ENNReal.ofReal_ne_top).2 hy.2
  refine ⟨fun y hy ↦ (hfirst y hy).1, fun ζ hζ ↦ ?_, ?_, fun ζ hζ ↦ ?_⟩
  · have hrR : r / (1 + ε) ≤ R := by
      rw [div_le_iff₀ hε1]
      nlinarith [hr.2, hr.1]
    have h := hx₁.2 ζ hζ.1 (hζ.2.trans_le hrR)
    have hζi : S.inner i < ‖ζ‖ := (le_max_right _ _).trans_lt h.1
    refine ⟨(S.collar i).symm ζ, ⟨FiniteSurface.symm_mem_carrier hζi hζ.1, ?_⟩,
      (S.collar i).right_inv (FiniteSurface.mem_collar_target hζi hζ.1)⟩
    refine h.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr.1).2 ?_)
    have h2 := (lt_div_iff₀ hε1).1 hζ.2
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hfirst y hy).1.2.2, (hfirst y hy).2⟩
  · have h := hx₂.2 ζ hζ.1 (hζ.2.trans_le (mul_le_mul_of_nonneg_left hr.2 hε1.le))
    exact ⟨h.1, hζ.1⟩

omit hc [IsManifold 𝓘(ℂ) 1 X] in
/-- The distances of the surface and of the disc have ratio close to `1` near the ends, for
points that are close. -/
theorem FiniteSurface.exists_dist_ratio {η : ℝ} (hη : 0 < η) :
    ∃ s < (1 : ℝ), ∀ i, S.inner i < s ∧ ∀ x ∈ S.funnel i s, ∀ y ∈ S.funnel i s,
      (hypEDist S.carrier x y ≤ 1 ∨ 2 * hyperbolicDist (S.collar i x) (S.collar i y) ≤ 1) →
      ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + η) * hypEDist S.carrier x y ∧
        hypEDist S.carrier x y
          ≤ ENNReal.ofReal ((1 + η) * (2 * hyperbolicDist (S.collar i x) (S.collar i y))) := by
  set ε := min η (1 / 2)
  have hε0 : 0 < ε := lt_min hη (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hεη : 1 + ε ≤ 1 + η := add_le_add le_rfl (min_le_left _ _)
  choose t ht h using fun i ↦ S.hypEDist_collar hH i two_pos hε0 zero_lt_one
  obtain ⟨s, hs1, -, hs⟩ := exists_lt_one_forall_lt (fun i ↦ (ht i).2) zero_lt_one
  refine ⟨s, hs1, fun i ↦ ⟨(ht i).1.trans (hs i), fun x hx y hy hclose ↦ ?_⟩⟩
  have hxt := h i x (FiniteSurface.funnel_anti (hs i).le hx)
  have hy1 : ‖S.collar i y‖ < 1 := hy.2.2
  set β := hyperbolicDist (S.collar i x) (S.collar i y)
  have hfirst : hypEDist S.carrier x y ≤ 1 →
      ENNReal.ofReal (2 * β) ≤ ENNReal.ofReal (1 + ε) * hypEDist S.carrier x y := fun h1 ↦ by
    refine (hxt.1 y (h1.trans_lt ?_)).2
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 one_lt_two
  have hsecond : 2 * β < 2 →
      hypEDist S.carrier x y ≤ ENNReal.ofReal ((1 + ε) * (2 * β)) := fun h1 ↦ by
    have h2 := (hxt.2 _ hy1 h1).2
    rwa [(S.collar i).left_inv hy.1] at h2
  have hboth : ENNReal.ofReal (2 * β) ≤ ENNReal.ofReal (1 + ε) * hypEDist S.carrier x y ∧
      hypEDist S.carrier x y ≤ ENNReal.ofReal ((1 + ε) * (2 * β)) := by
    rcases hclose with h1 | h1
    · refine ⟨hfirst h1, hsecond ?_⟩
      have h2 : ENNReal.ofReal (2 * β) ≤ ENNReal.ofReal (1 + ε) := by
        refine (hfirst h1).trans ?_
        exact (mul_le_mul_right h1 _).trans_eq (mul_one _)
      have h3 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
      linarith
    · have h2 := hsecond (h1.trans_lt one_lt_two)
      refine ⟨(hxt.1 y (h2.trans_lt ?_)).2, h2⟩
      refine (ENNReal.ofReal_lt_ofReal_iff two_pos).2 ?_
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + ε by linarith)
      linarith
  have hβ0 : 0 ≤ β := hyperbolicDist_nonneg _ _
  refine ⟨hboth.1.trans ?_, hboth.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
  · exact mul_le_mul_of_nonneg_right hεη (by linarith)

end Collar

end FRS
