/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Components.Irreducible.LocalModel
public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Regular

/-!
# The order of a holomorphic function along a smooth hypersurface

A holomorphic function whose zeros near a point are those of a regular equation `g` is a unit times
a power of `g`, and the exponent is unique.
-/

open Set Metric Filter Polynomial
open scoped Topology

public section

namespace Tesi.Cousin

/-- A function which vanishes on a graph `w = α x` near a point is divisible by `w - α x`. -/
theorem exists_eq_mul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : F × ℂ → ℂ} {α : F → ℂ} {x₁ : F} (hf : AnalyticAt ℂ f (x₁, α x₁))
    (hα : AnalyticAt ℂ α x₁) (h0 : ∀ᶠ z in 𝓝 (x₁, α x₁), z.2 = α z.1 → f z = 0) :
    ∃ k : F × ℂ → ℂ, AnalyticAt ℂ k (x₁, α x₁) ∧
      f =ᶠ[𝓝 (x₁, α x₁)] fun z ↦ k z * (z.2 - α z.1) := by
  have hP : AnalyticAt ℂ (fun z : F × ℂ ↦ z.2 - α z.1) (x₁, α x₁) :=
    analyticAt_snd.fun_sub (hα.comp_of_eq analyticAt_fst rfl)
  have hd : analyticOrderAt (fun w ↦ w - α x₁) (α x₁) = (1 : ℕ) := by simp
  obtain ⟨k, r, hk, -, hdiv⟩ := AnalyticAt.exists_weierstrassDivision hf hP hd
  have hgraph : Tendsto (fun x ↦ (x, α x)) (𝓝 x₁) (𝓝 (x₁, α x₁)) :=
    continuousAt_id.prodMk hα.continuousAt
  have hr0 : ∀ᶠ x in 𝓝 x₁, r 0 x = 0 := by
    filter_upwards [hgraph.eventually hdiv, hgraph.eventually h0] with x hx hx0
    simpa [hx0 rfl, eq_comm] using hx
  refine ⟨k, hk, ?_⟩
  filter_upwards [hdiv, (continuousAt_fst (p := (x₁, α x₁))).eventually hr0] with z hz hz0
  simp [hz, hz0, mul_comm]

/-- If the zeros of `G = P u` near `(x₁, 0)` are `t = 0`, `P` a
Weierstrass polynomial of degree `m` and `u` a unit, then `P = t ^ m` near `x₁`. -/
private lemma eventually_monic_eq_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G u : F × ℂ → ℂ} {x₁ : F} {m : ℕ} {c : Fin m → F → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) x₁)
    (hc0 : ∀ i, c i x₁ = 0) (hu : AnalyticAt ℂ u (x₁, 0)) (hu0 : u (x₁, 0) ≠ 0)
    (hprep : G =ᶠ[𝓝 (x₁, 0)] fun q ↦
      (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i q.1)).eval (q.2 - 0) * u q)
    (hG0 : ∀ᶠ z in 𝓝 (x₁, (0 : ℂ)), (G z = 0 ↔ z.2 = 0)) :
    ∀ᶠ x in 𝓝 x₁, TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) = X ^ m := by
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1
    (hprep.and ((hu.continuousAt.eventually_ne hu0).and hG0))
  have hsmall : ∀ᶠ x in 𝓝 x₁, ∑ i, ‖c i x‖ < min ρ 1 ^ m := by
    have h1 : Tendsto (fun x ↦ ∑ i, ‖c i x‖) (𝓝 x₁) (𝓝 (∑ _i : Fin m, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ ↦ by
        simpa [hc0 i] using (hc i).continuousAt.tendsto.norm
    rw [Finset.sum_const_zero] at h1
    exact h1.eventually_lt_const (pow_pos (lt_min hρ one_pos) _)
  filter_upwards [hsmall, ball_mem_nhds x₁ hρ] with x hx hxρ
  set V := TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)
  have hV : V.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have hroots : ∀ a ∈ V.roots, a = 0 := fun a ha ↦ by
    have har : V.IsRoot a := (mem_roots hV.ne_zero).1 ha
    have hmem : (x, a) ∈ ball (x₁, (0 : ℂ)) ρ := by
      rw [← ball_prod_same]
      exact ⟨hxρ, mem_ball_zero_iff.2 (norm_lt_of_isRoot_of_small hρ hx har)⟩
    obtain ⟨h1, -, h3⟩ := hgood _ hmem
    refine h3.1 ?_
    dsimp only at h1
    rw [h1]
    simp only [sub_zero]
    rw [show V.eval a = 0 from har, zero_mul]
  have hcard : V.roots.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact TauCeti.Polynomial.natDegree_monicOfCoeff _
  conv_lhs => rw [(IsAlgClosed.splits V).eq_prod_roots_of_monic hV,
    Multiset.eq_replicate.2 ⟨hcard, hroots⟩]
  simp

/-- **The smooth divisor**: if the zeros of `f` near a point are a graph `w = α x`, then
`f = h (w - α x) ^ m` with `h ≠ 0`. -/
theorem exists_eq_mul_sub_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : F × ℂ → ℂ} {α : F → ℂ} {x₁ : F} (hf : AnalyticAt ℂ f (x₁, α x₁))
    (hα : AnalyticAt ℂ α x₁) (h0 : ∀ᶠ z in 𝓝 (x₁, α x₁), (f z = 0 ↔ z.2 = α z.1)) :
    ∃ (m : ℕ) (h : F × ℂ → ℂ), AnalyticAt ℂ h (x₁, α x₁) ∧ h (x₁, α x₁) ≠ 0 ∧
      f =ᶠ[𝓝 (x₁, α x₁)] fun z ↦ h z * (z.2 - α z.1) ^ m := by
  set Φ : F × ℂ → F × ℂ := fun z ↦ (z.1, α z.1 + z.2)
  have hΦ : AnalyticAt ℂ Φ (x₁, 0) :=
    analyticAt_fst.prod ((hα.comp_of_eq analyticAt_fst rfl).fun_add analyticAt_snd)
  have hΦ0 : Φ (x₁, 0) = (x₁, α x₁) := by simp [Φ]
  have hG : AnalyticAt ℂ (fun z ↦ f (Φ z)) (x₁, 0) := hf.comp_of_eq hΦ hΦ0
  have hG0 : ∀ᶠ z in 𝓝 (x₁, (0 : ℂ)), (f (Φ z) = 0 ↔ z.2 = 0) := by
    have ht : Tendsto Φ (𝓝 (x₁, 0)) (𝓝 (x₁, α x₁)) := hΦ0 ▸ hΦ.continuousAt.tendsto
    exact (ht.eventually h0).mono fun z hz ↦ hz.trans (by simp [Φ])
  have hord : analyticOrderAt (fun w ↦ f (Φ (x₁, w))) 0 ≠ ⊤ := fun h ↦ by
    rw [analyticOrderAt_eq_top] at h
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), (f (Φ (x₁, w)) = 0 ↔ w = 0) :=
      (Continuous.tendsto (Continuous.prodMk_right x₁) (0 : ℂ)).eventually hG0
    obtain ⟨w, hw, hw0⟩ := (((h.and h1).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      self_mem_nhdsWithin).exists
    exact hw0 (hw.2.1 hw.1)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hord
  obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ := hG.exists_weierstrassPreparation hm.symm
  have hpow := eventually_monic_eq_pow hc hc0 hu hu0 hprep hG0
  set Ψ : F × ℂ → F × ℂ := fun z ↦ (z.1, z.2 - α z.1)
  have hΨ : AnalyticAt ℂ Ψ (x₁, α x₁) :=
    analyticAt_fst.prod (analyticAt_snd.fun_sub (hα.comp_of_eq analyticAt_fst rfl))
  have hΨ0 : Ψ (x₁, α x₁) = (x₁, 0) := by simp [Ψ]
  have ht : Tendsto Ψ (𝓝 (x₁, α x₁)) (𝓝 (x₁, 0)) := hΨ0 ▸ hΨ.continuousAt.tendsto
  refine ⟨m, fun z ↦ u (Ψ z), hu.comp_of_eq hΨ hΨ0, by change u (Ψ (x₁, α x₁)) ≠ 0; rwa [hΨ0], ?_⟩
  filter_upwards [ht.eventually hprep, ht.eventually
    ((continuousAt_fst (p := (x₁, (0 : ℂ)))).eventually hpow)] with z hz hz'
  have h1 : f (Φ (Ψ z)) = f z := by simp [Φ, Ψ]
  rw [← h1, hz, hz']
  simp [Ψ, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The exponent of a regular equation in a factorization `f = h g ^ m`, `h ≠ 0`, is unique. -/
theorem eq_of_mul_pow_eventuallyEq {X : Set E} {y : E} {g h h' : E → ℂ} {m m' : ℕ}
    (hg : IsRegularEquation X y g) (hyX : y ∈ X) (hh : AnalyticAt ℂ h y) (hh0 : h y ≠ 0)
    (hh' : AnalyticAt ℂ h' y) (hh0' : h' y ≠ 0)
    (heq : (fun w ↦ h w * g w ^ m) =ᶠ[𝓝 y] fun w ↦ h' w * g w ^ m') : m = m' := by
  obtain ⟨hga, hdg, hX⟩ := hg
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ g y v ≠ 0 := by
    by_contra! hc
    exact hdg (ContinuousLinearMap.ext hc)
  set l : ℂ → E := fun t ↦ y + t • v
  have hl : AnalyticAt ℂ l 0 := analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)
  have hl0 : l 0 = y := by simp [l]
  have hgl : AnalyticAt ℂ (fun t ↦ g (l t)) 0 := hga.comp_of_eq hl hl0
  have hd : deriv (fun t ↦ g (l t)) 0 ≠ 0 := by
    have hline : HasDerivAt l v 0 := by
      simpa [l] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
    have hgd : HasFDerivAt g (fderiv ℂ g y) (l 0) := by
      rw [hl0]; exact hga.differentiableAt.hasFDerivAt
    rwa [show (fun t ↦ g (l t)) = g ∘ l from rfl, (hgd.comp_hasDerivAt (0 : ℂ) hline).deriv]
  have h1 : analyticOrderAt (fun t ↦ g (l t)) 0 = 1 := by
    have h0 : g (l 0) = 0 := by rw [hl0]; exact hX.self_of_nhds.1 hyX
    simpa [h0] using hgl.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  have key : ∀ (k : E → ℂ) (n : ℕ), AnalyticAt ℂ k y → k y ≠ 0 →
      analyticOrderAt ((fun t ↦ k (l t)) * (fun t ↦ g (l t)) ^ n) 0 = n := fun k n hk hk0 ↦ by
    have hkl : AnalyticAt ℂ (fun t ↦ k (l t)) 0 := hk.comp_of_eq hl hl0
    rw [analyticOrderAt_mul hkl (hgl.pow n), analyticOrderAt_pow hgl, h1,
      hkl.analyticOrderAt_eq_zero.2 (by rwa [hl0]), zero_add]
    simp
  have htl : Tendsto l (𝓝 0) (𝓝 y) := hl0 ▸ hl.continuousAt.tendsto
  have h2 : (fun t ↦ h (l t)) * (fun t ↦ g (l t)) ^ m =ᶠ[𝓝 0]
      (fun t ↦ h' (l t)) * (fun t ↦ g (l t)) ^ m' := htl.eventually heq
  have h3 := analyticOrderAt_congr h2
  rw [key h m hh hh0, key h' m' hh' hh0'] at h3
  exact_mod_cast h3

/-- A regular equation is not a unit times a power of another function other than the first. -/
private lemma exponent_eq_one {X : Set E} {y : E} {g b s : E → ℂ} {n : ℕ}
    (hg : IsRegularEquation X y g) (hyX : y ∈ X) (hb : AnalyticAt ℂ b y) (hb0 : b y ≠ 0)
    (hs : AnalyticAt ℂ s y) (hsy : s y = 0) (hgs : g =ᶠ[𝓝 y] fun w ↦ b w * s w ^ n) :
    n = 1 := by
  have hg0 : g y = 0 := hg.2.2.self_of_nhds.1 hyX
  rcases n with _ | _ | k
  · have h1 := hgs.self_of_nhds
    dsimp only at h1
    rw [hg0, pow_zero, mul_one] at h1
    exact absurd h1.symm hb0
  · rfl
  · refine absurd ?_ hg.2.1
    have h1 := hb.differentiableAt.hasFDerivAt.mul (hs.differentiableAt.hasFDerivAt.pow (k + 2))
    rw [hgs.fderiv_eq]
    refine h1.fderiv.trans ?_
    rw [hsy, zero_pow (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega,
      zero_pow (by omega : k + 1 ≠ 0)]
    ext t
    simp

/-- A holomorphic function with the zeros of `X` near a regular point is a unit times a power of
each regular equation. -/
theorem exists_eq_mul_regularEquation_pow [FiniteDimensional ℂ E] {X : Set E} {y : E}
    {f g : E → ℂ} (hg : IsRegularEquation X y g) (hyX : y ∈ X) (hf : AnalyticAt ℂ f y)
    (hfX : ∀ᶠ w in 𝓝 y, w ∈ X ↔ f w = 0) :
    ∃ (m : ℕ) (h : E → ℂ), AnalyticAt ℂ h y ∧ h y ≠ 0 ∧ f =ᶠ[𝓝 y] fun w ↦ h w * g w ^ m := by
  obtain ⟨K, M, α, hα, hα0, hgraph⟩ := exists_graph_coordinates hg hyX
  have h00 : ((0 : K), α 0) = 0 := by rw [hα0]; rfl
  have hφ : AnalyticAt ℂ (fun z ↦ y + M z) (0, α 0) := analyticAt_const.add (M.analyticAt _)
  have hφ0 : y + M (0, α 0) = y := by simp [h00]
  have ht : Tendsto (fun z ↦ y + M z) (𝓝 (0, α 0)) (𝓝 y) := by
    have := hφ.continuousAt.tendsto
    rwa [hφ0] at this
  have hzero : ∀ k : E → ℂ, (∀ᶠ w in 𝓝 y, w ∈ X ↔ k w = 0) →
      ∀ᶠ z in 𝓝 ((0 : K), α 0), (k (y + M z) = 0 ↔ z.2 = α z.1) := fun k hk ↦ by
    have hgraph' : ∀ᶠ z in 𝓝 ((0 : K), α 0), y + M z ∈ X ↔ z.2 = α z.1 := by rwa [h00]
    filter_upwards [hgraph', ht.eventually hk] with z h1 h2 using h2.symm.trans h1
  obtain ⟨m, a, ha, ha0, hfa⟩ := exists_eq_mul_sub_pow (hf.comp_of_eq hφ hφ0) hα (hzero f hfX)
  obtain ⟨n, b, hb, hb0, hgb⟩ := exists_eq_mul_sub_pow (hg.1.comp_of_eq hφ hφ0) hα
    (hzero g hg.2.2)
  -- the exponent of `g` is one
  set ψ : E → K × ℂ := fun w ↦ M.symm (w - y)
  have hψ : AnalyticAt ℂ ψ y :=
    (M.symm.analyticAt _).comp (analyticAt_id.fun_sub analyticAt_const)
  have hψ0 : ψ y = (0, α 0) := by simp [ψ, h00]
  have htψ : Tendsto ψ (𝓝 y) (𝓝 (0, α 0)) := hψ0 ▸ hψ.continuousAt.tendsto
  have haψ : AnalyticAt ℂ (fun w ↦ a (ψ w)) y := ha.comp_of_eq hψ hψ0
  have hbψ : AnalyticAt ℂ (fun w ↦ b (ψ w)) y := hb.comp_of_eq hψ hψ0
  have hby : b (ψ y) ≠ 0 := by rwa [hψ0]
  have hn : n = 1 := by
    set s : E → ℂ := fun w ↦ (ψ w).2 - α (ψ w).1
    have hs : AnalyticAt ℂ s y :=
      (analyticAt_snd.fun_sub (hα.comp_of_eq analyticAt_fst rfl)).comp_of_eq hψ hψ0
    refine exponent_eq_one hg hyX (b := fun w ↦ b (ψ w)) (s := s) hbψ hby hs
      (by simp [s, hψ0]) ?_
    filter_upwards [htψ.eventually hgb] with w hw
    simpa [ψ, s] using hw
  subst hn
  refine ⟨m, fun w ↦ a (ψ w) / b (ψ w) ^ m, haψ.fun_div (hbψ.fun_pow m) (pow_ne_zero _ hby),
    div_ne_zero (by rwa [hψ0]) (pow_ne_zero _ hby), ?_⟩
  filter_upwards [htψ.eventually hfa, htψ.eventually hgb,
    hbψ.continuousAt.eventually_ne hby] with w hw1 hw2 hw3
  have e : y + M (ψ w) = w := by simp [ψ]
  change f (y + M (ψ w)) = a (ψ w) * ((ψ w).2 - α (ψ w).1) ^ m at hw1
  change g (y + M (ψ w)) = b (ψ w) * ((ψ w).2 - α (ψ w).1) ^ 1 at hw2
  rw [e] at hw1 hw2
  rw [hw1, hw2, pow_one, mul_pow]
  field_simp

end Tesi.Cousin
