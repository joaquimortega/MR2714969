/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits.Lemma3Finite
import BeurlingDensity.CompactwiseLimits.Lemma3Top

/-!
# M06 — Beurling compactwise limits, Lemma 3, and Theorem 3

Properties of Fréchet distance and Beurling compactwise convergence `Q_j ⇀ Q`, sequential
compactness of closed subsets of `ℂ` and of the hull `W(Γ, φ)`, **Lemma 3** (stability of sampling
under compactwise limits for all `1 ≤ p ≤ ∞`, pp. 255–256), and **Theorem 3** (Beurling's
uniqueness characterization of `𝓕^∞_φ`-sampling sequences, p. 256).

See `blueprint/M06_CompactwiseLimits.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Beurling compactwise convergence and compactness -/

/-- Lower half of the Fell criterion: if `Q_j ⇀ Q`, every point of `Q` is eventually within `ε`
of a point of `Q_j`. -/
lemma eventually_exists_dist_lt_of_tendstoCompactwise {Qs : ℕ → Set ℂ} {Q : Set ℂ}
    (hconv : TendstoCompactwise Qs Q) {z : ℂ} (hz : z ∈ Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε := by
  have hlim := ENNReal.tendsto_nhds_zero.mp (hconv (closedBall z ε) (isCompact_closedBall z ε))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  filter_upwards [hlim] with j hj
  have hz_mem : z ∈ (Q ∩ closedBall z ε) ∪ frontier (closedBall z ε) :=
    Or.inl ⟨hz, mem_closedBall_self hε.le⟩
  have hinf : infEDist z ((Qs j ∩ closedBall z ε) ∪ frontier (closedBall z ε)) <
      ENNReal.ofReal ε := by
    calc infEDist z ((Qs j ∩ closedBall z ε) ∪ frontier (closedBall z ε))
        ≤ frechetDist ((Q ∩ closedBall z ε) ∪ frontier (closedBall z ε))
            ((Qs j ∩ closedBall z ε) ∪ frontier (closedBall z ε)) :=
          infEDist_le_frechetDist_of_mem hz_mem
      _ = frechetDist ((Qs j ∩ closedBall z ε) ∪ frontier (closedBall z ε))
            ((Q ∩ closedBall z ε) ∪ frontier (closedBall z ε)) := frechetDist_symm _ _
      _ ≤ ENNReal.ofReal (ε / 2) := hj
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
  obtain ⟨w, hw, hdw⟩ := (infEDist_lt_ofReal_iff hε).mp hinf
  rcases hw with ⟨hwQs, _⟩ | hwf
  · exact ⟨w, hwQs, hdw⟩
  · exact absurd hwf (notMem_frontier_closedBall_of_dist_lt hdw)

/-- Upper half of the Fell criterion: if `Q_j ⇀ Q` with `Q` closed, every cluster point of a
sequence `w j ∈ Q_{σ j}` lies in `Q`. -/
lemma mem_of_tendstoCompactwise_of_tendsto {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q)
    (hconv : TendstoCompactwise Qs Q) {σ : ℕ → ℕ} {w : ℕ → ℂ} {z : ℂ} (hσ : StrictMono σ)
    (hw : ∀ j, w j ∈ Qs (σ j)) (hwlim : Tendsto w atTop (𝓝 z)) : z ∈ Q := by
  rw [← hQ.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlim1 : ∀ᶠ j in atTop, dist (w j) z < ε / 2 :=
    (Metric.tendsto_nhds.mp hwlim) (ε / 2) (half_pos hε)
  have hlim2 := hσ.tendsto_atTop.eventually (ENNReal.tendsto_nhds_zero.mp
    (hconv (closedBall z ε) (isCompact_closedBall z ε))
    (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨j, hwj, hjconv⟩ := (hlim1.and hlim2).exists
  have hw_mem : w j ∈ (Qs (σ j) ∩ closedBall z ε) ∪ frontier (closedBall z ε) :=
    Or.inl ⟨hw j, mem_closedBall.mpr (hwj.le.trans (half_le_self hε.le))⟩
  have hinf : infEDist (w j) ((Q ∩ closedBall z ε) ∪ frontier (closedBall z ε)) <
      ENNReal.ofReal (ε / 2) :=
    (infEDist_le_frechetDist_of_mem hw_mem).trans_lt
      (hjconv.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr (by linarith)))
  obtain ⟨q, hq, hdq⟩ := (infEDist_lt_ofReal_iff (half_pos hε)).mp hinf
  have hzdq : dist z q < ε := by
    calc dist z q ≤ dist z (w j) + dist (w j) q := dist_triangle _ _ _
      _ = dist (w j) z + dist (w j) q := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hwj hdq
      _ = ε := add_halves ε
  rcases hq with ⟨hqQ, _⟩ | hqf
  · exact ⟨q, hqQ, hzdq⟩
  · exact absurd hqf (notMem_frontier_closedBall_of_dist_lt hzdq)

/-- Away from the frontier, `Q ∩ D` is approximated by `Q_j ∩ D`: for `x ∈ (Q ∩ D) ∪ ∂D`, the
distance from `x` to `(Q_j ∩ D) ∪ ∂D` is eventually `< r`, given the lower Fell condition. -/
lemma eventually_infEDist_lt_of_fell {Qs : ℕ → Set ℂ} {Q D : Set ℂ} (hDc : IsClosed D)
    (hF1 : ∀ z ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε)
    {x : ℂ} (hx : x ∈ (Q ∩ D) ∪ frontier D) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in atTop, infEDist x ((Qs j ∩ D) ∪ frontier D) < ENNReal.ofReal r := by
  rcases hx with ⟨hxQ, hxD⟩ | hxf
  · by_cases hxf : x ∈ frontier D
    · exact Eventually.of_forall fun j ↦ by
        rw [Metric.infEDist_zero_of_mem (show x ∈ (Qs j ∩ D) ∪ frontier D from Or.inr hxf)]
        exact ENNReal.ofReal_pos.mpr hr
    · have hxint : x ∈ interior D := by
        rw [frontier, hDc.closure_eq] at hxf
        exact by_contra fun hn ↦ hxf ⟨hxD, hn⟩
      obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      filter_upwards [hF1 x hxQ (min ρ r) (lt_min hρ hr)] with j ⟨w, hwQs, hdw⟩
      have hdw' : dist w x < ρ := by rw [dist_comm]; exact hdw.trans_le (min_le_left _ _)
      have hwD : w ∈ D := interior_subset (hρD (mem_ball.mpr hdw'))
      refine lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem (Or.inl ⟨hwQs, hwD⟩)) ?_
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]
      exact hdw.trans_le (min_le_right _ _)
  · exact Eventually.of_forall fun j ↦ by
      rw [Metric.infEDist_zero_of_mem (show x ∈ (Qs j ∩ D) ∪ frontier D from Or.inr hxf)]
      exact ENNReal.ofReal_pos.mpr hr

/-- First half of the Fréchet distance bound in the Fell criterion (`Q`-side). -/
lemma eventually_iSup_infEDist_le_fst {Qs : ℕ → Set ℂ} {Q D : Set ℂ} (hQ : IsClosed Q)
    (hD : IsCompact D)
    (hF1 : ∀ z ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (⨆ z ∈ (Q ∩ D) ∪ frontier D, infEDist z ((Qs j ∩ D) ∪ frontier D)) ≤
      ENNReal.ofReal ε := by
  have hDc : IsClosed D := hD.isClosed
  have hA_comp : IsCompact ((Q ∩ D) ∪ frontier D) :=
    (hD.of_isClosed_subset (hQ.inter hDc) inter_subset_right).union
      (hD.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans hDc.closure_eq.subset))
  obtain ⟨t, htcov⟩ := hA_comp.elim_finite_subcover
    (fun x : ((Q ∩ D) ∪ frontier D : Set ℂ) ↦ ball x.1 (ε / 2))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos hε)⟩)
  have ht_ev : ∀ x ∈ t, ∀ᶠ j in atTop,
      infEDist x.1 ((Qs j ∩ D) ∪ frontier D) < ENNReal.ofReal (ε / 2) :=
    fun x _ ↦ eventually_infEDist_lt_of_fell hDc hF1 x.2 (half_pos hε)
  filter_upwards [(Filter.eventually_all_finset t).mpr ht_ev] with j hj
  refine iSup₂_le fun z hz ↦ ?_
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (htcov hz)
  calc infEDist z ((Qs j ∩ D) ∪ frontier D)
      ≤ edist z x.1 + infEDist x.1 ((Qs j ∩ D) ∪ frontier D) :=
        Metric.infEDist_le_edist_add_infEDist
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
        · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (mem_ball.mp hzx).le
        · exact (hj x hxt).le
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le
        (half_pos hε).le, add_halves]

/-- Second half of the Fréchet distance bound in the Fell criterion (`Q_j`-side), using the
upper Fell condition and compactness of `D`. -/
lemma eventually_iSup_infEDist_le_snd {Qs : ℕ → Set ℂ} {Q D : Set ℂ} (hD : IsCompact D)
    (hF2 : ∀ (σ : ℕ → ℕ) (w : ℕ → ℂ) (z : ℂ), StrictMono σ → (∀ j, w j ∈ Qs (σ j)) →
      Tendsto w atTop (𝓝 z) → z ∈ Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (⨆ w ∈ (Qs j ∩ D) ∪ frontier D, infEDist w ((Q ∩ D) ∪ frontier D)) ≤
      ENNReal.ofReal ε := by
  by_contra hnot
  have hfreq : ∃ᶠ j in atTop, ENNReal.ofReal ε <
      ⨆ w ∈ (Qs j ∩ D) ∪ frontier D, infEDist w ((Q ∩ D) ∪ frontier D) := by
    simpa only [Filter.not_eventually, not_le] using hnot
  obtain ⟨σ, hσ, hσ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hw_ex : ∀ j, ∃ w ∈ Qs (σ j) ∩ D,
      ENNReal.ofReal ε < infEDist w ((Q ∩ D) ∪ frontier D) := fun j ↦ by
    obtain ⟨w, hw⟩ := lt_iSup_iff.mp (hσ_lt j)
    obtain ⟨hwAj, hw_gt⟩ := lt_iSup_iff.mp hw
    rcases hwAj with hw | hwf
    · exact ⟨w, hw, hw_gt⟩
    · rw [Metric.infEDist_zero_of_mem (show w ∈ (Q ∩ D) ∪ frontier D from Or.inr hwf)] at hw_gt
      exact absurd hw_gt not_lt_bot
  choose w hwmem hwgt using hw_ex
  obtain ⟨z, hzD, τ, hτ, hzlim⟩ := hD.isSeqCompact fun j ↦ (hwmem j).2
  have hzQ : z ∈ Q := hF2 (σ ∘ τ) (fun j ↦ w (τ j)) z (hσ.comp hτ)
    (fun j ↦ (hwmem (τ j)).1) hzlim
  have hzA : z ∈ (Q ∩ D) ∪ frontier D := Or.inl ⟨hzQ, hzD⟩
  have hlim_dist : Tendsto (fun j ↦ infEDist (w (τ j)) ((Q ∩ D) ∪ frontier D)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j ↦ edist (w (τ j)) z) atTop (𝓝 0) from by
        simp_rw [edist_dist]
        have h0 : Tendsto (fun j ↦ ENNReal.ofReal (dist (w (τ j)) z)) atTop
            (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_iff_dist_tendsto_zero.mp hzlim)
        rwa [ENNReal.ofReal_zero] at h0)
      (fun _ ↦ zero_le) (fun j ↦ Metric.infEDist_le_edist_of_mem hzA)
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hlim_dist
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).exists
  exact (hwgt (τ j)).not_ge hj

/-- The Fell criterion implies compactwise convergence. -/
lemma tendstoCompactwise_of_fell {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q)
    (hF1 : ∀ z ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε)
    (hF2 : ∀ (σ : ℕ → ℕ) (w : ℕ → ℂ) (z : ℂ), StrictMono σ → (∀ j, w j ∈ Qs (σ j)) →
      Tendsto w atTop (𝓝 z) → z ∈ Q) :
    TendstoCompactwise Qs Q := by
  intro D hD
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hε_pos : 0 < min 1 (if δ = ⊤ then 1 else δ.toReal) := by
    rcases eq_or_ne δ ⊤ with rfl | htop
    · simp
    · simp [htop, ENNReal.toReal_pos hδ.ne' htop]
  set ε : ℝ := min 1 (if δ = ⊤ then 1 else δ.toReal)
  have hδε : ENNReal.ofReal ε ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | htop
    · simp
    · exact (ENNReal.ofReal_le_ofReal (by simp [ε, htop])).trans_eq (ENNReal.ofReal_toReal htop)
  filter_upwards [eventually_iSup_infEDist_le_fst hQ hD hF1 hε_pos,
    eventually_iSup_infEDist_le_snd hD hF2 hε_pos] with j ha hb
  exact (max_le hb ha).trans hδε

/-- Equivalence between Beurling's compactwise convergence `Q_j ⇀ Q` (for closed `Q`) and the
sequential Fell/Chabauty criterion: every point of `Q` is a limit of points in `Q_j`, and every
cluster point of a sequence in `Q_j` lies in `Q`. -/
theorem tendstoCompactwise_iff_fell {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q) :
    TendstoCompactwise Qs Q ↔
      (∀ z ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε) ∧
      (∀ (σ : ℕ → ℕ) (w : ℕ → ℂ) (z : ℂ), StrictMono σ → (∀ j, w j ∈ Qs (σ j)) →
        Tendsto w atTop (𝓝 z) → z ∈ Q) :=
  ⟨fun hconv ↦ ⟨fun _ hz _ hε ↦ eventually_exists_dist_lt_of_tendstoCompactwise hconv hz hε,
    fun _ _ _ hσ hw hwlim ↦ mem_of_tendstoCompactwise_of_tendsto hQ hconv hσ hw hwlim⟩,
    fun ⟨hF1, hF2⟩ ↦ tendstoCompactwise_of_fell hQ hF1 hF2⟩

open Classical in
private def diagStep (Qs : ℕ → Set ℂ) (U : ℕ → Set ℂ) (n : ℕ) (τ : ℕ → ℕ) : ℕ → ℕ :=
  if h : ∃ᶠ j in atTop, (Qs (τ j) ∩ U n).Nonempty then
    (extraction_of_frequently_atTop h).choose
  else
    fun j ↦ j + (eventually_atTop.mp (by simpa only [not_frequently, not_nonempty_iff_eq_empty]
      using h)).choose

private def diagBuild (Qs : ℕ → Set ℂ) (U : ℕ → Set ℂ) : ℕ → (ℕ → ℕ) :=
  Nat.rec id fun n τ ↦ τ ∘ diagStep Qs U n τ

open Classical in
private lemma diagStep_strictMono (Qs : ℕ → Set ℂ) (U : ℕ → Set ℂ) (n : ℕ) (τ : ℕ → ℕ) :
    StrictMono (diagStep Qs U n τ) := by
  dsimp only [diagStep]
  split_ifs with h
  · exact (extraction_of_frequently_atTop h).choose_spec.1
  · intro a b hab; dsimp only; omega

private lemma diagBuild_strictMono (Qs : ℕ → Set ℂ) (U : ℕ → Set ℂ) (n : ℕ) :
    StrictMono (diagBuild Qs U n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih => exact ih.comp (diagStep_strictMono Qs U n _)

open Classical in
private lemma diagBuild_succ_spec (Qs : ℕ → Set ℂ) (U : ℕ → Set ℂ) (n : ℕ) :
    (∀ j, (Qs (diagBuild Qs U (n + 1) j) ∩ U n).Nonempty) ∨
      (∀ j, Qs (diagBuild Qs U (n + 1) j) ∩ U n = ∅) := by
  dsimp only [diagBuild, diagStep]
  split_ifs with h
  · exact Or.inl fun j ↦ (extraction_of_frequently_atTop h).choose_spec.2 j
  · refine Or.inr fun j ↦ ?_
    have hJ := (eventually_atTop.mp (by simpa only [not_frequently, not_nonempty_iff_eq_empty]
      using h)).choose_spec
    exact hJ _ (Nat.le_add_left _ _)

private lemma diagBuild_tail (Qs : ℕ → Set ℂ) (U : ℕ → Set ℂ) :
    ∀ n k, n ≤ k → ∃ i, diagBuild Qs U (k + 1) k = diagBuild Qs U (n + 1) i := by
  have aux : ∀ d n j, ∃ i, diagBuild Qs U (n + 1 + d) j = diagBuild Qs U (n + 1) i := by
    intro d
    induction d with
    | zero => intro n j; exact ⟨j, rfl⟩
    | succ d ih =>
      intro n j
      have step : diagBuild Qs U (n + 1 + (d + 1)) j =
          diagBuild Qs U (n + 1 + d) _ := rfl
      rw [step]
      exact ih n _
  intro n k hnk
  obtain ⟨i, hi⟩ := aux (k - n) n k
  rw [show n + 1 + (k - n) = k + 1 by omega] at hi
  exact ⟨i, hi⟩

/-- Sequential compactness of closed subsets of `ℂ` under Beurling compactwise convergence. -/
theorem exists_subseq_tendstoCompactwise (Qs : ℕ → Set ℂ) :
    ∃ (σ : ℕ → ℕ) (Q : Set ℂ), StrictMono σ ∧ IsClosed Q ∧
      TendstoCompactwise (fun j ↦ Qs (σ j)) Q := by
  obtain ⟨U, hU⟩ := TopologicalSpace.exists_seq_basis ℂ
  let σ : ℕ → ℕ := fun k ↦ diagBuild Qs U (k + 1) k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : diagBuild Qs U (k + 1) k < diagBuild Qs U (k + 1) (k + 1) :=
      diagBuild_strictMono Qs U (k + 1) (Nat.lt_succ_self k)
    have h2 : k + 1 ≤ diagStep Qs U (k + 1) (diagBuild Qs U (k + 1)) (k + 1) :=
      (diagStep_strictMono Qs U (k + 1) _).id_le (k + 1)
    exact h1.trans_le ((diagBuild_strictMono Qs U (k + 1)).monotone h2)
  let missed : ℕ → Prop := fun n ↦ ∀ j, Qs (diagBuild Qs U (n + 1) j) ∩ U n = ∅
  let Q : Set ℂ := (⋃ n ∈ {n | missed n}, U n)ᶜ
  have hQ_closed : IsClosed Q :=
    isClosed_compl_iff.mpr (isOpen_biUnion fun n _ ↦ hU.isOpen (Set.mem_range_self n))
  refine ⟨σ, Q, hσ_mono, hQ_closed, (tendstoCompactwise_iff_fell hQ_closed).mpr ⟨?_, ?_⟩⟩
  · intro z hz ε hε
    obtain ⟨V, ⟨n, rfl⟩, hzV, hVsub⟩ :=
      hU.mem_nhds_iff.mp (isOpen_ball.mem_nhds (mem_ball_self hε))
    have hnot_missed : ¬ missed n := fun hm ↦ hz (mem_biUnion hm hzV)
    have hhit : ∀ j, (Qs (diagBuild Qs U (n + 1) j) ∩ U n).Nonempty :=
      (diagBuild_succ_spec Qs U n).resolve_right hnot_missed
    refine eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩
    obtain ⟨i, hi⟩ := diagBuild_tail Qs U n k hk
    obtain ⟨w, hwQs, hwU⟩ := hhit i
    exact ⟨w, by dsimp only [σ]; rw [hi]; exact hwQs, mem_ball'.mp (hVsub hwU)⟩
  · intro ρ w z hρ hw hwlim
    by_contra hzQ
    have hz_in : z ∈ ⋃ n ∈ {n | missed n}, U n := notMem_compl_iff.mp hzQ
    obtain ⟨n, hn_missed, hzn⟩ := mem_iUnion₂.mp hz_in
    have hw_ev : ∀ᶠ j in atTop, w j ∈ U n :=
      (hU.isOpen (Set.mem_range_self n)).mem_nhds hzn |> hwlim.eventually
    have hρ_ev : ∀ᶠ j in atTop, n ≤ ρ j := hρ.tendsto_atTop.eventually (eventually_ge_atTop n)
    obtain ⟨j, hwj, hρj⟩ := (hw_ev.and hρ_ev).exists
    obtain ⟨i, hi⟩ := diagBuild_tail Qs U n (ρ j) hρj
    have hmem : w j ∈ Qs (diagBuild Qs U (n + 1) i) ∩ U n := ⟨hi ▸ hw j, hwj⟩
    rw [hn_missed i] at hmem
    exact hmem

/-- A compactwise limit of uniformly `δ`-separated sets is uniformly `δ`-separated. -/
theorem isSeparated_of_tendstoCompactwise {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q)
    (hconv : TendstoCompactwise Qs Q) {δ : ℝ}
    (hsep : ∀ j, ∀ a ∈ Qs j, ∀ b ∈ Qs j, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → δ ≤ dist a b := by
  intro a ha b hb hab
  have hF1 := ((tendstoCompactwise_iff_fell hQ).mp hconv).1
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set r : ℝ := min (ε / 3) (dist a b / 3)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨j, ⟨a', ha', hda⟩, ⟨b', hb', hdb⟩⟩ :=
    ((hF1 a ha r hr).and (hF1 b hb r hr)).exists
  have hne : a' ≠ b' := by
    intro heq
    have htri : dist a b ≤ dist a a' + dist b b' := by
      calc dist a b ≤ dist a a' + dist a' b := dist_triangle _ _ _
        _ = dist a a' + dist b b' := by congr 1; rw [heq, dist_comm]
    linarith [min_le_right (ε / 3) (dist a b / 3)]
  have hsep_ab : δ ≤ dist a' b' := hsep j a' ha' b' hb' hne
  have htri2 : dist a' b' ≤ dist a' a + dist a b + dist b b' := by
    calc dist a' b' ≤ dist a' a + dist a b' := dist_triangle _ _ _
      _ ≤ dist a' a + (dist a b + dist b b') := by gcongr; exact dist_triangle _ _ _
      _ = dist a' a + dist a b + dist b b' := (add_assoc _ _ _).symm
  rw [dist_comm a' a] at htri2
  have h2r : 2 * r < ε := by
    have : r ≤ ε / 3 := min_le_left _ _
    linarith
  linarith

/-! ### Compactness of the hull `W(Γ, φ)` -/

/-- A family with linear growth bound at `0` and a Lipschitz bound on `closedBall 0 (n+1)` is
uniformly bounded there. -/
private lemma exists_abs_le_of_growth_lip {K_bd L_bd : ℝ → ℝ} {ψs : ℕ → ℂ → ℝ}
    (hgrowth : ∀ j z, |ψs j z| ≤ K_bd ‖z‖)
    (hlip : ∀ R : ℝ, 0 < R → ∀ j, ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R,
      |ψs j z - ψs j w| ≤ L_bd R * dist z w) (n : ℕ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ j, ∀ z ∈ closedBall (0 : ℂ) (n + 1 : ℝ), |ψs j z| ≤ B₀ := by
  have hK_pos : (0 : ℝ) < n + 1 := by positivity
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (n + 1 : ℝ) := mem_closedBall_self hK_pos.le
  set L := max (L_bd (n + 1 : ℝ)) 0
  refine ⟨K_bd 0 + L * (n + 1 : ℝ),
    add_nonneg ((abs_nonneg (ψs 0 0)).trans (by simpa using hgrowth 0 0))
      (mul_nonneg (le_max_right _ _) hK_pos.le),
    fun j z hz ↦ ?_⟩
  have h1 := hlip (n + 1 : ℝ) hK_pos j z hz 0 h0
  have h2 := hgrowth j 0
  have hz_norm : dist z 0 ≤ n + 1 := mem_closedBall.mp hz
  calc |ψs j z| ≤ |ψs j z - ψs j 0| + |ψs j 0| := by
        simpa only [sub_add_cancel] using abs_add_le (ψs j z - ψs j 0) (ψs j 0)
    _ ≤ L_bd (n + 1 : ℝ) * dist z 0 + K_bd 0 := add_le_add h1 (by simpa using h2)
    _ ≤ L * (n + 1 : ℝ) + K_bd 0 := by
        gcongr
        exact le_max_left _ _
    _ = K_bd 0 + L * (n + 1 : ℝ) := add_comm _ _

/-- Arzelà–Ascoli step: a uniformly bounded, equi-Lipschitz family of continuous functions has a
subsequence converging uniformly on `closedBall 0 (n+1)`. -/
private lemma exists_subseq_tendstoUniformlyOn_closedBall {K_bd L_bd : ℝ → ℝ} {ψs : ℕ → ℂ → ℝ}
    (hψc : ∀ j, Continuous (ψs j)) (hgrowth : ∀ j z, |ψs j z| ≤ K_bd ‖z‖)
    (hlip : ∀ R : ℝ, 0 < R → ∀ j, ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R,
      |ψs j z - ψs j w| ≤ L_bd R * dist z w) (n : ℕ) (τ : ℕ → ℕ) :
    ∃ (ρ : ℕ → ℕ) (g : ℂ → ℝ), StrictMono ρ ∧
      TendstoUniformlyOn (fun j ↦ ψs (τ (ρ j))) g atTop (closedBall (0 : ℂ) (n + 1 : ℝ)) := by
  let K : Set ℂ := closedBall (0 : ℂ) (n + 1 : ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
  obtain ⟨B₀, hB₀⟩ := exists_abs_le_of_growth_lip hgrowth hlip n
  let F : ℕ → BoundedContinuousFunction K ℝ := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ ψs (τ j) z.1, (hψc (τ j)).comp continuous_subtype_val⟩
  have h_in : ∀ (f : BoundedContinuousFunction K ℝ) (x : K),
      f ∈ Set.range F → f x ∈ Icc (-B₀) B₀ := by
    rintro _ x ⟨j, rfl⟩; exact abs_le.mp (hB₀.2 (τ j) x.1 x.2)
  have h_eq : Equicontinuous ((↑) : Set.range F → K → ℝ) := by
    set L := max (L_bd (n + 1 : ℝ)) 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    refine ⟨ε / L, div_pos hε hL_pos, fun x y hxy i ↦ ?_⟩
    rcases i with ⟨f, j, rfl⟩
    change dist (F j x) (F j y) < ε
    have hdist : dist (F j x) (F j y) ≤ L * dist x.1 y.1 := by
      rw [Real.dist_eq]
      exact (hlip (n + 1 : ℝ) (by positivity) (τ j) x.1 x.2 y.1 y.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    calc dist (F j x) (F j y) ≤ L * dist x.1 y.1 := hdist
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  have hcomp : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B₀) B₀) isCompact_Icc (Set.range F) h_in h_eq
  obtain ⟨lim, _, ρ, hρ, hlim⟩ := hcomp.isSeqCompact fun j ↦ subset_closure ⟨j, rfl⟩
  let g : ℂ → ℝ := Function.extend Subtype.val lim (fun _ ↦ 0)
  have hg : TendstoUniformlyOn (fun j ↦ ψs (τ (ρ j))) g atTop K := by
    have hu := Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hu ε hε] with j hj z hz
    simpa [g, F, Subtype.val_injective.extend_apply lim (fun _ ↦ 0) ⟨z, hz⟩] using hj ⟨z, hz⟩
  exact ⟨ρ, g, hρ, hg⟩

private lemma exists_subseq_continuous_locallyUniformly {K_bd : ℝ → ℝ}
    {L_bd : ℝ → ℝ} {ψs : ℕ → ℂ → ℝ} (hψc : ∀ j, Continuous (ψs j))
    (hgrowth : ∀ j z, |ψs j z| ≤ K_bd ‖z‖)
    (hlip : ∀ R : ℝ, 0 < R → ∀ j, ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R,
      |ψs j z - ψs j w| ≤ L_bd R * dist z w) :
    ∃ (σ : ℕ → ℕ) (ψ : ℂ → ℝ), StrictMono σ ∧ Continuous ψ ∧
      TendstoLocallyUniformly (fun j ↦ ψs (σ j)) ψ atTop := by
  have hstep := exists_subseq_tendstoUniformlyOn_closedBall hψc hgrowth hlip
  choose next_ρ next_g next_mono next_unif using hstep
  let τ : ℕ → ℕ → ℕ := Nat.rec (next_ρ 0 id) (fun n τn ↦ τn ∘ next_ρ (n + 1) τn)
  have hτ_mono : ∀ n, StrictMono (τ n) := fun n ↦ by
    induction n with
    | zero => exact next_mono 0 id
    | succ n ih => exact ih.comp (next_mono (n + 1) (τ n))
  let σ : ℕ → ℕ := fun k ↦ τ k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : τ k k < τ k (k + 1) := hτ_mono k (Nat.lt_succ_self k)
    have h2 : k + 1 ≤ next_ρ (k + 1) (τ k) (k + 1) := (next_mono (k + 1) (τ k)).id_le (k + 1)
    exact h1.trans_le ((hτ_mono k).monotone h2)
  have htail : ∀ n k, n ≤ k → ∃ i ≥ k, τ k k = τ n i := by
    have aux : ∀ k n, n ≤ k → ∀ j ≥ k, ∃ i ≥ j, τ k j = τ n i := by
      intro k
      induction k with
      | zero =>
        intro n hn j _
        obtain rfl : n = 0 := by omega
        exact ⟨j, le_rfl, rfl⟩
      | succ k ih =>
        intro n hn j hj
        rcases eq_or_lt_of_le hn with rfl | _
        · exact ⟨j, le_rfl, rfl⟩
        · have hj' : j ≤ next_ρ (k + 1) (τ k) j := (next_mono (k + 1) (τ k)).id_le j
          obtain ⟨i, hi, heq⟩ := ih n (by omega) (next_ρ (k + 1) (τ k) j) (by omega)
          exact ⟨i, hj'.trans hi, heq⟩
    exact fun n k hn ↦ aux k n hn k le_rfl
  let ψ : ℂ → ℝ := fun z ↦ limUnder atTop (fun k ↦ ψs (σ k) z)
  have hσ_unif : ∀ n : ℕ,
      TendstoUniformlyOn (fun k ↦ ψs (σ k)) ψ atTop (closedBall (0 : ℂ) (n + 1 : ℝ)) := by
    intro n
    let gn : ℂ → ℝ := match n with
      | 0 => next_g 0 id
      | m + 1 => next_g (m + 1) (τ m)
    have hτn : TendstoUniformlyOn (fun j ↦ ψs (τ n j)) gn atTop
        (closedBall (0 : ℂ) (n + 1 : ℝ)) := by
      cases n with
      | zero => exact next_unif 0 id
      | succ m => exact next_unif (m + 1) (τ m)
    have hgn : TendstoUniformlyOn (fun k ↦ ψs (σ k)) gn atTop (closedBall (0 : ℂ) (n + 1 : ℝ)) := by
      rw [Metric.tendstoUniformlyOn_iff] at hτn ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hτn ε hε)
      refine eventually_atTop.mpr ⟨max K n, fun k hk z hz ↦ ?_⟩
      obtain ⟨i, hi, heq⟩ := htail n k (le_trans (le_max_right _ _) hk)
      rw [show σ k = τ n i from heq]
      exact hK i (le_trans (le_trans (le_max_left _ _) hk) hi) z hz
    exact hgn.congr_right fun z hz ↦ (hgn.tendsto_at hz).limUnder_eq.symm
  have hloc : TendstoLocallyUniformly (fun k ↦ ψs (σ k)) ψ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (hσ_unif n).mono (hKR.trans (closedBall_subset_closedBall (by linarith)))
  have hψ_cont : Continuous ψ :=
    hloc.continuous ((Eventually.of_forall fun k ↦ hψc (σ k)).frequently)
  exact ⟨σ, ψ, hσ_mono, hψ_cont, hloc⟩

/-- Diagonal approximation: if `(ps j) ∈ W(Γ, φ)` converge compactwise / locally uniformly to
`(Λ, ψ)`, then for each `k` there is a translation `b` such that `Γ - b` and `phiTrans μ b` are
`1/(k+1)`-close to `(Λ, ψ)` (Fréchet distance on the balls of radius `1, …, k+1`, resp. sup
distance on `closedBall 0 (k+1)`). -/
private lemma exists_translate_close {μ : Measure ℂ} {Γ : Set ℂ}
    {ps : ℕ → Set ℂ × (ℂ → ℝ)} (hps : ∀ j, ps j ∈ WeakLimitSet μ Γ) {Λ : Set ℂ} {ψ : ℂ → ℝ}
    (hΛ_conv : TendstoCompactwise (fun j ↦ (ps j).1) Λ)
    (hψ_loc : TendstoLocallyUniformly (fun j ↦ (ps j).2) ψ atTop) (k : ℕ) :
    ∃ b : ℂ,
      (∀ m ∈ Finset.Icc 1 (k + 1),
        frechetDist ((((· - b) '' Γ) ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
          ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) <
          ENNReal.ofReal (1 / (k + 1 : ℝ))) ∧
      (∀ z ∈ closedBall (0 : ℂ) (k + 1 : ℝ), |phiTrans μ b z - ψ z| < 1 / (k + 1 : ℝ)) := by
  have hk_pos : (0 : ℝ) < 1 / (2 * (k + 1 : ℝ)) := by positivity
  have h1_conv : ∀ m ∈ Finset.Icc 1 (k + 1), ∀ᶠ j in atTop,
      frechetDist (((ps j).1 ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
        ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) <
        ENNReal.ofReal (1 / (2 * (k + 1 : ℝ))) :=
    fun m _ ↦ (ENNReal.tendsto_nhds_zero.mp (hΛ_conv (closedBall 0 m) (isCompact_closedBall 0 m))
      (ENNReal.ofReal (1 / (4 * (k + 1 : ℝ)))) (ENNReal.ofReal_pos.mpr (by positivity))).mono
      fun _ hj ↦ hj.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hk_pos).mpr
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)))
  have h2_conv : ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) (k + 1 : ℝ),
      |(ps j).2 z - ψ z| < 1 / (2 * (k + 1 : ℝ)) := by
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hψ_loc)
      (closedBall (0 : ℂ) (k + 1 : ℝ)) (isCompact_closedBall 0 _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hk_pos] with j hj z hz
    simpa only [Real.dist_eq, abs_sub_comm] using hj z hz
  obtain ⟨j, hj1, hj2⟩ :=
    (((Filter.eventually_all_finset (Finset.Icc 1 (k + 1))).mpr h1_conv).and h2_conv).exists
  obtain ⟨_, a, ha_comp, ha_phi⟩ := hps j
  have ha1 : ∀ m ∈ Finset.Icc 1 (k + 1), ∀ᶠ n in atTop,
      frechetDist ((((· - a n) '' Γ) ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
        (((ps j).1 ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) <
        ENNReal.ofReal (1 / (2 * (k + 1 : ℝ))) :=
    fun m _ ↦ (ENNReal.tendsto_nhds_zero.mp (ha_comp (closedBall 0 m) (isCompact_closedBall 0 m))
      (ENNReal.ofReal (1 / (4 * (k + 1 : ℝ)))) (ENNReal.ofReal_pos.mpr (by positivity))).mono
      fun _ hn ↦ hn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hk_pos).mpr
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)))
  have ha2 : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (k + 1 : ℝ),
      |phiTrans μ (a n) z - (ps j).2 z| < 1 / (2 * (k + 1 : ℝ)) := by
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp ha_phi)
      (closedBall (0 : ℂ) (k + 1 : ℝ)) (isCompact_closedBall 0 _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hk_pos] with n hn z hz
    simpa only [Real.dist_eq, abs_sub_comm] using hn z hz
  obtain ⟨n, hn1, hn2⟩ :=
    (((Filter.eventually_all_finset (Finset.Icc 1 (k + 1))).mpr ha1).and ha2).exists
  refine ⟨a n, fun m hm ↦ ?_, fun z hz ↦ ?_⟩
  · calc frechetDist ((((· - a n) '' Γ) ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
          ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
        ≤ frechetDist ((((· - a n) '' Γ) ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
            (((ps j).1 ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) +
          frechetDist (((ps j).1 ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
            ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) := frechetDist_triangle _ _ _
      _ < ENNReal.ofReal (1 / (2 * (k + 1 : ℝ))) +
            ENNReal.ofReal (1 / (2 * (k + 1 : ℝ))) := ENNReal.add_lt_add (hn1 m hm) (hj1 m hm)
      _ = ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
          rw [← ENNReal.ofReal_add hk_pos.le hk_pos.le]
          congr 1
          have : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
  · calc |phiTrans μ (a n) z - ψ z|
        ≤ |phiTrans μ (a n) z - (ps j).2 z| + |(ps j).2 z - ψ z| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (phiTrans μ (a n) z - (ps j).2 z) ((ps j).2 z - ψ z)
      _ < 1 / (2 * (k + 1 : ℝ)) + 1 / (2 * (k + 1 : ℝ)) := add_lt_add (hn2 z hz) (hj2 z hz)
      _ = 1 / (k + 1 : ℝ) := by
          have : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring

/-- A sequence of functions that is `1/(k+1)`-close to `ψ` on `closedBall 0 (k+1)` converges to
`ψ` locally uniformly. -/
private lemma tendstoLocallyUniformly_of_approx {F : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (h : ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) (k + 1 : ℝ), |F k z - ψ z| < 1 / (k + 1 : ℝ)) :
    TendstoLocallyUniformly F ψ atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_ge R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨max m N, fun k hk z hz ↦ ?_⟩
  have hzm : z ∈ closedBall (0 : ℂ) (k + 1 : ℝ) :=
    (hKR.trans (closedBall_subset_closedBall (hm.trans (by
      exact_mod_cast (le_max_left m N).trans (hk.trans (Nat.le_succ k)))))) hz
  have hlt : 1 / (k + 1 : ℝ) < ε :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((le_max_right m N).trans hk) 1)).trans_lt hN
  rw [Real.dist_eq, abs_sub_comm]
  exact (h k z hzm).trans hlt

/-- Lower Fell condition from Fréchet approximation on the balls `closedBall 0 m`, `m ≤ k+1`. -/
private lemma fell_lower_of_frechet_approx {Qs : ℕ → Set ℂ} {Λ : Set ℂ}
    (hb : ∀ k : ℕ, ∀ m ∈ Finset.Icc 1 (k + 1),
      frechetDist ((Qs k ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
        ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) < ENNReal.ofReal (1 / (k + 1 : ℝ))) :
    ∀ z ∈ Λ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε := by
  intro z hz ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (‖z‖ + ε)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := (add_nonneg (norm_nonneg z) hε.le).trans_lt hm
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 0 < m)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨max m N, fun k hk ↦ ?_⟩
  have hm_mem : m ∈ Finset.Icc 1 (k + 1) :=
    Finset.mem_Icc.mpr ⟨hm1, (le_max_left m N).trans (hk.trans (Nat.le_succ k))⟩
  have h1k : ENNReal.ofReal (1 / (k + 1 : ℝ)) < ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_lt_ofReal_iff hε]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((le_max_right m N).trans hk) 1)).trans_lt hN
  have hzD : z ∈ closedBall (0 : ℂ) m := by
    rw [mem_closedBall, dist_zero_right]; linarith [norm_nonneg z]
  have hinf : infEDist z (((Qs k) ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) <
      ENNReal.ofReal ε :=
    ((infEDist_le_frechetDist_of_mem (Or.inl ⟨hz, hzD⟩)).trans
      (frechetDist_symm _ _).le).trans_lt ((hb k m hm_mem).trans h1k)
  obtain ⟨w, hw, hdw⟩ := (infEDist_lt_ofReal_iff hε).mp hinf
  rcases hw with ⟨hwΓ, _⟩ | hwf
  · exact ⟨w, hwΓ, hdw⟩
  · exfalso
    rw [frontier_closedBall' 0 m, mem_sphere_iff_norm, sub_zero] at hwf
    have htri : (m : ℝ) ≤ ‖z‖ + dist z w := by
      rw [← hwf]; simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w z
    linarith

/-- Upper Fell condition from Fréchet approximation on the balls `closedBall 0 m`, `m ≤ k+1`. -/
private lemma fell_upper_of_frechet_approx {Qs : ℕ → Set ℂ} {Λ : Set ℂ} (hΛ_closed : IsClosed Λ)
    (hb : ∀ k : ℕ, ∀ m ∈ Finset.Icc 1 (k + 1),
      frechetDist ((Qs k ∩ closedBall 0 m) ∪ frontier (closedBall 0 m))
        ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) < ENNReal.ofReal (1 / (k + 1 : ℝ))) :
    ∀ (σ : ℕ → ℕ) (w : ℕ → ℂ) (z : ℂ), StrictMono σ → (∀ j, w j ∈ Qs (σ j)) →
      Tendsto w atTop (𝓝 z) → z ∈ Λ := by
  intro ρ w z hρ hw hwlim
  rw [← hΛ_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (‖z‖ + 1)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := (add_nonneg (norm_nonneg z) zero_le_one).trans_lt hm
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 0 < m)
  set r : ℝ := min (ε / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  have h_ev1 : ∀ᶠ j in atTop, dist (w j) z < r :=
    (Metric.tendsto_nhds.mp hwlim) r hr
  have h_ev2 : ∀ᶠ j in atTop, max m N ≤ ρ j :=
    hρ.tendsto_atTop.eventually (eventually_ge_atTop (max m N))
  obtain ⟨j, hj1, hj2⟩ := (h_ev1.and h_ev2).exists
  have hw_norm : ‖w j‖ < m - 1 / 2 := by
    have htri : ‖w j‖ ≤ ‖z‖ + dist (w j) z := by
      simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (w j) z
    linarith [min_le_right (ε / 2) (1 / 4)]
  have hwD : w j ∈ closedBall (0 : ℂ) m := by
    rw [mem_closedBall, dist_zero_right]; linarith
  have hm_mem : m ∈ Finset.Icc 1 (ρ j + 1) :=
    Finset.mem_Icc.mpr ⟨hm1, (le_max_left m N).trans (hj2.trans (Nat.le_succ _))⟩
  have h1r : ENNReal.ofReal (1 / (ρ j + 1 : ℝ)) < ENNReal.ofReal r := by
    rw [ENNReal.ofReal_lt_ofReal_iff hr]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((le_max_right m N).trans hj2) 1)).trans_lt hN
  have hinf : infEDist (w j) ((Λ ∩ closedBall 0 m) ∪ frontier (closedBall 0 m)) <
      ENNReal.ofReal r :=
    (infEDist_le_frechetDist_of_mem (Or.inl ⟨hw j, hwD⟩)).trans_lt
      ((hb (ρ j) m hm_mem).trans h1r)
  obtain ⟨q, hq, hdq⟩ := (infEDist_lt_ofReal_iff hr).mp hinf
  rcases hq with ⟨hqΛ, _⟩ | hqf
  · refine ⟨q, hqΛ, ?_⟩
    calc dist z q ≤ dist (w j) z + dist (w j) q := by
          rw [dist_comm (w j) z]; exact dist_triangle _ _ _
      _ < r + r := add_lt_add hj1 hdq
      _ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
  · exfalso
    rw [frontier_closedBall' 0 m, mem_sphere_iff_norm, sub_zero] at hqf
    have htri : (m : ℝ) ≤ ‖w j‖ + dist (w j) q := by
      rw [← hqf]; simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' q (w j)
    linarith [min_le_right (ε / 2) (1 / 4)]

/-- Compactness of `W(Γ, φ)` (p. 255): every sequence `((Γ_j, φ_j))` in `WeakLimitSet μ Γ` has a
subsequence converging compactwise to an element of `WeakLimitSet μ Γ`. -/
theorem weakLimitSet_compact {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ)
    (ps : ℕ → Set ℂ × (ℂ → ℝ)) (hps : ∀ j, ps j ∈ WeakLimitSet μ Γ) :
    ∃ (σ : ℕ → ℕ) (Λ : Set ℂ) (ψ : ℂ → ℝ), StrictMono σ ∧ (Λ, ψ) ∈ WeakLimitSet μ Γ ∧
      TendstoCompactwise (fun j ↦ (ps (σ j)).1) Λ ∧
      TendstoLocallyUniformly (fun j ↦ (ps (σ j)).2) ψ atTop := by
  obtain ⟨σ₁, Λ, hσ₁, hΛ_closed, hΛ_conv⟩ := exists_subseq_tendstoCompactwise (fun j ↦ (ps j).1)
  have hψ_cont : ∀ j, Continuous (ps (σ₁ j)).2 := fun j ↦ by
    obtain ⟨_, a, _, ha_phi⟩ := hps (σ₁ j)
    obtain ⟨ν, hν⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ ha_phi
    exact hν.subharmonic.continuous
  obtain ⟨C_g, _, hgrowth⟩ := phiTrans_growth hφ
  have hψ_growth : ∀ j z, |(ps (σ₁ j)).2 z| ≤
      C_g * M * (1 + ‖z‖ ^ 2 * Real.log (max 1 ‖z‖)) := fun j z ↦ by
    obtain ⟨_, a, _, ha_phi⟩ := hps (σ₁ j)
    have hpt := ha_phi.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
    exact le_of_tendsto hpt.abs (Eventually.of_forall fun n ↦ hgrowth (a n) z)
  let L_bd : ℝ → ℝ := fun R ↦
    if hR : 0 < R then (phiTrans_equicontinuous hφ hR).choose else 0
  have hψ_lip : ∀ R : ℝ, 0 < R → ∀ j, ∀ z ∈ closedBall (0 : ℂ) R,
      ∀ w ∈ closedBall (0 : ℂ) R, |(ps (σ₁ j)).2 z - (ps (σ₁ j)).2 w| ≤ L_bd R * dist z w := by
    intro R hR j z hz w hw
    obtain ⟨_, a, _, ha_phi⟩ := hps (σ₁ j)
    have hL := (phiTrans_equicontinuous hφ hR).choose_spec.2
    have hL_eq : L_bd R = (phiTrans_equicontinuous hφ hR).choose := by simp [L_bd, hR]
    rw [hL_eq]
    have hz_lim := ha_phi.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
    have hw_lim := ha_phi.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w)
    exact le_of_tendsto (hz_lim.sub hw_lim).abs (Eventually.of_forall fun n ↦ hL (a n) z w hz hw)
  obtain ⟨σ₂, ψ, hσ₂, _, hψ_loc⟩ :=
    exists_subseq_continuous_locallyUniformly
      (K_bd := fun r : ℝ ↦ C_g * M * (1 + r ^ 2 * Real.log (max 1 r)))
      hψ_cont hψ_growth hψ_lip
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ_mono : StrictMono σ := hσ₁.comp hσ₂
  have hΛ_conv' : TendstoCompactwise (fun j ↦ (ps (σ j)).1) Λ :=
    tendstoCompactwise_comp hΛ_conv hσ₂
  have hps' : ∀ j, ps (σ j) ∈ WeakLimitSet μ Γ := fun j ↦ hps (σ j)
  choose b hb_frechet hb_phi using
    exists_translate_close (ps := fun j ↦ ps (σ j)) hps' hΛ_conv' hψ_loc
  have hb_loc : TendstoLocallyUniformly (fun k ↦ phiTrans μ (b k)) ψ atTop :=
    tendstoLocallyUniformly_of_approx hb_phi
  have hb_comp : TendstoCompactwise (fun k ↦ (· - b k) '' Γ) Λ :=
    (tendstoCompactwise_iff_fell hΛ_closed).mpr
      ⟨fell_lower_of_frechet_approx hb_frechet,
        fell_upper_of_frechet_approx hΛ_closed hb_frechet⟩
  exact ⟨σ, Λ, ψ, hσ_mono, ⟨hΛ_closed, b, hb_comp, hb_loc⟩, hΛ_conv', hψ_loc⟩

/-! ### Scaling lemmas and the unit-ball reduction -/

/-- Scaling by a nonnegative real constant scales `‖·‖_{φ,p}` (`1 ≤ p`). -/
lemma fockNorm_real_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (f : ℂ → ℂ) :
    fockNorm φ p (fun z ↦ (c : ℂ) * f z) = ENNReal.ofReal c * fockNorm φ p f := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [fockNorm, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_assoc, ENNReal.ofReal_mul hc]
    rw [ENNReal.mul_iSup]
  · simp only [fockNorm, hp', ↓reduceIte]
    have hsm : (fun z ↦ (c : ℂ) * f z * (Real.exp (-φ z) : ℂ)) =
        (c : ℂ) • (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [smul_eq_mul]; ring
    rw [hsm, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]

/-- Scaling by a nonnegative real constant scales `‖·|Γ‖_{φ,p}` (`1 ≤ p`). -/
lemma seqNorm_real_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (Γ : Set ℂ)
    (f : ℂ → ℂ) :
    seqNorm φ p Γ (fun z ↦ (c : ℂ) * f z) = ENNReal.ofReal c * seqNorm φ p Γ f := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_assoc, ENNReal.ofReal_mul hc]
    simp_rw [ENNReal.mul_iSup]
  · have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, hp', ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_assoc, ENNReal.ofReal_mul hc,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- `𝓕^p_φ` is stable under multiplication by a nonnegative real constant. -/
lemma memFock_real_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemFock φ p f)
    {c : ℝ} (hc : 0 ≤ c) : MemFock φ p (fun z ↦ (c : ℂ) * f z) :=
  ⟨hf.1.const_mul _, by
    rw [fockNorm_real_mul hp hc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

/-- `𝓕^{∞,0}_φ` is stable under multiplication by a nonnegative real constant. -/
lemma memFockZero_real_mul {φ : ℂ → ℝ} {f : ℂ → ℂ} (hf : MemFockZero φ f) {c : ℝ} (hc : 0 ≤ c) :
    MemFockZero φ (fun z ↦ (c : ℂ) * f z) := by
  refine ⟨memFock_real_mul le_top hf.1 hc, ?_⟩
  have heq : (fun z ↦ ‖(c : ℂ) * f z‖ * Real.exp (-φ z)) =
      fun z ↦ c * (‖f z‖ * Real.exp (-φ z)) := by
    ext z
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  rw [heq]
  simpa only [mul_zero] using hf.2.const_mul c

/-- Normalizing a function of finite positive norm gives a function of norm `1`. -/
lemma fockNorm_toReal_inv_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hpos : 0 < fockNorm φ p f) (hne : fockNorm φ p f ≠ ∞) :
    fockNorm φ p (fun z ↦ (((fockNorm φ p f).toReal⁻¹ : ℝ) : ℂ) * f z) = 1 := by
  have hα : 0 < (fockNorm φ p f).toReal := ENNReal.toReal_pos hpos.ne' hne
  calc _ = ENNReal.ofReal (fockNorm φ p f).toReal⁻¹ * ENNReal.ofReal (fockNorm φ p f).toReal := by
        rw [fockNorm_real_mul hp (inv_pos.mpr hα).le, ENNReal.ofReal_toReal hne]
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hα).le, inv_mul_cancel₀ hα.ne',
          ENNReal.ofReal_one]

/-- A lower bound `ε ≤ ‖f|Γ‖` on the unit sphere of a scale-invariant class `P` of functions of
finite norm gives the sampling inequality `‖f‖ ≤ ε⁻¹ ‖f|Γ‖` on all of `P`. -/
lemma fockNorm_le_of_unit_bound {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ} {ε : ℝ}
    (hε : 0 < ε) {P : (ℂ → ℂ) → Prop} (hfin : ∀ f, P f → fockNorm φ p f ≠ ∞)
    (hmul : ∀ f, P f → ∀ c : ℝ, 0 ≤ c → P (fun z ↦ (c : ℂ) * f z))
    (hunit : ∀ f, P f → fockNorm φ p f = 1 → ENNReal.ofReal ε ≤ seqNorm φ p Γ f)
    {f : ℂ → ℂ} (hf : P f) :
    fockNorm φ p f ≤ ENNReal.ofReal ε⁻¹ * seqNorm φ p Γ f := by
  rcases eq_zero_or_pos (fockNorm φ p f) with h0 | hpos
  · simp [h0]
  have hne := hfin f hf
  have hα : 0 < (fockNorm φ p f).toReal := ENNReal.toReal_pos hpos.ne' hne
  have hlow := hunit _ (hmul f hf _ (inv_pos.mpr hα).le) (fockNorm_toReal_inv_mul hp hpos hne)
  rw [seqNorm_real_mul hp (inv_pos.mpr hα).le] at hlow
  calc fockNorm φ p f
      = ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal ε * ENNReal.ofReal (fockNorm φ p f).toReal) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (inv_pos.mpr hε).le,
          ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, ENNReal.ofReal_toReal hne]
    _ ≤ ENNReal.ofReal ε⁻¹ * ((ENNReal.ofReal (fockNorm φ p f).toReal⁻¹ * seqNorm φ p Γ f) *
          ENNReal.ofReal (fockNorm φ p f).toReal) := by gcongr
    _ = ENNReal.ofReal ε⁻¹ * seqNorm φ p Γ f := by
        rw [mul_right_comm (ENNReal.ofReal (fockNorm φ p f).toReal⁻¹),
          ← ENNReal.ofReal_mul (inv_pos.mpr hα).le, inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one,
          one_mul]

/-- Lemma 3 for `p = ∞`. -/
private lemma lemma3_of_top {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hψ : IsBoundedLapWeight ψ ν m M) {a : ℕ → ℂ} {Γ : Set ℂ}
    {C₀ : ℝ≥0} (hC₀ : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) ∞ g →
      fockNorm (phiTrans μ (a j)) ∞ g ≤ C₀ * seqNorm (phiTrans μ (a j)) ∞ ((· - a j) '' Γ) g)
    {Λ : Set ℂ} (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    IsSampling ψ ∞ Λ := by
  rw [isSampling_top_iff_zero hψ Λ]
  obtain ⟨ε, hε, hunit⟩ := lemma3_top_unit hφ hC₀ hΓ_conv hφ_conv
  refine ⟨ε⁻¹.toNNReal, Real.toNNReal_pos.mpr (inv_pos.mpr hε), fun f hf ↦ ?_⟩
  exact fockNorm_le_of_unit_bound le_top hε (P := MemFockZero ψ) (fun _ h ↦ h.1.2.ne)
    (fun _ h c hc ↦ memFockZero_real_mul h hc) hunit hf

/-- Lemma 3 for `1 ≤ p < ∞`. -/
private lemma lemma3_of_finite {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hψ : IsBoundedLapWeight ψ ν m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {Γ : Set ℂ} (hsep : IsSeparated Γ) {a : ℕ → ℂ} {C₀ : ℝ≥0}
    (hC₀ : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) p g →
      fockNorm (phiTrans μ (a j)) p g ≤ C₀ * seqNorm (phiTrans μ (a j)) p ((· - a j) '' Γ) g)
    {Λ : Set ℂ} (hΛ_closed : IsClosed Λ)
    (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    IsSampling ψ p Λ := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sep⟩ := hsep
  have hΓj_sep : ∀ j, ∀ u ∈ (· - a j) '' Γ, ∀ v ∈ (· - a j) '' Γ, u ≠ v → δ₀ ≤ dist u v := by
    rintro j _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (by rw [h])
    simpa [dist_sub_right] using hδ₀_sep u hu v hv huv'
  have hΛ_sep : IsSeparated Λ :=
    ⟨δ₀, hδ₀_pos, isSeparated_of_tendstoCompactwise hΛ_closed hΓ_conv hΓj_sep⟩
  have hΛ_fin : IsFiniteUnionSeparated Λ :=
    ⟨1, fun _ ↦ Λ, fun _ ↦ hΛ_sep, (Set.iUnion_const Λ).symm⟩
  obtain ⟨C_PP, hPP⟩ := plancherel_polya hψ hΛ_fin hp hp'
  set C_PP' : ℝ≥0 := max C_PP 1
  have hPP' : ∀ f : ℂ → ℂ, MemFock ψ p f → seqNorm ψ p Λ f ≤ C_PP' * fockNorm ψ p f :=
    fun f hf ↦ (hPP f hf).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le)
  obtain ⟨ε, hε, hunit⟩ := lemma3_finite_unit hφ hp hp' hδ₀_pos hδ₀_sep hC₀ hΓ_conv hφ_conv
  set C : ℝ≥0 := max C_PP' ⟨ε⁻¹, (inv_pos.mpr hε).le⟩
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · calc (C : ℝ≥0∞)⁻¹ * seqNorm ψ p Λ f
        ≤ (C_PP' : ℝ≥0∞)⁻¹ * seqNorm ψ p Λ f := by
          gcongr; exact le_max_left _ _
      _ ≤ (C_PP' : ℝ≥0∞)⁻¹ * (C_PP' * fockNorm ψ p f) := by gcongr; exact hPP' f hf
      _ = fockNorm ψ p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel
            (ENNReal.coe_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')
            ENNReal.coe_ne_top, one_mul]
  · refine (fockNorm_le_of_unit_bound hp hε (P := MemFock ψ p) (fun _ h ↦ h.2.ne)
      (fun _ h c hc ↦ memFock_real_mul hp h hc) hunit hf).trans ?_
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Lemma 3 (pp. 255–256):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`) and `(Λ, ψ) ∈ W(Γ, φ)`, then `Λ` is a sampling sequence for `𝓕^p_ψ`. -/
theorem lemma3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hW : (Λ, ψ) ∈ WeakLimitSet μ Γ) :
    IsSampling ψ p Λ := by
  obtain ⟨hΛ_closed, a, hΓ_conv, hφ_conv⟩ := hW
  obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hφ_conv
  obtain ⟨C₀, _, hC₀_bd⟩ := hS
  have hC₀_trans : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) p g →
      fockNorm (phiTrans μ (a j)) p g ≤ C₀ * seqNorm (phiTrans μ (a j)) p ((· - a j) '' Γ) g :=
    fun j g hg ↦ ((isSampling_translate_iff hφ (a j) p Γ C₀).mp hC₀_bd g hg).2
  by_cases hp' : p = ∞
  · subst hp'
    exact lemma3_of_top hφ hψ hC₀_trans hΓ_conv hφ_conv
  · exact lemma3_of_finite hφ hψ hp hp' hsep hC₀_trans hΛ_closed hΓ_conv hφ_conv

/-! ### Theorem 3 — Beurling's uniqueness characterization -/

/-- Locally uniform convergence passes to strictly monotone subsequences. -/
lemma tendstoLocallyUniformly_comp_strictMono {F : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (h : TendstoLocallyUniformly F f atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformly (fun j ↦ F (σ j)) f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (h K hK) ε hε)

/-- If `Γ' ⊆ Γ` and the translates `Γ' - a_{σ j}` converge compactwise to `Λ'`, while the
translates `Γ - a_j` converge compactwise to `Λ`, then `Λ' ⊆ Λ`. -/
lemma subset_of_tendstoCompactwise_subseq {Γ' Γ : Set ℂ} (hsub : Γ' ⊆ Γ) {a : ℕ → ℂ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Λ' Λ : Set ℂ} (hΛ'_closed : IsClosed Λ')
    (hΛ_closed : IsClosed Λ)
    (hΛ'_conv : TendstoCompactwise (fun j ↦ (· - a (σ j)) '' Γ') Λ')
    (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ) : Λ' ⊆ Λ := by
  intro z hz
  have hF1 := ((tendstoCompactwise_iff_fell hΛ'_closed).mp hΛ'_conv).1
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N,
      ∃ w ∈ (· - a (σ j)) '' Γ', dist z w < 1 / (k + 1 : ℝ) :=
    fun k ↦ eventually_atTop.mp (hF1 z hz (1 / (k + 1 : ℝ)) (by positivity))
  choose N hN using hN
  let τ : ℕ → ℕ := Nat.rec (N 0) fun k τk ↦ max (τk + 1) (N (k + 1))
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [τ]; omega
  have hτ_ge : ∀ k, N k ≤ τ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hw_ex : ∀ k, ∃ w ∈ (· - a (σ (τ k))) '' Γ', dist z w < 1 / (k + 1 : ℝ) :=
    fun k ↦ hN k (τ k) (hτ_ge k)
  choose w hw_mem hw_dist using hw_ex
  have hw_lim : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (by
      rw [dist_comm]; exact (hw_dist k).le)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_in_Γ : ∀ k, w k ∈ (· - a (σ (τ k))) '' Γ := fun k ↦
    Set.image_mono hsub (hw_mem k)
  exact ((tendstoCompactwise_iff_fell hΛ_closed).mp hΓ_conv).2 (σ ∘ τ) w z
    (hσ.comp hτ_mono) hw_in_Γ hw_lim

/-- Every element `(Λ, ψ)` of `W(Γ, φ)` has `Λ` a set of uniqueness for `𝓕^∞_ψ`, when `Γ` is
sampling for `𝓕^∞_φ` (the forward direction of Theorem 3). -/
lemma isUniquenessSet_of_isSampling_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hS : IsSampling φ ∞ Γ) {Λ : Set ℂ}
    {ψ : ℂ → ℝ} (hW : (Λ, ψ) ∈ WeakLimitSet μ Γ) : IsUniquenessSet ψ ∞ Λ := by
  obtain ⟨hΛ_closed, a, hΓ_conv, hφ_conv⟩ := hW
  intro f hf hvanish
  obtain ⟨Γ', hΓ'_sub, hsep', hS'⟩ := prop2 hφ le_top hS
  obtain ⟨σ, Λ', hσ, hΛ'_closed, hΛ'_conv⟩ :=
    exists_subseq_tendstoCompactwise (fun j ↦ (· - a j) '' Γ')
  have hΛ'_sub : Λ' ⊆ Λ :=
    subset_of_tendstoCompactwise_subseq hΓ'_sub hσ hΛ'_closed hΛ_closed hΛ'_conv hΓ_conv
  have hW' : (Λ', ψ) ∈ WeakLimitSet μ Γ' := ⟨hΛ'_closed, fun j ↦ a (σ j), hΛ'_conv,
    tendstoLocallyUniformly_comp_strictMono hφ_conv hσ⟩
  obtain ⟨C, _, hC⟩ := lemma3 hφ le_top hsep' hS' hW'
  have hseq0 : seqNorm ψ ∞ Λ' f = 0 := by
    simp only [seqNorm, ↓reduceIte]
    refine le_antisymm (iSup₂_le fun γ hγ ↦ ?_) zero_le
    simp [hvanish γ (hΛ'_sub hγ)]
  have hf0 : fockNorm ψ ∞ f = 0 := by
    have hle := (hC f hf).2
    rw [hseq0, mul_zero] at hle
    exact le_antisymm hle zero_le
  ext z
  have hz : ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) ≤ 0 := by
    rw [← hf0]
    simp only [fockNorm, ↓reduceIte]
    exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w))) z
  have hle0 : ‖f z‖ * Real.exp (-ψ z) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (le_antisymm hz zero_le)
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hle0 (Real.exp_pos _))

/-- If `Γ` is not sampling for `𝓕^∞_φ`, then for each `j` there is a normalized `f ∈ 𝓕^∞_φ`
with `‖f‖ = 1` and `|f| e^{-φ} ≤ 1/(j+1)` on `Γ`. -/
lemma exists_normalized_of_not_isSampling_top {φ : ℂ → ℝ} {Γ : Set ℂ}
    (hnotS : ¬ IsSampling φ ∞ Γ) (j : ℕ) :
    ∃ f : ℂ → ℂ, MemFock φ ∞ f ∧ fockNorm φ ∞ f = 1 ∧
      ∀ γ ∈ Γ, ‖f γ‖ * Real.exp (-φ γ) ≤ 1 / (j + 1 : ℝ) := by
  simp only [IsSampling, not_exists, not_and, not_forall, not_le] at hnotS
  obtain ⟨f, hf, hbad⟩ := hnotS ((j : ℝ≥0) + 1) (by positivity)
  have hbad' : (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ f < fockNorm φ ∞ f :=
    hbad (fun h ↦ (h rfl).elim)
  have hf_pos : 0 < fockNorm φ ∞ f := lt_of_le_of_lt zero_le hbad'
  have hf_ne_top : fockNorm φ ∞ f ≠ ∞ := hf.2.ne
  have hα : 0 < (fockNorm φ ∞ f).toReal := ENNReal.toReal_pos hf_pos.ne' hf_ne_top
  set α : ℝ := (fockNorm φ ∞ f).toReal
  let F : ℂ → ℂ := fun z ↦ ((α⁻¹ : ℝ) : ℂ) * f z
  have hF_one : fockNorm φ ∞ F = 1 := fockNorm_toReal_inv_mul le_top hf_pos hf_ne_top
  refine ⟨F, memFock_real_mul le_top hf (inv_pos.mpr hα).le, hF_one, fun γ hγ ↦ ?_⟩
  have hseq_lt : (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ F < 1 := by
    rw [seqNorm_real_mul le_top (inv_pos.mpr hα).le, mul_left_comm]
    calc ENNReal.ofReal α⁻¹ * ((((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ f)
        < ENNReal.ofReal α⁻¹ * ENNReal.ofReal α := by
          rw [ENNReal.ofReal_toReal hf_ne_top]
          exact (ENNReal.mul_lt_mul_iff_right
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα)).ne'
            ENNReal.ofReal_ne_top).mpr hbad'
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hα).le, inv_mul_cancel₀ hα.ne',
            ENNReal.ofReal_one]
  have hγ_le : ENNReal.ofReal ((j + 1 : ℝ) * (‖F γ‖ * Real.exp (-φ γ))) ≤ 1 := by
    have h1 : ENNReal.ofReal (‖F γ‖ * Real.exp (-φ γ)) ≤ seqNorm φ ∞ Γ F := by
      simp only [seqNorm, ↓reduceIte]
      exact le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (‖F x‖ * Real.exp (-φ x))) γ hγ
    calc ENNReal.ofReal ((j + 1 : ℝ) * (‖F γ‖ * Real.exp (-φ γ)))
        = (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (‖F γ‖ * Real.exp (-φ γ)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          push_cast; rfl
      _ ≤ (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ F := by gcongr
      _ ≤ 1 := hseq_lt.le
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hγ_le
  rwa [le_div_iff₀ (by positivity : (0 : ℝ) < j + 1), mul_comm]

/-- A function of norm `1` in `𝓕^∞_φ` has a point where `|f| e^{-φ} > 1/2`. -/
lemma exists_point_of_fockNorm_one {φ : ℂ → ℝ} {f : ℂ → ℂ} (h : fockNorm φ ∞ f = 1) :
    ∃ a : ℂ, 1 / 2 < ‖f a‖ * Real.exp (-φ a) := by
  have h12_lt : ENNReal.ofReal (1 / 2) < fockNorm φ ∞ f := by
    rw [h, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  simp only [fockNorm, ↓reduceIte] at h12_lt
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp h12_lt
  refine ⟨a, ?_⟩
  by_contra hle; push Not at hle
  exact ha.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- The weight identity for a translate: `‖e^{q(z)} f(z+ζ)‖ e^{-φ_ζ(z)} = ‖f(z+ζ)‖ e^{-φ(z+ζ)}`
when `Re q = φ_ζ - φ(· + ζ)`. -/
lemma norm_cexp_mul_mul_exp_neg_phiTrans {φ : ℂ → ℝ} {μ : Measure ℂ} {ζ : ℂ} {q : ℂ → ℂ}
    (hq : ∀ z, (q z).re = phiTrans μ ζ z - φ (z + ζ)) (f : ℂ → ℂ) (z : ℂ) :
    ‖Complex.exp (q z) * f (z + ζ)‖ * Real.exp (-phiTrans μ ζ z) =
      ‖f (z + ζ)‖ * Real.exp (-φ (z + ζ)) := by
  simp only [norm_mul, Complex.norm_exp, hq z]
  rw [mul_right_comm _ ‖f (z + ζ)‖, ← Real.exp_add, mul_comm _ ‖f (z + ζ)‖]
  congr 2; ring

/-- If `Γ` is not sampling for `𝓕^∞_φ`, there are translates `g_j` of normalized functions with
`|g_j| ≤ e^{φ_{a_j}}`, `|g_j(0)| e^{-φ_{a_j}(0)} > 1/2`, and `|g_j| e^{-φ_{a_j}} ≤ 1/(j+1)` on
`Γ - a_j`. -/
lemma exists_failing_translates {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hnotS : ¬ IsSampling φ ∞ Γ) :
    ∃ (a : ℕ → ℂ) (gs : ℕ → ℂ → ℂ), (∀ j, Differentiable ℂ (gs j)) ∧
      (∀ j z, ‖gs j z‖ ≤ 1 * Real.exp (phiTrans μ (a j) z)) ∧
      (∀ j, 1 / 2 < ‖gs j 0‖ * Real.exp (-phiTrans μ (a j) 0)) ∧
      ∀ j, ∀ w ∈ (· - a j) '' Γ,
        ‖gs j w‖ * Real.exp (-phiTrans μ (a j) w) ≤ 1 / (j + 1 : ℝ) := by
  choose fs hfs_mem hfs_one hfs_Γ using exists_normalized_of_not_isSampling_top hnotS
  choose a ha_pos using fun j ↦ exists_point_of_fockNorm_one (hfs_one j)
  choose q hq_diff hq_re using fun j ↦ exists_translation_holo hφ (a j)
  let gs : ℕ → ℂ → ℂ := fun j z ↦ Complex.exp (q j z) * fs j (z + a j)
  have key : ∀ j z, ‖gs j z‖ * Real.exp (-phiTrans μ (a j) z) =
      ‖fs j (z + a j)‖ * Real.exp (-φ (z + a j)) := fun j z ↦
    norm_cexp_mul_mul_exp_neg_phiTrans (hq_re j) (fs j) z
  refine ⟨a, gs, fun j ↦ (hq_diff j).cexp.mul ((hfs_mem j).1.comp
    (differentiable_id.add_const (a j))), fun j z ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h : ‖gs j z‖ * Real.exp (-phiTrans μ (a j) z) ≤ 1 := by
      rw [key]; exact norm_mul_exp_le_one_of_fockNorm_one (hfs_one j) _
    calc ‖gs j z‖ = (‖gs j z‖ * Real.exp (-phiTrans μ (a j) z)) *
          Real.exp (phiTrans μ (a j) z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (phiTrans μ (a j) z) := by gcongr
  · rw [key, zero_add]; exact ha_pos j
  · rintro j _ ⟨γ, hγ, rfl⟩
    rw [key, sub_add_cancel]; exact hfs_Γ j γ hγ

/-- Mean value estimate for the exponential: `|eˣ - eʸ| ≤ e^B |x - y|` for `x, y ≤ B`. -/
lemma abs_exp_sub_exp_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  have hmv : ∀ a b : ℝ, a ≤ b → b ≤ B → Real.exp b - Real.exp a ≤ Real.exp B * (b - a) := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
        Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
      rw [Real.deriv_exp, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (hc.2.le.trans hb)) (sub_nonneg.mpr hab)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)), neg_sub, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmv x y hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hmv y x hyx hx

/-- Real-variable estimate behind uniform convergence of `‖g_j‖ e^{-ψ_j}`: product perturbation
`|u s - v t| < δ` from `|u - v| < δ/(2C)`, `|s - t| < δ/(2(B+1))`, `s ≤ C`, `v ≤ B`. -/
lemma abs_mul_sub_mul_lt {u v s t C B δ : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hs0 : 0 ≤ s)
    (hv0 : 0 ≤ v) (hsC : s ≤ C) (hvB : v ≤ B) (hu : |u - v| < δ / (2 * C))
    (hst : |s - t| < δ / (2 * (B + 1))) : |u * s - v * t| < δ := by
  have heq : u * s - v * t = (u - v) * s + v * (s - t) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hv0]
  have h1 : |u - v| * s < δ / 2 :=
    calc |u - v| * s ≤ |u - v| * C := mul_le_mul_of_nonneg_left hsC (abs_nonneg _)
      _ < δ / (2 * C) * C := mul_lt_mul_of_pos_right hu hC
      _ = δ / 2 := by field_simp
  have h2 : v * |s - t| < δ / 2 :=
    calc v * |s - t| ≤ (B + 1) * |s - t| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (B + 1) * (δ / (2 * (B + 1))) := mul_lt_mul_of_pos_left hst (by linarith)
      _ = δ / 2 := by field_simp
  linarith

/-- Uniform convergence of `‖g_j‖ e^{-ψ_j}` on a compact set. -/
lemma tendstoUniformlyOn_norm_mul_exp_neg {gs : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {ps : ℕ → ℂ → ℝ}
    {ψ : ℂ → ℝ} (hg : Differentiable ℂ g) (hψ : Continuous ψ)
    (hg_loc : TendstoLocallyUniformly gs g atTop) (hp_loc : TendstoLocallyUniformly ps ψ atTop)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j w ↦ ‖gs j w‖ * Real.exp (-ps j w))
      (fun w ↦ ‖g w‖ * Real.exp (-ψ w)) atTop K := by
  have hg_unif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hg_loc) K hK
  have hp_unif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hp_loc) K hK
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hg_unif hp_unif ⊢
  intro δ hδ
  have hC : 0 < Real.exp (Bψ + 1) := Real.exp_pos _
  have hδ₁ : 0 < min 1 (δ / (2 * Real.exp (Bψ + 1))) := lt_min one_pos (by positivity)
  have hδ₂ : 0 < min 1 (δ / (2 * (max Bg 0 + 1) * Real.exp (Bψ + 1))) :=
    lt_min one_pos (by positivity)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hg_unif _ hδ₁)
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hp_unif _ hδ₂)
  refine eventually_atTop.mpr ⟨max J₁ J₂, fun j hj w hw ↦ ?_⟩
  have hgw := hJ₁ j ((le_max_left J₁ J₂).trans hj) w hw
  have hpw := hJ₂ j ((le_max_right J₁ J₂).trans hj) w hw
  have hd : |ps j w - ψ w| < min 1 (δ / (2 * (max Bg 0 + 1) * Real.exp (Bψ + 1))) := by
    simpa only [Real.dist_eq, abs_sub_comm] using hpw
  have hd1 : |ps j w - ψ w| ≤ 1 := hd.le.trans (min_le_left _ _)
  have hx : -ps j w ≤ Bψ + 1 := by linarith [(abs_le.mp hd1).1, (abs_le.mp (hBψ w hw)).1]
  have hy : -ψ w ≤ Bψ + 1 := by linarith [(abs_le.mp (hBψ w hw)).1]
  have hst : |Real.exp (-ps j w) - Real.exp (-ψ w)| < δ / (2 * (max Bg 0 + 1)) :=
    calc _ ≤ Real.exp (Bψ + 1) * |ps j w - ψ w| := by
          have := abs_exp_sub_exp_le hx hy
          rwa [neg_sub_neg, abs_sub_comm (ψ w) (ps j w)] at this
      _ < Real.exp (Bψ + 1) * min 1 (δ / (2 * (max Bg 0 + 1) * Real.exp (Bψ + 1))) :=
          mul_lt_mul_of_pos_left hd hC
      _ ≤ Real.exp (Bψ + 1) * (δ / (2 * (max Bg 0 + 1) * Real.exp (Bψ + 1))) := by
          gcongr; exact min_le_right _ _
      _ = δ / (2 * (max Bg 0 + 1)) := by field_simp
  have hu : |‖gs j w‖ - ‖g w‖| < δ / (2 * Real.exp (Bψ + 1)) :=
    (abs_norm_sub_norm_le _ _).trans_lt (by
      rw [← dist_eq_norm, dist_comm]; exact hgw.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_mul_sub_mul_lt hC (le_max_right _ _) (Real.exp_pos _).le (norm_nonneg _)
    (Real.exp_le_exp.mpr hx) ((hBg w hw).trans (le_max_left _ _)) hu hst

/-- A locally uniform limit `g` of `g_j`, with `|g_j| e^{-ψ_j} ≤ δ_j → 0` on sets `Q_j ⇀ Λ`,
satisfies `g = 0` on `Λ`. -/
lemma vanish_of_tendstoCompactwise_limit {Qs : ℕ → Set ℂ} {Λ : Set ℂ} (hΛ : IsClosed Λ)
    (hconv : TendstoCompactwise Qs Λ) {gs : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {ps : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hg : Differentiable ℂ g) (hψ : Continuous ψ)
    (hg_loc : TendstoLocallyUniformly gs g atTop) (hp_loc : TendstoLocallyUniformly ps ψ atTop)
    {δs : ℕ → ℝ} (hδ : Tendsto δs atTop (𝓝 0))
    (hbd : ∀ j, ∀ w ∈ Qs j, ‖gs j w‖ * Real.exp (-ps j w) ≤ δs j) :
    ∀ l ∈ Λ, g l = 0 := by
  intro l hl
  suffices hzero : ‖g l‖ * Real.exp (-ψ l) = 0 from
    norm_eq_zero.mp (mul_eq_zero.mp hzero |>.resolve_right (Real.exp_pos _).ne')
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (by positivity)
  rw [zero_add]
  have hK : IsCompact (closedBall l 1) := isCompact_closedBall l 1
  have h_unif_w := tendstoUniformlyOn_norm_mul_exp_neg hg hψ hg_loc hp_loc hK
  have hF1 := ((tendstoCompactwise_iff_fell hΛ).mp hconv).1 l hl
  have h_unif_ev : ∀ᶠ j in atTop, ∀ w ∈ closedBall l 1,
      |‖g w‖ * Real.exp (-ψ w) - ‖gs j w‖ * Real.exp (-ps j w)| < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp h_unif_w (ε / 3) (by positivity)
  have h_cont_gψ : ContinuousAt (fun w : ℂ ↦ ‖g w‖ * Real.exp (-ψ w)) l :=
    (hg.continuous.norm.mul hψ.neg.rexp).continuousAt
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp h_cont_gψ (ε / 3) (by positivity)
  have hw_r_ev : ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist l w < min r 1 :=
    hF1 (min r 1) (lt_min hr one_pos)
  have hδ_ev : ∀ᶠ j in atTop, δs j < ε / 3 := hδ.eventually (gt_mem_nhds (by positivity))
  obtain ⟨j, ⟨w, hw_mem, hw_dist⟩, hj_unif, hj_δ⟩ := (hw_r_ev.and (h_unif_ev.and hδ_ev)).exists
  have hwK : w ∈ closedBall l 1 := mem_closedBall.mpr
    (by rw [dist_comm]; exact (hw_dist.trans_le (min_le_right _ _)).le)
  have h1 : ‖gs j w‖ * Real.exp (-ps j w) < ε / 3 := (hbd j w hw_mem).trans_lt hj_δ
  have h2 := hj_unif w hwK
  have h3 : |‖g l‖ * Real.exp (-ψ l) - ‖g w‖ * Real.exp (-ψ w)| < ε / 3 := by
    have hd := hr_lt (by rw [dist_comm]; exact hw_dist.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, abs_sub_comm] at hd
  linarith [(abs_lt.mp h2).2, (abs_lt.mp h3).2]

/-- Compactness step for Theorem 3 (⇐): from translates `g_j` (with `|g_j| ≤ e^{φ_{a_j}}`) one
extracts a subsequence along which `Γ - a_{σ j} ⇀ Λ`, `φ_{a_{σ j}} → ψ` and `g_{σ j} → g`
locally uniformly. -/
private lemma exists_subseq_limit_of_translates {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} {a : ℕ → ℂ} {gs : ℕ → ℂ → ℂ}
    (hgs_diff : ∀ j, Differentiable ℂ (gs j))
    (hgs_bd : ∀ j z, ‖gs j z‖ ≤ 1 * Real.exp (phiTrans μ (a j) z)) :
    ∃ (σ : ℕ → ℕ) (Λ : Set ℂ) (ψ : ℂ → ℝ) (g : ℂ → ℂ), StrictMono σ ∧ IsClosed Λ ∧
      TendstoCompactwise (fun j ↦ (· - a (σ j)) '' Γ) Λ ∧
      TendstoLocallyUniformly (fun j ↦ phiTrans μ (a (σ j))) ψ atTop ∧ Continuous ψ ∧
      Differentiable ℂ g ∧ TendstoLocallyUniformly (fun j ↦ gs (σ j)) g atTop ∧
      ∀ z, ‖g z‖ ≤ 1 * Real.exp (ψ z) := by
  obtain ⟨σ₁, ψ, ν, hσ₁, hφ_loc₁, hψ⟩ := exists_subseq_phiTrans_tendsto hφ a
  obtain ⟨τ₂, Λ, hτ₂, hΛ_closed, hΓ_conv₂⟩ :=
    exists_subseq_tendstoCompactwise (fun j ↦ (· - a (σ₁ j)) '' Γ)
  have hφ_loc₂ := tendstoLocallyUniformly_comp_strictMono hφ_loc₁ hτ₂
  obtain ⟨τ₃, g, hτ₃, hg_diff, hg_loc, hg_bd⟩ := exists_subseq_tendstoLocallyUniformly_fock
    hφ_loc₂ hψ.subharmonic.continuous (fun j ↦ hgs_diff (σ₁ (τ₂ j)))
    (fun j z ↦ hgs_bd (σ₁ (τ₂ j)) z)
  exact ⟨fun j ↦ σ₁ (τ₂ (τ₃ j)), Λ, ψ, g, (hσ₁.comp hτ₂).comp hτ₃, hΛ_closed,
    tendstoCompactwise_comp hΓ_conv₂ hτ₃, tendstoLocallyUniformly_comp_strictMono hφ_loc₂ hτ₃,
    hψ.subharmonic.continuous, hg_diff, hg_loc, hg_bd⟩

/-- The contradiction data for Theorem 3 (⇐): from failing translates one obtains
`(Λ, ψ) ∈ W(Γ, φ)` and a nonzero `g ∈ 𝓕^∞_ψ` vanishing on `Λ`. -/
lemma exists_weakLimit_vanishing_of_failing {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} {a : ℕ → ℂ} {gs : ℕ → ℂ → ℂ}
    (hgs_diff : ∀ j, Differentiable ℂ (gs j))
    (hgs_bd : ∀ j z, ‖gs j z‖ ≤ 1 * Real.exp (phiTrans μ (a j) z))
    (hgs_0 : ∀ j, 1 / 2 < ‖gs j 0‖ * Real.exp (-phiTrans μ (a j) 0))
    (hgs_Γ : ∀ j, ∀ w ∈ (· - a j) '' Γ,
      ‖gs j w‖ * Real.exp (-phiTrans μ (a j) w) ≤ 1 / (j + 1 : ℝ)) :
    ∃ (Λ : Set ℂ) (ψ : ℂ → ℝ) (g : ℂ → ℂ), (Λ, ψ) ∈ WeakLimitSet μ Γ ∧ MemFock ψ ∞ g ∧
      g ≠ 0 ∧ ∀ l ∈ Λ, g l = 0 := by
  obtain ⟨σ, Λ, ψ, g, hσ, hΛ_closed, hΓ_conv, hφ_loc, hψc, hg_diff, hg_loc, hg_bd⟩ :=
    exists_subseq_limit_of_translates hφ (Γ := Γ) hgs_diff hgs_bd
  refine ⟨Λ, ψ, g, ⟨hΛ_closed, fun j ↦ a (σ j), hΓ_conv, hφ_loc⟩, ⟨hg_diff, ?_⟩, ?_, ?_⟩
  · simp only [fockNorm, ↓reduceIte]
    refine (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt (ENNReal.ofReal_lt_top (r := 1))
    calc ‖g z‖ * Real.exp (-ψ z)
        ≤ (1 * Real.exp (ψ z)) * Real.exp (-ψ z) := by gcongr; exact hg_bd z
      _ = 1 := by rw [one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · intro h0
    have hg_lim0 : Tendsto (fun j ↦ ‖gs (σ j) 0‖) atTop (𝓝 ‖g 0‖) :=
      (hg_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0)).norm
    have hφ_lim0 : Tendsto (fun j ↦ Real.exp (-phiTrans μ (a (σ j)) 0)) atTop
        (𝓝 (Real.exp (-ψ 0))) :=
      ((hφ_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0)).neg).rexp
    have hg_0 : 1 / 2 ≤ ‖g 0‖ * Real.exp (-ψ 0) :=
      ge_of_tendsto (hg_lim0.mul hφ_lim0) (Eventually.of_forall fun j ↦ (hgs_0 (σ j)).le)
    rw [h0, Pi.zero_apply, norm_zero, zero_mul] at hg_0
    linarith
  · exact vanish_of_tendstoCompactwise_limit hΛ_closed hΓ_conv hg_diff hψc hg_loc hφ_loc
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
      (fun j w hw ↦ hgs_Γ (σ j) w hw)

/-- **Theorem 3 (p. 256):** A closed set `Γ ⊆ ℂ` is sampling for `𝓕^∞_φ` if and only if for every
`(Λ, ψ) ∈ W(Γ, φ)`, `Λ` is a set of uniqueness for `𝓕^∞_ψ`. -/
theorem theorem3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (_hΓ : IsClosed Γ) :
    IsSampling φ ∞ Γ ↔ ∀ p ∈ WeakLimitSet μ Γ, IsUniquenessSet p.2 ∞ p.1 := by
  constructor
  · intro hS ⟨Λ, ψ⟩ hW
    exact isUniquenessSet_of_isSampling_top hφ hS hW
  · intro huniq
    by_contra hnotS
    obtain ⟨a, gs, hgs_diff, hgs_bd, hgs_0, hgs_Γ⟩ := exists_failing_translates hφ hnotS
    obtain ⟨Λ, ψ, g, hW, hg, hg_ne, hg_vanish⟩ :=
      exists_weakLimit_vanishing_of_failing hφ hgs_diff hgs_bd hgs_0 hgs_Γ
    exact hg_ne (huniq (Λ, ψ) hW g hg hg_vanish)

end BD
