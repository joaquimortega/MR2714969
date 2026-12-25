# rv11: statements written after the earlier reviews, against the thesis

Status: COMPLETE. Source files only read. Pages are the printed ones of `tesi.pdf`; the text was searched in `literature/CHAP*.TEX` (`tex_vs_pdf.md`: no difference of mathematics or wording). Errata from `NOTEBOOK.md` are not counted.
The two restatements below type-check (`scratch/rv11_x.lean`; only the header linter warns).

## Problems

### P1. `Tesi.Chapter2.exists_amar_example` (Chapter2/Complements/AmarFunction.lean:292): the docstring claims more than the statement
Thesis (ch. 2 §2, Example after Theorem 2.3, E. Amar, p. 71): `f ∈ L²(𝔻) ∩ H(𝔻)`, `X = Z(g)`, `k = g (z₂² - z₁)²` is bounded, `Y = Z(k) = X ∪ 2{z₂² = z₁}`,
and `X` meets `Δ_r` as `Y` does.
The docstring says "with `f ∈ L²(𝔻)`", but no conjunct of the statement says so: `f` is only holomorphic and `≢ 0`. The relation between the divisors of `g` and `k`
is also absent (it is in `example_amar_bounded`, which needs the `L²` bound that this theorem does not export, so a reader cannot apply it to this `f`).
Repair (the proof takes the three new conjuncts from `exists_amar_function` and `example_amar_bounded`):
```lean
theorem exists_amar_example :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧
      (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2)) < ∞ ∧
      (¬ ∃ h : ℂ × ℂ → ℂ, COC.IsBoundedHolomorphicOn h (ball 0 1) ∧
        {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} =
          {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0}) ∧
      COC.IsBoundedHolomorphicOn
        (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1) ∧
      COC.DivisorLEOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2))
        (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1) ∧
      COC.SameDivisorOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
        (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} := by
  obtain ⟨f, a, L, hf, hf0, hL0, hL, hinj, haD, ha0, hdiv⟩ := exists_amar_function
  have h := example_amar_bounded hf hL0 hL (r := 0) le_rfl
  exact ⟨f, hf, hf0, hL.trans_lt ENNReal.ofReal_lt_top,
    example_amar_not_zeroSet hf0 hinj haD ha0 hdiv, h.1, h.2.2.1, h.2.2.2.1⟩
```
Comparator: at the time of this review `exists_amar_example` and `exists_amar_function` are in `comparator/challenge.json` but not in `comparator/config.json`
(generated, older: 10:41 against 10:48), so `lake comparator` would not check them yet. After the repair, rerun `scripts/make_challenge.py`.

### P2. Theorem 4.1 of chapter 1 (Chapter1/Toeplitz/Theorem41.lean): (5) ⇒ (1), (2), (3) is missing at `p = 1`
The thesis (ch. 1 §4, Theorem 4.1, pp. 26-27) states the equivalence for `1 ≤ p < ∞`. The corrected thesis (`fixed/tesi_corregida.tex`) says "(5) implies (1)-(3) and, if `p > 1`, is equivalent".
In Lean, the only statement that starts from (5) with `dm` is `theorem4_1_berezin` (line 378), which assumes `1 < p`. So at `p = 1` the true implication (5) ⇒ (1)
is not among the `theorem4_1_*`. Only (1) ⇒ (5) fails there. The mathematics is already available (`BrOC.Disc.theorem4_4_ea`).
Repair: add
```lean
/-- **Theorem 4.1 of chapter 1**, (5) ⇒ (1), `1 ≤ p < ∞`. -/
theorem theorem4_1_five_one {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (h : ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞) :
    ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ :=
  BrOC.Disc.theorem4_4_ea (zero_le_one.trans hp) h _ ⟨by norm_num, by norm_num⟩
```
(2) and (3) then follow from `theorem4_1` (the finiteness of `ν` on compact sets follows from (1), `BrOC.Disc.measure_lt_top_of_bergmanRatio`).
Add it to the module docstring, `comparator/` and `formalization.yaml`.

## Documentation

### D1. Module docstring of Chapter1/Toeplitz/Theorem41.lean (line 13): `Δ(z, 1/2)` is not defined
It reads like a pseudo-hyperbolic disc, but `bergmanRatio ν (1/2) z` uses the Euclidean `ball z ((1-‖z‖)/2)`. Proposed wording:
"With `A(z) = ν(D(z, (1-|z|)/2)) (1-|z|)⁻²`, where `D(z, r)` is the Euclidean disc". The thesis writes item (1) with the pseudo-hyperbolic `D_z(ε)`.
I saw no statement in `theorem4_1_*` linking the two forms; it looks derivable from `theorem1_1` applied to `weightedMeasure ν` and item (2) (not checked in Lean).

No vacuity, junk-value or quantifier-order problem was found.

## Verdicts

| declaration | verdict | reason |
|---|---|---|
| `beller_inclusions` (Ch1/Remarks:34) | OK | §7, p. 32 ff. `RB_p ⊂ B_p ⊂ AB_p`, `1 ≤ p`. `log 0 = 0` at the zeros is on a null set; `posLog ‖f‖` is continuous, so the inner integral is genuine. |
| `beller_classes_one` (:39) | OK | §7. The thesis claims `B_1 = RB_1`; the extra `B_1 = AB_1` is a true strengthening. |
| `zeros_subsequence_memW` (:46) | OK | §7 "Subsuccessions de zeros", p. 35. Multiplicities are counted by `IsZeroSeqOf`. |
| `beller_example` (:79) | OK with note | §7, with the recorded sign correction. All three claims are there. The thesis also says that `AB_p` is wider than `B_p` ("com veurem"); A search for `¬ MemB` in `TesiOrtegaCerda` and `BrunaOrtegaCerda` finds no statement of that strictness. Not blocking: the displayed claim is the inclusions. |
| `remark_theorem1_1` (:228) | OK with note | Remark after the proof of Theorem 1.1, p. 21. Equivalence of finiteness (`D_w = D_w(ε)` pseudo-hyperbolic, `p ≥ 1`). The remark also says the two integrals are comparable (`≃`); only finiteness is stated. |
| `lemma1_3_lintegral` (:344) | OK | Lemma 1.3 (Schur), p. 21, with the recorded misprint and `SFinite`. `C ≤ 0` does not make it false or empty. |
| `example_finiteArea_summable_iff` (FiniteArea:35) | OK with note | §2, Example of finite area, pp. 68-69. The area of the line is `2·lens` (correct: graph of an isometry). That identification is not formalized, as the docstring says. The thesis says "comparable"; here summability only (the two-sided bound per line is `example_finiteArea_area`). |
| `example_finiteArea_exists` (:57) | OK | Corrected claim (zero set exactly `E`, recorded). Hypotheses are witnessed, `f ≡ 0` is excluded by the set equality, `ball 0 1` in `ℂ × ℂ` is the bidisc. |
| `exists_amar_function` (AmarFunction:270) | OK | `f ∈ L²`, `f ≢ 0`, injective zeros in `𝔻` with `∑(1-|a_i|) = ∞`. |
| `exists_amar_example` (:292) | **PROBLEM** (P1) | docstring claims `f ∈ L²`; statement does not. |
| `xiConst_div_log_tendsto` (Ch3/Remarks:104) | OK | Ch. 3 §3, p. 107. `xiConst` is `∫_{1/2<|ζ|<r} log(1/|ζ|²) dλ` with `dλ = dm/(π(1-|z|²)²)`, as in the thesis; the limit is over `r → 1⁻`. |
| `theorem4_2` (Theorem42:125) | OK with note | Ch. 3 §4, p. 113. Recorded restriction (one variable, `ψ₀ + ∑ log|z-s|²`, smooth compactly supported data, radius 1). `C` depends on `δ` only; `lap` is `∂∂̄`; the sup is off the poles, over a nonempty bounded set. The bound `hfB` at the poles is automatic by continuity, so the junk value adds no hypothesis. The thesis uses radius `ε₀/2`; other radii follow by scaling but are not stated. |
| `bergmanSubmodule`, `BergmanDisc` (BergmanSpace:26, 37) | OK | Classes of `L²(𝔻, dm)` with a holomorphic representative. Equality with `TauCeti.bergmanSpace` is `bergmanSubmodule_eq` (Kernel:145). |
| `value` (BergmanSpace:40) | OK | The representative is unique on `𝔻`; the values off `𝔻` are arbitrary and `IsToeplitz` does not use them. |
| `IsToeplitz` (Defs:31) | OK | Thesis formula, kernel without `1/π`. Testing `f = 1` in `MemLp` forces `ν(𝔻) < ∞`, so the Bochner integral is never junk, also in the theorems with no hypothesis on `ν`. |
| `invArea`, `IsCarlesonFor` (Defs:36, 40) | OK | A constant `C ≤ 0` gives nothing extra (one can enlarge `C`). |
| `theorem4_1_schatten` (Theorem41:343) | OK | (1) ⇔ (4) ⇔ (5) with `dλ` (recorded correction). `MemSchatten` uses approximation numbers with cardinal `rank`, so there is no `finrank = 0` junk; non-compact operators are excluded. |
| `theorem4_1_four_one`, `_four_five` (:364, :371) | OK | (4) ⇒ (1), (5) as printed. |
| `theorem4_1_berezin` (:378) | OK with note | (1) ⇔ (5), `p > 1` (recorded). For `p = 1` see P2. |
| `theorem4_1` (:389) | OK with note | (1) ⇔ (2) ⇔ (3), with `ν` only finite on compacts (weaker than the thesis). (2) is a weak solution `u ∈ L^p`, automatically subharmonic a.e. In (1), `μ(D_z)/|D_z|` is written with the Euclidean disc of radius `(1-|z|)/2`, not with the pseudo-hyperbolic `D_z(ε)` of §1; see D1; `NOTEBOOK.md` does not mention it. |
| `theorem4_1_one_four_false` (:460) | OK | `ν = dm|_𝔻`: (1) and (5) for every `p`, `T_ν = π·Id` not compact. `T` is determined by `IsToeplitz`, so this does refute (1) ⇒ (4). |
