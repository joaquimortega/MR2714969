/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.OneVar.Factorization
public import CharpentierOrtegaCerda.OneVar.Jensen
public import CharpentierOrtegaCerda.OneVar.LocalConstancy

/-!
# M03 — One-variable tools: zero counts, factorization, Jensen on annuli

These are the one-variable facts used on the slices `h(·, z₂)`, `h(z₁, ·)` of a holomorphic
function of two variables (blueprint `M03_OneVar.md`).  This file only gathers the imports; the
contract statements live in the files below (namespace `COC`).

* `OneVar/Factorization.lean`:
  - `exists_eq_polynomial_mul`: finiteness of the zeros and the factorization `g = P · e` on a
    disc, `P` a monic polynomial whose roots are the zeros of `g` (with multiplicity) and `e`
    holomorphic without zeros;
  - `log_norm_eval_eq_finsum`: `log |P(w)|` as a sum over the zeros of `g`;
  - `norm_eval_le_two_pow`: `|P(w)| ≤ 2^{deg P}` on the unit circle;
  - `pow_sub_le_norm_eval`: `(|w| - s)^{deg P} ≤ |P(w)|` for roots in `|α| ≤ s ≤ |w|`.
* `OneVar/Jensen.lean`:
  - `zeroCount_eq_circleIntegral`: the argument principle `zeroCount g ρ = (2πi)⁻¹ ∮ g'/g`;
  - `circleAverage_log_norm_sub`: Jensen's formula on an annulus without zeros;
  - `circleAverage_log_norm_mono`: monotonicity of circle means of `log |g|` in the radius.
* `OneVar/LocalConstancy.lean`:
  - `eventually_zeroCount_eq`, `eventually_zeroCount_eq_snd`: local constancy of the zero count
    of a slice under perturbation of the slice and of the radius.
-/

@[expose] public section
