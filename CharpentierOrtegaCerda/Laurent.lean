/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Laurent.Parametric
public import CharpentierOrtegaCerda.Laurent.Projection
public import CharpentierOrtegaCerda.Laurent.TwoVar
public import CharpentierOrtegaCerda.Laurent.Log

/-!
# M04 — Laurent projections and logarithms on products of annuli

Tools for Lemma 3 (blueprint `M04_Laurent.md`).  The divisor form of Lemma 3 is proved by a
Laurent-series argument on a product of annuli instead of the paper's Andersson kernel and Stokes'
formula on `Δ = {|ξ₁| = |ξ₂|}`:

* `Laurent/Parametric.lean`: continuity and holomorphy of parametric circle averages;
* `Laurent/Projection.lean`: the one-variable Laurent projections `lplus`, `lminus` (circle
  averages), Cauchy's formula on an annulus, `P⁻` of disc-holomorphic and of exterior functions;
* `Laurent/TwoVar.lean`: projections in each variable, the identity
  `I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻`, the reflected term `reflectMinus`;
* `Laurent/Log.lean`: holomorphic logarithms on convex sets and on products of annuli.
-/

@[expose] public section
