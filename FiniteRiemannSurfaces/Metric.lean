/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric.Basic
public import FiniteRiemannSurfaces.Metric.Disc
public import FiniteRiemannSurfaces.Metric.Local

/-!
# The Kobayashi distance and density of an open set (blueprint M03)

The statements and their proofs are in three files:

* `FiniteRiemannSurfaces.Metric.Basic`: discs, chains, the axioms of a distance, holomorphic
  maps, change of chart for the density, finiteness in a connected set;
* `FiniteRiemannSurfaces.Metric.Disc`: the unit disc, almost geodesics, connected hyperbolic
  discs;
* `FiniteRiemannSurfaces.Metric.Local`: semicontinuity of the density, comparison with charts,
  continuity of the distance, the length of a smooth form.
-/
