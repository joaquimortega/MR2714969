/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.DiscDensity
import TesiOrtegaCerda.Chapter3.Interpolation.Plane
import TesiOrtegaCerda.Chapter3.Interpolation.PlaneDensity
import TesiOrtegaCerda.Chapter3.Interpolation.Prop44
import TesiOrtegaCerda.Chapter3.Interpolation.Prop44General
import TesiOrtegaCerda.Chapter3.Interpolation.SeipWallsten
import TesiOrtegaCerda.Chapter3.Interpolation.Theorem32

/-!
# Interpolation and sampling (chapter 3, sections 2 to 5)

* `Smoothing`, `Plane`: Theorems 2.3, 2.4 and 4.1, for weights with a bounded distributional
  Laplacian, from the case of `C²` weights.
* `SeipWallsten`: Theorems 2.1 and 2.2, the Bargmann-Fock space.
* `PlaneDensity`: Theorem 4.3, the spaces `F^p_φ`.
* `DiscDensity`, `DiscSufficiency`: Theorem 3.1 and interpolation in the Bergman spaces.
* `DiscNecessity`, `DiscNecessityStability`, `DiscNecessityUniform`, `Theorem32`: Theorem 3.2.
* `Prop44Canonical`, `Prop44Bounded`, `Prop44`: Proposition 4.4 for weights of class `C²`.
* `WeightDefs`, `Prop44Radius`, `Prop44General`: Proposition 4.4 for subharmonic weights and discs
  of any radius.
-/
