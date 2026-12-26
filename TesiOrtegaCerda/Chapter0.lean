/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.CechH2
public import TesiOrtegaCerda.Chapter0.Components.Divisor
public import TesiOrtegaCerda.Chapter0.Components.Irreducible.Equivalence
public import TesiOrtegaCerda.Chapter0.Contractible
public import TesiOrtegaCerda.Chapter0.Currents
public import TesiOrtegaCerda.Chapter0.DomainOfHolomorphy
public import TesiOrtegaCerda.Chapter0.Hypersurface
public import TesiOrtegaCerda.Chapter0.Principal
public import TesiOrtegaCerda.Chapter0.Singular.Cech
public import TesiOrtegaCerda.Chapter0.Theorem13

/-!
# Divisors, the problems of Cousin and the theorem of Lelong and Poincaré (chapter 0)

* `Principal`: Theorem 1.1, the second problem of Cousin and principal divisors.
* `CousinOne`: the argument of Theorem 1.2, from the solvability of `∂̄`; the plane and the bidisc.
* `DomainOfHolomorphy`: Theorem 1.2 in domains of holomorphy and in pseudoconvex sets.
* `CechH2`: the first Cousin problem and `Ȟ²(Ω, ℤ) = 0` (Čech cohomology) solve the second one.
* `Contractible`: `Ȟ²(Ω, ℤ) = 0` for contractible sets, for example convex ones.
* `SquarefreePart`: the square-free part of a Weierstrass polynomial.
* `Reduced`, `Hypersurface`: local equations of an analytic set of pure dimension `n - 1`.
* `Theorem13`: Theorem 1.3 in pseudoconvex sets with `Ȟ²(Ω, ℤ) = 0`.
* `ComponentsDefs`, `Components/`: Theorem 1.3 for divisors `(X_i, m_i)`; the irreducible components
  of a hypersurface; the divisor of a Cousin datum, and when two data have the same one.
* `Singular/`: Theorem 1.3 with singular cohomology; if the singular group `H²(Ω, ℤ)` is zero, so is
  the Čech group.
* `Splitting`, `CousinTwo`: Theorem 1.3 in the bidisc, with the method of Cousin.
* `Currents`: Theorem 3.1 on positive currents and Theorem 3.2 (Lelong, Poincaré) in the bidisc.
-/
