/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs
import BrunaOrtegaCerda.Ball.Necessity
import BrunaOrtegaCerda.Ball.Potential
import BrunaOrtegaCerda.Ball.Carleson
import BrunaOrtegaCerda.Ball.Green
import BrunaOrtegaCerda.WeakLaplacian
import BrunaOrtegaCerda.Foundations.Fundamental
import BrunaOrtegaCerda.Foundations.Mollifier
import BrunaOrtegaCerda.Foundations.Radial
import BrunaOrtegaCerda.Foundations.Calculus
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.MeanValue
import BrunaOrtegaCerda.Domain.Distance
import BrunaOrtegaCerda.Domain.Balls
import BrunaOrtegaCerda.Domain.Boundary
import BrunaOrtegaCerda.Domain.Covering
import BrunaOrtegaCerda.Harmonic.LayerCake
import BrunaOrtegaCerda.Harmonic.Maximal
import BrunaOrtegaCerda.Harmonic.Tent
import BrunaOrtegaCerda.Theorem21
import BrunaOrtegaCerda.Lemma32
import BrunaOrtegaCerda.Disc.Calculus
import BrunaOrtegaCerda.Disc.Kernel
import BrunaOrtegaCerda.Disc.Projection
import BrunaOrtegaCerda.Disc.Flat
import BrunaOrtegaCerda.Disc.RegKernel
import BrunaOrtegaCerda.Disc.Decomposition
import BrunaOrtegaCerda.Disc.Theorem42
import BrunaOrtegaCerda.Disc.Biharmonic
import BrunaOrtegaCerda.Disc.Energy
import BrunaOrtegaCerda.Section32
import BrunaOrtegaCerda.Section2
import BrunaOrtegaCerda.Section2Maximal
import BrunaOrtegaCerda.Zeros.Random
import BrunaOrtegaCerda.Zeros.Stability
import BrunaOrtegaCerda.Zeros.Theorem53
import BrunaOrtegaCerda.Section33
import BrunaOrtegaCerda.Theorem35
import BrunaOrtegaCerda.Disc.Dyadic
import BrunaOrtegaCerda.Disc.Theorem44
import BrunaOrtegaCerda.Zeros.Jensen
import BrunaOrtegaCerda.Zeros.Classes
import BrunaOrtegaCerda.Zeros.LogModulus
import BrunaOrtegaCerda.Zeros.Hardy
import BrunaOrtegaCerda.Zeros.Theorem51
import BrunaOrtegaCerda.Kernel
import BrunaOrtegaCerda.Theorem33
import BrunaOrtegaCerda.Theorem34
import BrunaOrtegaCerda.Section35Kernel
import BrunaOrtegaCerda.Section35
import BrunaOrtegaCerda.Theorem31

/-!
# Bruna – Ortega-Cerdà, *On `L^p`-solutions of the Laplace equation and zeros of holomorphic
functions*

Root of the library `BrunaOrtegaCerda` (a plain file: it imports both module and plain files).
See `blueprint/README.md` for the plan and `comparator/statements.lean` for the main results.
-/
