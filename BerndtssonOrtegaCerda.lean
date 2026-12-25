/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Dbar.Duality
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer
import BerndtssonOrtegaCerda.Plane.Sampling
import BerndtssonOrtegaCerda.Plane.SamplingAux
import BerndtssonOrtegaCerda.Plane.InterpolationAux
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Averaged
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Ohsawa
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Disc.Theorem3InterpAux
import BerndtssonOrtegaCerda.Disc.Theorem3Interp
import BerndtssonOrtegaCerda.Disc.Theorem3SamplingAux
import BerndtssonOrtegaCerda.Disc.Theorem3Sampling
import BerndtssonOrtegaCerda.Disc.Theorem3
import BerndtssonOrtegaCerda.Disc.Theorem4Aux
import BerndtssonOrtegaCerda.Disc.Theorem4
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Uniform.Theorem5Aux
import BerndtssonOrtegaCerda.Uniform.Theorem5
import BerndtssonOrtegaCerda.Uniform.Theorem6Aux
import BerndtssonOrtegaCerda.Uniform.Theorem6
import BerndtssonOrtegaCerda.Uniform.Theorem6Unconditional
import BerndtssonOrtegaCerda.Uniform.TheoremFAux
import BerndtssonOrtegaCerda.Uniform.TheoremFProof
import BerndtssonOrtegaCerda.Uniform.Theorem5Unconditional
import BerndtssonOrtegaCerda.Uniform.Section4
import BerndtssonOrtegaCerda.Main

/-!
# Berndtsson – Ortega-Cerdà (1995): root module

Imports every module of the formalization of B. Berndtsson, J. Ortega-Cerdà, *On interpolation
and sampling in Hilbert spaces of analytic functions*, J. Reine Angew. Math. 464 (1995), 109–128.
The main results and their Lean names are listed in `README.md`; their statements are collected
in `comparator/statements.lean`.
-/
