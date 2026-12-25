/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Uniform.Theorem5
import BerndtssonOrtegaCerda.Uniform.Theorem6

/-!
# M20 — Section 4: uniform norms

See `blueprint/M20_Uniform.md` and `NOTEBOOK.md` (N-20, N-21, N-22).

Theorems 5 and 6 rest on two results that the paper quotes and uses as black boxes: Theorem F
([Be3]) and Theorem G ([Be2]). They are formalized here *conditionally*, with faithful `Prop`
formulations of F and G (`BOC.TheoremF`, `BOC.TheoremG` in `Uniform/Defs4.lean`) as hypotheses:
* `BOC.theorem5 : TheoremF → … → IsBFInterpolating φ Γ` (`Uniform/Theorem5.lean`);
* `BOC.theorem6_of_theoremG : TheoremG → … → IsDiskBFInterpolating φ Γ` (`Uniform/Theorem6.lean`);
  the unconditional `BOC.theorem6` is in `Uniform/Theorem6Unconditional.lean`.
-/
