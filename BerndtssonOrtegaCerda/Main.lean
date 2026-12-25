/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Plane.Sampling
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Averaged
import BerndtssonOrtegaCerda.Disc.Ohsawa
import BerndtssonOrtegaCerda.Disc.Theorem3
import BerndtssonOrtegaCerda.Disc.Theorem4
import BerndtssonOrtegaCerda.Uniform.Section4
import BerndtssonOrtegaCerda.Uniform.Theorem5Unconditional
import BerndtssonOrtegaCerda.Uniform.Theorem6Unconditional

/-!
# Main theorems

Berndtsson, B. and Ortega-Cerdà, J., *On interpolation and sampling in Hilbert spaces of analytic
functions*, J. reine angew. Math. **464** (1995), 109–128.

This file only re-exports the modules containing the main results. All of them are fully proved (no
unfinished goals), and depend only on `propext`, `Classical.choice` and `Quot.sound`:

* `BOC.theorem1a` — Thm 1(a): thin ⇒ interpolating in `F²_φ(ℂ)` (`Plane/Interpolation.lean`, M13);
* `BOC.theorem1b` — Thm 1(b): dense ⇒ sampling in `F²_φ(ℂ)` (`Plane/Sampling.lean`, M12);
* `BOC.theorem2a` — Thm 2(a): averaged-thin ⇒ interpolating (`Plane/Averaged.lean`, M14);
* `BOC.theorem2b` — Thm 2(b): averaged-dense ⇒ sampling (`Plane/Averaged.lean`, M14);
* `BOC.theorem3a` — Thm 3(a): thin ⇒ interpolating in `F²_φ(𝔻)` (`Disc/Theorem3Interp.lean`, M18);
* `BOC.theorem3b` — Thm 3(b): dense ⇒ sampling in `F²_φ(𝔻)` (`Disc/Theorem3Sampling.lean`, M18);
* `BOC.theorem4a` — Thm 4(a): averaged versions in `𝔻` (`Disc/Theorem4.lean`, M19);
* `BOC.theorem4b` — Thm 4(b): averaged versions in `𝔻` (`Disc/Theorem4.lean`, M19);
* `BOC.theoremE` — Thm E (Ohsawa's L²-estimate in the disc) (`Disc/Ohsawa.lean`, M16);
* `BOC.hormander` — Hörmander's L²-estimate for `∂̄` on open `Ω ⊆ ℂ` (`Dbar/Hormander.lean`, M09);
* `BOC.theorem5_of_theoremF` — Thm 5: interpolation for `BF_φ`, assuming `BOC.TheoremF`
  (Thm F of [Be3]) (`Uniform/Theorem5.lean`, M20);
* `BOC.theoremF_holds` — `BOC.TheoremF`, proved (`Uniform/TheoremFProof.lean`, M21);
* `BOC.theorem5` (alias `theorem5_uncond`) — Thm 5, unconditionally
  (`Uniform/Theorem5Unconditional.lean`, M21);
* `BOC.theorem6_of_theoremG` — Thm 6: interpolation for `BF_φ(𝔻)`, assuming `BOC.TheoremG`
  (Thm G of [Be2], for `C²` weights as in the source) (`Uniform/Theorem6.lean`, M20, M22);
* `BOC.theorem6` (alias `theorem6_uncond`) — Thm 6, unconditionally, with the `∂̄` estimate from
  Theorem 2 of Ortega-Cerdà (2002) in the companion project `OrtegaCerdaMultipliers`
  (`Uniform/Theorem6Unconditional.lean`, M23).

Theorems F and G are stated as explicit hypotheses (`Prop`s defined in `Defs.lean`), never as new
assumptions of the logic. `TheoremF` is then proved. `TheoremG` is not proved, but `theorem6`
does not use it.
-/
