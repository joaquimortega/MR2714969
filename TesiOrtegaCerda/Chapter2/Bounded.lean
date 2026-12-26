/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Form.Lemma25Form
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma24
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma24Slices
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma25Main
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma27
public import TesiOrtegaCerda.Chapter2.Bounded.Theorem21Prime

/-!
# Negative solutions of `i∂∂̄u = Θ` in the bidisc (chapter 2, §2)

* `Lemma24Slices`, `Lemma24`: Lemma 2.4, for the divisors that avoid a neighbourhood of the torus.
* `Lemma25`, `Lemma25Main`: Lemma 2.5, the formula of the solution on the torus for smooth data;
  `Green`, `DiscGreen`, `Fourier`, `Fourier2`, `PowerSeries` prepare it.
* `FormDefs`, `Form/`: Lemma 2.5 for closed real forms.
* `Lemma27`: Lemma 2.7, a formula of the type of Jensen on tori.
* `Lemma26*`, `LemmaK`: Lemma 2.6, the estimate of the solution on the torus.
* `PullBack`, `Theorem21Prime`: Theorem 2.1', by dilation from Lemma 2.6.
-/
