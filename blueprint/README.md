# Blueprint

[`TABLE.md`](TABLE.md) gives the Lean declaration of every numbered result of the thesis. Each new module has a document with its
definitions, statements and detailed proofs; they were reviewed (`../reviews/`) before the implementation, except `M51_Components.md`:
it was written with the implementation, from the sketch in M50, and reviewed after it (`../reviews/rv17_final_general.md`).

| Document | Content | Lean |
|---|---|---|
| [`M00_Cousin.md`](M00_Cousin.md) | chapter 0; chapter 2, Theorem 2.3 | `Chapter0/`, `Chapter2/Alexander` |
| [`M14_Toeplitz.md`](M14_Toeplitz.md) | chapter 1, Theorem 4.1 | `Chapter1/Toeplitz/` |
| [`M19_Quoted.md`](M19_Quoted.md) | chapter 1, results 9.4, 9.5, 9.6 | `Chapter1/Quoted/` |
| [`M21_Andersson.md`](M21_Andersson.md) | chapter 2, Theorem 1.4 | `Chapter2/Andersson` |
| [`M22_RudinDn.md`](M22_RudinDn.md) | chapter 2, Proposition 2.2 and Rudin's theorem in `Dⁿ` | `Chapter2/Torus` |
| [`M23_GrowthBidisc.md`](M23_GrowthBidisc.md) | chapter 2, §3 | `Chapter2/Growth` |
| [`M24_BoundedBidisc.md`](M24_BoundedBidisc.md) | chapter 2, Lemmas 2.4–2.7 and Theorem 2.1' | `Chapter2/Bounded/` |
| [`M31_Interpolation.md`](M31_Interpolation.md) | chapter 3, §§2–5 | `Chapter3/Interpolation/` |
| [`M36_BergmanNecessity.md`](M36_BergmanNecessity.md) | chapter 3, §6 | `Chapter3/Bergman` |
| [`M41_CousinGeneral.md`](M41_CousinGeneral.md) | chapter 0, Theorems 1.2 and 1.3 in every domain of holomorphy | `Chapter0/` |
| [`M50_GeneralData.md`](M50_GeneralData.md) | general data in 4.4 of chapter 3, 1.4 and 2.5 of chapter 2, 1.3 of chapter 0 (divisors with components; singular cohomology) | `Chapter3/Interpolation/Prop44General`, `Chapter2/Bounded/Form/`, `Chapter2/Andersson/Current/`, `Chapter0/Components/`, `Chapter0/Singular/` |
| [`M51_Components.md`](M51_Components.md) | chapter 0: the irreducible components of a hypersurface | `Chapter0/Components/Irreducible/` |
| [`M40_Complements.md`](M40_Complements.md) | Gauss' theorem, the examples of chapter 2, Ohsawa's theorem | `Chapter2/Complements/`, `Chapter3/Ohsawa` |

Where the implementation departed from a document, the section "Implementation notes" of the document or the header of the Lean file
says so. `GUIDE_impl.md` contains the rules given to the implementers.
