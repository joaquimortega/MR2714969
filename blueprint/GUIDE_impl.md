# Guide for implementers
Replace the `sorry`s of your statements by proofs, following `blueprint/Mxx_*.md`. The statements are frozen: the reviewed copy is in `reviews/frozen/`. If one is false,
unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it. Helper lemmas are welcome (private, or with a docstring).
* No `sorry` in what you report as done, no axiom, no `native_decide`, no `maxHeartbeats` above 400000, no linter suppression: fix the code (`have _ := h` or `_h` for an unused
  hypothesis is a suppression too: report the hypothesis, and the coordinator removes it). Lines ≤ 100.
* **No git command that writes** and no `scripts/set_identity.sh`: the owner of the machine does that step. Two agents may work in this folder: edit only your files.
* Builds: `PROJECT=MR2714969 scripts/lbuild TesiOrtegaCerda.X.Y`, or `PROJECT=MR2714969 scripts/lbuild --file scratch/x.lean` for scratch files (gitignored). They wait for a lock
  shared by all agents: check several lemmas per round, import only what you need, no polling loops. Never plain `lake`, never `lake update/clean/cache`.
* Never write in `.lake/packages`, the shared store, `toolkit-releases` or a sibling project `../MR*`. Siblings may be read and copied (Apache-2.0) with a provenance line.
* Search first: `.lake/packages/AnalysisToolkit/INDEX.md`, Mathlib, `.lake/packages/TauCeti`, then the vendored libraries of this folder and the v4.37 siblings.
* Files use the module system (`module`, `public import`, `public section`). `Defs.lean` imports only `Mathlib`; do not change it.
* If a command is denied, do not look for another way: report it.
* Deviations and errors of the thesis: a section "Implementation notes" at the end of the module document (tag NOTEBOOK, CORRECTION or SIMPLIFICATION).
* Final report: for each declaration proved / not proved and why; statement problems; the last lines of the build of your files. A hidden gap is not acceptable.
