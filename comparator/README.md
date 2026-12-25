# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `TesiOrtegaCerdaSolution` exactly as in `TesiOrtegaCerdaChallenge`, with the same definitions, that it uses no axioms
beyond `propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../TesiOrtegaCerdaChallenge.lean` | The definitions used in the main statements, copied from the project, and the main statements with `sorry`. Generated. |
| `../TesiOrtegaCerdaSolution.lean` | Imports the project. |
| `challenge.json` | The list of the main theorems. |
| `config.json`, `last_run.log` | Configuration of comparator (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py    # writes the challenge file and config.json
scripts/check_constants.sh           # quick check: same definitions and statements (not the proofs)
scripts/run_comparator.sh            # the full check
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` is a symlink to a
directory outside the project.
