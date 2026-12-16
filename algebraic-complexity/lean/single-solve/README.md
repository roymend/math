# SingleSolve

Lean 4 proofs for [*The arithmetic exponent of one dense linear solve*](../../papers/SolveExponent.pdf) · [LaTeX](../../papers/SolveExponent.tex)

The two main files are [Exponent.lean](SingleSolve/Exponent.lean) for characteristic zero and [Across.lean](SingleSolve/Across.lean) for algorithms uniform across fields. The [proof guide](../../README.md#singlesolve) connects the intermediate results to their Lean declarations.

## Verification

Install Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan) with Lake on your path. From this directory, run

```sh
python3 verify.py
```

The [verifier](verify.py) fetches the pinned OpenAI sources and Mathlib cache, builds [SingleSolve.lean](SingleSolve.lean) and checks the 12 axiom reports in [Audit.lean](Audit.lean). The [other three papers](../prime-bounds/) use a separate Lean project.
