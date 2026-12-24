# Palomar Preflight Notes

Formalization title: **Robustness Extensions to the Preana Bargaining Model and Their Effect on Its Predictions**.
Source paper: Zahra Eftekhari and Shahram Rahimi, "Preana: Game Theory Based Prediction with Reinforcement Learning", *Natural Science* 6(13) (2014), 1108–1121, DOI 10.4236/ns.2014.613099.

## Palomar Configuration

- `comparator.json`: compares `Challenge` against `Solution` on 96 theorem targets (59 core paper theorems, 14 headline robustness-bound theorems from `Preana/Extensions.lean`, and all 23 decision-impact, rule-divergence, non-vacuous empty-profile, and endogenous-trajectory theorems from `Preana/Decisions.lean`).
- `Challenge.lean`: self-contained (imports only `Mathlib`), 807 lines (under the 1000-line limit; doc comments and blank lines stripped).
- `Solution.lean`: imports `Preana` (all seven mathematical modules).
- `formalization.yaml`: v0.4 metadata listing all 96 compared theorems in `status.main_results`.

## Verification Summary

- `lake build` and `lake build Challenge Solution`: pass with zero errors; `Challenge.lean` reports only the 96 expected `sorry` stub warnings.
- `lake comparator --inadvisably-no-sandbox`: passes ("Lean default kernel accepts the solution. Your solution is okay!").
- `palomar_preflight.sh --mechanical-only`: all checks up to the bubblewrap sandbox step pass (bubblewrap fails on this host due to read-only `/run/user`).
- `palomar_axioms_check.sh`: all targets use only `propext`, `Classical.choice`, `Quot.sound`.
- `palomar_editorial_checks.py`: passes on all 96 compared declarations.
- Sorry scan of `Preana/` and `Solution.lean`: zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Copyright and Third-Party Material

No copy of the paper and no verbatim quotation or excerpt from Eftekhari and Rahimi (2014) is included in this repository. All Lean code, scripts, writeup sources, and `Preana.pdf` are original work licensed under Apache-2.0, copyright 2026 Lars Warren Ericson (Catskills Research Company). None of the paper's authors was contacted.
