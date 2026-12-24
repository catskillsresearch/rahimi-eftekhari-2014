# Model Cards

AI models that contributed to this Lean 4 formalization of
Zahra Eftekhari and Shahram Rahimi, *Preana: Game Theory Based Prediction with Reinforcement Learning*, Natural Science 6(13) (2014).
Human lead: Lars Warren Ericson (Catskills Research Company).

| Model | Role | Date | Contribution |
|---|---|---|---|
| grok-bot | Formalizer | 2026-12-23 | Authored `source_paraphrase.md`, `references.bib`, all Lean 4 modules in `Bargaining/`, counterexamples and refinements for printed equations, exact rational case-study checks, and documentation. |

## grok-bot

- **Toolchain:** `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`.
- **Verification:** `lake build` passes with 0 errors, 0 warnings, and 0 `sorry`s; all 96 compared theorems in `comparator.json` depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Provenance:** Based on the published CC BY 4.0 article (`doi:10.4236/ns.2014.613099`); not reviewed by the authors.
