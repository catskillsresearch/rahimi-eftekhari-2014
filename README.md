# Preana (Eftekhari & Rahimi, 2014) — Lean 4 Formalization

Lean 4 formalization of the mathematical definitions, game-theoretic properties, reinforcement-learning risk update, and exact rational case-study inputs from:

> Zahra Eftekhari and Shahram Rahimi, *Preana: Game Theory Based Prediction with Reinforcement Learning*, Natural Science **6**(13), August 2014, pp. 1108–1121, doi:[10.4236/ns.2014.613099](https://doi.org/10.4236/ns.2014.613099).

See `references.bib` for the BibTeX entry and `source_paraphrase.md` for the independent mathematical-English paraphrase of every formalized item (no original paper text is stored in this repository).

## Modules

- `Preana/Basic.lean` — Stakeholder profiles (`D1`), pairwise votes and total support (`D2`), weighted median and Condorcet winner (`D3`), vote antisymmetry (`T1`), total-support / weighted-$L^1$ equivalence (`T2`), Preana's weighted aggregate-distance analogue of Black's median voter theorem (`T3`), and existence of a player-position weighted median (`T4`).
- `Preana/Probabilities.lean` — Probability of success $P$ (`D4`, `T5` counterexamples, `T6` repair), probability of status quo $Q$ (`D5`, `T7` counterexample, `T8` repair), and probability of positive change $T$ (`D6`, `T9`).
- `Preana/ExpectedUtility.lean` — Component utilities $U_{si}, U_{fi}, U_{sq}, U_{bi}, U_{wi}$ (`D7`, `D8`, `T10` counterexample, `T11` repair, `T12`), game-tree expected utility (`D9`), six-sector polar scenarios (`D10`), and expected-utility / symmetry properties (`T13`).
- `Preana/RiskLearning.lean` — Risk normalization $R_i$ and exponent $r_i$ (`D11`, `D12`, `T14`), seven-outcome learning matrix update (`D13`), and RL risk update (`D14`, `T15` direction and single-update unboundedness).
- `Preana/CaseStudies.lean` — Exact rational (`ℚ`) verification of the three case-study input tables (`E1`, `E2`, `E3`).
- `Preana/Extensions.lean` — Extensions beyond the paper (`X1`–`X7`): robust guarded variants for boundary cases, finite-round escape of the repeated-outcome trajectory and clamped updates, Black's median voter theorem for weighted majority, and the perceived expected utility with exponent $r_{ji}$.

## Build

Toolchain: `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`.

```bash
lake exe cache get
lake build
```

Builds with 0 errors, 0 warnings, and 0 `sorry`s; all theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Writeup

The formalization report is [`Preana.pdf`](Preana.pdf). Its sources are `Preana.md` and `Writeup/`, and it is built with `bash scripts/build_pdf.sh`. The green boxes quote the AI paraphrase in `source_paraphrase.md`, cited by item ID, not the paper's text. The flat Hexagon submission package is [`rahimi-eftekhari-2014-hexagon.zip`](rahimi-eftekhari-2014-hexagon.zip), built with `python3 scripts/build_hexagon.py` after the PDF build.

## Palomar

The Palomar setup is the self-contained `Challenge.lean` (it imports only Mathlib), `Solution.lean`, `comparator.json`, `formalization.yaml` and [`PALOMAR_PREFLIGHT.md`](PALOMAR_PREFLIGHT.md). Build the statement and solution modules with `lake build Challenge Solution`.

## License

Apache-2.0 (see `LICENSE`).

Extensions beyond the paper: robust guarded variants keep the method defined and in range on boundary cases (zero denominators, empty player sets, all weights zero, coincident positions, degenerate salience ranges, beta outside (0,1), learning outside [-1,1]), and stronger results are proved; these guards and stronger results go beyond the paper.
