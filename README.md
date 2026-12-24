# Robustness Extensions to the Preana Bargaining Model and Their Effect on Its Predictions

A Lean 4 / Mathlib formalization and robustness extension of the Preana bargaining model from:

> Zahra Eftekhari and Shahram Rahimi, *Preana: Game Theory Based Prediction with Reinforcement Learning*, Natural Science **6**(13), August 2014, pp. 1108–1121, doi:[10.4236/ns.2014.613099](https://doi.org/10.4236/ns.2014.613099).

No original text from the paper is stored or quoted in this repository; `source_paraphrase.md` contains an independent mathematical-English paraphrase of each definition, property, case-study table, and extension.

## Main Contributions Beyond the Paper (`Preana/Decisions.lean`, X8–X11)

1. **Offer-scenario impact of the win-probability refinement (X8).** Because the printed Eq. (4) denominator omits absolute values, it leaves $[0, 1]$ whenever third-party support is mixed (`probSuccessPrinted_out_of_unit_of_mixed_support`). We characterize the exact zero-utility challenge threshold $P^*$ (`expectedUtility_pos_iff_gt_threshold`), prove that an out-of-range probability can induce a challenge scenario unreachable by any valid $P \in [0, 1]$ (`phantom_challenge_of_prob_gt_one`), and prove scenario changes on the paper's own case-study data at $Q = 1, r = 1$:
   - **Case Study 2 (Belgium vs France):** printed $P = (341/5, -336/5)$ selects `jAcquiesces`, whereas refined $P = (341/677, 336/677)$ selects `conflict` (`cs2_belgium_france_scenario_flip`).
   - **Case Study 3 (Ghalibaf vs Jalili):** printed $P$ selects `jAcquiesces`, whereas refined $P = (2285/2701, 416/2701)$ selects `compromise` (`cs3_ghalibaf_jalili_scenario_flip`).
2. **Non-vacuous empty-profile coverage (X9).** Position-based `probSuccessPosRobust` evaluates non-vacuously on `emptyProfile : Profile 0` to $1/2$ for all real positions $x_i, x_j \in \mathbb{R}$ (`probSuccessPosRobust_emptyProfile`), alongside total weight $0$ and every real number being a weighted median (`emptyProfile_totalWeight_and_median`).
3. **Exact divergence characterization between aggregate distance and weighted majority (X10).** For $y < z$ with midpoint $m = (y + z)/2$, `unnormPairwiseVote_eq_majority_sub_interior` proves
   $$\tilde{v}(y, z) = (z - y)(M(y, z) - M(z, y)) - 2\sum_{y < x_k < m} w_k(x_k - y) + 2\sum_{m < x_k < z} w_k(z - x_k).$$
   Thus the two rules agree whenever no positive-weight voter lies in $(y, z)$ (`aggregateDistance_iff_weightedMajority_of_no_interior`), any disagreement requires a positive-weight interior voter on the majority-favored half (`exists_left_interior_voter_of_divergence`, `exists_right_interior_voter_of_divergence`, `exists_interior_voter_of_divergence`), and both share every weighted median (`weightedMedian_shared_winner`). Both a 3-player profile (`divergenceProfile3_scenario_flip`) and **Case Study 1 (Saudi Arabia vs Ecuador, `cs1_saudi_ecuador_rule_divergence`)** show that rule divergence changes the selected scenario from `compromise` to `conflict`.
4. **Endogenous multi-round bargaining trajectories and clamping impact (X11).** At $Q = 1$ with $0 < d < 1$, $S_j \in [0, 1]$, and $P \in (1/2, 1]$, expected utility is strictly positive for all $r \in (0, 1]$ (`endogenousEU_pos_of_r_mem_Ioc`) and strictly negative for all $r < 0$ (`endogenousEU_neg_of_r_neg`). Under any losing outcome, the clamped endogenous trajectory stays in $[1/2, 1]$ and keeps challenging (`bargainingRunClamped_stays_pos`), while the unclamped trajectory reaches $r_k \le 0$ in finitely many rounds (`bargainingRun_exists_nonpos`). At **Case Study 3 (Ghalibaf vs Jalili, $\beta = 0.01$)**, the unclamped trajectory leaves $[1/2, 2]$ at round 6 ($r_6 = 37/100$) and crosses below $0$ at round 8 ($r_8 = -8/100$), changing `classifyScenario` relative to the clamped trajectory (`cs3_ghalibaf_jalili_reachable_escape_and_flip`).

## Library Structure

- `Preana/Basic.lean` — Stakeholder profiles, pairwise votes, total support, weighted median voter (D1–D3, T1–T4).
- `Preana/Probabilities.lean` — Printed and refined $P, Q, T$ (D4–D6, T5–T9).
- `Preana/ExpectedUtility.lean` — Component utilities, game-tree $E(U)$, six-sector scenarios (D7–D10, T10–T13).
- `Preana/RiskLearning.lean` — Risk score $R$, risk factor $r$, reinforcement-learning update (D11–D14, T14–T15).
- `Preana/CaseStudies.lean` — Exact rational verification of initial statistics for Case Studies 1–3 (E1–E3).
- `Preana/Decisions.lean` — Offer-scenario impact, non-vacuous empty profile, rule divergence, endogenous trajectories (X8–X11).
- `Preana/Extensions.lean` — Supporting robustness guards and unconditional bounds (X1–X7).
- `Preana.lean` — Library root importing all seven modules.

## Building and Verification

```sh
lake build
lake comparator --inadvisably-no-sandbox
```

Toolchain: `leanprover/lean4:v4.36.0-rc2` with Mathlib `v4.36.0-rc2`. All theorems are proved without `sorry` and use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Writeup and Hexagon Package

- Report PDF: [`Preana.pdf`](Preana.pdf) (built via `scripts/build_pdf.sh`).
- Hexagon submission package: [`rahimi-eftekhari-2014-hexagon.zip`](rahimi-eftekhari-2014-hexagon.zip) (built via `python3 scripts/build_hexagon.py`).

None of the paper's authors was contacted. Licensed under Apache-2.0, copyright 2026 Lars Warren Ericson (Catskills Research Company).
