[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/rahimi-eftekhari-2014/build.yml?label=Lean%204)](https://github.com/catskillsresearch/rahimi-eftekhari-2014/actions/workflows/build.yml)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000333.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000333&version=1)

# Robustness Extensions to the Preana Bargaining Model and Their Effect on Its Predictions

A Lean 4 / Mathlib formalization and robustness extension of the Preana bargaining model from:

> Zahra Eftekhari and Shahram Rahimi, *Preana: Game Theory Based Prediction with Reinforcement Learning*, Natural Science **6**(13), August 2014, pp. 1108–1121, doi:[10.4236/ns.2014.613099](https://doi.org/10.4236/ns.2014.613099).

No original text from the paper is stored or quoted in this repository; `source_paraphrase.md` contains an independent mathematical-English paraphrase of each definition, property, case-study table, and extension.

## Modeling Conventions

- **All-players Eq. (4) win probability.** Although Section 2.4's prose mentions third-party support, the paper's printed Eq. (4) sums over all $k = 1, \dots, n$, including both negotiating players $i$ and $j$ (unlike Section 2.5's $Q_{ij}$, which explicitly excludes $k = i, j$). Both `probSuccessPrinted` and `probSuccess`, together with all verified win probabilities and the mixed-support condition, follow Eq. (4) by summing over all players.
- **Figure 3 scenario classifier.** Because Section 2.7 notes that the paper leaves the thresholds separating the mixed-sign sectors of Figure 3 unspecified, `classifyScenario` adopts the line $e_i + e_j = 0$ as a modeling choice to separate `compromise` from acquiescence (`jAcquiesces` / `iAcquiesces`), assigning equality ($e_i + e_j = 0$) to `compromise`. All named scenario comparisons below use this convention.

## Main Contributions Beyond the Paper (`Bargaining/Decisions.lean`, X8–X11)

1. **Offer-scenario impact of the win-probability refinement (X8).** Because the printed all-players Eq. (4) denominator omits absolute values, it leaves $[0, 1]$ under *unequal* mixed support (when positive and negative support totals are both nonzero and differ: `probSuccessPrinted_out_of_unit_of_mixed_support` proves $P_{\mathrm{printed}}(i, j) > 1$ and $P_{\mathrm{printed}}(j, i) < 0$ when positive support exceeds the magnitude of negative support), while under *balanced* mixed support (equal positive and negative totals) the mathematical quotient has denominator $0$ and is undefined (Lean's totalized division returns $0$). For the status-quo probability $Q$ and the improvement/worsening utility bases, we prove $[0, 1]$ bounds for their refined formulas (`probStatusQuo_mem_Icc`, `betterBase_mem_Icc`, `worseBase_mem_Icc`); the scenario comparisons below hold $Q$ and the utility bases fixed and isolate the effect of the win-probability refinement. We characterize the exact zero-utility challenge threshold $P^*$ under $S_j > 0$ and $U_{fi} < U_{si}$ (`expectedUtility_pos_iff_gt_threshold`), prove that under the same hypotheses $S_j > 0$ and $U_{fi} < U_{si}$ (which guarantee positive slope in $P$ so $E(1) \le 0$ rules out positive utility at every valid $P \in [0, 1]$) an out-of-range probability can induce a challenge scenario unreachable by any valid $P \in [0, 1]$ (`challenge_of_prob_gt_one`), and prove scenario changes on the paper's case-study data at $Q = 1, r = 1$ (under the $e_i + e_j = 0$ classifier convention):
   - **Case Study 2 (Table 3 row 1 Belgium [cap 0.08, pos 7, sal 0.40] vs row 4 France [cap 0.16, pos 10, sal 0.60]):** all-players printed $P = (341/5, -336/5)$ yields $e_i = 81.64, e_j = -53.56$ ($e_i + e_j = 28.08 \ge 0$) and selects `compromise`, whereas refined $P = (341/677, 336/677)$ selects `conflict` (`cs2_belgium_france_scenario_flip`).
   - **Case Study 3 (Table 4 row 4 Ghalibaf vs row 0 Jalili):** all-players printed $P$ selects `jAcquiesces`, whereas refined $P = (2285/2701, 416/2701)$ selects `compromise` (`cs3_ghalibaf_jalili_scenario_flip`).
2. **Non-vacuous empty-profile coverage (X9).** Position-based `probSuccessPosRobust` evaluates non-vacuously on `emptyProfile : Profile 0` to $1/2$ for all real positions $x_i, x_j \in \mathbb{R}$ (`probSuccessPosRobust_emptyProfile`), alongside total weight $0$ and every real number being a weighted median (`emptyProfile_totalWeight_and_median`).
3. **Exact divergence characterization between aggregate distance and weighted majority (X10).** For $y < z$ with midpoint $m = (y + z)/2$, `unnormPairwiseVote_eq_majority_sub_interior` proves
   $$\tilde{v}(y, z) = (z - y)(M(y, z) - M(z, y)) - 2\sum_{y < x_k < m} w_k(x_k - y) + 2\sum_{m < x_k < z} w_k(z - x_k).$$
   Thus the two rules agree whenever no positive-weight voter lies in $(y, z)$ (`aggregateDistance_iff_weightedMajority_of_no_interior`). Directionally, if weighted majority *weakly* prefers $y$ to $z$ (including a tie) while aggregate distance *strictly* prefers $z$ to $y$, there must be a positive-weight interior voter in $(y, m)$ (`exists_left_interior_voter_of_divergence`); symmetrically, weak majority preference for $z$ with strict aggregate-distance preference for $y$ requires a positive-weight interior voter in $(m, z)$ (`exists_right_interior_voter_of_divergence`). Thus a positive-weight interior voter in $(y, z)$ is *necessary* for disagreement (`exists_interior_voter_of_divergence`), though not sufficient (the two rules can still agree when interior voters are present), and both rules share every weighted median (`weightedMedian_shared_winner`). Under the $e_i + e_j = 0$ classifier convention at $Q = 1, r = 1$, both a 3-player profile (`divergenceProfile3_scenario_flip`) and **Case Study 1 (Table 1 row 0 HAWKS [cap 0.65, pos 14.25, sal 0.80] vs row 12 ABDULLAH [cap 1.00, pos 13.25, sal 0.90], `cs1_hawks_abdullah_rule_divergence`)** show that rule divergence changes the selected scenario from `compromise` (aggregate distance) to `conflict` (weighted majority).
4. **Endogenous multi-round bargaining trajectories, risk inversion, and clamping impact (X11).** We formalize an endogenous bargaining loop (`bargainingRun`, `bargainingRunClamped`) in which player $i$ challenges and updates $(L, r)$ via Eq. (7) whenever `endogenousEU > 0`, and otherwise makes no challenge and leaves the risk and learning state $(r, L)$ unchanged (reserving `stalemate` for the two-utility condition $e_i \le 0 \land e_j \le 0$ in `classifyScenario`). For $0 < d < 1$, $S_j \in [0, 1]$, and $P \in (1/2, 1]$ at $Q = 1$, expected utility is strictly positive for all $r \in (0, 1]$ (`endogenousEU_pos_of_r_mem_Ioc`) and strictly negative for all $r < 0$ (`endogenousEU_neg_of_r_neg`). Under these utility assumptions together with a positive learning rate ($\beta > 0$), positive challenging-player salience ($S_i > 0$), initial risk $r_0 \in [1/2, 1]$, and the same negative-learning outcome (`learnDelta o < 0`) at every challenge, the clamped trajectory stays in $[1/2, 1]$ with positive expected utility at every round (`bargainingRunClamped_stays_pos`), whereas the unclamped trajectory reaches $r_k \le 0$ in finitely many rounds (`bargainingRun_exists_nonpos`; at $S_i = 0$ the unclamped risk remains at $r_0$). At Case Study 3 parameters (Ghalibaf vs Jalili, $\beta = 0.01, S_i = 1, S_j = 7/10, P = 2285/2701, d = 4/9, r_0 = 1$, `confrontationILoses`), the unclamped trajectory starts at $1$, reaches $r_6 = 37/100 < 1/2$, and crosses below $0$ at round 8 ($r_8 = -8/100$), while the clamped trajectory starts at $1$, updates to $97/100$ on the first losing round, and reaches the clamped value $1/2$ by round 8, changing `classifyScenario` at round 8 for every opponent utility $e_j$ (`cs3_ghalibaf_jalili_reachable_escape_and_flip`).

## Library Structure

- `Bargaining/Basic.lean` — Stakeholder profiles, pairwise votes, total support, weighted median voter (D1–D3, T1–T4).
- `Bargaining/Probabilities.lean` — Printed and refined $P, Q, T$ (D4–D6, T5–T9).
- `Bargaining/ExpectedUtility.lean` — Component utilities, game-tree $E(U)$, six-sector scenarios (D7–D10, T10–T13).
- `Bargaining/RiskLearning.lean` — Risk score $R$, risk factor $r$, reinforcement-learning update (D11–D14, T14–T15).
- `Bargaining/CaseStudies.lean` — Exact rational verification of initial statistics for Case Studies 1–3 (E1–E3).
- `Bargaining/Decisions.lean` — Offer-scenario impact, non-vacuous empty profile, rule divergence, endogenous trajectories (X8–X11).
- `Bargaining/Extensions.lean` — Supporting robustness guards and unconditional bounds (X1–X7).
- `Bargaining.lean` — Library root importing all seven modules.

## Building and Verification

```sh
lake build
lake comparator --inadvisably-no-sandbox
```

Toolchain: `leanprover/lean4:v4.36.0-rc2` with Mathlib `v4.36.0-rc2`. All theorems are proved without `sorry` and use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Writeup and Hexagon Package

- Report PDF: [`Bargaining.pdf`](Bargaining.pdf) (built via `scripts/build_pdf.sh`).
- Hexagon submission package: [`rahimi-eftekhari-2014-hexagon.zip`](rahimi-eftekhari-2014-hexagon.zip) (built via `python3 scripts/build_hexagon.py`).

None of the paper's authors was contacted. Licensed under Apache-2.0, copyright 2026 Lars Warren Ericson (Catskills Research Company).
