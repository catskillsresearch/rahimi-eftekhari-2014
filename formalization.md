# Robustness Extensions to the Preana Bargaining Model and Their Effect on Its Predictions

Lean 4 / Mathlib formalization and robustness extension of `EftekhariRahimi2014` (`references.bib`), grounded in the independent mathematical-English paraphrase in `source_paraphrase.md`.

## Headline Extensions Beyond the Paper (`Preana/Decisions.lean`, X8–X11)

| Item | Lean Declarations | Summary |
|---|---|---|
| X8 | `classifyScenario_ne_of_sign_flip`, `expectedUtility_pos_iff_gt_threshold`, `phantom_challenge_of_prob_gt_one`, `probSuccessPrinted_out_of_unit_of_mixed_support`, `cs2_belgium_france_scenario_flip`, `cs3_ghalibaf_jalili_scenario_flip` | Zero-utility threshold, out-of-range challenge theorem, and CS2/CS3 scenario changes under refined Eq. (4) |
| X9 | `probSuccessPosRobust_eq_probSuccessRobust`, `probSuccessPosRobust_emptyProfile`, `emptyProfile_totalWeight_and_median` | Non-vacuous empty-profile coverage via position-based win probability |
| X10 | `unnormPairwiseVote_eq_majority_sub_interior`, `unnormPairwiseVote_eq_of_no_interior`, `aggregateDistance_iff_weightedMajority_of_no_interior`, `exists_left_interior_voter_of_divergence`, `exists_right_interior_voter_of_divergence`, `exists_interior_voter_of_divergence`, `weightedMedian_shared_winner`, `divergenceProfile3_scenario_flip`, `cs1_saudi_ecuador_rule_divergence` | Exact interior-voter decomposition of aggregate distance vs weighted majority, shared median winner, 3-player tightness and CS1 scenario flip |
| X11 | `endogenousEU_pos_of_r_mem_Ioc`, `endogenousEU_neg_of_r_neg`, `bargainingRunClamped_stays_pos`, `bargainingRun_exists_nonpos`, `cs3_ghalibaf_jalili_reachable_escape_and_flip` | Risk-inversion theorem, reachable escape in endogenous multi-round dynamics, and round-8 clamping flip at CS3 parameters |

## Core Paper Formalization and Supporting Robustness Guards

- `Preana/Basic.lean` (D1–D3, T1–T4): stakeholder profiles, pairwise votes, total support, weighted median voter theorem.
- `Preana/Probabilities.lean` (D4–D6, T5–T9): printed and refined $P, Q, T$.
- `Preana/ExpectedUtility.lean` (D7–D10, T10–T13): component utilities, expected utility, six-sector scenario classification.
- `Preana/RiskLearning.lean` (D11–D14, T14–T15): risk score, risk factor, reinforcement-learning update.
- `Preana/CaseStudies.lean` (E1–E3): exact rational initial statistics for Case Studies 1–3.
- `Preana/Extensions.lean` (X1–X7): supporting robustness guards and unconditional bounds across boundary cases.

## Observations

- Printed Eq. (4) omits absolute values in the denominator, leaving $[0, 1]$ under mixed support; the refined $\sum_k |a_k|$ variant restores $P \in [0, 1]$ and changes selected scenarios in Case Studies 2 and 3.
- Printed Section 2.5 $Q$ omits salience $S_k$ on $P_k$; multiplying by $S_k$ keeps $Q \in [0, 1]$.
- Printed $U_{bi}$ multiplies $|x_i - \mu|$ and $|x_i - x_j|$ over one span; summing the distances keeps power bases in $[0, 1]$.
- Aggregate-distance voting and weighted majority agree whenever no positive-weight voter lies in $(y, z)$ and share every weighted median, but diverge under interior voters and flip Case Study 1 (Saudi Arabia vs Ecuador) from `compromise` to `conflict`.
- Unclamped Eq. (7) drives endogenous losing trajectories below $0$, inverting expected utility and flipping the round-8 scenario at Case Study 3 parameters relative to the clamped update.
- Table 1 lists MILITARY at $14.10$ whereas Table 2 lists $14.00$; both yield initial weighted median $13.75$.
