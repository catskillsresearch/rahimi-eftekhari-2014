# Formalization Notes

Formalization of `EftekhariRahimi2014` (`references.bib`) based on the independent mathematical-English statements in `source_paraphrase.md`.

## Item Index and Outcomes

| ID | Module | Lean Declarations | Outcome |
|---|---|---|---|
| D1 | `Preana/Basic.lean` | `Profile`, `PlayerQ` | Formalized |
| D2 | `Preana/Basic.lean` | `pairwiseVote`, `totalSupport` | Formalized |
| D3 | `Preana/Basic.lean` | `IsWeightedMedian`, `IsCondorcetWinner` | Formalized |
| T1 | `Preana/Basic.lean` | `pairwiseVote_antisymm`, `pairwiseVote_self` | Proved |
| T2 | `Preana/Basic.lean` | `totalSupport_le_iff_weightedL1_ge` | Proved |
| T3 | `Preana/Basic.lean` | `weightedMedian_isCondorcetWinner`, `weightedMedian_minimizes_L1`, `weightedMedian_maximizes_totalSupport` | Proved |
| T4 | `Preana/Basic.lean` | `exists_weightedMedian_player` | Proved |
| D4 | `Preana/Probabilities.lean` | `probSuccessPrinted`, `probSuccess` | Formalized |
| T5 | `Preana/Probabilities.lean` | `probSuccessPrinted_gt_one_counterexample`, `probSuccessPrinted_neg_counterexample`, `probSuccessPrinted_zero_denom_counterexample` | Counterexample |
| T6 | `Preana/Probabilities.lean` | `probSuccess_mem_Icc`, `probSuccess_add_symm` | Repaired and proved |
| D5 | `Preana/Probabilities.lean` | `probStatusQuoPrinted`, `probStatusQuo` | Formalized |
| T7 | `Preana/Probabilities.lean` | `probStatusQuoPrinted_gt_one_counterexample` | Counterexample |
| T8 | `Preana/Probabilities.lean` | `probStatusQuo_mem_Icc` | Repaired and proved |
| D6 | `Preana/Probabilities.lean` | `probPositiveChange` | Formalized |
| T9 | `Preana/Probabilities.lean` | `probPositiveChange_zero_or_one`, `probPositiveChange_iff_closer` | Proved |
| D7 | `Preana/ExpectedUtility.lean` | `utilBase`, `utilSuccess`, `utilFail`, `utilStatusQuo` | Formalized |
| D8 | `Preana/ExpectedUtility.lean` | `betterBasePrinted`, `betterBase`, `worseBase`, `utilBetter`, `utilWorse` | Formalized |
| T10 | `Preana/ExpectedUtility.lean` | `betterBasePrinted_neg_counterexample` | Counterexample |
| T11 | `Preana/ExpectedUtility.lean` | `betterBase_mem_Icc`, `worseBase_mem_Icc`, `util_ordering`, `util_better_worse_ordering` | Repaired and proved |
| T12 | `Preana/ExpectedUtility.lean` | `utilBase_mono_r`, `utilStatusQuo_one`, `utilSuccess_one`, `utilFail_one`, `utilSuccess_add_utilFail_one` | Proved |
| D9 | `Preana/ExpectedUtility.lean` | `expectedUtility` | Formalized |
| D10 | `Preana/ExpectedUtility.lean` | `Scenario`, `classifyScenario` | Formalized |
| T13 | `Preana/ExpectedUtility.lean` | `expectedUtility_self_statusQuo`, `expectedUtility_mono_P`, `classifyScenario_swap` | Proved |
| D11 | `Preana/RiskLearning.lean` | `riskScore` | Formalized |
| D12 | `Preana/RiskLearning.lean` | `riskFactor` | Formalized |
| T14 | `Preana/RiskLearning.lean` | `riskScore_mem_Icc`, `riskFactor_mem_Icc`, `riskFactor_neg_one`, `riskFactor_zero`, `riskFactor_one`, `riskFactor_strictAntiOn`, `riskFactor_neg` | Proved |
| D13 | `Preana/RiskLearning.lean` | `OfferOutcome`, `learnDelta`, `updateLearn` | Formalized |
| D14 | `Preana/RiskLearning.lean` | `updateRisk` | Formalized |
| T15 | `Preana/RiskLearning.lean` | `updateRisk_gt_of_pos`, `updateRisk_lt_of_neg`, `updateRisk_salience_zero`, `updateRisk_default_escapes_below_half`, `updateRisk_escapes_below_zero`, `updateRisk_escapes_above_two` | Proved |
| E1 | `Preana/CaseStudies.lean` | `cs1_totalWeight`, `cs1_median_is_business`, `cs1_table2_median_is_business`, `cs1_military_discrepancy` | Proved |
| E2 | `Preana/CaseStudies.lean` | `cs2_totalWeight`, `cs2_median_is_seven`, `cs2_probSuccess_UK_vs_Germany` | Proved |
| E3 | `Preana/CaseStudies.lean` | `cs3_totalWeight`, `cs3_median_is_five` | Proved |

## Observations

- Printed Eq. (4) omits absolute values in the denominator, allowing values outside $[0, 1]$ and zero denominators; adding $|\cdot|$ gives $P \in [0, 1]$ for every profile, and complementarity when the denominator is positive; if the repaired denominator is zero, Lean returns $0$ in both directions.
- Printed Section 2.5 $Q$ omits the salience factor $S_k$ on $P_k$, allowing values above $1$; multiplying $P_k$ by $S_k$ restores $Q \in [0, 1]$.
- Printed $U_{bi}$/$U_{wi}$ multiply $|x_i - \mu|$ by $|x_i - x_j|$ over a single span $\Delta$, allowing negative power bases; replacing the product with the sum restores bases in $[0, 1]$.
- Printed Eq. (3) repeats superscript $i$ on its right-hand side instead of $j$; printed Eq. (5) sums over index $i$ instead of opponent index $j$.
- Eq. (7) has no clamping, so for any $\beta > 0$ and $S_i > 0$, some signed integer learning entry pushes one update outside $[1/2, 2]$ and below $0$.
- Table 1 lists `MILITARY` at $14.10$ whereas Table 2 lists $14.00$; both give the same initial median voter ($13.75$, `BUSINESS`).
- Multi-round offer-selection and capability-update rules are not fully specified in the paper, so case-study verification covers exact initial-round statistics rather than multi-round trajectories.

Extensions beyond the paper (`X1`–`X7`, `Preana/Extensions.lean`) add robust guarded variants for boundary cases and stronger results; these guards and stronger results go beyond the paper.
