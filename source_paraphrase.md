# Source Paraphrase: Preana (Eftekhari & Rahimi, 2014)

## Reference

```bibtex
@article{EftekhariRahimi2014,
  author  = {Zahra Eftekhari and Shahram Rahimi},
  title   = {Preana: Game Theory Based Prediction with Reinforcement Learning},
  journal = {Natural Science},
  year    = {2014},
  volume  = {6},
  number  = {13},
  pages   = {1108--1121},
  month   = aug,
  doi     = {10.4236/ns.2014.613099}
}
```

This document provides an independent mathematical-English paraphrase of every definition, structure, claim, and numeric case study from `EftekhariRahimi2014` that is formalized in Lean 4 under `Preana/`. No original prose from the paper is copied here. Each item has a stable identifier (`D*`, `T*`, `E*`) and a recorded verification outcome.

---

## 1. Model Input and Median Voter (`Preana/Basic.lean`)

### D1. Stakeholder Game Profile
A stakeholder profile with $n$ players ($i \in \{0, \dots, n-1\}$) consists of three real-valued vectors:
- ideal positions $x_i \in \mathbb{R}$ on a one-dimensional continuum,
- capabilities (weights of power) $c_i \ge 0$,
- issue saliences $s_i \in [0, 1]$.

The effective voting weight of player $i$ is $w_i = c_i s_i \ge 0$, and the total weight is $W = \sum_{i} w_i$. For a non-degenerate profile with $x_{\max} > x_{\min}$, the issue span is $\Delta = x_{\max} - x_{\min} > 0$.

- **Outcome:** Formalized (`Preana.Profile`, `Preana.PlayerQ`).

### D2. Pairwise Support and Total Support (Eq. 1)
Given a profile with positive span $\Delta > 0$, player $k$'s pairwise support for position $x_j$ over position $x_m$ is
$$v_k^{jm} = c_k s_k \cdot \frac{|x_k - x_m| - |x_k - x_j|}{\Delta}.$$
The aggregate pairwise vote for $j$ over $m$ is $v^{jm} = \sum_{k} v_k^{jm}$, and player $j$'s total support across all opponents is $\operatorname{TotalSupport}(j) = \sum_{m} v^{jm}$. The unnormalized pairwise vote is $\tilde{v}^{jm} = \sum_k w_k (|x_k - x_m| - |x_k - x_j|) = \Delta \cdot v^{jm}$.

- **Outcome:** Formalized (`Preana.pairwiseVote`, `Preana.totalSupport`).

### D3. Weighted Median and Condorcet Winner
A real number $\mu \in \mathbb{R}$ is a weighted median of positions $x_0, \dots, x_{n-1}$ with nonnegative weights $w_0, \dots, w_{n-1}$ (total weight $W = \sum_k w_k$) if
$$\sum_{k : x_k \le \mu} w_k \ge \frac{W}{2} \quad \text{and} \quad \sum_{k : x_k \ge \mu} w_k \ge \frac{W}{2}.$$
A position $\mu$ is a Condorcet winner under linear-distance voting if $\tilde{v}(\mu, y) = \sum_k w_k (|x_k - y| - |x_k - \mu|) \ge 0$ for every $y \in \mathbb{R}$.

- **Outcome:** Formalized (`Preana.IsWeightedMedian`, `Preana.IsCondorcetWinner`).

### T1. Antisymmetry of Pairwise Votes
For any players $j, m$, $v^{jm} = -v^{mj}$ and $v^{jj} = 0$ (and likewise for unnormalized votes $\tilde{v}$).

- **Outcome:** Proved (`Preana.pairwiseVote_antisymm`, `Preana.pairwiseVote_self`).

### T2. Equivalence of Total Support Maximization and Weighted $L^1$ Minimization
For a profile with $n \ge 1$ players and $\Delta > 0$, player $j$ maximizes $\operatorname{TotalSupport}(j)$ if and only if $x_j$ minimizes the weighted $L^1$ distance $L_1(y) = \sum_k w_k |x_k - y|$ over players' positions.

- **Outcome:** Proved (`Preana.totalSupport_le_iff_weightedL1_ge`).

### T3. Black's 1D Median Voter Theorem (Condorcet Winner and $L^1$ Optimality)
If $\mu \in \mathbb{R}$ is a weighted median of $(x, w)$ with $w_k \ge 0$, then:
1. $\mu$ is a Condorcet winner: $\sum_k w_k (|x_k - y| - |x_k - \mu|) \ge 0$ for every $y \in \mathbb{R}$.
2. $\mu$ globally minimizes weighted $L^1$ distance: $\sum_k w_k |x_k - \mu| \le \sum_k w_k |x_k - y|$ for every $y \in \mathbb{R}$.
3. Consequently, any player $j$ whose position $x_j$ is a weighted median maximizes $\operatorname{TotalSupport}(j)$ among all players.

- **Outcome:** Proved (`Preana.weightedMedian_isCondorcetWinner`, `Preana.weightedMedian_minimizes_L1`, `Preana.weightedMedian_maximizes_totalSupport`).

### T4. Existence of a Weighted Median Among Player Positions
For any finite nonempty set of players with nonnegative weights $w_k \ge 0$, there exists a player $j$ whose position $x_j$ is a weighted median.

- **Outcome:** Proved (`Preana.exists_weightedMedian_player`).

---

## 2. Transition Probabilities (`Preana/Probabilities.lean`)

### D4. Probability of Success $P$ (Printed vs. Repaired Eq. 4)
Let $a_k(i, j) = c_k s_k (|x_k - x_j| - |x_k - x_i|)$ be player $k$'s net support for $i$ over $j$.
- **Printed formula:** $P_{\mathrm{printed}}(i, j) = \frac{\sum_{k : a_k > 0} a_k}{\sum_{k} a_k}$.
- **Repaired formula:** $P_{\mathrm{rep}}(i, j) = \frac{\sum_{k : a_k > 0} a_k}{\sum_{k} |a_k|}$.

- **Outcome:** Formalized (`Preana.probSuccessPrinted`, `Preana.probSuccess`).

### T5. Counterexample to Printed Probability of Success (Eq. 4)
The paper claims the printed formula $P_{\mathrm{printed}}(i, j)$ always lies in $[0, 1]$. This is false:
- With two players having $c = (2, 1)$, $s = (1, 1)$, $x = (0, 1)$, $P_{\mathrm{printed}}(0, 1) = 2 > 1$.
- With $c = (1, 2)$, $s = (1, 1)$, $x = (0, 1)$, $P_{\mathrm{printed}}(0, 1) = -1 < 0$.
- With $c = (1, 1)$, $s = (1, 1)$, $x = (0, 1)$, the printed denominator is $0$ despite nonzero support.

- **Outcome:** Counterexample proved (`Preana.probSuccessPrinted_gt_one_counterexample`, `Preana.probSuccessPrinted_neg_counterexample`, `Preana.probSuccessPrinted_zero_denom_counterexample`).

### T6. Repaired Probability of Success Bounds and Complementarity
With absolute values in the denominator, $P_{\mathrm{rep}}(i, j) \in [0, 1]$ unconditionally. Moreover, whenever $\sum_k |a_k(i, j)| > 0$, $P_{\mathrm{rep}}(i, j) + P_{\mathrm{rep}}(j, i) = 1$.

- **Outcome:** Repaired and proved (`Preana.probSuccess_mem_Icc`, `Preana.probSuccess_add_symm`).

### D5. Probability of Status Quo $Q$ (Printed vs. Repaired Section 2.5)
Given saliences $S_k \in [0, 1]$ and win probabilities $P_k \in [0, 1]$ against third parties $k \notin \{i, j\}$:
- **Printed formula:** $Q_{\mathrm{printed}}(i, j) = \prod_{k \neq i,\, k \neq j} (P_k + (1 - S_k))$.
- **Repaired formula:** $Q_{\mathrm{rep}}(i, j) = \prod_{k \neq i,\, k \neq j} (S_k P_k + (1 - S_k))$.

- **Outcome:** Formalized (`Preana.probStatusQuoPrinted`, `Preana.probStatusQuo`).

### T7. Counterexample to Printed Probability of Status Quo
The printed formula $Q_{\mathrm{printed}}$ is not bounded by $1$ even when all $P_k, S_k \in [0, 1]$. With three players and third-party values $S_2 = 1/2$, $P_2 = 4/5$, $Q_{\mathrm{printed}}(0, 1) = 13/10 > 1$.

- **Outcome:** Counterexample proved (`Preana.probStatusQuoPrinted_gt_one_counterexample`).

### T8. Repaired Probability of Status Quo Lies in $[0, 1]$
If $S_k \in [0, 1]$ and $P_k \in [0, 1]$ for every $k \notin \{i, j\}$, then $0 \le Q_{\mathrm{rep}}(i, j) \le 1$.

- **Outcome:** Repaired and proved (`Preana.probStatusQuo_mem_Icc`).

### D6. Probability of Positive Change $T$ (Section 2.6)
When player $i$ does not challenge player $j$ and $j$ moves toward the median voter $\mu$, $T(x_i, x_j, \mu) = 1$ if $(x_i - x_j)(\mu - x_j) > 0$ (i.e., $x_i$ and $\mu$ lie on the same side of $x_j$) and $T(x_i, x_j, \mu) = 0$ otherwise.

- **Outcome:** Formalized (`Preana.probPositiveChange`).

### T9. Characterization of Positive Change $T$
For all $x_i, x_j, \mu \in \mathbb{R}$, $T(x_i, x_j, \mu) \in \{0, 1\}$. Whenever $x_j \neq \mu$ and $x_j \neq x_i$, for any step size $\varepsilon$ with $0 < \varepsilon < \min(|\mu - x_j|, |x_i - x_j|)$, shifting $x_j$ by $\varepsilon$ toward $\mu$ strictly decreases $|x_i - x_j|$ if and only if $T(x_i, x_j, \mu) = 1$.

- **Outcome:** Proved (`Preana.probPositiveChange_zero_or_one`, `Preana.probPositiveChange_iff_closer`).

---

## 3. Expected Utilities and Offer Scenarios (`Preana/ExpectedUtility.lean`)

### D7. Core Component Utilities $U_{si}, U_{fi}, U_{sq}$
For normalized distance $d = |x_i - x_j| / \Delta \in [0, 1]$ and positive risk/security exponent $r > 0$, define the utility map $u(b, r) = 2 - 4 b^r$ and:
- $U_{si}(d, r) = u\bigl(\tfrac{1}{2} - \tfrac{1}{2} d,\, r\bigr)$,
- $U_{fi}(d, r) = u\bigl(\tfrac{1}{2} + \tfrac{1}{2} d,\, r\bigr)$,
- $U_{sq}(r) = u\bigl(\tfrac{1}{2},\, r\bigr)$.

- **Outcome:** Formalized (`Preana.utilBase`, `Preana.utilSuccess`, `Preana.utilFail`, `Preana.utilStatusQuo`).

### D8. Improvement/Worsening Utilities $U_{bi}, U_{wi}$ (Printed vs. Repaired)
- **Printed base (p. 1112):** $b_{\mathrm{printed}}(x_i, x_j, \mu, \Delta) = \tfrac{1}{2} - \tfrac{1}{4} \cdot \frac{|x_i - \mu| \cdot |x_i - x_j|}{\Delta}$.
- **Repaired dimensionless base:** $b_{bi}(x_i, x_j, \mu, \Delta) = \tfrac{1}{2} - \tfrac{1}{4} \cdot \frac{|x_i - \mu| + |x_i - x_j|}{\Delta}$, $b_{wi}(x_i, x_j, \mu, \Delta) = \tfrac{1}{2} + \tfrac{1}{4} \cdot \frac{|x_i - \mu| + |x_i - x_j|}{\Delta}$, with $U_{bi} = u(b_{bi}, r)$ and $U_{wi} = u(b_{wi}, r)$.

- **Outcome:** Formalized (`Preana.betterBasePrinted`, `Preana.utilBetter`, `Preana.utilWorse`).

### T10. Counterexample to Printed $U_{bi}$ Base
Because the printed numerator multiplies $|x_i - \mu|$ and $|x_i - x_j|$ while dividing only once by $\Delta$, the base $b_{\mathrm{printed}}$ is not dimensionless and can be strictly negative. For $x_{\min} = 0$, $x_{\max} = 4$ ($\Delta = 4$), $x_i = 0$, $x_j = 4$, $\mu = 4$, $b_{\mathrm{printed}} = -1/2 < 0$, making real exponentiation by non-integer $r \in [1/2, 2]$ ill-posed.

- **Outcome:** Counterexample proved (`Preana.betterBasePrinted_neg_counterexample`).

### T11. Repaired Component Utility Bounds and Ordering
For any $r > 0$, $d \in [0, 1]$, and $x_i, x_j, \mu \in [x_{\min}, x_{\max}]$ with $\Delta = x_{\max} - x_{\min} > 0$:
1. $b_{bi} \in [0, 1/2]$ and $b_{wi} \in [1/2, 1]$.
2. $-2 \le U_{fi}(d, r) \le U_{sq}(r) \le U_{si}(d, r) \le 2$.
3. $-2 \le U_{wi} \le U_{sq}(r) \le U_{bi} \le 2$.

- **Outcome:** Repaired and proved (`Preana.betterBase_mem_Icc`, `Preana.worseBase_mem_Icc`, `Preana.util_ordering`, `Preana.util_better_worse_ordering`).

### T12. Monotonicity in Risk Exponent $r$ and Risk-Neutral Identities
1. For any base $b \in [0, 1]$ and $0 < r_1 \le r_2$, $u(b, r_1) \le u(b, r_2)$ (confirming the paper's claim that component utilities increase with $r$).
2. At risk neutrality ($r = 1$): $U_{sq}(1) = 0$, $U_{si}(d, 1) = 2d$, $U_{fi}(d, 1) = -2d$, and $U_{si}(d, 1) + U_{fi}(d, 1) = 0$.

- **Outcome:** Proved (`Preana.utilBase_mono_r`, `Preana.utilStatusQuo_one`, `Preana.utilSuccess_one`, `Preana.utilFail_one`, `Preana.utilSuccess_add_utilFail_one`).

### D9. Game-Tree Expected Utility (Eqs. 2–3)
Given salience $S_j$, win probability $P$, status-quo probability $Q$, positive-change probability $T$, and component utilities $(U_{si}, U_{fi}, U_{sq}, U_{bi}, U_{wi})$, the expected utility of challenging minus not challenging is
$$E(U) = S_j \bigl(P U_{si} + (1 - P) U_{fi}\bigr) + (1 - S_j) U_{si} - Q U_{sq} - (1 - Q)\bigl(T U_{bi} + (1 - T) U_{wi}\bigr).$$
*(Editorial note: printed Eq. 3 for the perceived utility $E^j(U_{ij})$ repeats superscript $i$ on its right-hand side instead of $j$; the formalization instantiates the same formula with the perceived exponent $r_{ji}$.)*

- **Outcome:** Formalized (`Preana.expectedUtility`).

### D10. Six-Sector Polar Scenario Partition (Figure 3)
Every pair $(e_i, e_j) \in \mathbb{R}^2$ of mutual expected utilities is classified into one of five outcome types across six sectors:
- `conflict`: $e_i > 0 \land e_j > 0$,
- `stalemate`: $e_i \le 0 \land e_j \le 0$,
- `compromise`: $(e_i > 0 \land e_j \le 0 \land e_i + e_j \ge 0) \lor (e_i \le 0 \land e_j > 0 \land e_i + e_j \ge 0)$,
- `jAcquiesces`: $e_i > 0 \land e_j < 0 \land e_i + e_j < 0$,
- `iAcquiesces`: $e_i < 0 \land e_j > 0 \land e_i + e_j < 0$.

- **Outcome:** Formalized (`Preana.Scenario`, `Preana.classifyScenario`).

### T13. Expected Utility and Scenario Partition Properties
1. **Zero self-challenge under status quo:** If $d = 0$ (i.e., $x_i = x_j$) and $Q = 1$, then $E(U) = 0$.
2. **Monotonicity in $P$:** If $S_j \ge 0$ and $U_{fi} \le U_{si}$, then $E(U)$ is non-decreasing in $P$.
3. **Scenario swap symmetry:** Swapping $(e_i, e_j) \mapsto (e_j, e_i)$ swaps `iAcquiesces` and `jAcquiesces` while preserving `conflict`, `stalemate`, and `compromise`.

- **Outcome:** Proved (`Preana.expectedUtility_self_statusQuo`, `Preana.expectedUtility_mono_P`, `Preana.classifyScenario_swap`).

---

## 4. Risk Normalization and Reinforcement Learning (`Preana/RiskLearning.lean`)

### D11. Normalized Risk Score $R_i$ (Eq. 5)
Given actual summed expected utility $S_{\mathrm{act}}$, maximum feasible sum $S_{\max}$, and minimum feasible sum $S_{\min}$,
$$R = \frac{2 S_{\mathrm{act}} - S_{\max} - S_{\min}}{S_{\max} - S_{\min}}.$$
*(Editorial note: printed Eq. 5 writes the summation index as $i = 1 \dots n$ instead of summing over opponents $j = 1 \dots n$.)*

- **Outcome:** Formalized (`Preana.riskScore`).

### D12. Security / Risk Exponent $r_i$ (Eq. 6)
Given $R \in \mathbb{R}$,
$$r(R) = \frac{1 - R/3}{1 + R/3}.$$

- **Outcome:** Formalized (`Preana.riskFactor`).

### T14. Range, Endpoints, Antitonicity, and Reciprocity of Risk Factor (Eqs. 5–6)
1. Whenever $S_{\min} \le S_{\mathrm{act}} \le S_{\max}$ and $S_{\min} < S_{\max}$, $-1 \le R \le 1$.
2. For $-1 \le R \le 1$, $1/2 \le r(R) \le 2$, with $r(-1) = 2$, $r(0) = 1$, and $r(1) = 1/2$.
3. $r$ is strictly decreasing on $[-1, 1]$: $-1 \le R_1 < R_2 \le 1 \implies r(R_2) < r(R_1)$.
4. Reciprocity: for $R \in [-1, 1]$, $r(-R) = (r(R))^{-1}$.

- **Outcome:** Proved (`Preana.riskScore_mem_Icc`, `Preana.riskFactor_mem_Icc`, `Preana.riskFactor_neg_one`, `Preana.riskFactor_zero`, `Preana.riskFactor_one`, `Preana.riskFactor_strictAntiOn`, `Preana.riskFactor_neg`).

### D13. Seven-Outcome Learning Matrix Update (Section 3.2)
An offer outcome for proposer $i$ against $j$ updates the integer entry $\mathrm{learn}_{ij} \in \mathbb{Z}$ by $\Delta \mathrm{learn} \in \{-3, -2, -1, +1, +2, +3\}$:
- no response: $-1$;
- confrontation where $i$ moves toward $j$: $-3$;
- compromise where $i$ moves more than $j$: $-2$;
- $i$ capitulates to $j$: $-3$;
- confrontation where $j$ moves toward $i$: $+1$;
- compromise where $j$ moves more than $i$: $+2$;
- $j$ capitulates to $i$: $+3$.

- **Outcome:** Formalized (`Preana.OfferOutcome`, `Preana.learnDelta`, `Preana.updateLearn`).

### D14. Reinforcement-Learning Risk Update (Eq. 7)
Given current exponent $r_{ij}$, learning rate $\beta$ (default $\beta = 0.01$), salience $S_i$, and integer entry $L = \mathrm{learn}_{ij}$, one update step sets
$$r'_{ij} = r_{ij} + \beta \cdot S_i \cdot L.$$

- **Outcome:** Formalized (`Preana.updateRisk`).

### T15. Direction and Unbounded Drift of the RL Risk Update (Eq. 7)
1. **Direction and indifference:** For $\beta > 0$ and $S_i > 0$, $L > 0 \implies r'_{ij} > r_{ij}$ and $L < 0 \implies r'_{ij} < r_{ij}$. If $S_i = 0$, then $r'_{ij} = r_{ij}$ regardless of $L$.
2. **Unbounded drift out of $[1/2, 2]$:** Because Eq. (7) has no clamping and adds $\beta S_i L$ each round, for any $\beta > 0$, $S_i > 0$, and initial $r_0$, repeated negative outcomes ($\Delta L = -3$) push $r_{ij}$ strictly below $1/2$ (and strictly below $0$) in finitely many rounds, and repeated positive outcomes ($\Delta L = +3$) push $r_{ij}$ strictly above $2$. In particular, at the paper's default $\beta = 1/100$, $S_i = 1$, $r_0 = 1/2$, even a single round of loss ($L = -1$) gives $r' = 49/100 < 1/2$.

- **Outcome:** Proved (`Preana.updateRisk_gt_of_pos`, `Preana.updateRisk_lt_of_neg`, `Preana.updateRisk_salience_zero`, `Preana.updateRisk_default_escapes_below_half`, `Preana.updateRisk_escapes_below_zero`, `Preana.updateRisk_escapes_above_two`).

---

## 5. Numeric Case Studies (`Preana/CaseStudies.lean`)

### E1. Case Study 1 — Oil Floor Price (Tables 1 and 2, 17 Players)
Exact rational encoding of the 17-player oil floor price dataset from Table 1 (and the Table 2 variant where `MILITARY` has initial position $14.00$ instead of $14.10$).
- Total voting weight $W = 4181/400 = 10.4525$.
- Initial weighted median (and Eq. 1 total-support winner) is `BUSINESS` at position $55/4 = 13.75$ in both Table 1 and Table 2 variants, matching Table 2's reported initial Median Voter ($13.75$).
- Discrepancy flagged: Table 1 lists `MILITARY` at $14.10$ whereas Table 2 lists `MILITARY` at $14.00$.

- **Outcome:** Proved via exact rational arithmetic (`Preana.cs1_totalWeight`, `Preana.cs1_median_is_business`, `Preana.cs1_table2_median_is_business`, `Preana.cs1_military_discrepancy`).

### E2. Case Study 2 — EU Automobile Emission Standards Delay (Table 3, 10 Players)
Exact rational encoding of the 10-player emissions delay dataset from Table 3.
- Total voting weight $W = 677/1000 = 0.677$.
- Initial weighted median is position $7$ (held by Belgium, Ireland, and Greece).

- **Outcome:** Proved via exact rational arithmetic (`Preana.cs2_totalWeight`, `Preana.cs2_median_is_seven`, `Preana.cs2_probSuccess_UK_vs_Germany`).

### E3. Case Study 3 — Iran 2013 Presidential Election (Table 4, 8 Players)
Exact rational encoding of the 8-candidate election dataset from Table 4.
- Total voting weight $W = 2911/2000 = 1.4555$.
- Initial weighted median is position $5$ (held by Ghalibaf and Velayati), matching Round 1 of Figure 13.

- **Outcome:** Proved via exact rational arithmetic (`Preana.cs3_totalWeight`, `Preana.cs3_median_is_five`).
