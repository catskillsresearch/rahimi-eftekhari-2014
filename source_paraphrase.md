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

This document provides an independent mathematical-English paraphrase of every definition, structure, claim, and numeric case study from `EftekhariRahimi2014` that is formalized in Lean 4 under `Bargaining/`. No original prose from the paper is copied here. Each item has a stable identifier (`D*`, `T*`, `E*`) and a recorded verification outcome.

---

## 1. Model Input and Median Voter (`Bargaining/Basic.lean`)

### D1. Stakeholder Game Profile
A stakeholder profile with $n$ players ($i \in \{0, \dots, n-1\}$) consists of three real-valued vectors:
- ideal positions $x_i \in \mathbb{R}$ on a one-dimensional continuum,
- capabilities (weights of power) $c_i \ge 0$,
- issue saliences $s_i \in [0, 1]$.

The effective voting weight of player $i$ is $w_i = c_i s_i \ge 0$, and the total weight is $W = \sum_{i} w_i$. For a non-degenerate profile with $x_{\max} > x_{\min}$, the issue span is $\Delta = x_{\max} - x_{\min} > 0$.

- **Outcome:** Formalized (`Bargaining.Profile`, `Bargaining.PlayerQ`).

### D2. Pairwise Support and Total Support (Eq. 1)
Given a profile with positive span $\Delta > 0$, player $k$'s pairwise support for position $x_j$ over position $x_m$ is
$$v_k^{jm} = c_k s_k \cdot \frac{|x_k - x_m| - |x_k - x_j|}{\Delta}.$$
The aggregate pairwise vote for $j$ over $m$ is $v^{jm} = \sum_{k} v_k^{jm}$, and player $j$'s total support across all opponents is $\operatorname{TotalSupport}(j) = \sum_{m} v^{jm}$. The unnormalized pairwise vote is $\tilde{v}^{jm} = \sum_k w_k (|x_k - x_m| - |x_k - x_j|) = \Delta \cdot v^{jm}$.

Zero-span convention: the quotient is undefined when $\Delta = 0$; Lean's totalized division then returns $0$ for every normalized vote and every total support.

- **Outcome:** Formalized (`Bargaining.pairwiseVote`, `Bargaining.totalSupport`).

### D3. Weighted Median and Condorcet Winner
A real number $\mu \in \mathbb{R}$ is a weighted median of positions $x_0, \dots, x_{n-1}$ with nonnegative weights $w_0, \dots, w_{n-1}$ (total weight $W = \sum_k w_k$) if
$$\sum_{k : x_k \le \mu} w_k \ge \frac{W}{2} \quad \text{and} \quad \sum_{k : x_k \ge \mu} w_k \ge \frac{W}{2}.$$
A position $\mu$ is a Condorcet winner under linear-distance voting if $\tilde{v}(\mu, y) = \sum_k w_k (|x_k - y| - |x_k - \mu|) \ge 0$ for every $y \in \mathbb{R}$.

- **Outcome:** Formalized (`Bargaining.IsWeightedMedian`, `Bargaining.IsCondorcetWinner`).

### T1. Antisymmetry of Pairwise Votes
For any players $j, m$, $v^{jm} = -v^{mj}$ and $v^{jj} = 0$ (and likewise for unnormalized votes $\tilde{v}$). These normalized identities hold for an arbitrary span, including $\Delta = 0$, where Lean's totalized division returns $0$ for every normalized vote.

- **Outcome:** Proved (`Bargaining.pairwiseVote_antisymm`, `Bargaining.pairwiseVote_self`).

### T2. Equivalence of Total Support Maximization and Weighted $L^1$ Minimization
For a profile with $n \ge 1$ players and $\Delta > 0$, player $j$ maximizes $\operatorname{TotalSupport}(j)$ if and only if $x_j$ minimizes the weighted $L^1$ distance $L_1(y) = \sum_k w_k |x_k - y|$ over players' positions.

- **Outcome:** Proved (`Bargaining.totalSupport_le_iff_weightedL1_ge`).

### T3. Preana's Weighted Aggregate-Distance Analogue of Black's 1D Median Voter Theorem (Condorcet Winner and $L^1$ Optimality)
If $\mu \in \mathbb{R}$ is a weighted median of $(x, w)$ with $w_k \ge 0$, then:
1. $\mu$ is a Condorcet winner: $\sum_k w_k (|x_k - y| - |x_k - \mu|) \ge 0$ for every $y \in \mathbb{R}$.
2. $\mu$ globally minimizes weighted $L^1$ distance: $\sum_k w_k |x_k - \mu| \le \sum_k w_k |x_k - y|$ for every $y \in \mathbb{R}$.
3. Consequently, any player $j$ whose position $x_j$ is a weighted median maximizes $\operatorname{TotalSupport}(j)$ among all players.

The pairwise comparison is Preana's weighted aggregate-distance rule: it uses the sum of weighted distance differences $\tilde v$, not weighted majority counts, so it differs from weighted majority voting. Comparing positions $0$ and $10$, a voter of weight $2$ at position $4$ and a voter of weight $1$ at position $10$: weighted majority prefers $0$ ($2$ versus $1$), but the aggregate-distance score $\tilde v(0, 10) = 2 \cdot (6 - 4) - 1 \cdot (10 - 0) = -6 < 0$, so $0$ loses to $10$.

- **Outcome:** Proved (`Bargaining.weightedMedian_isCondorcetWinner`, `Bargaining.weightedMedian_minimizes_L1`, `Bargaining.weightedMedian_maximizes_totalSupport`).

### T4. Existence of a Weighted Median Among Player Positions
For any finite nonempty set of players with nonnegative weights $w_k \ge 0$, there exists a player $j$ whose position $x_j$ is a weighted median.

- **Outcome:** Proved (`Bargaining.exists_weightedMedian_player`).

---

## 2. Transition Probabilities (`Bargaining/Probabilities.lean`)

### D4. Probability of Success $P$ (Printed vs. Refined Eq. 4)
Let $a_k(i, j) = c_k s_k (|x_k - x_j| - |x_k - x_i|)$ be player $k

- **Outcome:** Formalized (`Bargaining.probSuccessPrinted`, `Bargaining.probSuccess`).

### T5. Counterexample to Printed Probability of Success (Eq. 4)
The paper claims the printed formula $P_{\mathrm{printed}}(i, j)$ always lies in $[0, 1]$. This is false:
- With two players having $c = (2, 1)$, $s = (1, 1)$, $x = (0, 1)$, $P_{\mathrm{printed}}(0, 1) = 2 > 1$.
- With $c = (1, 2)$, $s = (1, 1)$, $x = (0, 1)$, $P_{\mathrm{printed}}(0, 1) = -1 < 0$.
- With $c = (1, 1)$, $s = (1, 1)$, $x = (0, 1)$, the printed denominator is $0$ despite nonzero support.

- **Outcome:** Counterexample proved (`Bargaining.probSuccessPrinted_gt_one_counterexample`, `Bargaining.probSuccessPrinted_neg_counterexample`, `Bargaining.probSuccessPrinted_zero_denom_counterexample`).

### T6. Refined Probability of Success Bounds and Complementarity
With absolute values in the denominator, $P_{\mathrm{ref}}(i, j) \in [0, 1]$ for every profile, including when the denominator $\sum_k |a_k(i, j)|$ is zero. Moreover, whenever $\sum_k |a_k(i, j)| > 0$, $P_{\mathrm{ref}}(i, j) + P_{\mathrm{ref}}(j, i) = 1$.

Zero-denominator convention: when $\sum_k |a_k(i, j)| = 0$, which happens for distinct players with the same position or when all voting weights are zero, the mathematical quotient is undefined. Lean's totalized division returns $0$ for both $P_{\mathrm{ref}}(i, j)$ and $P_{\mathrm{ref}}(j, i)$, so the range bound $[0, 1]$ holds there but $P_{\mathrm{ref}}(i, j) + P_{\mathrm{ref}}(j, i) = 0$. Complementarity $P_{\mathrm{ref}}(i, j) + P_{\mathrm{ref}}(j, i) = 1$ requires the positive-denominator hypothesis $\sum_k |a_k(i, j)| > 0$.

- **Outcome:** Refined and proved (`Bargaining.probSuccess_mem_Icc`, `Bargaining.probSuccess_add_symm`).

### D5. Probability of Status Quo $Q$ (Printed vs. Refined Section 2.5)
Given saliences $S_k \in [0, 1]$ and win probabilities $P_k \in [0, 1]$ against third parties $k \notin \{i, j\}$:
- **Printed formula:** $Q_{\mathrm{printed}}(i, j) = \prod_{k \neq i,\, k \neq j} (P_k + (1 - S_k))$.
- **Refined formula:** $Q_{\mathrm{ref}}(i, j) = \prod_{k \neq i,\, k \neq j} (S_k P_k + (1 - S_k))$.

- **Outcome:** Formalized (`Bargaining.probStatusQuoPrinted`, `Bargaining.probStatusQuo`).

### T7. Counterexample to Printed Probability of Status Quo
The printed formula $Q_{\mathrm{printed}}$ is not bounded by $1$ even when all $P_k, S_k \in [0, 1]$. With three players and third-party values $S_2 = 1/2$, $P_2 = 4/5$, $Q_{\mathrm{printed}}(0, 1) = 13/10 > 1$.

- **Outcome:** Counterexample proved (`Bargaining.probStatusQuoPrinted_gt_one_counterexample`).

### T8. Refined Probability of Status Quo Lies in $[0, 1]$
If $S_k \in [0, 1]$ and $P_k \in [0, 1]$ for every $k \notin \{i, j\}$, then $0 \le Q_{\mathrm{ref}}(i, j) \le 1$.

- **Outcome:** Refined and proved (`Bargaining.probStatusQuo_mem_Icc`).

### D6. Probability of Positive Change $T$ (Section 2.6)
When player $i$ does not challenge player $j$ and $j$ moves toward the median voter $\mu$, $T(x_i, x_j, \mu) = 1$ if $(x_i - x_j)(\mu - x_j) > 0$ (i.e., $x_i$ and $\mu$ lie on the same side of $x_j$) and $T(x_i, x_j, \mu) = 0$ otherwise.

- **Outcome:** Formalized (`Bargaining.probPositiveChange`).

### T9. Characterization of Positive Change $T$
For all $x_i, x_j, \mu \in \mathbb{R}$, $T(x_i, x_j, \mu) \in \{0, 1\}$. Whenever $x_j \neq \mu$ and $x_j \neq x_i$, for any step size $\varepsilon$ with $0 < \varepsilon < \min(|\mu - x_j|, |x_i - x_j|)$, shifting $x_j$ by $\varepsilon$ toward $\mu$ strictly decreases $|x_i - x_j|$ if and only if $T(x_i, x_j, \mu) = 1$.

- **Outcome:** Proved (`Bargaining.probPositiveChange_zero_or_one`, `Bargaining.probPositiveChange_iff_closer`).

---

## 3. Expected Utilities and Offer Scenarios (`Bargaining/ExpectedUtility.lean`)

### D7. Core Component Utilities $U_{si}, U_{fi}, U_{sq}$
For normalized distance $d = |x_i - x_j| / \Delta \in [0, 1]$ and positive risk/security exponent $r > 0$, define the utility map $u(b, r) = 2 - 4 b^r$ and:
- $U_{si}(d, r) = u\bigl(\tfrac{1}{2} - \tfrac{1}{2} d,\, r\bigr)$,
- $U_{fi}(d, r) = u\bigl(\tfrac{1}{2} + \tfrac{1}{2} d,\, r\bigr)$,
- $U_{sq}(r) = u\bigl(\tfrac{1}{2},\, r\bigr)$.

- **Outcome:** Formalized (`Bargaining.utilBase`, `Bargaining.utilSuccess`, `Bargaining.utilFail`, `Bargaining.utilStatusQuo`).

### D8. Improvement/Worsening Utilities $U_{bi}, U_{wi}$ (Printed vs. Refined)
- **Printed base (p. 1112):** $b_{\mathrm{printed}}(x_i, x_j, \mu, \Delta) = \tfrac{1}{2} - \tfrac{1}{4} \cdot \frac{|x_i - \mu| \cdot |x_i - x_j|}{\Delta}$.
- **Refined dimensionless base:** $b_{bi}(x_i, x_j, \mu, \Delta) = \tfrac{1}{2} - \tfrac{1}{4} \cdot \frac{|x_i - \mu| + |x_i - x_j|}{\Delta}$, $b_{wi}(x_i, x_j, \mu, \Delta) = \tfrac{1}{2} + \tfrac{1}{4} \cdot \frac{|x_i - \mu| + |x_i - x_j|}{\Delta}$, with $U_{bi} = u(b_{bi}, r)$ and $U_{wi} = u(b_{wi}, r)$.

- **Outcome:** Formalized (`Bargaining.betterBasePrinted`, `Bargaining.utilBetter`, `Bargaining.utilWorse`).

### T10. Counterexample to Printed $U_{bi}$ Base
Because the printed numerator multiplies $|x_i - \mu|$ and $|x_i - x_j|$ while dividing only once by $\Delta$, the base $b_{\mathrm{printed}}$ is not dimensionless and can be strictly negative. For $x_{\min} = 0$, $x_{\max} = 4$ ($\Delta = 4$), $x_i = 0$, $x_j = 4$, $\mu = 4$, $b_{\mathrm{printed}} = -1/2 < 0$, making real exponentiation by non-integer $r \in [1/2, 2]$ ill-posed.

- **Outcome:** Counterexample proved (`Bargaining.betterBasePrinted_neg_counterexample`).

### T11. Refined Component Utility Bounds and Ordering
For any $r > 0$, $d \in [0, 1]$, and $x_i, x_j, \mu \in [x_{\min}, x_{\max}]$ with $\Delta = x_{\max} - x_{\min} > 0$:
1. $b_{bi} \in [0, 1/2]$ and $b_{wi} \in [1/2, 1]$.
2. $-2 \le U_{fi}(d, r) \le U_{sq}(r) \le U_{si}(d, r) \le 2$.
3. $-2 \le U_{wi} \le U_{sq}(r) \le U_{bi} \le 2$.

- **Outcome:** Refined and proved (`Bargaining.betterBase_mem_Icc`, `Bargaining.worseBase_mem_Icc`, `Bargaining.util_ordering`, `Bargaining.util_better_worse_ordering`).

### T12. Monotonicity in Risk Exponent $r$ and Risk-Neutral Identities
1. For any base $b \in [0, 1]$ and $0 < r_1 \le r_2$, $u(b, r_1) \le u(b, r_2)$ (confirming the paper's claim that component utilities increase with $r$).
2. At risk neutrality ($r = 1$): $U_{sq}(1) = 0$, $U_{si}(d, 1) = 2d$, $U_{fi}(d, 1) = -2d$, and $U_{si}(d, 1) + U_{fi}(d, 1) = 0$.

- **Outcome:** Proved (`Bargaining.utilBase_mono_r`, `Bargaining.utilStatusQuo_one`, `Bargaining.utilSuccess_one`, `Bargaining.utilFail_one`, `Bargaining.utilSuccess_add_utilFail_one`).

### D9. Game-Tree Expected Utility (Eqs. 2–3)
Given salience $S_j$, win probability $P$, status-quo probability $Q$, positive-change probability $T$, and component utilities $(U_{si}, U_{fi}, U_{sq}, U_{bi}, U_{wi})$, the expected utility of challenging minus not challenging is
$$E(U) = S_j \bigl(P U_{si} + (1 - P) U_{fi}\bigr) + (1 - S_j) U_{si} - Q U_{sq} - (1 - Q)\bigl(T U_{bi} + (1 - T) U_{wi}\bigr).$$
*(Editorial note: printed Eq. 3 for the perceived utility $E^j(U_{ij})$ repeats superscript $i$ on its right-hand side instead of $j$; the expected-utility definition takes the component utilities as scalar inputs, and substituting the perceived exponent $r_{ji}$ is a way of using this generic formula, left to the caller.)*

- **Outcome:** Formalized (`Bargaining.expectedUtility`).

### D10. Six-Sector Polar Scenario Partition (Figure 3)
Because Section 2.7 leaves the mixed-sign sector boundaries of Figure 3 unspecified, we adopt the modeling choice $e_i + e_j = 0$ to separate `compromise` from acquiescence and assign equality ($e_i + e_j = 0$) to `compromise`. Under this convention, every pair $(e_i, e_j) \in \mathbb{R}^2$ of mutual expected utilities is classified into one of five outcome types across six sectors:
- `conflict`: $e_i > 0 \land e_j > 0$,
- `stalemate`: $e_i \le 0 \land e_j \le 0$,
- `compromise`: $(e_i > 0 \land e_j \le 0 \land e_i + e_j \ge 0) \lor (e_i \le 0 \land e_j > 0 \land e_i + e_j \ge 0)$,
- `jAcquiesces`: $e_i > 0 \land e_j < 0 \land e_i + e_j < 0$,
- `iAcquiesces`: $e_i < 0 \land e_j > 0 \land e_i + e_j < 0$.

- **Outcome:** Formalized (`Bargaining.Scenario`, `Bargaining.classifyScenario`).

### T13. Expected Utility and Scenario Partition Properties
1. **Zero self-challenge under status quo:** If $d = 0$ (i.e., $x_i = x_j$) and $Q = 1$, then $E(U) = 0$.
2. **Monotonicity in $P$:** If $S_j \ge 0$ and $U_{fi} \le U_{si}$, then $E(U)$ is non-decreasing in $P$.
3. **Scenario swap symmetry:** Swapping $(e_i, e_j) \mapsto (e_j, e_i)$ swaps `iAcquiesces` and `jAcquiesces` while preserving `conflict`, `stalemate`, and `compromise`.

- **Outcome:** Proved (`Bargaining.expectedUtility_self_statusQuo`, `Bargaining.expectedUtility_mono_P`, `Bargaining.classifyScenario_swap`).

---

## 4. Risk Normalization and Reinforcement Learning (`Bargaining/RiskLearning.lean`)

### D11. Normalized Risk Score $R_i$ (Eq. 5)
Given actual summed expected utility $S_{\mathrm{act}}$, maximum feasible sum $S_{\max}$, and minimum feasible sum $S_{\min}$,
$$R = \frac{2 S_{\mathrm{act}} - S_{\max} - S_{\min}}{S_{\max} - S_{\min}}.$$
*(Editorial note: printed Eq. 5 writes the summation index as $i = 1 \dots n$ instead of summing over opponents $j = 1 \dots n$.)*

- **Outcome:** Formalized (`Bargaining.riskScore`).

### D12. Security / Risk Exponent $r_i$ (Eq. 6)
Given $R \in \mathbb{R}$,
$$r(R) = \frac{1 - R/3}{1 + R/3}.$$

- **Outcome:** Formalized (`Bargaining.riskFactor`).

### T14. Range, Endpoints, Antitonicity, and Reciprocity of Risk Factor (Eqs. 5–6)
1. Whenever $S_{\min} \le S_{\mathrm{act}} \le S_{\max}$ and $S_{\min} < S_{\max}$, $-1 \le R \le 1$.
2. For $-1 \le R \le 1$, $1/2 \le r(R) \le 2$, with $r(-1) = 2$, $r(0) = 1$, and $r(1) = 1/2$.
3. $r$ is strictly decreasing on $[-1, 1]$: $-1 \le R_1 < R_2 \le 1 \implies r(R_2) < r(R_1)$.
4. Reciprocity: for $R \in [-1, 1]$, $r(-R) = (r(R))^{-1}$.

- **Outcome:** Proved (`Bargaining.riskScore_mem_Icc`, `Bargaining.riskFactor_mem_Icc`, `Bargaining.riskFactor_neg_one`, `Bargaining.riskFactor_zero`, `Bargaining.riskFactor_one`, `Bargaining.riskFactor_strictAntiOn`, `Bargaining.riskFactor_neg`).

### D13. Seven-Outcome Learning Matrix Update (Section 3.2)
An offer outcome for proposer $i$ against $j$ updates the integer entry $\mathrm{learn}_{ij} \in \mathbb{Z}$ by $\Delta \mathrm{learn} \in \{-3, -2, -1, +1, +2, +3\}$:
- no response: $-1$;
- confrontation where $i$ moves toward $j$: $-3$;
- compromise where $i$ moves more than $j$: $-2$;
- $i$ capitulates to $j$: $-3$;
- confrontation where $j$ moves toward $i$: $+1$;
- compromise where $j$ moves more than $i$: $+2$;
- $j$ capitulates to $i$: $+3$.

- **Outcome:** Formalized (`Bargaining.OfferOutcome`, `Bargaining.learnDelta`, `Bargaining.updateLearn`).

### D14. Reinforcement-Learning Risk Update (Eq. 7)
Given current exponent $r_{ij}$, learning rate $\beta$ (default $\beta = 0.01$), salience $S_i$, and integer entry $L = \mathrm{learn}_{ij}$, one update step sets
$$r'_{ij} = r_{ij} + \beta \cdot S_i \cdot L.$$

- **Outcome:** Formalized (`Bargaining.updateRisk`).

### T15. Direction and Unbounded Drift of the RL Risk Update (Eq. 7)
1. **Direction and indifference:** For $\beta > 0$ and $S_i > 0$, $L > 0 \implies r'_{ij} > r_{ij}$ and $L < 0 \implies r'_{ij} < r_{ij}$. If $S_i = 0$, then $r'_{ij} = r_{ij}$ regardless of $L$.
2. **Single-update unboundedness:** Because Eq. (7) has no clamping, for any $\beta > 0$, $S_i > 0$, and any initial $r_{ij}$, there is a negative integer learning entry $L$ such that one update gives $r'_{ij} < 0$, and a positive integer learning entry $L$ such that one update gives $r'_{ij} > 2$. In particular, at the paper's default $\beta = 1/100$, $S_i = 1$, one update of $r_{ij} = 1/2$ with learning entry $L = -1$ gives $r'_{ij} = 49/100 < 1/2$.

- **Outcome:** Proved (`Bargaining.updateRisk_gt_of_pos`, `Bargaining.updateRisk_lt_of_neg`, `Bargaining.updateRisk_salience_zero`, `Bargaining.updateRisk_default_escapes_below_half`, `Bargaining.updateRisk_escapes_below_zero`, `Bargaining.updateRisk_escapes_above_two`).

---

## 5. Numeric Case Studies (`Bargaining/CaseStudies.lean`)

### E1. Case Study 1 — Oil Floor Price (Tables 1 and 2, 17 Players)
Exact rational encoding of the 17-player oil floor price dataset from Table 1 (and the Table 2 variant where `MILITARY` has initial position $14.00$ instead of $14.10$).
- Total voting weight $W = 4181/400 = 10.4525$.
- Initial weighted median (and Eq. 1 total-support winner) is `BUSINESS` at position $55/4 = 13.75$ in both Table 1 and Table 2 variants, matching Table 2's reported initial Median Voter ($13.75$).
- Discrepancy flagged: Table 1 lists `MILITARY` at $14.10$ whereas Table 2 lists `MILITARY` at $14.00$.

- **Outcome:** Proved via exact rational arithmetic (`Bargaining.cs1_totalWeight`, `Bargaining.cs1_median_is_business`, `Bargaining.cs1_table2_median_is_business`, `Bargaining.cs1_military_discrepancy`).

### E2. Case Study 2 — EU Automobile Emission Standards Delay (Table 3, 10 Players)
Exact rational encoding of the 10-player emissions delay dataset from Table 3.
- Total voting weight $W = 677/1000 = 0.677$.
- Initial weighted median is position $7$ (held by Belgium, Ireland, and Greece).

- **Outcome:** Proved via exact rational arithmetic (`Bargaining.cs2_totalWeight`, `Bargaining.cs2_median_is_seven`, `Bargaining.cs2_probSuccess_UK_vs_Germany`).

### E3. Case Study 3 — Iran 2013 Presidential Election (Table 4, 8 Players)
Exact rational encoding of the 8-candidate election dataset from Table 4.
- Total voting weight $W = 2911/2000 = 1.4555$.
- Initial weighted median is position $5$ (held by Ghalibaf and Velayati), matching Round 1 of Figure 13.

- **Outcome:** Proved via exact rational arithmetic (`Bargaining.cs3_totalWeight`, `Bargaining.cs3_median_is_five`).

---

## 6. Extensions Beyond the Paper: Robust Guards and Stronger Results

All items in this section are **extensions beyond the paper**. They were added after the Palomar review, at the author's request to prove more and to guard the method against boundary cases. No existing definition or theorem was changed.

### X1. Robust Success Probability (Extension beyond the paper)
Let $A(i,j) = \sum_k |a_k(i,j)|$. The robust success probability is $P_{\mathrm{rob}}(i,j) = P_{\mathrm{ref}}(i,j)$ if $A(i,j) > 0$, and $P_{\mathrm{rob}}(i,j) = 1/2$ if $A(i,j) = 0$. The fallback $1/2$ means "undecided". $A(i,j) = 0$ happens for distinct players with the same position and when all voting weights are zero.
- (a) $P_{\mathrm{rob}} = P_{\mathrm{ref}}$ whenever $A(i,j) > 0$.
- (b) $P_{\mathrm{rob}}(i,j) \in [0, 1]$ and $P_{\mathrm{rob}}(i,j) + P_{\mathrm{rob}}(j,i) = 1$ for every profile, with no hypothesis.

- **Outcome:** Extension beyond the paper. Formalized and proved (`Bargaining.probSuccessRobust`, `Bargaining.probSuccessRobust_eq_probSuccess`, `Bargaining.probSuccessRobust_mem_Icc`, `Bargaining.probSuccessRobust_add_symm`).

### X2. Finite-Round Escape Under a Repeated Outcome, and a Clamped Update (Extension beyond the paper)
Starting from zero learning, after each round with the same outcome $o$ the learning entry is $L_k = k \Delta(o)$, and the trajectory is $r_0 = r$, $r_{k+1} = r_k + \beta S_i L_{k+1}$. Its closed form is $r_k = r + \beta S_i \Delta(o)\, k(k+1)/2$.
- If $\beta > 0$, $S_i > 0$ and $\Delta(o) = -3$ (repeated loss), then $r_k < -1$ for some $k$; if $r \le 1$, this holds at $k = \lceil 2/(\beta S_i) \rceil + 1$.
- If $\beta > 0$, $S_i > 0$ and $\Delta(o) = 3$ (repeated win), then $r_k > 1$ for some $k$; if $r \ge -1$, this holds at $k = \lceil 1/(\beta S_i) \rceil + 1$.
- The clamped update is the Eq. 7 update projected onto $[1/2, 2]$. It always lands in $[1/2, 2]$, agrees with Eq. 7 when the Eq. 7 result is in $[1/2, 2]$, and its repeated-outcome trajectory stays in $[1/2, 2]$ after every round $k \ge 1$, for every $\beta$, $S_i$, $r$ and outcome.

- **Outcome:** Extension beyond the paper. Formalized and proved (`Bargaining.riskTrajectory`, `Bargaining.riskTrajectory_closed_form`, `Bargaining.riskTrajectory_loss_escapes`, `Bargaining.riskTrajectory_win_escapes`, `Bargaining.riskTrajectory_loss_below_bound`, `Bargaining.riskTrajectory_win_above_bound`, `Bargaining.updateRiskClamped`, `Bargaining.riskTrajectoryClamped_mem_Icc`).

### X3. Black's Median Voter Theorem for Weighted Majority (Extension beyond the paper)
The weighted-majority weight for $y$ over $z$ is the total weight of voters strictly closer to $y$ than to $z$. Position $\mu$ is weakly preferred by weighted majority to $y$ if this weight for $y$ over $\mu$ is at most the weight for $\mu$ over $y$.
- If $\mu$ is a weighted median, then $\mu$ is weakly preferred by weighted majority to every real alternative $y$. This is the weighted-majority form of Black's theorem for distance-based preferences on the line.
- The aggregate-distance rule of T3 differs from weighted majority. With a voter of weight $2$ at position $4$ and a voter of weight $1$ at position $10$, weighted majority prefers $0$ to $10$ (weights $2$ vs $1$), but the aggregate-distance score of $0$ over $10$ is $-6$, so $0$ is not an aggregate-distance Condorcet winner.

- **Outcome:** Extension beyond the paper. Formalized and proved (`Bargaining.majorityWeight`, `Bargaining.WeightedMajorityPref`, `Bargaining.IsWeightedMajorityWinner`, `Bargaining.weightedMedian_isWeightedMajorityWinner`, `Bargaining.aggregateDistance_ne_weightedMajority_example`).

### X4. Robust Normalized Votes and Zero Span (Extension beyond the paper)
The robust pairwise vote is $\tilde v(x_j, x_m) / \operatorname{span}$ if $\operatorname{span} > 0$, and the unnormalized vote $\tilde v(x_j, x_m)$ otherwise. The robust total support is the sum of robust pairwise votes.
- At span $0$, the original normalized vote and total support are $0$ for every pair, by Lean's totalized division.
- (a) The robust vote equals the normalized vote when $\operatorname{span} > 0$.
- (b) For every span, the robust vote is antisymmetric and the robust self-vote is $0$. For $n \ge 1$ and every span, robust total support orders players exactly as reverse weighted $L^1$ distance, and a player at a weighted median maximizes robust total support.
- The original results `totalSupport_le_iff_weightedL1_ge` (T2) and `weightedMedian_maximizes_totalSupport` (T3) require $0 < \operatorname{span}$; the original identities `pairwiseVote_antisymm`, `pairwiseVote_self` and `totalSupport_eq` hold for every span.

- **Outcome:** Extension beyond the paper. Formalized and proved (`Bargaining.pairwiseVoteRobust`, `Bargaining.totalSupportRobust`, `Bargaining.pairwiseVote_span_zero`, `Bargaining.totalSupport_span_zero`, `Bargaining.totalSupportRobust_le_iff_weightedL1_ge`, `Bargaining.weightedMedian_maximizes_totalSupportRobust`).

### X5. Perceived Expected Utility with Exponent $r_{ji}$ (Eq. 3) (Extension beyond the paper)
The perceived expected utility is the expected-utility formula with $U_{si}$, $U_{fi}$, $U_{sq}$, $U_{bi}$ and $U_{wi}$ all evaluated at the perceived exponent $r_{ji}$.
- At $r_{ji} = 1$ it equals $2d(2 S_j P + 1 - 2 S_j) - (1 - Q)(T U_{bi} + (1 - T) U_{wi})$, with $U_{bi}, U_{wi}$ at exponent $1$.
- A self-challenge ($d = 0$) under status quo ($Q = 1$) gives $0$.
- It is non-decreasing in $P$ when $S_j \ge 0$, $d \in [0, 1]$ and $r_{ji} > 0$.

- **Outcome:** Extension beyond the paper. Formalized and proved (`Bargaining.perceivedExpectedUtility`, `Bargaining.perceivedExpectedUtility_risk_neutral`, `Bargaining.perceivedExpectedUtility_self_statusQuo`, `Bargaining.perceivedExpectedUtility_mono_P`).

### X6. Other Robust Guards and the Robust Pipeline (Extension beyond the paper)
- Robust risk score: $0$ (risk neutral) when $S_{\max} \le S_{\min}$; otherwise the Eq. 5 score clamped to $[-1, 1]$. It lies in $[-1, 1]$ for all inputs.
- Robust risk factor: Eq. 6 applied to its argument clamped to $[-1, 1]$. It lies in $[1/2, 2]$ for all inputs.
- Robust status-quo probability: the refined product with each $S_k$ and $P_k$ clamped to $[0, 1]$. It lies in $[0, 1]$ for all inputs.
- Robust normalized distance: $0$ when the span is not positive; otherwise $|x_i - x_j|/\operatorname{span}$ clamped to $[0, 1]$.
- Robust utility map: base clamped to $[0, 1]$ and exponent clamped to $[1/2, 2]$. Robust improvement and worsening bases: $1/2$ when the span is not positive; otherwise clamped to $[0, 1/2]$ and $[1/2, 1]$. All robust component utilities lie in $[-2, 2]$ for all inputs.
- Robust expected utility: the formula with salience, probabilities and component utilities clamped to their ranges. It lies in $[-4, 4]$ for all inputs.
- Robust pipeline: salience of $j$ clamped, robust $P$, robust $Q$, $T$, robust normalized distance, robust component utilities, then the expected-utility formula. It lies in $[-4, 4]$ for every profile, span, parameter functions, players, median and exponent, with no hypotheses.
- Each robust variant agrees with the original or refined definition whenever that definition is well-defined and its inputs are in range.

- **Outcome:** Extension beyond the paper. Formalized and proved (`Bargaining.riskScoreRobust`, `Bargaining.riskFactorRobust`, `Bargaining.probStatusQuoRobust`, `Bargaining.normDistRobust`, `Bargaining.utilBaseRobust`, `Bargaining.expectedUtilityRobust_bounds`, `Bargaining.robustPipelineEU_bounds`).

### X7. Boundary Cases: Explicit Guards and Stronger Results (Extension beyond the paper)
- Empty player set: handled non-vacuously via the position-based robust win probability in item X9 (`probSuccessPosRobust_emptyProfile`, evaluating to $1/2$ for all real positions $x_i, x_j \in \mathbb{R}$), alongside total weight $0$ and every real number being a weighted median.
- Coincident positions and all weights zero: in both cases the robust success probability is 1/2. When all voting weights are zero, every position is a weighted median, and the robust total support of every player is 0 for every span.
- No third party: when no player other than $i$ and $j$ remains, the robust status-quo probability is 1 (the empty product).
- Degenerate salience range: when $S_{\max} \le S_{\min}$, the robust risk score is 0, risk neutral.
- Learning values outside $[-1, 1]$ and $\beta$ outside $(0, 1)$: the robust learning entry clamps the integer learning value to $[-1, 1]$, and the robust learning update clamps its result to $[1/2, 2]$. It lies in $[1/2, 2]$ for every $r$, $\beta$, $S_i$ and $L$, and agrees with Eq. 7 when $L \in [-1, 1]$ and the Eq. 7 result is in $[1/2, 2]$. Its repeated-outcome trajectory stays in $[1/2, 2]$ after every round.
- Robust perceived expected utility (Eq. 3): built from the robust pieces with the component utilities at the robust risk factor of the perceived score, it lies in $[-4, 4]$ with no hypotheses.

- **Outcome:** Extension beyond the paper. Formalized and proved (`probSuccessRobust_of_pos_eq`, `probSuccessRobust_of_weights_zero`, `isWeightedMedian_of_weights_zero`, `totalSupportRobust_of_weights_zero`, `probStatusQuoRobust_no_third_party`, `riskScoreRobust_of_degenerate`, `updateRiskRobust`, `updateRiskRobust_mem_Icc`, `updateRiskRobust_eq_updateRisk`, `riskTrajectoryRobust_mem_Icc`, `perceivedExpectedUtilityRobust_bounds`).

### X8. Offer-Scenario Selection and Impact of the Probability Refinement (Extension beyond the paper)
Evaluating the six-sector scenario classifier `classifyScenario` (using the $e_i + e_j = 0$ modeling choice with equality assigned to `compromise`) with the all-players printed Eq. (4) win probability versus the all-players refined $\sum_k |a_k|$ variant—while holding $Q$ and the utility bases fixed—yields:
- **Sign-flip invariance**: flipping the sign of $e_i$ strictly across $0$ changes the selected scenario for every opponent utility $e_j$ (`classifyScenario_ne_of_sign_flip`).
- **Exact threshold characterization**: for $S_j > 0$ and $U_{fi} < U_{si}$, $E(U)(P) > 0 \iff P > P^*$ where $P^* = -E(U)(0) / (S_j (U_{si} - U_{fi}))$ (`expectedUtility_pos_iff_gt_threshold`).
- **Out-of-range challenge theorem**: inheriting $S_j > 0$ and $U_{fi} < U_{si}$ (which give positive slope in $P$), whenever $E(U)(1) \le 0$ so no valid probability $P \in [0, 1]$ yields positive expected utility, any out-of-range $P_{\text{bad}} > P^*$ yields $E(U)(P_{\text{bad}}) > 0$ and selects a different scenario from every valid $P \in [0, 1]$ (`challenge_of_prob_gt_one`).
- **Unequal vs. balanced mixed support (all players)**: when both positive and negative all-player support sums are nonzero and positive support exceeds the magnitude of negative support, the printed Eq. (4) formula exceeds $1$ in one direction and is negative in the other, while the refined formula stays in $(1/2, 1)$ (`probSuccessPrinted_out_of_unit_of_mixed_support`). Under balanced mixed support (equal totals), the printed denominator is $0$ (mathematically undefined; Lean's totalized division returns $0$).
- **Case-study scenario changes**: at $Q = 1, r = 1$ (holding $Q$ and the utility bases fixed, under the $e_i + e_j = 0$ classifier convention), in Case Study 2 (Table 3 row 1 Belgium [cap 0.08, pos 7, sal 0.40] vs row 4 France [cap 0.16, pos 10, sal 0.60]) the all-players printed Eq. (4) probabilities $341/5$ and $-336/5$ yield $e_i = 81.64, e_j = -53.56$ ($e_i + e_j = 28.08 \ge 0$) and select `compromise`, whereas the refined probabilities $341/677$ and $336/677$ select `conflict` (`cs2_belgium_france_scenario_flip`); in Case Study 3 (Table 4 row 4 Ghalibaf vs row 0 Jalili) the all-players printed formula selects `jAcquiesces` whereas the refined probabilities $2285/2701$ and $416/2701$ select `compromise` (`cs3_ghalibaf_jalili_scenario_flip`).

- **Outcome:** Extension beyond the paper. Formalized and proved in `Bargaining/Decisions.lean`.

### X9. Non-Vacuous Empty-Profile Coverage (Extension beyond the paper)
A position-based robust win probability `probSuccessPosRobust p xi xj` takes arbitrary real positions $x_i, x_j \in \mathbb{R}$, agrees with `probSuccessRobust` on indexed players, and evaluates non-vacuously on `emptyProfile : Profile 0` to $1/2$ for every $x_i, x_j \in \mathbb{R}$. On `emptyProfile`, the total weight is $0$ and every $\mu \in \mathbb{R}$ is a weighted median.

- **Outcome:** Extension beyond the paper. Formalized and proved (`probSuccessPosRobust_eq_probSuccessRobust`, `probSuccessPosRobust_emptyProfile`, `emptyProfile_totalWeight_and_median`).

### X10. Divergence Characterization Between Aggregate Distance and Weighted Majority (Extension beyond the paper)
For any profile $p$ and positions $y < z$ with midpoint $m = (y + z)/2$, Preana's unnormalized pairwise vote satisfies the exact decomposition
$$\tilde{v}(y, z) = (z - y)\bigl(M(y, z) - M(z, y)\bigr) - 2 \sum_{y < x_k < m} w_k (x_k - y) + 2 \sum_{m < x_k < z} w_k (z - x_k).$$
Consequently:
- When no positive-weight player lies strictly in $(y, z)$, $\tilde{v}(y, z) = (z - y)(M(y, z) - M(z, y))$, so aggregate distance and weighted majority agree identically (`unnormPairwiseVote_eq_of_no_interior`, `aggregateDistance_iff_weightedMajority_of_no_interior`).
- A positive-weight interior voter strictly in $(y, z)$ is necessary for disagreement (`exists_interior_voter_of_divergence`), though not sufficient (the rules can still agree when interior voters are present). Directionally, if weighted majority *weakly* prefers $y$ to $z$ (including a tie) while aggregate distance *strictly* prefers $z$ to $y$, some positive-weight voter lies in $(y, m)$ (`exists_left_interior_voter_of_divergence`); symmetrically, weak majority preference for $z$ with strict aggregate-distance preference for $y$ implies a positive-weight voter in $(m, z)$ (`exists_right_interior_voter_of_divergence`).
- Both rules share every weighted median as a weak Condorcet and weighted-majority winner (`weightedMedian_shared_winner`).
- Tightness and offer-decision impact: under the $e_i + e_j = 0$ classifier modeling choice at $Q = 1, r = 1$, in a 3-player profile with a single interior voter at $4 \in (0, 5)$ (`divergenceProfile3_scenario_flip`) and in Case Study 1 (Table 1 row 0 HAWKS [cap 0.65, pos 14.25, sal 0.80] vs row 12 ABDULLAH [cap 1.00, pos 13.25, sal 0.90], `cs1_hawks_abdullah_rule_divergence`), the two rules diverge and change the selected offer scenario from `compromise` (aggregate distance) to `conflict` (weighted majority).

- **Outcome:** Extension beyond the paper. Formalized and proved in `Bargaining/Decisions.lean`.

### X11. Endogenous Bargaining Trajectories, Risk Inversion, and Clamping Impact (Extension beyond the paper)
In an endogenous multi-round bargaining loop (`bargainingRun` and `bargainingRunClamped`), player $i$ initiates a challenge in round $k$ whenever `endogenousEU` at the current risk factor $r_k$ is strictly positive, recording outcome $o$ and updating $(L, r)$ via Eq. (7) (unclamped or clamped to $[1/2, 2]$); otherwise player $i$ makes no challenge and the risk and learning state $(r, L)$ is unchanged (the `stalemate` label in `classifyScenario` requires both $e_i \le 0$ and $e_j \le 0$).
- **Risk-inversion theorem**: for $0 < d < 1$, $S_j \in [0, 1]$, and $P \in (1/2, 1]$, `endogenousEU` at $Q = 1$ is strictly positive for all $r \in (0, 1]$ (by concavity of $x \mapsto x^r$) and strictly negative for all $r < 0$ (by AM-GM on $a^r, c^r$) (`endogenousEU_pos_of_r_mem_Ioc`, `endogenousEU_neg_of_r_neg`).
- **General reachable escape**: under the utility assumptions ($0 < d < 1, S_j \in [0, 1], P \in (1/2, 1]$) together with positive learning rate ($\beta > 0$), positive challenging-player salience ($S_i > 0$), initial risk $r_0 \in [1/2, 1]$, and the same negative-learning outcome (`learnDelta o < 0`) at every challenge, the clamped trajectory remains in $[1/2, 1]$ with positive expected utility at every round (`bargainingRunClamped_stays_pos`), whereas the unclamped endogenous trajectory reaches a finite round with $r_k \le 0$ (`bargainingRun_exists_nonpos`; at $S_i = 0$, the unclamped risk remains at $r_0$).
- **Case Study 3 instantiation**: at Ghalibaf vs Jalili parameters ($\beta = 0.01$, $S_i = 1$, $S_j = 7/10$, all-players $P = 2285/2701$, $d = 4/9$, $r_0 = 1$, `confrontationILoses`), the unclamped trajectory starts at $1$, escapes $[1/2, 2]$ at round 6 ($r_6 = 37/100$), and crosses below $0$ at round 8 ($r_8 = -8/100$), while the clamped trajectory starts at $1$, updates to $97/100$ on round 1, and reaches the clamped value $1/2$ at round 8, changing `classifyScenario` at reachable round 8 for every opponent utility $e_j$ (`cs3_ghalibaf_jalili_reachable_escape_and_flip`).

- **Outcome:** Extension beyond the paper. Formalized and proved in `Bargaining/Decisions.lean`.
